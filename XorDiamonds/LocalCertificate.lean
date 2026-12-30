import XorDiamonds.FiniteReduction

/-!
# Local vertex certificate

The 6 × 6 board uses an eight-bit row stride and a one-cell margin, with the
northwest outer pixel at bit 9. The margin prevents a single shift from wrapping
to another row. All growth steps intersect the live mask before iterating.
Coordinates in `dot` are *inward* offsets in one of the four 3 × 3 corners.
-/
namespace XorDiamonds.Patch

open Mark

abbrev Crop := Fin 4 → Bool

def full : Crop := fun _ => true

def dot (q : Fin 4) (i j : ℕ) : ℕ :=
  let x := if q.val % 2 = 0 then 3 - i else 4 + i
  let y := if q.val / 2 = 0 then 3 - j else 4 + j
  2 ^ (8 * y + x)

/-- Group the nine inward offsets by their exact XOR value. -/
def layer (q k : Fin 4) : ℕ :=
  match k.val with
  | 0 => dot q 0 0 ||| dot q 1 1 ||| dot q 2 2
  | 1 => dot q 0 1 ||| dot q 1 0
  | 2 => dot q 0 2 ||| dot q 2 0
  | _ => dot q 1 2 ||| dot q 2 1

def sum4 (f : Fin 4 → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3

def union4 (f : Fin 4 → ℕ) : ℕ := f 0 ||| f 1 ||| f 2 ||| f 3

def mask (c : Crop) (p : Profile) (s : Mark) : ℕ :=
  union4 fun q => if c q then
    union4 fun k => if p q k == s then layer q k else 0
  else 0

def zeroAt (c : Crop) (p : Profile) (q : Fin 4) : Bool :=
  c q && p q 0 == zero

def seeds (c : Crop) (p : Profile) : ℕ :=
  union4 fun q => if zeroAt c p q then dot q 0 0 else 0

def across (q : Fin 4) : Fin 4 :=
  match q.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | _ => 2

def below (q : Fin 4) : Fin 4 :=
  match q.val with
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | _ => 1

def active (c : Crop) (p : Profile) (q : Fin 4) : Bool :=
  c q && p q 1 == zero &&
    (zeroAt c p (across q) ||
     zeroAt c p (below q))

/-- The predicted set is the union of the X pixels and one pair per
nonzero tile having at least one attaching side at this vertex. -/
def occupied (c : Crop) (p : Profile) : ℕ :=
  union4 fun q =>
    (if zeroAt c p q then layer q 0 else 0) |||
    (if active c p q then layer q 1 else 0)

/-- Include all eight neighbours and the current set. -/
def grow (live u : ℕ) : ℕ :=
  let h := (u <<< 1) ||| u ||| (u >>> 1)
  live &&& ((h <<< 8) ||| h ||| (h >>> 8))

/-- Population count by adding adjacent fields of widths 1,2,4,8,16,32.
All inputs are masks occupying at most 64 bits. -/
def count (u : ℕ) : ℕ :=
  let merge (x m s : ℕ) := (x &&& m) + ((x >>> s) &&& m)
  let a := merge u 0x5555555555555555 1
  let b := merge a 0x3333333333333333 2
  let c := merge b 0x0f0f0f0f0f0f0f0f 4
  let d := merge c 0x00ff00ff00ff00ff 8
  let e := merge d 0x0000ffff0000ffff 16
  merge e 0x00000000ffffffff 32

/-- Count from each live endpoint toward the four orthogonal neighbours. -/
def contacts (u signed : ℕ) : ℕ :=
  count (u &&& (signed <<< 1)) + count (u &&& (signed >>> 1)) +
  count (u &&& (signed <<< 8)) + count (u &&& (signed >>> 8))

/-- Both patterns are indexed by the top-left bit of the unit square. -/
def squares (u plusMask minusMask : ℕ) : ℕ :=
  count (u &&& (u >>> 9) &&& (plusMask >>> 1) &&& (plusMask >>> 8)) +
  count (minusMask &&& (minusMask >>> 9) &&& (u >>> 1) &&& (u >>> 8))

def side (i : Fin 4) : Fin 4 × Fin 4 :=
  match i.val with
  | 0 => (0,1)
  | 1 => (2,3)
  | 2 => (0,2)
  | _ => (1,3)

def eligibleEnd (c : Crop) (p : Profile) (a b : Fin 4) : Bool :=
  zeroAt c p a && c b && (p b 0 == plus || p b 0 == minus)

def attachedEnd (c : Crop) (p : Profile) (a b : Fin 4) : Bool :=
  eligibleEnd c p a b && p b 1 == zero

def ends (c : Crop) (p : Profile) (test : Crop → Profile → Fin 4 → Fin 4 → Bool) : ℕ :=
  sum4 fun i =>
    let (a,b) := side i
    if test c p a b || test c p b a then 1 else 0

def shared (c : Crop) (p : Profile) : Bool :=
  c 0 && c 1 && c 2 && c 3 &&
    ((p 0 0 == zero && p 1 0 == plus && p 2 0 == plus && p 3 0 == zero) ||
     (p 0 0 == minus && p 1 0 == zero && p 2 0 == zero && p 3 0 == minus))

/-- Exact, bounded reachability and closure, followed by the three local
equalities. Corrections move to the left to avoid truncated subtraction. -/
def check (c : Crop) (p : Profile) : Bool :=
  let z := mask c p zero
  let a := mask c p plus
  let b := mask c p minus
  let u := occupied c p
  let n := sum4 fun q => if zeroAt c p q then 1 else 0
  let e := ends c p eligibleEnd
  let t := ends c p attachedEnd
  let h := if shared c p then 1 else 0
  grow z (grow z (seeds c p)) == u &&
  grow z u == u &&
  count u + 4*h == 3*n + 2*t &&
  contacts u (a ||| b) + 12*h == 4*n + e + 7*t &&
  squares u a b + h == n + t


/-- All rectangular ways of intersecting a vertex, indexed by full, the four
sides, then the four singleton corners. -/
def crop (j : Fin 9) : Crop := fun q =>
  if j.val = 0 then true
  else if h : j.val ≤ 4 then
    let ab := side ⟨j.val - 1, by omega⟩
    q == ab.1 || q == ab.2
  else q.val == j.val - 5

def testAt (d : ℕ) (i : Fin 10) (t : Fin d) : Bool :=
  let p := profile d (template i t.val)
  (List.finRange 9).all fun j => check (crop j) p

def testModulus (d : ℕ) : Bool :=
  (List.finRange 10).all fun i => (List.finRange d).all fun t => testAt d i t

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem representatives : [5,7,9,11,13].all testModulus = true := by decide +kernel


/-- Specialise the exhaustive, kernel-checked table to an arbitrary odd modulus.
The unrestricted parameter is first transferred by equality of *all* marks. -/
theorem local_certificate {d : ℕ} (hd : 5 ≤ d) (ho : Odd d) (i : Fin 10)
    (t : ℤ) (j : Fin 9) : check (crop j) (profile d (template i t)) = true := by
  obtain ⟨n, hn, u, hu⟩ := finite_reduction hd ho i t
  rw [hu]
  have h := List.all_eq_true.mp representatives n hn
  have hi := List.all_eq_true.mp h i (by simp)
  have ht := List.all_eq_true.mp hi u (by simp)
  exact List.all_eq_true.mp ht j (by simp)

/-- In particular, two rounds suffice, and there is no further live neighbour. -/
theorem growth_and_closure {d : ℕ} (hd : 5 ≤ d) (ho : Odd d) (i : Fin 10)
    (t : ℤ) (j : Fin 9) :
    let p := profile d (template i t)
    let c := crop j
    let z := mask c p zero
    let u := occupied c p
    grow z (grow z (seeds c p)) = u ∧ grow z u = u := by
  have h := local_certificate hd ho i t j
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem corrections {d : ℕ} (hd : 5 ≤ d) (ho : Odd d) (i : Fin 10)
    (t : ℤ) (j : Fin 9) :
    let p := profile d (template i t)
    let c := crop j
    let u := occupied c p
    let n := sum4 fun q => if zeroAt c p q then 1 else 0
    let e := ends c p eligibleEnd
    let a := ends c p attachedEnd
    let h := if shared c p then 1 else 0
    count u + 4*h = 3*n + 2*a ∧
    contacts u (mask c p plus ||| mask c p minus) + 12*h = 4*n + e + 7*a ∧
    squares u (mask c p plus) (mask c p minus) + h = n + a := by
  have h := local_certificate hd ho i t j
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

/-- No label outside the crop can influence any local decision. -/
theorem check_congr {c : Crop} {p p' : Profile} (h : ∀ q, c q = true → p q = p' q) :
    check c p = check c p' := by
  have hm : mask c p = mask c p' := by
    funext s
    unfold mask
    apply congrArg union4
    funext q
    cases hc : c q with
    | false => rfl
    | true => rw [h q hc]
  have hz : zeroAt c p = zeroAt c p' := by
    funext q
    unfold zeroAt
    cases hc : c q with
    | false => rfl
    | true => rw [h q hc]
  have ha : active c p = active c p' := by
    funext q
    unfold active
    rw [hz]
    cases hc : c q with
    | false => rfl
    | true => rw [h q hc]
  have he : eligibleEnd c p = eligibleEnd c p' := by
    funext a b
    unfold eligibleEnd
    rw [hz]
    cases hc : c b with
    | false => simp
    | true => rw [h b hc]
  have ht : attachedEnd c p = attachedEnd c p' := by
    funext a b
    unfold attachedEnd
    rw [he]
    cases hc : c b with
    | false => simp [eligibleEnd, hc]
    | true => rw [h b hc]
  have hs : shared c p = shared c p' := by
    unfold shared
    by_cases hc : (c 0 && c 1 && c 2 && c 3) = true
    · simp only [Bool.and_eq_true] at hc
      rw [h 0 hc.1.1.1, h 1 hc.1.1.2, h 2 hc.1.2, h 3 hc.2]
    · rw [Bool.eq_false_iff.mpr hc]
      rfl
  simp only [check, occupied, seeds, ends, hm, hz, ha, he, ht, hs]

/-- With no live coarse corner the candidate and the flood are both empty.
This case imposes no window relation at all. -/
theorem no_seed (c : Crop) (p : Profile) (h : ∀ q, zeroAt c p q = false) :
    check c p = true := by
  have hs : shared c p = false := by
    by_cases hc : (c 0 && c 1 && c 2 && c 3) = true
    · simp only [Bool.and_eq_true] at hc
      have h₀ := h 0
      have h₁ := h 1
      simp only [zeroAt, hc.1.1.1, hc.1.1.2, Bool.true_and] at h₀ h₁
      simp [shared, h₀, h₁]
    · unfold shared
      rw [Bool.eq_false_iff.mpr hc]
      rfl
  simp [check, seeds, occupied, active, h, hs, ends, attachedEnd, eligibleEnd,
    sum4, union4, grow, contacts, squares, count]

end XorDiamonds.Patch
