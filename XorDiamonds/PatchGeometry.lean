import XorDiamonds.LocalCertificate

namespace XorDiamonds.Patch

open Mark

/-- Bit at the padded coordinate (x,y). Interior sites have each coordinate
in 1..6. -/
def site (u x y : ℕ) : Prop := u.testBit (8*y + x) = true

private theorem close_iff (P : ℕ → Prop) {x : ℕ} (hx : 1 ≤ x) :
    (P (x-1) ∨ P x ∨ P (x+1)) ↔ ∃ i, i ≤ x + 1 ∧ x ≤ i + 1 ∧ P i := by
  constructor
  · rintro (h | h | h)
    · exact ⟨x-1, by omega, by omega, h⟩
    · exact ⟨x, by omega, by omega, h⟩
    · exact ⟨x+1, by omega, by omega, h⟩
  · rintro ⟨i, hi, hi', hp⟩
    obtain e | e | e : i = x-1 ∨ i = x ∨ i = x+1 := by omega
    · exact Or.inl (e ▸ hp)
    · exact Or.inr (Or.inl (e ▸ hp))
    · exact Or.inr (Or.inr (e ▸ hp))

private theorem horizontal (u x y : ℕ) (hx : 1 ≤ x) :
    site ((u <<< 1) ||| u ||| (u >>> 1)) x y ↔
      ∃ i, i ≤ x + 1 ∧ x ≤ i + 1 ∧ site u i y := by
  rw [← close_iff (fun i => site u i y) hx]
  simp only [site, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [show 8*y + x - 1 = 8*y + (x-1) by omega, show 1 + (8*y + x) = 8*y + (x+1) by omega]
  simp [show 8*y + x ≥ 1 by omega, or_assoc]

/-- At every board site, a growth step is precisely intersection with the
live pixels and the closed Chebyshev neighbourhood of the previous set. -/
theorem grow_spec (live u x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    site (grow live u) x y ↔ site live x y ∧
      ∃ j, j ≤ y+1 ∧ y ≤ j+1 ∧ ∃ i, i ≤ x+1 ∧ x ≤ i+1 ∧ site u i j := by
  let row := (u <<< 1) ||| u ||| (u >>> 1)
  simp_rw [← horizontal u x _ hx]
  rw [← close_iff (fun j => site row x j) hy]
  change ((live &&& ((row <<< 8) ||| row ||| (row >>> 8))).testBit (8*y+x) = true) ↔ _
  simp only [site, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [show 8*y + x - 8 = 8*(y-1) + x by omega, show 8 + (8*y + x) = 8*(y+1) + x by omega]
  simp [show 8*y + x ≥ 8 by omega, or_assoc]


/-- Local reachability from any zero-tile corner, confined to the padded
board interior. The step allows staying put. -/
inductive Reach (c : Crop) (p : Profile) : ℕ → ℕ → Prop
  | start {x y} : site (seeds c p) x y → Reach c p x y
  | step {x y i j} : Reach c p i j → site (mask c p zero) x y →
      1 ≤ x → 1 ≤ y → i ≤ x+1 → x ≤ i+1 → j ≤ y+1 → y ≤ j+1 → Reach c p x y

theorem site_union (f : Fin 4 → ℕ) (x y : ℕ) :
    site (union4 f) x y ↔ ∃ q, site (f q) x y := by
  simp only [site, union4, Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro (((a | a) | a) | a)
    · exact ⟨0, a⟩
    · exact ⟨1, a⟩
    · exact ⟨2, a⟩
    · exact ⟨3, a⟩
  · rintro ⟨q, h⟩
    fin_cases q
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h

theorem seed_occupied {c : Crop} {p : Profile} {x y : ℕ} (h : site (seeds c p) x y) :
    site (occupied c p) x y := by
  obtain ⟨q, hq⟩ := (site_union _ _ _).mp h
  apply (site_union _ _ _).mpr
  refine ⟨q, ?_⟩
  cases h₀ : zeroAt c p q with
  | false => simp [h₀, site] at hq
  | true =>
    simp [h₀, site] at hq
    simp [site, layer, hq]

private theorem layer_margin : ∀ q k : Fin 4, ∀ x y : Fin 8,
    site (layer q k) x.val y.val → 1 ≤ x.val ∧ 1 ≤ y.val := by
  unfold site
  decide +kernel

theorem mask_margin (c : Crop) (p : Profile) (s : Mark) {x y : ℕ} (hx : x < 8) (hy : y < 8)
    (h : site (mask c p s) x y) : 1 ≤ x ∧ 1 ≤ y := by
  obtain ⟨q, hq⟩ := (site_union _ _ _).mp h
  split at hq
  · obtain ⟨k, hk⟩ := (site_union _ _ _).mp hq
    split at hk
    · exact layer_margin q k ⟨x,hx⟩ ⟨y,hy⟩ hk
    · simp [site] at hk
  · simp [site] at hq

/-- A successful certificate identifies the exact, unbounded reachability
predicate from the incident seed corners. -/
theorem reachable_iff {c : Crop} {p : Profile} (h : check c p = true)
    (x y : ℕ) (hx : 1 ≤ x) (hx' : x ≤ 6) (hy : 1 ≤ y) (hy' : y ≤ 6) :
    site (occupied c p) x y ↔ Reach c p x y := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h₂, hc⟩ := h.1.1.1
  constructor
  · intro hm
    rw [← h₂] at hm
    obtain ⟨hl, j, hj, hj', i, hi, hi', hr⟩ := (grow_spec _ _ _ _ hx hy).mp hm
    have hz : site (mask c p zero) i j := by
      have hh := hr
      simp only [site, grow, Nat.testBit_and, Bool.and_eq_true] at hh
      exact hh.1
    obtain ⟨hix, hjy⟩ := mask_margin c p zero (by omega) (by omega) hz
    obtain ⟨hl', v, hv, hv', u, hu, hu', hs⟩ := (grow_spec _ _ _ _ hix hjy).mp hr
    exact .step (.step (.start hs) hl' hix hjy hu hu' hv hv') hl hx hy hi hi' hj hj'
  · intro hr
    clear hx hx' hy hy'
    induction hr with
    | start hs => exact seed_occupied hs
    | @step x y i j _ hl hx hy hi hi' hj hj' ih =>
      rw [← hc]
      exact (grow_spec _ _ _ _ hx hy).mpr ⟨hl, j, hj, hj', i, hi, hi', ih⟩

#print axioms grow_spec
#print axioms reachable_iff

/-- Convert the local inward offsets to padded board coordinates. -/
def gridX (q : Fin 4) (i : Fin 3) : ℕ :=
  if q.val % 2 = 0 then 3 - i.val else 4 + i.val

def gridY (q : Fin 4) (j : Fin 3) : ℕ :=
  if q.val / 2 = 0 then 3 - j.val else 4 + j.val

def code (i j : Fin 3) : Fin 4 :=
  ⟨i.val ^^^ j.val, by fin_cases i <;> fin_cases j <;> decide⟩

theorem code_val (i j : Fin 3) : (code i j).val = i.val ^^^ j.val := rfl

theorem grid_bounds (q : Fin 4) (i j : Fin 3) :
    1 ≤ gridX q i ∧ gridX q i ≤ 6 ∧ 1 ≤ gridY q j ∧ gridY q j ≤ 6 := by
  unfold gridX gridY
  split_ifs <;> omega

/-- Each layer selects exactly the sites with the stated quadrant and XOR. -/
theorem site_layer : ∀ a k q : Fin 4, ∀ i j : Fin 3,
    site (layer a k) (gridX q i) (gridY q j) ↔ a = q ∧ k = code i j := by
  unfold site
  decide +kernel

/-- Decode the bit for any label at every inward offset. -/
theorem site_mask (c : Crop) (p : Profile) (s : Mark) (q : Fin 4) (i j : Fin 3) :
    site (mask c p s) (gridX q i) (gridY q j) ↔ c q = true ∧ p q (code i j) = s := by
  rw [mask, site_union]
  constructor
  · rintro ⟨a, ha⟩
    split at ha
    · rename_i hc
      obtain ⟨k, hk⟩ := (site_union _ _ _).mp ha
      split at hk
      · rename_i he
        obtain ⟨rfl, rfl⟩ := (site_layer a k q i j).mp hk
        exact ⟨hc, beq_iff_eq.mp he⟩
      · simp [site] at hk
    · simp [site] at ha
  · rintro ⟨hc, he⟩
    refine ⟨q, ?_⟩
    simp only [hc, if_true]
    apply (site_union _ _ _).mpr
    refine ⟨code i j, ?_⟩
    simp [he, site_layer]

theorem site_occupied (c : Crop) (p : Profile) (q : Fin 4) (i j : Fin 3) :
    site (occupied c p) (gridX q i) (gridY q j) ↔
      (zeroAt c p q = true ∧ i = j) ∨ (active c p q = true ∧ code i j = 1) := by
  have hc : ∀ u v : Fin 3, (0 : Fin 4) = code u v ↔ u = v := by decide +kernel
  have h₀ : ∀ (b : Bool) (x y m : ℕ), site (if b then m else 0) x y ↔
      b = true ∧ site m x y := by
    intro b x y m
    cases b <;> simp [site]
  have hor : ∀ (a b x y : ℕ), site (a ||| b) x y ↔ site a x y ∨ site b x y := by
    simp [site]
  simp only [occupied, site_union, hor, h₀, site_layer, hc]
  constructor
  · rintro ⟨a, ⟨ha, rfl, he⟩ | ⟨ha, rfl, he⟩⟩
    · exact .inl ⟨ha, he⟩
    · exact .inr ⟨ha, he.symm⟩
  · rintro (⟨ha, he⟩ | ⟨ha, he⟩)
    · exact ⟨q, .inl ⟨ha, rfl, he⟩⟩
    · exact ⟨q, .inr ⟨ha, rfl, he.symm⟩⟩

theorem local_reach {c : Crop} {p : Profile} (h : check c p = true)
    (q : Fin 4) (i j : Fin 3) :
    Reach c p (gridX q i) (gridY q j) ↔
      (zeroAt c p q = true ∧ i = j) ∨ (active c p q = true ∧ code i j = 1) := by
  obtain ⟨hx,hx',hy,hy'⟩ := grid_bounds q i j
  rw [← reachable_iff h _ _ hx hx' hy hy', site_occupied]

#print axioms site_mask
#print axioms local_reach

end XorDiamonds.Patch
