import XorDiamonds.PatchGeometry
namespace XorDiamonds.Patch
open Mark
namespace Pop

/-- Value of field j in a packed array of w-bit words. -/
def field (u w j : ℕ) := (u >>> (w*j)) % 2^w

/-- If every pair of fields fits, carries never cross field boundaries. -/
theorem shift_add (a b w i : ℕ) (h : ∀ j < i, field a w j + field b w j < 2^w) :
    (a+b) >>> (w*i) = (a >>> (w*i)) + (b >>> (w*i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, Nat.shiftRight_add, Nat.shiftRight_add a, Nat.shiftRight_add b,
      ih (fun j hj => h j (by omega))]
    unfold field at h
    rw [Nat.shiftRight_eq_div_pow, Nat.add_div (Nat.two_pow_pos w),
        if_neg (Nat.not_le.mpr (h i (by omega))), Nat.add_zero]
    simp only [Nat.shiftRight_eq_div_pow]

def weight (u : ℕ) : ℕ → ℕ → ℕ
  | 0, j => (u >>> j) % 2
  | k+1, j => weight u k (2*j) + weight u k (2*j+1)

theorem weight_le (u k j : ℕ) : weight u k j ≤ 2^k := by
  induction k generalizing j with
  | zero => simp [weight]; omega
  | succ k ih =>
    rw [weight, Nat.pow_succ]
    have a := ih (2*j)
    have b := ih (2*j+1)
    omega

def Stage (u k n x : ℕ) : Prop := ∀ j < n, field x (2^k) j = weight u k j

def merge (x m s : ℕ) := (x &&& m) + ((x >>> s) &&& m)

private theorem extract (x m w j : ℕ) (hm : field m (2*w) j = 2^w - 1) :
    field (x &&& m) (2*w) j = field x w (2*j) := by
  unfold field at *
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow, hm, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (show w ≤ 2*w by omega)),
    show 2*w*j = w*(2*j) by rw [Nat.mul_comm 2 w, Nat.mul_assoc]]

theorem advance {u k n x m : ℕ} (h : Stage u k (2*n) x)
    (hm : ∀ j : Fin n, field m (2*2^k) j.val = 2^(2^k) - 1)
    (hb : 2*2^k < 2^(2*2^k)) : Stage u (k+1) n (merge x m (2^k)) := by
  let w := 2^k
  let a := x &&& m
  let b := (x >>> w) &&& m
  have ha (j : ℕ) (hj : j < n) : field a (2*w) j = weight u k (2*j) := by
    rw [show a = x &&& m from rfl, extract _ _ _ _ (hm ⟨j,hj⟩), h _ (by omega)]
  have hc (j : ℕ) (hj : j < n) : field b (2*w) j = weight u k (2*j+1) := by
    rw [show b = (x >>> w) &&& m from rfl, extract _ _ _ _ (hm ⟨j,hj⟩), ← h (2*j+1) (by omega)]
    unfold field
    rw [← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm w]
  have fit (j : ℕ) (hj : j < n) : field a (2*w) j + field b (2*w) j < 2^(2*w) := by
    rw [ha j hj, hc j hj]
    change _ < 2^(2*2^k)
    have := weight_le u k (2*j)
    have := weight_le u k (2*j+1)
    omega
  intro j hj
  rw [show 2^(k+1) = 2*w by rw [Nat.pow_succ, Nat.mul_comm]]
  change field (a + b) _ _ = _
  unfold field
  rw [shift_add a b (2*w) j (fun i hi => fit i (by omega)), Nat.add_mod]
  have hf := fit j hj
  unfold field at hf
  rw [Nat.mod_eq_of_lt hf]
  exact congrArg₂ Nat.add (ha j hj) (hc j hj)

theorem count_weight (u : ℕ) : count u = weight u 6 0 := by
  have h0 : Stage u 0 64 u := by intro j _; simp [weight, field]
  have h1 := advance (n := 32) (m := 0x5555555555555555) h0 (by decide +kernel) (by decide)
  have h2 := advance (n := 16) (m := 0x3333333333333333) h1 (by decide +kernel) (by decide)
  have h3 := advance (n := 8) (m := 0x0f0f0f0f0f0f0f0f) h2 (by decide +kernel) (by decide)
  have h4 := advance (n := 4) (m := 0x00ff00ff00ff00ff) h3 (by decide +kernel) (by decide)
  have h5 := advance (n := 2) (m := 0x0000ffff0000ffff) h4 (by decide +kernel) (by decide)
  have hl := h5 0 (by decide)
  have hr := h5 1 (by decide)
  rw [weight, ← hl, ← hr]
  unfold field
  simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.mul_one]
  rw [← Nat.and_two_pow_sub_one_eq_mod, ← Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem weight_bits (u k j : ℕ) :
    weight u k j = (List.range' (2^k*j) (2^k)).countP u.testBit := by
  induction k generalizing j with
  | zero =>
    simp only [weight, Nat.pow_zero, Nat.one_mul, List.range'_one,
      Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (u / 2^j) with he | he <;> simp [Nat.testBit_eq_decide_div_mod_eq, he]
  | succ k ih =>
    rw [weight, ih, ih, Nat.pow_succ, Nat.mul_comm (2^k) 2,
      Nat.mul_assoc 2 (2^k) j, Nat.mul_left_comm 2 (2^k) j,
      Nat.mul_add _ (2*j) 1, Nat.mul_one, ← List.countP_append,
      List.range'_append_1, Nat.two_mul (2^k)]

end Pop

/-- The arithmetic implementation of population count is exactly the number
of set sites among all 64 board bits, for every input natural. -/
theorem count_spec (u : ℕ) :
    count u = (List.range 64).countP u.testBit := by
  rw [Pop.count_weight, Pop.weight_bits, List.range_eq_range']
  rfl

/-- Cardinality formulation of the bit count, with an explicit board bound. -/
theorem count_card (u : ℕ) :
    count u = ((Finset.range 64).filter fun k => u.testBit k = true).card := by
  rw [count_spec, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter u.testBit),
    List.toFinset_filter, List.toFinset_range]

/-- Count a predicate on the padded board. -/
def tally (f : ℕ → Bool) : ℕ := (List.range 64).countP f

private theorem tally_and (u v : ℕ) :
    count (u &&& v) = tally (fun k => u.testBit k && v.testBit k) := by
  rw [count_spec]
  apply congrArg (fun p => (List.range 64).countP p)
  funext k
  exact Nat.testBit_and u v k

/-- Count four directed offsets from each occupied bit. The padding ensures
that horizontal offsets land in the same row for every interior bit. -/
theorem contacts_spec (u s : ℕ) :
    contacts u s =
      tally (fun k => u.testBit k && (decide (1 ≤ k) && s.testBit (k-1))) +
      tally (fun k => u.testBit k && s.testBit (k+1)) +
      tally (fun k => u.testBit k && (decide (8 ≤ k) && s.testBit (k-8))) +
      tally (fun k => u.testBit k && s.testBit (k+8)) := by
  simp only [contacts, tally_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.add_comm 1, Nat.add_comm 8]

/-- Row-major offsets (0,1,8,9) spell out the two allowed sign patterns. -/
theorem squares_spec (u a b : ℕ) :
    squares u a b =
      tally (fun k => u.testBit k && u.testBit (k+9) && a.testBit (k+1) && a.testBit (k+8)) +
      tally (fun k => b.testBit k && b.testBit (k+9) && u.testBit (k+1) && u.testBit (k+8)) := by
  simp only [squares, tally_and, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.add_comm 1, Nat.add_comm 8, Nat.add_comm 9]

#print axioms count_card
#print axioms contacts_spec
#print axioms squares_spec

end XorDiamonds.Patch
