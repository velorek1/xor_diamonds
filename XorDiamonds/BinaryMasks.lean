import Init

/-! Binary identities for the two scales. All coordinates here are natural numbers. -/

namespace XorDiamonds

/-- A full block of low bits separates the two XOR calculations. -/
theorem split_xor (m x y u v : Nat) (hu : u < 2 ^ m) (hv : v < 2 ^ m) :
    ((2 ^ m * x + u) ^^^ (2 ^ m * y + v)) = 2 ^ m * (x ^^^ y) + (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add x hu,
    Nat.testBit_two_pow_mul_add y hv,
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow hu hv)]
  split <;> simp [Nat.testBit_xor]

/-- Every carry mask on a bounded row is an all-ones word of positive length. -/
theorem adjacent_mask (m x : Nat) (h : x + 1 < 2 ^ m) :
    ∃ k : Nat, 0 < k ∧ k ≤ m ∧ (x ^^^ (x+1)) = 2 ^ k - 1 := by
  induction m generalizing x with
  | zero => simp at h
  | succ m ih =>
    rw [Nat.pow_succ] at h
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · refine ⟨1, by omega, by omega, ?_⟩
      have hh := split_xor 1 (x/2) (x/2) 0 1 (by decide) (by decide)
      rw [show 2 ^ 1 * (x / 2) + 0 = x by omega,
          show 2 ^ 1 * (x / 2) + 1 = x + 1 by omega, Nat.xor_self] at hh
      simpa using hh
    · obtain ⟨k, hk, hkm, heq⟩ := ih (x/2) (by omega)
      refine ⟨k+1, by omega, by omega, ?_⟩
      have hh := split_xor 1 (x/2) (x/2+1) 1 0 (by decide) (by decide)
      rw [show 2 ^ 1 * (x / 2) + 1 = x by omega,
          show 2 ^ 1 * (x / 2 + 1) + 0 = x + 1 by omega, heq] at hh
      rw [hh, Nat.pow_succ]
      have hp := Nat.two_pow_pos k
      simp only [Nat.xor_zero]
      omega

/-- Moving two places preserves the low bit and shortens the carry bound. -/
theorem distance_two_mask (m x : Nat) (h : x + 2 < 2 ^ m) :
    ∃ k : Nat, 0 < k ∧ k < m ∧ (x ^^^ (x+2)) = 2 * (2 ^ k - 1) := by
  cases m with
  | zero => simp at h
  | succ m =>
    rw [Nat.pow_succ] at h
    obtain ⟨k, hk, hkm, heq⟩ := adjacent_mask m (x/2) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    have hh := split_xor 1 (x/2) (x/2+1) (x%2) (x%2) (by omega) (by omega)
    rw [show 2 ^ 1 * (x / 2) + x%2 = x by omega,
        show 2 ^ 1 * (x / 2 + 1) + x%2 = x + 2 by omega, heq, Nat.xor_self] at hh
    simpa using hh

/-- A mask filling a whole word complements every low bit. -/
theorem full_xor (m u : Nat) (hu : u < 2 ^ m) :
    ((2 ^ m - 1) ^^^ u) = 2 ^ m - 1 - u := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.sub_sub, Nat.add_comm 1 u,
    Nat.testBit_two_pow_sub_succ hu]
  by_cases hi : i < m
  · simp [hi]
  · have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)))
    simp [hi, hb]

/-- Reflection in one axis complements the low-bit XOR. -/
theorem reflect_xor (m u v : Nat) (hu : u < 2 ^ m) (hv : v < 2 ^ m) :
    ((2 ^ m - 1 - u) ^^^ v) = 2 ^ m - 1 - (u ^^^ v) := by
  rw [← full_xor m u hu, Nat.xor_assoc, full_xor m _ (Nat.xor_lt_two_pow hu hv)]

/-- A full mask characterizes the other diagonal exactly. -/
theorem xor_full_iff (m u v : Nat) (hu : u < 2 ^ m) (hv : v < 2 ^ m) :
    (u ^^^ v) = 2 ^ m - 1 ↔ u + v = 2 ^ m - 1 := by
  constructor
  · intro h
    have hh := full_xor m v hv
    rw [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, h] at hh
    omega
  · intro h
    have hh := reflect_xor m u v hu hv
    rw [show 2 ^ m - 1 - u = v by omega, Nat.xor_self] at hh
    have hb := Nat.xor_lt_two_pow hu hv
    omega

/-- A one-bit step toggles just bit zero exactly at even starts. -/
theorem adjacent_xor_one (x : Nat) : (x ^^^ (x+1)) = 1 ↔ x % 2 = 0 := by
  constructor
  · intro h
    have hh := Nat.xor_div_two (a := x) (b := x+1)
    rw [h] at hh
    have he := congrArg (fun t : Nat => t ^^^ ((x+1)/2)) hh
    dsimp only at he
    change 0 ^^^ ((x+1)/2) = _ at he
    rw [Nat.zero_xor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at he
    omega
  · intro h
    have hh := split_xor 1 (x/2) (x/2) 0 1 (by decide) (by decide)
    rw [show 2 ^ 1 * (x / 2) + 0 = x by omega,
        show 2 ^ 1 * (x / 2) + 1 = x + 1 by omega, Nat.xor_self] at hh
    simpa using hh

end XorDiamonds
