import XorDiamonds.Definitions
import Mathlib.Data.Nat.Prime.Basic

namespace XorDiamonds

variable {d : ℕ}

theorem Scale.order (s : Scale d) : s.m = orderOf (2 : ZMod d) := by
  have hp := orderOf_dvd_of_pow_eq_one s.period
  have hn : 0 < orderOf (2 : ZMod d) := Nat.pos_of_dvd_of_pos hp s.pos
  exact le_antisymm (le_of_not_gt fun h => s.minimal _ hn h (pow_orderOf_eq_one _))
    (Nat.le_of_dvd s.pos hp)

/-- The modulus can be composite. We use only that two is a unit. -/
noncomputable def leastScale (d : ℕ) (hd : 5 ≤ d) (ho : Odd d) : Scale d :=
  letI : NeZero d := ⟨by omega⟩
  let a := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr ho)
  have he : (a : ZMod d) = 2 := by simp [a, ZMod.coe_unitOfCoprime]
  { m := orderOf (2 : ZMod d)
    pos := by rw [← he, orderOf_units]; exact orderOf_pos a
    period := pow_orderOf_eq_one _
    minimal := fun k hk hlt h => (Nat.not_le_of_lt hlt) (orderOf_le_of_pow_eq_one hk h) }

theorem Scale.unique (s t : Scale d) : s = t := by
  have he := s.order.trans t.order.symm
  cases s
  cases t
  simp_all

theorem Scale.positive (s : Scale d) : 0 < s.B := Nat.two_pow_pos s.m

theorem Scale.even_B (s : Scale d) : ∃ k : ℕ, s.B = k + k := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero s.pos.ne'
  exact ⟨2 ^ m, by rw [Scale.B, hm, pow_succ, mul_two]⟩

#print axioms leastScale
#print axioms Scale.order

end XorDiamonds
