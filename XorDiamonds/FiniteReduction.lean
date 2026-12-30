import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Int.ModEq

namespace XorDiamonds

inductive Mark | zero | plus | minus | other deriving DecidableEq, Repr

abbrev Profile := Fin 4 → Fin 4 → Mark

/-- The six affine forms used by the ten families. -/
inductive Entry | zero | one | neg | free | succ | pred deriving DecidableEq

def Entry.eval (t : ℤ) : Entry → ℤ
  | .zero => 0
  | .one => 1
  | .neg => -1
  | .free => t
  | .succ => t + 1
  | .pred => t - 1

open Entry in
def family (i : Fin 10) : Fin 4 → Entry :=
  ![![zero,free,free,zero], ![free,zero,zero,free],
    ![zero,neg,free,succ], ![one,zero,free,succ],
    ![free,pred,zero,one], ![free,pred,neg,zero],
    ![zero,free,neg,succ], ![one,free,zero,succ],
    ![free,zero,pred,one], ![free,neg,pred,zero]] i

/-- All four entries are integers. Reduction occurs only when a label is queried. -/
def template (i : Fin 10) (t : ℤ) : Fin 4 → ℤ := fun k => (family i k).eval t

def mark (d : ℕ) (z : ℤ) : Mark :=
  if z % d = 0 then .zero
  else if z % d = 1 then .plus
  else if z % d = d - 1 then .minus
  else .other

def signedOffset (k r : Fin 4) : ℤ :=
  if k.val = 0 ∨ k.val = 3 then r.val else -(r.val : ℤ)

def profile (d : ℕ) (w : Fin 4 → ℤ) : Profile :=
  fun k r => mark d (w k + signedOffset k r)


private theorem small_congr {d : ℕ} (hd : 13 ≤ d) {x y : ℤ}
    (hx : -5 ≤ x ∧ x ≤ 6) (hy : -5 ≤ y ∧ y ≤ 6) :
    x ≡ y [ZMOD d] ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ Int.ModEq.refl _⟩
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (Int.modEq_iff_dvd.mp h) (by omega)
  omega

/-- All tests of a parameter compare it to one of eleven small constants.
If there is no hit, 6 represents the generic behaviour. -/
theorem representative {d : ℕ} (hd : 13 ≤ d) (t : ℤ) :
    ∃ u : ℤ, -5 ≤ u ∧ u ≤ 6 ∧ ∀ z : ℤ, -5 ≤ z → z ≤ 5 →
      (t ≡ z [ZMOD d] ↔ u ≡ z [ZMOD (13 : ℕ)]) := by
  by_cases hit : ∃ v : ℤ, -5 ≤ v ∧ v ≤ 5 ∧ t ≡ v [ZMOD d]
  · obtain ⟨v, lo, hi, hv⟩ := hit
    refine ⟨v, lo, by omega, fun z l h => ?_⟩
    rw [show (t ≡ z [ZMOD d]) ↔ v ≡ z [ZMOD d] from
      ⟨hv.symm.trans, hv.trans⟩, small_congr hd (x := v) (y := z) (by omega) (by omega),
      small_congr (d := 13) (x := v) (y := z) (by decide) (by omega) (by omega)]
  · refine ⟨6, by decide, by decide, fun z l h => ?_⟩
    rw [small_congr (d := 13) (x := 6) (y := z) (by decide) (by omega) (by omega)]
    exact ⟨fun hz => False.elim (hit ⟨z,l,h,hz⟩), fun h' => by omega⟩

theorem mark_mod {d : ℕ} (hd : 5 ≤ d) (z : ℤ) :
    mark d z = (if z ≡ 0 [ZMOD d] then Mark.zero
      else if z ≡ 1 [ZMOD d] then Mark.plus
      else if z ≡ -1 [ZMOD d] then Mark.minus else Mark.other) := by
  have h1 : (1 : ℤ) % d = 1 := Int.emod_eq_of_lt (by decide) (by omega)
  have hn : (-1 : ℤ) % d = (d : ℤ) - 1 := by
    calc
      _ = ((-1 : ℤ) + d) % d := (Int.add_emod_right _ _).symm
      _ = _ := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  simp only [mark, Int.ModEq, Int.zero_emod, h1, hn]

private theorem template_shape (i : Fin 10) (k : Fin 4) :
    (∀ t : ℤ, template i t k = template i 0 k) ∨
    (∀ t : ℤ, template i t k = t + template i 0 k) := by
  unfold template
  cases family i k <;> simp [Entry.eval, sub_eq_add_neg]

private theorem bounded (i : Fin 10) (k r : Fin 4) :
    -4 ≤ template i 0 k + signedOffset k r ∧ template i 0 k + signedOffset k r ≤ 4 := by
  have h : -1 ≤ template i 0 k ∧ template i 0 k ≤ 1 := by
    unfold template
    cases family i k <;> decide
  unfold signedOffset
  split <;> omega

private theorem transfer_profile {d : ℕ} (hd : 13 ≤ d) (i : Fin 10) (t u : ℤ)
    (hu : ∀ z : ℤ, -5 ≤ z → z ≤ 5 → (t ≡ z [ZMOD d] ↔ u ≡ z [ZMOD (13 : ℕ)])) :
    profile d (template i t) = profile 13 (template i u) := by
  funext k r
  let c := template i 0 k + signedOffset k r
  have hc : -4 ≤ c ∧ c ≤ 4 := bounded i k r
  have test : ∀ z : ℤ, -1 ≤ z → z ≤ 1 →
      (template i t k + signedOffset k r ≡ z [ZMOD d] ↔
       template i u k + signedOffset k r ≡ z [ZMOD (13 : ℕ)]) := by
    intro z l h
    rcases template_shape i k with const | var
    · rw [const t, const u]
      change (c ≡ z [ZMOD d] ↔ c ≡ z [ZMOD (13 : ℕ)])
      rw [small_congr hd (x := c) (y := z) (by omega) (by omega),
          small_congr (d := 13) (x := c) (y := z) (by decide) (by omega) (by omega)]
    · rw [var t, var u, add_assoc, add_assoc]
      have ht := hu (z - c) (by omega) (by omega)
      change (t + c ≡ z [ZMOD d] ↔ u + c ≡ z [ZMOD (13 : ℕ)])
      simp only [Int.modEq_iff_dvd] at ht ⊢
      rwa [show z - (t + c) = z - c - t by omega, show z - (u + c) = z - c - u by omega]
  unfold profile
  simp only [mark_mod (d := d) (by omega), mark_mod (by decide : 5 ≤ 13),
      test 0 (by decide) (by decide), test 1 (by decide) (by decide),
      test (-1) (by decide) (by decide)]

theorem profile_mod (d : ℕ) (i : Fin 10) (t : ℤ) :
    profile d (template i t) = profile d (template i (t % d)) := by
  funext k r
  rcases template_shape i k with const | var
  · simp only [profile, const t, const (t % d)]
  · simp only [profile, var t, var (t % d), add_assoc]
    have h := (Int.mod_modEq t (d : ℤ)).add_right (template i 0 k + signedOffset k r)
    unfold mark
    rw [h.eq]

/-- Every query at every odd modulus in scope has a single common
representative for the entire labelled patch, including all restrictions. -/
theorem finite_reduction {d : ℕ} (hd : 5 ≤ d) (ho : Odd d) (i : Fin 10) (t : ℤ) :
    ∃ n : ℕ, n ∈ [5,7,9,11,13] ∧ ∃ u : Fin n,
      profile d (template i t) = profile n (template i u.val) := by
  obtain ⟨n, hn, z, hz⟩ : ∃ n : ℕ, n ∈ [5,7,9,11,13] ∧
      ∃ z : ℤ, profile d (template i t) = profile n (template i z) := by
    by_cases h : 13 ≤ d
    · obtain ⟨u, _, _, hu⟩ := representative h t
      exact ⟨13, by simp, u, transfer_profile h i t u hu⟩
    · obtain ⟨k, hk⟩ := ho
      exact ⟨d, by simp only [List.mem_cons, List.not_mem_nil]; omega, t, rfl⟩
  have hp : 0 < n := by simp at hn; omega
  have lo := Int.emod_nonneg z (by omega : (n : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < n)
  refine ⟨n, hn, ⟨(z % n).toNat, by omega⟩, ?_⟩
  simpa only [Int.toNat_of_nonneg lo] using hz.trans (profile_mod n i z)

#print axioms finite_reduction
end XorDiamonds
