import XorDiamonds.VertexTemplates
import XorDiamonds.FiniteReduction

/-!
Bridge the abstract residue relations to the integer labels actually consumed
by the certificate. Equality of profiles includes every quadrant and XOR query.
-/

namespace XorDiamonds

variable {d : ℕ}

theorem mark_congr {z w : ℤ} (h : (z : ZMod d) = (w : ZMod d)) :
    mark d z = mark d w := by
  unfold mark
  rw [(ZMod.intCast_eq_intCast_iff' _ _ _).mp h]

theorem mark_tests (hd : 5 ≤ d) (z : ℤ) :
    (mark d z = .zero ↔ (z : ZMod d) = 0) ∧
    (mark d z = .plus ↔ (z : ZMod d) = 1) ∧
    (mark d z = .minus ↔ (z : ZMod d) = -1) ∧
    (mark d z = .other ↔ (z : ZMod d) ≠ 0 ∧ (z : ZMod d) ≠ 1 ∧ (z : ZMod d) ≠ -1) := by
  have ha : (z : ZMod d) = 0 ↔ z % d = 0 := by
    simpa using ZMod.intCast_eq_intCast_iff' z 0 d
  have hb : (z : ZMod d) = 1 ↔ z % d = 1 := by
    have h1 : (1 : ℤ) % d = 1 := Int.emod_eq_of_lt (by decide) (by omega)
    simpa [h1] using ZMod.intCast_eq_intCast_iff' z 1 d
  have hc : (z : ZMod d) = -1 ↔ z % d = (d : ℤ) - 1 := by
    have hn : (-1 : ℤ) % d = (d : ℤ) - 1 := by
      calc
        _ = ((-1 : ℤ) + d) % d := (Int.add_emod_right _ _).symm
        _ = _ := by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    simpa [hn] using ZMod.intCast_eq_intCast_iff' z (-1) d
  simp only [mark, ha, hb, hc, ne_eq]
  by_cases h0 : z % d = 0
  · simp [h0]; omega
  by_cases h1 : z % d = 1
  · simp [h1]; omega
  by_cases hn : z % d = (d : ℤ) - 1
  · have hn0 : (d : ℤ) - 1 ≠ 0 := by omega
    have hn1 : (d : ℤ) - 1 ≠ 1 := by omega
    simp [hn, hn0, hn1]
  · simp [h0, h1, hn]

/-- All four labels are supplied by the *same* template and parameter. -/
theorem lift_template (w : Fin 4 → ℤ)
    (h : FitsTemplate (w 0 : ZMod d) (w 1 : ZMod d) (w 2 : ZMod d) (w 3 : ZMod d)) :
    ∃ (i : Fin 10) (t : ℤ), ∀ k, (w k : ZMod d) = (template i t k : ZMod d) := by
  obtain ⟨s, h⟩ := h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective s
  suffices ∃ i : Fin 10, ((w 0 : ZMod d), (w 1 : ZMod d), (w 2 : ZMod d), (w 3 : ZMod d)) =
      ((template i t 0 : ZMod d), (template i t 1 : ZMod d),
       (template i t 2 : ZMod d), (template i t 3 : ZMod d)) by
    obtain ⟨i, hi⟩ := this
    simp only [Prod.mk.injEq] at hi
    refine ⟨i, t, ?_⟩
    intro k
    fin_cases k
    exacts [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
  rcases h with h | h | h | h | h | h | h | h | h | h
  · refine ⟨0, ?_⟩
    change _ = ((↑(0 : ℤ) : ZMod d), (↑(t : ℤ) : ZMod d), (↑(t : ℤ) : ZMod d), (↑(0 : ℤ) : ZMod d))
    simpa only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add, Int.cast_sub] using h
  · refine ⟨1, ?_⟩
    change _ = ((↑(t : ℤ) : ZMod d), (↑(0 : ℤ) : ZMod d), (↑(0 : ℤ) : ZMod d), (↑(t : ℤ) : ZMod d))
    simpa only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add, Int.cast_sub] using h
  · refine ⟨2, ?_⟩
    change _ = ((↑(0 : ℤ) : ZMod d), (↑(-1 : ℤ) : ZMod d), (↑(t : ℤ) : ZMod d), (↑(t+1 : ℤ) : ZMod d))
    simpa only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add, Int.cast_sub] using h
  · refine ⟨3, ?_⟩
    change _ = ((↑(1 : ℤ) : ZMod d), (↑(0 : ℤ) : ZMod d), (↑(t : ℤ) : ZMod d), (↑(t+1 : ℤ) : ZMod d))
    simpa only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add, Int.cast_sub] using h
  · refine ⟨4, ?_⟩
    change _ = ((↑(t : ℤ) : ZMod d), (↑(t-1 : ℤ) : ZMod d), (↑(0 : ℤ) : ZMod d), (↑(1 : ℤ) : ZMod d))
    simpa only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add, Int.cast_sub] using h
  · refine ⟨5, ?_⟩
    change _ = ((↑(t : ℤ) : ZMod d), (↑(t-1 : ℤ) : ZMod d), (↑(-1 : ℤ) : ZMod d), (↑(0 : ℤ) : ZMod d))
    simpa only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add, Int.cast_sub] using h
  · refine ⟨6, ?_⟩
    change _ = ((↑(0 : ℤ) : ZMod d), (↑(t : ℤ) : ZMod d), (↑(-1 : ℤ) : ZMod d), (↑(t+1 : ℤ) : ZMod d))
    simpa only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add, Int.cast_sub] using h
  · refine ⟨7, ?_⟩
    change _ = ((↑(1 : ℤ) : ZMod d), (↑(t : ℤ) : ZMod d), (↑(0 : ℤ) : ZMod d), (↑(t+1 : ℤ) : ZMod d))
    simpa only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add, Int.cast_sub] using h
  · refine ⟨8, ?_⟩
    change _ = ((↑(t : ℤ) : ZMod d), (↑(0 : ℤ) : ZMod d), (↑(t-1 : ℤ) : ZMod d), (↑(1 : ℤ) : ZMod d))
    simpa only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add, Int.cast_sub] using h
  · refine ⟨9, ?_⟩
    change _ = ((↑(t : ℤ) : ZMod d), (↑(-1 : ℤ) : ZMod d), (↑(t-1 : ℤ) : ZMod d), (↑(0 : ℤ) : ZMod d))
    simpa only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_add, Int.cast_sub] using h

theorem profile_template (w : Fin 4 → ℤ)
    (h : FitsTemplate (w 0 : ZMod d) (w 1 : ZMod d) (w 2 : ZMod d) (w 3 : ZMod d)) :
    ∃ (i : Fin 10) (t : ℤ), profile d w = profile d (template i t) := by
  obtain ⟨i,t,hk⟩ := lift_template w h
  refine ⟨i,t,?_⟩
  funext k r
  apply mark_congr
  rw [Int.cast_add, Int.cast_add, hk]

/-- Row-major coarse labels before modular reduction. -/
def coarseWindow (x y : ℕ) : Fin 4 → ℤ :=
  ![↑(x ^^^ y), ↑((x+1) ^^^ y), ↑(x ^^^ (y+1)), ↑((x+1) ^^^ (y+1))]

theorem coarse_profile_template (d x y : ℕ)
    (hz : ∃ k, (coarseWindow x y k : ZMod d) = 0) :
    ∃ (i : Fin 10) (t : ℤ), profile d (coarseWindow x y) = profile d (template i t) := by
  apply profile_template
  have h := coarse_templates d x y
  suffices hz' : HasZero ((x ^^^ y : ℕ) : ZMod d) (((x+1) ^^^ y : ℕ) : ZMod d)
      ((x ^^^ (y+1) : ℕ) : ZMod d) (((x+1) ^^^ (y+1) : ℕ) : ZMod d) by
    simpa [coarseWindow] using h hz'
  obtain ⟨k, hk⟩ := hz
  fin_cases k <;> simp [coarseWindow] at hk <;> simp [HasZero, hk]

/-- A single representative handles every decision in the entire coarse window. -/
theorem coarse_profile_reduction (d x y : ℕ) (hd : 5 ≤ d) (ho : Odd d)
    (hz : ∃ k, (coarseWindow x y k : ZMod d) = 0) :
    ∃ n : ℕ, n ∈ [5,7,9,11,13] ∧ ∃ (i : Fin 10) (u : Fin n),
      profile d (coarseWindow x y) = profile n (template i u.val) := by
  obtain ⟨i,t,h⟩ := coarse_profile_template d x y hz
  obtain ⟨n,hn,u,hu⟩ := finite_reduction hd ho i t
  exact ⟨n,hn,i,u,h.trans hu⟩

#print axioms mark_tests
#print axioms lift_template
#print axioms coarse_profile_reduction

end XorDiamonds
