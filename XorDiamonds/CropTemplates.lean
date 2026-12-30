import XorDiamonds.TemplateLift
import XorDiamonds.LocalCertificate

/-! Side and corner cases at the boundary of a cropped rectangle. -/

namespace XorDiamonds.Patch

private def diagonal (q : Fin 4) : Bool := q == 0 || q == 3

/-- Each non-full crop sees at most one label from either diagonal. -/
private theorem unique_on_diagonal :
    ∀ j : Fin 9, j ≠ 0 → ∀ q r, crop j q = true → crop j r = true →
      diagonal q = diagonal r → q = r := by decide

/-- On sides and singletons, only labels inside the crop are prescribed.
Fill the other end of each diagonal by copying its occupied end, if any. -/
theorem boundary_template {d : ℕ} (w : Fin 4 → ℤ) (j : Fin 9) (hj : j ≠ 0)
    (hz : ∃ q, crop j q = true ∧ (w q : ZMod d) = 0) :
    ∃ (i : Fin 10) (t : ℤ), ∀ q, crop j q = true →
      profile d w q = profile d (template i t) q := by
  classical
  let rep (b : Bool) : ℤ :=
    if h : ∃ q, crop j q = true ∧ diagonal q = b then w h.choose else 0
  let extw (q : Fin 4) := rep (diagonal q)
  have he (q : Fin 4) (hq : crop j q = true) : extw q = w q := by
    have hex : ∃ r, crop j r = true ∧ diagonal r = diagonal q := ⟨q,hq,rfl⟩
    unfold extw rep
    rw [dif_pos hex, unique_on_diagonal j hj _ _ hex.choose_spec.1 hq hex.choose_spec.2]
  obtain ⟨k,hk,hz⟩ := hz
  have h0 : (extw k : ZMod d) = 0 := by rw [he k hk, hz]
  have hfit : FitsTemplate (extw 0 : ZMod d) (extw 1 : ZMod d)
      (extw 2 : ZMod d) (extw 3 : ZMod d) := by
    apply template_iff.mpr
    refine ⟨?_, Or.inl ⟨rfl,rfl⟩⟩
    fin_cases k
    exacts [Or.inl h0, Or.inr (Or.inl h0),
      Or.inr (Or.inr (Or.inl h0)), Or.inr (Or.inr (Or.inr h0))]
  obtain ⟨i,t,h⟩ := profile_template extw hfit
  refine ⟨i,t,?_⟩
  intro q hq
  rw [← h]
  funext r
  simp only [profile, he q hq]

/-- Every retained label and every query in a seeded crop match a common template. -/
theorem crop_template {d : ℕ} (x y : ℕ) (j : Fin 9)
    (hz : ∃ q, crop j q = true ∧ (coarseWindow x y q : ZMod d) = 0) :
    ∃ (i : Fin 10) (t : ℤ), ∀ q, crop j q = true →
      profile d (coarseWindow x y) q = profile d (template i t) q := by
  by_cases hj : j = 0
  · obtain ⟨q, _, hq⟩ := hz
    obtain ⟨i,t,h⟩ := coarse_profile_template d x y ⟨q,hq⟩
    exact ⟨i,t,fun q _ => congrFun h q⟩
  · exact boundary_template (coarseWindow x y) j hj hz

/-- No-seed crops and matching seeded templates cover the certificate. -/
private theorem check_by_coverage {d : ℕ} (hd : 5 ≤ d) (ho : Odd d)
    (j : Fin 9) (w : Fin 4 → ℤ)
    (cover : (∃ q, crop j q = true ∧ (w q : ZMod d) = 0) →
      ∃ (i : Fin 10) (t : ℤ), ∀ q, crop j q = true →
        profile d w q = profile d (template i t) q) :
    check (crop j) (profile d w) = true := by
  by_cases hz : ∃ q, crop j q = true ∧ (w q : ZMod d) = 0
  · obtain ⟨i,t,h⟩ := cover hz
    rw [check_congr h]
    exact local_certificate hd ho i t j
  · apply no_seed
    intro q
    by_cases hq : crop j q = true
    · have hne : (w q : ZMod d) ≠ 0 := fun h => hz ⟨q,hq,h⟩
      have hm := mt (mark_tests hd (w q)).1.mp hne
      simp [zeroAt, profile, signedOffset, hm]
    · simp [zeroAt, hq]

/-- Side and corner labels can be arbitrary, including at the coordinate axes. -/
theorem boundary_check {d : ℕ} (hd : 5 ≤ d) (ho : Odd d)
    (j : Fin 9) (hj : j ≠ 0) (w : Fin 4 → ℤ) :
    check (crop j) (profile d w) = true :=
  check_by_coverage hd ho j w (boundary_template w j hj)

/-- Universal local certificate for actual XOR coordinates and all nine crops,
including patches with no incident zero. -/
theorem coarse_check {d : ℕ} (hd : 5 ≤ d) (ho : Odd d) (x y : ℕ) (j : Fin 9) :
    check (crop j) (profile d (coarseWindow x y)) = true :=
  check_by_coverage hd ho j (coarseWindow x y) (crop_template x y j)

#print axioms boundary_template
#print axioms boundary_check
#print axioms crop_template
#print axioms coarse_check

end XorDiamonds.Patch
