import XorDiamonds.ExtraTable
namespace XorDiamonds.Patch

variable {d : ℕ}

/-- An explicit finite decision procedure specialised through formal query equivalence. -/
theorem extra_template (hd : 5 ≤ d) (ho : Odd d) (i : Fin 10) (t : ℤ) (j : Fin 9) :
    extraCheck (crop j) (profile d (template i t)) = true := by
  obtain ⟨n, hn, u, hu⟩ := finite_reduction hd ho i t
  rw [hu]
  have h := List.all_eq_true.mp (extra_representatives i) n hn
  have ht := List.all_eq_true.mp h u (by simp)
  exact List.all_eq_true.mp ht j (by simp)

/-- No label outside the crop can influence any local decision. -/
theorem extra_congr {c : Crop} {p p' : Profile} (h : ∀ q, c q = true → p q = p' q) :
    extraCheck c p = extraCheck c p' := by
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
  simp only [extraCheck, extraPixels, extraEdges, extraSquares, occupied, baseMask, ends, hm, hz, ha, he, ht, hs]

/-- With no live coarse corner the candidate and the flood are both empty.
This case imposes no window relation at all. -/
theorem extra_no_seed (c : Crop) (p : Profile) (h : ∀ q, zeroAt c p q = false) :
    extraCheck c p = true := by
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
  simp [extraCheck, extraPixels, extraEdges, extraSquares, squareTest, occupied, active,
    bit, h, hs, ends, attachedEnd, eligibleEnd, sum4, union4]

/-- Check geometric witnesses in the actual translated rectangle, including crops at either axis. -/
theorem extra_rectangle (hd : 5 ≤ d) (ho : Odd d) (R : Rect) (v : Site)
    (h : ∃ q, retained R v q = true) :
    extraCheck (retained R v) (profile d (windowAt v)) = true := by
  obtain ⟨j,hj⟩ := rectangular_crop R v h
  rw [hj]
  by_cases hz : ∃ q, crop j q = true ∧ (windowAt v q : ZMod d) = 0
  · obtain ⟨i,t,h⟩ : ∃ (i : Fin 10) (t : ℤ), ∀ q, crop j q = true →
        profile d (windowAt v) q = profile d (template i t) q := by
      by_cases hj0 : j = 0
      · subst j
        have hn : retained R v 0 = true := by rw [hj]; rfl
        have hxy := (retained_iff R v 0).mp hn
        have hx := congrArg Prod.fst hxy.2
        have hy := congrArg Prod.snd hxy.2
        simp [vertex,incident] at hx hy
        have he : windowAt v = coarseWindow (v.1-1) (v.2-1) := by
          funext q
          fin_cases q <;> simp [windowAt,incident,coarseWindow,hx,hy]
        rw [he] at hz ⊢
        exact crop_template _ _ _ hz
      · exact boundary_template _ _ hj0 hz
    rw [extra_congr h]
    exact extra_template hd ho i t j
  · apply extra_no_seed
    intro q
    by_cases hq : crop j q = true
    · have hne : (windowAt v q : ZMod d) ≠ 0 := fun h => hz ⟨q,hq,h⟩
      have hm := mt (mark_tests hd (windowAt v q)).1.mp hne
      simp [zeroAt, profile, signedOffset, hm]
    · simp [zeroAt, hq]

/-- At each retained vertex the three cardinalities are signed corrections
after removing only events internal to a coarse zero tile. -/
theorem extra_corrections (hd : 5 ≤ d) (ho : Odd d) (R : Rect) (v : Site)
    (h : ∃ q, retained R v q = true) :
    let c := retained R v
    let p := profile d (windowAt v)
    let e := ends c p eligibleEnd
    let a := ends c p attachedEnd
    let h := if shared c p then 1 else 0
    (extraPixels c p).card + 4*h = 2*a ∧
    (extraEdges c p).card + 12*h = e + 7*a ∧
    (extraSquares c p).card + h = a := by
  have ht := extra_rectangle hd ho R v h
  simp only [extraCheck, Bool.and_eq_true, beq_iff_eq] at ht
  exact ⟨ht.1.1,ht.1.2,ht.2⟩

#print axioms extra_corrections
end XorDiamonds.Patch
