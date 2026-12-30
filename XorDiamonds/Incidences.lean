import XorDiamonds.Ownership
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Events at coarse vertices. A side has two endpoints; the diagonal colour of
the source quadrant distinguishes them. The offset sign in the other tile
is opposite, so a contact determines exactly one attaching endpoint.
-/
namespace XorDiamonds.Patch

variable {d : ℕ} {R : Rect} {C : Finset Site} {v p r : Site}

private def mate (q : Fin 4) (horiz : Bool) := if horiz then across q else below q

private def colour (q : Fin 4) : Bool := q == 0 || q == 3

private theorem mate_colour (q : Fin 4) (b : Bool) :
    colour (mate q b) = !colour q := by
  revert q b
  decide +kernel

/-- Two incident sites at a board side are side neighbours in the absolute grid. -/
private theorem vertex_side (q : Fin 4) (b : Bool)
    (h : vertex p q = vertex r (mate q b)) : Side p r := by
  fin_cases q <;> cases b <;>
    simp [Side, Nat.dist, vertex, mate, across, below, Prod.ext_iff] at h ⊢ <;> omega

/-- An edge and an endpoint colour determine its corner and orientation uniquely. -/
private theorem edge_corner (h : Side p r) (e : Bool) :
    ∃! k : Fin 4 × Bool, vertex p k.1 = vertex r (mate k.1 k.2) ∧ colour k.1 = e := by
  have hh : (p.1+1 = r.1 ∧ p.2 = r.2) ∨ (r.1+1 = p.1 ∧ p.2 = r.2) ∨
      (p.1 = r.1 ∧ p.2+1 = r.2) ∨ (p.1 = r.1 ∧ r.2+1 = p.2) := by
    unfold Side Nat.dist at h
    omega
  rcases hh with h | h | h | h <;> cases e
  refine ⟨(2,true), by simp [vertex, mate, across, colour, Prod.ext_iff]; omega, ?_⟩
  rotate_left
  refine ⟨(0,true), by simp [vertex, mate, across, colour, Prod.ext_iff]; omega, ?_⟩
  rotate_left
  refine ⟨(1,true), by simp [vertex, mate, across, colour, Prod.ext_iff]; omega, ?_⟩
  rotate_left
  refine ⟨(3,true), by simp [vertex, mate, across, colour, Prod.ext_iff]; omega, ?_⟩
  rotate_left
  refine ⟨(1,false), by simp [vertex, mate, below, colour, Prod.ext_iff]; omega, ?_⟩
  rotate_left
  refine ⟨(0,false), by simp [vertex, mate, below, colour, Prod.ext_iff]; omega, ?_⟩
  rotate_left
  refine ⟨(2,false), by simp [vertex, mate, below, colour, Prod.ext_iff]; omega, ?_⟩
  rotate_left
  refine ⟨(3,false), by simp [vertex, mate, below, colour, Prod.ext_iff]; omega, ?_⟩
  rotate_left
  all_goals
    rintro ⟨q,b⟩ hq
    fin_cases q <;> cases b <;>
      simp [vertex, mate, across, below, colour, Prod.ext_iff] at hq ⊢ <;> omega

private theorem label_queries (hd : 5 ≤ d) (v : Site) (q : Fin 4) :
    let t := profile d (windowAt v) q
    (t 0 = .zero ↔ label d (incident v q) = 0) ∧
    (t 0 = .plus ↔ label d (incident v q) = 1) ∧
    (t 0 = .minus ↔ label d (incident v q) = -1) ∧
    (t 1 = .zero ↔ (if colour q then label d (incident v q) = -1 else
        label d (incident v q) = 1)) := by
  have h := mark_tests hd (windowAt v q)
  have h' := (mark_tests hd (windowAt v q + signedOffset q 1)).1
  have he : (windowAt v q : ZMod d) = label d (incident v q) := by
    simp [windowAt, label]
  have h0 : signedOffset q 0 = 0 := by fin_cases q <;> rfl
  have h1 : signedOffset q 1 = (if colour q then 1 else -1) := by fin_cases q <;> rfl
  simp only [profile, h0, add_zero, h.1, h.2.1, h.2.2.1, h', he]
  rw [Int.cast_add, he, h1]
  split <;> simp [add_eq_zero_iff_eq_neg]

private theorem eligible_iff (hd : 5 ≤ d) (R : Rect) (v : Site) (q a : Fin 4) :
    eligibleEnd (retained R v) (profile d (windowAt v)) q a = true ↔
      (retained R v q = true ∧ label d (incident v q) = 0) ∧
      retained R v a = true ∧ Contact d (incident v a) := by
  simp only [eligibleEnd, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, zero_iff hd,
    (label_queries hd v a).2.1, (label_queries hd v a).2.2.1, Contact, and_assoc]

private theorem eligible_unique (R : Rect) (d : ℕ) (v : Site) (q a : Fin 4)
    (h : eligibleEnd (retained R v) (profile d (windowAt v)) q a = true) :
    eligibleEnd (retained R v) (profile d (windowAt v)) a q = false := by
  simp only [eligibleEnd, zeroAt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  simp [eligibleEnd, zeroAt, h.1.1.2]


private noncomputable def records (d : ℕ) (R : Rect) (C : Finset Site) : Finset (Site × (Fin 4 × Bool)) :=
  (owners R C ×ˢ (Finset.univ : Finset (Fin 4 × Bool))).filter fun x =>
    eligibleEnd (retained R x.1) (profile d (windowAt x.1)) x.2.1 (mate x.2.1 x.2.2)

private def contactKey (x : Site × (Fin 4 × Bool)) : (Site × Site) × Bool :=
  ((incident x.1 x.2.1, incident x.1 (mate x.2.1 x.2.2)), colour x.2.1)

private theorem record_iff (hd : 5 ≤ d) (hc : Component d R C)
    (v : Site) (q : Fin 4) (b : Bool) :
    (v,q,b) ∈ records d R C ↔
      (incident v q, incident v (mate q b)) ∈ edges d R C ∧
        vertex (incident v q) q = v ∧ vertex (incident v (mate q b)) (mate q b) = v := by
  classical
  simp only [records, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
    eligible_iff hd, retained_iff, edges]
  constructor
  · rintro ⟨hv,⟨⟨hp,he⟩,hl⟩,⟨hr,he'⟩,hs⟩
    exact ⟨⟨⟨seed_close hc ((mem_owners hc).mp hv) ⟨hp,hl⟩ q he,hr⟩,
      vertex_side q b (he.trans he'.symm),hs⟩,he,he'⟩
  · rintro ⟨⟨⟨hp,hr⟩,_,hs⟩,he,he'⟩
    obtain ⟨hm,hz⟩ := hc.live _ hp
    exact ⟨(mem_owners hc).mpr ⟨_,hp,q,he⟩, ⟨⟨hm,he⟩,hz⟩,⟨hr,he'⟩,hs⟩

private theorem incidence_bijection (hd : 5 ≤ d) (hc : Component d R C)
    (w : (Site × Site) × Bool → ℤ) :
    (∑ x ∈ records d R C, w (contactKey x)) =
      ∑ y ∈ (edges d R C ×ˢ (Finset.univ : Finset Bool)), w y := by
  classical
  apply Finset.sum_bij (fun x _ => contactKey x)
  · rintro ⟨v,q,b⟩ hx
    exact Finset.mem_product.mpr ⟨((record_iff hd hc v q b).mp hx).1,Finset.mem_univ _⟩
  · rintro ⟨v,q,b⟩ hx ⟨z,k,f⟩ hy he
    obtain ⟨hm,hq,hr⟩ := (record_iff hd hc v q b).mp hx
    obtain ⟨_,hk,hg⟩ := (record_iff hd hc z k f).mp hy
    simp only [contactKey, Prod.mk.injEq] at he
    rw [← he.1.1] at hk
    rw [← he.1.2] at hg
    have hs := (Finset.mem_filter.mp hm).2.1
    have h : (q,b) = (k,f) := (edge_corner hs (colour q)).unique
      ⟨hq.trans hr.symm,rfl⟩ ⟨hk.trans hg.symm,he.2.symm⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact Prod.ext (hq.symm.trans hk) rfl
  · rintro ⟨⟨p,r⟩,e⟩ ht
    have hm := (Finset.mem_product.mp ht).1
    obtain ⟨⟨q,b⟩,⟨hh,he⟩,_⟩ := edge_corner (Finset.mem_filter.mp hm).2.1 e
    have hj : incident (vertex p q) (mate q b) = r := by
      change vertex p q = vertex r (mate q b) at hh
      rw [hh, incident_vertex]
    refine ⟨(vertex p q, q, b), (record_iff hd hc _ _ _).mpr ?_, ?_⟩
    · rw [incident_vertex, hj]
      exact ⟨hm,rfl,hh.symm⟩
    · simp only [contactKey, incident_vertex, hj]
      exact Prod.ext rfl he
  · exact fun _ _ => rfl

private theorem four_sum (f : Fin 4 → ℤ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  simp [Finset.sum_insert,add_assoc]

private theorem oriented_sum (c : Crop) (p : Profile)
    (test : Crop → Profile → Fin 4 → Fin 4 → Bool)
    (unq : ∀ a b, test c p a b = true → test c p b a = false) :
    (ends c p test : ℤ) =
      ∑ k : Fin 4 × Bool, (if test c p k.1 (mate k.1 k.2) then (1:ℤ) else 0) := by
  have split (a b : Fin 4) :
      ((if test c p a b || test c p b a then 1 else 0 : ℕ) : ℤ) =
        (if test c p a b then 1 else 0) + (if test c p b a then 1 else 0) := by
    cases h : test c p a b
    · cases test c p b a <;> decide
    · rw [unq _ _ h]; decide
  rw [← Finset.univ_product_univ, Finset.sum_product, four_sum]
  change (↑((if test c p 0 1 || test c p 1 0 then 1 else 0 : ℕ) +
    (if test c p 2 3 || test c p 3 2 then 1 else 0) +
    (if test c p 0 2 || test c p 2 0 then 1 else 0) +
    (if test c p 1 3 || test c p 3 1 then 1 else 0) : ℕ) : ℤ) = _
  simp only [Nat.cast_add, split, Fintype.sum_bool]
  change _ = ((if test c p 0 1 then (1:ℤ) else 0) + (if test c p 0 2 then 1 else 0)) +
    ((if test c p 1 0 then 1 else 0) + (if test c p 1 3 then 1 else 0)) +
    ((if test c p 2 3 then 1 else 0) + (if test c p 2 0 then 1 else 0)) +
    ((if test c p 3 2 then 1 else 0) + (if test c p 3 1 then 1 else 0))
  ac_rfl


/-- Convert the local certificate's undirected end count to a weighted sum
on directed contact incidences. The weight records which endpoints contribute. -/
private theorem ends_weighted (hd : 5 ≤ d) (hc : Component d R C)
    (test : Crop → Profile → Fin 4 → Fin 4 → Bool) (w : (Site × Site) × Bool → ℤ)
    (hsub : ∀ c p a b, test c p a b = true → eligibleEnd c p a b = true)
    (hw : ∀ v q b, eligibleEnd (retained R v) (profile d (windowAt v)) q (mate q b) = true →
      (if test (retained R v) (profile d (windowAt v)) q (mate q b) then (1:ℤ) else 0) =
        w (contactKey (v,q,b))) :
    (∑ v ∈ owners R C, (ends (retained R v) (profile d (windowAt v)) test : ℤ)) =
      ∑ y ∈ (edges d R C ×ˢ (Finset.univ : Finset Bool)), w y := by
  rw [← incidence_bijection hd hc w, records, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro v _
  have unq : ∀ a b, test (retained R v) (profile d (windowAt v)) a b = true →
      test (retained R v) (profile d (windowAt v)) b a = false := by
    intro a b h
    apply Bool.eq_false_iff.mpr
    intro h'
    have h₁ := eligible_unique R d v a b (hsub _ _ _ _ h)
    exact Bool.false_ne_true (h₁.symm.trans (hsub _ _ _ _ h'))
  rw [oriented_sum _ _ test unq]
  apply Finset.sum_congr rfl
  rintro ⟨q,b⟩ _
  by_cases he : eligibleEnd (retained R v) (profile d (windowAt v)) q (mate q b) = true
  · exact (hw v q b he).trans (if_pos he).symm
  · have hn := mt (hsub (retained R v) (profile d (windowAt v)) q (mate q b)) he
    exact (if_neg hn).trans (if_neg he).symm

/-- Each coarse edge has two eligible ends, even at a cropped boundary. -/
theorem eligible_sum (hd : 5 ≤ d) (hc : Component d R C) :
    (∑ v ∈ owners R C,
      (ends (retained R v) (profile d (windowAt v)) eligibleEnd : ℤ)) =
        2 * ((edges d R C).card : ℤ) := by
  rw [ends_weighted hd hc eligibleEnd (fun _ => 1) (fun _ _ _ _ he => he)
    (fun _ _ _ he => if_pos he)]
  simp [Finset.card_product, mul_comm]

open scoped Classical in
private noncomputable def attachingWeight (d : ℕ) (x : (Site × Site) × Bool) : ℤ :=
  if (if x.2 then label d x.1.2 = 1 else label d x.1.2 = -1) then 1 else 0

/-- Exactly one of the two ends of each coarse contact contributes an attachment. -/
theorem attached_sum (hd : 5 ≤ d) (hc : Component d R C) :
    (∑ v ∈ owners R C,
      (ends (retained R v) (profile d (windowAt v)) attachedEnd : ℤ)) =
        ((edges d R C).card : ℤ) := by
  classical
  have hw (v : Site) (q : Fin 4) (b : Bool)
      (he : eligibleEnd (retained R v) (profile d (windowAt v)) q (mate q b) = true) :
      (if attachedEnd (retained R v) (profile d (windowAt v)) q (mate q b) then (1:ℤ) else 0)
      = attachingWeight d (contactKey (v,q,b)) := by
    simp only [attachedEnd, he, Bool.true_and, beq_iff_eq,
      (label_queries hd v (mate q b)).2.2.2, mate_colour, attachingWeight, contactKey]
    cases colour q <;> simp
  rw [ends_weighted hd hc attachedEnd (attachingWeight d)
    (by intro c p a b he; simp only [attachedEnd, Bool.and_eq_true] at he; exact he.1) hw, Finset.sum_product]
  have hne : (1 : ZMod d) ≠ -1 := by
    intro h
    have hh := (mark_tests hd 1).2.1.mpr Int.cast_one
    have hh' := (mark_tests hd 1).2.2.1.mpr (Int.cast_one.trans h)
    rw [hh] at hh'
    contradiction
  have hsum : ∀ z ∈ edges d R C, ∑ e : Bool, attachingWeight d (z,e) = 1 := by
    intro z hz
    rw [Fintype.sum_bool]
    rcases (Finset.mem_filter.mp hz).2.2 with he | he
    · simp [attachingWeight, he, hne]
    · simp [attachingWeight, he, Ne.symm hne]
  rw [Finset.sum_eq_card_nsmul hsum]
  simp


/-- A shared patch cannot arise on a cropped boundary. -/
private theorem four_present (R : Rect) (v : Site) :
    (retained R v 0 = true ∧ retained R v 1 = true ∧ retained R v 2 = true ∧ retained R v 3 = true)
      ↔ InsideSquare R (incident v 0) ∧ vertex (incident v 0) 0 = v := by
  simp only [retained_iff, InsideSquare, vertex, incident, Rect.sites, Finset.mem_product,
    Finset.mem_Ico, Prod.ext_iff]
  omega

private theorem shared_at (hd : 5 ≤ d) (hc : Component d R C)
    (hv : v ∈ owners R C) :
    shared (retained R v) (profile d (windowAt v)) = true ↔
      incident v 0 ∈ XorDiamonds.squares d R C ∧ vertex (incident v 0) 0 = v := by
  classical
  have corner (q : Fin 4) (hq : retained R v q = true) :
      label d (incident v q) = 0 ↔ incident v q ∈ C := by
    obtain ⟨hm,he⟩ := (retained_iff R v q).mp hq
    exact ⟨fun hz => seed_close hc ((mem_owners hc).mp hv) ⟨hm,hz⟩ q he,
      fun hz => (hc.live _ hz).2⟩
  have shape :
      (retained R v 0 = true ∧ retained R v 1 = true ∧
       retained R v 2 = true ∧ retained R v 3 = true) →
      incident v 1 = ((incident v 0).1+1,(incident v 0).2) ∧
      incident v 2 = ((incident v 0).1,(incident v 0).2+1) ∧
      incident v 3 = ((incident v 0).1+1,(incident v 0).2+1) := by
    intro h
    have h0 := ((retained_iff R v 0).mp h.1).2
    simp [incident, vertex, Prod.ext_iff] at h0 ⊢
    omega
  simp only [shared, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    XorDiamonds.squares, Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,ht⟩
    obtain ⟨hi,he⟩ := (four_present R v).mp ⟨h0,h1,h2,h3⟩
    refine ⟨⟨hi.1,hi,?_⟩,he⟩
    obtain ⟨ha,hb,hc'⟩ := shape ⟨h0,h1,h2,h3⟩
    simp only [Special, ← ha, ← hb, ← hc', ← corner _ h0, ← corner _ h1,
      ← corner _ h2, ← corner _ h3]
    simpa only [(label_queries hd v 0).1, (label_queries hd v 0).2.2.1,
      (label_queries hd v 1).1, (label_queries hd v 1).2.1,
      (label_queries hd v 2).1, (label_queries hd v 2).2.1,
      (label_queries hd v 3).1, (label_queries hd v 3).2.2.1, and_assoc, and_left_comm, and_comm] using ht
  · rintro ⟨⟨_,hi,ht⟩,he⟩
    obtain ⟨h0,h1,h2,h3⟩ := (four_present R v).mpr ⟨hi,he⟩
    obtain ⟨ha,hb,hc'⟩ := shape ⟨h0,h1,h2,h3⟩
    refine ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,?_⟩
    simp only [Special, ← ha, ← hb, ← hc', ← corner _ h0, ← corner _ h1,
      ← corner _ h2, ← corner _ h3] at ht
    simpa only [(label_queries hd v 0).1, (label_queries hd v 0).2.2.1,
      (label_queries hd v 1).1, (label_queries hd v 1).2.1,
      (label_queries hd v 2).1, (label_queries hd v 2).2.1,
      (label_queries hd v 3).1, (label_queries hd v 3).2.2.1, and_assoc, and_left_comm, and_comm] using ht

/-- A shared vertex corresponds to exactly the unit square with this NW corner. -/
theorem shared_sum (hd : 5 ≤ d) (hc : Component d R C) :
    (∑ v ∈ owners R C, if shared (retained R v) (profile d (windowAt v)) then (1:ℤ) else 0) =
      ((XorDiamonds.squares d R C).card : ℤ) := by
  classical
  have hm : ∀ q ∈ XorDiamonds.squares d R C, vertex q 0 ∈ owners R C := by
    intro q hq
    apply (mem_owners hc).mpr
    rcases (Finset.mem_filter.mp hq).2.2 with ⟨ha,_,_,_⟩ | ⟨hb,_,_,_⟩
    · exact ⟨q,ha,0,rfl⟩
    · exact ⟨_,hb,1,by simp [vertex]⟩
  rw [← Finset.sum_filter]
  have h : ∑ _v ∈ (owners R C).filter
      (fun v => shared (retained R v) (profile d (windowAt v)) = true), (1:ℤ) =
      ∑ _p ∈ XorDiamonds.squares d R C, (1:ℤ) := by
    apply Finset.sum_bij (fun v _ => incident v 0)
    · intro v hv
      obtain ⟨hv,hr⟩ := Finset.mem_filter.mp hv
      exact ((shared_at hd hc hv).mp hr).1
    · intro v hv w hw he
      obtain ⟨hv,hr⟩ := Finset.mem_filter.mp hv
      obtain ⟨hw,hs⟩ := Finset.mem_filter.mp hw
      exact ((shared_at hd hc hv).mp hr).2.symm.trans
        ((congrArg (fun p => vertex p 0) he).trans ((shared_at hd hc hw).mp hs).2)
    · intro p hp
      have hv := hm _ hp
      refine ⟨vertex p 0, Finset.mem_filter.mpr ⟨hv,(shared_at hd hc hv).mpr ?_⟩,incident_vertex _ _⟩
      rw [incident_vertex]
      exact ⟨hp,rfl⟩
    · exact fun _ _ => rfl
  rw [h]
  simp

#print axioms eligible_sum
#print axioms attached_sum
#print axioms shared_sum

end XorDiamonds.Patch

