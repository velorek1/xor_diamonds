import XorDiamonds.BoardMap
import XorDiamonds.EventOwners

/-! The two ends of a contact have different roles. Always map both;
a contact may leave the baseline even when its live end remains on the X. -/
namespace XorDiamonds.Patch

variable {d : ℕ} {R : Rect} {C F : Finset Site} {v z a b : Site}

theorem pixel_local (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F)
    (hv : Seed C v) (hz : z ∈ (s.fine R).sites) (ha : InPatch s.B v z) :
    loc s.B v z ∈ extraPixels (retained R v) (profile d (windowAt v)) ↔ z ∈ F \ s.baseP C := by
  rw [mem_extraPixels, Finset.mem_sdiff, base_mark s hd hc hv hz ha,
    patch_membership s hd ho hc hf hs hv ha]
  exact and_iff_right (in_frame ha)

theorem pixel_world (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F)
    (hv : Seed C v) (h : a ∈ extraPixels (retained R v) (profile d (windowAt v))) :
    world s.B v a ∈ (s.fine R).sites ∧ InPatch s.B v (world s.B v a) ∧
      loc s.B v (world s.B v a) = a := by
  obtain ⟨hb,hm,_⟩ := (mem_extraPixels _ _ _).mp h
  obtain ⟨hf',hl⟩ := grid_marked s hd ho hc hf hs hv hb hm
  exact ⟨(hf.live _ hf').1,hl⟩

theorem edge_local (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F)
    (hv : Seed C v) (hb : b ∈ (s.fine R).sites)
    (ha' : InPatch s.B v a) (hb' : InPatch s.B v b) :
    (loc s.B v a,loc s.B v b) ∈ extraEdges (retained R v) (profile d (windowAt v)) ↔
      (a,b) ∈ edges d (s.fine R) F \ s.baseE C := by
  classical
  have hh : (a,b) ∈ edges d (s.fine R) F ↔ a ∈ F ∧ Side a b ∧ Contact d b := by
    simp [edges,hb]
  obtain ⟨hp,hm⟩ := signed_iff s hd hb hb'
  rw [mem_extraEdges, Finset.mem_sdiff, and_iff_right (show OnBoard _ from in_frame ha'),
    and_iff_right (show OnBoard _ from in_frame hb'), loc_side ha' hb', hp, hm]
  change Side a b ∧ Marked d R v (loc s.B v a) ∧ Contact d b ∧ _ ↔ _
  rw [← patch_membership s hd ho hc hf hs hv ha']
  constructor
  · rintro ⟨hside,hf',ht,hn⟩
    have he := hh.mpr ⟨hf',hside,ht⟩
    exact ⟨he,mt (base_edge_iff s hd hc hv he ha' hb' hf).mp hn⟩
  · rintro ⟨he,hn⟩
    obtain ⟨hf',hside,ht⟩ := hh.mp he
    exact ⟨hside,hf',ht,mt (base_edge_iff s hd hc hv he ha' hb' hf).mpr hn⟩

theorem edge_world (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F)
    (hv : Seed C v) (h : (a,b) ∈ extraEdges (retained R v) (profile d (windowAt v))) :
    world s.B v b ∈ (s.fine R).sites ∧ InPatch s.B v (world s.B v a) ∧
    InPatch s.B v (world s.B v b) ∧ loc s.B v (world s.B v a) = a ∧
      loc s.B v (world s.B v b) = b := by
  obtain ⟨ha,hb,_,h₀,h₁,_⟩ := (mem_extraEdges _ _ _ _).mp h
  obtain ⟨_,hpa,hea⟩ := grid_marked s hd ho hc hf hs hv ha h₀
  rcases h₁ with hl | hl <;>
    obtain ⟨hs',hpb,heb⟩ := grid_signed s hd hb hl <;> exact ⟨hs',hpa,hpb,hea,heb⟩

#print axioms pixel_local
#print axioms edge_local
#print axioms edge_world

end XorDiamonds.Patch
