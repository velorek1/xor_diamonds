import XorDiamonds.Rim
import XorDiamonds.NoMerger

/-! Ownership concerns complete fine events. A contact uses both sites,
and a square includes its two signed corners as well as its live diagonal.
The owner is unique even for witnesses at the inner edge of a patch. -/
namespace XorDiamonds.Patch

variable {d : ℕ} {R : Rect} {C F : Finset Site} {z a b : Site}

theorem pixel_owner (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F)
    (h : z ∈ F \ s.baseP C) :
    ∃! v, v ∈ owners R C ∧ InPatch s.B v z := by
  obtain ⟨hz,hn⟩ := Finset.mem_sdiff.mp h
  obtain ⟨v,hv,hp,_⟩ := ((classified s hd ho hc hf hs).mp hz).resolve_left hn
  exact ⟨v,⟨(mem_owners hc).mpr hv,hp⟩,fun _ h' => unique_vertex s hd h'.2 hp⟩

theorem edge_owner (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F)
    (h : (a,b) ∈ edges d (s.fine R) F \ s.baseE C) :
    ∃! v, v ∈ owners R C ∧ InPatch s.B v a ∧ InPatch s.B v b := by
  classical
  obtain ⟨he,hx⟩ := Finset.mem_sdiff.mp h
  suffices hh : ∃ v, Seed C v ∧ InPatch s.B v a ∧ InPatch s.B v b by
    obtain ⟨v,hv,ha,hb⟩ := hh
    exact ⟨v,⟨(mem_owners hc).mpr hv,ha,hb⟩,fun _ h' => unique_vertex s hd h'.2.1 ha⟩
  by_cases hp : a ∈ s.baseP C
  · exact extra_edge_patch s hd he hp hx
  have ha : a ∈ F := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  have had : Adj a b := side_adj (Finset.mem_filter.mp he).2.1
  obtain ⟨p,_,q,hv,i,j,hi,hj,rfl⟩ := extra_shape s hd hc (hf.live _ ha).1
    ((classified s hd ho hc hf hs).mp ha) hp
  exact ⟨_,hv,corner_in_patch s hd p q i j,inside_around_attachment s hd p q i j hi hj had⟩

theorem square_owner (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F)
    (h : z ∈ XorDiamonds.squares d (s.fine R) F \ s.baseD C) :
    ∃! v, v ∈ owners R C ∧ PatchSquare s.B v z := by
  classical
  obtain ⟨he,hx⟩ := Finset.mem_sdiff.mp h
  suffices hh : ∃ v, Seed C v ∧ PatchSquare s.B v z by
    obtain ⟨v,hv,hi⟩ := hh
    exact ⟨v,⟨(mem_owners hc).mpr hv,hi⟩,fun _ h' => unique_vertex s hd h'.2.1 hi.1⟩
  obtain ⟨a,ha,hpt⟩ : ∃ a ∈ F, UnitPoint z a := by
    rcases (Finset.mem_filter.mp he).2.2 with ⟨ha,_⟩ | ⟨hb,_⟩
    · exact ⟨z,ha,by simp [UnitPoint]⟩
    · exact ⟨(z.1+1,z.2),hb,by simp [UnitPoint]⟩
  by_cases hbase : a ∈ s.baseP C
  · apply extra_square_patch_one s hd ho hc hf he _ hx
    have hu : a = z ∨ a = (z.1+1,z.2) ∨ a = (z.1,z.2+1) ∨ a = (z.1+1,z.2+1) := by
      simp only [UnitPoint,Prod.ext_iff] at hpt ⊢
      omega
    rcases hu with rfl | rfl | rfl | rfl <;> tauto
  obtain ⟨p,_,q,hv,i,j,hi,hj,rfl⟩ := extra_shape s hd hc (hf.live _ ha).1
    ((classified s hd ho hc hf hs).mp ha) hbase
  have cov (w : Site) (hw : UnitPoint z w) :
      InPatch s.B (vertex p q) w := by
    by_cases hw' : cornerSite s.B p q i j = w
    · exact hw' ▸ corner_in_patch s hd p q i j
    apply inside_around_attachment s hd p q i j hi hj
    unfold UnitPoint at hw hpt
    exact ⟨hw',by unfold Nat.dist; omega, by unfold Nat.dist; omega⟩
  exact ⟨_,hv,cov _ (by simp [UnitPoint]),cov _ (by simp [UnitPoint]),
    cov _ (by simp [UnitPoint]),cov _ (by simp [UnitPoint])⟩

#print axioms pixel_owner
#print axioms edge_owner
#print axioms square_owner

end XorDiamonds.Patch
