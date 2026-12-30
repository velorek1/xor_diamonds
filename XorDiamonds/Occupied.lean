import XorDiamonds.Baseline
import XorDiamonds.LocalPaths
import XorDiamonds.ExtraCounts

namespace XorDiamonds.Patch

variable {d : ℕ} {R : Rect} {C F : Finset Site} {p v z w u : Site}

def Proposed (s : Scale d) (R : Rect) (C : Finset Site) (z : Site) : Prop :=
  z ∈ s.baseP C ∨ ∃ v, Seed C v ∧ InPatch s.B v z ∧ Marked d R v (loc s.B v z)

theorem base_mark (s : Scale d) (hd : 5 ≤ d) (hc : Component d R C)
    (hs : Seed C v) (hm : z ∈ (s.fine R).sites) (h : InPatch s.B v z) :
    IsBase (retained R v) (profile d (windowAt v)) (loc s.B v z) ↔ z ∈ s.baseP C := by
  obtain ⟨p,hp,q,rfl,i,j,rfl⟩ := decode_site s hd hm h
  rw [loc_corner s hd, site_base, zero_iff hd, incident_vertex]
  change _ ↔ s.tile p (tileOffset s.B q i j) ∈ _
  rw [s.mem_baseP_tile (in_tile s hd q i j),s.mem_pixels,X_offset s hd]
  have hr := retained_vertex hp q
  exact ⟨fun ⟨⟨_,hz⟩,he⟩ => ⟨seed_close hc hs ⟨hp,hz⟩ q rfl, in_tile s hd q i j,he⟩,
    fun ⟨hp',_,he⟩ => ⟨⟨hr,(hc.live _ hp').2⟩,he⟩⟩

theorem base_in_patch (s : Scale d) (hd : 5 ≤ d) (hc : Component d R C)
    (hz : z ∈ s.baseP C) (h : InPatch s.B v z) :
    Seed C v ∧ Marked d R v (loc s.B v z) := by
  obtain ⟨p,hp,hu⟩ := s.mem_baseP.mp hz
  obtain ⟨u,hx,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q,hv,i,j,rfl⟩ := decode_patch s hd (s.mem_pixels.mp hx).1 h
  subst v
  refine ⟨⟨p,hp,q,rfl⟩,?_⟩
  change Marked d R _ (loc s.B _ (cornerSite s.B p q i j))
  rw [loc_corner s hd]
  apply (site_occupied _ _ q i j).mpr
  exact Or.inl ⟨(zero_seed hd R _ _).mpr (by rw [incident_vertex]; exact ⟨hc.live _ hp,rfl⟩),
    (X_offset s hd q i j).mp (s.mem_pixels.mp hx).2⟩

theorem proposed_patch (s : Scale d) (hd : 5 ≤ d) (hc : Component d R C)
    (hz : Proposed s R C z) (h : InPatch s.B v z) :
    Seed C v ∧ Marked d R v (loc s.B v z) := by
  rcases hz with h₀ | ⟨v',h₀,h₁,h₂⟩
  · exact base_in_patch s hd hc h₀ h
  · obtain rfl := unique_vertex s hd h h₁
    exact ⟨h₀,h₂⟩

theorem attach_indices : ∀ i j : Fin 3, code i j = 1 → i.val ≤ 1 ∧ j.val ≤ 1 := by
  decide +kernel

theorem extra_shape (s : Scale d) (hd : 5 ≤ d) (hc : Component d R C)
    (hm : z ∈ (s.fine R).sites) (hz : Proposed s R C z) (hn : z ∉ s.baseP C) :
    ∃ p ∈ R.sites, ∃ q : Fin 4, Seed C (vertex p q) ∧
      ∃ i j : Fin 3, i.val ≤ 1 ∧ j.val ≤ 1 ∧ cornerSite s.B p q i j = z := by
  obtain ⟨v,hs,hv,ho⟩ := hz.resolve_left hn
  obtain ⟨p,hp,q,rfl,i,j,rfl⟩ := decode_site s hd hm hv
  have hb := (base_mark s hd hc hs hm hv).not.mpr hn
  rw [loc_corner s hd, site_base] at hb
  rw [loc_corner s hd] at ho
  have ha := ((site_occupied _ _ q i j).mp ho).resolve_left hb
  have hi := attach_indices i j ha.2
  exact ⟨p,hp,q,hs,i,j,hi.1,hi.2,rfl⟩

theorem proposed_step_in_patch (s : Scale d) (hd : 5 ≤ d) (ho : Odd d)
    (hc : Component d R C) (hz : Proposed s R C z) (ha : Adj z w)
    (hl : Live d (s.fine R) w) (hzv : InPatch s.B v z) (hwv : InPatch s.B v w) :
    Proposed s R C w := by
  obtain ⟨hs,hm⟩ := proposed_patch s hd hc hz hzv
  exact Or.inr ⟨v,hs,hwv,(marked_iff hd ho hc hs (in_frame hwv)).mpr
    (grow_step s hd hzv hwv ha hl ((marked_iff hd ho hc hs (in_frame hzv)).mp hm))⟩

theorem proposed_mem (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F)
    (hz : Proposed s R C z) : z ∈ F := by
  rcases hz with hb | ⟨v,hv,hp,hm⟩
  · exact s.baseP_subset hc hf hs hb
  · have h := marked_mem s hd ho hc hf hs hv (in_frame hp) hm
    rwa [from_loc hp] at h

end XorDiamonds.Patch
