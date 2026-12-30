import XorDiamonds.Baseline

namespace XorDiamonds.Scale

variable {d : ℕ} {R : Rect} {C F : Finset Site} {p q u v z : Site}

theorem mem_baseP_in_tile (s : Scale d) (hz : z ∈ (s.fine (pointRect p)).sites) :
    z ∈ s.baseP C ↔ p ∈ C ∧ z ∈ s.tileX p := by
  constructor
  · intro hm
    obtain ⟨q,hq,hx⟩ := s.mem_baseP.mp hm
    have := s.same_tile hz (s.pixels_in_tile q hx)
    subst q
    exact ⟨hq,hx⟩
  · exact fun ⟨hp,hx⟩ => s.mem_baseP.mpr ⟨p,hp,hx⟩

/-- An edge in the fine component is part of the baseline precisely when
its live endpoint is on a parent X and the other endpoint is in that tile. -/
theorem mem_baseE_tiles (s : Scale d) (hu : s.InTile u) (hv : s.InTile v)
    (h : (s.tile p u, s.tile q v) ∈ edges d (s.fine R) F) :
    (s.tile p u,s.tile q v) ∈ s.baseE C ↔ s.tile p u ∈ s.baseP C ∧ p = q := by
  rw [s.mem_baseE_of_edge h]
  constructor
  · rintro ⟨r, hr, hx, ht⟩
    have hu' := (s.tile_mem_iff p u).mpr (s.mem_tileRect.mpr hu)
    have hv' := (s.tile_mem_iff q v).mpr (s.mem_tileRect.mpr hv)
    exact ⟨s.mem_baseP.mpr ⟨r,hr,hx⟩,
      (s.same_tile hu' (s.pixels_in_tile r hx)).trans (s.same_tile ht hv')⟩
  · rintro ⟨hz,rfl⟩
    obtain ⟨hp,hx⟩ := (s.mem_baseP_in_tile ((s.tile_mem_iff p u).mpr
      (s.mem_tileRect.mpr hu))).mp hz
    exact ⟨p,hp,hx,(s.tile_mem_iff p v).mpr (s.mem_tileRect.mpr hv)⟩

theorem mem_baseD_same (s : Scale d)
    (hz : z ∈ (s.fine (pointRect p)).sites)
    (he : (z.1+1,z.2+1) ∈ (s.fine (pointRect q)).sites) :
    z ∈ s.baseD C ↔ p = q ∧ Special d (s.baseP C) z := by
  rw [s.mem_baseD_iff_inside]
  constructor
  · rintro ⟨r,_,hi,hs⟩
    exact ⟨(s.same_tile hz hi.1).trans (s.same_tile hi.2.2.2 he),hs⟩
  · rintro ⟨rfl,hs⟩
    have hi : InsideSquare (s.fine (pointRect p)) z := by
      unfold InsideSquare
      simp only [Rect.sites, Finset.mem_product, Finset.mem_Ico] at hz he ⊢
      omega
    refine ⟨p,?_,hi,hs⟩
    rcases hs with ⟨ha,_,_,_⟩ | ⟨hb,_,_,_⟩
    · exact ((s.mem_baseP_in_tile hz).mp ha).1
    · exact ((s.mem_baseP_in_tile hi.2.1).mp hb).1

/-- Opposite corners determine whether the unit square is internal.
The sign and live-diagonal tests still refer to the original absolute sites. -/
theorem mem_baseD_tiles (s : Scale d) (hu : s.InTile u) (hv : s.InTile v)
    (he : s.tile q v = ((s.tile p u).1+1,(s.tile p u).2+1)) :
    s.tile p u ∈ s.baseD C ↔ p = q ∧ Special d (s.baseP C) (s.tile p u) := by
  refine s.mem_baseD_same ((s.tile_mem_iff p u).mpr (s.mem_tileRect.mpr hu)) ?_
  rw [← he]
  exact (s.tile_mem_iff q v).mpr (s.mem_tileRect.mpr hv)

#print axioms mem_baseE_tiles
#print axioms mem_baseD_tiles

end XorDiamonds.Scale
