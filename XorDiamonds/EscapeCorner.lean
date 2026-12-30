import XorDiamonds.BaselineEvents
import XorDiamonds.Ownership

namespace XorDiamonds.Patch

variable {d : ℕ} {p a b : Site}

/-- An eight-neighbour step from a diagonal to another tile must leave
through the exact corner, with no rounding at either axis. -/
theorem escape_corner (s : Scale d) (hd : 5 ≤ d)
    (ha : a ∈ s.tileX p) (hne : b ∉ (s.fine (pointRect p)).sites) (had : Adj a b) :
    ∃ q : Fin 4, a = cornerSite s.B p q 0 0 := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨⟨hu₁,hu₂⟩,hx⟩ := s.mem_pixels.mp hu
  obtain ⟨_,ha₁,ha₂⟩ := had
  have hb := s.eight_le_B hd
  simp only [Scale.fine, pointRect, Rect.enlarge, Rect.sites, Finset.mem_product,
    Finset.mem_Ico, Nat.mul_succ] at hne
  simp only [Scale.tile, Nat.dist] at ha₁ ha₂
  unfold Scale.OnX at hx
  have hc : (u.1 = 0 ∨ u.1 = s.B-1) ∧ (u.2 = 0 ∨ u.2 = s.B-1) := by omega
  rcases hc with ⟨h | h,k | k⟩
  · exact ⟨3,by simp [Scale.tile, cornerSite,tileOffset,h,k]⟩
  · exact ⟨1,by simp [Scale.tile, cornerSite,tileOffset,h,k]⟩
  · exact ⟨2,by simp [Scale.tile, cornerSite,tileOffset,h,k]⟩
  · exact ⟨0,by simp [Scale.tile, cornerSite,tileOffset,h,k]⟩

#print axioms escape_corner

end XorDiamonds.Patch
