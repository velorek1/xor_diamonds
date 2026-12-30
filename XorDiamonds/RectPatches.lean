import XorDiamonds.PatchLabels
import XorDiamonds.Connectivity

/-! Crop selection for vertices of rectangles with arbitrary nonnegative origin. -/

namespace XorDiamonds.Patch

variable {d : ℕ}

private def rectangular (l r t b : Bool) : Crop := fun q =>
  (if q.val % 2 = 0 then l else r) && (if q.val / 2 = 0 then t else b)

def retained (R : Rect) (v : Site) : Crop :=
  rectangular (decide (R.left < v.1 ∧ v.1 ≤ R.right))
    (decide (R.left ≤ v.1 ∧ v.1 < R.right))
    (decide (R.top < v.2 ∧ v.2 ≤ R.bottom))
    (decide (R.top ≤ v.2 ∧ v.2 < R.bottom))

/-- Sites outside the crop are ignored, including missing predecessors at zero. -/
def incident (v : Site) (q : Fin 4) : Site :=
  (v.1 - (1 - q.val%2), v.2 - (1 - q.val/2))

def windowAt (v : Site) (q : Fin 4) : ℤ :=
  ↑((incident v q).1 ^^^ (incident v q).2)

theorem retained_iff (R : Rect) (v : Site) (q : Fin 4) :
    retained R v q = true ↔ incident v q ∈ R.sites ∧ vertex (incident v q) q = v := by
  fin_cases q <;>
    simp [retained, rectangular, incident, Rect.sites, vertex, Prod.ext_iff] <;> omega

private theorem crop_cases : ∀ l r t b : Bool, (∃ q, rectangular l r t b q = true) →
    ∃ j : Fin 9, ∀ q, rectangular l r t b q = crop j q := by decide

/-- Only the nine certified shapes occur, including on the coordinate axes. -/
theorem rectangular_crop (R : Rect) (v : Site) (h : ∃ q, retained R v q = true) :
    ∃ j : Fin 9, retained R v = crop j := by
  unfold retained at h ⊢
  obtain ⟨j,hj⟩ := crop_cases _ _ _ _ h
  exact ⟨j,funext hj⟩

private theorem full_labels (R : Rect) (v : Site) (h : retained R v = crop 0) :
    windowAt v = coarseWindow (v.1-1) (v.2-1) := by
  have hn : retained R v 0 = true := by rw [h]; rfl
  simp [retained, rectangular] at hn
  have hx : v.1-1+1 = v.1 := by omega
  have hy : v.2-1+1 = v.2 := by omega
  funext q
  fin_cases q <;> simp [windowAt, incident, coarseWindow, hx, hy]

/-- Every actual vertex patch, covering interior, sides, corners and seedless cases. -/
theorem rectangle_check {d : ℕ} (hd : 5 ≤ d) (ho : Odd d) (R : Rect) (v : Site)
    (h : ∃ q, retained R v q = true) :
    check (retained R v) (profile d (windowAt v)) = true := by
  obtain ⟨j,hj⟩ := rectangular_crop R v h
  rw [hj]
  by_cases hj0 : j = 0
  · subst j
    rw [full_labels R v hj]
    exact coarse_check hd ho _ _ _
  · exact boundary_check hd ho j hj0 _

theorem rectangle_reach {d : ℕ} (hd : 5 ≤ d) (ho : Odd d) (R : Rect) (v : Site)
    (q : Fin 4) (hq : retained R v q = true) (i j : Fin 3) :
    let p := profile d (windowAt v)
    Reach (retained R v) p (gridX q i) (gridY q j) ↔
      (zeroAt (retained R v) p q = true ∧ i = j) ∨
      (active (retained R v) p q = true ∧ code i j = 1) :=
  local_reach (rectangle_check hd ho R v ⟨q,hq⟩) q i j

/-- The mask tests a live site in the enlarged rectangle, with no wrap. -/
theorem rectangle_mask_zero (s : Scale d) (hd : 5 ≤ d) (R : Rect) (v : Site)
    (q : Fin 4) (i j : Fin 3) :
    site (mask (retained R v) (profile d (windowAt v)) .zero) (gridX q i) (gridY q j) ↔
      vertex (incident v q) q = v ∧
      Live d (s.fine R) (cornerSite s.B (incident v q) q i j) := by
  have hl : (windowAt v q : ZMod d) = label d (incident v q) := by
    simp [windowAt, label]
  refine (mask_queries s hd _ q i j _ hl (retained R v)).1.trans ?_
  rw [retained_iff]
  constructor
  · rintro ⟨⟨hp,hv⟩,hz⟩
    exact ⟨hv, s.tile_inside hp (in_tile s hd q i j), hz⟩
  · rintro ⟨hv,hm,hz⟩
    refine ⟨⟨?_,hv⟩,hz⟩
    have hu := in_tile s hd q i j
    simp only [Rect.sites, Finset.mem_product, Finset.mem_Ico, Scale.fine,
      Rect.enlarge, cornerSite] at hm ⊢
    obtain ⟨⟨hl,hr⟩,⟨ht,hb⟩⟩ := hm
    obtain ⟨hu,hv'⟩ := hu
    have hh (a t l r : ℕ) (ht' : t < s.B) (lo : s.B*l ≤ s.B*a+t)
        (hi : s.B*a+t < s.B*r) : l ≤ a ∧ a < r := by
      constructor
      · by_contra hn
        have := Nat.mul_le_mul_left s.B (show a+1 ≤ l by omega)
        rw [Nat.mul_succ] at this
        omega
      · by_contra hn
        have := Nat.mul_le_mul_left s.B (show r ≤ a by omega)
        omega
    exact ⟨hh _ _ _ _ hu hl hr, hh _ _ _ _ hv' ht hb⟩

theorem incident_vertex (p : Site) (q : Fin 4) : incident (vertex p q) q = p := by
  simp [vertex, incident]

private theorem decode_axis {b v p u : ℕ} (hb : 8 ≤ b) (hu : u < b)
    (h1 : b*v ≤ b*p+u+3) (h2 : b*p+u < b*v+3) :
    (v = p ∧ u < 3) ∨ (v = p+1 ∧ b-1-u < 3) := by
  have hpv : p ≤ v := by
    by_contra hn
    have := Nat.mul_le_mul_left b (show v+1 ≤ p by omega)
    rw [Nat.mul_succ] at this
    omega
  have hvp : v ≤ p+1 := by
    by_contra hn
    have := Nat.mul_le_mul_left b (show p+1+1 ≤ v by omega)
    rw [Nat.mul_succ, Nat.mul_succ] at this
    omega
  rcases (show v = p ∨ v = p+1 by omega) with rfl | rfl
  · exact .inl ⟨rfl,by omega⟩
  · rw [Nat.mul_succ] at h1
    exact .inr ⟨rfl,by omega⟩

/-- Invert a patch coordinate even on the first row or column of tiles. -/
theorem decode_patch (s : Scale d) (hd : 5 ≤ d) {p u v : Site} (hu : s.InTile u)
    (h : InPatch s.B v (s.tile p u)) :
    ∃ q : Fin 4, vertex p q = v ∧ ∃ i j : Fin 3, tileOffset s.B q i j = u := by
  obtain ⟨hx1,hx2,hy1,hy2⟩ := h
  have hb := s.eight_le_B hd
  have ax := decode_axis (p := p.1) hb hu.1 hx1 hx2
  have ay := decode_axis (p := p.2) hb hu.2 hy1 hy2
  obtain ⟨hu1,hu2⟩ := hu
  rcases ax with ⟨hx,hx'⟩ | ⟨hx,hx'⟩ <;> rcases ay with ⟨hy,hy'⟩ | ⟨hy,hy'⟩
  · exact ⟨3, by simp [vertex, Prod.ext_iff, hx, hy], ⟨u.1,hx'⟩, ⟨u.2,hy'⟩, rfl⟩
  · refine ⟨1, by simp [vertex, Prod.ext_iff, hx, hy], ⟨u.1,hx'⟩, ⟨_,hy'⟩, ?_⟩
    simp [tileOffset, Prod.ext_iff]
    omega
  · refine ⟨2, by simp [vertex, Prod.ext_iff, hx, hy], ⟨_,hx'⟩, ⟨u.2,hy'⟩, ?_⟩
    simp [tileOffset, Prod.ext_iff]
    omega
  · refine ⟨0, by simp [vertex, Prod.ext_iff, hx, hy], ⟨_,hx'⟩, ⟨_,hy'⟩, ?_⟩
    simp [tileOffset, Prod.ext_iff]
    omega

/-- This coordinate identity also applies on the two zero axes. -/
theorem board_coordinates (s : Scale d) (hd : 5 ≤ d) (p : Site) (q : Fin 4) (i j : Fin 3) :
    let z := cornerSite s.B p q i j
    z.1 + 4 = s.B*(vertex p q).1 + gridX q i ∧
    z.2 + 4 = s.B*(vertex p q).2 + gridY q j := by
  have := s.eight_le_B hd
  fin_cases q <;>
    simp [cornerSite, vertex, tileOffset, gridX, gridY, Nat.mul_add] <;> omega

#print axioms decode_patch
#print axioms board_coordinates

#print axioms rectangular_crop
#print axioms rectangle_check
#print axioms rectangle_reach
#print axioms rectangle_mask_zero

end XorDiamonds.Patch


