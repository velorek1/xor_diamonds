import XorDiamonds.TemplateLift
import XorDiamonds.TileIsolation
import XorDiamonds.PatchGeometry
import XorDiamonds.CropTemplates

/-!
Physical interpretation of a vertex query. The quadrant is numbered in row
order, and the two offsets increase from its corner into the tile. The board
coordinates in `patch_coordinates` use the certificate's one-cell margin.
-/

namespace XorDiamonds.Patch

variable {d : ℕ}

def tileOffset (b : ℕ) (q : Fin 4) (i j : Fin 3) : Site :=
  (if q.val % 2 = 0 then b - 1 - i.val else i.val,
   if q.val / 2 = 0 then b - 1 - j.val else j.val)

def cornerSite (b : ℕ) (p : Site) (q : Fin 4) (i j : Fin 3) : Site :=
  (b*p.1 + (tileOffset b q i j).1, b*p.2 + (tileOffset b q i j).2)

def coarseSite (x y : ℕ) (q : Fin 4) : Site := (x + q.val%2, y + q.val/2)

theorem coarse_site_label (d x y : ℕ) (q : Fin 4) :
    (coarseWindow x y q : ZMod d) = label d (coarseSite x y q) := by
  fin_cases q <;> simp [coarseWindow, coarseSite, label]

theorem in_tile (s : Scale d) (hd : 5 ≤ d) (q : Fin 4) (i j : Fin 3) :
    s.InTile (tileOffset s.B q i j) := by
  have := s.eight_le_B hd
  unfold Scale.InTile tileOffset
  simp only
  split_ifs <;> omega

/-- XOR reflection in precisely one axis reverses the low residue's sign. -/
theorem signed_query (s : Scale d) (hd : 5 ≤ d) (q : Fin 4) (i j : Fin 3) :
    label d (tileOffset s.B q i j) = (signedOffset q (code i j) : ZMod d) := by
  have hb := s.eight_le_B hd
  have hi : i.val < s.B := by omega
  have hj : j.val < s.B := by omega
  have hnj : s.B - 1 - j.val < s.B := by omega
  fin_cases q
  · change label d (s.B-1-i.val, s.B-1-j.val) = (↑((i.val ^^^ j.val : ℕ) : ℤ) : ZMod d)
    rw [s.reflected_label hi hnj, Scale.label_swap, s.reflected_label hj hi,
        neg_neg, Scale.label_swap, Int.cast_natCast]
    rfl
  · change label d (i.val, s.B-1-j.val) = (↑(-((i.val ^^^ j.val : ℕ) : ℤ)) : ZMod d)
    rw [Scale.label_swap, s.reflected_label hj hi, Scale.label_swap, Int.cast_neg,
        Int.cast_natCast]
    rfl
  · change label d (s.B-1-i.val, j.val) = (↑(-((i.val ^^^ j.val : ℕ) : ℤ)) : ZMod d)
    rw [s.reflected_label hi hj, Int.cast_neg, Int.cast_natCast]
    rfl
  · change label d (i.val, j.val) = (↑((i.val ^^^ j.val : ℕ) : ℤ) : ZMod d)
    rw [Int.cast_natCast]
    rfl

/-- A query is the actual fine residue at the corresponding physical coordinate.
The coarse site argument need not have a predecessor in either direction. -/
theorem fine_label (s : Scale d) (hd : 5 ≤ d) (p : Site) (q : Fin 4) (i j : Fin 3) :
    label d (cornerSite s.B p q i j) =
      label d p + (signedOffset q (code i j) : ZMod d) := by
  have hb := in_tile s hd q i j
  unfold cornerSite label
  rw [s.tile_label _ _ _ _ hb.1 hb.2]
  exact congrArg (_ + ·) (signed_query s hd q i j)

/-- Direct bridge from physical fine labels to all three ternary mark tests. -/
theorem query_tests (s : Scale d) (hd : 5 ≤ d) (p : Site) (q : Fin 4) (i j : Fin 3)
    (w : Fin 4 → ℤ) (hw : (w q : ZMod d) = label d p) :
    let a := profile d w q (code i j)
    let z := label d (cornerSite s.B p q i j)
    (a = .zero ↔ z = 0) ∧ (a = .plus ↔ z = 1) ∧ (a = .minus ↔ z = -1) ∧
      (a = .other ↔ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1) := by
  have h := mark_tests hd (w q + signedOffset q (code i j))
  rw [Int.cast_add, hw, ← fine_label s hd p q i j] at h
  exact h

/-- Geographic coordinates of each queried site in the padded patch.
The vertex separating the four tiles has board coordinates (4,4). -/
theorem patch_coordinates (s : Scale d) (hd : 5 ≤ d) (x y : ℕ)
    (q : Fin 4) (i j : Fin 3) :
    let z := cornerSite s.B (coarseSite x y q) q i j
    z.1 + 4 = s.B*(x+1) + gridX q i ∧
    z.2 + 4 = s.B*(y+1) + gridY q j := by
  have hb := s.eight_le_B hd
  fin_cases q <;>
    simp [cornerSite, coarseSite, tileOffset, gridX, gridY, Nat.mul_add] <;> omega

/-- The vertex touched by a specified corner of an arbitrary tile. -/
def vertex (p : Site) (q : Fin 4) : Site :=
  (p.1 + (1 - q.val%2), p.2 + (1 - q.val/2))

/-- The 6×6 geometric patch, clipped only by the nonnegative coordinate domain.
The crop records which quadrants of this patch lie in the rectangle. -/
def InPatch (b : ℕ) (v z : Site) : Prop :=
  b*v.1 ≤ z.1 + 3 ∧ z.1 < b*v.1 + 3 ∧
  b*v.2 ≤ z.2 + 3 ∧ z.2 < b*v.2 + 3

theorem corner_in_patch (s : Scale d) (hd : 5 ≤ d) (p : Site) (q : Fin 4) (i j : Fin 3) :
    InPatch s.B (vertex p q) (cornerSite s.B p q i j) := by
  have hb := s.eight_le_B hd
  fin_cases q <;>
    simp [InPatch, cornerSite, tileOffset, vertex, Nat.mul_add] <;> omega

/-- All neighbours of an attachment or the live corner stay in its patch. -/
theorem inside_around_attachment (s : Scale d) (hd : 5 ≤ d) (p : Site)
    (q : Fin 4) (i j : Fin 3) (hi : i.val ≤ 1) (hj : j.val ≤ 1)
    {z : Site} (ha : Adj (cornerSite s.B p q i j) z) :
    InPatch s.B (vertex p q) z := by
  have hb := s.eight_le_B hd
  obtain ⟨_, hx, hy⟩ := ha
  fin_cases q <;>
    simp [InPatch, cornerSite, tileOffset, vertex, Nat.mul_add, Nat.dist] at hx hy ⊢ <;> omega

private theorem unique_axis {b v v' z : ℕ} (hb : 8 ≤ b)
    (h1 : b*v ≤ z+3) (h2 : z < b*v+3)
    (h3 : b*v' ≤ z+3) (h4 : z < b*v'+3) : v = v' := by
  rcases lt_trichotomy v v' with h | h | h
  · have hh := Nat.mul_le_mul_left b h
    rw [Nat.mul_succ] at hh
    omega
  · exact h
  · have hh := Nat.mul_le_mul_left b h
    rw [Nat.mul_succ] at hh
    omega

/-- A physical pixel belongs to at most one vertex patch, even at the axes. -/
theorem unique_vertex (s : Scale d) (hd : 5 ≤ d) {v v' z : Site}
    (h : InPatch s.B v z) (h' : InPatch s.B v' z) : v = v' :=
  Prod.ext
    (unique_axis (s.eight_le_B hd) h.1 h.2.1 h'.1 h'.2.1)
    (unique_axis (s.eight_le_B hd) h.2.2.1 h.2.2.2 h'.2.2.1 h'.2.2.2)

/-- The mask at a specific board point is a test of the actual fine pixel. -/
theorem mask_queries (s : Scale d) (hd : 5 ≤ d) (p : Site) (q : Fin 4) (i j : Fin 3)
    (w : Fin 4 → ℤ) (hw : (w q : ZMod d) = label d p) (c : Crop) :
    let z := label d (cornerSite s.B p q i j)
    let query := fun m => site (mask c (profile d w) m) (gridX q i) (gridY q j)
    (query .zero ↔ c q = true ∧ z = 0) ∧
    (query .plus ↔ c q = true ∧ z = 1) ∧
    (query .minus ↔ c q = true ∧ z = -1) := by
  obtain ⟨h0,h1,hn,_⟩ := query_tests s hd p q i j w hw
  simp only [site_mask, h0, h1, hn, and_self]

#print axioms mask_queries
#print axioms inside_around_attachment
#print axioms unique_vertex

#print axioms signed_query
#print axioms query_tests
#print axioms patch_coordinates

end XorDiamonds.Patch



