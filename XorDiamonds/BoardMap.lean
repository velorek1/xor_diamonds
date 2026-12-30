import XorDiamonds.NoMerger
import XorDiamonds.BaseTransfer
import XorDiamonds.Rim

/-! Physical and board coordinates for individual event witnesses.
A signed or occupied bit forces a retained tile. This is needed at the outer
crop, where truncated natural subtraction need not be invertible. -/
namespace XorDiamonds.Patch

variable {d : ℕ} {R : Rect} {C F : Finset Site} {v z a b : Site}

theorem grid_signed (s : Scale d) (hd : 5 ≤ d) {m : Mark} (ha : OnBoard a)
    (hm : site (mask (retained R v) (profile d (windowAt v)) m) a.1 a.2) :
    world s.B v a ∈ (s.fine R).sites ∧ InPatch s.B v (world s.B v a) ∧
      loc s.B v (world s.B v a) = a := by
  obtain ⟨q,i,j,rfl⟩ := enumerate_grid ha
  have hr := (site_mask _ _ _ q i j).mp hm
  obtain ⟨hp,he⟩ := (retained_iff _ _ _).mp hr.1
  have hw := corner_eq s hd (incident v q) q i j
  have hh := corner_in_patch s hd (incident v q) q i j
  have hl := loc_corner s hd (incident v q) q i j
  rw [he] at hw hh hl
  rw [hw]
  exact ⟨s.tile_inside hp (in_tile s hd q i j),hh,hl⟩

theorem grid_marked (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F)
    (hv : Seed C v) (ha : OnBoard a) (hm : Marked d R v a) :
    world s.B v a ∈ F ∧ InPatch s.B v (world s.B v a) ∧ loc s.B v (world s.B v a) = a := by
  refine ⟨marked_mem s hd ho hc hf hs hv ha hm,?_⟩
  obtain ⟨q,i,j,rfl⟩ := enumerate_grid ha
  obtain ⟨_,he⟩ := (retained_iff _ _ _).mp (occupied_retained hm)
  have hw := corner_eq s hd (incident v q) q i j
  have hh := corner_in_patch s hd (incident v q) q i j
  have hl := loc_corner s hd (incident v q) q i j
  rw [he] at hw hh hl
  rw [hw]
  exact ⟨hh,hl⟩

theorem signed_iff (s : Scale d) (hd : 5 ≤ d)
    (hz : z ∈ (s.fine R).sites) (hp : InPatch s.B v z) :
    (site (mask (retained R v) (profile d (windowAt v)) .plus)
        (loc s.B v z).1 (loc s.B v z).2 ↔ label d z = 1) ∧
    (site (mask (retained R v) (profile d (windowAt v)) .minus)
        (loc s.B v z).1 (loc s.B v z).2 ↔ label d z = -1) := by
  obtain ⟨p,hp',q,rfl,i,j,rfl⟩ := decode_site s hd hz hp
  have h := mask_queries s hd _ q i j _ (label_at (d := d) (vertex p q) q) (retained R (vertex p q))
  rw [loc_corner s hd]
  rw [incident_vertex,retained_vertex hp' q] at h
  simpa only [true_and] using h.2

theorem loc_side {b : ℕ} {p q : Site} (ha : InPatch b v p) (hb : InPatch b v q) :
    Side (loc b v p) (loc b v q) ↔ Side p q := by
  have e := coords ha
  have e' := coords hb
  unfold Side Nat.dist
  omega

end XorDiamonds.Patch
