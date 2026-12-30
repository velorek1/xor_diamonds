import XorDiamonds.Ownership

namespace XorDiamonds.Patch

variable {d : ℕ} {R : Rect} {C F : Finset Site} {p v z w u : Site}

def loc (b : ℕ) (v z : Site) : Site := (z.1 + 4 - b*v.1, z.2 + 4 - b*v.2)
def world (b : ℕ) (v a : Site) : Site := (b*v.1 + a.1 - 4, b*v.2 + a.2 - 4)
def Frame (a : Site) : Prop := 1 ≤ a.1 ∧ a.1 ≤ 6 ∧ 1 ≤ a.2 ∧ a.2 ≤ 6

theorem coords {b : ℕ} (h : InPatch b v z) :
    z.1 + 4 = b*v.1 + (loc b v z).1 ∧ z.2 + 4 = b*v.2 + (loc b v z).2 := by
  unfold InPatch at h
  simp only [loc]
  omega

theorem in_frame {b : ℕ} (h : InPatch b v z) : Frame (loc b v z) := by
  unfold InPatch at h
  simp only [Frame,loc]; omega

theorem from_loc {b : ℕ} (h : InPatch b v z) : world b v (loc b v z) = z := by
  have he := coords h
  simp only [world, Prod.ext_iff]; omega

theorem enumerate_grid {a : Site} (h : Frame a) :
    ∃ q : Fin 4, ∃ i j : Fin 3, (gridX q i, gridY q j) = a := by
  have e : ∀ x y : Fin 6, ∃ q : Fin 4, ∃ i j : Fin 3,
      (gridX q i,gridY q j) = (x.val+1,y.val+1) := by decide +kernel
  obtain ⟨hl,hr,ht,hb⟩ := h
  simpa only [Nat.sub_add_cancel hl, Nat.sub_add_cancel ht] using
    e ⟨a.1-1,by omega⟩ ⟨a.2-1,by omega⟩

theorem loc_corner (s : Scale d) (hd : 5 ≤ d) (p : Site) (q : Fin 4) (i j : Fin 3) :
    loc s.B (vertex p q) (cornerSite s.B p q i j) = (gridX q i, gridY q j) := by
  have h := board_coordinates s hd p q i j
  simp only [loc, Prod.ext_iff]
  dsimp only at h
  omega

theorem corner_eq (s : Scale d) (hd : 5 ≤ d) (p : Site) (q : Fin 4) (i j : Fin 3) :
    world s.B (vertex p q) (gridX q i, gridY q j) = cornerSite s.B p q i j := by
  rw [← loc_corner s hd]
  exact from_loc (corner_in_patch s hd p q i j)

theorem decode_site (s : Scale d) (hd : 5 ≤ d) (hm : z ∈ (s.fine R).sites)
    (h : InPatch s.B v z) :
    ∃ p ∈ R.sites, ∃ q : Fin 4, vertex p q = v ∧ ∃ i j : Fin 3, cornerSite s.B p q i j = z := by
  obtain ⟨p,hp,u,hu,rfl⟩ := s.split_site hm
  obtain ⟨q,hv,i,j,rfl⟩ := decode_patch s hd hu h
  exact ⟨p,hp,q,hv,i,j,rfl⟩

theorem label_at (v : Site) (q : Fin 4) :
    (windowAt v q : ZMod d) = label d (incident v q) := by simp [windowAt,label]

theorem zero_seed (hd : 5 ≤ d) (R : Rect) (v : Site) (q : Fin 4) :
    zeroAt (retained R v) (profile d (windowAt v)) q = true ↔
      Live d R (incident v q) ∧ vertex (incident v q) q = v := by
  rw [zero_iff hd,retained_iff]
  unfold Live
  tauto

theorem X_offset (s : Scale d) (hd : 5 ≤ d) (q : Fin 4) (i j : Fin 3) :
    s.OnX (tileOffset s.B q i j) ↔ i = j := by
  have := s.eight_le_B hd
  fin_cases q <;> simp [Scale.OnX,tileOffset,Fin.ext_iff] <;> omega

theorem grid_live (s : Scale d) (hd : 5 ≤ d) (R : Rect) (v : Site)
    (a : Site) (ha : Frame a)
    (hm : site (mask (retained R v) (profile d (windowAt v)) .zero) a.1 a.2) :
    Live d (s.fine R) (world s.B v a) ∧ InPatch s.B v (world s.B v a) ∧
    loc s.B v (world s.B v a) = a := by
  obtain ⟨q,i,j,rfl⟩ := enumerate_grid ha
  obtain ⟨he,hz⟩ := (rectangle_mask_zero s hd R v q i j).mp hm
  have hw := corner_eq s hd (incident v q) q i j
  have hp := corner_in_patch s hd (incident v q) q i j
  have hl := loc_corner s hd (incident v q) q i j
  rw [he] at hw hp hl
  rw [hw]
  exact ⟨hz,hp,hl⟩

theorem occupied_retained {c : Crop} {t : Profile} {q : Fin 4} {i j : Fin 3}
    (h : site (occupied c t) (gridX q i) (gridY q j)) : c q = true := by
  rcases (site_occupied _ _ _ _ _).mp h with h | h <;>
    simp only [zeroAt, active, Bool.and_eq_true] at h <;> tauto

theorem live_query (s : Scale d) (hd : 5 ≤ d) (h : InPatch s.B v z)
    (hz : Live d (s.fine R) z) :
    site (mask (retained R v) (profile d (windowAt v)) .zero)
      (loc s.B v z).1 (loc s.B v z).2 := by
  obtain ⟨p,hp,q,rfl,i,j,rfl⟩ := decode_site s hd hz.1 h
  rw [loc_corner s hd, rectangle_mask_zero s hd, incident_vertex]
  exact ⟨rfl,hz⟩

theorem grow_step (s : Scale d) (hd : 5 ≤ d)
    (hz : InPatch s.B v z) (hw : InPatch s.B v w) (ha : Adj z w)
    (hl : Live d (s.fine R) w)
    (h : Reach (retained R v) (profile d (windowAt v)) (loc s.B v z).1 (loc s.B v z).2) :
    Reach (retained R v) (profile d (windowAt v)) (loc s.B v w).1 (loc s.B v w).2 := by
  obtain ⟨_, hx,hy⟩ := ha
  have h1 := coords hz
  have h2 := coords hw
  obtain ⟨hx',_,hy',_⟩ := in_frame hw
  unfold Nat.dist at hx hy
  exact .step h (live_query s hd hw hl) hx' hy' (by omega) (by omega) (by omega) (by omega)

end XorDiamonds.Patch
