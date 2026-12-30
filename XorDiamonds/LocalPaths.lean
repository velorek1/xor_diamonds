import XorDiamonds.PatchTransfer

namespace XorDiamonds.Patch

variable {d : ℕ} {R : Rect} {C F : Finset Site} {p v z w u : Site}

def Marked (d : ℕ) (R : Rect) (v a : Site) : Prop :=
  site (occupied (retained R v) (profile d (windowAt v))) a.1 a.2

def Flood (d : ℕ) (R : Rect) (v a : Site) : Prop :=
  Reach (retained R v) (profile d (windowAt v)) a.1 a.2

theorem Seed.present (hc : Component d R C) (h : Seed C v) :
    ∃ q, retained R v q = true := by
  obtain ⟨p,hp,q,rfl⟩ := h
  exact ⟨q, retained_vertex (hc.live _ hp).1 q⟩

theorem marked_iff (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C) (hs : Seed C v)
    {a : Site} (ha : Frame a) : Marked d R v a ↔ Flood d R v a :=
  reachable_iff (rectangle_check hd ho R v (hs.present hc)) _ _ ha.1 ha.2.1 ha.2.2.1 ha.2.2.2

private theorem dot_grid : ∀ q : Fin 4, ∀ x y : Fin 8, site (dot q 0 0) x.val y.val →
    x.val = gridX q 0 ∧ y.val = gridY q 0 := by unfold site; decide +kernel

private theorem layer_range : ∀ q k : Fin 4, ∀ x y : Fin 8, site (layer q k) x.val y.val →
    Frame (x.val,y.val) := by
  unfold Frame site
  decide +kernel

theorem mask_frame {c : Crop} {t : Profile} {m : Mark} {x y : ℕ} (hx : x < 8) (hy : y < 8)
    (h : site (mask c t m) x y) : Frame (x,y) := by
  obtain ⟨q,hq⟩ := (site_union _ _ _).mp h
  split at hq
  · obtain ⟨k,hk⟩ := (site_union _ _ _).mp hq
    split at hk
    · exact layer_range q k ⟨x,hx⟩ ⟨y,hy⟩ hk
    · simp [site] at hk
  · simp [site] at hq

theorem seed_bounds {c : Crop} {t : Profile} {x y : ℕ} (h : site (seeds c t) x y) :
    8*y+x ≤ 36 := by
  obtain ⟨q,hq⟩ := (site_union _ _ _).mp h
  split at hq
  · unfold site dot at hq
    rw [Nat.testBit_two_pow] at hq
    fin_cases q <;> simp at hq <;> omega
  · simp [site] at hq

theorem seed_mem (s : Scale d) (hd : 5 ≤ d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F)
    (hv : Seed C v) {x y : ℕ} (hx : x < 8)
    (h : site (seeds (retained R v) (profile d (windowAt v))) x y) :
    Frame (x,y) ∧ world s.B v (x,y) ∈ F := by
  have hy : y < 8 := by have := seed_bounds h; omega
  obtain ⟨q,hq⟩ := (site_union _ _ _).mp h
  split at hq
  · rename_i h0
    obtain ⟨hl,he⟩ := (zero_seed hd R v q).mp h0
    have hm := seed_close hc hv hl q he
    obtain ⟨ex,ey⟩ := dot_grid q ⟨x,hx⟩ ⟨y,hy⟩ hq
    change x = _ at ex
    change y = _ at ey
    subst x y
    have hw := corner_eq s hd (incident v q) q 0 0
    rw [he] at hw
    rw [hw]
    exact ⟨grid_bounds q 0 0,s.contains_X hf hl (hs _ hm)
      (s.mem_pixels.mpr ⟨in_tile s hd q 0 0,(X_offset s hd q 0 0).mpr rfl⟩)⟩
  · simp [site] at hq

theorem one_growth (s : Scale d) (hd : 5 ≤ d) (hf : Component d (s.fine R) F)
    (v : Site) {x y : ℕ} (ht : Frame (x,y)) (a : ℕ)
    (ha : site (grow (mask (retained R v) (profile d (windowAt v)) .zero) a) x y)
    (ih : ∀ i j : ℕ, i < 8 → j < 8 → site a i j → world s.B v (i,j) ∈ F) :
    world s.B v (x,y) ∈ F := by
  obtain ⟨hl,j,hjy,hyj,i,hix,hxi,hi⟩ := (grow_spec _ _ _ _ ht.1 ht.2.2.1).mp ha
  have hw := (grid_live s hd R v (x,y) ht hl).1
  obtain ⟨_,hx,_,hy⟩ := ht
  have hm := ih i j (by omega) (by omega) hi
  by_cases he : world s.B v (i,j) = world s.B v (x,y)
  · exact he ▸ hm
  exact hf.closed _ hm _ ⟨he,by simp only [world,Nat.dist]; omega,
    by simp only [world,Nat.dist]; omega⟩ hw

/-- Two certified rounds give actual paths from the inherited X pixels. -/
theorem marked_mem (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F)
    (hv : Seed C v) {a : Site} (ha : Frame a) (hm : Marked d R v a) :
    world s.B v a ∈ F := by
  have h := rectangle_check hd ho R v (hv.present hc)
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  unfold Marked at hm
  rw [← h.1.1.1.1] at hm
  refine one_growth s hd hf v ha _ hm ?_
  intro i j hi hj hg
  have hz : site (mask (retained R v) (profile d (windowAt v)) .zero) i j := by
    simp only [site,grow,Nat.testBit_and,Bool.and_eq_true] at hg
    exact hg.1
  refine one_growth s hd hf v (mask_frame hi hj hz) _ hg ?_
  exact fun _ _ hi' _ h' => (seed_mem s hd hc hf hs hv hi' h').2

end XorDiamonds.Patch
