import XorDiamonds.SingleTile

/-! No external contact can affect an isolated coarse singleton with zero
contact count, even in a crop containing other components. -/

namespace XorDiamonds.Scale

variable {d : ℕ} {R : Rect} {p q r u v : Site}

theorem split_site (s : Scale d) {a : Site} (ha : a ∈ (s.fine R).sites) :
    ∃ p ∈ R.sites, ∃ u, s.InTile u ∧ s.tile p u = a := by
  let p : Site := (a.1 / s.B, a.2 / s.B)
  let u : Site := (a.1 % s.B, a.2 % s.B)
  have he : s.tile p u = a := Prod.ext (Nat.div_add_mod _ _) (Nat.div_add_mod _ _)
  refine ⟨p, ?_, u, ⟨Nat.mod_lt _ s.positive,Nat.mod_lt _ s.positive⟩, he⟩
  simp only [Rect.sites, Finset.mem_product, Finset.mem_Ico, fine, Rect.enlarge] at ha ⊢
  simp only [p, Nat.le_div_iff_mul_le s.positive, Nat.div_lt_iff_lt_mul s.positive]
  simpa only [Nat.mul_comm s.B] using ha

theorem corner_residue (s : Scale d) (hd : 5 ≤ d) {x y : ℕ} (h : x < s.B) (k : y < s.B)
    (hx : x = 0 ∨ x = s.B-1) (hy : y ≤ 1 ∨ s.B-2 ≤ y) :
    label d (x,y) = 0 ∨ Contact d (x,y) := by
  have hh := s.eight_le_B hd
  have h0 : label d (0,y) = 0 ∨ Contact d (0,y) := by
    rcases (show y = 0 ∨ y = 1 ∨ y = s.B-1 ∨ y = s.B-1-1 by omega) with
      he | he | he | he
    · subst y
      left
      simp [label]
    · subst y
      right
      left
      simp [label]
    · left
      exact s.live_X ⟨by omega,k⟩ (Or.inr (by simp [he]))
    · right
      right
      rw [label_swap, he, s.reflected_label (by omega) (by omega)]
      simp [label]
  rcases hx with hx | hx
  · subst x
    exact h0
  · have h1 := s.reflected_label (u := 0) (v := y) (by omega) k
    simp only [Nat.sub_zero, ← hx] at h1
    unfold Contact at *
    rw [h1]
    simp only [neg_eq_iff_eq_neg, neg_neg, neg_zero]
    exact h0.imp_right Or.symm

private theorem close_coord {B a b i j : ℕ} (hi : i < B) (hj : j < B)
    (h : Nat.dist (B*a+i) (B*b+j) ≤ 1) :
    (a = b ∧ Nat.dist i j ≤ 1) ∨
    (a+1 = b ∧ i = B-1 ∧ j = 0) ∨ (b+1 = a ∧ i = 0 ∧ j = B-1) := by
  unfold Nat.dist at *
  rcases lt_trichotomy a b with hl | he | hg
  · have h1 := Nat.mul_le_mul_left B (show a+1 ≤ b by omega)
    rw [Nat.mul_succ] at h1
    have h2 : b ≤ a+1 := by
      by_contra hn
      have hh := Nat.mul_le_mul_left B (show a+1+1 ≤ b by omega)
      rw [Nat.mul_succ, Nat.mul_succ] at hh
      omega
    omega
  · subst b
    omega
  · have h1 := Nat.mul_le_mul_left B (show b+1 ≤ a by omega)
    rw [Nat.mul_succ] at h1
    have h2 : a ≤ b+1 := by
      by_contra hn
      have hh := Nat.mul_le_mul_left B (show b+1+1 ≤ a by omega)
      rw [Nat.mul_succ, Nat.mul_succ] at hh
      omega
    omega


private theorem dist_bound {B a b i j : ℕ} (hi : i < B) (hj : j < B)
    (h : Nat.dist (B*a+i) (B*b+j) ≤ 1) :
    Nat.dist a b ≤ Nat.dist (B*a+i) (B*b+j) ∧
    (Nat.dist (B*a+i) (B*b+j) = 0 → i = j) := by
  rcases close_coord hi hj h with ⟨he,_⟩ | ⟨he,_,_⟩ | ⟨he,_,_⟩
  · rw [he]; unfold Nat.dist; omega
  · rw [← he, Nat.mul_succ]; unfold Nat.dist; omega
  · rw [← he, Nat.mul_succ]; unfold Nat.dist; omega

/-- A cross-tile step from the X sees a corner or a one-bit offset.
A diagonal crossing or an orthogonal step lands exactly on a corner. -/
theorem seam (s : Scale d) (hd : 5 ≤ d) (hu : s.InTile u) (hx : s.OnX u)
    (hv : s.InTile v) (hne : p ≠ r) (ha : Adj (s.tile p u) (s.tile r v)) :
    Adj p r ∧
      (label d v = 0 ∨ (Side p r ∧ Contact d v)) ∧
      (Side (s.tile p u) (s.tile r v) → Side p r ∧ label d v = 0) := by
  obtain ⟨hu₁,hu₂⟩ := hu
  obtain ⟨hv₁,hv₂⟩ := hv
  obtain ⟨_,ha₁,ha₂⟩ := ha
  have hh := s.eight_le_B hd
  have h₁ := close_coord hu₁ hv₁ ha₁
  have h₂ := close_coord hu₂ hv₂ ha₂
  rw [OnX] at hx
  rw [Ne, Prod.ext_iff] at hne
  have hc : Adj p r :=
    ⟨fun h => hne (Prod.ext_iff.mp h),by unfold Nat.dist at *; omega,
      by unfold Nat.dist at *; omega⟩
  refine ⟨hc, ?_, ?_⟩
  · have hs : s.OnX v ∨ (Side p r ∧
        ((v.1 = 0 ∨ v.1 = s.B-1) ∧ (v.2 ≤ 1 ∨ s.B-2 ≤ v.2) ∨
         (v.2 = 0 ∨ v.2 = s.B-1) ∧ (v.1 ≤ 1 ∨ s.B-2 ≤ v.1))) := by
      unfold Side OnX
      unfold Nat.dist at h₁ h₂ ⊢
      omega
    rcases hs with h | ⟨hs,h | h⟩
    · exact Or.inl (s.live_X ⟨hv₁,hv₂⟩ h)
    · exact (s.corner_residue hd hv₁ hv₂ h.1 h.2).imp_right (fun hc => ⟨hs,hc⟩)
    · rcases s.corner_residue hd hv₂ hv₁ h.1 h.2 with he | he
      · exact Or.inl ((label_swap _ _).trans he)
      · exact Or.inr ⟨hs,(contact_swap _ _).mpr he⟩
  · intro hs
    obtain ⟨hb₁,he₁⟩ := dist_bound hu₁ hv₁ ha₁
    obtain ⟨hb₂,he₂⟩ := dist_bound hu₂ hv₂ ha₂
    have hside : Side p r := by
      unfold Side at hs ⊢
      have hh' : Nat.dist p.1 r.1 + Nat.dist p.2 r.2 ≠ 0 := by
        unfold Nat.dist
        omega
      exact Nat.le_antisymm (le_trans (Nat.add_le_add hb₁ hb₂) hs.le) (Nat.one_le_iff_ne_zero.mpr hh')
    refine ⟨hside, s.live_X ⟨hv₁,hv₂⟩ ?_⟩
    unfold OnX
    unfold Side at hs
    rcases (show Nat.dist (s.tile p u).1 (s.tile r v).1 = 0 ∨
      Nat.dist (s.tile p u).2 (s.tile r v).2 = 0 by omega) with he | he
    · have he' := he₁ he
      unfold Nat.dist at h₁ h₂ hb₁ he
      omega
    · have he' := he₂ he
      unfold Nat.dist at h₁ h₂ hb₂ he
      omega

theorem tile_subset (s : Scale d) (hp : p ∈ R.sites) :
    (s.fine (pointRect p)).sites ⊆ (s.fine R).sites := by
  intro q hq
  obtain ⟨u,hu,rfl⟩ := (s.tile_range p q).mp hq
  exact s.tile_inside hp (s.mem_tileRect.mp hu)

theorem special_inside {A : Rect} {C : Finset Site} (hC : C ⊆ A.sites)
    (hs : Special d C q) : InsideSquare A q := by
  unfold Special at hs
  unfold InsideSquare
  rcases hs with ⟨ha,he,_,_⟩ | ⟨hb,hc,_,_⟩
  · have h₁ := hC ha
    have h₂ := hC he
    simp only [Rect.sites, Finset.mem_product, Finset.mem_Ico] at h₁ h₂ ⊢
    omega
  · have h₁ := hC hb
    have h₂ := hC hc
    simp only [Rect.sites, Finset.mem_product, Finset.mem_Ico] at h₁ h₂ ⊢
    omega

theorem internal_squares {A T : Rect} {C : Finset Site}
    (hC : C ⊆ T.sites) (ht : T.sites ⊆ A.sites) :
    squares d A C = squares d T C := by
  classical
  ext q
  simp only [squares, Finset.mem_filter]
  constructor
  · rintro ⟨_,_,hs⟩
    have h := special_inside hC hs
    exact ⟨h.1,h,hs⟩
  · rintro ⟨_,_,hs⟩
    have h := special_inside (Finset.Subset.trans hC ht) hs
    exact ⟨h.1,h,hs⟩

theorem pixels_in_tile (s : Scale d) (p : Site) :
    s.pixels.image (s.tile p) ⊆ (s.fine (pointRect p)).sites := by
  intro q hq
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hq
  exact (s.tile_mem_iff p u).mpr (s.mem_tileRect.mpr (s.mem_pixels.mp hu).1)

/-- At zero contact count, no live pixel or counted side edge can cross
the boundary of this component's tile. -/
theorem no_exit (s : Scale d) (hd : 5 ≤ d) (hc : Component d R {p})
    (hz : (edges d R {p}).card = 0)
    (hu : u ∈ s.pixels) (hq : q ∈ (s.fine R).sites) (ha : Adj (s.tile p u) q)
    (he : label d q = 0 ∨ (Side (s.tile p u) q ∧ Contact d q)) :
    q ∈ (s.fine (pointRect p)).sites := by
  classical
  obtain ⟨r, hr, v, hv, rfl⟩ := s.split_site hq
  by_cases hpr : p = r
  · subst r
    exact (s.tile_mem_iff p v).mpr (s.mem_tileRect.mpr hv)
  have he₀ : label d r ≠ 0 := by
    intro h
    have hh := s.seam hd (s.mem_pixels.mp hu).1 (s.mem_pixels.mp hu).2 hv hpr ha
    have hm := hc.closed p (by simp) r hh.1 ⟨hr,h⟩
    exact hpr (Finset.mem_singleton.mp hm).symm
  have he₁ : Side p r → ¬Contact d r := by
    intro hs hl
    have hm : (p,r) ∈ edges d R {p} :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simp,hr⟩,hs,hl⟩
    rw [Finset.card_eq_zero.mp hz] at hm
    exact Finset.notMem_empty _ hm
  obtain ⟨_,hl,hs⟩ := s.seam hd (s.mem_pixels.mp hu).1 (s.mem_pixels.mp hu).2 hv hpr ha
  have ht : label d (s.tile r v) = label d r + label d v := s.tile_label _ _ _ _ hv.1 hv.2
  exfalso
  rcases he with he | ⟨hh,he⟩
  · rw [ht] at he
    rcases hl with h | ⟨h,hc'⟩
    · rw [h,add_zero] at he
      exact he₀ he
    · apply he₁ h
      rw [Contact, eq_neg_of_add_eq_zero_left he]
      unfold Contact at hc'
      rcases hc' with he' | he' <;> simp [he']
  · apply he₁ (hs hh).1
    rw [Contact, ht, (hs hh).2, add_zero] at he
    exact he

end XorDiamonds.Scale
