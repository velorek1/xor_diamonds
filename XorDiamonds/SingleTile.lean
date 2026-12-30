import XorDiamonds.Connectivity

/-! The full law on all translated one-site input rectangles, as well as a
translation lemma for the three counts on arbitrary subsets of a zero tile. -/

namespace XorDiamonds

def pointRect (p : Site) : Rect where
  left := p.1
  top := p.2
  right := p.1 + 1
  bottom := p.2 + 1
  width_pos := by omega
  height_pos := by omega

@[simp] theorem pointRect_sites (p : Site) : (pointRect p).sites = {p} := by
  ext q
  simp only [pointRect, Rect.sites, Finset.mem_product, Finset.mem_Ico,
    Finset.mem_singleton, Prod.ext_iff]
  omega

theorem pointRect_counts (d : ℕ) (p : Site) : counts d (pointRect p) {p} = ⟨1,0,0⟩ := by
  classical
  have he : edges d (pointRect p) {p} = ∅ := by
    ext z
    rcases z with ⟨a,b⟩
    simp only [edges, Finset.mem_filter, Finset.mem_product, pointRect_sites,
      Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨⟨rfl,rfl⟩,hs,_⟩
    simp [Side] at hs
  have hs : squares d (pointRect p) {p} = ∅ := by
    ext z
    simp only [squares, Finset.mem_filter, InsideSquare, pointRect_sites,
      Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl,⟨_,h,_⟩,_⟩
    have hh := congrArg Prod.fst h
    simp at hh
  simp [counts,he,hs]

namespace Scale
variable {d : ℕ} {R : Rect} {p u v : Site} {C : Finset Site}

theorem tile_injective (s : Scale d) (p : Site) : Function.Injective (s.tile p) := by
  intro u v h
  simpa [tile,Prod.ext_iff] using h

theorem tile_range (s : Scale d) (p q : Site) :
    q ∈ (s.fine (pointRect p)).sites ↔ ∃ u ∈ s.tileRect.sites, s.tile p u = q := by
  simp only [fine, Rect.enlarge, pointRect, Rect.sites, tileRect, Finset.mem_product,
    Finset.mem_Ico, Nat.mul_succ, tile, Prod.ext_iff]
  constructor
  · intro h
    exact ⟨(q.1 - s.B*p.1, q.2 - s.B*p.2), by dsimp; omega, by dsimp; omega⟩
  · rintro ⟨u,hu,he⟩
    omega

theorem tile_mem_iff (s : Scale d) (p u : Site) :
    s.tile p u ∈ (s.fine (pointRect p)).sites ↔ u ∈ s.tileRect.sites := by
  rw [s.tile_range]
  simp [(s.tile_injective p).eq_iff]

theorem tile_residue (s : Scale d) (hp : label d p = 0) (hu : u ∈ s.tileRect.sites) :
    label d (s.tile p u) = label d u := by
  rw [s.mem_tileRect] at hu
  unfold label tile
  rw [s.tile_label _ _ _ _ hu.1 hu.2]
  unfold label at hp
  rw [hp, zero_add]

theorem tile_adj (s : Scale d) (p u v : Site) :
    Adj (s.tile p u) (s.tile p v) ↔ Adj u v := by
  rw [Adj, Adj, Ne, Ne, (s.tile_injective p).eq_iff]
  simp only [tile, Nat.dist, Nat.add_sub_add_left]

theorem tile_side (s : Scale d) (p u v : Site) :
    Side (s.tile p u) (s.tile p v) ↔ Side u v := by
  simp only [Side, tile, Nat.dist]
  omega

theorem tile_inside_square (s : Scale d) (p u : Site) :
    InsideSquare (s.fine (pointRect p)) (s.tile p u) ↔ InsideSquare s.tileRect u := by
  unfold InsideSquare
  simp only [← s.tile_mem_iff p, tile, Nat.add_assoc]

theorem tile_special (s : Scale d) (hp : label d p = 0) (hu : InsideSquare s.tileRect u) :
    Special d (C.image (s.tile p)) (s.tile p u) ↔ Special d C u := by
  obtain ⟨ha,hb,hc,he⟩ := hu
  have hm : ∀ v, s.tile p v ∈ C.image (s.tile p) ↔ v ∈ C :=
    fun v => by simp [(s.tile_injective p).eq_iff]
  have heq₁ : ((s.tile p u).1 + 1, (s.tile p u).2) = s.tile p (u.1+1,u.2) := by
    simp [tile, Nat.add_assoc]
  have heq₂ : ((s.tile p u).1, (s.tile p u).2 + 1) = s.tile p (u.1,u.2+1) := by
    simp [tile, Nat.add_assoc]
  have heq₃ : ((s.tile p u).1 + 1, (s.tile p u).2+1) = s.tile p (u.1+1,u.2+1) := by
    simp [tile, Nat.add_assoc]
  simp only [Special, heq₁, heq₂, heq₃, hm, s.tile_residue hp ha, s.tile_residue hp hb,
    s.tile_residue hp hc, s.tile_residue hp he]

theorem tile_edges (s : Scale d) (hp : label d p = 0) :
    edges d (s.fine (pointRect p)) (C.image (s.tile p)) =
    (edges d s.tileRect C).image (Prod.map (s.tile p) (s.tile p)) := by
  classical
  ext z
  rcases z with ⟨a,b⟩
  simp only [edges, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨u,hu,rfl⟩,hb⟩,hs,hc⟩
    obtain ⟨v,hv,rfl⟩ := (s.tile_range p b).mp hb
    rw [s.tile_side] at hs
    rw [Contact, s.tile_residue hp hv] at hc
    exact ⟨(u,v),⟨⟨hu,hv⟩,hs,hc⟩,rfl⟩
  · rintro ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hs,hc⟩,he⟩
    change (s.tile p u, s.tile p v) = (a,b) at he
    injection he with ha hb
    subst a b
    exact ⟨⟨⟨u,hu,rfl⟩,(s.tile_mem_iff p v).mpr hv⟩,
      (s.tile_side p u v).mpr hs, by rw [Contact, s.tile_residue hp hv]; exact hc⟩

theorem tile_squares (s : Scale d) (hp : label d p = 0) :
    squares d (s.fine (pointRect p)) (C.image (s.tile p)) =
    (squares d s.tileRect C).image (s.tile p) := by
  classical
  ext q
  simp only [squares, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hq, hi, hs⟩
    obtain ⟨u,hu,rfl⟩ := (s.tile_range p q).mp hq
    rw [s.tile_inside_square] at hi
    exact ⟨u,⟨hu,hi,(s.tile_special hp hi).mp hs⟩,rfl⟩
  · rintro ⟨u,⟨hu, hi, hs⟩,rfl⟩
    exact ⟨(s.tile_mem_iff p u).mpr hu,(s.tile_inside_square p u).mpr hi,
      (s.tile_special hp hi).mpr hs⟩

/-- Translation of *any* local set in a zero tile preserves all three counts. -/
theorem tile_counts (s : Scale d) (hp : label d p = 0) (C : Finset Site) :
    counts d (s.fine (pointRect p)) (C.image (s.tile p)) = counts d s.tileRect C := by
  have hinj : Function.Injective (Prod.map (s.tile p) (s.tile p)) := by
    intro a b h
    exact Prod.ext (s.tile_injective p (congrArg Prod.fst h))
      (s.tile_injective p (congrArg Prod.snd h))
  unfold counts
  rw [s.tile_edges hp, s.tile_squares hp, Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ (s.tile_injective p),
    Finset.card_image_of_injective _ (s.tile_injective p)]

theorem tile_walk (s : Scale d) (p : Site) (h : Walk C u v) :
    Walk (C.image (s.tile p)) (s.tile p u) (s.tile p v) := by
  induction h with
  | start h => exact .start (Finset.mem_image_of_mem _ h)
  | step _ ha hm ih =>
    exact .step ih ((s.tile_adj p _ _).mpr ha) (Finset.mem_image_of_mem _ hm)

/-- In an arbitrary translated one-site rectangle, the inherited component is
the translated X, even if the fine rectangle contains other live pixels. -/
theorem tile_component (s : Scale d) (ho : Odd d) (hp : label d p = 0) :
    Component d (s.fine (pointRect p)) (s.pixels.image (s.tile p)) := by
  have h0 : (0,0) ∈ s.pixels := s.mem_pixels.mpr ⟨⟨s.positive,s.positive⟩,Or.inl rfl⟩
  have hp' : Live d (pointRect p) p := ⟨by simp, hp⟩
  constructor
  · exact ⟨_, Finset.mem_image_of_mem (s.tile p) h0⟩
  · intro q hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hq
    exact s.tile_live hp' (s.mem_pixels.mp hu).1 (s.mem_pixels.mp hu).2
  · intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    exact s.tile_walk p (s.pixels_connected _ hu _ hv)
  · intro a ha b hab hb
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := (s.tile_range p b).mp hb.1
    have hl := (s.tile_residue hp hv).symm.trans hb.2
    have ht := s.mem_tileRect.mp hv
    have hx := s.isolated ho (s.mem_pixels.mp hu).2 ht ((s.tile_adj p _ _).mp hab) hl
    exact Finset.mem_image_of_mem _ (s.mem_pixels.mpr ⟨ht,hx⟩)


/-- All translated singleton crops, with arbitrary absolute coordinates. -/
theorem point_substitution (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hp : label d p = 0) :
    ∃ F, Component d (s.fine (pointRect p)) F ∧
      (∀ q ∈ (pointRect p).sites, sample s.B q ∈ F ↔ q ∈ ({p} : Finset Site)) ∧
      counts d (s.fine (pointRect p)) F = update s.B (counts d (pointRect p) {p}) := by
  refine ⟨s.pixels.image (s.tile p),s.tile_component ho hp,?_,?_⟩
  · intro q hq
    rw [pointRect_sites, Finset.mem_singleton] at hq
    subst q
    have h0 : (0,0) ∈ s.pixels := s.mem_pixels.mpr ⟨⟨s.positive,s.positive⟩,Or.inl rfl⟩
    exact iff_of_true (by simpa [tile, sample] using Finset.mem_image_of_mem (s.tile p) h0)
      (Finset.mem_singleton_self _)
  · rw [s.tile_counts hp, s.isolated_counts hd ho, pointRect_counts]
    simp [update]

/-- Every rectangle whose site set is a singleton has the same boundaries as
the corresponding unit crop. -/
theorem eq_pointRect (hR : R.sites = {p}) : R = pointRect p := by
  have hw := R.width_pos
  have hh := R.height_pos
  have h₁ : (R.left,R.top) ∈ R.sites := by simp [Rect.sites,hw,hh]
  have h₂ : (R.right-1,R.bottom-1) ∈ R.sites := by
    simp only [Rect.sites, Finset.mem_product, Finset.mem_Ico]
    omega
  rw [hR, Finset.mem_singleton, Prod.ext_iff] at h₁ h₂
  rcases R with ⟨l,t,r,b,hw,hh⟩
  simp only at h₁ h₂
  have hl : l = p.1 := h₁.1
  have ht : t = p.2 := h₁.2
  have hr : r = p.1 + 1 := by omega
  have hb : b = p.2 + 1 := by omega
  subst l t r b
  rfl

/-- Component substitution for all one-site rectangles, in component form. -/
theorem singleton_substitution (s : Scale d) (hd : 5 ≤ d) (ho : Odd d)
    (hR : R.sites.card = 1) (hC : Component d R C) :
    ∃ F, Component d (s.fine R) F ∧
      (∀ q ∈ R.sites, sample s.B q ∈ F ↔ q ∈ C) ∧
      counts d (s.fine R) F = update s.B (counts d R C) := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hR
  obtain ⟨q,hq⟩ := hC.nonempty
  have hl := hC.live q hq
  have hqp : q = p := Finset.mem_singleton.mp (hp ▸ hl.1)
  subst q
  have he : C = {p} := by
    ext x
    constructor
    · intro hx
      rw [← hp]
      exact (hC.live x hx).1
    · intro hx
      rwa [Finset.mem_singleton.mp hx]
  rw [eq_pointRect hp, he]
  exact s.point_substitution hd ho hl.2

#print axioms isolated_counts
#print axioms tile_counts
#print axioms singleton_substitution

end Scale
end XorDiamonds
