import XorDiamonds.EscapeCorner

/-!
A new counted event with all its live witnesses on a parent X crosses a
tile seam. Its whole footprint fits in the same patch. In particular
the non-live witnesses must also be kept when testing patch ownership.
-/
namespace XorDiamonds.Patch

variable {d : ℕ} {R : Rect} {C F : Finset Site} {p a b z v : Site}

theorem side_adj {a b : Site} (hs : Side a b) : Adj a b := by
  simp only [Side, Nat.dist] at hs
  exact ⟨fun h => by subst b; omega, by unfold Nat.dist; omega, by unfold Nat.dist; omega⟩

theorem extra_edge_patch (s : Scale d) (hd : 5 ≤ d)
    (he : (a,b) ∈ edges d (s.fine R) F)
    (hp : a ∈ s.baseP C) (hx : (a,b) ∉ s.baseE C) :
    ∃ v, Seed C v ∧ InPatch s.B v a ∧ InPatch s.B v b := by
  classical
  obtain ⟨p,hp',ha⟩ := s.mem_baseP.mp hp
  have hn : b ∉ (s.fine (pointRect p)).sites :=
    fun h => hx ((s.mem_baseE_of_edge he).mpr ⟨p,hp',ha,h⟩)
  have had : Adj a b := side_adj (Finset.mem_filter.mp he).2.1
  obtain ⟨q,rfl⟩ := escape_corner s hd ha hn had
  exact ⟨vertex p q,⟨p,hp',q,rfl⟩,corner_in_patch s hd p q 0 0,
    inside_around_attachment s hd p q 0 0 (by decide) (by decide) had⟩

/-- All four corners belong to the same patch. -/
def PatchSquare (B : ℕ) (v z : Site) : Prop :=
  InPatch B v z ∧ InPatch B v (z.1+1,z.2) ∧ InPatch B v (z.1,z.2+1) ∧
  InPatch B v (z.1+1,z.2+1)

def UnitPoint (z a : Site) : Prop :=
  z.1 ≤ a.1 ∧ a.1 ≤ z.1+1 ∧ z.2 ≤ a.2 ∧ a.2 ≤ z.2+1

private theorem covers_square (s : Scale d) (hd : 5 ≤ d) (q : Fin 4)
    (h : UnitPoint z (cornerSite s.B p q 0 0)) :
    PatchSquare s.B (vertex p q) z := by
  have cov (w : Site) (hw : UnitPoint z w) :
      InPatch s.B (vertex p q) w := by
    by_cases he : cornerSite s.B p q 0 0 = w
    · exact he ▸ corner_in_patch s hd p q 0 0
    · refine inside_around_attachment s hd p q 0 0 (by decide) (by decide) ?_
      unfold UnitPoint at h hw
      exact ⟨he,by unfold Nat.dist; omega,by unfold Nat.dist; omega⟩
  exact ⟨cov _ (by simp [UnitPoint]), cov _ (by simp [UnitPoint]),
    cov _ (by simp [UnitPoint]), cov _ (by simp [UnitPoint])⟩

/-- Within a zero tile, live diagonal neighbours of the baseline cannot
be additional sites. Closure here is that of the isolated tile component. -/
theorem stay_on_X (s : Scale d) (ho : Odd d) (hp : label d p = 0)
    (ha : a ∈ s.tileX p) (had : Adj a b) (hb : label d b = 0)
    (ht : b ∈ (s.fine (pointRect p)).sites) : b ∈ s.tileX p :=
  (s.tile_component ho hp).closed _ ha _ had ⟨ht,hb⟩

theorem square_escape_patch (s : Scale d) (hd : 5 ≤ d) (ho : Odd d)
    (hc : Component d R C)
    (ha : a ∈ s.baseP C) (hb : label d b = 0)
    (had : Adj a b) (hz : UnitPoint z a)
    (hn : ∀ p ∈ C, a ∈ s.tileX p → b ∉ s.tileX p) :
    ∃ v, Seed C v ∧ PatchSquare s.B v z := by
  obtain ⟨p,hp,hx⟩ := s.mem_baseP.mp ha
  have ht : b ∉ (s.fine (pointRect p)).sites :=
    fun h => hn _ hp hx (stay_on_X s ho (hc.live _ hp).2 hx had hb h)
  obtain ⟨q,rfl⟩ := escape_corner s hd hx ht had
  exact ⟨_,⟨p,hp,q,rfl⟩,covers_square s hd q hz⟩

private theorem base_not_contact (s : Scale d) (hd : 5 ≤ d) (hc : Component d R C)
    (ha : a ∈ s.baseP C) (h : Contact d a) : False := by
  letI : Fact (1 < d) := ⟨by omega⟩
  obtain ⟨p,hp,hx⟩ := s.mem_baseP.mp ha
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  have hl := (s.tile_live (hc.live _ hp) (s.mem_pixels.mp hu).1 (s.mem_pixels.mp hu).2).2
  rw [Contact, hl] at h
  simp at h

/-- A new special square touching a parent X has an entire footprint in
one seeded patch, even when the other diagonal site is an attachment. -/
theorem extra_square_patch_one (s : Scale d) (hd : 5 ≤ d) (ho : Odd d)
    (hc : Component d R C) (hf : Component d (s.fine R) F)
    (he : z ∈ XorDiamonds.squares d (s.fine R) F)
    (hp : z ∈ s.baseP C ∨ (z.1+1,z.2) ∈ s.baseP C ∨ (z.1,z.2+1) ∈ s.baseP C ∨
      (z.1+1,z.2+1) ∈ s.baseP C) (hx : z ∉ s.baseD C) :
    ∃ v, Seed C v ∧ PatchSquare s.B v z := by
  classical
  have h := (Finset.mem_filter.mp he).2.2
  rw [s.mem_baseD_iff] at hx
  rcases h with ⟨ha,he',hb,hc'⟩ | ⟨hb,hc',ha,he'⟩
  · have had : Adj z (z.1+1,z.2+1) := by
      simp [Adj, Nat.dist, Prod.ext_iff]
    rcases hp with hm | hm | hm | hm
    · apply square_escape_patch s hd ho hc hm (hf.live _ he').2 had (by simp [UnitPoint])
      exact fun _ hh h1 h2 => hx ⟨_,hh,.inl ⟨h1,h2,hb,hc'⟩⟩
    · exact (base_not_contact s hd hc hm (.inl hb)).elim
    · exact (base_not_contact s hd hc hm (.inl hc')).elim
    · apply square_escape_patch s hd ho hc hm (hf.live _ ha).2 had.flip (by simp [UnitPoint])
      exact fun _ hh h1 h2 => hx ⟨_,hh,.inl ⟨h2,h1,hb,hc'⟩⟩
  · have had : Adj (z.1+1,z.2) (z.1,z.2+1) := by
      simp [Adj, Nat.dist, Prod.ext_iff]
    rcases hp with hm | hm | hm | hm
    · exact (base_not_contact s hd hc hm (.inr ha)).elim
    · apply square_escape_patch s hd ho hc hm (hf.live _ hc').2 had (by simp [UnitPoint])
      exact fun _ hh h1 h2 => hx ⟨_,hh,.inr ⟨h1,h2,ha,he'⟩⟩
    · apply square_escape_patch s hd ho hc hm (hf.live _ hb).2 had.flip (by simp [UnitPoint])
      exact fun _ hh h1 h2 => hx ⟨_,hh,.inr ⟨h2,h1,ha,he'⟩⟩
    · exact (base_not_contact s hd hc hm (.inr he')).elim

theorem extra_square_patch (s : Scale d) (hd : 5 ≤ d) (ho : Odd d)
    (hc : Component d R C) (hf : Component d (s.fine R) F)
    (he : z ∈ XorDiamonds.squares d (s.fine R) F)
    (hp : Special d (s.baseP C) z) (hx : z ∉ s.baseD C) :
    ∃ v, Seed C v ∧ InPatch s.B v z ∧ InPatch s.B v (z.1+1,z.2) ∧
      InPatch s.B v (z.1,z.2+1) ∧ InPatch s.B v (z.1+1,z.2+1) := by
  apply extra_square_patch_one s hd ho hc hf he _ hx
  rcases hp with ⟨ha,_⟩ | ⟨hb,_⟩
  · exact Or.inl ha
  · exact Or.inr (Or.inl hb)

#print axioms extra_edge_patch
#print axioms extra_square_patch_one
#print axioms extra_square_patch

end XorDiamonds.Patch
