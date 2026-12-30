import XorDiamonds.BoardMap

/-!
Square witnesses in a vertex patch. Moving from grid to world is justified
at each of the four witnesses, so clipping at an axis cannot manufacture
a square. Both possible signs are retained until the internal baseline test.
-/
namespace XorDiamonds.Patch

variable {d : ℕ} {R : Rect} {C F : Finset Site} {v z : Site}

private theorem square_loc_steps {b : ℕ} (h : InPatch b v z) :
    loc b v (z.1+1,z.2) = ((loc b v z).1+1,(loc b v z).2) ∧
    loc b v (z.1,z.2+1) = ((loc b v z).1,(loc b v z).2+1) ∧
    loc b v (z.1+1,z.2+1) = ((loc b v z).1+1,(loc b v z).2+1) := by
  have he := coords h
  simp only [loc,Prod.ext_iff,true_and,and_true] at he ⊢
  omega

private theorem square_world_steps {b : ℕ} {a : Site}
    (h : InPatch b v (world b v a)) (hl : loc b v (world b v a) = a) :
    let z := world b v a
    world b v (a.1+1,a.2) = (z.1+1,z.2) ∧
    world b v (a.1,a.2+1) = (z.1,z.2+1) ∧
    world b v (a.1+1,a.2+1) = (z.1+1,z.2+1) := by
  have he := coords h
  rw [hl] at he
  simp only [world,Prod.ext_iff,true_and,and_true] at he ⊢
  omega

private theorem square_patterns (hd : 5 ≤ d) (hf : Component d R F) (B : Finset Site)
    (Q : Prop) (a : Site) (hB : B ⊆ F) :
    let b := (a.1+1,a.2)
    let f := (a.1,a.2+1)
    let e := (a.1+1,a.2+1)
    ((a ∈ F ∧ e ∈ F ∧ label d b = 1 ∧ label d f = 1 ∧ ¬(Q ∧ a ∈ B ∧ e ∈ B)) ∨
     (b ∈ F ∧ f ∈ F ∧ label d a = -1 ∧ label d e = -1 ∧ ¬(Q ∧ b ∈ B ∧ f ∈ B))) ↔
      Special d F a ∧ ¬ (Q ∧ Special d B a) := by
  letI : NeZero d := ⟨by omega⟩
  have hn : (1 : ZMod d) ≠ 0 := by
    intro he
    have hh := (ZMod.natCast_eq_zero_iff 1 d).mp (by simpa using he)
    exact absurd (Nat.le_of_dvd Nat.one_pos hh) (by omega)
  have separate (x : Site) (hx : x ∈ F) : label d x ≠ -1 := by
    rw [(hf.live _ hx).2]
    simpa using hn
  simp only [Special]
  constructor
  · rintro (⟨ha,he,hb,hf',hn⟩ | ⟨hb,hf',ha,he,hn⟩)
    · refine ⟨.inl ⟨ha,he,hb,hf'⟩, ?_⟩
      rintro ⟨hq,⟨aa,ee,_,_⟩ | ⟨_,_,ah,_⟩⟩
      · exact hn ⟨hq,aa,ee⟩
      · exact separate _ ha ah
    · refine ⟨.inr ⟨hb,hf',ha,he⟩, ?_⟩
      rintro ⟨hq,⟨aa,_,_,_⟩ | ⟨bb,ff,_,_⟩⟩
      · exact separate _ (hB aa) ha
      · exact hn ⟨hq,bb,ff⟩
  · rintro ⟨⟨ha,he,hb,hf'⟩ | ⟨hb,hf',ha,he⟩,hn⟩
    · exact .inl ⟨ha,he,hb,hf',fun ⟨hq,aa,ee⟩ => hn ⟨hq,.inl ⟨aa,ee,hb,hf'⟩⟩⟩
    · exact .inr ⟨hb,hf',ha,he,fun ⟨hq,bb,ff⟩ => hn ⟨hq,.inr ⟨bb,ff,ha,he⟩⟩⟩

/-- Event transfer for a square whose full support lies in the same patch. -/
theorem square_local (s : Scale d) (hd : 5 ≤ d) (ho : Odd d)
    (hc : Component d R C) (hf : Component d (s.fine R) F)
    (hs : ∀ p ∈ C, sample s.B p ∈ F) (hv : Seed C v)
    (hz : InsideSquare (s.fine R) z) (ha : InPatch s.B v z)
    (hb : InPatch s.B v (z.1+1,z.2)) (hc' : InPatch s.B v (z.1,z.2+1))
    (he : InPatch s.B v (z.1+1,z.2+1)) :
    loc s.B v z ∈ extraSquares (retained R v) (profile d (windowAt v)) ↔
      z ∈ XorDiamonds.squares d (s.fine R) F \ s.baseD C := by
  classical
  obtain ⟨lb,lc,le⟩ := square_loc_steps ha
  have hbase := base_square_iff s hd hc hv (F := F) (a := z)
  have hh : z ∈ XorDiamonds.squares d (s.fine R) F ↔ Special d F z := by
    rw [XorDiamonds.squares,Finset.mem_filter]
    exact ⟨fun h => h.2.2, fun h => ⟨hz.1,hz,h⟩⟩
  have hsub : z ∈ XorDiamonds.squares d (s.fine R) F \ s.baseD C ↔
      Special d F z ∧ ¬(SameQuad (loc s.B v z) (loc s.B v (z.1+1,z.2+1)) ∧
        Special d (s.baseP C) z) := by
    rw [Finset.mem_sdiff]
    constructor
    · rintro ⟨hm,hn⟩
      exact ⟨hh.mp hm,mt (hbase hm ha hb hc' he hf).mpr hn⟩
    · rintro ⟨hm,hn⟩
      exact ⟨hh.mpr hm,mt (hbase (hh.mpr hm) ha hb hc' he hf).mp hn⟩
  have hw := square_patterns hd hf _ (SameQuad (loc s.B v z) (loc s.B v (z.1+1,z.2+1))) z
    (s.baseP_subset hc hf hs)
  dsimp only at hw
  have htest := mem_extraSquares (retained R v) (profile d (windowAt v)) (loc s.B v z)
  dsimp only at htest
  rw [hsub,← hw, htest]
  rw [← lb,← lc,← le]
  have h1 := (signed_iff s hd hz.2.1 hb).1
  have h2 := (signed_iff s hd hz.2.2.1 hc').1
  have h3 := (signed_iff s hd hz.1 ha).2
  have h4 := (signed_iff s hd hz.2.2.2 he).2
  have ma := patch_membership s hd ho hc hf hs hv ha
  have mb := patch_membership s hd ho hc hf hs hv hb
  have mc := patch_membership s hd ho hc hf hs hv hc'
  have me := patch_membership s hd ho hc hf hs hv he
  unfold Marked at ma mb mc me
  rw [lb] at mb h1
  rw [lc] at mc h2
  rw [le] at me h4
  dsimp only at mb mc me h1 h2 h4
  simp only [show OnBoard (loc s.B v z) from in_frame ha,
    show OnBoard (loc s.B v (z.1+1,z.2)) from in_frame hb,
    show OnBoard (loc s.B v (z.1,z.2+1)) from in_frame hc',
    show OnBoard (loc s.B v (z.1+1,z.2+1)) from in_frame he, true_and,
    h1,h2,h3,h4,
    base_mark s hd hc hv hz.1 ha, base_mark s hd hc hv hz.2.1 hb,
    base_mark s hd hc hv hz.2.2.1 hc', base_mark s hd hc hv hz.2.2.2 he,
    ← ma, ← mb,
    ← mc, ← me]

/-- Every board event maps to an actual patch square in the enlarged crop. -/
theorem square_world (s : Scale d) (hd : 5 ≤ d) (ho : Odd d)
    (hc : Component d R C) (hf : Component d (s.fine R) F)
    (hs : ∀ p ∈ C, sample s.B p ∈ F) (hv : Seed C v)
    {a : Site} (h : a ∈ extraSquares (retained R v) (profile d (windowAt v))) :
    InsideSquare (s.fine R) (world s.B v a) ∧ PatchSquare s.B v (world s.B v a) ∧
      loc s.B v (world s.B v a) = a := by
  obtain ⟨ha,hb,hf',he,hh⟩ := (mem_extraSquares _ _ _).mp h
  have marked {t : Site} (ht : OnBoard t) (hm : Marked d R v t) :
      world s.B v t ∈ (s.fine R).sites ∧ InPatch s.B v (world s.B v t) ∧
        loc s.B v (world s.B v t) = t := by
    obtain ⟨hm',ht',he'⟩ := grid_marked s hd ho hc hf hs hv ht hm
    exact ⟨(hf.live _ hm').1,ht',he'⟩
  have signed {t : Site} {m : Mark} (ht : OnBoard t)
      (hm : site (mask (retained R v) (profile d (windowAt v)) m) t.1 t.2) :
      world s.B v t ∈ (s.fine R).sites ∧ InPatch s.B v (world s.B v t) ∧
        loc s.B v (world s.B v t) = t := grid_signed s hd ht hm
  rcases hh with ⟨ma,me,mb,mf,_⟩ | ⟨mb,mf,ma,me,_⟩
  · obtain ⟨za,pa,la⟩ := marked ha ma
    obtain ⟨zb,pb,_⟩ := signed hb mb
    obtain ⟨zf,pf,_⟩ := signed hf' mf
    obtain ⟨ze,pe,_⟩ := marked he me
    obtain ⟨lb,lf,le⟩ := square_world_steps pa la
    rw [lb] at zb pb
    rw [lf] at zf pf
    rw [le] at ze pe
    exact ⟨⟨za,zb,zf,ze⟩,⟨pa,pb,pf,pe⟩,la⟩
  · obtain ⟨za,pa,la⟩ := signed ha ma
    obtain ⟨zb,pb,_⟩ := marked hb mb
    obtain ⟨zf,pf,_⟩ := marked hf' mf
    obtain ⟨ze,pe,_⟩ := signed he me
    obtain ⟨lb,lf,le⟩ := square_world_steps pa la
    rw [lb] at zb pb
    rw [lf] at zf pf
    rw [le] at ze pe
    exact ⟨⟨za,zb,zf,ze⟩,⟨pa,pb,pf,pe⟩,la⟩

#print axioms square_local
#print axioms square_world
end XorDiamonds.Patch
