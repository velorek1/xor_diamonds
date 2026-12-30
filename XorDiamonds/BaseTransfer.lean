import XorDiamonds.Occupied
import XorDiamonds.BaselineEvents

/-!
Quadrant membership determines the parent tile of every site in the patch.
The signed edge and square tests have exactly the internal X baseline removed.
-/
namespace XorDiamonds.Patch

variable {d : ℕ} {R : Rect} {C F : Finset Site} {v a b p r : Site}

/-- Two grid sites lie on the same side of both patch axes exactly when
their incident quadrants have the same indices. -/
theorem sameQuad_grid (q t : Fin 4) (i j k l : Fin 3) :
    SameQuad (gridX q i, gridY q j) (gridX t k, gridY t l) ↔ q = t := by
  simp only [SameQuad,gridX,gridY,Fin.ext_iff]
  split_ifs <;> omega

theorem sameQuad_corner (s : Scale d) (hd : 5 ≤ d) (q t : Fin 4) (i j k l : Fin 3)
    (he : vertex p q = vertex r t) :
    SameQuad (loc s.B (vertex p q) (cornerSite s.B p q i j))
      (loc s.B (vertex p q) (cornerSite s.B r t k l)) ↔ p = r := by
  rw [loc_corner s hd, he, loc_corner s hd, sameQuad_grid]
  constructor
  · intro h
    subst t
    rw [← incident_vertex p q,he,incident_vertex]
  · intro h
    subst r
    simp only [vertex,Prod.ext_iff] at he
    apply Fin.ext
    omega

/-- On a live-to-contact edge, subtract the internal term precisely when
its live endpoint is on a parent X and the edge has no tile crossing. -/
theorem base_edge_iff (s : Scale d) (hd : 5 ≤ d) (hc : Component d R C)
    (hv : Seed C v) (he : (a,b) ∈ edges d (s.fine R) F)
    (ha : InPatch s.B v a) (hb : InPatch s.B v b) (hf : Component d (s.fine R) F) :
    (a,b) ∈ s.baseE C ↔ IsBase (retained R v) (profile d (windowAt v)) (loc s.B v a) ∧
      SameQuad (loc s.B v a) (loc s.B v b) := by
  classical
  have hp := Finset.mem_product.mp (Finset.mem_filter.mp he).1
  have hm := (hf.live a hp.1).1
  rw [base_mark s hd hc hv hm ha]
  obtain ⟨p,_,q,rfl,i,j,rfl⟩ := decode_site s hd hm ha
  obtain ⟨r,_,t,hv',k,l,rfl⟩ := decode_site s hd hp.2 hb
  rw [sameQuad_corner s hd q t i j k l hv'.symm]
  exact s.mem_baseE_tiles (in_tile s hd q i j) (in_tile s hd t k l) he

/-- Internal-square ownership can be tested on opposite corners alone,
even for the pattern whose live sites are the other two corners. -/
theorem base_square_iff (s : Scale d) (hd : 5 ≤ d) (_hc : Component d R C)
    (hv : Seed C v) (he : a ∈ XorDiamonds.squares d (s.fine R) F)
    (ha : InPatch s.B v a) (hb : InPatch s.B v (a.1+1,a.2))
    (hf' : InPatch s.B v (a.1,a.2+1)) (he' : InPatch s.B v (a.1+1,a.2+1))
    (_hf : Component d (s.fine R) F) :
    a ∈ s.baseD C ↔ SameQuad (loc s.B v a) (loc s.B v (a.1+1,a.2+1)) ∧
      Special d (s.baseP C) a := by
  classical
  have hi := (Finset.mem_filter.mp he).2.1
  obtain ⟨p,_,q,rfl,i,j,rfl⟩ := decode_site s hd hi.1 ha
  obtain ⟨r,_,t,hv',k,l,heq⟩ := decode_site s hd hi.2.2.2 he'
  have hu := sameQuad_corner s hd q t i j k l hv'.symm
  rw [heq] at hu
  rw [hu]
  exact s.mem_baseD_tiles (in_tile s hd q i j) (in_tile s hd t k l) heq

#print axioms base_edge_iff
#print axioms base_square_iff

end XorDiamonds.Patch
