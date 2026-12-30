import XorDiamonds.Composition

namespace XorDiamonds.Patch

variable {d : ℕ} {R : Rect} {C : Finset Site} {p v : Site}

def vertices (R : Rect) : Finset Site :=
  Finset.Icc R.left R.right ×ˢ Finset.Icc R.top R.bottom

def Seed (C : Finset Site) (v : Site) : Prop := ∃ p ∈ C, ∃ q : Fin 4, vertex p q = v

open scoped Classical in
noncomputable def owners (R : Rect) (C : Finset Site) : Finset Site :=
  (vertices R).filter (Seed C)

theorem vertex_mem (hp : p ∈ R.sites) (q : Fin 4) : vertex p q ∈ vertices R := by
  simp only [vertices, Rect.sites, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico,
    vertex] at hp ⊢
  omega

theorem mem_owners (hc : Component d R C) : v ∈ owners R C ↔ Seed C v := by
  classical
  rw [owners, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨by
    obtain ⟨p,hp,q,rfl⟩ := h
    exact vertex_mem (hc.live _ hp).1 q, h⟩⟩

theorem retained_vertex (hp : p ∈ R.sites) (q : Fin 4) :
    retained R (vertex p q) q = true := by
  rw [retained_iff, incident_vertex]
  exact ⟨hp,rfl⟩

theorem seed_close (hc : Component d R C) (h : Seed C v)
    (hp : Live d R p) (q : Fin 4) (he : vertex p q = v) : p ∈ C := by
  obtain ⟨a,ha,b,rfl⟩ := h
  by_cases e : a = p
  · exact e ▸ ha
  apply hc.closed a ha p _ hp
  simp only [Adj, Nat.dist, vertex, Prod.ext_iff] at he ⊢
  exact ⟨e,by omega,by omega⟩

theorem zero_iff (hd : 5 ≤ d) (R : Rect) (v : Site) (q : Fin 4) :
    zeroAt (retained R v) (profile d (windowAt v)) q = true ↔
      retained R v q = true ∧ label d (incident v q) = 0 := by
  have ht := (mark_tests hd (windowAt v q)).1
  simp only [zeroAt, profile, Bool.and_eq_true, beq_iff_eq]
  rw [show signedOffset q 0 = 0 by fin_cases q <;> rfl,add_zero,ht]
  simp [windowAt, label]

end XorDiamonds.Patch
