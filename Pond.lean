import XorDiamonds

/- A concrete instance of the universal theorem.
   From the built project root run: lake env lean -t0 Pond.lean
   Rectangles have exclusive upper bounds. -/
namespace XorDiamonds.Pond

def crop : Rect := ⟨25,1,31,7,by decide,by decide⟩
def ring : Finset Site :=
  {(27,2),(28,2),(29,3),(29,4),(28,5),(27,5),(26,4),(26,3)}

def scale : Scale 5 where
  m := 4
  pos := by decide
  period := by decide
  minimal := by
    intro k hk hlt
    have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide

theorem from_start (p : Site) (hp : p ∈ ring) : Walk ring (27,2) p := by
  have a : Walk ring (27,2) (27,2) := .start (by decide)
  have b : Walk ring (27,2) (28,2) := a.step (by unfold Adj; decide) (by decide)
  have c : Walk ring (27,2) (29,3) := b.step (by unfold Adj; decide) (by decide)
  have d : Walk ring (27,2) (29,4) := c.step (by unfold Adj; decide) (by decide)
  have e : Walk ring (27,2) (28,5) := d.step (by unfold Adj; decide) (by decide)
  have f : Walk ring (27,2) (27,5) := e.step (by unfold Adj; decide) (by decide)
  have g : Walk ring (27,2) (26,4) := f.step (by unfold Adj; decide) (by decide)
  have h : Walk ring (27,2) (26,3) := g.step (by unfold Adj; decide) (by decide)
  simp only [ring, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem parent : Component 5 crop ring := by
  have hz : ∀ p ∈ crop.sites, label 5 p = 0 → p ∈ ring := by decide +kernel
  exact ⟨⟨(27,2),by decide⟩, by unfold Live; decide +kernel,
    fun p hp q hq => (from_start p hp).reverse.join (from_start q hq),
    fun _ _ q _ hq => hz q hq.1 hq.2⟩

theorem initial : counts 5 crop ring = ⟨8,24,4⟩ := by
  rw [← execCounts_eq]
  decide +kernel

/-- Two refinements of the same ring, including exact sample membership.
    The second descendant refutes the update obtained by replacing 16 with 256. -/
theorem two_steps :
    ∃ F G, Component 5 (scale.fine crop) F ∧
      Component 5 (scale.fine (scale.fine crop)) G ∧
      (∀ p, sample 16 p ∈ F ↔ p ∈ ring) ∧
      (∀ p, sample 256 p ∈ G ↔ p ∈ ring) ∧
      counts 5 (scale.fine crop) F = ⟨288,680,148⟩ ∧
      counts 5 (scale.fine (scale.fine crop)) G = ⟨9984,22776,5140⟩ ∧
      (update 256 (counts 5 crop ring)).P = 4128 := by
  have hd : 5 ≤ 5 := by decide
  have ho : Odd 5 := ⟨2,rfl⟩
  obtain ⟨F,⟨hf,sf,cf⟩,_⟩ := exact_substitution scale hd ho parent
  obtain ⟨G,⟨hg,sg,cg⟩,_⟩ := exact_substitution scale hd ho hf
  refine ⟨F,G,hf,hg,sf,?_,?_,?_,?_⟩
  · intro p
    have h : sample 256 p = sample scale.B (sample scale.B p) := by
      simp only [sample, ← Nat.mul_assoc]
      rfl
    rw [h,sg,sf]
  · rw [cf,initial]; decide
  · rw [cg,cf,initial]; decide
  · rw [initial]; decide

/-- The population predicted in the blog after a third enlargement. -/
theorem third_step :
    ∃ H, Component 5 (scale.fine (scale.fine (scale.fine crop))) H ∧
      (∀ p, sample 4096 p ∈ H ↔ p ∈ ring) ∧
      (counts 5 (scale.fine (scale.fine (scale.fine crop))) H).P = 344480 := by
  obtain ⟨_,G,_,hg,_,sg,_,cg,_⟩ := two_steps
  obtain ⟨H,⟨hh,sh,ch⟩,_⟩ := exact_substitution scale (by decide) ⟨2,rfl⟩ hg
  refine ⟨H,hh,?_,?_⟩
  · intro p
    have h : sample 4096 p = sample scale.B (sample 256 p) := by
      simp only [sample, ← Nat.mul_assoc]
      rfl
    rw [h,sh,sg]
  · rw [ch,cg]; decide

#print axioms third_step
#print axioms parent
#print axioms initial
#print axioms two_steps
end XorDiamonds.Pond
