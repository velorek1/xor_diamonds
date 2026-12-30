import XorDiamonds.Composition
import XorDiamonds.PhysicalBalance

namespace XorDiamonds

/-- The universal assertion from the paper. All sites and counts refer
to the actual maximal fine component in the enlarged, translated crop. -/
def ComponentSubstitution : Prop :=
  ∀ (d : ℕ) (hd : 5 ≤ d) (ho : Odd d) (R : Rect) (C : Finset Site),
    Component d R C →
    let s := leastScale d hd ho
    ∃ F, Component d (s.fine R) F ∧
      (∀ p ∈ R.sites, sample s.B p ∈ F ↔ p ∈ C) ∧
      counts d (s.fine R) F = update s.B (counts d R C)

/-- The inherited component contains the entire X of each coarse site. -/
theorem all_samples (d : ℕ) (hd : 5 ≤ d) (ho : Odd d) (R : Rect) (C : Finset Site)
    (hc : Component d R C) :
    let s := leastScale d hd ho
    ∃! F, Component d (s.fine R) F ∧ (∀ p ∈ C, sample s.B p ∈ F) ∧
      ∀ p ∈ C, ∀ u ∈ s.pixels, s.tile p u ∈ F := by
  let s := leastScale d hd ho
  obtain ⟨F, ⟨hf,hs⟩, hu⟩ := s.inherited_component hc
  exact ⟨F, ⟨hf, hs, fun p hp _ hx => s.contains_X hf (hc.live _ hp) (hs _ hp) hx⟩,
    fun G h => hu G ⟨h.1,h.2.1⟩⟩

/-- Complete substitution, with the three stated equations and both
directions of sample membership, for every translated unit rectangle. -/
theorem one_site_law (d : ℕ) (hd : 5 ≤ d) (ho : Odd d) (R : Rect) (C : Finset Site)
    (hc : Component d R C) (hr : R.sites.card = 1) :
    let s := leastScale d hd ho
    ∃ F, Component d (s.fine R) F ∧
      (∀ p ∈ R.sites, sample s.B p ∈ F ↔ p ∈ C) ∧
      counts d (s.fine R) F = update s.B (counts d R C) :=
  (leastScale d hd ho).singleton_substitution hd ho hr hc

/-- The stronger form takes an arbitrary certified minimal scale. The
membership test ranges over all natural sites, with no crop premise. -/
theorem exact_substitution {d : ℕ} (s : Scale d) (hd : 5 ≤ d) (ho : Odd d)
    {R : Rect} {C : Finset Site} (hc : Component d R C) :
    ∃! F, Component d (s.fine R) F ∧
      (∀ p, sample s.B p ∈ F ↔ p ∈ C) ∧
      counts d (s.fine R) F = update s.B (counts d R C) := by
  obtain ⟨F,⟨hf,hs⟩,hu⟩ := Patch.inherited_exact s hd ho hc
  have he := Patch.inherited_counts s hd ho hc hf (fun p hp => (hs p).mpr hp)
  exact ⟨F,⟨hf,hs,he⟩,fun G h => hu G ⟨h.1,h.2.1⟩⟩

/-- Component substitution for arbitrary translated rectangular crops
and every odd modulus at least five, at the least binary scale. -/
theorem component_substitution : ComponentSubstitution := by
  intro d hd ho R C hc
  obtain ⟨F,⟨hf,hs,he⟩,_⟩ := exact_substitution (leastScale d hd ho) hd ho hc
  exact ⟨F,hf,fun p _ => hs p,he⟩

#print axioms exact_substitution
#print axioms component_substitution
#print axioms all_samples
#print axioms one_site_law
#print axioms Patch.rectangle_check
#print axioms Patch.corrections
#print axioms Scale.isolated
#print axioms Scale.no_exit
#print axioms Scale.isolated_counts
#print axioms Scale.tile_label
#print axioms Scale.inherited_component
#print axioms finite_reduction
#print axioms coarse_templates

end XorDiamonds
