import XorDiamonds.ContactTransfer
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! In this bijection the dependent pair remembers both the physical owner
and the board witness. The internal part is outside the domain of the
bijection even if a witness touches an outer row of a patch. -/
namespace XorDiamonds.Patch

/-- Count a baseline and the remaining events in a finite union of local charts.
The chart maps need only be inverse on actual witnesses. -/
theorem witness_split {A T : Type} [DecidableEq A] (full internal : Finset A)
    (vs : Finset Site) (localSet : Site → Finset T) (fits : Site → A → Prop)
    (read : Site → A → T) (write : Site → T → A)
    (sub : internal ⊆ full)
    (owner : ∀ a ∈ full \ internal, ∃! v, v ∈ vs ∧ fits v a)
    (lower : ∀ v ∈ vs, ∀ a ∈ full \ internal, fits v a →
      read v a ∈ localSet v ∧ write v (read v a) = a)
    (raise : ∀ v ∈ vs, ∀ t ∈ localSet v,
      write v t ∈ full \ internal ∧ fits v (write v t) ∧ read v (write v t) = t) :
    full.card = internal.card + ∑ v ∈ vs, (localSet v).card := by
  suffices hh : (vs.sigma localSet).card = (full \ internal).card by
    rw [← Finset.card_sigma, hh, add_comm, Finset.card_sdiff_add_card_eq_card sub]
  refine Finset.card_bij (fun x _ => write x.1 x.2) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hv,ht⟩ := Finset.mem_sigma.mp hx
    exact (raise _ hv _ ht).1
  · rintro ⟨v,t⟩ h₁ ⟨w,u⟩ h₂ h
    obtain ⟨hv,ht⟩ := Finset.mem_sigma.mp h₁
    obtain ⟨hw,hu⟩ := Finset.mem_sigma.mp h₂
    obtain ⟨he,hp,hr⟩ := raise v hv t ht
    obtain ⟨_,hq,hr'⟩ := raise w hw u hu
    change write v t = write w u at h
    have e : v = w := (owner _ he).unique ⟨hv,hp⟩ ⟨hw,h ▸ hq⟩
    subst w
    have heq : t = u := hr.symm.trans ((congrArg (read v) h).trans hr')
    rw [heq]
  · intro a ha
    obtain ⟨v,⟨hv,hp⟩,_⟩ := owner a ha
    obtain ⟨ht,he⟩ := lower v hv a ha hp
    exact ⟨⟨v,read v a⟩, Finset.mem_sigma.mpr ⟨hv,ht⟩,he⟩

variable {d : ℕ} {R : Rect} {C F : Finset Site}

theorem pixel_partition (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F) :
    F.card = (s.baseP C).card + ∑ v ∈ owners R C,
      (extraPixels (retained R v) (profile d (windowAt v))).card := by
  apply witness_split F (s.baseP C) (owners R C)
    (fun v => extraPixels (retained R v) (profile d (windowAt v)))
    (InPatch s.B) (loc s.B) (world s.B) (s.baseP_subset hc hf hs)
  · exact fun _ h => pixel_owner s hd ho hc hf hs h
  · intro v hv z hz hp
    have he := (hf.live _ (Finset.mem_sdiff.mp hz).1).1
    exact ⟨(pixel_local s hd ho hc hf hs ((mem_owners hc).mp hv) he hp).mpr hz,from_loc hp⟩
  · intro v hv a ha
    have hseed := (mem_owners hc).mp hv
    obtain ⟨hz,hp,he⟩ := pixel_world s hd ho hc hf hs hseed ha
    refine ⟨(pixel_local s hd ho hc hf hs hseed hz hp).mp ?_, hp, he⟩
    rwa [he]

theorem edge_partition (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F) :
    (edges d (s.fine R) F).card = (s.baseE C).card + ∑ v ∈ owners R C,
      (extraEdges (retained R v) (profile d (windowAt v))).card := by
  classical
  apply witness_split _ (s.baseE C) (owners R C)
    (fun v => extraEdges (retained R v) (profile d (windowAt v)))
    (fun v e => InPatch s.B v e.1 ∧ InPatch s.B v e.2)
    (fun v e => (loc s.B v e.1,loc s.B v e.2))
    (fun v e => (world s.B v e.1,world s.B v e.2)) (s.baseE_subset hc hf hs)
  · exact fun e h => edge_owner s hd ho hc hf hs (a := e.1) (b := e.2) h
  · rintro v hv ⟨a,b⟩ hz ⟨ha,hb⟩
    have he := (Finset.mem_sdiff.mp hz).1
    have hm := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
    exact ⟨(edge_local s hd ho hc hf hs ((mem_owners hc).mp hv) hm ha hb).mpr hz,
      Prod.ext (from_loc ha) (from_loc hb)⟩
  · rintro v hv ⟨a,b⟩ h
    have hseed := (mem_owners hc).mp hv
    obtain ⟨hm,hp,hq,hl,hr⟩ := edge_world s hd ho hc hf hs hseed h
    refine ⟨(edge_local s hd ho hc hf hs hseed hm hp hq).mp ?_, ⟨hp,hq⟩, Prod.ext hl hr⟩
    rwa [hl,hr]

#print axioms witness_split
#print axioms pixel_partition
#print axioms edge_partition
end XorDiamonds.Patch
