import FormalConjectures.ErdosProblems.«1119»

/-!
Erdos-Wetzel: if aleph_1 < continuum, a family of entire functions with countably many values
at each point is countable. Argument: assuming F uncountable, pick G ⊆ F with #G = aleph_1;
the union over pairs (f, g) in G × G with f ≠ g of {z | f z = g z} has size at most
aleph_1 * aleph_0 < continuum (each piece is countable by the identity theorem: the
coincidence set is discrete, hence countable in the hereditarily Lindelof plane), so some z
avoids it; then f ↦ f z is injective on G into a countable set, contradicting #G = aleph_1.
Reused from the incumbent (credit @jlgmaarav): the overall argument, choosing G of size
aleph_1 via le_mk_iff_exists_subset, the pairwise coincidence-set union bounded with
mk_iUnion_le, the identity theorem via eqOn_or_eventually_ne_of_preconnected plus
HereditarilyLindelofSpace / countable_of_isDiscrete, and the lift_le universe step.
New here: the f ≠ g condition folded into the union sets, isDiscrete_of_codiscreteWithin,
MapsTo.countable_of_injOn for the final step, and simp-based aleph arithmetic.
-/
open Cardinal Set

theorem OMA.solution : type_of% @Erdos1119.erdos_1119.variants.erdos_wetzel := by
  intro h F hF hval
  by_contra hunc
  obtain ⟨G, hGF, hG⟩ := le_mk_iff_exists_subset.1 (aleph_one_le_iff.2 (not_le.1 (hunc ∘ le_aleph0_iff_set_countable.1)))
  obtain ⟨z, hz : z ∉ _⟩ : (⋃ p : G × G, {z | p.1.1 ≠ p.2.1 ∧ p.1.1 z = p.2.1 z})ᶜ.Nonempty := by
    rw [nonempty_compl]
    intro e
    have := (mk_iUnion_le fun p : G × G => {z | p.1.1 ≠ p.2.1 ∧ p.1.1 z = p.2.1 z}).trans
      (mul_le_mul' le_rfl (ciSup_le' fun p => le_aleph0_iff_set_countable.2 (by
        rcases AnalyticOnNhd.eqOn_or_eventually_ne_of_preconnected (fun z _ => (hF _ (hGF p.1.2)).analyticAt z)
          (fun z _ => (hF _ (hGF p.2.2)).analyticAt z) isPreconnected_univ with h | h
        · exact countable_empty.mono fun z h' => h'.1 (funext fun z => h trivial)
        · exact ((HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
            (isDiscrete_of_codiscreteWithin (s := {z | p.1.1 z = p.2.1 z}) h)).mono fun z h => mem_inter h.2 trivial)))
    rw [e, mk_univ, mk_complex] at this
    exact h.not_ge (by simpa [mk_prod, hG] using lift_le.{_, 0}.2 this)
  exact aleph0_lt_aleph_one.not_ge (hG ▸ (MapsTo.countable_of_injOn (s := G) (f := (· z)) (fun f hf => by exact ⟨f, hGF hf, rfl⟩)
    (fun f hf g hg e => by_contra fun ne => hz (mem_iUnion.2 ⟨(⟨f, hf⟩, ⟨g, hg⟩), ne, e⟩)) (hval z)).le_aleph0)
