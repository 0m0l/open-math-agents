import OMAStatements.S_mo_145437
import Mathlib

open IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_145437.main := by
  intro A G J _ _ _ _ _ _ _ _ _ _ _ x hinj hcont H hH
  have part1 : ∀ (I : Type) [Finite I], OMA.S_mo_145437.EventuallyBounded x H I ↔
      ∃ r : I → G, ∀ g, ∃ i : I, ∃ h : H, g = r i * h.val := by
    intro I _
    constructor
    · intro hEB
      letI : TopologicalSpace I := ⊥
      haveI : DiscreteTopology I := ⟨rfl⟩
      let D : ℕ → Set ((I → G) × (G → I × G)) := fun n =>
        ⋂ g, ({p | (p.2 g).2 ∈ H} ∩ ⋂ i, ⋂ j,
          {p | (p.2 g).1 = i → x g j - x (p.1 i * (p.2 g).2) j ∈ (maximalIdeal A)^n})
      have hcl : ∀ n, IsClosed (D n) := by
        intro n
        refine isClosed_iInter fun g => IsClosed.inter ?_ (isClosed_iInter fun i =>
          isClosed_iInter fun j => ?_)
        · exact hH.preimage (by fun_prop)
        · apply isClosed_imp
          · exact (isOpen_discrete ({i} : Set I)).preimage (by fun_prop)
          · have hc : IsClosed (((maximalIdeal A)^n : Ideal A) : Set A) :=
              IsNoetherianRing.isClosed_ideal _
            refine hc.preimage ?_
            have := hcont j
            fun_prop
      obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D
        (fun n => by
          intro p hp
          simp only [D, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq] at hp ⊢
          intro g
          refine ⟨(hp g).1, fun i j hi => ?_⟩
          exact Ideal.pow_le_pow_right (Nat.le_succ n) ((hp g).2 i j hi))
        (fun n => by
          obtain ⟨m, hm, r, hr⟩ := hEB n
          choose i h hh using hr
          refine ⟨(r, fun g => (i g, (h g).val)), ?_⟩
          simp only [D, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq]
          intro g
          refine ⟨(h g).2, fun i' j hi => ?_⟩
          subst hi
          exact Ideal.pow_le_pow_right hm (hh g j))
        (isCompact_univ.of_isClosed_subset (hcl 0) (Set.subset_univ _)) hcl
      refine ⟨p.1, fun g => ⟨(p.2 g).1, ⟨(p.2 g).2, ?_⟩, ?_⟩⟩
      · have := Set.mem_iInter.1 hp 0
        simp only [D, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq] at this
        exact (this g).1
      · apply hinj
        funext j
        rw [← sub_eq_zero]
        have hmem : x g j - x (p.1 (p.2 g).1 * (p.2 g).2) j ∈
            ⨅ n : ℕ, (maximalIdeal A)^n := by
          rw [Submodule.mem_iInf]
          intro n
          have := Set.mem_iInter.1 hp n
          simp only [D, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq] at this
          exact (this g).2 _ j rfl
        rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top] at hmem
        simpa using hmem
    · rintro ⟨r, hr⟩ N
      refine ⟨N, le_rfl, r, fun g => ?_⟩
      obtain ⟨i, h, hg⟩ := hr g
      exact ⟨i, h, fun j => by rw [← hg, sub_self]; exact Submodule.zero_mem _⟩
  refine ⟨part1, ?_⟩
  constructor
  · intro hO
    haveI : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hO
    refine ⟨G ⧸ H, inferInstance, (part1 (G ⧸ H)).2 ⟨fun q => q.out, fun g => ?_⟩⟩
    refine ⟨(g : G ⧸ H), ⟨(g : G ⧸ H).out⁻¹ * g, ?_⟩, by simp⟩
    have := QuotientGroup.mk_out_eq_mul H g
    obtain ⟨h, hh⟩ := this
    rw [hh]
    simp
  · rintro ⟨I, hI, hEB⟩
    obtain ⟨r, hr⟩ := (part1 I).1 hEB
    have hs : Function.Surjective (fun i => (r i : G ⧸ H)) := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨i, h, hg⟩ := hr g
        refine ⟨i, ?_⟩
        simp only
        rw [hg, QuotientGroup.eq]
        simp
    haveI : Finite (G ⧸ H) := Finite.of_surjective _ hs
    haveI : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact H.isOpen_of_isClosed_of_finiteIndex hH
