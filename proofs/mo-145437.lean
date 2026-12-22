import OMAStatements.S_mo_145437

open OMA.S_mo_145437 IsLocalRing
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_145437.main := by
  intro A G J _ _ _ _ _ _ _ _ _ _ _ x hx hcont H hH
  classical
  have exactToBounded (I : Type)
      (hc : ∃ r : I → G, ∀ g, ∃ i : I, ∃ h : H, g = r i * h.val) :
      EventuallyBounded x H I := by
    obtain ⟨r, hr⟩ := hc
    intro N
    refine ⟨N, le_rfl, r, fun g => ?_⟩
    obtain ⟨i, h, e⟩ := hr g
    exact ⟨i, h, fun j => by rw [e, sub_self]; exact (maximalIdeal A ^ N).zero_mem⟩
  have boundedToExact (I : Type) [Finite I] (hb : EventuallyBounded x H I) :
      ∃ r : I → G, ∀ g, ∃ i : I, ∃ h : H, g = r i * h.val := by
    letI : TopologicalSpace I := ⊥
    letI : DiscreteTopology I := discreteTopology_bot I
    letI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    let P := (I → G) × (G → I × H)
    let S (n : ℕ) : Set P := {p | ∀ g j,
      x g j - x (p.1 (p.2 g).1 * (p.2 g).2.val) j ∈ maximalIdeal A ^ n}
    have hSclosed (n : ℕ) : IsClosed (S n) := by
      have hpow : IsClosed (↑(maximalIdeal A ^ n) : Set A) :=
        (Ideal.isCompact_of_fg (IsNoetherian.noetherian _)).isClosed
      have hform : S n = ⋂ (g : G), ⋂ (j : J), ⋃ i : I, {p : P |
          (p.2 g).1 = i ∧
          x g j - x (p.1 i * (p.2 g).2.val) j ∈ maximalIdeal A ^ n} := by
        ext p
        simp only [S, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
        exact ⟨fun h g j => ⟨(p.2 g).1, rfl, h g j⟩,
          fun h g j => by obtain ⟨i, hi, hm⟩ := h g j; rwa [hi]⟩
      rw [hform]
      refine isClosed_iInter fun g => isClosed_iInter fun j =>
        isClosed_iUnion_of_finite fun i => ?_
      have hw : Continuous (fun p : P => p.2 g) := (continuous_apply g).comp continuous_snd
      have hr : Continuous (fun p : P => p.1 i) := (continuous_apply i).comp continuous_fst
      have hh : Continuous (fun p : P => (p.2 g).2.val) :=
        continuous_subtype_val.comp hw.snd
      exact (isClosed_eq hw.fst continuous_const).inter
        (hpow.preimage (continuous_const.sub ((hcont j).comp (hr.mul hh))))
    have hSnonempty (n : ℕ) : (S n).Nonempty := by
      obtain ⟨m, hnm, r, hr⟩ := hb n
      choose i h hc using hr
      exact ⟨(r, fun g => (i g, h g)), fun g j => Ideal.pow_le_pow_right hnm (hc g j)⟩
    have hSdecreasing (n : ℕ) : S (n + 1) ⊆ S n :=
      fun _ hp g j => Ideal.pow_le_pow_right (Nat.le_succ n) (hp g j)
    have hSzero : IsCompact (S 0) := (hSclosed 0).isCompact
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S hSdecreasing hSnonempty hSzero hSclosed
    refine ⟨p.1, fun g => ⟨(p.2 g).1, (p.2 g).2, hx (funext fun j => ?_)⟩⟩
    apply sub_eq_zero.mp
    have hm : x g j - x (p.1 (p.2 g).1 * (p.2 g).2.val) j ∈
        ⨅ n : ℕ, maximalIdeal A ^ n :=
      Ideal.mem_iInf.mpr fun n => (Set.mem_iInter.mp hp n : p ∈ S n) g j
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top', Ideal.mem_bot] at hm
  refine ⟨fun I _ => ⟨boundedToExact I, exactToBounded I⟩, ?_⟩
  constructor
  · intro hopen
    refine ⟨G ⧸ H, H.quotient_finite_of_isOpen hopen, exactToBounded _ ?_⟩
    obtain ⟨r, hr⟩ := (QuotientGroup.mk_surjective (s := H)).hasRightInverse
    refine ⟨r, fun g => ⟨(g : G ⧸ H), ⟨(r (g : G ⧸ H))⁻¹ * g,
      QuotientGroup.eq.mp (hr (g : G ⧸ H))⟩, ?_⟩⟩
    simp
  · rintro ⟨I, hI, hb⟩
    obtain ⟨r, hr⟩ := boundedToExact I hb
    haveI : Finite (G ⧸ H) := Finite.of_surjective (fun i : I => (r i : G ⧸ H)) (by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨i, h, rfl⟩ := hr g
      exact ⟨i, (QuotientGroup.mk_mul_of_mem (r i) h.property).symm⟩)
    haveI : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact H.isOpen_of_isClosed_of_finiteIndex hH
