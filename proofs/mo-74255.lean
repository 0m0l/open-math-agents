import OMAStatements.S_mo_74255

open AddMonoidAlgebra OMA.S_mo_74255

theorem OMA.solution : type_of% @OMA.S_mo_74255.main := by
  classical
  intro K M A W _ _ _ _ w B gen
  let r := Function.invFun B
  have hr (u : M) : B (r (B u)) = B u := Function.invFun_eq ⟨u, rfl⟩
  constructor
  · intro p
    constructor
    · intro hp
      have support (a : A) (ha : a ∈ p.coeff.support) : ∃ u, B u = a := by
        apply (gen a).mp
        let g := fun a : A => (a, w a)
        have hg : Function.Injective g := fun _ _ h => congrArg Prod.fst h
        have hn : (mapDomain g p).coeff (g a) ≠ 0 := by
          change p.coeff.mapDomain g (g a) ≠ 0
          rw [Finsupp.mapDomain_apply hg]
          exact Finsupp.mem_support_iff.mp ha
        unfold invariant at hp
        rw [show mapDomain g p = _ from hp] at hn
        obtain ⟨b, hb⟩ := Finsupp.mem_range_of_mapDomain_ne_zero
          (f := fun a : A => (a, (0 : W))) (x := p.coeff) (b := g a) hn
        exact (congrArg Prod.snd hb).symm
      refine ⟨mapDomain r p, coeff_injective ?_⟩
      change Finsupp.mapDomain B (Finsupp.mapDomain r p.coeff) = p.coeff
      rw [← Finsupp.mapDomain_comp]
      exact (Finsupp.mapDomain_congr (g := id) fun a ha =>
        Function.invFun_eq (support a ha)).trans Finsupp.mapDomain_id
    · rintro ⟨q, rfl⟩
      apply coeff_injective
      change Finsupp.mapDomain (fun a => (a, w a)) (Finsupp.mapDomain B q.coeff) =
        Finsupp.mapDomain (fun a => (a, (0 : W))) (Finsupp.mapDomain B q.coeff)
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      apply Finsupp.mapDomain_congr
      intro u _
      exact Prod.ext rfl ((gen _).mpr ⟨u, rfl⟩)
  · apply le_antisymm
    · intro q hq
      have hzero : mapDomain B q = 0 := RingHom.mem_ker.mp hq
      -- Choose a common representative in each fibre and reduce term by term.
      have reduce (p : AddMonoidAlgebra K M) :
          p - mapDomain r (mapDomain B p) ∈ Ideal.span (relations K B) := by
        induction p using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy =>
          rw [mapDomain_add, mapDomain_add, add_sub_add_comm]
          exact Ideal.add_mem _ hx hy
        | single u c =>
          rw [mapDomain_single, mapDomain_single]
          have rel : single u 1 - single (r (B u)) 1 ∈ Ideal.span (relations K B) :=
            Ideal.subset_span ⟨u, r (B u), (hr u).symm, rfl⟩
          simpa [mul_sub] using Ideal.mul_mem_left _ (single (0 : M) c) rel
      simpa [hzero] using reduce q
    · apply Ideal.span_le.mpr
      rintro _ ⟨u, v, huv, rfl⟩
      rw [SetLike.mem_coe, RingHom.sub_mem_ker_iff]
      change mapDomain B (single u (1 : K)) = mapDomain B (single v (1 : K))
      rw [mapDomain_single, mapDomain_single, huv]
