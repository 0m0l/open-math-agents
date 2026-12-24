import OMAStatements.S_mo_74255

open AddMonoidAlgebra OMA.S_mo_74255

theorem OMA.solution : type_of% @OMA.S_mo_74255.main := by
  classical
  intro K M A W _ _ _ _ w B h
  have hw (u : M) : w (B u) = 0 := (h _).2 ⟨u, rfl⟩
  let s : A → M := fun a => if ha : w a = 0 then ((h a).1 ha).choose else 0
  have hs (a : A) (ha : w a = 0) : B (s a) = a := by
    simpa only [s, dif_pos ha] using ((h a).1 ha).choose_spec
  constructor
  · intro p
    constructor
    · intro hp
      let f : A × W → A := fun x => if x.2 = 0 then B (s x.1) else x.1
      refine ⟨mapDomain s p, ?_⟩
      change mapDomain B (mapDomain s p) = p
      calc
        _ = mapDomain f (mapDomain (fun a => (a, (0 : W))) p) := by
          clear hp
          induction p using AddMonoidAlgebra.induction_linear with
          | zero => simp
          | add x y hx hy => simp only [mapDomain_add, hx, hy]
          | single a r => simp [f]
        _ = mapDomain f (mapDomain (fun a => (a, w a)) p) := congrArg (mapDomain f) hp.symm
        _ = p := by
          clear hp
          induction p using AddMonoidAlgebra.induction_linear with
          | zero => simp
          | add x y hx hy => simp only [mapDomain_add, hx, hy]
          | single a r => by_cases ha : w a = 0 <;> simp [f, ha, hs a]
    · rintro ⟨q, rfl⟩
      change invariant w (mapDomain B q)
      unfold invariant
      induction q using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [mapDomain_add, hx, hy]
      | single a r => simp [hw]
  · apply le_antisymm
    · intro q hq
      change mapDomain B q = 0 at hq
      have aux (p : AddMonoidAlgebra K M) :
          p - mapDomain s (mapDomain B p) ∈ Ideal.span (relations K B) := by
        induction p using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy =>
          rw [mapDomain_add, mapDomain_add, add_sub_add_comm]
          exact Ideal.add_mem _ hx hy
        | single u r =>
          have hr : single u (1 : K) - single (s (B u)) 1 ∈ Ideal.span (relations K B) :=
            Ideal.subset_span ⟨u, s (B u), (hs _ (hw u)).symm, rfl⟩
          simpa [mul_sub] using Ideal.mul_mem_left _ (single (0 : M) r) hr
      simpa [hq] using aux q
    · rw [Ideal.span_le]
      rintro p ⟨u, v, huv, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub]
      change mapDomain B (single u (1 : K)) - mapDomain B (single v 1) = 0
      simp [huv]
