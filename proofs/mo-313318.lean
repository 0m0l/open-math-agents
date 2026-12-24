import OMAStatements.S_mo_313318

private lemma exists_fin_sum_tmul {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (t : TensorProduct R M N) :
    ∃ (k : ℕ) (ms : Fin k → M) (ns : Fin k → N),
      t = ∑ i : Fin k, TensorProduct.tmul R (ms i) (ns i) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul m n =>
    exact ⟨1, fun _ => m, fun _ => n, by simp⟩
  | add x y hx hy =>
    rcases hx with ⟨k1, ms1, ns1, rfl⟩
    rcases hy with ⟨k2, ms2, ns2, rfl⟩
    refine ⟨k1 + k2, Fin.addCases ms1 ms2, Fin.addCases ns1 ns2, ?_⟩
    rw [Fin.sum_univ_add]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_313318.main := by
  intro R M _ _ _
  constructor
  · rintro ⟨N, _, _, η, ε, h1, _⟩
    rcases exists_fin_sum_tmul (η 1) with ⟨k, ms, ns, hη⟩
    have hrecon : ∀ m : M, ∑ i : Fin k, ε (TensorProduct.tmul R (ns i) m) • ms i = m := by
      intro m
      have hm := h1 m
      have hstep :
          (TensorProduct.map η LinearMap.id) ((TensorProduct.lid R M).symm.toLinearMap m) =
            ∑ i : Fin k, TensorProduct.tmul R (TensorProduct.tmul R (ms i) (ns i)) m := by
        simp [TensorProduct.lid_symm_apply, hη, TensorProduct.sum_tmul]
      rw [hstep, map_sum, map_sum, map_sum] at hm
      simpa [TensorProduct.assoc_tmul, TensorProduct.rid_tmul] using hm
    let p : (Fin k → R) →ₗ[R] M :=
      { toFun := fun c => ∑ i : Fin k, c i • ms i
        map_add' := fun c1 c2 => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by simp [mul_smul, Finset.smul_sum] }
    let s : M →ₗ[R] (Fin k → R) :=
      { toFun := fun m i => ε (TensorProduct.tmul R (ns i) m)
        map_add' := fun m1 m2 => by
          ext i
          simp [TensorProduct.tmul_add]
        map_smul' := fun r m => by
          ext i
          simp [TensorProduct.tmul_smul] }
    have hps : p.comp s = LinearMap.id := by
      ext m
      exact hrecon m
    have hp : Function.Surjective p := fun m => ⟨s m, hrecon m⟩
    exact ⟨Module.Finite.of_surjective p hp, Module.Projective.of_split s p hps⟩
  · rintro ⟨hfin, hproj⟩
    rcases Module.Finite.exists_fin (R := R) (M := M) with ⟨k, v, hv⟩
    let p : (Fin k → R) →ₗ[R] M :=
      { toFun := fun c => ∑ i : Fin k, c i • v i
        map_add' := fun c1 c2 => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by simp [mul_smul, Finset.smul_sum] }
    have hp : Function.Surjective p := by
      intro m
      have hm : m ∈ Submodule.span R (Set.range v) := by
        rw [hv]
        trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hm
      rcases hm with ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    rcases Module.projective_lifting_property p LinearMap.id hp with ⟨s, hps⟩
    let f : Fin k → Module.Dual R M := fun i => (LinearMap.proj i).comp s
    let t0 : TensorProduct R M (Module.Dual R M) :=
      ∑ i : Fin k, TensorProduct.tmul R (v i) (f i)
    let η : R →ₗ[R] TensorProduct R M (Module.Dual R M) :=
      LinearMap.toSpanSingleton R (TensorProduct R M (Module.Dual R M)) t0
    let ε : TensorProduct R (Module.Dual R M) M →ₗ[R] R :=
      TensorProduct.lift (LinearMap.id : (M →ₗ[R] R) →ₗ[R] (M →ₗ[R] R))
    refine ⟨Module.Dual R M, inferInstance, inferInstance, η, ε, ?_, ?_⟩
    · intro m
      have hstep :
          (TensorProduct.map η LinearMap.id) ((TensorProduct.lid R M).symm.toLinearMap m) =
            ∑ i : Fin k, TensorProduct.tmul R (TensorProduct.tmul R (v i) (f i)) m := by
        simp [TensorProduct.lid_symm_apply, η, t0, TensorProduct.sum_tmul]
      rw [hstep, map_sum, map_sum, map_sum]
      have hcalc :
          ∑ i : Fin k, (TensorProduct.rid R M).toLinearMap
            ((TensorProduct.map LinearMap.id ε)
              ((TensorProduct.assoc R M (Module.Dual R M) M).toLinearMap
                (TensorProduct.tmul R (TensorProduct.tmul R (v i) (f i)) m))) =
          ∑ i : Fin k, s m i • v i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [TensorProduct.assoc_tmul, TensorProduct.rid_tmul, ε, f]
      rw [hcalc]
      exact congrArg (fun φ => φ m) hps
    · intro g
      have hstep :
          (TensorProduct.map LinearMap.id η) ((TensorProduct.rid R (Module.Dual R M)).symm.toLinearMap g) =
            ∑ i : Fin k, TensorProduct.tmul R g (TensorProduct.tmul R (v i) (f i)) := by
        simp [TensorProduct.rid_symm_apply, η, t0, TensorProduct.tmul_sum]
      rw [hstep, map_sum, map_sum, map_sum]
      ext m
      have hcalc :
          (∑ i : Fin k, (TensorProduct.lid R (Module.Dual R M)).toLinearMap
            ((TensorProduct.map ε LinearMap.id)
              ((TensorProduct.assoc R (Module.Dual R M) M (Module.Dual R M)).symm.toLinearMap
                (TensorProduct.tmul R g (TensorProduct.tmul R (v i) (f i)))))) m =
          ∑ i : Fin k, g (v i) * s m i := by
        rw [LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [TensorProduct.assoc_symm_tmul, TensorProduct.lid_tmul, ε, f]
      rw [hcalc]
      have hpm : ∑ i : Fin k, s m i • v i = m := congrArg (fun φ => φ m) hps
      calc
        ∑ i : Fin k, g (v i) * s m i = ∑ i : Fin k, s m i * g (v i) := by
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = g (∑ i : Fin k, s m i • v i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul]
        _ = g m := by rw [hpm]
