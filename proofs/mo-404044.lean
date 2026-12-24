import OMAStatements.S_mo_404044

theorem OMA.solution : type_of% @OMA.S_mo_404044.main := by
  intro A _ _ I J
  let M : Ideal (reesAlgebra I) :=
    { carrier := { p : reesAlgebra I | ∀ k : ℕ, p.1.coeff k ∈ I ^ k * J }
      add_mem' := fun {p q} hp hq k => by
        change (p.1 + q.1).coeff k ∈ I ^ k * J
        rw [Polynomial.coeff_add]
        exact (I ^ k * J).add_mem (hp k) (hq k)
      zero_mem' := fun k => by
        change (0 : Polynomial A).coeff k ∈ I ^ k * J
        rw [Polynomial.coeff_zero]
        exact (I ^ k * J).zero_mem
      smul_mem' := fun p {q} hq k => by
        change (p.1 * q.1).coeff k ∈ I ^ k * J
        rw [Polynomial.coeff_mul]
        refine Submodule.sum_mem _ fun x hx => ?_
        have hsum : x.1 + x.2 = k := by simpa using hx
        have hp : p.1.coeff x.1 ∈ I ^ x.1 := (mem_reesAlgebra_iff I p.1).mp p.2 x.1
        have hq' : q.1.coeff x.2 ∈ I ^ x.2 * J := hq x.2
        have hmul : p.1.coeff x.1 * q.1.coeff x.2 ∈ I ^ x.1 * (I ^ x.2 * J) :=
          Ideal.mul_mem_mul hp hq'
        rwa [← mul_assoc, ← pow_add, hsum] at hmul }
  refine ⟨M, fun p => Iff.rfl, ?_⟩
  have hfg : Algebra.FiniteType A (reesAlgebra I) :=
    ⟨(Subalgebra.fg_top (reesAlgebra I)).mpr (reesAlgebra.fg (IsNoetherian.noetherian I))⟩
  have : IsNoetherianRing (reesAlgebra I) :=
    Algebra.FiniteType.isNoetherianRing A (reesAlgebra I)
  exact IsNoetherian.noetherian M
