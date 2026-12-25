import OMAStatements.S_mo_111979

open OMA.S_mo_111979

theorem OMA.solution : type_of% @OMA.S_mo_111979.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ r _ hr
    have hscalar (a : K) : Matrix.trace (Matrix.scalar (Fin r) a) = (r : K) * a := by
      simp [Matrix.trace, Matrix.scalar, Matrix.diagonal_apply]
    have hinj : Function.Injective (scalarTrace K r) := by
      intro a b h
      change (r : K) * a = (r : K) * b at h
      exact mul_left_cancel₀ hr h
    let tr := Matrix.traceLinearMap (Fin r) K K
    have htr (A : Matrix (Fin r) (Fin r) K) : tr A = Matrix.trace A := rfl
    have hsection (a : K) : tr (Matrix.scalar (Fin r) (a / (r : K))) = a := by
      rw [htr, hscalar, mul_comm, div_mul_cancel₀ _ hr]
    have hsurj : Function.Surjective tr := fun a => ⟨_, hsection a⟩
    refine ⟨hscalar, ⟨hinj, ?_⟩, LinearMap.ker_eq_bot.mpr hinj, ?_, ?_⟩
    · intro a
      refine ⟨a / (r : K), ?_⟩
      change (r : K) * (a / (r : K)) = a
      rw [mul_comm, div_mul_cancel₀ _ hr]
    · have hd := LinearMap.finrank_range_add_finrank_ker tr
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        Module.finrank_matrix] at hd
      change Module.finrank K (LinearMap.ker tr) = r ^ 2 - 1
      simp only [Fintype.card_fin, Module.finrank_self, mul_one] at hd
      rw [pow_two]
      omega
    · intro A
      let a := tr A / (r : K)
      refine ⟨a, ⟨A - Matrix.scalar (Fin r) a, ?_⟩, ?_⟩
      · change tr (A - Matrix.scalar (Fin r) a) = 0
        rw [map_sub, hsection (tr A), sub_self]
      · change A = Matrix.scalar (Fin r) a + (A - Matrix.scalar (Fin r) a)
        abel
  · intro K _ r hr
    constructor
    · intro u
      change Matrix.det (Matrix.scalar (Fin r) (u : K)) = 1 ↔ (u : K) ^ r = 1
      simp [Matrix.scalar, Matrix.det_diagonal]
    · let p : Polynomial K := Polynomial.X ^ r - 1
      have hp : p ≠ 0 := by
        intro h
        have hh := congrArg (fun q : Polynomial K => q.coeff r) h
        have hr0 : r ≠ 0 := by omega
        simp [p, Polynomial.coeff_sub, Polynomial.coeff_one] at hh
        rw [if_neg hr0, sub_zero] at hh
        exact one_ne_zero hh
      let f : muSubgroup K r → {a : K // a ∈ p.roots.toFinset} := fun u =>
        ⟨(u.1 : K), by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
          have hu : (u.1 : K) ^ r = 1 := u.2
          simp [p, hu]⟩
      exact Finite.of_injective f (fun a b h =>
        Subtype.ext (Units.ext (congrArg Subtype.val h)))
  · intro K _ E1 H1 E2 H2 _ _ _ _ _ _ _ _ _ _ tr1 tr2
    exact ⟨LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _),
      LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)⟩
  · intro K _ E0 E3 H0 H3 _ _ _ _ _ _ _ _ _ _ _ _ tr3 h0 hh0 h3 hh3 hs
    have hd := LinearMap.finrank_range_add_finrank_ker tr3
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, hh3, hh0, h3, h0] at hd
    have hz : Module.finrank K (LinearMap.ker tr3) = 0 := by omega
    exact ⟨Submodule.finrank_eq_zero.mp hz, hz⟩
  · intros
    omega
  · intros
    omega
