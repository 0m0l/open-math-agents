import OMAStatements.S_mo_156496

open scoped BigOperators

namespace OMA.P_mo_156496

open OMA.S_mo_156496

lemma norm_sq_eq_inner {n : ℕ} (A : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖A.starProjection v‖ ^ 2 = inner ℝ v (A.starProjection v) := by
  have h1 : A.starProjection (A.starProjection v) = A.starProjection v :=
    A.starProjection_eq_self_iff.mpr (A.starProjection_apply_mem v)
  rw [← real_inner_self_eq_norm_sq, A.inner_starProjection_left_eq_right, h1]

lemma sum_sq {n : ℕ} (A : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∑ i : Fin n, ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2
      = (Module.finrank ℝ A : ℝ) := by
  have hp : LinearMap.IsProj A (A.starProjection : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) :=
    ⟨fun x => A.starProjection_apply_mem x, fun x hx => A.starProjection_eq_self_iff.mpr hx⟩
  have ht := hp.trace
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)] at ht
  rw [← ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_sq_eq_inner]
  simp [EuclideanSpace.basisFun_apply]

noncomputable def freq (n k j : ℕ) : ℝ := Real.pi * (2 * (j : ℝ) + 1 - k) / n

noncomputable def D (n k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun s t => (1 / (n : ℝ)) *
    ∑ j ∈ Finset.range k, Real.cos (freq n k j * (((s : ℕ) : ℝ) - ((t : ℕ) : ℝ)))

noncomputable def ee (n k j : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (((freq n k j * x : ℝ) : ℂ) * Complex.I)

lemma sin_sum_zero (n k : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range k, Real.sin (freq n k j * x) = 0 := by
  have h := Finset.sum_range_reflect (fun j => Real.sin (freq n k j * x)) k
  have h2 : ∑ j ∈ Finset.range k, Real.sin (freq n k (k - 1 - j) * x)
      = ∑ j ∈ Finset.range k, -Real.sin (freq n k j * x) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < k := Finset.mem_range.mp hj
    rw [← Real.sin_neg]
    congr 1
    unfold freq
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h2, Finset.sum_neg_distrib] at h
  linarith

lemma D_cexp (n k : ℕ) (s t : Fin n) :
    ((D n k s t : ℝ) : ℂ) = (1 / (n : ℂ)) * ∑ j ∈ Finset.range k,
      ee n k j (((s : ℕ) : ℝ) - ((t : ℕ) : ℝ)) := by
  simp only [ee, Complex.exp_mul_I, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sum, sin_sum_zero, D]
  push_cast
  ring

lemma geom_zero (n : ℕ) (hn : 0 < n) (d : ℤ) (hd : d ≠ 0) (hdn : |d| < n) :
    ∑ u : Fin n,
      Complex.exp ((((2 * Real.pi * d / n) * ((u : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) = 0 := by
  set x : ℂ := Complex.exp ((((2 * Real.pi * d / n) : ℝ) : ℂ) * Complex.I) with hx
  have hpow : ∀ u : ℕ, Complex.exp ((((2 * Real.pi * d / n) * (u : ℝ) : ℝ) : ℂ) * Complex.I)
      = x ^ u := by
    intro u
    rw [hx, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hxn : x ^ n = 1 := by
    rw [hx, ← Complex.exp_nat_mul]
    have : ((n : ℂ) * ((((2 * Real.pi * d / n) : ℝ) : ℂ) * Complex.I))
        = (d : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have hx1 : x ≠ 1 := by
    intro h1
    rw [hx, Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have him := congrArg Complex.im hm
    simp at him
    have hreal : (d : ℝ) = m * n := by
      field_simp at him
      nlinarith [Real.pi_pos]
    have hint : d = m * n := by exact_mod_cast hreal
    have hdvd : (n : ℤ) ∣ d := ⟨m, by rw [hint]; ring⟩
    exact hd (Int.eq_zero_of_abs_lt_dvd hdvd hdn)
  rw [Fin.sum_univ_eq_sum_range (fun i => x ^ i) n, geom_sum_eq hx1, hxn, sub_self, zero_div]

lemma inner_sum (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) (s t : Fin n) (j l : ℕ)
    (hj : j < k) (hl : l < k) :
    ∑ u : Fin n, ee n k j (((s : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * ee n k l (((u : ℕ) : ℝ) - ((t : ℕ) : ℝ))
      = if j = l then (n : ℂ) * ee n k j (((s : ℕ) : ℝ) - ((t : ℕ) : ℝ)) else 0 := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hsplit : ∀ u : Fin n,
      ee n k j (((s : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * ee n k l (((u : ℕ) : ℝ) - ((t : ℕ) : ℝ))
      = Complex.exp (((freq n k j * ((s : ℕ) : ℝ) - freq n k l * ((t : ℕ) : ℝ) : ℝ) : ℂ)
          * Complex.I)
        * Complex.exp ((((2 * Real.pi * ((((l : ℤ) - (j : ℤ) : ℤ)) : ℝ) / n)
            * ((u : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro u
    unfold ee
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    unfold freq
    push_cast
    field_simp
    ring
  simp_rw [hsplit]
  rw [← Finset.mul_sum]
  split_ifs with hjl
  · subst hjl
    simp only [sub_self, Int.cast_zero, mul_zero, zero_div, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    rw [mul_comm]
    unfold ee
    congr 3
    ring_nf
  · rw [geom_zero n hn _ (by omega) (by rw [abs_lt]; constructor <;> omega), mul_zero]

lemma D_mul (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) : D n k * D n k = D n k := by
  ext s t
  apply Complex.ofReal_injective
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, D_cexp]
  calc ∑ u : Fin n, (1 / (n : ℂ) * ∑ j ∈ Finset.range k, ee n k j (((s : ℕ) : ℝ) - ((u : ℕ) : ℝ)))
        * (1 / (n : ℂ) * ∑ l ∈ Finset.range k, ee n k l (((u : ℕ) : ℝ) - ((t : ℕ) : ℝ)))
      = (1 / (n : ℂ) * (1 / (n : ℂ))) * ∑ j ∈ Finset.range k, ∑ l ∈ Finset.range k,
          ∑ u : Fin n, ee n k j (((s : ℕ) : ℝ) - ((u : ℕ) : ℝ))
            * ee n k l (((u : ℕ) : ℝ) - ((t : ℕ) : ℝ)) := by
        simp_rw [mul_mul_mul_comm, Finset.sum_mul_sum]
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
    _ = (1 / (n : ℂ) * (1 / (n : ℂ))) * ∑ j ∈ Finset.range k,
          (n : ℂ) * ee n k j (((s : ℕ) : ℝ) - ((t : ℕ) : ℝ)) := by
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.sum_congr rfl fun l hl => inner_sum n k hn hk s t j l
          (Finset.mem_range.mp hj) (Finset.mem_range.mp hl)]
        rw [Finset.sum_ite_eq, if_pos hj]
    _ = 1 / (n : ℂ) * ∑ j ∈ Finset.range k, ee n k j (((s : ℕ) : ℝ) - ((t : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum]
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp

theorem solution_main' :
    ∀ n k : ℕ, 0 < n → k ≤ n →
      (∀ A : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ A = k →
          ∑ i : Fin n, ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 = (k : ℝ) ∧
          Real.sqrt ((k : ℝ) / n) ≤ incoherence A ∧ incoherence A ≤ 1) ∧
      (∃ A : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ A = k ∧
          incoherence A = Real.sqrt ((k : ℝ) / n)) ∧
      (1 ≤ k → ∃ A : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ A = k ∧
          incoherence A = 1) := by
  intro n k hn hk
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbdd : ∀ A : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      BddAbove (Set.range fun i : Fin n => ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖) :=
    fun A => (Set.finite_range _).bddAbove
  have hle1 : ∀ A : Submodule ℝ (EuclideanSpace ℝ (Fin n)), incoherence A ≤ 1 := by
    intro A
    unfold incoherence
    refine ciSup_le fun i => ?_
    calc _ ≤ ‖EuclideanSpace.single i (1 : ℝ)‖ := A.norm_starProjection_apply_le _
      _ = 1 := by simp
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    have hs := sum_sq A
    rw [hA] at hs
    refine ⟨hs, ?_, hle1 A⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) Finset.univ_nonempty
      (f := fun _ => (k : ℝ) / n)
      (g := fun i => ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2)
      (by
        rw [hs]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        rfl)
    calc Real.sqrt ((k : ℝ) / n)
        ≤ Real.sqrt (‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2) :=
          Real.sqrt_le_sqrt hi
      _ = ‖A.starProjection (EuclideanSpace.single i (1 : ℝ))‖ := Real.sqrt_sq (norm_nonneg _)
      _ ≤ incoherence A := le_ciSup (hbdd A) i
  · have hsymm : (Matrix.toEuclideanLin (D n k)).IsSymmetric := by
      rw [Matrix.isSymmetric_toEuclideanLin_iff]
      refine Matrix.IsHermitian.ext fun i j => ?_
      simp only [star_trivial, D]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Real.cos_neg]
      congr 1
      ring
    have hidem : IsIdempotentElem (Matrix.toEuclideanLin (D n k)) := by
      show Matrix.toEuclideanLin (D n k) * Matrix.toEuclideanLin (D n k)
        = Matrix.toEuclideanLin (D n k)
      apply LinearMap.ext
      intro x
      rw [Module.End.mul_apply]
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, D_mul n k hn hk]
    have hT : (Matrix.toEuclideanLin (D n k)).IsSymmetricProjection := ⟨hidem, hsymm⟩
    obtain ⟨_, hTeq⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hT
    have hdiag : ∀ i : Fin n,
        ‖(LinearMap.range (Matrix.toEuclideanLin (D n k))).starProjection
          (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 = (k : ℝ) / n := by
      intro i
      rw [norm_sq_eq_inner]
      have : (LinearMap.range (Matrix.toEuclideanLin (D n k))).starProjection
          (EuclideanSpace.single i (1 : ℝ))
          = Matrix.toEuclideanLin (D n k) (EuclideanSpace.single i (1 : ℝ)) :=
        (LinearMap.congr_fun hTeq _).symm
      rw [this, Matrix.toLpLin_apply]
      simp [EuclideanSpace.inner_single_left, D]
      field_simp
    have hsum := sum_sq (LinearMap.range (Matrix.toEuclideanLin (D n k)))
    simp_rw [hdiag] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hfin : Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin (D n k))) = k := by
      have h2 : (n : ℝ) * ((k : ℝ) / n) = k := by field_simp
      exact_mod_cast (hsum.symm.trans h2)
    refine ⟨_, hfin, ?_⟩
    unfold incoherence
    have : ∀ i : Fin n,
        ‖(LinearMap.range (Matrix.toEuclideanLin (D n k))).starProjection
          (EuclideanSpace.single i (1 : ℝ))‖ = Real.sqrt ((k : ℝ) / n) := fun i => by
      rw [← hdiag i, Real.sqrt_sq (norm_nonneg _)]
    simp_rw [this]
    exact ciSup_const
  · intro hk1
    let b : Fin k → EuclideanSpace ℝ (Fin n) :=
      fun j => EuclideanSpace.basisFun (Fin n) ℝ (Fin.castLE hk j)
    have hli : LinearIndependent ℝ b :=
      (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.linearIndependent.comp _
        (Fin.castLE_injective hk)
    refine ⟨Submodule.span ℝ (Set.range b), ?_, ?_⟩
    · rw [finrank_span_eq_card hli, Fintype.card_fin]
    · refine le_antisymm (hle1 _) ?_
      have hmem : EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
          ∈ Submodule.span ℝ (Set.range b) := by
        apply Submodule.subset_span
        exact ⟨⟨0, by omega⟩, by simp [b, EuclideanSpace.basisFun_apply]⟩
      calc (1 : ℝ) = ‖(Submodule.span ℝ (Set.range b)).starProjection
            (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ))‖ := by
            rw [Submodule.starProjection_eq_self_iff.mpr hmem]
            simp
        _ ≤ incoherence _ := le_ciSup (hbdd _) _

end OMA.P_mo_156496

theorem OMA.solution : type_of% @OMA.S_mo_156496.main := OMA.P_mo_156496.solution_main'
