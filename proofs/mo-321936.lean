import OMAStatements.S_mo_321936

open scoped Quaternion

open OMA.S_mo_321936

private theorem quatDim (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (I J K : Module.End ℝ V)
    (h : IsQuatTriple V I J K) : 4 ∣ Module.finrank ℝ V := by
  obtain ⟨hi, hj, hk, hij⟩ := h
  have hji : J * I = -K := by
    calc
      J * I = (I * I) * (J * I) * (J * J) := by rw [hi, hj]; simp
      _ = I * (K * K) * J := by rw [← hij]; noncomm_ring
      _ = -K := by rw [hk, ← hij]; simp
  let b : QuaternionAlgebra.Basis (Module.End ℝ V) (-1 : ℝ) 0 (-1) :=
    ⟨I, J, K, by simpa using hi, by simpa using hj, hij, by simpa using hji⟩
  let f : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ V := b.liftHom
  letI : Module ℍ[ℝ] V := Module.compHom V f.toRingHom
  letI : IsScalarTower ℝ ℍ[ℝ] V := ⟨fun r q x => by
    change f (r • q) x = r • f q x
    rw [map_smul]
    rfl⟩
  simpa only [Quaternion.finrank_eq_four] using Module.finrank_dvd_finrank_right ℝ ℍ[ℝ] V

private theorem symDim : Module.finrank ℂ symMat4C = 10 := by
  let U := {p : Fin 4 × Fin 4 // p.1 ≤ p.2}
  let expand (v : U → ℂ) (i j : Fin 4) :=
    if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), (le_of_not_ge h)⟩
  have hsym (v : U → ℂ) (i j : Fin 4) : expand v j i = expand v i j := by
    by_cases hij : i ≤ j <;> by_cases hji : j ≤ i
    · obtain rfl := le_antisymm hij hji
      rfl
    · simp [expand, hij, hji]
    · simp [expand, hij, hji]
    · exact (hji (le_of_not_ge hij)).elim
  let e : symMat4C ≃ₗ[ℂ] (U → ℂ) :=
    { toFun := fun M p => M.val p.val.1 p.val.2
      invFun := fun v => ⟨expand v, Matrix.ext (hsym v)⟩
      left_inv := by
        intro M
        apply Subtype.ext
        ext i j
        change expand (fun p => M.val p.val.1 p.val.2) i j = M.val i j
        have hm : M.val.transpose = M.val := M.property
        have hv := congrFun (congrFun hm i) j
        by_cases h : i ≤ j <;> simp [expand, h, Matrix.transpose_apply] at hv ⊢
        exact hv
      right_inv := by
        intro v
        funext p
        exact dif_pos p.property
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  decide

private theorem planeBall (a : Fin 3 → ℝ) (c : ℝ) (ha : a ≠ 0) :
    (eucPlane a c ∩ kleinBall).Nonempty ↔
      c ^ 2 < a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  let s := a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2
  have hs : 0 < s := by
    by_contra! h
    apply ha
    funext i
    have h0 : a 0 = 0 := by dsimp [s] at h; nlinarith [sq_nonneg (a 1), sq_nonneg (a 2)]
    have h1 : a 1 = 0 := by dsimp [s] at h; nlinarith [sq_nonneg (a 0), sq_nonneg (a 2)]
    have h2 : a 2 = 0 := by dsimp [s] at h; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    fin_cases i <;> assumption
  change _ ↔ c ^ 2 < s
  constructor
  · rintro ⟨x, hx, hb⟩
    change a 0 * x 0 + a 1 * x 1 + a 2 * x 2 = c at hx
    change x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 1 at hb
    have hc : c ^ 2 ≤ s * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      rw [← hx]
      dsimp [s]
      nlinarith [sq_nonneg (a 0 * x 1 - a 1 * x 0),
        sq_nonneg (a 0 * x 2 - a 2 * x 0), sq_nonneg (a 1 * x 2 - a 2 * x 1)]
    exact hc.trans_lt (by simpa using mul_lt_mul_of_pos_left hb hs)
  · intro h
    refine ⟨fun i => a i * (c / s), ?_, ?_⟩
    · change a 0 * (a 0 * (c / s)) + a 1 * (a 1 * (c / s)) +
        a 2 * (a 2 * (c / s)) = c
      calc
        _ = s * (c / s) := by dsimp [s]; ring
        _ = c := mul_div_cancel₀ c hs.ne'
    · change (a 0 * (c / s)) ^ 2 + (a 1 * (c / s)) ^ 2 +
        (a 2 * (c / s)) ^ 2 < 1
      calc
        _ = c ^ 2 / s := by
          field_simp [hs.ne']
          dsimp [s]
        _ < 1 := (div_lt_one hs).2 h

theorem OMA.solution : type_of% @OMA.S_mo_321936.main := by
  refine ⟨quatDim, ?_, ?_, ?_, ?_, planeBall, ?_⟩
  · rintro V _ _ _ hd ⟨I, J, K, h⟩
    have := quatDim V I J K h
    omega
  · have hs := symDim
    have ht : Module.finrank ℂ sl4C = 15 := by
      let f := Matrix.traceLinearMap (Fin 4) ℂ ℂ
      have hf : Function.Surjective f := by
        intro c
        refine ⟨Matrix.diagonal ![c, 0, 0, 0], ?_⟩
        simp [f, Matrix.trace, Fin.sum_univ_succ]
      have he := LinearMap.finrank_range_add_finrank_ker f
      rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_self,
        Module.finrank_matrix] at he
      change _ + Module.finrank ℂ sl4C = _ at he
      norm_num at he
      omega
    norm_num [hs, ht, Module.finrank_pi]
  · intro x hx
    change (_ ↔ (x 0 / x 3) ^ 2 + (x 1 / x 3) ^ 2 + (x 2 / x 3) ^ 2 < 1) ∧
      (_ ↔ (x 0 / x 3) ^ 2 + (x 1 / x 3) ^ 2 + (x 2 / x 3) ^ 2 = 1)
    simp [minkQuad, div_pow, ← add_div, div_lt_one (sq_pos_of_ne_zero hx),
      div_eq_iff (pow_ne_zero 2 hx), one_mul, sub_neg, sub_eq_zero]
  · constructor
    · norm_num [minkMat, Matrix.det_diagonal, Fin.prod_univ_succ]
    · intro x hx he
      apply hx
      funext i
      have hi := congrFun he i
      simp [minkMat, Matrix.mulVec_diagonal] at hi
      fin_cases i <;> norm_num at hi ⊢ <;> linarith
  · dsimp only
    constructor
    · intro i
      fin_cases i <;> apply (planeBall _ _ (by
          intro h
          have hh := congrFun h 0
          norm_num at hh)).2
      · change (1 / 2 : ℝ) ^ 2 < 1 ^ 2 + 1 ^ 2 + 1 ^ 2
        norm_num
      · change (1 / 2 : ℝ) ^ 2 < 1 ^ 2 + (-1) ^ 2 + (-1) ^ 2
        norm_num
      · change (1 / 2 : ℝ) ^ 2 < (-1) ^ 2 + 1 ^ 2 + (-1) ^ 2
        norm_num
      · change (1 / 2 : ℝ) ^ 2 < (-1) ^ 2 + (-1) ^ 2 + 1 ^ 2
        norm_num
    · let A : Matrix (Fin 4) (Fin 4) ℚ :=
        !![1, 1, 1, -(1 / 2); 1, -1, -1, -(1 / 2);
           -1, 1, -1, -(1 / 2); -1, -1, 1, -(1 / 2)]
      suffices h : (A.map (Rat.castHom ℝ)).det ≠ 0 by
        convert h using 2
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;>
          first
          | change (1 : ℝ) = ((1 : ℚ) : ℝ)
            norm_num
          | change (-1 : ℝ) = ((-1 : ℚ) : ℝ)
            norm_num
          | change -(1 / 2 : ℝ) = ((-(1 / 2) : ℚ) : ℝ)
            norm_num
      change ((Rat.castHom ℝ).mapMatrix A).det ≠ 0
      rw [← RingHom.map_det]
      apply (map_ne_zero (Rat.castHom ℝ)).2
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
      change (((-1 : ℚ) ^ 0 * (1) * (
        (-1) * (-1) * (-(1 / 2)) - (-1) * (-(1 / 2)) * (1) - (-1) * (1) * (-(1 / 2))
        + (-1) * (-(1 / 2)) * (-1) + (-(1 / 2)) * (1) * (1) - (-(1 / 2)) * (-1) * (-1))) +
        ((-1 : ℚ) ^ 1 * (1) * (
        (1) * (-1) * (-(1 / 2)) - (1) * (-(1 / 2)) * (1) - (-1) * (-1) * (-(1 / 2))
        + (-1) * (-(1 / 2)) * (-1) + (-(1 / 2)) * (-1) * (1) - (-(1 / 2)) * (-1) * (-1))) +
        ((-1 : ℚ) ^ 2 * (1) * (
        (1) * (1) * (-(1 / 2)) - (1) * (-(1 / 2)) * (-1) - (-1) * (-1) * (-(1 / 2))
        + (-1) * (-(1 / 2)) * (-1) + (-(1 / 2)) * (-1) * (-1) - (-(1 / 2)) * (1) * (-1))) +
        ((-1 : ℚ) ^ 3 * (-(1 / 2)) * (
        (1) * (1) * (1) - (1) * (-1) * (-1) - (-1) * (-1) * (1)
        + (-1) * (-1) * (-1) + (-1) * (-1) * (-1) - (-1) * (1) * (-1)))) ≠ 0
      norm_num
