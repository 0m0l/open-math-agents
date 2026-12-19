import OMAStatements.S_mo_180305

open OMA.S_mo_180305 CliffordAlgebra Module Submodule

namespace OMA.S_mo_180305.H

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem qf_apply (x : V) : qf V x = inner ℝ x x := by
  simp [qf, LinearMap.BilinMap.toQuadraticMap_apply]

theorem polar_qf (a b : V) : QuadraticMap.polar (qf V) a b = 2 * inner ℝ a b := by
  simp only [QuadraticMap.polar, qf_apply, inner_add_left, inner_add_right]
  rw [real_inner_comm b a]; ring

theorem ι_comm (a b : V) :
    ι (qf V) a * ι (qf V) b = (2 * inner ℝ a b : ℝ) • (1 : CliffordAlgebra (qf V)) -
      ι (qf V) b * ι (qf V) a := by
  rw [ι_mul_ι_comm, polar_qf, Algebra.algebraMap_eq_smul_one]

/-- left contraction by `x` -/
noncomputable def K (Q : QuadraticForm ℝ V) (x : V) : CliffordAlgebra Q →ₗ[ℝ] CliffordAlgebra Q :=
  contractLeft (Q := Q) (innerₗ V x)

theorem K_ι_mul (Q : QuadraticForm ℝ V) (x a : V) (b : CliffordAlgebra Q) :
    K Q x (ι Q a * b) = inner ℝ x a • b - ι Q a * K Q x b := by
  unfold K
  rw [contractLeft_ι_mul]
  rfl

theorem K_algebraMap (Q : QuadraticForm ℝ V) (x : V) (r : ℝ) : K Q x (algebraMap ℝ _ r) = 0 := by
  unfold K
  rw [contractLeft_algebraMap]

theorem mul_ι_eq (x : V) (y : CliffordAlgebra (qf V)) :
    y * ι (qf V) x = ι (qf V) x * involute y - (2 : ℝ) • K (qf V) x (involute y) := by
  induction y using CliffordAlgebra.left_induction with
  | algebraMap r => simp [K_algebraMap (qf V), Algebra.commutes]
  | add a b ha hb =>
    rw [add_mul, ha, hb, map_add, map_add, mul_add, smul_add]; abel
  | ι_mul b a ih =>
    rw [mul_assoc, ih, map_mul, involute_ι, mul_sub, ← mul_assoc, ι_comm a x, neg_mul, map_neg,
      K_ι_mul (qf V)]
    simp only [sub_mul, smul_mul_assoc, one_mul, mul_smul_comm, mul_neg, smul_sub,
      smul_neg, mul_assoc, real_inner_comm a x]
    module

theorem K_zero_of_commute (z : CliffordAlgebra (qf V)) (hz : involute z = z)
    (hc : ∀ x : V, z * ι (qf V) x = ι (qf V) x * z) (x : V) : K (qf V) x z = 0 := by
  have h := mul_ι_eq x z
  rw [hz, hc x] at h
  have h2 : (2 : ℝ) • K (qf V) x z = 0 := by
    have := congrArg (fun t => ι (qf V) x * z - t) h
    simpa using this.symm
  rcases smul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact h3

section Ext

variable [FiniteDimensional ℝ V]

abbrev C0 (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  CliffordAlgebra (0 : QuadraticForm ℝ V)

omit [FiniteDimensional ℝ V] in
theorem ι_comm0 (a b : V) :
    ι (0 : QuadraticForm ℝ V) a * ι (0 : QuadraticForm ℝ V) b =
      -(ι (0 : QuadraticForm ℝ V) b * ι (0 : QuadraticForm ℝ V) a) := by
  rw [ι_mul_ι_comm]
  simp [QuadraticMap.polar]

noncomputable def word (l : List V) : C0 V := (l.map (ι (0 : QuadraticForm ℝ V))).prod

noncomputable def N : C0 V →ₗ[ℝ] C0 V :=
  ∑ i, (LinearMap.mulLeft ℝ (ι (0 : QuadraticForm ℝ V) (stdOrthonormalBasis ℝ V i))).comp
    (K (0 : QuadraticForm ℝ V) (stdOrthonormalBasis ℝ V i))

theorem N_apply (y : C0 V) : N y = ∑ i, ι (0 : QuadraticForm ℝ V) (stdOrthonormalBasis ℝ V i) *
    K (0 : QuadraticForm ℝ V) (stdOrthonormalBasis ℝ V i) y := by
  simp [N, LinearMap.sum_apply]

theorem N_word (l : List V) : N (word l) = (l.length : ℝ) • word l := by
  induction l with
  | nil =>
    have h2 : ∀ x : V, K (0 : QuadraticForm ℝ V) x (1 : C0 V) = 0 := fun x => by
      simpa using K_algebraMap (0 : QuadraticForm ℝ V) x 1
    have h3 : word ([] : List V) = 1 := by simp [word]
    simp [N_apply, h3, h2]
  | cons a l ih =>
    have h1 : word (a :: l) = ι (0 : QuadraticForm ℝ V) a * word l := by simp [word]
    rw [h1, N_apply]
    simp_rw [K_ι_mul, mul_sub, Finset.sum_sub_distrib]
    have e1 : ∑ i, ι (0 : QuadraticForm ℝ V) (stdOrthonormalBasis ℝ V i) *
        (inner ℝ (stdOrthonormalBasis ℝ V i) a • word l) = ι (0 : QuadraticForm ℝ V) a * word l := by
      have : ι (0 : QuadraticForm ℝ V) a = ∑ i, inner ℝ (stdOrthonormalBasis ℝ V i) a •
          ι (0 : QuadraticForm ℝ V) (stdOrthonormalBasis ℝ V i) := by
        conv_lhs => rw [← (stdOrthonormalBasis ℝ V).sum_repr' a]
        simp [map_sum]
      rw [this, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, smul_mul_assoc]
    have e2 : ∑ i, ι (0 : QuadraticForm ℝ V) (stdOrthonormalBasis ℝ V i) *
        (ι (0 : QuadraticForm ℝ V) a * K (0 : QuadraticForm ℝ V) (stdOrthonormalBasis ℝ V i) (word l))
        = -(ι (0 : QuadraticForm ℝ V) a * N (word l)) := by
      rw [N_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ι_comm0, neg_mul, mul_assoc]
    rw [e1, e2, ih]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, mul_smul_comm, sub_neg_eq_add]
    module

/-- span of words of length at most `M` -/
def SP (M : ℕ) : Submodule ℝ (C0 V) :=
  Submodule.span ℝ {w | ∃ l : List V, l.length ≤ M ∧ w = word l}

/-- span of words of length exactly `M` -/
def TP (M : ℕ) : Submodule ℝ (C0 V) :=
  Submodule.span ℝ {w | ∃ l : List V, l.length = M ∧ w = word l}

omit [FiniteDimensional ℝ V] in
theorem SP_mono {M M' : ℕ} (h : M ≤ M') : SP (V := V) M ≤ SP M' :=
  Submodule.span_mono fun _ ⟨l, hl, hw⟩ => ⟨l, hl.trans h, hw⟩

theorem N_SP (M : ℕ) (y : C0 V) (hy : y ∈ SP M) : N y ∈ SP M := by
  induction hy using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l, hl, rfl⟩ := hw
    rw [N_word]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem N_TP (M : ℕ) (y : C0 V) (hy : y ∈ TP M) : N y = (M : ℝ) • y := by
  induction hy using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l, hl, rfl⟩ := hw
    rw [N_word, hl]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul c a _ ha => rw [map_smul, ha, smul_comm]

omit [FiniteDimensional ℝ V] in
theorem SP_succ (M : ℕ) : SP (V := V) (M + 1) ≤ SP M ⊔ TP (M + 1) := by
  refine Submodule.span_le.mpr ?_
  rintro w ⟨l, hl, rfl⟩
  rcases Nat.lt_or_ge l.length (M + 1) with h | h
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨l, by omega, rfl⟩)
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨l, by omega, rfl⟩)

omit [FiniteDimensional ℝ V] in
theorem SP_zero (y : C0 V) (hy : y ∈ SP (V := V) 0) : ∃ c : ℝ, y = algebraMap ℝ _ c := by
  have : SP (V := V) 0 ≤ Submodule.span ℝ {(1 : C0 V)} := by
    refine Submodule.span_le.mpr ?_
    rintro w ⟨l, hl, rfl⟩
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    exact Submodule.subset_span (by simp [word])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (this hy)
  exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩

theorem SP_scalar (M : ℕ) : ∀ y ∈ SP (V := V) M, N y = 0 → ∃ c : ℝ, y = algebraMap ℝ _ c := by
  induction M with
  | zero => exact fun y hy _ => SP_zero y hy
  | succ M ih =>
    intro y hy hN
    obtain ⟨a, ha, t, ht, rfl⟩ := Submodule.mem_sup.mp (SP_succ M hy)
    have hN0 := hN
    have hNt := N_TP (M + 1) t ht
    have hNa := N_SP M a ha
    rw [map_add, hNt] at hN
    have : t = -(((M + 1 : ℕ) : ℝ)⁻¹) • N a := by
      have hne : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h1 : ((M + 1 : ℕ) : ℝ) • t = -(N a) := eq_neg_of_add_eq_zero_right hN
      calc t = (((M + 1 : ℕ) : ℝ)⁻¹) • (((M + 1 : ℕ) : ℝ) • t) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = _ := by rw [h1, smul_neg, neg_smul]
    have ht' : t ∈ SP (V := V) M := by
      rw [this]; exact Submodule.smul_mem _ _ hNa
    exact ih (a + t) (Submodule.add_mem _ ha ht') hN0

omit [FiniteDimensional ℝ V] in
theorem exists_SP (y : C0 V) : ∃ M, y ∈ SP (V := V) M := by
  induction y using CliffordAlgebra.left_induction with
  | algebraMap r =>
    refine ⟨0, ?_⟩
    have : algebraMap ℝ (C0 V) r = r • word ([] : List V) := by simp [word, Algebra.algebraMap_eq_smul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], by simp, rfl⟩)
  | add a b ha hb =>
    obtain ⟨M1, h1⟩ := ha
    obtain ⟨M2, h2⟩ := hb
    exact ⟨max M1 M2, Submodule.add_mem _ (SP_mono (le_max_left _ _) h1)
      (SP_mono (le_max_right _ _) h2)⟩
  | ι_mul a m ih =>
    obtain ⟨M, h⟩ := ih
    refine ⟨M + 1, ?_⟩
    have key : ∀ w ∈ SP (V := V) M, ι (0 : QuadraticForm ℝ V) m * w ∈ SP (V := V) (M + 1) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨l, hl, rfl⟩ := hw
        exact Submodule.subset_span ⟨m :: l, by simp; omega, by simp [word]⟩
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
    exact key a h

end Ext

theorem scalar_of_K [FiniteDimensional ℝ V] (y : CliffordAlgebra (qf V)) (hy : ∀ x, K (qf V) x y = 0) :
    ∃ c : ℝ, y = algebraMap ℝ _ c := by
  have h : LinearMap.BilinMap.toQuadraticMap (-(innerₗ V) : LinearMap.BilinForm ℝ V) =
      (0 : QuadraticForm ℝ V) - qf V := by
    refine QuadraticMap.ext fun x => ?_
    simp [LinearMap.BilinMap.toQuadraticMap_apply, qf_apply]
  let ψ := changeFormEquiv h
  have hK : ∀ (x : V) (y' : CliffordAlgebra (qf V)),
      ψ (K (qf V) x y') = K (0 : QuadraticForm ℝ V) x (ψ y') := fun x y' =>
    changeForm_contractLeft h (innerₗ V x) y'
  have hN : N (ψ y) = 0 := by
    rw [N_apply]
    simp [← hK, hy]
  obtain ⟨M, hM⟩ := exists_SP (ψ y)
  obtain ⟨c, hc⟩ := SP_scalar M _ hM hN
  refine ⟨c, ?_⟩
  apply ψ.injective
  rw [hc]
  simp [ψ, changeFormEquiv_apply, changeForm_algebraMap]


section Grp

noncomputable def rf (v : V) : V ≃ₗᵢ[ℝ] V := reflection (ℝ ∙ v)ᗮ

theorem ι_sq (v : V) (hv : ‖v‖ = 1) : ι (qf V) v * ι (qf V) v = 1 := by
  rw [ι_sq_scalar, qf_apply, real_inner_self_eq_norm_sq, hv]; simp

theorem rf_apply (v x : V) (hv : ‖v‖ = 1) : rf v x = x - (2 * inner ℝ v x) • v := by
  unfold rf
  rw [reflection_orthogonal_apply, reflection_singleton_apply, hv]
  simp [two_smul, two_mul, add_smul]

theorem conj_one (v x : V) (hv : ‖v‖ = 1) :
    ι (qf V) v * ι (qf V) x * ι (qf V) v = -ι (qf V) (rf v x) := by
  rw [ι_comm, sub_mul, mul_assoc, ι_sq v hv, rf_apply v x hv, map_sub, map_smul]
  simp [Algebra.smul_def]

noncomputable def W (l : List V) : CliffordAlgebra (qf V) := (l.map (ι (qf V))).prod

theorem W_cons (v : V) (l : List V) : W (v :: l) = ι (qf V) v * W l := by simp [W]

theorem W_append_single (l : List V) (v : V) : W (l ++ [v]) = W l * ι (qf V) v := by simp [W]

theorem W_mul_rev (l : List V) (hl : ∀ v ∈ l, ‖v‖ = 1) : W l * W l.reverse = 1 := by
  induction l with
  | nil => simp [W]
  | cons v l ih =>
    have hv : ‖v‖ = 1 := hl v (by simp)
    have hl' : ∀ w ∈ l, ‖w‖ = 1 := fun w hw => hl w (by simp [hw])
    rw [List.reverse_cons, W_append_single, W_cons, mul_assoc, ← mul_assoc (W l),
      ih hl', one_mul, ι_sq v hv]

theorem rev_mul_W (l : List V) (hl : ∀ v ∈ l, ‖v‖ = 1) : W l.reverse * W l = 1 := by
  have := W_mul_rev l.reverse (fun v hv => hl v (by simpa using hv))
  simpa using this

theorem reverse_W (l : List V) : reverse (W l) = W l.reverse := by
  induction l with
  | nil => simp [W]
  | cons v l ih =>
    rw [W_cons, reverse.map_mul, reverse_ι, ih, List.reverse_cons, W_append_single]

theorem conj_W (l : List V) (hl : ∀ v ∈ l, ‖v‖ = 1) (x : V) :
    W l * ι (qf V) x * W l.reverse =
      ((-1 : ℝ) ^ l.length) • ι (qf V) ((l.map rf).prod x) := by
  induction l generalizing x with
  | nil => simp [W]
  | cons v l ih =>
    have hv : ‖v‖ = 1 := hl v (by simp)
    have hl' : ∀ w ∈ l, ‖w‖ = 1 := fun w hw => hl w (by simp [hw])
    rw [List.reverse_cons, W_append_single, W_cons]
    have : ι (qf V) v * W l * ι (qf V) x * (W l.reverse * ι (qf V) v) =
        ι (qf V) v * (W l * ι (qf V) x * W l.reverse) * ι (qf V) v := by
      simp only [mul_assoc]
    rw [this, ih hl' x, mul_smul_comm, smul_mul_assoc, conj_one v _ hv]
    simp [pow_succ]

theorem W_mem (l : List V) : W l ∈ evenOdd (qf V) (l.length : ZMod 2) := by
  induction l with
  | nil => simpa [W] using SetLike.one_mem_graded (evenOdd (qf V))
  | cons v l ih =>
    rw [W_cons]
    have := SetLike.mul_mem_graded (ι_mem_evenOdd_one (qf V) v) ih
    have e : (((v :: l).length : ℕ) : ZMod 2) = 1 + (l.length : ZMod 2) := by
      simp [add_comm]
    rw [e]
    exact this

theorem W_mem_even (l : List V) (hl : Even l.length) : W l ∈ even (qf V) := by
  have h := W_mem l
  rw [(ZMod.natCast_eq_zero_iff_even).mpr hl] at h
  exact h


theorem det_rf [FiniteDimensional ℝ V] (v : V) (hv : ‖v‖ = 1) :
    LinearMap.det (rf v).toLinearEquiv.toLinearMap = -1 := by
  have h := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ v)ᗮ
  have hv0 : v ≠ 0 := by
    intro h0; rw [h0] at hv; simp at hv
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv0, pow_one] at h
  exact h

theorem det_prod [FiniteDimensional ℝ V] (l : List V) (hl : ∀ v ∈ l, ‖v‖ = 1) :
    LinearMap.det (l.map rf).prod.toLinearEquiv.toLinearMap = (-1) ^ l.length := by
  induction l with
  | nil =>
    have : (1 : V ≃ₗᵢ[ℝ] V).toLinearEquiv.toLinearMap = LinearMap.id := rfl
    simp [this]
  | cons v l ih =>
    have hv : ‖v‖ = 1 := hl v (by simp)
    have hl' : ∀ w ∈ l, ‖w‖ = 1 := fun w hw => hl w (by simp [hw])
    have e : ((rf v * (l.map rf).prod : V ≃ₗᵢ[ℝ] V)).toLinearEquiv.toLinearMap =
        (rf v).toLinearEquiv.toLinearMap * (l.map rf).prod.toLinearEquiv.toLinearMap := rfl
    rw [List.map_cons, List.prod_cons, e]
    change LinearMap.det (LinearMap.comp _ _) = _
    rw [LinearMap.det_comp, det_rf v hv, ih hl']
    simp [pow_succ, mul_comm]

theorem rf_zero : rf (0 : V) = 1 := by
  ext x
  have h : (reflection (ℝ ∙ (0 : V))ᗮ) x = x :=
    (reflection_eq_self_iff x).mpr (by simp)
  exact h

theorem rf_smul (c : ℝ) (hc : c ≠ 0) (v : V) : rf (c • v) = rf v := by
  ext x
  unfold rf
  rw [reflection_orthogonal_apply, reflection_orthogonal_apply, reflection_singleton_apply,
    reflection_singleton_apply]
  simp only [inner_smul_left, norm_smul, smul_smul]
  have hc2 : c ≠ 0 := hc
  by_cases hv : v = 0
  · simp [hv]
  · have : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    simp only [Real.norm_eq_abs, conj_trivial, RCLike.ofReal_real_eq_id, id_eq]
    rw [mul_pow, sq_abs]
    congr 2
    field_simp

theorem normalize_list (l : List V) :
    ∃ l' : List V, (∀ v ∈ l', ‖v‖ = 1) ∧ (l.map rf).prod = (l'.map rf).prod := by
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons v l ih =>
    obtain ⟨l', h1, h2⟩ := ih
    by_cases hv : v = 0
    · refine ⟨l', h1, ?_⟩
      simp [hv, rf_zero, h2]
    · refine ⟨(‖v‖⁻¹ • v) :: l', ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact norm_smul_inv_norm hv
        · exact h1 w hw
      · rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
          rf_smul _ (inv_ne_zero (norm_ne_zero_iff.mpr hv)), h2]

theorem main_aux [FiniteDimensional ℝ V] (hV : 0 < finrank ℝ V) (u : CliffordAlgebra (qf V))
    (hev : u ∈ CliffordAlgebra.even (qf V)) (hu1 : reverse u * u = 1)
    (hrot : ∃ φ : V ≃ₗᵢ[ℝ] V, LinearMap.det φ.toLinearEquiv.toLinearMap = 1 ∧
      ∀ x : V, u * ι (qf V) x * reverse u = ι (qf V) (φ x)) :
    ∃ l : List V, Even l.length ∧ (∀ v ∈ l, ‖v‖ = 1) ∧
      u = (l.map (ι (qf V))).prod := by
  obtain ⟨φ, hdet, hφ⟩ := hrot
  obtain ⟨l0, -, hl0⟩ := LinearIsometryEquiv.reflections_generate_dim φ
  obtain ⟨l', hunits, hprod⟩ := normalize_list l0
  have heq : φ = (l'.map rf).prod := by rw [hl0, ← hprod]; rfl
  have hlen : Even l'.length := by
    have h := det_prod l' hunits
    rw [← heq, hdet] at h
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h.symm
  have h1 : W l' * W l'.reverse = 1 := W_mul_rev l' hunits
  have h2 : W l'.reverse * W l' = 1 := rev_mul_W l' hunits
  have hc : ∀ x, W l' * ι (qf V) x * W l'.reverse = ι (qf V) (φ x) := by
    intro x
    rw [conj_W l' hunits x, hlen.neg_one_pow, one_smul, heq]
  have hE : ∀ x, u * ι (qf V) x = ι (qf V) (φ x) * u := by
    intro x
    calc u * ι (qf V) x = u * ι (qf V) x * (reverse u * u) := by rw [hu1, mul_one]
      _ = (u * ι (qf V) x * reverse u) * u := by simp only [mul_assoc]
      _ = ι (qf V) (φ x) * u := by rw [hφ x]
  have hF : ∀ x, W l'.reverse * ι (qf V) (φ x) = ι (qf V) x * W l'.reverse := by
    intro x
    calc W l'.reverse * ι (qf V) (φ x) = W l'.reverse * (W l' * ι (qf V) x * W l'.reverse) := by
          rw [hc x]
      _ = (W l'.reverse * W l') * ι (qf V) x * W l'.reverse := by simp only [mul_assoc]
      _ = ι (qf V) x * W l'.reverse := by rw [h2, one_mul]
  have hzc : ∀ x, (W l'.reverse * u) * ι (qf V) x = ι (qf V) x * (W l'.reverse * u) := by
    intro x
    calc (W l'.reverse * u) * ι (qf V) x = W l'.reverse * (u * ι (qf V) x) := by rw [mul_assoc]
      _ = W l'.reverse * (ι (qf V) (φ x) * u) := by rw [hE x]
      _ = (W l'.reverse * ι (qf V) (φ x)) * u := by rw [mul_assoc]
      _ = ι (qf V) x * W l'.reverse * u := by rw [hF x]
      _ = ι (qf V) x * (W l'.reverse * u) := by rw [mul_assoc]
  have hWev : W l'.reverse ∈ CliffordAlgebra.even (qf V) :=
    W_mem_even _ (by simpa using hlen)
  have hzev : W l'.reverse * u ∈ CliffordAlgebra.even (qf V) :=
    (CliffordAlgebra.even (qf V)).mul_mem hWev hev
  have hzev' : W l'.reverse * u ∈ evenOdd (qf V) 0 := hzev
  have hinv : involute (W l'.reverse * u) = W l'.reverse * u := involute_eq_of_mem_even hzev'
  obtain ⟨c, hcz⟩ := scalar_of_K _ (K_zero_of_commute _ hinv hzc)
  have hu : u = W l' * algebraMap ℝ _ c := by
    rw [← hcz, ← mul_assoc, h1, one_mul]
  have hcc : c * c = 1 := by
    have hrev : reverse u = algebraMap ℝ _ c * W l'.reverse := by
      rw [hu, reverse.map_mul, reverse_W, reverse.commutes]
    have h3 : algebraMap ℝ (CliffordAlgebra (qf V)) (c * c) = algebraMap ℝ _ 1 := by
      calc algebraMap ℝ (CliffordAlgebra (qf V)) (c * c)
          = algebraMap ℝ _ c * (W l'.reverse * W l') * algebraMap ℝ _ c := by
            rw [h2, mul_one, map_mul]
        _ = reverse u * u := by rw [hrev, hu]; simp only [mul_assoc]
        _ = algebraMap ℝ _ 1 := by rw [hu1, map_one]
    exact (algebraMap ℝ (CliffordAlgebra (qf V))).injective h3
  rcases mul_self_eq_one_iff.mp hcc with hc1 | hc1
  · refine ⟨l', hlen, hunits, ?_⟩
    rw [hu, hc1, map_one, mul_one]
    rfl
  · have : Nontrivial V := Module.finrank_pos_iff.mp hV
    obtain ⟨w0, hw0⟩ := exists_ne (0 : V)
    have hw : ‖‖w0‖⁻¹ • w0‖ = 1 := norm_smul_inv_norm hw0
    set w : V := ‖w0‖⁻¹ • w0
    refine ⟨l' ++ [w, -w], ?_, ?_, ?_⟩
    · simpa [Nat.even_add] using hlen
    · intro v hv
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | rfl | rfl
      · exact hunits v hv
      · exact hw
      · simpa using hw
    · have : ((l' ++ [w, -w]).map (ι (qf V))).prod = W l' * (ι (qf V) w * ι (qf V) (-w)) := by
        simp [W]
      rw [this, map_neg, mul_neg, ι_sq w hw, hu, hc1, map_neg, map_one]

end Grp

end OMA.S_mo_180305.H

theorem OMA.solution : type_of% @OMA.S_mo_180305.main := by
  intro V _ _ _ hV u hev hu1 _ hrot
  exact OMA.S_mo_180305.H.main_aux hV u hev hu1 hrot
