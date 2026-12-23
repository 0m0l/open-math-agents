import OMAReductions.R_arxiv_2505_23152_R1

open Filter Matrix
open scoped BigOperators Kronecker MatrixOrder Topology InnerProductSpace

namespace OMA.H1Proof

private def squaredNorm {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, (v i) ^ 2

private def vecProd {n : ℕ} (u : Fin n → ℝ) : Fin n × Fin n → ℝ :=
  fun ij => u ij.1 * u ij.2

private def eI (n : ℕ) : Fin n × Fin n → ℝ :=
  fun ij => if ij.1 = ij.2 then 1 else 0

private lemma squaredNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ squaredNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma squaredNorm_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < squaredNorm v := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private lemma squaredNorm_eq_dotProduct {n : ℕ} (v : Fin n → ℝ) :
    squaredNorm v = v ⬝ᵥ v := by
  simp [squaredNorm, dotProduct, sq]

private lemma eI_dotProduct_vecProd {n : ℕ} (u : Fin n → ℝ) :
    eI n ⬝ᵥ vecProd u = squaredNorm u := by
  simp only [dotProduct, eI, vecProd, squaredNorm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq]

private lemma squaredNorm_eq_norm_sq_toLp {n : ℕ} (v : Fin n → ℝ) :
    squaredNorm v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [squaredNorm, Real.norm_eq_abs, sq_abs]

private lemma kronecker_mulVec_vecProd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    (M ⊗ₖ M) *ᵥ vecProd u = vecProd (M *ᵥ u) := by
  ext ⟨i, j⟩
  calc ((M ⊗ₖ M) *ᵥ vecProd u) (i, j)
      = ∑ k : Fin n, ∑ l : Fin n, (M i k * M j l) * (u k * u l) := by
          simp [mulVec, dotProduct, kroneckerMap_apply, vecProd, Fintype.sum_prod_type]
    _ = ∑ k : Fin n, (M i k * u k) * ∑ l : Fin n, M j l * u l := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
    _ = (∑ k : Fin n, M i k * u k) * ∑ l : Fin n, M j l * u l := by
          rw [Finset.sum_mul]
    _ = vecProd (M *ᵥ u) (i, j) := by
          simp [vecProd, mulVec, dotProduct]

private lemma vecMulVec_mulVec {n : ℕ} (u w : Fin n → ℝ) :
    vecMulVec u u *ᵥ w = (u ⬝ᵥ w) • u := by
  ext i
  simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma transpose_list_prod {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℝ)) :
    (L.prod)ᵀ = (L.reverse.map transpose).prod := by
  induction L with
  | nil => simp
  | cons M Ms ih =>
    simp [List.prod_cons, transpose_mul, ih, List.reverse_cons, List.map_append, List.prod_append]

private lemma reverse_ofFn_eq {n : ℕ} {α : Type*} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun i : Fin n => f (Fin.rev i)) := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, Fin.rev]
  congr 1
  ext
  simp at hi1 ⊢
  omega

private lemma single_step_conj {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hBT : Bᵀ = B) (hBB : B * B = A) (v : Fin n → ℝ) (i : Fin n) :
    B *ᵥ Function.update v i (v i - (A *ᵥ v) i) =
      (1 - vecMulVec (B *ᵥ Pi.single i 1) (B *ᵥ Pi.single i 1)) *ᵥ (B *ᵥ v) := by
  have hupd : Function.update v i (v i - (A *ᵥ v) i) = v - (A *ᵥ v) i • Pi.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hupd, mulVec_sub, mulVec_smul, sub_mulVec, one_mulVec, vecMulVec_mulVec]
  have hdot : (B *ᵥ Pi.single i 1) ⬝ᵥ (B *ᵥ v) = (A *ᵥ v) i := by
    calc (B *ᵥ Pi.single i 1) ⬝ᵥ (B *ᵥ v)
        = (Pi.single i 1 ᵥ* Bᵀ) ⬝ᵥ (B *ᵥ v) := by rw [← vecMul_transpose]
      _ = (Pi.single i 1 ᵥ* B) ⬝ᵥ (B *ᵥ v) := by rw [hBT]
      _ = ((Pi.single i 1 ᵥ* B) ᵥ* B) ⬝ᵥ v := by rw [dotProduct_mulVec]
      _ = (Pi.single i 1 ᵥ* (B * B)) ⬝ᵥ v := by rw [vecMul_vecMul]
      _ = (Pi.single i 1 ᵥ* A) ⬝ᵥ v := by rw [hBB]
      _ = Pi.single i 1 ⬝ᵥ (A *ᵥ v) := by rw [← dotProduct_mulVec]
      _ = (A *ᵥ v) i := by simp [dotProduct, Pi.single_apply]
  rw [hdot]

private lemma foldl_step_conj {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hBT : Bᵀ = B) (hBB : B * B = A)
    (P : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ i, P i = 1 - vecMulVec (B *ᵥ Pi.single i 1) (B *ᵥ Pi.single i 1))
    (L : List (Fin n)) (y : Fin n → ℝ) :
    B *ᵥ (L.foldl (fun v i => Function.update v i (v i - (A *ᵥ v) i)) y) =
      (L.reverse.map P).prod *ᵥ (B *ᵥ y) := by
  induction L generalizing y with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    rw [ih, single_step_conj A B hBT hBB y a, ← hP a, mulVec_mulVec]

private lemma limit_lemma {ι : Type*} [Fintype ι] (α μ : ι → ℝ)
    (a f : ℕ → ℝ) (M_step c₁ c₂ normC : ℝ)
    (ha_eq : ∀ k, a k = ∑ j : ι, α j * (μ j) ^ k)
    (ha_nonneg : ∀ k, 0 ≤ a k)
    (ha_step : ∀ k, a (k + 1) ≤ M_step * a k)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf_bound : ∀ k, c₁ * a k ≤ f k ∧ f k ≤ c₂ * a k)
    (hμ_bound : ∀ j, |μ j| ≤ normC) (hnormC : 0 ≤ normC) :
    ∃ r : ℝ, Tendsto (fun k : ℕ => (f k) ^ (1 / (k : ℝ))) atTop (𝓝 r) ∧ r ≤ normC := by
  classical
  let R_vals : Finset ℝ := Finset.univ.image (fun j : ι => |μ j|)
  let c_pos (ρ : ℝ) : ℝ := ∑ j ∈ Finset.univ.filter (fun j : ι => μ j = ρ), α j
  let c_neg (ρ : ℝ) : ℝ := ∑ j ∈ Finset.univ.filter (fun j : ι => μ j = -ρ), α j
  have ha_decomp : ∀ k : ℕ, 1 ≤ k →
      a k = ∑ ρ ∈ R_vals.filter (fun ρ => 0 < ρ), (c_pos ρ * ρ ^ k + c_neg ρ * (-ρ) ^ k) := by
    intro k hk
    rw [ha_eq k]
    have hsplit : ∑ j : ι, α j * (μ j) ^ k =
        ∑ j ∈ Finset.univ.filter (fun j : ι => 0 < |μ j|), α j * (μ j) ^ k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, abs_nonpos_iff] at hj
      rw [hj, zero_pow (Nat.ne_of_gt hk), mul_zero]
    rw [hsplit]
    have hfiber : (Finset.univ.filter fun j : ι => 0 < |μ j|) =
        (R_vals.filter (fun ρ => 0 < ρ)).biUnion
          (fun ρ => Finset.univ.filter (fun j : ι => |μ j| = ρ)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, R_vals]
      constructor
      · intro hpos
        exact ⟨|μ j|, ⟨⟨j, rfl⟩, hpos⟩, rfl⟩
      · rintro ⟨ρ, ⟨_, hρ⟩, rfl⟩
        exact hρ
    rw [hfiber, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ρ hρ => ?_
      simp only [Finset.mem_filter, R_vals] at hρ
      have hρpos : 0 < ρ := hρ.2
      have hdisj : Disjoint (Finset.univ.filter (fun j : ι => μ j = ρ))
          (Finset.univ.filter (fun j : ι => μ j = -ρ)) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2
        linarith
      have hunion : Finset.univ.filter (fun j : ι => |μ j| = ρ) =
          Finset.univ.filter (fun j : ι => μ j = ρ) ∪
            Finset.univ.filter (fun j : ι => μ j = -ρ) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact abs_eq hρpos.le
      rw [hunion, Finset.sum_union hdisj]
      have s1 : ∑ j ∈ Finset.univ.filter (fun j : ι => μ j = ρ), α j * (μ j) ^ k =
          c_pos ρ * ρ ^ k := by
        simp only [c_pos, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [(Finset.mem_filter.mp hj).2]
      have s2 : ∑ j ∈ Finset.univ.filter (fun j : ι => μ j = -ρ), α j * (μ j) ^ k =
          c_neg ρ * (-ρ) ^ k := by
        simp only [c_neg, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [(Finset.mem_filter.mp hj).2]
      rw [s1, s2]
    · intro ρ₁ _ ρ₂ _ hne
      rw [Function.onFun, Finset.disjoint_filter]
      intro j _ h1 h2
      exact hne (h1.symm.trans h2)
  let R_active : Finset ℝ :=
    (R_vals.filter (fun ρ => 0 < ρ)).filter (fun ρ => c_pos ρ ≠ 0 ∨ c_neg ρ ≠ 0)
  have ha_active : ∀ k : ℕ, 1 ≤ k →
      a k = ∑ ρ ∈ R_active, (c_pos ρ * ρ ^ k + c_neg ρ * (-ρ) ^ k) := by
    intro k hk
    rw [ha_decomp k hk]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ρ hρ hna => ?_
    simp only [R_active, Finset.mem_filter, not_and, not_or, not_not] at hna
    rcases hna (Finset.mem_filter.mp hρ) with ⟨h1, h2⟩
    simp [h1, h2]
  by_cases hne : R_active.Nonempty
  · let ρ : ℝ := R_active.max' hne
    have hρ_mem : ρ ∈ R_active := R_active.max'_mem hne
    have hρ_vals : ρ ∈ R_vals := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ_mem).1).1
    have hρ_pos : 0 < ρ := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ_mem).1).2
    have hρ_coeff : c_pos ρ ≠ 0 ∨ c_neg ρ ≠ 0 := (Finset.mem_filter.mp hρ_mem).2
    have hρ_le_normC : ρ ≤ normC := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, R_vals] at hρ_vals
      rcases hρ_vals with ⟨j, hj⟩
      rw [← hj]
      exact hμ_bound j
    let err (k : ℕ) : ℝ :=
      ∑ ρ' ∈ R_active.erase ρ, (c_pos ρ' * (ρ' / ρ) ^ k + c_neg ρ' * (-(ρ' / ρ)) ^ k)
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      have hterm : ∀ ρ' ∈ R_active.erase ρ,
          Tendsto (fun k : ℕ => c_pos ρ' * (ρ' / ρ) ^ k + c_neg ρ' * (-(ρ' / ρ)) ^ k)
            atTop (𝓝 0) := by
        intro ρ' hρ'
        have hmem_ne : ρ' ≠ ρ := (Finset.mem_erase.mp hρ').1
        have hmem_act : ρ' ∈ R_active := (Finset.mem_erase.mp hρ').2
        have hρ'_pos : 0 < ρ' := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem_act).1).2
        have hρ'_lt : ρ' < ρ := lt_of_le_of_ne (R_active.le_max' ρ' hmem_act) hmem_ne
        have hratio_pos : 0 < ρ' / ρ := div_pos hρ'_pos hρ_pos
        have hratio_lt : ρ' / ρ < 1 := (div_lt_one hρ_pos).mpr hρ'_lt
        have ht1 : Tendsto (fun k : ℕ => (ρ' / ρ) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hratio_pos.le hratio_lt
        have ht2 : Tendsto (fun k : ℕ => (-(ρ' / ρ)) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by
            rw [abs_neg, abs_of_pos hratio_pos]; exact hratio_lt)
        simpa using (tendsto_const_nhds.mul ht1).add (tendsto_const_nhds.mul ht2)
      simpa using tendsto_finsetSum (R_active.erase ρ) hterm
    have ha_div_eq : ∀ k : ℕ, 1 ≤ k →
        a k / ρ ^ k = c_pos ρ + (-1 : ℝ) ^ k * c_neg ρ + err k := by
      intro k hk
      rw [ha_active k hk, ← Finset.add_sum_erase _ _ hρ_mem, add_div, Finset.sum_div]
      have hmain : (c_pos ρ * ρ ^ k + c_neg ρ * (-ρ) ^ k) / ρ ^ k =
          c_pos ρ + (-1 : ℝ) ^ k * c_neg ρ := by
        have hpow_ne : ρ ^ k ≠ 0 := pow_ne_zero k hρ_pos.ne'
        have hneg : (-ρ) ^ k = (-1 : ℝ) ^ k * ρ ^ k := by rw [← neg_one_mul ρ, mul_pow]
        rw [hneg]
        field_simp [hpow_ne]
      rw [hmain]
      congr 1
      refine Finset.sum_congr rfl fun ρ' _ => ?_
      have hpow_ne : ρ ^ k ≠ 0 := pow_ne_zero k hρ_pos.ne'
      have h1 : (ρ' / ρ) ^ k = ρ' ^ k / ρ ^ k := div_pow ρ' ρ k
      have h2 : (-(ρ' / ρ)) ^ k = (-ρ') ^ k / ρ ^ k := by rw [← neg_div, div_pow]
      rw [h1, h2]
      ring
    let L₁ : ℝ := c_pos ρ + c_neg ρ
    let L₂ : ℝ := c_pos ρ - c_neg ρ
    have heven_lim : Tendsto (fun m : ℕ => a (2 * (m + 1)) / ρ ^ (2 * (m + 1))) atTop (𝓝 L₁) := by
      have heq : (fun m : ℕ => a (2 * (m + 1)) / ρ ^ (2 * (m + 1))) =
          (fun m : ℕ => L₁ + err (2 * (m + 1))) := by
        ext m
        rw [ha_div_eq (2 * (m + 1)) (by omega), pow_mul, neg_one_sq, one_pow, one_mul]
      rw [heq]
      have hsub : Tendsto (fun m : ℕ => 2 * (m + 1)) atTop atTop := by
        refine tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
      simpa using tendsto_const_nhds.add (herr_lim.comp hsub)
    have hodd_lim : Tendsto (fun m : ℕ => a (2 * m + 1) / ρ ^ (2 * m + 1)) atTop (𝓝 L₂) := by
      have heq : (fun m : ℕ => a (2 * m + 1) / ρ ^ (2 * m + 1)) =
          (fun m : ℕ => L₂ + err (2 * m + 1)) := by
        ext m
        rw [ha_div_eq (2 * m + 1) (by omega), pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
          pow_one]
        ring
      rw [heq]
      have hsub : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop := by
        refine tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
      simpa using tendsto_const_nhds.add (herr_lim.comp hsub)
    have hL₁_nonneg : 0 ≤ L₁ :=
      ge_of_tendsto heven_lim (Eventually.of_forall fun m =>
        div_nonneg (ha_nonneg _) (pow_nonneg hρ_pos.le _))
    have hL₂_nonneg : 0 ≤ L₂ :=
      ge_of_tendsto hodd_lim (Eventually.of_forall fun m =>
        div_nonneg (ha_nonneg _) (pow_nonneg hρ_pos.le _))
    have hnot_both_zero : L₁ ≠ 0 ∨ L₂ ≠ 0 := by
      by_contra h
      push Not at h
      rcases h with ⟨h1, h2⟩
      have hpos0 : c_pos ρ = 0 := by linarith
      have hneg0 : c_neg ρ = 0 := by linarith
      exact hρ_coeff.elim (fun hc => hc hpos0) (fun hc => hc hneg0)
    have hL₂_pos : 0 < L₂ := by
      refine lt_of_le_of_ne hL₂_nonneg ?_
      intro hL₂_zero
      have hL₁_pos : 0 < L₁ := lt_of_le_of_ne hL₁_nonneg (by
        rcases hnot_both_zero with h | h
        · exact h.symm
        · exact absurd hL₂_zero.symm h)
      have hbound_even : ∀ m : ℕ,
          a (2 * (m + 1)) / ρ ^ (2 * (m + 1)) ≤
            (M_step / ρ) * (a (2 * m + 1) / ρ ^ (2 * m + 1)) := by
        intro m
        have hstep : a (2 * (m + 1)) ≤ M_step * a (2 * m + 1) := by
          have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
          rw [this]
          exact ha_step (2 * m + 1)
        have hpow_eq : ρ ^ (2 * (m + 1)) = ρ * ρ ^ (2 * m + 1) := by
          have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
          rw [this, pow_succ']
        rw [hpow_eq]
        calc a (2 * (m + 1)) / (ρ * ρ ^ (2 * m + 1))
            ≤ (M_step * a (2 * m + 1)) / (ρ * ρ ^ (2 * m + 1)) := by
              exact div_le_div_of_nonneg_right hstep (mul_nonneg hρ_pos.le (pow_nonneg hρ_pos.le _))
          _ = (M_step / ρ) * (a (2 * m + 1) / ρ ^ (2 * m + 1)) := by ring
      have hrhs_lim : Tendsto (fun m : ℕ => (M_step / ρ) * (a (2 * m + 1) / ρ ^ (2 * m + 1)))
          atTop (𝓝 0) := by
        simpa [← hL₂_zero] using (tendsto_const_nhds (x := M_step / ρ)).mul hodd_lim
      have hle : L₁ ≤ 0 := le_of_tendsto_of_tendsto' heven_lim hrhs_lim hbound_even
      linarith
    have hL₁_pos : 0 < L₁ := by
      refine lt_of_le_of_ne hL₁_nonneg ?_
      intro hL₁_zero
      have hbound_odd : ∀ m : ℕ,
          a (2 * (m + 1) + 1) / ρ ^ (2 * (m + 1) + 1) ≤
            (M_step / ρ) * (a (2 * (m + 1)) / ρ ^ (2 * (m + 1))) := by
        intro m
        have hstep : a (2 * (m + 1) + 1) ≤ M_step * a (2 * (m + 1)) := ha_step (2 * (m + 1))
        have hpow_eq : ρ ^ (2 * (m + 1) + 1) = ρ * ρ ^ (2 * (m + 1)) := pow_succ' ρ _
        rw [hpow_eq]
        calc a (2 * (m + 1) + 1) / (ρ * ρ ^ (2 * (m + 1)))
            ≤ (M_step * a (2 * (m + 1))) / (ρ * ρ ^ (2 * (m + 1))) := by
              exact div_le_div_of_nonneg_right hstep (mul_nonneg hρ_pos.le (pow_nonneg hρ_pos.le _))
          _ = (M_step / ρ) * (a (2 * (m + 1)) / ρ ^ (2 * (m + 1))) := by ring
      have hodd_shift : Tendsto (fun m : ℕ => a (2 * (m + 1) + 1) / ρ ^ (2 * (m + 1) + 1))
          atTop (𝓝 L₂) := hodd_lim.comp (tendsto_add_atTop_nat 1)
      have hrhs_lim : Tendsto (fun m : ℕ => (M_step / ρ) * (a (2 * (m + 1)) / ρ ^ (2 * (m + 1))))
          atTop (𝓝 0) := by
        simpa [← hL₁_zero] using (tendsto_const_nhds (x := M_step / ρ)).mul heven_lim
      have hle : L₂ ≤ 0 := le_of_tendsto_of_tendsto' hodd_shift hrhs_lim hbound_odd
      linarith
    let δ : ℝ := min L₁ L₂ / 2
    let Δ : ℝ := max L₁ L₂ + 1
    have hδ_pos : 0 < δ := half_pos (lt_min hL₁_pos hL₂_pos)
    have hΔ_pos : 0 < Δ := by positivity
    have herr_ev := (Metric.tendsto_atTop.mp herr_lim) (min (min L₁ L₂ / 2) 1)
      (lt_min (half_pos (lt_min hL₁_pos hL₂_pos)) one_pos)
    obtain ⟨N, hN⟩ := herr_ev
    have hbounds : ∀ k : ℕ, max N 1 ≤ k → δ * ρ ^ k ≤ a k ∧ a k ≤ Δ * ρ ^ k := by
      intro k hk
      have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
      have hkN : N ≤ k := le_trans (le_max_left N 1) hk
      have herr_k : |err k| < min (min L₁ L₂ / 2) 1 := by simpa [Real.dist_eq] using hN k hkN
      have h_abs1 : |err k| < min L₁ L₂ / 2 := lt_of_lt_of_le herr_k (min_le_left _ _)
      have h_abs2 : |err k| < 1 := lt_of_lt_of_le herr_k (min_le_right _ _)
      have h_lo_hi : δ ≤ a k / ρ ^ k ∧ a k / ρ ^ k ≤ Δ := by
        rw [ha_div_eq k hk1]
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have h1 : (-1 : ℝ) ^ (m + m) = 1 := by
            rw [← two_mul, pow_mul, neg_one_sq, one_pow]
          rw [h1, one_mul]
          have hL : c_pos ρ + c_neg ρ = L₁ := rfl
          rw [hL]
          have hmin : min L₁ L₂ ≤ L₁ := min_le_left _ _
          have hmax : L₁ ≤ max L₁ L₂ := le_max_left _ _
          have hlo := (abs_lt.mp h_abs1).1
          have hhi := (abs_lt.mp h_abs2).2
          dsimp only [δ, Δ]
          constructor <;> linarith
        · have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
            rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
          rw [h1]
          have hL : c_pos ρ + -1 * c_neg ρ = L₂ := by ring
          rw [hL]
          have hmin : min L₁ L₂ ≤ L₂ := min_le_right _ _
          have hmax : L₂ ≤ max L₁ L₂ := le_max_right _ _
          have hlo := (abs_lt.mp h_abs1).1
          have hhi := (abs_lt.mp h_abs2).2
          dsimp only [δ, Δ]
          constructor <;> linarith
      have hpow_pos : 0 < ρ ^ k := pow_pos hρ_pos k
      constructor
      · exact (le_div_iff₀ hpow_pos).mp h_lo_hi.1
      · exact (div_le_iff₀ hpow_pos).mp h_lo_hi.2
    let δ' : ℝ := c₁ * δ
    let Δ' : ℝ := c₂ * Δ
    have hδ'_pos : 0 < δ' := mul_pos hc₁ hδ_pos
    have hΔ'_pos : 0 < Δ' := mul_pos hc₂ hΔ_pos
    have hf_ev : ∀ᶠ k : ℕ in atTop,
        (δ' * ρ ^ k) ^ (1 / (k : ℝ)) ≤ (f k) ^ (1 / (k : ℝ)) ∧
          (f k) ^ (1 / (k : ℝ)) ≤ (Δ' * ρ ^ k) ^ (1 / (k : ℝ)) := by
      rw [eventually_atTop]
      refine ⟨max N 1, fun k hk => ?_⟩
      have hkb := hbounds k hk
      have hfb := hf_bound k
      have hk_pos : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      have h_lo_nonneg : 0 ≤ δ' * ρ ^ k := mul_nonneg hδ'_pos.le (pow_nonneg hρ_pos.le k)
      have hf_nonneg : 0 ≤ f k := le_trans (mul_nonneg hc₁.le (ha_nonneg k)) hfb.1
      constructor
      · exact Real.rpow_le_rpow h_lo_nonneg (by
          calc δ' * ρ ^ k = c₁ * (δ * ρ ^ k) := by ring
            _ ≤ c₁ * a k := mul_le_mul_of_nonneg_left hkb.1 hc₁.le
            _ ≤ f k := hfb.1) hk_pos
      · exact Real.rpow_le_rpow hf_nonneg (by
          calc f k ≤ c₂ * a k := hfb.2
            _ ≤ c₂ * (Δ * ρ ^ k) := mul_le_mul_of_nonneg_left hkb.2 hc₂.le
            _ = Δ' * ρ ^ k := by ring) hk_pos
    have h_const_rpow : ∀ c : ℝ, 0 < c →
        Tendsto (fun k : ℕ => (c * ρ ^ k) ^ (1 / (k : ℝ))) atTop (𝓝 ρ) := by
      intro c hc
      have h_eq : ∀ᶠ k : ℕ in atTop, (c * ρ ^ k) ^ (1 / (k : ℝ)) = c ^ (1 / (k : ℝ)) * ρ := by
        rw [eventually_atTop]
        refine ⟨1, fun k hk => ?_⟩
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Real.mul_rpow hc.le (pow_nonneg hρ_pos.le k), ← Real.rpow_natCast ρ k,
          ← Real.rpow_mul hρ_pos.le, mul_one_div_cancel hk0, Real.rpow_one]
      have hlim_c : Tendsto (fun k : ℕ => c ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
        have h_exp : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa [Real.rpow_zero] using
          (tendsto_const_nhds (x := c)).rpow h_exp (Or.inl hc.ne')
      refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
      simpa using hlim_c.mul tendsto_const_nhds
    refine ⟨ρ, tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (h_const_rpow δ' hδ'_pos) (h_const_rpow Δ' hΔ'_pos)
      (hf_ev.mono fun k hk => hk.1) (hf_ev.mono fun k hk => hk.2), hρ_le_normC⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have ha_zero : ∀ k : ℕ, 1 ≤ k → a k = 0 := by
      intro k hk
      rw [ha_active k hk, hne, Finset.sum_empty]
    have hf_ev : ∀ᶠ k : ℕ in atTop, (f k) ^ (1 / (k : ℝ)) = 0 := by
      rw [eventually_atTop]
      refine ⟨1, fun k hk => ?_⟩
      have hfb := hf_bound k
      have hk0 : (1 : ℝ) / (k : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      have ha0 : a k = 0 := ha_zero k hk
      simp only [ha0, mul_zero] at hfb
      have hfk : f k = 0 := le_antisymm hfb.2 hfb.1
      rw [hfk, Real.zero_rpow hk0]
    exact ⟨0, tendsto_const_nhds.congr' (EventuallyEq.symm hf_ev), hnormC⟩

end OMA.H1Proof

theorem OMA.solution : OMA.R_arxiv_2505_23152_R1.H1 := by
  intro n A hA x hx
  classical
  dsimp only
  let sweep (y : Fin n → ℝ) (p : Equiv.Perm (Fin n)) : Fin n → ℝ :=
    (List.ofFn fun i => p i).foldl
      (fun v i => Function.update v i (v i - (A *ᵥ v) i)) y
  let B := CFC.sqrt A
  let P (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
    let u := B *ᵥ Pi.single i 1
    1 - vecMulVec u u
  let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
  let C := ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn : n = 0 := by omega
    subst hn
    exact hx (Subsingleton.elim x 0)
  have hsqx_pos : 0 < OMA.H1Proof.squaredNorm x :=
    OMA.H1Proof.squaredNorm_pos_of_ne_zero hx
  have hB_psd : B.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hB_herm : B.IsHermitian := hB_psd.isHermitian
  have hBT : Bᵀ = B := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hB_herm.eq
  have hBB : B * B = A := CFC.sqrt_mul_sqrt_self A
  have h_sweep_conj : ∀ (y : Fin n → ℝ) (p : Equiv.Perm (Fin n)),
      B *ᵥ sweep y p = T p *ᵥ (B *ᵥ y) := by
    intro y p
    have hfold := OMA.H1Proof.foldl_step_conj A B hBT hBB P (fun _ => rfl)
      (List.ofFn fun i => p i) y
    have hlist : ((List.ofFn fun i => p i).reverse.map P) =
        (List.ofFn fun i => P (p i)).reverse := by
      rw [List.map_reverse, List.map_ofFn]
      rfl
    simpa [sweep, T, hlist] using hfold
  let z (k : ℕ) (order : Fin k → Equiv.Perm (Fin n)) : Fin n → ℝ :=
    B *ᵥ ((List.ofFn order).foldl sweep x)
  have hz_zero : ∀ (order : Fin 0 → Equiv.Perm (Fin n)), z 0 order = B *ᵥ x := by
    intro order
    simp [z]
  have hz_succ : ∀ (k : ℕ) (order : Fin (k + 1) → Equiv.Perm (Fin n)),
      z (k + 1) order = T (order (Fin.last k)) *ᵥ z k (fun i => order (Fin.castSucc i)) := by
    intro k order
    simp only [z]
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact h_sweep_conj _ _
  have h_quad : ∀ v : Fin n → ℝ,
      OMA.H1Proof.squaredNorm (B *ᵥ v) = v ⬝ᵥ (A *ᵥ v) := by
    intro v
    calc OMA.H1Proof.squaredNorm (B *ᵥ v)
        = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := OMA.H1Proof.squaredNorm_eq_dotProduct _
      _ = (v ᵥ* Bᵀ) ⬝ᵥ (B *ᵥ v) := by rw [← vecMul_transpose]
      _ = (v ᵥ* B) ⬝ᵥ (B *ᵥ v) := by rw [hBT]
      _ = ((v ᵥ* B) ᵥ* B) ⬝ᵥ v := by rw [dotProduct_mulVec]
      _ = (v ᵥ* (B * B)) ⬝ᵥ v := by rw [vecMul_vecMul]
      _ = (v ᵥ* A) ⬝ᵥ v := by rw [hBB]
      _ = v ⬝ᵥ (A *ᵥ v) := by rw [← dotProduct_mulVec]
  let bA := hA.isHermitian.eigenvectorBasis
  let lam := hA.isHermitian.eigenvalues
  have hn_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  let c₁ : ℝ := Finset.univ.inf' hn_ne lam
  let c₂ : ℝ := Finset.univ.sup' hn_ne lam
  have hc₁_pos : 0 < c₁ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hA.eigenvalues_pos i
  have hc₁_le_c₂ : c₁ ≤ c₂ :=
    (Finset.inf'_le lam hn_ne.choose_spec).trans (Finset.le_sup' lam hn_ne.choose_spec)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁_pos hc₁_le_c₂
  have h_quad_bounds : ∀ v : Fin n → ℝ,
      c₁ * OMA.H1Proof.squaredNorm v ≤ OMA.H1Proof.squaredNorm (B *ᵥ v) ∧
        OMA.H1Proof.squaredNorm (B *ᵥ v) ≤ c₂ * OMA.H1Proof.squaredNorm v := by
    intro v
    rw [h_quad v, OMA.H1Proof.squaredNorm_eq_norm_sq_toLp v]
    let ve : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hrepr : ve = ∑ i, ⟪bA i, ve⟫_ℝ • bA i := (bA.sum_repr' ve).symm
    have hAve : A.toEuclideanLin ve = ∑ i, (lam i * ⟪bA i, ve⟫_ℝ) • bA i := by
      conv_lhs => rw [hrepr]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmul : A.toEuclideanLin (bA i) = lam i • bA i := by
        ext j
        have := congr_fun (hA.isHermitian.mulVec_eigenvectorBasis i) j
        simpa [Matrix.toLpLin_apply] using this
      rw [hmul, smul_smul, mul_comm]
    have hinner_eq : v ⬝ᵥ (A *ᵥ v) = ⟪ve, A.toEuclideanLin ve⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, ve,
        Matrix.toLpLin_apply]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hdiag_sum : ⟪ve, A.toEuclideanLin ve⟫_ℝ = ∑ i, lam i * ⟪bA i, ve⟫_ℝ ^ 2 := by
      rw [hAve, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right]
      have hbi : ⟪ve, bA i⟫_ℝ = ⟪bA i, ve⟫_ℝ := real_inner_comm _ _
      rw [hbi]
      ring
    have hnorm_sum : ‖ve‖ ^ 2 = ∑ i, ⟪bA i, ve⟫_ℝ ^ 2 := by
      have h := bA.sum_inner_mul_inner ve ve
      have h1 : ‖ve‖ ^ 2 = ⟪ve, ve⟫_ℝ := (real_inner_self_eq_norm_sq ve).symm
      rw [h1, ← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm (bA i) ve, sq]
    rw [hinner_eq, hdiag_sum, hnorm_sum, Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ i)) (sq_nonneg _)
    · refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_right (Finset.le_sup' lam (Finset.mem_univ i)) (sq_nonneg _)
  have h_card : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (n.factorial : ℝ) := by
    simp [Fintype.card_perm, Fintype.card_fin]
  have h_expect : ∀ k : ℕ,
      ((n.factorial : ℝ)⁻¹) ^ k •
        ∑ order : Fin k → Equiv.Perm (Fin n), OMA.H1Proof.vecProd (z k order) =
          (C ^ k) *ᵥ OMA.H1Proof.vecProd (B *ᵥ x) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_smul, one_mulVec]
      rw [Fintype.sum_unique, hz_zero]
    | succ k ih =>
      let e := Fin.snocEquiv (fun _ : Fin (k + 1) => Equiv.Perm (Fin n))
      have hsum_eq : ∑ order : Fin (k + 1) → Equiv.Perm (Fin n),
          OMA.H1Proof.vecProd (z (k + 1) order) =
            (∑ p : Equiv.Perm (Fin n), T p ⊗ₖ T p) *ᵥ
              ∑ order' : Fin k → Equiv.Perm (Fin n), OMA.H1Proof.vecProd (z k order') := by
        rw [← e.sum_comp]
        simp only [Fintype.sum_prod_type]
        rw [sum_mulVec]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mulVec_sum]
        refine Finset.sum_congr rfl fun order' _ => ?_
        have he_apply : e (p, order') (Fin.last k) = p := by simp [e, Fin.snoc_last]
        have he_cast : (fun i : Fin k => e (p, order') (Fin.castSucc i)) = order' := by
          ext i
          simp [e, Fin.snoc_castSucc]
        rw [hz_succ k (e (p, order')), he_apply, he_cast, OMA.H1Proof.kronecker_mulVec_vecProd]
      rw [hsum_eq, pow_succ', mul_smul, ← mulVec_smul, ih, ← smul_mulVec, ← h_card]
      have hC_def : C = ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p := rfl
      rw [← hC_def, mulVec_mulVec, ← pow_succ']
  let a (k : ℕ) : ℝ :=
    ((n.factorial : ℝ)⁻¹) ^ k *
      ∑ order : Fin k → Equiv.Perm (Fin n), OMA.H1Proof.squaredNorm (z k order)
  have ha_dot : ∀ k : ℕ,
      a k = OMA.H1Proof.eI n ⬝ᵥ ((C ^ k) *ᵥ OMA.H1Proof.vecProd (B *ᵥ x)) := by
    intro k
    dsimp only [a]
    rw [← h_expect k, dotProduct_smul, smul_eq_mul, dotProduct_sum]
    congr 1
    refine Finset.sum_congr rfl fun order _ => (OMA.H1Proof.eI_dotProduct_vecProd (z k order)).symm
  have hP_symm : ∀ i : Fin n, (P i)ᵀ = P i := by
    intro i
    simp only [P, transpose_sub, transpose_one]
    congr 1
    ext r s
    simp [vecMulVec, mul_comm]
  let rev : Equiv.Perm (Fin n) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hT_transpose : ∀ p : Equiv.Perm (Fin n), (T p)ᵀ = T (p * rev) := by
    intro p
    simp only [T]
    rw [OMA.H1Proof.transpose_list_prod, List.reverse_reverse, List.map_ofFn]
    have hmap : (List.ofFn (fun i => (P (p i))ᵀ)) =
        (List.ofFn fun i => P ((p * rev) i)).reverse := by
      rw [OMA.H1Proof.reverse_ofFn_eq]
      congr 1
      ext i
      rw [hP_symm (p i)]
      simp [Equiv.Perm.mul_apply, rev, Fin.rev_rev]
    rw [← hmap]
    rfl
  have hC_herm : C.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [C, transpose_smul, transpose_sum]
    congr 1
    have hkronecker : ∀ p : Equiv.Perm (Fin n),
        (T p ⊗ₖ T p)ᵀ = T (p * rev) ⊗ₖ T (p * rev) := by
      intro p
      rw [← kroneckerMap_transpose, hT_transpose p]
    simp_rw [hkronecker]
    exact Fintype.sum_equiv (Equiv.mulRight rev) _ _ fun _ => rfl
  let bC := hC_herm.eigenvectorBasis
  let μ := hC_herm.eigenvalues
  let α : Fin n × Fin n → ℝ := fun j =>
    ⟪WithLp.toLp 2 (OMA.H1Proof.eI n), bC j⟫_ℝ *
      ⟪bC j, WithLp.toLp 2 (OMA.H1Proof.vecProd (B *ᵥ x))⟫_ℝ
  have ha_eig : ∀ k : ℕ, a k = ∑ j : Fin n × Fin n, α j * (μ j) ^ k := by
    intro k
    rw [ha_dot k]
    let eIe : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 (OMA.H1Proof.eI n)
    let v0e : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 (OMA.H1Proof.vecProd (B *ᵥ x))
    have hinner : OMA.H1Proof.eI n ⬝ᵥ ((C ^ k) *ᵥ OMA.H1Proof.vecProd (B *ᵥ x)) =
        ⟪eIe, (C ^ k).toEuclideanLin v0e⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, eIe, v0e,
        Matrix.toLpLin_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hC_bj : ∀ j, C.toEuclideanLin (bC j) = μ j • bC j := by
      intro j
      ext ij
      have := congr_fun (hC_herm.mulVec_eigenvectorBasis j) ij
      simpa [Matrix.toLpLin_apply] using this
    have hpow_lin : ∀ (m : ℕ) (v : EuclideanSpace ℝ (Fin n × Fin n)),
        (C ^ m).toEuclideanLin v = (C.toEuclideanLin ^ m) v := by
      intro m
      induction m with
      | zero =>
        intro v
        rw [pow_zero, pow_zero]
        ext ij
        simp
      | succ m ihm =>
        intro v
        rw [pow_succ', pow_succ', Module.End.mul_apply, ← ihm]
        ext ij
        simp [Matrix.toLpLin_apply]
    have hCk_bj : ∀ (j : Fin n × Fin n) (m : ℕ),
        (C.toEuclideanLin ^ m) (bC j) = (μ j) ^ m • bC j := by
      intro j m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hC_bj j, smul_smul, pow_succ', mul_comm]
    rw [hinner, hpow_lin k v0e]
    conv_lhs => rw [(bC.sum_repr' v0e).symm]
    simp only [map_sum, map_smul, hCk_bj _ k, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [α, eIe, v0e]
    ring
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := by
    intro k
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) k)
      (Finset.sum_nonneg fun _ _ => OMA.H1Proof.squaredNorm_nonneg _)
  let M_step : ℝ :=
    (n.factorial : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n), ‖(T p).toEuclideanLin.toContinuousLinearMap‖ ^ 2
  have ha_step : ∀ k : ℕ, a (k + 1) ≤ M_step * a k := by
    intro k
    let e := Fin.snocEquiv (fun _ : Fin (k + 1) => Equiv.Perm (Fin n))
    have hsum_step : ∑ order : Fin (k + 1) → Equiv.Perm (Fin n),
        OMA.H1Proof.squaredNorm (z (k + 1) order) ≤
          (∑ p : Equiv.Perm (Fin n), ‖(T p).toEuclideanLin.toContinuousLinearMap‖ ^ 2) *
            ∑ order' : Fin k → Equiv.Perm (Fin n), OMA.H1Proof.squaredNorm (z k order') := by
      rw [← e.sum_comp]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun order' _ => ?_
      have he_apply : e (p, order') (Fin.last k) = p := by simp [e, Fin.snoc_last]
      have he_cast : (fun i : Fin k => e (p, order') (Fin.castSucc i)) = order' := by
        ext i
        simp [e, Fin.snoc_castSucc]
      rw [hz_succ k (e (p, order')), he_apply, he_cast]
      rw [OMA.H1Proof.squaredNorm_eq_norm_sq_toLp, OMA.H1Proof.squaredNorm_eq_norm_sq_toLp]
      have hlin : WithLp.toLp 2 (T p *ᵥ z k order') =
          (T p).toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 (z k order')) := by
        ext i
        simp [Matrix.toLpLin_apply]
      rw [hlin]
      have hle := ContinuousLinearMap.le_opNorm
        (T p).toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 (z k order'))
      calc ‖(T p).toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 (z k order'))‖ ^ 2
          ≤ (‖(T p).toEuclideanLin.toContinuousLinearMap‖ *
              ‖WithLp.toLp 2 (z k order')‖) ^ 2 := by
            exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = ‖(T p).toEuclideanLin.toContinuousLinearMap‖ ^ 2 *
              ‖WithLp.toLp 2 (z k order')‖ ^ 2 := by ring
    calc a (k + 1)
        = ((n.factorial : ℝ)⁻¹) ^ (k + 1) *
            ∑ order : Fin (k + 1) → Equiv.Perm (Fin n),
              OMA.H1Proof.squaredNorm (z (k + 1) order) := rfl
      _ ≤ ((n.factorial : ℝ)⁻¹) ^ (k + 1) *
            ((∑ p : Equiv.Perm (Fin n), ‖(T p).toEuclideanLin.toContinuousLinearMap‖ ^ 2) *
              ∑ order' : Fin k → Equiv.Perm (Fin n),
                OMA.H1Proof.squaredNorm (z k order')) := by
          exact mul_le_mul_of_nonneg_left hsum_step
            (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
      _ = M_step * a k := by
          simp only [M_step, a, pow_succ']
          ring
  have hμ_bound : ∀ j : Fin n × Fin n, |μ j| ≤ ‖C.toEuclideanLin.toContinuousLinearMap‖ := by
    intro j
    have hnorm1 : ‖bC j‖ = 1 := bC.orthonormal.norm_eq_one j
    have hlin : C.toEuclideanLin.toContinuousLinearMap (bC j) = μ j • bC j := by
      ext ij
      have := congr_fun (hC_herm.mulVec_eigenvectorBasis j) ij
      simpa [Matrix.toLpLin_apply] using this
    have hle := ContinuousLinearMap.le_opNorm C.toEuclideanLin.toContinuousLinearMap (bC j)
    rw [hlin, norm_smul, Real.norm_eq_abs, hnorm1] at hle
    simpa using hle
  let f (k : ℕ) : ℝ :=
    ((∑ order : Fin k → Equiv.Perm (Fin n),
        OMA.H1Proof.squaredNorm ((List.ofFn order).foldl sweep x)) / (n.factorial : ℝ) ^ k) /
      OMA.H1Proof.squaredNorm x
  have hf_bound : ∀ k : ℕ,
      (1 / (c₂ * OMA.H1Proof.squaredNorm x)) * a k ≤ f k ∧
        f k ≤ (1 / (c₁ * OMA.H1Proof.squaredNorm x)) * a k := by
    intro k
    have hsum_bound :
        c₁ * ∑ order : Fin k → Equiv.Perm (Fin n),
            OMA.H1Proof.squaredNorm ((List.ofFn order).foldl sweep x) ≤
          ∑ order : Fin k → Equiv.Perm (Fin n), OMA.H1Proof.squaredNorm (z k order) ∧
        ∑ order : Fin k → Equiv.Perm (Fin n), OMA.H1Proof.squaredNorm (z k order) ≤
          c₂ * ∑ order : Fin k → Equiv.Perm (Fin n),
            OMA.H1Proof.squaredNorm ((List.ofFn order).foldl sweep x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      constructor
      · exact Finset.sum_le_sum fun order _ => (h_quad_bounds _).1
      · exact Finset.sum_le_sum fun order _ => (h_quad_bounds _).2
    have h1 : a k ≤ c₂ * OMA.H1Proof.squaredNorm x * f k := by
      simp only [a, f]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hsq_ne : OMA.H1Proof.squaredNorm x ≠ 0 := hsqx_pos.ne'
      have heq : c₂ * OMA.H1Proof.squaredNorm x *
          ((∑ order : Fin k → Equiv.Perm (Fin n),
              OMA.H1Proof.squaredNorm ((List.ofFn order).foldl sweep x)) *
            ((n.factorial : ℝ) ^ k)⁻¹ * (OMA.H1Proof.squaredNorm x)⁻¹) =
          ((n.factorial : ℝ)⁻¹) ^ k * (c₂ * ∑ order : Fin k → Equiv.Perm (Fin n),
            OMA.H1Proof.squaredNorm ((List.ofFn order).foldl sweep x)) := by
        rw [inv_pow]
        field_simp [hsq_ne]
      rw [heq]
      exact mul_le_mul_of_nonneg_left hsum_bound.2 (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) k)
    have h2 : c₁ * OMA.H1Proof.squaredNorm x * f k ≤ a k := by
      simp only [a, f]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hsq_ne : OMA.H1Proof.squaredNorm x ≠ 0 := hsqx_pos.ne'
      have heq : c₁ * OMA.H1Proof.squaredNorm x *
          ((∑ order : Fin k → Equiv.Perm (Fin n),
              OMA.H1Proof.squaredNorm ((List.ofFn order).foldl sweep x)) *
            ((n.factorial : ℝ) ^ k)⁻¹ * (OMA.H1Proof.squaredNorm x)⁻¹) =
          ((n.factorial : ℝ)⁻¹) ^ k * (c₁ * ∑ order : Fin k → Equiv.Perm (Fin n),
            OMA.H1Proof.squaredNorm ((List.ofFn order).foldl sweep x)) := by
        rw [inv_pow]
        field_simp [hsq_ne]
      rw [heq]
      exact mul_le_mul_of_nonneg_left hsum_bound.1 (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) k)
    constructor
    · rw [one_div, inv_mul_le_iff₀ (mul_pos hc₂_pos hsqx_pos)]
      exact h1
    · rw [one_div, le_inv_mul_iff₀ (mul_pos hc₁_pos hsqx_pos)]
      exact h2
  simpa [f, OMA.H1Proof.squaredNorm, sweep, B, P, T, C] using
    OMA.H1Proof.limit_lemma α μ a f M_step
      (1 / (c₂ * OMA.H1Proof.squaredNorm x))
      (1 / (c₁ * OMA.H1Proof.squaredNorm x))
      ‖C.toEuclideanLin.toContinuousLinearMap‖
      ha_eig ha_nonneg ha_step
      (one_div_pos.mpr (mul_pos hc₂_pos hsqx_pos))
      (one_div_pos.mpr (mul_pos hc₁_pos hsqx_pos))
      hf_bound hμ_bound (norm_nonneg _)
