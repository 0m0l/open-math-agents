import OMAStatements.S_mo_350207

open OMA.S_mo_350207

namespace MO350207

open ContinuousLinearMap

lemma real_bound (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    (m : ℝ) * (t * (1 - t) ^ m) ≤ 1 := by
  have h1 : 1 + (m : ℝ) * t ≤ (1 + t) ^ m := one_add_mul_le_pow (by linarith) m
  have h2 : (0 : ℝ) ≤ (1 - t) ^ m := pow_nonneg (by linarith) m
  have h3 : ((1 + t) * (1 - t)) ^ m ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  have h4 : (1 + (m : ℝ) * t) * (1 - t) ^ m ≤ (1 + t) ^ m * (1 - t) ^ m :=
    mul_le_mul_of_nonneg_right h1 h2
  have h5 : (1 + t) ^ m * (1 - t) ^ m = ((1 + t) * (1 - t)) ^ m := (mul_pow _ _ _).symm
  have h6 : (1 + (m : ℝ) * t) * (1 - t) ^ m = (1 - t) ^ m + (m : ℝ) * (t * (1 - t) ^ m) := by
    ring
  linarith

lemma norm_mul_pow_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hA0 : 0 ≤ A) (M : ℝ) (hM : 0 < M) (hAM : ‖A‖ ≤ M)
    (m : ℕ) (hm : 1 ≤ m) :
    ‖A * (1 - M⁻¹ • A) ^ m‖ ≤ M / m := by
  have hcfc : cfc (fun x : ℝ => x * (1 - M⁻¹ * x) ^ m) A = A * (1 - M⁻¹ • A) ^ m := by
    have h1 : cfc (fun x : ℝ => 1 - M⁻¹ * x) A = 1 - M⁻¹ • A := by
      rw [cfc_sub (fun _ => (1 : ℝ)) (fun x => M⁻¹ * x) A, cfc_const_one ℝ A,
        cfc_const_mul_id M⁻¹ A]
    rw [cfc_mul (fun x : ℝ => x) (fun x => (1 - M⁻¹ * x) ^ m) A, cfc_id' ℝ A,
      cfc_pow (fun x : ℝ => 1 - M⁻¹ * x) m A, h1]
  rw [← hcfc]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine norm_cfc_le (by positivity) ?_
  intro x hx
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA0 hx
  have hxM : x ≤ M := by
    have := spectrum.norm_le_norm_of_mem hx
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self x).trans (this.trans hAM)
  have ht := real_bound (M⁻¹ * x) (by positivity) (by
    rw [inv_mul_le_iff₀ hM]; linarith) m
  rw [Real.norm_eq_abs, abs_of_nonneg (by
    have : 0 ≤ 1 - M⁻¹ * x := by
      have : M⁻¹ * x ≤ 1 := by rw [inv_mul_le_iff₀ hM]; linarith
      linarith
    positivity)]
  rw [le_div_iff₀ hm']
  have : x * (1 - M⁻¹ * x) ^ m * m = M * ((m : ℝ) * (M⁻¹ * x * (1 - M⁻¹ * x) ^ m)) := by
    field_simp
  rw [this]
  nlinarith

lemma mem_right_B {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (I : Submodule ℂ (H →L[ℂ] K)) (i : H →L[ℂ] K)
    (hi : ∀ x ∈ I, x ∘L (adjoint i ∘L i) ∈ I) (r : ℝ) :
    ∀ x ∈ I, ∀ k : ℕ, x ∘L ((1 - r • (adjoint i ∘L i) : H →L[ℂ] H) ^ k) ∈ I := by
  intro x hx k
  induction k with
  | zero => simpa [ContinuousLinearMap.one_def] using hx
  | succ k ih =>
    have h1 : x ∘L ((1 - r • (adjoint i ∘L i) : H →L[ℂ] H) ^ (k + 1))
        = (x ∘L ((1 - r • (adjoint i ∘L i) : H →L[ℂ] H) ^ k)) -
          r • ((x ∘L ((1 - r • (adjoint i ∘L i) : H →L[ℂ] H) ^ k)) ∘L (adjoint i ∘L i)) := by
      ext y
      simp [pow_succ, mul_def]
    rw [h1]
    exact I.sub_mem ih (I.smul_of_tower_mem r (hi _ ih))

lemma key {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial H]
    (V I : Submodule ℂ (H →L[ℂ] K)) (hIV : I ≤ V)
    (hI1 : ∀ i ∈ I, ∀ y ∈ V, ∀ x ∈ V, i ∘L (adjoint y) ∘L x ∈ I)
    (hI2 : ∀ x ∈ V, ∀ y ∈ V, ∀ i ∈ I, x ∘L (adjoint y) ∘L i ∈ I)
    (v : H →L[ℂ] K) (hv : v ∈ V) (i : H →L[ℂ] K) (hi : i ∈ I) :
    v ∘L (adjoint i) ∈ (StarAlgebra.adjoin ℂ
        {a : K →L[ℂ] K | ∃ x ∈ I, ∃ y ∈ I, a = x ∘L (adjoint y)}).topologicalClosure := by
  have hiV : i ∈ V := hIV hi
  have hAsa : IsSelfAdjoint (adjoint i ∘L i : H →L[ℂ] H) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    simp [adjoint_comp]
  have hA0 : (0 : H →L[ℂ] H) ≤ adjoint i ∘L i :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).2 (isPositive_adjoint_comp_self i)
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ‖i‖ ^ 2 + 1 := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMdef]; positivity
  have hAM : ‖(adjoint i ∘L i : H →L[ℂ] H)‖ ≤ M := by
    rw [norm_adjoint_comp_self, hMdef]; nlinarith [norm_nonneg i]
  obtain ⟨A, hAdef⟩ : ∃ A : H →L[ℂ] H, A = adjoint i ∘L i := ⟨_, rfl⟩
  rw [← hAdef] at hAsa hA0 hAM
  obtain ⟨B, hBdef⟩ : ∃ B : H →L[ℂ] H, B = 1 - M⁻¹ • A := ⟨_, rfl⟩
  have hsm : IsSelfAdjoint (M⁻¹ • A) := by
    unfold IsSelfAdjoint
    rw [star_smul, star_trivial, hAsa.star_eq]
  have hBsa : IsSelfAdjoint B := by
    rw [hBdef]; exact (IsSelfAdjoint.one _).sub hsm
  have hcomm : Commute B A := by
    rw [hBdef]; exact (Commute.one_left A).sub_left ((Commute.refl A).smul_left _)
  have hGsa : ∀ n : ℕ, IsSelfAdjoint (∑ k ∈ Finset.range n, B ^ k) := by
    intro n
    unfold IsSelfAdjoint
    rw [star_sum]
    exact Finset.sum_congr rfl (fun k _ => (hBsa.pow k).star_eq)
  have hAI : ∀ x ∈ I, x ∘L (adjoint i ∘L i) ∈ I := by
    intro x hx
    have := hI1 x hx i hiV i hiV
    exact this
  have hBI : ∀ x ∈ I, ∀ k : ℕ, x ∘L (B ^ k) ∈ I := by
    intro x hx k
    rw [hBdef, hAdef]
    exact mem_right_B I i hAI M⁻¹ x hx k
  have hGI : ∀ n : ℕ, i ∘L (∑ k ∈ Finset.range n, B ^ k) ∈ I := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ContinuousLinearMap.comp_add]
      exact I.add_mem ih (hBI i hi n)
  have hvI : v ∘L adjoint i ∘L i ∈ I := hI2 v hv i hiV i hi
  have hgeo : ∀ n : ℕ, (M⁻¹ • A) * (∑ k ∈ Finset.range n, B ^ k) = 1 - B ^ n := by
    intro n
    have h1 : (1 : H →L[ℂ] H) - B = M⁻¹ • A := by rw [hBdef]; abel
    rw [← h1]
    exact mul_neg_geom_sum B n
  have hid : ∀ n : ℕ, v ∘L adjoint i =
      (M⁻¹ • (v ∘L adjoint i ∘L i)) ∘L adjoint (i ∘L (∑ k ∈ Finset.range n, B ^ k)) +
        v ∘L (B ^ n) ∘L adjoint i := by
    intro n
    ext x
    have h := congrArg (fun T : H →L[ℂ] H => T (adjoint i x)) (hgeo n)
    simp only [ContinuousLinearMap.mul_def, sub_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply] at h
    have hGad : adjoint (∑ k ∈ Finset.range n, B ^ k) = ∑ k ∈ Finset.range n, B ^ k :=
      ContinuousLinearMap.isSelfAdjoint_iff'.1 (hGsa n)
    rw [ContinuousLinearMap.adjoint_comp, hGad]
    simp only [add_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, smul_apply]
    rw [hAdef] at h
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, one_apply_eq_self]
      at h
    have h2 : v (M⁻¹ • adjoint i (i ((∑ k ∈ Finset.range n, B ^ k) (adjoint i x)))) =
        v (adjoint i x - (B ^ n) (adjoint i x)) := by rw [h]
    rw [map_smul_of_tower, map_sub] at h2
    rw [h2]
    simp
  have hmemS : ∀ n : ℕ, (M⁻¹ • (v ∘L adjoint i ∘L i)) ∘L adjoint (i ∘L (∑ k ∈ Finset.range n, B ^ k))
      ∈ (StarAlgebra.adjoin ℂ
        {a : K →L[ℂ] K | ∃ x ∈ I, ∃ y ∈ I, a = x ∘L (adjoint y)}).topologicalClosure := by
    intro n
    apply StarSubalgebra.le_topologicalClosure
    apply StarAlgebra.subset_adjoin
    exact ⟨_, I.smul_of_tower_mem _ hvI, _, hGI n, rfl⟩
  have hclosed : IsClosed ((StarAlgebra.adjoin ℂ
        {a : K →L[ℂ] K | ∃ x ∈ I, ∃ y ∈ I, a = x ∘L (adjoint y)}).topologicalClosure :
        Set (K →L[ℂ] K)) := by
    rw [StarSubalgebra.topologicalClosure_coe]; exact isClosed_closure
  have hnorm : ∀ n : ℕ, 1 ≤ n → (‖i ∘L (B ^ n)‖) * (‖i ∘L (B ^ n)‖) ≤ M / ((2 * n : ℕ) : ℝ) := by
    intro n hn
    have h1 : adjoint (i ∘L (B ^ n)) ∘L (i ∘L (B ^ n)) = A * B ^ (2 * n) := by
      have hBn : adjoint (B ^ n) = B ^ n := ContinuousLinearMap.isSelfAdjoint_iff'.1 (hBsa.pow n)
      rw [ContinuousLinearMap.adjoint_comp, hBn]
      have : ((B ^ n) ∘L adjoint i) ∘L (i ∘L (B ^ n)) = (B ^ n) * A * (B ^ n) := by
        rw [hAdef]; ext y; simp [ContinuousLinearMap.mul_def]
      rw [this, (hcomm.pow_left n).eq, mul_assoc, ← pow_add, two_mul]
    rw [← norm_adjoint_comp_self, h1]
    have h2 := norm_mul_pow_le A hAsa hA0 M hM hAM (2 * n) (by omega)
    rw [← hBdef] at h2
    exact h2
  rw [← SetLike.mem_coe, ← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n0, hn0⟩ := exists_nat_gt (M * ‖v‖ ^ 2 / ε ^ 2)
  refine ⟨_, hmemS (n0 + 1), ?_⟩
  have hd := sub_eq_of_eq_add' (hid (n0 + 1))
  rw [dist_eq_norm, hd]
  have hBn : adjoint (B ^ (n0 + 1)) = B ^ (n0 + 1) :=
    ContinuousLinearMap.isSelfAdjoint_iff'.1 (hBsa.pow (n0 + 1))
  have hadj : (B ^ (n0 + 1)) ∘L adjoint i = adjoint (i ∘L (B ^ (n0 + 1))) := by
    rw [ContinuousLinearMap.adjoint_comp, hBn]
  have hz := hnorm (n0 + 1) (by omega)
  have hle : ‖v ∘L (B ^ (n0 + 1)) ∘L adjoint i‖ ≤ ‖v‖ * ‖i ∘L (B ^ (n0 + 1))‖ := by
    rw [hadj]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
  have hNpos : (0 : ℝ) < ((2 * (n0 + 1) : ℕ) : ℝ) := by positivity
  have hε2 : 0 < ε ^ 2 := by positivity
  have hlt : (‖v‖ * ‖i ∘L (B ^ (n0 + 1))‖) ^ 2 < ε ^ 2 := by
    calc (‖v‖ * ‖i ∘L (B ^ (n0 + 1))‖) ^ 2
        = ‖v‖ ^ 2 * ((‖i ∘L (B ^ (n0 + 1))‖) * (‖i ∘L (B ^ (n0 + 1))‖)) := by ring
      _ ≤ ‖v‖ ^ 2 * (M / ((2 * (n0 + 1) : ℕ) : ℝ)) := by gcongr
      _ < ε ^ 2 := by
        rw [← mul_div_assoc, div_lt_iff₀ hNpos]
        rw [div_lt_iff₀ hε2] at hn0
        push_cast
        nlinarith [hn0, sq_nonneg ε, sq_nonneg ‖v‖]
  exact lt_of_le_of_lt hle (lt_of_pow_lt_pow_left₀ 2 hε.le hlt)

end MO350207

theorem OMA.solution : type_of% @OMA.S_mo_350207.main := by
  intro H K _ _ _ _ _ _ V I _ _ hIV hI1 hI2 v hv i hi
  rcases subsingleton_or_nontrivial H with hH | hH
  · have : i = 0 := ContinuousLinearMap.ext fun x => by
      rw [Subsingleton.elim x 0]; simp
    subst this
    simp
  · exact MO350207.key V I hIV hI1 hI2 v hv i hi
