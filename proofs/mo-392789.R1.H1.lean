import OMAReductions.R_mo_392789_R1
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #188847 by irreg.

namespace EntAux

open Matrix Finset

lemma conj_trace {n : ℕ} {R : Type} [CommRing R] (W Wi M : Matrix (Fin n) (Fin n) R)
    (h1 : Wi * W = 1) (h2 : W * Wi = 1) (m : ℕ) :
    trace ((W * M * Wi) * (1 - W * M * Wi) ^ m) = trace (M * (1 - M) ^ m) := by
  have hsub : (1 : Matrix (Fin n) (Fin n) R) - W * M * Wi = W * (1 - M) * Wi := by
    rw [mul_sub, sub_mul, mul_one, h2]
  have hpow : ∀ k : ℕ, (W * (1 - M) * Wi) ^ k = W * (1 - M) ^ k * Wi := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, mul_one, h2]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc W * (1 - M) ^ k * Wi * (W * (1 - M) * Wi)
          = W * (1 - M) ^ k * (Wi * W) * (1 - M) * Wi := by simp only [mul_assoc]
        _ = _ := by rw [h1, mul_one]; simp only [mul_assoc]
  rw [hsub, hpow]
  have e : W * M * Wi * (W * (1 - M) ^ m * Wi) = W * (M * (1 - M) ^ m) * Wi := by
    rw [show W * M * Wi * (W * (1 - M) ^ m * Wi) = W * M * (Wi * W) * (1 - M) ^ m * Wi by
      simp only [mul_assoc], h1, mul_one]
    simp only [mul_assoc]
  rw [e, mul_assoc, trace_mul_comm, mul_assoc, h1, mul_one]

lemma diag_trace {n : ℕ} {R : Type} [CommRing R] (μ : Fin n → R) (m : ℕ) :
    trace (diagonal μ * (1 - diagonal μ) ^ m) = ∑ i, μ i * (1 - μ i) ^ m := by
  rw [← diagonal_one, diagonal_sub, diagonal_pow, diagonal_mul_diagonal, trace_diagonal]
  simp

lemma log_series {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    HasSum (fun k : ℕ => μ * (1 - μ) ^ (k + 1) / (k + 1)) (-(μ * Real.log μ)) := by
  rcases h0.lt_or_eq with h | h
  · have hx : |1 - μ| < 1 := by rw [abs_lt]; constructor <;> linarith
    have := (Real.hasSum_pow_div_log_of_abs_lt_one hx).mul_left μ
    simp only [sub_sub_cancel] at this
    have e : (fun k : ℕ => μ * (1 - μ) ^ (k + 1) / (k + 1)) =
        fun k : ℕ => μ * ((1 - μ) ^ (k + 1) / (k + 1)) := by ext k; ring
    rw [e, show -(μ * Real.log μ) = μ * -Real.log μ by ring]; exact this
  · subst h; simp

lemma real_series {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosSemidef) (htr : X.trace = 1) :
    HasSum (fun k : ℕ => trace (X * (1 - X) ^ (k + 1)) / ((k:ℝ) + 1))
      (-(OMA.S_mo_392789.spectralEntropy X)) := by
  have hH := hX.1
  set ev := hH.eigenvalues with hev
  set W : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have h1 : star W * W = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have h2 : W * star W = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  have hXeq : X = W * diagonal ev * star W := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa using this
  have htr' : ∀ m, trace (X * (1 - X) ^ m) = ∑ i, ev i * (1 - ev i) ^ m := by
    intro m
    rw [hXeq, conj_trace W (star W) (diagonal ev) h1 h2, diag_trace]
  have hsum : ∑ i, ev i = 1 := by
    rw [← htr, hH.trace_eq_sum_eigenvalues]; simp [ev]
  have hnn : ∀ i, 0 ≤ ev i := fun i => hX.eigenvalues_nonneg i
  have hle : ∀ i, ev i ≤ 1 := fun i => by
    rw [← hsum]; exact single_le_sum (fun j _ => hnn j) (mem_univ i)
  have := hasSum_sum (s := univ) (fun i _ => log_series (hnn i) (hle i))
  rw [OMA.S_mo_392789.spectralEntropy, dif_pos hH, ← sum_neg_distrib]
  convert this using 1
  ext k
  rw [htr', sum_div]

lemma proj_trick {R : Type} [Ring R] (M P : R) (hMP : M * P = M) (hPP : P * P = P) (m : ℕ) :
    M * (1 - M) ^ m = M * (P - M) ^ m := by
  have hz : ∀ k : ℕ, M * (P - M) ^ k * (1 - P) = 0 := by
    intro k
    cases k with
    | zero => rw [pow_zero, mul_one, mul_sub, mul_one, hMP, sub_self]
    | succ k =>
      have : (P - M) * (1 - P) = 0 := by
        rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one, hPP, hMP]; abel
      rw [pow_succ, mul_assoc, mul_assoc, this, mul_zero, mul_zero]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, pow_succ, ← mul_assoc]
    have : (1 : R) - M = (P - M) + (1 - P) := by abel
    rw [this, mul_add, hz, add_zero]

def EntDiff {n : ℕ} (P : ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j, Differentiable ℂ (fun z => P z i j)

lemma ed_mul {n : ℕ} {P Q : ℂ → Matrix (Fin n) (Fin n) ℂ} (hP : EntDiff P) (hQ : EntDiff Q) :
    EntDiff (fun z => P z * Q z) := fun i j => by
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum (fun k _ => (hP i k).mul (hQ k j))

lemma ed_sub {n : ℕ} {P Q : ℂ → Matrix (Fin n) (Fin n) ℂ} (hP : EntDiff P) (hQ : EntDiff Q) :
    EntDiff (fun z => P z - Q z) := fun i j => by
  simp only [Matrix.sub_apply]
  exact (hP i j).sub (hQ i j)

lemma ed_const {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : EntDiff (fun _ => X) := fun i j =>
  differentiable_const _

lemma ed_pow {n : ℕ} {P : ℂ → Matrix (Fin n) (Fin n) ℂ} (hP : EntDiff P) (m : ℕ) :
    EntDiff (fun z => P z ^ m) := by
  induction m with
  | zero => simpa using ed_const 1
  | succ m ih => simpa only [pow_succ] using ed_mul ih hP

lemma ed_trace {n : ℕ} {P : ℂ → Matrix (Fin n) (Fin n) ℂ} (hP : EntDiff P) :
    Differentiable ℂ (fun z => trace (P z)) := by
  simp only [Matrix.trace, Matrix.diag]
  exact Differentiable.fun_sum (fun i _ => hP i i)

noncomputable def cx {n : ℕ} : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
  Complex.ofRealHom.mapMatrix

noncomputable def Tc {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  cx A + z • cx (B - A)

noncomputable def Fc {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  trace (Tc A B z * (1 - Tc A B z) ^ m)

lemma Fc_diff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : Differentiable ℂ (Fc A B m) := by
  have hT : EntDiff (Tc A B) := fun i j => by
    simp only [Tc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
  exact ed_trace (ed_mul hT (ed_pow (ed_sub (ed_const 1) hT) m))

lemma trace_cx {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : trace (cx X) = ((trace X : ℝ) : ℂ) := by
  simp [cx, Matrix.trace, Complex.ofReal_sum]

lemma Fc_real {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (s : ℝ) :
    Fc A B m (s : ℂ) = ((trace ((A + s • (B - A)) * (1 - (A + s • (B - A))) ^ m) : ℝ) : ℂ) := by
  have hT : Tc A B (s : ℂ) = cx (A + s • (B - A)) := by
    ext i j
    simp [Tc, cx]
  rw [Fc, hT, ← map_one cx, ← map_sub, ← map_pow, ← map_mul, trace_cx]

lemma ev_bounds {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosSemidef) (htr : X.trace = 1) :
    ∀ i, 0 ≤ hX.1.eigenvalues i ∧ hX.1.eigenvalues i ≤ 1 := by
  have hsum : ∑ i, hX.1.eigenvalues i = 1 := by
    rw [← htr, hX.1.trace_eq_sum_eigenvalues]; simp
  intro i
  refine ⟨hX.eigenvalues_nonneg i, ?_⟩
  rw [← hsum]; exact single_le_sum (fun j _ => hX.eigenvalues_nonneg j) (mem_univ i)

lemma psd_seg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : (A + s • (B - A)).PosSemidef := by
  have : A + s • (B - A) = (1 - s) • A + s • B := by module
  rw [this]; exact (hA.smul (by linarith)).add (hB.smul hs0)

lemma tr_seg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hAt : A.trace = 1) (hBt : B.trace = 1)
    (s : ℝ) : (A + s • (B - A)).trace = 1 := by
  simp [trace_add, trace_smul, trace_sub, hAt, hBt]

lemma cx_smul {n : ℕ} (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : cx (c • X) = (c : ℂ) • cx X := by
  ext i j; simp [cx]

lemma bound {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAt : A.trace = 1) (hBt : B.trace = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ r > 0, ∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ z : ℂ, dist z (t : ℂ) < r → ∀ m : ℕ, ‖Fc A B (m + 1) z‖ ≤ C * q ^ (m + 1) := by
  set T0 := A + t • (B - A) with hT0def
  have hT0 := psd_seg hA hB ht0.le ht1.le
  have hH := hT0.1
  set μ := hH.eigenvalues with hμdef
  set U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hUdef
  have h1 : star U * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have h2 : U * star U = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  have hspec : T0 = U * diagonal μ * star U := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa using this
  have hμ := ev_bounds T0 hT0 (tr_seg hAt hBt t)
  have hker : ∀ j, μ j = 0 → ∀ k, ((B - A) * U) k j = 0 := by
    intro j hj k
    set v : Fin n → ℝ := ⇑(hH.eigenvectorBasis j) with hvdef
    have hv : T0 *ᵥ v = 0 := by
      rw [hvdef, hH.mulVec_eigenvectorBasis j]
      have : hH.eigenvalues j = 0 := hj
      rw [this, zero_smul]
    have hcol : ((B - A) * U) k j = ((B - A) *ᵥ v) k := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hUdef, hvdef,
        Matrix.IsHermitian.eigenvectorUnitary_apply]
    have hTv : T0 *ᵥ v = (1 - t) • (A *ᵥ v) + t • (B *ᵥ v) := by
      rw [hT0def, add_mulVec, smul_mulVec, sub_mulVec]; module
    have ha := hA.dotProduct_mulVec_nonneg v
    have hb := hB.dotProduct_mulVec_nonneg v
    have h0 : (1 - t) * (star v ⬝ᵥ (A *ᵥ v)) + t * (star v ⬝ᵥ (B *ᵥ v)) = 0 := by
      have := congrArg (fun w => star v ⬝ᵥ w) hv
      simp only [hTv, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] at this
      exact this
    have ha0 : star v ⬝ᵥ (A *ᵥ v) = 0 := by nlinarith
    have hb0 : star v ⬝ᵥ (B *ᵥ v) = 0 := by nlinarith
    have hAv := (hA.dotProduct_mulVec_zero_iff v).mp ha0
    have hBv := (hB.dotProduct_mulVec_zero_iff v).mp hb0
    rw [hcol, sub_mulVec, hAv, hBv, sub_zero]; rfl
  obtain ⟨ε, hε0, hε1, hεμ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ i, μ i ≠ 0 → ε ≤ μ i := by
    by_cases hne : (univ.filter (fun i => μ i ≠ 0)).Nonempty
    · obtain ⟨i0, hi0, hmin⟩ := (univ.filter (fun i => μ i ≠ 0)).exists_min_image μ hne
      refine ⟨min (μ i0) 1, lt_min (lt_of_le_of_ne (hμ i0).1 (Ne.symm (mem_filter.mp hi0).2))
        one_pos, min_le_right _ _, fun i hi => (min_le_left _ _).trans
        (hmin i (mem_filter.mpr ⟨mem_univ _, hi⟩))⟩
    · exact ⟨1, one_pos, le_refl _, fun i hi => absurd ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩ hne⟩
  set Uc := cx U with hUc
  set Uci := cx (star U) with hUci
  have hc1 : Uci * Uc = 1 := by rw [hUc, hUci, ← map_mul, h1, map_one]
  have hc2 : Uc * Uci = 1 := by rw [hUc, hUci, ← map_mul, h2, map_one]
  set E2 := Uci * cx (B - A) * Uc with hE2
  set Dc := cx (diagonal μ) with hDc
  have hDcd : Dc = diagonal (fun i => (μ i : ℂ)) := by
    rw [hDc]; ext i j; simp [cx, diagonal_apply]; split_ifs <;> simp
  have hM : ∀ z : ℂ, Uci * Tc A B z * Uc = Dc + (z - t) • E2 := by
    intro z
    have hT : Tc A B z = cx T0 + (z - t) • cx (B - A) := by
      rw [Tc, hT0def, map_add, cx_smul]; module
    have hD : Uci * cx T0 * Uc = Dc := by
      rw [hUci, hUc, hDc, ← map_mul, ← map_mul, hspec]
      congr 1
      calc star U * (U * diagonal μ * star U) * U = (star U * U) * diagonal μ * (star U * U) := by
            simp only [mul_assoc]
        _ = diagonal μ := by rw [h1, one_mul, mul_one]
    rw [hT, mul_add, add_mul, hD, Matrix.mul_smul, Matrix.smul_mul]
  have hTc : ∀ z, Tc A B z = Uc * (Uci * Tc A B z * Uc) * Uci := by
    intro z
    calc Tc A B z = (Uc * Uci) * Tc A B z * (Uc * Uci) := by rw [hc2, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  set P : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => if μ i = 0 then (0:ℂ) else 1) with hP
  have hPP : P * P = P := by
    rw [hP, diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
  have hDP : Dc * P = Dc := by
    rw [hDcd, hP, diagonal_mul_diagonal]; congr 1; ext i; split_ifs with h <;> simp [h]
  have hEP : E2 * P = E2 := by
    ext i j
    rw [hP, mul_diagonal]
    split_ifs with h
    · rw [mul_zero]
      have : E2 = Uci * cx ((B - A) * U) := by rw [hE2, map_mul, mul_assoc]
      rw [this, Matrix.mul_apply]
      symm
      apply sum_eq_zero
      intro k _
      simp [cx, hker j h k]
    · rw [mul_one]
  have hF : ∀ z (m : ℕ), Fc A B m z = trace ((Dc + (z - t) • E2) * (P - (Dc + (z - t) • E2)) ^ m) := by
    intro z m
    rw [Fc, hTc z, conj_trace Uc Uci _ hc1 hc2, hM z]
    rw [proj_trick _ P (by rw [add_mul, Matrix.smul_mul, hDP, hEP]) hPP]
  letI : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  have htrace_le : ∀ X : Matrix (Fin n) (Fin n) ℂ, ‖trace X‖ ≤ n * ‖X‖ := by
    intro X
    have hii : ∀ i, ‖X i i‖ ≤ ‖X‖ := by
      intro i
      have : ‖X i i‖₊ ≤ ‖X‖₊ := by
        rw [Matrix.linfty_opNNNorm_def]
        exact (single_le_sum (f := fun j => ‖X i j‖₊) (fun _ _ => zero_le) (mem_univ i)).trans
          (le_sup (f := fun i => ∑ j, ‖X i j‖₊) (mem_univ i))
      exact_mod_cast this
    calc ‖trace X‖ = ‖∑ i, X i i‖ := rfl
      _ ≤ ∑ i, ‖X i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, ‖X‖ := sum_le_sum (fun i _ => hii i)
      _ = n * ‖X‖ := by simp
  have hPD : ‖P - Dc‖ ≤ 1 - ε := by
    rw [hP, hDcd, diagonal_sub, Matrix.linfty_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
    intro i
    by_cases h : μ i = 0
    · simp [h]; linarith
    · simp only [h, if_false]
      rw [show (1:ℂ) - (μ i : ℂ) = ((1 - μ i : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith [(hμ i).2])]
      linarith [hεμ i h]
  set r := ε / (2 * (‖E2‖ + 1)) with hr
  have hr0 : 0 < r := by positivity
  refine ⟨r, hr0, n * (‖Dc‖ + 1), 1 - ε / 2, by linarith, by linarith, ?_⟩
  intro z hz m
  have hzE : ‖z - t‖ * ‖E2‖ ≤ ε / 2 := by
    have h1' : ‖z - t‖ < r := by rw [← dist_eq_norm]; exact hz
    have : r * (‖E2‖ + 1) = ε / 2 := by rw [hr]; field_simp
    nlinarith [norm_nonneg E2, norm_nonneg (z - t)]
  have hMn : ‖Dc + (z - t) • E2‖ ≤ ‖Dc‖ + 1 := by
    calc ‖Dc + (z - t) • E2‖ ≤ ‖Dc‖ + ‖(z - t) • E2‖ := norm_add_le _ _
      _ ≤ ‖Dc‖ + ‖z - t‖ * ‖E2‖ := by gcongr; exact norm_smul_le _ _
      _ ≤ _ := by linarith
  have hPMn : ‖P - (Dc + (z - t) • E2)‖ ≤ 1 - ε / 2 := by
    rw [show P - (Dc + (z - t) • E2) = (P - Dc) - (z - t) • E2 by abel]
    calc ‖(P - Dc) - (z - t) • E2‖ ≤ ‖P - Dc‖ + ‖(z - t) • E2‖ := norm_sub_le _ _
      _ ≤ (1 - ε) + ‖z - t‖ * ‖E2‖ := by gcongr; exact norm_smul_le _ _
      _ ≤ _ := by linarith
  rw [hF]
  calc ‖trace ((Dc + (z - t) • E2) * (P - (Dc + (z - t) • E2)) ^ (m + 1))‖
      ≤ n * ‖(Dc + (z - t) • E2) * (P - (Dc + (z - t) • E2)) ^ (m + 1)‖ := htrace_le _
    _ ≤ n * (‖Dc + (z - t) • E2‖ * ‖(P - (Dc + (z - t) • E2)) ^ (m + 1)‖) := by
      gcongr; exact norm_mul_le _ _
    _ ≤ n * ((‖Dc‖ + 1) * (1 - ε / 2) ^ (m + 1)) := by
      gcongr
      calc ‖(P - (Dc + (z - t) • E2)) ^ (m + 1)‖ ≤ ‖P - (Dc + (z - t) • E2)‖ ^ (m + 1) :=
            norm_pow_le' _ (Nat.succ_pos m)
        _ ≤ _ := by gcongr
    _ = _ := by ring

theorem diffH1 : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 →
    ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun s : ℝ => OMA.S_mo_392789.spectralEntropy (A + s • (B-A))) t := by
  intro n A B hA hB hAt hBt t ht
  obtain ⟨r, hr0, C, q, hq0, hq1, hbd⟩ := bound hA hB hAt hBt ht.1 ht.2
  let G : ℂ → ℂ := fun z => ∑' k : ℕ, Fc A B (k + 1) z / ((k : ℂ) + 1)
  have hGd : DifferentiableOn ℂ G (Metric.ball (t : ℂ) r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm (u := fun k : ℕ => C * q ^ (k + 1))
    · simp only [pow_succ]
      exact ((summable_geometric_of_lt_one hq0 hq1).mul_right q).mul_left C
    · intro k
      exact ((Fc_diff A B (k + 1)).div_const _).differentiableOn
    · exact Metric.isOpen_ball
    · intro k w hw
      rw [norm_div]
      have h1 : (1 : ℝ) ≤ ‖(k : ℂ) + 1‖ := by
        rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        exact_mod_cast Nat.succ_pos k
      have h2 := hbd w hw k
      calc ‖Fc A B (k + 1) w‖ / ‖(k : ℂ) + 1‖ ≤ ‖Fc A B (k + 1) w‖ :=
            div_le_self (norm_nonneg _) h1
        _ ≤ _ := h2
  have hGt : DifferentiableAt ℂ G (t : ℂ) :=
    hGd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))
  have hd := hGt.hasDerivAt.real_of_complex
  have hev : (fun s : ℝ => OMA.S_mo_392789.spectralEntropy (A + s • (B-A))) =ᶠ[nhds t]
      fun x : ℝ => -(G (x : ℂ)).re := by
    have hmem : Set.Ioo (0:ℝ) 1 ∩ Metric.ball t r ∈ nhds t :=
      Filter.inter_mem (isOpen_Ioo.mem_nhds ht) (Metric.ball_mem_nhds t hr0)
    filter_upwards [hmem] with x hx
    have hs := real_series _ (psd_seg hA hB hx.1.1.le hx.1.2.le) (tr_seg hAt hBt x)
    have hc := (Complex.hasSum_ofReal.mpr hs)
    have hG : G (x : ℂ) = ((-(OMA.S_mo_392789.spectralEntropy (A + x • (B - A))) : ℝ) : ℂ) := by
      refine HasSum.tsum_eq ?_
      convert hc using 1
      ext k
      rw [Fc_real]; push_cast; ring
    rw [hG, Complex.ofReal_re, neg_neg]
  exact (hd.neg.differentiableAt).congr_of_eventuallyEq hev

end EntAux

theorem OMA.solution : OMA.R_mo_392789_R1.H1 := EntAux.diffH1
