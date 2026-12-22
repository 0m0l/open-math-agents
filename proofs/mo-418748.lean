import OMAStatements.S_mo_418748
import Mathlib

namespace OMA.Mo418748

open scoped ComplexOrder MatrixOrder
open Matrix MeasureTheory Set Filter Topology

private lemma trace_diagonal_mul_conj {d : ℕ} (a b : Fin d → ℝ) (C : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (Matrix.diagonal (fun i => (a i : ℂ)) * C *
      Matrix.diagonal (fun k => (b k : ℂ)) * Cᴴ) =
      ((∑ i : Fin d, ∑ k : Fin d, a i * b k * ‖C i k‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, mul_ite, ite_mul, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hnorm : C i k * star (C i k) = ((‖C i k‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    (a i : ℂ) * C i k * (b k : ℂ) * star (C i k)
        = (a i : ℂ) * (b k : ℂ) * (C i k * star (C i k)) := by ring
    _ = (a i : ℂ) * (b k : ℂ) * ((‖C i k‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm]
    _ = (a i : ℂ) * (b k : ℂ) * (‖C i k‖ : ℂ) ^ 2 := by push_cast; rfl

private lemma cfc_rpow_eq_spectral {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef)
    (r : ℝ) :
    CFC.rpow A r =
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ r : ℝ) : ℂ)) *
        star (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hA.nonneg, hA.isHermitian.cfc_eq,
    Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

private lemma cfc_rpow_add_smul_one_eq_spectral {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    CFC.rpow (A + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) r =
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i + ε) ^ r : ℝ) : ℂ)) *
        star (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
  have hadd : A + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = cfc (fun x : ℝ => x + ε) A := by
    have h1 : cfc (fun x : ℝ => x + ε) A = cfc (fun x : ℝ => x) A + cfc (fun _ : ℝ => ε) A :=
      cfc_add (R := ℝ) (a := A) (fun x : ℝ => x) (fun _ : ℝ => ε)
    rw [h1, cfc_id' ℝ A, cfc_const ε A]
    ext i j
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hadd]
  have hpos : ∀ x ∈ spectrum ℝ A, 0 < x + ε := by
    intro x hx
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    rcases hx with ⟨i, rfl⟩
    linarith [hA.eigenvalues_nonneg i]
  have hrpow : CFC.rpow (cfc (fun x : ℝ => x + ε) A) r = cfc (fun x : ℝ => (x + ε) ^ r) A := by
    simpa [CFC.rpow_eq_pow] using CFC.cfc_rpow (a := A) (y := r) (f := fun x : ℝ => x + ε) hpos
  rw [hrpow, hA.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

private lemma trace_spectral_mul {d : ℕ} (U V : unitaryGroup (Fin d) ℂ) (a b : Fin d → ℝ) :
    Matrix.trace (((U : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal (fun i => (a i : ℂ)) *
        star (U : Matrix (Fin d) (Fin d) ℂ)) *
      ((V : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal (fun k => (b k : ℂ)) *
        star (V : Matrix (Fin d) (Fin d) ℂ))) =
      ((∑ i : Fin d, ∑ k : Fin d,
          a i * b k * ‖((star (U : Matrix (Fin d) (Fin d) ℂ) *
            (V : Matrix (Fin d) (Fin d) ℂ)) i k)‖ ^ 2 : ℝ) : ℂ) := by
  set Um : Matrix (Fin d) (Fin d) ℂ := U.1
  set Vm : Matrix (Fin d) (Fin d) ℂ := V.1
  have hVU : star Vm * Um = (star Um * Vm)ᴴ := by
    simp [Matrix.conjTranspose_mul, star_eq_conjTranspose]
  calc
    Matrix.trace ((Um * Matrix.diagonal (fun i => (a i : ℂ)) * star Um) *
        (Vm * Matrix.diagonal (fun k => (b k : ℂ)) * star Vm))
        = Matrix.trace (Um * (Matrix.diagonal (fun i => (a i : ℂ)) * (star Um * Vm) *
            Matrix.diagonal (fun k => (b k : ℂ)) * star Vm)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Matrix.diagonal (fun i => (a i : ℂ)) * (star Um * Vm) *
            Matrix.diagonal (fun k => (b k : ℂ)) * star Vm) * Um) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Matrix.diagonal (fun i => (a i : ℂ)) * (star Um * Vm) *
            Matrix.diagonal (fun k => (b k : ℂ)) * (star Vm * Um)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Matrix.diagonal (fun i => (a i : ℂ)) * (star Um * Vm) *
            Matrix.diagonal (fun k => (b k : ℂ)) * (star Um * Vm)ᴴ) := by rw [hVU]
    _ = ((∑ i : Fin d, ∑ k : Fin d, a i * b k * ‖((star Um * Vm) i k)‖ ^ 2 : ℝ) : ℂ) :=
          trace_diagonal_mul_conj a b (star Um * Vm)

private lemma trace_rpow_mul_rpow {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (r s : ℝ) :
    Matrix.trace (CFC.rpow X r * CFC.rpow Y s) =
      ((∑ i : Fin d, ∑ k : Fin d,
          (hX.isHermitian.eigenvalues i ^ r) * (hY.isHermitian.eigenvalues k ^ s) *
          ‖((star (hX.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            (hY.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) i k)‖ ^ 2 : ℝ) : ℂ) := by
  rw [cfc_rpow_eq_spectral hX r, cfc_rpow_eq_spectral hY s]
  exact trace_spectral_mul hX.isHermitian.eigenvectorUnitary hY.isHermitian.eigenvectorUnitary _ _

private lemma trace_rpow_add_smul_mul {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (r s : ℝ) :
    Matrix.trace (CFC.rpow (X + (ε₁ : ℂ) • 1) r * CFC.rpow (Y + (ε₂ : ℂ) • 1) s) =
      ((∑ i : Fin d, ∑ k : Fin d,
          ((hX.isHermitian.eigenvalues i + ε₁) ^ r) * ((hY.isHermitian.eigenvalues k + ε₂) ^ s) *
          ‖((star (hX.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            (hY.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) i k)‖ ^ 2 : ℝ) : ℂ) := by
  rw [cfc_rpow_add_smul_one_eq_spectral hX hε₁ r, cfc_rpow_add_smul_one_eq_spectral hY hε₂ s]
  exact trace_spectral_mul hX.isHermitian.eigenvectorUnitary hY.isHermitian.eigenvectorUnitary _ _

private lemma trace_posSemidef_mul_im {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (Matrix.trace (X * Y)).im = 0 := by
  have h := trace_rpow_mul_rpow hX hY 1 1
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_pow, CFC.rpow_one X hX.nonneg, CFC.rpow_one Y hY.nonneg] at h
  rw [h, Complex.ofReal_im]

private lemma trace_conj_mul_left {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef)
    (V : unitaryGroup (Fin d) ℂ) (W : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (Wᴴ * X * W) =
      ((∑ i : Fin d, ∑ k : Fin d, hX.isHermitian.eigenvalues i *
          ‖((star (hX.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) * W *
            (V : Matrix (Fin d) (Fin d) ℂ)) i k)‖ ^ 2 : ℝ) : ℂ) := by
  set U : Matrix (Fin d) (Fin d) ℂ := hX.isHermitian.eigenvectorUnitary.1
  set Vm : Matrix (Fin d) (Fin d) ℂ := V.1
  set Wt : Matrix (Fin d) (Fin d) ℂ := star U * W * Vm
  have hVmul : Vm * star Vm = 1 := Unitary.coe_mul_star_self V
  have hXspec : X = U * Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ)) * star U := by
    have := cfc_rpow_eq_spectral hX 1
    rw [CFC.rpow_eq_pow, CFC.rpow_one X hX.nonneg] at this
    simpa [Real.rpow_one, U] using this
  have htr : Matrix.trace (Wᴴ * X * W) =
      Matrix.trace (Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ)) * Wt *
        Matrix.diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)) * Wtᴴ) := by
    have hWth : Wtᴴ = star Vm * Wᴴ * U := by
      simp [Wt, Matrix.conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc]
    conv_lhs => rw [hXspec]
    rw [hWth]
    simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one]
    calc
      Matrix.trace (Wᴴ * (U * Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ)) *
          star U) * W)
          = Matrix.trace ((Wᴴ * U) *
              (Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ)) *
              star U * W * (Vm * star Vm))) := by
            rw [hVmul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ)) *
              star U * W * (Vm * star Vm)) * (Wᴴ * U)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i : ℂ)) *
              (star U * W * Vm) * (star Vm * Wᴴ * U)) := by simp only [Matrix.mul_assoc]
  rw [htr, trace_diagonal_mul_conj]
  simp [Wt, U, Vm]

private lemma trace_conj_mul_right {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.PosSemidef)
    (U : unitaryGroup (Fin d) ℂ) (Z : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (Zᴴ * Z * Y) =
      ((∑ i : Fin d, ∑ k : Fin d, hY.isHermitian.eigenvalues k *
          ‖((star (U : Matrix (Fin d) (Fin d) ℂ) * Z *
            (hY.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) i k)‖ ^ 2 : ℝ) : ℂ) := by
  set Um : Matrix (Fin d) (Fin d) ℂ := U.1
  set V : Matrix (Fin d) (Fin d) ℂ := hY.isHermitian.eigenvectorUnitary.1
  set Zt : Matrix (Fin d) (Fin d) ℂ := star Um * Z * V
  have hUmul : Um * star Um = 1 := Unitary.coe_mul_star_self U
  have hYspec : Y = V * Matrix.diagonal (fun k => (hY.isHermitian.eigenvalues k : ℂ)) * star V := by
    have := cfc_rpow_eq_spectral hY 1
    rw [CFC.rpow_eq_pow, CFC.rpow_one Y hY.nonneg] at this
    simpa [Real.rpow_one, V] using this
  have htr : Matrix.trace (Zᴴ * Z * Y) =
      Matrix.trace (Matrix.diagonal (fun _ : Fin d => ((1 : ℝ) : ℂ)) * Zt *
        Matrix.diagonal (fun k => (hY.isHermitian.eigenvalues k : ℂ)) * Ztᴴ) := by
    have hZth : Ztᴴ = star V * Zᴴ * Um := by
      simp [Zt, Matrix.conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc]
    conv_lhs => rw [hYspec]
    rw [hZth]
    simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.one_mul]
    calc
      Matrix.trace (Zᴴ * Z * (V * Matrix.diagonal (fun k => (hY.isHermitian.eigenvalues k : ℂ)) *
          star V))
          = Matrix.trace ((Zᴴ * Um) * (star Um * Z * V *
              Matrix.diagonal (fun k => (hY.isHermitian.eigenvalues k : ℂ)) * star V)) := by
            have h1 : Zᴴ * (Um * star Um) * Z = Zᴴ * Z := by rw [hUmul, Matrix.mul_one]
            rw [← h1]
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((star Um * Z * V *
              Matrix.diagonal (fun k => (hY.isHermitian.eigenvalues k : ℂ)) * star V) *
              (Zᴴ * Um)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (star Um * Z * V *
              Matrix.diagonal (fun k => (hY.isHermitian.eigenvalues k : ℂ)) *
              (star V * Zᴴ * Um)) := by simp only [Matrix.mul_assoc]
  rw [htr, trace_diagonal_mul_conj]
  simp [Zt, Um, V]

private lemma scalar_parallel_sum_le {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t)
    (c w : ℂ) :
    x * y / (x + t * y) * ‖c‖ ^ 2 ≤ t⁻¹ * (x * ‖w‖ ^ 2) + y * ‖c - w‖ ^ 2 := by
  have hdenom : 0 < x + t * y := by positivity
  have hre : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hwre : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hcwre : ‖c - w‖ ^ 2 = (c.re - w.re) ^ 2 + (c.im - w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pow_two]
  rw [hre, hwre, hcwre]
  have hident :
      t⁻¹ * (x * (w.re ^ 2 + w.im ^ 2)) + y * ((c.re - w.re) ^ 2 + (c.im - w.im) ^ 2) -
        x * y / (x + t * y) * (c.re ^ 2 + c.im ^ 2) =
      (x / t + y) * ((w.re - t * y / (x + t * y) * c.re) ^ 2 +
        (w.im - t * y / (x + t * y) * c.im) ^ 2) := by
    field_simp
    ring
  linarith [show 0 ≤ (x / t + y) * ((w.re - t * y / (x + t * y) * c.re) ^ 2 +
    (w.im - t * y / (x + t * y) * c.im) ^ 2) by positivity]

private lemma scalar_parallel_sum_eq {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t)
    (c : ℂ) :
    let w : ℂ := ((t * y / (x + t * y) : ℝ) : ℂ) * c
    x * y / (x + t * y) * ‖c‖ ^ 2 = t⁻¹ * (x * ‖w‖ ^ 2) + y * ‖c - w‖ ^ 2 := by
  intro w
  set α : ℝ := t * y / (x + t * y)
  have hw_eq : w = (α : ℂ) * c := rfl
  have hdenom : 0 < x + t * y := by positivity
  have hre : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hwre : ‖w‖ ^ 2 = (α * c.re) ^ 2 + (α * c.im) ^ 2 := by
    rw [hw_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, pow_two]
  have hcwre : ‖c - w‖ ^ 2 = (c.re - α * c.re) ^ 2 + (c.im - α * c.im) ^ 2 := by
    rw [hw_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, pow_two]
  rw [hre, hwre, hcwre]
  simp only [α]
  field_simp
  ring

private noncomputable def psum {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) (t : ℝ) : ℝ :=
  ∑ i : Fin d, ∑ k : Fin d,
    (hX.isHermitian.eigenvalues i * hY.isHermitian.eigenvalues k /
      (hX.isHermitian.eigenvalues i + t * hY.isHermitian.eigenvalues k)) *
    ‖((star (hX.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      (hY.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) i k)‖ ^ 2

private lemma psum_le_quad {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) (W : Matrix (Fin d) (Fin d) ℂ) :
    psum hX hY t ≤
      t⁻¹ * (Matrix.trace (Wᴴ * X * W)).re + (Matrix.trace ((1 - W)ᴴ * (1 - W) * Y)).re := by
  have h1 := trace_conj_mul_left hX.posSemidef hY.isHermitian.eigenvectorUnitary W
  have h2 := trace_conj_mul_right hY.posSemidef hX.isHermitian.eigenvectorUnitary (1 - W)
  rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  set U : Matrix (Fin d) (Fin d) ℂ := hX.isHermitian.eigenvectorUnitary.1
  set V : Matrix (Fin d) (Fin d) ℂ := hY.isHermitian.eigenvectorUnitary.1
  have hsub : (star U * (1 - W) * V) i k = (star U * V) i k - (star U * W * V) i k := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact scalar_parallel_sum_le (hX.eigenvalues_pos i) (hY.eigenvalues_pos k) ht _ _

private lemma exists_psum_eq_quad {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) :
    ∃ W : Matrix (Fin d) (Fin d) ℂ,
      psum hX hY t =
        t⁻¹ * (Matrix.trace (Wᴴ * X * W)).re + (Matrix.trace ((1 - W)ᴴ * (1 - W) * Y)).re := by
  set U : Matrix (Fin d) (Fin d) ℂ := hX.isHermitian.eigenvectorUnitary.1
  set V : Matrix (Fin d) (Fin d) ℂ := hY.isHermitian.eigenvectorUnitary.1
  set C : Matrix (Fin d) (Fin d) ℂ := star U * V
  set Wt : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun i k =>
      ((t * hY.isHermitian.eigenvalues k /
        (hX.isHermitian.eigenvalues i + t * hY.isHermitian.eigenvalues k) : ℝ) : ℂ) * C i k
  refine ⟨U * Wt * star V, ?_⟩
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  have hV : star V * V = 1 := Unitary.coe_star_mul_self hY.isHermitian.eigenvectorUnitary
  have hWmul : star U * (U * Wt * star V) * V = Wt := by
    calc
      star U * (U * Wt * star V) * V
          = (star U * U) * Wt * (star V * V) := by simp only [Matrix.mul_assoc]
      _ = Wt := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  have h1 := trace_conj_mul_left hX.posSemidef hY.isHermitian.eigenvectorUnitary (U * Wt * star V)
  have h2 := trace_conj_mul_right hY.posSemidef hX.isHermitian.eigenvectorUnitary (1 - U * Wt * star V)
  rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hsub : (star U * (1 - U * Wt * star V) * V) i k = C i k - Wt i k := by
    have : star U * (1 - U * Wt * star V) * V = C - Wt := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hWmul]
    rw [this]; rfl
  rw [hsub, hWmul]
  exact scalar_parallel_sum_eq (hX.eigenvalues_pos i) (hY.eigenvalues_pos k) ht (C i k)

private lemma sum_psum_le {d n : ℕ} [Nonempty (Fin n)]
    {X Y : Fin n → Matrix (Fin d) (Fin d) ℂ}
    (hX : ∀ j, (X j).PosDef) (hY : ∀ j, (Y j).PosDef)
    (hSX : (∑ j, X j).PosDef) (hSY : (∑ j, Y j).PosDef)
    {t : ℝ} (ht : 0 < t) :
    ∑ j : Fin n, psum (hX j) (hY j) t ≤ psum hSX hSY t := by
  obtain ⟨W, hW⟩ := exists_psum_eq_quad hSX hSY ht
  rw [hW]
  have htrX : Matrix.trace (Wᴴ * (∑ j, X j) * W) = ∑ j, Matrix.trace (Wᴴ * X j * W) := by
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  have htrY : Matrix.trace ((1 - W)ᴴ * (1 - W) * ∑ j, Y j) =
      ∑ j, Matrix.trace ((1 - W)ᴴ * (1 - W) * Y j) := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
  rw [htrX, htrY, Complex.re_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => psum_le_quad (hX j) (hY j) ht W

private lemma integrable_and_integral_term {r x y : ℝ} (hr : r ∈ Ioo 0 1) (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun t : ℝ => t ^ (r - 1) * (x * y / (x + t * y))) (Ioi 0) ∧
    (∫ t in Ioi 0, t ^ (r - 1) * (x * y / (x + t * y))) =
      x ^ r * y ^ (1 - r) * (∫ t in Ioi 0, Real.rpowIntegrand₀₁ r t 1) := by
  have heq : EqOn (fun t : ℝ => t ^ (r - 1) * (x * y / (x + t * y)))
      (fun t : ℝ => y * Real.rpowIntegrand₀₁ r t (x / y)) (Ioi 0) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := ht
    have hxy : 0 ≤ x / y := by positivity
    rw [Real.rpowIntegrand₀₁_eq_pow_div hr ht0.le hxy]
    have hden : x + t * y ≠ 0 := by positivity
    have hden' : t + x / y ≠ 0 := by positivity
    field_simp
    ring
  have hint0 : IntegrableOn (fun t : ℝ => y * Real.rpowIntegrand₀₁ r t (x / y)) (Ioi 0) :=
    (Real.integrableOn_rpowIntegrand₀₁_Ioi hr (by positivity)).const_mul y
  have hint : IntegrableOn (fun t : ℝ => t ^ (r - 1) * (x * y / (x + t * y))) (Ioi 0) :=
    hint0.congr_fun heq.symm measurableSet_Ioi
  refine ⟨hint, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hr (by positivity)]
  rw [Real.div_rpow hx.le hy.le]
  have hyr : y * (x ^ r / y ^ r) = x ^ r * y ^ (1 - r) := by
    rw [Real.rpow_sub hy, Real.rpow_one]
    ring
  rw [← mul_assoc, hyr]

private lemma integral_psum {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosDef) (hY : Y.PosDef) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    IntegrableOn (fun t : ℝ => t ^ (r - 1) * psum hX hY t) (Ioi 0) ∧
    (∫ t in Ioi 0, t ^ (r - 1) * psum hX hY t) =
      (Matrix.trace (CFC.rpow X r * CFC.rpow Y (1 - r))).re *
        (∫ t in Ioi 0, Real.rpowIntegrand₀₁ r t 1) := by
  set U : Matrix (Fin d) (Fin d) ℂ := hX.isHermitian.eigenvectorUnitary.1
  set V : Matrix (Fin d) (Fin d) ℂ := hY.isHermitian.eigenvectorUnitary.1
  set lam := hX.isHermitian.eigenvalues
  set mu := hY.isHermitian.eigenvalues
  have hfun : (fun t : ℝ => t ^ (r - 1) * psum hX hY t) =
      fun t => ∑ i : Fin d, ∑ k : Fin d,
        (t ^ (r - 1) * (lam i * mu k / (lam i + t * mu k))) * ‖((star U * V) i k)‖ ^ 2 := by
    ext t
    simp only [psum, Finset.mul_sum, mul_assoc, U, V, lam, mu]
  rw [hfun]
  have hint_ik : ∀ i k : Fin d,
      IntegrableOn (fun t : ℝ => (t ^ (r - 1) * (lam i * mu k / (lam i + t * mu k))) *
        ‖((star U * V) i k)‖ ^ 2) (Ioi 0) := by
    intro i k
    exact (integrable_and_integral_term hr (hX.eigenvalues_pos i) (hY.eigenvalues_pos k)).1.mul_const _
  have hint_i : ∀ i : Fin d,
      IntegrableOn (fun t : ℝ => ∑ k : Fin d,
        (t ^ (r - 1) * (lam i * mu k / (lam i + t * mu k))) * ‖((star U * V) i k)‖ ^ 2) (Ioi 0) := by
    intro i
    exact integrable_finsetSum _ fun k _ => hint_ik i k
  refine ⟨integrable_finsetSum _ fun i _ => hint_i i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hint_i i]
  have hsum : ∑ i : Fin d, ∫ t in Ioi 0, ∑ k : Fin d,
        (t ^ (r - 1) * (lam i * mu k / (lam i + t * mu k))) * ‖((star U * V) i k)‖ ^ 2 =
      (∑ i : Fin d, ∑ k : Fin d,
        lam i ^ r * mu k ^ (1 - r) * ‖((star U * V) i k)‖ ^ 2) *
        (∫ t in Ioi 0, Real.rpowIntegrand₀₁ r t 1) := by
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => hint_ik i k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_const,
      (integrable_and_integral_term hr (hX.eigenvalues_pos i) (hY.eigenvalues_pos k)).2]
    ring
  rw [hsum, trace_rpow_mul_rpow hX.posSemidef hY.posSemidef r (1 - r), Complex.ofReal_re]

private lemma superadd_posDef {d n : ℕ} [Nonempty (Fin n)]
    {X Y : Fin n → Matrix (Fin d) (Fin d) ℂ}
    (hX : ∀ j, (X j).PosDef) (hY : ∀ j, (Y j).PosDef)
    (hSX : (∑ j, X j).PosDef) (hSY : (∑ j, Y j).PosDef)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ∑ j : Fin n, (Matrix.trace (CFC.rpow (X j) r * CFC.rpow (Y j) (1 - r))).re ≤
      (Matrix.trace (CFC.rpow (∑ j, X j) r * CFC.rpow (∑ j, Y j) (1 - r))).re := by
  have hCr_pos : 0 < ∫ t in Ioi 0, Real.rpowIntegrand₀₁ r t 1 := by
    have hle := Real.le_integral_rpowIntegrand₀₁_one hr
    have hpos : 0 < -1 / (2 * (r - 1)) := by
      have : 2 * (r - 1) < 0 := by linarith [hr.2]
      exact div_pos_of_neg_of_neg (by norm_num) this
    linarith
  have h1 : ∀ j, IntegrableOn (fun t : ℝ => t ^ (r - 1) * psum (hX j) (hY j) t) (Ioi 0) :=
    fun j => (integral_psum (hX j) (hY j) hr).1
  have h2 : IntegrableOn (fun t : ℝ => t ^ (r - 1) * psum hSX hSY t) (Ioi 0) :=
    (integral_psum hSX hSY hr).1
  have hmono : (∫ t in Ioi 0, ∑ j : Fin n, t ^ (r - 1) * psum (hX j) (hY j) t) ≤
      ∫ t in Ioi 0, t ^ (r - 1) * psum hSX hSY t := by
    refine setIntegral_mono_on (integrable_finsetSum _ fun j _ => h1 j) h2 measurableSet_Ioi ?_
    intro t ht
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_psum_le hX hY hSX hSY ht) (Real.rpow_nonneg (le_of_lt ht) _)
  rw [integral_finsetSum _ fun j _ => h1 j] at hmono
  have hlhs : ∑ j : Fin n, ∫ t in Ioi 0, t ^ (r - 1) * psum (hX j) (hY j) t =
      (∑ j : Fin n, (Matrix.trace (CFC.rpow (X j) r * CFC.rpow (Y j) (1 - r))).re) *
        (∫ t in Ioi 0, Real.rpowIntegrand₀₁ r t 1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (integral_psum (hX j) (hY j) hr).2
  rw [hlhs, (integral_psum hSX hSY hr).2] at hmono
  exact le_of_mul_le_mul_right hmono hCr_pos

private lemma posDef_add_smul_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (M + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef := by
  have hpsd : (M + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
    refine hM.add ?_
    have hdiag : ((ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) = Matrix.diagonal (fun _ => (ε : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun _ => by simpa using hε.le
  have h1 : (M + (ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      (hM.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => ((hM.isHermitian.eigenvalues i + ε : ℝ) : ℂ)) *
        star (hM.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
    have := cfc_rpow_add_smul_one_eq_spectral hM hε 1
    rw [CFC.rpow_eq_pow, CFC.rpow_one _ hpsd.nonneg] at this
    simpa [Real.rpow_one] using this
  rw [h1]
  have hdiag : (Matrix.diagonal (fun k => ((hM.isHermitian.eigenvalues k + ε : ℝ) : ℂ))).PosDef := by
    refine Matrix.PosDef.diagonal fun k => ?_
    have : 0 < hM.isHermitian.eigenvalues k + ε := by linarith [hM.eigenvalues_nonneg k]
    exact_mod_cast this
  have hu : IsUnit (hM.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := Unitary.isUnit_coe
  simpa [Unitary.conjStarAlgAut_apply] using hu.posDef_star_right_conjugate_iff.mpr hdiag

private lemma tendsto_trace_add_smul {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) {r : ℝ} (hr : r ∈ Ioo 0 1)
    {a : ℕ → ℝ} (ha_pos : ∀ m, 0 < a m) (ha_lim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun m =>
        (Matrix.trace (CFC.rpow (X + (a m : ℂ) • 1) r *
          CFC.rpow (Y + (a m : ℂ) • 1) (1 - r))).re)
      atTop (𝓝 (Matrix.trace (CFC.rpow X r * CFC.rpow Y (1 - r))).re) := by
  have hfn : ∀ m,
      (Matrix.trace (CFC.rpow (X + (a m : ℂ) • 1) r *
        CFC.rpow (Y + (a m : ℂ) • 1) (1 - r))).re =
      ∑ i : Fin d, ∑ k : Fin d,
        ((hX.isHermitian.eigenvalues i + a m) ^ r) *
        ((hY.isHermitian.eigenvalues k + a m) ^ (1 - r)) *
        ‖((star (hX.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
          (hY.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) i k)‖ ^ 2 := by
    intro m
    rw [trace_rpow_add_smul_mul hX hY (ha_pos m) (ha_pos m) r (1 - r), Complex.ofReal_re]
  simp_rw [hfn]
  rw [trace_rpow_mul_rpow hX hY r (1 - r), Complex.ofReal_re]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => ?_
  have h1 : Tendsto (fun m => (hX.isHermitian.eigenvalues i + a m) ^ r) atTop
      (𝓝 (hX.isHermitian.eigenvalues i ^ r)) := by
    have hlim : Tendsto (fun m => hX.isHermitian.eigenvalues i + a m) atTop
        (𝓝 (hX.isHermitian.eigenvalues i)) := by
      simpa using tendsto_const_nhds.add ha_lim
    exact (Real.continuous_rpow_const hr.1.le).continuousAt.tendsto.comp hlim
  have h2 : Tendsto (fun m => (hY.isHermitian.eigenvalues k + a m) ^ (1 - r)) atTop
      (𝓝 (hY.isHermitian.eigenvalues k ^ (1 - r))) := by
    have hlim : Tendsto (fun m => hY.isHermitian.eigenvalues k + a m) atTop
        (𝓝 (hY.isHermitian.eigenvalues k)) := by
      simpa using tendsto_const_nhds.add ha_lim
    exact (Real.continuous_rpow_const (by linarith [hr.2] : 0 ≤ 1 - r)).continuousAt.tendsto.comp hlim
  exact (h1.mul h2).mul tendsto_const_nhds

private lemma superadd_posSemidef {d n : ℕ}
    {X Y : Fin n → Matrix (Fin d) (Fin d) ℂ}
    (hX : ∀ j, (X j).PosSemidef) (hY : ∀ j, (Y j).PosSemidef)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ∑ j : Fin n, (Matrix.trace (CFC.rpow (X j) r * CFC.rpow (Y j) (1 - r))).re ≤
      (Matrix.trace (CFC.rpow (∑ j, X j) r * CFC.rpow (∑ j, Y j) (1 - r))).re := by
  by_cases hn : n = 0
  · subst hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty, CFC.zero_rpow hr.1.ne',
      CFC.zero_rpow (by linarith [hr.2] : 1 - r ≠ 0), zero_mul, Matrix.trace_zero,
      Complex.zero_re, le_refl]
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hSX : (∑ j, X j).PosSemidef := by
    have : 0 ≤ ∑ j, X j := Finset.sum_nonneg fun j _ => (hX j).nonneg
    exact this.posSemidef
  have hSY : (∑ j, Y j).PosSemidef := by
    have : 0 ≤ ∑ j, Y j := Finset.sum_nonneg fun j _ => (hY j).nonneg
    exact this.posSemidef
  let ε : ℕ → ℝ := fun m => ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m, 0 < ε m := fun m => by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hne_pos : ∀ m, 0 < (n : ℝ) * ε m := fun m => by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    positivity
  have hne_lim : Tendsto (fun m => (n : ℝ) * ε m) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hε_lim
  have hle : ∀ m,
      ∑ j : Fin n, (Matrix.trace (CFC.rpow (X j + (ε m : ℂ) • 1) r *
        CFC.rpow (Y j + (ε m : ℂ) • 1) (1 - r))).re ≤
      (Matrix.trace (CFC.rpow ((∑ j, X j) + (((n : ℝ) * ε m : ℝ) : ℂ) • 1) r *
        CFC.rpow ((∑ j, Y j) + (((n : ℝ) * ε m : ℝ) : ℂ) • 1) (1 - r))).re := by
    intro m
    have hsum1 : ∑ _j : Fin n, ((ε m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
        (((n : ℝ) * ε m : ℝ) : ℂ) • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij, mul_comm]
    have hsumX : ∑ j : Fin n, (X j + (ε m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
        (∑ j, X j) + (((n : ℝ) * ε m : ℝ) : ℂ) • 1 := by
      rw [Finset.sum_add_distrib, hsum1]
    have hsumY : ∑ j : Fin n, (Y j + (ε m : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
        (∑ j, Y j) + (((n : ℝ) * ε m : ℝ) : ℂ) • 1 := by
      rw [Finset.sum_add_distrib, hsum1]
    rw [← hsumX, ← hsumY]
    exact superadd_posDef
      (fun j => posDef_add_smul_one (hX j) (hε_pos m))
      (fun j => posDef_add_smul_one (hY j) (hε_pos m))
      (hsumX ▸ posDef_add_smul_one hSX (hne_pos m))
      (hsumY ▸ posDef_add_smul_one hSY (hne_pos m)) hr
  have hlimL : Tendsto (fun m => ∑ j : Fin n,
      (Matrix.trace (CFC.rpow (X j + (ε m : ℂ) • 1) r *
        CFC.rpow (Y j + (ε m : ℂ) • 1) (1 - r))).re)
      atTop (𝓝 (∑ j : Fin n, (Matrix.trace (CFC.rpow (X j) r * CFC.rpow (Y j) (1 - r))).re)) :=
    tendsto_finsetSum _ fun j _ => tendsto_trace_add_smul (hX j) (hY j) hr hε_pos hε_lim
  have hlimR : Tendsto (fun m =>
      (Matrix.trace (CFC.rpow ((∑ j, X j) + (((n : ℝ) * ε m : ℝ) : ℂ) • 1) r *
        CFC.rpow ((∑ j, Y j) + (((n : ℝ) * ε m : ℝ) : ℂ) • 1) (1 - r))).re)
      atTop (𝓝 (Matrix.trace (CFC.rpow (∑ j, X j) r * CFC.rpow (∑ j, Y j) (1 - r))).re) :=
    tendsto_trace_add_smul hSX hSY hr hne_pos hne_lim
  exact le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hle)

private lemma cfc_rpow_rpow_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) {p : ℝ} (hp : 0 < p) :
    CFC.rpow (CFC.rpow A p) (1 / p) = A := by
  have hAp : (CFC.rpow A p).PosSemidef := CFC.rpow_nonneg.posSemidef
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hAp.nonneg, CFC.rpow_eq_pow,
    CFC.rpow_eq_cfc_real hA.nonneg]
  rw [← cfc_comp (R := ℝ) (fun x : ℝ => x ^ (1 / p)) (fun x : ℝ => x ^ p) A
    (hg := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).continuousOn)
    (hf := (Real.continuous_rpow_const hp.le).continuousOn)]
  have heq : EqOn ((fun x : ℝ => x ^ (1 / p)) ∘ fun x : ℝ => x ^ p) id (spectrum ℝ A) := by
    intro x hx
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    rcases hx with ⟨i, rfl⟩
    have hnonneg : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
    simp only [Function.comp_apply, id_eq]
    rw [← Real.rpow_mul hnonneg, mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [cfc_congr heq, cfc_id ℝ A]

end OMA.Mo418748

open scoped ComplexOrder MatrixOrder

theorem OMA.solution : type_of% @OMA.S_mo_418748.main := by
  intro d n p q hp hq hpq A B hA hB
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr : 1 / p ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hp0]
    exact hp
  have h1r : 1 - 1 / p = 1 / q := by linarith
  let X : Fin n → Matrix (Fin d) (Fin d) ℂ := fun j => CFC.rpow (A j) p
  let Y : Fin n → Matrix (Fin d) (Fin d) ℂ := fun j => CFC.rpow (B j) q
  have hX : ∀ j, (X j).PosSemidef := fun j => Matrix.LE.le.posSemidef CFC.rpow_nonneg
  have hY : ∀ j, (Y j).PosSemidef := fun j => Matrix.LE.le.posSemidef CFC.rpow_nonneg
  have hXr : ∀ j, CFC.rpow (X j) (1 / p) = A j := fun j => OMA.Mo418748.cfc_rpow_rpow_inv (hA j) hp0
  have hYq : ∀ j, CFC.rpow (Y j) (1 - 1 / p) = B j := fun j => by
    rw [h1r]
    exact OMA.Mo418748.cfc_rpow_rpow_inv (hB j) hq0
  have hre : (Matrix.trace (∑ j, A j * B j)).re ≤
      (Matrix.trace (CFC.rpow (∑ j, X j) (1 / p) * CFC.rpow (∑ j, Y j) (1 / q))).re := by
    rw [Matrix.trace_sum, Complex.re_sum, ← h1r]
    have hsup := OMA.Mo418748.superadd_posSemidef hX hY hr
    simpa only [hXr, hYq] using hsup
  have himL : (Matrix.trace (∑ j, A j * B j)).im = 0 := by
    rw [Matrix.trace_sum, Complex.im_sum]
    exact Finset.sum_eq_zero fun j _ => OMA.Mo418748.trace_posSemidef_mul_im (hA j) (hB j)
  have himR : (Matrix.trace (CFC.rpow (∑ j, X j) (1 / p) * CFC.rpow (∑ j, Y j) (1 / q))).im = 0 :=
    OMA.Mo418748.trace_posSemidef_mul_im (Matrix.LE.le.posSemidef CFC.rpow_nonneg)
      (Matrix.LE.le.posSemidef CFC.rpow_nonneg)
  exact Complex.le_def.mpr ⟨hre, by rw [himL, himR]⟩
