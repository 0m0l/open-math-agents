import OMAStatements.S_mo_375801

open OMA.S_mo_375801 Complex Matrix

namespace Mok375801

section calc1

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem inv_line_hasDerivAt (Y K : Matrix n n ℝ) (hY : IsUnit Y.det) (i j : n) :
    HasDerivAt (fun s : ℝ => (Y + s • K)⁻¹ i j) (-(Y⁻¹ * K * Y⁻¹) i j) 0 := by
  let _i1 : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
  let _i2 : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedAlgebra
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det Y).mpr hY
  have h1 : HasFDerivAt (Ring.inverse : Matrix n n ℝ → Matrix n n ℝ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) ↑U⁻¹ ↑U⁻¹) Y :=
    hU ▸ hasFDerivAt_ringInverse U
  have h2 : HasDerivAt (fun s : ℝ => Y + s • K) K 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const K).const_add Y
    rw [one_smul] at h
    exact h
  have h3 := h1.comp_hasDerivAt_of_eq (0:ℝ) h2 (by simp)
  have hUinv : (↑U⁻¹ : Matrix n n ℝ) = Y⁻¹ := by rw [Matrix.coe_units_inv, hU]
  let L : Matrix n n ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  have h4 := L.hasFDerivAt.comp_hasDerivAt (0:ℝ) h3
  have hf : (fun s : ℝ => (Y + s • K)⁻¹ i j) = ⇑L ∘ Ring.inverse ∘ fun s => Y + s • K := by
    funext s
    show (Y + s • K)⁻¹ i j = L (Ring.inverse (Y + s • K))
    rw [Matrix.nonsing_inv_eq_ringInverse]
    rfl
  have e : L ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) ↑U⁻¹ ↑U⁻¹) K) =
      -(Y⁻¹ * K * Y⁻¹) i j := by
    rw [hUinv]
    rfl
  rw [hf]
  exact h4.congr_deriv e

theorem det_line_hasDerivAt (Y K : Matrix n n ℝ) (hY : IsUnit Y.det) :
    HasDerivAt (fun s : ℝ => (Y + s • K).det) (Y.det * (Y⁻¹ * K).trace) 0 := by
  set M := Y⁻¹ * K with hM
  set q := (det (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)).divX.divX
  have hfun : (fun s : ℝ => (Y + s • K).det) = fun s => Y.det *
      (1 + M.trace * s + q.eval s * s ^ 2) := by
    funext s
    rw [← Matrix.det_one_add_smul, ← Matrix.det_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hM, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hY, Matrix.one_mul]
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => 1 + M.trace * s + q.eval s * s ^ 2) (M.trace) 0 := by
    have := ((hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_id (0:ℝ)).const_mul M.trace)).add
      ((Polynomial.hasDerivAt q 0).mul (hasDerivAt_pow 2 (0:ℝ)))
    refine this.congr_deriv ?_
    simp
  exact h1.const_mul Y.det

theorem logdet_inv_line_hasDerivAt (Y K : Matrix n n ℝ) (hY : IsUnit Y.det) :
    HasDerivAt (fun s : ℝ => Real.log ((Y + s • K)⁻¹).det) (-(Y⁻¹ * K).trace) 0 := by
  have hfun : (fun s : ℝ => Real.log ((Y + s • K)⁻¹).det) =
      fun s => -Real.log (Y + s • K).det := by
    funext s
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  rw [hfun]
  have h0 : (fun s : ℝ => (Y + s • K).det) 0 ≠ 0 := by simpa using hY.ne_zero
  have := ((det_line_hasDerivAt Y K hY).log h0).neg
  refine this.congr_deriv ?_
  have : Y.det ≠ 0 := hY.ne_zero
  simp only [zero_smul, add_zero]
  field_simp

end calc1

section calc2

variable {n : Type*} [Fintype n]

theorem hasDerivAt_dot_mulVec (x y : ℝ → n → ℝ) (M : ℝ → Matrix n n ℝ) (x' y' : n → ℝ)
    (M' : Matrix n n ℝ) (s0 : ℝ)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (x' i) s0)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (y' i) s0)
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) s0) :
    HasDerivAt (fun s => x s ⬝ᵥ (M s *ᵥ y s))
      (x' ⬝ᵥ (M s0 *ᵥ y s0) + x s0 ⬝ᵥ (M' *ᵥ y s0) + x s0 ⬝ᵥ (M s0 *ᵥ y')) s0 := by
  have h : ∀ i j, HasDerivAt (fun s => x s i * (M s i j * y s j))
      (x' i * (M s0 i j * y s0 j) + x s0 i * (M' i j * y s0 j + M s0 i j * y' j)) s0 :=
    fun i j => (hx i).mul ((hM i j).mul (hy j))
  have h2 := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => h i j))
  have hf : (fun s => x s ⬝ᵥ (M s *ᵥ y s)) =
      fun s => ∑ i, ∑ j, x s i * (M s i j * y s j) := by
    funext s
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [hf]
  refine h2.congr_deriv ?_
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  ring

theorem hasDerivAt_mul_entry (A B : ℝ → Matrix n n ℝ) (A' B' : Matrix n n ℝ) (s0 : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) s0)
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (B' i j) s0) (i j : n) :
    HasDerivAt (fun s => (A s * B s) i j) ((A' * B s0 + A s0 * B') i j) s0 := by
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hA i k).mul (hB k j))
  have hf : (fun s => (A s * B s) i j) = fun s => ∑ k, A s i k * B s k j := by
    funext s
    simp only [Matrix.mul_apply]
  rw [hf]
  refine h2.congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

theorem hasDerivAt_trace (A : ℝ → Matrix n n ℝ) (A' : Matrix n n ℝ) (s0 : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) s0) :
    HasDerivAt (fun s => (A s).trace) A'.trace s0 := by
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hA k k)
  exact h2

theorem hasDerivAt_line_vec {m : Type*} (b β : m → ℝ) (s0 : ℝ) (i : m) :
    HasDerivAt (fun s : ℝ => (b + s • β) i) (β i) s0 := by
  have h := ((hasDerivAt_id s0).mul_const (β i)).const_add (b i)
  simp only [id, one_mul] at h
  simpa using h

theorem hasDerivAt_const_vec {m : Type*} (b : m → ℝ) (s0 : ℝ) (i : m) :
    HasDerivAt (fun _ : ℝ => b i) ((0 : m → ℝ) i) s0 :=
  hasDerivAt_const s0 (b i)

theorem hasDerivAt_const_mat {m : Type*} (K : Matrix m m ℝ) (s0 : ℝ) (i j : m) :
    HasDerivAt (fun _ : ℝ => K i j) ((0 : Matrix m m ℝ) i j) s0 :=
  hasDerivAt_const s0 (K i j)

end calc2


section forms

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- first directional derivative of the potential -/
noncomputable def Aform (t : ℝ) (P : Matrix n n ℝ) (b : n → ℝ) (K : Matrix n n ℝ)
    (β : n → ℝ) : ℝ :=
  2 * t ^ 2 * (β ⬝ᵥ (P *ᵥ b) + b ⬝ᵥ (-(P * K * P) *ᵥ b) + b ⬝ᵥ (P *ᵥ β)) - (P * K).trace

/-- second directional derivative of the potential -/
noncomputable def Bform (t : ℝ) (P : Matrix n n ℝ) (b : n → ℝ) (K1 : Matrix n n ℝ)
    (β1 : n → ℝ) (K2 : Matrix n n ℝ) (β2 : n → ℝ) : ℝ :=
  2 * t ^ 2 * ((β2 ⬝ᵥ (-(P * K1 * P) *ᵥ b) + β2 ⬝ᵥ (P *ᵥ β1)) +
    (β1 ⬝ᵥ (-(P * K2 * P) *ᵥ b) +
      b ⬝ᵥ (-(-(P * K1 * P) * K2 * P + P * K2 * -(P * K1 * P)) *ᵥ b) +
      b ⬝ᵥ (-(P * K2 * P) *ᵥ β1)) +
    (β1 ⬝ᵥ (P *ᵥ β2) + b ⬝ᵥ (-(P * K1 * P) *ᵥ β2))) - (-(P * K1 * P) * K2).trace

/-- third directional derivative of the potential, the last one along a vertical direction -/
noncomputable def Cform (t : ℝ) (P : Matrix n n ℝ) (b : n → ℝ) (K1 : Matrix n n ℝ)
    (β1 : n → ℝ) (K2 : Matrix n n ℝ) (β2 γ : n → ℝ) : ℝ :=
  2 * t ^ 2 * (β2 ⬝ᵥ (-(P * K1 * P) *ᵥ γ) +
    (β1 ⬝ᵥ (-(P * K2 * P) *ᵥ γ) +
      (γ ⬝ᵥ (-(-(P * K1 * P) * K2 * P + P * K2 * -(P * K1 * P)) *ᵥ b) +
        b ⬝ᵥ (-(-(P * K1 * P) * K2 * P + P * K2 * -(P * K1 * P)) *ᵥ γ)) +
      γ ⬝ᵥ (-(P * K2 * P) *ᵥ β1)) +
    γ ⬝ᵥ (-(P * K1 * P) *ᵥ β2))

theorem A_deriv (t : ℝ) (Y K : Matrix n n ℝ) (b β : n → ℝ) (hY : IsUnit Y.det) :
    HasDerivAt (fun s : ℝ => 2 * t ^ 2 * ((b + s • β) ⬝ᵥ ((Y + s • K)⁻¹ *ᵥ (b + s • β))) +
      Real.log ((Y + s • K)⁻¹).det) (Aform t Y⁻¹ b K β) 0 := by
  have h1 := hasDerivAt_dot_mulVec (fun s => b + s • β) (fun s => b + s • β)
    (fun s => (Y + s • K)⁻¹) β β (-(Y⁻¹ * K * Y⁻¹)) 0 (hasDerivAt_line_vec b β 0)
    (hasDerivAt_line_vec b β 0) (inv_line_hasDerivAt Y K hY)
  have h2 := (h1.const_mul (2 * t ^ 2)).add (logdet_inv_line_hasDerivAt Y K hY)
  refine h2.congr_deriv ?_
  simp only [zero_smul, add_zero, Aform]
  ring

theorem B_deriv (t : ℝ) (Y K1 : Matrix n n ℝ) (b β1 : n → ℝ) (K2 : Matrix n n ℝ) (β2 : n → ℝ)
    (hY : IsUnit Y.det) :
    HasDerivAt (fun s : ℝ => Aform t (Y + s • K1)⁻¹ (b + s • β1) K2 β2)
      (Bform t Y⁻¹ b K1 β1 K2 β2) 0 := by
  have hP := inv_line_hasDerivAt Y K1 hY
  have hPK := hasDerivAt_mul_entry (fun s : ℝ => (Y + s • K1)⁻¹) (fun _ => K2)
    (-(Y⁻¹ * K1 * Y⁻¹)) 0 0 hP (hasDerivAt_const_mat K2 0)
  have hPKP := hasDerivAt_mul_entry (fun s : ℝ => (Y + s • K1)⁻¹ * K2) (fun s => (Y + s • K1)⁻¹)
    _ (-(Y⁻¹ * K1 * Y⁻¹)) 0 hPK hP
  have hN := fun i j => (hPKP i j).neg
  have hT1 := hasDerivAt_dot_mulVec (fun _ => β2) (fun s => b + s • β1)
    (fun s => (Y + s • K1)⁻¹) 0 β1 (-(Y⁻¹ * K1 * Y⁻¹)) 0 (hasDerivAt_const_vec β2 0)
    (hasDerivAt_line_vec b β1 0) hP
  have hT2 := hasDerivAt_dot_mulVec (fun s => b + s • β1) (fun s => b + s • β1)
    (fun s => -((Y + s • K1)⁻¹ * K2 * (Y + s • K1)⁻¹)) β1 β1
    (-((-(Y⁻¹ * K1 * Y⁻¹) * K2 + (Y + (0:ℝ) • K1)⁻¹ * 0) * (Y + (0:ℝ) • K1)⁻¹ +
        (Y + (0:ℝ) • K1)⁻¹ * K2 * -(Y⁻¹ * K1 * Y⁻¹))) 0
    (hasDerivAt_line_vec b β1 0) (hasDerivAt_line_vec b β1 0) hN
  have hT3 := hasDerivAt_dot_mulVec (fun s => b + s • β1) (fun _ => β2)
    (fun s => (Y + s • K1)⁻¹) β1 0 (-(Y⁻¹ * K1 * Y⁻¹)) 0 (hasDerivAt_line_vec b β1 0)
    (hasDerivAt_const_vec β2 0) hP
  have hT4 := hasDerivAt_trace (fun s : ℝ => (Y + s • K1)⁻¹ * K2) _ 0 hPK
  have H := (((hT1.add hT2).add hT3).const_mul (2 * t ^ 2)).sub hT4
  refine H.congr_deriv ?_
  simp only [zero_smul, add_zero, Bform, zero_dotProduct, Matrix.mul_zero, mulVec_zero,
    dotProduct_zero, zero_add]

omit [DecidableEq n] in
theorem C_deriv (t : ℝ) (P : Matrix n n ℝ) (b γ : n → ℝ) (K1 : Matrix n n ℝ) (β1 : n → ℝ)
    (K2 : Matrix n n ℝ) (β2 : n → ℝ) :
    HasDerivAt (fun s : ℝ => Bform t P (b + s • γ) K1 β1 K2 β2)
      (Cform t P b K1 β1 K2 β2 γ) 0 := by
  have hc := fun (M : Matrix n n ℝ) => hasDerivAt_const_mat M 0
  have hT1 := hasDerivAt_dot_mulVec (fun _ => β2) (fun s => b + s • γ) (fun _ => -(P * K1 * P))
    0 γ 0 0 (hasDerivAt_const_vec β2 0) (hasDerivAt_line_vec b γ 0) (hc _)
  have hT3 := hasDerivAt_dot_mulVec (fun _ => β1) (fun s => b + s • γ) (fun _ => -(P * K2 * P))
    0 γ 0 0 (hasDerivAt_const_vec β1 0) (hasDerivAt_line_vec b γ 0) (hc _)
  have hT4 := hasDerivAt_dot_mulVec (fun s => b + s • γ) (fun s => b + s • γ)
    (fun _ => -(-(P * K1 * P) * K2 * P + P * K2 * -(P * K1 * P))) γ γ 0 0
    (hasDerivAt_line_vec b γ 0) (hasDerivAt_line_vec b γ 0) (hc _)
  have hT5 := hasDerivAt_dot_mulVec (fun s => b + s • γ) (fun _ => β1) (fun _ => -(P * K2 * P))
    γ 0 0 0 (hasDerivAt_line_vec b γ 0) (hasDerivAt_const_vec β1 0) (hc _)
  have hT7 := hasDerivAt_dot_mulVec (fun s => b + s • γ) (fun _ => β2) (fun _ => -(P * K1 * P))
    γ 0 0 0 (hasDerivAt_line_vec b γ 0) (hasDerivAt_const_vec β2 0) (hc _)
  have H := (((hT1.add (hasDerivAt_const (0:ℝ) (β2 ⬝ᵥ (P *ᵥ β1)))).add
    ((hT3.add hT4).add hT5)).add ((hasDerivAt_const (0:ℝ) (β1 ⬝ᵥ (P *ᵥ β2))).add hT7)).const_mul
    (2 * t ^ 2) |>.sub (hasDerivAt_const (0:ℝ) ((-(P * K1 * P) * K2).trace))
  refine H.congr_deriv ?_
  simp only [zero_smul, add_zero, Cform, zero_dotProduct, zero_mulVec, mulVec_zero,
    dotProduct_zero, zero_add, sub_zero]

end forms

section mok

variable {g : ℕ}

abbrev imM (Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℝ := Z.map Complex.im

abbrev imV (w : Fin g → ℂ) : Fin g → ℝ := fun i => (w i).im

noncomputable def potR (t : ℝ) (p : Pt g) : ℝ :=
  2 * t ^ 2 * (imV p.2 ⬝ᵥ ((imM p.1)⁻¹ *ᵥ imV p.2)) + Real.log ((imM p.1)⁻¹).det

theorem imM_line (Z H : Matrix (Fin g) (Fin g) ℂ) (s : ℝ) :
    imM (Z + (s : ℂ) • H) = imM Z + s • imM H := by
  ext i j
  simp

theorem imV_line (w u : Fin g → ℂ) (s : ℝ) : imV (w + (s : ℂ) • u) = imV w + s • imV u := by
  ext i
  simp [imV]

theorem fst_line (p X : Pt g) (s : ℝ) : (p + (s : ℂ) • X).1 = p.1 + (s : ℂ) • X.1 := rfl

theorem snd_line (p X : Pt g) (s : ℝ) : (p + (s : ℂ) • X).2 = p.2 + (s : ℂ) • X.2 := rfl

noncomputable def Aq (t : ℝ) (q Y : Pt g) : ℝ :=
  Aform t (imM q.1)⁻¹ (imV q.2) (imM Y.1) (imV Y.2)

noncomputable def Bq (t : ℝ) (q Y1 Y2 : Pt g) : ℝ :=
  Bform t (imM q.1)⁻¹ (imV q.2) (imM Y1.1) (imV Y1.2) (imM Y2.1) (imV Y2.2)

noncomputable def Cq (t : ℝ) (q O Y1 Y2 : Pt g) : ℝ :=
  Cform t (imM q.1)⁻¹ (imV q.2) (imM Y1.1) (imV Y1.2) (imM Y2.1) (imV Y2.2) (imV O.2)

theorem potR_line_hasDerivAt (t : ℝ) (q Y : Pt g) (hq : IsUnit (imM q.1).det) :
    HasDerivAt (fun s : ℝ => potR t (q + (s : ℂ) • Y)) (Aq t q Y) 0 := by
  have h := A_deriv t (imM q.1) (imM Y.1) (imV q.2) (imV Y.2) hq
  have hf : (fun s : ℝ => potR t (q + (s : ℂ) • Y)) = fun s : ℝ =>
      2 * t ^ 2 * ((imV q.2 + s • imV Y.2) ⬝ᵥ ((imM q.1 + s • imM Y.1)⁻¹ *ᵥ
        (imV q.2 + s • imV Y.2))) + Real.log ((imM q.1 + s • imM Y.1)⁻¹).det := by
    funext s
    simp only [potR, fst_line, snd_line, imM_line, imV_line]
  rw [hf]
  exact h

theorem dd_pot (t : ℝ) (q Y : Pt g) (hq : IsUnit (imM q.1).det) :
    dd Y (pot g t) q = (Aq t q Y : ℂ) := by
  unfold dd
  exact (potR_line_hasDerivAt t q Y hq).ofReal_comp.deriv

theorem eventually_unit (p Y : Pt g) (hp : IsUnit (imM p.1).det) :
    ∀ᶠ s : ℝ in nhds (0:ℝ), IsUnit (imM (p + (s : ℂ) • Y).1).det := by
  have hc : Continuous (fun s : ℝ => (imM p.1 + s • imM Y.1).det) :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have h0 : (fun s : ℝ => (imM p.1 + s • imM Y.1).det) 0 ≠ 0 := by
    simpa using hp.ne_zero
  filter_upwards [hc.continuousAt.eventually_ne h0] with s hs
  rw [fst_line, imM_line]
  exact isUnit_iff_ne_zero.mpr hs

theorem hasDerivAt_dd_pot (t : ℝ) (p Y1 Y2 : Pt g) (hp : IsUnit (imM p.1).det) :
    HasDerivAt (fun s : ℝ => dd Y2 (pot g t) (p + (s : ℂ) • Y1)) (Bq t p Y1 Y2 : ℂ) 0 := by
  have hA : HasDerivAt (fun s : ℝ => Aq t (p + (s : ℂ) • Y1) Y2) (Bq t p Y1 Y2) 0 := by
    have h := B_deriv t (imM p.1) (imM Y1.1) (imV p.2) (imV Y1.2) (imM Y2.1) (imV Y2.2) hp
    have hf : (fun s : ℝ => Aq t (p + (s : ℂ) • Y1) Y2) = fun s : ℝ =>
        Aform t (imM p.1 + s • imM Y1.1)⁻¹ (imV p.2 + s • imV Y1.2) (imM Y2.1) (imV Y2.2) := by
      funext s
      simp only [Aq, fst_line, snd_line, imM_line, imV_line]
    rw [hf]
    exact h
  refine hA.ofReal_comp.congr_of_eventuallyEq ?_
  filter_upwards [eventually_unit p Y1 hp] with s hs
  exact dd_pot t _ Y2 hs

theorem hasDerivAt_delbar_pot (t : ℝ) (p Y1 Y : Pt g) (hp : IsUnit (imM p.1).det) :
    HasDerivAt (fun s : ℝ => delbar Y (pot g t) (p + (s : ℂ) • Y1))
      (((Bq t p Y1 Y : ℂ) + I * (Bq t p Y1 (I • Y) : ℂ)) / 2) 0 :=
  ((hasDerivAt_dd_pot t p Y1 Y hp).add
    ((hasDerivAt_dd_pot t p Y1 (I • Y) hp).const_mul I)).div_const 2

/-- the metric in terms of second derivatives -/
noncomputable def KB (t : ℝ) (q X Y : Pt g) : ℂ :=
  (((Bq t q X Y : ℂ) + I * (Bq t q X (I • Y) : ℂ)) / 2 -
    I * (((Bq t q (I • X) Y : ℂ) + I * (Bq t q (I • X) (I • Y) : ℂ)) / 2)) / 2

theorem kmet_eq (t : ℝ) (q X Y : Pt g) (hq : IsUnit (imM q.1).det) :
    kmet g t X Y q = KB t q X Y := by
  unfold kmet del dd KB
  rw [(hasDerivAt_delbar_pot t q X Y hq).deriv, (hasDerivAt_delbar_pot t q (I • X) Y hq).deriv]

/-- derivative of the metric along a vertical direction -/
noncomputable def KC (t : ℝ) (q O X Y : Pt g) : ℂ :=
  (((Cq t q O X Y : ℂ) + I * (Cq t q O X (I • Y) : ℂ)) / 2 -
    I * (((Cq t q O (I • X) Y : ℂ) + I * (Cq t q O (I • X) (I • Y) : ℂ)) / 2)) / 2

theorem hasDerivAt_Bq_vert (t : ℝ) (q O Y1 Y2 : Pt g) (hO : O.1 = 0) :
    HasDerivAt (fun s : ℝ => Bq t (q + (s : ℂ) • O) Y1 Y2) (Cq t q O Y1 Y2) 0 := by
  have h := C_deriv t (imM q.1)⁻¹ (imV q.2) (imV O.2) (imM Y1.1) (imV Y1.2) (imM Y2.1) (imV Y2.2)
  have hf : (fun s : ℝ => Bq t (q + (s : ℂ) • O) Y1 Y2) = fun s : ℝ =>
      Bform t (imM q.1)⁻¹ (imV q.2 + s • imV O.2) (imM Y1.1) (imV Y1.2) (imM Y2.1) (imV Y2.2) := by
    funext s
    simp only [Bq, fst_line, snd_line, hO, smul_zero, add_zero, imV_line]
  rw [hf]
  exact h

theorem hasDerivAt_KB_vert (t : ℝ) (q O X Y : Pt g) (hO : O.1 = 0) :
    HasDerivAt (fun s : ℝ => KB t (q + (s : ℂ) • O) X Y) (KC t q O X Y) 0 := by
  have h1 := (hasDerivAt_Bq_vert t q O X Y hO).ofReal_comp
  have h2 := (hasDerivAt_Bq_vert t q O X (I • Y) hO).ofReal_comp
  have h3 := (hasDerivAt_Bq_vert t q O (I • X) Y hO).ofReal_comp
  have h4 := (hasDerivAt_Bq_vert t q O (I • X) (I • Y) hO).ofReal_comp
  exact (((h1.add (h2.const_mul I)).div_const 2).sub
    (((h3.add (h4.const_mul I)).div_const 2).const_mul I)).div_const 2

theorem unit_vert (q O : Pt g) (hO : O.1 = 0) (s : ℝ) :
    imM (q + (s : ℂ) • O).1 = imM q.1 := by
  simp [hO]

theorem dd_kmet_vert (t : ℝ) (q O X Y : Pt g) (hq : IsUnit (imM q.1).det) (hO : O.1 = 0) :
    dd O (kmet g t X Y) q = KC t q O X Y := by
  unfold dd
  have hf : (fun s : ℝ => kmet g t X Y (q + (s : ℂ) • O)) =
      fun s : ℝ => KB t (q + (s : ℂ) • O) X Y := by
    funext s
    apply kmet_eq
    rw [unit_vert q O hO s]
    exact hq
  rw [hf]
  exact (hasDerivAt_KB_vert t q O X Y hO).deriv

end mok

section alg

variable {n : Type*} [Fintype n]

/-- the trace inner product `tr (P A P B)` -/
def ip (P A B : Matrix n n ℝ) : ℝ := (P * A * P * B).trace

theorem ip_comm (P A B : Matrix n n ℝ) : ip P A B = ip P B A := by
  unfold ip
  rw [Matrix.mul_assoc (P * A) P B, Matrix.trace_mul_comm (P * A) (P * B), ← Matrix.mul_assoc]

theorem ip_add_left (P A B C : Matrix n n ℝ) : ip P (A + B) C = ip P A C + ip P B C := by
  simp [ip, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]

theorem ip_add_right (P A B C : Matrix n n ℝ) : ip P A (B + C) = ip P A B + ip P A C := by
  simp [ip, Matrix.mul_add, Matrix.trace_add]

theorem ip_sub_left (P A B C : Matrix n n ℝ) : ip P (A - B) C = ip P A C - ip P B C := by
  simp [ip, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]

theorem ip_sub_right (P A B C : Matrix n n ℝ) : ip P A (B - C) = ip P A B - ip P A C := by
  simp [ip, Matrix.mul_sub, Matrix.trace_sub]

theorem ip_neg_left (P A B : Matrix n n ℝ) : ip P (-A) B = -ip P A B := by
  simp [ip]

theorem ip_neg_right (P A B : Matrix n n ℝ) : ip P A (-B) = -ip P A B := by
  simp [ip]

theorem ip_smul_left (P A B : Matrix n n ℝ) (c : ℝ) : ip P (c • A) B = c * ip P A B := by
  simp [ip, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]

theorem ip_smul_right (P A B : Matrix n n ℝ) (c : ℝ) : ip P A (c • B) = c * ip P A B := by
  simp [ip, Matrix.mul_smul, Matrix.trace_smul]

theorem dot_PMP_eq_ip (P M : Matrix n n ℝ) (x y : n → ℝ) :
    x ⬝ᵥ ((P * M * P) *ᵥ y) = ip P M (vecMulVec y x) := by
  unfold ip
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

theorem dot_swap (A : Matrix n n ℝ) (x y : n → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (Aᵀ *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

theorem dot_swap_sym (A : Matrix n n ℝ) (hA : Aᵀ = A) (x y : n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  rw [dot_swap, hA]

theorem ip_vecMulVec (P : Matrix n n ℝ) (a b c d : n → ℝ) :
    ip P (vecMulVec a b) (vecMulVec c d) = (b ⬝ᵥ (P *ᵥ c)) * (d ⬝ᵥ (P *ᵥ a)) := by
  unfold ip
  rw [Matrix.mul_vecMulVec P a b, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul, ← Matrix.dotProduct_mulVec,
    dotProduct_comm (P *ᵥ a) d]

theorem ip_self_nonneg (P A : Matrix n n ℝ) (hP : P.PosSemidef) (hA : Aᵀ = A) :
    0 ≤ ip P A A := by
  obtain ⟨m, a, hPa⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hP
  have h1 : ip P A A = (P * (A * P * A)).trace := by
    simp only [ip, Matrix.mul_assoc]
  rw [h1]
  nth_rewrite 1 [hPa]
  rw [Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_nonneg
  intro k _
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, star_trivial, dotProduct_comm,
    ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_swap, hA]
  have := hP.dotProduct_mulVec_nonneg (A *ᵥ a k)
  rw [star_trivial, dotProduct_comm] at this
  exact this

theorem bessel (P : Matrix n n ℝ) (hP : P.PosSemidef) (K K' D S : Matrix n n ℝ)
    (hK : Kᵀ = K) (hK' : K'ᵀ = K') (hD : Dᵀ = D) (hS : Sᵀ = S) (h : ℝ) (hh : 0 < h)
    (hDS : ip P D D + ip P S S = h ^ 2) :
    (ip P K D + ip P K' S) ^ 2 + (ip P K' D - ip P K S) ^ 2 ≤
      h ^ 2 * (ip P K K + ip P K' K') := by
  set a := ip P K D + ip P K' S with ha
  set c := ip P K' D - ip P K S with hc
  set Z1 := h ^ 2 • K - a • D + c • S with hZ1
  set Z2 := h ^ 2 • K' - a • S - c • D with hZ2
  have s1 : Z1ᵀ = Z1 := by
    simp only [hZ1, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul, hK, hD, hS]
  have s2 : Z2ᵀ = Z2 := by
    simp only [hZ2, Matrix.transpose_sub, Matrix.transpose_smul, hK', hD, hS]
  have hE := add_nonneg (ip_self_nonneg P Z1 hP s1) (ip_self_nonneg P Z2 hP s2)
  have hEq : ip P Z1 Z1 + ip P Z2 Z2 =
      h ^ 2 * (h ^ 2 * (ip P K K + ip P K' K') - (a ^ 2 + c ^ 2)) := by
    simp only [hZ1, hZ2, ip_add_left, ip_add_right, ip_sub_left, ip_sub_right, ip_smul_left,
      ip_smul_right]
    rw [ip_comm P D K, ip_comm P S K, ip_comm P S D, ip_comm P S K', ip_comm P D K']
    linear_combination (a ^ 2 + c ^ 2) * hDS
  rw [hEq] at hE
  have h2 : 0 < h ^ 2 := by positivity
  have := (mul_nonneg_iff_of_pos_left h2).mp hE
  linarith

end alg

section forms2

variable {n : Type*} [Fintype n]

theorem Bform_vert (t : ℝ) (P : Matrix n n ℝ) (b β1 β2 : n → ℝ) :
    Bform t P b 0 β1 0 β2 = 2 * t ^ 2 * (β2 ⬝ᵥ (P *ᵥ β1) + β1 ⬝ᵥ (P *ᵥ β2)) := by
  simp [Bform]

theorem Cform_vert (t : ℝ) (P : Matrix n n ℝ) (b β1 : n → ℝ) (K2 : Matrix n n ℝ)
    (β2 γ : n → ℝ) :
    Cform t P b 0 β1 K2 β2 γ =
      -(2 * t ^ 2 * (β1 ⬝ᵥ ((P * K2 * P) *ᵥ γ) + γ ⬝ᵥ ((P * K2 * P) *ᵥ β1))) := by
  simp [Cform, Matrix.neg_mulVec]
  ring

theorem mulVec_dot (A : Matrix n n ℝ) (x y : n → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, dot_swap]

theorem Bform_same (t : ℝ) (P : Matrix n n ℝ) (b : n → ℝ) (K : Matrix n n ℝ) (β : n → ℝ)
    (hP : Pᵀ = P) (hK : Kᵀ = K) :
    Bform t P b K β K β =
      4 * t ^ 2 * ((β - K *ᵥ (P *ᵥ b)) ⬝ᵥ (P *ᵥ (β - K *ᵥ (P *ᵥ b)))) + ip P K K := by
  have hM : -(-(P * K * P) * K * P + P * K * -(P * K * P)) =
      P * (K * (P * (K * P))) + P * (K * (P * (K * P))) := by
    noncomm_ring
  have hsym : (P * (K * P))ᵀ = P * (K * P) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hP, hK, Matrix.mul_assoc]
  have s1 : b ⬝ᵥ ((P * (K * P)) *ᵥ β) = β ⬝ᵥ ((P * (K * P)) *ᵥ b) := dot_swap_sym _ hsym b β
  have m1 : (K *ᵥ (P *ᵥ b)) ⬝ᵥ (P *ᵥ β) = b ⬝ᵥ ((P * (K * P)) *ᵥ β) := by
    rw [mulVec_dot, mulVec_dot, hK, hP, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  have m2 : (K *ᵥ (P *ᵥ b)) ⬝ᵥ (P *ᵥ (K *ᵥ (P *ᵥ b))) =
      b ⬝ᵥ ((P * (K * (P * (K * P)))) *ᵥ b) := by
    rw [mulVec_dot, mulVec_dot, hK, hP, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  have m3 : β ⬝ᵥ (P *ᵥ (K *ᵥ (P *ᵥ b))) = β ⬝ᵥ ((P * (K * P)) *ᵥ b) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  unfold Bform ip
  rw [hM]
  simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, m1, m2, m3, Matrix.neg_mulVec,
    dotProduct_neg, Matrix.add_mulVec, dotProduct_add, Matrix.mul_assoc, s1, Matrix.neg_mul,
    Matrix.trace_neg]
  ring

end forms2

section mok2

variable {g : ℕ}

abbrev reV (w : Fin g → ℂ) : Fin g → ℝ := fun i => (w i).re

theorem imM_zero : imM (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
  ext i j
  simp

theorem imV_I (w : Fin g → ℂ) : imV (I • w) = reV w := by
  ext i
  simp [imV, reV]

theorem wirt (c1 c2 c3 c4 : ℝ) :
    (((c1 : ℂ) + I * (c2 : ℂ)) / 2 - I * (((c3 : ℂ) + I * (c4 : ℂ)) / 2)) / 2 =
      ⟨(c1 + c4) / 4, (c2 - c3) / 4⟩ := by
  apply Complex.ext <;> simp <;> ring

theorem wirt2 (z w : ℂ) : (z - I * w) / 2 = ⟨(z.re + w.im) / 2, (z.im - w.re) / 2⟩ := by
  apply Complex.ext <;> simp

theorem kmet_XX (t : ℝ) (p : Pt g) (v : Fin g → ℂ) (hp : IsUnit (imM p.1).det) :
    kmet g t (0, v) (0, v) p = ((t ^ 2 * (imV v ⬝ᵥ ((imM p.1)⁻¹ *ᵥ imV v) +
      reV v ⬝ᵥ ((imM p.1)⁻¹ *ᵥ reV v)) : ℝ) : ℂ) := by
  rw [kmet_eq t p _ _ hp]
  unfold KB Bq
  simp only [Prod.smul_mk, smul_zero, imM_zero, imV_I, Bform_vert]
  rw [wirt]
  apply Complex.ext
  · simp only [ofReal_re]
    ring
  · simp only [ofReal_im]
    ring

theorem kmet_YY_re (t : ℝ) (p Y : Pt g) (hp : IsUnit (imM p.1).det) :
    (kmet g t Y Y p).re = (Bq t p Y Y + Bq t p (I • Y) (I • Y)) / 4 := by
  rw [kmet_eq t p Y Y hp]
  unfold KB
  rw [wirt]

theorem lam_eq (t : ℝ) (p : Pt g) (v : Fin g → ℂ) (Y : Pt g) (hp : IsUnit (imM p.1).det) :
    del (0, v) (kmet g t (0, v) Y) p =
      ⟨-(t ^ 2 / 2) * (ip (imM p.1)⁻¹ (imM Y.1)
          (vecMulVec (imV v) (imV v) - vecMulVec (reV v) (reV v)) +
        ip (imM p.1)⁻¹ (imM (I • Y.1)) (vecMulVec (imV v) (reV v) + vecMulVec (reV v) (imV v))),
       -(t ^ 2 / 2) * (ip (imM p.1)⁻¹ (imM (I • Y.1))
          (vecMulVec (imV v) (imV v) - vecMulVec (reV v) (reV v)) -
        ip (imM p.1)⁻¹ (imM Y.1) (vecMulVec (imV v) (reV v) + vecMulVec (reV v) (imV v)))⟩ := by
  unfold del
  rw [dd_kmet_vert t p (0, v) (0, v) Y hp rfl,
    dd_kmet_vert t p (I • ((0 : Matrix (Fin g) (Fin g) ℂ), v)) (0, v) Y hp (by simp)]
  unfold KC Cq
  simp only [Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_zero, imM_zero, imV_I, Cform_vert,
    dot_PMP_eq_ip]
  rw [wirt, wirt, wirt2]
  apply Complex.ext
  · simp only [ip_sub_right, ip_add_right]
    ring
  · simp only [ip_sub_right, ip_add_right]
    ring

theorem first_term (t : ℝ) (p : Pt g) (v : Fin g → ℂ) (hp : IsUnit (imM p.1).det) :
    del (0, v) (delbar (0, v) (kmet g t (0, v) (0, v))) p = 0 := by
  have hz : ∀ q : Pt g, IsUnit (imM q.1).det →
      delbar (0, v) (kmet g t (0, v) (0, v)) q = 0 := by
    intro q hq
    unfold delbar
    rw [dd_kmet_vert t q (0, v) (0, v) (0, v) hq rfl,
      dd_kmet_vert t q (I • ((0 : Matrix (Fin g) (Fin g) ℂ), v)) (0, v) (0, v) hq (by simp)]
    unfold KC Cq
    simp [Cform_vert]
  have e1 : (fun s : ℝ => delbar (0, v) (kmet g t (0, v) (0, v))
      (p + (s : ℂ) • ((0 : Matrix (Fin g) (Fin g) ℂ), v))) = fun _ => 0 := by
    funext s
    apply hz
    rw [unit_vert _ _ rfl]
    exact hp
  have e2 : (fun s : ℝ => delbar (0, v) (kmet g t (0, v) (0, v))
      (p + (s : ℂ) • (I • ((0 : Matrix (Fin g) (Fin g) ℂ), v)))) = fun _ => 0 := by
    funext s
    apply hz
    rw [unit_vert _ _ (by simp)]
    exact hp
  unfold del dd
  rw [e1, e2]
  simp

end mok2

section fin

variable {g : ℕ}

theorem star_dot_real (P : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℂ) :
    star v ⬝ᵥ (P.map ((↑) : ℝ → ℂ) *ᵥ v) =
      ⟨reV v ⬝ᵥ (P *ᵥ reV v) + imV v ⬝ᵥ (P *ᵥ imV v),
        reV v ⬝ᵥ (P *ᵥ imV v) - imV v ⬝ᵥ (P *ᵥ reV v)⟩ := by
  apply Complex.ext
  · simp [dotProduct, mulVec, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  · simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum, reV, imV, sub_eq_add_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]

theorem symP (M : Matrix (Fin g) (Fin g) ℝ) (hM : M.PosDef) : Mᵀ = M := by
  have h := hM.isHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

theorem hDS_eq (P : Matrix (Fin g) (Fin g) ℝ) (hP : Pᵀ = P) (a c : Fin g → ℝ) :
    ip P (vecMulVec a a - vecMulVec c c) (vecMulVec a a - vecMulVec c c) +
      ip P (vecMulVec a c + vecMulVec c a) (vecMulVec a c + vecMulVec c a) =
      (a ⬝ᵥ (P *ᵥ a) + c ⬝ᵥ (P *ᵥ c)) ^ 2 := by
  simp only [ip_sub_left, ip_sub_right, ip_add_left, ip_add_right, ip_vecMulVec]
  rw [dot_swap_sym P hP c a]
  ring

theorem h_pos (P : Matrix (Fin g) (Fin g) ℝ) (hP : P.PosDef) (v : Fin g → ℂ) (hv : v ≠ 0) :
    0 < imV v ⬝ᵥ (P *ᵥ imV v) + reV v ⬝ᵥ (P *ᵥ reV v) := by
  have h1 := hP.posSemidef.dotProduct_mulVec_nonneg (imV v)
  have h2 := hP.posSemidef.dotProduct_mulVec_nonneg (reV v)
  rw [star_trivial] at h1 h2
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv (funext hcon)
  by_cases him : imV v = 0
  · have hre : reV v ≠ 0 := by
      intro hre
      apply hi
      apply Complex.ext
      · exact congrFun hre i
      · exact congrFun him i
    have := hP.dotProduct_mulVec_pos hre
    rw [star_trivial] at this
    linarith
  · have := hP.dotProduct_mulVec_pos him
    rw [star_trivial] at this
    linarith

theorem main_bound (t : ℝ) (p : Pt g) (v : Fin g → ℂ) (Y : Pt g) (hpd : (imM p.1).PosDef)
    (hY : Y.1ᵀ = Y.1) (h : ℝ) (hh : 0 < h)
    (hDS : ip (imM p.1)⁻¹ (vecMulVec (imV v) (imV v) - vecMulVec (reV v) (reV v))
        (vecMulVec (imV v) (imV v) - vecMulVec (reV v) (reV v)) +
      ip (imM p.1)⁻¹ (vecMulVec (imV v) (reV v) + vecMulVec (reV v) (imV v))
        (vecMulVec (imV v) (reV v) + vecMulVec (reV v) (imV v)) = h ^ 2) :
    Complex.normSq (del (0, v) (kmet g t (0, v) Y) p) ≤ t ^ 4 * h ^ 2 * (kmet g t Y Y p).re ∧
      0 ≤ (kmet g t Y Y p).re := by
  have hu : IsUnit (imM p.1).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hP : ((imM p.1)⁻¹).PosDef := hpd.inv
  have hPs : ((imM p.1)⁻¹)ᵀ = (imM p.1)⁻¹ := symP _ hP
  have hK : (imM Y.1)ᵀ = imM Y.1 := by
    show (Y.1.map Complex.im)ᵀ = Y.1.map Complex.im
    rw [← Matrix.transpose_map, hY]
  have hK' : (imM (I • Y.1))ᵀ = imM (I • Y.1) := by
    show ((I • Y.1).map Complex.im)ᵀ = (I • Y.1).map Complex.im
    rw [← Matrix.transpose_map, Matrix.transpose_smul, hY]
  have hD : (vecMulVec (imV v) (imV v) - vecMulVec (reV v) (reV v))ᵀ =
      vecMulVec (imV v) (imV v) - vecMulVec (reV v) (reV v) := by
    rw [Matrix.transpose_sub, Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec]
  have hS : (vecMulVec (imV v) (reV v) + vecMulVec (reV v) (imV v))ᵀ =
      vecMulVec (imV v) (reV v) + vecMulVec (reV v) (imV v) := by
    rw [Matrix.transpose_add, Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec, add_comm]
  have hb := bessel _ hP.posSemidef _ _ _ _ hK hK' hD hS h hh hDS
  rw [lam_eq t p v Y hu, Complex.normSq_mk, kmet_YY_re t p Y hu]
  unfold Bq
  simp only [Prod.smul_fst, Prod.smul_snd]
  rw [Bform_same _ _ _ _ _ hPs hK, Bform_same _ _ _ _ _ hPs hK']
  have hQ1 := hP.posSemidef.dotProduct_mulVec_nonneg
    (imV Y.2 - imM Y.1 *ᵥ ((imM p.1)⁻¹ *ᵥ imV p.2))
  have hQ2 := hP.posSemidef.dotProduct_mulVec_nonneg
    (imV (I • Y.2) - imM (I • Y.1) *ᵥ ((imM p.1)⁻¹ *ᵥ imV p.2))
  rw [star_trivial] at hQ1 hQ2
  have hKK := ip_self_nonneg _ _ hP.posSemidef hK
  have hKK' := ip_self_nonneg _ _ hP.posSemidef hK'
  constructor
  · have e1 := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ t ^ 4 / 4)
    have e2 : 0 ≤ t ^ 6 * h ^ 2 * ((imV Y.2 - imM Y.1 *ᵥ ((imM p.1)⁻¹ *ᵥ imV p.2)) ⬝ᵥ
        ((imM p.1)⁻¹ *ᵥ (imV Y.2 - imM Y.1 *ᵥ ((imM p.1)⁻¹ *ᵥ imV p.2))) +
        (imV (I • Y.2) - imM (I • Y.1) *ᵥ ((imM p.1)⁻¹ *ᵥ imV p.2)) ⬝ᵥ
        ((imM p.1)⁻¹ *ᵥ (imV (I • Y.2) - imM (I • Y.1) *ᵥ ((imM p.1)⁻¹ *ᵥ imV p.2)))) :=
      mul_nonneg (by positivity) (add_nonneg hQ1 hQ2)
    nlinarith [e1, e2]
  · have ht : 0 ≤ t ^ 2 := by positivity
    nlinarith [mul_nonneg ht hQ1, mul_nonneg ht hQ2]

end fin

section fin2

variable {g : ℕ}

theorem attained (t : ℝ) (p : Pt g) (v : Fin g → ℂ) (hpd : (imM p.1).PosDef) (hv : v ≠ 0)
    (h : ℝ) (hh : 0 < h)
    (hDS : ip (imM p.1)⁻¹ (vecMulVec (imV v) (imV v) - vecMulVec (reV v) (reV v))
        (vecMulVec (imV v) (imV v) - vecMulVec (reV v) (reV v)) +
      ip (imM p.1)⁻¹ (vecMulVec (imV v) (reV v) + vecMulVec (reV v) (imV v))
        (vecMulVec (imV v) (reV v) + vecMulVec (reV v) (imV v)) = h ^ 2) :
    ∃ Y : Pt g, Y.1ᵀ = Y.1 ∧ Y ≠ 0 ∧
      Complex.normSq (del (0, v) (kmet g t (0, v) Y) p) = t ^ 4 * h ^ 2 * (kmet g t Y Y p).re ∧
      0 < (kmet g t Y Y p).re := by
  have hu : IsUnit (imM p.1).det := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hP : ((imM p.1)⁻¹).PosDef := hpd.inv
  have hPs : ((imM p.1)⁻¹)ᵀ = (imM p.1)⁻¹ := symP _ hP
  have hKS : imM (vecMulVec v v) = vecMulVec (imV v) (reV v) + vecMulVec (reV v) (imV v) := by
    ext i j
    simp [vecMulVec_apply, Complex.mul_im, imV, reV]
    ring
  have hKD : imM (I • vecMulVec v v) =
      -(vecMulVec (imV v) (imV v) - vecMulVec (reV v) (reV v)) := by
    ext i j
    simp [vecMulVec_apply, Complex.mul_re, imV, reV]
  have hD : (vecMulVec (imV v) (imV v) - vecMulVec (reV v) (reV v))ᵀ =
      vecMulVec (imV v) (imV v) - vecMulVec (reV v) (reV v) := by
    rw [Matrix.transpose_sub, Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec]
  have hS : (vecMulVec (imV v) (reV v) + vecMulVec (reV v) (imV v))ᵀ =
      vecMulVec (imV v) (reV v) + vecMulVec (reV v) (imV v) := by
    rw [Matrix.transpose_add, Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec, add_comm]
  have hK1 : (imM (vecMulVec v v))ᵀ = imM (vecMulVec v v) := by
    rw [hKS, hS]
  have hK2 : (imM (I • vecMulVec v v))ᵀ = imM (I • vecMulVec v v) := by
    rw [hKD, Matrix.transpose_neg, hD]
  let u : Fin g → ℂ := fun i =>
    ⟨(imM (I • vecMulVec v v) *ᵥ ((imM p.1)⁻¹ *ᵥ imV p.2)) i,
      (imM (vecMulVec v v) *ᵥ ((imM p.1)⁻¹ *ᵥ imV p.2)) i⟩
  have hu1 : imV u = imM (vecMulVec v v) *ᵥ ((imM p.1)⁻¹ *ᵥ imV p.2) := rfl
  have hu2 : imV (I • u) = imM (I • vecMulVec v v) *ᵥ ((imM p.1)⁻¹ *ᵥ imV p.2) := by
    rw [imV_I]
  have hDSS := ip_self_nonneg _ _ hP.posSemidef hS
  have hDDD := ip_self_nonneg _ _ hP.posSemidef hD
  refine ⟨(vecMulVec v v, u), Matrix.transpose_vecMulVec v v, ?_, ?_⟩
  · intro h0
    apply hv
    funext i
    have h1 := congrFun (congrFun (congrArg Prod.fst h0) i) i
    simp only [vecMulVec_apply, Prod.fst_zero, Matrix.zero_apply, mul_self_eq_zero] at h1
    simpa using h1
  · rw [lam_eq t p v _ hu, Complex.normSq_mk, kmet_YY_re t p _ hu]
    unfold Bq
    simp only [Prod.smul_mk]
    rw [Bform_same _ _ _ _ _ hPs hK1, Bform_same _ _ _ _ _ hPs hK2, hu1, hu2]
    simp only [sub_self, zero_dotProduct, mul_zero, zero_add]
    rw [hKS, hKD]
    simp only [ip_neg_left, ip_neg_right, neg_neg]
    rw [ip_comm _ (vecMulVec (imV v) (imV v) - vecMulVec (reV v) (reV v))]
    constructor
    · linear_combination (t ^ 4 / 4 * (ip (imM p.1)⁻¹
        (vecMulVec (imV v) (imV v) - vecMulVec (reV v) (reV v))
        (vecMulVec (imV v) (imV v) - vecMulVec (reV v) (reV v)) +
        ip (imM p.1)⁻¹ (vecMulVec (imV v) (reV v) + vecMulVec (reV v) (imV v))
        (vecMulVec (imV v) (reV v) + vecMulVec (reV v) (imV v)))) * hDS
    · nlinarith [hDS]

end fin2

end Mok375801

open Mok375801 in
theorem OMA.solution : type_of% @OMA.S_mo_375801.main := by
  intro g t Z w v _hZ hY hv0
  have hu : IsUnit (imM ((Z, w) : Pt g).1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hY.isUnit
  have hP : ((imM Z)⁻¹).PosDef := hY.inv
  have hPs : ((imM Z)⁻¹)ᵀ = (imM Z)⁻¹ := symP _ hP
  have hh := h_pos _ hP v hv0
  have hDS := hDS_eq _ hPs (imV v) (reV v)
  have hhv : OMA.S_mo_375801.hv Z v = ((imV v ⬝ᵥ ((imM Z)⁻¹ *ᵥ imV v) + reV v ⬝ᵥ ((imM Z)⁻¹ *ᵥ reV v) : ℝ) : ℂ) := by
    unfold OMA.S_mo_375801.hv
    rw [star_dot_real]
    apply Complex.ext
    · simp only [ofReal_re]
      ring
    · simp only [ofReal_im]
      rw [dot_swap_sym _ hPs (reV v) (imV v)]
      ring
  constructor
  · rw [kmet_XX t (Z, w) v hu, hhv]
    push_cast
    ring
  · unfold curv
    rw [first_term t (Z, w) v hu]
    have hsup : sSup {r : ℝ | ∃ Y : Pt g, Y.1ᵀ = Y.1 ∧ Y ≠ 0 ∧
        r = Complex.normSq (del (0, v) (kmet g t (0, v) Y) (Z, w)) / (kmet g t Y Y (Z, w)).re} =
        t ^ 4 * (imV v ⬝ᵥ ((imM Z)⁻¹ *ᵥ imV v) + reV v ⬝ᵥ ((imM Z)⁻¹ *ᵥ reV v)) ^ 2 := by
      apply IsGreatest.csSup_eq
      constructor
      · obtain ⟨Y, hYs, hYne, heq, hpos⟩ := attained t (Z, w) v hY hv0 _ hh hDS
        refine ⟨Y, hYs, hYne, ?_⟩
        rw [heq, mul_div_assoc, div_self hpos.ne', mul_one]
      · rintro r ⟨Y, hYs, _, rfl⟩
        obtain ⟨hb, hg⟩ := main_bound t (Z, w) v Y hY hYs _ hh hDS
        rcases hg.eq_or_lt with h0 | hpos
        · rw [← h0, div_zero]
          positivity
        · rw [div_le_iff₀ hpos]
          exact hb
    rw [hsup, hhv]
    push_cast
    ring

