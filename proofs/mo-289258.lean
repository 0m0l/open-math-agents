import OMAStatements.S_mo_289258
import Mathlib
-- Credit: @pankajarm

namespace X149C

open OMA.S_mo_289258
open scoped TensorProduct

theorem castObj_rfl' (V : FractalData) {φ : ℝ} (h : φ = φ) (x : V.obj φ) :
    castObj V h x = x := rfl

theorem castObj_trans' (V : FractalData) {φ ψ χ : ℝ} (h1 : φ = ψ) (h2 : ψ = χ) (x : V.obj φ) :
    castObj V h2 (castObj V h1 x) = castObj V (h1.trans h2) x := by
  subst h1; subst h2; rfl

theorem d_castObj (V : FractalData) {φ ψ : ℝ} (h : φ = ψ) (x : V.obj φ) :
    V.d ψ (castObj V h x) = castObj V (congrArg (· + 1) h) (V.d φ x) := by
  subst h; rfl

theorem castObj_add' (V : FractalData) {φ ψ : ℝ} (h : φ = ψ) (x y : V.obj φ) :
    castObj V h (x + y) = castObj V h x + castObj V h y := map_add _ _ _

theorem lof_reindex (A B : FractalData) (ψ : ℝ) {i j : ℝ} (h : i = j) (a : A.obj i)
    (b : B.obj (ψ - i)) :
    DirectSum.lof ℂ ℝ (fun β : ℝ => A.obj β ⊗[ℂ] B.obj (ψ - β)) i (a ⊗ₜ b) =
      DirectSum.lof ℂ ℝ (fun β : ℝ => A.obj β ⊗[ℂ] B.obj (ψ - β)) j
        (castObj A h a ⊗ₜ castObj B (by rw [h]) b) := by
  subst h; rfl

theorem phase_add_one (α : ℝ) : fractalPhase (α + 1) = -fractalPhase α := by
  unfold fractalPhase
  rw [show (Real.pi : ℂ) * Complex.I * ((α + 1 : ℝ) : ℂ) =
    (Real.pi : ℂ) * Complex.I * (α : ℂ) + Real.pi * Complex.I by push_cast; ring]
  rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring

theorem tensorDiff_lof (V W : FractalData) (φ α : ℝ) (v : V.obj α) (w : W.obj (φ - α)) :
    tensorDiff V W φ (DirectSum.lof ℂ ℝ (fun β : ℝ => V.obj β ⊗[ℂ] W.obj (φ - β)) α (v ⊗ₜ w)) =
      DirectSum.lof ℂ ℝ (fun β : ℝ => V.obj β ⊗[ℂ] W.obj ((φ + 1) - β)) (α + 1)
        (V.d α v ⊗ₜ castObj W (add_sub_add_right_eq_sub φ α 1).symm w) +
      fractalPhase α • DirectSum.lof ℂ ℝ (fun β : ℝ => V.obj β ⊗[ℂ] W.obj ((φ + 1) - β)) α
        (v ⊗ₜ castObj W (sub_add_eq_add_sub φ α 1) (W.d (φ - α) w)) := by
  unfold tensorDiff
  rw [DirectSum.toModule_lof]
  simp

theorem neg_smul_add_smul {M : Type} [AddCommGroup M] [Module ℂ M] (c : ℂ) (x : M) :
    -c • x + c • x = 0 := by rw [neg_smul, neg_add_cancel]

theorem part1 (V W : FractalData) (hV : IsFractalComplex V) (hW : IsFractalComplex W) :
    IsFractalComplex (tensorData V W) := by
  intro φ
  show (tensorDiff V W (φ + 1)).comp (tensorDiff V W φ) = 0
  apply DirectSum.linearMap_ext; intro α
  apply TensorProduct.ext'; intro v w
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply]
  rw [tensorDiff_lof, map_add, map_smul, tensorDiff_lof, tensorDiff_lof]
  have h1 : V.d (α + 1) (V.d α v) = 0 := by
    have := congrArg (fun f => f v) (hV α); simpa using this
  rw [h1, d_castObj, d_castObj, castObj_trans', castObj_trans']
  have h2 : W.d (φ - α + 1) (W.d (φ - α) w) = 0 := by
    have := congrArg (fun f => f w) (hW (φ - α)); simpa using this
  rw [h2]
  simp only [TensorProduct.zero_tmul, map_zero, zero_add, TensorProduct.tmul_zero, smul_zero,
    add_zero, phase_add_one]
  simp only [castObj_trans']
  exact neg_smul_add_smul _ _

end X149C

namespace X149C
open OMA.S_mo_289258
open scoped TensorProduct

noncomputable def cc (a b : ℝ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I *
    ((b * ⌊a⌋ - a * ⌊b⌋ + (⌊a⌋ : ℝ) * ⌊b⌋ : ℝ) : ℂ))

theorem exp_two_pi_int (k : ℤ) : Complex.exp ((Real.pi : ℂ) * Complex.I * ((2 * k : ℝ) : ℂ)) = 1 := by
  rw [show (Real.pi : ℂ) * Complex.I * ((2 * k : ℝ) : ℂ) = k * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem cc_prop : IsSwapChainScalar cc := by
  intro α β
  refine ⟨Complex.exp_ne_zero _, ?_, ?_⟩
  · unfold cc fractalPhase
    rw [← Complex.exp_add, Int.floor_add_one]
    congr 1
    push_cast; ring
  · unfold cc fractalPhase
    rw [← Complex.exp_add, Int.floor_add_one]
    have := exp_two_pi_int ⌊α⌋
    rw [show (Real.pi : ℂ) * Complex.I * (α : ℂ) + (Real.pi : ℂ) * Complex.I *
      ((((β + 1) * ((⌊α⌋ : ℤ) : ℝ) - α * (((⌊β⌋ + 1 : ℤ)) : ℝ) +
        ((⌊α⌋ : ℤ) : ℝ) * ((⌊β⌋ + 1 : ℤ) : ℝ)) : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I * ((2 * (⌊α⌋ : ℤ) : ℝ) : ℂ) +
      (Real.pi : ℂ) * Complex.I * ((β * ⌊α⌋ - α * ⌊β⌋ + (⌊α⌋ : ℝ) * ⌊β⌋ : ℝ) : ℂ) by
        push_cast; ring]
    rw [Complex.exp_add, this, one_mul]

theorem cc_symm (α β : ℝ) : cc α β * cc β α = 1 := by
  unfold cc
  rw [← Complex.exp_add]
  rw [show (Real.pi : ℂ) * Complex.I * ((β * ⌊α⌋ - α * ⌊β⌋ + (⌊α⌋ : ℝ) * ⌊β⌋ : ℝ) : ℂ) +
      (Real.pi : ℂ) * Complex.I * ((α * ⌊β⌋ - β * ⌊α⌋ + (⌊β⌋ : ℝ) * ⌊α⌋ : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I * ((2 * ((⌊α⌋ * ⌊β⌋ : ℤ)) : ℝ) : ℂ) by push_cast; ring]
  exact exp_two_pi_int _

theorem exp_pi_int (k : ℤ) : Complex.exp ((Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ)) =
    (-1 : ℂ) ^ k := by
  rw [show (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = k * (Real.pi * Complex.I) by
    push_cast; ring]
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

theorem cc_int (m n : ℤ) : cc (m : ℝ) (n : ℝ) = (-1 : ℂ) ^ (m * n) := by
  unfold cc
  rw [Int.floor_intCast, Int.floor_intCast, ← exp_pi_int]
  congr 2
  push_cast; ring

theorem phase_int (n : ℤ) : fractalPhase (n : ℝ) = (-1 : ℂ) ^ n := exp_pi_int n

theorem neg_one_zpow_eq (a b k : ℤ) (h : a = b + 2 * k) : (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  rw [h, zpow_add₀ (by norm_num), zpow_mul]; norm_num

theorem part2c : (let cZ : ℤ → ℤ → ℂ := fun m n => (-1 : ℂ) ^ (m * n);
      (∀ m n : ℤ,
        cZ m n ≠ 0 ∧
        cZ (m + 1) n = fractalPhase (n : ℝ) * cZ m n ∧
        fractalPhase (m : ℝ) * cZ m (n + 1) = cZ m n ∧
        cZ m n * cZ n m = 1) ∧
      (∀ m k n : ℤ, cZ (m + k) n = cZ m n * cZ k n) ∧
      (∀ m n k : ℤ, cZ m (n + k) = cZ m n * cZ m k)) := by
  intro cZ
  refine ⟨fun m n => ⟨?_, ?_, ?_, ?_⟩, fun m k n => ?_, fun m n k => ?_⟩
  · exact zpow_ne_zero _ (by norm_num)
  · show (-1 : ℂ) ^ ((m + 1) * n) = fractalPhase (n : ℝ) * (-1 : ℂ) ^ (m * n)
    rw [phase_int, ← zpow_add₀ (by norm_num)]; congr 1; ring
  · show fractalPhase (m : ℝ) * (-1 : ℂ) ^ (m * (n + 1)) = (-1 : ℂ) ^ (m * n)
    rw [phase_int, ← zpow_add₀ (by norm_num)]
    exact neg_one_zpow_eq _ _ m (by ring)
  · show (-1 : ℂ) ^ (m * n) * (-1 : ℂ) ^ (n * m) = 1
    rw [← zpow_add₀ (by norm_num), neg_one_zpow_eq _ 0 (m * n) (by ring)]; simp
  · show (-1 : ℂ) ^ ((m + k) * n) = (-1 : ℂ) ^ (m * n) * (-1 : ℂ) ^ (k * n)
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  · show (-1 : ℂ) ^ (m * (n + k)) = (-1 : ℂ) ^ (m * n) * (-1 : ℂ) ^ (m * k)
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring

theorem phase_half : fractalPhase (1 / 2) = Complex.I := by
  unfold fractalPhase
  rw [show (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ)) : ℂ) = Real.pi / 2 * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

theorem part2b : ¬ ∃ c : ℝ → ℝ → ℂ,
      IsSwapChainScalar c ∧
      (∀ α β γ : ℝ, c (α + β) γ = c α γ * c β γ) ∧
      (∀ α β γ : ℝ, c α (β + γ) = c α β * c α γ) := by
  rintro ⟨c, hc, h1, h2⟩
  have hz1 : ∀ γ, c 0 γ = 1 := by
    intro γ
    have h := h1 0 0 γ
    rw [add_zero] at h
    have hne := (hc 0 γ).1
    have : c 0 γ * (c 0 γ - 1) = 0 := by rw [mul_sub, ← h]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hne
    · exact sub_eq_zero.mp h'
  have hz2 : ∀ α, c α 0 = 1 := by
    intro α
    have h := h2 α 0 0
    rw [add_zero] at h
    have hne := (hc α 0).1
    have : c α 0 * (c α 0 - 1) = 0 := by rw [mul_sub, ← h]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hne
    · exact sub_eq_zero.mp h'
  have e1 : c (1 / 2) (1 / 2) * c (1 / 2) (1 / 2) = Complex.I := by
    rw [← h1, show (1 / 2 : ℝ) + 1 / 2 = 0 + 1 by norm_num, (hc 0 (1 / 2)).2.1, hz1, phase_half,
      mul_one]
  have e2 : Complex.I * (c (1 / 2) (1 / 2) * c (1 / 2) (1 / 2)) = 1 := by
    rw [← h2, show (1 / 2 : ℝ) + 1 / 2 = 0 + 1 by norm_num, ← phase_half, (hc (1 / 2) 0).2.2,
      hz2]
  rw [e1, Complex.I_mul_I] at e2
  norm_num at e2

theorem part3 : ∀ φ : ℝ, ∃! p : ℝ × ℤ, 0 ≤ p.1 ∧ p.1 < 1 ∧ φ = p.1 + (p.2 : ℝ) := by
  intro φ
  refine ⟨(φ - ⌊φ⌋, ⌊φ⌋), ⟨by simp, by
    have := Int.lt_floor_add_one φ; simp only; linarith, by simp⟩, ?_⟩
  rintro ⟨r, k⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  have hk : ⌊φ⌋ = k := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  rw [hk]
  ext
  · simp only; linarith
  · rfl

end X149C

namespace X149C
open OMA.S_mo_289258
open scoped TensorProduct

theorem swap_lof (c : ℝ → ℝ → ℂ) (V W : FractalData) (φ α : ℝ) (v : V.obj α)
    (w : W.obj (φ - α)) :
    swapLinear c V W φ (DirectSum.lof ℂ ℝ (fun β : ℝ => V.obj β ⊗[ℂ] W.obj (φ - β)) α (v ⊗ₜ w)) =
      c α (φ - α) • DirectSum.lof ℂ ℝ (fun β : ℝ => W.obj β ⊗[ℂ] V.obj (φ - β)) (φ - α)
        (w ⊗ₜ castObj V (sub_sub_cancel φ α).symm v) := by
  unfold swapLinear
  rw [DirectSum.toModule_lof]
  simp

theorem comb {M : Type} [AddCommGroup M] [Module ℂ M] (a b a' b' : ℂ) (X Y : M)
    (h1 : a' = b * a) (h2 : b' = a) :
    a • (X + b • Y) = a' • Y + b' • X := by
  rw [h1, h2, smul_add, smul_smul, mul_comm, add_comm]

theorem swap_chain (V W : FractalData) (φ : ℝ) :
    (tensorDiff W V φ).comp (swapLinear cc V W φ) =
      (swapLinear cc V W (φ + 1)).comp (tensorDiff V W φ) := by
  apply DirectSum.linearMap_ext; intro α
  apply TensorProduct.ext'; intro v w
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [swap_lof, map_smul, tensorDiff_lof, tensorDiff_lof, map_add, map_smul, swap_lof, swap_lof]
  rw [lof_reindex W V (φ + 1) (show φ + 1 - (α + 1) = φ - α by ring),
    lof_reindex W V (φ + 1) (show φ + 1 - α = φ - α + 1 by ring)]
  simp only [castObj_trans', d_castObj, castObj_rfl']
  have e1 : cc (α + 1) (φ + 1 - (α + 1)) = fractalPhase (φ - α) * cc α (φ - α) := by
    rw [show φ + 1 - (α + 1) = φ - α by ring]; exact (cc_prop α (φ - α)).2.1
  have e2 : fractalPhase α * cc α (φ + 1 - α) = cc α (φ - α) := by
    rw [show φ + 1 - α = φ - α + 1 by ring]; exact (cc_prop α (φ - α)).2.2
  rw [smul_smul]
  exact comb _ _ _ _ _ _ e1 e2

theorem swap_invol (V W : FractalData) (φ : ℝ) :
    (swapLinear cc W V φ).comp (swapLinear cc V W φ) = LinearMap.id := by
  apply DirectSum.linearMap_ext; intro α
  apply TensorProduct.ext'; intro v w
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_comp]
  rw [swap_lof, map_smul, swap_lof]
  rw [lof_reindex V W φ (show φ - (φ - α) = α by ring)]
  simp only [castObj_trans', castObj_rfl', smul_smul]
  have e : cc α (φ - α) * cc (φ - α) (φ - (φ - α)) = 1 := by
    rw [show φ - (φ - α) = α by ring]; exact cc_symm _ _
  rw [e, one_smul]

theorem part2a : ∃ c : ℝ → ℝ → ℂ,
      IsSwapChainScalar c ∧
      (∀ α β : ℝ, c α β * c β α = 1) ∧
      (∀ m n : ℤ, c (m : ℝ) (n : ℝ) = (-1 : ℂ) ^ (m * n)) ∧
      (∀ V W : FractalData, ∀ φ : ℝ,
        (tensorDiff W V φ).comp (swapLinear c V W φ) =
          (swapLinear c V W (φ + 1)).comp (tensorDiff V W φ) ∧
        (swapLinear c W V φ).comp (swapLinear c V W φ) = LinearMap.id) :=
  ⟨cc, cc_prop, cc_symm, cc_int, fun V W φ => ⟨swap_chain V W φ, swap_invol V W φ⟩⟩

end X149C

namespace X149C
open OMA.S_mo_289258
open scoped TensorProduct

theorem fm_ext {V W : FractalData} (F G : FractalMap V W) (h : ∀ φ, F.toFun φ = G.toFun φ) :
    F = G := by
  cases F; cases G; congr; funext φ; exact h φ

theorem unit_complex : IsFractalComplex unitData := by
  intro φ
  show (0 : unitData.obj (φ + 1) →ₗ[ℂ] unitData.obj (φ + 1 + 1)).comp 0 = 0
  simp

theorem unit_d (φ : ℝ) (f : unitData.obj φ) : unitData.d φ f = 0 := rfl

theorem phase_zero : fractalPhase 0 = 1 := by
  unfold fractalPhase; simp

theorem castObj_unit (a b : ℝ) (h : a = b) (f : unitData.obj a) (x : PLift (b = 0)) :
    (show PLift (b = 0) → ℂ from castObj unitData h f) x = f ⟨h.trans x.down⟩ := by
  subst h; rfl

theorem unit_zero (a : ℝ) (ha : a ≠ 0) (f : unitData.obj a) : f = 0 := by
  funext x; exact absurd x.down ha

def one (a : ℝ) : unitData.obj a := fun _ => 1

noncomputable def lB (V : FractalData) (φ α : ℝ) :
    unitData.obj α →ₗ[ℂ] V.obj (φ - α) →ₗ[ℂ] V.obj φ :=
  LinearMap.mk₂ ℂ (fun (f : PLift (α = 0) → ℂ) v =>
      if h : α = 0 then f ⟨h⟩ • castObj V (by rw [h, sub_zero]) v else 0)
    (by
      intro f g v; split_ifs with h
      · exact add_smul (f ⟨h⟩) (g ⟨h⟩) _
      · simp)
    (by
      intro c f v; split_ifs with h
      · exact mul_smul c (f ⟨h⟩) _
      · simp)
    (by
      intro f v w; split_ifs with h
      · rw [map_add, smul_add]
      · simp)
    (by
      intro c f v; split_ifs with h
      · rw [map_smul, smul_comm]
      · simp)

noncomputable def lMap (V : FractalData) (φ : ℝ) : tensorSpace unitData V φ →ₗ[ℂ] V.obj φ :=
  DirectSum.toModule ℂ ℝ (V.obj φ) fun α => TensorProduct.lift (lB V φ α)

noncomputable def lInvMap (V : FractalData) (φ : ℝ) : V.obj φ →ₗ[ℂ] tensorSpace unitData V φ :=
  (DirectSum.lof ℂ ℝ (fun β : ℝ => unitData.obj β ⊗[ℂ] V.obj (φ - β)) 0).comp
    ((TensorProduct.mk ℂ (unitData.obj 0) (V.obj (φ - 0)) (one 0)).comp
      (castObj V (sub_zero φ).symm).toLinearMap)

theorem lMap_lof0 (V : FractalData) (φ : ℝ) (f : unitData.obj 0) (v : V.obj (φ - 0)) :
    lMap V φ (DirectSum.lof ℂ ℝ (fun β : ℝ => unitData.obj β ⊗[ℂ] V.obj (φ - β)) 0 (f ⊗ₜ v)) =
      f ⟨rfl⟩ • castObj V (sub_zero φ) v := by
  unfold lMap
  rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
  unfold lB
  exact dif_pos rfl

theorem lInv_apply (V : FractalData) (φ : ℝ) (v : V.obj φ) :
    lInvMap V φ v = DirectSum.lof ℂ ℝ (fun β : ℝ => unitData.obj β ⊗[ℂ] V.obj (φ - β)) 0
      (one 0 ⊗ₜ castObj V (sub_zero φ).symm v) := rfl

theorem zero_lof (V : FractalData) (φ α : ℝ) (hα : α ≠ 0) (f : unitData.obj α)
    (v : V.obj (φ - α)) :
    DirectSum.lof ℂ ℝ (fun β : ℝ => unitData.obj β ⊗[ℂ] V.obj (φ - β)) α (f ⊗ₜ v) = 0 := by
  rw [unit_zero α hα f, TensorProduct.zero_tmul, map_zero]

theorem tensorDiff_unit (V : FractalData) (φ α : ℝ) (f : unitData.obj α) (v : V.obj (φ - α)) :
    tensorDiff unitData V φ
      (DirectSum.lof ℂ ℝ (fun β : ℝ => unitData.obj β ⊗[ℂ] V.obj (φ - β)) α (f ⊗ₜ v)) =
      fractalPhase α • DirectSum.lof ℂ ℝ (fun β : ℝ => unitData.obj β ⊗[ℂ] V.obj ((φ + 1) - β)) α
        (f ⊗ₜ castObj V (sub_add_eq_add_sub φ α 1) (V.d (φ - α) v)) := by
  rw [tensorDiff_lof, unit_d, TensorProduct.zero_tmul, map_zero, zero_add]

theorem left_unitor (V : FractalData) :
    ∃ (l : FractalMap (tensorData unitData V) V) (lInv : FractalMap V (tensorData unitData V)),
      lInv.comp l = FractalMap.id (tensorData unitData V) ∧ l.comp lInv = FractalMap.id V := by
  let l : FractalMap (tensorData unitData V) V :=
    { toFun := lMap V
      comm := by
        intro φ
        show (V.d φ).comp (lMap V φ) = (lMap V (φ + 1)).comp (tensorDiff unitData V φ)
        apply DirectSum.linearMap_ext; intro α
        apply TensorProduct.ext'; intro f v
        simp only [LinearMap.coe_comp, Function.comp_apply]
        by_cases hα : α = 0
        · subst hα
          rw [tensorDiff_unit, phase_zero, one_smul, lMap_lof0, lMap_lof0, map_smul, d_castObj,
            castObj_trans']
        · rw [zero_lof V φ α hα]
          simp only [map_zero] }
  let lInv : FractalMap V (tensorData unitData V) :=
    { toFun := lInvMap V
      comm := by
        intro φ
        show (tensorDiff unitData V φ).comp (lInvMap V φ) = (lInvMap V (φ + 1)).comp (V.d φ)
        apply LinearMap.ext; intro v
        simp only [LinearMap.coe_comp, Function.comp_apply]
        rw [lInv_apply, lInv_apply, tensorDiff_unit, phase_zero, one_smul, d_castObj,
          castObj_trans'] }
  refine ⟨l, lInv, ?_, ?_⟩
  · apply fm_ext; intro φ
    show (lInvMap V φ).comp (lMap V φ) = LinearMap.id
    apply DirectSum.linearMap_ext; intro α
    apply TensorProduct.ext'; intro f v
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_comp]
    by_cases hα : α = 0
    · subst hα
      rw [lMap_lof0, lInv_apply, map_smul, castObj_trans', castObj_rfl']
      have hf : f ⟨rfl⟩ • one 0 = f := by
        funext x; show f ⟨rfl⟩ * 1 = f x; rw [mul_one]
      conv_rhs => rw [← hf]
      rw [TensorProduct.smul_tmul]
    · rw [zero_lof V φ α hα, map_zero, map_zero]
  · apply fm_ext; intro φ
    show (lMap V φ).comp (lInvMap V φ) = LinearMap.id
    apply LinearMap.ext; intro v
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id]
    rw [lInv_apply, lMap_lof0, castObj_trans', castObj_rfl']
    exact one_smul ℂ v

end X149C

namespace X149C
open OMA.S_mo_289258
open scoped TensorProduct

theorem castObj_unit' (a b : ℝ) (h : a = b) (f : unitData.obj a) (x : PLift (b = 0)) :
    castObj unitData h f x = f ⟨h.trans x.down⟩ := by
  subst h; rfl

theorem castObj_one (a b : ℝ) (h : a = b) : castObj unitData h (one a) = one b := by
  subst h; rfl

noncomputable def rB (V : FractalData) (φ α : ℝ) :
    V.obj α →ₗ[ℂ] unitData.obj (φ - α) →ₗ[ℂ] V.obj φ :=
  LinearMap.mk₂ ℂ (fun v (f : unitData.obj (φ - α)) =>
      if h : φ - α = 0 then f ⟨h⟩ • castObj V (by linarith : α = φ) v else 0)
    (by
      intro v w f; split_ifs with h
      · rw [map_add, smul_add]
      · simp)
    (by
      intro c v f; split_ifs with h
      · rw [map_smul, smul_comm]
      · simp)
    (by
      intro v f g; split_ifs with h
      · exact add_smul (f ⟨h⟩) (g ⟨h⟩) _
      · simp)
    (by
      intro c v f; split_ifs with h
      · exact mul_smul c (f ⟨h⟩) _
      · simp)

noncomputable def rMap (V : FractalData) (φ : ℝ) : tensorSpace V unitData φ →ₗ[ℂ] V.obj φ :=
  DirectSum.toModule ℂ ℝ (V.obj φ) fun α => TensorProduct.lift (rB V φ α)

noncomputable def rInvMap (V : FractalData) (φ : ℝ) : V.obj φ →ₗ[ℂ] tensorSpace V unitData φ :=
  (DirectSum.lof ℂ ℝ (fun β : ℝ => V.obj β ⊗[ℂ] unitData.obj (φ - β)) φ).comp
    ((TensorProduct.mk ℂ (V.obj φ) (unitData.obj (φ - φ))).flip (one (φ - φ)))

theorem rInv_apply (V : FractalData) (φ : ℝ) (v : V.obj φ) :
    rInvMap V φ v = DirectSum.lof ℂ ℝ (fun β : ℝ => V.obj β ⊗[ℂ] unitData.obj (φ - β)) φ
      (v ⊗ₜ one (φ - φ)) := rfl

theorem rMap_lof_self (V : FractalData) (φ : ℝ) (v : V.obj φ) (f : unitData.obj (φ - φ)) :
    rMap V φ (DirectSum.lof ℂ ℝ (fun β : ℝ => V.obj β ⊗[ℂ] unitData.obj (φ - β)) φ (v ⊗ₜ f)) =
      f ⟨sub_self φ⟩ • v := by
  unfold rMap
  rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
  unfold rB
  exact dif_pos (sub_self φ)

theorem zero_lofR (V : FractalData) (φ α : ℝ) (hα : φ - α ≠ 0) (v : V.obj α)
    (f : unitData.obj (φ - α)) :
    DirectSum.lof ℂ ℝ (fun β : ℝ => V.obj β ⊗[ℂ] unitData.obj (φ - β)) α (v ⊗ₜ f) = 0 := by
  rw [unit_zero (φ - α) hα f, TensorProduct.tmul_zero, map_zero]

theorem tensorDiff_unitR (V : FractalData) (φ α : ℝ) (v : V.obj α) (f : unitData.obj (φ - α)) :
    tensorDiff V unitData φ
      (DirectSum.lof ℂ ℝ (fun β : ℝ => V.obj β ⊗[ℂ] unitData.obj (φ - β)) α (v ⊗ₜ f)) =
      DirectSum.lof ℂ ℝ (fun β : ℝ => V.obj β ⊗[ℂ] unitData.obj ((φ + 1) - β)) (α + 1)
        (V.d α v ⊗ₜ castObj unitData (add_sub_add_right_eq_sub φ α 1).symm f) := by
  rw [tensorDiff_lof, unit_d, map_zero, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]

theorem right_unitor (V : FractalData) :
    ∃ (r : FractalMap (tensorData V unitData) V) (rInv : FractalMap V (tensorData V unitData)),
      rInv.comp r = FractalMap.id (tensorData V unitData) ∧ r.comp rInv = FractalMap.id V := by
  let r : FractalMap (tensorData V unitData) V :=
    { toFun := rMap V
      comm := by
        intro φ
        show (V.d φ).comp (rMap V φ) = (rMap V (φ + 1)).comp (tensorDiff V unitData φ)
        apply DirectSum.linearMap_ext; intro α
        apply TensorProduct.ext'; intro v f
        simp only [LinearMap.coe_comp, Function.comp_apply]
        by_cases hα : φ - α = 0
        · have h' : φ = α := by linarith
          subst h'
          rw [tensorDiff_unitR, rMap_lof_self, rMap_lof_self, map_smul, castObj_unit']
        · rw [zero_lofR V φ α hα]
          simp only [map_zero] }
  let rInv : FractalMap V (tensorData V unitData) :=
    { toFun := rInvMap V
      comm := by
        intro φ
        show (tensorDiff V unitData φ).comp (rInvMap V φ) = (rInvMap V (φ + 1)).comp (V.d φ)
        apply LinearMap.ext; intro v
        simp only [LinearMap.coe_comp, Function.comp_apply]
        rw [rInv_apply, rInv_apply, tensorDiff_unitR, castObj_one] }
  refine ⟨r, rInv, ?_, ?_⟩
  · apply fm_ext; intro φ
    show (rInvMap V φ).comp (rMap V φ) = LinearMap.id
    apply DirectSum.linearMap_ext; intro α
    apply TensorProduct.ext'; intro v f
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_comp]
    by_cases hα : φ - α = 0
    · have h' : φ = α := by linarith
      subst h'
      rw [rMap_lof_self, rInv_apply]
      have hf : f ⟨sub_self φ⟩ • one (φ - φ) = f := by
        funext x; show f ⟨sub_self φ⟩ * 1 = f x; rw [mul_one]
      conv_rhs => rw [← hf]
      rw [TensorProduct.smul_tmul]
    · rw [zero_lofR V φ α hα, map_zero, map_zero]
  · apply fm_ext; intro φ
    show (rMap V φ).comp (rInvMap V φ) = LinearMap.id
    apply LinearMap.ext; intro v
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id]
    rw [rInv_apply, rMap_lof_self]
    exact one_smul ℂ v

end X149C

namespace X149C
open OMA.S_mo_289258
open scoped TensorProduct

theorem castObj_tensor (A B : FractalData) {ψ ψ' : ℝ} (h : ψ = ψ') (a : ℝ) (x : A.obj a)
    (y : B.obj (ψ - a)) :
    castObj (tensorData A B) h
      (DirectSum.lof ℂ ℝ (fun β : ℝ => A.obj β ⊗[ℂ] B.obj (ψ - β)) a (x ⊗ₜ y)) =
    DirectSum.lof ℂ ℝ (fun β : ℝ => A.obj β ⊗[ℂ] B.obj (ψ' - β)) a
      (x ⊗ₜ castObj B (by rw [h]) y) := by
  subst h; rfl

theorem tensorData_d (A B : FractalData) (φ : ℝ) (x : tensorSpace A B φ) :
    (tensorData A B).d φ x = tensorDiff A B φ x := rfl

theorem phase_add (a b : ℝ) : fractalPhase a * fractalPhase b = fractalPhase (a + b) := by
  unfold fractalPhase
  rw [← Complex.exp_add]; congr 1; push_cast; ring

noncomputable def fA (U V W : FractalData) (φ γ α : ℝ) :
    (U.obj α ⊗[ℂ] V.obj (γ - α)) ⊗[ℂ] W.obj (φ - γ) →ₗ[ℂ]
      tensorSpace U (tensorData V W) φ :=
  (DirectSum.lof ℂ ℝ (fun a : ℝ => U.obj a ⊗[ℂ] (tensorData V W).obj (φ - a)) α).comp
    ((TensorProduct.map LinearMap.id
      ((DirectSum.lof ℂ ℝ (fun b : ℝ => V.obj b ⊗[ℂ] W.obj (φ - α - b)) (γ - α)).comp
        (TensorProduct.map LinearMap.id
          (castObj W (show φ - γ = φ - α - (γ - α) by ring)).toLinearMap))).comp
      (TensorProduct.assoc ℂ (U.obj α) (V.obj (γ - α)) (W.obj (φ - γ))).toLinearMap)

noncomputable def fMap (U V W : FractalData) (φ : ℝ) :
    tensorSpace (tensorData U V) W φ →ₗ[ℂ] tensorSpace U (tensorData V W) φ :=
  DirectSum.toModule ℂ ℝ _ fun γ =>
    TensorProduct.lift (DirectSum.toModule ℂ ℝ _ fun α => TensorProduct.curry (fA U V W φ γ α))

theorem fMap_apply (U V W : FractalData) (φ γ α : ℝ) (u : U.obj α) (v : V.obj (γ - α))
    (w : W.obj (φ - γ)) :
    fMap U V W φ (DirectSum.lof ℂ ℝ (fun c : ℝ => (tensorData U V).obj c ⊗[ℂ] W.obj (φ - c)) γ
      (DirectSum.lof ℂ ℝ (fun a : ℝ => U.obj a ⊗[ℂ] V.obj (γ - a)) α (u ⊗ₜ v) ⊗ₜ w)) =
    DirectSum.lof ℂ ℝ (fun a : ℝ => U.obj a ⊗[ℂ] (tensorData V W).obj (φ - a)) α
      (u ⊗ₜ DirectSum.lof ℂ ℝ (fun b : ℝ => V.obj b ⊗[ℂ] W.obj (φ - α - b)) (γ - α)
        (v ⊗ₜ castObj W (show φ - γ = φ - α - (γ - α) by ring) w)) := by
  unfold fMap
  rw [DirectSum.toModule_lof]
  erw [TensorProduct.lift.tmul, DirectSum.toModule_lof, TensorProduct.curry_apply]

noncomputable def gB (U V W : FractalData) (φ α β : ℝ) :
    U.obj α ⊗[ℂ] (V.obj β ⊗[ℂ] W.obj (φ - α - β)) →ₗ[ℂ]
      tensorSpace (tensorData U V) W φ :=
  (DirectSum.lof ℂ ℝ (fun c : ℝ => (tensorData U V).obj c ⊗[ℂ] W.obj (φ - c)) (α + β)).comp
    ((TensorProduct.map
      ((DirectSum.lof ℂ ℝ (fun a : ℝ => U.obj a ⊗[ℂ] V.obj (α + β - a)) α).comp
        (TensorProduct.map LinearMap.id
          (castObj V (show β = α + β - α by ring)).toLinearMap))
      (castObj W (show φ - α - β = φ - (α + β) by ring)).toLinearMap).comp
      (TensorProduct.assoc ℂ (U.obj α) (V.obj β) (W.obj (φ - α - β))).symm.toLinearMap)

noncomputable def gMap (U V W : FractalData) (φ : ℝ) :
    tensorSpace U (tensorData V W) φ →ₗ[ℂ] tensorSpace (tensorData U V) W φ :=
  DirectSum.toModule ℂ ℝ _ fun α =>
    TensorProduct.lift (DirectSum.toModule ℂ ℝ _
      (fun β => (TensorProduct.curry (gB U V W φ α β)).flip)).flip

theorem gMap_apply (U V W : FractalData) (φ α β : ℝ) (u : U.obj α) (v : V.obj β)
    (w : W.obj (φ - α - β)) :
    gMap U V W φ (DirectSum.lof ℂ ℝ (fun a : ℝ => U.obj a ⊗[ℂ] (tensorData V W).obj (φ - a)) α
      (u ⊗ₜ DirectSum.lof ℂ ℝ (fun b : ℝ => V.obj b ⊗[ℂ] W.obj (φ - α - b)) β (v ⊗ₜ w))) =
    DirectSum.lof ℂ ℝ (fun c : ℝ => (tensorData U V).obj c ⊗[ℂ] W.obj (φ - c)) (α + β)
      (DirectSum.lof ℂ ℝ (fun a : ℝ => U.obj a ⊗[ℂ] V.obj (α + β - a)) α
        (u ⊗ₜ castObj V (show β = α + β - α by ring) v) ⊗ₜ
        castObj W (show φ - α - β = φ - (α + β) by ring) w) := by
  unfold gMap
  rw [DirectSum.toModule_lof]
  erw [TensorProduct.lift.tmul]
  change (DirectSum.toModule ℂ ℝ (U.obj α →ₗ[ℂ] tensorSpace (tensorData U V) W φ)
    (fun β => (TensorProduct.curry (gB U V W φ α β)).flip))
    (DirectSum.lof ℂ ℝ (fun b => V.obj b ⊗[ℂ] W.obj (φ - α - b)) β (v ⊗ₜ w)) u = _
  rw [DirectSum.toModule_lof, LinearMap.flip_apply, TensorProduct.curry_apply]
  unfold gB
  rfl

end X149C

namespace X149C
open OMA.S_mo_289258
open scoped TensorProduct

theorem lof_reindexP (U V W : FractalData) (φ : ℝ) {i j : ℝ} (h : i = j) (α : ℝ)
    (x : U.obj α) (y : V.obj (i - α)) (w : W.obj (φ - i)) :
    DirectSum.lof ℂ ℝ (fun c : ℝ => (tensorData U V).obj c ⊗[ℂ] W.obj (φ - c)) i
      (DirectSum.lof ℂ ℝ (fun a : ℝ => U.obj a ⊗[ℂ] V.obj (i - a)) α (x ⊗ₜ y) ⊗ₜ w) =
    DirectSum.lof ℂ ℝ (fun c : ℝ => (tensorData U V).obj c ⊗[ℂ] W.obj (φ - c)) j
      (DirectSum.lof ℂ ℝ (fun a : ℝ => U.obj a ⊗[ℂ] V.obj (j - a)) α
        (x ⊗ₜ castObj V (by rw [h]) y) ⊗ₜ castObj W (by rw [h]) w) := by
  subst h; rfl

theorem assoc_gf (U V W : FractalData) (φ : ℝ) :
    (gMap U V W φ).comp (fMap U V W φ) = LinearMap.id := by
  apply DirectSum.linearMap_ext; intro γ
  apply TensorProduct.ext
  apply DirectSum.linearMap_ext; intro α
  apply TensorProduct.ext'; intro u v
  apply LinearMap.ext; intro w
  show gMap U V W φ (fMap U V W φ
    (DirectSum.lof ℂ ℝ (fun c : ℝ => (tensorData U V).obj c ⊗[ℂ] W.obj (φ - c)) γ
      (DirectSum.lof ℂ ℝ (fun a : ℝ => U.obj a ⊗[ℂ] V.obj (γ - a)) α (u ⊗ₜ v) ⊗ₜ w))) =
    DirectSum.lof ℂ ℝ (fun c : ℝ => (tensorData U V).obj c ⊗[ℂ] W.obj (φ - c)) γ
      (DirectSum.lof ℂ ℝ (fun a : ℝ => U.obj a ⊗[ℂ] V.obj (γ - a)) α (u ⊗ₜ v) ⊗ₜ w)
  rw [fMap_apply, gMap_apply]
  rw [lof_reindexP U V W φ (show α + (γ - α) = γ by ring)]
  simp only [castObj_trans', castObj_rfl']

theorem assoc_fg (U V W : FractalData) (φ : ℝ) :
    (fMap U V W φ).comp (gMap U V W φ) = LinearMap.id := by
  apply DirectSum.linearMap_ext; intro α
  apply TensorProduct.ext
  apply LinearMap.ext; intro u
  apply DirectSum.linearMap_ext; intro β
  apply TensorProduct.ext'; intro v w
  show fMap U V W φ (gMap U V W φ
    (DirectSum.lof ℂ ℝ (fun a : ℝ => U.obj a ⊗[ℂ] (tensorData V W).obj (φ - a)) α
      (u ⊗ₜ DirectSum.lof ℂ ℝ (fun b : ℝ => V.obj b ⊗[ℂ] W.obj (φ - α - b)) β (v ⊗ₜ w)))) =
    DirectSum.lof ℂ ℝ (fun a : ℝ => U.obj a ⊗[ℂ] (tensorData V W).obj (φ - a)) α
      (u ⊗ₜ DirectSum.lof ℂ ℝ (fun b : ℝ => V.obj b ⊗[ℂ] W.obj (φ - α - b)) β (v ⊗ₜ w))
  rw [gMap_apply, fMap_apply]
  rw [lof_reindex V W (φ - α) (show α + β - α = β by ring)]
  simp only [castObj_trans', castObj_rfl']

end X149C

namespace X149C
open OMA.S_mo_289258
open scoped TensorProduct

theorem comb3 {M : Type} [AddCommGroup M] [Module ℂ M] (A B C : M) (p q r : ℂ)
    (h : r = p * q) : A + p • (B + q • C) = A + p • B + r • C := by
  rw [h, smul_add, smul_smul, add_assoc]

theorem assoc_fchain (U V W : FractalData) (φ : ℝ) :
    (tensorDiff U (tensorData V W) φ).comp (fMap U V W φ) =
      (fMap U V W (φ + 1)).comp (tensorDiff (tensorData U V) W φ) := by
  apply DirectSum.linearMap_ext; intro γ
  apply TensorProduct.ext
  apply DirectSum.linearMap_ext; intro α
  apply TensorProduct.ext'; intro u v
  apply LinearMap.ext; intro w
  show tensorDiff U (tensorData V W) φ (fMap U V W φ
    (DirectSum.lof ℂ ℝ (fun c : ℝ => (tensorData U V).obj c ⊗[ℂ] W.obj (φ - c)) γ
      (DirectSum.lof ℂ ℝ (fun a : ℝ => U.obj a ⊗[ℂ] V.obj (γ - a)) α (u ⊗ₜ v) ⊗ₜ w))) =
    fMap U V W (φ + 1) (tensorDiff (tensorData U V) W φ
    (DirectSum.lof ℂ ℝ (fun c : ℝ => (tensorData U V).obj c ⊗[ℂ] W.obj (φ - c)) γ
      (DirectSum.lof ℂ ℝ (fun a : ℝ => U.obj a ⊗[ℂ] V.obj (γ - a)) α (u ⊗ₜ v) ⊗ₜ w)))
  rw [fMap_apply]
  erw [tensorDiff_lof, tensorDiff_lof]
  erw [tensorDiff_lof, tensorDiff_lof]
  erw [map_add (castObj (tensorData V W) _), map_smul (castObj (tensorData V W) _)]
  erw [castObj_tensor, castObj_tensor]
  erw [castObj_tensor]
  erw [TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add, map_smul]
  erw [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', map_add, map_smul, map_add, map_add,
    map_smul, map_smul]
  erw [fMap_apply, fMap_apply, fMap_apply]
  erw [lof_reindex V W (φ + 1 - (α + 1)) (show γ + 1 - (α + 1) = γ - α by ring),
    lof_reindex V W (φ + 1 - α) (show γ + 1 - α = γ - α + 1 by ring)]
  simp only [castObj_trans', d_castObj, castObj_rfl']
  exact comb3 _ _ _ _ _ _ (phase_add α (γ - α) ▸ by ring_nf)

end X149C

namespace X149C
open OMA.S_mo_289258
open scoped TensorProduct

set_option maxHeartbeats 1000000 in
theorem assoc_gchain (U V W : FractalData) (φ : ℝ) :
    (tensorDiff (tensorData U V) W φ).comp (gMap U V W φ) =
      (gMap U V W (φ + 1)).comp (tensorDiff U (tensorData V W) φ) := by
  apply DirectSum.linearMap_ext; intro α
  apply TensorProduct.ext
  apply LinearMap.ext; intro u
  apply DirectSum.linearMap_ext; intro β
  apply TensorProduct.ext'; intro v w
  show tensorDiff (tensorData U V) W φ (gMap U V W φ
    (DirectSum.lof ℂ ℝ (fun a : ℝ => U.obj a ⊗[ℂ] (tensorData V W).obj (φ - a)) α
      (u ⊗ₜ DirectSum.lof ℂ ℝ (fun b : ℝ => V.obj b ⊗[ℂ] W.obj (φ - α - b)) β (v ⊗ₜ w)))) =
    gMap U V W (φ + 1) (tensorDiff U (tensorData V W) φ
    (DirectSum.lof ℂ ℝ (fun a : ℝ => U.obj a ⊗[ℂ] (tensorData V W).obj (φ - a)) α
      (u ⊗ₜ DirectSum.lof ℂ ℝ (fun b : ℝ => V.obj b ⊗[ℂ] W.obj (φ - α - b)) β (v ⊗ₜ w))))
  rw [gMap_apply]
  erw [tensorDiff_lof]
  erw [tensorDiff_lof]
  erw [tensorDiff_lof]
  erw [tensorDiff_lof]
  erw [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', map_add, map_smul]
  erw [map_add (castObj (tensorData V W) _), map_smul (castObj (tensorData V W) _)]
  erw [castObj_tensor V W _ β v w]
  erw [castObj_tensor V W _ (β + 1) (V.d β v) _]
  erw [castObj_tensor V W _ β v _]
  erw [TensorProduct.tmul_add u, TensorProduct.tmul_smul (fractalPhase β) u]
  erw [map_add (DirectSum.lof ℂ ℝ (fun b => U.obj b ⊗[ℂ] (tensorData V W).obj (φ + 1 - b)) α),
    map_smul (DirectSum.lof ℂ ℝ (fun b => U.obj b ⊗[ℂ] (tensorData V W).obj (φ + 1 - b)) α)]
  erw [map_add (gMap U V W (φ + 1)), map_smul (gMap U V W (φ + 1)), map_add (gMap U V W (φ + 1)),
    map_smul (gMap U V W (φ + 1))]
  erw [gMap_apply U V W (φ + 1) (α + 1) β ((U.d α) u) v _]
  erw [gMap_apply U V W (φ + 1) α (β + 1) u ((V.d β) v) _]
  erw [gMap_apply U V W (φ + 1) α β u v _]
  erw [lof_reindexP U V W (φ + 1) (show α + 1 + β = α + β + 1 by ring) (α + 1)]
  erw [lof_reindexP U V W (φ + 1) (show α + (β + 1) = α + β + 1 by ring) α]
  simp only [castObj_trans', d_castObj, castObj_rfl']
  exact (comb3 _ _ _ _ _ _ (phase_add α β).symm).symm

end X149C

namespace X149C
open OMA.S_mo_289258
open scoped TensorProduct

theorem associator (U V W : FractalData) :
    ∃ (f : FractalMap (tensorData (tensorData U V) W) (tensorData U (tensorData V W)))
      (g : FractalMap (tensorData U (tensorData V W)) (tensorData (tensorData U V) W)),
      g.comp f = FractalMap.id (tensorData (tensorData U V) W) ∧
      f.comp g = FractalMap.id (tensorData U (tensorData V W)) := by
  let f : FractalMap (tensorData (tensorData U V) W) (tensorData U (tensorData V W)) :=
    { toFun := fMap U V W
      comm := fun φ => assoc_fchain U V W φ }
  let g : FractalMap (tensorData U (tensorData V W)) (tensorData (tensorData U V) W) :=
    { toFun := gMap U V W
      comm := fun φ => assoc_gchain U V W φ }
  refine ⟨f, g, ?_, ?_⟩
  · apply fm_ext; intro φ
    exact assoc_gf U V W φ
  · apply fm_ext; intro φ
    exact assoc_fg U V W φ

end X149C

theorem OMA.solution : type_of% @OMA.S_mo_289258.main :=
  ⟨X149C.part1, X149C.associator, ⟨X149C.unit_complex, fun V => by
    obtain ⟨l, lInv, h1, h2⟩ := X149C.left_unitor V
    obtain ⟨r, rInv, h3, h4⟩ := X149C.right_unitor V
    exact ⟨l, lInv, r, rInv, h1, h2, h3, h4⟩⟩,
    X149C.part2a, X149C.part2b, X149C.part2c, X149C.part3⟩
