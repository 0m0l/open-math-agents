import OMAStatements.S_mo_237077
import Mathlib

-- Credit: @pankajarm

open scoped ContDiff

namespace OMA.S_mo_237077

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℝ

lemma r_ne (g : SL2) : (g 0 0) ^ 2 + (g 0 1) ^ 2 ≠ 0 := by
  intro h
  have h0 : g 0 0 = 0 := by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1)]
  have h1 : g 0 1 = 0 := by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1)]
  have hd := g.2
  rw [Matrix.det_fin_two] at hd
  simp [h0, h1] at hd

lemma entE (g : SL2) (t : ℝ) : (g * expE t) 0 0 = g 0 0 ∧ (g * expE t) 0 1 = g 0 0 * t + g 0 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [expE, Matrix.mul_apply, Fin.sum_univ_two]
  try ring

lemma entF (g : SL2) (t : ℝ) : (g * expF t) 0 0 = g 0 0 + g 0 1 * t ∧ (g * expF t) 0 1 = g 0 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [expF, Matrix.mul_apply, Fin.sum_univ_two]

lemma entH (g : SL2) (t : ℝ) :
    (g * expH t) 0 0 = g 0 0 * Real.exp t ∧ (g * expH t) 0 1 = g 0 1 * Real.exp (-t) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [expH, Matrix.mul_apply, Fin.sum_univ_two]

lemma lieE (φ ψ : ℝ → ℝ → ℝ)
    (h : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≠ 0 → HasDerivAt (fun t => φ a (a * t + b)) (ψ a b) 0) :
    lie expE (fun g => φ (g 0 0) (g 0 1)) = fun g => ψ (g 0 0) (g 0 1) := by
  funext g
  unfold lie
  simp only [entE]
  exact (h _ _ (r_ne g)).deriv

lemma lieF (φ ψ : ℝ → ℝ → ℝ)
    (h : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≠ 0 → HasDerivAt (fun t => φ (a + b * t) b) (ψ a b) 0) :
    lie expF (fun g => φ (g 0 0) (g 0 1)) = fun g => ψ (g 0 0) (g 0 1) := by
  funext g
  unfold lie
  simp only [entF]
  exact (h _ _ (r_ne g)).deriv

lemma lieH (φ ψ : ℝ → ℝ → ℝ)
    (h : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≠ 0 →
      HasDerivAt (fun t => φ (a * Real.exp t) (b * Real.exp (-t))) (ψ a b) 0) :
    lie expH (fun g => φ (g 0 0) (g 0 1)) = fun g => ψ (g 0 0) (g 0 1) := by
  funext g
  unfold lie
  simp only [entH]
  exact (h _ _ (r_ne g)).deriv

/-! generic derivative computations along a path `(u t, v t)` -/

lemma dR {u v : ℝ → ℝ} {u' v' : ℝ} (hu : HasDerivAt u u' 0) (hv : HasDerivAt v v' 0) :
    HasDerivAt (fun t => u t ^ 2 + v t ^ 2) (2 * u 0 * u' + 2 * v 0 * v') 0 := by
  refine ((hu.fun_pow 2).fun_add (hv.fun_pow 2)).congr_deriv ?_
  norm_num

lemma d1 {u v : ℝ → ℝ} {u' v' : ℝ} (hu : HasDerivAt u u' 0) (hv : HasDerivAt v v' 0)
    (hr : u 0 ^ 2 + v 0 ^ 2 ≠ 0) :
    HasDerivAt (fun t => 1 / (u t ^ 2 + v t ^ 2))
      (-(2 * u 0 * u' + 2 * v 0 * v') / (u 0 ^ 2 + v 0 ^ 2) ^ 2) 0 := by
  refine ((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_div (dR hu hv) hr).congr_deriv ?_
  ring

lemma d2 {u v : ℝ → ℝ} {u' v' : ℝ} (hu : HasDerivAt u u' 0) (hv : HasDerivAt v v' 0)
    (hr : u 0 ^ 2 + v 0 ^ 2 ≠ 0) :
    HasDerivAt (fun t => 2 * (v t ^ 2 - u t ^ 2) / (u t ^ 2 + v t ^ 2) ^ 2)
      ((2 * (2 * v 0 * v' - 2 * u 0 * u')) / (u 0 ^ 2 + v 0 ^ 2) ^ 2
        - 2 * (2 * (v 0 ^ 2 - u 0 ^ 2)) * (2 * u 0 * u' + 2 * v 0 * v') / (u 0 ^ 2 + v 0 ^ 2) ^ 3) 0 := by
  have hN : HasDerivAt (fun t => 2 * (v t ^ 2 - u t ^ 2)) (2 * (2 * v 0 * v' - 2 * u 0 * u')) 0 := by
    refine (((hv.fun_pow 2).fun_sub (hu.fun_pow 2)).const_mul 2).congr_deriv ?_
    norm_num
  refine (hN.fun_div ((dR hu hv).fun_pow 2) (pow_ne_zero 2 hr)).congr_deriv ?_
  field_simp
  ring

lemma d3 {u v : ℝ → ℝ} {u' v' : ℝ} (hu : HasDerivAt u u' 0) (hv : HasDerivAt v v' 0)
    (hr : u 0 ^ 2 + v 0 ^ 2 ≠ 0) :
    HasDerivAt (fun t => -2 * u t * v t / (u t ^ 2 + v t ^ 2) ^ 2)
      ((-2 * (u' * v 0 + u 0 * v')) / (u 0 ^ 2 + v 0 ^ 2) ^ 2
        - 2 * (-2 * u 0 * v 0) * (2 * u 0 * u' + 2 * v 0 * v') / (u 0 ^ 2 + v 0 ^ 2) ^ 3) 0 := by
  have hN : HasDerivAt (fun t => -2 * u t * v t) (-2 * (u' * v 0 + u 0 * v')) 0 := by
    refine ((hu.const_mul (-2)).fun_mul hv).congr_deriv ?_
    ring
  refine (hN.fun_div ((dR hu hv).fun_pow 2) (pow_ne_zero 2 hr)).congr_deriv ?_
  field_simp
  ring

lemma pE (a b : ℝ) : HasDerivAt (fun t : ℝ => a * t + b) a 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).const_mul a).add_const b
lemma pF (a b : ℝ) : HasDerivAt (fun t : ℝ => a + b * t) b 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).const_mul b).const_add a
lemma pH1 (a : ℝ) : HasDerivAt (fun t : ℝ => a * Real.exp t) a 0 := by
  simpa using (Real.hasDerivAt_exp 0).const_mul a
lemma pH2 (b : ℝ) : HasDerivAt (fun t : ℝ => b * Real.exp (-t)) (-b) 0 := by
  have := ((hasDerivAt_neg (0:ℝ)).exp).const_mul b
  simpa using this
lemma pC (a : ℝ) : HasDerivAt (fun _ : ℝ => a) 0 0 := hasDerivAt_const _ _

/-! the functions -/
noncomputable def f0 (a b : ℝ) : ℝ := 1 / (a ^ 2 + b ^ 2)
noncomputable def fh (a b : ℝ) : ℝ := 2 * (b ^ 2 - a ^ 2) / (a ^ 2 + b ^ 2) ^ 2
noncomputable def fe (a b : ℝ) : ℝ := -2 * a * b / (a ^ 2 + b ^ 2) ^ 2
noncomputable def fhh (a b : ℝ) : ℝ := -4 / (a ^ 2 + b ^ 2) + 8 * (a ^ 2 - b ^ 2) ^ 2 / (a ^ 2 + b ^ 2) ^ 3
noncomputable def fee (a b : ℝ) : ℝ := -2 * a ^ 2 / (a ^ 2 + b ^ 2) ^ 2 + 8 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2) ^ 3
noncomputable def fff (a b : ℝ) : ℝ := -2 * b ^ 2 / (a ^ 2 + b ^ 2) ^ 2 + 8 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2) ^ 3

lemma L_H0 : lie expH (fun g : SL2 => f0 (g 0 0) (g 0 1)) = fun g => fh (g 0 0) (g 0 1) := by
  apply lieH; intro a b hr
  have := d1 (pH1 a) (pH2 b) (by simpa using hr)
  convert this using 1
  · funext t; simp [f0]
  · simp [fh]
    all_goals (try field_simp)
    all_goals (try ring)

lemma L_E0 : lie expE (fun g : SL2 => f0 (g 0 0) (g 0 1)) = fun g => fe (g 0 0) (g 0 1) := by
  apply lieE; intro a b hr
  have := d1 (pC a) (pE a b) (by simpa using hr)
  convert this using 1
  · funext t; simp [f0]
  · simp [fe]
    all_goals (try field_simp)
    all_goals (try ring)

lemma L_F0 : lie expF (fun g : SL2 => f0 (g 0 0) (g 0 1)) = fun g => fe (g 0 0) (g 0 1) := by
  apply lieF; intro a b hr
  have := d1 (pF a b) (pC b) (by simpa using hr)
  convert this using 1
  · funext t; simp [f0]
  · simp [fe]
    all_goals (try field_simp)
    all_goals (try ring)

lemma L_HH : lie expH (fun g : SL2 => fh (g 0 0) (g 0 1)) = fun g => fhh (g 0 0) (g 0 1) := by
  apply lieH; intro a b hr
  have := d2 (pH1 a) (pH2 b) (by simpa using hr)
  convert this using 1
  · funext t; simp [fh]
  · simp [fhh]
    all_goals (try field_simp)
    all_goals (try ring)

lemma L_EE : lie expE (fun g : SL2 => fe (g 0 0) (g 0 1)) = fun g => fee (g 0 0) (g 0 1) := by
  apply lieE; intro a b hr
  have := d3 (pC a) (pE a b) (by simpa using hr)
  convert this using 1
  · funext t; simp [fe]
  · simp [fee]
    all_goals (try field_simp)
    all_goals (try ring)

lemma L_FE : lie expF (fun g : SL2 => fe (g 0 0) (g 0 1)) = fun g => fff (g 0 0) (g 0 1) := by
  apply lieF; intro a b hr
  have := d3 (pF a b) (pC b) (by simpa using hr)
  convert this using 1
  · funext t; simp [fe]
  · simp [fff]
    all_goals (try field_simp)
    all_goals (try ring)

lemma qE (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (h : ∀ a b : ℝ, HasDerivAt (fun t => φ a (a * t + b)) (ψ a b) 0) :
    lie expE (fun g : SL2 => φ (g 0 0) (g 0 1)) = fun g => ψ (g 0 0) (g 0 1) :=
  lieE φ ψ (fun a b _ => h a b)

lemma qF (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (h : ∀ a b : ℝ, HasDerivAt (fun t => φ (a + b * t) b) (ψ a b) 0) :
    lie expF (fun g : SL2 => φ (g 0 0) (g 0 1)) = fun g => ψ (g 0 0) (g 0 1) :=
  lieF φ ψ (fun a b _ => h a b)

lemma qH (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ)
    (h : ∀ a b : ℝ, HasDerivAt (fun t => φ (a * Real.exp t) (b * Real.exp (-t))) (ψ a b) 0) :
    lie expH (fun g : SL2 => φ (g 0 0) (g 0 1)) = fun g => ψ (g 0 0) (g 0 1) :=
  lieH φ ψ (fun a b _ => h a b)

def m0 (a b : ℝ) : ℝ := a * b
def z0 (_ _ : ℝ) : ℝ := 0
def sa (a _ : ℝ) : ℝ := a ^ 2
def sb (_ b : ℝ) : ℝ := b ^ 2
def tab (a b : ℝ) : ℝ := 2 * a * b

lemma M_H : lie expH (fun g : SL2 => m0 (g 0 0) (g 0 1)) = fun g => z0 (g 0 0) (g 0 1) :=
  qH m0 z0 (fun a b => ((pH1 a).fun_mul (pH2 b)).congr_deriv (by simp [z0]))

lemma M_H0 : lie expH (fun g : SL2 => z0 (g 0 0) (g 0 1)) = fun g => z0 (g 0 0) (g 0 1) :=
  qH z0 z0 (fun a b => by simp only [z0]; exact hasDerivAt_const _ _)

lemma M_E : lie expE (fun g : SL2 => m0 (g 0 0) (g 0 1)) = fun g => sa (g 0 0) (g 0 1) :=
  qE m0 sa (fun a b => ((pC a).fun_mul (pE a b)).congr_deriv (by simp [sa]; ring))

lemma M_F : lie expF (fun g : SL2 => m0 (g 0 0) (g 0 1)) = fun g => sb (g 0 0) (g 0 1) :=
  qF m0 sb (fun a b => ((pF a b).fun_mul (pC b)).congr_deriv (by simp [sb]; ring))

lemma M_EE : lie expE (fun g : SL2 => sa (g 0 0) (g 0 1)) = fun g => z0 (g 0 0) (g 0 1) :=
  qE sa z0 (fun a b => by simp only [sa, z0]; exact hasDerivAt_const _ _)

lemma M_FF : lie expF (fun g : SL2 => sb (g 0 0) (g 0 1)) = fun g => z0 (g 0 0) (g 0 1) :=
  qF sb z0 (fun a b => by simp only [sb, z0]; exact hasDerivAt_const _ _)

lemma M_EF : lie expE (fun g : SL2 => sb (g 0 0) (g 0 1)) = fun g => tab (g 0 0) (g 0 1) :=
  qE sb tab (fun a b => ((pE a b).fun_pow 2).congr_deriv (by simp [tab]; ring))

lemma M_FE : lie expF (fun g : SL2 => sa (g 0 0) (g 0 1)) = fun g => tab (g 0 0) (g 0 1) :=
  qF sa tab (fun a b => ((pF a b).fun_pow 2).congr_deriv (by simp [tab]))

end OMA.S_mo_237077

open OMA.S_mo_237077 in
theorem OMA.solution : type_of% @OMA.S_mo_237077.main := by
  refine ⟨⟨fun m => f0 (m 0 0) (m 0 1), ?_, ?_, ?_⟩, ⟨fun m => m0 (m 0 0) (m 0 1), ?_, ?_, ?_⟩⟩
  · unfold f0
    refine ContDiffOn.div contDiffOn_const (by fun_prop) (fun m hm => hm)
  · intro g
    show casimir (fun h : SL2 => f0 (h 0 0) (h 0 1)) g = 0
    unfold casimir
    rw [L_H0, L_HH, L_F0, L_EE, L_E0, L_FE]
    have hr := r_ne g
    simp only [fhh, fee, fff]
    field_simp
    ring
  · refine ⟨1, ?_⟩
    show laplacian (fun h : SL2 => f0 (h 0 0) (h 0 1)) 1 ≠ 0
    unfold laplacian
    rw [L_H0, L_HH, L_E0, L_EE, L_F0, L_FE]
    norm_num [fhh, fee, fff]
  · unfold m0; fun_prop
  · intro g
    show laplacian (fun h : SL2 => m0 (h 0 0) (h 0 1)) g = 0
    unfold laplacian
    rw [M_H, M_H0, M_E, M_EE, M_F, M_FF]
    simp [z0]
  · refine ⟨expE 1, ?_⟩
    show casimir (fun h : SL2 => m0 (h 0 0) (h 0 1)) (expE 1) ≠ 0
    unfold casimir
    rw [M_H, M_H0, M_F, M_EF, M_E, M_FE]
    norm_num [expE, z0, tab]
