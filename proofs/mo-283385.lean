import OMAStatements.S_mo_283385
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

open OMA.S_mo_283385

namespace OMA.P_mo_283385

lemma firstOrderZero (c : ℂ) (f : ℝ → ℂ)
    (hf : ∀ x, HasDerivAt f (c * f x) x) (hzero : f 0 = 0) :
    ∀ x, f x = 0 := by
  let w : ℝ → ℂ := fun x => Complex.exp ((-c) * (x : ℂ))
  have hw (x : ℝ) : HasDerivAt w (w x * -c) x := by
    have hcast : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x :=
      (hasDerivAt_id' x).ofReal_comp
    simpa only [w, mul_one] using (hcast.const_mul (-c)).cexp
  have hprod (x : ℝ) : HasDerivAt (fun y => w y * f y) 0 x := by
    have h := (hw x).mul (hf x)
    have hcancel : (w x * -c) * f x + w x * (c * f x) = 0 := by ring
    rw [hcancel] at h
    exact h
  intro x
  have h := is_const_of_deriv_eq_zero
    (fun y => (hprod y).differentiableAt) (fun y => (hprod y).deriv) x 0
  exact (mul_eq_zero.mp (h.trans (by simp [hzero]))).resolve_left (Complex.exp_ne_zero _)

end OMA.P_mo_283385

open OMA.P_mo_283385

theorem OMA.solution : type_of% @OMA.S_mo_283385.main := by
  intro α lam R Φ hα hRobin hradii
  obtain ⟨r₁, r₂, hr₁, hr₂, hne, hR₁, hR₂⟩ := hradii
  have boundary (r : ℝ) (hr : 0 < r) (hR : R r ≠ 0) :
      deriv Φ 0 = (r : ℂ) * (α * Φ 0) := by
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hfactor : R r * (-((r : ℂ)⁻¹) * deriv Φ 0 + α * Φ 0) = 0 := by
      convert hRobin r hr using 1 <;> ring
    have h := (mul_eq_zero.mp hfactor).resolve_left hR
    have hm := congrArg (fun z : ℂ => (r : ℂ) * z) h
    simp only [mul_add, mul_zero, ← mul_assoc, mul_neg, mul_inv_cancel₀ hrC,
      neg_mul, one_mul] at hm
    linear_combination -hm
  have h₁ := boundary r₁ hr₁ hR₁
  have h₂ := boundary r₂ hr₂ hR₂
  have hdiff : ((r₁ : ℂ) - (r₂ : ℂ)) * (α * Φ 0) = 0 := by
    rw [sub_mul, ← h₁, ← h₂, sub_self]
  have hneC : (r₁ : ℂ) ≠ (r₂ : ℂ) := by exact_mod_cast hne
  have hΦ : Φ 0 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hneC))).resolve_left hα
  have hΦ' : deriv Φ 0 = 0 := by simpa [hΦ] using h₁
  refine ⟨hΦ, hΦ', ?_⟩
  intro hd hdd hODE
  let k : ℂ := (-lam) ^ (2⁻¹ : ℂ)
  have hk : k * k = -lam := by
    simpa only [k, pow_two, Nat.cast_ofNat] using
      Complex.cpow_nat_inv_pow (-lam) (n := 2) (by decide)
  let g : ℝ → ℂ := fun x => deriv Φ x + k * Φ x
  have hg (x : ℝ) : HasDerivAt g (k * g x) x := by
    have h := (hdd x).hasDerivAt.add ((hd x).hasDerivAt.const_mul k)
    have heq : deriv (deriv Φ) x + k * deriv Φ x = k * g x := by
      dsimp [g]
      rw [mul_add, ← mul_assoc k k, hk]
      linear_combination hODE x
    rw [heq] at h
    exact h
  have hgzero : ∀ x, g x = 0 := firstOrderZero k g hg (by simp [g, hΦ, hΦ'])
  refine firstOrderZero (-k) Φ (fun x => ?_) hΦ
  have h : deriv Φ x = -k * Φ x := by
    have hx := hgzero x
    dsimp [g] at hx
    linear_combination hx
  exact h ▸ (hd x).hasDerivAt
