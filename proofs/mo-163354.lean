-- Credit: @zhibuzhibu
import OMAStatements.S_mo_163354

namespace OMA.Work

open Polynomial OMA.S_mo_163354

theorem displayed_impossible {n : ℕ} (i : Fin (n - 1)) :
    ¬ (∃! f : B n → ℝ[X], f 1 = 1 ∧
      ∀ (u v : B n) (j : Fin (n - 1)),
        f (u * v) =
          X * (f (u * σ j * v) - f (u * (σ j)⁻¹ * v))) := by
  rintro ⟨f, hf, _⟩
  have hs : (1 : ℝ[X]) =
      X * (f (σ i) - f ((σ i)⁻¹)) := by
    simpa only [one_mul, mul_one, hf.1] using hf.2 1 1 i
  have hzero := congrArg (Polynomial.eval (0 : ℝ)) hs
  norm_num at hzero

theorem standard_not_unique {n : ℕ} (i : Fin (n - 1)) :
    ¬ (∃! f : B n → ℝ[X], f 1 = 1 ∧
      ∀ (u v : B n) (j : Fin (n - 1)),
        f (u * σ j * v) - f (u * (σ j)⁻¹ * v) =
          X * f (u * v)) := by
  rintro ⟨f, hf, huniq⟩
  let g : B n → ℝ[X] := fun b =>
    f (σ i * b) + (1 - f (σ i)) * f b
  have hg : g 1 = 1 ∧
      ∀ (u v : B n) (j : Fin (n - 1)),
        g (u * σ j * v) - g (u * (σ j)⁻¹ * v) =
          X * g (u * v) := by
    constructor
    · dsimp only [g]
      rw [mul_one, hf.1]
      ring
    · intro u v j
      dsimp only [g]
      have h₁ := hf.2 (σ i * u) v j
      have h₂ := hf.2 u v j
      simp only [mul_assoc] at h₁ h₂ ⊢
      linear_combination h₁ + (1 - f (σ i)) * h₂
  have heq := congrFun (huniq g hg) ((σ i)⁻¹)
  dsimp only [g] at heq
  rw [mul_inv_cancel, hf.1] at heq
  have hpq : f (σ i) * f ((σ i)⁻¹) = 1 := by
    linear_combination -heq
  have hqp : f ((σ i)⁻¹) * f (σ i) = 1 := by
    simpa only [mul_comm] using hpq
  have hp : IsUnit (f (σ i)) :=
    ⟨⟨f (σ i), f ((σ i)⁻¹), hpq, hqp⟩, rfl⟩
  have hq : IsUnit (f ((σ i)⁻¹)) :=
    ⟨⟨f ((σ i)⁻¹), f (σ i), hqp, hpq⟩, rfl⟩
  obtain ⟨a, _, ha⟩ := Polynomial.isUnit_iff.mp hp
  obtain ⟨b, _, hb⟩ := Polynomial.isUnit_iff.mp hq
  have hs : f (σ i) - f ((σ i)⁻¹) = (X : ℝ[X]) := by
    simpa only [one_mul, mul_one, hf.1] using hf.2 1 1 i
  rw [← ha, ← hb] at hs
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 1) hs
  norm_num at hcoeff

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163354.main) := by
  rintro ⟨n, hn, h⟩
  let i : Fin (n - 1) := ⟨0, by omega⟩
  rcases h with h | h
  · exact OMA.Work.displayed_impossible i h
  · exact OMA.Work.standard_not_unique i h
