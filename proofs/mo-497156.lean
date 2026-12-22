import OMAStatements.S_mo_497156
import Mathlib
open OMA.S_mo_497156 Matrix PowerSeries
noncomputable section
namespace OrbitProof
abbrev C := PowerSeries.C (R := ℂ)
def g (c : ℂ) : M := !![1,0,0; t^2,1,0; C c*t^3,t^2,1]
private lemma u (c : ℂ) : IsUnit (g c) := by
  rw [isUnit_iff_isUnit_det, det_fin_three]
  simp [g]
private lemma s {c d : ℂ} (B H : Mˣ) (u : ∀ i j : Fin 3, j < i → (B : M) i j = 0)
    (eqn : (B : M) * (g d * D) = (g c * D) * (H : M)) : c = d := by
  let b : M := B
  let h : M := H
  have x : b 1 0 = 0 := u 1 0 (by decide)
  have y : b 2 0 = 0 := u 2 0 (by decide)
  have w : b 2 1 = 0 := u 2 1 (by decide)
  have e (i j : Fin 3) := congrArg (fun A : M => A i j) eqn
  change ∀ i j, (b * (g d * D)) i j = ((g c * D) * h) i j at e
  have r := e 1 0
  have m := e 2 0
  have n := e 0 1
  have l := e 1 1
  have i := e 2 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, g, D, x,y,w] at r m n l i
  have a : b 1 1*t^2 + (b 1 2*C d)*t^3 = h 0 0*t^2 + h 1 0*t^4 := by linear_combination r
  have z : (b 2 2*C d)*t^3 = (h 0 0*C c)*t^3 + h 1 0*t^6 + h 2 0*t^8 := by linear_combination m
  have f : h 0 1 = b 0 1*t^4 + b 0 2*t^6 := by linear_combination -n
  rw [f] at l i
  have p : b 1 1*t^4 + b 1 2*t^6 = b 0 1*t^6 + b 0 2*t^8 + h 1 1*t^4 := by linear_combination l
  have q : b 2 2*t^6 = (C c*b 0 1)*t^7 + (C c*b 0 2)*t^9 + h 1 1*t^6 + h 2 1*t^8 := by linear_combination i
  have r := congrArg (coeff 2) a
  have j := congrArg (coeff 3) z
  have o := congrArg (coeff 4) p
  have m := congrArg (coeff 6) q
  norm_num [t, coeff_mul_X_pow', C, coeff_mul_C] at r j o m
  have s := (isUnit_iff_isUnit_det b).mp B.isUnit
  rw [det_fin_three,x,y,w] at s
  simp only [mul_zero,zero_mul,sub_zero,add_zero] at s
  have i := (isUnit_iff_constantCoeff.mp s).ne_zero
  simp only [map_mul] at i
  let k := constantCoeff (R := ℂ)
  have v : k (h 0 0) = k (b 2 2) := r.symm.trans (o.trans m.symm)
  have l : k (b 2 2) ≠ 0 := right_ne_zero_of_mul i
  apply mul_left_cancel₀ l
  exact (congrArg (fun v : ℂ => v * c) v.symm).trans j.symm
end OrbitProof

open OrbitProof in
theorem OMA.solution : type_of% @OMA.S_mo_497156.main := by
  classical
  let F := fun c : ℂ => orbit (g c * D)
  apply Set.Infinite.mono (s := Set.range F) _ (Set.infinite_range_of_injective ?_)
  · rintro _ ⟨c,rfl⟩
    exact ⟨(u c).unit, by simp [F]⟩
  · intro c d h
    have m : g c * D ∈ F c := ⟨1,1,by intro i j hij; simp [ne_of_gt hij], by simp⟩
    rw [h] at m
    obtain ⟨B,V,t,u⟩ := m
    apply s B V⁻¹ t
    rw [u, mul_assoc, Units.mul_inv, mul_one]
