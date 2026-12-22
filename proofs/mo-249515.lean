import OMAStatements.S_mo_249515
import Mathlib

namespace OMA.P249515
open OMA.S_mo_249515 Finset

lemma cs_abs {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    |∑ i, f i * g i| ≤ √(∑ i, f i ^ 2) * √(∑ i, g i ^ 2) := by
  rw [abs_le]
  constructor
  · have := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => -f i) g
    simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at this
    linarith
  · exact Real.sum_mul_le_sqrt_mul_sqrt univ f g

end OMA.P249515

open Finset OMA.S_mo_249515 OMA.P249515 in
theorem OMA.solution : type_of% @OMA.S_mo_249515.main := by
  intro V P _ _ _ r hr B hsym hnn hrow α β hα hβ hout hB f hf
  set n : ℝ := (Fintype.card P : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  let g : V × P → ℝ := cloud B f
  -- step A
  have hA : pairing f (walk r B f) = ∑ y, g y * g (r y) := by
    simp only [pairing, walk, cloud, g, Function.comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hsym x q]; ring
  -- decomposition
  let F : V → ℝ := fun v => (∑ p, f (v, p)) / n
  let fpar : V × P → ℝ := fun x => F x.1
  let fperp : V × P → ℝ := fun x => f x - F x.1
  let h : V × P → ℝ := cloud B fperp
  have hg : ∀ y, g y = fpar y + h y := by
    rintro ⟨v, q⟩
    simp only [g, h, fpar, fperp, cloud, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hrow q]
    ring
  have hFsum : ∑ v, F v = 0 := by
    simp only [F, ← Finset.sum_div]
    rw [← Fintype.sum_prod_type' (fun v p => f (v, p))]
    simp only [Prod.mk.eta]
    have : ∑ x : V × P, f x = 0 := hf
    rw [this, zero_div]
  have hperp_sum : ∀ v, ∑ p, fperp (v, p) = 0 := by
    intro v
    simp only [fperp, F, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hn]; field_simp; ring
  set Epar := ∑ x, fpar x ^ 2 with hEpar
  set Eperp := ∑ x, fperp x ^ 2 with hEperp
  set Eh := ∑ x, h x ^ 2 with hEh
  have hEpar0 : 0 ≤ Epar := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEperp0 : 0 ≤ Eperp := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEh0 : 0 ≤ Eh := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- energy split
  have hsplit : energy f = Epar + Eperp := by
    have hcross : ∑ x, fpar x * fperp x = 0 := by
      simp only [Fintype.sum_prod_type, fpar]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [← Finset.mul_sum, hperp_sum v, mul_zero]
    have : ∀ x, f x ^ 2 = fpar x ^ 2 + 2 * (fpar x * fperp x) + fperp x ^ 2 := by
      intro x; simp only [fpar, fperp]; ring
    simp only [energy, this, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]
    ring
  -- bound on h
  have hEh : Eh ≤ β ^ 2 * Eperp := by
    simp only [hEh, hEperp, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := hB (fun p => fperp (v, p)) (hperp_sum v)
    simp only [energy, Matrix.mulVec, dotProduct] at this
    simpa [h, cloud] using this
  -- term bounds
  have hT1 : |∑ y, fpar y * fpar (r y)| ≤ α * Epar := by
    have e1 : ∑ y, fpar y * fpar (r y) = n * pairing F (outer r F) := by
      simp only [pairing, outer, fpar, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, hn]
      field_simp
    have e2 : Epar = n * energy F := by
      simp only [hEpar, energy, fpar, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.mul_sum]
      rfl
    rw [e1, e2, abs_mul, abs_of_pos hnpos]
    have := hout F hFsum
    nlinarith
  have hcomp : ∀ k : V × P → ℝ, ∑ y, k (r y) ^ 2 = ∑ y, k y ^ 2 := fun k =>
    Equiv.sum_comp r (fun y => k y ^ 2)
  have hT2 : |∑ y, fpar y * h (r y)| ≤ √Epar * √Eh := by
    have := cs_abs fpar (fun y => h (r y))
    rwa [hcomp h] at this
  have hT3 : |∑ y, h y * fpar (r y)| ≤ √Epar * √Eh := by
    have := cs_abs h (fun y => fpar (r y))
    rw [hcomp fpar, mul_comm] at this
    exact this
  have hT4 : |∑ y, h y * h (r y)| ≤ Eh := by
    have := cs_abs h (fun y => h (r y))
    rw [hcomp h, Real.mul_self_sqrt hEh0] at this
    exact this
  have hsqrt : √Eh ≤ β * √Eperp := by
    calc √Eh ≤ √(β ^ 2 * Eperp) := Real.sqrt_le_sqrt hEh
      _ = β * √Eperp := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ]
  have hamgm : 2 * (√Epar * √Eperp) ≤ Epar + Eperp := by
    nlinarith [sq_nonneg (√Epar - √Eperp), Real.sq_sqrt hEpar0, Real.sq_sqrt hEperp0]
  have hexp : pairing f (walk r B f) = ∑ y, fpar y * fpar (r y) + ∑ y, fpar y * h (r y) +
      ∑ y, h y * fpar (r y) + ∑ y, h y * h (r y) := by
    rw [hA]
    simp only [hg, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  rw [hexp, hsplit]
  have hsA := Real.sqrt_nonneg Epar
  have hsP := Real.sqrt_nonneg Eperp
  have hsH := Real.sqrt_nonneg Eh
  have k1 : √Epar * √Eh ≤ β * (√Epar * √Eperp) := by
    calc √Epar * √Eh ≤ √Epar * (β * √Eperp) := mul_le_mul_of_nonneg_left hsqrt hsA
      _ = β * (√Epar * √Eperp) := by ring
  have k2 : β * (2 * (√Epar * √Eperp)) ≤ β * (Epar + Eperp) := mul_le_mul_of_nonneg_left hamgm hβ
  calc |∑ y, fpar y * fpar (r y) + ∑ y, fpar y * h (r y) + ∑ y, h y * fpar (r y) +
        ∑ y, h y * h (r y)|
      ≤ |∑ y, fpar y * fpar (r y)| + |∑ y, fpar y * h (r y)| + |∑ y, h y * fpar (r y)| +
        |∑ y, h y * h (r y)| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ α * Epar + √Epar * √Eh + √Epar * √Eh + Eh := by gcongr
    _ ≤ (α + β + β ^ 2) * (Epar + Eperp) := by nlinarith
