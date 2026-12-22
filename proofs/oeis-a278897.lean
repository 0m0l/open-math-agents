import OMAStatements.S_oeis_a278897
import Mathlib

/-!
# Positive Hankel determinants of Bell numbers at squares

Source: Karol A. Penson, OEIS A278897. Credit: @connoranderson.
P. Błasiak, K. A. Penson, and A. I. Solomon constructed the underlying
positive moment measure using log-normal distributions in “Dobiński-type
relations and the log-normal distribution”, J. Phys. A 36 (2003), L273,
arXiv:quant-ph/0303030.

This proof uses a quadratic form directly. Dobiński's series follows
by induction from the Bell recurrence. The exponential kernel in its
quadratic form is a sum of squares of power moments. For nonzero weights,
one of those moments is nonzero by the Vandermonde determinant. The
summand at r=2 therefore gives strict positivity for every offset.
-/

namespace OMA.S_oeis_a278897
noncomputable section
open Finset
open scoped BigOperators

theorem exp_hasSum (t : ℝ) :
    HasSum (fun k : ℕ => t^k / k.factorial) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp t

/-- Dobiński's identity, proved directly from the defining binomial recurrence. -/
theorem bell_hasSum (m : ℕ) :
    HasSum (fun r : ℕ => (r:ℝ)^m / r.factorial) (Real.exp 1 * m.bell) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa using exp_hasSum 1
    | succ m =>
      have hs := hasSum_sum (s:=range (m+1))
        (f:=fun i r : ℕ => (m.choose i:ℝ) * ((r:ℝ)^(m-i) / r.factorial))
        (a:=fun i : ℕ => (m.choose i:ℝ) * (Real.exp 1 * (m-i).bell))
        (fun i _ => (ih (m-i) (by omega)).mul_left _)
      have hR : (∑ i ∈ range (m+1), (m.choose i:ℝ) * (Real.exp 1 * (m-i).bell)) =
          Real.exp 1 * (m+1).bell := by
        rw [Nat.bell_succ,←Nat.range_succ_eq_Iic, Nat.cast_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        push_cast
        ring
      rw [hR] at hs
      apply (hasSum_nat_add_iff' 1).mp
      simp only [Finset.sum_range_one,Nat.cast_zero,zero_pow (Nat.succ_ne_zero _),
        zero_div,sub_zero]
      apply hs.congr_fun
      intro r
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      have hr : (r:ℝ)+1 ≠ 0 := by positivity
      have hf : (r.factorial:ℝ) ≠ 0 := by positivity
      rw [show ((r:ℝ)+1)^m * ((r:ℝ)+1) / (((r:ℝ)+1) * r.factorial) =
        ((1:ℝ)+(r:ℝ))^m / r.factorial by field_simp;ring]
      rw [add_pow, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      simp only [one_pow,one_mul]
      ring
end
end OMA.S_oeis_a278897

namespace OMA.S_oeis_a278897
open Matrix Finset
noncomputable section

/-- The exponential dot-product kernel expands as a sum of squares of moments. -/
theorem exponential_form {n : ℕ} (f y : Fin n → ℝ) (t : ℝ) :
    HasSum (fun k : ℕ => (t^k / k.factorial) * (∑ i, y i * f i ^ k)^2)
      (∑ i, ∑ j, y i * Real.exp (t*f i*f j) * y j) := by
  have h (i j : Fin n) :
      HasSum (fun k : ℕ => y i * ((t*f i*f j)^k / k.factorial) * y j)
        (y i * Real.exp (t*f i*f j) * y j) := by
    rw [Real.exp_eq_exp_ℝ]
    exact ((NormedSpace.expSeries_div_hasSum_exp (t*f i*f j)).mul_left (y i)).mul_right (y j)
  have hsum := hasSum_sum (s:=Finset.univ) (fun i _ =>
    hasSum_sum (s:=Finset.univ) (fun j _ => h i j))
  apply hsum.congr_fun
  intro k
  rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow,mul_pow]
  ring

theorem exponential_form_nonneg {n : ℕ} (f y : Fin n → ℝ) (t : ℝ) (ht : 0≤t) :
    0 ≤ ∑ i, ∑ j, y i * Real.exp (t*f i*f j) * y j :=
  (exponential_form f y t).nonneg (fun _ => by positivity)

theorem exponential_form_pos {n : ℕ} (f y : Fin n → ℝ) (hf : Function.Injective f)
    (hy : y≠0) (t : ℝ) (ht : 0<t) :
    0 < ∑ i, ∑ j, y i * Real.exp (t*f i*f j) * y j := by
  have h := exponential_form f y t
  obtain ⟨k, hk⟩ : ∃ k : Fin n, ∑ i, y i * f i ^ k.val ≠ 0 := by
    by_contra! hh
    exact hy (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf hh)
  rw [←h.tsum_eq]
  exact h.summable.tsum_pos (fun _ => by positivity) k.val
    (mul_pos (div_pos (pow_pos ht _) (by positivity)) (sq_pos_of_ne_zero hk))
end
end OMA.S_oeis_a278897

namespace OMA.S_oeis_a278897
open Finset
noncomputable section

def squareForm {n : ℕ} (r h : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * (r:ℝ)^((i.val+j.val+h)^2) * x j

private theorem squareForm_eq {n : ℕ} (r h : ℕ) (hr : 0<r) (x : Fin n → ℝ) :
    squareForm r h x = (r:ℝ)^(h^2) * (∑ i, ∑ j,
      (x i * (r:ℝ)^(i.val^2+2*h*i.val)) *
      Real.exp ((2*Real.log r)*(i.val:ℝ)*(j.val:ℝ)) *
      (x j * (r:ℝ)^(j.val^2+2*h*j.val))) := by
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  unfold squareForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hexp : Real.exp ((2*Real.log r)*(i.val:ℝ)*(j.val:ℝ)) =
      (r:ℝ)^(2*i.val*j.val) := by
    rw [show (2*Real.log r)*(i.val:ℝ)*(j.val:ℝ) =
      ((2*i.val*j.val:ℕ):ℝ)*Real.log r by push_cast;ring,
      Real.exp_nat_mul,Real.exp_log hr']
  rw [hexp,show (i.val+j.val+h)^2 =
    h^2+(i.val^2+2*h*i.val)+(2*i.val*j.val)+(j.val^2+2*h*j.val) by ring]
  simp only [pow_add]
  ring

private theorem squareForm_zero {n : ℕ} (h : ℕ) (x : Fin n → ℝ) :
    squareForm 0 h x = (0:ℝ)^h * (∑ i, x i * (0:ℝ)^i.val)^2 := by
  unfold squareForm
  rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i.val=0 <;> by_cases hj : j.val=0 <;> by_cases hh : h=0 <;>
    simp [hi,hj,hh,Nat.add_eq_zero_iff]

theorem squareForm_nonneg {n : ℕ} (r h : ℕ) (x : Fin n → ℝ) : 0 ≤ squareForm r h x := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [squareForm_zero];positivity
  rw [squareForm_eq r h hr]
  exact mul_nonneg (by positivity) (exponential_form_nonneg _ _ _ (mul_nonneg (by norm_num)
    (Real.log_nonneg (by exact_mod_cast hr))))

theorem squareForm_pos {n : ℕ} (r h : ℕ) (hr : 1<r) (x : Fin n → ℝ) (hx : x≠0) :
    0 < squareForm r h x := by
  have hr' : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  rw [squareForm_eq r h (by omega)]
  apply mul_pos (pow_pos hr' _)
  apply exponential_form_pos (f:=fun i : Fin n => (i.val:ℝ))
  · intro i j hij
    change (i.val:ℝ)=(j.val:ℝ) at hij
    exact Fin.ext (by exact_mod_cast hij)
  · intro H
    apply hx
    funext i
    have H' := congrFun H i
    exact (mul_eq_zero.mp H').resolve_right (pow_ne_zero _ hr'.ne')
  · exact mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hr))
end
end OMA.S_oeis_a278897

namespace OMA.S_oeis_a278897
open Matrix Finset
noncomputable section

def realHankel (n h : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (Nat.bell ((i.val+j.val+h)^2) : ℝ)

theorem bellSquare_posDef (n h : ℕ) : (realHankel n h).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp [realHankel,add_comm j.val i.val]
  intro x hx
  have hsum := hasSum_sum (s:=Finset.univ) (fun i _ =>
    hasSum_sum (s:=Finset.univ) (fun j _ =>
      ((bell_hasSum ((i.val+j.val+h)^2)).mul_left (x i)).mul_right (x j)))
  have hs : HasSum (fun r : ℕ => squareForm r h x / r.factorial)
      (Real.exp 1 * (star x ⬝ᵥ (realHankel n h).mulVec x)) := by
    have hvalue : (∑ i, ∑ j, x i * (Real.exp 1 * ↑((i.val+j.val+h)^2).bell) * x j) =
        Real.exp 1 * (star x ⬝ᵥ (realHankel n h).mulVec x) := by
      simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,realHankel,Matrix.of_apply]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hvalue] at hsum
    apply hsum.congr_fun
    intro r
    unfold squareForm
    simp_rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hp := hs.summable.tsum_pos
    (fun r => div_nonneg (squareForm_nonneg r h x) (by positivity)) 2
    (div_pos (squareForm_pos 2 h (by decide) x hx) (by positivity))
  rw [hs.tsum_eq] at hp
  exact pos_of_mul_pos_right hp (Real.exp_pos _).le

theorem first_det_pos (n : ℕ) : 0<(hankel n).det := by
  have H := (bellSquare_posDef n 0).det_pos
  have hmap : realHankel n 0 = (hankel n).map (Int.castRingHom ℝ) := by
    ext i j
    simp [realHankel,hankel]
  have he : ((hankel n).map (Int.castRingHom ℝ)).det = ((hankel n).det : ℝ) :=
    ((Int.castRingHom ℝ).map_det (hankel n)).symm
  rw [hmap,he] at H
  exact_mod_cast H
end
end OMA.S_oeis_a278897

theorem OMA.solution : type_of% @OMA.S_oeis_a278897.main :=
  OMA.S_oeis_a278897.first_det_pos
