import OMAReductions.R_mo_454332_R1
import Mathlib

/-
MathOverflow 454332, eventual independence of powers. Reduction by
@bigdegenenergy. Proof by Astra 6.3 Medium.

Restrict to a line whose endpoint value ratios separate all polynomials.
On this line eliminate one summand at a time by a Wronskian. The auxiliary
multipliers are polynomials in the exponent, and each elimination has a
nonzero highest term because the line restrictions have distinct ratios.
-/
noncomputable section
namespace EventualPowers
open OMA.S_mo_454332
open Polynomial Finset Filter
variable {K : Type} [Field K] [CharZero K] {n q : ℕ}

lemma wedge_ne {f g : K[X]} (hg : g ≠ 0)
    (he : f.eval 1 * g.eval 0 ≠ g.eval 1 * f.eval 0) :
    wronskian f g ≠ 0 := by
  classical
  let d := GCDMonoid.gcd f g
  let u := f / d
  let v := g / d
  have hu : d * u = f := EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right hg) (GCDMonoid.gcd_dvd_left f g)
  have hv : d * v = g := EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right hg) (GCDMonoid.gcd_dvd_right f g)
  have hd : d ≠ 0 := by intro h;rw [h,zero_mul] at hv;exact hg hv.symm
  have hc : IsCoprime u v := isCoprime_div_gcd_div_gcd hg
  intro h
  have hw : wronskian u v = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 2 hd)
    rw [← hu,← hv] at h
    rw [wronskian,derivative_mul,derivative_mul] at h
    rw [wronskian]
    linear_combination h
  obtain ⟨h1,h2⟩ := hc.wronskian_eq_zero_iff.mp hw
  apply he
  rw [← hu,← hv,eq_C_of_derivative_eq_zero h1,eq_C_of_derivative_eq_zero h2]
  simp only [eval_mul,eval_C]
  ring

lemma avoid {ι : Type} [Fintype ι] (P : ι → MvPolynomial (Fin n) K)
    (h : ∀ i, P i ≠ 0) : ∃ x, ∀ i, MvPolynomial.eval x (P i) ≠ 0 := by
  classical
  by_contra! bad
  apply (Finset.prod_ne_zero_iff.mpr (fun i _ => h i) : (∏ i, P i) ≠ 0)
  apply MvPolynomial.funext
  intro x
  obtain ⟨i,hi⟩ := bad x
  rw [map_prod,map_zero]
  exact Finset.prod_eq_zero (mem_univ i) hi

def line (x y : Fin n → K) : MvPolynomial (Fin n) K →ₐ[K] K[X] :=
  MvPolynomial.aeval (fun i => C (x i) + C (y i - x i) * X)

omit [CharZero K] in
lemma line_eval (x y : Fin n → K) (P : MvPolynomial (Fin n) K) :
    (line x y P).eval 0 = MvPolynomial.eval x P ∧
    (line x y P).eval 1 = MvPolynomial.eval y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [line]
  | add u v hu hv => simp [hu,hv]
  | mul_X u i hu =>
    simp only [map_mul,eval_mul,hu.1,hu.2]
    simp [line]

lemma separate (P : Fin q → MvPolynomial (Fin n) K) (h : PairwiseNonCollinear K P) :
    ∃ L : MvPolynomial (Fin n) K →ₐ[K] K[X], (∀ i, L (P i) ≠ 0) ∧
      ∀ i j, i ≠ j → wronskian (L (P i)) (L (P j)) ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ := avoid P h.1
  let R := { ij : Fin q × Fin q // ij.1 ≠ ij.2 }
  let A (ij : R) := MvPolynomial.C (MvPolynomial.eval x (P ij.val.2)) * P ij.val.1 -
    MvPolynomial.C (MvPolynomial.eval x (P ij.val.1)) * P ij.val.2
  have ha (ij : R) : A ij ≠ 0 := by
    rintro e
    obtain ⟨⟨i,j⟩,hij⟩ := ij
    have eq := sub_eq_zero.mp e
    apply h.2 i j hij (MvPolynomial.eval x (P i) / MvPolynomial.eval x (P j))
    rw [MvPolynomial.smul_eq_C_mul]
    apply mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (hx j))
    rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ (hx j)]
    exact eq

  obtain ⟨y,hy⟩ := avoid A ha
  have hn (i) : line x y (P i) ≠ 0 := by
    intro e
    have he := (line_eval x y (P i)).1
    rw [e,eval_zero] at he
    exact hx i he.symm
  refine ⟨line x y,hn,?_⟩
  intro i j hij
  apply wedge_ne (hn j)
  have he := hy ⟨(i,j),hij⟩
  simp only [A,map_sub,map_mul,MvPolynomial.eval_C] at he
  rw [(line_eval _ _ _).1,(line_eval _ _ _).1,(line_eval _ _ _).2,(line_eval _ _ _).2]
  exact fun eq => he (by linear_combination eq)

abbrev Aux (K : Type) [Field K] := Polynomial (Polynomial K)
def diff (A : Aux K) : Aux K :=
  ∑ i ∈ Finset.range (A.natDegree + 1), C (derivative (A.coeff i)) * X ^ i

omit [CharZero K] in
lemma diff_eval (A : Aux K) (m : ℕ) :
    eval (m : K[X]) (diff A) = derivative (eval (m : K[X]) A) := by
  conv => rhs;rw [eval_eq_sum_range]
  rw [map_sum]
  unfold diff
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X,derivative_mul,
    ← Nat.cast_pow,derivative_natCast,mul_zero,add_zero]

omit [CharZero K] in
lemma diff_le (A : Aux K) : (diff A).natDegree ≤ A.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_mul_le.trans
  rw [natDegree_C,natDegree_X_pow,zero_add]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)

def step (f g : K[X]) (A B : Aux K) : Aux K :=
  C (f * g) * (A * diff B - diff A * B) + X * (C (wronskian f g) * (A * B))

omit [CharZero K] in
lemma step_ne {f g : K[X]} {A B : Aux K} (hw : wronskian f g ≠ 0)
    (ha : A ≠ 0) (hb : B ≠ 0) : step f g A B ≠ 0 := by
  have hl : (C (f * g) * (A * diff B - diff A * B)).natDegree ≤ A.natDegree + B.natDegree := by
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (add_le_add le_rfl (diff_le B)))
      (natDegree_mul_le.trans (add_le_add (diff_le A) le_rfl))
  have hr : (X * (C (wronskian f g) * (A * B))).natDegree = 1 + (A.natDegree + B.natDegree) := by
    have h := C_ne_zero.mpr hw
    rw [natDegree_mul X_ne_zero (mul_ne_zero h (mul_ne_zero ha hb)),
      natDegree_mul h (mul_ne_zero ha hb),natDegree_mul ha hb,natDegree_X,natDegree_C,zero_add]
  intro e
  have eq := congrArg natDegree (eq_neg_of_add_eq_zero_left e)
  rw [natDegree_neg,hr] at eq
  omega

lemma scaled_deriv (g : K[X]) (B : Aux K) (m : ℕ) :
    g * derivative (B.eval (m : K[X]) * g ^ m) =
      (g * (diff B).eval (m : K[X]) + (m : K[X]) * derivative g * B.eval (m : K[X])) * g ^ m := by
  rw [diff_eval,derivative_mul,derivative_pow,map_natCast]
  cases m with
  | zero => simp
  | succ m => rw [Nat.succ_sub_one,pow_succ];ring

lemma step_eval (f g : K[X]) (A B : Aux K) (m : ℕ) :
    (step f g A B).eval (m : K[X]) * g ^ m =
    g * (f * A.eval (m : K[X]) * derivative (B.eval (m : K[X]) * g ^ m) -
      (f * (diff A).eval (m : K[X]) + (m : K[X]) * derivative f * A.eval (m : K[X])) *
      (B.eval (m : K[X]) * g ^ m)) := by
  simp only [step,eval_add,eval_sub,eval_mul,eval_C,eval_X,wronskian]
  linear_combination -(f * A.eval (m : K[X])) * scaled_deriv g B m

lemma good_eval {A : Aux K} (ha : A ≠ 0) :
    ∀ᶠ m : ℕ in atTop, A.eval (m : K[X]) ≠ 0 := by
  have hf := (finite_setOfPred_isRoot ha).preimage
    (Nat.cast_injective (R := K[X])).injOn
  obtain ⟨b,hb⟩ := hf.bddAbove
  exact (eventually_gt_atTop b).mono fun m hm he => hm.not_ge (hb he)

def op (f : K[X]) (A : Aux K) (m : ℕ) : K[X] →ₗ[K] K[X] :=
  (LinearMap.mul K K[X] (f * A.eval (m : K[X]))).comp derivative -
    LinearMap.mul K K[X] (f * (diff A).eval (m : K[X]) + (m : K[X]) * derivative f * A.eval (m : K[X]))

lemma op_pivot (f : K[X]) (A : Aux K) (m : ℕ) :
    op f A m (A.eval (m : K[X]) * f ^ m) = 0 := by
  change f * A.eval (m : K[X]) * derivative (A.eval (m : K[X]) * f ^ m) -
    (f * (diff A).eval (m : K[X]) + (m : K[X]) * derivative f * A.eval (m : K[X])) *
    (A.eval (m : K[X]) * f ^ m) = 0
  linear_combination A.eval (m : K[X]) * scaled_deriv f A m

lemma eventual (P : Fin q → K[X]) (hp : ∀ i, P i ≠ 0)
    (hw : ∀ i j, i ≠ j → wronskian (P i) (P j) ≠ 0) (s : Finset (Fin q)) :
    ∀ A : Fin q → Aux K, (∀ i ∈ s, A i ≠ 0) →
    ∀ᶠ m : ℕ in atTop, ∀ c : Fin q → K,
      (∑ i ∈ s, c i • ((A i).eval (m : K[X]) * P i ^ m)) = 0 →
      ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    intro A ha
    have haj := ha j (mem_insert_self _ _)
    let R (i : Fin q) := ∏ l ∈ univ.erase i, P l
    let B (i : Fin q) := C (R i) * step (P j) (P i) (A j) (A i)
    have hb (i) (hi : i ∈ s) : B i ≠ 0 := by
      have hne : j ≠ i := fun he => hj (he.symm ▸ hi)
      have hr : R i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hp l
      exact mul_ne_zero (C_ne_zero.mpr hr) (step_ne (hw j i hne) haj (ha i (mem_insert_of_mem hi)))
    filter_upwards [ih B hb,good_eval haj] with m hrec hm
    intro c h
    rw [sum_insert hj] at h
    have hh := congrArg (op (P j) (A j) m) h
    rw [map_add,map_smul,op_pivot,smul_zero,zero_add,map_sum,map_zero] at hh
    simp only [map_smul] at hh
    have hnew : (∑ i ∈ s, c i • ((B i).eval (m : K[X]) * P i ^ m)) = 0 := by
      calc
        _ = (∏ i, P i) * ∑ i ∈ s, c i • op (P j) (A j) m ((A i).eval (m : K[X]) * P i ^ m) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          rw [mul_smul_comm]
          congr 1
          unfold B
          rw [eval_mul,eval_C,mul_assoc,step_eval,← mul_assoc]
          have eq : R i * P i = ∏ l, P l := prod_erase_mul univ P (mem_univ i)
          rw [eq]
          rfl
        _ = 0 := by rw [hh,mul_zero]
    have hc := hrec c hnew
    rw [sum_eq_zero (fun i hi => by rw [hc i hi,zero_smul]),add_zero] at h
    have hj0 : c j = 0 := (smul_eq_zero.mp h).resolve_right (mul_ne_zero hm (pow_ne_zero _ (hp j)))
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hj0
    · exact hc _ hi

end EventualPowers
open EventualPowers
theorem OMA.solution : OMA.R_mo_454332_R1.H2 := by
  intro K _ _ n q p P _ _ h _
  obtain ⟨L,hp,hw⟩ := separate P h
  have he := eventual (fun i => L (P i)) hp hw Finset.univ (fun _ => 1) (fun _ _ => one_ne_zero)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 he
  refine ⟨M,fun m hm => ?_⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  apply hM m hm c _ i (Finset.mem_univ i)
  have h' := congrArg L hc
  simpa only [map_sum,map_smul,map_pow,map_zero,Polynomial.eval_one,one_mul] using h'
end
