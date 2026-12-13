import OMAStatements.S_mo_278622
import Mathlib

/-!
# Logarithmic-depth propagation for the logistic-binomial chain
Credit: @Oceanswave

The transition matrix is upper triangular. To find the mass at m it suffices
to retain states through m, because every increment is nonnegative.
-/

namespace LogisticProof
open OMA.S_mo_278622 Polynomial
open scoped BigOperators

private lemma success_bounds (a b : ℝ) (u : ℕ) : 0 ≤ success a b u ∧ success a b u ≤ 1 := by
  unfold success
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).2
    linarith [Real.exp_pos (-(a+b*u))]

private lemma nonnegative (M : ℕ) (a b : ℝ) (t v : ℕ) : 0 ≤ mass M a b t v := by
  induction t generalizing v with
  | zero => simp [mass]; split <;> norm_num
  | succ t ih =>
    simp only [mass]
    apply Finset.sum_nonneg
    intro u _
    apply mul_nonneg (ih u)
    unfold transition
    split
    · have h := success_bounds a b u
      have : 0 ≤ 1-success a b u := by linarith [h.2]
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h.1 _)) (pow_nonneg this _)
    · rfl

private lemma transition_row (M u : ℕ) (hu : u ≤ M) (a b : ℝ) :
    ∑ v ∈ Finset.range (M+1), transition M a b u v = 1 := by
  rw [show M+1 = u+(M-u+1) by omega,Finset.sum_range_add]
  have pre : ∑ v ∈ Finset.range u, transition M a b u v = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    simp [transition,not_le.mpr (Finset.mem_range.mp hv)]
  rw [pre,zero_add]
  calc
    _ = ∑ i ∈ Finset.range (M-u+1), (success a b u)^i*(1-success a b u)^(M-u-i)*((M-u).choose i:ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [transition,if_pos (by omega),show u+i-u=i by omega,show M-(u+i)=M-u-i by omega]
      ring
    _ = _ := by rw [← add_pow]; simp

private lemma mass_step (M m : ℕ) (a b : ℝ) (t v : ℕ) (hv : v ≤ m) :
    mass M a b (t+1) v = ∑ u ∈ Finset.range (m+1), mass M a b t u * transition M a b u v := by
  rw [mass]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro u _ hu
  have h : ¬u ≤ v := by simp only [Finset.mem_range] at hu; omega
  simp [transition,h]

private lemma normalized (M : ℕ) (a b : ℝ) (t : ℕ) :
    ∑ v ∈ Finset.range (M+1), mass M a b t v = 1 := by
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    calc
      _ = ∑ v ∈ Finset.range (M+1), ∑ u ∈ Finset.range (M+1), mass M a b t u * transition M a b u v := by
        apply Finset.sum_congr rfl
        intro v hv
        exact mass_step M M a b t v (by simpa using hv)
      _ = _ := by
        rw [Finset.sum_comm,← ih]
        apply Finset.sum_congr rfl
        intro u hu
        rw [← Finset.mul_sum,transition_row M u (by simpa using hu),mul_one]

private noncomputable def T (M m : ℕ) (a b : ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  fun u v => transition M a b u v

private lemma char_T (M m : ℕ) (hm : m ≤ M) (a b : ℝ) :
    (T M m a b).charpoly = characteristic M m a b := by
  have upper : (T M m a b).IsUpperTriangular := by
    intro i j hj
    have h : ¬ i.val ≤ j.val := not_le.mpr hj
    simp [T,transition,h]
  rw [Matrix.charpoly_of_isUpperTriangular _ upper]
  unfold characteristic
  apply Finset.prod_congr rfl
  intro i _
  have hi : i.val ≤ M := by omega
  simp [T,transition,hi]

private lemma pow_mass (M m : ℕ) (a b : ℝ) (t : ℕ) (v : Fin (m+1)) :
    ((T M m a b)^t) 0 v = mass M a b t v.val := by
  induction t generalizing v with
  | zero =>
    simp only [pow_zero,mass,Matrix.one_apply]
    by_cases hv : v=0
    · subst v; simp
    · have hn : v.val ≠ 0 := by intro e; apply hv; exact Fin.ext e
      simp [Ne.symm hv,hn]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply,mass_step M m a b t v.val (by omega)]
    simp only [ih,T]
    exact Fin.sum_univ_eq_sum_range (fun u => mass M a b t u * transition M a b u v.val) (m+1)

private lemma eval_binary {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (t : ℕ) :
    aeval A (binaryRun A.charpoly t).1 = A^t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => simp [binaryRun]
    | succ t =>
      rw [binaryRun]
      dsimp only
      rw [← A.aeval_eq_aeval_mod_charpoly,map_mul,map_pow,map_pow,aeval_X,ih _ (by omega),
        ← pow_mul,← pow_add]
      congr 1
      omega

private lemma binary_depth (P : ℝ[X]) (t : ℕ) :
    (binaryRun P t).2 = (if t=0 then 0 else t.log2+1) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => simp [binaryRun]
    | succ t =>
      rw [binaryRun]
      dsimp only
      rw [ih _ (by omega)]
      by_cases h : (t+1)/2=0
      · have : t=0 := by omega
        subst t; decide
      · rw [if_neg h,if_neg (by omega)]
        have step := Nat.log2_eq_succ_log2_shiftRight (n:=t+1) (by simpa [Nat.shiftRight_one] using h)
        simpa [Nat.shiftRight_one,Nat.succ_eq_add_one] using congrArg Nat.succ step.symm

end LogisticProof

open OMA.S_mo_278622 LogisticProof Polynomial

set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_mo_278622.main := by
  intro M m hm a b t
  refine ⟨nonnegative M a b t, normalized M a b t, ?_⟩
  dsimp only
  let A := T M m a b
  have hP : A.charpoly = characteristic M m a b := char_T M m hm a b
  rw [← hP]
  have dim : A.charpoly.natDegree = m+1 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have h1 : A.charpoly ≠ 1 := by intro h; rw [h,natDegree_one] at dim; omega
  have deg : (binaryPower A.charpoly t).natDegree ≤ m := by
    cases t with
    | zero => simp [binaryPower,binaryRun]
    | succ t =>
      unfold binaryPower
      rw [binaryRun]
      dsimp only
      apply Nat.le_of_lt_succ
      exact (natDegree_modByMonic_lt _ A.charpoly_monic h1).trans_le dim.le
  refine ⟨deg, ?_, binary_depth _ _⟩
  have eval : A^t = aeval A (binaryPower A.charpoly t) := (eval_binary A t).symm
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le deg)] at eval
  have ent := congrArg (fun N : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => N 0 (Fin.last m)) eval
  simpa only [A,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pow_mass,Fin.val_last] using ent
