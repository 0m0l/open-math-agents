import OMAStatements.S_oeis_a111090
import Mathlib

-- Credit: @Zihanbubu
-- A111090. Compare the normalized error tail to a deterministic
-- lower bound from alternating runs, without requiring a product formula.
namespace OMA.R_oeis_a111090_R1
open Filter hiding seq
open OMA.S_oeis_a111090 Asymptotics
open scoped Topology Classical
noncomputable section

/-- Cancellation between the even and odd positions of the input word. -/
def H1 : Prop :=
  ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 4/3 ∧ ∀ n : ℕ,
    |(seq n).foldr (fun (x : ℕ) (z : ℝ) => (x:ℝ) - z) 0| ≤ C * q^n

/-- Two deterministic estimates for this orbit. Proved below. -/
def H2 : Prop :=
  let L (n : ℕ) := ((seq n).length : ℝ)
  ∀ n : ℕ, (4/3:ℝ)^n/2 + 1 ≤ L (n+2) ∧
    |2*L (n+2) - 3*L (n+1)| = |(seq n).foldr (fun (x : ℕ) (z : ℝ) => (x:ℝ) - z) 0|

lemma valid (d : ℕ) (w : List ℕ) (hd : d = 1 ∨ d = 2) :
    ∀ x ∈ runs d w, x = 1 ∨ x = 2 := by
  induction w generalizing d with
  | nil => simp [runs]
  | cons y w ih =>
    intro x hx
    rw [runs,List.mem_append] at hx
    rcases hx with h|h
    · have := (List.mem_replicate.mp h).2
      omega
    · exact ih (3-d) (by omega) _ h

lemma digits (n : ℕ) : ∀ x ∈ seq n, x = 1 ∨ x = 2 := by
  cases n with
  | zero => simp [seq]
  | succ n =>
    rw [seq,next]
    apply valid
    split <;> simp

lemma lenRuns (d : ℕ) (w : List ℕ) : (runs d w).length = w.sum := by
  induction w generalizing d with
  | nil => simp [runs]
  | cons x w ih => simp [runs,ih]

lemma lenNext (n : ℕ) : (seq (n+1)).length = (seq n).sum := by
  rw [seq,next,lenRuns]

lemma surplus (d : ℕ) (w : List ℕ) (hd : d = 1 ∨ d = 2)
    (hw : ∀ x ∈ w, x = 1 ∨ x = 2) :
    2*(runs d w).length + w.length ≤
      2*(runs d w).sum + (if d = 1 then 1 else 0) := by
  induction w generalizing d with
  | nil => simp [runs]
  | cons x w ih =>
    have hx := hw x (by simp)
    have t := ih (3-d) (by omega) (fun i h => hw i (by simp [h]))
    rcases hd with rfl|rfl <;> rcases hx with rfl|rfl <;>
      norm_num [runs,List.replicate_succ] at t ⊢ <;> omega

lemma lower (n : ℕ) : 2*(seq (n+1)).length + (seq n).length ≤
    2*(seq (n+2)).length + 1 := by
  rw [lenNext (n+1)]
  let d := if (seq n).head? = some 2 then 1 else 2
  have h : d = 1 ∨ d = 2 := by unfold d; split <;> simp
  have e : seq (n+1) = runs d (seq n) := by rw [seq,next]
  rw [e]
  have t := surplus d (seq n) h (digits n)
  split_ifs at t <;> omega

lemma alternating (d : ℕ) (w : List ℕ) (hd : d = 1 ∨ d = 2) :
    2*((runs d w).sum:ℝ) - 3*((runs d w).length:ℝ) =
    (if d = 1 then (-1:ℝ) else 1) * w.foldr (fun (x : ℕ) (z : ℝ) => (x:ℝ) - z) 0 := by
  induction w generalizing d with
  | nil => simp [runs]
  | cons x w ih =>
    have t := ih (3-d) (by omega)
    rw [runs,List.sum_append,List.length_append,List.sum_replicate,
      List.length_replicate,List.foldr_cons,smul_eq_mul]
    rcases hd with rfl | rfl <;> norm_num at t ⊢ <;> linarith

theorem H2_holds : H2 := by
  let L (n : ℕ) := ((seq n).length : ℝ)
  intro n
  constructor
  · change (4/3:ℝ)^n/2 + 1 ≤ L (n+2)
    induction n using Nat.twoStepInduction with
    | zero =>
      rw [show L (0+2) = 2 by unfold L; norm_num [seq,next,runs,List.replicate_succ]]
      norm_num
    | one =>
      rw [show L (1+2) = 2 by unfold L; norm_num [seq,next,runs,List.replicate_succ]]
      norm_num
    | more n a b =>
      have h : 2*L (n+2+1) + L (n+2) ≤ 2*L (n+2+2) + 1 := by
        unfold L
        exact_mod_cast lower (n+2)
      rw [pow_succ] at b
      rw [pow_succ,pow_succ]
      change (4/3:ℝ)^n*(4/3)/2 + 1 ≤ L (n+2+1) at b
      linarith [show 0 ≤ (4/3:ℝ)^n by positivity]
  · let d := if (seq n).head? = some 2 then 1 else 2
    have h : d = 1 ∨ d = 2 := by unfold d; split <;> simp
    have e : seq (n+1) = runs d (seq n) := by rw [seq,next]
    change |2*((seq (n+2)).length:ℝ) - 3*((seq (n+1)).length:ℝ)| = _
    rw [lenNext (n+1),e,alternating d _ h,abs_mul]
    split <;> simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111090.main := by
  rintro ⟨C,q,hC,hq,hu,alt⟩ acc
  let L (n : ℕ) := ((seq n).length : ℝ)
  let B := (3/2:ℝ)
  let r := q/B
  let f (n : ℕ) := L (n+2)/B^n
  have bp : 0 < B := by unfold B; norm_num
  have rp : 0 < r := by unfold r; positivity
  have ru : r < 1 := (div_lt_one bp).mpr (by unfold B; linarith)
  have diff (n : ℕ) : dist (f n) (f (n+1)) ≤ C * r^n := by
    have t : |2*L (n+1+2) - 3*L (n+2)| ≤ C*q^(n+1) :=
      (acc (n+1)).2.trans_le (alt (n+1))
    rw [Real.dist_eq,abs_sub_comm]
    have ident : f (n+1)-f n = (2*L (n+1+2)-3*L (n+2))/(3*B^n) := by
      unfold f
      rw [pow_succ]
      unfold B
      field_simp
    rw [ident,abs_div,abs_of_pos (by positivity : 0 < 3*B^n)]
    unfold r
    rw [div_pow q B n,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [pow_succ] at t
    have w : |2*L (n+1+2) - 3*L (n+2)| ≤ C*q^n*3 :=
      t.trans (by nlinarith [mul_le_mul_of_nonneg_left (show q ≤ 3 by linarith) (show 0 ≤ C*q^n by positivity)])
    nlinarith only [mul_le_mul_of_nonneg_right w (show 0 ≤ B^n by positivity)]
  obtain ⟨c,t⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric r C ru diff)
  have cp : 0 < c := by
    by_contra! hc
    let s := (4/3:ℝ)
    have sp : 0 < s := by unfold s; norm_num
    have tend := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hq.le sp.le) ((div_lt_one sp).mpr hu)
    obtain ⟨n,hn⟩ := (tend.eventually (gt_mem_nhds
      (show (0:ℝ) < (1-r)/(2*C) by have := sub_pos.mpr ru; positivity))).exists
    change (q/s)^n < (1-r)/(2*C) at hn
    rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity)] at hn
    have small := dist_le_of_le_geometric_of_tendsto r C ru diff t n
    rw [Real.dist_eq] at small
    have z : f n ≤ C * r^n/(1-r) :=
      (show f n ≤ f n-c by linarith).trans ((le_abs_self _).trans small)
    unfold f at z
    rw [le_div_iff₀ (sub_pos.mpr ru),div_mul_eq_mul_div,show r^n=q^n/B^n by unfold r;rw [div_pow],← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity : 0 < B^n)] at z
    have l : s^n/2 + 1 ≤ L (n+2) := (acc n).1
    have v : 0 < 1-r := sub_pos.mpr ru
    nlinarith [mul_le_mul_of_nonneg_right l v.le]
  refine ⟨c/B^3,by positivity,?_⟩
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards with n
    change c/B^3*B^n ≠ 0
    positivity
  · rw [← tendsto_add_atTop_iff_nat 3]
    have e := t.div_const c
    rw [div_self cp.ne'] at e
    apply e.congr'
    filter_upwards with n
    change (L (n+2)/B^n)/c = L (n+2)/(c/B^3*B^(n+3))
    rw [pow_add]
    field_simp

end
end OMA.R_oeis_a111090_R1
