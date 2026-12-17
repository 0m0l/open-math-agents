import OMAStatements.S_oeis_a091457

namespace Proof_S_oeis_a091457

open OMA.S_oeis_a091457
open Finset

private noncomputable def q1 (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, x i
private noncomputable def q5 (x : ℕ → ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, x i

@[simp] private lemma q31 (x : ℕ → ℝ) : q1 x 0 = 0 := rfl
@[simp] private lemma q79 (x : ℕ → ℝ) : q5 x 0 = 1 := rfl
private lemma q7 (x : ℕ → ℝ) (n : ℕ) :
    q1 x (n + 1) = q1 x n + x n := sum_range_succ ..
private lemma q17 (x : ℕ → ℝ) (n : ℕ) :
    q5 x (n + 1) = q5 x n * x n := prod_range_succ ..
private lemma q19 {x : ℕ → ℝ} {n : ℕ} (hx : ∀ i < n, 0 < x i) :
    0 < q5 x n := Finset.prod_pos fun i hi => hx i (mem_range.mp hi)

-- Summation by parts with the increasing weights 1 / x i.
private lemma q55 {x y : ℕ → ℝ} (hx : Antitone x) (n : ℕ)
    (hxp : ∀ i < n, 0 < x i) (hyp : ∀ i < n, 0 < y i)
    (hs : ∀ i < n, q1 x i ≤ q1 y i) :
    (q1 x n - q1 y n) / x (n - 1) ≤
      Real.log (q5 x n) - Real.log (q5 y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn := hxp n (by omega)
    have hyn := hyp n (by omega)
    have hp := ih (fun i hi => hxp i (by omega)) (fun i hi => hyp i (by omega))
      (fun i hi => hs i (by omega))
    have hstep := Real.log_le_sub_one_of_pos (div_pos hyn hxn)
    rw [Real.log_div hyn.ne' hxn.ne'] at hstep
    have hstep' : (x n - y n) / x n ≤ Real.log (x n) - Real.log (y n) := by
      rw [sub_div, div_self hxn.ne']
      linarith
    have hprev : (q1 x n - q1 y n) / x n ≤
        (q1 x n - q1 y n) / x (n - 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      apply mul_le_mul_of_nonpos_left
      · exact inv_anti₀ hxn (hx (by omega))
      · exact sub_nonpos.mpr (hs n (by omega))
    rw [q7, q7, q17, q17,
      Real.log_mul (q19 (fun i hi => hxp i (by omega))).ne' hxn.ne',
      Real.log_mul (q19 (fun i hi => hyp i (by omega))).ne' hyn.ne']
    simp only [Nat.add_sub_cancel]
    rw [show q1 x n + x n - (q1 y n + y n) =
      (q1 x n - q1 y n) + (x n - y n) by ring, add_div]
    linarith

private lemma q41 {x y : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (hx : Antitone x) (hxp : ∀ i < n, 0 < x i) (hyp : ∀ i < n, 0 < y i)
    (hs : ∀ i < n, q1 x i ≤ q1 y i)
    (ht : q1 y n ≤ q1 x n) : q5 y n ≤ q5 x n := by
  have h := q55 hx n hxp hyp hs
  have h0 : 0 ≤ (q1 x n - q1 y n) / x (n - 1) :=
    div_nonneg (sub_nonneg.mpr ht) (hxp _ (by omega)).le
  exact (Real.strictMonoOn_log.le_iff_le (q19 hyp) (q19 hxp)).mp (by linarith)

private noncomputable def q3 (d : ℕ → ℕ) (i : ℕ) : ℝ := 1 / (d i : ℝ)

private lemma q9 {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (i : ℕ) :
    0 < q3 d i := by
  exact one_div_pos.mpr (by exact_mod_cast hd i)

private lemma q18 {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d) :
    Antitone (q3 d) := by
  intro i j hij
  exact one_div_le_one_div_of_le (by exact_mod_cast hd i) (by exact_mod_cast hm hij)

private lemma q27 (d : ℕ → ℕ) (hd : ∀ i, 0 < d i) (n : ℕ) :
    ∃ z : ℤ, (1 - ∑ i ∈ range n, (1 : ℚ) / d i) =
      (z : ℚ) * (∏ i ∈ range n, (1 : ℚ) / d i) := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z * d n - ∏ i ∈ range n, (d i : ℤ), ?_⟩
    have hp : (∏ i ∈ range n, (d i : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => by
        exact_mod_cast (hd i).ne'
    have hn : (d n : ℚ) ≠ 0 := by exact_mod_cast (hd n).ne'
    simp only [sum_range_succ, prod_range_succ, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, Int.cast_prod]
    rw [show 1 - ((∑ i ∈ range n, (1 : ℚ) / d i) + 1 / d n) =
      (1 - ∑ i ∈ range n, (1 : ℚ) / d i) - 1 / d n by ring, hz]
    simp only [one_div, Finset.prod_inv_distrib]
    field_simp

private lemma q70 {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) {n : ℕ}
    (hs : q1 (q3 d) n < 1) :
    q5 (q3 d) n ≤ 1 - q1 (q3 d) n := by
  obtain ⟨z, hz⟩ := q27 d hd n
  have hz' : 1 - q1 (q3 d) n = (z : ℝ) * q5 (q3 d) n := by
    simpa [q1, q5, q3] using congrArg (fun a : ℚ => (a : ℝ)) hz
  have hp := q19 (n := n) (fun i _ => q9 hd i)
  have hzpos : (0 : ℝ) < z := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hp.le
    linarith
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show (1 : ℤ) ≤ z by exact_mod_cast hzpos)
  rw [hz']
  nlinarith

private def q2 : ℕ → ℕ
  | 0 => 1
  | n + 1 => q2 n * (q2 n + 1)

private lemma q8 (n : ℕ) : 0 < q2 n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)

private lemma q12 : Monotone q2 := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [q2]
  have := q8 n
  nlinarith

private lemma q29 (n : ℕ) : sylvester n = q2 n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sylvester, ih, q2]
    have he : (q2 n + 1)^2 = q2 n * (q2 n + 1) +
        (q2 n + 1) := by ring
    omega

private noncomputable def q4 (n : ℕ) : ℝ := 1 / (q2 n : ℝ)

private lemma q16 (n : ℕ) : 0 < q4 n := by
  have := q8 n
  unfold q4
  positivity

private lemma q23 : q4 0 = 1 := by norm_num [q4, q2]

private lemma q24 (n : ℕ) :
    q4 (n + 1) = q4 n ^ 2 / (1 + q4 n) := by
  have h : (0 : ℝ) < q2 n := by exact_mod_cast q8 n
  simp only [q4, q2, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private lemma q25 (n : ℕ) :
    q4 n - q4 (n + 1) = q3 sylvester n := by
  have h : (0 : ℝ) < q2 n := by exact_mod_cast q8 n
  simp only [q4, q3, q29, q2, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private lemma q39 (n : ℕ) : q1 (q3 sylvester) n = 1 - q4 n := by
  induction n with
  | zero => simp [q23]
  | succ n ih => rw [q7, ih, ← q25]; ring

private lemma q54 (n : ℕ) : q5 (q3 sylvester) n = q4 n := by
  induction n with
  | zero => simp [q23]
  | succ n ih =>
    rw [q17, ih]
    simp only [q4, q3, q29, q2, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    simp [one_div, mul_inv_rev, mul_comm]

private lemma q71 {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d)
    {y : ℕ → ℝ} {n : ℕ} (hn : 0 < n) (hy : ∀ i < n, 0 < y i)
    (hs : ∀ i < n, q1 (q3 d) i ≤ q1 y i)
    (ht : q1 (q3 d) n < 1)
    (hp : 1 - q1 y n ≤ q5 y n) :
    q1 (q3 d) n ≤ q1 y n := by
  by_contra! h
  have hprod := q41 hn (q18 hd hm) (fun i _ => q9 hd i) hy hs h.le
  have := q70 hd ht
  linarith

private lemma q81 {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d)
    {n : ℕ} (ht : q1 (q3 d) n < 1) :
    q1 (q3 d) n ≤ 1 - q4 n := by
  rw [← q39]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    apply q71 hd hm (by omega) (fun i _ => q9 (fun j => by rw [q29]; omega) i)
    · intro i hi
      apply ih i hi
      apply lt_of_le_of_lt _ ht
      exact sum_le_sum_of_subset_of_nonneg (range_mono hi.le)
        (fun j _ _ => (q9 hd j).le)
    · exact ht
    · rw [q39, q54]; linarith

private lemma q26 {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Monotone (q1 x) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun k _ _ => hx k)

private lemma q22 {x y : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, x i = y i) :
    q1 x n = q1 y n := sum_congr rfl fun i hi => h i (mem_range.mp hi)

private lemma q28 {x y : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, x i = y i) :
    q5 x n = q5 y n := prod_congr rfl fun i hi => h i (mem_range.mp hi)

private noncomputable def q6 (r p : ℝ) : ℕ → ℝ
  | 0 => r
  | j + 1 =>
    let u := q6 r p j
    let v := if j = 0 then p else u
    u * v / (1 + v)

private lemma q36 {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (j : ℕ) :
    0 < q6 r p j := by
  induction j with
  | zero => exact hr
  | succ j ih =>
    simp only [q6]
    split <;> positivity

private lemma q67 {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (j : ℕ) :
    q6 r p (j + 1) < q6 r p j := by
  have h := q36 hr hp j
  simp only [q6]
  split <;> apply (div_lt_iff₀ (by positivity)).mpr <;> nlinarith

private lemma q61 {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (j : ℕ) :
    (if j = 0 then p else q6 r p j) *
      (q6 r p j - q6 r p (j + 1)) = q6 r p (j + 1) := by
  have h := q36 hr hp j
  conv_lhs => rhs; rhs; rw [q6]
  conv_rhs => rw [q6]
  split <;> field_simp <;> ring

private lemma q44 {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d)
    {a : ℕ → ℝ} {b l : ℕ}
    (ha : ∀ i < b, 0 < a i)
    (hc : ∀ i ≤ b, q1 (q3 d) i ≤ q1 a i)
    (hr : 0 < 1 - q1 a b)
    (ht : q1 (q3 d) (b + l) < 1) :
    q1 (q3 d) (b+l) ≤
      1 - q6 (1 - q1 a b) (q5 a b) l := by
  let R := q6 (1 - q1 a b) (q5 a b)
  have hP : 0 < q5 a b := q19 ha
  let y : ℕ → ℝ := fun i => if i < b then a i else R (i-b) - R (i-b+1)
  have hy : ∀ i, i < b+l → 0 < y i := by
    intro i hi
    dsimp only [y]
    split
    · exact ha i (by assumption)
    · exact sub_pos.mpr (q67 hr hP _)
  have hybase : ∀ i ≤ b, q1 y i = q1 a i := by
    intro i hi
    exact q22 (fun j hj => if_pos (by omega))
  have hpbase : q5 y b = q5 a b :=
    q28 (fun j hj => if_pos hj)
  have hyat (j : ℕ) : y (b+j) = R j - R (j+1) := by simp [y]
  have hform (j : ℕ) : q1 y (b+j) = 1 - R j ∧
      q5 y (b+j) = if j = 0 then q5 a b else R j := by
    induction j with
    | zero => simp [hybase b le_rfl, hpbase, R, q6]
    | succ j ih =>
      rw [show b + (j+1) = b+j+1 by omega, q7, q17, hyat, ih.1, ih.2]
      exact ⟨by ring, by simpa only [Nat.succ_ne_zero, if_false] using q61 hr hP j⟩
  have hbound : ∀ i ≤ b+l, q1 (q3 d) i ≤ q1 y i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      by_cases hib : i ≤ b
      · rw [hybase i hib]; exact hc i hib
      · have hidx : b + (i-b) = i := by omega
        have h := hform (i-b)
        rw [hidx] at h
        have hne : i-b ≠ 0 := by omega
        rw [if_neg hne] at h
        apply q71 hd hm (by omega) (fun j hj => hy j (by omega))
        · exact fun j hj => ih j hj (by omega)
        · exact (q26 (fun j => (q9 hd j).le) hi).trans_lt ht
        · linarith [h.1, h.2]
  exact (hbound _ le_rfl).trans_eq (hform l).1

private lemma q82 {a b : ℝ} (hb : 0 < b) (h : (7/6 : ℝ) * b ≤ a) :
    (7/6 : ℝ) * (b^2 / (1+b)) ≤ a^2 / (1+a) := by
  have ha : 0 < a := by linarith
  have hba : b ≤ a := by linarith
  have h1 : b / (1+b) ≤ a / (1+a) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  calc
    (7/6 : ℝ) * (b^2 / (1+b)) = ((7/6 : ℝ)*b) * (b/(1+b)) := by ring
    _ ≤ a * (a/(1+a)) := mul_le_mul h h1 (by positivity) ha.le
    _ = a^2 / (1+a) := by ring

private lemma q56 {r p : ℝ} {b l : ℕ} {j : ℕ} (hj : j ≠ 0)
    (h : (7/6 : ℝ) * q4 (b+j) ≤ q6 r p j) :
    (7/6 : ℝ) * q4 (b+j+l) ≤ q6 r p (j+l) := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    rw [show b+j+(l+1) = b+j+l+1 by omega, show j+(l+1)=j+l+1 by omega,
      q24, q6, if_neg (show j+l ≠ 0 by omega), pow_two]
    simpa [pow_two] using q82 (q16 (b+j+l)) ih

private lemma q47 {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) {j : ℕ}
    (he : ∀ i < j, d i = sylvester i) (hne : d j ≠ sylvester j)
    (hs : q1 (q3 d) (j+1) < 1) : q2 j + 2 ≤ d j := by
  have hsum := q22 (n := j) (x := q3 d) (y := q3 sylvester)
    (fun i hi => by simp [q3, he i hi])
  rw [q7, hsum, q39] at hs
  have hlt : q3 d j < q4 j := by linarith
  have hnat : q2 j < d j := by
    apply (Nat.cast_lt (α := ℝ)).mp
    exact (one_div_lt_one_div (by exact_mod_cast hd j)
      (by exact_mod_cast q8 j)).mp hlt
  rw [q29] at hne
  omega

private lemma q37 {j : ℕ} (hj : 0 < j) :
    let D : ℝ := q2 j
    let T := 1 / (D * (D+2))
    (7/6 : ℝ) * q4 (j+1) ≤ 2*T ∧
    (7/6 : ℝ) * q4 (j+2) ≤ q6 (2*T) T 1 := by
  let D : ℝ := q2 j
  have hD : 2 ≤ D := by
    change (2 : ℝ) ≤ (q2 j : ℝ)
    exact_mod_cast (show 2 ≤ q2 j from q12 (show 1 ≤ j by omega))
  let A := D*(D+1)
  let M := D*(D+2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have eq₁ : q4 (j+1) = 1/A := by simp [q4, q2, A, D]
  have eq₂ : q4 (j+2) = 1/(A*(A+1)) := by
    simp [q4, q2, A, D]
  have hAM : 3*M ≤ 4*A := by
    dsimp [M, A]
    nlinarith [mul_nonneg (show 0 ≤ D by linarith) (show 0 ≤ D-2 by linarith)]
  have hAM' : 7*(M+1) ≤ 9*(A+1) := by
    dsimp [M, A]
    nlinarith [mul_nonneg (show 0 ≤ D-2 by linarith) (show 0 ≤ 2*D-1 by linarith)]
  change (7/6 : ℝ) * q4 (j+1) ≤ 2*(1/M) ∧
    (7/6 : ℝ) * q4 (j+2) ≤ q6 (2*(1/M)) (1/M) 1
  constructor
  · rw [eq₁]
    field_simp
    linarith
  · rw [eq₂]
    have ht : q6 (2*(1/M)) (1/M) 1 = 2/(M*(M+1)) := by
      simp only [q6, if_true]
      field_simp
    rw [ht]
    have hmul := mul_le_mul hAM hAM' (by positivity) (by positivity)
    field_simp
    nlinarith

-- A q47 gives a quantitative gap that survives every subsequent step.
private lemma q84 {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d)
    {k : ℕ} (hk : 3 ≤ k) (ht : q1 (q3 d) k < 1)
    (hbad : ∃ i < k, d i ≠ sylvester i) :
    q1 (q3 d) k ≤ 1 - (7/6 : ℝ) * q4 k := by
  let j := Nat.find hbad
  have hj : j < k := (Nat.find_spec hbad).1
  have hne : d j ≠ sylvester j := (Nat.find_spec hbad).2
  have he (i : ℕ) (hi : i < j) : d i = sylvester i := by
    by_contra h
    exact Nat.find_min hbad hi ⟨by omega, h⟩
  have hpre : ∀ i ≤ k, q1 (q3 d) i < 1 :=
    fun i hi => (q26 (fun a => (q9 hd a).le) hi).trans_lt ht
  have hjd := q47 hd he hne (hpre _ (by omega))
  by_cases h0 : j = 0
  · have hd0 : 3 ≤ d 0 := by
      rw [h0] at hjd
      exact hjd
    let a : ℕ → ℝ := fun _ => 1/3
    have hc : ∀ i ≤ 2, q1 (q3 d) i ≤ q1 a i := by
      intro i hi
      apply sum_le_sum
      intro v hv
      exact one_div_le_one_div_of_le (by norm_num) (by
        exact_mod_cast hd0.trans (hm (Nat.zero_le v)))
    have hcut : 1 - q1 a 2 = 1/3 := by norm_num [a, q1, sum_range_succ]
    have hp : q5 a 2 = 1/9 := by norm_num [a, q5, prod_range_succ]
    have h := q44 (b := 2) (l := k-2) hd hm
      (a := a) (fun _ _ => by norm_num [a]) hc (by rw [hcut]; norm_num)
      (by simpa [show 2+(k-2)=k by omega] using ht)
    have hg : (7/6 : ℝ) * q4 (2+1) ≤ q6 (1/3) (1/9) 1 := by
      norm_num [q4, q2, q6]
    have hg' := q56 (b := 2) (l := k-3) (by decide : (1 : ℕ) ≠ 0) hg
    rw [hcut, hp, show 2+(k-2)=k by omega, show k-2=1+(k-3) by omega] at h
    rw [show 2+1+(k-3)=k by omega] at hg'
    linarith
  · let D : ℝ := q2 j
    let T : ℝ := 1/(D*(D+2))
    have hD : 0 < D := Nat.cast_pos.mpr (q8 j)
    let a : ℕ → ℝ := fun i => if i < j then q3 sylvester i else 1/(D+2)
    have hae : ∀ i < j, a i = q3 sylvester i := fun i hi => if_pos hi
    have haj : a j = 1/(D+2) := if_neg (lt_irrefl _)
    have hsum : q1 a j = 1-q4 j := (q22 hae).trans (q39 j)
    have hprod : q5 a j = q4 j := (q28 hae).trans (q54 j)
    have hr : 1 - q1 a (j+1) = 2*T := by
      rw [q7, haj, hsum]
      change 1-(1-1/D+1/(D+2)) = 2*(1/(D*(D+2)))
      field_simp
      ring
    have hp : q5 a (j+1) = T := by
      rw [q17, haj, hprod]
      exact (one_div_mul_one_div _ _)
    have hc : ∀ i ≤ j+1, q1 (q3 d) i ≤ q1 a i := by
      intro i hi
      apply sum_le_sum
      intro v hv
      have hvi := mem_range.mp hv
      by_cases hvj : v < j
      · simp [a, hvj, q3, he v hvj]
      · have hvj' : v = j := by omega
        subst v
        rw [haj]
        apply one_div_le_one_div_of_le (by positivity)
        dsimp [D]
        exact_mod_cast hjd
    have ha : ∀ i < j+1, 0 < a i := by
      intro i hi
      dsimp [a]
      split
      · exact q9 (fun i => by rw [q29]; omega) i
      · positivity
    obtain ⟨hg₀, hg₁⟩ := q37 (j := j) (by omega)
    change (7/6 : ℝ) * q4 (j+1) ≤ 2*T at hg₀
    change (7/6 : ℝ) * q4 (j+2) ≤ q6 (2*T) T 1 at hg₁
    by_cases hjk : k = j+1
    · rw [hjk]
      linarith [hc (j+1) le_rfl]
    · have h := q44 (b := j+1) (l := k-(j+1)) hd hm ha hc
        (by rw [hr]; positivity) (by simpa [show j+1+(k-(j+1))=k by omega] using ht)
      have hg' := q56 (b := j+1) (l := k-(j+2)) (by decide : (1 : ℕ) ≠ 0) hg₁
      rw [hr, hp, show j+1+(k-(j+1))=k by omega, show k-(j+1)=1+(k-(j+2)) by omega] at h
      rw [show j+1+1+(k-(j+2))=k by omega] at hg'
      linarith

private lemma q50 {x : ℕ → ℝ} {i m : ℕ} (him : i ≤ m) {t : ℝ}
    (ht : ∀ j < m, t ≤ x j) :
    q1 x i + ((m-i : ℕ) : ℝ)*t ≤ q1 x m := by
  have hs : q1 x m = q1 x i + ∑ j ∈ range (m-i), x (i+j) := by
    unfold q1
    conv_lhs => rw [← Nat.add_sub_of_le him, sum_range_add]
  rw [hs]
  have h : (∑ j ∈ range (m-i), t) ≤ ∑ j ∈ range (m-i), x (i+j) := by
    apply sum_le_sum
    intro j hj
    apply ht
    have := mem_range.mp hj
    omega
  simpa only [sum_const, card_range, nsmul_eq_mul] using add_le_add_right h (q1 x i)

private lemma q49 {r c a b t L : ℝ} {e : ℕ}
    (ha : 0 < a) (hc : 0 ≤ c) (hb : 0 < r - c*b) (ht : t ∈ Set.Icc a b)
    (hL : 0 < L)
    (h₁ : L ≤ (r-c*a)*a^e) (h₂ : L ≤ (r-c*b)*b^e) :
    L ≤ (r-c*t)*t^e := by
  have hb0 := ha.trans_le (ht.1.trans ht.2)
  have hpos (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < r-c*x :=
    hb.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hx.2 hc) _)
  let f := fun x : ℝ => Real.log (r-c*x) + (e:ℝ)*Real.log x
  have hf : ConcaveOn ℝ (Set.Icc a b) f := by
    refine ⟨convex_Icc a b, ?_⟩
    intro x hx y hy u v hu hv huv
    have hi := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr (hpos x hx)) (Set.mem_Ioi.mpr (hpos y hy)) hu hv huv
    have hj := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr (ha.trans_le hx.1)) (Set.mem_Ioi.mpr (ha.trans_le hy.1)) hu hv huv
    simp only [smul_eq_mul] at hi hj ⊢
    have heq : u*(r-c*x)+v*(r-c*y) = r-c*(u*x+v*y) := by
      linear_combination r * huv
    rw [heq] at hi
    dsimp [f]
    nlinarith [mul_le_mul_of_nonneg_left hj (show 0 ≤ (e:ℝ) by positivity)]
  have hamin : a ∈ Set.Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hbmin : b ∈ Set.Icc a b := ⟨ht.1.trans ht.2, le_rfl⟩
  have hlog (x : ℝ) (hx : x ∈ Set.Icc a b) :
      Real.log ((r-c*x)*x^e) = f x := by
    rw [Real.log_mul (hpos x hx).ne' (pow_ne_zero _ (ha.trans_le hx.1).ne'), Real.log_pow]
  have hla : Real.log L ≤ f a := by
    rw [← hlog a hamin]
    exact (Real.strictMonoOn_log.le_iff_le hL (hL.trans_le h₁)).mpr h₁
  have hlb : Real.log L ≤ f b := by
    rw [← hlog b hbmin]
    exact (Real.strictMonoOn_log.le_iff_le hL (hL.trans_le h₂)).mpr h₂
  apply (Real.strictMonoOn_log.le_iff_le hL (mul_pos (hpos t ht) (pow_pos (ha.trans_le ht.1) _))).mp
  rw [hlog t ht]
  exact (le_min hla hlb).trans (hf.min_le_of_mem_Icc hamin hbmin ht)

private lemma q85 {R : ℕ → ℝ} (R0 : R 0 = 1) (i : ℕ) :
    q1 (fun j => R j - R (j+1)) i = 1-R i := by
  induction i with
  | zero => simp [R0]
  | succ i ih => rw [q7, ih]; ring

-- At fixed last coordinate, saturate the prefix caps and then fill the tail
-- with that coordinate. The product is bounded below by one of the endpoints.
private lemma q60 {x R : ℕ → ℝ} {k : ℕ} {L : ℝ}
    (hx : Antitone x) (hpos : ∀ i, 0 < x i)
    (R0 : R 0 = 1) (hR : ∀ j ≤ k, 0 < R j)
    (hdec : ∀ j < k, R (j+1) < R j) (hL : 0 < L)
    (hcap : ∀ j ≤ k, q1 x j ≤ 1-R j)
    (hsum : q1 x k + 3*x k = 1)
    (hend : ∀ j ≤ k, L ≤ q5 (fun i => R i-R (i+1)) j *
      (R j / ((k-j : ℕ) + 3 : ℝ))^(k+1-j)) :
    L ≤ q5 x (k+1) := by
  let t := x k
  let a : ℕ → ℝ := fun i => R i - R (i+1)
  let b : ℕ → ℝ := fun j => R j / ((k-j : ℕ) + 3 : ℝ)
  have ht : 0 < t := hpos _
  have hb (j : ℕ) (hj : j ≤ k) : 0 < b j := div_pos (hR j hj) (by positivity)
  have hlow : b k ≤ t := by
    dsimp [b, t]
    simp only [Nat.sub_self, Nat.cast_zero, zero_add]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mpr
    linarith [hcap k le_rfl]
  have hfloor : ∀ i < k+1, t ≤ x i := fun i hi => hx (by omega)
  have hhigh : t ≤ b 0 := by
    have h := q50 (i := 0) (m := k) (Nat.zero_le _) (fun i hi => hfloor i (by omega))
    simp only [q31, Nat.sub_zero, zero_add] at h
    dsimp [b]
    rw [R0]
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [t] at h ⊢
    nlinarith
  by_cases h0 : b 0 ≤ t
  · have h := hend 0 (Nat.zero_le _)
    simp only [q79, one_mul, Nat.sub_zero] at h
    refine h.trans ?_
    have hp : (∏ i ∈ range (k+1), b 0) ≤ q5 x (k+1) :=
      Finset.prod_le_prod (fun _ _ => (hb 0 (by omega)).le)
        (fun i hi => h0.trans (hfloor i (mem_range.mp hi)))
    change b 0 ^ (k+1) ≤ q5 x (k+1)
    simpa only [Finset.prod_const, card_range] using hp
  have hex : ∃ j, b j ≤ t := ⟨k, hlow⟩
  let v := Nat.find hex
  have hv : v ≤ k := Nat.find_min' hex hlow
  have hv0 : v ≠ 0 := fun he => h0 (he ▸ Nat.find_spec hex)
  let j := v-1
  have hj : j < k := by omega
  have hjv : j+1 = v := by omega
  have hlo : b (j+1) ≤ t := hjv ▸ Nat.find_spec hex
  have hhi : t ≤ b j := le_of_lt (lt_of_not_ge (Nat.find_min hex (by omega : j < v)))
  let c : ℝ := (k-j : ℕ) + 2
  let B := fun u : ℝ => R j-c*u
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hBj : B (b j) = b j := by
    dsimp [B, b, c]
    field_simp
    ring
  have hBj' : B (b (j+1)) = a j := by
    have he : (k-j : ℕ) = (k-(j+1)) + 1 := by omega
    dsimp [B, b, c, a]
    rw [he, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hBt : 0 < B t :=
    (hb j hj.le).trans_le (hBj ▸ sub_le_sub_left (mul_le_mul_of_nonneg_left hhi hc) (R j))
  let z : ℕ → ℝ := fun i => if i < j then a i else if i = j then B t else t
  have hzbase : ∀ i ≤ j, q1 z i = 1-R i := by
    intro i hi
    exact (q22 (fun v hv => if_pos (by omega : v < j))).trans (q85 R0 i)
  have hpbase : q5 z j = q5 a j := q28 (fun i hi => if_pos hi)
  have hzj : z j = B t := by simp [z]
  have hzafter (i : ℕ) (hi : j < i) : z i = t := by
    simp [z, not_lt.mpr hi.le, hi.ne']
  have hzform (l : ℕ) : q1 z (j+1+l) = 1-R j+B t+(l:ℝ)*t ∧
      q5 z (j+1+l) = q5 a j * B t * t^l := by
    induction l with
    | zero => simp [q7, q17, hzbase j le_rfl, hpbase, hzj]
    | succ l ih =>
      rw [show j+1+(l+1)=j+1+l+1 by omega, q7, q17, hzafter _ (by omega),
        ih.1, ih.2, Nat.cast_succ, pow_succ]
      exact ⟨by ring, by ring⟩
  have hzsum (i : ℕ) (hji : j < i) (hik : i ≤ k+1) :
      q1 z i = 1-2*t-((k+1-i : ℕ):ℝ)*t := by
    have he : j+1+(i-(j+1)) = i := by omega
    have h := (hzform (i-(j+1))).1
    rw [he] at h
    rw [h]
    have he' : (k-j : ℕ) = (i-(j+1)) + (k+1-i) := by omega
    dsimp [B, c]
    rw [he', Nat.cast_add]
    ring
  have hxt : q1 x (k+1) = 1-2*t := by rw [q7]; dsimp [t]; linarith
  have hprod := q41 (n := k+1) (by omega) hx (fun i _ => hpos i)
    (y := z) (by
      intro i hi
      dsimp only [z]
      split
      · exact sub_pos.mpr (hdec i (by omega))
      · split <;> assumption)
    (by
      intro i hi
      by_cases hij : i ≤ j
      · rw [hzbase i hij]; exact hcap i (by omega)
      · rw [hzsum i (by omega) (by omega)]
        linarith [q50 (show i ≤ k+1 by omega) hfloor])
    (by rw [hzsum (k+1) (by omega) le_rfl, hxt]; simp)
  have hzf := (hzform (k-j)).2
  rw [show j+1+(k-j)=k+1 by omega] at hzf
  rw [hzf] at hprod
  have hap : 0 < q5 a j :=
    q19 (fun i hi => sub_pos.mpr (hdec i (by omega)))
  apply le_trans _ hprod
  rw [mul_assoc, mul_comm (q5 a j), ← div_le_iff₀ hap]
  apply q49 (r := R j) (c := c) (a := b (j+1)) (b := b j)
    (hb _ (by omega)) hc (by change 0 < B (b j); rw [hBj]; exact hb _ (by omega))
    ⟨hlo, hhi⟩ (div_pos hL hap)
  · change L / q5 a j ≤ B (b (j+1)) * b (j+1)^(k-j)
    rw [hBj', div_le_iff₀ hap, mul_comm _ (q5 a j), ← mul_assoc, ← q17]
    have he : k+1-(j+1)=k-j := by omega
    simpa only [he] using hend (j+1) (by omega)
  · change L / q5 a j ≤ B (b j) * b j^(k-j)
    rw [hBj, div_le_iff₀ hap, mul_comm _ (q5 a j), ← pow_succ', show k-j+1=k+1-j by omega]
    exact hend j (by omega)

private noncomputable def q30 (k i : ℕ) : ℝ :=
  if i = k then (7/6 : ℝ)*q4 i else q4 i

private noncomputable def q46 (k i : ℕ) : ℝ := q30 k i - q30 k (i+1)

private lemma q59 {a b : ℕ} (hab : a ≤ b) :
    (q2 a : ℝ) ≤ q2 b := by exact_mod_cast q12 hab

private lemma q14 {j k : ℕ} (hj : j < k) : q30 k j = q4 j :=
  if_neg hj.ne

private lemma q21 (k : ℕ) : q30 k k = (7/6 : ℝ)*q4 k := if_pos rfl

private lemma q32 {j : ℕ} (hj : 2 ≤ j) : q4 j ≤ 1/6 := by
  have h : (6:ℝ) ≤ q2 j := by
    exact_mod_cast (show 6 ≤ q2 j from q12 hj)
  exact one_div_le_one_div_of_le (by norm_num) h

private lemma q33 {j k : ℕ} (hj : j < k) :
    q5 (q46 k) j = q4 j := by
  rw [← q54 j]
  apply q28
  intro i hi
  rw [q46, q14 (by omega), q14 (by omega), q25]

private lemma q62 {k : ℕ} (hk : 0 < k) :
    q5 (q46 k) k = q4 k * (1 - q4 (k-1)/6) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  rw [q17, q33 (by omega), q46, q14 (by omega), q21]
  have h := q16 j
  simp only [Nat.add_sub_cancel]
  rw [q24]
  field_simp
  ring

private lemma q72 (k i : ℕ) : 0 < q30 k i := by
  have h := q16 i
  unfold q30
  split <;> positivity

private lemma q73 {k : ℕ} (hk : 3 ≤ k) {j : ℕ} (hj : j < k) :
    q30 k (j+1) < q30 k j := by
  rw [q14 hj]
  by_cases h : j+1 = k
  · have hsmall := q32 (show 2 ≤ j by omega)
    rw [h, q21, ← h, q24]
    have hp := q16 j
    field_simp
    nlinarith [mul_nonneg hp.le (show 0 ≤ 1-q4 j/6 by linarith)]
  · rw [q14 (by omega), ← sub_pos]
    rw [q25]
    exact q9 (fun i => by rw [q29]; omega) j

private lemma q45 {k : ℕ} (hk : 4 ≤ k) :
    ((k:ℝ)+4)*2^(k+1) ≤ (q2 k:ℝ)+1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [q2]
  | succ k hk ih =>
    have hD : (42:ℝ) ≤ q2 k := by
      exact_mod_cast (show 42 ≤ q2 k from q12 (show 3 ≤ k by omega))
    have hk0 : (0:ℝ) ≤ k := by positivity
    have h2 : ((k:ℝ)+1+4) ≤ 2*((k:ℝ)+4) := by linarith
    have h := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (2:ℝ)^(k+1) by positivity)
    have hg : 4*((q2 k:ℝ)+1) ≤ (q2 k:ℝ)*((q2 k:ℝ)+1)+1 := by
      nlinarith [mul_nonneg (show 0 ≤ (q2 k:ℝ)-4 by linarith)
        (show 0 ≤ (q2 k:ℝ)+1 by linarith)]
    simp only [Nat.cast_succ, pow_succ (2:ℝ) (k+1), q2, Nat.cast_mul]
    linarith

private noncomputable def q11 (j r : ℕ) : ℝ :=
  ((r:ℝ)+3)^(r+1) * (q2 j:ℝ)^(r+2)

private lemma q35 {k : ℕ} (hk : 3 ≤ k) {j : ℕ} (hj : j < k) :
    q11 j (k-j) ≤ 2*(q2 k:ℝ)^2 := by
  induction k, hk using Nat.le_induction generalizing j with
  | base =>
    interval_cases j <;> norm_num [q11, q2]
  | succ k hk ih =>
    by_cases hk3 : k = 3
    · subst k
      interval_cases j <;> norm_num [q11, q2]
    have hDpos : 0 < (q2 k:ℝ) := Nat.cast_pos.mpr (q8 k)
    have hD : (6:ℝ) ≤ q2 k := by
      exact_mod_cast (show 6 ≤ q2 k from q12 (show 2 ≤ k by omega))
    by_cases hjk : j = k
    · subst j
      rw [show k+1-k=1 by omega]
      norm_num [q11, q2]
      have h : 8*(q2 k:ℝ) ≤ ((q2 k:ℝ)+1)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ (q2 k:ℝ)-6 by linarith)
          (show 0 ≤ (q2 k:ℝ) by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(q2 k:ℝ)^2 by positivity)]
    let r := k-j
    have hr : r ≤ k := Nat.sub_le .. 
    have h₀ := ih (j := j) (by omega)
    have h₁ : q11 j (r+1) ≤
        q11 j r * (((r:ℝ)+4)*2^(r+1)*(q2 j:ℝ)) := by
      have h := pow_le_pow_left₀ (show 0 ≤ (r:ℝ)+4 by positivity)
        (show (r:ℝ)+4 ≤ 2*((r:ℝ)+3) by linarith [show (0:ℝ) ≤ r by positivity]) (r+1)
      rw [mul_pow] at h
      unfold q11
      simp only [Nat.cast_succ, pow_succ _ (r+1+1)]
      have hbase : (r:ℝ)+1+3 = (r:ℝ)+4 := by ring
      rw [hbase, pow_succ ((r:ℝ)+4) (r+1)]
      have hmul := mul_le_mul_of_nonneg_right h
        (show 0 ≤ ((r:ℝ)+4)*((q2 j:ℝ)^(r+2)*(q2 j:ℝ)) by positivity)
      nlinarith only [hmul]
    have h₂ : ((r:ℝ)+4)*2^(r+1)*(q2 j:ℝ) ≤ ((q2 k:ℝ)+1)^2 := by
      have hkr : (r:ℝ) ≤ k := by exact_mod_cast hr
      have hpow : (2:ℝ)^(r+1) ≤ 2^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hleft := mul_le_mul (show (r:ℝ)+4 ≤ (k:ℝ)+4 by linarith) hpow
        (by positivity) (by positivity)
      have hm := hleft.trans (q45 (by omega : 4 ≤ k))
      have hdj := q59 (show j ≤ k by omega)
      have ht := mul_le_mul hm (show (q2 j:ℝ) ≤ (q2 k:ℝ)+1 by linarith)
        (by positivity) (by positivity)
      simpa [pow_two] using ht
    rw [show k+1-j=r+1 by dsimp [r]; omega]
    refine h₁.trans ((mul_le_mul h₀ h₂ (by positivity) (by positivity)).trans_eq ?_)
    push_cast [q2]
    ring

private lemma q57 {k : ℕ} (hk : 3 ≤ k) {j : ℕ} (hj : j ≤ k) :
    (3/8 : ℝ)*q4 k^2 ≤ q5 (q46 k) j *
      (q30 k j / ((k-j : ℕ)+3 : ℝ))^(k+1-j) := by
  rcases eq_or_lt_of_le hj with heq | hlt
  · subst j
    rw [q62 (by omega), q21,
      show k+1-k=1 by omega, Nat.sub_self, pow_one]
    push_cast
    have hp := q16 k
    have hs := q32 (show 2 ≤ k-1 by omega)
    have hedge : 0 ≤ 7/18*(1-q4 (k-1)/6) - (3/8 : ℝ) := by linarith
    nlinarith [mul_nonneg hedge (sq_nonneg (q4 k))]
  · rw [q33 hlt, q14 hlt, show k+1-j=(k-j)+1 by omega]
    let r := k-j
    have hD : 0 < (q2 k:ℝ) := Nat.cast_pos.mpr (q8 k)
    have he : q4 j * (q4 j / ((r:ℝ)+3))^(r+1) = 1 / q11 j r := by
      simp only [q4, q11, div_pow, one_pow]
      rw [div_div, one_div_mul_one_div, pow_succ (q2 j:ℝ) (r+1)]
      ring
    change (3/8 : ℝ)*q4 k^2 ≤ q4 j * (q4 j / ((r:ℝ)+3))^(r+1)
    rw [he]
    have hb := q35 hk hlt
    refine le_trans ?_ (one_div_le_one_div_of_le (by
      unfold q11
      have := q8 j
      positivity) hb)
    rw [q4, div_pow, one_pow]
    field_simp
    nlinarith

private def qsum (d : ℕ → ℕ) (m : ℕ) : ℚ := ∑ i ∈ range m, 1 / (d i : ℚ)

private lemma q40 (d : ℕ → ℕ) (m : ℕ) :
    (qsum d m : ℝ) = q1 (q3 d) m := by
  simp [qsum, q1, q3]

private lemma q42 {p q : ℕ} (hq : 0 < q) (hc : p.Coprime q) :
    ((p:ℚ)/q).num = p := by
  simpa using Rat.num_div_eq_of_coprime (a := (p:ℤ)) (b := (q:ℤ))
    (by exact_mod_cast hq) (by simpa using hc)

private lemma q51 {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) {k p q : ℕ}
    (hq : 0 < q) (hp : 0 < p) (hc : p.Coprime q)
    (he : qsum d (k+2) + (p:ℚ)/q = 1) (hr : (p:ℚ)/q ≤ 1/d (k+1)) :
    (p:ℝ) * q5 (q3 d) (k+1) ≤ 1 := by
  let m := k+2
  let D : ℕ := ∏ i ∈ range m, d i
  have hD : 0 < D := Finset.prod_pos (fun i _ => hd i)
  obtain ⟨z, hz⟩ := q27 d hd m
  have hz' : (p:ℚ)/q = (z:ℚ)/(D:ℚ) := by
    change 1-qsum d m = (z:ℚ) * ∏ i ∈ range m, (1:ℚ)/d i at hz
    rw [show (p:ℚ)/q = 1-qsum d m by linarith [he], hz, div_eq_mul_inv]
    congr 1
    simp [D, one_div, prod_inv_distrib]
  have hdiv : q ∣ D := by
    have hn := Rat.den_dvd z (D:ℤ)
    rw [Rat.divInt_eq_div, Int.cast_natCast, ← hz'] at hn
    have hden : (((p:ℚ)/q).den : ℤ) = q := by
      simpa using Rat.den_div_eq_of_coprime (a := (p:ℤ)) (b := (q:ℤ))
        (by exact_mod_cast hq) (by simpa using hc)
    rw [hden] at hn
    exact_mod_cast hn
  have hqD : (q:ℝ) ≤ D := by exact_mod_cast Nat.le_of_dvd hD hdiv
  have hP : q5 (q3 d) m = 1/(D:ℝ) := by
    simp [q5, q3, D, one_div, prod_inv_distrib]
  have hrr : (p:ℝ)/q ≤ q3 d (k+1) := by
    simpa [q3] using (Rat.cast_le (K := ℝ)).mpr hr
  have hpq : 0 ≤ (p:ℝ)/q := by positivity
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD
  have hlast := q9 hd (k+1)
  have h : (p:ℝ) * q5 (q3 d) m ≤ q3 d (k+1) := by
    rw [hP, mul_one_div]
    calc
      (p:ℝ)/D ≤ (p:ℝ)/q := div_le_div_of_nonneg_left (by positivity) hq0 hqD
      _ ≤ _ := hrr
  rw [show m = k+1+1 by rfl, q17, ← mul_assoc] at h
  apply (mul_le_mul_iff_right₀ hlast).mp
  rw [mul_one, mul_comm]
  exact h

private lemma q58 {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d)
    {k p q : ℕ} (he : qsum d (k+2) + (p:ℚ)/q = 1) (hr : (p:ℚ)/q ≤ 1/d (k+1)) :
    1 ≤ q1 (q3 d) k + 3*q3 d k := by
  have he' := congrArg (fun a : ℚ => (a : ℝ)) he
  push_cast at he'
  rw [q40, show k+2=k+1+1 by rfl, q7, q7] at he'
  have hr' : (p:ℝ)/q ≤ q3 d (k+1) := by
    simpa [q3] using (Rat.cast_le (K := ℝ)).mpr hr
  have hstep := q18 hd hm (show k ≤ k+1 by omega)
  linarith

private lemma q38 {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) {k p q : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (he : qsum d (k+2) + (p:ℚ)/q = 1) {j : ℕ} (hj : j ≤ k+2) :
    q1 (q3 d) j < 1 := by
  have he' := congrArg (fun a : ℚ => (a : ℝ)) he
  push_cast at he'
  rw [q40] at he'
  have hpos : (0:ℝ) < (p:ℝ)/q := by positivity
  have hm := q26 (fun i => (q9 hd i).le) hj
  linarith

private lemma q80 {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d)
    {k p q : ℕ} (hk : 3 ≤ k) (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (he : qsum d (k+2) + (p:ℚ)/q = 1) (hr : (p:ℚ)/q ≤ 1/d (k+1))
    (hbad : ∃ i < k, d i ≠ sylvester i) :
    (p:ℝ) ≤ (8/3 : ℝ)*(q2 k:ℝ)^2 := by
  let W := q1 (q3 d) k + 3*q3 d k
  have hW : 1 ≤ W := q58 hd hm he hr
  have hW0 : 0 < W := by linarith
  let x := fun i => q3 d i / W
  have hx : ∀ i, x i ≤ q3 d i := by
    intro i
    apply (div_le_iff₀ hW0).mpr
    simpa using mul_le_mul_of_nonneg_left hW (q9 hd i).le
  have hsum : q1 x k + 3*x k = 1 := by
    have hs : q1 x k = q1 (q3 d) k / W := by
      unfold q1 x
      simp only [Finset.sum_div]
    rw [hs]
    dsimp [x]
    rw [show q1 (q3 d) k / W + 3*(q3 d k/W) = W/W by
      dsimp only [W]; ring]
    exact div_self hW0.ne'
  have hpos : ∀ i, 0 < x i := fun i => div_pos (q9 hd i) hW0
  have hlower : (3/8 : ℝ)*q4 k^2 ≤ q5 x (k+1) := by
    apply q60 (R := q30 k) (fun i j hij =>
      div_le_div_of_nonneg_right (q18 hd hm hij) hW0.le) hpos
    · rw [q14 (by omega), q23]
    · exact fun i _ => q72 k i
    · exact fun i hi => q73 hk hi
    · have := q16 k
      positivity
    · intro j hj
      have h := q38 hd hp hq he (j := j) (by omega)
      refine (sum_le_sum (fun i _ => hx i)).trans ?_
      rcases eq_or_lt_of_le hj with rfl | hj
      · rw [q21]; exact q84 hd hm hk h hbad
      · rw [q14 hj]; exact q81 hd hm h
    · exact hsum
    · exact fun j hj => q57 hk hj
  have hprod : q5 x (k+1) ≤ q5 (q3 d) (k+1) :=
    Finset.prod_le_prod (fun i _ => (hpos i).le) (fun i _ => hx i)
  have hu := q51 hd hq hp hc he hr
  have hp0 : (0:ℝ) ≤ p := by positivity
  have hh := (mul_le_mul_of_nonneg_left (hlower.trans hprod) hp0).trans hu
  have hD : (0:ℝ) < q2 k := Nat.cast_pos.mpr (q8 k)
  rw [q4] at hh
  field_simp at hh ⊢
  nlinarith

private def q13 (k a b : ℕ) (i : ℕ) : ℕ :=
  if i < k then sylvester i else if i = k then a else b

private lemma q69 : Monotone sylvester := by
  intro i j hij
  rw [q29, q29]
  exact Nat.add_le_add_right (q12 hij) 1

private lemma q48 {k a b p q : ℕ} (ha : q2 k+1 ≤ a) (hb : a ≤ b)
    (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hr : (p:ℝ)/q ≤ 1/(b:ℝ))
    (he : 1/(a:ℝ) + 1/(b:ℝ) + (p:ℝ)/q = q4 k) :
    IsExpansion (k+3) (fun i => q13 k a b i) p q := by
  let d := q13 k a b
  have ha0 : 0 < a := by omega
  have hd : ∀ i, 0 < d i := by
    intro i
    dsimp [d, q13]
    split
    · rw [q29]; omega
    · split <;> omega
  have hm : Monotone d := by
    intro i j hij
    dsimp [d, q13]
    split <;> rename_i hi
    · split <;> rename_i hj
      · exact q69 hij
      · have h := (q69 hi.le).trans (by simpa [q29] using ha)
        split <;> omega
    · rw [if_neg (by omega : ¬ j < k)]
      split <;> split <;> omega
  have hlast : (p:ℚ)/q ≤ 1 / (d (k+1) : ℚ) := by
    have h : d (k+1) = b := by simp [d, q13]
    rw [h]
    exact (Rat.cast_le (K := ℝ)).mp (by simpa using hr)
  have hs : q1 (q3 d) k = 1-q4 k := by
    refine (q22 (y := q3 sylvester) (fun i hi => ?_)).trans (q39 k)
    simp [q3, d, q13, hi]
  have hsum : qsum d (k+2) + (p:ℚ)/q = 1 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [q40, show k+2=k+1+1 by rfl, q7, q7, hs]
    have e₁ : q3 d k = 1/(a:ℝ) := by simp [q3, d, q13]
    have e₂ : q3 d (k+1) = 1/(b:ℝ) := by simp [q3, d, q13]
    rw [e₁, e₂]
    linarith
  refine ⟨fun i => hd _, fun _ _ hi => hm hi, hp, hq, hc, ?_, ?_⟩
  · intro i
    apply hlast.trans
    apply one_div_le_one_div_of_le (by exact_mod_cast hd i)
    exact_mod_cast hm (show (i:ℕ) ≤ k+1 by have := i.isLt; omega)
  · rw [Fin.sum_univ_eq_sum_range (fun i => (1:ℚ)/d i)]
    exact hsum

private lemma q64 (k : ℕ) : q2 k % 5 = 1 ∨ q2 k % 5 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [q2, Nat.mul_mod, Nat.add_mod]
    rcases ih with h | h <;> simp [h]

private lemma q68 {k : ℕ} (hk : 2 ≤ k) : 6 ∣ q2 k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => exact dvd_mul_of_dvd_left ih _

private lemma q65 {D a b : ℤ} (hDa : IsCoprime D a) (hDb : IsCoprime D b)
    (hab : IsCoprime a b) : IsCoprime (a*b-D*(a+b)) (D*a*b) := by
  have hD : IsCoprime (a*b-D*(a+b)) D := by
    simpa only [IsCoprime.sub_mul_left_left_iff] using hDa.symm.mul_left hDb.symm
  have ha : IsCoprime (a*b-D*(a+b)) a := by
    rw [show a*b-D*(a+b) = -(D*b)+a*(b-D) by ring]
    exact (hDa.mul_left hab.symm).neg_left.add_mul_left_left _
  have hb : IsCoprime (a*b-D*(a+b)) b := by
    rw [show a*b-D*(a+b) = -(D*a)+b*(a-D) by ring]
    exact (hDb.mul_left hab).neg_left.add_mul_left_left _
  exact (hD.mul_right ha).mul_right hb

private lemma q52 {k : ℕ} (hk : 3 ≤ k) :
    ∃ (y : Fin (k+2) → ℕ) (p q : ℕ), IsExpansion (k+3) y p q ∧
      (8/3 : ℝ)*(q2 k:ℝ)^2 < (p:ℝ) := by
  let D : ℕ := q2 k
  let a : ℕ := 3*D-5
  let b : ℕ := 3*D+1
  let p : ℕ := 3*D^2-8*D-5
  let q : ℕ := D*a*b
  have hD : 42 ≤ D := q12 hk
  have hDr : (42:ℝ) ≤ D := by exact_mod_cast hD
  have hDi : (42:ℤ) ≤ D := by exact_mod_cast hD
  have ha : D+1 ≤ a := by dsimp [a]; omega
  have hb : a ≤ b := by dsimp [a, b]; omega
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hp0 : 0 < p := by
    dsimp [p]
    have h := Nat.mul_le_mul_right D hD
    have he : D^2 = 42*D + (D-42)*D := by
      rw [← add_mul, Nat.add_sub_of_le hD, pow_two]
    rw [he]
    omega
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hai : (a:ℤ) = 3*(D:ℤ)-5 := by
    dsimp [a]; push_cast [show 5 ≤ 3*D by omega]; ring
  have hbi : (b:ℤ) = 3*(D:ℤ)+1 := by simp [b]
  have hpi : (p:ℤ) = 3*(D:ℤ)^2-8*(D:ℤ)-5 := by
    have h₁ : 8*D ≤ 3*D^2 := by nlinarith [Nat.mul_le_mul_right D hD]
    have h₂ : 5 ≤ 3*D^2-8*D := by omega
    dsimp [p]
    push_cast [h₁, h₂]
    ring
  have hqi : (q:ℤ) = (D:ℤ)*(a:ℤ)*(b:ℤ) := by simp [q]
  have hDa : IsCoprime (D:ℤ) (a:ℤ) := by
    rw [hai, IsCoprime.mul_sub_right_right_iff, Int.isCoprime_iff_nat_coprime]
    change D.Coprime 5
    have hm := q64 k
    change D % 5 = 1 ∨ D % 5 = 2 at hm
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec]
    rcases hm with h | h <;> rw [h] <;> decide
  have hDb : IsCoprime (D:ℤ) (b:ℤ) := by
    rw [hbi, IsCoprime.mul_add_right_right_iff]
    exact isCoprime_one_right
  have hab : IsCoprime (a:ℤ) (b:ℤ) := by
    have h₆ : 6 ∣ D := q68 (by omega)
    obtain ⟨z, hz⟩ := h₆
    have hz' : (D:ℤ) = 6*(z:ℤ) := by exact_mod_cast hz
    have h : IsCoprime (a:ℤ) (6:ℤ) := by
      refine ⟨1, 1-3*(z:ℤ), ?_⟩
      rw [hai, hz']
      ring
    have he : (b:ℤ) = 6+(a:ℤ)*1 := by rw [hai, hbi]; ring
    exact he ▸ h.add_mul_left_right 1
  have hc : p.Coprime q := by
    have hh := q65 hDa hDb hab
    have hh' : (p:ℤ) = (a:ℤ)*(b:ℤ)-(D:ℤ)*((a:ℤ)+(b:ℤ)) := by
      rw [hai, hbi, hpi]; ring
    rw [← hh', ← hqi, Int.isCoprime_iff_nat_coprime] at hh
    simpa using hh
  have har : (a:ℝ) = 3*(D:ℝ)-5 := by exact_mod_cast hai
  have hbr : (b:ℝ) = 3*(D:ℝ)+1 := by exact_mod_cast hbi
  have hpr : (p:ℝ) = 3*(D:ℝ)^2-8*(D:ℝ)-5 := by exact_mod_cast hpi
  have hqr : (q:ℝ) = (D:ℝ)*(a:ℝ)*(b:ℝ) := by simp [q]
  have hprod : (p:ℝ) = (a:ℝ)*(b:ℝ)-(D:ℝ)*((a:ℝ)+(b:ℝ)) := by
    rw [har, hbr, hpr]; ring
  have hDr0 : (0:ℝ) < D := by linarith
  have har0 : (0:ℝ) < a := by exact_mod_cast ha0
  have hbr0 : (0:ℝ) < b := by exact_mod_cast hb0
  have hqr0 : (0:ℝ) < q := by exact_mod_cast hq0
  refine ⟨fun i => q13 k a b i, p, q, q48 ha hb hp0 hq0 hc ?_ ?_, ?_⟩
  · apply (div_le_div_iff₀ hqr0 hbr0).mpr
    rw [hqr, one_mul]
    apply mul_le_mul_of_nonneg_right _ hbr0.le
    rw [hpr, har]
    nlinarith
  · change 1/(a:ℝ) + 1/(b:ℝ) + (p:ℝ)/q = 1/(D:ℝ)
    rw [hqr, hprod]
    field_simp
    ring
  · change (8/3 : ℝ)*(D:ℝ)^2 < (p:ℝ)
    rw [hpr]
    nlinarith [mul_nonneg (show 0 ≤ (D:ℝ)-42 by linarith) hDr0.le]

private lemma q10 {d : ℕ → ℕ} (hd : ∀ j, 0 < d j) (hm : Monotone d)
    {k p q i B : ℕ} {c : ℝ} (hi : i < k+2) (hc : 0 < c)
    (he : qsum d (k+2) + (p:ℚ)/q = 1) (hr : (p:ℚ)/q ≤ 1/d (k+1))
    (hR : c ≤ 1-q1 (q3 d) i) (hB : ((k+3-i : ℕ):ℝ) ≤ c*B) :
    d i ≤ B := by
  let x := q3 d
  have htail : q1 x (k+2) ≤ q1 x i + ((k+2-i : ℕ):ℝ)*x i := by
    have hsum : q1 x (k+2) = q1 x i + ∑ j ∈ range (k+2-i), x (i+j) := by
      unfold q1
      conv_lhs => rw [← Nat.add_sub_of_le hi.le, sum_range_add]
    rw [hsum]
    have ht : (∑ j ∈ range (k+2-i), x (i+j)) ≤ ∑ j ∈ range (k+2-i), x i := by
      apply sum_le_sum
      intro j _
      exact q18 hd hm (by omega)
    simpa only [sum_const, card_range, nsmul_eq_mul] using add_le_add_right ht (q1 x i)
  have he' := congrArg (fun a : ℚ => (a : ℝ)) he
  push_cast at he'
  rw [q40] at he'
  have hr' : (p:ℝ)/q ≤ q3 d (k+1) := by
    simpa [q3] using (Rat.cast_le (K := ℝ)).mpr hr
  have hlast := q18 hd hm (show i ≤ k+1 by omega)
  have hcast : ((k+3-i : ℕ):ℝ) = ((k+2-i : ℕ):ℝ)+1 := by
    rw [show k+3-i=(k+2-i)+1 by omega, Nat.cast_add, Nat.cast_one]
  have hcd : c ≤ ((k+3-i : ℕ):ℝ)/(d i:ℝ) := by
    rw [hcast, add_div, ← q3, ← mul_one_div, ← q3]
    change c ≤ ((k+2-i : ℕ):ℝ)*x i + x i
    linarith
  have hdi : (0:ℝ) < d i := by exact_mod_cast hd i
  have hmul := ((le_div_iff₀ hdi).mp hcd).trans hB
  have hh : (d i : ℝ) ≤ (B : ℝ) := (mul_le_mul_iff_right₀ hc).mp hmul
  exact_mod_cast hh

private lemma q15 {d : ℕ → ℕ} {a i : ℕ} (ha : 0 < a) (h : a ≤ d i) :
    q3 d i ≤ 1/(a:ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast h)

private lemma q43 {d : ℕ → ℕ} (hd : ∀ i, 0 < d i)
    (h : q1 (q3 d) 1 < 1) : 2 ≤ d 0 := by
  by_contra! hn
  have he : d 0 = 1 := by have := hd 0; omega
  norm_num [q7, q3, he] at h

private def q34 (a b c : ℕ) : ℚ :=
  1 - (1/(a:ℚ)+1/(b:ℚ)+1/(c:ℚ))

private def q20 (a b c e : ℕ) : ℚ :=
  1 - (1/(a:ℚ)+1/(b:ℚ)+1/(c:ℚ)+1/(e:ℚ))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma q76 : ∀ (a : Fin 5) (b c : Fin 7),
    3 ≤ a.val → a.val ≤ b.val → b.val ≤ c.val →
    0 < q34 a b c → q34 a b c ≤ 1/(c.val:ℚ) →
    (q34 a b c).num < 5 := by
  decide +kernel

private def q53 (a b c e : ℕ) : ℕ := a*b*c*e

private def q66 (a b c e : ℕ) : ℕ := b*c*e+a*c*e+a*b*e+a*b*c

private def q63 (a b c e : ℕ) : Bool :=
  if 2 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ e ∧ (a ≠ 2 ∨ b ≠ 3) then
    let D := q53 a b c e
    let N := D-q66 a b c e
    if 0 < N ∧ N*e ≤ D then decide (N / D.gcd N < 59) else true
  else true

private def q83 (a b : ℕ) : Bool :=
  (List.range 13).all fun c => (List.range 41).all (q63 a b c)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private lemma q78 (a : Fin 6) (b : Fin 9) : q83 a b = true := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private lemma q77 (a : Fin 6) (b : Fin 9) (c : Fin 13) (e : Fin 41)
    (h₀ : 2 ≤ a.val) (h₁ : a.val ≤ b.val) (h₂ : b.val ≤ c.val)
    (h₃ : c.val ≤ e.val) (hb : a.val ≠ 2 ∨ b.val ≠ 3)
    (hr : 0 < q20 a b c e) (hs : q20 a b c e ≤ 1/(e.val:ℚ)) :
    (q20 a b c e).num < 59 := by
  let D := q53 a b c e
  let S := q66 a b c e
  let N := D-S
  have ha : (0:ℚ) < (a.val:ℚ) := by exact_mod_cast (show 0 < a.val by omega)
  have hb₀ : (0:ℚ) < (b.val:ℚ) := by exact_mod_cast (show 0 < b.val by omega)
  have hc : (0:ℚ) < (c.val:ℚ) := by exact_mod_cast (show 0 < c.val by omega)
  have he : (0:ℚ) < (e.val:ℚ) := by exact_mod_cast (show 0 < e.val by omega)
  have hD : 0 < D := by
    dsimp [D, q53]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hDq : (0:ℚ) < D := Nat.cast_pos.mpr hD
  have hrem : q20 a b c e = ((D:ℚ)-(S:ℚ))/(D:ℚ) := by
    simp only [q20, D, S, q53, q66, Nat.cast_add, Nat.cast_mul]
    field_simp
  have hsD : S < D := by
    rw [hrem] at hr
    have h := (lt_div_iff₀ hDq).mp hr
    have hh : (S:ℚ) < D := by linarith
    exact_mod_cast hh
  have hrem' : q20 a b c e = (N:ℚ)/D := by
    rw [hrem]
    simp [N, Nat.cast_sub hsD.le]
  have hN : 0 < N := Nat.sub_pos_of_lt hsD
  have hNe : N*e.val ≤ D := by
    rw [hrem'] at hs
    have h := (div_le_div_iff₀ hDq he).mp hs
    have hh : (N:ℚ)*(e.val:ℚ) ≤ D := by simpa using h
    exact_mod_cast hh
  have hbool := List.all_eq_true.mp (q78 a b) c.val (List.mem_range.mpr c.isLt)
  have hbool' := List.all_eq_true.mp hbool e.val (List.mem_range.mpr e.isLt)
  have hn : N / D.gcd N < 59 := by
    simp only [q63, h₀, h₁, h₂, h₃, hb, and_self, if_true] at hbool'
    change (if 0 < N ∧ N*e.val ≤ D then decide (N / D.gcd N < 59) else true) = true at hbool'
    simpa [hN, hNe] using hbool'
  rw [hrem']
  have hnum : ((N:ℚ)/(D:ℚ)).num = ((N / D.gcd N : ℕ):ℤ) := by
    rw [show (N:ℚ)/(D:ℚ) = Rat.divInt (N:ℤ) (D:ℤ) by simp [Rat.divInt_eq_div],
      Rat.divInt_ofNat, Rat.num_mkRat, if_neg hD.ne']
    simp
  rw [hnum]
  exact_mod_cast hn

private lemma q74 {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (he : qsum d (1+2) + (p:ℚ)/q = 1) (hr : (p:ℚ)/q ≤ 1/d (1+1))
    (hbad : ∃ i < 1, d i ≠ sylvester i) :
    p < 5 := by
  have hd0 := q43 hd (q38 hd hp hq he (j := 1) (by decide))
  have hd0' : 3 ≤ d 0 := by
    obtain ⟨i, hi, hb⟩ := hbad
    have h : i = 0 := by omega
    subst i
    change d 0 ≠ 2 at hb
    omega
  have ht (i : ℕ) : q3 d i ≤ 1/3 :=
    q15 (by decide : 0 < 3) (hd0'.trans (hm (Nat.zero_le i)))
  have h0 : d 0 ≤ 4 := q10 hd hm (i := 0) (c := 1)
    (by decide) (by norm_num) he hr (by simp) (by norm_num)
  have h1 : d 1 ≤ 6 := q10 hd hm (i := 1) (c := 1/2)
    (by decide) (by norm_num) he hr (by rw [q7]; simp only [q31]; linarith [ht 0]) (by norm_num)
  have h2 : d 2 ≤ 6 := q10 hd hm (i := 2) (c := 1/3)
    (by decide) (by norm_num) he hr
    (by rw [q7, q7]; simp only [q31]; linarith [ht 0, ht 1])
    (by norm_num)
  have hrem : q34 (d 0) (d 1) (d 2) = (p:ℚ)/q := by
    simp only [qsum, sum_range_succ, range_zero, sum_empty, zero_add] at he
    unfold q34
    linarith
  have h := q76 ⟨d 0, by omega⟩ ⟨d 1, by omega⟩ ⟨d 2, by omega⟩
    hd0' (hm (by decide)) (hm (by decide))
    (by rw [hrem]; positivity) (by rw [hrem]; exact hr)
  change (q34 (d 0) (d 1) (d 2)).num < 5 at h
  rw [hrem, q42 hq hc] at h
  exact_mod_cast h

private lemma q75 {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (he : qsum d (2+2) + (p:ℚ)/q = 1) (hr : (p:ℚ)/q ≤ 1/d (2+1))
    (hbad : ∃ i < 2, d i ≠ sylvester i) :
    p < 59 := by
  have ht (i : ℕ) (hi : i ≤ 4) : q1 (q3 d) i < 1 :=
    q38 hd hp hq he hi
  have hd0 := q43 hd (ht 1 (by decide))
  have hd01 : d 0 ≠ 2 ∨ d 1 ≠ 3 := by
    by_contra! hh
    obtain ⟨i, hi, hb⟩ := hbad
    interval_cases i
    · exact hb hh.1
    · exact hb hh.2
  have h0 : d 0 ≤ 5 := q10 hd hm (i := 0) (c := 1)
    (by decide) (by norm_num) he hr (by simp) (by norm_num)
  have h1 : d 1 ≤ 8 := q10 hd hm (i := 1) (c := 1/2)
    (by decide) (by norm_num) he hr
    (by rw [q7]; simp only [q31]; linarith [q15 (by decide : 0 < 2) hd0])
    (by norm_num)
  have hR : 1/4 ≤ 1-q1 (q3 d) 2 ∧ 1/20 ≤ 1-q1 (q3 d) 3 := by
    by_cases hfirst : d 0 = 2
    · have hsecond : 4 ≤ d 1 := by
        have hbad' : d 1 ≠ sylvester 1 := hd01.resolve_left (not_not_intro hfirst)
        exact q47 hd (fun i hi => by
          have : i=0 := by omega
          subst i; exact hfirst) hbad' (ht 2 (by decide))
      have hthird : 5 ≤ d 2 := by
        by_contra! hf
        have h' : d 1 = 4 ∧ d 2 = 4 := by have := hm (show 1 ≤ 2 by decide); omega
        have hu := ht 3 (by decide)
        norm_num [q7, q3, hfirst, h'.1, h'.2] at hu
      have ha : q3 d 0 = 1/2 := by norm_num [q3, hfirst]
      have hb := q15 (by decide : 0 < 4) hsecond
      have hc := q15 (by decide : 0 < 5) hthird
      constructor <;> simp only [q7, q31, zero_add] <;> norm_num at * <;> linarith
    · have hfirst' : 3 ≤ d 0 := by omega
      have hthird : 4 ≤ d 2 := by
        by_contra! hf
        have h' : d 0 = 3 ∧ d 1 = 3 ∧ d 2 = 3 := by
          have := hm (show 0 ≤ 1 by decide)
          have := hm (show 1 ≤ 2 by decide)
          omega
        have hu := ht 3 (by decide)
        norm_num [q7, q3, h'.1, h'.2.1, h'.2.2] at hu
      have ha := q15 (by decide : 0 < 3) hfirst'
      have hb := q15 (by decide : 0 < 3) (hfirst'.trans (hm (show 0 ≤ 1 by decide)))
      have hc := q15 (by decide : 0 < 4) hthird
      constructor <;> simp only [q7, q31, zero_add] <;> norm_num at * <;> linarith
  have h2 : d 2 ≤ 12 := q10 hd hm (i := 2) (c := 1/4)
    (by decide) (by norm_num) he hr hR.1 (by norm_num)
  have h3 : d 3 ≤ 40 := q10 hd hm (i := 3) (c := 1/20)
    (by decide) (by norm_num) he hr hR.2 (by norm_num)
  have hrem : q20 (d 0) (d 1) (d 2) (d 3) = (p:ℚ)/q := by
    simp only [qsum, sum_range_succ, range_zero, sum_empty, zero_add] at he
    unfold q20
    linarith
  have h := q77 ⟨d 0, by omega⟩ ⟨d 1, by omega⟩ ⟨d 2, by omega⟩ ⟨d 3, by omega⟩
    hd0 (hm (by decide)) (hm (by decide)) (hm (by decide)) hd01
    (by rw [hrem]; positivity) (by rw [hrem]; exact hr)
  change (q20 (d 0) (d 1) (d 2) (d 3)).num < 59 at h
  rw [hrem, q42 hq hc] at h
  exact_mod_cast h

private lemma solve {k : ℕ} (hk : 1 ≤ k) (x : Fin (k+2) → ℕ) (p q : ℕ)
    (hx : IsExpansion (k+3) x p q)
    (hmax : ∀ (y : Fin (k+2) → ℕ) (p' q' : ℕ), IsExpansion (k+3) y p' q' → p' ≤ p)
    (i : Fin (k+2)) (hi : i.val < k) : x i = sylvester i.val := by
  obtain ⟨hpos, hmono, hp, hq, hc, hlast, hsum⟩ := hx
  let d (j : ℕ) := x ⟨min j (k+1), by have := min_le_right j (k+1); omega⟩
  have hd : ∀ j, 0 < d j := fun j => hpos _
  have hm : Monotone d := fun _ _ h => hmono (min_le_min_right (k+1) h)
  have hdx (j : Fin (k+2)) : d j = x j := by
    unfold d
    congr 1
    apply Fin.ext
    exact min_eq_left (by have := j.isLt; omega)
  have he : qsum d (k+2) + (p:ℚ)/q = 1 := by
    unfold qsum
    rw [← Fin.sum_univ_eq_sum_range (fun j => (1:ℚ)/d j)]
    convert hsum using 2
    exact Finset.sum_congr rfl fun j _ => congrArg (fun z : ℕ => (1:ℚ)/z) (hdx j)
  have hr : (p:ℚ)/q ≤ 1/d (k+1) := by
    have h := hlast ⟨k+1, by omega⟩
    simpa [d] using h
  by_contra h
  have hbad : ∃ j < k, d j ≠ sylvester j := ⟨i, hi, by simpa only [hdx] using h⟩
  by_cases hk3 : 3 ≤ k
  · have hu := q80 hd hm hk3 hp hq hc he hr hbad
    obtain ⟨y, p', q', hy, hp'⟩ := q52 hk3
    have hle : (p':ℝ) ≤ p := by exact_mod_cast hmax y p' q' hy
    linarith
  · by_cases hk1 : k = 1
    · subst k
      have hu := q74 hd hm hp hq hc he hr hbad
      have hy := q48 (k := 1) (a := 3) (b := 11) (p := 5) (q := 66)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num [q4, q2])
      exact (not_le_of_gt hu) (hmax _ _ _ hy)
    · have hk2 : k = 2 := by omega
      subst k
      have hu := q75 hd hm hp hq hc he hr hbad
      have hy := q48 (k := 2) (a := 11) (b := 25) (p := 59) (q := 1650)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num [q4, q2])
      exact (not_le_of_gt hu) (hmax _ _ _ hy)

end Proof_S_oeis_a091457

theorem OMA.solution : type_of% @OMA.S_oeis_a091457.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k+3 := ⟨n-3, by omega⟩
  exact Proof_S_oeis_a091457.solve (by omega)
