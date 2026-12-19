import OMAReductions.R_arxiv_2010_01390_R1
import Mathlib

/-!
For AND, products of noisy parent bits expand as nonnegative combinations of
conjunctions, giving uniform contraction of the conjunction moment differences.
A coupling turns the single-q4 bounds into total variation bounds and also
handles unary gates. For XOR, translation by the noiseless q77 exchanges the
two laws, with cancellation producing a strict contraction at powers of two.
-/

open Filter Topology
open OMA.S_arxiv_2010_01390

namespace GridH1

noncomputable section

private abbrev q0 (k : ℕ) := Fin (k + 1) → Bool
private abbrev q1 := Bool → Bool → Bool

private def q2 (k : ℕ) (j : Fin (k + 2)) : Fin (k + 1) :=
  ⟨j.val - 1, by omega⟩

private def q3 (k : ℕ) (j : Fin (k + 2)) : Fin (k + 1) :=
  ⟨min j.val k, by omega⟩

private def q4 (δ : ℝ) (f : q1) (k : ℕ) (x : q0 k) (j : Fin (k + 2)) (b : Bool) : ℝ :=
  if j.val = 0 then p1 δ id (x 0) b
  else if j.val = k + 1 then p1 δ id (x (Fin.last k)) b
  else p2 δ f (x (q2 k j)) (x (q3 k j)) b

private lemma q5 (δ : ℝ) (f : q1) (k : ℕ) (x : q0 k) (y : q0 (k + 1)) :
    OMA.S_arxiv_2010_01390.trans δ id f k x y = ∏ j, q4 δ f k x j (y j) := by
  unfold OMA.S_arxiv_2010_01390.trans
  apply Finset.prod_congr rfl
  intro j _
  unfold q4
  split_ifs with h0 h1
  · rfl
  · rfl
  · have hr : min j.val k = j.val := min_eq_left (by omega)
    simp [q2, q3, hr]

-- The finite-kernel normalization and nonnegativity arguments also appear in arxiv-2010.01390.
private lemma q6 (δ : ℝ) (u : Bool → Bool) (a : Bool) :
    ∑ y : Bool, p1 δ u a y = 1 := by
  unfold p1
  rw [Finset.sum_comm]
  simp [w]

private lemma q7 (δ : ℝ) (f : q1) (a c : Bool) :
    ∑ y : Bool, p2 δ f a c y = 1 := by
  unfold p2
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Bool)) (t := Finset.univ)
    (f := fun y z₂ => w δ _ * w δ z₂ * (if f (a ^^ _) (c ^^ z₂) = y then 1 else 0))]
  simp [w]
  ring

private lemma q8 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (u : Bool → Bool) (a b : Bool) :
    0 ≤ p1 δ u a b := by
  have hw (z : Bool) : 0 ≤ w δ z := by cases z <;> simp [w] <;> linarith
  unfold p1
  exact Finset.sum_nonneg fun z _ => mul_nonneg (hw z) (by split_ifs <;> norm_num)

private lemma q9 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : q1) (a c b : Bool) :
    0 ≤ p2 δ f a c b := by
  have hw (z : Bool) : 0 ≤ w δ z := by cases z <;> simp [w] <;> linarith
  unfold p2
  exact Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ =>
    mul_nonneg (mul_nonneg (hw z) (hw z')) (by split_ifs <;> norm_num)

private lemma q10 (δ : ℝ) (f : q1) (k : ℕ) (x : q0 k) (j : Fin (k + 2)) :
    ∑ b : Bool, q4 δ f k x j b = 1 := by
  unfold q4
  by_cases hj : j.val = 0
  · simp only [if_pos hj, q6]
  · by_cases hj' : j.val = k + 1
    · simp only [if_neg hj, if_pos hj', q6]
    · simp only [if_neg hj, if_neg hj', q7]

private lemma q11 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : q1)
    (k : ℕ) (x : q0 k) (j : Fin (k + 2)) (b : Bool) : 0 ≤ q4 δ f k x j b := by
  unfold q4
  split_ifs
  · exact q8 h0 h1 _ _ _
  · exact q8 h0 h1 _ _ _
  · exact q9 h0 h1 _ _ _ _

private lemma q12 (δ : ℝ) (f : q1) (k : ℕ) (x : q0 k) (j : Fin (k + 2)) :
    q4 δ f k x j false = 1 - q4 δ f k x j true := by
  have h := q10 δ f k x j
  rw [Fintype.sum_bool] at h
  linarith

private lemma q13 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : q1)
    (k : ℕ) (x : q0 k) (j : Fin (k + 2)) : q4 δ f k x j true ≤ 1 := by
  linarith [q12 δ f k x j, q11 h0 h1 f k x j false]

private lemma q14 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : q1)
    (k : ℕ) (x : q0 k) (y : q0 (k + 1)) : 0 ≤ OMA.S_arxiv_2010_01390.trans δ id f k x y := by
  rw [q5]
  exact Finset.prod_nonneg fun j _ => q11 h0 h1 _ _ _ _ _

private lemma q15 (δ : ℝ) (f : q1) (k : ℕ) (x : q0 k) :
    ∑ y : q0 (k + 1), OMA.S_arxiv_2010_01390.trans δ id f k x y = 1 := by
  simp_rw [q5]
  rw [← Fintype.prod_sum]
  simp only [q10, Finset.prod_const_one]

private lemma q16 (δ : ℝ) (f : q1) (b : Bool) (k : ℕ) :
    ∑ x : q0 k, law δ id f k b x = 1 := by
  classical
  induction k with
  | zero =>
    simp only [law]
    rw [Finset.sum_eq_single (fun _ => b)]
    · simp
    · intro x _ hx
      have hb : x 0 ≠ b := fun he => hx (funext fun i => by fin_cases i; exact he)
      simp [hb]
    · simp
  | succ k ih =>
    simp only [law]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, q15, mul_one]
    exact ih

private lemma q17 (δ : ℝ) (f : q1) (k : ℕ) : 0 ≤ tv δ id f k :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private def q18 (δ : ℝ) (f : q1) (k : ℕ) (x : q0 k) : ℝ :=
  law δ id f k true x - law δ id f k false x

private lemma q19 (δ : ℝ) (f : q1) (k : ℕ) (y : q0 (k + 1)) :
    q18 δ f (k + 1) y =
      ∑ x : q0 k, q18 δ f k x * OMA.S_arxiv_2010_01390.trans δ id f k x y := by
  simp only [q18, law, ← Finset.sum_sub_distrib, sub_mul]

private lemma q20 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : q1) (k : ℕ) :
    tv δ id f (k + 1) ≤ tv δ id f k := by
  change (1 / 2) * (∑ y, |q18 δ f (k + 1) y|) ≤ (1 / 2) * (∑ x, |q18 δ f k x|)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp_rw [q19]
  calc
    _ ≤ ∑ y : q0 (k + 1), ∑ x : q0 k,
        |q18 δ f k x| * OMA.S_arxiv_2010_01390.trans δ id f k x y := by
      apply Finset.sum_le_sum
      intro y _
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      simp_rw [abs_mul, abs_of_nonneg (q14 h0 h1 f k _ y)]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, q15, mul_one]

private def q21 {α : Type*} [DecidableEq α] (a b : α) : ℝ :=
  if a = b then 0 else 1

private def q22 (p q : ℝ) (a b : Bool) : ℝ :=
  match a, b with
  | true, true => min p q
  | true, false => max (p - q) 0
  | false, true => max (q - p) 0
  | false, false => 1 - max p q

private lemma q23 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : p ≤ 1) (hq' : q ≤ 1) (a b : Bool) : 0 ≤ q22 p q a b := by
  cases a <;> cases b <;> simp [q22, hp, hq, hp', hq']

private lemma q24 (p q : ℝ) (a b : Bool) : q22 p q a b = q22 q p b a := by
  cases a <;> cases b <;> simp [q22, min_comm, max_comm]

private lemma q25 (p q : ℝ) (a : Bool) :
    ∑ b : Bool, q22 p q a b = if a then p else 1 - p := by
  rcases le_total p q with h | h <;> cases a <;> simp [q22, h]

private lemma q26 (p q : ℝ) :
    ∑ a : Bool, ∑ b : Bool, q22 p q a b * q21 a b = |p - q| := by
  rcases le_total p q with h | h
  · have h' : p - q ≤ 0 := sub_nonpos.mpr h
    have h'' : 0 ≤ q - p := sub_nonneg.mpr h
    simp [q22, q21, max_eq_right h', max_eq_left h'', abs_of_nonpos h']
  · have h' : 0 ≤ p - q := sub_nonneg.mpr h
    have h'' : q - p ≤ 0 := sub_nonpos.mpr h
    simp [q22, q21, max_eq_left h', max_eq_right h'', abs_of_nonneg h']

private def q27 (δ : ℝ) (f : q1) (k : ℕ)
    (x x' : q0 k) (y y' : q0 (k + 1)) : ℝ :=
  ∏ j, q22 (q4 δ f k x j true) (q4 δ f k x' j true) (y j) (y' j)

private lemma q28 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : q1) (k : ℕ)
    (x x' : q0 k) (y y' : q0 (k + 1)) : 0 ≤ q27 δ f k x x' y y' := by
  apply Finset.prod_nonneg
  intro j _
  exact q23 (q11 h0 h1 _ _ _ _ _) (q11 h0 h1 _ _ _ _ _)
    (q13 h0 h1 _ _ _ _) (q13 h0 h1 _ _ _ _) _ _

private lemma q29 (δ : ℝ) (f : q1) (k : ℕ)
    (x x' : q0 k) (y : q0 (k + 1)) :
    ∑ y' : q0 (k + 1), q27 δ f k x x' y y' =
      OMA.S_arxiv_2010_01390.trans δ id f k x y := by
  unfold q27
  rw [← Fintype.prod_sum, q5]
  apply Finset.prod_congr rfl
  intro j _
  rw [q25]
  cases hy : y j
  · exact (q12 δ f k x j).symm
  · rfl

private lemma q30 (δ : ℝ) (f : q1) (k : ℕ)
    (x x' : q0 k) (y' : q0 (k + 1)) :
    ∑ y : q0 (k + 1), q27 δ f k x x' y y' =
      OMA.S_arxiv_2010_01390.trans δ id f k x' y' := by
  have he (y : q0 (k + 1)) : q27 δ f k x x' y y' = q27 δ f k x' x y' y := by
    unfold q27
    exact Finset.prod_congr rfl fun j _ => q24 _ _ _ _
  simp_rw [he]
  exact q29 δ f k x' x y'

private def q31 (δ : ℝ) (f : q1) : (k : ℕ) → q0 k → q0 k → ℝ
  | 0, x, x' => law δ id f 0 true x * law δ id f 0 false x'
  | k + 1, y, y' => ∑ x : q0 k, ∑ x' : q0 k, q31 δ f k x x' * q27 δ f k x x' y y'

private lemma q32 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : q1) :
    ∀ (k : ℕ) (x x' : q0 k), 0 ≤ q31 δ f k x x'
  | 0, x, x' => by
    simp only [q31, law]
    exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  | k + 1, y, y' => by
    simp only [q31]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ =>
      mul_nonneg (q32 h0 h1 f k x x') (q28 h0 h1 f k x x' y y')

private lemma q33 (δ : ℝ) (f : q1) :
    ∀ (k : ℕ) (x : q0 k), ∑ x' : q0 k, q31 δ f k x x' = law δ id f k true x
  | 0, x => by simp only [q31, ← Finset.mul_sum, q16, mul_one]
  | k + 1, y => by
    simp only [q31, law]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, q29, ← Finset.sum_mul, q33 δ f k x]

private lemma q34 (δ : ℝ) (f : q1) :
    ∀ (k : ℕ) (x' : q0 k), ∑ x : q0 k, q31 δ f k x x' = law δ id f k false x'
  | 0, x' => by simp only [q31, ← Finset.sum_mul, q16, one_mul]
  | k + 1, y' => by
    simp only [q31, law]
    rw [Finset.sum_comm]
    have h (x : q0 k) :
        (∑ y : q0 (k + 1), ∑ x' : q0 k, q31 δ f k x x' * q27 δ f k x x' y y') =
          ∑ x' : q0 k, q31 δ f k x x' * OMA.S_arxiv_2010_01390.trans δ id f k x' y' := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, q30]
    simp_rw [h]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, q34 δ f k]

private def q35 (δ : ℝ) (f : q1) (k : ℕ) (g : q0 k → q0 k → ℝ) : ℝ :=
  ∑ x : q0 k, ∑ x' : q0 k, q31 δ f k x x' * g x x'

private lemma q36 (δ : ℝ) (f : q1) (k : ℕ) (g : q0 k → ℝ) :
    q35 δ f k (fun x _ => g x) = ∑ x, law δ id f k true x * g x := by
  simp_rw [q35, ← Finset.sum_mul, q33]

private lemma q37 (δ : ℝ) (f : q1) (k : ℕ) (g : q0 k → ℝ) :
    q35 δ f k (fun _ x' => g x') = ∑ x', law δ id f k false x' * g x' := by
  unfold q35
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, q34]

private lemma q38 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : q1) (k : ℕ)
    {g g' : q0 k → q0 k → ℝ} (h : ∀ x x', g x x' ≤ g' x x') :
    q35 δ f k g ≤ q35 δ f k g' :=
  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ =>
    mul_le_mul_of_nonneg_left (h x x') (q32 h0 h1 f k x x')

private lemma q39 {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → Bool → Bool → ℝ) :
    (∑ y : ι → Bool, ∑ y' : ι → Bool, ∏ i, g i (y i) (y' i)) =
      ∏ i, ∑ a : Bool, ∑ b : Bool, g i a b := by
  have h (y : ι → Bool) :
      (∑ y' : ι → Bool, ∏ i, g i (y i) (y' i)) = ∏ i, ∑ b : Bool, g i (y i) b :=
    (Fintype.prod_sum (fun i b => g i (y i) b)).symm
  simp_rw [h]
  exact (Fintype.prod_sum (fun i a => ∑ b : Bool, g i a b)).symm

private lemma q40 (p q : ℝ) : ∑ a : Bool, ∑ b : Bool, q22 p q a b = 1 := by
  simp_rw [q25]
  simp

private lemma q41 (δ : ℝ) (f : q1) (k : ℕ) (x x' : q0 k) (j : Fin (k + 2)) :
    (∑ y : q0 (k + 1), ∑ y' : q0 (k + 1), q27 δ f k x x' y y' * q21 (y j) (y' j)) =
      |q4 δ f k x j true - q4 δ f k x' j true| := by
  let g (i : Fin (k + 2)) (a b : Bool) := q22 (q4 δ f k x i true) (q4 δ f k x' i true) a b
  let g' (i : Fin (k + 2)) (a b : Bool) := g i a b * (if i = j then q21 a b else 1)
  have he (y y' : q0 (k + 1)) :
      q27 δ f k x x' y y' * q21 (y j) (y' j) = ∏ i, g' i (y i) (y' i) := by
    unfold q27 g'
    rw [Finset.prod_mul_distrib]
    congr 1
    symm
    exact Finset.prod_ite_eq_of_mem' _ _ (fun i => q21 (y i) (y' i)) (Finset.mem_univ j)
  have hs (i : Fin (k + 2)) :
      (∑ a : Bool, ∑ b : Bool, g' i a b) =
        if i = j then |q4 δ f k x j true - q4 δ f k x' j true| else 1 := by
    by_cases hi : i = j
    · subst i
      simpa only [g', g, if_true] using
        q26 (q4 δ f k x j true) (q4 δ f k x' j true)
    · simpa only [g', g, if_neg hi, mul_one] using
        q40 (q4 δ f k x i true) (q4 δ f k x' i true)
  simp_rw [he, q39, hs]
  exact Finset.prod_ite_eq_of_mem' _ _ (fun _ => _) (Finset.mem_univ j)

private def q42 (δ : ℝ) (f : q1) (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  q35 δ f k (fun x x' => q21 (x j) (x' j))

private lemma q43 (δ : ℝ) (f : q1) (k : ℕ) (j : Fin (k + 2)) :
    q42 δ f (k + 1) j =
      q35 δ f k (fun x x' => |q4 δ f k x j true - q4 δ f k x' j true|) := by
  have h (y y' : q0 (k + 1)) :
      q31 δ f (k + 1) y y' * q21 (y j) (y' j) =
        ∑ x : q0 k, ∑ x' : q0 k,
          q31 δ f k x x' * (q27 δ f k x x' y y' * q21 (y j) (y' j)) := by
    simp only [q31, Finset.sum_mul, mul_assoc]
  unfold q42 q35
  simp_rw [h]
  calc
    _ = ∑ yy : q0 (k + 1) × q0 (k + 1), ∑ xx : q0 k × q0 k,
        q31 δ f k xx.1 xx.2 * (q27 δ f k xx.1 xx.2 yy.1 yy.2 * q21 (yy.1 j) (yy.2 j)) := by
      simp only [Fintype.sum_prod_type]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, q41]

private lemma q44 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : q1) (k : ℕ) :
    tv δ id f k ≤ ∑ j : Fin (k + 1), q42 δ f k j := by
  classical
  let J := q31 δ f k
  have hn := q32 h0 h1 f k
  have hs (x : q0 k) : q18 δ f k x = ∑ x' : q0 k, (J x x' - J x' x) := by
    simp only [Finset.sum_sub_distrib, J, q33, q34, q18]
  have hsym (x x' : q0 k) : q21 x' x = q21 x x' := by simp [q21, eq_comm]
  have hd (x x' : q0 k) : q21 x x' ≤ ∑ j : Fin (k + 1), q21 (x j) (x' j) := by
    by_cases h : x = x'
    · simp [h, q21]
    · have h' : ∃ j, x j ≠ x' j := by
        by_contra! h'
        exact h (funext h')
      obtain ⟨j, hj⟩ := h'
      simpa only [q21, if_neg h, if_neg hj] using
        Finset.single_le_sum (f := fun i : Fin (k + 1) => q21 (x i) (x' i))
          (fun i _ => by unfold q21; split_ifs <;> norm_num) (Finset.mem_univ j)
  calc
    tv δ id f k = (1 / 2) * ∑ x : q0 k, |∑ x' : q0 k, (J x x' - J x' x)| := by
      change (1 / 2) * (∑ x, |q18 δ f k x|) = _
      simp_rw [hs]
    _ ≤ (1 / 2) * ∑ x : q0 k, ∑ x' : q0 k, (J x x' + J x' x) * q21 x x' := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro x _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x' _ => ?_)
      by_cases h : x = x'
      · subst x'
        simp [q21]
      · simp only [q21, if_neg h, mul_one]
        rw [abs_le]
        constructor <;> linarith [hn x x', hn x' x]
    _ = q35 δ f k q21 := by
      have he :
          (∑ x : q0 k, ∑ x' : q0 k, J x' x * q21 x x') =
            ∑ x : q0 k, ∑ x' : q0 k, J x x' * q21 x x' := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun x' _ => by rw [hsym x x']
      simp only [q35, add_mul, Finset.sum_add_distrib, he, J]
      ring
    _ ≤ q35 δ f k (fun x x' => ∑ j : Fin (k + 1), q21 (x j) (x' j)) :=
      q38 h0 h1 f k hd
    _ = ∑ xx : q0 k × q0 k, ∑ j : Fin (k + 1), q31 δ f k xx.1 xx.2 * q21 (xx.1 j) (xx.2 j) := by
      simp only [q35, Fintype.sum_prod_type, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [q42, q35, Fintype.sum_prod_type]

private lemma q45 {δ r : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : q1)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ k j, q42 δ f k j ≤ r ^ k) : Tendsto (tv δ id f) atTop (𝓝 0) := by
  have hb (k : ℕ) : tv δ id f k ≤ ((k : ℝ) + 1) * r ^ k := by
    refine (q44 h0 h1 f k).trans ?_
    simpa using Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (k + 1)))) => h k j
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (q17 δ f) hb
  simpa only [add_mul, pow_one, one_mul, add_zero] using
    ht.add (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)

private lemma q46 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : q1) (j : Fin 1) :
    q42 δ f 0 j ≤ 1 := by
  calc
    q42 δ f 0 j ≤ q35 δ f 0 (fun _ _ => 1) := by
      apply q38 h0 h1
      intro x x'
      unfold q21
      split_ifs <;> norm_num
    _ = _ := by
      rw [q36 δ f 0 (fun _ => 1)]
      simp only [mul_one, q16]

private lemma q47 (δ : ℝ) (u : Bool → Bool) (a c b : Bool) :
    p2 δ (fun a _ => u a) a c b = p1 δ u a b := by
  have hw : (∑ z : Bool, w δ z) = 1 := by simp [w]
  unfold p2 p1
  apply Finset.sum_congr rfl
  intro z _
  calc
    _ = (w δ z * (if u (a ^^ z) = b then (1 : ℝ) else 0)) * ∑ z' : Bool, w δ z' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z' _ => by ac_rfl
    _ = _ := by rw [hw, mul_one]

private lemma q48 {δ : ℝ} (h1 : δ ≤ 1 / 2) (u : Bool → Bool) (a a' : Bool) :
    |p1 δ u a true - p1 δ u a' true| ≤ (1 - 2 * δ) * q21 a a' := by
  cases a <;> cases a' <;> cases hu : u false <;> cases hv : u true <;>
    simp [p1, w, q21, hu, hv, abs_le] <;> first | linarith | (constructor <;> linarith)

private lemma q49 {δ : ℝ} (h1 : δ ≤ 1 / 2) (u : Bool → Bool) (k : ℕ)
    (j : Fin (k + 2)) :
    ∃ i : Fin (k + 1), ∀ x x' : q0 k,
      |q4 δ (fun a _ => u a) k x j true - q4 δ (fun a _ => u a) k x' j true| ≤
        (1 - 2 * δ) * q21 (x i) (x' i) := by
  by_cases hj : j.val = 0
  · exact ⟨0, fun x x' => by
      simpa only [q4, if_pos hj] using q48 h1 id (x 0) (x' 0)⟩
  by_cases hj' : j.val = k + 1
  · exact ⟨Fin.last k, fun x x' => by
      simpa only [q4, if_neg hj, if_pos hj'] using q48 h1 id (x (Fin.last k)) (x' (Fin.last k))⟩
  exact ⟨q2 k j, fun x x' => by
    simpa only [q4, if_neg hj, if_neg hj', q47] using
      q48 h1 u (x (q2 k j)) (x' (q2 k j))⟩

private lemma q50 (δ : ℝ) (f : q1) (k : ℕ) (r : ℝ)
    (g : q0 k → q0 k → ℝ) :
    q35 δ f k (fun x x' => r * g x x') = r * q35 δ f k g := by
  simp only [q35, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ac_rfl

private lemma q51 {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (u : Bool → Bool) :
    Tendsto (tv δ id (fun a _ => u a)) atTop (𝓝 0) := by
  let f : q1 := fun a _ => u a
  let r : ℝ := 1 - 2 * δ
  have hδ : δ ≤ 1 := by linarith
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  apply q45 h0.le hδ f hr0 hr1
  intro k
  induction k with
  | zero =>
    intro j
    simpa only [pow_zero] using q46 h0.le hδ f j
  | succ k ih =>
    intro j
    obtain ⟨i, hi⟩ := q49 h1.le u k j
    calc
      q42 δ f (k + 1) j ≤ q35 δ f k (fun x x' => r * q21 (x i) (x' i)) := by
        rw [q43]
        exact q38 h0.le hδ f k hi
      _ = r * q42 δ f k i := q50 δ f k _ _
      _ ≤ r * r ^ k := mul_le_mul_of_nonneg_left (ih i) hr0
      _ = r ^ (k + 1) := by rw [pow_succ, mul_comm]

private def q52 (b : Bool) : ℝ := if b then 1 else 0

private lemma q53 (b : Bool) : 0 ≤ q52 b := by cases b <;> norm_num [q52]

private lemma q54 (b : Bool) : q52 b ≤ 1 := by cases b <;> norm_num [q52]

private def q55 (δ : ℝ) (b : Bool) : ℝ := δ + (1 - 2 * δ) * q52 b

private lemma q56 (δ : ℝ) (a : Bool) : p1 δ id a true = q55 δ a := by
  cases a <;> simp [p1, w, q55, q52]
  ring

private lemma q57 (δ : ℝ) (a c : Bool) :
    p2 δ (· && ·) a c true = q55 δ a * q55 δ c := by
  cases a <;> cases c <;> simp [p2, w, q55, q52] <;> ring_nf <;> simp

private def q58 (k : ℕ) (j : Fin (k + 2)) : List (Fin (k + 1)) :=
  if j.val = 0 then [0] else if j.val = k + 1 then [Fin.last k] else [q2 k j, q3 k j]

private lemma q59 (k : ℕ) (j : Fin (k + 2)) : q58 k j ≠ [] := by
  unfold q58
  split_ifs <;> simp

private lemma q60 (δ : ℝ) (k : ℕ) (x : q0 k) (j : Fin (k + 2)) :
    q4 δ (· && ·) k x j true = ((q58 k j).map fun i => q55 δ (x i)).prod := by
  unfold q4 q58
  split_ifs <;> simp [q56, q57]

private lemma q61 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (k : ℕ)
    (x x' : q0 k) (h : ∀ i, x' i ≤ x i) (j : Fin (k + 2)) :
    q4 δ (· && ·) k x' j true ≤ q4 δ (· && ·) k x j true := by
  have hm (i : Fin (k + 1)) : q55 δ (x' i) ≤ q55 δ (x i) := by
    have hi := h i
    cases hx : x i <;> cases hx' : x' i <;> simp [hx, hx', q55, q52, show ¬ true ≤ false by decide] at hi ⊢
    linarith
  have hn (a : Bool) : 0 ≤ q55 δ a := by
    cases a <;> simp [q55, q52] <;> linarith
  unfold q4
  split_ifs
  · simpa only [q56] using hm 0
  · simpa only [q56] using hm (Fin.last k)
  · rw [q57, q57]
    exact mul_le_mul (hm _) (hm _) (hn _) (hn _)

private lemma q62 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    ∀ (k : ℕ) (x x' : q0 k), (¬ ∀ i, x' i ≤ x i) → q31 δ (· && ·) k x x' = 0
  | 0, x, x', h => by
    have bad : ¬ x' 0 ≤ x 0 := by
      intro hh
      apply h
      intro i
      fin_cases i
      exact hh
    cases hx : x 0 <;> cases hx' : x' 0 <;> simp [hx, hx', q31, law] at bad ⊢
  | k + 1, y, y', h => by
    classical
    obtain ⟨j, hj⟩ := not_forall.mp h
    have hy : y j = false ∧ y' j = true := by
      cases hy : y j <;> cases hy' : y' j
      all_goals first | exact ⟨rfl, rfl⟩ | (rw [hy, hy'] at hj; exact False.elim (hj (by decide)))
    simp only [q31]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro x' _
    by_cases hx : ∀ i, x' i ≤ x i
    · have hsite := q61 h0 h1 k x x' hx j
      have hz : q27 δ (· && ·) k x x' y y' = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp only [hy.1, hy.2, q22, max_eq_right (sub_nonpos.mpr hsite)]
      rw [hz, mul_zero]
    · rw [q62 δ h0 h1 k x x' hx, zero_mul]

private def q63 {ι : Type*} (s : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ s, q52 (x i)

private lemma q64 {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (x : ι → Bool) :
    q63 s x * q52 (x i) = q63 (insert i s) x := by
  by_cases hi : i ∈ s
  · rw [Finset.insert_eq_of_mem hi]
    cases hxi : x i
    · have hz : q63 s x = 0 := Finset.prod_eq_zero hi (by simp [q52, hxi])
      simp [hz]
    · simp [q52]
  · unfold q63
    rw [Finset.prod_insert hi, mul_comm]

private lemma q65 (δ : ℝ) (f : q1) (k : ℕ) (x : q0 k) (s : Finset (Fin (k + 2))) :
    ∑ y : q0 (k + 1), OMA.S_arxiv_2010_01390.trans δ id f k x y * q63 s y =
      ∏ j ∈ s, q4 δ f k x j true := by
  have h (y : q0 (k + 1)) :
      OMA.S_arxiv_2010_01390.trans δ id f k x y * q63 s y =
        ∏ j, (q4 δ f k x j (y j) * if j ∈ s then q52 (y j) else 1) := by
    rw [q5, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  have hs (j : Fin (k + 2)) :
      (∑ b : Bool, q4 δ f k x j b * if j ∈ s then q52 b else 1) =
        if j ∈ s then q4 δ f k x j true else 1 := by
    by_cases hj : j ∈ s
    · simp [hj, q52]
    · simp only [if_neg hj, mul_one, q10]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun j b => q4 δ f k x j b * if j ∈ s then q52 b else 1)]
  simp_rw [hs]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

private def q66 (δ : ℝ) (k : ℕ) (s : Finset (Fin (k + 1))) : ℝ :=
  ∑ x : q0 k, q18 δ (· && ·) k x * q63 s x

private lemma q67 (δ : ℝ) (k : ℕ) (s : Finset (Fin (k + 2))) :
    q66 δ (k + 1) s =
      ∑ x : q0 k, q18 δ (· && ·) k x * ∏ j ∈ s, q4 δ (· && ·) k x j true := by
  simp only [q66, q19, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, q65]

private lemma q68 {α β : Type*} (l : List α) (q58 : α → List β) (g : β → ℝ) :
    ((l.flatMap q58).map g).prod = (l.map fun a => ((q58 a).map g).prod).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

/-- Expanding a noisy factor either keeps its parent in the conjunction or drops it. -/
private lemma q69 {ι : Type*} [DecidableEq ι] [Fintype ι] {δ M : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (W : (ι → Bool) → ℝ)
    (hW : ∀ s, ∑ x : ι → Bool, W x * q63 s x ≤ M)
    (l : List ι) (s : Finset ι) :
    ∑ x : ι → Bool, W x * q63 s x * (l.map fun i => q55 δ (x i)).prod ≤
      (1 - δ) ^ l.length * M := by
  induction l generalizing s with
  | nil => simpa only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, mul_one, one_mul] using hW s
  | cons i l ih =>
    let P (x : ι → Bool) := (l.map fun i => q55 δ (x i)).prod
    have he (x : ι → Bool) :
        W x * q63 s x * q55 δ (x i) * P x =
          δ * (W x * q63 s x * P x) +
            (1 - 2 * δ) * (W x * q63 (insert i s) x * P x) := by
      rw [← q64]
      unfold q55
      ring
    change (∑ x : ι → Bool, W x * q63 s x * (q55 δ (x i) * P x)) ≤ _
    simp_rw [← mul_assoc, he]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      _ ≤ δ * ((1 - δ) ^ l.length * M) + (1 - 2 * δ) * ((1 - δ) ^ l.length * M) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih s) h0) (mul_le_mul_of_nonneg_left (ih (insert i s)) (by linarith))
      _ = _ := by rw [List.length_cons, pow_succ]; ring

private lemma q70 {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (k : ℕ)
    (s : Finset (Fin (k + 1))) : q66 δ k s ≤ (1 - δ) ^ k := by
  induction k with
  | zero =>
    have hp (x : q0 0) : 0 ≤ q63 s x := Finset.prod_nonneg fun _ _ => q53 _
    have hl (x : q0 0) : q63 s x ≤ 1 := by
      exact Finset.prod_le_one (fun _ _ => q53 _) (fun _ _ => q54 _)
    calc
      q66 δ 0 s ≤ ∑ x : q0 0, law δ id (· && ·) 0 true x := by
        apply Finset.sum_le_sum
        intro x _
        simp only [q18, law]
        split_ifs <;> linarith [hp x, hl x]
      _ = _ := by rw [q16, pow_zero]
  | succ k ih =>
    by_cases hs : s = ∅
    · subst s
      simp only [q66, q63, Finset.prod_empty, mul_one, q18, Finset.sum_sub_distrib,
        q16, sub_self]
      exact pow_nonneg (by linarith) _
    · let l := s.toList.flatMap (q58 k)
      have hl : 1 ≤ l.length := by
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        have hne : l ≠ [] := by
          intro h
          exact q59 k j (List.flatMap_eq_nil_iff.mp h j (Finset.mem_toList.mpr hj))
        cases hh : l with
        | nil => exact False.elim (hne hh)
        | cons i l' => simp
      have he (x : q0 k) :
          (∏ j ∈ s, q4 δ (· && ·) k x j true) = (l.map fun i => q55 δ (x i)).prod := by
        simp only [q60, l, q68, Finset.prod_map_toList]
      rw [q67]
      simp_rw [he]
      have h := q69 h0.le h1.le (q18 δ (· && ·) k) ih l ∅
      simp only [q63, Finset.prod_empty, mul_one] at h
      refine h.trans ?_
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [pow_one] using
          pow_le_pow_of_le_one (show 0 ≤ 1 - δ by linarith) (show 1 - δ ≤ 1 by linarith) hl)
        (pow_nonneg (by linarith) _) |>.trans_eq (mul_comm _ _)

private lemma q71 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (k : ℕ)
    (j : Fin (k + 1)) : q42 δ (· && ·) k j = q66 δ k {j} := by
  let f : q1 := (· && ·)
  calc
    q42 δ f k j = q35 δ f k (fun x x' => q52 (x j) - q52 (x' j)) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro x' _
      by_cases h : ∀ i, x' i ≤ x i
      · have hj := h j
        cases hx : x j <;> cases hx' : x' j <;> simp [hx, hx', q52, q21, show ¬ true ≤ false by decide] at hj ⊢
      · simp only [f, q62 δ h0 h1 k x x' h, zero_mul]
    _ = _ := by
      have he :
          q35 δ f k (fun x x' => q52 (x j) - q52 (x' j)) =
            q35 δ f k (fun x _ => q52 (x j)) - q35 δ f k (fun _ x' => q52 (x' j)) := by
        simp only [q35, mul_sub, Finset.sum_sub_distrib]
      simp only [he, q36, q37, q66, q18, q63,
        Finset.prod_singleton, sub_mul, Finset.sum_sub_distrib, f]

private lemma q72 {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    Tendsto (tv δ id (· && ·)) atTop (𝓝 0) := by
  apply q45 h0.le (by linarith) _ (show 0 ≤ 1 - δ by linarith) (by linarith)
  intro k j
  rw [q71 h0.le h1.le]
  exact q70 h0 h1 k {j}

/-- The noiseless XOR update, extended by zero to the integer line. -/
private def q73 : ℕ → (ℤ → Bool) → ℤ → Bool
  | 0, s, j => s j
  | n + 1, s, j => q73 n s (j - 1) ^^ q73 n s j

private lemma q74 (a b : ℕ) (s : ℤ → Bool) (j : ℤ) :
    q73 (a + b) s j = q73 a (q73 b s) j := by
  induction a generalizing j with
  | zero => simp [q73]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [q73, ih]

private lemma q75 (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

private lemma q76 (m : ℕ) (s : ℤ → Bool) (j : ℤ) :
    q73 (2 ^ m) s j = (s (j - (2 ^ m : ℕ)) ^^ s j) := by
  induction m generalizing s j with
  | zero => simp [q73]
  | succ m ih =>
    rw [pow_succ, Nat.mul_two, q74]
    simp only [ih, Nat.cast_add, sub_sub, q75]

private def q77 (k : ℕ) (j : ℤ) : Bool := q73 k (fun i => decide (i = 0)) j

private lemma q78 (k : ℕ) (j : ℤ) :
    q77 (k + 1) j = (q77 k (j - 1) ^^ q77 k j) := rfl

private lemma q79 (k : ℕ) (j : ℤ) (h : j < 0 ∨ (k : ℤ) < j) : q77 k j = false := by
  induction k generalizing j with
  | zero =>
    have hj : j ≠ 0 := by omega
    simp [q77, q73, hj]
  | succ k ih =>
    have hp : j - 1 < 0 ∨ (k : ℤ) < j - 1 := by omega
    have hc : j < 0 ∨ (k : ℤ) < j := by omega
    rw [q78, ih _ hp, ih _ hc]
    rfl

private lemma q80 (m k : ℕ) (hk : k + 1 = 2 ^ m) (j : Fin (k + 2))
    (h0 : j.val ≠ 0) (h1 : j.val ≠ k + 1) : q77 (k + 1) j.val = false := by
  have ha : (j.val : ℤ) - ((2 ^ m : ℕ) : ℤ) ≠ 0 := by omega
  have hb : (j.val : ℤ) ≠ 0 := by omega
  simp only [q77, hk, q76, ha, hb, decide_false, Bool.xor_false]

private lemma q81 (a b : Bool) : ((a ^^ b) ^^ b) = a := by
  cases a <;> cases b <;> decide

private def q82 (k : ℕ) : q0 k ≃ q0 k where
  toFun x j := x j ^^ q77 k j.val
  invFun x j := x j ^^ q77 k j.val
  left_inv x := funext fun j => q81 (x j) (q77 k j.val)
  right_inv x := funext fun j => q81 (x j) (q77 k j.val)

private lemma q83 (k : ℕ) (x : q0 k) (j : Fin (k + 1)) :
    q82 k x j = (x j ^^ q77 k j.val) := rfl

private lemma q84 (k : ℕ) (x : q0 k) : q82 k (q82 k x) = x :=
  (q82 k).left_inv x

private lemma q85 (δ : ℝ) (a b s : Bool) :
    p1 δ id (a ^^ s) (b ^^ s) = p1 δ id a b := by
  cases a <;> cases b <;> cases s <;> simp [p1, w]

private lemma q86 (δ : ℝ) (a c b u v : Bool) :
    p2 δ (· ^^ ·) (a ^^ u) (c ^^ v) (b ^^ (u ^^ v)) = p2 δ (· ^^ ·) a c b := by
  cases a <;> cases c <;> cases b <;> cases u <;> cases v <;> simp [p2, w]

private lemma q87 (δ : ℝ) (k : ℕ) (x : q0 k) (j : Fin (k + 2)) (b : Bool) :
    q4 δ (· ^^ ·) k (q82 k x) j (b ^^ q77 (k + 1) j.val) =
      q4 δ (· ^^ ·) k x j b := by
  by_cases hj : j.val = 0
  · have hs : q77 (k + 1) j.val = q77 k (0 : ℤ) := by
      rw [hj, q78, q79 k _ (Or.inl (by norm_num))]
      simp
    simpa only [q4, if_pos hj, hs, q83, Fin.val_zero, Nat.cast_zero] using
      q85 δ (x 0) b (q77 k 0)
  by_cases hj' : j.val = k + 1
  · have he : (j.val : ℤ) - 1 = (k : ℤ) := by omega
    have hs : q77 (k + 1) j.val = q77 k k := by
      have hz := q79 k (j.val : ℤ) (Or.inr (by omega))
      rw [q78, he, hz, Bool.xor_false]
    simpa only [q4, if_neg hj, if_pos hj', hs, q83, Fin.val_last] using
      q85 δ (x (Fin.last k)) b (q77 k k)
  · have hl : ((q2 k j).val : ℤ) = (j.val : ℤ) - 1 := by
      change ((j.val - 1 : ℕ) : ℤ) = _
      omega
    have hr : (q3 k j).val = j.val := min_eq_left (by omega)
    simp only [q4, if_neg hj, if_neg hj', q83, hl, hr, q78, q86]

private lemma q88 (δ : ℝ) (k : ℕ) (x : q0 k) (y : q0 (k + 1)) :
    OMA.S_arxiv_2010_01390.trans δ id (· ^^ ·) k (q82 k x) (q82 (k + 1) y) =
      OMA.S_arxiv_2010_01390.trans δ id (· ^^ ·) k x y := by
  simp only [q5, q83, q87]

private lemma q89 (δ : ℝ) :
    ∀ (k : ℕ) (b : Bool) (x : q0 k),
      law δ id (· ^^ ·) k b x = law δ id (· ^^ ·) k (!b) (q82 k x)
  | 0, b, x => by
    cases b <;> cases hx : x 0 <;> simp [law, q83, q77, q73, hx]
  | k + 1, b, y => by
    simp only [law]
    refine Fintype.sum_equiv (q82 k) _ _ (fun x => ?_)
    rw [q88, ← q89 δ k b x]

private lemma q90 (δ : ℝ) (k : ℕ) (x : q0 k) :
    q18 δ (· ^^ ·) k (q82 k x) = -q18 δ (· ^^ ·) k x := by
  have ht := q89 δ k true x
  have hf := q89 δ k false x
  change law δ id (· ^^ ·) k true x = law δ id (· ^^ ·) k false (q82 k x) at ht
  change law δ id (· ^^ ·) k false x = law δ id (· ^^ ·) k true (q82 k x) at hf
  unfold q18
  rw [← ht, ← hf, neg_sub]

/-- Pair opposite q18 masses before applying the triangle inequality. -/
private lemma q91 (δ : ℝ) (f : q1) (k : ℕ) (c : ℝ) (e : q0 k ≃ q0 k)
    (hs : ∀ x, q18 δ f k (e x) = -q18 δ f k x)
    (h : ∀ x, (∑ y : q0 (k + 1),
      |OMA.S_arxiv_2010_01390.trans δ id f k x y - OMA.S_arxiv_2010_01390.trans δ id f k (e x) y|)
      ≤ 2 * c) : tv δ id f (k + 1) ≤ c * tv δ id f k := by
  let K := OMA.S_arxiv_2010_01390.trans δ id f k
  let s := q18 δ f k
  have hpair (y : q0 (k + 1)) :
      q18 δ f (k + 1) y = (1 / 2) * ∑ x : q0 k, s x * (K x y - K (e x) y) := by
    have he : (∑ x : q0 k, s (e x) * K (e x) y) = ∑ x : q0 k, s x * K x y :=
      Equiv.sum_comp e (fun x => s x * K x y)
    change (∑ x : q0 k, q18 δ f k (e x) * K (e x) y) = _ at he
    simp only [hs, neg_mul, Finset.sum_neg_distrib] at he
    change -(∑ x : q0 k, s x * K (e x) y) = _ at he
    rw [q19]
    change (∑ x : q0 k, s x * K x y) = _
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  change (1 / 2) * (∑ y, |q18 δ f (k + 1) y|) ≤ c * ((1 / 2) * ∑ x, |s x|)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ y : q0 (k + 1), ∑ x : q0 k, |s x| * ((1 / 2) * |K x y - K (e x) y|) := by
      apply Finset.sum_le_sum
      intro y _
      rw [hpair, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans_eq ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [abs_mul]; ring
    _ = ∑ x : q0 k, |s x| * ((1 / 2) * ∑ y : q0 (k + 1), |K x y - K (e x) y|) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      simp only [Finset.mul_sum]
    _ ≤ ∑ x : q0 k, |s x| * c := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (by linarith [h x]) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

private lemma q92 (k : ℕ) (g : Fin (k + 2) → ℝ) :
    (∏ j, g j) = g 0 * (∏ j : Fin k, g j.castSucc.succ) * g (Fin.last (k + 1)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, mul_assoc]
  rfl

private lemma q93 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (a a' b : Bool) :
    δ * p1 δ id a b ≤ p1 δ id a' b := by
  have hup : p1 δ id a b ≤ 1 := by cases a <;> cases b <;> simp [p1, w] <;> linarith
  have hlo : δ ≤ p1 δ id a' b := by cases a' <;> cases b <;> simp [p1, w] <;> linarith
  calc
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hup h0
    _ = δ := mul_one _
    _ ≤ _ := hlo

/-- At powers of two the paired rows have identical interior transition factors. -/
private lemma q94 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (m k : ℕ) (hk : k + 1 = 2 ^ m) (x : q0 k) (y : q0 (k + 1)) :
    δ ^ 2 * OMA.S_arxiv_2010_01390.trans δ id (· ^^ ·) k x y ≤
      OMA.S_arxiv_2010_01390.trans δ id (· ^^ ·) k (q82 k x) y := by
  let A (j : Fin (k + 2)) := q4 δ (· ^^ ·) k x j (y j)
  let B (j : Fin (k + 2)) := q4 δ (· ^^ ·) k (q82 k x) j (y j)
  have hδ : δ ≤ 1 := by linarith
  have hA (j : Fin (k + 2)) : 0 ≤ A j := q11 h0 hδ _ _ _ _ _
  have hB (j : Fin (k + 2)) : 0 ≤ B j := q11 h0 hδ _ _ _ _ _
  have hlo : δ * A 0 ≤ B 0 := by
    simpa [A, B, q4] using q93 h0 h1 (x 0) (q82 k x 0) (y 0)
  have hhi : δ * A (Fin.last (k + 1)) ≤ B (Fin.last (k + 1)) := by
    simpa [A, B, q4] using q93 h0 h1 (x (Fin.last k))
      (q82 k x (Fin.last k)) (y (Fin.last (k + 1)))
  have heq (j : Fin k) : B j.castSucc.succ = A j.castSucc.succ := by
    have hz : q77 (k + 1) j.castSucc.succ.val = false := by
      apply q80 m k hk
      · simp
      · simp only [Fin.val_succ, Fin.val_castSucc]
        omega
    simpa only [hz, Bool.xor_false] using q87 δ k x j.castSucc.succ (y j.castSucc.succ)
  let P := ∏ j : Fin k, A j.castSucc.succ
  have hP : 0 ≤ P := Finset.prod_nonneg fun j _ => hA _
  have hprod : (∏ j : Fin k, B j.castSucc.succ) = P :=
    Finset.prod_congr rfl fun j _ => heq j
  simp only [q5]
  change δ ^ 2 * (∏ j, A j) ≤ ∏ j, B j
  rw [q92, q92, hprod]
  calc
    _ = (δ * A 0) * P * (δ * A (Fin.last (k + 1))) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hlo hP) hhi
      (mul_nonneg h0 (hA _)) (mul_nonneg (hB _) hP)

private lemma q95 {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (m k : ℕ) (hk : k + 1 = 2 ^ m) :
    tv δ id (· ^^ ·) (k + 1) ≤ (1 - δ ^ 2) * tv δ id (· ^^ ·) k := by
  have hδ : δ ≤ 1 := by linarith
  have hc : 0 ≤ 1 - δ ^ 2 := by nlinarith
  apply q91 δ (· ^^ ·) k (1 - δ ^ 2) (q82 k) (q90 δ k)
  intro x
  let K := OMA.S_arxiv_2010_01390.trans δ id (· ^^ ·) k
  have h (y : q0 (k + 1)) :
      |K x y - K (q82 k x) y| ≤ (1 - δ ^ 2) * (K x y + K (q82 k x) y) := by
    have hxy : δ ^ 2 * K x y ≤ K (q82 k x) y := q94 h0.le h1.le m k hk x y
    have hyx : δ ^ 2 * K (q82 k x) y ≤ K x y := by
      simpa only [q84] using q94 h0.le h1.le m k hk (q82 k x) y
    have hnon₁ : 0 ≤ (1 - δ ^ 2) * K x y :=
      mul_nonneg hc (q14 h0.le hδ _ _ _ _)
    have hnon₂ : 0 ≤ (1 - δ ^ 2) * K (q82 k x) y :=
      mul_nonneg hc (q14 h0.le hδ _ _ _ _)
    rw [abs_le]
    constructor <;> linarith only [hxy, hyx, hnon₁, hnon₂]
  change (∑ y, |K x y - K (q82 k x) y|) ≤ _
  calc
    _ ≤ ∑ y, (1 - δ ^ 2) * (K x y + K (q82 k x) y) := Finset.sum_le_sum fun y _ => h y
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, K, q15]
      ring

private lemma q96 {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    Tendsto (tv δ id (· ^^ ·)) atTop (𝓝 0) := by
  let t := tv δ id (· ^^ ·)
  let c := 1 - δ ^ 2
  have hc0 : 0 ≤ c := by dsimp [c]; nlinarith
  have hc1 : c < 1 := by dsimp [c]; nlinarith [sq_pos_of_pos h0]
  have hanti : Antitone t := antitone_nat_of_succ_le (q20 h0.le (by linarith) _)
  have hbound (m : ℕ) : t (2 ^ m) ≤ c ^ m * t 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      let k := 2 ^ (m + 1) - 1
      have hp : 1 ≤ (2 : ℕ) ^ m := Nat.one_le_two_pow
      have hk : k + 1 = 2 ^ (m + 1) := by dsimp [k]; rw [pow_succ]; omega
      have hkm : 2 ^ m ≤ k := by dsimp [k]; rw [pow_succ]; omega
      rw [← hk]
      calc
        _ ≤ c * t k := q95 h0 h1 (m + 1) k hk
        _ ≤ c * t (2 ^ m) := mul_le_mul_of_nonneg_left (hanti hkm) hc0
        _ ≤ c * (c ^ m * t 1) := mul_le_mul_of_nonneg_left ih hc0
        _ = _ := by rw [pow_succ]; ring
  have ht : Tendsto (fun m : ℕ => c ^ m * t 1) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const (t 1)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp ht ε hε
  have hb : c ^ m * t 1 < ε := by
    have h := hm m le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hc0 _) (q17 δ _ _))] at h
  refine ⟨2 ^ m, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (q17 δ _ _)]
  exact (hanti hn).trans_lt ((hbound m).trans_lt hb)

end

end GridH1

theorem OMA.solution : OMA.R_arxiv_2010_01390_R1.H1 := by
  intro δ h0 h1
  exact ⟨GridH1.q72 h0 h1, GridH1.q96 h0 h1,
    GridH1.q51 h0 h1 id, GridH1.q51 h0 h1 Bool.not⟩
