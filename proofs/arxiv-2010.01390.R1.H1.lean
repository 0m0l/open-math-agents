import OMAReductions.R_arxiv_2010_01390_R1
import Mathlib

/-!
For AND, products of noisy parent bits expand as nonnegative combinations of
conjunctions, giving uniform contraction of the conjunction moment differences.
A coupling turns the single-site bounds into total variation bounds and also
handles unary gates. For XOR, translation by the noiseless signal exchanges the
two laws, with cancellation producing a strict contraction at powers of two.
-/

open Filter Topology
open OMA.S_arxiv_2010_01390

namespace GridH1

noncomputable section

private abbrev Row (k : ℕ) := Fin (k + 1) → Bool
private abbrev Gate := Bool → Bool → Bool

private def left (k : ℕ) (j : Fin (k + 2)) : Fin (k + 1) :=
  ⟨j.val - 1, by omega⟩

private def right (k : ℕ) (j : Fin (k + 2)) : Fin (k + 1) :=
  ⟨min j.val k, by omega⟩

private def site (δ : ℝ) (f : Gate) (k : ℕ) (x : Row k) (j : Fin (k + 2)) (b : Bool) : ℝ :=
  if j.val = 0 then p1 δ id (x 0) b
  else if j.val = k + 1 then p1 δ id (x (Fin.last k)) b
  else p2 δ f (x (left k j)) (x (right k j)) b

private lemma trans_site (δ : ℝ) (f : Gate) (k : ℕ) (x : Row k) (y : Row (k + 1)) :
    OMA.S_arxiv_2010_01390.trans δ id f k x y = ∏ j, site δ f k x j (y j) := by
  unfold OMA.S_arxiv_2010_01390.trans
  apply Finset.prod_congr rfl
  intro j _
  unfold site
  split_ifs with h0 h1
  · rfl
  · rfl
  · have hr : min j.val k = j.val := min_eq_left (by omega)
    simp [left, right, hr]

-- The finite-kernel normalization and nonnegativity arguments also appear in arxiv-2010.01390.
private lemma p1_sum (δ : ℝ) (u : Bool → Bool) (a : Bool) :
    ∑ y : Bool, p1 δ u a y = 1 := by
  unfold p1
  rw [Finset.sum_comm]
  simp [w]

private lemma p2_sum (δ : ℝ) (f : Gate) (a c : Bool) :
    ∑ y : Bool, p2 δ f a c y = 1 := by
  unfold p2
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Bool)) (t := Finset.univ)
    (f := fun y z₂ => w δ _ * w δ z₂ * (if f (a ^^ _) (c ^^ z₂) = y then 1 else 0))]
  simp [w]
  ring

private lemma p1_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (u : Bool → Bool) (a b : Bool) :
    0 ≤ p1 δ u a b := by
  have hw (z : Bool) : 0 ≤ w δ z := by cases z <;> simp [w] <;> linarith
  unfold p1
  exact Finset.sum_nonneg fun z _ => mul_nonneg (hw z) (by split_ifs <;> norm_num)

private lemma p2_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : Gate) (a c b : Bool) :
    0 ≤ p2 δ f a c b := by
  have hw (z : Bool) : 0 ≤ w δ z := by cases z <;> simp [w] <;> linarith
  unfold p2
  exact Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun z' _ =>
    mul_nonneg (mul_nonneg (hw z) (hw z')) (by split_ifs <;> norm_num)

private lemma site_sum (δ : ℝ) (f : Gate) (k : ℕ) (x : Row k) (j : Fin (k + 2)) :
    ∑ b : Bool, site δ f k x j b = 1 := by
  unfold site
  by_cases hj : j.val = 0
  · simp only [if_pos hj, p1_sum]
  · by_cases hj' : j.val = k + 1
    · simp only [if_neg hj, if_pos hj', p1_sum]
    · simp only [if_neg hj, if_neg hj', p2_sum]

private lemma site_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : Gate)
    (k : ℕ) (x : Row k) (j : Fin (k + 2)) (b : Bool) : 0 ≤ site δ f k x j b := by
  unfold site
  split_ifs
  · exact p1_nonneg h0 h1 _ _ _
  · exact p1_nonneg h0 h1 _ _ _
  · exact p2_nonneg h0 h1 _ _ _ _

private lemma site_false (δ : ℝ) (f : Gate) (k : ℕ) (x : Row k) (j : Fin (k + 2)) :
    site δ f k x j false = 1 - site δ f k x j true := by
  have h := site_sum δ f k x j
  rw [Fintype.sum_bool] at h
  linarith

private lemma site_le_one {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : Gate)
    (k : ℕ) (x : Row k) (j : Fin (k + 2)) : site δ f k x j true ≤ 1 := by
  linarith [site_false δ f k x j, site_nonneg h0 h1 f k x j false]

private lemma trans_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : Gate)
    (k : ℕ) (x : Row k) (y : Row (k + 1)) : 0 ≤ OMA.S_arxiv_2010_01390.trans δ id f k x y := by
  rw [trans_site]
  exact Finset.prod_nonneg fun j _ => site_nonneg h0 h1 _ _ _ _ _

private lemma trans_sum (δ : ℝ) (f : Gate) (k : ℕ) (x : Row k) :
    ∑ y : Row (k + 1), OMA.S_arxiv_2010_01390.trans δ id f k x y = 1 := by
  simp_rw [trans_site]
  rw [← Fintype.prod_sum]
  simp only [site_sum, Finset.prod_const_one]

private lemma law_total (δ : ℝ) (f : Gate) (b : Bool) (k : ℕ) :
    ∑ x : Row k, law δ id f k b x = 1 := by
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
    simp_rw [← Finset.mul_sum, trans_sum, mul_one]
    exact ih

private lemma tv_nonneg (δ : ℝ) (f : Gate) (k : ℕ) : 0 ≤ tv δ id f k :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private def signed (δ : ℝ) (f : Gate) (k : ℕ) (x : Row k) : ℝ :=
  law δ id f k true x - law δ id f k false x

private lemma signed_succ (δ : ℝ) (f : Gate) (k : ℕ) (y : Row (k + 1)) :
    signed δ f (k + 1) y =
      ∑ x : Row k, signed δ f k x * OMA.S_arxiv_2010_01390.trans δ id f k x y := by
  simp only [signed, law, ← Finset.sum_sub_distrib, sub_mul]

private lemma tv_succ_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : Gate) (k : ℕ) :
    tv δ id f (k + 1) ≤ tv δ id f k := by
  change (1 / 2) * (∑ y, |signed δ f (k + 1) y|) ≤ (1 / 2) * (∑ x, |signed δ f k x|)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp_rw [signed_succ]
  calc
    _ ≤ ∑ y : Row (k + 1), ∑ x : Row k,
        |signed δ f k x| * OMA.S_arxiv_2010_01390.trans δ id f k x y := by
      apply Finset.sum_le_sum
      intro y _
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      simp_rw [abs_mul, abs_of_nonneg (trans_nonneg h0 h1 f k _ y)]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, trans_sum, mul_one]

private def differ {α : Type*} [DecidableEq α] (a b : α) : ℝ :=
  if a = b then 0 else 1

private def couple (p q : ℝ) (a b : Bool) : ℝ :=
  match a, b with
  | true, true => min p q
  | true, false => max (p - q) 0
  | false, true => max (q - p) 0
  | false, false => 1 - max p q

private lemma couple_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : p ≤ 1) (hq' : q ≤ 1) (a b : Bool) : 0 ≤ couple p q a b := by
  cases a <;> cases b <;> simp [couple, hp, hq, hp', hq']

private lemma couple_swap (p q : ℝ) (a b : Bool) : couple p q a b = couple q p b a := by
  cases a <;> cases b <;> simp [couple, min_comm, max_comm]

private lemma couple_left (p q : ℝ) (a : Bool) :
    ∑ b : Bool, couple p q a b = if a then p else 1 - p := by
  rcases le_total p q with h | h <;> cases a <;> simp [couple, h]

private lemma couple_differ (p q : ℝ) :
    ∑ a : Bool, ∑ b : Bool, couple p q a b * differ a b = |p - q| := by
  rcases le_total p q with h | h
  · have h' : p - q ≤ 0 := sub_nonpos.mpr h
    have h'' : 0 ≤ q - p := sub_nonneg.mpr h
    simp [couple, differ, max_eq_right h', max_eq_left h'', abs_of_nonpos h']
  · have h' : 0 ≤ p - q := sub_nonneg.mpr h
    have h'' : q - p ≤ 0 := sub_nonpos.mpr h
    simp [couple, differ, max_eq_left h', max_eq_right h'', abs_of_nonneg h']

private def coupledTrans (δ : ℝ) (f : Gate) (k : ℕ)
    (x x' : Row k) (y y' : Row (k + 1)) : ℝ :=
  ∏ j, couple (site δ f k x j true) (site δ f k x' j true) (y j) (y' j)

private lemma coupledTrans_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : Gate) (k : ℕ)
    (x x' : Row k) (y y' : Row (k + 1)) : 0 ≤ coupledTrans δ f k x x' y y' := by
  apply Finset.prod_nonneg
  intro j _
  exact couple_nonneg (site_nonneg h0 h1 _ _ _ _ _) (site_nonneg h0 h1 _ _ _ _ _)
    (site_le_one h0 h1 _ _ _ _) (site_le_one h0 h1 _ _ _ _) _ _

private lemma coupledTrans_left (δ : ℝ) (f : Gate) (k : ℕ)
    (x x' : Row k) (y : Row (k + 1)) :
    ∑ y' : Row (k + 1), coupledTrans δ f k x x' y y' =
      OMA.S_arxiv_2010_01390.trans δ id f k x y := by
  unfold coupledTrans
  rw [← Fintype.prod_sum, trans_site]
  apply Finset.prod_congr rfl
  intro j _
  rw [couple_left]
  cases hy : y j
  · exact (site_false δ f k x j).symm
  · rfl

private lemma coupledTrans_right (δ : ℝ) (f : Gate) (k : ℕ)
    (x x' : Row k) (y' : Row (k + 1)) :
    ∑ y : Row (k + 1), coupledTrans δ f k x x' y y' =
      OMA.S_arxiv_2010_01390.trans δ id f k x' y' := by
  have he (y : Row (k + 1)) : coupledTrans δ f k x x' y y' = coupledTrans δ f k x' x y' y := by
    unfold coupledTrans
    exact Finset.prod_congr rfl fun j _ => couple_swap _ _ _ _
  simp_rw [he]
  exact coupledTrans_left δ f k x' x y'

private def joint (δ : ℝ) (f : Gate) : (k : ℕ) → Row k → Row k → ℝ
  | 0, x, x' => law δ id f 0 true x * law δ id f 0 false x'
  | k + 1, y, y' => ∑ x : Row k, ∑ x' : Row k, joint δ f k x x' * coupledTrans δ f k x x' y y'

private lemma joint_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : Gate) :
    ∀ (k : ℕ) (x x' : Row k), 0 ≤ joint δ f k x x'
  | 0, x, x' => by
    simp only [joint, law]
    exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  | k + 1, y, y' => by
    simp only [joint]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ =>
      mul_nonneg (joint_nonneg h0 h1 f k x x') (coupledTrans_nonneg h0 h1 f k x x' y y')

private lemma joint_left (δ : ℝ) (f : Gate) :
    ∀ (k : ℕ) (x : Row k), ∑ x' : Row k, joint δ f k x x' = law δ id f k true x
  | 0, x => by simp only [joint, ← Finset.mul_sum, law_total, mul_one]
  | k + 1, y => by
    simp only [joint, law]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, coupledTrans_left, ← Finset.sum_mul, joint_left δ f k x]

private lemma joint_right (δ : ℝ) (f : Gate) :
    ∀ (k : ℕ) (x' : Row k), ∑ x : Row k, joint δ f k x x' = law δ id f k false x'
  | 0, x' => by simp only [joint, ← Finset.sum_mul, law_total, one_mul]
  | k + 1, y' => by
    simp only [joint, law]
    rw [Finset.sum_comm]
    have h (x : Row k) :
        (∑ y : Row (k + 1), ∑ x' : Row k, joint δ f k x x' * coupledTrans δ f k x x' y y') =
          ∑ x' : Row k, joint δ f k x x' * OMA.S_arxiv_2010_01390.trans δ id f k x' y' := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, coupledTrans_right]
    simp_rw [h]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, joint_right δ f k]

private def jexpect (δ : ℝ) (f : Gate) (k : ℕ) (g : Row k → Row k → ℝ) : ℝ :=
  ∑ x : Row k, ∑ x' : Row k, joint δ f k x x' * g x x'

private lemma jexpect_left (δ : ℝ) (f : Gate) (k : ℕ) (g : Row k → ℝ) :
    jexpect δ f k (fun x _ => g x) = ∑ x, law δ id f k true x * g x := by
  simp_rw [jexpect, ← Finset.sum_mul, joint_left]

private lemma jexpect_right (δ : ℝ) (f : Gate) (k : ℕ) (g : Row k → ℝ) :
    jexpect δ f k (fun _ x' => g x') = ∑ x', law δ id f k false x' * g x' := by
  unfold jexpect
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, joint_right]

private lemma jexpect_mono {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : Gate) (k : ℕ)
    {g g' : Row k → Row k → ℝ} (h : ∀ x x', g x x' ≤ g' x x') :
    jexpect δ f k g ≤ jexpect δ f k g' :=
  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ =>
    mul_le_mul_of_nonneg_left (h x x') (joint_nonneg h0 h1 f k x x')

private lemma sum_prod_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → Bool → Bool → ℝ) :
    (∑ y : ι → Bool, ∑ y' : ι → Bool, ∏ i, g i (y i) (y' i)) =
      ∏ i, ∑ a : Bool, ∑ b : Bool, g i a b := by
  have h (y : ι → Bool) :
      (∑ y' : ι → Bool, ∏ i, g i (y i) (y' i)) = ∏ i, ∑ b : Bool, g i (y i) b :=
    (Fintype.prod_sum (fun i b => g i (y i) b)).symm
  simp_rw [h]
  exact (Fintype.prod_sum (fun i a => ∑ b : Bool, g i a b)).symm

private lemma couple_sum (p q : ℝ) : ∑ a : Bool, ∑ b : Bool, couple p q a b = 1 := by
  simp_rw [couple_left]
  simp

private lemma coupledTrans_differ (δ : ℝ) (f : Gate) (k : ℕ) (x x' : Row k) (j : Fin (k + 2)) :
    (∑ y : Row (k + 1), ∑ y' : Row (k + 1), coupledTrans δ f k x x' y y' * differ (y j) (y' j)) =
      |site δ f k x j true - site δ f k x' j true| := by
  let g (i : Fin (k + 2)) (a b : Bool) := couple (site δ f k x i true) (site δ f k x' i true) a b
  let g' (i : Fin (k + 2)) (a b : Bool) := g i a b * (if i = j then differ a b else 1)
  have he (y y' : Row (k + 1)) :
      coupledTrans δ f k x x' y y' * differ (y j) (y' j) = ∏ i, g' i (y i) (y' i) := by
    unfold coupledTrans g'
    rw [Finset.prod_mul_distrib]
    congr 1
    symm
    exact Finset.prod_ite_eq_of_mem' _ _ (fun i => differ (y i) (y' i)) (Finset.mem_univ j)
  have hs (i : Fin (k + 2)) :
      (∑ a : Bool, ∑ b : Bool, g' i a b) =
        if i = j then |site δ f k x j true - site δ f k x' j true| else 1 := by
    by_cases hi : i = j
    · subst i
      simpa only [g', g, if_true] using
        couple_differ (site δ f k x j true) (site δ f k x' j true)
    · simpa only [g', g, if_neg hi, mul_one] using
        couple_sum (site δ f k x i true) (site δ f k x' i true)
  simp_rw [he, sum_prod_pair, hs]
  exact Finset.prod_ite_eq_of_mem' _ _ (fun _ => _) (Finset.mem_univ j)

private def err (δ : ℝ) (f : Gate) (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  jexpect δ f k (fun x x' => differ (x j) (x' j))

private lemma err_succ (δ : ℝ) (f : Gate) (k : ℕ) (j : Fin (k + 2)) :
    err δ f (k + 1) j =
      jexpect δ f k (fun x x' => |site δ f k x j true - site δ f k x' j true|) := by
  have h (y y' : Row (k + 1)) :
      joint δ f (k + 1) y y' * differ (y j) (y' j) =
        ∑ x : Row k, ∑ x' : Row k,
          joint δ f k x x' * (coupledTrans δ f k x x' y y' * differ (y j) (y' j)) := by
    simp only [joint, Finset.sum_mul, mul_assoc]
  unfold err jexpect
  simp_rw [h]
  calc
    _ = ∑ yy : Row (k + 1) × Row (k + 1), ∑ xx : Row k × Row k,
        joint δ f k xx.1 xx.2 * (coupledTrans δ f k xx.1 xx.2 yy.1 yy.2 * differ (yy.1 j) (yy.2 j)) := by
      simp only [Fintype.sum_prod_type]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, coupledTrans_differ]

private lemma tv_le_err {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : Gate) (k : ℕ) :
    tv δ id f k ≤ ∑ j : Fin (k + 1), err δ f k j := by
  classical
  let J := joint δ f k
  have hn := joint_nonneg h0 h1 f k
  have hs (x : Row k) : signed δ f k x = ∑ x' : Row k, (J x x' - J x' x) := by
    simp only [Finset.sum_sub_distrib, J, joint_left, joint_right, signed]
  have hsym (x x' : Row k) : differ x' x = differ x x' := by simp [differ, eq_comm]
  have hd (x x' : Row k) : differ x x' ≤ ∑ j : Fin (k + 1), differ (x j) (x' j) := by
    by_cases h : x = x'
    · simp [h, differ]
    · have h' : ∃ j, x j ≠ x' j := by
        by_contra! h'
        exact h (funext h')
      obtain ⟨j, hj⟩ := h'
      simpa only [differ, if_neg h, if_neg hj] using
        Finset.single_le_sum (f := fun i : Fin (k + 1) => differ (x i) (x' i))
          (fun i _ => by unfold differ; split_ifs <;> norm_num) (Finset.mem_univ j)
  calc
    tv δ id f k = (1 / 2) * ∑ x : Row k, |∑ x' : Row k, (J x x' - J x' x)| := by
      change (1 / 2) * (∑ x, |signed δ f k x|) = _
      simp_rw [hs]
    _ ≤ (1 / 2) * ∑ x : Row k, ∑ x' : Row k, (J x x' + J x' x) * differ x x' := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro x _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x' _ => ?_)
      by_cases h : x = x'
      · subst x'
        simp [differ]
      · simp only [differ, if_neg h, mul_one]
        rw [abs_le]
        constructor <;> linarith [hn x x', hn x' x]
    _ = jexpect δ f k differ := by
      have he :
          (∑ x : Row k, ∑ x' : Row k, J x' x * differ x x') =
            ∑ x : Row k, ∑ x' : Row k, J x x' * differ x x' := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun x' _ => by rw [hsym x x']
      simp only [jexpect, add_mul, Finset.sum_add_distrib, he, J]
      ring
    _ ≤ jexpect δ f k (fun x x' => ∑ j : Fin (k + 1), differ (x j) (x' j)) :=
      jexpect_mono h0 h1 f k hd
    _ = ∑ xx : Row k × Row k, ∑ j : Fin (k + 1), joint δ f k xx.1 xx.2 * differ (xx.1 j) (xx.2 j) := by
      simp only [jexpect, Fintype.sum_prod_type, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [err, jexpect, Fintype.sum_prod_type]

private lemma tendsto_of_err {δ r : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : Gate)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ k j, err δ f k j ≤ r ^ k) : Tendsto (tv δ id f) atTop (𝓝 0) := by
  have hb (k : ℕ) : tv δ id f k ≤ ((k : ℝ) + 1) * r ^ k := by
    refine (tv_le_err h0 h1 f k).trans ?_
    simpa using Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (k + 1)))) => h k j
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (tv_nonneg δ f) hb
  simpa only [add_mul, pow_one, one_mul, add_zero] using
    ht.add (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)

private lemma err_zero_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : Gate) (j : Fin 1) :
    err δ f 0 j ≤ 1 := by
  calc
    err δ f 0 j ≤ jexpect δ f 0 (fun _ _ => 1) := by
      apply jexpect_mono h0 h1
      intro x x'
      unfold differ
      split_ifs <;> norm_num
    _ = _ := by
      rw [jexpect_left δ f 0 (fun _ => 1)]
      simp only [mul_one, law_total]

private lemma p2_unary (δ : ℝ) (u : Bool → Bool) (a c b : Bool) :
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

private lemma p1_unary_diff {δ : ℝ} (h1 : δ ≤ 1 / 2) (u : Bool → Bool) (a a' : Bool) :
    |p1 δ u a true - p1 δ u a' true| ≤ (1 - 2 * δ) * differ a a' := by
  cases a <;> cases a' <;> cases hu : u false <;> cases hv : u true <;>
    simp [p1, w, differ, hu, hv, abs_le] <;> first | linarith | (constructor <;> linarith)

private lemma site_unary_diff {δ : ℝ} (h1 : δ ≤ 1 / 2) (u : Bool → Bool) (k : ℕ)
    (j : Fin (k + 2)) :
    ∃ i : Fin (k + 1), ∀ x x' : Row k,
      |site δ (fun a _ => u a) k x j true - site δ (fun a _ => u a) k x' j true| ≤
        (1 - 2 * δ) * differ (x i) (x' i) := by
  by_cases hj : j.val = 0
  · exact ⟨0, fun x x' => by
      simpa only [site, if_pos hj] using p1_unary_diff h1 id (x 0) (x' 0)⟩
  by_cases hj' : j.val = k + 1
  · exact ⟨Fin.last k, fun x x' => by
      simpa only [site, if_neg hj, if_pos hj'] using p1_unary_diff h1 id (x (Fin.last k)) (x' (Fin.last k))⟩
  exact ⟨left k j, fun x x' => by
    simpa only [site, if_neg hj, if_neg hj', p2_unary] using
      p1_unary_diff h1 u (x (left k j)) (x' (left k j))⟩

private lemma jexpect_const_mul (δ : ℝ) (f : Gate) (k : ℕ) (r : ℝ)
    (g : Row k → Row k → ℝ) :
    jexpect δ f k (fun x x' => r * g x x') = r * jexpect δ f k g := by
  simp only [jexpect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ac_rfl

private lemma tendsto_unary {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (u : Bool → Bool) :
    Tendsto (tv δ id (fun a _ => u a)) atTop (𝓝 0) := by
  let f : Gate := fun a _ => u a
  let r : ℝ := 1 - 2 * δ
  have hδ : δ ≤ 1 := by linarith
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  apply tendsto_of_err h0.le hδ f hr0 hr1
  intro k
  induction k with
  | zero =>
    intro j
    simpa only [pow_zero] using err_zero_le h0.le hδ f j
  | succ k ih =>
    intro j
    obtain ⟨i, hi⟩ := site_unary_diff h1.le u k j
    calc
      err δ f (k + 1) j ≤ jexpect δ f k (fun x x' => r * differ (x i) (x' i)) := by
        rw [err_succ]
        exact jexpect_mono h0.le hδ f k hi
      _ = r * err δ f k i := jexpect_const_mul δ f k _ _
      _ ≤ r * r ^ k := mul_le_mul_of_nonneg_left (ih i) hr0
      _ = r ^ (k + 1) := by rw [pow_succ, mul_comm]

private def bit (b : Bool) : ℝ := if b then 1 else 0

private lemma bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> norm_num [bit]

private lemma bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> norm_num [bit]

private def copyProb (δ : ℝ) (b : Bool) : ℝ := δ + (1 - 2 * δ) * bit b

private lemma p1_copy_true (δ : ℝ) (a : Bool) : p1 δ id a true = copyProb δ a := by
  cases a <;> simp [p1, w, copyProb, bit]
  ring

private lemma p2_and_true (δ : ℝ) (a c : Bool) :
    p2 δ (· && ·) a c true = copyProb δ a * copyProb δ c := by
  cases a <;> cases c <;> simp [p2, w, copyProb, bit] <;> ring_nf <;> simp

private def parents (k : ℕ) (j : Fin (k + 2)) : List (Fin (k + 1)) :=
  if j.val = 0 then [0] else if j.val = k + 1 then [Fin.last k] else [left k j, right k j]

private lemma parents_ne_nil (k : ℕ) (j : Fin (k + 2)) : parents k j ≠ [] := by
  unfold parents
  split_ifs <;> simp

private lemma site_and_true (δ : ℝ) (k : ℕ) (x : Row k) (j : Fin (k + 2)) :
    site δ (· && ·) k x j true = ((parents k j).map fun i => copyProb δ (x i)).prod := by
  unfold site parents
  split_ifs <;> simp [p1_copy_true, p2_and_true]

private lemma site_and_mono {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (k : ℕ)
    (x x' : Row k) (h : ∀ i, x' i ≤ x i) (j : Fin (k + 2)) :
    site δ (· && ·) k x' j true ≤ site δ (· && ·) k x j true := by
  have hm (i : Fin (k + 1)) : copyProb δ (x' i) ≤ copyProb δ (x i) := by
    have hi := h i
    cases hx : x i <;> cases hx' : x' i <;> simp [hx, hx', copyProb, bit, show ¬ true ≤ false by decide] at hi ⊢
    linarith
  have hn (a : Bool) : 0 ≤ copyProb δ a := by
    cases a <;> simp [copyProb, bit] <;> linarith
  unfold site
  split_ifs
  · simpa only [p1_copy_true] using hm 0
  · simpa only [p1_copy_true] using hm (Fin.last k)
  · rw [p2_and_true, p2_and_true]
    exact mul_le_mul (hm _) (hm _) (hn _) (hn _)

private lemma joint_and_zero (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    ∀ (k : ℕ) (x x' : Row k), (¬ ∀ i, x' i ≤ x i) → joint δ (· && ·) k x x' = 0
  | 0, x, x', h => by
    have bad : ¬ x' 0 ≤ x 0 := by
      intro hh
      apply h
      intro i
      fin_cases i
      exact hh
    cases hx : x 0 <;> cases hx' : x' 0 <;> simp [hx, hx', joint, law] at bad ⊢
  | k + 1, y, y', h => by
    classical
    obtain ⟨j, hj⟩ := not_forall.mp h
    have hy : y j = false ∧ y' j = true := by
      cases hy : y j <;> cases hy' : y' j
      all_goals first | exact ⟨rfl, rfl⟩ | (rw [hy, hy'] at hj; exact False.elim (hj (by decide)))
    simp only [joint]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro x' _
    by_cases hx : ∀ i, x' i ≤ x i
    · have hsite := site_and_mono h0 h1 k x x' hx j
      have hz : coupledTrans δ (· && ·) k x x' y y' = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp only [hy.1, hy.2, couple, max_eq_right (sub_nonpos.mpr hsite)]
      rw [hz, mul_zero]
    · rw [joint_and_zero δ h0 h1 k x x' hx, zero_mul]

private def monomial {ι : Type*} (s : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ s, bit (x i)

private lemma monomial_insert {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (x : ι → Bool) :
    monomial s x * bit (x i) = monomial (insert i s) x := by
  by_cases hi : i ∈ s
  · rw [Finset.insert_eq_of_mem hi]
    cases hxi : x i
    · have hz : monomial s x = 0 := Finset.prod_eq_zero hi (by simp [bit, hxi])
      simp [hz]
    · simp [bit]
  · unfold monomial
    rw [Finset.prod_insert hi, mul_comm]

private lemma trans_monomial (δ : ℝ) (f : Gate) (k : ℕ) (x : Row k) (s : Finset (Fin (k + 2))) :
    ∑ y : Row (k + 1), OMA.S_arxiv_2010_01390.trans δ id f k x y * monomial s y =
      ∏ j ∈ s, site δ f k x j true := by
  have h (y : Row (k + 1)) :
      OMA.S_arxiv_2010_01390.trans δ id f k x y * monomial s y =
        ∏ j, (site δ f k x j (y j) * if j ∈ s then bit (y j) else 1) := by
    rw [trans_site, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  have hs (j : Fin (k + 2)) :
      (∑ b : Bool, site δ f k x j b * if j ∈ s then bit b else 1) =
        if j ∈ s then site δ f k x j true else 1 := by
    by_cases hj : j ∈ s
    · simp [hj, bit]
    · simp only [if_neg hj, mul_one, site_sum]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun j b => site δ f k x j b * if j ∈ s then bit b else 1)]
  simp_rw [hs]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

private def andMoment (δ : ℝ) (k : ℕ) (s : Finset (Fin (k + 1))) : ℝ :=
  ∑ x : Row k, signed δ (· && ·) k x * monomial s x

private lemma andMoment_succ (δ : ℝ) (k : ℕ) (s : Finset (Fin (k + 2))) :
    andMoment δ (k + 1) s =
      ∑ x : Row k, signed δ (· && ·) k x * ∏ j ∈ s, site δ (· && ·) k x j true := by
  simp only [andMoment, signed_succ, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, trans_monomial]

private lemma prod_flatten {α β : Type*} (l : List α) (parents : α → List β) (g : β → ℝ) :
    ((l.flatMap parents).map g).prod = (l.map fun a => ((parents a).map g).prod).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

/-- Expanding a noisy factor either keeps its parent in the conjunction or drops it. -/
private lemma noisy_product_bound {ι : Type*} [DecidableEq ι] [Fintype ι] {δ M : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (W : (ι → Bool) → ℝ)
    (hW : ∀ s, ∑ x : ι → Bool, W x * monomial s x ≤ M)
    (l : List ι) (s : Finset ι) :
    ∑ x : ι → Bool, W x * monomial s x * (l.map fun i => copyProb δ (x i)).prod ≤
      (1 - δ) ^ l.length * M := by
  induction l generalizing s with
  | nil => simpa only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, mul_one, one_mul] using hW s
  | cons i l ih =>
    let P (x : ι → Bool) := (l.map fun i => copyProb δ (x i)).prod
    have he (x : ι → Bool) :
        W x * monomial s x * copyProb δ (x i) * P x =
          δ * (W x * monomial s x * P x) +
            (1 - 2 * δ) * (W x * monomial (insert i s) x * P x) := by
      rw [← monomial_insert]
      unfold copyProb
      ring
    change (∑ x : ι → Bool, W x * monomial s x * (copyProb δ (x i) * P x)) ≤ _
    simp_rw [← mul_assoc, he]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      _ ≤ δ * ((1 - δ) ^ l.length * M) + (1 - 2 * δ) * ((1 - δ) ^ l.length * M) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih s) h0) (mul_le_mul_of_nonneg_left (ih (insert i s)) (by linarith))
      _ = _ := by rw [List.length_cons, pow_succ]; ring

private lemma andMoment_bound {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (k : ℕ)
    (s : Finset (Fin (k + 1))) : andMoment δ k s ≤ (1 - δ) ^ k := by
  induction k with
  | zero =>
    have hp (x : Row 0) : 0 ≤ monomial s x := Finset.prod_nonneg fun _ _ => bit_nonneg _
    have hl (x : Row 0) : monomial s x ≤ 1 := by
      exact Finset.prod_le_one (fun _ _ => bit_nonneg _) (fun _ _ => bit_le_one _)
    calc
      andMoment δ 0 s ≤ ∑ x : Row 0, law δ id (· && ·) 0 true x := by
        apply Finset.sum_le_sum
        intro x _
        simp only [signed, law]
        split_ifs <;> linarith [hp x, hl x]
      _ = _ := by rw [law_total, pow_zero]
  | succ k ih =>
    by_cases hs : s = ∅
    · subst s
      simp only [andMoment, monomial, Finset.prod_empty, mul_one, signed, Finset.sum_sub_distrib,
        law_total, sub_self]
      exact pow_nonneg (by linarith) _
    · let l := s.toList.flatMap (parents k)
      have hl : 1 ≤ l.length := by
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        have hne : l ≠ [] := by
          intro h
          exact parents_ne_nil k j (List.flatMap_eq_nil_iff.mp h j (Finset.mem_toList.mpr hj))
        cases hh : l with
        | nil => exact False.elim (hne hh)
        | cons i l' => simp
      have he (x : Row k) :
          (∏ j ∈ s, site δ (· && ·) k x j true) = (l.map fun i => copyProb δ (x i)).prod := by
        simp only [site_and_true, l, prod_flatten, Finset.prod_map_toList]
      rw [andMoment_succ]
      simp_rw [he]
      have h := noisy_product_bound h0.le h1.le (signed δ (· && ·) k) ih l ∅
      simp only [monomial, Finset.prod_empty, mul_one] at h
      refine h.trans ?_
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [pow_one] using
          pow_le_pow_of_le_one (show 0 ≤ 1 - δ by linarith) (show 1 - δ ≤ 1 by linarith) hl)
        (pow_nonneg (by linarith) _) |>.trans_eq (mul_comm _ _)

private lemma err_and_moment {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (k : ℕ)
    (j : Fin (k + 1)) : err δ (· && ·) k j = andMoment δ k {j} := by
  let f : Gate := (· && ·)
  calc
    err δ f k j = jexpect δ f k (fun x x' => bit (x j) - bit (x' j)) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro x' _
      by_cases h : ∀ i, x' i ≤ x i
      · have hj := h j
        cases hx : x j <;> cases hx' : x' j <;> simp [hx, hx', bit, differ, show ¬ true ≤ false by decide] at hj ⊢
      · simp only [f, joint_and_zero δ h0 h1 k x x' h, zero_mul]
    _ = _ := by
      have he :
          jexpect δ f k (fun x x' => bit (x j) - bit (x' j)) =
            jexpect δ f k (fun x _ => bit (x j)) - jexpect δ f k (fun _ x' => bit (x' j)) := by
        simp only [jexpect, mul_sub, Finset.sum_sub_distrib]
      simp only [he, jexpect_left, jexpect_right, andMoment, signed, monomial,
        Finset.prod_singleton, sub_mul, Finset.sum_sub_distrib, f]

private lemma tendsto_and {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    Tendsto (tv δ id (· && ·)) atTop (𝓝 0) := by
  apply tendsto_of_err h0.le (by linarith) _ (show 0 ≤ 1 - δ by linarith) (by linarith)
  intro k j
  rw [err_and_moment h0.le h1.le]
  exact andMoment_bound h0 h1 k {j}

/-- The noiseless XOR update, extended by zero to the integer line. -/
private def evolve : ℕ → (ℤ → Bool) → ℤ → Bool
  | 0, s, j => s j
  | n + 1, s, j => evolve n s (j - 1) ^^ evolve n s j

private lemma evolve_add (a b : ℕ) (s : ℤ → Bool) (j : ℤ) :
    evolve (a + b) s j = evolve a (evolve b s) j := by
  induction a generalizing j with
  | zero => simp [evolve]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [evolve, ih]

private lemma xor_cancel_middle (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

private lemma evolve_power (m : ℕ) (s : ℤ → Bool) (j : ℤ) :
    evolve (2 ^ m) s j = (s (j - (2 ^ m : ℕ)) ^^ s j) := by
  induction m generalizing s j with
  | zero => simp [evolve]
  | succ m ih =>
    rw [pow_succ, Nat.mul_two, evolve_add]
    simp only [ih, Nat.cast_add, sub_sub, xor_cancel_middle]

private def signal (k : ℕ) (j : ℤ) : Bool := evolve k (fun i => decide (i = 0)) j

private lemma signal_succ (k : ℕ) (j : ℤ) :
    signal (k + 1) j = (signal k (j - 1) ^^ signal k j) := rfl

private lemma signal_outside (k : ℕ) (j : ℤ) (h : j < 0 ∨ (k : ℤ) < j) : signal k j = false := by
  induction k generalizing j with
  | zero =>
    have hj : j ≠ 0 := by omega
    simp [signal, evolve, hj]
  | succ k ih =>
    have hp : j - 1 < 0 ∨ (k : ℤ) < j - 1 := by omega
    have hc : j < 0 ∨ (k : ℤ) < j := by omega
    rw [signal_succ, ih _ hp, ih _ hc]
    rfl

private lemma signal_power_interior (m k : ℕ) (hk : k + 1 = 2 ^ m) (j : Fin (k + 2))
    (h0 : j.val ≠ 0) (h1 : j.val ≠ k + 1) : signal (k + 1) j.val = false := by
  have ha : (j.val : ℤ) - ((2 ^ m : ℕ) : ℤ) ≠ 0 := by omega
  have hb : (j.val : ℤ) ≠ 0 := by omega
  simp only [signal, hk, evolve_power, ha, hb, decide_false, Bool.xor_false]

private lemma xor_involutive (a b : Bool) : ((a ^^ b) ^^ b) = a := by
  cases a <;> cases b <;> decide

private def shift (k : ℕ) : Row k ≃ Row k where
  toFun x j := x j ^^ signal k j.val
  invFun x j := x j ^^ signal k j.val
  left_inv x := funext fun j => xor_involutive (x j) (signal k j.val)
  right_inv x := funext fun j => xor_involutive (x j) (signal k j.val)

private lemma shift_apply (k : ℕ) (x : Row k) (j : Fin (k + 1)) :
    shift k x j = (x j ^^ signal k j.val) := rfl

private lemma shift_twice (k : ℕ) (x : Row k) : shift k (shift k x) = x :=
  (shift k).left_inv x

private lemma p1_xor (δ : ℝ) (a b s : Bool) :
    p1 δ id (a ^^ s) (b ^^ s) = p1 δ id a b := by
  cases a <;> cases b <;> cases s <;> simp [p1, w]

private lemma p2_xor (δ : ℝ) (a c b u v : Bool) :
    p2 δ (· ^^ ·) (a ^^ u) (c ^^ v) (b ^^ (u ^^ v)) = p2 δ (· ^^ ·) a c b := by
  cases a <;> cases c <;> cases b <;> cases u <;> cases v <;> simp [p2, w]

private lemma site_xor_shift (δ : ℝ) (k : ℕ) (x : Row k) (j : Fin (k + 2)) (b : Bool) :
    site δ (· ^^ ·) k (shift k x) j (b ^^ signal (k + 1) j.val) =
      site δ (· ^^ ·) k x j b := by
  by_cases hj : j.val = 0
  · have hs : signal (k + 1) j.val = signal k (0 : ℤ) := by
      rw [hj, signal_succ, signal_outside k _ (Or.inl (by norm_num))]
      simp
    simpa only [site, if_pos hj, hs, shift_apply, Fin.val_zero, Nat.cast_zero] using
      p1_xor δ (x 0) b (signal k 0)
  by_cases hj' : j.val = k + 1
  · have he : (j.val : ℤ) - 1 = (k : ℤ) := by omega
    have hs : signal (k + 1) j.val = signal k k := by
      have hz := signal_outside k (j.val : ℤ) (Or.inr (by omega))
      rw [signal_succ, he, hz, Bool.xor_false]
    simpa only [site, if_neg hj, if_pos hj', hs, shift_apply, Fin.val_last] using
      p1_xor δ (x (Fin.last k)) b (signal k k)
  · have hl : ((left k j).val : ℤ) = (j.val : ℤ) - 1 := by
      change ((j.val - 1 : ℕ) : ℤ) = _
      omega
    have hr : (right k j).val = j.val := min_eq_left (by omega)
    simp only [site, if_neg hj, if_neg hj', shift_apply, hl, hr, signal_succ, p2_xor]

private lemma trans_xor_shift (δ : ℝ) (k : ℕ) (x : Row k) (y : Row (k + 1)) :
    OMA.S_arxiv_2010_01390.trans δ id (· ^^ ·) k (shift k x) (shift (k + 1) y) =
      OMA.S_arxiv_2010_01390.trans δ id (· ^^ ·) k x y := by
  simp only [trans_site, shift_apply, site_xor_shift]

private lemma law_xor_shift (δ : ℝ) :
    ∀ (k : ℕ) (b : Bool) (x : Row k),
      law δ id (· ^^ ·) k b x = law δ id (· ^^ ·) k (!b) (shift k x)
  | 0, b, x => by
    cases b <;> cases hx : x 0 <;> simp [law, shift_apply, signal, evolve, hx]
  | k + 1, b, y => by
    simp only [law]
    refine Fintype.sum_equiv (shift k) _ _ (fun x => ?_)
    rw [trans_xor_shift, ← law_xor_shift δ k b x]

private lemma signed_xor_shift (δ : ℝ) (k : ℕ) (x : Row k) :
    signed δ (· ^^ ·) k (shift k x) = -signed δ (· ^^ ·) k x := by
  have ht := law_xor_shift δ k true x
  have hf := law_xor_shift δ k false x
  change law δ id (· ^^ ·) k true x = law δ id (· ^^ ·) k false (shift k x) at ht
  change law δ id (· ^^ ·) k false x = law δ id (· ^^ ·) k true (shift k x) at hf
  unfold signed
  rw [← ht, ← hf, neg_sub]

/-- Pair opposite signed masses before applying the triangle inequality. -/
private lemma tv_succ_pair_le (δ : ℝ) (f : Gate) (k : ℕ) (c : ℝ) (e : Row k ≃ Row k)
    (hs : ∀ x, signed δ f k (e x) = -signed δ f k x)
    (h : ∀ x, (∑ y : Row (k + 1),
      |OMA.S_arxiv_2010_01390.trans δ id f k x y - OMA.S_arxiv_2010_01390.trans δ id f k (e x) y|)
      ≤ 2 * c) : tv δ id f (k + 1) ≤ c * tv δ id f k := by
  let K := OMA.S_arxiv_2010_01390.trans δ id f k
  let s := signed δ f k
  have hpair (y : Row (k + 1)) :
      signed δ f (k + 1) y = (1 / 2) * ∑ x : Row k, s x * (K x y - K (e x) y) := by
    have he : (∑ x : Row k, s (e x) * K (e x) y) = ∑ x : Row k, s x * K x y :=
      Equiv.sum_comp e (fun x => s x * K x y)
    change (∑ x : Row k, signed δ f k (e x) * K (e x) y) = _ at he
    simp only [hs, neg_mul, Finset.sum_neg_distrib] at he
    change -(∑ x : Row k, s x * K (e x) y) = _ at he
    rw [signed_succ]
    change (∑ x : Row k, s x * K x y) = _
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  change (1 / 2) * (∑ y, |signed δ f (k + 1) y|) ≤ c * ((1 / 2) * ∑ x, |s x|)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ y : Row (k + 1), ∑ x : Row k, |s x| * ((1 / 2) * |K x y - K (e x) y|) := by
      apply Finset.sum_le_sum
      intro y _
      rw [hpair, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans_eq ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [abs_mul]; ring
    _ = ∑ x : Row k, |s x| * ((1 / 2) * ∑ y : Row (k + 1), |K x y - K (e x) y|) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      simp only [Finset.mul_sum]
    _ ≤ ∑ x : Row k, |s x| * c := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (by linarith [h x]) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

private lemma prod_boundary (k : ℕ) (g : Fin (k + 2) → ℝ) :
    (∏ j, g j) = g 0 * (∏ j : Fin k, g j.castSucc.succ) * g (Fin.last (k + 1)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, mul_assoc]
  rfl

private lemma boundary_scale {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (a a' b : Bool) :
    δ * p1 δ id a b ≤ p1 δ id a' b := by
  have hup : p1 δ id a b ≤ 1 := by cases a <;> cases b <;> simp [p1, w] <;> linarith
  have hlo : δ ≤ p1 δ id a' b := by cases a' <;> cases b <;> simp [p1, w] <;> linarith
  calc
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hup h0
    _ = δ := mul_one _
    _ ≤ _ := hlo

/-- At powers of two the paired rows have identical interior transition factors. -/
private lemma xor_minorant {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (m k : ℕ) (hk : k + 1 = 2 ^ m) (x : Row k) (y : Row (k + 1)) :
    δ ^ 2 * OMA.S_arxiv_2010_01390.trans δ id (· ^^ ·) k x y ≤
      OMA.S_arxiv_2010_01390.trans δ id (· ^^ ·) k (shift k x) y := by
  let A (j : Fin (k + 2)) := site δ (· ^^ ·) k x j (y j)
  let B (j : Fin (k + 2)) := site δ (· ^^ ·) k (shift k x) j (y j)
  have hδ : δ ≤ 1 := by linarith
  have hA (j : Fin (k + 2)) : 0 ≤ A j := site_nonneg h0 hδ _ _ _ _ _
  have hB (j : Fin (k + 2)) : 0 ≤ B j := site_nonneg h0 hδ _ _ _ _ _
  have hlo : δ * A 0 ≤ B 0 := by
    simpa [A, B, site] using boundary_scale h0 h1 (x 0) (shift k x 0) (y 0)
  have hhi : δ * A (Fin.last (k + 1)) ≤ B (Fin.last (k + 1)) := by
    simpa [A, B, site] using boundary_scale h0 h1 (x (Fin.last k))
      (shift k x (Fin.last k)) (y (Fin.last (k + 1)))
  have heq (j : Fin k) : B j.castSucc.succ = A j.castSucc.succ := by
    have hz : signal (k + 1) j.castSucc.succ.val = false := by
      apply signal_power_interior m k hk
      · simp
      · simp only [Fin.val_succ, Fin.val_castSucc]
        omega
    simpa only [hz, Bool.xor_false] using site_xor_shift δ k x j.castSucc.succ (y j.castSucc.succ)
  let P := ∏ j : Fin k, A j.castSucc.succ
  have hP : 0 ≤ P := Finset.prod_nonneg fun j _ => hA _
  have hprod : (∏ j : Fin k, B j.castSucc.succ) = P :=
    Finset.prod_congr rfl fun j _ => heq j
  simp only [trans_site]
  change δ ^ 2 * (∏ j, A j) ≤ ∏ j, B j
  rw [prod_boundary, prod_boundary, hprod]
  calc
    _ = (δ * A 0) * P * (δ * A (Fin.last (k + 1))) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hlo hP) hhi
      (mul_nonneg h0 (hA _)) (mul_nonneg (hB _) hP)

private lemma tv_xor_checkpoint {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2)
    (m k : ℕ) (hk : k + 1 = 2 ^ m) :
    tv δ id (· ^^ ·) (k + 1) ≤ (1 - δ ^ 2) * tv δ id (· ^^ ·) k := by
  have hδ : δ ≤ 1 := by linarith
  have hc : 0 ≤ 1 - δ ^ 2 := by nlinarith
  apply tv_succ_pair_le δ (· ^^ ·) k (1 - δ ^ 2) (shift k) (signed_xor_shift δ k)
  intro x
  let K := OMA.S_arxiv_2010_01390.trans δ id (· ^^ ·) k
  have h (y : Row (k + 1)) :
      |K x y - K (shift k x) y| ≤ (1 - δ ^ 2) * (K x y + K (shift k x) y) := by
    have hxy : δ ^ 2 * K x y ≤ K (shift k x) y := xor_minorant h0.le h1.le m k hk x y
    have hyx : δ ^ 2 * K (shift k x) y ≤ K x y := by
      simpa only [shift_twice] using xor_minorant h0.le h1.le m k hk (shift k x) y
    have hnon₁ : 0 ≤ (1 - δ ^ 2) * K x y :=
      mul_nonneg hc (trans_nonneg h0.le hδ _ _ _ _)
    have hnon₂ : 0 ≤ (1 - δ ^ 2) * K (shift k x) y :=
      mul_nonneg hc (trans_nonneg h0.le hδ _ _ _ _)
    rw [abs_le]
    constructor <;> linarith only [hxy, hyx, hnon₁, hnon₂]
  change (∑ y, |K x y - K (shift k x) y|) ≤ _
  calc
    _ ≤ ∑ y, (1 - δ ^ 2) * (K x y + K (shift k x) y) := Finset.sum_le_sum fun y _ => h y
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, K, trans_sum]
      ring

private lemma tendsto_xor {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    Tendsto (tv δ id (· ^^ ·)) atTop (𝓝 0) := by
  let t := tv δ id (· ^^ ·)
  let c := 1 - δ ^ 2
  have hc0 : 0 ≤ c := by dsimp [c]; nlinarith
  have hc1 : c < 1 := by dsimp [c]; nlinarith [sq_pos_of_pos h0]
  have hanti : Antitone t := antitone_nat_of_succ_le (tv_succ_le h0.le (by linarith) _)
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
        _ ≤ c * t k := tv_xor_checkpoint h0 h1 (m + 1) k hk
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
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hc0 _) (tv_nonneg δ _ _))] at h
  refine ⟨2 ^ m, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tv_nonneg δ _ _)]
  exact (hanti hn).trans_lt ((hbound m).trans_lt hb)

end

end GridH1

theorem OMA.solution : OMA.R_arxiv_2010_01390_R1.H1 := by
  intro δ h0 h1
  exact ⟨GridH1.tendsto_and h0 h1, GridH1.tendsto_xor h0 h1,
    GridH1.tendsto_unary h0 h1 id, GridH1.tendsto_unary h0 h1 Bool.not⟩
