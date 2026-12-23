import FormalConjectures.ErdosProblems.«1152»
import Mathlib

/-!
# Erdős Problem 1152

Adapted from Miles Wiesenthal, "Divergence of polynomial interpolation with sublinear
excess degree", https://github.com/wiesenthal/erdos-1152 (file `Solution.lean`),
licensed under the Apache License 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The author reports AI assistance (Astra 6.3) in developing the argument and the Lean proof.
Changes: removed `module`/`public` keywords for the pinned non-module checkout, the namespace
`Erdos1152` renamed to `W1152`, `#print`/`#check` commands dropped, and a final wrapper
`OMA.solution` added. The statement is that of Formal Conjectures
(Copyright 2026 The Formal Conjectures Authors, Apache License 2.0).
-/
section
/- Cauchy.lean -/
section
noncomputable section
open Matrix
namespace W1152

/-- Elimination of the first column, splitting off arbitrary row and column factors. -/
theorem pivot {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n → ℝ)
    (h0 : A 0 0 ≠ 0)
    (h : ∀ i j, A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ =
        r i * (c j * B i j)) :
    A.det = A 0 0 * ((∏ i, r i) * ((∏ j, c j) * B.det)) := by
  let k : Fin (n+1) → ℝ := fun i => if i = 0 then 0 else -(A i 0 / A 0 0)
  let M := Matrix.of (fun i j => A i j + k i * A 0 j)
  have he : M.det = A.det :=
    det_eq_of_forall_row_eq_smul_add_const k 0 (by simp [k]) (by intros; rfl)
  have hm : M.submatrix Fin.succ Fin.succ =
      Matrix.of (fun i j => r i * (c j * B i j)) := by
    ext i j
    simpa [M,k,sub_eq_add_neg] using h i j
  rw [← he, Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · rw [Fin.succAbove_zero,hm, ← Matrix.det_mul_row c B, ← Matrix.det_mul_column]
    simp [M,k]
  · intro i _ hi
    have hz : M i 0 = 0 := by
      simp [M,k,hi,div_mul_cancel₀ _ h0]
    rw [hz,mul_zero,zero_mul]
  · simp

def cauchyM {n : ℕ} (t u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1 / (t i - u j)

def cross (a b x y : ℝ) := (a-b)*(x-y) / ((a-y)*(x-b))

def pairs : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _ => 1
  | n+1, t, u => (∏ i : Fin n, cross (t 0) (t i.succ) (u 0) (u i.succ)) *
      pairs (t ∘ Fin.succ) (u ∘ Fin.succ)

theorem cauchy_det {n : ℕ} (t u : Fin n → ℝ) (hu : ∀ i j, t i ≠ u j) :
    (cauchyM t u).det = (∏ i, 1 / (t i-u i)) * pairs t u := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    let r := fun i : Fin n => (t 0 - t i.succ) / (u 0 - t i.succ)
    let c := fun j : Fin n => (u 0 - u j.succ) / (t 0 - u j.succ)
    have he := pivot (cauchyM t u) (cauchyM (t ∘ Fin.succ) (u ∘ Fin.succ)) r c
      (by simp [cauchyM, sub_ne_zero.mpr (hu 0 0)]) (by
        intro i j
        simp only [cauchyM,Matrix.of_apply, Function.comp_apply,r,c]
        have h1 := sub_ne_zero.mpr (hu i.succ j.succ)
        have h2 := sub_ne_zero.mpr (hu i.succ 0)
        have h3 := sub_ne_zero.mpr (hu 0 0)
        have h4 := sub_ne_zero.mpr (hu 0 j.succ)
        have h5 := sub_ne_zero.mpr (hu i.succ 0).symm
        field_simp
        ring)
    rw [he, ih (t ∘ Fin.succ) (u ∘ Fin.succ) (fun i j => hu i.succ j.succ), Fin.prod_univ_succ (fun i => 1 / (t i-u i)),pairs]
    have hp : (∏ i : Fin n, cross (t 0) (t i.succ) (u 0) (u i.succ)) =
        (∏ i, r i) * ∏ i, c i := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simp only [cross,r,c,div_eq_mul_inv,_root_.mul_inv_rev]
      ring
    rw [hp]
    change 1 / (t 0 - u 0) * _ = _
    simp only [Function.comp_apply]
    ring

/-- Multilinear expansion over independent finite column choices. -/
theorem det_groups {ι α : Type} [DecidableEq ι] [Fintype ι] (U : ι → Finset α)
    (col : ι → ι → α → ℝ) :
    (Matrix.of fun i j => ∑ a ∈ U j, col i j a).det =
    ∑ u ∈ Fintype.piFinset U, (Matrix.of fun i j => col i j (u j)).det := by
  simp only [Matrix.det_apply, Matrix.of_apply, Finset.prod_univ_sum U
    (fun j a => col _ j a)]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum]

/-- The normalized matrix after elimination at auxiliary sites indexed by J. -/
def reduced {n : ℕ} {J : Type} [Fintype J] (t u : Fin n → ℝ) (y : J → ℝ)
    (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (∏ l, (t i - y l)) *
    ((a j * (t j - u j) / (∏ l, (u j - y l))) * (1 / (t i - u j)))

theorem reduced_det {n : ℕ} {J : Type} [Fintype J] (t u : Fin n → ℝ) (y : J → ℝ)
    (a : Fin n → ℝ) (hu : ∀ i j, t i ≠ u j) :
    (reduced t u y a).det = (∏ i, a i) * pairs t u *
      ∏ i, ∏ l, (t i - y l) / (u i - y l) := by
  let r := fun i => ∏ l, (t i - y l)
  let c := fun j => a j * (t j - u j) / (∏ l, (u j - y l))
  change (Matrix.of fun i j => r i * (Matrix.of
    (fun k j => c j * cauchyM t u k j)) i j).det = _
  rw [Matrix.det_mul_column, Matrix.det_mul_row, cauchy_det t u hu]
  simp only [r, c, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hne : (∏ i, (t i - u i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hu i i)
  rw [Finset.prod_const_one]
  simp only [div_eq_mul_inv]
  generalize (∏ i, (t i - u i)) = z at *
  field_simp

theorem grouped_lower {n : ℕ} {J : Type} [Fintype J] (t : Fin n → ℝ) (y : J → ℝ)
    (U : Fin n → Finset ℝ) (a : Fin n → ℝ → ℝ)
    (ha : ∀ i, ∀ x ∈ U i, 0 ≤ a i x)
    (hu : ∀ i j, ∀ x ∈ U j, t i ≠ x)
    (L : ℝ) (geom : ∀ u ∈ Fintype.piFinset U,
      L ≤ pairs t u * ∏ i, ∏ l, (t i - y l) / (u i - y l)) :
    L * (∏ i, ∑ x ∈ U i, a i x) ≤
    (Matrix.of fun i j => ∑ x ∈ U j, (∏ l, (t i - y l)) *
      ((a j x * (t j - x) / (∏ l, (x - y l))) * (1 / (t i - x)))).det := by
  rw [Finset.prod_univ_sum, Finset.mul_sum, det_groups]
  apply Finset.sum_le_sum
  intro u h
  have hm := Fintype.mem_piFinset.mp h
  change L * (∏ i, a i (u i)) ≤ (reduced t u y (fun i => a i (u i))).det
  rw [reduced_det t u y _ (fun i j => hu i j _ (hm j)), mul_assoc, mul_comm L]
  exact mul_le_mul_of_nonneg_left (geom u h) (Finset.prod_nonneg fun i _ => ha i _ (hm i))

end W1152
end
end

/- Energy.lean -/
section
open Finset
noncomputable section
namespace W1152

def K (a b : ℝ) : ℝ := 1 / (a-b)

theorem triple (a b c : ℝ) :
    K a b * K a c + K b a * K b c + K c a * K c b =
      (if b = c then K a b ^ 2 else 0) +
      (if a = c then K b a ^ 2 else 0) +
      (if a = b then K c a ^ 2 else 0) := by
  by_cases hab : a = b
  · subst b
    by_cases h : a = c
    · subst c; simp [K]
    simp [K,h,pow_two]
  by_cases hac : a = c
  · subst c; simp [K,hab,Ne.symm hab,pow_two]
  by_cases hbc : b = c
  · subst c; simp [K,hab,pow_two]
  simp only [hab,hac,hbc,ite_false,K]
  rw [show b - a = -(a-b) by ring, show c - a = -(a-c) by ring,
      show c - b = -(b-c) by ring]
  have h1 := sub_ne_zero.mpr hab
  have h2 := sub_ne_zero.mpr hac
  have h3 := sub_ne_zero.mpr hbc
  field_simp
  ring

variable {ι : Type} [DecidableEq ι]

theorem energy (t : ι → ℝ) (ht : Function.Injective t) (s : Finset ι) :
    (∑ i ∈ s, (∑ j ∈ s, K (t i) (t j))^2) =
      ∑ i ∈ s, ∑ j ∈ s, K (t i) (t j)^2 := by
  let A := fun i j k => K (t i) (t j) * K (t i) (t k)
  let B := fun i j k => if j = k then K (t i) (t j)^2 else 0
  have aux (f : ι → ι → ι → ℝ) :
      (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, (f i j k + f j i k + f k i j)) =
      3 * ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f i j k := by
    have h1 : (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f j i k) =
        ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f i j k := sum_comm
    have h2 : (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f k i j) =
        ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f i j k := by
      conv_lhs => arg 2; ext i; rw [sum_comm]
      rw [sum_comm]
    simp only [sum_add_distrib,h1,h2]
    ring
  have e : (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, A i j k) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, B i j k := by
    apply mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0)
    rw [← aux A, ← aux B]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simpa only [ht.eq_iff,A,B] using triple (t i) (t j) (t k)
  simp only [pow_two,sum_mul,mul_sum]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  change (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, A i j k) = _
  rw [e]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  simp [B,hj,pow_two]
end W1152
end
end

/- Separation.lean -/
section
noncomputable section
open Finset
namespace W1152

theorem cross_lower {a b x y d : ℝ} (hd : 1 ≤ d)
    (hab : 10*d ≤ b-a) (hx : |x-a| ≤ 1) (hy : |y-b| ≤ 1) :
    d * (d+2) / (d+1)^2 ≤ cross a b x y := by
  obtain ⟨hx1,hx2⟩ := abs_le.mp hx
  obtain ⟨hy1,hy2⟩ := abs_le.mp hy
  have h1 : d+1 ≤ y-a := by linarith
  have h2 : d+1 ≤ b-x := by linarith
  have h3 : (d+1)^2 ≤ (a-y)*(x-b) := by
    rw [show (a-y)*(x-b) = (y-a)*(b-x) by ring, sq]
    exact mul_le_mul h1 h2 (by linarith) (by linarith)
  have h4 : -1 ≤ (x-a)*(y-b) := by
    have he := mul_le_mul hx hy (abs_nonneg _) zero_le_one
    rw [← abs_mul, one_mul] at he
    exact (abs_le.mp he).1
  have h5 : 0 < (d+1)^2 := by positivity
  unfold cross
  rw [div_le_div_iff₀ h5 (h5.trans_le h3)]
  nlinarith only [mul_le_mul_of_nonneg_right h4 h5.le,h3]

theorem telescope (n : ℕ) :
    (∏ i : Fin n, ((i.val:ℝ)+1) * (i.val+1+2 : ℝ) / (i.val+1+1 : ℝ)^2)
      = ((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ,ih]
    field_simp
    ring

def spaced {n : ℕ} (t : Fin n → ℝ) : Prop :=
  ∀ i j, i < j → 10*((j.val:ℝ)-i.val) ≤ t j - t i

theorem pairs_lower {n : ℕ} (t u : Fin n → ℝ) (ht : spaced t)
    (hu : ∀ i, |u i - t i| ≤ 1) : (1/2 : ℝ)^n ≤ pairs t u := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    have hh : spaced (t ∘ Fin.succ) := by
      intro i j hij
      simpa using ht i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    rw [pairs, pow_succ']
    refine mul_le_mul ?_ (ih _ _ hh (fun i => hu i.succ)) (by positivity) ?_
    · have h : (1/2 : ℝ) ≤ ((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
        field_simp
        linarith
      rw [← telescope] at h
      refine h.trans (prod_le_prod (fun i _ => by positivity) (fun i _ => ?_))
      exact cross_lower (by simp) (by simpa using ht 0 i.succ (Fin.succ_pos i))
        (hu 0) (hu i.succ)
    · refine prod_nonneg fun i _ => ?_
      exact le_trans (by positivity) (cross_lower (d := (i.val:ℝ)+1) (by simp)
        (by simpa using ht 0 i.succ (Fin.succ_pos i)) (hu 0) (hu i.succ))
end W1152
end
end

/- Damping.lean -/
section
noncomputable section
open Finset Real
namespace W1152

variable {ι : Type} [DecidableEq ι]

/-- Telescoping along one side, taking out the nearest point first. -/
theorem half_energy (x : ι → ℝ) (h : ∀ i j, i ≠ j → 10 ≤ |x i - x j|)
    (s : Finset ι) (r : ℝ) (hr : 10 ≤ r) (hx : ∀ i ∈ s, r ≤ x i) :
    (∑ i ∈ s, (1 / x i)^2) ≤ 1 / r := by
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0|hs
    · rw [h0,sum_empty]; positivity
    obtain ⟨i,hi,hm⟩ := Finset.exists_min_image s x hs
    have hp := hx i hi
    have h1 : ∀ j ∈ s.erase i, x i + 10 ≤ x j := by
      intro j hj
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      have := h j i hne
      rw [abs_of_nonneg (sub_nonneg.mpr (hm j hj'))] at this
      linarith
    have hi' := ih (s.erase i) (erase_ssubset hi) (x i + 10) (by linarith) h1
    rw [← add_sum_erase _ _ hi]
    have hxi : 0 < x i := by linarith
    have he : (1 / x i)^2 + 1 / (x i+10) ≤ 1 / x i := by
      field_simp
      linarith
    exact (add_le_add le_rfl hi').trans (he.trans (one_div_le_one_div_of_le (by linarith) hp))

theorem energy_bound (x : ι → ℝ) (h : ∀ i j, i ≠ j → 10 ≤ |x i - x j|)
    (s : Finset ι) :
    (∑ i ∈ s, (∑ j ∈ s, K (x i) (x j))^2) ≤ (s.card:ℝ) := by
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hn
    have := h i j hn
    rw [hij,sub_self,abs_zero] at this
    norm_num at this
  rw [energy x hinj]
  calc
    _ ≤ ∑ _i ∈ s, (1:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have hleft := half_energy (fun j => x i - x j)
        (fun j k hjk => by
          rw [show x i - x j - (x i - x k) = x k - x j by ring]
          exact h k j hjk.symm)
        (s.filter fun j => x j < x i) 10 le_rfl (by
          intro j hj
          have hji := (mem_filter.mp hj).2
          simpa [abs_of_pos (sub_pos.mpr hji)] using h i j (fun e => hji.ne (congrArg x e.symm)))
      have hright := half_energy (fun j => x j - x i)
        (fun j k hjk => by simpa using h j k hjk)
        (s.filter fun j => ¬ x j < x i ∧ j ≠ i) 10 le_rfl (by
          intro j hj
          have hji := (mem_filter.mp hj).2
          simpa [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hji.1))] using h j i hji.2)
      rw [sum_filter] at hleft hright
      have he : (∑ j ∈ s, K (x i) (x j)^2) =
          (∑ j ∈ s, if x j < x i then (1/(x i-x j))^2 else 0) +
          ∑ j ∈ s, if ¬ x j < x i ∧ j ≠ i then (1/(x j-x i))^2 else 0 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst j; simp [K]
        by_cases he : x j < x i
        · simp [K,he]
        simp [K,he,hji]
        rw [show x j - x i = -(x i - x j) by ring,neg_sq]
      rw [he]
      linarith
    _ = _ := by simp

variable {n : ℕ} {J : Type} [Fintype J]

def separated (t : Fin n → ℝ) (y : J → ℝ) : Prop :=
  ∀ i j : Fin n ⊕ J, i ≠ j → 10 ≤ |Sum.elim t y i - Sum.elim t y j|

theorem mixed_energy (t : Fin n → ℝ) (y : J → ℝ) (h : separated t y) :
    ∑ i, |∑ l, K (t i) (y l)| ≤ 3*(n:ℝ) + Fintype.card J := by
  classical
  have hf := energy_bound (Sum.elim t y) h univ
  rw [Fintype.sum_sum_type,card_univ,Fintype.card_sum,Fintype.card_fin,Nat.cast_add] at hf
  have hl := (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans hf
  simp only [Fintype.sum_sum_type,Sum.elim_inl, Sum.elim_inr] at hl
  have ht := energy_bound t (fun i j hij => h (.inl i) (.inl j) (by simp [hij])) univ
  rw [card_univ,Fintype.card_fin] at ht
  have hs (a b : ℝ) : |b| ≤ 1 + (a+b)^2 + a^2 := by
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg (a+b+1/2),sq_nonneg (a-1/2)]
    · nlinarith [sq_nonneg (a+b-1/2),sq_nonneg (a+1/2)]
  refine (sum_le_sum (s := univ) (fun i _ => hs (∑ j, K (t i) (t j)) (∑ l, K (t i) (y l)))).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

theorem ratio_lower (t u y : ℝ) (hu : |u-t| ≤ 1) (hy : 10 ≤ |t-y|) :
    exp (-((u-t)*K t y)) ≤ (t-y)/(u-y) := by
  have hn : t-y ≠ 0 := abs_pos.mp (by linarith)
  have he : (u-y)/(t-y) = (u-t)*K t y + 1 := by unfold K; field_simp; ring
  have hp : 0 < (u-y)/(t-y) := by
    rcases le_abs.mp hy with h|h <;> obtain ⟨h1,h2⟩ := abs_le.mp hu
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  rw [exp_neg,← inv_div]
  simpa only [one_div] using one_div_le_one_div_of_le hp (he.le.trans (add_one_le_exp _))

theorem damping (t u : Fin n → ℝ) (y : J → ℝ) (h : separated t y)
    (hu : ∀ i, |u i - t i| ≤ 1) :
    exp (-(3*(n:ℝ) + Fintype.card J)) ≤ ∏ i, ∏ l, (t i - y l)/(u i - y l) := by
  calc
    _ ≤ exp (-(∑ i, (u i-t i)*(∑ l, K (t i) (y l)))) := by
      apply exp_le_exp.mpr
      apply neg_le_neg
      refine le_trans (sum_le_sum fun i _ => ?_) (mixed_energy t y h)
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hu i)
    _ ≤ _ := by
      rw [← sum_neg_distrib,exp_sum]
      refine prod_le_prod (fun _ _ => (exp_pos _).le) fun i _ => ?_
      rw [mul_sum,← sum_neg_distrib,exp_sum]
      exact prod_le_prod (fun _ _ => (exp_pos _).le) fun l _ =>
        ratio_lower _ _ _ (hu i) (h (.inl i) (.inr l) (by simp))

theorem separated_grouped_lower (t : Fin n → ℝ) (y : J → ℝ)
    (U : Fin n → Finset ℝ) (a : Fin n → ℝ → ℝ)
    (ha : ∀ i, ∀ x ∈ U i, 0 ≤ a i x)
    (hu : ∀ i j, ∀ x ∈ U j, t i ≠ x)
    (ht : spaced t) (h : separated t y) (hd : ∀ j, ∀ x ∈ U j, |x - t j| ≤ 1) :
    ((1/2:ℝ)^n * exp (-(3*(n:ℝ) + Fintype.card J))) * (∏ i, ∑ x ∈ U i, a i x) ≤
    (Matrix.of fun i j => ∑ x ∈ U j, (∏ l, (t i - y l)) *
      ((a j x * (t j - x) / (∏ l, (x - y l))) * (1 / (t i - x)))).det := by
  apply grouped_lower t y U a ha hu
  intro u hm
  have hdu := fun i => hd i (u i) (Fintype.mem_piFinset.mp hm i)
  have hp := pairs_lower t u ht hdu
  exact mul_le_mul hp (damping t u y h hdu) (exp_pos _).le (le_trans (by positivity) hp)

end W1152
end
end

/- Interpolation.lean -/
section
open Polynomial Finset Matrix
noncomputable section
namespace W1152

theorem fresh_factor (S : Finset ℝ) (p q : ℝ[X]) (N : ℕ)
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N)
    (h : ∀ x ∈ S, p.eval x = q.eval x) :
    ∃ r : ℝ[X], r.natDegree ≤ N - S.card ∧
      p - q = (∏ x ∈ S, (X - C x)) * r := by
  have hd : (∏ x ∈ S, (X - C x)) ∣ p - q := by
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hn =>
      pairwise_coprime_X_sub_C (Function.injective_id : Function.Injective (@id ℝ)) hn)
      fun x hx => dvd_iff_isRoot.mpr ?_
    simp [IsRoot,h x hx]
  obtain ⟨r,hr⟩ := hd
  refine ⟨r,?_,hr⟩
  by_cases hz : r = 0
  · simp [hz]
  have hh := (natDegree_sub_le p q).trans (max_le hp hq)
  rw [hr,natDegree_mul (prod_ne_zero_iff.mpr fun x _ => X_sub_C_ne_zero x) hz,
    natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)] at hh
  simp at hh
  omega

variable {n d : ℕ}
def Rval (y : Fin d → ℝ) (x : ℝ) := ∏ l, (x - y l)

theorem correction (y : Fin d → ℝ) (u : ℝ) (hu : Rval y u ≠ 0) :
    ∃ c : Fin d → ℝ, ∀ t : ℝ, t ≠ u →
      1/(t-u) - ∑ l, t^l.val * c l = Rval y t * ((1/Rval y u) * (1/(t-u))) := by
  by_cases hd : d = 0
  · subst d; exact ⟨fun _ => 0,by simp [Rval]⟩
  let P : ℝ[X] := ∏ l, (X - C (y l))
  have he (t : ℝ) : P.eval t = Rval y t := by simp [P,eval_prod,Rval]
  have hdiv : X - C u ∣ P - C (Rval y u) := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot,he]
  obtain ⟨q,hq⟩ := hdiv
  have hn : q.natDegree < d := by
    by_cases hz : q = 0
    · simp [hz,Nat.pos_of_ne_zero hd]
    have hdeg : P.natDegree = d := by
      unfold P
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (y i))]
      simp
    have hb := natDegree_sub_le P (C (Rval y u))
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) hz,hdeg,natDegree_X_sub_C,natDegree_C] at hb
    omega
  refine ⟨fun l => -(q.coeff l.val)/Rval y u,fun t ht => ?_⟩
  have eq := congrArg (Polynomial.eval t) hq
  simp only [eval_sub,eval_C,eval_mul,eval_X,he] at eq
  have hsum : (∑ l : Fin d, t^l.val * (-(q.coeff l.val)/Rval y u)) =
      -(q.eval t)/Rval y u := by
    rw [eval_eq_sum_range' hn,← Fin.sum_univ_eq_sum_range,← sum_neg_distrib,div_eq_mul_inv,Finset.sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [hsum,show Rval y t = (t-u)*q.eval t + Rval y u by linarith]
  have htu := sub_ne_zero.mpr ht
  field_simp
  ring

def groupM {m : ℕ} (z : Fin m → ℝ) (U : Fin n → Finset ℝ)
    (b : Fin n → ℝ → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ x ∈ U j, b j x * (1/(z i-x))

def powers {m : ℕ} (z : Fin m → ℝ) (d : ℕ) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i j => z i ^ j.val

theorem eliminate (y : Fin d → ℝ) (U : Fin n → Finset ℝ) (b : Fin n → ℝ → ℝ)
    (hy : ∀ l j, ∀ x ∈ U j, y l ≠ x) :
    ∃ B : Matrix (Fin d) (Fin n) ℝ, ∀ (m : ℕ) (z : Fin m → ℝ),
      (∀ i j, ∀ x ∈ U j, z i ≠ x) →
      groupM z U b - powers z d * B =
        Matrix.of fun i j => ∑ x ∈ U j, Rval y (z i) *
          ((b j x / Rval y x) * (1/(z i-x))) := by
  choose! c hc using fun (x : ℝ) (hx : Rval y x ≠ 0) => correction y x hx
  refine ⟨Matrix.of fun l j => ∑ x ∈ U j, b j x * c x l, ?_⟩
  intro m z hz
  ext i j
  simp only [groupM,powers,Matrix.sub_apply,Matrix.mul_apply,Matrix.of_apply,Finset.mul_sum]
  rw [Finset.sum_comm (s := univ),← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hr : Rval y x ≠ 0 :=
    prod_ne_zero_iff.mpr fun l _ => sub_ne_zero.mpr (hy l j x hx).symm
  have he := congrArg (fun a => b j x * a) (hc x hr (z i) (hz i j x hx))
  rw [mul_sub,Finset.mul_sum] at he
  convert he using 1
  · congr 1
    exact sum_congr rfl fun l _ => by ring
  · ring

theorem block_det (A : Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin d) ℝ)
    (G B : Matrix (Fin d) (Fin n) ℝ) (V : Matrix (Fin d) (Fin d) ℝ)
    (h : G - V * B = 0) :
    (fromBlocks A P G V).det = (A - P * B).det * V.det := by
  have he : (fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 (-B)
      (1 : Matrix (Fin d) (Fin d) ℝ)).det = 1 := by
    rw [det_fromBlocks_zero₁₂,det_one,det_one,one_mul]
  rw [← mul_one (fromBlocks A P G V).det,← he,← det_mul,fromBlocks_multiply]
  simp only [Matrix.mul_one,Matrix.mul_zero,Matrix.mul_neg,zero_add,← sub_eq_add_neg,h]
  rw [det_fromBlocks_zero₂₁]

/-- Normalized grouped determinant, with the d unrestricted monomial columns
included. Each b is expressed as the desired diagonal weight times t_j - x. -/
theorem grouped_with_powers (t : Fin n → ℝ) (y : Fin d → ℝ)
    (U : Fin n → Finset ℝ) (a : Fin n → ℝ → ℝ)
    (ha : ∀ i, ∀ x ∈ U i, 0 ≤ a i x)
    (hu : ∀ i j, ∀ x ∈ U j, t i ≠ x)
    (ht : spaced t) (h : separated t y) (hd : ∀ j, ∀ x ∈ U j, |x - t j| ≤ 1) :
    let b := fun j x => a j x * (t j - x)
    ((1/2:ℝ)^n * Real.exp (-(3*(n:ℝ) + d))) * (∏ i, ∑ x ∈ U i, a i x) *
      |(powers y d).det| ≤
    |(fromBlocks (groupM t U b) (powers t d) (groupM y U b) (powers y d)).det| := by
  intro b
  have hy : ∀ l j, ∀ x ∈ U j, y l ≠ x := by
    intro l j x hx eq
    have hh : 10 ≤ |y l - t j| := h (.inr l) (.inl j) (by simp)
    rw [eq] at hh
    linarith [hd j x hx]
  obtain ⟨B,hB⟩ := eliminate y U b hy
  have hz : groupM y U b - powers y d * B = 0 := by
    rw [hB d y hy]
    ext i j
    have hr : Rval y (y i) = 0 := prod_eq_zero (mem_univ i) (sub_self _)
    simp [hr]
  rw [block_det _ _ _ B _ hz,hB n t hu,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply le_trans _ (le_abs_self _)
  simpa only [Fintype.card_fin,b,Rval] using separated_grouped_lower t y U a ha hu ht h hd

end W1152
end
end

/- Sampling.lean -/
section
open Finset
namespace W1152

variable {s r q : ℕ}

/-- A finite version of the conditional sampling argument. Each sample tests
all proposals. A proposal can admit an arbitrary family of sets of hits. -/
theorem choose_proposal (k M : ℕ) (hq : 0 < q)
    (bad : Fin q → Finset (Fin s) → Finset (Fin r))
    (bound : ∀ z S, (bad z S).card ≤ M) (rare : 2^s * M * s < r * k) :
    ∃ a : Fin r, ∀ H : Fin q → Finset (Fin s),
      (∀ z, 2*k ≤ (H z).card → ∃ S, a ∈ bad z S) →
      ∑ z, (H z).card < q * (3*k) := by
  classical
  let B := fun z => (univ : Finset (Finset (Fin s))).biUnion (bad z)
  have hb (z : Fin q) : (B z).card ≤ 2^s * M := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _S : Finset (Fin s), M := sum_le_sum fun S _ => bound z S
      _ = _ := by simp
  have hav : (∑ a : Fin r, ∑ z : Fin q, if a ∈ B z then s else 0) <
      ∑ _a : Fin r, q*k := by
    rw [sum_comm]
    calc
      _ < ∑ _z : Fin q, r*k := by
        have : NeZero q := ⟨hq.ne'⟩
        apply sum_lt_sum_of_nonempty univ_nonempty
        intro z _
        rw [← sum_filter,sum_const,smul_eq_mul,show univ.filter (fun a => a ∈ B z) = B z by ext; simp]
        exact lt_of_le_of_lt (Nat.mul_le_mul_right s (hb z)) rare
      _ = _ := by simp; ring
  obtain ⟨a,ha⟩ : ∃ a : Fin r, (∑ z, if a ∈ B z then s else 0) < q*k := by
    by_contra! hn
    exact (not_le.mpr hav) (sum_le_sum fun a _ => hn a)
  refine ⟨a,fun H hH => ?_⟩
  calc
    _ ≤ ∑ z, (2*k + if a ∈ B z then s else 0) := by
      refine sum_le_sum fun z _ => ?_
      by_cases he : 2*k ≤ (H z).card
      · obtain ⟨S,hS⟩ := hH z he
        have hz : a ∈ B z := mem_biUnion.mpr ⟨S,mem_univ _,hS⟩
        rw [if_pos hz]
        have := (H z).card_le_univ
        rw [Fintype.card_fin] at this
        omega
      · omega
    _ < _ := by
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      exact (Nat.add_lt_add_left ha _).trans_eq (by ring)

/-- Separate the two kinds of selected cells before applying the bound. -/
def monochrome (color : Fin s → Bool) (S : Finset (Fin s)) : Prop :=
  ∃ b, ∀ i ∈ S, color i = b

theorem extract_hits (color : Fin s → Bool) (H : Finset (Fin s)) (k : ℕ)
    (h : 2*k ≤ H.card) :
    ∃ S ⊆ H, k ≤ S.card ∧ monochrome color S := by
  let f := fun i => color i = true
  have he := card_filter_add_card_filter_not (s := H) f
  by_cases h1 : k ≤ (H.filter f).card
  · exact ⟨_,filter_subset f H,h1,true,fun i hi => (mem_filter.mp hi).2⟩
  refine ⟨_,filter_subset (fun i => ¬ f i) H,by omega,false,fun i hi => ?_⟩
  simpa [f] using (mem_filter.mp hi).2
end W1152
end

/- W1152.lean -/
section
noncomputable section
open MeasureTheory Filter Topology Polynomial
open scoped ENNReal
namespace W1152

abbrev Rows := ℕ → Finset ℝ
abbrev Polys := ℕ → ℝ[X]
abbrev Data := ℝ → ℝ
def μ : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
theorem finiteμ (E : Set ℝ) : μ E ≠ ∞ := by
  have h : μ Set.univ ≠ ∞ := by
    rw [μ, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top h (measure_mono (Set.subset_univ E))

def cost (p : Polys) (T : ℝ) (I : Finset ℕ) : ℝ :=
  (μ {x | ∀ n ∈ I, |(p n).eval x| ≤ T}).toReal

theorem cost_nonneg (p : Polys) (T : ℝ) (I : Finset ℕ) : 0 ≤ cost p T I :=
  ENNReal.toReal_nonneg

theorem cost_empty (p : Polys) (T : ℝ) : cost p T ∅ = 2 := by
  simp [cost, μ, Real.volume_Icc]
  norm_num

def admissible (ε : ℕ → ℝ) (p : Polys) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((p n).natDegree : ℝ) < (1 + ε n) * n

def fits (D : Rows) (p : Polys) (f : Data) (I : Finset ℕ) : Prop :=
  ∀ n ∈ I, ∀ x ∈ D n, (p n).eval x = f x

def budget (j : ℕ) : ℝ := (1/2 : ℝ) ^ (j+1)

theorem budget_pos (j : ℕ) : 0 < budget j := by unfold budget; positivity

theorem budget_lt (j : ℕ) : budget j < 1 := by
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

/-- Section 10. Every sufficiently late block must contain an arbitrarily large value. -/
theorem blocks_unbounded (p : Polys) (I : ℕ → Finset ℕ)
    (late : ∀ j, ∀ n ∈ I j, j ≤ n)
    (small : ∀ j : ℕ, cost p (j+1) (I j) ≤ budget j) :
    ∀ᵐ x ∂μ, ∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B < |(p n).eval x| := by
  let E (j : ℕ) := {x : ℝ | ∀ n ∈ I j, |(p n).eval x| ≤ (j:ℝ)+1}
  have hE (j : ℕ) : μ (E j) ≤ (2⁻¹ : ℝ≥0∞)^j := by
    have h : (μ (E j)).toReal ≤ (1/2 : ℝ)^j :=
      (small j).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    have h' := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_toReal (finiteμ _), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1 / 2),
        ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)] at h'
    simpa using h'
  have hs : (∑' j, μ (E j)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hE)
    rw [ENNReal.tsum_geometric_two]
    norm_num
  filter_upwards [ae_eventually_notMem hs] with x hx
  intro B N
  obtain ⟨m,hm⟩ := exists_nat_gt B
  obtain ⟨j, hj, hN, hM⟩ :=
    (hx.and ((eventually_ge_atTop N).and (eventually_ge_atTop m))).exists
  simp only [E, Set.mem_ofPred_eq, not_forall, not_le] at hj
  obtain ⟨n,hn,h⟩ := hj
  exact ⟨n,hN.trans (late j n hn),by
    have : (m:ℝ) ≤ j := by exact_mod_cast hM
    linarith⟩

theorem bounded_extension (F : Finset ℝ) (v : Data) (b : ℝ) (hb : 0 ≤ b)
    (hv : ∀ x ∈ F, |v x| ≤ b) :
    ∃ g : Data, Continuous g ∧ (∀ x, ‖g x‖ ≤ b) ∧ ∀ x ∈ F, g x = v x := by
  let f : C((↑F : Set ℝ), ℝ) :=
    ⟨(↑F : Set ℝ).domRestrict v, continuousOn_iff_continuous_domRestrict.mp
      (F.finite_toSet.continuousOn v)⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_extension
    F.finite_toSet.isClosed.isClosedEmbedding_subtypeVal f
  refine ⟨fun x => max (-b) (min b (g x)), continuous_const.max
    (continuous_const.min g.continuous), ?_, ?_⟩
  · intro x
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · intro x hx
    have e : g x = v x := DFunLike.congr_fun hg (⟨x,hx⟩ : (↑F : Set ℝ))
    have h := abs_le.mp (hv x hx)
    dsimp only
    rw [e, min_eq_right h.2, max_eq_right h.1]

/-- The single-row estimate needed from Sections 3–9. Only previously selected
polynomial sublevel sets are tested. A single assignment must work for all p. -/
def OneRow (D : Rows) (ε : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, ∃ γ : ℝ, 0 < γ ∧
    ∀ (F : Finset ℝ) (I : Finset ℕ) (base : Data), 0 ∉ I →
      ∃ (n : ℕ) (v : Data), j ≤ n ∧ 1 ≤ n ∧ n ∉ I ∧
        (∀ x ∈ D n, x ∉ F → |v x - base x| ≤ budget j) ∧
        ∀ p : Polys, admissible ε p →
          (∀ x ∈ D n, x ∉ F → (p n).eval x = v x) →
          budget j ≤ cost p (j+1) (insert n I) →
          cost p (j+1) (insert n I) + γ ≤ cost p (j+1) I

def support (D : Rows) (I : Finset ℕ) (F : Finset ℝ) :=
  ∀ n ∈ I, ∀ x ∈ D n, x ∈ F

/-- Repeatedly assign data on fresh nodes, keeping all previous constraints.
The decrement does not shrink as the number of old nodes increases. -/
theorem finite_stage {D : Rows} {ε : ℕ → ℝ} (h : OneRow D ε)
    (j : ℕ) (F : Finset ℝ) (base : Data) :
    ∃ (G : Finset ℝ) (I : Finset ℕ) (v : Data),
      F ⊆ G ∧ support D I G ∧ (∀ n ∈ I, j ≤ n) ∧
      (∀ x ∈ F, v x = base x) ∧ (∀ x, |v x - base x| ≤ budget j) ∧
      ∀ p, admissible ε p → fits D p v I → cost p (j+1) I ≤ budget j := by
  classical
  obtain ⟨γ,hγ,step⟩ := h j
  have aux (k : ℕ) : ∃ (G : Finset ℝ) (I : Finset ℕ) (v : Data),
      0 ∉ I ∧ F ⊆ G ∧ support D I G ∧ (∀ n ∈ I, j ≤ n) ∧
      (∀ x ∈ F, v x = base x) ∧ (∀ x, |v x - base x| ≤ budget j) ∧
      ∀ p, admissible ε p → fits D p v I → budget j ≤ cost p (j+1) I →
        cost p (j+1) I + k * γ ≤ 2 := by
    induction k with
    | zero =>
      refine ⟨F,∅,base,by simp,Finset.Subset.refl _,by simp [support],by simp,by simp,?_,?_⟩
      · simpa using (budget_pos j).le
      · intros; simp [cost_empty]
    | succ k ih =>
      obtain ⟨G,I,v,h0,hF,hI,ht,hv,hb,hc⟩ := ih
      obtain ⟨n,u,hn,hpos,_,hu,hs⟩ := step G I base h0
      let w : Data := fun x => if x ∈ D n ∧ x ∉ G then u x else v x
      have old (x : ℝ) (hx : x ∈ G) : w x = v x := by simp [w,hx]
      refine ⟨G ∪ D n, insert n I, w, by simp [h0,show 0 ≠ n by omega], fun x hx => Finset.mem_union_left _ (hF hx),?_,?_,
        fun x hx => (old x (hF hx)).trans (hv x hx),?_,?_⟩
      · intro i hi x hx
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Finset.mem_union_right _ hx
        · exact Finset.mem_union_left _ (hI i hi x hx)
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hn
        · exact ht i hi
      · intro x
        unfold w
        split
        · next hh => exact hu x hh.1 hh.2
        · exact hb x
      · intro p hp hw hcost
        have hold : fits D p v I := by
          intro i hi x hx
          exact (hw i (Finset.mem_insert_of_mem hi) x hx).trans (old x (hI i hi x hx))
        have hnew : ∀ x ∈ D n, x ∉ G → (p n).eval x = u x := by
          intro x hx hg
          rw [hw n (Finset.mem_insert_self _ _) x hx]
          simp [w,hx,hg]
        have hdec := hs p hp hnew hcost
        have hprev := hc p hp hold (by linarith)
        rw [Nat.cast_succ,add_mul]
        linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (2 / γ)
  obtain ⟨G,I,v,_,hF,hI,ht,hv,hb,hc⟩ := aux k
  refine ⟨G,I,v,hF,hI,ht,hv,hb,?_⟩
  intro p hp hf
  by_contra! hbad
  have := hc p hp hf hbad.le
  linarith [(div_lt_iff₀ hγ).mp hk, cost_nonneg p (j+1) I]

structure State where
  fixed : Finset ℝ
  value : Data
  rows : Finset ℕ

structure Advances (D : Rows) (ε : ℕ → ℝ) (j : ℕ) (a b : State) : Prop where
  grow : a.fixed ⊆ b.fixed
  keep : ∀ x ∈ a.fixed, b.value x = a.value x
  cont : Continuous (fun x => b.value x - a.value x)
  bound : ∀ x, ‖b.value x - a.value x‖ ≤ (1 / 2 : ℝ)^j
  covers : support D b.rows b.fixed
  late : ∀ n ∈ b.rows, j ≤ n
  small : ∀ p, admissible ε p → fits D p b.value b.rows → cost p (j+1) b.rows ≤ budget j

theorem extend_stage {D : Rows} {ε : ℕ → ℝ} (h : OneRow D ε) (j : ℕ) (a : State) :
    ∃ b, Advances D ε j a b := by
  obtain ⟨G,I,v,hF,hI,ht,hv,hb,hc⟩ := finite_stage h j a.fixed a.value
  obtain ⟨g,cg,bg,eg⟩ := bounded_extension G (fun x => v x - a.value x)
    (budget j) (budget_pos j).le (fun x _ => hb x)
  have agree (x : ℝ) (hx : x ∈ G) : a.value x + g x = v x := by
    rw [eg x hx]; ring
  refine ⟨⟨G,fun x => a.value x + g x,I⟩,hF,?_,?_,?_,hI,ht,?_⟩
  · exact fun x hx => (agree x (hF hx)).trans (hv x hx)
  · simpa using cg
  · intro x
    change ‖a.value x + g x - a.value x‖ ≤ _
    rw [add_sub_cancel_left]
    exact (bg x).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  · intro p hp hf
    apply hc p hp
    exact fun n hn x hx => (hf n hn x hx).trans (agree x (hI n hn x hx))

/-- A sequence with summably bounded continuous increments converges pointwise
to a continuous function. The initial value is zero. -/
theorem limit_of_stages {D : Rows} {ε : ℕ → ℝ} (s : ℕ → State)
    (start : ∀ x, (s 0).value x = 0)
    (step : ∀ j, Advances D ε j (s j) (s (j+1))) :
    ∃ f : Data, Continuous f ∧ ∀ j, ∀ x ∈ (s j).fixed, f x = (s j).value x := by
  let g (j : ℕ) (x : ℝ) := (s (j+1)).value x - (s j).value x
  have hb : ∀ j x, ‖g j x‖ ≤ (1/2 : ℝ)^j := fun j => (step j).bound
  refine ⟨fun x => ∑' j, g j x, continuous_tsum (fun j => (step j).cont)
    summable_geometric_two hb, ?_⟩
  intro j x hx
  have ht : Tendsto (fun k => (s k).value x) atTop (𝓝 (∑' k, g k x)) := by
    have hs : Summable (fun k => g k x) :=
      Summable.of_norm_bounded summable_geometric_two (fun k => hb k x)
    have hp := hs.hasSum.tendsto_sum_nat
    simpa only [g, Finset.sum_range_sub (fun k => (s k).value x), start, sub_zero] using hp
  have stable (k : ℕ) (hk : j ≤ k) :
      x ∈ (s k).fixed ∧ (s k).value x = (s j).value x := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨hx,rfl⟩
    | succ k _ ih =>
      exact ⟨(step k).grow ih.1, ((step k).keep x ih.1).trans ih.2⟩
  exact tendsto_nhds_unique ht (tendsto_nhds_of_eventually_eq
    ((eventually_ge_atTop j).mono fun k hk => (stable k hk).2))

theorem unbounded_of_oneRow {D : Rows} {ε : ℕ → ℝ} (h : OneRow D ε) :
    ∃ f : Data, Continuous f ∧ ∀ p : Polys, admissible ε p →
      (∀ n, ∀ x ∈ D n, (p n).eval x = f x) →
      ∀ᵐ x ∂μ, ∀ B : ℝ, ∀ N : ℕ, ∃ n ≥ N, B < |(p n).eval x| := by
  choose nextState nextSpec using extend_stage h
  let s : ℕ → State := Nat.rec ⟨∅, fun _ => 0, ∅⟩ nextState
  have step : ∀ j, Advances D ε j (s j) (s (j+1)) := fun j => nextSpec j (s j)
  obtain ⟨f,hf,agree⟩ := limit_of_stages s (fun _ => rfl) step
  refine ⟨f,hf,?_⟩
  intro p hp hfit
  apply blocks_unbounded p (fun j => (s (j+1)).rows) (fun j => (step j).late)
  intro j
  exact (step j).small p hp (fun n hn x hx =>
    (hfit n x hx).trans (agree (j+1) x ((step j).covers n hn x hx)))

def RowEstimate : Prop :=
  ∀ nodes : Rows, (∀ n, (nodes n).card = n) →
    (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) → OneRow nodes ε

/-- The consequent is the published problem statement. The finite-row
assertion is an explicit premise, not a new axiom. -/
theorem erdos_1152_of_rowEstimate (row : RowEstimate) :
    ∀ nodes : ℕ → Finset ℝ, (∀ n, (nodes n).card = n) →
      (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
        ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
          ∀ p : ℕ → ℝ[X],
            (∀ n : ℕ, 1 ≤ n → ((p n).natDegree : ℝ) < (1 + ε n) * n) →
            (∀ n, ∀ x ∈ nodes n, (p n).eval x = f x) →
              ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
                ¬ Tendsto (fun n => (p n).eval t) atTop (𝓝 (f t)) := by
  intro D hD hloc ε hε lim
  obtain ⟨f,hf,hun⟩ := unbounded_of_oneRow (row D hD hloc ε hε lim)
  refine ⟨f,hf.continuousOn,?_⟩
  intro p hp he
  filter_upwards [hun p hp he] with x hx
  intro conv
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((conv.abs).eventually
    (gt_mem_nhds (show |f x| < |f x| + 1 by linarith)))
  obtain ⟨n,hn,large⟩ := hx (|f x| + 1) N
  exact (not_lt_of_ge large.le) (hN n hn)

end W1152

namespace W1152
open Finset
open scoped Classical

def hits {s : ℕ} (T : ℝ) (t : Fin s → ℝ) (p : ℝ[X]) : Finset (Fin s) :=
  univ.filter fun i => |p.eval (t i)| ≤ T

def possible (D : Rows) (ε : ℕ → ℝ) (F : Finset ℝ) (n : ℕ) (v : Data) (p : ℝ[X]) :=
  (p.natDegree : ℝ) < (1 + ε n) * n ∧ ∀ x ∈ D n, x ∉ F → p.eval x = v x

def badProposals {s r : ℕ} (D : Rows) (ε : ℕ → ℝ) (F : Finset ℝ) (n : ℕ)
    (v : Fin r → Data) (T : ℝ) (color : Fin s → Bool) (k : ℕ) (t : Fin s → ℝ)
    (S : Finset (Fin s)) : Finset (Fin r) :=
  univ.filter fun a => k ≤ S.card ∧ monochrome color S ∧
    ∃ p, possible D ε F n (v a) p ∧ S ⊆ hits T t p

/-- A finite sampling alternative to the probabilistic step of the manuscript.
The coverage requirement is independent of the candidate assignments.
The incidence bound is local to a sample and a single subset. -/
def SampleEstimate (D : Rows) (ε : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, ∃ γ : ℝ, 0 < γ ∧
    ∀ (F : Finset ℝ) (I : Finset ℕ) (base : Data), 0 ∉ I →
      ∃ (n s q r k M : ℕ) (t : Fin q → Fin s → ℝ) (color : Fin s → Bool)
        (v : Fin r → Data), j ≤ n ∧ 1 ≤ n ∧ n ∉ I ∧ 0 < q ∧ 2^s * M * s < r*k ∧
        (∀ a, ∀ x ∈ D n, x ∉ F → |v a x - base x| ≤ budget j) ∧
        (∀ z S, (badProposals D ε F n v (j+1) color k (t z) S).card ≤ M) ∧
        ∀ p : Polys, admissible ε p → budget j ≤ cost p (j+1) (insert n I) →
          cost p (j+1) I < cost p (j+1) (insert n I) + γ →
          q * (3*k) ≤ ∑ z, (hits (j+1) (t z) (p n)).card

theorem oneRow_of_samples {D : Rows} {ε : ℕ → ℝ} (hs : SampleEstimate D ε) :
    OneRow D ε := by
  intro j
  obtain ⟨γ,hγ,work⟩ := hs j
  refine ⟨γ,hγ,fun F I base hposI => ?_⟩
  obtain ⟨n,s,q,r,k,M,t,color,v,hj,hn,hi,hq,hr,hv,hb,hc⟩ := work F I base hposI
  obtain ⟨a,ha⟩ := choose_proposal k M hq
    (fun z => badProposals D ε F n v (j+1) color k (t z)) hb hr
  refine ⟨n,v a,hj,hn,hi,hv a,fun p hp hf hcost => ?_⟩
  by_contra! h
  apply (not_lt.mpr (hc p hp hcost h))
  apply ha
  intro z hz
  obtain ⟨S,hS,hk,hm⟩ := extract_hits color _ k hz
  exact ⟨S,mem_filter.mpr ⟨mem_univ _,hk,hm,p n,⟨hp n hn,hf⟩,hS⟩⟩

end W1152

namespace W1152
def SamplingHypothesis : Prop :=
  ∀ nodes : Rows, (∀ n, (nodes n).card = n) →
    (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) → SampleEstimate nodes ε

theorem rowEstimate_of_sampling (h : SamplingHypothesis) : RowEstimate :=
  fun D hD hloc ε hε hlim => oneRow_of_samples (h D hD hloc ε hε hlim)

end W1152
end
end

/- Coverage.lean -/
section
open MeasureTheory Finset Polynomial
open scoped ENNReal Classical
noncomputable section
namespace W1152
variable {r s : ℕ}

def countAt (A : Fin r → Set ℝ) (x : ℝ) : ℕ :=
  (univ.filter fun a => x ∈ A a).card

theorem max_point (A : Fin r → Set ℝ) (G : Set ℝ) (hG : G.Nonempty) :
    ∃ t ∈ G, ∀ x ∈ G, countAt A x ≤ countAt A t := by
  let P := fun m => ∃ x ∈ G, countAt A x = m
  have hb (x : ℝ) : countAt A x ≤ r := by
    unfold countAt
    simpa using (univ.filter fun a => x ∈ A a).card_le_univ
  obtain ⟨x,hx⟩ := hG
  obtain ⟨t,ht,he⟩ := Nat.findGreatest_spec (P := P) (hb x) ⟨x,hx,rfl⟩
  exact ⟨t,ht,fun y hy => he.symm ▸ Nat.le_findGreatest (P := P) (hb y) ⟨y,hy,rfl⟩⟩

theorem incidence (A : Fin r → Set ℝ) (hA : ∀ a, MeasurableSet (A a))
    (G : Set ℝ) (hg : MeasurableSet G) (t : ℝ)
    (ht : ∀ x ∈ G, countAt A x ≤ countAt A t) :
    ∑ a, (μ (G ∩ A a)).toReal ≤ (countAt A t : ℝ) * (μ G).toReal := by
  have he : ∑ a, μ (G ∩ A a) ≤ (countAt A t : ℝ≥0∞) * μ G := by
    let F := fun a => (G ∩ A a).indicator (1 : ℝ → ℝ≥0∞)
    have hf : ∀ a ∈ univ, Measurable (F a) :=
      fun a _ => measurable_const.indicator (hg.inter (hA a))
    have hfi (a) : μ (G ∩ A a) = ∫⁻ x, F a x ∂μ :=
      (lintegral_indicator_one (hg.inter (hA a))).symm
    simp_rw [hfi]
    rw [← lintegral_finsetSum _ hf,← lintegral_indicator_const hg]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ G
    · simp only [F,Set.indicator_apply,Set.mem_inter_iff,hx,true_and,ite_true,Pi.one_apply]
      rw [sum_boole]
      exact_mod_cast ht x hx
    · simp [F,hx]
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (finiteμ _)) he
  rwa [ENNReal.toReal_sum (fun _ _ => finiteμ _),ENNReal.toReal_mul,ENNReal.toReal_natCast] at hm

theorem cover_bound (A : Set ℝ) (G : Fin s → Set ℝ) :
    (μ A).toReal ≤ (μ (A \ ⋃ i, G i)).toReal + ∑ i, (μ (G i ∩ A)).toReal := by
  have h : A ⊆ (A \ ⋃ i, G i) ∪ ⋃ i, G i ∩ A := by
    intro x hx
    by_cases he : x ∈ ⋃ i, G i
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
      exact Or.inr (Set.mem_iUnion.mpr ⟨i,hi,hx⟩)
    · exact Or.inl ⟨hx,he⟩
  have hb := (measure_mono (μ := μ) h).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_iUnion_fintype_le μ (fun i => G i ∩ A))))
  have hf : ∑ i, μ (G i ∩ A) ≠ ∞ := ENNReal.sum_ne_top.mpr fun _ _ => finiteμ _
  have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finiteμ _,hf⟩) hb
  rwa [ENNReal.toReal_add (finiteμ _) hf, ENNReal.toReal_sum (fun _ _ => finiteμ _)] at hm

theorem many_hits (G : Fin s → Set ℝ) (hG : ∀ i, MeasurableSet (G i))
    (hne : ∀ i, (G i).Nonempty) (w : ℝ) (hw : 0 < w)
    (hg : ∀ i, (μ (G i)).toReal ≤ w) (A : Fin r → Set ℝ)
    (hA : ∀ a, MeasurableSet (A a)) (b : ℕ)
    (hm : ∀ a, b * w ≤ ∑ i, (μ (G i ∩ A a)).toReal) :
    ∃ t : Fin s → ℝ, (∀ i, t i ∈ G i) ∧ r*b ≤ ∑ i, countAt A (t i) := by
  choose t ht hb using fun i => max_point A (G i) (hne i)
  refine ⟨t,ht,?_⟩
  have hr : (r:ℝ) * b * w ≤ (∑ i, (countAt A (t i) : ℝ)) * w := by
    calc
      _ = ∑ _a : Fin r, (b:ℝ)*w := by simp [mul_assoc]
      _ ≤ ∑ a, ∑ i, (μ (G i ∩ A a)).toReal := sum_le_sum fun a _ => hm a
      _ ≤ _ := by
        rw [sum_comm,Finset.sum_mul]
        exact sum_le_sum fun i _ => (incidence A hA _ (hG i) _ (hb i)).trans
          (mul_le_mul_of_nonneg_left (hg i) (by positivity))
  exact_mod_cast le_of_mul_le_mul_right hr hw

theorem few_hits (D : Rows) (ε : ℕ → ℝ) (F : Finset ℝ) (n : ℕ)
    (v : Fin r → Data) (T : ℝ) (color : Fin s → Bool) (k M : ℕ) (t : Fin s → ℝ)
    (hrare : 2^s * M * s < r*k)
    (bound : ∀ S, (badProposals D ε F n v T color k t S).card ≤ M)
    (p : Fin r → ℝ[X]) (hp : ∀ a, possible D ε F n (v a) (p a)) :
    ∑ i, countAt (fun a => {x | |(p a).eval x| ≤ T}) (t i) < r*(3*k) := by
  let B := univ.biUnion (badProposals D ε F n v T color k t)
  have hb : B.card ≤ 2^s * M := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _S : Finset (Fin s), M := sum_le_sum fun S _ => bound S
      _ = _ := by simp
  have he (a : Fin r) : (hits T t (p a)).card ≤ 2*k + if a ∈ B then s else 0 := by
    by_cases hh : 2*k ≤ (hits T t (p a)).card
    · obtain ⟨S,hS,hk,hm⟩ := extract_hits color _ k hh
      have h : a ∈ B := mem_biUnion.mpr ⟨S,mem_univ _,
        mem_filter.mpr ⟨mem_univ _,hk,hm,p a,hp a,hS⟩⟩
      have hu := (hits T t (p a)).card_le_univ
      rw [Fintype.card_fin] at hu
      rw [if_pos h]
      omega
    · omega
  calc
    _ = ∑ a, (hits T t (p a)).card := by
      have eq {m : ℕ} (P : Fin m → Prop) [DecidablePred P] :
          (univ.filter P).card = ∑ i, if P i then 1 else 0 := by simp [sum_boole]
      simp only [countAt,hits,Set.mem_ofPred_eq,eq]
      rw [sum_comm]
    _ ≤ ∑ a, (2*k + if a ∈ B then s else 0) := sum_le_sum fun a _ => he a
    _ < _ := by
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← sum_filter,
        sum_const,smul_eq_mul,show univ.filter (fun a => a ∈ B) = B by ext; simp]
      have hh := lt_of_le_of_lt (Nat.mul_le_mul_right s hb) hrare
      exact (Nat.add_lt_add_left hh _).trans_eq (by ring)

def level (p : Polys) (T : ℝ) (I : Finset ℕ) : Set ℝ :=
  {x | ∀ n ∈ I, |(p n).eval x| ≤ T}

theorem loss (p : Polys) (I : Finset ℕ) (T γ : ℝ) (G : Fin s → Set ℝ)
    (n : ℕ) (c : ℝ)
    (hc : (μ (level p T I \ ⋃ i, G i)).toReal + c + γ ≤ cost p T I)
    (hl : cost p T I < cost p T (insert n I) + γ) :
    c ≤ ∑ i, (μ (G i ∩ {x | |(p n).eval x| ≤ T})).toReal := by
  have ho : level p T (insert n I) ⊆ level p T I :=
    fun _ hx m hm => hx m (mem_insert_of_mem hm)
  have hs : level p T (insert n I) ⊆ {x | |(p n).eval x| ≤ T} :=
    fun _ hx => hx n (mem_insert_self _ _)
  have he : cost p T (insert n I) ≤ (μ (level p T I \ ⋃ i, G i)).toReal +
      ∑ i, (μ (G i ∩ {x | |(p n).eval x| ≤ T})).toReal :=
    (cover_bound (level p T (insert n I)) G).trans (add_le_add
      (ENNReal.toReal_mono (finiteμ _) (measure_mono (Set.sdiff_subset_sdiff_left ho)))
      (sum_le_sum fun i _ => ENNReal.toReal_mono (finiteμ _)
        (measure_mono (Set.inter_subset_inter_right _ hs))))
  linarith

theorem select_data (D : Rows) (ε : ℕ → ℝ) (F : Finset ℝ) (n : ℕ)
    (v : Fin r → Data) (T : ℝ) (color : Fin s → Bool) (k M : ℕ)
    (G : Fin s → Set ℝ) (hG : ∀ i, MeasurableSet (G i)) (hne : ∀ i, (G i).Nonempty)
    (w : ℝ) (hw : 0 < w) (hg : ∀ i, (μ (G i)).toReal ≤ w)
    (hrare : 2^s * M * s < r*k)
    (bound : ∀ t, (∀ i, t i ∈ G i) → ∀ S, (badProposals D ε F n v T color k t S).card ≤ M) :
    ∃ a, ∀ p, possible D ε F n (v a) p →
      ∑ i, (μ (G i ∩ {x | |p.eval x| ≤ T})).toReal < ((3*k : ℕ):ℝ) * w := by
  by_contra! hn
  choose p hp hm using hn
  obtain ⟨t,ht,ht'⟩ := many_hits G hG hne w hw hg (fun a => {x | |(p a).eval x| ≤ T})
    (fun a => measurableSet_le (p a).continuous.abs.measurable measurable_const) (3*k) hm
  exact (not_lt.mpr ht') (few_hits D ε F n v T color k M t hrare (bound t ht) p hp)

def CellEstimate (D : Rows) (ε : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, ∃ γ : ℝ, 0 < γ ∧
    ∀ (F : Finset ℝ) (I : Finset ℕ) (base : Data), 0 ∉ I →
      ∃ (n s r k M : ℕ) (w : ℝ) (G : Fin s → Set ℝ) (color : Fin s → Bool)
        (v : Fin r → Data), j ≤ n ∧ 1 ≤ n ∧ n ∉ I ∧ 0 < w ∧ 2^s * M * s < r*k ∧
        (∀ i, MeasurableSet (G i)) ∧ (∀ i, (G i).Nonempty) ∧
        (∀ i, (μ (G i)).toReal ≤ w) ∧
        (∀ a, ∀ x ∈ D n, x ∉ F → |v a x - base x| ≤ budget j) ∧
        (∀ t, (∀ i, t i ∈ G i) → ∀ S,
          (badProposals D ε F n v (j+1) color k t S).card ≤ M) ∧
        ∀ p : Polys, admissible ε p → budget j ≤ cost p (j+1) I →
          (μ (level p (j+1) I \ ⋃ i, G i)).toReal + ((3*k : ℕ):ℝ) * w + γ ≤ cost p (j+1) I

theorem oneRow_of_cells {D : Rows} {ε : ℕ → ℝ} (h : CellEstimate D ε) :
    OneRow D ε := by
  intro j
  obtain ⟨γ,hγ,hj⟩ := h j
  refine ⟨γ,hγ,fun F I base hposI => ?_⟩
  obtain ⟨n,s,r,k,M,w,G,color,v,hjn,hn,hi,hw,hr,hG,hne,hg,hv,hb,hc⟩ := hj F I base hposI
  obtain ⟨a,ha⟩ := select_data D ε F n v (j+1) color k M G hG hne w hw hg hr hb
  refine ⟨n,v a,hjn,hn,hi,hv a,fun p hp hf hcost => ?_⟩
  have hm : cost p (j+1) (insert n I) ≤ cost p (j+1) I :=
    ENNReal.toReal_mono (finiteμ _) (measure_mono
      (show level p (j+1) (insert n I) ⊆ level p (j+1) I from
        fun _ hx m h => hx m (mem_insert_of_mem h)))
  by_contra! hl
  exact (not_lt.mpr (loss p I _ γ G n _ (hc p hp (hcost.trans hm)) hl))
    (ha (p n) ⟨hp n hn,hf⟩)

end W1152
end
end

/- Dense.lean -/
section
open Polynomial Real Finset
noncomputable section
namespace W1152

def nodePoly (S : Finset ℝ) : ℝ[X] := ∏ x ∈ S, (X - C x)

theorem node_eval (S : Finset ℝ) (x : ℝ) :
    (nodePoly S).eval x = ∏ y ∈ S, (x-y) := by simp [nodePoly,eval_prod]

theorem node_derivative {S : Finset ℝ} {u : ℝ} (hu : u ∈ S) :
    (derivative (nodePoly S)).eval u = ∏ y ∈ S.erase u, (u-y) := by
  unfold nodePoly
  rw [← prod_erase_mul S (fun x => X - C x) hu]
  simp [derivative_mul,eval_prod]

theorem one_factor (z : ℝ) : |1+z| ≤ exp (z + z^2/2) := by
  rw [← sq_le_sq₀ (abs_nonneg _) (exp_pos _).le,sq_abs,pow_two (exp _),← exp_add]
  exact le_trans (by ring_nf; exact le_rfl) (add_one_le_exp _)

def H (S : Finset ℝ) (x : ℝ) := ∑ y ∈ S, 1/(x-y)
def V (S : Finset ℝ) (x : ℝ) := ∑ y ∈ S, (1/(x-y))^2

theorem growth (S : Finset ℝ) (t u : ℝ) (ht : t ∉ S) :
    |(nodePoly S).eval u| ≤ |(nodePoly S).eval t| *
      exp ((u-t) * H S t + (u-t)^2 / 2 * V S t) := by
  rw [node_eval,node_eval,Finset.abs_prod,Finset.abs_prod]
  unfold H V
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,exp_sum,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => abs_nonneg _) fun y hy => ?_
  have hn : t-y ≠ 0 := sub_ne_zero.mpr (fun he => ht (he ▸ hy))
  have he : u-y = (t-y)*(1+(u-t)*(1/(t-y))) := by field_simp; ring
  rw [he,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (one_factor _).trans_eq (by congr 1; ring)

theorem derivative_ratio {S : Finset ℝ} {t u : ℝ} (hu : u ∈ S) (ht : t ∉ S) :
    |(derivative (nodePoly S)).eval u| ≤
      |(nodePoly S).eval t| * |1/(t-u)| *
      exp ((u-t)*H S t + (u-t)^2/2*V S t + 1/2) := by
  have hn : t-u ≠ 0 := sub_ne_zero.mpr (fun he => ht (he ▸ hu))
  rw [node_derivative hu,← node_eval]
  convert growth (S.erase u) t u (fun h => ht (mem_of_mem_erase h)) using 1
  congr 1
  · rw [← abs_mul,node_eval,node_eval,← prod_erase_mul S (fun x => t-x) hu]
    congr 1
    field_simp
  · unfold H V
    rw [← add_sum_erase S (fun x => 1/(t-x)) hu,
      ← add_sum_erase S (fun x => (1/(t-x))^2) hu]
    congr 1
    rw [show u-t = -(t-u) by ring]
    field_simp
    ring

/-- Section 6, estimate (6). Here L is the common bound for |H| and
the square root of V. R bounds distance times L. -/
theorem dense_estimate {S : Finset ℝ} {t u L R : ℝ}
    (hu : u ∈ S) (ht : t ∉ S) (hL : 0 < L)
    (hh : |H S t| ≤ L) (hv : V S t ≤ L^2) (hd : |u-t| * L ≤ R) :
    |(derivative (nodePoly S)).eval u| / (L * exp (R+R^2/2+1/2)) ≤
      |(nodePoly S).eval t| := by
  have hk : |1/(t-u)| ≤ L := by
    rw [← sq_le_sq₀ (abs_nonneg _) hL.le,sq_abs]
    exact le_trans (single_le_sum (f := fun y => (1/(t-y))^2)
      (fun _ _ => sq_nonneg _) hu) hv
  have ha : (u-t)*H S t ≤ R := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans hd
  have hb : (u-t)^2/2*V S t ≤ R^2/2 := by
    apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (u-t)^2/2)).trans
    have hq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hL.le) hd 2
    rw [mul_pow,sq_abs] at hq
    linarith
  rw [div_le_iff₀ (by positivity),← mul_assoc]
  exact (derivative_ratio hu ht).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) (exp_le_exp.mpr (by linarith))
    (exp_pos _).le (by positivity))

def basis (S : Finset ℝ) (u : ℝ) :=
  nodePoly (S.erase u) * C ((derivative (nodePoly S)).eval u)⁻¹

theorem basis_node {S : Finset ℝ} {u x : ℝ} (hu : u ∈ S) (hx : x ∈ S) :
    (basis S u).eval x = if x = u then 1 else 0 := by
  rw [basis,eval_mul,eval_C,node_eval,node_derivative hu]
  split
  · next he =>
      subst x
      exact mul_inv_cancel₀ (prod_ne_zero_iff.mpr fun y hy =>
        sub_ne_zero.mpr (mem_erase.mp hy).1.symm)
  · next he =>
      rw [prod_eq_zero (mem_erase.mpr ⟨he,hx⟩) (sub_self _),zero_mul]

theorem basis_value {S : Finset ℝ} {u t : ℝ} (hu : u ∈ S) (ht : t ∉ S) :
    (basis S u).eval t = (nodePoly S).eval t *
      ((derivative (nodePoly S)).eval u)⁻¹ * (1/(t-u)) := by
  have hn : t-u ≠ 0 := sub_ne_zero.mpr (fun he => ht (he ▸ hu))
  rw [basis,eval_mul,eval_C,node_eval,node_eval,← prod_erase_mul S (fun x => t-x) hu]
  field_simp

end W1152
end
end

/- Sparse.lean -/
section
open Polynomial Finset
noncomputable section
namespace W1152

def seed (c : ℝ) : ℝ[X] := C (1/4) * (X - C c)^2

def bump (c : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | m+1 => bump c m * (1 - C (4^m) * seed c * bump c m)

theorem bump_degree (c : ℝ) (m : ℕ) :
    (bump c m).natDegree + 2 ≤ 2^(m+1) := by
  induction m with
  | zero => simp [bump]
  | succ m ih =>
    have hs : (seed c).natDegree ≤ 2 := by
      apply (natDegree_mul_le ..).trans
      simp
    rw [bump,pow_succ]
    have hd : (C ((4:ℝ)^m) * seed c).natDegree ≤ (C ((4:ℝ)^m)).natDegree + (seed c).natDegree := natDegree_mul_le
    rw [natDegree_C] at hd
    have ha : (C ((4:ℝ)^m) * seed c * bump c m).natDegree ≤ (C ((4:ℝ)^m) * seed c).natDegree + (bump c m).natDegree := natDegree_mul_le
    have hb := natDegree_sub_le (1 : ℝ[X]) (C ((4:ℝ)^m) * seed c * bump c m)
    rw [natDegree_one] at hb
    apply (Nat.add_le_add_right (natDegree_mul_le ..) 2).trans
    omega

theorem seed_eval (c x : ℝ) : (seed c).eval x = (x-c)^2/4 := by
  simp [seed]; ring

theorem bump_spec (c x : ℝ) (hx : |x-c| ≤ 2) (m : ℕ) :
    let a := (4:ℝ)^m * ((x-c)^2/4)
    let b := (bump c m).eval x
    0 ≤ b ∧ b ≤ 1 ∧ 1-a ≤ b ∧ a*b ≤ 1 := by
  induction m with
  | zero =>
    have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hh
    simp only [bump,eval_one,pow_zero,one_mul,mul_one]
    constructor
    · norm_num
    exact ⟨le_rfl,by linarith [sq_nonneg (x-c)],by linarith⟩
  | succ m ih =>
    let a := (4:ℝ)^m * ((x-c)^2/4)
    let b := (bump c m).eval x
    have ha : 0 ≤ a := by unfold a; positivity
    obtain ⟨hb,hb1,hb2,hb3⟩ := ih
    simp only [bump,eval_mul,eval_sub,eval_one,eval_C,seed_eval,pow_succ (4:ℝ) m]
    rw [show (4:ℝ)^m * 4 * ((x-c)^2/4) = 4*a by unfold a; ring]
    change 0 ≤ b*(1-a*b) ∧ b*(1-a*b) ≤ 1 ∧ 1-4*a ≤ b*(1-a*b) ∧ 4*a*(b*(1-a*b)) ≤ 1
    change 0 ≤ b at hb
    change b ≤ 1 at hb1
    change 1-a ≤ b at hb2
    change a*b ≤ 1 at hb3
    refine ⟨mul_nonneg hb (sub_nonneg.mpr hb3),?_,?_,?_⟩
    · nlinarith [mul_nonneg ha (sq_nonneg b)]
    · have hh : b^2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hh ha]
    · nlinarith [sq_nonneg (2*a*b-1)]

def peak (n : ℕ) (D c : ℝ) := C (4*D) * bump c (Nat.log 2 n - 1)

theorem peak_spec {n : ℕ} (hn : 2 ≤ n) {D : ℝ} (hd : 0 < D) (c : ℝ) :
    (peak n D c).natDegree < n ∧
    ∀ x, |x-c| ≤ 2 →
      (|(n:ℝ)*(x-c)| ≤ 1 → 2*D ≤ (peak n D c).eval x) ∧
      |(peak n D c).eval x| * ((n:ℝ)*(x-c))^2 ≤ 256*D := by
  let m := Nat.log 2 n - 1
  have hm : m+1 = Nat.log 2 n := Nat.sub_add_cancel (Nat.log_pos (by decide) hn)
  have hl := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [← hm] at hl hu
  constructor
  · have h1 := (bump_degree c m).trans hl
    unfold peak
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_C,zero_add]
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) h1
  intro x hx
  have h1 : (2:ℝ)^(m+1) ≤ n := by exact_mod_cast hl
  have h2 : (n:ℝ) < 2^(m+2) := by exact_mod_cast hu
  rw [pow_succ] at h1
  rw [pow_add] at h2
  have hp : (4:ℝ)^m = (2^m : ℝ)^2 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have lo : (4:ℝ)^m ≤ (n:ℝ)^2 := by
    rw [hp]
    exact pow_le_pow_left₀ (by positivity) (by linarith [show (0:ℝ) ≤ 2^m by positivity]) _
  have hi : (n:ℝ)^2 ≤ 16 * (4:ℝ)^m := by
    rw [hp]
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) h2.le 2]
  obtain ⟨hb,_,he,hf⟩ := bump_spec c x hx m
  change (_ → _ ≤ (C (4*D)*bump c m).eval x) ∧ |(C (4*D)*bump c m).eval x| * _ ≤ _
  rw [eval_mul,eval_C,abs_of_nonneg (by positivity : 0 ≤ 4*D*(bump c m).eval x)]
  constructor
  · intro h
    have hq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,mul_pow] at hq
    have hb' : 1/2 ≤ (bump c m).eval x := by
      linarith [mul_le_mul_of_nonneg_right lo (sq_nonneg (x-c))]
    nlinarith
  · rw [mul_pow]
    have hq := mul_le_mul_of_nonneg_right hi (mul_nonneg (sq_nonneg (x-c)) hb)
    have hr : (bump c m).eval x * ((n:ℝ)^2 * (x-c)^2) ≤ 64 := by linarith
    linarith [mul_le_mul_of_nonneg_left hr hd.le]

variable {ι : Type} [DecidableEq ι]

theorem inverse_tail (x : ι → ℝ) (s : Finset ι) (r : ℝ) (hr : 10 ≤ r)
    (hs : ∀ i j, i ≠ j → 10 ≤ |x i - x j|) (hx : ∀ i ∈ s, r ≤ |x i|) :
    ∑ i ∈ s, (1 / x i)^2 ≤ 2/r := by
  rw [← sum_filter_add_sum_filter_not s (fun i => 0 ≤ x i)]
  have h1 := half_energy x hs (s.filter fun i => 0 ≤ x i) r hr (by
    intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    simpa only [abs_of_nonneg h'] using hx i h)
  have h2 := half_energy (fun i => -x i)
    (fun i j h => by rw [neg_sub_neg]; exact hs j i h.symm)
    (s.filter fun i => ¬ 0 ≤ x i) r hr (by
      intro i hi
      obtain ⟨h,h'⟩ := mem_filter.mp hi
      simpa only [abs_of_neg (lt_of_not_ge h')] using hx i h)
  simp only [div_neg,neg_sq] at h2
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem peak_tail {n : ℕ} (hn : 2 ≤ n) {D : ℝ} (hd : 0 < D)
    (c : ι → ℝ) (s : Finset ι) (x r : ℝ) (hr : 10 ≤ r)
    (hs : ∀ i j, i ≠ j → 10 ≤ |(n:ℝ)*(c i - c j)|)
    (hx : ∀ i ∈ s, |x-c i| ≤ 2) (hf : ∀ i ∈ s, r ≤ |(n:ℝ)*(x-c i)|) :
    ∑ i ∈ s, |(peak n D (c i)).eval x| ≤ 512*D/r := by
  let f := fun i => (n:ℝ)*(x-c i)
  have hsep : ∀ i j, i ≠ j → 10 ≤ |f i - f j| := by
    intro i j hij
    rw [show f i - f j = (n:ℝ)*(c j - c i) by unfold f; ring]
    exact hs j i hij.symm
  calc
    _ ≤ ∑ i ∈ s, 256*D*(1/f i)^2 := by
      refine sum_le_sum fun i hi => ?_
      have hnz : f i ≠ 0 := abs_pos.mp ((show 0 < r by linarith).trans_le (hf i hi))
      rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (sq_pos_of_ne_zero hnz)]
      exact ((peak_spec hn hd _).2 x (hx i hi)).2
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (inverse_tail f s r hr hsep hf)
        (show 0 ≤ 256*D by positivity)).trans_eq (by ring)


theorem sparse_family {n : ℕ} (hn : 2 ≤ n) {D η R : ℝ} (hd : 0 < D) (hr : 512 ≤ R)
    (hη : 512*D/R ≤ η) (c : ι → ℝ) (s : Finset ι)
    (hs : ∀ i j, i ≠ j → R + 1 ≤ |(n:ℝ)*(c i - c j)|)
    (hc : ∀ i ∈ s, |c i| ≤ 1) :
    ∃ g : ι → ℝ[X], (∀ i, (g i).natDegree < n) ∧
      (∀ x, |x| ≤ 1 → (∀ i ∈ s, R ≤ |(n:ℝ)*(x-c i)|) →
        ∑ i ∈ s, |(g i).eval x| ≤ η) ∧
      ∀ i ∈ s, ∀ x, |x| ≤ 1 → |(n:ℝ)*(x-c i)| ≤ 1 →
        D + ∑ j ∈ s.erase i, |(g j).eval x| ≤ (g i).eval x := by
  have hsep : ∀ i j, i ≠ j → 10 ≤ |(n:ℝ)*(c i - c j)| :=
    fun i j h => le_trans (by linarith) (hs i j h)
  have H (x : ℝ) (hx : |x| ≤ 1) (i : ι) (hi : i ∈ s) : |x - c i| ≤ 2 := by
    exact (abs_sub _ _).trans (by linarith [hc i hi])
  refine ⟨peak n D ∘ c,fun i => (peak_spec hn hd _).1,fun x hx hf =>
    (peak_tail hn hd c s x R (by linarith) hsep (H x hx) hf).trans hη,?_⟩
  intro i hi x hx hnear
  have hf : ∀ j ∈ s.erase i, R ≤ |(n:ℝ)*(x-c j)| := by
    intro j hj
    have h := hs i j (mem_erase.mp hj).1.symm
    rw [show (n:ℝ)*(c i - c j) = (n:ℝ)*(x-c j) - n*(x-c i) by ring] at h
    linarith [(h.trans (abs_sub _ _))]
  have hb := peak_tail hn hd c (s.erase i) x R (by linarith) hsep
    (fun j hj => H x hx j (mem_of_mem_erase hj)) hf
  have hD : 512*D/R ≤ D := by rw [div_le_iff₀ (by linarith)]; nlinarith
  simp only [Function.comp_apply]
  linarith [((peak_spec hn hd _).2 x (H x hx i hi)).1 hnear]

end W1152
end
end

/- Packing.lean -/
section
open Finset
noncomputable section
namespace W1152

def weight (B x y : ℝ) : ℝ := if |x-y| ≤ B then 1/(1+|x-y|) else 0

theorem weight_pos (B x y : ℝ) : 0 ≤ weight B x y := by
  unfold weight
  split <;> positivity

def mass (B : ℝ) (S T : Finset ℝ) := ∑ x ∈ S, ∑ y ∈ T, weight B x y

theorem mass_floor {B a N : ℝ} (hn : 1 ≤ N) (hb : N ≤ B)
    {S T : Finset ℝ} (hs : ∀ x ∈ S, a ≤ x ∧ x ≤ a+N)
    (ht : ∀ y ∈ T, a ≤ y ∧ y ≤ a+N) :
    (S.card:ℝ)*T.card ≤ 2*N * mass B S T := by
  unfold mass
  rw [Finset.mul_sum]
  calc
    _ = ∑ _x ∈ S, ∑ _y ∈ T, (1:ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      rw [Finset.mul_sum]
      refine sum_le_sum fun y hy => ?_
      have h : |x-y| ≤ N := by
        obtain ⟨h1,h2⟩ := hs x hx
        obtain ⟨h3,h4⟩ := ht y hy
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      rw [weight,if_pos (h.trans hb),← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith

theorem mass_split (B : ℝ) (S : Finset ℝ) (p : ℝ → Prop) [DecidablePred p] :
    let A := S.filter p
    let C := S.filter fun x => ¬ p x
    mass B S S = mass B A A + mass B A C + (mass B C A + mass B C C) := by
  simp only [mass,← sum_add_distrib,sum_filter_add_sum_filter_not]

theorem dyadic_mass (B : ℝ) (m l : ℕ) (hl : l ≤ m) (hb : (2:ℝ)^l ≤ B)
    (a : ℝ) (S : Finset ℝ) (hs : ∀ x ∈ S, a ≤ x ∧ x ≤ a+2^m) :
    ((l:ℝ)+1)*S.card^2 ≤ 4*2^m * mass B S S := by
  induction m generalizing l S a with
  | zero =>
    have : l = 0 := by omega
    subst l
    have hh := mass_floor (show (1:ℝ) ≤ 2^0 by simp) hb hs hs
    norm_num at hh ⊢
    nlinarith
  | succ m ih =>
    let p := fun x => x ≤ a+2^m
    let A := S.filter p
    let C := S.filter fun x => ¬p x
    have ha : ∀ x ∈ A, a ≤ x ∧ x ≤ a+2^m :=
      fun x hx => ⟨(hs x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    have hc : ∀ x ∈ C, a+2^m ≤ x ∧ x ≤ a+2^m+2^m := by
      intro x hx
      obtain ⟨hx',he⟩ := mem_filter.mp hx
      exact ⟨le_of_not_ge he,by linarith [(hs x hx').2,pow_succ (2:ℝ) m]⟩
    have he : (A.card:ℝ)+C.card = S.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := S) p
    rw [mass_split B S p,← he,pow_succ (2:ℝ) m]
    change _ ≤ _ * (mass B A A + mass B A C + (mass B C A + mass B C C))
    by_cases hm : l ≤ m
    · have hp (U V : Finset ℝ) : 0 ≤ 4*2^m*mass B U V :=
        mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun j _ => weight_pos _ i j)
      linarith [ih l hm hb a A ha,ih l hm hb _ C hc,hp A C,hp C A,
        mul_nonneg (show (0:ℝ) ≤ l+1 by positivity) (sq_nonneg ((A.card:ℝ)-C.card))]
    · have : l = m+1 := by omega
      subst l
      have h1 : (1:ℝ) ≤ 2^(m+1) := one_le_pow₀ (by norm_num)
      have ha' := fun x (hx : x ∈ A) => hs x (mem_filter.mp hx).1
      have hc' := fun x (hx : x ∈ C) => hs x (mem_filter.mp hx).1
      have h1' := mass_floor h1 hb ha' hc'
      have h2' := mass_floor h1 hb hc' ha'
      have hb' : (2:ℝ)^m ≤ B := le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hb
      rw [pow_succ] at h1' h2'
      rw [Nat.cast_succ]
      linarith [ih m le_rfl hb' a A ha,ih m le_rfl hb' _ C hc,h1',h2',
        mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg ((A.card:ℝ)-C.card))]

def farMass (B R : ℝ) (S : Finset ℝ) (x : ℝ) :=
  ∑ y ∈ S with R < |x-y|, weight B x y

theorem bad_count (m l : ℕ) (hl : l ≤ m) (B R K J a : ℝ) (hb : (2:ℝ)^l ≤ B)
    (hk : 0 ≤ K+J) (S : Finset ℝ) (hs : ∀ x ∈ S, a ≤ x ∧ x ≤ a+2^m)
    (hn : ∀ x ∈ S, ((S.filter fun y => |x-y| ≤ R).card:ℝ) ≤ J) :
    ((l:ℝ)+1) * ((S.filter fun x => farMass B R S x < K).card:ℝ) ≤
      4*2^m*(K+J) := by
  let T := S.filter fun x => farMass B R S x < K
  have hsub : T ⊆ S := filter_subset _ _
  have hm : mass B T T ≤ T.card * (K+J) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => weight_pos _ x _)).trans
    rw [← sum_filter_add_sum_filter_not S (fun y => R < |x-y|)]
    apply add_le_add (le_of_lt (mem_filter.mp hx).2)
    simp only [not_lt]
    apply le_trans _ (hn x (hsub hx))
    calc
      _ ≤ ∑ _y ∈ S.filter (fun y => |x-y| ≤ R), (1:ℝ) := by
        apply sum_le_sum
        intro y _
        unfold weight
        split
        · exact div_le_self (by norm_num) (by simp)
        · norm_num
      _ = _ := by simp
  have hd := dyadic_mass B m l hl hb a T (fun x hx => hs x (hsub hx))
  change ((l:ℝ)+1)*T.card ≤ _
  rcases T.eq_empty_or_nonempty with he|he
  · simp only [he,card_empty,Nat.cast_zero,mul_zero]
    positivity
  have hp : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr he
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 4*2^m by positivity)]

theorem few_bad (δ R K J : ℝ) (hδ : 0 < δ) (hk : 0 ≤ K+J) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ S : Finset ℝ,
      (∀ x ∈ S, 0 ≤ x ∧ x ≤ 2*n) →
      (∀ x ∈ S, ((S.filter fun y => |x-y| ≤ R).card:ℝ) ≤ J) →
      ((S.filter fun x => farMass B R S x < K).card:ℝ) < δ*n := by
  obtain ⟨l,hl⟩ := exists_nat_gt (16*(K+J)/δ)
  rw [div_lt_iff₀ hδ] at hl
  refine ⟨2^l,fun n hn S hs hJ => ?_⟩
  let m := Nat.log 2 n + 1
  have hN : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h1 : n < 2^m := Nat.lt_pow_succ_log_self (by decide) n
  have h2 : (2:ℝ)^(m+1) ≤ 4*n := by
    have h : (2:ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
    unfold m
    rw [pow_succ,pow_succ]
    linarith
  have h3 : (n:ℝ) ≤ 2^m := by exact_mod_cast h1.le
  have h4 : l ≤ m+1 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ l by omega)
    omega
  have he := bad_count (m+1) l h4 (↑(2^l:ℕ)) R K J 0 (by simp) hk S (by
    intro x hx
    rw [zero_add,pow_succ]
    exact ⟨(hs x hx).1,by linarith [(hs x hx).2]⟩) hJ
  have hp : (0:ℝ) < n := by exact_mod_cast hN
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ l+1 by positivity)
  linarith [mul_le_mul_of_nonneg_right h2 hk,mul_lt_mul_of_pos_right hl hp,mul_pos hδ hp]

end W1152
end
end

/- Boole.lean -/
section
open Polynomial Filter Topology Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace W1152

theorem H_cont {S : Finset ℝ} {t : ℝ} (ht : t ∉ S) : ContinuousAt (H S) t := by
  unfold H
  apply tendsto_finsetSum
  intro u hu
  exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
    (sub_ne_zero.mpr (show t ≠ u from fun e => ht (e ▸ hu)))).tendsto

theorem H_pole {S : Finset ℝ} {u : ℝ} (hu : u ∈ S) :
    Tendsto (H S) (𝓝[>] u) atTop ∧ Tendsto (H S) (𝓝[<] u) atBot := by
  have hc := (H_cont (notMem_erase u S)).tendsto
  have he : H S = fun t => (t-u)⁻¹ + H (S.erase u) t := by
    ext t
    rw [H,H,← add_sum_erase S (fun y => 1/(t-y)) hu,one_div]
  rw [he]
  have h : Tendsto (fun x => x-u) (𝓝 u) (𝓝 0) := by
    simpa using (continuousAt_id (x := u)).tendsto.sub (tendsto_const_nhds (x := u))
  have hp : Tendsto (fun x => x-u) (𝓝[>] u) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun x hx => show 0 < x-u from sub_pos.mpr (show u < x from hx)⟩
  have hm : Tendsto (fun x => x-u) (𝓝[<] u) (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun x hx => show x-u < 0 from sub_neg.mpr (show x < u from hx)⟩
  exact ⟨(tendsto_inv_nhdsGT_zero.comp hp).atTop_add (hc.mono_left nhdsWithin_le_nhds),
    (tendsto_inv_nhdsLT_zero.comp hm).atBot_add (hc.mono_left nhdsWithin_le_nhds)⟩

theorem H_zero (S : Finset ℝ) : Tendsto (H S) atTop (𝓝 0) := by
  have ht (u : ℝ) : Tendsto (fun x : ℝ => 1/(x-u)) atTop (𝓝 0) := by
    have hg : Tendsto (fun x : ℝ => x + -u) atTop atTop := tendsto_id.atTop_add (tendsto_const_nhds (x := -u))
    simpa [Function.comp_def,sub_eq_add_neg] using tendsto_inv_atTop_zero.comp hg
  unfold H; simpa using tendsto_finsetSum S (fun u _ => ht u)

theorem endpoint {S : Finset ℝ} {u a : ℝ} (hu : u ∈ S) (ha : 0 < a) :
    ∃ y, u < y ∧ (∀ v ∈ S, u < v → y < v) ∧ H S y = a := by
  have upper : ∃ b, u < b ∧ (∀ v ∈ S, u < v → b < v) ∧ H S b ≤ a := by
    rcases (S.filter (u < ·)).eq_empty_or_nonempty with he|hne
    · obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop u).and
        ((H_zero S).eventually (gt_mem_nhds ha))).exists
      exact ⟨b,hb,fun v hv h => False.elim (by
        have : v ∈ S.filter (u < ·) := mem_filter.mpr ⟨hv,h⟩
        simp [he] at this),le_of_lt hb'⟩
    obtain ⟨v,hv,hmin⟩ := exists_min_image _ id hne
    obtain ⟨hv',huv⟩ := mem_filter.mp hv
    obtain ⟨b,hb,hlt,hb'⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds huv)).and (eventually_mem_nhdsWithin.and
        ((H_pole hv').2.eventually (eventually_le_atBot a)))).exists
    exact ⟨b,hb,fun w hw huw => lt_of_lt_of_le hlt (hmin w (mem_filter.mpr ⟨hw,huw⟩)),hb'⟩
  obtain ⟨b,hb,hend,hba⟩ := upper
  obtain ⟨c,hc,hcb,hca⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hb)).and
      ((H_pole hu).1.eventually (eventually_ge_atTop a)))).exists
  have hc' : u < c := hc
  have ht : ContinuousOn (H S) (Set.Icc c b) := fun x hx =>
    (H_cont (fun h => (hend x h (hc'.trans_le hx.1)).not_ge hx.2)).continuousWithinAt
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' (le_of_lt hcb) ht
    (show a ∈ Set.Icc _ _ from ⟨hba,hca⟩)
  exact ⟨y,hc'.trans_le hy.1,fun v hv h => hy.2.trans_lt (hend v hv h),he⟩

theorem log_derivative (S : Finset ℝ) {t : ℝ} (ht : t ∉ S) :
    (derivative (nodePoly S)).eval t = (nodePoly S).eval t * H S t := by
  rw [node_eval,nodePoly,derivative_prod_finset,eval_finsetSum,H,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [derivative_X_sub_C,mul_one,eval_prod,← prod_erase_mul S (fun x => t-x) hu]
  simp only [eval_sub,eval_X,eval_C]
  have h : t-u ≠ 0 := sub_ne_zero.mpr fun e => ht (e ▸ hu)
  field_simp

theorem endpoint_sum (S : Finset ℝ) (y : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hy : ∀ u ∈ S, u < y u ∧ (∀ v ∈ S, u < v → y u < v) ∧ H S (y u) = a) :
    ∑ u ∈ S, (y u - u) = S.card / a := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  have hi : Set.InjOn y S := by
    intro u hu v hv he
    rcases lt_trichotomy u v with h'|h'|h'
    · exact False.elim (((hy u hu).2.1 _ hv h').trans (hy v hv).1 |>.ne he)
    · exact h'
    · exact False.elim (((hy v hv).2.1 _ hu h').trans (hy u hu).1 |>.ne he.symm)
  let P := nodePoly S
  let Q := P - C a⁻¹ * derivative P
  let Y := ∏ u ∈ S, (X - C (y u))
  have hm : P.Monic := monic_prod_X_sub_C id S
  have hp : P.natDegree = S.card := by
    unfold P nodePoly
    rw [natDegree_prod_of_monic _ _ (fun u _ => monic_X_sub_C u)]
    simp
  have hn : Y.natDegree = S.card := by
    unfold Y
    rw [natDegree_prod_of_monic _ _ (fun u _ => monic_X_sub_C (y u))]
    simp
  have hd : (C a⁻¹ * derivative P).natDegree < P.natDegree := by
    apply lt_of_le_of_lt (natDegree_C_mul_le ..)
    apply lt_of_le_of_lt (natDegree_derivative_le _)
    have := card_pos.mpr h
    omega
  have hdvd : Y ∣ Q := by
    apply Finset.prod_dvd_of_coprime
    · exact fun _ hu _ hv he => pairwise_coprime_X_sub_C (Function.injective_id (α := ℝ))
        (show _ ≠ _ from fun e => he (hi hu hv e))
    intro u hu
    have hu' := hy u hu
    have hne : y u ∉ S := fun he => (hu'.2.1 _ he hu'.1).false
    unfold Q P
    rw [dvd_iff_isRoot,IsRoot,eval_sub,eval_mul,eval_C,log_derivative S hne,hu'.2.2]
    field_simp
    ring
  have he : Q = Y := eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C y S)
    (hm.sub_of_left (degree_lt_degree hd)) hdvd
    (by rw [hn,← hp]; exact (natDegree_sub_eq_left_of_natDegree_lt hd).le)
  have hq : Q.natDegree = S.card := he ▸ hn
  have h1 : Y.nextCoeff = -∑ u ∈ S, y u := by
    unfold Y; rw [Monic.nextCoeff_prod _ _ (fun u _ => monic_X_sub_C _)]
    simp [nextCoeff_X_sub_C]
  have h2 : P.nextCoeff = -∑ u ∈ S, u := by
    unfold P; rw [nodePoly,Monic.nextCoeff_prod _ _ (fun u _ => monic_X_sub_C _)]
    simp only [nextCoeff_X_sub_C]; rw [← Finset.sum_neg_distrib]
  have h3 := hm.coeff_natDegree
  rw [hp] at h3
  have hh := card_pos.mpr h
  rw [← he,nextCoeff,hq,if_neg hh.ne'] at h1; unfold Q at h1; rw [coeff_sub,coeff_C_mul,coeff_derivative,
    Nat.sub_add_cancel hh,h3] at h1
  rw [nextCoeff,hp,if_neg hh.ne'] at h2
  rw [sum_sub_distrib,div_eq_mul_inv]
  rw [Nat.cast_sub hh,Nat.cast_one] at h1
  linarith

theorem boole_cover (S : Finset ℝ) (a : ℝ) (ha : 0 < a) :
    ∃ y : ℝ → ℝ, (∀ u ∈ S, u < y u) ∧ (∑ u ∈ S, (y u - u)) = S.card/a ∧
      ∀ t, t ∉ S → a < H S t → ∃ u ∈ S, t ∈ Set.Ioo u (y u) := by
  choose! y hy using fun u (hu : u ∈ S) => endpoint hu ha
  refine ⟨y,fun u hu => (hy u hu).1,endpoint_sum S y a ha hy,?_⟩
  intro t ht hh
  have hne : (S.filter (· < t)).Nonempty := by
    by_contra he
    have hn : H S t ≤ 0 := by
      refine sum_nonpos fun u hu => div_nonpos_of_nonneg_of_nonpos zero_le_one ?_
      exact sub_nonpos.mpr (le_of_not_gt fun e => he ⟨u,mem_filter.mpr ⟨hu,e⟩⟩)
    linarith
  obtain ⟨u,hu,hmax⟩ := exists_max_image _ id hne
  obtain ⟨hu',hut⟩ := mem_filter.mp hu
  refine ⟨u,hu',hut,?_⟩
  by_contra! hty
  have he : H S t ≤ H S (y u) := by
    apply sum_le_sum
    intro v hv
    by_cases hv' : v < t
    · have h1 : v ≤ u := hmax v (mem_filter.mpr ⟨hv,hv'⟩)
      exact one_div_le_one_div_of_le (sub_pos.mpr (h1.trans_lt (hy u hu').1))
        (by linarith)
    · have hvt : t < v := lt_of_le_of_ne (le_of_not_gt hv') (fun e => ht (e ▸ hv))
      have hq := one_div_le_one_div_of_le (sub_pos.mpr hvt) (show v-t ≤ v-y u by linarith)
      rw [show t-v = -(v-t) by ring,show y u-v = -(v-y u) by ring,div_neg,div_neg]
      exact neg_le_neg hq
  exact hh.not_ge (he.trans_eq (hy u hu').2.2)

theorem boole_tail (S : Finset ℝ) (a : ℝ) (ha : 0 < a) :
    volume {t : ℝ | t ∉ S ∧ a < |H S t|} ≤ ENNReal.ofReal (2*S.card/a) := by
  let T := S.image (fun x => -x)
  have hinj : Function.Injective (fun x : ℝ => -x) := neg_injective
  have he (t : ℝ) : H T (-t) = -H S t := by
    unfold H T
    rw [sum_image hinj.injOn,← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [show -t - -x = -(t-x) by ring,div_neg]
  obtain ⟨y,hy,hsy,hcy⟩ := boole_cover S a ha
  obtain ⟨z,hz,hsz,hcz⟩ := boole_cover T a ha
  let P := ⋃ x ∈ S, Set.Ioo x (y x)
  let N := ⋃ x ∈ T, Set.Ioo (-z x) (-x)
  have hs : {t : ℝ | t ∉ S ∧ a < |H S t|} ⊆ P ∪ N := by
    rintro t ⟨ht,hh⟩
    rcases lt_abs.mp hh with h|h
    · obtain ⟨u,hu,hu'⟩ := hcy t ht h
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨u,hu,hu'⟩)
    · have ht' : -t ∉ T := by simp [T,ht]
      obtain ⟨u,hu,h1,h2⟩ := hcz (-t) ht' (by rw [he]; linarith)
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨u,hu,by constructor <;> linarith⟩)
  have hp : volume P ≤ ENNReal.ofReal (S.card/a) := by
    refine (measure_biUnion_finset_le S (fun x => Set.Ioo x (y x))).trans_eq ?_
    simp only [Real.volume_Ioo]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x hx => sub_nonneg.mpr (hy x hx).le),hsy]
  have hn : volume N ≤ ENNReal.ofReal (S.card/a) := by
    refine (measure_biUnion_finset_le T (fun x => Set.Ioo (-z x) (-x))).trans_eq ?_
    simp only [Real.volume_Ioo,neg_sub_neg]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x hx => sub_nonneg.mpr (hz x hx).le),hsz]
    rw [show T.card = S.card from card_image_of_injective S hinj]
  apply (measure_mono hs).trans
  refine ((measure_union_le _ _).trans (add_le_add hp hn)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring


theorem shifted_square (x h : ℝ) (hh : 0 < h) (hx : h < |x|) :
    2*h*(1/x)^2 ≤ 1/(x-h) - 1/(x+h) := by
  have h1 : 0 < (x-h)*(x+h) := by
    have he := pow_lt_pow_left₀ hx hh.le (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at he
    nlinarith
  have hx' : x ≠ 0 := abs_pos.mp (hh.trans hx)
  rw [div_sub_div _ _ (left_ne_zero_of_mul h1.ne') (right_ne_zero_of_mul h1.ne'),
    div_pow,one_pow,← mul_div_assoc,div_le_div_iff₀ (sq_pos_of_ne_zero hx') h1]
  nlinarith [show 0 < h^3 by positivity]

theorem V_control (S : Finset ℝ) (t h a : ℝ) (hh : 0 < h)
    (hx : ∀ u ∈ S, h < |t-u|)
    (hl : |H (S.image (fun u => u+h)) t| ≤ a)
    (hr : |H (S.image (fun u => u-h)) t| ≤ a) :
    V S t ≤ a/h := by
  unfold H at hl hr
  rw [sum_image (by intros i _ j _ he; exact add_right_cancel he)] at hl
  rw [sum_image (by intros i _ j _ he; change i-h = j-h at he; linarith)] at hr
  have he : 2*h*V S t ≤ (∑ u ∈ S, 1/(t-(u+h))) - (∑ u ∈ S, 1/(t-(u-h))) := by
    rw [V,Finset.mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun u hu => ?_
    rw [show t-(u+h) = t-u-h by ring,show t-(u-h) = t-u+h by ring]
    exact shifted_square _ _ hh (hx u hu)
  rw [le_div_iff₀ hh]
  linarith [(abs_le.mp hl).2,(abs_le.mp hr).1]

theorem good_region (S : Finset ℝ) (a h : ℝ) (ha : 0 < a) (hh : 0 < h) :
    volume {t : ℝ | t ∈ S ∨ a < |H S t| ∨ a/h < V S t} ≤
      ENNReal.ofReal (S.card*(2*h) + 3*(2*S.card/a)) := by
  let near := ⋃ u ∈ S, Set.Icc (u-h) (u+h)
  let bad := fun T : Finset ℝ => {t : ℝ | t ∉ T ∧ a < |H T t|}
  let L := S.image fun u => u+h
  let R := S.image fun u => u-h
  have hs : {t : ℝ | t ∈ S ∨ a < |H S t| ∨ a/h < V S t} ⊆
      near ∪ (bad S ∪ (bad L ∪ bad R)) := by
    intro t ht
    by_cases hn : t ∈ near
    · exact Or.inl hn
    have hf : ∀ u ∈ S, h < |t-u| := by
      intro u hu
      by_contra! he
      obtain ⟨h1,h2⟩ := abs_le.mp he
      exact hn (Set.mem_iUnion₂.mpr ⟨u,hu,by constructor <;> linarith⟩)
    have ht' : t ∉ S := fun e => by simpa using (hh.trans (hf t e))
    have hl : t ∉ L := by
      intro e
      obtain ⟨u,hu,rfl⟩ := mem_image.mp e
      simpa [abs_of_pos hh] using hf u hu
    have hr : t ∉ R := by
      intro e
      obtain ⟨u,hu,rfl⟩ := mem_image.mp e
      simpa [abs_of_pos hh] using hf u hu
    right
    rcases ht with h1|h1|h1
    · contradiction
    · exact Or.inl ⟨ht',h1⟩
    right
    by_cases e : a < |H L t|
    · exact Or.inl ⟨hl,e⟩
    exact Or.inr ⟨hr,lt_of_not_ge fun g => h1.not_ge (V_control S t h a hh hf (le_of_not_gt e) g)⟩
  have hn : volume near ≤ ENNReal.ofReal (S.card*(2*h)) := by
    refine (measure_biUnion_finset_le S (fun u => Set.Icc (u-h) (u+h))).trans_eq ?_
    simp only [Real.volume_Icc,show ∀ u : ℝ, u+h-(u-h) = 2*h by intro; ring]
    rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
    simp
  have hb (T : Finset ℝ) (ht : T.card ≤ S.card) :
      volume (bad T) ≤ ENNReal.ofReal (2*S.card/a) :=
    (boole_tail T a ha).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by gcongr) ha.le))
  refine (measure_mono hs).trans (((measure_union_le _ _).trans (add_le_add hn
    ((measure_union_le _ _).trans (add_le_add (hb S le_rfl)
      ((measure_union_le _ _).trans (add_le_add (hb L card_image_le) (hb R card_image_le))))))).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring


theorem exceptional (S : Finset ℝ) (N C : ℝ) (hn : S.card ≤ N)
    (hN : 0 < N) (hc : 0 < C) :
    volume {t : ℝ | t ∈ S ∨ C*N < |H S t| ∨ (C*N)^2 < V S t} ≤
      ENNReal.ofReal (8/C) := by
  have he := good_region S (C*N) (1/(C*N)) (by positivity) (by positivity)
  rw [show C*N/(1/(C*N)) = (C*N)^2 by field_simp] at he
  refine he.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ N*(2*(1/(C*N)))+3*(2*N/(C*N)) := by gcongr
    _ = _ := by field_simp; ring

end W1152
end
end

/- Faces.lean -/
section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace W1152
variable {ι : Type} [Fintype ι]

def tight (y : ι → ℝ) (T : ℝ) := univ.filter fun i => |y i| = T

def stepTo (y v T : ℝ) := if 0 < v then (T-y)/v else (-T-y)/v

theorem travel {y v T : ℝ} (hy : |y| < T) (hv : v ≠ 0) :
    0 < stepTo y v T ∧ |y + stepTo y v T * v| = T ∧
    ∀ t, 0 ≤ t → t ≤ stepTo y v T → |y+t*v| ≤ T := by
  have ht := (abs_nonneg y).trans hy.le
  obtain ⟨h1,h2⟩ := abs_lt.mp hy
  unfold stepTo
  split
  · next h =>
      refine ⟨div_pos (by linarith) h,?_,fun t ht' hle => ?_⟩
      · rw [div_mul_cancel₀ _ hv,add_sub_cancel,abs_of_nonneg ht]
      · rw [le_div_iff₀ h] at hle
        exact abs_le.mpr ⟨by linarith [mul_nonneg ht' h.le],by linarith⟩
  · next h =>
      have hn : v < 0 := lt_of_le_of_ne (le_of_not_gt h) hv
      refine ⟨div_pos_of_neg_of_neg (by linarith) hn,?_,fun t ht' hle => ?_⟩
      · rw [div_mul_cancel₀ _ hv,add_sub_cancel,abs_neg,abs_of_nonneg ht]
      · rw [le_div_iff_of_neg hn] at hle
        exact abs_le.mpr ⟨by linarith,by linarith [mul_nonpos_of_nonneg_of_nonpos ht' hn.le]⟩

theorem more_tight (y v : ι → ℝ) (T : ℝ) (h : ∀ i, |y i| ≤ T)
    (hz : ∀ i ∈ tight y T, v i = 0) (hne : ∃ i, v i ≠ 0) :
    ∃ t : ℝ, (∀ i, |y i+t*v i| ≤ T) ∧
      (tight y T).card < (tight (fun i => y i+t*v i) T).card := by
  let S := univ.filter (fun i => v i ≠ 0)
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_min_image S (fun j => stepTo (y j) (v j) T) hs
  have hl (j) (hj : v j ≠ 0) : |y j| < T :=
    lt_of_le_of_ne (h j) (fun he => hj (hz j (mem_filter.mpr ⟨mem_univ _,he⟩)))
  have hv := (mem_filter.mp hi).2
  obtain ⟨hp,he,_⟩ := travel (hl i hv) hv
  refine ⟨stepTo (y i) (v i) T,?_,?_⟩
  · intro j
    by_cases hj : v j = 0
    · simpa [hj] using h j
    exact (travel (hl j hj) hj).2.2 _ hp.le (hm j (mem_filter.mpr ⟨mem_univ _,hj⟩))
  · apply card_lt_card
    refine (ssubset_iff_of_subset ?_).mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩,
      fun e => hv (hz i e)⟩
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,by simpa [hz j hj] using (mem_filter.mp hj).2⟩

def adjust (b w x : ι → ℝ) (q : ℝ[X]) := fun i => b i + w i * q.eval (x i)

theorem reach_face (b w x : ι → ℝ) (T : ℝ) (d : ℕ) (hd : d ≤ Fintype.card ι)
    (hw : ∀ i, w i ≠ 0) (hx : Function.Injective x) (q : ℝ[X])
    (hq : q = 0 ∨ q.natDegree < d) (hy : ∀ i, |adjust b w x q i| ≤ T) :
    ∃ p : ℝ[X], (p = 0 ∨ p.natDegree < d) ∧ (∀ i, |adjust b w x p i| ≤ T) ∧
      d ≤ (tight (adjust b w x p) T).card := by
  let P := fun k => ∃ p : ℝ[X], (p = 0 ∨ p.natDegree < d) ∧
    (∀ i, |adjust b w x p i| ≤ T) ∧ (tight (adjust b w x p) T).card = k
  obtain ⟨p,hp,hb,he⟩ := Nat.findGreatest_spec (P := P)
    (tight (adjust b w x q) T).card_le_univ ⟨q,hq,hy,rfl⟩
  refine ⟨p,hp,hb,?_⟩
  by_contra! hn
  let S := tight (adjust b w x p) T
  let f := ∏ i ∈ S, (X - C (x i))
  have hf : f.natDegree < d := by
    unfold f
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simpa using (show S.card < d from hn)
  let v := fun i => w i * f.eval (x i)
  have hz : ∀ i ∈ S, v i = 0 := by
    intro i hi
    simp only [v,f,eval_prod,eval_sub,eval_X,eval_C]
    rw [prod_eq_zero hi (sub_self _),mul_zero]
  have hnz : ∃ i, v i ≠ 0 := by
    have hu : S ≠ univ := fun e => by
      have : S.card < d := hn
      rw [e,card_univ] at this
      omega
    obtain ⟨i,_,hi⟩ := (ssubset_iff_of_subset (subset_univ S)).mp (ssubset_univ_iff.mpr hu)
    refine ⟨i,mul_ne_zero (hw i) ?_⟩
    simp only [f,eval_prod,eval_sub,eval_X,eval_C]
    exact prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (fun h => hi (hx h ▸ hj))
  obtain ⟨t,ht,hm⟩ := more_tight _ _ _ hb hz hnz
  let g := p + C t * f
  have hg : g.natDegree < d := by
    apply lt_of_le_of_lt (natDegree_add_le ..)
    apply max_lt _ ((natDegree_C_mul_le ..).trans_lt hf)
    rcases hp with rfl|hp
    · simp; omega
    exact hp
  have ha : adjust b w x g = fun i => adjust b w x p i + t * v i := by
    ext i; simp only [adjust,g,v,eval_add,eval_mul,eval_C]; ring
  have ht' : ∀ i, |adjust b w x g i| ≤ T := by rw [ha]; exact ht
  rw [← ha] at hm
  exact hm.not_ge (he.symm ▸ Nat.le_findGreatest (P := P)
    (tight (adjust b w x g) T).card_le_univ ⟨g,Or.inr hg,ht',rfl⟩)

end W1152
end
end

/- Volume.lean -/
section
open Matrix MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace W1152

theorem box_volume {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (T : ℝ) (ha : A.det ≠ 0) :
    volume {x : ι → ℝ | ∀ i, |(A *ᵥ x + b) i| ≤ T} =
      ENNReal.ofReal |A.det⁻¹| * (ENNReal.ofReal (2*T)) ^ Fintype.card ι := by
  let L := fun i => -T - b i
  let U := fun i => T - b i
  have he : {x : ι → ℝ | ∀ i, |(A *ᵥ x + b) i| ≤ T} =
      (toLin' A) ⁻¹' Set.Icc L U := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_Icc,toLin'_apply,Pi.le_def,
      Pi.add_apply,abs_le,L,U]
    constructor
    · intro h
      exact ⟨fun i => by linarith [(h i).1], fun i => by linarith [(h i).2]⟩
    · rintro ⟨h1,h2⟩ i
      exact ⟨by linarith [h1 i],by linarith [h2 i]⟩
  rw [he,← Measure.map_apply (LinearMap.continuous_on_pi _).measurable measurableSet_Icc,
    Real.map_matrix_volume_pi_eq_smul_volume_pi ha,Measure.smul_apply,
    smul_eq_mul,Real.volume_Icc_pi]
  simp only [show ∀ i, U i - L i = 2*T by intro i; unfold U L; ring,prod_const,card_univ]

variable {m d : ℕ}

def faceSet (A : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin m) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin m) ℝ) (V : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → ℝ) (z : Fin d → ℝ) (T : ℝ) :=
  {x : Fin m → ℝ | ∃ c : Fin d → ℝ, G *ᵥ x + V *ᵥ c = z ∧
    ∀ i, |(A *ᵥ x + P *ᵥ c + b) i| ≤ T}

theorem face_volume (A : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin m) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin m) ℝ) (V : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → ℝ) (z : Fin d → ℝ) (T L : ℝ) (hv : V.det ≠ 0)
    (hl : 0 < L) (hd : L^m * |V.det| ≤ |(fromBlocks A P G V).det|) :
    volume (faceSet A P G V b z T) ≤ ENNReal.ofReal ((2*T)/L) ^ m := by
  let B := V⁻¹ * G
  have hi := isUnit_iff_ne_zero.mpr hv
  have hz : G - V * B = 0 := by
    unfold B
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hi,Matrix.one_mul,sub_self]
  rw [block_det A P G B V hz,abs_mul] at hd
  have hb := le_of_mul_le_mul_right hd (abs_pos.mpr hv)
  have hp : 0 < |(A - P * B).det| := (pow_pos hl _).trans_le hb
  let w := P *ᵥ (V⁻¹ *ᵥ z) + b
  have hs : faceSet A P G V b z T ⊆
      {x : Fin m → ℝ | ∀ i, |((A-P*B) *ᵥ x + w) i| ≤ T} := by
    rintro x ⟨c,hc,ht⟩
    have h : V⁻¹ *ᵥ z = B *ᵥ x + c := by
      rw [← hc,mulVec_add,mulVec_mulVec,mulVec_mulVec,nonsing_inv_mul _ hi,one_mulVec]
    simp only [Set.mem_ofPred_eq]
    unfold w
    rw [h,mulVec_add,sub_mulVec,← mulVec_mulVec]
    rw [show A *ᵥ x - P *ᵥ B *ᵥ x + (P *ᵥ B *ᵥ x + P *ᵥ c + b) =
      A *ᵥ x + P *ᵥ c + b by abel]
    exact ht
  apply (measure_mono hs).trans
  rw [box_volume _ _ _ (abs_pos.mp hp),Fintype.card_fin,abs_inv,
    ENNReal.ofReal_div_of_pos hl,ENNReal.div_eq_inv_mul,mul_pow]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_inv_of_pos hl,← ENNReal.ofReal_pow (by positivity : 0 ≤ L⁻¹),inv_pow]
  apply ENNReal.ofReal_le_ofReal
  simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hl _) hb

theorem powers_ne (y : Fin d → ℝ) (hy : Function.Injective y) :
    (powers y d).det ≠ 0 := by
  classical
  let S := univ.image y
  have hs (j) : y j ∈ S := mem_image_of_mem _ (mem_univ j)
  let R := Matrix.of fun i j : Fin d => (basis S (y j)).coeff i.val
  have hr : powers y d * R = 1 := by
    ext i j
    have hd : (basis S (y j)).natDegree < d := by
      unfold basis
      apply lt_of_le_of_lt Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_C,add_zero,nodePoly,
        Polynomial.natDegree_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)]
      have h : S.card = d := by simp [S,card_image_of_injective _ hy]
      have ht := card_erase_lt_of_mem (hs j)
      simpa [h] using ht
    have hh := basis_node (hs j) (hs i)
    rw [Polynomial.eval_eq_sum_range' hd,← Fin.sum_univ_eq_sum_range] at hh; simp only [hy.eq_iff] at hh
    rw [Matrix.mul_apply,Matrix.one_apply,← hh]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have he := congrArg Matrix.det hr
  rw [det_mul,det_one] at he
  exact left_ne_zero_of_mul (he.symm ▸ one_ne_zero)

def scaleRows {α β : Type} (v : α → ℝ) (A : Matrix α β ℝ) :=
  Matrix.of fun i j => v i * A i j

theorem scale_block (u : Fin m → ℝ) (v : Fin d → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin m) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin m) ℝ) (V : Matrix (Fin d) (Fin d) ℝ) :
    (fromBlocks (scaleRows u A) (scaleRows u P) (scaleRows v G) (scaleRows v V)).det =
      ((∏ i, u i) * ∏ i, v i) * (fromBlocks A P G V).det := by
  have he : fromBlocks (scaleRows u A) (scaleRows u P) (scaleRows v G) (scaleRows v V) =
      scaleRows (Sum.elim u v) (fromBlocks A P G V) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [he,scaleRows,det_mul_column,Fintype.prod_sum_type]
  rfl

theorem weighted_det (t : Fin m → ℝ) (y : Fin d → ℝ)
    (U : Fin m → Finset ℝ) (a : Fin m → ℝ → ℝ)
    (ha : ∀ i, ∀ x ∈ U i, 0 ≤ a i x)
    (hu : ∀ i j, ∀ x ∈ U j, t i ≠ x)
    (ht : spaced t) (h : separated t y) (hd : ∀ j, ∀ x ∈ U j, |x - t j| ≤ 1)
    (u : Fin m → ℝ) (v : Fin d → ℝ)
    (D : ℝ) (hD : 0 < D) (hmd : d ≤ m)
    (hdiag : ∀ i, D ≤ |u i| * ∑ x ∈ U i, a i x) :
    let f := fun j x => a j x * (t j - x)
    (1/2 * Real.exp (-4) * D)^m * |(scaleRows v (powers y d)).det| ≤
      |(fromBlocks (scaleRows u (groupM t U f)) (scaleRows u (powers t d))
        (scaleRows v (groupM y U f)) (scaleRows v (powers y d))).det| := by
  intro f
  rw [scale_block,scaleRows,det_mul_column,abs_mul,abs_mul,abs_mul]
  have hp : D^m ≤ |∏ i, u i| * (∏ i, ∑ x ∈ U i, a i x) := by
    rw [abs_prod,← prod_mul_distrib]
    simpa using (prod_le_prod (s := univ) (fun _ _ => hD.le) (fun i _ => hdiag i))
  have he : Real.exp (-4)^m ≤ Real.exp (-(3*(m:ℝ)+d)) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith [show (d:ℝ) ≤ m by exact_mod_cast hmd]
  have hm := grouped_with_powers t y U a ha hu ht h hd
  dsimp only at hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  rw [mul_pow,mul_pow]
  have hb := mul_le_mul he hp (pow_nonneg hD.le _) (Real.exp_pos _).le
  have HH := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (1/2:ℝ)^m * |∏ j, v j| * |(powers y d).det| by positivity)
  linarith only [HH]

/-- For a fixed choice of the saturated coordinates and their signs, estimate
the volume in the remaining scalar coordinates. The offsets are arbitrary. -/
theorem dense_face_volume (t : Fin m → ℝ) (y : Fin d → ℝ)
    (U : Fin m → Finset ℝ) (a : Fin m → ℝ → ℝ)
    (ha : ∀ i, ∀ x ∈ U i, 0 ≤ a i x)
    (hu : ∀ i j, ∀ x ∈ U j, t i ≠ x)
    (ht : spaced t) (h : separated t y) (hd : ∀ j, ∀ x ∈ U j, |x - t j| ≤ 1)
    (u : Fin m → ℝ) (v : Fin d → ℝ) (hv : ∀ j, v j ≠ 0)
    (b : Fin m → ℝ) (z : Fin d → ℝ) (T D : ℝ) (hD : 0 < D) (hmd : d ≤ m)
    (hdiag : ∀ i, D ≤ |u i| * ∑ x ∈ U i, a i x) :
    let f := fun j x => a j x * (t j - x)
    volume (faceSet (scaleRows u (groupM t U f)) (scaleRows u (powers t d))
      (scaleRows v (groupM y U f)) (scaleRows v (powers y d)) b z T) ≤
      ENNReal.ofReal (2*T / (1/2 * Real.exp (-4) * D)) ^ m := by
  intro f
  have hy : Function.Injective y := by
    intro i j he
    by_contra hn
    have hh : 10 ≤ |y i - y j| := h (.inr i) (.inr j) (by simp [hn])
    rw [he,sub_self,abs_zero] at hh
    norm_num at hh
  apply face_volume _ _ _ _ _ _ T _ _ (by positivity)
  · exact weighted_det t y U a ha hu ht h hd u v D hD hmd hdiag
  · rw [scaleRows,det_mul_column]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hv i) (powers_ne y hy)

end W1152
end
end

/- Grid.lean -/
section
open MeasureTheory Finset Matrix
open scoped ENNReal Classical
noncomputable section
namespace W1152
variable {m d q : ℕ}

def gridPoint (u : Fin m → Fin q) : Fin m → ℝ := fun i => (u i).val / (q:ℝ)

def gridBox (u : Fin m → Fin q) : Set (Fin m → ℝ) :=
  Set.univ.pi fun i => Set.Ioo (gridPoint u i) (gridPoint u i + (q:ℝ)⁻¹)

theorem grid_count (hq : 0 < q) (S : Finset (Fin m → Fin q)) (E : Set (Fin m → ℝ))
    (h : ∀ u ∈ S, gridBox u ⊆ E) (B : ℝ) (hb : 0 ≤ B)
    (he : volume E ≤ ENNReal.ofReal B ^ m) :
    (S.card:ℝ) ≤ (q*B)^m := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hlt (u v : Fin m → Fin q) (x : Fin m → ℝ) (hx : x ∈ gridBox u)
      (hy : x ∈ gridBox v) (i : Fin m) : (u i).val ≤ (v i).val := by
    have hh := (hx i (Set.mem_univ _)).1.trans (hy i (Set.mem_univ _)).2
    unfold gridPoint at hh
    rw [← one_div,← add_div,div_lt_div_iff_of_pos_right hq'] at hh
    have : (u i).val < (v i).val+1 := by exact_mod_cast hh
    omega
  have hd : (↑S : Set (Fin m → Fin q)).PairwiseDisjoint gridBox := by
    intro u _ v _ huv
    refine Set.disjoint_left.mpr fun x hx hy => huv ?_
    exact funext fun i => Fin.ext (le_antisymm (hlt u v x hx hy i) (hlt v u x hy hx i))
  have hm (u : Fin m → Fin q) (_ : u ∈ S) : MeasurableSet (gridBox u) :=
    MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioo
  have hv (u : Fin m → Fin q) : volume (gridBox u) = ENNReal.ofReal ((q:ℝ)⁻¹)^m := by
    unfold gridBox
    rw [Real.volume_pi_Ioo]
    simp
  have ht : volume (⋃ u ∈ S, gridBox u) ≤ ENNReal.ofReal B ^ m :=
    (measure_mono (Set.iUnion₂_subset h)).trans he
  rw [measure_biUnion_finset hd hm] at ht
  simp only [hv,sum_const,nsmul_eq_mul] at ht
  have hr := ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.ofReal_ne_top) : ENNReal.ofReal B ^ m ≠ ⊤) ht
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hb,ENNReal.toReal_ofReal (by positivity),inv_pow,← div_eq_mul_inv,
    div_le_iff₀ (by positivity)] at hr
  rwa [mul_pow,mul_comm]

theorem near_box (hq : 0 < q) (u : Fin m → Fin q) (x : Fin m → ℝ) (hx : x ∈ gridBox u)
    (A : Matrix (Fin m) (Fin m) ℝ) (T : ℝ)
    (hA : ∀ i, ∑ j, |A i j| ≤ q*T) :
    ∀ i, |(A *ᵥ (x-gridPoint u)) i| ≤ T := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  intro i
  refine (abs_sum_le_sum_abs (fun j => A i j * ((x-gridPoint u) j)) univ).trans ?_
  calc
    _ ≤ ∑ j, |A i j| * (q:ℝ)⁻¹ := by
      refine sum_le_sum fun j _ => ?_
      obtain ⟨h1,h2⟩ := hx j (Set.mem_univ _)
      rw [abs_mul,Pi.sub_apply,abs_of_pos (sub_pos.mpr h1)]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul,← div_eq_mul_inv,div_le_iff₀ hp,mul_comm T]
      exact hA i

/-- The grid spacing is chosen after the coefficients. The bound on the
fraction of successful grid points is independent of the spacing. -/
theorem face_count (hq : 0 < q) (S : Finset (Fin m → Fin q))
    (A : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin m) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin m) ℝ) (V : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → ℝ) (z : Fin d → ℝ) (T L : ℝ) (ht : 0 < T) (hv : V.det ≠ 0)
    (hl : 0 < L) (hd : L^m * |V.det| ≤ |(fromBlocks A P G V).det|)
    (hA : ∀ i, ∑ j, |(A - P * (V⁻¹ * G)) i j| ≤ q*T)
    (hs : ∀ u ∈ S, gridPoint u ∈ faceSet A P G V b z T) :
    (S.card:ℝ) ≤ (q * (4*T/L))^m := by
  have hm := face_volume A P G V b z (2*T) L hv hl hd
  rw [show (2:ℝ)*(2*T) = 4*T by ring] at hm
  refine grid_count hq S _ ?_ _ (by positivity) hm
  intro u hu x hx
  obtain ⟨c,hc,hb⟩ := hs u hu
  let e := x-gridPoint u
  let F := V⁻¹ * G
  have he : x = gridPoint u + e := by unfold e; abel
  have hi : V * F = G := by
    unfold F
    rw [← Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hv),Matrix.one_mul]
  refine ⟨c - F *ᵥ e,?_,?_⟩
  · rw [he,mulVec_add,mulVec_sub V,mulVec_mulVec,hi,← hc]
    abel
  · have ha : A *ᵥ x + P *ᵥ (c-F *ᵥ e) + b =
        (A *ᵥ gridPoint u + P *ᵥ c + b) + (A-P*F) *ᵥ e := by
      rw [he,mulVec_add,mulVec_sub P,sub_mulVec,mulVec_mulVec]
      abel
    intro i
    rw [ha,Pi.add_apply,two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hb i) (near_box hq u x hx _ T hA i))

end W1152
end
end

/- Reduction.lean -/
section
open Matrix Finset MeasureTheory Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace W1152

/-- One boundary case, with the unused coordinates of the assignment fixed.
The map into the m retained grid coordinates must be injective on this case. -/
def FaceCase {r : ℕ} (q m : ℕ) (T L : ℝ) (S : Finset (Fin r)) : Prop :=
  ∃ (d : ℕ) (u : Fin r → Fin m → Fin q)
    (A : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin m) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin m) ℝ) (V : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → ℝ) (z : Fin d → ℝ),
    Set.InjOn u S ∧ V.det ≠ 0 ∧ L^m * |V.det| ≤ |(fromBlocks A P G V).det| ∧
    (∀ i, ∑ j, |(A - P * (V⁻¹ * G)) i j| ≤ q*T) ∧
    ∀ a ∈ S, gridPoint (u a) ∈ faceSet A P G V b z T

def FaceCover (s q m : ℕ) (T L : ℝ) (S : Finset (Fin (q^s))) : Prop :=
  ∃ f : Fin (q^s) → Fin (4^s * q^(s-m)),
    ∀ j, (S.filter (fun a => f a = j)).Nonempty →
      FaceCase q m T L (S.filter (fun a => f a = j))

theorem cover_count {s q m : ℕ} {T L : ℝ} {S : Finset (Fin (q^s))}
    (hq : 0 < q) (ht : 0 < T) (hl : 0 < L) (hm : m ≤ s)
    (h : FaceCover s q m T L S) :
    (S.card:ℝ) ≤ 4^s * (q:ℝ)^s * (4*T/L)^m := by
  obtain ⟨f,hf⟩ := h
  have he : S.card = ∑ j, (S.filter (fun a => f a = j)).card :=
    card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)
  rw [he,Nat.cast_sum]
  calc
    _ ≤ ∑ _j : Fin (4^s*q^(s-m)), ((q:ℝ)*(4*T/L))^m := by
      refine sum_le_sum fun j _ => ?_
      rcases (S.filter (fun a => f a = j)).eq_empty_or_nonempty with h0|hn
      · rw [h0,card_empty,Nat.cast_zero]; positivity
      obtain ⟨d,u,A,P,G,V,b,z,hi,hv,hd,hA,hS⟩ := hf j hn
      rw [← card_image_of_injOn hi]
      apply face_count hq _ A P G V b z T L ht hv hl hd hA
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact hS a ha
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
        Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
      rw [← mul_assoc, mul_assoc (4^s:ℝ),← pow_add,Nat.sub_add_cancel hm]

theorem rare_count {s q k m : ℕ} {T L : ℝ} (hq : 0 < q)
    (ht : 0 < T) (hl : 0 < L)
    (h : (8:ℝ)^s * (4*T/L)^m * s < k) :
    2^s * ⌊(4:ℝ)^s * (q:ℝ)^s * (4*T/L)^m⌋₊ * s < q^s * k := by
  have he := mul_lt_mul_of_pos_left h (show 0 < (q:ℝ)^s by positivity)
  have hn := Nat.floor_le (show 0 ≤ (4:ℝ)^s * (q:ℝ)^s * (4*T/L)^m by positivity)
  have ht' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
    (show 0 ≤ (2:ℝ)^s by positivity)) (Nat.cast_nonneg (α := ℝ) s)
  rw [show (8:ℝ) = 2*4 by norm_num,mul_pow] at he
  have hfinal := lt_of_le_of_lt ht' (lt_of_eq_of_lt (by ring) he)
  exact_mod_cast hfinal

/-- Geometry and interpolation still needed to finish the proof.
There is no assumed estimate on the cardinality or measure of bad proposals. -/
def GeometricRows (D : Rows) (ε : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, ∃ γ : ℝ, 0 < γ ∧
    ∀ (F : Finset ℝ) (I : Finset ℕ) (base : Data), 0 ∉ I →
      ∃ (n s q k m : ℕ) (w L : ℝ) (G : Fin s → Set ℝ) (color : Fin s → Bool)
        (v : Fin (q^s) → Data),
        j ≤ n ∧ 1 ≤ n ∧ n ∉ I ∧ 0 < w ∧ 0 < L ∧ 0 < q ∧ m ≤ s ∧
        (8:ℝ)^s * (4*((j:ℝ)+1)/L)^m * s < k ∧
        (∀ i, MeasurableSet (G i)) ∧ (∀ i, (G i).Nonempty) ∧
        (∀ i, (μ (G i)).toReal ≤ w) ∧
        (∀ a, ∀ x ∈ D n, x ∉ F → |v a x - base x| ≤ budget j) ∧
        (∀ t, (∀ i, t i ∈ G i) → ∀ S,
          FaceCover s q m (j+1) L (badProposals D ε F n v (j+1) color k t S)) ∧
        ∀ p : Polys, admissible ε p → budget j ≤ cost p (j+1) I →
          (μ (level p (j+1) I \ ⋃ i, G i)).toReal + ((3*k : ℕ):ℝ)*w + γ ≤ cost p (j+1) I

theorem cells_of_geometry {D : Rows} {ε : ℕ → ℝ} (h : GeometricRows D ε) :
    CellEstimate D ε := by
  intro j
  obtain ⟨γ,hγ,H⟩ := h j
  refine ⟨γ,hγ,fun F I base hposI => ?_⟩
  obtain ⟨n,s,q,k,m,w,L,G,color,v,hj,hn,hi,hw,hl,hq,hm,hr,hg,he,hb,hv,hc,hcov⟩ :=
    H F I base hposI
  have ht : 0 < (j:ℝ)+1 := by positivity
  exact ⟨n,s,q^s,k,_,w,G,color,v,hj,hn,hi,hw,rare_count hq ht hl hr,hg,he,hb,hv,
    fun t hmem S => Nat.le_floor (cover_count hq ht hl hm (hc t hmem S)),hcov⟩

def GeometryHypothesis : Prop :=
  ∀ nodes : Rows, (∀ n, (nodes n).card = n) →
    (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) → GeometricRows nodes ε

theorem rowEstimate_of_geometry (h : GeometryHypothesis) : RowEstimate :=
  fun D hD hloc ε hε hlim =>
    oneRow_of_cells (cells_of_geometry (h D hD hloc ε hε hlim))

theorem erdos_1152_of_geometry (h : GeometryHypothesis) :
    ∀ nodes : ℕ → Finset ℝ, (∀ n, (nodes n).card = n) →
      (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
        ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
          ∀ p : ℕ → ℝ[X],
            (∀ n : ℕ, 1 ≤ n → ((p n).natDegree : ℝ) < (1 + ε n) * n) →
            (∀ n, ∀ x ∈ nodes n, (p n).eval x = f x) →
              ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
                ¬ Tendsto (fun n => (p n).eval t) atTop (𝓝 (f t)) := by
  exact erdos_1152_of_rowEstimate (rowEstimate_of_geometry h)

end W1152
end
end

/- Vertex.lean -/
section
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace W1152
variable {k d : ℕ}

/-- In an affine slice of a cube, maximize the number of saturated inequalities.
The selected rows determine the coefficient vector uniquely. -/
theorem vertex (P : Matrix (Fin k) (Fin d) ℝ) (b : Fin k → ℝ) (T : ℝ)
    (hi : Function.Injective P.mulVec) (c : Fin d → ℝ)
    (hc : ∀ i, |(b + P *ᵥ c) i| ≤ T) :
    ∃ w : Fin d → ℝ, (∀ i, |(b + P *ᵥ w) i| ≤ T) ∧
      ∀ v, (∀ i ∈ tight (b + P *ᵥ w) T, (P *ᵥ v) i = 0) → v = 0 := by
  let Q := fun n => ∃ w : Fin d → ℝ, (∀ i, |(b + P *ᵥ w) i| ≤ T) ∧
    (tight (b + P *ᵥ w) T).card = n
  obtain ⟨w,hw,he⟩ := Nat.findGreatest_spec (P := Q)
    (tight (b + P *ᵥ c) T).card_le_univ ⟨c,hc,rfl⟩
  refine ⟨w,hw,fun v hv => ?_⟩
  by_contra h
  have hn : ∃ i, (P *ᵥ v) i ≠ 0 := by
    by_contra! hh
    exact h (hi (by rw [mulVec_zero]; exact funext hh))
  obtain ⟨t,ht,hm⟩ := more_tight _ _ _ hw hv hn
  have hf : b + P *ᵥ (w + t • v) = fun i => (b + P *ᵥ w) i + t * (P *ᵥ v) i := by
    rw [mulVec_add,mulVec_smul,← add_assoc]
    rfl
  have ht' : ∀ i, |(b + P *ᵥ (w+t • v)) i| ≤ T := by rw [hf]; exact ht
  rw [← hf] at hm
  exact hm.not_ge (he.symm ▸ Nat.le_findGreatest (P := Q)
    (tight (b + P *ᵥ (w+t • v)) T).card_le_univ ⟨_,ht',rfl⟩)

theorem determining (P : Matrix (Fin k) (Fin d) ℝ) (S : Finset (Fin k))
    (h : ∀ v, (∀ i ∈ S, (P *ᵥ v) i = 0) → v = 0) :
    ∃ J ⊆ S, J.card = d ∧ ∀ v, (∀ i ∈ J, (P *ᵥ v) i = 0) → v = 0 := by
  let f := fun i : S => P i.val
  obtain ⟨κ,a,ha,he,hl⟩ := exists_linearIndependent' ℝ f
  let _ := Fintype.ofInjective a ha
  let J := univ.image (fun i => (a i).val)
  have hc : J.card ≤ d := by
    have hh := hl.fintype_card_le_finrank
    rw [finrank_pi,Fintype.card_fin] at hh
    exact card_image_le.trans (by simpa using hh)
  have hJ (v : Fin d → ℝ) (hv : ∀ i ∈ J, (P *ᵥ v) i = 0) : v = 0 := by
    apply h
    intro i hi
    have hm : P i ∈ Submodule.span ℝ (Set.range (f ∘ a)) := by
      rw [he]
      exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    change P i ⬝ᵥ v = 0
    refine Submodule.span_induction (p := fun x _ => x ⬝ᵥ v = 0) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨j,rfl⟩
      exact hv _ (mem_image_of_mem _ (mem_univ j))
    · simp
    · intro x y _ _ hx hy; rw [add_dotProduct,hx,hy,add_zero]
    · intro b x _ hx; rw [smul_dotProduct,hx,smul_zero]
  let M : Matrix J (Fin d) ℝ := Matrix.of fun i j => P i.val j
  have hi : Function.Injective M.mulVecLin := by
    intro x y e
    apply sub_eq_zero.mp
    apply hJ
    intro i hmem
    rw [mulVec_sub,Pi.sub_apply]
    exact sub_eq_zero.mpr (congrFun e ⟨i,hmem⟩)
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_coe] at hh
  refine ⟨J,?_,le_antisymm hc hh,hJ⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact (a j).property

def IsPivot (P : Matrix (Fin k) (Fin d) ℝ) (J : Finset (Fin k)) :=
  J.card = d ∧ ∀ v, (∀ i ∈ J, (P *ᵥ v) i = 0) → v = 0

theorem pivot_nonsingular (P : Matrix (Fin k) (Fin d) ℝ) (J : Finset (Fin k))
    (h : IsPivot P J) :
    (P.submatrix (J.orderEmbOfFin h.1) id).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y he
  apply sub_eq_zero.mp
  apply h.2
  intro i hi
  obtain ⟨j,rfl⟩ : i ∈ Set.range (J.orderEmbOfFin h.1) := by
    rw [range_orderEmbOfFin]; exact hi
  rw [mulVec_sub,Pi.sub_apply]
  exact sub_eq_zero.mpr (congrFun he j)

variable {s m q : ℕ}

def pattern (P : Matrix (Fin k) (Fin d) ℝ) (b : Fin k → ℝ) (T : ℝ)
    (J W : Finset (Fin k)) : Prop :=
  ∃ c : Fin d → ℝ, (∀ i, |(b + P *ᵥ c) i| ≤ T) ∧
    ∀ j ∈ J, (b + P *ᵥ c) j = if j ∈ W then T else -T

theorem has_pattern (P : Matrix (Fin k) (Fin d) ℝ) (b : Fin k → ℝ) (T : ℝ)
    (hi : Function.Injective P.mulVec) (c : Fin d → ℝ)
    (hc : ∀ i, |(b + P *ᵥ c) i| ≤ T) :
    ∃ J W, IsPivot P J ∧ pattern P b T J W := by
  obtain ⟨w,hw,hh⟩ := vertex P b T hi _ hc
  obtain ⟨J,hJ,hc',he⟩ := determining P _ hh
  refine ⟨J,univ.filter fun j => 0 ≤ (b + P *ᵥ w) j,⟨hc',he⟩,w,hw,?_⟩
  intro j hj
  have h := (mem_filter.mp (hJ hj)).2
  simp only [mem_filter,mem_univ,true_and]
  split
  · next h0 => rwa [abs_of_nonneg h0] at h
  · next h0 =>
      rw [abs_of_neg (lt_of_not_ge h0)] at h
      exact neg_eq_iff_eq_neg.mp h

def cols (e : Fin k ↪ Fin s) (l : Fin m ↪o Fin k) : Finset (Fin s) :=
  univ.image fun i => e (l i)

theorem outside_card (e : Fin k ↪ Fin s) (l : Fin m ↪o Fin k) :
    ((cols e l)ᶜ).card = s-m := by
  rw [card_compl,Fintype.card_fin,cols,card_image_of_injective (f := fun i => e (l i)) _ (e.injective.comp l.injective),
    card_univ,Fintype.card_fin]

def outside (e : Fin k ↪ Fin s) (l : Fin m ↪o Fin k) (u : Fin s → Fin q) :=
  fun i => u (((cols e l)ᶜ).orderEmbOfFin (outside_card e l) i)

def inside (e : Fin k ↪ Fin s) (l : Fin m ↪o Fin k) (u : Fin s → Fin q) :=
  fun i => u (e (l i))

theorem split_grid (e : Fin k ↪ Fin s) (l : Fin m ↪o Fin k)
    {u v : Fin s → Fin q} (ho : outside e l u = outside e l v) :
    ∀ i ∉ cols e l, u i = v i := by
  intro i hi
  obtain ⟨j,rfl⟩ : i ∈ Set.range (((cols e l)ᶜ).orderEmbOfFin (outside_card e l)) := by
    rw [range_orderEmbOfFin]; exact mem_compl.mpr hi
  exact congrFun ho j

/-- Linear response on the selected indices. The effects of other
coordinates need only be constant when those coordinates are fixed. -/
def responds (e : Fin k ↪ Fin s) (A : Matrix (Fin k) (Fin k) ℝ)
    (b : (Fin s → Fin q) → Fin k → ℝ) : Prop :=
  ∀ (m : ℕ) (l : Fin m ↪o Fin k) u v, outside e l u = outside e l v →
    b u - A.submatrix id l *ᵥ gridPoint (inside e l u) =
    b v - A.submatrix id l *ᵥ gridPoint (inside e l v)

def goodBlock (A : Matrix (Fin k) (Fin k) ℝ) (P : Matrix (Fin k) (Fin d) ℝ)
    (q : ℕ) (T L : ℝ) (l : Fin m ↪o Fin k) (r : Fin d ↪o Fin k) : Prop :=
  let M := A.submatrix l l
  let B := P.submatrix l id
  let G := A.submatrix r l
  let V := P.submatrix r id
  L^m * |V.det| ≤ |(fromBlocks M B G V).det| ∧
    ∀ i, ∑ j, |(M - B * (V⁻¹ * G)) i j| ≤ q*T

theorem pattern_case (e : Fin k ↪ Fin s) (A : Matrix (Fin k) (Fin k) ℝ)
    (P : Matrix (Fin k) (Fin d) ℝ) (b : (Fin s → Fin q) → Fin k → ℝ)
    (hresp : responds e A b) (T L : ℝ) (l : Fin m ↪o Fin k)
    (J W : Finset (Fin k)) (hp : IsPivot P J)
    (hg : goodBlock A P q T L l (J.orderEmbOfFin hp.1))
    (X : Fin (q^s) → Fin s → Fin q) (hX : Function.Injective X)
    (S : Finset (Fin (q^s))) (u : Fin s → Fin q)
    (ho : ∀ a ∈ S, outside e l (X a) = outside e l u)
    (hS : ∀ a ∈ S, pattern P (b (X a)) T J W) :
    FaceCase q m T L S := by
  let r := J.orderEmbOfFin hp.1
  let a₀ := b u - A.submatrix id l *ᵥ gridPoint (inside e l u)
  refine ⟨d,inside e l ∘ X,A.submatrix l l,P.submatrix l id,A.submatrix r l,P.submatrix r id,
    a₀ ∘ l,fun i => (if r i ∈ W then T else -T) - a₀ (r i),
    ?_,pivot_nonsingular P J hp,hg.1,hg.2,?_⟩
  · intro i hi j hj he
    apply hX
    funext x
    by_cases hx : x ∈ cols e l
    · obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      exact congrFun he z
    exact split_grid e l ((ho i hi).trans (ho j hj).symm) x hx
  · intro i hi
    obtain ⟨v,hv,hv'⟩ := hS i hi
    have h0 (x : Fin k) : b (X i) x -
        (A.submatrix id l *ᵥ gridPoint (inside e l (X i))) x = a₀ x :=
      congrFun (hresp m l _ _ (ho i hi)) x
    refine ⟨v,?_,?_⟩
    · ext j
      change (A.submatrix id l *ᵥ gridPoint (inside e l (X i))) (r j) + (P *ᵥ v) (r j) = _
      have hh := hv' (r j) (J.orderEmbOfFin_mem hp.1 j)
      rw [Pi.add_apply] at hh
      linarith [h0 (r j)]
    · intro j
      change |(A.submatrix id l *ᵥ gridPoint (inside e l (X i))) (l j) + (P *ᵥ v) (l j) + a₀ (l j)| ≤ T
      rw [← h0]
      convert hv (l j) using 2
      rw [Pi.add_apply]
      ring

def rest (J : Finset (Fin k)) (h : J.card = d) (hm : m+d = k) : Fin m ↪o Fin k :=
  Jᶜ.orderEmbOfFin (by rw [card_compl,Fintype.card_fin,h]; omega)

theorem cover_from_blocks (e : Fin k ↪ Fin s) (A : Matrix (Fin k) (Fin k) ℝ)
    (P : Matrix (Fin k) (Fin d) ℝ) (b : (Fin s → Fin q) → Fin k → ℝ)
    (hresp : responds e A b) (T L : ℝ) (hm : m+d = k)
    (hi : Function.Injective P.mulVec)
    (hg : ∀ J, ∀ hp : IsPivot P J,
      goodBlock A P q T L (rest J hp.1 hm) (J.orderEmbOfFin hp.1))
    (X : Fin (q^s) → Fin s → Fin q) (hX : Function.Injective X)
    (S : Finset (Fin (q^s))) (hq : 0 < q)
    (hS : ∀ a ∈ S, ∃ c, ∀ i, |(b (X a) + P *ᵥ c) i| ≤ T) :
    FaceCover s q m T L S := by
  have hk : k ≤ s := by simpa using Fintype.card_le_of_injective e e.injective
  have pat (a) (ha : a ∈ S) : ∃ J W, IsPivot P J ∧ pattern P (b (X a)) T J W := by
    obtain ⟨c,hc⟩ := hS a ha
    exact has_pattern _ _ _ hi c hc
  choose! J W hpat using pat
  let Label := (Finset (Fin k) × Finset (Fin k)) × (Fin (s-m) → Fin q)
  have hc : Fintype.card Label ≤ Fintype.card (Fin (4^s*q^(s-m))) := by
    simp only [Label,Fintype.card_prod,Fintype.card_fun,Fintype.card_finset,Fintype.card_fin]
    rw [← mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 4) hk)
  obtain ⟨encode⟩ := Function.Embedding.nonempty_of_card_le hc
  let tag := fun a => if h : (J a).card = d then outside e (rest (J a) h hm) (X a)
    else (fun _ : Fin (s-m) => (⟨0,hq⟩ : Fin q))
  let f := fun a => encode ((J a,W a),tag a)
  refine ⟨f,fun j hj => ?_⟩
  obtain ⟨i,hii⟩ := hj
  obtain ⟨hi',hij⟩ := mem_filter.mp hii
  have hp := (hpat i hi').1
  have he (a) (ha : a ∈ S.filter (fun a => f a = j)) :
      (J a = J i ∧ W a = W i) ∧ tag a = tag i := by
    have hh := encode.injective ((mem_filter.mp ha).2.trans hij.symm)
    exact ⟨Prod.mk.inj (Prod.mk.inj hh).1,(Prod.mk.inj hh).2⟩
  refine pattern_case e A P b hresp T L _ (J i) (W i) hp (hg _ hp) X hX _ (X i) ?_ ?_
  · intro a ha
    have hh := (he a ha).2
    unfold tag at hh
    rw [(he a ha).1.1,dif_pos hp.1,dif_pos hp.1] at hh
    exact hh
  · intro a ha
    rw [← (he a ha).1.1,← (he a ha).1.2]
    exact (hpat a (mem_filter.mp ha).1).2

end W1152
end
end

/- Response.lean -/
section
open Matrix Finset
open scoped Classical
noncomputable section
namespace W1152
variable {s q k m d : ℕ}

def external (e : Fin k ↪ Fin s) (b : (Fin s → Fin q) → Fin k → ℝ) :=
  ∀ u v, (∀ j ∉ Set.range e, u j = v j) → b u = b v

def localVec (e : Fin k ↪ Fin s) (u : Fin s → Fin q) := gridPoint u ∘ e

theorem linear_response (e : Fin k ↪ Fin s) (A : Matrix (Fin k) (Fin k) ℝ)
    (b : (Fin s → Fin q) → Fin k → ℝ) (h : external e b) :
    responds e A (fun u => b u + A *ᵥ localVec e u) := by
  intro m l u v ho
  have he := split_grid e l ho
  have hb : b u = b v := h u v (by
    intro j hj
    apply he
    intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hj ⟨_,rfl⟩)
  simp only [hb]
  let I := univ.image l
  have hs (x : Fin s → Fin q) (i : Fin k) :
      (A *ᵥ localVec e x) i = (∑ j ∈ Iᶜ, A i j * localVec e x j) +
      (A.submatrix id l *ᵥ gridPoint (inside e l x)) i := by
    rw [mulVec,dotProduct,← sum_compl_add_sum I]
    unfold I
    rw [sum_image l.injective.injOn]
    rfl
  funext i
  have hh : (∑ j ∈ Iᶜ, A i j * localVec e u j) = ∑ j ∈ Iᶜ, A i j * localVec e v j := by
    refine sum_congr rfl fun j hj => ?_
    have hv : e j ∉ cols e l := by
      intro hx
      obtain ⟨z,_,hz⟩ := mem_image.mp hx
      exact (mem_compl.mp hj) (mem_image.mpr ⟨z,mem_univ _,e.injective hz⟩)
    simp only [localVec,Function.comp_apply,gridPoint,he _ hv]
  simp only [Pi.sub_apply,Pi.add_apply,hs,hh]
  ring

theorem dominant_bound (A : Matrix (Fin k) (Fin k) ℝ) (L T : ℝ)
    (hA : ∀ i, L + ∑ j ∈ univ.erase i, |A i j| ≤ A i i)
    (x : Fin k → ℝ) (h : ∀ i, |(A *ᵥ x) i| ≤ T) :
    ∀ j, L * |x j| ≤ T := by
  intro j
  obtain ⟨i,hi,hm⟩ := exists_max_image univ (fun i => |x i|) ⟨j,mem_univ _⟩
  by_cases hl : 0 ≤ L
  · have hu : |∑ a ∈ univ.erase i, A i a*x a| ≤
        (∑ a ∈ univ.erase i, |A i a|) * |x i| := by
      apply (abs_sum_le_sum_abs _ _).trans
      rw [Finset.sum_mul]
      exact sum_le_sum fun a _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hm a (mem_univ _)) (abs_nonneg _)
    have he : A i i*x i = (A *ᵥ x) i - ∑ a ∈ univ.erase i, A i a*x a := by
      rw [mulVec,dotProduct,← add_sum_erase _ _ hi,add_sub_cancel_right]
    have hq := abs_sub ((A *ᵥ x) i) (∑ a ∈ univ.erase i, A i a*x a)
    rw [← he,abs_mul] at hq
    exact (mul_le_mul_of_nonneg_left (hm j (mem_univ _)) hl).trans (by
      linarith [mul_le_mul_of_nonneg_right (hA i) (abs_nonneg (x i)),
        mul_le_mul_of_nonneg_right (le_abs_self (A i i)) (abs_nonneg (x i)),h i])
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hl) (abs_nonneg _))
    ((abs_nonneg _).trans (h j))

theorem dominant_unit (A : Matrix (Fin k) (Fin k) ℝ) (L : ℝ) (hl : 0 < L)
    (hA : ∀ i, L + ∑ j ∈ univ.erase i, |A i j| ≤ A i i) : IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y he
  have hz := dominant_bound A L 0 hA (x-y) (fun i => by simp [mulVec_sub,he])
  ext i
  by_contra hn
  exact (hz i).not_gt (mul_pos hl (abs_pos.mpr (sub_ne_zero.mpr hn)))

theorem diagonal_block (q : ℕ) (T L : ℝ) (hl : 0 < L) (hq : L ≤ q*T)
    (P : Matrix (Fin k) (Fin d) ℝ) (J : Finset (Fin k)) (hp : IsPivot P J) (hm : m+d=k) :
    goodBlock (diagonal (fun _ => L)) P q T L (rest J hp.1 hm) (J.orderEmbOfFin hp.1) := by
  let l := rest J hp.1 hm
  let r := J.orderEmbOfFin hp.1
  let A : Matrix (Fin k) (Fin k) ℝ := diagonal fun _ => L
  have hg : A.submatrix r l = 0 := by
    ext i j
    have he : r i ≠ l j := by
      intro h
      have ha : l j ∈ Jᶜ := orderEmbOfFin_mem _ _ _
      exact (mem_compl.mp ha) (h ▸ (J.orderEmbOfFin_mem hp.1 i : r i ∈ J))
    exact diagonal_apply_ne (fun _ => L) he
  have ha : A.submatrix l l = diagonal (fun _ => L) := by
    ext i j
    simp [A,diagonal_apply,l.injective.eq_iff]
  simp only [goodBlock]
  change L^m * |(P.submatrix r id).det| ≤ |(fromBlocks (A.submatrix l l) (P.submatrix l id) (A.submatrix r l) (P.submatrix r id)).det| ∧
    ∀ i, ∑ j, |(A.submatrix l l - P.submatrix l id * ((P.submatrix r id)⁻¹ * A.submatrix r l)) i j| ≤ q*T
  rw [hg,ha,det_fromBlocks_zero₂₁,det_diagonal,prod_const,card_univ,Fintype.card_fin,
    abs_mul,abs_of_pos (pow_pos hl _)]
  refine ⟨le_rfl,fun i => ?_⟩
  simpa [diagonal_apply,abs_of_pos hl,apply_ite abs] using hq

theorem sparse_cover (e : Fin k ↪ Fin s) (A : Matrix (Fin k) (Fin k) ℝ)
    (P : Matrix (Fin k) (Fin d) ℝ) (b : (Fin s → Fin q) → Fin k → ℝ)
    (hb : external e b) (T L : ℝ) (hm : m+d = k)
    (hi : Function.Injective P.mulVec) (hl : 0 < L) (hgrid : L ≤ q*T)
    (hA : ∀ i, L + ∑ j ∈ univ.erase i, |A i j| ≤ A i i)
    (X : Fin (q^s) → Fin s → Fin q) (hX : Function.Injective X)
    (S : Finset (Fin (q^s))) (hq : 0 < q)
    (hS : ∀ a ∈ S, ∃ c, ∀ i, |(b (X a) + A *ᵥ localVec e (X a) + P *ᵥ c) i| ≤ T) :
    FaceCover s q m T L S := by
  let U := L • A⁻¹
  have hu : Function.Injective U.mulVec := by
    intro x y he
    have hinv := dominant_unit A L hl hA
    apply Matrix.mulVec_injective_of_isUnit (A := A⁻¹)
      (by rw [Matrix.isUnit_iff_isUnit_det,det_nonsing_inv,Ring.inverse_eq_inv]; exact hinv.inv)
    rw [show U = L • A⁻¹ from rfl,smul_mulVec,smul_mulVec] at he
    exact smul_right_injective _ hl.ne' he
  have hi' : Function.Injective (U * P).mulVec := by
    intro x y he
    rw [← mulVec_mulVec,← mulVec_mulVec] at he
    exact hi (hu he)
  have he : external e (fun x => U *ᵥ b x) := fun x y h => congrArg U.mulVec (hb x y h)
  refine cover_from_blocks e (diagonal fun _ => L) (U * P) _ (linear_response _ _ _ he) T L hm
    hi' (fun J hp => diagonal_block q T L hl hgrid _ J hp hm) X hX S hq ?_
  intro a ha
  obtain ⟨c,hc⟩ := hS a ha
  let z := b (X a) + A *ᵥ localVec e (X a) + P *ᵥ c
  have h1 := dominant_unit A L hl hA
  have ht : A *ᵥ (A⁻¹ *ᵥ z) = z := by
    rw [mulVec_mulVec,mul_nonsing_inv _ h1,one_mulVec]
  have hh := dominant_bound A L T hA (A⁻¹ *ᵥ z) (by rw [ht]; exact hc)
  refine ⟨c,fun i => ?_⟩
  have hh' : |(U *ᵥ z) i| ≤ T := by
    rw [show U = L • A⁻¹ from rfl,smul_mulVec,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hl]
    exact hh i
  have hdiag : U *ᵥ A *ᵥ localVec e (X a) =
      diagonal (fun _ => L) *ᵥ localVec e (X a) := by
    unfold U
    rw [smul_mulVec,mulVec_mulVec,nonsing_inv_mul _ h1,one_mulVec]
    ext j; rw [mulVec_diagonal]; rfl
  unfold z at hh'
  rw [mulVec_add,mulVec_add,hdiag,mulVec_mulVec] at hh'
  exact hh'


theorem gap_spaced (t : Fin m → ℝ) (h : ∀ i j, i < j → 10 ≤ t j - t i) :
    spaced t := by
  intro i j
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    induction j using Fin.induction with
    | zero => intro h; exact False.elim (not_lt_of_ge (Fin.zero_le i) h)
    | succ j ih =>
      intro hij
      have hj := h j.castSucc j.succ (by simp [Fin.lt_def])
      rw [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      by_cases he : i = j.castSucc
      · subst i; rw [Fin.val_castSucc]; linarith
      have hh := ih (by have h1 : i.val < j.val+1 := hij; have h2 : i.val ≠ j.val := fun h => he (Fin.ext h); rw [Fin.lt_def,Fin.val_castSucc]; omega)
      rw [Fin.val_castSucc] at hh
      linarith

theorem split_separation (t : Fin k → ℝ) (ht : ∀ i j, i < j → 10 ≤ t j - t i)
    (J : Finset (Fin k)) (hj : J.card = d) (hm : m+d = k) :
    separated (t ∘ rest J hj hm) (t ∘ J.orderEmbOfFin hj) := by
  let l := rest J hj hm
  let r := J.orderEmbOfFin hj
  have hdis (i j) : l i ≠ r j := by
    intro he
    have h : l i ∈ Jᶜ := orderEmbOfFin_mem _ _ _
    exact (mem_compl.mp h) (he.symm ▸ (orderEmbOfFin_mem J hj j : r j ∈ J))
  have hh (x y : Fin k) (hne : x ≠ y) : 10 ≤ |t x - t y| := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [abs_sub_comm]; exact (ht x y h).trans (le_abs_self _)
    exact (ht y x h).trans (le_abs_self _)
  rintro (i|i) (j|j) h
  · exact hh (l i) (l j) (fun e => h (congrArg Sum.inl (l.injective e)))
  · exact hh _ _ (hdis i j)
  · exact hh _ _ (hdis j i).symm
  · exact hh (r i) (r j) (fun e => h (congrArg Sum.inr (r.injective e)))

def fine (q : ℕ) (T : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) (P : Matrix (Fin k) (Fin d) ℝ)
    (l : Fin m ↪o Fin k) (r : Fin d ↪o Fin k) :=
  ∀ i, ∑ j, |(A.submatrix l l - P.submatrix l id *
    ((P.submatrix r id)⁻¹ * A.submatrix r l)) i j| ≤ q*T

theorem dense_cover (e : Fin k ↪ Fin s)
    (t : Fin k → ℝ) (ht : ∀ i j, i < j → 10 ≤ t j - t i)
    (U : Fin k → Finset ℝ) (a : Fin k → ℝ → ℝ)
    (ha : ∀ i, ∀ x ∈ U i, 0 ≤ a i x)
    (hu : ∀ i j, ∀ x ∈ U j, t i ≠ x) (hd : ∀ j, ∀ x ∈ U j, |x-t j| ≤ 1)
    (u : Fin k → ℝ) (b : (Fin s → Fin q) → Fin k → ℝ)
    (hb : external e b) (T D : ℝ) (hm : m+d = k) (hmd : d ≤ m)
    (hD : 0 < D) (hdiag : ∀ i, D ≤ |u i| * ∑ x ∈ U i, a i x)
    (X : Fin (q^s) → Fin s → Fin q) (hX : Function.Injective X)
    (S : Finset (Fin (q^s))) (hq : 0 < q) :
    let A := scaleRows u (groupM t U (fun j x => a j x * (t j - x)))
    let P := scaleRows u (powers t d)
    Function.Injective P.mulVec →
    (∀ J, ∀ hp : IsPivot P J, fine q T A P (rest J hp.1 hm) (J.orderEmbOfFin hp.1)) →
    (∀ a ∈ S, ∃ c, ∀ i, |(b (X a) + A *ᵥ localVec e (X a) + P *ᵥ c) i| ≤ T) →
    FaceCover s q m T (1/2 * Real.exp (-4) * D) S := by
  intro A P hi hf hs
  apply cover_from_blocks e A P _ (linear_response _ _ _ hb) T _ hm hi _ X hX S hq hs
  intro J hp
  let l := rest J hp.1 hm
  let r := J.orderEmbOfFin hp.1
  refine ⟨?_,hf J hp⟩
  exact weighted_det (t ∘ l) (t ∘ r) (U ∘ l) (a ∘ l) (fun i => ha _)
    (fun i j => hu _ _) (gap_spaced _ (fun i j h => ht _ _ (l.strictMono h)))
    (split_separation t ht J hp.1 hm) (fun j => hd _) (u ∘ l) (u ∘ r)
    D hD hmd (fun i => hdiag _)

end W1152
end
end

/- Design.lean -/
section
open Polynomial Finset Matrix Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace W1152
variable {s q n k m d : ℕ}

def initial (S : Finset ℝ) (base : Data) : ℝ[X] :=
  ∑ x ∈ S, C (base x) * basis S x

theorem initial_node (S : Finset ℝ) (base : Data) (x : ℝ) (hx : x ∈ S) :
    (initial S base).eval x = base x := by
  rw [initial,eval_finsetSum,sum_eq_single_of_mem x hx]
  · simp [basis_node hx hx]
  · intro y hy hne
    simp [basis_node hy hx,hne.symm]

theorem initial_degree (S : Finset ℝ) (base : Data) (hn : S.card ≤ n) :
    (initial S base).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun x hx => (natDegree_C_mul_le ..).trans ?_
  unfold basis
  apply natDegree_mul_le.trans
  rw [natDegree_C,add_zero,nodePoly,natDegree_prod_of_monic _ _ (fun y _ => monic_X_sub_C y)]
  simpa using (card_erase_le (a := x) (s := S)).trans hn

def trial (S : Finset ℝ) (base : Data) (g : Fin s → ℝ[X]) (a : Fin s → Fin q) :=
  initial S base + ∑ i, C (gridPoint a i) * g i

theorem trial_bound (S : Finset ℝ) (base : Data) (g : Fin s → ℝ[X]) (a : Fin s → Fin q)
    (x : ℝ) (hx : x ∈ S) :
    |(trial S base g a).eval x - base x| ≤ ∑ i, |(g i).eval x| := by
  rw [trial,eval_add,initial_node _ _ _ hx,add_sub_cancel_left,eval_finsetSum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [eval_mul,eval_C,abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  have hh : (0:ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt (a i).isLt
  rw [gridPoint,abs_of_nonneg (by positivity),div_le_iff₀ hh,one_mul]
  exact_mod_cast (a i).isLt.le

theorem trial_degree (S : Finset ℝ) (base : Data) (g : Fin s → ℝ[X]) (a : Fin s → Fin q)
    (hn : S.card ≤ n) (hg : ∀ i, (g i).natDegree ≤ n) :
    (trial S base g a).natDegree ≤ n := by
  exact (natDegree_add_le ..).trans (max_le (initial_degree _ _ hn)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le ..).trans (hg i)))

def freeMatrix (S : Finset ℝ) (t : Fin k → ℝ) (ρ : ℝ) (d : ℕ) :=
  scaleRows (fun i => (nodePoly S).eval (t i)) (powers (fun i => ρ * t i) d)

theorem free_injective (S : Finset ℝ) (t : Fin k → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hd : d ≤ k) (hi : Function.Injective t) (ht : ∀ i, t i ∉ S) :
    Function.Injective (freeMatrix S t ρ d).mulVec := by
  let e : Fin d → Fin k := Fin.castLE hd
  let y := fun i => ρ * t (e i)
  have hy : Function.Injective y := by
    intro i j he
    exact Fin.ext (congrArg (@Fin.val k) (hi (mul_left_cancel₀ hρ.ne' he)))
  intro u v he
  apply Matrix.mulVec_injective_of_isUnit (A := powers y d)
    (by rw [Matrix.isUnit_iff_isUnit_det]; exact isUnit_iff_ne_zero.mpr (powers_ne y hy))
  funext i
  have hw : (nodePoly S).eval (t (e i)) ≠ 0 := by
    rw [node_eval]
    exact prod_ne_zero_iff.mpr fun x hx => sub_ne_zero.mpr fun eq => ht _ (eq ▸ hx)
  apply mul_left_cancel₀ hw
  have hh := congrFun he (e i)
  simp only [freeMatrix,scaleRows,mulVec,dotProduct,of_apply,mul_assoc,← Finset.mul_sum] at hh
  exact hh

def evaluation (g : Fin s → ℝ[X]) (e : Fin k ↪ Fin s) (t : Fin k → ℝ) :=
  Matrix.of fun i j => (g (e j)).eval (t i)

def offset (S : Finset ℝ) (base : Data) (g : Fin s → ℝ[X]) (e : Fin k ↪ Fin s)
    (t : Fin k → ℝ) (a : Fin s → Fin q) := fun i =>
  (initial S base).eval (t i) + ∑ j ∈ (univ.image e)ᶜ, gridPoint a j * (g j).eval (t i)

theorem offset_external (S : Finset ℝ) (base : Data) (g : Fin s → ℝ[X]) (e : Fin k ↪ Fin s)
    (t : Fin k → ℝ) : external (q := q) e (offset S base g e t) := by
  intro a b h
  ext i
  unfold offset
  congr 1
  apply sum_congr rfl
  intro j hj
  have hh := h j (by
    rintro ⟨x,rfl⟩
    exact (mem_compl.mp hj) (mem_image_of_mem _ (mem_univ x)))
  simp only [gridPoint,hh]

theorem trial_eval (S : Finset ℝ) (base : Data) (g : Fin s → ℝ[X]) (e : Fin k ↪ Fin s)
    (t : Fin k → ℝ) (a : Fin s → Fin q) (i : Fin k) :
    (trial S base g a).eval (t i) =
    (offset S base g e t a + evaluation g e t *ᵥ localVec e a) i := by
  rw [trial,eval_add,eval_finsetSum,← sum_compl_add_sum (univ.image e),sum_image e.injective.injOn,
    ← add_assoc,Pi.add_apply]
  simp only [eval_mul,eval_C,offset,evaluation,Matrix.mulVec,dotProduct,of_apply,localVec,
    Function.comp_apply]
  congr 1
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem represent (S : Finset ℝ) (base : Data) (g : Fin s → ℝ[X]) (e : Fin k ↪ Fin s)
    (t : Fin k → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (a : Fin s → Fin q)
    (hn : S.card ≤ n) (hg : ∀ i, (g i).natDegree ≤ n) (hd : n-S.card < d)
    (p : ℝ[X]) (hp : p.natDegree ≤ n)
    (hf : ∀ x ∈ S, p.eval x = (trial S base g a).eval x) :
    ∃ c, ∀ i, p.eval (t i) = (offset S base g e t a + evaluation g e t *ᵥ localVec e a +
        freeMatrix S t ρ d *ᵥ c) i := by
  obtain ⟨r,hr,he⟩ := fresh_factor S p (trial S base g a) n hp (trial_degree _ _ _ _ hn hg) hf
  refine ⟨fun j => r.coeff j.val / ρ^j.val,fun i => ?_⟩
  rw [Pi.add_apply,← trial_eval]
  have hh := congrArg (Polynomial.eval (t i)) he
  rw [eval_sub,eval_mul,eval_eq_sum_range' (hr.trans_lt hd),← Fin.sum_univ_eq_sum_range] at hh
  rw [sub_eq_iff_eq_add.mp hh,add_comm]
  congr 1
  rw [Finset.mul_sum]
  unfold freeMatrix scaleRows powers Matrix.mulVec dotProduct
  refine sum_congr rfl fun j _ => ?_
  simp only [of_apply,mul_pow]
  field_simp
  unfold nodePoly
  ring

def gain (D : ℝ) := 1/2 * Real.exp (-4) * D

/-- Local requirements on one monochromatic group of sample points. -/
def localDesign (S : Finset ℝ) (g : Fin s → ℝ[X]) (e : Fin k ↪ Fin s)
    (t : Fin k → ℝ) (ρ D T : ℝ) (q m d : ℕ) : Prop :=
  let A := evaluation g e t
  let P := freeMatrix S t ρ d
  (∀ i, gain D + ∑ j ∈ univ.erase i, |A i j| ≤ A i i) ∨
  (∃ (U : Fin k → Finset ℝ) (a : Fin k → ℝ → ℝ),
    let y := fun i => ρ*t i
    let u := fun i => (nodePoly S).eval (t i)
    (∀ i j, i < j → 10 ≤ y j - y i) ∧
    (∀ i, ∀ x ∈ U i, 0 ≤ a i x) ∧
    (∀ i j, ∀ x ∈ U j, y i ≠ x) ∧
    (∀ j, ∀ x ∈ U j, |x-y j| ≤ 1) ∧
    (∀ i, D ≤ |u i| * ∑ x ∈ U i, a i x) ∧
    A = scaleRows u (groupM y U (fun j x => a j x * (y j - x))) ∧
    ∀ (l : Fin m ↪o Fin k) (r : Fin d ↪o Fin k), fine q T A P l r)

theorem design_cover (S : Finset ℝ) (g : Fin s → ℝ[X]) (e : Fin k ↪ Fin s)
    (t : Fin k → ℝ) (ρ D T : ℝ) (hρ : 0 < ρ) (hD : 0 < D)
    (hq : 0 < q) (hgrid : gain D ≤ q*T) (hm : m+d=k) (hmd : d ≤ m)
    (hi : Function.Injective t) (ht : ∀ i, t i ∉ S)
    (hl : localDesign S g e t ρ D T q m d)
    (base : Data) (X : Fin (q^s) → Fin s → Fin q) (hX : Function.Injective X)
    (hn : S.card ≤ n) (hg : ∀ i, (g i).natDegree ≤ n) (hd : n-S.card < d)
    (B : Finset (Fin (q^s))) (hB : ∀ a ∈ B, ∃ p : ℝ[X], p.natDegree ≤ n ∧
      (∀ x ∈ S, p.eval x = (trial S base g (X a)).eval x) ∧ ∀ i, |p.eval (t i)| ≤ T) :
    FaceCover s q m T (gain D) B := by
  have hp := free_injective S t ρ hρ (show d ≤ k by omega) hi ht
  have hS : ∀ a ∈ B, ∃ c, ∀ i, |(offset S base g e t (X a) +
      evaluation g e t *ᵥ localVec e (X a) + freeMatrix S t ρ d *ᵥ c) i| ≤ T := by
    intro a ha
    obtain ⟨p,hp',hf,hs⟩ := hB a ha
    obtain ⟨c,hc⟩ := represent S base g e t ρ hρ (X a) hn hg hd p hp' hf
    exact ⟨c,fun i => by rw [← hc]; exact hs i⟩
  rcases hl with h|⟨U,a,hgap,ha,hu,hd',hdiag,he,hf⟩
  · exact sparse_cover e _ _ _ (offset_external S base g e t) T (gain D) hm hp
      (by unfold gain; positivity) hgrid h X hX B hq hS
  rw [he] at hS hf
  exact dense_cover e (fun i => ρ*t i) hgap U a ha hu hd'
    (fun i => (nodePoly S).eval (t i)) _ (offset_external S base g e t)
    T D hm hmd hD hdiag X hX B hq hp (fun _ _ => hf _ _) hS

end W1152
end
end

/- Uniform.lean -/
section
open Polynomial Finset Matrix Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace W1152
variable {s k m d : ℕ}

set_option maxHeartbeats 950000 in
theorem uniform_mesh (S : Finset ℝ) (g : Fin s → ℝ[X]) (G : Fin s → Set ℝ)
    (hg : ∀ i, IsCompact (G i)) (ρ T : ℝ) (hρ : 0 < ρ) (hT : 0 < T)
    (ha : ∀ i, ∀ x ∈ G i, x ∉ S)
    (hi : ∀ t, (∀ i, t i ∈ G i) → Function.Injective t) :
    ∀ᶠ q : ℕ in atTop, ∀ (e : Fin k ↪ Fin s) (l : Fin m ↪o Fin k) (r : Fin d ↪o Fin k)
      (i : Fin m) (t : Fin s → ℝ), (∀ j, t j ∈ G j) →
        let A := evaluation g e (t ∘ e)
        let P := freeMatrix S (t ∘ e) ρ d
        ∑ j, |(A.submatrix l l - P.submatrix l id *
          ((P.submatrix r id)⁻¹ * A.submatrix r l)) i j| ≤ q*T := by
  apply eventually_all.mpr; intro e
  apply eventually_all.mpr; intro l
  apply eventually_all.mpr; intro r
  apply eventually_all.mpr; intro i
  let Z := Set.univ.pi G
  have hc : IsCompact Z := isCompact_univ_pi hg
  let _ : CompactSpace Z := isCompact_iff_compactSpace.mp hc
  let A := fun t : Z => evaluation g e (t.val ∘ e)
  let P := fun t : Z => freeMatrix S (t.val ∘ e) ρ d
  let V := fun t : Z => (P t).submatrix r id
  have ht (j : Fin k) : Continuous (fun t : Z => t.val (e j)) :=
    (continuous_apply _).comp continuous_subtype_val
  have hA : Continuous A := continuous_matrix fun _ j => (g (e j)).continuous.comp (ht _)
  have hP : Continuous P := continuous_matrix fun j a =>
    ((nodePoly S).continuous.comp (ht j)).mul ((continuous_const.mul (ht j)).pow a.val)
  have hv : Continuous V := hP.matrix_submatrix _ _
  have hv' (t : Z) : (V t).det ≠ 0 := by
    let y := fun i => ρ*t.val (e (r i))
    let u := fun i => (nodePoly S).eval (t.val (e (r i)))
    have H : ∀ j, t.val j ∈ G j := fun j => t.property j (Set.mem_univ _)
    have hy : Function.Injective y := fun _ _ he =>
      r.injective (e.injective (hi t.val H (mul_left_cancel₀ hρ.ne' he)))
    change (scaleRows u (powers y d)).det ≠ 0
    rw [scaleRows,det_mul_column]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => ?_) (powers_ne y hy)
    unfold u
    rw [node_eval]
    exact prod_ne_zero_iff.mpr fun x hx => sub_ne_zero.mpr fun ex => ha _ _ (H _) (ex ▸ hx)
  have hinv : Continuous fun t => (V t)⁻¹ := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv]
    exact (hv.matrix_det.inv₀ hv').smul hv.matrix_adjugate
  have hM := (hA.matrix_submatrix l l).sub
    ((hP.matrix_submatrix l id).matrix_mul (hinv.matrix_mul (hA.matrix_submatrix r l)))
  let M := fun t : Z => (A t).submatrix l l - (P t).submatrix l id * ((V t)⁻¹ * (A t).submatrix r l)
  let f := fun t : Z => ∑ j : Fin m, |M t i j|
  have hs : Continuous f := continuous_finsetSum univ (fun j _ => (hM.matrix_elem i j).abs)
  obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image hs.continuousOn
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (B/T))] with q hq
  intro t ht'
  let z : Z := ⟨t,fun j _ => ht' j⟩
  have hf : f z ≤ B := hB (show f z ∈ f '' Set.univ from ⟨z,Set.mem_univ _,rfl⟩)
  exact hf.trans ((div_le_iff₀ hT).mp hq)

end W1152
end
end

/- Construction.lean -/
section
open Polynomial Finset Matrix Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace W1152

variable {s k : ℕ}
def localShape (S : Finset ℝ) (g : Fin s → ℝ[X]) (e : Fin k ↪ Fin s)
    (t : Fin k → ℝ) (ρ D : ℝ) : Prop :=
  let A := evaluation g e t
  (∀ i, gain D + ∑ j ∈ univ.erase i, |A i j| ≤ A i i) ∨
  (∃ (U : Fin k → Finset ℝ) (a : Fin k → ℝ → ℝ),
    let y := fun i => ρ*t i
    let u := fun i => (nodePoly S).eval (t i)
    (∀ i j, i < j → 10 ≤ y j - y i) ∧
    (∀ i, ∀ x ∈ U i, 0 ≤ a i x) ∧
    (∀ i j, ∀ x ∈ U j, y i ≠ x) ∧
    (∀ j, ∀ x ∈ U j, |x-y j| ≤ 1) ∧
    (∀ i, D ≤ |u i| * ∑ x ∈ U i, a i x) ∧
    A = scaleRows u (groupM y U (fun j x => a j x * (y j - x))))

/-- All data required before the baseline or the interpolants are chosen. -/
structure Plan (D : Rows) (ε : ℕ → ℝ) (j : ℕ) (γ : ℝ)
    (F : Finset ℝ) (I : Finset ℕ) where
  n : ℕ
  N : ℕ
  s : ℕ
  k : ℕ
  m : ℕ
  d : ℕ
  w : ℝ
  ρ : ℝ
  amp : ℝ
  G : Fin s → Set ℝ
  color : Fin s → Bool
  g : Fin s → ℝ[X]
  late : j ≤ n
  pos : 1 ≤ n
  newRow : n ∉ I
  width : 0 < w
  scale : 0 < ρ
  target : 0 < amp
  size : m+d = k
  dim : d ≤ m
  enough : k ≤ s
  growth : (8:ℝ)^s * (4*((j:ℝ)+1)/gain amp)^m * s < k
  degree : ∀ p : ℝ[X], (p.natDegree:ℝ) < (1+ε n)*n → p.natDegree ≤ N
  count : (D n \ F).card ≤ N
  free : N-(D n \ F).card < d
  compact : ∀ i, IsCompact (G i)
  nonempty : ∀ i, (G i).Nonempty
  small : ∀ i, (μ (G i)).toReal ≤ w
  avoids : ∀ i, ∀ x ∈ G i, x ∉ D n \ F
  distinct : ∀ t, (∀ i, t i ∈ G i) → Function.Injective t
  deg : ∀ i, (g i).natDegree ≤ N
  cheap : ∀ x ∈ D n \ F, ∑ i, |(g i).eval x| ≤ budget j
  response : ∀ t, (∀ i, t i ∈ G i) → ∀ e : Fin k ↪o Fin s,
    (∃ c, ∀ i, color (e i) = c) →
    localShape (D n \ F) g e.toEmbedding (t ∘ e) ρ amp
  coverage : ∀ p : Polys, admissible ε p → budget j ≤ cost p (j+1) I →
    (μ (level p (j+1) I \ ⋃ i, G i)).toReal + ((3*k : ℕ):ℝ)*w + γ ≤ cost p (j+1) I

def Construction : Prop :=
  ∀ D : Rows, (∀ n, (D n).card = n) →
    (∀ n, ∀ x ∈ D n, x ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
    ∀ j : ℕ, ∃ γ : ℝ, 0 < γ ∧ ∀ F I, 0 ∉ I → Nonempty (Plan D ε j γ F I)

theorem geometry_of_construction (h : Construction) : GeometryHypothesis := by
  intro D hD hd ε hε ht j
  obtain ⟨γ,hγ,plans⟩ := h D hD hd ε hε ht j
  refine ⟨γ,hγ,fun F I base hposI => ?_⟩
  obtain ⟨p⟩ := plans F I hposI
  have ht' : 0 < (j:ℝ)+1 := by positivity
  have mesh := uniform_mesh (k := p.k) (m := p.m) (d := p.d) _ p.g p.G p.compact
    p.ρ _ p.scale ht' p.avoids p.distinct
  have late : ∀ᶠ q : ℕ in atTop, gain p.amp ≤ q*((j:ℝ)+1) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (gain p.amp / ((j:ℝ)+1)))] with q hq
    exact (div_le_iff₀ ht').mp hq
  obtain ⟨q,hq,hm,hmesh⟩ := ((eventually_gt_atTop 0).and (late.and mesh)).exists
  let X : Fin (q^p.s) ≃ (Fin p.s → Fin q) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let S := D p.n \ F
  let v := fun a x => (trial S base p.g (X a)).eval x
  have hl : 0 < gain p.amp := by
    have := p.target
    unfold gain; positivity
  refine ⟨p.n,p.s,q,p.k,p.m,p.w,gain p.amp,p.G,p.color,v,p.late,p.pos,p.newRow,
    p.width,hl,hq,(Nat.le_add_right _ p.d).trans (p.size.le.trans p.enough),p.growth,(fun i => (p.compact i).measurableSet),p.nonempty,p.small,?_,?_,p.coverage⟩
  · intro a x hx hf
    have hs := mem_sdiff.mpr ⟨hx,hf⟩
    exact (trial_bound S base p.g (X a) x hs).trans (p.cheap _ hs)
  intro t hmem B
  let W := badProposals D ε F p.n v (j+1) p.color p.k t B
  rcases W.eq_empty_or_nonempty with he|hne
  · have hpos : 0 < 4^p.s*q^(p.s-p.m) := by positivity
    change FaceCover _ _ _ _ _ W
    rw [he]
    exact ⟨fun _ => ⟨0,hpos⟩,by simp⟩
  obtain ⟨a,ha⟩ := hne
  obtain ⟨hk,⟨c,hc⟩,_⟩ := (mem_filter.mp ha).2
  obtain ⟨J,hJ,hcard⟩ := le_card_iff_exists_subset_card.mp hk
  let e := (J.orderEmbOfFin hcard).toEmbedding
  have hem (i) : e i ∈ B := hJ (J.orderEmbOfFin_mem hcard i)
  refine design_cover S p.g e (t ∘ e) p.ρ p.amp (j+1) p.scale p.target hq hm
    p.size p.dim ((p.distinct t hmem).comp e.injective) (fun i => p.avoids _ _ (hmem _))
    ?_ base X X.injective p.count p.deg p.free W ?_
  · rcases p.response t hmem (J.orderEmbOfFin hcard) ⟨c,fun i => hc _ (hem i)⟩ with
      hdom|⟨U,a,hgap,ha,hu,hd',hg,he⟩
    · exact Or.inl hdom
    exact Or.inr ⟨U,a,hgap,ha,hu,hd',hg,he,fun l r i => hmesh e l r i t hmem⟩
  intro a ha
  obtain ⟨_,_,f,⟨hdeg,hfit⟩,hsmall⟩ := (mem_filter.mp ha).2
  refine ⟨f,p.degree _ hdeg,fun x hx => hfit _ (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2,?_⟩
  exact fun i => (mem_filter.mp (hsmall (hem i))).2

theorem erdos_1152_of_construction (h : Construction) :
    ∀ nodes : ℕ → Finset ℝ, (∀ n, (nodes n).card = n) →
      (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
        ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
          ∀ p : ℕ → ℝ[X],
            (∀ n : ℕ, 1 ≤ n → ((p n).natDegree : ℝ) < (1 + ε n) * n) →
            (∀ n, ∀ x ∈ nodes n, (p n).eval x = f x) →
              ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
                ¬ Tendsto (fun n => (p n).eval t) atTop (𝓝 (f t)) := by
  exact erdos_1152_of_geometry (geometry_of_construction h)

end W1152
end
end

/- Oriented.lean -/
section
open Finset
noncomputable section
namespace W1152

def directed (B R : ℝ) (w : ℝ → ℝ) (x y : ℝ) :=
  if R < |x-y| ∧ w y ≤ w x then weight B x y else 0

def score (B R : ℝ) (w : ℝ → ℝ) (S : Finset ℝ) (x : ℝ) :=
  ∑ y ∈ S, directed B R w x y

theorem directed_nonneg (B R : ℝ) (w : ℝ → ℝ) (x y : ℝ) : 0 ≤ directed B R w x y := by
  unfold directed
  split
  · exact weight_pos _ _ _
  · exact le_rfl

theorem pair_charge (B R : ℝ) (w : ℝ → ℝ) (x y : ℝ) :
    weight B x y ≤ (if |x-y| ≤ R then 1 else 0) + directed B R w x y + directed B R w y x := by
  by_cases h : |x-y| ≤ R
  · rw [if_pos h]
    have hh : weight B x y ≤ 1 := by
      unfold weight
      split
      · exact div_le_self (by norm_num) (by simp)
      norm_num
    linarith [directed_nonneg B R w x y,directed_nonneg B R w y x]
  rw [if_neg h,zero_add]
  rcases le_total (w y) (w x) with hw|hw
  · exact le_add_of_le_of_nonneg (by rw [directed,if_pos ⟨lt_of_not_ge h,hw⟩])
      (directed_nonneg _ _ _ _ _)
  · apply le_add_of_nonneg_of_le (directed_nonneg _ _ _ _ _)
    have hh : R < |y-x| := by rw [abs_sub_comm]; exact lt_of_not_ge h
    rw [directed,if_pos ⟨hh,hw⟩,weight,weight,abs_sub_comm]

theorem directed_mass (B R K J : ℝ) (w : ℝ → ℝ) (S T : Finset ℝ)
    (hn : ∀ x ∈ S, ((S.filter fun y => |x-y| ≤ R).card:ℝ) ≤ J)
    (h : ∀ x ∈ T, x ∈ S ∧ score B R w S x < K) :
    mass B T T ≤ T.card * (2*K+J) := by
  have hs : T ⊆ S := fun x hx => (h x hx).1
  have hd : (∑ x ∈ T, ∑ y ∈ T, directed B R w x y) ≤ T.card*K := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx => (sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => directed_nonneg _ _ _ _ _)).trans (h x hx).2.le
  have hh : (∑ x ∈ T, ∑ y ∈ T, if |x-y| ≤ R then (1:ℝ) else 0) ≤ T.card*J := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    rw [sum_boole]
    apply le_trans _ (hn x (hs hx))
    exact_mod_cast card_le_card (filter_subset_filter _ hs)
  unfold mass
  apply (sum_le_sum (s := T) fun x _ =>
    sum_le_sum (s := T) fun y _ => pair_charge B R w x y).trans
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun x y => directed B R w y x)]
  linarith

theorem directed_count (m l : ℕ) (hl : l ≤ m) (B R K J a : ℝ) (hb : (2:ℝ)^l ≤ B)
    (hk : 0 ≤ 2*K+J) (S : Finset ℝ) (w : ℝ → ℝ) (hs : ∀ x ∈ S, a ≤ x ∧ x ≤ a+2^m)
    (hn : ∀ x ∈ S, ((S.filter fun y => |x-y| ≤ R).card:ℝ) ≤ J) :
    ((l:ℝ)+1) * ((S.filter fun x => score B R w S x < K).card:ℝ) ≤
      4*2^m*(2*K+J) := by
  let T := S.filter fun x => score B R w S x < K
  have hm := directed_mass B R K J w S T hn (fun _ hx => mem_filter.mp hx)
  have hsub : T ⊆ S := filter_subset _ _
  have hd := dyadic_mass B m l hl hb a T (fun x hx => hs x (hsub hx))
  change ((l:ℝ)+1)*T.card ≤ _
  rcases T.eq_empty_or_nonempty with he|he
  · simp only [he,card_empty,Nat.cast_zero,mul_zero]
    positivity
  have hp : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr he
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 4*2^m by positivity)]

theorem few_directed_bad (δ R K J : ℝ) (hδ : 0 < δ) (hk : 0 ≤ 2*K+J) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ (S : Finset ℝ) (w : ℝ → ℝ),
      (∀ x ∈ S, 0 ≤ x ∧ x ≤ 2*n) →
      (∀ x ∈ S, ((S.filter fun y => |x-y| ≤ R).card:ℝ) ≤ J) →
      ((S.filter fun x => score B R w S x < K).card:ℝ) < δ*n := by
  obtain ⟨l,hl⟩ := exists_nat_gt (16*(2*K+J)/δ)
  rw [div_lt_iff₀ hδ] at hl
  refine ⟨2^l,fun n hn S w hs hJ => ?_⟩
  let m := Nat.log 2 n + 1
  have hN : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h1 : n < 2^m := Nat.lt_pow_succ_log_self (by decide) n
  have h2 : (2:ℝ)^(m+1) ≤ 4*n := by
    have h : (2:ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
    unfold m
    rw [pow_succ,pow_succ]
    linarith
  have h3 : (n:ℝ) ≤ 2^m := by exact_mod_cast h1.le
  have h4 : l ≤ m+1 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ l by omega)
    omega
  have he := directed_count (m+1) l h4 (↑(2^l:ℕ)) R K J 0 (by simp) hk S w (by
    intro x hx
    rw [zero_add,pow_succ]
    exact ⟨(hs x hx).1,by linarith [(hs x hx).2]⟩) hJ
  have hp : (0:ℝ) < n := by exact_mod_cast hN
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ l+1 by positivity)
  linarith [mul_le_mul_of_nonneg_right h2 hk,mul_lt_mul_of_pos_right hl hp,mul_pos hδ hp]

end W1152
end
end

/- Groups.lean -/
section
open Polynomial Finset
open scoped Classical
noncomputable section
namespace W1152

def slope (S : Finset ℝ) (u : ℝ) := (derivative (nodePoly S)).eval u

theorem slope_ne (S : Finset ℝ) {u : ℝ} (hu : u ∈ S) : slope S u ≠ 0 := by
  rw [slope,node_derivative hu]
  exact prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr (mem_erase.mp hy).1.symm

def signedData (S : Finset ℝ) (η c u : ℝ) :=
  if 0 < slope S u * (c-u) then η else -η

def groupPoly (S U : Finset ℝ) (η c : ℝ) :=
  ∑ u ∈ U, C (signedData S η c u) * basis S u

theorem group_node (S U : Finset ℝ) (hU : U ⊆ S) (η c x : ℝ) (hx : x ∈ S) :
    (groupPoly S U η c).eval x = if x ∈ U then signedData S η c x else 0 := by
  rw [groupPoly,eval_finsetSum]
  split
  · next h =>
      rw [sum_eq_single_of_mem x h]
      · simp [basis_node hx hx]
      · intro u hu hne; simp [basis_node (hU hu) hx,hne.symm]
  · next h =>
      refine sum_eq_zero fun u hu => ?_
      simp [basis_node (hU hu) hx,show x ≠ u from fun he => h (he ▸ hu)]

theorem group_degree (S U : Finset ℝ) (η c : ℝ) :
    (groupPoly S U η c).natDegree ≤ S.card := by
  refine natDegree_sum_le_of_forall_le _ _ fun x _ => (natDegree_C_mul_le ..).trans ?_
  unfold basis
  apply natDegree_mul_le.trans
  rw [natDegree_C,add_zero,nodePoly,natDegree_prod_of_monic _ _ (fun y _ => monic_X_sub_C y)]
  simpa using card_erase_le (a := x) (s := S)

def strength (S : Finset ℝ) (η t u : ℝ) := η / (|slope S u| * |t-u|)

theorem signed_ratio (S : Finset ℝ) {u : ℝ} (hu : u ∈ S) (η t c : ℝ)
    (h : |t-c| < |c-u|) :
    signedData S η c u / slope S u = strength S η t u * (t-u) := by
  have ht : 0 < (c-u)*(t-u) := by
    obtain ⟨h1,h2⟩ := abs_lt.mp h
    rcases le_total u c with hu'|hu'
    · rw [abs_of_nonneg (sub_nonneg.mpr hu')] at h1 h2
      exact mul_pos (by linarith) (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hu')] at h1 h2
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hd := slope_ne S hu
  have hz : t-u ≠ 0 := right_ne_zero_of_mul ht.ne'
  have hh : 0 < slope S u*(c-u)*(slope S u*(t-u)) := by
    have h2 : slope S u*(c-u)*(slope S u*(t-u)) = (slope S u)^2 * ((c-u)*(t-u)) := by ring
    rw [h2]
    exact mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hd))) ht
  unfold strength signedData
  rw [← abs_mul]
  split
  · next he =>
      rw [abs_of_pos (pos_of_mul_pos_right hh he.le)]
      field_simp
  · next he =>
      have hn : slope S u*(t-u) < 0 := by
        by_contra! hp
        exact hh.not_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt he) hp)
      rw [abs_of_neg hn]
      field_simp

theorem group_eval (S U : Finset ℝ) (hU : U ⊆ S) (η c t x : ℝ) (hx : x ∉ S)
    (h : ∀ u ∈ U, |t-c| < |c-u|) :
    (groupPoly S U η c).eval x = (nodePoly S).eval x *
      ∑ u ∈ U, strength S η t u * (t-u) * (1/(x-u)) := by
  rw [groupPoly,eval_finsetSum,Finset.mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [eval_mul,eval_C,basis_value (hU hu) hx,← signed_ratio S (hU hu) η t c (h u hu),slope]
  simp only [div_eq_mul_inv]
  ring

theorem dense_shape {s k : ℕ} (S : Finset ℝ) (g : Fin s → ℝ[X]) (e : Fin k ↪ Fin s)
    (t c : Fin k → ℝ) (ρ D η : ℝ) (hρ : 0 < ρ) (hη : 0 ≤ η) (U : Fin k → Finset ℝ)
    (hU : ∀ j, U j ⊆ S) (ht : ∀ i, t i ∉ S)
    (hg : ∀ j, g (e j) = groupPoly S (U j) η (c j))
    (hgap : ∀ i j, i < j → 10 ≤ ρ*t j - ρ*t i)
    (hfar : ∀ j, ∀ u ∈ U j, |t j - c j| < |c j - u|)
    (hnear : ∀ j, ∀ u ∈ U j, |ρ*u - ρ*t j| ≤ 1)
    (hbig : ∀ j, D ≤ |(nodePoly S).eval (t j)| * ∑ u ∈ U j, strength S η (t j) u) :
    localShape S g e t ρ D := by
  let f := fun u => ρ*u
  have hi : Function.Injective f := fun _ _ he => mul_left_cancel₀ hρ.ne' he
  right
  refine ⟨fun j => (U j).image f,fun j y => strength S η (t j) (y/ρ),hgap,?_,?_,?_,?_,?_⟩
  · intro i x _
    unfold strength; positivity
  · intro i j x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact fun he => ht i (hi he ▸ hU j hu)
  · intro j x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact hnear j u hu
  · intro j
    rw [sum_image hi.injOn]
    simpa only [f,mul_div_cancel_left₀ _ hρ.ne'] using hbig j
  · ext i j
    simp only [evaluation,scaleRows,groupM,Matrix.of_apply]
    rw [hg j,group_eval _ _ (hU j) _ _ (t j) _ (ht i) (hfar j),sum_image hi.injOn]
    congr 1
    refine sum_congr rfl fun u hu => ?_
    have hn : t i-u ≠ 0 := sub_ne_zero.mpr (fun he => ht i (he ▸ hU j hu))
    unfold f
    rw [mul_div_cancel_left₀ _ hρ.ne',← mul_sub,← mul_sub]
    field_simp

theorem neighbor_strength (S : Finset ℝ) {t u v η L R : ℝ} (hu : u ∈ S) (hv : v ∈ S)
    (ht : t ∉ S) (hL : 0 < L) (hη : 0 ≤ η)
    (hh : |H S t| ≤ L) (hV : V S t ≤ L^2) (hd : |u-t| * L ≤ R)
    (hw : |slope S v| ≤ |slope S u|) :
    η / (L * Real.exp (R+R^2/2+1/2) * |t-v|) ≤
      |(nodePoly S).eval t| * strength S η t v := by
  have ha := (div_le_div_of_nonneg_right hw
    (show 0 ≤ L * Real.exp (R+R^2/2+1/2) by positivity)).trans
      (dense_estimate hu ht hL hh hV hd)
  have hn := abs_pos.mpr (slope_ne _ hv)
  have ht' := abs_pos.mpr (sub_ne_zero.mpr (show t ≠ v from fun e => ht (e ▸ hv)))
  apply le_trans _ (mul_le_mul_of_nonneg_right ha (show 0 ≤ strength S η t v by
    unfold strength; positivity))
  unfold strength
  apply le_of_eq
  field_simp

end W1152
end
end

/- Nets.lean -/
section
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section
namespace W1152

def apart (r : ℝ) (S : Finset ℝ) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ |x-y|

def box (x r : ℝ) := Set.Icc (x-r) (x+r)
def region (S : Finset ℝ) (r : ℝ) := ⋃ x ∈ S, box x r

theorem in_box {x y r : ℝ} : y ∈ box x r ↔ |y-x| ≤ r := by
  rw [box,Set.mem_Icc,abs_le]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem region_le (S : Finset ℝ) (r : ℝ) (hr : 0 ≤ r) :
    volume (region S r) ≤ ENNReal.ofReal (S.card*(2*r)) := by
  refine (measure_biUnion_finset_le S (fun x => box x r)).trans_eq ?_
  simp only [box,Real.volume_Icc,show ∀ x : ℝ, x+r-(x-r) = 2*r by intro; ring]
  rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  simp

theorem apart_bound (S : Finset ℝ) (a b r : ℝ) (hr : 0 < r) (hs : apart r S)
    (hb : a ≤ b) (h : ∀ x ∈ S, x ∈ Set.Icc a b) :
    S.card*r ≤ b-a+r := by
  let f := fun x => Set.Ioo x (x+r)
  have hd : (↑S : Set ℝ).PairwiseDisjoint f := by
    intro x hx y hy hne
    apply Set.disjoint_left.mpr
    rintro z ⟨h1,h2⟩ ⟨h3,h4⟩
    rcases le_abs.mp (hs x hx y hy hne) with h|h <;> linarith
  have hh : (⋃ x ∈ S, f x) ⊆ Set.Icc a (b+r) := by
    intro z hz
    obtain ⟨x,hx,h1,h2⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨ha,hb⟩ := h x hx
    exact ⟨by linarith,by linarith⟩
  have he := measure_mono (μ := volume) hh
  rw [measure_biUnion_finset hd (fun _ _ => measurableSet_Ioo),Real.volume_Icc] at he
  simp only [f,Real.volume_Ioo,add_sub_cancel_left] at he
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hr.le),sum_const,nsmul_eq_mul,
    ENNReal.ofReal_le_ofReal_iff (by linarith)] at he
  linarith

theorem net (E : Set ℝ) (a b r : ℝ) (hr : 0 < r) (hb : a ≤ b)
    (he : E ⊆ Set.Icc a b) :
    ∃ S : Finset ℝ, ↑S ⊆ E ∧ apart r S ∧ E ⊆ region S r := by
  let P := fun n : ℕ => ∃ S : Finset ℝ, ↑S ⊆ E ∧ apart r S ∧ S.card = n
  let m := ⌊(b-a+r)/r⌋₊
  have h0 : P 0 := ⟨∅,by simp,by simp [apart],rfl⟩
  obtain ⟨S,hS,hsep,hs⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le m) h0
  refine ⟨S,hS,hsep,fun x hx => ?_⟩
  by_contra hn
  have hfar (y) (hy : y ∈ S) : r < |x-y| :=
    lt_of_not_ge fun hl => hn (Set.mem_iUnion₂.mpr ⟨y,hy,in_box.mpr hl⟩)
  have hnot : x ∉ S := fun h => by simpa using (hr.trans (hfar _ h))
  have hnew : (↑(insert x S) : Set ℝ) ⊆ E := by
    intro y hy
    rcases mem_insert.mp hy with rfl|h
    · exact hx
    exact hS h
  have hsep' : apart r (insert x S) := by
    intro y hy z hz hn
    rcases mem_insert.mp hy with hyx|hy
    · subst y; rcases mem_insert.mp hz with hzx|hz
      · exact (hn hzx.symm).elim
      exact (hfar _ hz).le
    rcases mem_insert.mp hz with hzx|hz
    · subst z; rw [abs_sub_comm]; exact (hfar _ hy).le
    exact hsep _ hy _ hz hn
  have hm : (insert x S).card ≤ m := Nat.le_floor ((le_div_iff₀ hr).mpr
    (apart_bound _ a b r hr hsep' hb (fun _ hh => he (hnew hh))))
  have hh := Nat.le_findGreatest (P := P) hm ⟨_,hnew,hsep',rfl⟩
  rw [card_insert_of_notMem hnot,hs] at hh
  omega
end W1152
end
end

/- Boundary.lean -/
section
open Polynomial Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace W1152

def edge (p : ℝ[X]) (T : ℝ) := (p^2 - C (T^2)).roots.toFinset

theorem edge_card (p : ℝ[X]) (T : ℝ) : (edge p T).card ≤ 2*p.natDegree := by
  refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    ((natDegree_sub_le ..).trans ?_))
  simp [natDegree_pow]

theorem edge_cross (p : ℝ[X]) (T x y : ℝ) (hx : |p.eval x| ≤ T) (hy : T < |p.eval y|) :
    ∃ z ∈ edge p T, |x-z| ≤ |x-y| := by
  have h0 := (abs_nonneg _).trans hx
  have hn : p^2 - C (T^2) ≠ 0 := by
    intro he
    have ht := congrArg (Polynomial.eval y) he
    simp only [eval_sub,eval_pow,eval_C,eval_zero] at ht
    have hh := pow_lt_pow_left₀ hy h0 (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at hh
    linarith
  have hz (z) (he : |p.eval z| = T) : z ∈ edge p T := by
    rw [edge,Multiset.mem_toFinset,mem_roots hn,IsRoot,eval_sub,eval_pow,eval_C,← he,sq_abs,sub_self]
  rcases le_total x y with h|h
  · obtain ⟨z,⟨h1,h2⟩,he⟩ := intermediate_value_Icc h p.continuous.abs.continuousOn
      (show T ∈ Set.Icc _ _ from ⟨hx,hy.le⟩)
    exact ⟨z,hz z he,by rw [abs_of_nonpos (sub_nonpos.mpr h1),abs_of_nonpos (sub_nonpos.mpr h)]; linarith⟩
  obtain ⟨z,⟨h1,h2⟩,he⟩ := intermediate_value_Icc' h p.continuous.abs.continuousOn
    (show T ∈ Set.Icc _ _ from ⟨hx,hy.le⟩)
  exact ⟨z,hz z he,by rw [abs_of_nonneg (sub_nonneg.mpr h2),abs_of_nonneg (sub_nonneg.mpr h)]; linarith⟩

def edges (p : Polys) (T : ℝ) (I : Finset ℕ) := I.biUnion fun i => edge (p i) T

def complexity (ε : ℕ → ℝ) (I : Finset ℕ) :=
  ∑ i ∈ I, 2 * ⌈(1 + ε i) * i⌉₊

theorem edge_bound (p : Polys) (T : ℝ) (I : Finset ℕ) (hi : 0 ∉ I)
    (ε : ℕ → ℝ) (hp : admissible ε p) :
    (edges p T I).card ≤ complexity ε I := by
  apply card_biUnion_le.trans
  refine sum_le_sum fun i h => (edge_card _ _).trans (Nat.mul_le_mul_left _ ?_)
  have hh : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr (fun he => hi (he ▸ h))
  exact_mod_cast (hp i hh).le.trans (Nat.le_ceil _)

theorem interior (p : Polys) (T : ℝ) (I : Finset ℕ) (x r : ℝ)
    (hx : x ∈ level p T I) (he : x ∉ region (edges p T I) r) :
    ∀ y, |x-y| ≤ r → y ∈ level p T I := by
  intro y hy i hi
  by_contra! h
  obtain ⟨z,hz,hd⟩ := edge_cross (p i) T x y (hx i hi) h
  exact he (Set.mem_iUnion₂.mpr ⟨z,mem_biUnion.mpr ⟨i,hi,hz⟩,in_box.mpr (hd.trans hy)⟩)


def unitSeg := Set.Icc (-1:ℝ) 1
def patch (r x : ℝ) := box x r ∩ unitSeg

theorem patch_compact (r x : ℝ) : IsCompact (patch r x) :=
  isCompact_Icc.inter isCompact_Icc

theorem patch_mid {r x : ℝ} (hr : 0 ≤ r) (hx : x ∈ unitSeg) : x ∈ patch r x :=
  ⟨in_box.mpr (by simpa using hr),hx⟩

theorem patch_upper (r x : ℝ) (hr : 0 ≤ r) : (μ (patch r x)).toReal ≤ 2*r := by
  have he : μ (patch r x) ≤ volume (box x r) :=
    (Measure.restrict_le_self _).trans (measure_mono Set.inter_subset_left)
  rw [box,Real.volume_Icc,show x+r-(x-r) = 2*r by ring] at he
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top he

theorem patch_lower {r x : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) (hx : x ∈ unitSeg) :
    ENNReal.ofReal r ≤ μ (patch r x) := by
  rw [μ,Measure.restrict_apply (patch_compact r x).measurableSet]
  have he : patch r x ∩ Set.Icc (-1:ℝ) 1 = patch r x := Set.inter_eq_self_of_subset_left Set.inter_subset_right
  rw [he,patch,box,unitSeg,Set.Icc_inter_Icc,Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨h1,h2⟩ := hx
  change r ≤ min (x+r) 1 - max (x-r) (-1)
  rw [le_sub_iff_add_le,add_max,min_def]
  split <;> apply max_le <;> linarith

theorem patch_disjoint (r a : ℝ) (hr : 2*r < a) (S : Finset ℝ) (hs : apart a S) :
    (↑S : Set ℝ).PairwiseDisjoint (patch r) := by
  intro x hx y hy h
  refine Set.disjoint_left.mpr fun z h1 h2 => ?_
  have h3 := in_box.mp h1.1
  have h4 := in_box.mp h2.1
  have h5 := abs_sub_le x z y
  rw [abs_sub_comm x z] at h5
  linarith [hs _ hx _ hy h]

theorem segment_bound {E B : Set ℝ} {b : ℝ} (h : E ∩ unitSeg ⊆ B)
    (hb : volume B ≤ ENNReal.ofReal b) (h0 : 0 ≤ b) : (μ E).toReal ≤ b := by
  have he : μ E ≤ ENNReal.ofReal b := by
    rw [μ,Measure.restrict_apply' measurableSet_Icc]
    exact (measure_mono h).trans hb
  simpa only [ENNReal.toReal_ofReal h0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he

theorem union_bound {A B : Set ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : volume A ≤ ENNReal.ofReal a) (hB : volume B ≤ ENNReal.ofReal b) :
    volume (A ∪ B) ≤ ENNReal.ofReal (a+b) := by
  rw [ENNReal.ofReal_add ha hb]
  exact (measure_union_le _ _).trans (add_le_add hA hB)

theorem many_patches (p : Polys) (T : ℝ) (I : Finset ℕ) (S : Finset ℝ)
    (r a δ : ℝ) (hr : 0 < r) (hra : 2*r < a) (hδ : 0 < δ)
    (B : Set ℝ) (hb : volume B ≤ ENNReal.ofReal (δ/4))
    (hnet : unitSeg ⊆ B ∪ region S a)
    (he : (edges p T I).card*(4*a) ≤ δ/4)
    (hc : δ ≤ cost p T I) :
    ∃ J ⊆ S, δ ≤ 4*J.card*a ∧ ∀ x ∈ J, patch r x ⊆ level p T I := by
  let J := S.filter fun x => patch r x ⊆ level p T I
  have ha : 0 < a := by linarith
  have hsub : level p T I ∩ unitSeg ⊆ B ∪ region (edges p T I) (2*a) ∪ region J a := by
    rintro x ⟨hx,hu⟩
    rcases hnet hu with h|h
    · exact Or.inl (Or.inl h)
    by_cases hE : x ∈ region (edges p T I) (2*a)
    · exact Or.inl (Or.inr hE)
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp h
    refine Or.inr (Set.mem_iUnion₂.mpr ⟨y,mem_filter.mpr ⟨hy,?_⟩,hxy⟩)
    intro z hz
    apply interior p T I x _ hx hE z
    have h1 := in_box.mp hxy
    have h2 := in_box.mp hz.1
    rw [abs_sub_comm] at h2
    linarith [abs_sub_le x y z]
  have hm := union_bound (show 0 ≤ δ/4 by positivity)
    (show 0 ≤ ((edges p T I).card:ℝ)*(2*(2*a)) by positivity)
    hb (region_le _ (2*a) (by positivity))
  have hn := segment_bound hsub (union_bound (by positivity) (by positivity) hm
    (region_le J a ha.le)) (by positivity)
  refine ⟨J,filter_subset _ _,?_,fun _ hx => (mem_filter.mp hx).2⟩
  change cost p T I ≤ _ at hn
  linarith

theorem capture (E : Set ℝ) (S J : Finset ℝ) (r a : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hra : 2*r < a) (hs : apart a S) (hu : ↑S ⊆ unitSeg)
    (hj : J ⊆ S) (he : ∀ x ∈ J, patch r x ⊆ E) :
    (μ (E \ ⋃ x ∈ S, patch r x)).toReal + J.card*r ≤ (μ E).toReal := by
  let G := ⋃ x ∈ S, patch r x
  have hg : MeasurableSet G := S.measurableSet_biUnion fun x _ => (patch_compact r x).measurableSet
  have h : (⋃ x ∈ J, patch r x) ⊆ E ∩ G := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := Set.mem_iUnion₂.mp hz
    exact ⟨he x hx hz,Set.mem_iUnion₂.mpr ⟨x,hj hx,hz⟩⟩
  have hd := patch_disjoint r a hra J (fun x hx y hy => hs x (hj hx) y (hj hy))
  have hm := measure_mono (μ := μ) h
  rw [measure_biUnion_finset hd (fun _ _ => (patch_compact _ _).measurableSet)] at hm
  have hl := (sum_le_sum (s := J) fun x hx => patch_lower hr.le hr1 (hu (hj hx))).trans hm
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hr.le),sum_const,nsmul_eq_mul] at hl
  have hl' := ENNReal.toReal_mono (finiteμ _) hl
  rw [ENNReal.toReal_ofReal (by positivity)] at hl'
  have hz := congrArg ENNReal.toReal (measure_inter_add_sdiff (μ := μ) E hg)
  rw [ENNReal.toReal_add (finiteμ _) (finiteμ _)] at hz
  exact (add_le_add le_rfl hl').trans_eq ((add_comm _ _).trans hz)

end W1152
end
end

/- Stability.lean -/
section
open Finset Polynomial Real
open scoped Classical
noncomputable section
namespace W1152

/-- Control both sums on an entire interval starting from one good center. -/
theorem stable (S : Finset ℝ) (c t L : ℝ) (hl : 0 < L) (hc : c ∉ S)
    (hh : |H S c| ≤ L) (hv : V S c ≤ L^2) (hd : |t-c| * L ≤ 1/2) :
    t ∉ S ∧ |H S t| ≤ 2*L ∧ V S t ≤ (2*L)^2 := by
  have he (u) (hu : u ∈ S) : 0 < |t-u| ∧ |1/(t-u)| ≤ 2 * |1/(c-u)| := by
    have hn := sub_ne_zero.mpr (show c ≠ u from fun h => hc (h ▸ hu))
    have hk : |1/(c-u)| ≤ L := by
      rw [← sq_le_sq₀ (abs_nonneg _) hl.le,sq_abs]
      exact le_trans (single_le_sum (f := fun y => (1/(c-y))^2)
        (fun _ _ => sq_nonneg _) hu) hv
    rw [abs_div,abs_one,div_le_iff₀ (abs_pos.mpr hn)] at hk
    have h1 : 2*|t-c| ≤ |c-u| := by
      apply le_of_mul_le_mul_left _ hl; linarith
    have h2 := abs_sub_le c t u
    rw [abs_sub_comm c t] at h2
    have h3 := abs_pos.mpr hn
    have h4 : 0 < |t-u| := by linarith
    refine ⟨h4,?_⟩
    rw [abs_div,abs_div,abs_one,← mul_div_assoc,div_le_div_iff₀ h4 h3]
    linarith
  have ht : t ∉ S := fun h => by simpa using (he t h).1
  refine ⟨ht,?_,?_⟩
  · have hsub : |H S t - H S c| ≤ 2 * |t-c| * V S c := by
      rw [H,H,← sum_sub_distrib,V,Finset.mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun u hu => ?_
      have hn := sub_ne_zero.mpr (show c ≠ u from fun h => hc (h ▸ hu))
      have ht' := sub_ne_zero.mpr (show t ≠ u from fun h => ht (h ▸ hu))
      rw [show 1/(t-u)-1/(c-u) = (c-t)*(1/(t-u))*(1/(c-u)) by field_simp; ring,
        abs_mul,abs_mul,abs_sub_comm c t]
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he u hu).2
        (abs_nonneg (t-c))) (abs_nonneg _)).trans
      rw [← sq_abs (1/(c-u))]
      exact le_of_eq (by ring)
    have h1 := hsub.trans (mul_le_mul_of_nonneg_left hv (by positivity))
    have h2 := abs_sub_abs_le_abs_sub (H S t) (H S c)
    linarith [mul_le_mul_of_nonneg_right hd hl.le]
  · refine le_trans (b := 4*V S c) ?_ (by linarith)
    rw [V,V,Finset.mul_sum]
    refine sum_le_sum fun u hu => ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) (he u hu).2 2
    rw [sq_abs,mul_pow,sq_abs] at h
    linarith

def position (n x : ℝ) := n*(x+1)
def unscale (n y : ℝ) := y/n-1

theorem unscale_position {n : ℝ} (hn : 0 < n) (x : ℝ) :
    unscale n (position n x) = x := by
  unfold unscale position; field_simp; ring

theorem position_unscale {n : ℝ} (hn : 0 < n) (x : ℝ) :
    position n (unscale n x) = x := by
  unfold unscale position; field_simp; ring

theorem pos_dist {n : ℝ} (hn : 0 < n) (x y : ℝ) :
    |position n x - position n y| = n*|x-y| := by
  rw [show position n x - position n y = n*(x-y) by unfold position; ring,abs_mul,abs_of_pos hn]
end W1152
end
end

/- Settings.lean -/
section
open Finset Real Polynomial MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace W1152

def factor (C R : ℝ) :=
  let z := (R+2)*(2*C)
  2*C * exp (z+z^2/2+1/2)

theorem factor_pos {C : ℝ} (hc : 0 < C) (R : ℝ) : 0 < factor C R := by
  unfold factor; positivity

structure Settings (δ D : ℝ) where
  C : ℝ
  R : ℝ
  h : ℝ
  K : ℝ
  B : ℕ
  H : ℕ
  δpos : 0 < δ
  Dpos : 0 < D
  Cpos : 0 < C
  low : 8/C ≤ δ/8
  rlarge : 512 ≤ R
  cheap : 512*gain D/R ≤ δ/2
  hp : 0 < h
  hs : h ≤ 1
  width : h*C ≤ 1/2
  kp : 0 < K
  amp : D ≤ K*(δ/2/(2*factor C R))
  sep : 20*(B+R+5) ≤ H
  packing : ∀ n : ℕ, B ≤ n → ∀ (S : Finset ℝ) (w : ℝ → ℝ),
    (∀ x ∈ S, 0 ≤ x ∧ x ≤ 2*n) → apart 1 S →
    ((S.filter fun x => score B (3*R) w S x < K).card:ℝ) < δ/(16*(R+1))*n

theorem settings_exist (δ D : ℝ) (hδ : 0 < δ) (hd : 0 < D) :
    Nonempty (Settings δ D) := by
  let C := 64/δ
  have hc : 0 < C := by unfold C; positivity
  let R := max 512 (512*gain D/(δ/2))
  have hr : 512 ≤ R := le_max_left _ _
  have hr' : 0 < R := by linarith
  let h := min 1 (1/2/C)
  let K := D/(δ/2/(2*factor C R))
  have hf := factor_pos hc R
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨B,hb⟩ := few_directed_bad (δ/(16*(R+1))) (3*R) K (6*R+1)
    (by positivity) (by positivity)
  obtain ⟨H,hH⟩ := exists_nat_gt (20*((B:ℝ)+R+5))
  refine ⟨C,R,h,K,B,H,hδ,hd,hc,?_,hr,?_,by unfold h; positivity,min_le_left _ _,
    (le_div_iff₀ hc).mp (min_le_right _ _),hk,?_,hH.le,?_⟩
  · unfold C; exact le_of_eq (by field_simp; ring)
  · rw [div_le_iff₀ hr',mul_comm (δ/2)]
    exact (div_le_iff₀ (by positivity : 0 < δ/2)).mp (le_max_right _ _)
  · unfold K; rw [div_mul_cancel₀ _ (by positivity)]
  intro n hn S w hs ha
  apply hb n hn S w hs
  intro x hx
  let T := S.filter fun y => |x-y| ≤ 3*R
  have h1 : ∀ y ∈ T, y ∈ Set.Icc (x-3*R) (x+3*R) := by
    intro y hy
    change y ∈ box x (3*R)
    rw [in_box,abs_sub_comm]
    exact (mem_filter.mp hy).2
  have ht := apart_bound T (x-3*R) (x+3*R) 1 (by norm_num)
    (fun i hi j hj => ha i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) (by linarith) h1
  change (T.card:ℝ) ≤ _
  linarith

variable {δ D : ℝ}

namespace Settings
variable (p : Settings δ D)

def span := (p.B:ℝ)+p.R+5

theorem Hp : (0:ℝ) < p.H := by linarith [p.rlarge,p.sep,Nat.cast_nonneg (α := ℝ) p.B]
theorem Hbig : (20:ℝ) ≤ p.H := by linarith [p.rlarge,p.sep,Nat.cast_nonneg (α := ℝ) p.B]
theorem span_pos : 0 < p.span := by unfold span; linarith [p.rlarge,Nat.cast_nonneg (α := ℝ) p.B]

def clean (S : Finset ℝ) (n c : ℝ) :=
  c ∉ S ∧ |W1152.H S c| ≤ p.C*n ∧ V S c ≤ (p.C*n)^2

def massWeight (S : Finset ℝ) (n x : ℝ) := |slope S (unscale n x)|

def eligible (S Y : Finset ℝ) (n c : ℝ) :=
  p.clean S n c ∧ (∀ u ∈ S, p.R ≤ n*|c-u|) ∨
  p.clean S n c ∧ ∃ x ∈ Y, |position n c-x| ≤ p.R+1 ∧
    p.K ≤ score p.B (3*p.R) (massWeight S n) Y x

theorem select_centers (n : ℕ) (hn : 0 < n) (hb : p.B ≤ n) (S : Finset ℝ)
    (hs : S.card ≤ n) (hu : ↑S ⊆ unitSeg) :
    ∃ (Y Z : Finset ℝ) (E : Set ℝ), (∀ y ∈ Y, unscale n y ∈ S) ∧
      (↑Z ⊆ unitSeg) ∧ apart (p.H/n : ℝ) Z ∧ (∀ c ∈ Z, p.eligible S Y n c) ∧
      volume E ≤ ENNReal.ofReal (δ/4) ∧ unitSeg ⊆ E ∪ region Z (p.H/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr := p.rlarge
  have hδ := p.δpos
  have Hs : (↑(S.image (position n)) : Set ℝ) ⊆ Set.Icc 0 (2*n) := by
    intro y hy
    obtain ⟨u,h,rfl⟩ := mem_image.mp hy
    obtain ⟨h1,h2⟩ := hu h
    unfold position
    constructor <;> nlinarith
  obtain ⟨Y,hY,hsep,hnet⟩ := net _ _ _ 1 (by norm_num) (by positivity) Hs
  let bad := Y.filter fun x => score p.B (3*p.R) (massWeight S n) Y x < p.K
  let A := {t : ℝ | t ∈ S ∨ p.C*n < |W1152.H S t| ∨ (p.C*n)^2 < V S t}
  let B := region (bad.image (unscale n)) ((p.R+1)/n)
  have hB : volume B ≤ ENNReal.ofReal (δ/8) := by
    have hb' : (bad.card:ℝ) < δ/(16*(p.R+1))*n :=
      p.packing n hb Y _ (fun x hx => Hs (hY hx)) hsep
    have hp : 0 < p.R+1 := by linarith
    refine (region_le _ _ (by positivity : 0 ≤ (p.R+1)/n)).trans (ENNReal.ofReal_le_ofReal ?_)
    apply le_trans (mul_le_mul_of_nonneg_right
      (le_trans (Nat.cast_le.mpr card_image_le) hb'.le) (by positivity))
    exact le_of_eq (by field_simp; ring)
  let good := unitSeg \ (A ∪ B)
  obtain ⟨Z,hZ,hsep',hnet'⟩ := net good (-1) 1 ((p.H:ℝ)/n)
    (div_pos p.Hp hn') (by norm_num) Set.sdiff_subset
  refine ⟨Y,Z,A ∪ B,?_,fun x hx => (hZ hx).1,hsep',?_,?_,?_⟩
  · intro y hy
    obtain ⟨u,hu',rfl⟩ := mem_image.mp (hY hy)
    rwa [unscale_position hn']
  · intro c hc
    have hh := (hZ hc).2
    have ha : c ∉ A := fun he => hh (Or.inl he)
    have hclean : p.clean S n c := by
      unfold A at ha
      simp only [Set.mem_ofPred_eq,not_or,not_lt] at ha
      exact ha
    by_cases hfar : ∀ u ∈ S, p.R ≤ (n:ℝ)*|c-u|
    · exact Or.inl ⟨hclean,hfar⟩
    push Not at hfar
    obtain ⟨u,hu',hd⟩ := hfar
    obtain ⟨x,hx,hux⟩ := Set.mem_iUnion₂.mp (hnet (mem_image_of_mem _ hu'))
    have hx' : |position n c-x| ≤ p.R+1 := by
      have h := abs_sub_le (position n c) (position n u) x
      rw [pos_dist hn'] at h
      linarith [in_box.mp hux]
    refine Or.inr ⟨hclean,x,hx,hx',?_⟩
    by_contra! hbad
    have hxx : x ∈ bad := mem_filter.mpr ⟨hx,hbad⟩
    apply hh
    right
    refine Set.mem_iUnion₂.mpr ⟨unscale n x,mem_image_of_mem _ hxx,in_box.mpr ?_⟩
    rw [le_div_iff₀ hn',mul_comm,← pos_dist hn',position_unscale hn']
    exact hx'
  · have ha : volume A ≤ ENNReal.ofReal (δ/8) :=
      (exceptional S n p.C (by exact_mod_cast hs) hn' p.Cpos).trans (ENNReal.ofReal_le_ofReal p.low)
    rw [show δ/4 = δ/8+δ/8 by ring]
    exact union_bound (by positivity) (by positivity) ha hB
  · exact fun x hx => or_iff_not_imp_left.mpr fun h => hnet' ⟨hx,h⟩

end Settings
end W1152
end
end

/- Targets.lean -/
section
open Polynomial Finset Real
open scoped Classical
noncomputable section
namespace W1152.Settings
variable {δ D : ℝ} (p : Settings δ D)

theorem stable_patch {S : Finset ℝ} {n c t : ℝ} (hn : 0 < n)
    (hc : p.clean S n c) (ht : t ∈ patch (p.h/n) c) :
    t ∉ S ∧ |W1152.H S t| ≤ 2*p.C*n ∧ V S t ≤ (2*p.C*n)^2 := by
  have hd := (le_div_iff₀ hn).mp (in_box.mp ht.1)
  rw [mul_assoc]
  exact stable S _ _ _ (mul_pos p.Cpos hn) hc.1 hc.2.1 hc.2.2
    (by rw [mul_comm p.C,← mul_assoc]; exact (mul_le_mul_of_nonneg_right hd p.Cpos.le).trans p.width)

def cluster (S : Finset ℝ) (n c : ℝ) (U : Finset ℝ) :=
  U ⊆ S ∧ (∀ u ∈ U, 1 < n*|c-u| ∧ n*|c-u| ≤ p.span-2) ∧
  ∀ t ∈ patch (p.h/n) c, D ≤ |(nodePoly S).eval t| * ∑ u ∈ U, strength S (δ/2) t u

theorem strong_neighbor (S : Finset ℝ) (n c t x y : ℝ) (hn : 0 < n) (hc : p.clean S n c)
    (ht : t ∈ patch (p.h/n) c) (hx : unscale n x ∈ S) (hy : unscale n y ∈ S)
    (hd : |position n c-x| ≤ p.R+1) (hxy : 3*p.R < |x-y|)
    (hw : massWeight S n y ≤ massWeight S n x) :
    (δ/2/(2*factor p.C p.R))*weight p.B x y ≤
      |(nodePoly S).eval t| * strength S (δ/2) t (unscale n y) := by
  have hr := p.rlarge
  have hδ := p.δpos
  have hl := p.Cpos
  have hf := factor_pos hl p.R
  obtain ⟨hnt,h1,h2⟩ := p.stable_patch hn hc ht
  have hct : |position n t-position n c| ≤ 1 := by
    rw [pos_dist hn,mul_comm]; exact ((le_div_iff₀ hn).mp (in_box.mp ht.1)).trans p.hs
  have htx : |position n t-x| ≤ p.R+2 := by linarith [abs_sub_le (position n t) (position n c) x]
  have hux : |unscale n x-t| * (2*p.C*n) ≤ (p.R+2)*(2*p.C) := by
    have he := mul_le_mul_of_nonneg_right htx (by positivity : 0 ≤ 2*p.C)
    rw [abs_sub_comm,show |x-position n t| = n*|unscale n x-t| by
      rw [← pos_dist hn,position_unscale hn]] at he
    linarith
  have hv : n * |t-unscale n y| ≤ 2*(1+|x-y|) := by
    rw [← pos_dist hn,position_unscale hn]
    linarith [abs_sub_le (position n t) x y]
  refine le_trans ?_ (neighbor_strength S hx hy hnt (by positivity : 0 < 2*p.C*n)
    (by positivity : 0 ≤ δ/2) h1 h2 hux hw)
  rw [show 2*p.C*n * exp ((p.R+2)*(2*p.C) + ((p.R+2)*(2*p.C))^2/2+1/2) =
    factor p.C p.R*n by unfold factor; ring]
  unfold weight
  split
  · rw [div_mul_div_comm,mul_one]
    have hv' : 0 < |t-unscale n y| := abs_pos.mpr (sub_ne_zero.mpr (fun he => hnt (he ▸ hy)))
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hv hf.le]
  · rw [mul_zero]; positivity

theorem make_cluster (S Y : Finset ℝ) (n c x : ℝ) (hn : 0 < n) (hc : p.clean S n c)
    (hY : ∀ y ∈ Y, unscale n y ∈ S) (hx : x ∈ Y)
    (hd : |position n c-x| ≤ p.R+1)
    (hbig : p.K ≤ score p.B (3*p.R) (massWeight S n) Y x) :
    ∃ U, p.cluster S n c U := by
  let w := massWeight S n
  let F := fun y => 3*p.R < |x-y| ∧ w y ≤ w x ∧ |x-y| ≤ p.B
  let W := Y.filter F
  let U := W.image (unscale n)
  have hy (y) (h : y ∈ W) : y ∈ Y ∧ 3*p.R < |x-y| ∧ w y ≤ w x ∧ |x-y| ≤ p.B :=
    mem_filter.mp h
  refine ⟨U,?_,?_,?_⟩
  · intro u hu
    obtain ⟨y,h,rfl⟩ := mem_image.mp hu
    exact hY _ (hy _ h).1
  · intro u hu
    obtain ⟨y,h,rfl⟩ := mem_image.mp hu
    obtain ⟨_,h1,_,h2⟩ := hy y h
    rw [← pos_dist hn,position_unscale hn,span]
    have h3 := abs_sub_le x (position n c) y
    rw [abs_sub_comm x (position n c)] at h3
    constructor <;> linarith [p.rlarge,abs_sub_le (position n c) x y]
  · intro t ht
    have hi : Function.Injective (unscale n) := by
      intro u v h
      simpa only [position_unscale hn] using congrArg (position n) h
    have he : score p.B (3*p.R) w Y x = ∑ y ∈ W, weight p.B x y := by
      unfold W score
      rw [sum_filter]
      apply sum_congr rfl
      intro y _
      unfold directed weight
      split_ifs <;> first | rfl | tauto
    change D ≤ _ * ∑ u ∈ W.image _, _
    rw [sum_image hi.injOn,Finset.mul_sum]
    rw [show massWeight S n = w from rfl,he] at hbig
    have hf := factor_pos p.Cpos p.R
    have hp := p.δpos
    refine p.amp.trans ((mul_le_mul_of_nonneg_right hbig
      (show 0 ≤ δ/2/(2*factor p.C p.R) by positivity)).trans ?_)
    rw [mul_comm,Finset.mul_sum]
    refine sum_le_sum fun y h => ?_
    exact p.strong_neighbor S n c t x y hn hc ht (hY _ hx) (hY _ (hy _ h).1)
      hd (hy _ h).2.1 (hy _ h).2.2.1

theorem classify (S Y : Finset ℝ) (n c : ℝ) (hn : 0 < n)
    (hY : ∀ y ∈ Y, unscale n y ∈ S) (hc : p.eligible S Y n c) :
    p.clean S n c ∧ ∃ (b : Bool) (U : Finset ℝ),
      (b = true → p.cluster S n c U) ∧
      (b = false → ∀ u ∈ S, p.R ≤ n*|c-u|) := by
  rcases hc with ⟨hc,hfar⟩|⟨hc,x,hx,hd,hbig⟩
  · exact ⟨hc,false,∅,by simp,fun _ => hfar⟩
  obtain ⟨U,hu⟩ := p.make_cluster S Y n c x hn hc hY hx hd hbig
  exact ⟨hc,true,U,fun _ => hu,by simp⟩
end W1152.Settings
end
end

/- Family.lean -/
section
open Polynomial Finset Real MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace W1152.Settings
variable {δ D : ℝ} {s k n : ℕ} (p : Settings δ D)

structure Sites (p : Settings δ D) (S : Finset ℝ) (n s : ℕ) where
  c : Fin s → ℝ
  color : Fin s → Bool
  U : Fin s → Finset ℝ
  hc : ∀ i, c i ∈ unitSeg
  inc : StrictMono c
  sep : ∀ i j, i ≠ j → (p.H : ℝ) ≤ n*|c i-c j|
  ok : ∀ i, p.clean S n (c i)
  dense : ∀ i, color i = true → p.cluster S n (c i) (U i)
  sparse : ∀ i, color i = false → ∀ u ∈ S, p.R ≤ n*|c i-u|

namespace Sites
variable {p} {S : Finset ℝ} (f : Sites p S n s)

def poly (i : Fin s) :=
  if f.color i then groupPoly S (f.U i) (δ/2) (f.c i)
    else peak n (gain D) (f.c i)

theorem degrees (hn : 2 ≤ n) (hs : S.card ≤ n) (i : Fin s) :
    (f.poly i).natDegree ≤ n := by
  have := p.Dpos
  unfold poly
  split
  · exact (group_degree _ _ _ _).trans hs
  exact (peak_spec hn (by unfold gain; positivity : 0 < gain D) _).1.le

theorem site_sep (i j : Fin s) (h : i ≠ j) :
    p.R+1 ≤ |(n:ℝ)*(f.c i-f.c j)| := by
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  linarith [f.sep i j h,p.sep,p.rlarge,Nat.cast_nonneg (α := ℝ) p.B]

theorem sparse_spec (hn : 2 ≤ n) (T : Finset (Fin s)) :
    (∀ x, |x| ≤ 1 → (∀ i ∈ T, p.R ≤ |(n:ℝ)*(x-f.c i)|) →
        ∑ i ∈ T, |(peak n (gain D) (f.c i)).eval x| ≤ δ/2) ∧
    ∀ i ∈ T, ∀ x, |x| ≤ 1 → |(n:ℝ)*(x-f.c i)| ≤ 1 →
      gain D + ∑ j ∈ T.erase i, |(peak n (gain D) (f.c j)).eval x| ≤
        (peak n (gain D) (f.c i)).eval x := by
  have hd := p.Dpos
  have hD : 0 < gain D := by unfold gain; positivity
  constructor
  · intro x hx hf
    exact (peak_tail hn hD f.c T x _ (by linarith [p.rlarge] : 10 ≤ p.R)
      (fun i j hij => by linarith [f.site_sep i j hij,p.rlarge])
      (fun i _ => (abs_sub _ _).trans (by linarith [abs_le.mpr (f.hc i)])) hf).trans p.cheap
  intro i hi x hx hnear
  have hxe : |x-f.c i| ≤ 2 := (abs_sub _ _).trans (by linarith [abs_le.mpr (f.hc i)])
  have ht := peak_tail hn hD f.c (T.erase i) x p.R (by linarith [p.rlarge])
    (fun i j hij => by linarith [f.site_sep i j hij,p.rlarge])
    (fun j _ => (abs_sub _ _).trans (by linarith [abs_le.mpr (f.hc j)])) (by
      intro j hj
      have hh := f.site_sep i j (mem_erase.mp hj).1.symm
      rw [show (n:ℝ)*(f.c i-f.c j) = n*(x-f.c j)-n*(x-f.c i) by ring] at hh
      linarith [hh.trans (abs_sub _ _)])
  have he : 512*gain D/p.R ≤ gain D := by
    rw [div_le_iff₀ (by linarith [p.rlarge])]; nlinarith [p.rlarge]
  linarith [((peak_spec hn hD _).2 x hxe).1 hnear]

theorem group_unique (x : ℝ) (i j : Fin s) (hi : f.color i = true) (hj : f.color j = true)
    (hxi : x ∈ f.U i) (hxj : x ∈ f.U j) : i = j := by
  by_contra he
  have h1 := ((f.dense i hi).2.1 x hxi).2
  have h2 := ((f.dense j hj).2.1 x hxj).2
  have h3 := abs_sub_le (f.c i) x (f.c j)
  rw [abs_sub_comm x (f.c j)] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)
  unfold span at h1 h2
  linarith [p.sep,p.rlarge,Nat.cast_nonneg (α := ℝ) p.B,f.sep i j he]

theorem cheap (hn : 2 ≤ n) (hu : ↑S ⊆ unitSeg) (x : ℝ) (hx : x ∈ S) :
    ∑ i, |(f.poly i).eval x| ≤ δ := by
  rw [← sum_filter_add_sum_filter_not univ (fun i => f.color i = true)]
  have hp := p.δpos
  apply le_trans _ (show δ/2 + δ/2 ≤ δ by linarith)
  apply add_le_add
  · let A := univ.filter fun i => f.color i = true
    have he (i) (hi : i ∈ A) :
        |(f.poly i).eval x| = if x ∈ f.U i then δ/2 else 0 := by
      have h := (mem_filter.mp hi).2
      rw [poly,if_pos h,group_node _ _ (f.dense i h).1 _ _ _ hx]
      unfold signedData
      split_ifs <;> simp [abs_of_pos (by positivity : 0 < δ/2)]
    by_cases h : ∃ i ∈ A, x ∈ f.U i
    · obtain ⟨i,hi,hx'⟩ := h
      rw [sum_eq_single_of_mem i hi,he i hi,if_pos hx']
      intro j hj hne
      rw [he j hj,if_neg (fun hh => hne (f.group_unique x j i
        (mem_filter.mp hj).2 (mem_filter.mp hi).2 hh hx'))]
    · rw [sum_eq_zero (fun i hi => (he i hi).trans (if_neg (fun e => h ⟨i,hi,e⟩)))]
      positivity
  · let T := univ.filter fun i => ¬ f.color i = true
    refine le_trans (le_of_eq ?_) ((f.sparse_spec hn T).1 x (abs_le.mpr (hu hx)) ?_)
    · exact sum_congr rfl fun i hi => by rw [poly,if_neg (mem_filter.mp hi).2]
    · intro i hi
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_sub_comm]
      exact f.sparse i (by simpa using (mem_filter.mp hi).2) x hx

theorem shape (hn : 2 ≤ n) (t : Fin s → ℝ) (ht : ∀ i, t i ∈ patch (p.h/n) (f.c i))
    (e : Fin k ↪o Fin s) (hmono : ∃ b, ∀ i, f.color (e i) = b) :
    localShape S f.poly e.toEmbedding (t ∘ e) (n/p.span) D := by
  have hN : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnear (i : Fin s) : n * |t i-f.c i| ≤ 1 := by
    rw [mul_comm]
    exact ((le_div_iff₀ hN).mp (in_box.mp (ht i).1)).trans p.hs
  have hspan := p.span_pos
  obtain ⟨b,hb⟩ := hmono
  cases b
  · left
    intro i
    have hd := p.Dpos
    have hD : 0 < gain D := by unfold gain; positivity
    have hxe : |t (e i)-f.c (e i)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [abs_le.mpr (f.hc (e i)),abs_le.mpr (ht (e i)).2])
    have h1 := ((peak_spec hn hD _).2 _ hxe).1 (by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]; exact hnear _)
    have h2 := peak_tail hn hD (f.c ∘ e) (univ.erase i) (t (e i)) p.R
      (by linarith [p.rlarge])
      (fun j l h => le_trans (by linarith [p.rlarge]) (f.site_sep _ _ (e.injective.ne h)))
      (fun j _ => (abs_sub _ _).trans (by
        simp only [Function.comp_apply]; linarith [abs_le.mpr (ht (e i)).2,abs_le.mpr (f.hc (e j))]))
      (by
        intro j hj
        have hh := f.site_sep (e j) (e i) (e.injective.ne (mem_erase.mp hj).1)
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_sub_comm] at hh
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Function.comp_apply]
        have hu := abs_sub_le (f.c (e i)) (t (e i)) (f.c (e j))
        rw [abs_sub_comm (f.c (e i)) (t (e i))] at hu
        linarith [mul_le_mul_of_nonneg_left hu hN.le,hnear (e i)])
    have he : 512*gain D/p.R ≤ gain D := by
      rw [div_le_iff₀ (by linarith [p.rlarge])]; nlinarith [p.rlarge]
    simp [evaluation,poly,hb]
    simp at h2
    linarith
  · have cl (i) := f.dense (e i) (hb i)
    refine dense_shape S f.poly e.toEmbedding (t ∘ e) (f.c ∘ e) _ _ (δ/2)
      (by positivity) (by linarith [p.δpos]) (f.U ∘ e)
      (fun j => (cl j).1) (fun i => (p.stable_patch hN (f.ok (e i)) (ht _)).1)
      (fun j => by simp [poly,hb]) ?_ ?_ ?_ (fun i => (cl i).2.2 _ (ht _))
    · intro i j hij
      have h := f.sep _ _ (e.injective.ne hij.ne)
      rw [abs_of_neg (sub_neg.mpr (f.inc (e.strictMono hij)))] at h
      simp only [Function.comp_apply]
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div,le_div_iff₀ hspan]
      have hh (l) := abs_le.mp (show |(n:ℝ)*(t l - f.c l)| ≤ 1 by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]; exact hnear l)
      unfold span
      linarith [p.sep,p.rlarge,Nat.cast_nonneg (α := ℝ) p.B,(hh (e i)).2,(hh (e j)).1]
    · intro j u hu
      exact lt_of_mul_lt_mul_left ((hnear _).trans_lt ((cl j).2.1 u hu).1) hN.le
    · intro j u hu
      simp only [Function.comp_apply]
      rw [← mul_sub,abs_mul,abs_of_pos (div_pos hN hspan),div_mul_eq_mul_div,div_le_iff₀ hspan]
      have hh := abs_sub_le u (f.c (e j)) (t (e j))
      rw [abs_sub_comm u (f.c (e j)),abs_sub_comm (f.c (e j)) (t (e j))] at hh
      linarith [mul_le_mul_of_nonneg_left hh hN.le,hnear (e j),((cl j).2.1 u hu).2]

end Sites
end W1152.Settings
end
end

/- Parameters.lean -/
section
open Finset Real Polynomial MeasureTheory Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace W1152

theorem choose_gain (T : ℝ) (hT : 0 < T) (Q : ℕ) (hq : 1 ≤ Q) :
    ∃ D : ℝ, 0 < D ∧ ∀ M s : ℕ, 1 ≤ M → s ≤ 3*Q*M →
      (8:ℝ)^s * (4*T/gain D)^M * s < (↑(2*M : ℕ) : ℝ) := by
  let A := (8:ℝ)^(3*Q) * (4*T) * (3*Q)
  have hp : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have hp' : (0:ℝ) < Q := by linarith
  have ha : 0 < A := by unfold A; positivity
  let D := A/(1/2 * exp (-4))
  have he : gain D = A := by unfold gain D; field_simp
  refine ⟨D,by unfold D; positivity,?_⟩
  intro M s hm hs
  have hb : (8:ℝ)^(3*Q)*(4*T/gain D) = 1/(3*Q) := by rw [he]; unfold A; field_simp
  have hd : 0 < gain D := by rwa [he]
  have h1 : (8:ℝ)^s * (4*T/gain D)^M ≤ 1/(3*Q) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hs)
      (by positivity : 0 ≤ (4*T/gain D)^M)).trans ?_
    rw [pow_mul,← mul_pow,hb]
    simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ 1/(3*(Q:ℝ)))
      (div_le_one_of_le₀ (by linarith) (by positivity)) hm
  have hs' : (s:ℝ) ≤ 3*Q*M := by exact_mod_cast hs
  have hM : (1:ℝ) ≤ M := by exact_mod_cast hm
  apply lt_of_le_of_lt (mul_le_mul h1 hs' (Nat.cast_nonneg _) (by positivity))
  rw [show (1:ℝ)/(3*Q)*(3*Q*M) = M by field_simp]
  push_cast
  linarith

namespace Settings
variable {δ D : ℝ} (p : Settings δ D) {M Q n : ℕ}

theorem count_upper (hq : 1 ≤ Q) (hm : 1 ≤ M) (he : n = p.H * Q * M)
    (Z : Finset ℝ) (hu : ↑Z ⊆ unitSeg) (hz : apart (p.H/n : ℝ) Z) :
    Z.card ≤ 3*Q*M := by
  have hh := p.Hp
  have hq' : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have h0 : (1:ℝ) ≤ (Q:ℝ)*M := one_le_mul_of_one_le_of_one_le hq' hm'
  have he' : (n:ℝ) = p.H * (Q:ℝ)*M := by exact_mod_cast he
  have hn : (0:ℝ) < n := by rw [he',mul_assoc]; exact mul_pos hh (by linarith)
  have ha := apart_bound _ (-1) 1 _ (div_pos hh hn) hz (by norm_num)
    (fun _ hx => hu hx)
  have hb := mul_le_mul_of_nonneg_right ha hn.le
  rw [mul_assoc,div_mul_cancel₀ _ hn.ne',add_mul,div_mul_cancel₀ _ hn.ne'] at hb
  have : (Z.card:ℝ) ≤ 3*Q*M := by
    apply le_of_mul_le_mul_right _ hh
    linarith [mul_le_mul_of_nonneg_left h0 hh.le]
  exact_mod_cast this

theorem count_lower (hq : 96 ≤ δ*(Q:ℝ)) (he : n = p.H * Q * M)
    (hn : 0 < n) (J : Finset ℝ) (hj : δ ≤ 4*J.card*(p.H/(n:ℝ))) :
    24*M ≤ J.card := by
  have hh := p.Hp
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← mul_div_assoc,le_div_iff₀ hn'] at hj
  have he' : (n:ℝ) = p.H * (Q:ℝ)*M := by exact_mod_cast he
  rw [he'] at hj
  have : (24:ℝ)*M ≤ J.card := by
    apply le_of_mul_le_mul_right _ hh
    linarith [mul_le_mul_of_nonneg_right hq (mul_nonneg hh.le (Nat.cast_nonneg (α := ℝ) M))]
  exact_mod_cast this

def decrement (Q : ℕ) := p.h / ((p.H:ℝ)*Q)

theorem dec_eq (he : n = p.H * Q * M) (hm : 0 < M) :
    p.decrement Q = M * (p.h / (n:ℝ)) := by
  have hm' : (M:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [decrement,he,Nat.cast_mul,Nat.cast_mul,← div_div] 
  field_simp

theorem most (hq : 96 ≤ δ*(Q:ℝ)) (he : n = p.H * Q * M)
    (hn : 0 < n) (Z : Finset ℝ) (E : Set ℝ) (hδ : δ ≤ 1)
    (hb : volume E ≤ ENNReal.ofReal (δ/4))
    (hnet : unitSeg ⊆ E ∪ region Z (p.H/n)) :
    2*M ≤ Z.card := by
  have h0 : 0 < δ := p.δpos
  have hh : (0:ℝ) < p.H/n := div_pos p.Hp (by positivity)
  have ht := segment_bound (E := Set.univ) (Set.inter_subset_right.trans hnet)
    (union_bound (by positivity) (by positivity) hb (region_le Z _ hh.le)) (by positivity)
  have hu : (μ Set.univ).toReal = 2 := by
    simpa [cost] using cost_empty (fun _ => 0) 0
  have hl := p.count_lower hq he hn Z (by linarith)
  omega

theorem choose_row (Q : ℕ) (hQ : 1 ≤ Q) (j : ℕ) (ε : ℕ → ℝ)
    (hte : Tendsto ε atTop (𝓝 0)) (F : Finset ℝ) (I : Finset ℕ) :
    ∃ M n : ℕ, 4*F.card+4 ≤ M ∧ n = p.H * Q * M ∧
      j ≤ n ∧ 2 ≤ n ∧ n ∉ I ∧ p.B ≤ n ∧
      (complexity ε I : ℝ)*(4*((p.H:ℝ)/n)) ≤ δ/4 ∧
      ∀ x : ℕ, (x:ℝ) < (1+ε n)*n → x ≤ n+M/2 := by
  have hH : 0 < p.H := by exact_mod_cast p.Hp
  have hδ := p.δpos
  have hq : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hte.eventually (gt_mem_nhds (show (0:ℝ) < 1/(4*(p.H:ℝ)*Q) by positivity)))
  obtain ⟨L,hL⟩ := exists_nat_gt ((complexity ε I : ℝ)*(4*p.H)/(δ/4))
  let M := 4*F.card+4+j+N+L+p.B+I.sup id
  let n := p.H*Q*M
  have hm : 4*F.card+4 ≤ M := by unfold M; omega
  have hn : M ≤ n := Nat.le_mul_of_pos_left _ (by positivity)
  have he : j ≤ n ∧ 2 ≤ n ∧ n ∉ I ∧ p.B ≤ n ∧ N ≤ n ∧ L ≤ n := by
    have hI : n ∉ I := by
      intro hin
      have hh : n ≤ I.sup id := le_sup (f := id) hin
      unfold M at hn; omega
    refine ⟨?_,?_,hI,?_,?_,?_⟩ <;> unfold M at hn <;> omega
  obtain ⟨hj,h2,hi,hb,hN',hL'⟩ := he
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨M,n,hm,rfl,hj,h2,hi,hb,?_,?_⟩
  · rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hn']
    have hh := (div_lt_iff₀ (by positivity : 0 < δ/4)).mp hL
    linarith [mul_le_mul_of_nonneg_right (show (L:ℝ) ≤ n by exact_mod_cast hL') hδ.le]
  intro x hx
  have hh := (lt_div_iff₀ (by positivity : 0 < 4*(p.H:ℝ)*Q)).mp (hN _ hN')
  have hM : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have heq : (n:ℝ) = (p.H:ℝ)*Q*M := by simp [n]
  have hl : (4:ℝ)*x ≤ 4*n+M := by
    have ht := mul_lt_mul_of_pos_right hh hM
    rw [heq] at hx ⊢
    linarith
  have hl' : 4*x ≤ 4*n+M := by exact_mod_cast hl
  omega

theorem thickness (hn : 2 ≤ n) :
    0 < p.h/n ∧ p.h/n ≤ 1 ∧ 2*(p.h/n) < (p.H:ℝ)/n := by
  have h1 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  refine ⟨div_pos p.hp hp,(div_le_iff₀ hp).mpr (by linarith [p.hs]),?_⟩
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hp]
  linarith [p.Hbig,p.hs]

theorem coverage (hq : 96 ≤ δ*(Q:ℝ)) (he : n = p.H * Q * M) (hm : 0 < M)
    (hn : 2 ≤ n) (Z : Finset ℝ) (hu : ↑Z ⊆ unitSeg) (hz : apart (p.H/n : ℝ) Z)
    (E : Set ℝ) (hb : volume E ≤ ENNReal.ofReal (δ/4))
    (hnet : unitSeg ⊆ E ∪ region Z (p.H/n))
    (I : Finset ℕ) (hi : 0 ∉ I) (ε : ℕ → ℝ)
    (hcomp : (complexity ε I : ℝ)*(4*((p.H:ℝ)/n)) ≤ δ/4)
    (f : Polys) (hf : admissible ε f) (T : ℝ) (hc : δ ≤ cost f T I) :
    (μ (level f T I \ ⋃ x ∈ Z, patch (p.h/n) x)).toReal +
      ((3*(2*M) : ℕ):ℝ)*(2*(p.h/n)) + p.decrement Q ≤ cost f T I := by
  obtain ⟨h1,h2,h3⟩ := p.thickness hn
  have hn' : 0 < n := by omega
  have hh := p.Hp
  have hb' : ((edges f T I).card:ℝ)*(4*(p.H/(n:ℝ))) ≤ δ/4 :=
    le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (edge_bound f T I hi ε hf))
      (by positivity)) hcomp
  obtain ⟨J,hj,hl,he'⟩ := many_patches f T I Z _ _ _ h1 h3 p.δpos E hb hnet hb' hc
  have hJ : (24:ℝ)*M ≤ J.card := by exact_mod_cast p.count_lower hq he hn' J hl
  have hcap := capture _ Z J _ _ h1 h2 h3 hz hu hj he'
  rw [p.dec_eq he hm]
  push_cast
  unfold cost level at *
  linarith [mul_le_mul_of_nonneg_right hJ h1.le,mul_nonneg (Nat.cast_nonneg (α := ℝ) M) h1.le]
end Settings
end W1152
end
end

/- Solution.lean -/
section
open Polynomial Finset Real MeasureTheory Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace W1152

theorem construction_proof : Construction := by
  intro nodes hcard hloc ε _ hlim j
  let δ := budget j
  have hδ : 0 < δ := budget_pos j
  obtain ⟨Q,hQ⟩ := exists_nat_gt (96/δ)
  have hq : 96 ≤ δ*(Q:ℝ) := by linarith [(div_lt_iff₀ hδ).mp hQ]
  have hq' : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (by intro he; norm_num [he] at hq)
  obtain ⟨D,hd,hgain⟩ := choose_gain ((j:ℝ)+1) (by positivity) Q hq'
  obtain ⟨p⟩ := settings_exist δ D hδ hd
  have Hpos := p.Hp
  have Qpos : (0:ℝ) < Q := by exact_mod_cast hq'
  refine ⟨p.decrement Q,div_pos p.hp (mul_pos Hpos Qpos),fun F I hI => ?_⟩
  obtain ⟨M,n,hM,he,hj,hn,hi,hB,hcomp,hdeg⟩ := p.choose_row Q hq' j ε hlim F I
  have hn' : 0 < n := by omega
  have hnR : (0:ℝ) < n := by positivity
  have hm : 0 < M := by omega
  let S := nodes n \ F
  have hS : S.card ≤ n := by unfold S; rw [card_sdiff,hcard]; omega
  have hu : ↑S ⊆ unitSeg := fun _ h => hloc n _ (mem_sdiff.mp h).1
  obtain ⟨Y,Z,E,hY,hZ,hsep,hgood,hbad,hnet⟩ := p.select_centers n hn' hB S hS hu
  let c : Fin Z.card ↪o ℝ := Z.orderEmbOfFin rfl
  have hc (i : Fin Z.card) : c i ∈ Z := Z.orderEmbOfFin_mem rfl i
  have clean (i) := (p.classify S Y n (c i) hnR hY (hgood _ (hc i))).1
  choose color U hspec using fun i => (p.classify S Y n (c i) hnR hY (hgood _ (hc i))).2
  let f : p.Sites S n Z.card := {
    c := c
    color := color
    U := U
    hc := fun i => hZ (hc i)
    inc := c.strictMono
    sep := fun i l h => by
      rw [mul_comm]
      exact (div_le_iff₀ hnR).mp (hsep _ (hc i) _ (hc l) (c.injective.ne h))
    ok := clean
    dense := fun i => (hspec i).1
    sparse := fun i => (hspec i).2 }
  have hspan := p.span_pos
  obtain ⟨hr,_,hra⟩ := p.thickness hn
  refine ⟨{
    n := n
    N := n+M/2
    s := Z.card
    k := 2*M
    m := M
    d := M
    w := 2*(p.h/n)
    ρ := n/p.span
    amp := D
    G := fun i => patch (p.h/n) (c i)
    color := color
    g := f.poly
    late := hj
    pos := hn'
    newRow := hi
    width := by positivity
    scale := div_pos hnR hspan
    target := hd
    size := by omega
    dim := le_rfl
    enough := p.most hq he hn' Z E (budget_lt j).le hbad hnet
    growth := hgain M _ hm (p.count_upper hq' hm he Z hZ hsep)
    degree := fun a => hdeg a.natDegree
    count := hS.trans (Nat.le_add_right _ _)
    free := ?_
    compact := fun _ => patch_compact _ _
    nonempty := fun i => ⟨c i,patch_mid hr.le (hZ (hc i))⟩
    small := fun _ => patch_upper _ _ hr.le
    avoids := fun i _ ht => (p.stable_patch hnR (clean i) ht).1
    distinct := ?_
    deg := fun i => (f.degrees hn hS i).trans (Nat.le_add_right _ _)
    cheap := f.cheap hn hu
    response := f.shape hn
    coverage := ?_ }⟩
  · have hh := le_card_sdiff F (nodes n)
    rw [hcard] at hh
    omega
  · intro t ht i l heq
    by_contra hne
    have hdis := patch_disjoint _ _ hra Z hsep (hc i) (hc l) (c.injective.ne hne)
    exact Set.disjoint_left.mp hdis (ht i) (heq.symm ▸ ht l)
  · intro a ha hcost
    have hh : (⋃ i, patch (p.h/n) (c i)) = ⋃ x ∈ Z, patch (p.h/n) x := by
      ext x
      constructor
      · intro h
        obtain ⟨i,h⟩ := Set.mem_iUnion.mp h
        exact Set.mem_iUnion₂.mpr ⟨_,hc i,h⟩
      · intro h
        obtain ⟨y,hy,h⟩ := Set.mem_iUnion₂.mp h
        obtain ⟨i,rfl⟩ : y ∈ Set.range c := by rw [show Set.range c = ↑Z from range_orderEmbOfFin Z rfl]; exact hy
        exact Set.mem_iUnion.mpr ⟨i,h⟩
    rw [hh]
    exact p.coverage hq he hm hn Z hZ hsep E hbad hnet I hI ε hcomp a ha _ hcost

theorem erdos_1152 :
    ∀ nodes : ℕ → Finset ℝ, (∀ n, (nodes n).card = n) →
      (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
        ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
          ∀ p : ℕ → ℝ[X],
            (∀ n : ℕ, 1 ≤ n → ((p n).natDegree : ℝ) < (1 + ε n) * n) →
            (∀ n, ∀ x ∈ nodes n, (p n).eval x = f x) →
              ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
                ¬ Tendsto (fun n => (p n).eval t) atTop (𝓝 (f t)) := by
  exact erdos_1152_of_construction construction_proof

end W1152
end
end

/- Audit.lean -/
section
open Filter MeasureTheory
open scoped Topology Polynomial

/-- The Formal Conjectures goal with the proof term supplied by Solution. -/
theorem published_statement :
    ∀ nodes : ℕ → Finset ℝ, (∀ n, (nodes n).card = n) →
      (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
        ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
          ∀ p : ℕ → ℝ[X],
            (∀ n : ℕ, 1 ≤ n → ((p n).natDegree : ℝ) < (1 + ε n) * n) →
            (∀ n, ∀ x ∈ nodes n, (p n).eval x = f x) →
              ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
                ¬ Tendsto (fun n => (p n).eval t) atTop (𝓝 (f t)) :=
  W1152.erdos_1152

end

theorem OMA.solution : type_of% @Erdos1152.erdos_1152 := by
  exact W1152.erdos_1152
