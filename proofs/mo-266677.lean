import OMAStatements.S_mo_266677
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_266677 Finset MvPolynomial
open scoped Classical

lemma first_le {k : ℕ} (b : Exponent k) (i : Axis k) (h : b i ≠ 0) : first b ≤ i := by
  have hi := Finsupp.mem_support_iff.mpr h
  rw [first, dif_pos (show b.support.Nonempty from ⟨i, hi⟩)]
  exact min'_le _ _ hi

def v {k : ℕ} (b : Exponent k) : ℕ := b (first b)

lemma v_cons_pos {k : ℕ} (j : ℕ) (hj : 0 < j) (b : Exponent k) :
    v (Finsupp.cons j b) = j := by
  have h := first_le (Finsupp.cons j b) 0 (by simpa using hj.ne')
  rw [v, le_antisymm h (Fin.zero_le _), Finsupp.cons_zero]

lemma v_cons_zero {k : ℕ} (b : Exponent k) : v (Finsupp.cons 0 b) = v b := by
  by_cases hb : b = 0
  · subst hb; simp [v, Finsupp.cons_zero_zero]
  have hn {n : ℕ} (a : Exponent n) (ha : a ≠ 0) : a (first a) ≠ 0 := by
    rw [first, dif_pos (Finsupp.support_nonempty_iff.mpr ha)]
    exact Finsupp.mem_support_iff.mp (min'_mem _ _)
  have h : Finsupp.cons 0 b (first b).succ ≠ 0 := by simpa using hn b hb
  have h' := hn (Finsupp.cons 0 b) (fun hz => h (by rw [hz]; rfl))
  have hl := first_le _ _ h
  unfold v
  generalize first (Finsupp.cons 0 b) = i at *
  cases i using Fin.cases with
  | zero => simp at h'
  | succ i =>
    rw [Finsupp.cons_succ] at h' ⊢
    rw [le_antisymm (Fin.succ_le_succ_iff.mp hl) (first_le b i h')]

lemma rows_succ_prod {M : Type*} [CommMonoid M] (k e : ℕ) (g : Exponent (k+1) → M) :
    ∏ b ∈ rows (k+1) e, g b =
      ∏ j ∈ range (e+1), ∏ b ∈ rows k (e-j), g (Finsupp.cons j b) := by
  rw [Finset.prod_sigma' (range (e+1)) (fun j => rows k (e-j)) (fun j b => g (Finsupp.cons j b))]
  symm
  apply Finset.prod_nbij' (fun p => Finsupp.cons p.1 p.2) (fun b => ⟨b 0, Finsupp.tail b⟩)
  · rintro ⟨j, b⟩ hp
    simp only [mem_sigma, mem_range, rows, mem_finsuppAntidiag, subset_univ, and_true] at hp ⊢
    rw [Fin.sum_univ_succ]; simp [hp.2]; omega
  · intro b hb
    simp only [mem_sigma, mem_range, rows, mem_finsuppAntidiag, subset_univ, and_true] at hb ⊢
    rw [Fin.sum_univ_succ] at hb
    refine ⟨by omega, ?_⟩
    show ∑ i, (Finsupp.tail b) i = _
    simp only [Finsupp.tail_apply]; omega
  · rintro ⟨j, b⟩ _; simp [Finsupp.tail_cons]
  · intro b _; simp [Finsupp.cons_tail]
  · intros; rfl

lemma card_rows (k e : ℕ) : (rows k e).card = (k + e).choose e := by
  rw [rows, card_finsuppAntidiag_nat_eq_choose]; simp

lemma rows_zero (e : ℕ) : rows 0 e = {Finsupp.single 0 e} := by
  ext b
  rw [rows, mem_finsuppAntidiag, Fin.sum_univ_one, mem_singleton, Finsupp.ext_iff]
  simp only [subset_univ, and_true]
  rw [Fin.forall_fin_one, Finsupp.single_eq_same]

lemma prod_v (e : ℕ) (he : 1 ≤ e) : ∀ k, ∏ b ∈ rows k e, v b = factor k e
  | 0 => by
    rw [rows_zero, prod_singleton, v, Fin.fin_one_eq_zero (first _)]
    simp [factor, Nat.choose_succ_self]
  | k+1 => by
    have hj : ∀ j ∈ Ico 1 (e+1), ∏ b ∈ rows k (e-j), v (Finsupp.cons j b)
        = j ^ ((k + (e-j)).choose (e-j)) := by
      intro j hj
      rw [prod_congr rfl (fun b _ => v_cons_pos j (mem_Ico.mp hj).1 b), prod_const, card_rows]
    rw [rows_succ_prod, range_eq_Ico, prod_eq_prod_Ico_succ_bot (by omega),
      Nat.zero_add, prod_congr rfl hj, prod_Ico_succ_top he]
    simp only [Nat.sub_zero, v_cons_zero, prod_v e he k, Nat.sub_self, Nat.choose_zero_right,
      pow_one]
    unfold factor
    simp only [Nat.add_right_comm k 1 (e - _), Nat.choose_succ_succ, pow_add, prod_mul_distrib]
    ring

lemma part1 (k e t : ℕ) (a : Exponent k) : intersection k e t a =
    ∑ f : Row k e → Axis k, if profile f = a then ∏ b : Row k e, t * b.val (f b) else 0 := by
  unfold intersection divisor
  rw [Fintype.prod_sum, coeff_sum]
  refine sum_congr rfl (fun f _ => ?_)
  rw [← monomial_sum_prod, coeff_monomial]
  rfl

lemma weight {k e : ℕ} (w : Axis k → ℕ) (f : Row k e → Axis k) :
    ∑ i : Axis k, w i * profile f i = ∑ b, w (f b) := by
  unfold profile
  simp only [Finsupp.finsetSum_apply, Finset.mul_sum, Finsupp.single_apply]
  rw [Finset.sum_comm]
  simp

lemma inter_ext (k e t : ℕ) (he : 1 ≤ e) : intersection k e t (extremal k e) =
    t ^ (conditions k e) * factor k e := by
  rw [part1, sum_eq_single (fun b => first b.val)]
  · rw [if_pos (by rfl), prod_mul_distrib, prod_const, card_univ, Fintype.card_coe, card_rows,
      ← prod_v e he k, conditions]
    congr 1
    exact prod_coe_sort (rows k e) v
  · intro f _ hf
    split_ifs with hp
    · by_contra hne
      apply hf
      have hnz : ∀ b : Row k e, b.val (f b) ≠ 0 := fun b h =>
        hne (Finset.prod_eq_zero (mem_univ b) (by simp [h]))
      have hle : ∀ b ∈ (univ : Finset (Row k e)), ((first b.val : Axis k) : ℕ) ≤ (f b : ℕ) :=
        fun b _ => first_le _ _ (hnz b)
      have hsum : ∑ b : Row k e, ((first b.val : Axis k) : ℕ) = ∑ b, (f b : ℕ) := by
        rw [← weight Fin.val (fun b : Row k e => first b.val), ← weight Fin.val f, hp]
        rfl
      funext b
      exact Fin.ext ((Finset.sum_eq_sum_iff_of_le hle).mp hsum b (mem_univ b)).symm
    · rfl
  · exact fun h => (h (mem_univ _)).elim

lemma dim_sum (k e : ℕ) : (∑ i, extremal k e i) = conditions k e := by
  simpa [Row, card_rows, conditions, extremal] using
    weight (fun _ => 1) (fun b : Row k e => first b.val)

lemma cond_le (k e : ℕ) (he : 1 ≤ e) : k+1 ≤ conditions k e := by
  rw [conditions, ← Nat.choose_symm_add]
  exact (Nat.choose_succ_self_right k).ge.trans (Nat.choose_le_choose k (by omega))

lemma factor_pos (k e : ℕ) (he : 1 ≤ e) : 0 < factor k e :=
  Nat.mul_pos (pow_pos he _) (Finset.prod_pos fun _ hj => pow_pos (mem_Ico.mp hj).1 _)

lemma deg_one (d : ℕ) : mapDegree d 1 = formula d := by
  apply prod_congr rfl
  intro e he
  rw [inter_ext _ _ _ (by have := (mem_Ico.mp he).1; omega), one_pow, one_mul]

lemma div_two (j m : ℕ) :
    divisor (k := 1) (Finsupp.cons j (Finsupp.single 0 m)) 1 =
    monomial (Finsupp.single 0 1) j + monomial (Finsupp.single 1 1) m := by
  have cons_one (b : Exponent 0) : Finsupp.cons j b 1 = b 0 := by
    change Finsupp.cons j b (Fin.succ 0) = b 0
    rw [Finsupp.cons_succ]
  rw [divisor, Fin.sum_univ_two, Finsupp.cons_zero, cons_one, Finsupp.single_eq_same,
    one_mul, one_mul]

lemma small : ∃ a : Exponent 1, (∑ i, a i) = 4 ∧ intersection 1 3 1 a = 45 := by
  refine ⟨Finsupp.single 0 2 + Finsupp.single 1 2, ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    norm_num [Finsupp.single_apply]
  unfold intersection
  rw [prod_coe_sort (rows 1 3) (fun b => divisor b 1), rows_succ_prod 0]
  simp only [rows_zero, prod_singleton, prod_range_succ, prod_range_zero, one_mul]
  rw [div_two, div_two, div_two, div_two]
  norm_num only [Nat.reduceSub, map_zero, zero_add, add_zero]
  simp only [add_mul, mul_add, monomial_mul, coeff_add, coeff_monomial]
  have eq2 (b c : Exponent 1) : b = c ↔ b 0 = c 0 ∧ b 1 = c 1 := by
    rw [Finsupp.ext_iff, Fin.forall_fin_two]
  norm_num [eq2, Finsupp.single_apply]

end OMA_Helpers

open OMA_Helpers OMA.S_mo_266677 Finset

theorem OMA.solution : type_of% @OMA.S_mo_266677.main := by
  refine ⟨part1, ?_, ?_, ?_, ?_⟩
  · intro k e he
    have he' : 1 ≤ e := by omega
    have h := cond_le k e he'
    refine ⟨card_rows k e, dim_sum k e, h, ?_, fun t => inter_ext k e t he'⟩
    intro hk
    calc
      conditions k e < (k+1) * conditions k e := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · intro d
    refine ⟨deg_one d, Finset.prod_pos fun e he => factor_pos _ _ ?_⟩
    exact le_trans (by decide : 1 ≤ 2) (mem_Ico.mp he).1
  · intro d t hd ht
    rw [deg_one]
    unfold formula mapDegree
    have h : ∀ e ∈ Ico 2 d, 1 ≤ e := fun _ he => le_trans (by decide : 1 ≤ 2) (mem_Ico.mp he).1
    refine Finset.prod_lt_prod_of_nonempty (fun e he => factor_pos _ _ (h e he)) ?_
      ⟨2, mem_Ico.mpr ⟨le_rfl, hd⟩⟩
    intro e he
    rw [inter_ext _ _ _ (h e he)]
    have hc := cond_le (center e) e (h e he)
    exact lt_mul_of_one_lt_left (factor_pos _ _ (h e he)) (one_lt_pow₀ ht (by omega))
  · obtain ⟨a, ha, h⟩ := small
    refine ⟨by decide, ?_, a, ha, ?_⟩
    · rw [deg_one]; decide
    · rw [h, deg_one]; decide
