import OMAStatements.S_mo_343338
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Finset Nat Polynomial OMA.S_mo_343338
open scoped Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_343338.main := fun n k ps p c hk hp hp1 hc hps hlevel => by
  have cmn (f g : ℝ[X]) (hf : ∀ j, 0 ≤ f.coeff j) (hg : ∀ j, 0 ≤ g.coeff j) (j : ℕ) : 0 ≤ (f * g).coeff j := by
    rw [coeff_mul]; exact sum_nonneg fun ij _ => mul_nonneg (hf ij.1) (hg ij.2)
  have bpn (s : Finset (Fin n)) (hs : ∀ i, 0 ≤ ps i ∧ ps i ≤ 1) : ∀ j, 0 ≤ (∏ i ∈ s, bernoulliFactor (ps i)).coeff j := by
    induction s using Finset.induction_on with
    | empty => intro j; simp [coeff_one]; split <;> norm_num
    | insert i s hi ih =>
      rw [prod_insert hi]; refine cmn _ _ (fun j => ?_) ih
      rw [bernoulliFactor, coeff_add, coeff_C, coeff_C_mul_X]; split_ifs <;> linarith [(hs i).1, (hs i).2]
  obtain ⟨j, rfl⟩ := exists_eq_succ_of_ne_zero hk.ne'
  let f := distribution ps; let g (i : Fin n) : ℝ[X] := ∏ a ∈ univ.erase i, bernoulliFactor (ps a)
  let odds := p / (1 - p); let lower := ∑ a ∈ range (j + 1), f.coeff a
  have one_p : 0 < 1 - p := sub_pos.mpr hp1
  have odds_nonneg : 0 ≤ odds := div_nonneg hp.le one_p.le
  have hps' (i : Fin n) : 0 ≤ ps i ∧ ps i ≤ 1 := ⟨(hps i).1, ((hps i).2.trans hp1).le⟩
  have hf := bpn univ hps'; have hg i := bpn (univ.erase i) hps'
  have hder : f.derivative = ∑ i, g i * C (ps i) := by
    dsimp [f, distribution, g]; rw [derivative_prod_finset]; simp [bernoulliFactor, derivative_mul]
  have hterm (i : Fin n) : (g i).coeff j * ps i ≤ odds * f.coeff j := by
    have hl : (g i).coeff j * (1 - ps i) ≤ f.coeff j := by
      have hsplit : f = g i * bernoulliFactor (ps i) := (prod_erase_mul _ _ (mem_univ i)).symm
      rw [hsplit, bernoulliFactor, mul_add, coeff_add, coeff_mul_C]
      exact le_add_of_nonneg_right (cmn _ _ (hg i) (fun a => by rw [coeff_C_mul_X]; split <;> linarith [(hps i).1]) j)
    have ho : ps i ≤ odds * (1 - ps i) := by dsimp [odds]; rw [div_mul_eq_mul_div, le_div_iff₀ one_p]; nlinarith [(hps i).2.le]
    calc (g i).coeff j * ps i ≤ (g i).coeff j * (odds * (1 - ps i)) := mul_le_mul_of_nonneg_left ho (hg i j)
      _ = odds * ((g i).coeff j * (1 - ps i)) := by ring
      _ ≤ odds * f.coeff j := mul_le_mul_of_nonneg_left hl odds_nonneg
  have hb : f.coeff (j + 1) * (j + 1 : ℝ) ≤ (n : ℝ) * (odds * f.coeff j) := by
    have hd := congrArg (fun P : ℝ[X] => P.coeff j) hder
    simp only [coeff_derivative, finsetSum_coeff, coeff_mul_C] at hd; rw [hd]
    simpa using sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => hterm i
  have zp : 0 < f.coeff 0 := by
    rw [coeff_zero_eq_eval_zero]; simp only [f, distribution, eval_prod, bernoulliFactor, eval_add, eval_C, eval_mul, eval_X, mul_zero, add_zero]
    exact prod_pos fun i _ => sub_pos.mpr ((hps i).2.trans hp1)
  have lp : 0 < lower := zp.trans_le (single_le_sum (fun a _ => hf a) (mem_range.mpr (succ_pos j)))
  have pl : f.coeff j ≤ lower := single_le_sum (fun a _ => hf a) (mem_range.mpr (lt_succ_self j))
  have lev : (j + 1 : ℝ) = c * ((n : ℝ) * odds) := by rw [cast_succ] at hlevel; rw [hlevel]; dsimp [odds]; ring
  have cn : c ≠ 0 := (zero_lt_one.trans hc).ne'
  change f.coeff (j + 1) / lower ≤ 1 / c
  refine (div_le_iff₀ lp).2 <| le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < j + 1)
  calc f.coeff (j + 1) * (j + 1 : ℝ) ≤ (n : ℝ) * (odds * f.coeff j) := hb
    _ ≤ (n : ℝ) * (odds * lower) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pl odds_nonneg) (cast_nonneg n)
    _ = 1 / c * lower * (j + 1 : ℝ) := by rw [lev]; field_simp
