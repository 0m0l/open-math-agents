import OMAStatements.S_mo_148816
import Mathlib

open OMA.S_mo_148816

private lemma shift {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (x : ZMod p) : (∑ y, f (x-y)) = ∑ y, f y := (Equiv.subLeft x).sum_comp f

private lemma oneStep {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) : lawSum μ 1 = μ := by
  funext x
  classical
  simp [lawSum, conv, Pi.single_apply, ite_mul]

private lemma bound {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) (hm : ∑ x, μ x = 1) (n : ℕ) :
    (∑ x, lawSum μ (n+1) x) = 1 ∧ (∑ x, |lawSum μ (n+1) x - unif p x|) ≤ (∑ x, |μ x - unif p x|)^(n+1) := by
  induction n with
  | zero => simp [oneStep, hm]
  | succ n ih =>
    let f := lawSum μ (n+1)
    have hf : ∑ y, f y = 1 := ih.1
    change (∑ x, conv f μ x) = 1 ∧ _
    constructor
    · simp only [conv]; rw [Finset.sum_comm]; simp [← Finset.mul_sum, show ∀ y, (∑ x, μ (x-y)) = 1 from fun y => by simpa [sub_eq_add_neg] using (Equiv.sum_comp (Equiv.addRight (-y)) μ).trans hm, hf]
    · have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
      have he (x : ZMod p) : conv f μ x - unif p x = ∑ y, (f y - 1/p) * (μ (x-y) - 1/p) := by
        simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, shift, hm, hf, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, conv, unif]
        field_simp; ring
      change (∑ x, |conv f μ x - unif p x|) ≤ _
      simp_rw [he]
      calc
        _ ≤ ∑ x, ∑ y, |(f y - 1/p) * (μ (x-y) - 1/p)| := Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
        _ = (∑ y, |f y - unif p y|) * (∑ y, |μ y - unif p y|) := by
          rw [Finset.sum_comm, Finset.sum_mul]; simp only [abs_mul, ← Finset.mul_sum, unif]; congr 1; ext y; congr 1; simpa [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-y)) (fun z => |μ z - 1/p|)
        _ ≤ _ := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih.2 (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_148816.main := by
  constructor
  · intro p _ μ _ hm n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [tv, show ∀ a : ℝ, 2 * (a/2) = a by intro a; ring]
    have h := (bound μ hm k).2
    exact div_le_div_of_nonneg_right h (by norm_num)
  · intro d hd hu
    let μ : ZMod 2 → ℝ := fun x => if x=0 then 1/2+d else 1/2-d
    have hs (f : ZMod 2 → ℝ) : (∑ x, f x) = f 0 + f 1 := by
      classical
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
      simp [add_comm]
    have h (n : ℕ) : lawSum μ n 0 = (1+(2*d)^n)/2 ∧ lawSum μ n 1 = (1-(2*d)^n)/2 := by
      induction n with
      | zero => norm_num [lawSum, Pi.single_apply]
      | succ n ih => simp only [lawSum, conv, hs, ih.1, ih.2]; norm_num [μ, pow_succ] <;> constructor <;> ring
    refine ⟨μ, fun x => by dsimp [μ]; split <;> linarith, by norm_num [hs, μ], ?_, ?_⟩
    · simp [tv, hs, μ, unif, abs_of_nonneg hd]
    · intro n
      have hn : 0 ≤ (2*d)^n := by positivity
      simp only [tv, hs, (h n).1, (h n).2, unif, Nat.cast_ofNat]; rw [show (1+(2*d)^n)/2-1/2 = (2*d)^n/2 by ring, show (1-(2*d)^n)/2-1/2 = -((2*d)^n/2) by ring, abs_neg, abs_of_nonneg (by positivity)]; ring
