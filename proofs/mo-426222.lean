import OMAStatements.S_mo_426222
import Mathlib

namespace OMA.P_mo_426222

open OMA.S_mo_426222

private lemma excess_eq_three_prod (d : List ℕ) (hd : d ≠ []) (hge : ∀ x ∈ d, 2 ≤ x)
    (hsum : d.sum = d.length + 3) : d.prod ∈ ({4, 6, 8} : Finset ℕ) := by
  have hge_len : ∀ t : List ℕ, (∀ x ∈ t, 2 ≤ x) → 2 * t.length ≤ t.sum := by
    intro t ht
    induction t with
    | nil => simp
    | cons a s ih =>
      simp only [List.length_cons, List.sum_cons]
      have ha : 2 ≤ a := ht a (List.mem_cons_self ..)
      have hs := ih (fun x hx => ht x (List.mem_cons_of_mem a hx))
      omega
  have hlen : d.length ≤ 3 := by
    have := hge_len d hge; omega
  match d with
  | [] => exact absurd rfl hd
  | [a] =>
    simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hsum
    have : a = 4 := by omega
    subst this; decide
  | [a, b] =>
    simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hsum
    have ha : 2 ≤ a := hge a (by simp)
    have hb : 2 ≤ b := hge b (by simp)
    have hcases : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  | [a, b, c] =>
    simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hsum
    have ha : 2 ≤ a := hge a (by simp)
    have hb : 2 ≤ b := hge b (by simp)
    have hc : 2 ≤ c := hge c (by simp)
    have : a = 2 ∧ b = 2 ∧ c = 2 := by omega
    rcases this with ⟨rfl, rfl, rfl⟩; decide
  | a :: b :: c :: e :: t =>
    simp only [List.length_cons] at hlen; omega

private lemma squarefree_int_of_bound (k : ℤ) (hk : 0 < k)
    (h : ∀ n : ℤ, 2 ≤ n → n * n ≤ k → ¬ (n * n ∣ k)) : Squarefree k := by
  intro x hx
  set n : ℤ := |x|
  have hnn : n * n = x * x := by
    dsimp [n]
    rw [abs_mul_abs_self]
  have hdvd : n * n ∣ k := hnn ▸ hx
  have hle : n * n ≤ k := Int.le_of_dvd hk hdvd
  have hn0 : 0 ≤ n := abs_nonneg x
  by_cases h2 : 2 ≤ n
  · exact (h n h2 hle hdvd).elim
  · have hn_eq : n = 0 ∨ n = 1 := by omega
    rcases hn_eq with h0 | h1
    · have : x = 0 := abs_eq_zero.mp h0
      subst this
      simp at hx
      omega
    · have : x = 1 ∨ x = -1 := abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h1
      exact Int.isUnit_iff.mpr this

end OMA.P_mo_426222

open OMA.P_mo_426222 OMA.S_mo_426222 in
theorem OMA.solution : type_of% @OMA.S_mo_426222.main := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, by norm_num [weightedHypDeg]⟩
  · exact excess_eq_three_prod
  · intro P _ B h k heven hBh hsf n D hn
    rw [hn, map_zsmul] at hBh
    simp only [AddMonoidHom.smul_apply, map_zsmul, smul_eq_mul] at hBh
    obtain ⟨m, hm⟩ := heven D
    rw [hm] at hBh
    have hdvd : n * n ∣ k := ⟨m, by linarith⟩
    have hunit : IsUnit n := hsf n hdvd
    exact Int.isUnit_iff.mp hunit
  · intro P _ B h C h1 n D hn
    rw [hn, map_zsmul] at h1
    simp only [AddMonoidHom.smul_apply, smul_eq_mul] at h1
    exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one (B D C) h1)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
    · exact (by norm_num : Prime (2 : ℤ)).squarefree
    · exact (by norm_num : Prime (3 : ℤ)).squarefree
    · exact (by norm_num : Prime (5 : ℤ)).squarefree
    · refine squarefree_int_of_bound 6 (by norm_num) (fun n h2 hle => ?_)
      have : n = 2 := by nlinarith
      subst this; norm_num
    · exact (by norm_num : Prime (7 : ℤ)).squarefree
    · refine squarefree_int_of_bound 10 (by norm_num) (fun n h2 hle => ?_)
      have hle' : n ≤ 3 := by nlinarith
      interval_cases n <;> norm_num
    · exact (by norm_num : Prime (11 : ℤ)).squarefree
