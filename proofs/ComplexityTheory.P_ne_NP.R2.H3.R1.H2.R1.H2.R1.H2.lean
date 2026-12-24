import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1

/-!
# Proof of `ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R1.H2.R1.H2`

Any evaluator `eval : List Bool × List Bool → Bool` with description length at most `L`
(where `L + 2 ≤ 2 ^ n`) can cover at most `2 ^ (L + 1) - 1 ≤ 2 ^ (2 ^ n) / 2` truth tables
of length `2 ^ n`. Therefore the uniform expectation of `p (List.ofFn x)` over
`x : Fin (2 ^ n) → Bool` is at most `1 / 2`.
-/

namespace ShortCodeCounting

open Finset
open scoped BigOperators

private def toBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, j => toBits n (j / 2) ++ [decide (j % 2 = 1)]

private lemma length_toBits (n j : ℕ) : (toBits n j).length = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp [toBits, ih]

private lemma foldl_toBits (n j : ℕ) (hj : j < 2 ^ n) :
    (toBits n j).foldl (fun a b => 2 * a + cond b 1 0) 0 = j := by
  induction n generalizing j with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hj
    subst hj
    rfl
  | succ n ih =>
    have hj2 : j / 2 < 2 ^ n := by
      rw [pow_succ'] at hj
      omega
    simp only [toBits, List.foldl_append, ih (j / 2) hj2, List.foldl_cons, List.foldl_nil]
    by_cases h : j % 2 = 1
    · simp only [h, decide_true, Bool.cond_true]
      omega
    · simp only [h, decide_false, Bool.cond_false]
      omega

private lemma sum_two_pow_range (m : ℕ) :
    (∑ k ∈ Finset.range m, 2 ^ k) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

end ShortCodeCounting

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro eval n L p hL hcov
  let Code := Σ k : Fin (L + 1), Fin k.val → Bool
  let decode : Code → (Fin (2 ^ n) → Bool) := fun ⟨_, c⟩ j =>
    eval (List.ofFn c, ShortCodeCounting.toBits n j.val)
  let S : Finset (Fin (2 ^ n) → Bool) :=
    Finset.univ.filter (fun x => p (List.ofFn x) = true)
  have hsub : S ⊆ Finset.univ.image decode := by
    intro x hx
    have hpx : p (List.ofFn x) = true := (Finset.mem_filter.mp hx).2
    obtain ⟨code, hlen, heval⟩ := hcov (List.ofFn x) (List.length_ofFn) hpx
    refine Finset.mem_image.mpr ⟨⟨⟨code.length, Nat.lt_succ_of_le hlen⟩, fun i => code[i.val]⟩,
      Finset.mem_univ _, ?_⟩
    funext j
    dsimp only [decode]
    have hofFn : List.ofFn (fun i : Fin code.length => code[i.val]) = code :=
      List.ofFn_get code
    rw [hofFn, heval (ShortCodeCounting.toBits n j.val) (ShortCodeCounting.length_toBits n j.val),
      ShortCodeCounting.foldl_toBits n j.val j.isLt]
    simp [List.getElem?_eq_getElem, j.isLt]
  have hcard_code : Fintype.card Code < 2 ^ (L + 1) := by
    have h1 : Fintype.card Code = ∑ k : Fin (L + 1), 2 ^ k.val := by
      simp [Code, Fintype.card_sigma, Fintype.card_fun]
    have h2 : (∑ k : Fin (L + 1), 2 ^ k.val) = ∑ k ∈ Finset.range (L + 1), 2 ^ k :=
      Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) (L + 1)
    have h3 := ShortCodeCounting.sum_two_pow_range (L + 1)
    omega
  have hS_le : S.card ≤ Fintype.card Code := by
    calc S.card
        ≤ (Finset.univ.image decode).card := Finset.card_le_card hsub
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = Fintype.card Code := Finset.card_univ
  have h2S : 2 * S.card ≤ 2 ^ (2 ^ n) := by
    have hpow : 2 ^ (L + 2) ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by norm_num) hL
    have h2pow : 2 * 2 ^ (L + 1) = 2 ^ (L + 2) := by
      rw [← pow_succ']
    omega
  have hcard_dom : Fintype.card (Fin (2 ^ n) → Bool) = 2 ^ (2 ^ n) := by
    simp [Fintype.card_fun]
  have hexp :
      (Finset.univ.expect fun x : Fin (2 ^ n) → Bool => if p (List.ofFn x) = true then (1 : ℚ) else 0) =
        (S.card : ℚ) / (2 ^ (2 ^ n) : ℚ) := by
    rw [Finset.expect_eq_sum_div_card]
    simp [S, Finset.sum_boole, hcard_dom]
  change (Finset.univ.expect fun x : Fin (2 ^ n) → Bool => if p (List.ofFn x) = true then (1 : ℚ) else 0) ≤ 1 / 2
  rw [hexp]
  have hpos : (0 : ℚ) < (2 ^ (2 ^ n) : ℚ) := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℚ) < 2)]
  have h2Sq : (2 : ℚ) * (S.card : ℚ) ≤ (2 ^ (2 ^ n) : ℚ) := by
    exact_mod_cast h2S
  linarith
