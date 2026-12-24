import OMAStatements.S_opg_exponential_algorithms_for_knapsack

/-!
# Reduction R1 for `opg-exponential-algorithms-for-knapsack`

Sign-symmetry reduction for the $O^*(2^{\lceil n/3 \rceil})$ word-RAM Subset-Sum problem.

We decompose the problem into two components:
1. `H1` (RAM Sign-Normalization Compiler): any word-RAM program `P` can be wrapped into a
   program `Q` that checks the sign of `target` and, when `target < 0`, negates `target` and
   all `items` in-place in linear time $A n + B$ before executing a relocated copy of `P`.
2. `H2` (Nonnegative-Target Subset-Sum): the open $O^*(2^{\lceil n/3 \rceil})$ Subset-Sum
   conjecture restricted to instances with `0 ≤ target`.

In `main`, we prove that sign-negation preserves `inputBits`, `wordWidth`, and Subset-Sum
solvability, and that the linear-time preprocessing overhead $A n + B$ is absorbed into the
polynomial factor $\mathrm{inputBits}^{\max(e, 1)}$.
-/

namespace OMA.R_opg_exponential_algorithms_for_knapsack_R1

open scoped BigOperators
open OMA.S_opg_exponential_algorithms_for_knapsack

private lemma integerBits_neg (z : ℤ) : integerBits (-z) = integerBits z := by
  simp [integerBits]

private lemma inputBits_map_neg (items : List ℤ) (target : ℤ) :
    inputBits (items.map (-·)) (-target) = inputBits items target := by
  simp [inputBits, List.map_map, Function.comp_def, integerBits_neg]

private lemma wordWidth_map_neg (items : List ℤ) (target : ℤ) :
    wordWidth (items.map (-·)) (-target) = wordWidth items target := by
  simp [wordWidth, List.map_map, Function.comp_def, integerBits_neg]

private lemma two_mul_length_add_three_le_inputBits (items : List ℤ) (target : ℤ) :
    2 * items.length + 3 ≤ inputBits items target := by
  induction items with
  | nil =>
    simp [inputBits, integerBits]
    omega
  | cons a tl ih =>
    simp only [inputBits, List.length_cons, List.map_cons, List.sum_cons, integerBits] at ih ⊢
    omega

private lemma length_add_four_le_wordWidth (items : List ℤ) (target : ℤ) :
    items.length + 4 ≤ wordWidth items target := by
  simp only [wordWidth]
  omega

private lemma subset_sum_map_neg_iff (items : List ℤ) (target : ℤ) :
    (∃ selected : Finset (Fin (items.map (-·)).length),
        ∑ i ∈ selected, (items.map (-·)).get i = -target) ↔
    (∃ selected : Finset (Fin items.length),
        ∑ i ∈ selected, items.get i = target) := by
  let e : Fin (items.map (-·)).length ≃ Fin items.length := finCongr (List.length_map _)
  constructor
  · rintro ⟨selected, hsum⟩
    refine ⟨selected.map e.toEmbedding, ?_⟩
    rw [Finset.sum_map]
    have hneg : ∑ i ∈ selected, -items.get (e i) = -target := by
      simpa [e, List.get_eq_getElem, List.getElem_map] using hsum
    rw [Finset.sum_neg_distrib] at hneg
    exact neg_inj.mp hneg
  · rintro ⟨selected, hsum⟩
    refine ⟨selected.map e.symm.toEmbedding, ?_⟩
    rw [Finset.sum_map]
    have hval : ∑ i ∈ selected, (items.map (-·)).get (e.symm.toEmbedding i) =
        ∑ i ∈ selected, -items.get i := by
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [e, List.get_eq_getElem, List.getElem_map]
    rw [hval, Finset.sum_neg_distrib, hsum]

private lemma subset_sum_ite_iff (items : List ℤ) (target : ℤ) :
    (∃ selected : Finset (Fin (if target < 0 then items.map (-·) else items).length),
        ∑ i ∈ selected, (if target < 0 then items.map (-·) else items).get i =
          if target < 0 then -target else target) ↔
    (∃ selected : Finset (Fin items.length),
        ∑ i ∈ selected, items.get i = target) := by
  have aux : ∀ (L : List ℤ) (t : ℤ),
      L = (if target < 0 then items.map (-·) else items) →
      t = (if target < 0 then -target else target) →
      ((∃ selected : Finset (Fin L.length), ∑ i ∈ selected, L.get i = t) ↔
       (∃ selected : Finset (Fin items.length), ∑ i ∈ selected, items.get i = target)) := by
    intro L t hL ht
    by_cases h : target < 0
    · rw [if_pos h] at hL ht
      subst hL; subst ht
      exact subset_sum_map_neg_iff items target
    · rw [if_neg h] at hL ht
      subst hL; subst ht
      rfl
  exact aux _ _ rfl rfl

/-- Any word-RAM program `P` can be compiled into a wrapper program `Q` that normalizes
negative targets by negating `target` and all `items` in linear time `A * items.length + B`,
and thereafter reproduces the exact answer trace of `P` on the sign-normalized instance. -/
def H1 : Prop :=
  ∀ (P : List Instruction),
    ∃ (Q : List Instruction) (A B : ℕ),
      ∀ (items : List ℤ) (target : ℤ) (width : ℕ),
        items.length + 4 ≤ width →
        ∃ t₀ : ℕ, t₀ ≤ A * items.length + B ∧
          ∀ t : ℕ,
            ((step Q width)^[t₀ + t] (initial items target)).answer =
              ((step P width)^[t]
                (initial (if target < 0 then items.map (-·) else items)
                         (if target < 0 then -target else target))).answer

/-- The open `O*(2^((n+2)/3))` word-RAM Subset-Sum problem restricted to nonnegative targets. -/
def H2 : Prop :=
  ∃ (program : List Instruction) (C K exponent : ℕ), 0 < C ∧ 0 < K ∧
    ∀ (items : List ℤ) (target : ℤ), 0 ≤ target →
      ∃ (t : ℕ) (answer : Bool),
        t ≤ C * (inputBits items target) ^ exponent * 2 ^ ((items.length + 2) / 3) ∧
        ((step program (K * wordWidth items target))^[t] (initial items target)).answer =
          some answer ∧
        (answer = true ↔
          ∃ selected : Finset (Fin items.length), ∑ i ∈ selected, items.get i = target)

theorem main : H1 → H2 → type_of% @OMA.S_opg_exponential_algorithms_for_knapsack.main := by
  intro h1 h2
  obtain ⟨P, C, K, exponent, hC, hK, hP⟩ := h2
  obtain ⟨Q, A, B, hQ⟩ := h1 P
  refine ⟨Q, C + A + B, K, max exponent 1, by omega, hK, ?_⟩
  intro items target
  let items' : List ℤ := if target < 0 then items.map (-·) else items
  let target' : ℤ := if target < 0 then -target else target
  have htarget' : 0 ≤ target' := by
    dsimp [target']
    split_ifs <;> omega
  have hlen' : items'.length = items.length := by
    dsimp [items']
    split_ifs <;> simp
  have hbits' : inputBits items' target' = inputBits items target := by
    dsimp [items', target']
    split_ifs
    · exact inputBits_map_neg items target
    · rfl
  have hwidth' : wordWidth items' target' = wordWidth items target := by
    dsimp [items', target']
    split_ifs
    · exact wordWidth_map_neg items target
    · rfl
  have hwidth_le : items.length + 4 ≤ K * wordWidth items target := by
    calc
      items.length + 4 ≤ wordWidth items target := length_add_four_le_wordWidth items target
      _ = 1 * wordWidth items target := (one_mul _).symm
      _ ≤ K * wordWidth items target := Nat.mul_le_mul_right _ hK
  obtain ⟨t₀, ht₀, hsim⟩ := hQ items target (K * wordWidth items target) hwidth_le
  obtain ⟨t, answer, ht, hans, hiff⟩ := hP items' target' htarget'
  refine ⟨t₀ + t, answer, ?_, ?_, ?_⟩
  · have hbits_ge : 2 * items.length + 3 ≤ inputBits items target :=
      two_mul_length_add_three_le_inputBits items target
    have hbits_pos : 1 ≤ inputBits items target := by omega
    have hlen_le_bits : items.length ≤ inputBits items target := by omega
    have hpow_ge_one : 1 ≤ 2 ^ ((items.length + 2) / 3) := Nat.one_le_two_pow
    have hpow_ge_bits : inputBits items target ≤ (inputBits items target) ^ max exponent 1 := by
      calc
        inputBits items target = (inputBits items target) ^ 1 := (pow_one _).symm
        _ ≤ (inputBits items target) ^ max exponent 1 :=
          Nat.pow_le_pow_right hbits_pos (le_max_right _ _)
    have hpow_exp :
        (inputBits items target) ^ exponent ≤ (inputBits items target) ^ max exponent 1 :=
      Nat.pow_le_pow_right hbits_pos (le_max_left _ _)
    have ht₀_bound :
        t₀ ≤ (A + B) * (inputBits items target) ^ max exponent 1 *
          2 ^ ((items.length + 2) / 3) := by
      calc
        t₀ ≤ A * items.length + B := ht₀
        _ ≤ A * inputBits items target + B * inputBits items target := by
          exact Nat.add_le_add (Nat.mul_le_mul_left A hlen_le_bits)
            (Nat.le_mul_of_pos_right B hbits_pos)
        _ = (A + B) * inputBits items target := (Nat.add_mul A B _).symm
        _ ≤ (A + B) * (inputBits items target) ^ max exponent 1 :=
          Nat.mul_le_mul_left _ hpow_ge_bits
        _ = (A + B) * (inputBits items target) ^ max exponent 1 * 1 := (mul_one _).symm
        _ ≤ (A + B) * (inputBits items target) ^ max exponent 1 *
              2 ^ ((items.length + 2) / 3) :=
          Nat.mul_le_mul_left _ hpow_ge_one
    have ht_bound :
        t ≤ C * (inputBits items target) ^ max exponent 1 *
          2 ^ ((items.length + 2) / 3) := by
      rw [hbits', hlen'] at ht
      exact le_trans ht (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hpow_exp))
    calc
      t₀ + t ≤ (A + B) * (inputBits items target) ^ max exponent 1 *
                  2 ^ ((items.length + 2) / 3) +
                C * (inputBits items target) ^ max exponent 1 *
                  2 ^ ((items.length + 2) / 3) := Nat.add_le_add ht₀_bound ht_bound
      _ = (C + A + B) * (inputBits items target) ^ max exponent 1 *
            2 ^ ((items.length + 2) / 3) := by ring
  · rw [hsim t]
    simpa [items', target', hwidth'] using hans
  · exact hiff.trans (subset_sum_ite_iff items target)

end OMA.R_opg_exponential_algorithms_for_knapsack_R1
