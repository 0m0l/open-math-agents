import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# A one-bit generator from a permutation with a worst-case hard predicate

This reduces the weak next-bit unpredictability statement `H1` of
`ComplexityTheory.P_ne_NP.R1.H2.R3` to the construction of Blum, Micali and Yao:
stretch a permutation by one predicate bit, `G s = f s ++ [b s]`.

* `H1` (the hardness core): a polynomial-time length-preserving injective map `f`,
  hence a permutation of every set of strings of a fixed length, and a polynomial-time
  predicate `b` such that `b ∘ f⁻¹` is not computable in polynomial time: every
  polynomial-time test errs on some image point `f s`. This is a worst-case statement
  of the kind behind `UP ∩ coUP ⊄ P`.
* `H2`: appending the predicate bit to the permutation output keeps polynomial time.
* `H3`: fixing the second input of a polynomial-time two-input test to `[false]` keeps
  polynomial time.

The proof of `main` is exact probability on finite cubes, with no hardness used.
Since `f` permutes the strings of length `n`, the first `n` bits of `G s` are uniform,
so for every position `i < n` the `i`-th bit is independent of the prefix and the
completion: flipping that single coordinate is an involution of the cube that fixes the
prediction and negates the target bit, so every predictor succeeds with probability
exactly one half there. Only the last position contributes, and there the predictor
receives exactly `(f s, [c])` and must output `b s`. A string `s` on which the
fixed-coin test `fun y => A (y, [false])` errs makes that success probability strictly
below one, so the total advantage at length `s.length` is strictly below one half.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1

open ComplexityTheory Finset
open scoped BigOperators

/-- A polynomial-time length-preserving injection `f` and a polynomial-time predicate `b`
such that every polynomial-time test fails to compute `b ∘ f⁻¹` on some image point. -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (b : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime b ∧ (∀ s, (f s).length = s.length) ∧ Function.Injective f ∧
      ∀ D : List Bool → Bool, IsPolyTime D → ∃ s, D (f s) ≠ b s

/-- Appending the predicate bit to the image keeps polynomial time. -/
def H2 : Prop :=
  ∀ (f : List Bool → List Bool) (b : List Bool → Bool), IsPolyTime f → IsPolyTime b →
    IsPolyTime (fun s => f s ++ [b s])

/-- Fixing the second input of a two-input test to `[false]` keeps polynomial time. -/
def H3 : Prop :=
  ∀ A : List Bool × List Bool → Bool, IsPolyTime A → IsPolyTime (fun y => A (y, [false]))

/-- Changing the bit at position `k` leaves every prefix of length at most `k` unchanged. -/
lemma take_ofFn_update {n : ℕ} (y : Fin n → Bool) (k : Fin n) (v : Bool) {i : ℕ}
    (hi : i ≤ k.val) :
    (List.ofFn (Function.update y k v)).take i = (List.ofFn y).take i := by
  apply List.ext_getElem
  · simp
  · intro j h1 _
    simp only [List.getElem_take, List.getElem_ofFn]
    rw [Function.update_of_ne]
    intro h
    have hj : j = k.val := by rw [← h]
    simp only [List.length_take, List.length_ofFn] at h1
    omega

/-- On a uniform string, the `i`-th bit is independent of the first `i` bits: any guess
computed from the prefix is right with probability exactly one half. -/
lemma guess_half {n i : ℕ} (hi : i < n) (P : List Bool → Bool) :
    (𝔼 y : (Fin n → Bool),
      if P ((List.ofFn y).take i) = (List.ofFn y)[i]?.getD false then (1 : ℚ) else 0) =
      1 / 2 := by
  let k : Fin n := ⟨i, hi⟩
  let σ : (Fin n → Bool) → (Fin n → Bool) := fun y => Function.update y k (!y k)
  have hσ : Function.Involutive σ := by
    intro y
    funext j
    by_cases hj : j = k
    · subst hj
      simp [σ]
    · simp [σ, Function.update_of_ne hj]
  let χ : (Fin n → Bool) → ℚ := fun y =>
    if P ((List.ofFn y).take i) = (List.ofFn y)[i]?.getD false then (1 : ℚ) else 0
  have hbit : ∀ y : Fin n → Bool, (List.ofFn y)[i]?.getD false = y k := by
    intro y
    simp [k, hi]
  have hflip : ∀ y, χ (σ y) = 1 - χ y := by
    intro y
    have h1 : (List.ofFn (σ y)).take i = (List.ofFn y).take i :=
      take_ofFn_update y k _ le_rfl
    have h2 : σ y k = !y k := by simp [σ]
    simp only [χ, h1, hbit, h2]
    cases P ((List.ofFn y).take i) <;> cases y k <;> norm_num
  have hsame : (𝔼 y, χ y) = 𝔼 y, χ (σ y) :=
    (Fintype.expect_bijective σ hσ.bijective (fun y => χ (σ y)) χ (fun _ => rfl)).symm
  simp only [hflip] at hsame
  rw [expect_sub_distrib, Fintype.expect_const] at hsame
  change (𝔼 y, χ y) = 1 / 2
  linarith

/-- A length-preserving injection permutes the strings of every length, so it preserves
uniform averages over them. -/
lemma expect_perm {n : ℕ} (f : List Bool → List Bool)
    (hlen : ∀ s, (f s).length = s.length) (hinj : Function.Injective f) (g : List Bool → ℚ) :
    (𝔼 s : (Fin n → Bool), g (f (List.ofFn s))) = 𝔼 y : (Fin n → Bool), g (List.ofFn y) := by
  let φ : (Fin n → Bool) → (Fin n → Bool) := fun s j => (f (List.ofFn s)).getD j false
  have hφ : ∀ s, List.ofFn (φ s) = f (List.ofFn s) := by
    intro s
    apply List.ext_getElem
    · simp [hlen]
    · intro j _ h2
      simp [φ, List.getElem?_eq_getElem h2]
  have hinjφ : Function.Injective φ := by
    intro s t hst
    apply List.ofFn_injective
    apply hinj
    rw [← hφ, ← hφ, hst]
  exact Fintype.expect_bijective φ (Finite.injective_iff_bijective.mp hinjφ) _ _
    (fun s => by rw [hφ])

/-- At every position `i < n`, inside the permutation output, the advantage vanishes. -/
lemma early_zero (f : List Bool → List Bool) (b : List Bool → Bool)
    (hlen : ∀ s, (f s).length = s.length) (hinj : Function.Injective f)
    (A : List Bool × List Bool → Bool) {n i : ℕ} (hi : i < n) :
    (𝔼 s : (Fin n → Bool),
      ((𝔼 r : (Fin (n - i + 1) → Bool),
        if A ((f (List.ofFn s) ++ [b (List.ofFn s)]).take i, List.ofFn r) =
          (f (List.ofFn s) ++ [b (List.ofFn s)])[i]?.getD false then (1 : ℚ) else 0) -
        1 / 2)) = 0 := by
  rw [expect_sub_distrib, Fintype.expect_const, expect_comm, sub_eq_zero]
  have hl : ∀ s : Fin n → Bool, (f (List.ofFn s)).length = n := by simp [hlen]
  have e1 : ∀ s : Fin n → Bool,
      (f (List.ofFn s) ++ [b (List.ofFn s)]).take i = (f (List.ofFn s)).take i :=
    fun s => List.take_append_of_le_length (by rw [hl]; omega)
  have e2 : ∀ s : Fin n → Bool,
      (f (List.ofFn s) ++ [b (List.ofFn s)])[i]? = (f (List.ofFn s))[i]? :=
    fun s => List.getElem?_append_left (by rw [hl]; exact hi)
  have hr : ∀ r : Fin (n - i + 1) → Bool,
      (𝔼 s : (Fin n → Bool),
        if A ((f (List.ofFn s) ++ [b (List.ofFn s)]).take i, List.ofFn r) =
          (f (List.ofFn s) ++ [b (List.ofFn s)])[i]?.getD false then (1 : ℚ) else 0) =
        1 / 2 := by
    intro r
    simp only [e1, e2]
    rw [expect_perm f hlen hinj
      (fun l => if A (l.take i, List.ofFn r) = l[i]?.getD false then (1 : ℚ) else 0)]
    exact guess_half hi (fun p => A (p, List.ofFn r))
  rw [expect_congr rfl (fun r _ => hr r), Fintype.expect_const]

/-- At the last position the predictor sees `(f s, [c])` and must output `b s`; one error
of the fixed-coin test keeps the success probability strictly below one. -/
lemma last_lt (f : List Bool → List Bool) (b : List Bool → Bool)
    (hlen : ∀ s, (f s).length = s.length) (A : List Bool × List Bool → Bool)
    (s₀ : List Bool) (hs₀ : A (f s₀, [false]) ≠ b s₀) :
    (𝔼 s : (Fin s₀.length → Bool),
      ((𝔼 r : (Fin (s₀.length - s₀.length + 1) → Bool),
        if A ((f (List.ofFn s) ++ [b (List.ofFn s)]).take s₀.length, List.ofFn r) =
          (f (List.ofFn s) ++ [b (List.ofFn s)])[s₀.length]?.getD false then (1 : ℚ) else 0) -
        1 / 2)) < 1 / 2 := by
  rw [expect_sub_distrib, Fintype.expect_const]
  have hlt : (𝔼 s : (Fin s₀.length → Bool),
      𝔼 r : (Fin (s₀.length - s₀.length + 1) → Bool),
        if A ((f (List.ofFn s) ++ [b (List.ofFn s)]).take s₀.length, List.ofFn r) =
          (f (List.ofFn s) ++ [b (List.ofFn s)])[s₀.length]?.getD false then (1 : ℚ) else 0) <
      𝔼 s : (Fin s₀.length → Bool), 𝔼 r : (Fin (s₀.length - s₀.length + 1) → Bool), (1 : ℚ) := by
    apply expect_lt_expect
    · intro s _
      apply expect_le_expect
      intro r _
      split_ifs <;> norm_num
    · refine ⟨s₀.get, mem_univ _, ?_⟩
      apply expect_lt_expect
      · intro r _
        split_ifs <;> norm_num
      · refine ⟨fun _ => false, mem_univ _, ?_⟩
        have hl : (f s₀).length = s₀.length := hlen s₀
        have e1 : (f s₀ ++ [b s₀]).take s₀.length = f s₀ := List.take_left' hl
        have e2 : (f s₀ ++ [b s₀])[s₀.length]? = some (b s₀) := by
          rw [← hl]
          exact List.getElem?_concat_length
        have e3 : List.ofFn (fun _ : Fin (s₀.length - s₀.length + 1) => false) = [false] := by
          simp
        rw [List.ofFn_get, e1, e2, e3]
        simp [hs₀]
  simp only [Fintype.expect_const] at hlt
  linarith

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3.H1 := by
  rintro ⟨f, b, hf, hb, hlen, hinj, hard⟩ happ hfix
  refine ⟨fun s => f s ++ [b s], happ f b hf hb, fun s => by simp [hlen], fun A hA => ?_⟩
  obtain ⟨s₀, hs₀⟩ := hard _ (hfix A hA)
  refine ⟨s₀.length, ?_⟩
  dsimp only
  rw [expect_sum_comm, sum_range_succ,
    sum_eq_zero (fun i hi => early_zero f b hlen hinj A (mem_range.mp hi)), zero_add]
  exact last_lt f b hlen A s₀ hs₀

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R1
