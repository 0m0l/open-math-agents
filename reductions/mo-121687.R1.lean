import OMAStatements.S_mo_121687

/-!
# Rounding the product exponents in Delanoy's coefficient conjecture

Choose the first summand in the factors indexed by a proper subset S. The resulting monomial
has a common exponent b = 2(n - 1 - |S|) and an extra 2n at each index of S.
Choosing every first summand gives the same monomial as choosing none.

Write b = nq + r. H1 is the rectangular Muirhead comparison that bounds the common
remainder by the average over r-subsets. The rounded product then has degree 2n - 2 in
the ordered inputs A_i = x_i^n. H2 compares this smaller polynomial with the ordinary
power of their arithmetic mean. In dimension three the rounded right side at A = (0, 1, 1)
is 5/24, exceeding the left side 16/81. The proof therefore expands the original polynomial
directly in that dimension.

Ewan Delanoy posed the original question at https://mathoverflow.net/questions/121687.
The desk note by @MMexicann describes the two possible exponent levels of a product term.
H1 uses the exponent comparison from R. F. Muirhead's symmetric-mean inequality.
See https://doi.org/10.1017/S001309150003460X.
-/

namespace OMA.R_mo_121687_R1
open MvPolynomial
open scoped BigOperators

/-- Round the equal exponents r to n on a uniformly chosen r-subset. -/
def H1 : Prop :=
  ∀ (n r : ℕ), 4 ≤ n → r < n →
    let x : Fin n → MvPolynomial (Fin n) ℚ :=
      fun k => ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), X i
    ∀ m, ((∏ i, x i)^r).coeff m ≤
      (C (1 / (n.choose r : ℚ)) *
        ∑ T ∈ Finset.univ.powersetCard r, ∏ i ∈ T, (x i)^n).coeff m

/-- The degree-(2n-2) coefficient comparison on a coefficientwise increasing chain. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ A : Fin n → MvPolynomial (Fin n) ℚ,
    (∀ i m, 0 ≤ (A i).coeff m) →
    (∀ i j, i ≤ j → ∀ m, (A i).coeff m ≤ (A j).coeff m) →
    let rounded := fun S : Finset (Fin n) =>
      let U : Finset (Fin n) := if S = Finset.univ then ∅ else S
      let b := 2 * (n - 1 - U.card)
      (∏ i ∈ U, A i)^2 * (∏ i, A i)^(b/n) *
        (C (1 / (n.choose (b%n) : ℚ)) *
          ∑ T ∈ Finset.univ.powersetCard (b%n), ∏ i ∈ T, A i)
    ∀ m, (C ((1/2 : ℚ)^n) * ∑ S, rounded S).coeff m ≤
      ((C (1/(n : ℚ)) * ∑ i, A i)^(2*n-2)).coeff m

section CoefficientCalculations

private theorem component {R : Type*} [CommMonoid R] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → R) (S : Finset (Fin n)) :
    let U : Finset (Fin n) := if S = Finset.univ then ∅ else S
    (∏ i ∈ S, x i^(2*n-2)) * (∏ i ∈ Sᶜ, (∏ j ∈ Finset.univ.erase i, x j)^2) =
      (∏ i ∈ U, x i^n)^2 * (∏ i, x i)^(2*(n-1-U.card)) := by
  classical
  dsimp only
  by_cases hall : S = Finset.univ
  · subst S
    simp only [Finset.compl_univ, Finset.prod_empty, mul_one, if_true, Finset.card_empty,
      tsub_zero, one_pow, one_mul, Finset.prod_pow]
    congr 1
    omega
  rw [if_neg hall]
  have hs : S.card < n := by
    simpa using Finset.card_lt_card (ssubset_of_subset_of_ne (Finset.subset_univ _) hall)
  have hex (i : Fin n) :
      (∏ j ∈ Finset.univ.erase i, x j)^2 = ∏ j, if j ≠ i then x j^2 else 1 := by
    rw [← Finset.prod_pow, ← Finset.prod_filter]
    congr 1
    ext j
    simp
  simp_rw [hex]
  rw [Finset.prod_comm (s := Sᶜ)]
  have inner (j : Fin n) :
      (∏ i ∈ Sᶜ, if j ≠ i then x j^2 else 1) = x j ^ (2 * (Sᶜ.erase j).card) := by
    rw [← Finset.prod_filter, Finset.prod_const, ← pow_mul]
    have hf : Sᶜ.filter (fun i => j ≠ i) = Sᶜ.erase j := by
      ext i
      simp [ne_comm, and_comm]
    rw [hf]
  simp_rw [inner]
  have prod_on (T : Finset (Fin n)) (f : Fin n → R) :
      (∏ j ∈ T, f j) = ∏ j, if j ∈ T then f j else 1 := by
    rw [← Finset.prod_filter]; simp
  rw [prod_on S (fun i => x i ^ (2*n-2)), prod_on S (fun i => x i^n),
    ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · have hc : i ∉ Sᶜ := by simpa
    simp only [hi, if_true, Finset.erase_eq_of_notMem hc, Finset.card_compl, Fintype.card_fin,
      ← pow_mul, ← pow_add]
    congr 1
    omega
  · have hc : i ∈ Sᶜ := by simpa
    simp only [hi, if_false, one_pow, one_mul, Finset.card_erase_of_mem hc, Finset.card_compl,
      Fintype.card_fin]
    congr 1
    omega

private theorem with_coeff_order {σ : Type*} {target : Prop}
    (work : ∀ [PartialOrder (MvPolynomial σ ℚ)] [IsOrderedRing (MvPolynomial σ ℚ)],
      (∀ p q : MvPolynomial σ ℚ, p ≤ q ↔ ∀ d, p.coeff d ≤ q.coeff d) → target) : target := by
  classical
  let _ : PartialOrder (MvPolynomial σ ℚ) :=
    PartialOrder.lift (fun p d => p.coeff d) (fun _ _ h => MvPolynomial.ext _ _ (congrFun h))
  have hmul {a b c : MvPolynomial σ ℚ} (ha : 0 ≤ a) (h : b ≤ c) : a*b ≤ a*c := by
    intro d
    simp only [coeff_mul]
    apply Finset.sum_le_sum
    intro e _
    refine mul_le_mul_of_nonneg_left (h e.2) ?_
    simpa only [coeff_zero] using ha e.1
  let _ : IsOrderedRing (MvPolynomial σ ℚ) := {
    add_le_add_left := fun a b h c => by
      intro d
      simpa only [coeff_add] using add_le_add_left (h d) (c.coeff d)
    zero_le_one := by intro d; simp only [coeff_zero, coeff_one]; split <;> norm_num
    mul_le_mul_of_nonneg_left := fun {_} h {_ _} hab => hmul h hab
    mul_le_mul_of_nonneg_right := fun {c} h {a b} hab => by simpa only [mul_comm c] using hmul h hab }
  exact work (fun _ _ => Iff.rfl)

set_option maxHeartbeats 4000000 in
private theorem three_numerator {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (a b c : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ 8*(a^3 + (a+b)^3 + (a+b+c)^3)^4 -
      81*((a^4 + ((a+b)*(a+b+c))^2) * ((a+b)^4 + (a*(a+b+c))^2) *
        ((a+b+c)^4 + (a*(a+b))^2)) := by
  ring_nf
  repeat' apply add_nonneg
  all_goals repeat' apply mul_nonneg
  all_goals first
    | assumption
    | exact pow_nonneg ha _
    | exact pow_nonneg hb _
    | exact pow_nonneg hc _
    | exact Nat.ofNat_nonneg _

set_option maxHeartbeats 4000000 in
private theorem three_nonneg
    (m : Fin 3 →₀ ℕ) :
    let x : Fin 3 → MvPolynomial (Fin 3) ℚ :=
      fun k => ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), X i
    0 ≤ ((C (1/3 : ℚ) * ∑ i, x i^3)^4 -
      ∏ i, C (1/2 : ℚ) * (x i^4 + (∏ j ∈ Finset.univ.erase i, x j)^2)).coeff m := by
  classical
  apply with_coeff_order (σ := Fin 3)
  intro _ _ cmp
  let P := MvPolynomial (Fin 3) ℚ
  have hX (i : Fin 3) : (0 : P) ≤ X i := by
    apply (cmp _ _).2
    intro d
    simp only [coeff_zero, coeff_X]
    split <;> norm_num
  let a : P := X (0 : Fin 3)
  let b : P := X (1 : Fin 3)
  let c : P := X (2 : Fin 3)
  have ha : 0 ≤ a := hX 0
  have hb : 0 ≤ b := hX 1
  have hc : 0 ≤ c := hX 2
  let L := a^3 + (a+b)^3 + (a+b+c)^3
  let R := (a^4 + ((a+b)*(a+b+c))^2) *
    ((a+b)^4 + (a*(a+b+c))^2) * ((a+b+c)^4 + (a*(a+b))^2)
  have hnum : (0 : P) ≤ 8*L^4 - 81*R := three_numerator a b c ha hb hc
  have hrat : (0 : P) ≤ C (1/648 : ℚ) := by
    apply (cmp _ _).2
    intro d
    simp only [coeff_zero, coeff_C]
    split <;> norm_num
  have hscaled := mul_nonneg hrat hnum
  have hpoly : C (1/648 : ℚ) * (8*L^4 - 81*R) =
      (C (1/3 : ℚ)*L)^4 - C (1/2 : ℚ)^3 * R := by
    have h8 : (8 : P) = C (8 : ℚ) := (map_ofNat MvPolynomial.C 8).symm
    have h81 : (81 : P) = C (81 : ℚ) := (map_ofNat MvPolynomial.C 81).symm
    rw [h8, h81, mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_pow,
      ← map_pow, ← map_pow]
    norm_num
  rw [hpoly] at hscaled
  dsimp only
  have low0 : Finset.univ.filter (fun i : Fin 3 => i ≤ 0) = {0} := by decide
  have low1 : Finset.univ.filter (fun i : Fin 3 => i ≤ 1) = {0,1} := by decide
  have low2 : Finset.univ.filter (fun i : Fin 3 => i ≤ 2) = {0,1,2} := by decide
  have e0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1,2} := by decide
  have e1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0,2} := by decide
  have e2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0,1} := by decide
  have h10 : (0 : Fin 3) ≠ 1 := by decide
  have h20 : (0 : Fin 3) ≠ 2 := by decide
  have h21 : (1 : Fin 3) ≠ 2 := by decide
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, e0, e1, e2, low0, low1, low2,
    Finset.sum_insert, Finset.prod_insert, Finset.sum_singleton, Finset.prod_singleton,
    Finset.mem_insert, Finset.mem_singleton, h10, h20, h21, or_self, not_false_eq_true, ← add_assoc]
  simpa only [coeff_zero] using (cmp _ _).1 hscaled m

end CoefficientCalculations

theorem main : H1 → H2 → type_of% @OMA.S_mo_121687.main := by
  classical
  intro hround hmean n hn
  by_cases hthree : n = 3
  · subst n
    dsimp only
    intro m
    exact three_nonneg m
  have hn4 : 4 ≤ n := by omega
  apply with_coeff_order (σ := Fin n)
  intro _ _ cmp
  let x (k : Fin n) : MvPolynomial (Fin n) ℚ :=
    ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), X i
  let A (k : Fin n) := x k^n
  have hX (i : Fin n) : (0 : MvPolynomial (Fin n) ℚ) ≤ X i := by
    apply (cmp _ _).2
    intro m
    simp only [coeff_zero, coeff_X]
    split <;> norm_num
  have hx (i : Fin n) : 0 ≤ x i := Finset.sum_nonneg fun a _ => hX a
  have hmono : Monotone x := by
    intro i j hij
    dsimp only [x]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hij⟩
    · exact fun a _ _ => hX a
  have ha (i : Fin n) : 0 ≤ A i := pow_nonneg (hx i) _
  have haord : Monotone A := fun i _ hij => pow_le_pow_left₀ (hx i) (hmono hij) _
  let rounded := fun S : Finset (Fin n) =>
    let U : Finset (Fin n) := if S = Finset.univ then ∅ else S
    let b := 2 * (n - 1 - U.card)
    (∏ i ∈ U, A i)^2 * (∏ i, A i)^(b/n) *
      (C (1 / (n.choose (b%n) : ℚ)) *
        ∑ T ∈ Finset.univ.powersetCard (b%n), ∏ i ∈ T, A i)
  have step (S : Finset (Fin n)) :
      (∏ i ∈ S, x i^(2*n-2)) * (∏ i ∈ Sᶜ, (∏ j ∈ Finset.univ.erase i, x j)^2) ≤
        rounded S := by
    rw [component (by omega : 1 ≤ n) x S]
    let U : Finset (Fin n) := if S = Finset.univ then ∅ else S
    let b := 2*(n-1-U.card)
    change (∏ i ∈ U, A i)^2 * (∏ i, x i)^b ≤
      (∏ i ∈ U, A i)^2 * (∏ i, A i)^(b/n) * _
    have hsplit : (∏ i, x i)^b = (∏ i, A i)^(b/n) * (∏ i, x i)^(b%n) := by
      dsimp only [A]
      rw [Finset.prod_pow, ← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [hsplit, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left
    · exact (cmp _ _).2 (hround n (b%n) hn4 (Nat.mod_lt _ (by omega)))
    · exact mul_nonneg (pow_nonneg (Finset.prod_nonneg fun i _ => ha i) _)
        (pow_nonneg (Finset.prod_nonneg fun i _ => ha i) _)
  have havg := hmean n hn4 A (fun i m => by simpa only [coeff_zero] using (cmp _ _).1 (ha i) m)
    (fun i j hij => (cmp _ _).1 (haord hij))
  dsimp only
  intro m
  rw [coeff_sub, sub_nonneg, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← map_pow, Fintype.prod_add]
  refine le_trans ?_ (havg m)
  simp only [coeff_C_mul, coeff_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun S _ => (cmp _ _).1 (step S) m

end OMA.R_mo_121687_R1
