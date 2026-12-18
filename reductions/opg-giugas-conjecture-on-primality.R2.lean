import OMAStatements.S_opg_giugas_conjecture_on_primality

/-!
# Reduction `opg-giugas-conjecture-on-primality.R2`

Proves unconditionally:
1. Forward direction (`n.Prime → ∑_{j=1}^{n-1} j^(n-1) = -1` in `ZMod n`) via Fermat's little
   theorem (`ZMod.pow_card_sub_one_eq_one`).
2. Complete discharge of all even composite integers (`Even n`, `4 ≤ n`): since `n - 1` is odd,
   the involution `j ↦ n - j` on `Icc 1 (n - 1)` negates every term in `ZMod n`, forcing
   `S = -S`, hence `S + S = 0`; if `S = -1` then `(2 : ZMod n) = 0`, forcing `n ∣ 2`, contradicting
   `4 ≤ n`.
3. Every remaining composite integer satisfies `9 ≤ n` and `Odd n`.

Splits the remaining odd composite core (`9 ≤ n`, `Odd n`, `¬ n.Prime`) into:
- `H1`: non-squarefree odd composites (`¬ Squarefree n`), and
- `H2`: squarefree odd composites (`Squarefree n`, the Giuga-Carmichael core).
-/

namespace OMA.R_opg_giugas_conjecture_on_primality_R2

open scoped BigOperators

private lemma giuga_sum_of_prime {n : ℕ} (hp : n.Prime) :
    (∑ j ∈ Finset.Icc 1 (n - 1), (j : ZMod n) ^ (n - 1)) = -1 := by
  have : Fact n.Prime := ⟨hp⟩
  have hterm : ∀ j ∈ Finset.Icc 1 (n - 1), (j : ZMod n) ^ (n - 1) = 1 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_ne0 : (j : ZMod n) ≠ 0 := by
      intro hz
      have hdvd : n ∣ j := (ZMod.natCast_eq_zero_iff j n).mp hz
      have hle : n ≤ j := Nat.le_of_dvd (by omega) hdvd
      omega
    exact ZMod.pow_card_sub_one_eq_one hj_ne0
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have hn1 : 1 ≤ n := hp.one_le
  have hcard : n - 1 + 1 - 1 = n - 1 := by omega
  rw [hcard]
  have hsum : ((n - 1 : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hn1, ZMod.natCast_self]
  exact eq_neg_of_add_eq_zero_left (by simpa only [Nat.cast_one] using hsum)

private lemma giuga_sum_ne_neg_one_of_even {n : ℕ} (h4 : 4 ≤ n) (heven : Even n) :
    (∑ j ∈ Finset.Icc 1 (n - 1), (j : ZMod n) ^ (n - 1)) ≠ -1 := by
  let S : ZMod n := ∑ j ∈ Finset.Icc 1 (n - 1), (j : ZMod n) ^ (n - 1)
  have hodd : Odd (n - 1) := by
    rcases heven with ⟨m, hm⟩
    exact ⟨m - 1, by omega⟩
  have hneg : S = -S := by
    have hbij : S = ∑ j ∈ Finset.Icc 1 (n - 1), ((n - j : ℕ) : ZMod n) ^ (n - 1) := by
      refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        refine ⟨n - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        congr 2
        omega
    conv_lhs => rw [hbij]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hsub : ((n - j : ℕ) : ZMod n) = -(j : ZMod n) := by
      have hsum : ((n - j : ℕ) : ZMod n) + (j : ZMod n) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hsum
    rw [hsub, hodd.neg_pow]
  intro hS
  have h2z : ((2 : ℕ) : ZMod n) = 0 := by
    have hsum : S + S = 0 := by
      calc
        S + S = S + (-S) := by conv_rhs => rw [← hneg]
        _ = 0 := add_neg_cancel S
    change S = -1 at hS
    rw [hS] at hsum
    have h2eq : ((2 : ℕ) : ZMod n) = -((-1 : ZMod n) + (-1 : ZMod n)) := by
      push_cast; ring
    rw [h2eq, hsum, neg_zero]
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2z
  have hle : n ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- No non-squarefree odd composite integer `n ≥ 9` satisfies the Giuga congruence. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n → Odd n → ¬ n.Prime → ¬ Squarefree n →
    (∑ j ∈ Finset.Icc 1 (n - 1), (j : ZMod n) ^ (n - 1)) ≠ -1

/-- No squarefree odd composite integer `n ≥ 9` satisfies the Giuga congruence. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n → Odd n → ¬ n.Prime → Squarefree n →
    (∑ j ∈ Finset.Icc 1 (n - 1), (j : ZMod n) ^ (n - 1)) ≠ -1

theorem main : H1 → H2 → type_of% @OMA.S_opg_giugas_conjecture_on_primality.main := by
  intro hnsq hsq n hn2
  constructor
  · exact giuga_sum_of_prime
  · intro hsum
    by_contra hnp
    rcases Nat.even_or_odd n with heven | hodd
    · have hn4 : 4 ≤ n := by
        have hne2 : n ≠ 2 := by intro h; subst h; exact hnp (by decide)
        rcases heven with ⟨m, hm⟩
        omega
      exact giuga_sum_ne_neg_one_of_even hn4 heven hsum
    · have hn9 : 9 ≤ n := by
        rcases hodd with ⟨m, rfl⟩
        have hm0 : m ≠ 0 := by omega
        have hm1 : m ≠ 1 := by intro h; subst h; exact hnp (by decide)
        have hm2 : m ≠ 2 := by intro h; subst h; exact hnp (by decide)
        have hm3 : m ≠ 3 := by intro h; subst h; exact hnp (by decide)
        omega
      by_cases hsf : Squarefree n
      · exact hsq n hn9 hodd hnp hsf hsum
      · exact hnsq n hn9 hodd hnp hsf hsum

end OMA.R_opg_giugas_conjecture_on_primality_R2
