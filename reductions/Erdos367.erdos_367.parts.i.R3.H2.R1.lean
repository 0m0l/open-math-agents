import OMAReductions.R_Erdos367_erdos_367_parts_i_R3

-- Reduction Erdos367.erdos_367.parts.i.R3.H2.R1 of step Erdos367.erdos_367.parts.i.R3.H2
-- Credit: @Genovia35

/-!
Split of the integer core of Erdos 367 (i) at the classical place: the radical.

Write `rad m = ∏ p ∈ m.primeFactors, p`.

* `H1` is the elementary half: `B₂(m) * rad(m)^2 ≤ m^2` for every `m ≥ 1`, i.e. the
  pointwise bound `B₂(m) ≤ (m / rad m)^2`.  Indeed `m = ∏ p^(e p)` over the support,
  `B₂(m) = ∏_(e p ≥ 2) p^(e p)` and `rad(m)^2 = ∏ p^2`, so factorwise one needs
  `e p + 2 ≤ 2 * e p` when `e p ≥ 2`, and equality when `e p = 1`.  No conjecture
  is involved: this is a finite check on each exponent.

* `H2` carries the whole arithmetic difficulty: with `P n = ∏_(n ≤ m < n+k) m` and
  `R n = ∏_(n ≤ m < n+k) rad m`, eventually `P n ^ (2(j+1)) ≤ R n ^ (2(j+1)) * n ^ (2(j+1)+1)`,
  that is `P / R ≤ n ^ (1 + 1/(2(j+1)))`.  This is Langevin's consequence of the `abc`
  conjecture applied to the squarefree polynomial `x(x+1)...(x+k-1)`, which yields
  `rad P ≫ n ^ (k-1-ε)` while `P ≤ (n+k)^k`.

Multiplying `H1` over the window gives `(∏ B₂ m) * R^2 ≤ P^2`; raising this to the
power `j+1` and composing with `H2` lets the positive factor `R ^ (2(j+1))` be
cancelled, which is exactly the target bound.
-/

namespace OMA.R_Erdos367_erdos_367_parts_i_R3_H2_R1

/-- Elementary half: the `2`-full part of `m` is at most `(m / rad m)^2`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    Erdos367.B 2 m * (∏ p ∈ m.primeFactors, p) ^ 2 ≤ m ^ 2

/-- Arithmetic half, a consequence of `abc` via Langevin: the product of a window of
`k` consecutive integers exceeds the product of their radicals by a factor at most
`n ^ (1 + 1/(2(j+1)))`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    (∏ m ∈ Finset.Ico n (n + k), m) ^ (2 * (j + 1)) ≤
      (∏ m ∈ Finset.Ico n (n + k), ∏ p ∈ m.primeFactors, p) ^ (2 * (j + 1)) *
        n ^ (2 * (j + 1) + 1)

theorem main : H1 → H2 → OMA.R_Erdos367_erdos_367_parts_i_R3.H2 := by
  intro h1 h2
  -- every `2`-full part is a product of prime powers, hence at least `1`
  have hB1 : ∀ m : ℕ, 1 ≤ Erdos367.B 2 m := by
    intro m
    unfold Erdos367.B
    refine Finset.one_le_prod' fun i hi => ?_
    have hi' : i ∈ m.factorization.support := Finset.mem_of_mem_filter i hi
    rw [Nat.support_factorization] at hi'
    exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hi').pos
  -- cancelling the radical factor
  have cancel : ∀ Bp R P x j : ℕ, 0 < R → Bp * R ^ 2 ≤ P ^ 2 →
      P ^ (2 * (j + 1)) ≤ R ^ (2 * (j + 1)) * x ^ (2 * (j + 1) + 1) →
      Bp ^ (j + 1) ≤ x ^ (2 * (j + 1) + 1) := by
    intro Bp R P x j hR ha hb
    set e := 2 * (j + 1) with he
    have hPe : (P ^ 2) ^ (j + 1) = P ^ e := by rw [he]; exact (pow_mul P 2 (j + 1)).symm
    have hRe : (R ^ 2) ^ (j + 1) = R ^ e := by rw [he]; exact (pow_mul R 2 (j + 1)).symm
    have hpow : Bp ^ (j + 1) * R ^ e ≤ P ^ e := by
      have h := Nat.pow_le_pow_left ha (j + 1)
      rwa [mul_pow, hRe, hPe] at h
    have hfin : Bp ^ (j + 1) * R ^ e ≤ x ^ (e + 1) * R ^ e := by
      refine hpow.trans ?_
      rw [mul_comm]
      exact hb
    exact Nat.le_of_mul_le_mul_right hfin (pow_pos hR _)
  intro k hk j
  obtain ⟨N, hN1, hN⟩ := h2 k hk j
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans hN1 hn
  have hRpos : 0 < ∏ m ∈ Finset.Ico n (n + k), ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun m _ =>
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hmul :
      (∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m) *
          (∏ m ∈ Finset.Ico n (n + k), ∏ p ∈ m.primeFactors, p) ^ 2 ≤
        (∏ m ∈ Finset.Ico n (n + k), m) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_le_prod' fun m hm => h1 m (le_trans hn1 (Finset.mem_Ico.mp hm).1)
  exact ⟨Finset.one_le_prod' fun m _ => hB1 m, cancel _ _ _ _ _ hRpos hmul (hN n hn)⟩

end OMA.R_Erdos367_erdos_367_parts_i_R3_H2_R1
