import OMAReductions.R_OeisA247824_conjecture_1_R1

-- Reduction OeisA247824.conjecture_1.R1.H2.R1
-- Credit: @Falcury

namespace OMA.R_OeisA247824_conjecture_1_R1_H2_R1

open ArithmeticFunction Finset Filter

/- At even slope 2k choose the first m with fewer than m primes strictly
below 2k(m+n) - pₙ. Such m exists unconditionally and the count there is
exactly m−1. It remains to detect a prime at one of these endpoints.

Use the normalized von Mangoldt function w, which is 1/e at a prime
power with exponent e and zero otherwise. The first estimate asks for
unbounded total weight along the crossings, and the second controls
the contribution of higher powers. Together they would in fact give
arbitrarily large quotients. Both estimates are open inputs here. -/

/-- Unbounded normalized Mangoldt mass after any fixed starting slope. -/
def H1 : Prop := ∀ n : ℕ, 400000 < n →
  let p := Nat.nth Nat.Prime (n-1)
  let x := fun k m : ℕ => 2*k*(m+n) - p
  let r := fun k => sInf {m : ℕ | Nat.primeCounting' (x k m) < m}
  let w := fun k => vonMangoldt (x k (r k)) / Real.log (x k (r k))
  ∀ T : ℕ, ∀ B : ℝ, ∃ N : ℕ, B < ∑ k ∈ Ico T N, w k

/-- Bounded defect, supported only on proper prime powers. -/
def H2 : Prop := ∀ n : ℕ, 400000 < n →
  let p := Nat.nth Nat.Prime (n-1)
  let x := fun k m : ℕ => 2*k*(m+n) - p
  let r := fun k => sInf {m : ℕ | Nat.primeCounting' (x k m) < m}
  let w := fun k => vonMangoldt (x k (r k)) / Real.log (x k (r k))
  ∃ C : ℝ, ∀ T N : ℕ, (∑ k ∈ Ico T N, w k * (1 - w k)) ≤ C

/-- A fixed linear progression eventually has fewer than m primes
below its mth member. Only existence of one such m is needed. -/
lemma crosses (n p q : ℕ) (hq : 0 < q) :
    {m : ℕ | Nat.primeCounting' (q*(m+n) - p) < m}.Nonempty := by
  obtain ⟨A, hA⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num))
  obtain ⟨B, hB⟩ := eventually_atTop.1
    (Real.tendsto_log_atTop.eventually (eventually_gt_atTop ((Real.log 4 + 1) * (2*q))))
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max A B) (n : ℝ))
  have mn : n < m := by exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hm
  let y := 2*q*m
  have my : m ≤ y := by
    unfold y
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hy : max A B ≤ (y : ℝ) :=
    (lt_of_le_of_lt (le_max_left _ _) hm).le.trans (by exact_mod_cast my)
  have bound := hA (y : ℝ) ((le_max_left _ _).trans hy)
  rw [Nat.floor_natCast] at bound
  have lg := hB (y : ℝ) ((le_max_right _ _).trans hy)
  have lp : 0 < Real.log y := lt_trans (by positivity) lg
  have less : (Nat.primeCounting y : ℝ) < m := by
    refine lt_of_le_of_lt bound ((div_lt_iff₀ lp).mpr ?_)
    have mp : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le n).trans_lt mn
    have mul := mul_lt_mul_of_pos_left lg mp
    unfold y at *
    push_cast at *
    linarith
  have cmp : q*(m+n) - p ≤ y + 1 := by
    have le := Nat.mul_le_mul_left q (show m+n ≤ 2*m by omega)
    rw [show q*(2*m) = y by unfold y; ring] at le
    omega
  exact ⟨m, lt_of_le_of_lt (Nat.monotone_primeCounting' cmp)
    (show Nat.primeCounting y < m by exact_mod_cast less)⟩

/-- The selected index is positive. Both successive strict counts at the
crossing equal m−1, so even the entire preceding half-open block is empty. -/
lemma rankAt (n p q : ℕ) (hq : 0 < q) :
    let x := fun i : ℕ => q*(i+n) - p
    let m := sInf {i : ℕ | Nat.primeCounting' (x i) < i}
    0 < m ∧ Nat.primeCounting' (x m) = m-1 ∧ Nat.primeCounting' (x (m-1)) = m-1 := by
  intro x m
  have cur : Nat.primeCounting' (x m) < m := Nat.sInf_mem (crosses n p q hq)
  have prev : m-1 ≤ Nat.primeCounting' (x (m-1)) := by
    by_contra! e
    have le : m ≤ m-1 := Nat.sInf_le (s := {i : ℕ | Nat.primeCounting' (x i) < i}) e
    omega
  have mono : x (m-1) ≤ x m :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_left q (by omega)) p
  have := Nat.monotone_primeCounting' mono
  omega

/-- Distinct sufficiently large slopes give distinct endpoints. -/
lemma increasing (n p a b : ℕ) (ha : p < a) (ab : a < b) :
    let x := fun q i : ℕ => q*(i+n) - p
    let r := fun q => sInf {i : ℕ | Nat.primeCounting' (x q i) < i}
    x a (r a) < x b (r b) := by
  intro x r
  have hit : Nat.primeCounting' (x b (r b)) < r b :=
    Nat.sInf_mem (crosses n p b (by omega))
  have sub : x a (r b) ≤ x b (r b) :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right _ ab.le) _
  have le : r a ≤ r b := Nat.sInf_le (s := {i : ℕ | Nat.primeCounting' (x a i) < i})
    (lt_of_le_of_lt (Nat.monotone_primeCounting' sub) hit)
  have pos : 0 < r a := (rankAt n p a (by omega)).1
  have lower : a ≤ a*(r a+n) := Nat.le_mul_of_pos_right _ (by omega)
  have lt : a*(r a+n) < b*(r b+n) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ab (by omega)) (Nat.mul_le_mul_left b (by omega))
  unfold x
  omega

/-- For nonprime arguments, the normalized weight is either zero
or at most one half, so twice the defect dominates the weight. -/
lemma defect (x : ℕ) (hx : ¬ x.Prime) :
    let w := vonMangoldt x / Real.log x
    w ≤ 2 * (w * (1 - w)) := by
  by_cases pp : IsPrimePow x
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff x).mp pp
    have k2 : 2 ≤ k := by
      have ne : k ≠ 1 := fun e => hx (by rw [e, pow_one]; exact hp)
      omega
    have lp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    have w : vonMangoldt (p^k) / Real.log (↑(p^k : ℕ) : ℝ) = 1 / (k : ℝ) := by
      rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
      field_simp
    dsimp only
    rw [w]
    have h : (0:ℝ) ≤ 1 / (k:ℝ) := by positivity
    have h' : (1:ℝ) / k ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast k2)
    nlinarith
  · simp [vonMangoldt_eq_zero_iff.mpr pp]

lemma detect (x : ℕ → ℕ)
    (mass : ∀ T : ℕ, ∀ B : ℝ, ∃ N : ℕ, B <
      ∑ k ∈ Ico T N, vonMangoldt (x k) / Real.log (x k))
    (loss : ∃ C : ℝ, ∀ T N : ℕ, (∑ k ∈ Ico T N,
      (vonMangoldt (x k) / Real.log (x k)) * (1 - vonMangoldt (x k) / Real.log (x k))) ≤ C)
    (T : ℕ) : ∃ k ≥ T, (x k).Prime := by
  obtain ⟨C, hC⟩ := loss
  obtain ⟨N, hN⟩ := mass T (2*C)
  by_contra! bad
  apply not_le_of_gt hN
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC T N) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  exact sum_le_sum fun k hk => defect (x k) (bad k (mem_Ico.mp hk).1)

/-- Conditional witnesses can be taken with arbitrarily large prime
value and quotient. The data in the two estimates use no nth prime
other than the given pₙ. -/
lemma unbounded (mass : H1) (loss : H2) (n : ℕ) (hn : 400000 < n) (T : ℕ) :
    ∃ m q : ℕ, 0 < m ∧ T < q ∧ T < Nat.nth Nat.Prime (m-1) ∧
      Nat.nth Nat.Prime (m-1) + Nat.nth Nat.Prime (n-1) = (m+n)*q := by
  let p := Nat.nth Nat.Prime (n-1)
  let x := fun k m : ℕ => 2*k*(m+n) - p
  let r := fun k => sInf {m : ℕ | Nat.primeCounting' (x k m) < m}
  obtain ⟨k, hk, hp⟩ := detect (fun k => x k (r k)) (mass n hn) (loss n hn) (T+p+1)
  have kpos : 0 < 2*k := by omega
  have rank : 0 < r k ∧ Nat.primeCounting' (x k (r k)) = r k-1 ∧
      Nat.primeCounting' (x k (r k-1)) = r k-1 := rankAt n p (2*k) kpos
  have val : Nat.nth Nat.Prime (r k-1) = x k (r k) := by
    rw [← rank.2.1]
    exact Nat.nth_count hp
  have low : 2*k ≤ 2*k*(r k+n) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨r k, 2*k, rank.1, by omega, ?_, ?_⟩
  · rw [val]
    unfold x
    omega
  · rw [val, mul_comm (r k+n)]
    exact Nat.sub_add_cancel (by omega : p ≤ 2*k*(r k+n))

theorem main : H1 → H2 → OMA.R_OeisA247824_conjecture_1_R1.H2 := by
  intro mass loss n hn
  obtain ⟨m, q, hm, _, _, eq⟩ := unbounded mass loss n hn 0
  exact ⟨m, hm, q, eq⟩

end OMA.R_OeisA247824_conjecture_1_R1_H2_R1
