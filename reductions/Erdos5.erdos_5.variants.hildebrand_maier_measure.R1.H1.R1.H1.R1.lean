import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.hildebrand_maier_measure.R1.H1.R1.H1.R1 of step Erdos5.erdos_5.variants.hildebrand_maier_measure.R1.H1.R1.H1

/-!
# Uniform Maynard–Tao in smooth residue classes: reduction to a Bombieri–Vinogradov input

Reduces `Erdos5.erdos_5.variants.hildebrand_maier_measure.R1.H1.R1.H1` (Maynard–Tao uniformly over
residue classes `n ≡ b (mod W)` with squarefree `W ≤ X^ε₀` whose prime factors are `≤ (log X)^2`,
avoiding one exceptional prime `p₀`, as in Banks–Freiberg–Maynard, *On limit points of the
sequence of normalized prime gaps*, §4) to four hypotheses:

* `H1`: the analytic input. For smooth squarefree moduli `V ≤ X^(2ε₀)` avoiding `p₀`:
  (i) a lower bound `#{p ∈ (X+s, 2X+s] : p ≡ a (V)} ≥ X / (2 φ(V) log X)`, and
  (ii) a Bombieri–Vinogradov estimate for the moduli `V q`, `q ≤ X^(1/4)`, with divisor weights
  `r^ω(q)` and error `X / (φ(V) (log X)^A)` relative to `φ(V)` (BFM Theorem 4.2, which rests on
  the zero-free region for smooth moduli, BFM Lemma 4.1).
* `H2`, `H3`, `H4`: the one-dimensional sums, the multidimensional Selberg diagonalisation and the
  one-dimensional Maynard weight `g`. These are verbatim the statements of the merged
  `Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1`,
  `Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2` and
  `Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H3`.

`main` runs Maynard's sieve with product weights `∏ g(log dᵢ / α)`, `α = log X / (10 r)`, on
`n ≡ ν (mod V)`, `V = W · ∏_{p ≤ √(log X), p ∤ W, p ≠ p₀} p`, with the sieve support coprime to
`K = V · p₀ · ∏_{i<j} (h j - h i)`, and shows `∑ᵢ S₂(i) > S₁`.
`lam_and_D_bounds` is adapted from
`reductions/Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H4.R1.lean` (Apache-2.0).
-/

namespace OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R1_H1_R1

open Finset Filter Real
open scoped Classical

def H1 : Prop :=
  ∀ (r : ℕ) (A : ℝ), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 100 ∧
    ∀ᶠ X : ℕ in Filter.atTop, ∃ p₀ : ℕ,
      ∀ (V s a : ℕ), 1 ≤ V → Squarefree V → (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀) →
        (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log (X : ℝ) ^ 2) →
        (p₀.Prime → ¬ p₀ ∣ V) → s ≤ X → Nat.Coprime a V →
        (X : ℝ) / (2 * (V.totient : ℝ) * Real.log (X : ℝ)) ≤
          (((Finset.Ioc (X + s) (2 * X + s)).filter
            (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) ∧
        ∀ f : ℕ → ℕ, (∀ q : ℕ, 1 ≤ q → f q % V = a % V ∧ Nat.Coprime (f q) (V * q)) →
          ∑ q ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
              (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)),
            (r : ℝ) ^ q.primeFactors.card *
              |(((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % (V * q) = f q % (V * q))).card : ℝ) -
                (((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) / (q.totient : ℝ)| ≤
            (X : ℝ) / ((V.totient : ℝ) * Real.log (X : ℝ) ^ A)

def H2 : Prop :=
  (∀ N : ℕ, ∏ p ∈ Nat.primesLE N, (p : ℝ) ≤ 4 ^ N) ∧
  (∀ A B : ℕ, 2 ≤ A → A ≤ B →
    ∑ p ∈ Nat.primesLE B \ Nat.primesLE A, (1 : ℝ) / p ≤
      Real.log (Real.log B) - Real.log (Real.log A) + 5) ∧
  (∀ (K D₀ : ℕ) (α_s M : ℝ) (h : ℝ → ℝ),
    2 ≤ D₀ → 0 < α_s → 0 < M → (∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K) →
    Measurable h → (∀ u, 0 ≤ h u ∧ h u ≤ 1) → AntitoneOn h (Set.Ici 0) →
    (∀ u, u < 0 ∨ M ≤ u → h u = 0) →
    let U := (Icc 1 ⌊exp (M * α_s)⌋₊).filter (fun n => Squarefree n ∧ n.Coprime K)
    let E₀ := 1 + ∑ p ∈ K.primeFactors, log p / ((p : ℝ) - 1)
    ((K.totient : ℝ) / K) * α_s * (∫ u : ℝ, h u) - 2 ≤
      ∑ n ∈ U, h (log n / α_s) / n.totient ∧
    ∑ n ∈ U, h (log n / α_s) / n.totient ≤
      (1 + 2 / (D₀ : ℝ)) * ((K.totient : ℝ) / K) * α_s * (∫ u : ℝ, h u) + 2 * (E₀ + 2) ∧
    ∀ k : ℕ, 1 ≤ k →
      ∑ n ∈ U, (log n / α_s) ^ k * h (log n / α_s) / n.totient ≤
        (1 + 2 * ((k + 1 : ℕ) : ℝ) / D₀) * ((K.totient : ℝ) / K) * α_s *
          (∫ u : ℝ, u ^ k * h u) + 2 * M ^ k * (E₀ + 2))

def H3 : Prop :=
  ∀ (r K D₀ R : ℕ) (α_s : ℝ) (g : ℝ → ℝ),
    16 ≤ r → 6 ≤ D₀ → 4 * r ^ 2 ≤ D₀ → 1 ≤ R →
    (∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K) →
    0 < α_s → R = ⌊exp ((r : ℝ) * α_s)⌋₊ →
    (∀ u, 0 ≤ g u ∧ g u ≤ 1) → AntitoneOn g (Set.Ici 0) →
    (∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) →
    let U := (Icc 1 ⌊exp ((r : ℝ) ^ (1 / 4 : ℝ) * α_s)⌋₊).filter
      (fun n => Squarefree n ∧ n.Coprime K)
    let S2 := ∑ n ∈ U, (g (log n / α_s)) ^ 2 / n.totient
    let S1 := ∑ n ∈ U, g (log n / α_s) / n.totient
    let μ := (∑ n ∈ U, (log n / α_s) * (g (log n / α_s)) ^ 2 / n.totient) / S2
    let σ2 := (∑ n ∈ U, (log n / α_s) ^ 2 * (g (log n / α_s)) ^ 2 / n.totient) / S2
    0 < S2 → 0 < S1 → μ ≤ 1 / 3 → σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) →
    let D := (Fintype.piFinset (fun _ : Fin r => Icc 1 R)).filter
      (fun d => Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K ∧ ∏ i, d i ≤ R)
    let y : (Fin r → ℕ) → ℝ := fun d => ∏ i, g (log (d i) / α_s)
    let lam : (Fin r → ℕ) → ℝ := fun d =>
      (ArithmeticFunction.moebius (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
        ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / (∏ i, w i).totient
    let cp (d e : Fin r → ℕ) := ∀ i j, i ≠ j → (d i).Coprime (e j)
    |(∑ d ∈ D, ∑ e ∈ D, if cp d e then lam d * lam e / (∏ i, (d i).lcm (e i) : ℕ) else 0) -
      S2 ^ r| ≤ (20 * (r : ℝ) ^ 2 / D₀ + 20 / √(r : ℝ)) * S2 ^ r ∧
    ∀ i₀ : Fin r,
      |(∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
          if cp d e then lam d * lam e / (∏ i, (d i).lcm (e i)).totient else 0) -
        S2 ^ (r - 1) * S1 ^ 2| ≤
      (200 * (r : ℝ) ^ 2 / D₀ + 20 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2)

def H4 : Prop :=
  ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ d₁ ≤ d₂ ∧ ∀ᶠ r : ℕ in Filter.atTop,
    ∃ g : ℝ → ℝ,
      Measurable g ∧ (∀ u, 0 ≤ g u ∧ g u ≤ 1) ∧
      AntitoneOn g (Set.Ici 0) ∧
      (∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) ∧
      let γ := ∫ u : ℝ, (g u) ^ 2
      let α := ∫ u : ℝ, g u
      (32 * Real.log r)⁻¹ ≤ γ ∧
      (∫ u : ℝ, u * (g u) ^ 2) ≤ (1 / 4) * γ ∧
      (∫ u : ℝ, u ^ 2 * (g u) ^ 2) ≤ (r : ℝ) ^ (1 / 2 : ℝ) * γ ∧
      d₁ * Real.log r * γ ≤ α ^ 2 ∧
      α ^ 2 ≤ d₂ * Real.log r * γ


section CombSieve



private lemma crt_aux {ι : Type*} (V ν : ℕ) (m h : ι → ℕ) (hV : 0 < V) (hm : ∀ i, 0 < m i)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j)) (hVm : ∀ i, Nat.Coprime V (m i))
    (s : Finset ι) :
    ∃ c : ℕ, ∀ n : ℕ, (n % V = ν % V ∧ ∀ i ∈ s, m i ∣ n + h i) ↔
      n % (V * ∏ i ∈ s, m i) = c % (V * ∏ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨ν, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    have hco : Nat.Coprime (V * ∏ i ∈ s, m i) (m a) := by
      apply Nat.Coprime.mul_left
      · exact hVm a
      · apply Nat.Coprime.prod_left
        intro i hi
        exact hcop i a (by rintro rfl; exact ha hi)
    set t := (m a - 1) * h a with ht
    have hdiv : ∀ n, m a ∣ n + h a ↔ n % m a = t % m a := by
      intro n
      have h1 : t + h a = m a * h a := by
        have := hm a
        rw [ht]; obtain ⟨k, hk⟩ : ∃ k, m a = k + 1 := ⟨m a - 1, by omega⟩
        rw [hk]; simp; ring
      have h2 : (t + h a) % m a = 0 := by rw [h1]; simp
      constructor
      · intro hd
        have : n + h a ≡ t + h a [MOD m a] :=
          (Nat.modEq_zero_iff_dvd.2 hd).trans (h2 : t + h a ≡ 0 [MOD m a]).symm
        exact Nat.ModEq.add_right_cancel' _ this
      · intro hn
        have : n + h a ≡ t + h a [MOD m a] := Nat.ModEq.add_right _ hn
        exact Nat.modEq_zero_iff_dvd.1 (this.trans (h2 : t + h a ≡ 0 [MOD m a]))
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hco c t
    refine ⟨k, fun n => ?_⟩
    rw [show V * ∏ i ∈ insert a s, m i = (V * ∏ i ∈ s, m i) * m a by
      rw [Finset.prod_insert ha]; ring]
    have e1 : (n % V = ν % V ∧ ∀ i ∈ insert a s, m i ∣ n + h i) ↔
        ((n % V = ν % V ∧ ∀ i ∈ s, m i ∣ n + h i) ∧ n % m a = t % m a) := by
      rw [← hdiv]
      simp only [Finset.mem_insert, forall_eq_or_imp]
      tauto
    rw [e1, hc n]
    have := (Nat.modEq_and_modEq_iff_modEq_mul (a := n) (b := k) hco)
    show _ ↔ n ≡ k [MOD _]
    rw [← this]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans hk1.symm, h2.trans hk2.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans hk1, h2.trans hk2⟩

/-- Chinese remainder theorem for one modulus `V` and a family of pairwise coprime moduli. -/
lemma crt_family {r : ℕ} (V ν : ℕ) (m h : Fin r → ℕ) (hV : 0 < V) (hm : ∀ i, 0 < m i)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j)) (hVm : ∀ i, Nat.Coprime V (m i)) :
    ∃ c : ℕ, ∀ n : ℕ, (n % V = ν % V ∧ ∀ i, m i ∣ n + h i) ↔
      n % (V * ∏ i, m i) = c % (V * ∏ i, m i) := by
  obtain ⟨c, hc⟩ := crt_aux V ν m h hV hm hcop hVm Finset.univ
  exact ⟨c, fun n => by simpa using hc n⟩

/-- Number of integers of `(X, 2X]` in one residue class. -/
lemma count_Ioc_mod (X M c : ℕ) (hM : 0 < M) :
    |(((Ioc X (2 * X)).filter (fun n => n % M = c % M)).card : ℝ) - (X : ℝ) / M| ≤ 1 := by
  have hfil : (Ioc X (2*X)).filter (fun n => n % M = c % M) =
      (Ioc X (2*X)).filter (fun n => n ≡ c [MOD M]) := rfl
  rw [hfil]
  have hc := Nat.Ioc_filter_modEq_card X (2*X) hM c
  have hMq : (0:ℚ) < M := by exact_mod_cast hM
  set A := ⌊(((2*X : ℕ) : ℚ) - c) / M⌋
  set B := ⌊(((X : ℕ) : ℚ) - c) / M⌋
  have hA1 := Int.floor_le ((((2*X : ℕ) : ℚ) - c) / M)
  have hA2 := Int.lt_floor_add_one ((((2*X : ℕ) : ℚ) - c) / M)
  have hB1 := Int.floor_le ((((X : ℕ) : ℚ) - c) / M)
  have hB2 := Int.lt_floor_add_one ((((X : ℕ) : ℚ) - c) / M)
  have hdiff : ((((2*X : ℕ) : ℚ) - c) / M) - ((((X : ℕ) : ℚ) - c) / M) = (X:ℚ) / M := by
    push_cast; field_simp; ring
  have hX : (0:ℚ) ≤ (X:ℚ) / M := by positivity
  have key : |(((Finset.filter (fun n => n ≡ c [MOD M]) (Ioc X (2*X))).card : ℕ) : ℚ) - (X:ℚ)/M| ≤ 1 := by
    have hc' : (((Finset.filter (fun n => n ≡ c [MOD M]) (Ioc X (2*X))).card : ℕ) : ℚ) = ((max (A - B) 0 : ℤ) : ℚ) := by
      have := congrArg (fun z : ℤ => (z : ℚ)) hc
      simpa using this
    rw [hc']
    rcases max_cases (A - B) 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; push_cast
      rw [abs_le]; constructor <;> linarith
    · rw [h1]; push_cast
      have h2' : (A:ℚ) - B < 0 := by exact_mod_cast h2
      rw [abs_le]; constructor <;> linarith
  have key' : ((|(((Finset.filter (fun n => n ≡ c [MOD M]) (Ioc X (2*X))).card : ℕ) : ℚ) - (X:ℚ)/M| : ℚ) : ℝ) ≤ ((1:ℚ):ℝ) := Rat.cast_le.2 key
  push_cast at key'
  exact key'

/-- Expansion of a sum of squared sieve weights. -/
lemma sq_expand {ι : Type*} (N : Finset ℕ) (D : Finset ι) (lam : ι → ℝ) (P : ι → ℕ → Prop) :
    ∑ n ∈ N, (∑ d ∈ D.filter (fun d => P d n), lam d) ^ 2 =
      ∑ d ∈ D, ∑ e ∈ D, lam d * lam e * ((N.filter (fun n => P d n ∧ P e n)).card : ℝ) := by
  have h1 : ∀ n, (∑ d ∈ D.filter (fun d => P d n), lam d) ^ 2 =
      ∑ d ∈ D, ∑ e ∈ D, if P d n ∧ P e n then lam d * lam e else 0 := by
    intro n
    simp only [sq, Finset.sum_mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : P d n
    · simp [hd]
    · simp [hd]
  rw [Finset.sum_congr rfl fun n _ => h1 n, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

private lemma card_div_sqfree (q : ℕ) (hq : Squarefree q) :
    q.divisors.card = 2 ^ q.primeFactors.card := by
  rw [Nat.card_divisors hq.ne_zero]
  rw [Finset.prod_congr rfl (g := fun _ => 2)]
  · simp
  · intro p hp
    have := Nat.factorization_eq_one_of_squarefree hq (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
    simp [this]

/-- Pairs of `r`-tuples of divisors of a squarefree `q`. -/
lemma pair_count (r q : ℕ) (hq : Squarefree q) :
    (((Fintype.piFinset (fun _ : Fin r => q.divisors)) ×ˢ
        (Fintype.piFinset (fun _ : Fin r => q.divisors))).card : ℝ) ≤
      ((4 ^ r : ℕ) : ℝ) ^ q.primeFactors.card := by
  rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_div_sqfree q hq]
  push_cast
  apply le_of_eq
  rw [← pow_mul, ← pow_mul, ← pow_add, show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
  congr 1; ring

/-- Fiberwise bound of a sum. -/
lemma sum_le_fiber {α : Type*} (P : Finset α) (φ : α → ℕ) (Q : Finset ℕ)
    (hφ : ∀ x ∈ P, φ x ∈ Q) (G : α → ℝ) (B C : ℕ → ℝ)
    (hG : ∀ x ∈ P, G x ≤ B (φ x)) (hB0 : ∀ q, 0 ≤ B q)
    (hC : ∀ q ∈ Q, ((P.filter (fun x => φ x = q)).card : ℝ) ≤ C q) :
    ∑ x ∈ P, G x ≤ ∑ q ∈ Q, C q * B q := by
  rw [← Finset.sum_fiberwise_of_maps_to hφ G]
  refine Finset.sum_le_sum fun q hq => ?_
  calc ∑ x ∈ P.filter (fun x => φ x = q), G x
      ≤ ∑ x ∈ P.filter (fun x => φ x = q), B q := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
        rw [← hx2]; exact hG x hx1
    _ = ((P.filter (fun x => φ x = q)).card : ℝ) * B q := by simp
    _ ≤ C q * B q := mul_le_mul_of_nonneg_right (hC q hq) (hB0 q)

/-- A selector of a worst residue in each fiber. -/
lemma exists_max_selector {α : Type*} (P : Finset α) (φ c : α → ℕ) (E : ℕ → ℕ → ℝ)
    (dflt : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, (∀ q, f q = dflt q ∨ ∃ x ∈ P, φ x = q ∧ f q = c x) ∧
      ∀ x ∈ P, E (φ x) (c x) ≤ E (φ x) (f (φ x)) := by
  refine ⟨fun q => if hne : (P.filter (fun x => φ x = q)).Nonempty then
    c (Classical.choose (Finset.exists_max_image _ (fun x => E q (c x)) hne)) else dflt q, ?_, ?_⟩
  · intro q
    by_cases hne : (P.filter (fun x => φ x = q)).Nonempty
    · right
      simp only [dif_pos hne]
      have hs := (Classical.choose_spec (Finset.exists_max_image _ (fun x => E q (c x)) hne)).1
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
      exact ⟨_, h1, h2, rfl⟩
    · left; simp only [dif_neg hne]
  · intro x hx
    have hne : (P.filter (fun y => φ y = φ x)).Nonempty := ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
    simp only [dif_pos hne]
    have hs := (Classical.choose_spec (Finset.exists_max_image _ (fun y => E (φ x) (c y)) hne)).1
    have hm := (Classical.choose_spec (Finset.exists_max_image _ (fun y => E (φ x) (c y)) hne)).2 x
      (Finset.mem_filter.2 ⟨hx, rfl⟩)
    exact hm




private lemma coprime_of_sqfree_prod {r : ℕ} (f : Fin r → ℕ) (hf : Squarefree (∏ i, f i))
    (i j : Fin r) (hij : i ≠ j) : Nat.Coprime (f i) (f j) := by
  apply Nat.coprime_of_squarefree_mul
  apply hf.squarefree_of_dvd
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_dvd_mul_left _
    (Finset.dvd_prod_of_mem f (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩))

private lemma sqfree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (a.lcm b) := by
  have h0 : a.lcm b ≠ 0 := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
  rw [Nat.squarefree_iff_factorization_le_one h0]
  intro p
  rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero, Finsupp.sup_apply]
  exact max_le (ha.natFactorization_le_one p) (hb.natFactorization_le_one p)

private lemma noncp_false {r : ℕ} (K : ℕ) (h : Fin r → ℕ) (d e : Fin r → ℕ) (n : ℕ)
    (hd : (∏ i, d i).Coprime K)
    (hΔ : ∀ p : ℕ, p.Prime → ∀ i j : Fin r, i ≠ j → (p : ℤ) ∣ (h i : ℤ) - h j → p ∣ K)
    (hn1 : ∀ i, d i ∣ n + h i) (hn2 : ∀ i, e i ∣ n + h i) :
    ∀ i j : Fin r, i ≠ j → (d i).Coprime (e j) := by
  intro i j hij
  by_contra hc
  obtain ⟨p, hp, hpd, hpe⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
  have h1 : (p : ℤ) ∣ ((n + h i : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (hpd.trans (hn1 i))
  have h2 : (p : ℤ) ∣ ((n + h j : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (hpe.trans (hn2 j))
  have h3 : (p : ℤ) ∣ (h i : ℤ) - h j := by
    have := dvd_sub h1 h2
    push_cast at this
    simpa using this
  have hK := hΔ p hp i j hij h3
  have hpP : p ∣ ∏ i, d i := hpd.trans (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hd hpP hK)

private lemma lcm_pair_coprime {r : ℕ} (d e : Fin r → ℕ) (hd2 : Squarefree (∏ i, d i))
    (he2 : Squarefree (∏ i, e i)) (hcp : ∀ i j, i ≠ j → (d i).Coprime (e j))
    (i j : Fin r) (hij : i ≠ j) : Nat.Coprime ((d i).lcm (e i)) ((d j).lcm (e j)) := by
  have h1 : Nat.Coprime (d i) (d j) := coprime_of_sqfree_prod d hd2 i j hij
  have h2 : Nat.Coprime (e i) (e j) := coprime_of_sqfree_prod e he2 i j hij
  have h3 : Nat.Coprime (d i) (e j) := hcp i j hij
  have h4 : Nat.Coprime (d j) (e i) := hcp j i hij.symm
  have h5 : Nat.Coprime (d i * e i) (d j * e j) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_right h1 h3) (Nat.Coprime.mul_right h4.symm h2)
  exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
    (Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _) h5)

private lemma lcm_coprime_V {r : ℕ} (V K : ℕ) (d e : Fin r → ℕ) (hVK : V ∣ K)
    (hd3 : (∏ i, d i).Coprime K) (he3 : (∏ i, e i).Coprime K) (i : Fin r) :
    Nat.Coprime V ((d i).lcm (e i)) := by
  have h1 : Nat.Coprime V (d i) :=
    (Nat.Coprime.coprime_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
      (Nat.Coprime.coprime_dvd_right hVK hd3)).symm
  have h2 : Nat.Coprime V (e i) :=
    (Nat.Coprime.coprime_dvd_left (Finset.dvd_prod_of_mem e (Finset.mem_univ i))
      (Nat.Coprime.coprime_dvd_right hVK he3)).symm
  exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) (Nat.Coprime.mul_right h1 h2)

private lemma pair_set {r : ℕ} (V ν K : ℕ) (h : Fin r → ℕ) (d e : Fin r → ℕ) (hV : 0 < V)
    (hVK : V ∣ K)
    (hd : (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K)
    (he : (∀ i, 1 ≤ e i) ∧ Squarefree (∏ i, e i) ∧ (∏ i, e i).Coprime K)
    (hcp : ∀ i j, i ≠ j → (d i).Coprime (e j)) :
    ∃ c₀ : ℕ, ∀ n : ℕ, (n % V = ν % V ∧ ∀ i, d i ∣ n + h i ∧ e i ∣ n + h i) ↔
      n % (V * ∏ i, (d i).lcm (e i)) = c₀ % (V * ∏ i, (d i).lcm (e i)) := by
  obtain ⟨hd1, hd2, hd3⟩ := hd
  obtain ⟨he1, he2, he3⟩ := he
  obtain ⟨c₀, hc⟩ := crt_family V ν (fun i => (d i).lcm (e i)) h hV
    (fun i => Nat.lcm_pos (hd1 i) (he1 i))
    (fun i j hij => lcm_pair_coprime d e hd2 he2 hcp i j hij)
    (fun i => lcm_coprime_V V K d e hVK hd3 he3 i)
  refine ⟨c₀, fun n => ?_⟩
  rw [← hc n]
  simp only [Nat.lcm_dvd_iff]

/-- Upper bound for the sieve sum `S₁` over `n ∈ (X, 2X]`, `n ≡ ν (mod V)`. Pairs `(d, e)` that are
not cross-coprime contribute nothing, since a common prime of `d i` and `e j` would divide
`h i - h j`, hence `K`. -/
lemma sieve_S1 {r : ℕ} (X V ν K : ℕ) (h : Fin r → ℕ) (D : Finset (Fin r → ℕ))
    (lam : (Fin r → ℕ) → ℝ) (hV : 0 < V) (hVK : V ∣ K)
    (hD : ∀ d ∈ D, (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K)
    (hΔ : ∀ p : ℕ, p.Prime → ∀ i j : Fin r, i ≠ j → (p : ℤ) ∣ (h i : ℤ) - h j → p ∣ K) :
    let N := (Ioc X (2 * X)).filter (fun n => n % V = ν % V)
    let cp (d e : Fin r → ℕ) := ∀ i j, i ≠ j → (d i).Coprime (e j)
    ∑ n ∈ N, (∑ d ∈ D.filter (fun d => ∀ i, d i ∣ n + h i), lam d) ^ 2 ≤
      (X : ℝ) / V * (∑ d ∈ D, ∑ e ∈ D,
          if cp d e then lam d * lam e / (∏ i, (d i).lcm (e i) : ℕ) else 0) +
        (∑ d ∈ D, |lam d|) ^ 2 := by
  intro N cp
  have hexp : ∑ n ∈ N, (∑ d ∈ D.filter (fun d => ∀ i, d i ∣ n + h i), lam d) ^ 2 =
      ∑ d ∈ D, ∑ e ∈ D, lam d * lam e *
        ((N.filter (fun n => (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i))).card : ℝ) := by
    convert sq_expand N D lam (fun d n => ∀ i, d i ∣ n + h i)
  rw [hexp]
  have hterm : ∀ d ∈ D, ∀ e ∈ D, lam d * lam e *
      ((N.filter (fun n => (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i))).card : ℝ) ≤
      (X : ℝ) / V * (if cp d e then lam d * lam e / (∏ i, (d i).lcm (e i) : ℕ) else 0) +
        |lam d| * |lam e| := by
    intro d hd e he
    by_cases hc : cp d e
    · rw [if_pos hc]
      obtain ⟨c₀, hc₀⟩ := pair_set V ν K h d e hV hVK (hD d hd) (hD e he) hc
      have hfil : N.filter (fun n => (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) =
          (Ioc X (2 * X)).filter (fun n => n % (V * ∏ i, (d i).lcm (e i)) =
            c₀ % (V * ∏ i, (d i).lcm (e i))) := by
        ext n
        simp only [N, Finset.mem_filter]
        have h2 : (n % V = ν % V ∧ (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) ↔
            n % (V * ∏ i, (d i).lcm (e i)) = c₀ % (V * ∏ i, (d i).lcm (e i)) := by
          rw [← hc₀ n, forall_and]
        constructor
        · rintro ⟨⟨hn, hv⟩, hp1, hp2⟩; exact ⟨hn, h2.1 ⟨hv, hp1, hp2⟩⟩
        · rintro ⟨hn, hm⟩
          obtain ⟨hv, hp1, hp2⟩ := h2.2 hm
          exact ⟨⟨hn, hv⟩, hp1, hp2⟩
      have hq0 : 0 < ∏ i, (d i).lcm (e i) :=
        Finset.prod_pos fun i _ => Nat.lcm_pos ((hD d hd).1 i) ((hD e he).1 i)
      have hb := count_Ioc_mod X (V * ∏ i, (d i).lcm (e i)) c₀ (Nat.mul_pos hV hq0)
      rw [hfil]
      set q := ∏ i, (d i).lcm (e i) with hqdef
      set cardR : ℝ := (((Ioc X (2 * X)).filter (fun n => n % (V * q) = c₀ % (V * q))).card : ℝ)
        with hcardR
      have hVr : (V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
      have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
      have e1 : (X : ℝ) / V * (lam d * lam e / (q : ℝ)) =
          lam d * lam e * ((X : ℝ) / ((V * q : ℕ) : ℝ)) := by
        push_cast; field_simp
      rw [e1]
      have h3 : lam d * lam e * (cardR - (X : ℝ) / ((V * q : ℕ) : ℝ)) ≤ |lam d| * |lam e| := by
        calc lam d * lam e * (cardR - (X : ℝ) / ((V * q : ℕ) : ℝ))
            ≤ |lam d * lam e * (cardR - (X : ℝ) / ((V * q : ℕ) : ℝ))| := le_abs_self _
          _ = |lam d| * |lam e| * |cardR - (X : ℝ) / ((V * q : ℕ) : ℝ)| := by
            rw [abs_mul, abs_mul]
          _ ≤ |lam d| * |lam e| * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
          _ = |lam d| * |lam e| := mul_one _
      have h4 : lam d * lam e * cardR = lam d * lam e * ((X : ℝ) / ((V * q : ℕ) : ℝ)) +
          lam d * lam e * (cardR - (X : ℝ) / ((V * q : ℕ) : ℝ)) := by ring
      linarith
    · rw [if_neg hc, mul_zero, zero_add]
      have : N.filter (fun n => (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) = ∅ := by
        ext n
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, h1, h2⟩
        exact hc (noncp_false K h d e n (hD d hd).2.2 hΔ h1 h2)
      rw [this, Finset.card_empty, Nat.cast_zero, mul_zero]
      positivity
  calc ∑ d ∈ D, ∑ e ∈ D, lam d * lam e *
        ((N.filter (fun n => (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i))).card : ℝ)
      ≤ ∑ d ∈ D, ∑ e ∈ D, ((X : ℝ) / V *
          (if cp d e then lam d * lam e / (∏ i, (d i).lcm (e i) : ℕ) else 0) +
            |lam d| * |lam e|) :=
        Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => hterm d hd e he
    _ = _ := by
      rw [sq, Finset.sum_mul_sum]
      simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- Exact expansion of the sieve sum `S₂(i₀)` restricted to `n + h i₀` prime: only `d i₀ = e i₀ = 1`
survive, and each cross-coprime pair counts primes in one residue class modulo
`V * ∏ i, lcm (d i) (e i)`, with residue `≡ ν + h i₀ (mod V)` and coprime to the modulus. -/
lemma sieve_S2 {r : ℕ} (X V ν K R : ℕ) (h : Fin r → ℕ) (D : Finset (Fin r → ℕ))
    (lam : (Fin r → ℕ) → ℝ) (i₀ : Fin r) (hV : 0 < V) (hVK : V ∣ K)
    (hD : ∀ d ∈ D, (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K)
    (hDR : ∀ d ∈ D, ∀ i, d i ≤ R) (hRX : R < X)
    (hΔ : ∀ p : ℕ, p.Prime → ∀ i j : Fin r, i ≠ j → (p : ℤ) ∣ (h i : ℤ) - h j → p ∣ K)
    (hν : ∀ i, Nat.Coprime (ν + h i) V) :
    let N := (Ioc X (2 * X)).filter (fun n => n % V = ν % V)
    let cp (d e : Fin r → ℕ) := ∀ i j, i ≠ j → (d i).Coprime (e j)
    let cnt : ℕ → ℕ → ℝ := fun m c =>
      (((Ioc (X + h i₀) (2 * X + h i₀)).filter (fun p => p.Prime ∧ p % m = c % m)).card : ℝ)
    ∃ c : (Fin r → ℕ) → (Fin r → ℕ) → ℕ,
      (∀ d ∈ D, ∀ e ∈ D, d i₀ = 1 → e i₀ = 1 → cp d e →
        c d e % V = (ν + h i₀) % V ∧ Nat.Coprime (c d e) (V * ∏ i, (d i).lcm (e i))) ∧
      ∑ n ∈ N.filter (fun n => (n + h i₀).Prime),
          (∑ d ∈ D.filter (fun d => ∀ i, d i ∣ n + h i), lam d) ^ 2 =
        ∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
          if cp d e then lam d * lam e * cnt (V * ∏ i, (d i).lcm (e i)) (c d e) else 0 := by
  intro N cp cnt
  have key : ∀ d e : Fin r → ℕ, (d ∈ D ∧ e ∈ D ∧ cp d e) → ∃ c₀ : ℕ, ∀ n : ℕ,
      (n % V = ν % V ∧ ∀ i, d i ∣ n + h i ∧ e i ∣ n + h i) ↔
      n % (V * ∏ i, (d i).lcm (e i)) = c₀ % (V * ∏ i, (d i).lcm (e i)) :=
    fun d e hh => pair_set V ν K h d e hV hVK (hD d hh.1) (hD e hh.2.1) hh.2.2
  refine ⟨fun d e => if hh : (d ∈ D ∧ e ∈ D ∧ cp d e) then
    Classical.choose (key d e hh) + h i₀ else 0, ?_, ?_⟩
  · intro d hd e he hd1 he1 hc
    have hh : d ∈ D ∧ e ∈ D ∧ cp d e := ⟨hd, he, hc⟩
    simp only [dif_pos hh]
    have spec := Classical.choose_spec (key d e hh)
    set c₀ := Classical.choose (key d e hh) with hc₀
    obtain ⟨hv, hdv⟩ := (spec c₀).2 rfl
    have hmod : (c₀ + h i₀) ≡ (ν + h i₀) [MOD V] := Nat.ModEq.add_right _ hv
    refine ⟨hmod, ?_⟩
    apply Nat.Coprime.mul_right
    · have g := Nat.ModEq.gcd_eq hmod
      exact g.trans (hν i₀)
    · apply Nat.Coprime.prod_right
      intro i _
      by_cases hi : i = i₀
      · subst hi; rw [hd1, he1]; simp
      · apply Nat.coprime_of_dvd
        intro ℓ hℓ hℓ1 hℓ2
        have h1 : ℓ ∣ c₀ + h i := hℓ2.trans (Nat.lcm_dvd (hdv i).1 (hdv i).2)
        have h1' : (ℓ : ℤ) ∣ ((c₀ + h i : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 h1
        have h2' : (ℓ : ℤ) ∣ ((c₀ + h i₀ : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hℓ1
        have h3 : (ℓ : ℤ) ∣ (h i : ℤ) - h i₀ := by
          have := dvd_sub h1' h2'
          push_cast at this
          simpa using this
        have hK := hΔ ℓ hℓ i i₀ hi h3
        have hD1 := hD d hd
        have hD2 := hD e he
        rcases (Nat.Prime.dvd_mul hℓ).1 (hℓ2.trans (Nat.lcm_dvd_mul _ _)) with h5 | h5
        · exact hℓ.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hD1.2.2
            (h5.trans (Finset.dvd_prod_of_mem d (Finset.mem_univ i))) hK)
        · exact hℓ.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hD2.2.2
            (h5.trans (Finset.dvd_prod_of_mem e (Finset.mem_univ i))) hK)
  · have hN' : ∀ n ∈ N.filter (fun n => (n + h i₀).Prime),
        D.filter (fun d => ∀ i, d i ∣ n + h i) =
          (D.filter (fun d => d i₀ = 1)).filter (fun d => ∀ i, d i ∣ n + h i) := by
      intro n hn
      obtain ⟨hnN, hpr⟩ := Finset.mem_filter.1 hn
      have hX : X < n := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hnN).1).1
      ext d
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hdD, hdv⟩
        rcases (Nat.dvd_prime hpr).1 (hdv i₀) with h1 | h1
        · exact ⟨⟨hdD, h1⟩, hdv⟩
        · exfalso
          have := hDR d hdD i₀
          omega
      · rintro ⟨⟨hdD, _⟩, hdv⟩
        exact ⟨hdD, hdv⟩
    have e1 : ∑ n ∈ N.filter (fun n => (n + h i₀).Prime),
          (∑ d ∈ D.filter (fun d => ∀ i, d i ∣ n + h i), lam d) ^ 2 =
        ∑ n ∈ N.filter (fun n => (n + h i₀).Prime),
          (∑ d ∈ (D.filter (fun d => d i₀ = 1)).filter (fun d => ∀ i, d i ∣ n + h i), lam d) ^ 2 :=
      Finset.sum_congr rfl fun n hn => by rw [hN' n hn]
    have hexp : ∑ n ∈ N.filter (fun n => (n + h i₀).Prime),
          (∑ d ∈ (D.filter (fun d => d i₀ = 1)).filter (fun d => ∀ i, d i ∣ n + h i), lam d) ^ 2 =
        ∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
          lam d * lam e * (((N.filter (fun n => (n + h i₀).Prime)).filter
            (fun n => (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i))).card : ℝ) := by
      convert sq_expand (N.filter (fun n => (n + h i₀).Prime)) (D.filter (fun d => d i₀ = 1)) lam
        (fun d n => ∀ i, d i ∣ n + h i)
    rw [e1, hexp]
    refine Finset.sum_congr rfl fun d hd' => Finset.sum_congr rfl fun e he' => ?_
    obtain ⟨hd, hd1⟩ := Finset.mem_filter.1 hd'
    obtain ⟨he, he1⟩ := Finset.mem_filter.1 he'
    by_cases hc : cp d e
    · rw [if_pos hc]
      have hh : d ∈ D ∧ e ∈ D ∧ cp d e := ⟨hd, he, hc⟩
      simp only [dif_pos hh]
      have spec := Classical.choose_spec (key d e hh)
      set c₀ := Classical.choose (key d e hh) with hc₀
      have hiff : ∀ n, n ∈ (N.filter (fun n => (n + h i₀).Prime)).filter
            (fun n => (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) ↔
          (X < n ∧ n ≤ 2 * X) ∧ (n + h i₀).Prime ∧
            n % (V * ∏ i, (d i).lcm (e i)) = c₀ % (V * ∏ i, (d i).lcm (e i)) := by
        intro n
        simp only [N, Finset.mem_filter, Finset.mem_Ioc]
        have h2 : (n % V = ν % V ∧ (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) ↔
            n % (V * ∏ i, (d i).lcm (e i)) = c₀ % (V * ∏ i, (d i).lcm (e i)) := by
          rw [← spec n, forall_and]
        tauto
      have hshift : ∀ n, n % (V * ∏ i, (d i).lcm (e i)) = c₀ % (V * ∏ i, (d i).lcm (e i)) ↔
          (n + h i₀) % (V * ∏ i, (d i).lcm (e i)) = (c₀ + h i₀) % (V * ∏ i, (d i).lcm (e i)) :=
        fun n => ⟨fun hh => Nat.ModEq.add_right _ hh, fun hh => Nat.ModEq.add_right_cancel' _ hh⟩
      have hcard : (((N.filter (fun n => (n + h i₀).Prime)).filter
            (fun n => (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i))).card) =
          ((Ioc (X + h i₀) (2 * X + h i₀)).filter (fun p => p.Prime ∧
            p % (V * ∏ i, (d i).lcm (e i)) = (c₀ + h i₀) % (V * ∏ i, (d i).lcm (e i)))).card := by
        apply Finset.card_nbij' (fun n => n + h i₀) (fun p => p - h i₀)
        · intro n hn
          have := (hiff n).1 hn
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ioc]
          exact ⟨by omega, this.2.1, (hshift n).1 this.2.2⟩
        · intro p hp
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ioc] at hp
          obtain ⟨⟨hp1, hp2⟩, hp3, hp4⟩ := hp
          have hpn : p - h i₀ + h i₀ = p := by omega
          have h5 : (p - h i₀ + h i₀) % (V * ∏ i, (d i).lcm (e i)) =
              (c₀ + h i₀) % (V * ∏ i, (d i).lcm (e i)) := by rw [hpn]; exact hp4
          simp only [Finset.mem_coe]
          rw [hiff]
          refine ⟨⟨by omega, by omega⟩, ?_, (hshift _).2 h5⟩
          rw [hpn]; exact hp3
        · intro n _
          simp
        · intro p hp
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ioc] at hp
          show p - h i₀ + h i₀ = p
          omega
      show lam d * lam e * _ = lam d * lam e * (((Ioc (X + h i₀) (2 * X + h i₀)).filter
        (fun p => p.Prime ∧ p % (V * ∏ i, (d i).lcm (e i)) = (c₀ + h i₀) %
          (V * ∏ i, (d i).lcm (e i)))).card : ℝ)
      rw [hcard]
    · rw [if_neg hc]
      have : (N.filter (fun n => (n + h i₀).Prime)).filter
          (fun n => (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) = ∅ := by
        ext n
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, h1, h2⟩
        exact hc (noncp_false K h d e n (hD d hd).2.2 hΔ h1 h2)
      rw [this]; simp

/-- Properties of `q = ∏ i, lcm (d i) (e i)` for a cross-coprime pair of sieve tuples. -/
lemma lcm_prod_props {r : ℕ} (K : ℕ) (d e : Fin r → ℕ)
    (hd : (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K)
    (he : (∀ i, 1 ≤ e i) ∧ Squarefree (∏ i, e i) ∧ (∏ i, e i).Coprime K)
    (hcp : ∀ i j, i ≠ j → (d i).Coprime (e j)) :
    Squarefree (∏ i, (d i).lcm (e i)) ∧ (∏ i, (d i).lcm (e i)).Coprime K ∧
      ∏ i, (d i).lcm (e i) ≤ (∏ i, d i) * (∏ i, e i) ∧ 1 ≤ ∏ i, (d i).lcm (e i) := by
  obtain ⟨hd1, hd2, hd3⟩ := hd
  obtain ⟨he1, he2, he3⟩ := he
  have hl : ∀ i, 0 < (d i).lcm (e i) := fun i => Nat.lcm_pos (hd1 i) (he1 i)
  have hdvd : ∏ i, (d i).lcm (e i) ∣ (∏ i, d i) * (∏ i, e i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Nat.lcm_dvd_mul _ _
  have hpos : 0 < (∏ i, d i) * (∏ i, e i) :=
    Nat.mul_pos (Finset.prod_pos fun i _ => hd1 i) (Finset.prod_pos fun i _ => he1 i)
  refine ⟨?_, ?_, Nat.le_of_dvd hpos hdvd, Finset.prod_pos fun i _ => hl i⟩
  · apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i _ j _ hij
      show IsRelPrime _ _
      rw [← Nat.coprime_iff_isRelPrime]
      have h1 : Nat.Coprime (d i) (d j) := coprime_of_sqfree_prod d hd2 i j hij
      have h2 : Nat.Coprime (e i) (e j) := coprime_of_sqfree_prod e he2 i j hij
      have h3 : Nat.Coprime (d i) (e j) := hcp i j hij
      have h4 : Nat.Coprime (d j) (e i) := hcp j i hij.symm
      have h5 : Nat.Coprime (d i * e i) (d j * e j) :=
        Nat.Coprime.mul_left (Nat.Coprime.mul_right h1 h3) (Nat.Coprime.mul_right h4.symm h2)
      exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
        (Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _) h5)
    · intro i _
      exact sqfree_lcm (hd2.squarefree_of_dvd (Finset.dvd_prod_of_mem d (Finset.mem_univ i)))
        (he2.squarefree_of_dvd (Finset.dvd_prod_of_mem e (Finset.mem_univ i)))
  · exact Nat.Coprime.coprime_dvd_left hdvd (Nat.Coprime.mul_left hd3 he3)

/-- A residue `≡ a (mod V)` coprime to `V * q` always exists. -/
lemma exists_default_residue (V a : ℕ) (hV : 0 < V) (ha : Nat.Coprime a V) :
    ∃ f₀ : ℕ → ℕ, ∀ q, 1 ≤ q → f₀ q % V = a % V ∧ Nat.Coprime (f₀ q) (V * q) := by
  refine ⟨fun q => a + V * ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ a ∧ ¬ p ∣ V), p, ?_⟩
  intro q hq
  set t := ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ a ∧ ¬ p ∣ V), p with ht
  have hpt : ∀ p, p.Prime → p ∣ t → (p ∈ q.primeFactors ∧ ¬ p ∣ a ∧ ¬ p ∣ V) := by
    intro p hp hpd
    rw [ht, Prime.dvd_finsetProd_iff hp.prime] at hpd
    obtain ⟨p', hp', hpp'⟩ := hpd
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp'
    have : p = p' := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors h1)).1 hpp'
    subst this
    exact ⟨h1, h2⟩
  refine ⟨Nat.add_mul_mod_self_left a V t, ?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hp1 hp2
  rcases (Nat.Prime.dvd_mul hp).1 hp2 with hpV | hpq
  · have : p ∣ a := (Nat.dvd_add_left (dvd_mul_of_dvd_left hpV t)).1 hp1
    have := Nat.eq_one_of_dvd_coprimes ha this hpV
    exact hp.one_lt.ne' this
  · by_cases hpa : p ∣ a
    · have h1 : p ∣ V * t := (Nat.dvd_add_right hpa).1 hp1
      rcases (Nat.Prime.dvd_mul hp).1 h1 with h | h
      · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpa, h⟩ ha
      · exact (hpt p hp h).2.1 hpa
    · by_cases hpV : p ∣ V
      · have : p ∣ a := (Nat.dvd_add_left (dvd_mul_of_dvd_left hpV t)).1 hp1
        exact hpa this
      · have hpt' : p ∣ t := by
          rw [ht]
          exact Finset.dvd_prod_of_mem (fun p => p) (Finset.mem_filter.2
            ⟨Nat.mem_primeFactors.2 ⟨hp, hpq, (by omega : q ≠ 0)⟩, hpa, hpV⟩)
        have : p ∣ V * t := dvd_mul_of_dvd_right hpt' V
        exact hpa ((Nat.dvd_add_left this).1 hp1)

/-- Lower bound for `S₂(i₀)` from a Bombieri–Vinogradov estimate with divisor weights. -/
lemma S2_lower {r : ℕ} (V a : ℕ) (D : Finset (Fin r → ℕ)) (lam : (Fin r → ℕ) → ℝ) (i₀ : Fin r)
    (Λ πV Err : ℝ) (cnt : ℕ → ℕ → ℝ) (c : (Fin r → ℕ) → (Fin r → ℕ) → ℕ) (Qs : Finset ℕ)
    (hV : 0 < V) (ha : Nat.Coprime a V) (hπV : 0 ≤ πV)
    (hΛ : ∀ d ∈ D, |lam d| ≤ Λ)
    (hq : ∀ d ∈ D, ∀ e ∈ D, d i₀ = 1 → e i₀ = 1 → (∀ i j, i ≠ j → (d i).Coprime (e j)) →
      (∏ i, (d i).lcm (e i)) ∈ Qs ∧
      c d e % V = a % V ∧ Nat.Coprime (c d e) (V * ∏ i, (d i).lcm (e i)))
    (hQs : ∀ q ∈ Qs, Squarefree q ∧ 1 ≤ q)
    (hBV : ∀ f : ℕ → ℕ, (∀ q : ℕ, 1 ≤ q → f q % V = a % V ∧ Nat.Coprime (f q) (V * q)) →
      ∑ q ∈ Qs, ((4 ^ r : ℕ) : ℝ) ^ q.primeFactors.card *
        |cnt (V * q) (f q) - πV / (q.totient : ℝ)| ≤ Err) :
    let cp (d e : Fin r → ℕ) := ∀ i j, i ≠ j → (d i).Coprime (e j)
    πV * (∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
        if cp d e then lam d * lam e / (∏ i, (d i).lcm (e i)).totient else 0) - Λ ^ 2 * Err ≤
      ∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
        if cp d e then lam d * lam e * cnt (V * ∏ i, (d i).lcm (e i)) (c d e) else 0 := by
  intro cp
  obtain ⟨f₀, hf₀⟩ := exists_default_residue V a hV ha
  set D₁ := D.filter (fun d => d i₀ = 1) with hD₁
  set P : Finset ((Fin r → ℕ) × (Fin r → ℕ)) :=
    (D₁ ×ˢ D₁).filter (fun x => cp x.1 x.2) with hP
  set qf : (Fin r → ℕ) × (Fin r → ℕ) → ℕ := fun x => ∏ i, (x.1 i).lcm (x.2 i) with hqf
  set cc : (Fin r → ℕ) × (Fin r → ℕ) → ℕ := fun x => c x.1 x.2 with hcc
  have hPmem : ∀ x ∈ P, x.1 ∈ D ∧ x.2 ∈ D ∧ x.1 i₀ = 1 ∧ x.2 i₀ = 1 ∧ cp x.1 x.2 := by
    intro x hx
    simp only [hP, Finset.mem_filter, Finset.mem_product, hD₁] at hx
    tauto
  have hsum : ∀ F : (Fin r → ℕ) → (Fin r → ℕ) → ℝ,
      ∑ d ∈ D₁, ∑ e ∈ D₁, (if cp d e then F d e else 0) = ∑ x ∈ P, F x.1 x.2 := by
    intro F
    rw [hP, Finset.sum_filter (fun x : (Fin r → ℕ) × (Fin r → ℕ) => cp x.1 x.2), Finset.sum_product]
  rw [hsum (fun d e => lam d * lam e / ((∏ i, (d i).lcm (e i)).totient : ℝ)),
    hsum (fun d e => lam d * lam e * cnt (V * ∏ i, (d i).lcm (e i)) (c d e))]
  obtain ⟨f, hfsel, hfmax⟩ := exists_max_selector P qf cc
    (fun q c' => |cnt (V * q) c' - πV / (q.totient : ℝ)|) f₀
  have hf : ∀ q : ℕ, 1 ≤ q → f q % V = a % V ∧ Nat.Coprime (f q) (V * q) := by
    intro q hq1
    rcases hfsel q with h | ⟨x, hx, hxq, hfx⟩
    · rw [h]; exact hf₀ q hq1
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hPmem x hx
      obtain ⟨_, hc1, hc2⟩ := hq x.1 h1 x.2 h2 h3 h4 h5
      rw [hfx, ← hxq]; exact ⟨hc1, hc2⟩
  have hbv := hBV f hf
  have hfib := sum_le_fiber P qf Qs
    (fun x hx => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hPmem x hx
      exact (hq x.1 h1 x.2 h2 h3 h4 h5).1)
    (fun x => |lam x.1| * |lam x.2| * |cnt (V * qf x) (cc x) - πV / ((qf x).totient : ℝ)|)
    (fun q => Λ ^ 2 * |cnt (V * q) (f q) - πV / (q.totient : ℝ)|)
    (fun q => ((4 ^ r : ℕ) : ℝ) ^ q.primeFactors.card)
    (fun x hx => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hPmem x hx
      have hl1 := hΛ _ h1
      have hl2 := hΛ _ h2
      have hΛ0 : 0 ≤ Λ := le_trans (abs_nonneg _) hl1
      have := hfmax x hx
      calc |lam x.1| * |lam x.2| * |cnt (V * qf x) (cc x) - πV / ((qf x).totient : ℝ)|
          ≤ (Λ * Λ) * |cnt (V * qf x) (f (qf x)) - πV / ((qf x).totient : ℝ)| :=
            mul_le_mul (mul_le_mul hl1 hl2 (abs_nonneg _) hΛ0) this (abs_nonneg _)
              (mul_nonneg hΛ0 hΛ0)
        _ = Λ ^ 2 * _ := by ring)
    (fun q => mul_nonneg (sq_nonneg _) (abs_nonneg _))
    (fun q hqQ => by
      have hsq := (hQs q hqQ).1
      have hq0 : q ≠ 0 := by have := (hQs q hqQ).2; omega
      refine le_trans ?_ (pair_count r q hsq)
      refine Nat.cast_le.2 (Finset.card_le_card ?_)
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
      have hdv : ∀ i, (x.1 i).lcm (x.2 i) ∣ q := by
        intro i
        rw [← hx2]
        exact Finset.dvd_prod_of_mem (fun i => (x.1 i).lcm (x.2 i)) (Finset.mem_univ i)
      exact ⟨fun i => Nat.mem_divisors.2 ⟨(Nat.dvd_lcm_left _ _).trans (hdv i), hq0⟩,
        fun i => Nat.mem_divisors.2 ⟨(Nat.dvd_lcm_right _ _).trans (hdv i), hq0⟩⟩)
  have hrhs : ∑ q ∈ Qs, ((4 ^ r : ℕ) : ℝ) ^ q.primeFactors.card *
      (Λ ^ 2 * |cnt (V * q) (f q) - πV / (q.totient : ℝ)|) ≤ Λ ^ 2 * Err := by
    have : ∑ q ∈ Qs, ((4 ^ r : ℕ) : ℝ) ^ q.primeFactors.card *
        (Λ ^ 2 * |cnt (V * q) (f q) - πV / (q.totient : ℝ)|) =
        Λ ^ 2 * ∑ q ∈ Qs, ((4 ^ r : ℕ) : ℝ) ^ q.primeFactors.card *
        |cnt (V * q) (f q) - πV / (q.totient : ℝ)| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hbv (sq_nonneg _)
  have hlow : -(∑ x ∈ P, |lam x.1| * |lam x.2| *
      |cnt (V * qf x) (cc x) - πV / ((qf x).totient : ℝ)|) ≤
      ∑ x ∈ P, lam x.1 * lam x.2 * (cnt (V * qf x) (cc x) - πV / ((qf x).totient : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← abs_mul, ← abs_mul]
    exact neg_abs_le _
  have hsplit : ∑ x ∈ P, lam x.1 * lam x.2 * (cnt (V * qf x) (cc x) - πV / ((qf x).totient : ℝ)) =
      ∑ x ∈ P, lam x.1 * lam x.2 * cnt (V * qf x) (cc x) -
        πV * ∑ x ∈ P, lam x.1 * lam x.2 / ((qf x).totient : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  linarith

end CombSieve

section Params



/-- Choice of the residue `ν` modulo `W * ∏ p ∈ S, p` making every `ν + h i` coprime to it. -/
lemma exists_nu {r : ℕ} (W b : ℕ) (S : Finset ℕ) (h : Fin r → ℕ) (hW : 0 < W)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ W)
    (hadm : ∀ p : ℕ, p.Prime → ∃ ρ : ℕ, ∀ i : Fin r, h i % p ≠ ρ % p)
    (hcop : ∀ i, Nat.Coprime (b + h i) W) :
    ∃ ν : ℕ, ν % W = b % W ∧ ∀ i, Nat.Coprime (ν + h i) (W * ∏ p ∈ S, p) := by
  have key : ∃ ν : ℕ, ν % W = b % W ∧ ∀ p ∈ S, ∀ i, ¬ p ∣ ν + h i := by
    have hρ : ∀ p ∈ S, ∃ ρ : ℕ, ∀ i : Fin r, h i % p ≠ ρ % p := fun p hp => hadm p (hS p hp).1
    choose! ρ hρ using hρ
    have hS0 : (0 : ℕ) ∉ S := fun h0 => (hS 0 h0).1.ne_zero rfl
    let a : ℕ → ℕ := fun q => if q = 0 then b else q - ρ q % q
    let s : ℕ → ℕ := fun q => if q = 0 then W else q
    have hs : ∀ q ∈ insert 0 S, s q ≠ 0 := by
      intro q hq
      by_cases h0 : q = 0
      · simp [s, h0]; omega
      · simp [s, h0]
    have pp : Set.Pairwise (↑(insert 0 S) : Set ℕ) (Function.onFun Nat.Coprime s) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      simp only [Function.onFun]
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · have := hS y hy
        have hy0 : y ≠ 0 := this.1.ne_zero
        simp only [s, hy0, if_false, if_true]
        exact ((Nat.Prime.coprime_iff_not_dvd this.1).2 this.2).symm
      · have := hS x hx
        have hx0 : x ≠ 0 := this.1.ne_zero
        simp only [s, hx0, if_false, if_true]
        exact ((Nat.Prime.coprime_iff_not_dvd this.1).2 this.2)
      · have h1 := hS x hx
        have h2 := hS y hy
        simp only [s, h1.1.ne_zero, h2.1.ne_zero, if_false]
        exact (Nat.coprime_primes h1.1 h2.1).2 hxy
    obtain ⟨ν, hν⟩ := Nat.chineseRemainderOfFinset a s (insert 0 S) hs pp
    refine ⟨ν, ?_, ?_⟩
    · have := hν 0 (Finset.mem_insert_self _ _)
      simp only [a, s, if_true] at this
      exact this
    · intro p hp i hdvd
      have hν' := hν p (Finset.mem_insert_of_mem hp)
      have hp' := hS p hp
      have hp0 : p ≠ 0 := hp'.1.ne_zero
      simp only [a, s, hp0, if_false] at hν'
      have hpos : 0 < p := hp'.1.pos
      have hr : ρ p % p < p := Nat.mod_lt _ hpos
      have h1 : ν + h i ≡ (p - ρ p % p) + h i [MOD p] := Nat.ModEq.add_right _ hν'
      have h2 : (p - ρ p % p) + h i + ρ p % p ≡ 0 + ρ p % p [MOD p] := by
        apply Nat.ModEq.add_right
        exact h1.symm.trans ((Nat.modEq_zero_iff_dvd).2 hdvd)
      have h3 : (p - ρ p % p) + h i + ρ p % p = p + h i := by omega
      rw [h3] at h2
      have h4 : p + h i ≡ h i [MOD p] := by
        simpa using (Nat.add_modEq_left (n := p) (a := h i))
      have h5 : h i ≡ 0 + ρ p % p [MOD p] := h4.symm.trans h2
      apply hρ p hp i
      have := h5
      unfold Nat.ModEq at this
      simpa using this
  obtain ⟨ν, hν1, hν2⟩ := key
  refine ⟨ν, hν1, fun i => ?_⟩
  apply Nat.Coprime.mul_right
  · have : ν + h i ≡ b + h i [MOD W] := Nat.ModEq.add_right _ hν1
    exact (Nat.ModEq.gcd_eq this).trans (hcop i)
  · apply Nat.Coprime.prod_right
    intro p hp
    exact ((Nat.Prime.coprime_iff_not_dvd (hS p hp).1).2 (hν2 p hp i)).symm

lemma squarefree_mul_prod (W : ℕ) (S : Finset ℕ) (hW : Squarefree W)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ W) : Squarefree (W * ∏ p ∈ S, p) := by
  have hprod : Squarefree (∏ p ∈ S, p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
      have hS' : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ W := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      refine ⟨?_, (hS a (Finset.mem_insert_self _ _)).1.squarefree, ih hS'⟩
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes (hS a (Finset.mem_insert_self _ _)).1 (hS' p hp).1).2
        (fun h => ha (h ▸ hp))
  rw [Nat.squarefree_mul_iff]
  refine ⟨?_, hW, hprod⟩
  apply Nat.Coprime.prod_right
  intro p hp
  exact ((Nat.Prime.coprime_iff_not_dvd (hS p hp).1).2 (hS p hp).2).symm

lemma totient_div_eq_prod (n : ℕ) (hn : 0 < n) :
    (n.totient : ℝ) / n = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
    have := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
    push_cast at this
    simpa [one_div] using this
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [h]; field_simp

lemma totient_ratio_eq (V K : ℕ) (hV : 0 < V) (hK : 0 < K) (hVK : V ∣ K) :
    (K.totient : ℝ) / K * ((V : ℝ) / V.totient) =
      ∏ p ∈ K.primeFactors \ V.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hsub : V.primeFactors ⊆ K.primeFactors := Nat.primeFactors_mono hVK hK.ne'
  rw [totient_div_eq_prod K hK]
  have hV' : (V : ℝ) / V.totient = (∏ p ∈ V.primeFactors, (1 - 1 / (p : ℝ)))⁻¹ := by
    rw [← totient_div_eq_prod V hV, inv_div]
  rw [hV', ← Finset.prod_sdiff hsub]
  have hne : ∏ p ∈ V.primeFactors, (1 - 1 / (p : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro p hp
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast h2
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  field_simp

/-- Weierstrass product inequality. -/
lemma one_sub_sum_le_prod (T : Finset ℕ) (hT : ∀ p ∈ T, 1 ≤ p) :
    1 - ∑ p ∈ T, 1 / (p : ℝ) ≤ ∏ p ∈ T, (1 - 1 / (p : ℝ)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have ih' := ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
    have ha1 : 1 ≤ a := hT a (Finset.mem_insert_self _ _)
    have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hx0 : 0 < 1 / (a : ℝ) := by positivity
    have hx1 : 1 / (a : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact ha1'
    have hSig : 0 ≤ ∑ p ∈ T, 1 / (p : ℝ) := Finset.sum_nonneg (fun p _ => by positivity)
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 ih'), mul_nonneg hx0.le hSig]

lemma card_primeFactors_le_logb (n : ℕ) (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ Real.logb 2 n := by
  have h1 : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have h3 : (2 : ℝ) ^ n.primeFactors.card ≤ n := by exact_mod_cast h1.trans h2
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hn), Real.rpow_natCast]
  exact h3

lemma sum_inv_large_primeFactors_le (n D₀ : ℕ) (hn : 1 ≤ n) (hD : 0 < D₀) :
    ∑ p ∈ n.primeFactors.filter (fun p => D₀ < p), 1 / (p : ℝ) ≤ Real.logb 2 n / D₀ := by
  have hc := card_primeFactors_le_logb n hn
  have hD' : (0 : ℝ) < D₀ := by exact_mod_cast hD
  have h1 : ∑ p ∈ n.primeFactors.filter (fun p => D₀ < p), 1 / (p : ℝ) ≤
      ((n.primeFactors.filter (fun p => D₀ < p)).card : ℝ) * (1 / (D₀ : ℝ)) := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    have : (D₀ : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.le
    exact one_div_le_one_div_of_le hD' this
  have h2 : ((n.primeFactors.filter (fun p => D₀ < p)).card : ℝ) ≤ n.primeFactors.card := by
    exact_mod_cast Finset.card_filter_le _ _
  calc _ ≤ _ := h1
    _ ≤ (n.primeFactors.card : ℝ) * (1 / (D₀ : ℝ)) := by gcongr
    _ ≤ Real.logb 2 n * (1 / (D₀ : ℝ)) := by gcongr
    _ = _ := by ring

lemma tele_eq (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 2 N, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) = 1 - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [add_sub_cancel_right]
    field_simp
    ring

lemma tele (N : ℕ) : ∑ m ∈ Finset.Icc 2 N, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [tele_eq N hN]
    have : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith

lemma sum_inv_pred_le (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) - 1) ≤ ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) + 1 := by
  have hsub : Nat.primesLE N ⊆ Finset.Icc 2 N := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    exact Finset.mem_Icc.2 ⟨hp.2.two_le, hp.1⟩
  have h1 : ∑ p ∈ Nat.primesLE N, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤
      ∑ m ∈ Finset.Icc 2 N, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro m hm _
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.1 hm).1
    have := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < m - 1) (by linarith : (m : ℝ) - 1 ≤ m)
    linarith
  have h2 := tele N
  rw [Finset.sum_sub_distrib] at h1
  linarith

lemma sum_log_div_pred_le (K N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ K.primeFactors, Real.log p / ((p : ℝ) - 1) ≤
      Real.log N * ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) - 1) +
        ((K.primeFactors.filter (fun p => N < p)).card : ℝ) := by
  rw [← Finset.sum_filter_add_sum_filter_not K.primeFactors (fun p => N < p)]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have part2 : ∑ p ∈ K.primeFactors.filter (fun p => N < p), Real.log p / ((p : ℝ) - 1) ≤
      ((K.primeFactors.filter (fun p => N < p)).card : ℝ) := by
    have key := Finset.sum_le_card_nsmul (K.primeFactors.filter (fun p => N < p))
      (fun p => Real.log p / ((p : ℝ) - 1)) 1 ?_
    · simpa using key
    intro p hp
    have hpN := (Finset.mem_filter.1 hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hN.trans hpN.le
    rw [div_le_one (by linarith)]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < p)
    linarith
  have part1 : ∑ p ∈ K.primeFactors.filter (fun p => ¬ N < p), Real.log p / ((p : ℝ) - 1) ≤
      Real.log N * ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) - 1) := by
    calc _ ≤ ∑ p ∈ K.primeFactors.filter (fun p => ¬ N < p), Real.log N * (1 / ((p : ℝ) - 1)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' := Finset.mem_filter.1 hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp'.1).two_le
          have hpN : (p : ℝ) ≤ N := by exact_mod_cast not_lt.1 hp'.2
          have : Real.log p ≤ Real.log N := Real.log_le_log (by linarith) hpN
          have h3 : 0 < (p : ℝ) - 1 := by linarith
          rw [← div_eq_mul_one_div]
          exact div_le_div_of_nonneg_right this h3.le
      _ = Real.log N * ∑ p ∈ K.primeFactors.filter (fun p => ¬ N < p), 1 / ((p : ℝ) - 1) := by
          rw [Finset.mul_sum]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by linarith))
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            have hp' := Finset.mem_filter.1 hp
            rw [Nat.mem_primesLE]
            exact ⟨not_lt.1 hp'.2, Nat.prime_of_mem_primeFactors hp'.1⟩
          · intro p hp _
            rw [Nat.mem_primesLE] at hp
            have : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
            have : 0 < (p : ℝ) - 1 := by linarith
            positivity
  linarith

/-- `∏_{p ≤ N} (1 - 1/p) ≥ exp(-2 ∑_{p ≤ N} 1/p)`, and the same for any set of primes. -/
lemma prod_one_sub_ge_exp (T : Finset ℕ) (hT : ∀ p ∈ T, 2 ≤ p) :
    Real.exp (-2 * ∑ p ∈ T, 1 / (p : ℝ)) ≤ ∏ p ∈ T, (1 - 1 / (p : ℝ)) := by
  have hex : ∀ p ∈ T, Real.exp (-2 * (1 / (p : ℝ))) ≤ 1 - 1 / (p : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hT p hp
    have hx0 : 0 < 1 / (p : ℝ) := by positivity
    have hx1 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    set x := 1 / (p : ℝ)
    have e := Real.add_one_le_exp (2 * x)
    have : -2 * x = -(2 * x) := by ring
    rw [this, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod (fun p _ => (Real.exp_pos _).le) hex

end Params

section Final



set_option maxHeartbeats 1000000 in
/-- The final comparison `S₁ < ∑ᵢ S₂(i)` of the Maynard sieve, from the individual estimates. -/
lemma final_ineq {r : ℕ} (hr : 16 ≤ r)
    (X V φV L A κ α_s a γ d₁ S1g S2g Q1 S1 Λ Sl D₀ E₀ : ℝ) (Q2 πv S2 : Fin r → ℝ)
    (hX : 0 < X) (hV : 0 < V) (hφV : 0 < φV) (hL : 1 < L) (hκ : 0 < κ) (hα : 0 < α_s)
    (hγ : 0 < γ) (ha : 0 ≤ a) (hca : 20 ≤ κ * α_s * a) (hD₀ : 24 ≤ D₀) (hE₀ : 0 ≤ E₀)
    (h1 : S1 ≤ X / V * Q1 + Sl ^ 2)
    (h2 : ∀ i, πv i * Q2 i - Λ ^ 2 * X / (φV * L ^ A) ≤ S2 i)
    (h3 : |Q1 - S2g ^ r| ≤ (20 * (r : ℝ) ^ 2 / D₀ + 20 / √(r : ℝ)) * S2g ^ r)
    (h4 : ∀ i, |Q2 i - S2g ^ (r - 1) * S1g ^ 2| ≤
      (200 * (r : ℝ) ^ 2 / D₀ + 20 / √(r : ℝ)) * (S2g ^ (r - 1) * S1g ^ 2))
    (h5 : ∀ i, X / (2 * φV * L) ≤ πv i)
    (h6 : κ * α_s * a - 2 ≤ S1g)
    (h7 : S2g ≤ (1 + 2 / D₀) * κ * α_s * γ + 2 * (E₀ + 2))
    (h8 : κ * α_s * γ - 2 ≤ S2g)
    (h9 : d₁ * Real.log r * γ ≤ a ^ 2)
    (h10 : (r : ℝ) * α_s = L / 10)
    (h11 : 2 / 5 ≤ κ * (V / φV))
    (h12 : 20 * (r : ℝ) ^ 2 / D₀ + 20 / √(r : ℝ) ≤ 1 / 2)
    (h12' : 200 * (r : ℝ) ^ 2 / D₀ + 20 / √(r : ℝ) ≤ 1 / 2)
    (h13 : 2000 ≤ d₁ * Real.log r)
    (h14 : 1000 * (E₀ + 2) ≤ κ * α_s * γ) (h14' : 1000 ≤ κ * α_s * γ)
    (h15 : (r : ℝ) * (Λ ^ 2 * X / (φV * L ^ A)) ≤ (1 / 10) * (X / V * S2g ^ r))
    (h16 : Sl ^ 2 ≤ (1 / 10) * (X / V * S2g ^ r)) :
    S1 < ∑ i, S2 i := by
  have hr0 : (0 : ℝ) < r := by have : (16 : ℝ) ≤ r := by exact_mod_cast hr
                               linarith
  have hc : 0 < κ * α_s := mul_pos hκ hα
  set c := κ * α_s with hcdef
  have ht : 1000 ≤ c * γ := h14'
  -- S2g bounds
  have hD2 : 2 / D₀ ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hS2pos : 998 ≤ S2g := by linarith
  have hS2up : S2g ≤ 109 / 100 * (c * γ) := by
    have h1 : (1 + 2 / D₀) * κ * α_s * γ = (1 + 2 / D₀) * (c * γ) := by rw [hcdef]; ring
    have h2 : (1 + 2 / D₀) * (c * γ) ≤ (13 / 12) * (c * γ) := by
      have : 0 ≤ c * γ := by linarith
      nlinarith
    linarith
  -- S1g bounds
  have ha2 : 2000 * γ ≤ a ^ 2 := by
    have : 2000 * γ ≤ d₁ * Real.log r * γ := by nlinarith
    linarith
  have hS1 : 9 / 10 * (c * a) ≤ S1g := by linarith
  have hS1sq : 81 / 100 * (c * a) ^ 2 ≤ S1g ^ 2 := by
    have : 0 ≤ 9 / 10 * (c * a) := by linarith
    nlinarith
  have hS1sq2 : 1620 * (c * (c * γ)) ≤ S1g ^ 2 := by
    have : (c * a) ^ 2 = c ^ 2 * a ^ 2 := by ring
    have h3 : c ^ 2 * (2000 * γ) ≤ c ^ 2 * a ^ 2 := by gcongr
    have e : 1620 * (c * (c * γ)) = 81 / 100 * (c ^ 2 * (2000 * γ)) := by ring
    linarith
  have hκV : 2 / 5 * φV ≤ κ * V := by
    have := h11
    rw [← mul_div_assoc, le_div_iff₀ hφV] at this
    linarith
  have hVS : 648 * φV * α_s * (c * γ) ≤ V * S1g ^ 2 := by
    have h1 : V * (1620 * (c * (c * γ))) ≤ V * S1g ^ 2 := by gcongr
    have h2 : V * (1620 * (c * (c * γ))) = 1620 * (κ * V) * α_s * (c * γ) := by rw [hcdef]; ring
    have h3 : (2 / 5 * φV) * (1620 * α_s * (c * γ)) ≤ (κ * V) * (1620 * α_s * (c * γ)) :=
      mul_le_mul_of_nonneg_right hκV (by positivity)
    have e1 : 1620 * (κ * V) * α_s * (c * γ) = (κ * V) * (1620 * α_s * (c * γ)) := by ring
    have e2 : 648 * φV * α_s * (c * γ) = (2 / 5 * φV) * (1620 * α_s * (c * γ)) := by ring
    linarith
  -- main
  set G := S2g ^ (r - 1) with hG
  have hGpos : 0 < G := by positivity
  have hSr : S2g ^ r = G * S2g := by
    rw [hG, ← pow_succ]; congr 1; omega
  have hL : L = 10 * r * α_s := by linarith
  have hkey : 68 / 10 * φV * L * S2g < r * V * S1g ^ 2 := by
    rw [hL]
    have : 68 / 10 * φV * (10 * r * α_s) * S2g ≤ 68 * φV * r * α_s * (109 / 100 * (c * γ)) := by
      have : 0 ≤ 68 * φV * r * α_s := by positivity
      calc _ = 68 * φV * r * α_s * S2g := by ring
        _ ≤ _ := by gcongr
    have h2 : 0 < r * (φV * α_s * (c * γ)) := by positivity
    nlinarith
  have hmain : 17 / 10 * (X / V * (G * S2g)) < r * (X / (2 * φV * L)) * (G * S1g ^ 2 / 2) := by
    have hL0 : 0 < L := by linarith
    have : r * (X / (2 * φV * L)) * (G * S1g ^ 2 / 2) - 17 / 10 * (X / V * (G * S2g))
        = X * G / (4 * φV * L * V) * (r * V * S1g ^ 2 - 68 / 10 * φV * L * S2g) := by
      field_simp; ring
    have h2 : 0 < X * G / (4 * φV * L * V) * (r * V * S1g ^ 2 - 68 / 10 * φV * L * S2g) := by
      apply mul_pos (by positivity); linarith
    linarith
  -- bounds
  have hS2gr : 0 ≤ S2g ^ r := by positivity
  have hQ1 : Q1 ≤ 3 / 2 * S2g ^ r := by
    have := (abs_le.1 h3).2; nlinarith
  have hP : 0 ≤ G * S1g ^ 2 := by positivity
  have hQ2 : ∀ i, 1 / 2 * (G * S1g ^ 2) ≤ Q2 i := by
    intro i
    have := (abs_le.1 (h4 i)).1; nlinarith
  have hS2i : ∀ i, X / (2 * φV * L) * (1 / 2 * (G * S1g ^ 2)) - Λ ^ 2 * X / (φV * L ^ A) ≤ S2 i := by
    intro i
    have h5i := h5 i
    have hX0 : 0 ≤ X / (2 * φV * L) := by positivity
    have : X / (2 * φV * L) * (1 / 2 * (G * S1g ^ 2)) ≤ πv i * Q2 i := by
      have hq := hQ2 i
      have : 0 ≤ 1 / 2 * (G * S1g ^ 2) := by positivity
      calc _ ≤ πv i * (1 / 2 * (G * S1g ^ 2)) := by
            apply mul_le_mul_of_nonneg_right _ this
            have : X / (2 * φV * L) = X / (2 * φV * L) := rfl
            exact h5i
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left hq (le_trans hX0 h5i)
    linarith [h2 i]
  have hsum : (r : ℝ) * (X / (2 * φV * L) * (1 / 2 * (G * S1g ^ 2)) - Λ ^ 2 * X / (φV * L ^ A))
      ≤ ∑ i, S2 i := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) => hS2i i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have hS1u : S1 ≤ X / V * (3 / 2 * S2g ^ r) + 1 / 10 * (X / V * S2g ^ r) := by
    have : X / V * Q1 ≤ X / V * (3 / 2 * S2g ^ r) := by gcongr
    linarith
  have h15' : (r : ℝ) * (Λ ^ 2 * X / (φV * L ^ A)) ≤ (1 / 10) * (X / V * S2g ^ r) := by
    have : Λ ^ 2 * X / (φV * L ^ A) = Λ ^ 2 * X / (φV * L ^ A) := rfl
    exact h15
  rw [hSr] at hS1u h15'
  rw [mul_sub] at hsum
  linarith

end Final

section Fgkmt



-- Adapted from reductions/Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H4.R1.lean (Apache-2.0).
private lemma lam_and_D_bounds {r K D₀ R : ℕ} {α_s L U : ℝ} {g : ℝ → ℝ}
    (hH1_2 : ∀ A B : ℕ, 2 ≤ A → A ≤ B →
      ∑ p ∈ Nat.primesLE B \ Nat.primesLE A, (1 : ℝ) / p ≤
        log (log B) - log (log A) + 5)
    (hH1_3 : ∀ (K D₀ : ℕ) (α_s M : ℝ) (h : ℝ → ℝ),
      2 ≤ D₀ → 0 < α_s → 0 < M → (∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K) →
      Measurable h → (∀ u, 0 ≤ h u ∧ h u ≤ 1) → AntitoneOn h (Set.Ici 0) →
      (∀ u, u < 0 ∨ M ≤ u → h u = 0) →
      let U_s := (Icc 1 ⌊exp (M * α_s)⌋₊).filter (fun n => Squarefree n ∧ n.Coprime K)
      let E₀ := 1 + ∑ p ∈ K.primeFactors, log p / ((p : ℝ) - 1)
      ((K.totient : ℝ) / K) * α_s * (∫ u : ℝ, h u) - 2 ≤
        ∑ n ∈ U_s, h (log n / α_s) / n.totient ∧
      ∑ n ∈ U_s, h (log n / α_s) / n.totient ≤
        (1 + 2 / (D₀ : ℝ)) * ((K.totient : ℝ) / K) * α_s * (∫ u : ℝ, h u) + 2 * (E₀ + 2) ∧
      ∀ k : ℕ, 1 ≤ k →
        ∑ n ∈ U_s, (log n / α_s) ^ k * h (log n / α_s) / n.totient ≤
          (1 + 2 * ((k + 1 : ℕ) : ℝ) / D₀) * ((K.totient : ℝ) / K) * α_s *
            (∫ u : ℝ, u ^ k * h u) + 2 * M ^ k * (E₀ + 2))
    (hr16 : 16 ≤ r) (hD6 : 6 ≤ D₀) (hD_le_R : D₀ ≤ R)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    (hα : 0 < α_s) (hR_eq : R = ⌊exp ((r : ℝ) * α_s)⌋₊)
    (hrα_eq : (r : ℝ) * α_s = L / 10)
    (hU10 : 10 ≤ U) (hL_eq : log L = U) (hL1000 : 1000 ≤ L)
    (hE0_le : 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) ≤ 4 * U ^ 2 + 2)
    (hU2_le : 8 * U ^ 2 + 8 ≤ L / 2)
    (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1) :
    let D := (Fintype.piFinset (fun _ : Fin r => Icc 1 R)).filter
      (fun d => Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K ∧ ∏ i, d i ≤ R)
    let y : (Fin r → ℕ) → ℝ := fun d => ∏ i, g (log (d i) / α_s)
    let lam : (Fin r → ℕ) → ℝ := fun d =>
      (ArithmeticFunction.moebius (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
        ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / (∏ i, w i).totient
    (∀ d ∈ D, |lam d| ≤ exp (2 * (U + 5) + (r : ℝ) * U)) ∧
    ∑ d ∈ D, |lam d| ≤ (R : ℝ) * exp (2 * (U + 5) + 2 * (r : ℝ) * U) := by
  intro D y lam
  set S_sqf := (Icc 1 R).filter (fun n => Squarefree n ∧ n.Coprime K)
  -- Step 1: Bound ∑ n ∈ S_sqf, 1 / φ(n) ≤ L using H1_3 on 1_{[0, r+1)}!
  have hS_sqf_le_L : ∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ) ≤ L := by
    let M1 : ℝ := (r : ℝ) + 1
    let h1 : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) M1) (fun _ => (1 : ℝ))
    have hM1_pos : 0 < M1 := by positivity
    have hh1_meas : Measurable h1 := measurable_const.indicator measurableSet_Ico
    have hh1_01 : ∀ u, 0 ≤ h1 u ∧ h1 u ≤ 1 := fun u => by
      dsimp only [h1, Set.indicator]; split_ifs <;> norm_num
    have hh1_anti : AntitoneOn h1 (Set.Ici 0) := by
      intro a ha b hb hab
      dsimp only [h1, Set.indicator, Set.mem_Ico]
      by_cases hbM : b < M1
      · rw [if_pos ⟨hb, hbM⟩, if_pos ⟨ha, hab.trans_lt hbM⟩]
      · rw [if_neg (fun h => hbM h.2)]; split_ifs <;> norm_num
    have hh1_supp : ∀ u, u < 0 ∨ M1 ≤ u → h1 u = 0 := fun u hu => by
      dsimp only [h1, Set.indicator, Set.mem_Ico]
      rw [if_neg]; rintro ⟨h0, hM⟩; rcases hu with h | h <;> linarith
    have hint1 : ∫ u : ℝ, h1 u = M1 := by
      dsimp only [h1]
      rw [MeasureTheory.integral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const,
        smul_eq_mul, mul_one, Real.volume_real_Ico_of_le hM1_pos.le, sub_zero]
    have hbd := (hH1_3 K D₀ α_s M1 h1 (by omega) hα hM1_pos hK_primes hh1_meas hh1_01 hh1_anti hh1_supp).2.1
    rw [hint1] at hbd
    have hR_le_M1 : R ≤ ⌊exp (M1 * α_s)⌋₊ := by
      rw [hR_eq]; apply Nat.floor_mono; apply exp_le_exp.mpr
      dsimp only [M1]; nlinarith
    have hsub : S_sqf ⊆ (Icc 1 ⌊exp (M1 * α_s)⌋₊).filter (fun n => Squarefree n ∧ n.Coprime K) := by
      intro n hn
      rw [mem_filter, mem_Icc] at hn ⊢
      exact ⟨⟨hn.1.1, hn.1.2.trans hR_le_M1⟩, hn.2⟩
    have hsum_le : ∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ) ≤
        ∑ n ∈ (Icc 1 ⌊exp (M1 * α_s)⌋₊).filter (fun n => Squarefree n ∧ n.Coprime K),
          h1 (log n / α_s) / n.totient := by
      have hterm : ∀ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ) = h1 (log n / α_s) / n.totient := by
        intro n hn
        have hnI := mem_Icc.mp (mem_filter.mp hn).1
        have hnn : 0 ≤ log (n : ℝ) / α_s := div_nonneg (log_nonneg (by exact_mod_cast hnI.1)) hα.le
        have hlt : log (n : ℝ) / α_s < M1 := by
          have hn_le : (n : ℝ) ≤ exp ((r : ℝ) * α_s) := by
            have h1 : (n : ℝ) ≤ (R : ℝ) := by exact_mod_cast hnI.2
            rw [hR_eq] at h1
            exact h1.trans (Nat.floor_le (exp_nonneg _))
          have hlog_le : log (n : ℝ) / α_s ≤ (r : ℝ) := by
            rw [div_le_iff₀ hα]
            exact (log_le_iff_le_exp (by exact_mod_cast hnI.1)).mpr hn_le
          dsimp only [M1]; linarith
        dsimp only [h1, Set.indicator, Set.mem_Ico]
        rw [if_pos ⟨hnn, hlt⟩]
      rw [sum_congr rfl hterm]
      exact sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => div_nonneg (hh1_01 _).1 (Nat.cast_nonneg _)
    have hKfrac_le1 : (K.totient : ℝ) / (K : ℝ) ≤ 1 := by
      by_cases hK0 : K = 0
      · simp [hK0]
      · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hK0)]
        exact_mod_cast Nat.totient_le K
    have hD_le : 1 + 2 / (D₀ : ℝ) ≤ 2 := by
      have : (2 : ℝ) / (D₀ : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < D₀))]
        exact_mod_cast (by omega : 2 ≤ D₀)
      linarith
    have hM1α : α_s * M1 ≤ L / 5 := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      have hα_le : α_s ≤ L / 10 := by
        have h1 : α_s ≤ (r : ℝ) * α_s := le_mul_of_one_le_left hα.le hr1
        linarith
      dsimp only [M1]; nlinarith
    have hmain_le : (1 + 2 / (D₀ : ℝ)) * ((K.totient : ℝ) / (K : ℝ)) * α_s * M1 ≤ L / 2 := by
      have h1 : ((K.totient : ℝ) / (K : ℝ)) * (α_s * M1) ≤ 1 * (L / 5) :=
        mul_le_mul hKfrac_le1 hM1α (by positivity) (by positivity)
      rw [one_mul] at h1
      have h2 : (1 + 2 / (D₀ : ℝ)) * (((K.totient : ℝ) / (K : ℝ)) * (α_s * M1)) ≤ 2 * (L / 5) :=
        mul_le_mul hD_le h1 (by positivity) (by positivity)
      linarith [show (1 + 2 / (D₀ : ℝ)) * ((K.totient : ℝ) / (K : ℝ)) * α_s * M1 =
        (1 + 2 / (D₀ : ℝ)) * (((K.totient : ℝ) / (K : ℝ)) * (α_s * M1)) by ring]
    linarith
  have hS_sqf_pow : (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r ≤ exp ((r : ℝ) * U) := by
    have hL_eq_exp : L = exp U := by rw [← hL_eq, exp_log (by linarith)]
    calc (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r
        ≤ L ^ r := pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hS_sqf_le_L r
      _ = (exp U) ^ r := by rw [hL_eq_exp]
      _ = exp ((r : ℝ) * U) := (exp_nat_mul U r).symm
  -- Helper: totient of product of squarefree tuple = product of totients
  have htot_prod : ∀ {f : Fin r → ℕ}, (∀ i, 1 ≤ f i) → Squarefree (∏ i, f i) →
      (∏ i, f i).totient = ∏ i, (f i).totient := by
    intro f _ hsq
    have hcop : ∀ i j : Fin r, i ≠ j → (f i).Coprime (f j) := by
      intro i j hij
      have hdvd : f i * f j ∣ ∏ k, f k := by
        rw [← prod_pair hij]; exact prod_dvd_prod_of_subset _ _ f (subset_univ _)
      exact (Nat.squarefree_mul_iff.mp (hsq.squarefree_of_dvd hdvd)).1
    have haux : ∀ s : Finset (Fin r), (∏ i ∈ s, f i).totient = ∏ i ∈ s, (f i).totient := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [prod_insert hi, prod_insert hi, Nat.totient_mul
          (Nat.coprime_prod_right_iff.mpr fun j hj => hcop i j (fun heq => hi (heq ▸ hj))), ih]
    exact haux univ
  -- Step 2: Bound |lam d| for every d ∈ D!
  have hlam_bd : ∀ d ∈ D, |lam d| ≤ exp (2 * (U + 5) + (r : ℝ) * U) := by
    intro d hd
    have hdf := mem_filter.mp hd
    have hd_pos : ∀ i, 1 ≤ d i := fun i => (mem_Icc.mp ((Fintype.mem_piFinset.mp hdf.1) i)).1
    have hd_sqf : Squarefree (∏ i, d i) := hdf.2.1
    have hd_cop : (∏ i, d i).Coprime K := hdf.2.2.1
    have hd_le : ∏ i, d i ≤ R := hdf.2.2.2
    -- |μ(∏ d)| ≤ 1 and y w ≥ 0
    have hμ_le : |(ArithmeticFunction.moebius (∏ i, d i) : ℝ)| ≤ 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sqf]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    have hsum_nn : 0 ≤ ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ) :=
      sum_nonneg fun w _ => div_nonneg (prod_nonneg fun _ _ => (hg01 _).1) (Nat.cast_nonneg _)
    -- Ratio (∏ d) / φ(∏ d) ≤ exp(2 * (U + 5))!
    have hratio : ((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ) ≤ exp (2 * (U + 5)) := by
      let m := ∏ i, d i
      have hm_pos : 0 < m := prod_pos fun i _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hd_pos i)
      have hm_eq : (m : ℝ) / (m.totient : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
        have hq := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors m)
        push_cast at hq
        have hprod_ne : ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 :=
          prod_ne_zero_iff.mpr fun p hp => by
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
            linarith
        have htot_pos : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm_pos
        have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        rw [hq, div_mul_eq_div_div, div_self hm_rpos.ne', one_div, ← prod_inv_distrib]
        apply prod_congr rfl; intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      rw [hm_eq]
      have hpf_sub : m.primeFactors ⊆ Nat.primesLE R \ Nat.primesLE D₀ := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpdvd := Nat.dvd_of_mem_primeFactors hp
        have hp_le : p ≤ R := (Nat.le_of_dvd hm_pos hpdvd).trans hd_le
        have hp_gt : D₀ < p := by
          by_contra hle
          have := Nat.dvd_gcd hpdvd (hK_primes p hpp (by omega))
          rw [hd_cop.gcd_eq_one] at this; exact hpp.not_dvd_one this
        rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
        exact ⟨⟨hp_le, hpp⟩, fun h => by omega⟩
      have hpt_exp : ∀ p ∈ m.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤ exp (2 * ((1 : ℝ) / (p : ℝ))) := by
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have h1 : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 2 * ((1 : ℝ) / (p : ℝ)) := by
          rw [div_le_iff₀ (by linarith)]
          have h2 : (1 + 2 * ((1 : ℝ) / (p : ℝ))) * ((p : ℝ) - 1) = (p : ℝ) + 1 - 2 / (p : ℝ) := by
            field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
          have h3 : 2 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          linarith
        exact h1.trans (by linarith [add_one_le_exp (2 * ((1 : ℝ) / (p : ℝ)))])
      have hmert := hH1_2 D₀ R (by omega) hD_le_R
      have hloglogR : log (log (R : ℝ)) ≤ U := by
        have hR_le_exp : (R : ℝ) ≤ exp (L / 10) := by
          rw [hR_eq, hrα_eq]; exact Nat.floor_le (exp_nonneg _)
        have hlogR_le : log (R : ℝ) ≤ L := by
          have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
          calc log (R : ℝ) ≤ L / 10 := (log_le_iff_le_exp hR_pos).mpr hR_le_exp
            _ ≤ L := by linarith
        by_cases hlogR_pos : 0 < log (R : ℝ)
        · calc log (log (R : ℝ)) ≤ log L := log_le_log hlogR_pos hlogR_le
            _ = U := hL_eq
        · have hlogR0 : log (log (R : ℝ)) ≤ 0 := by
            have : log (R : ℝ) = 0 := le_antisymm (not_lt.mp hlogR_pos) (log_nonneg (by exact_mod_cast (by omega : 1 ≤ R)))
            rw [this, log_zero]
          linarith
      have hloglogD : 0 ≤ log (log (D₀ : ℝ)) := by
        apply log_nonneg
        rw [le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < D₀))]
        have h1 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h2 : (3 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast (by omega : 3 ≤ D₀)
        linarith
      have hsum_m : ∑ p ∈ m.primeFactors, (1 : ℝ) / (p : ℝ) ≤ U + 5 := by
        have h1 : ∑ p ∈ m.primeFactors, (1 : ℝ) / (p : ℝ) ≤
            ∑ p ∈ Nat.primesLE R \ Nat.primesLE D₀, (1 : ℝ) / (p : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hpf_sub fun _ _ _ => by positivity
        linarith
      calc ∏ p ∈ m.primeFactors, (p : ℝ) / ((p : ℝ) - 1)
          ≤ ∏ p ∈ m.primeFactors, exp (2 * ((1 : ℝ) / (p : ℝ))) := prod_le_prod (fun p hp => by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
              exact div_nonneg (by linarith) (by linarith)) hpt_exp
        _ = exp (2 * ∑ p ∈ m.primeFactors, (1 : ℝ) / (p : ℝ)) := by rw [← exp_sum, mul_sum]
        _ ≤ exp (2 * (U + 5)) := exp_le_exp.mpr (by linarith)
    -- Bound ∑ w ∈ D.filter (d ∣ w), y w / φ(∏ w) ≤ (1 / φ(∏ d)) * (∑ n ∈ S_sqf, 1 / φ(n)) ^ r!
    have hsum_w_le : ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ) ≤
        ((1 : ℝ) / ((∏ i, d i).totient : ℝ)) * (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r := by
      have hterm_le : ∀ w ∈ D.filter (fun w => ∀ i, d i ∣ w i),
          y w / ((∏ i, w i).totient : ℝ) ≤
            ((1 : ℝ) / ((∏ i, d i).totient : ℝ)) * ∏ i : Fin r, (1 : ℝ) / ((w i / d i).totient : ℝ) := by
        intro w hw
        have hwD := (mem_filter.mp hw).1
        have hdw := (mem_filter.mp hw).2
        have hwf := mem_filter.mp hwD
        have hw_pos : ∀ i, 1 ≤ w i := fun i => (mem_Icc.mp ((Fintype.mem_piFinset.mp hwf.1) i)).1
        have hprod_eq : ∏ i, w i = (∏ i, d i) * (∏ i, (w i / d i)) := by
          rw [← prod_mul_distrib]
          exact prod_congr rfl fun i _ => (Nat.mul_div_cancel' (hdw i)).symm
        have hsq_split := Nat.squarefree_mul_iff.mp (hprod_eq ▸ hwf.2.1)
        have htot_w : (∏ i, w i).totient = (∏ i, d i).totient * ∏ i, (w i / d i).totient := by
          rw [hprod_eq, Nat.totient_mul hsq_split.1,
            htot_prod (fun i => Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one (hw_pos i)) (hdw i))
              (Nat.lt_of_lt_of_le Nat.zero_lt_one (hd_pos i))) hsq_split.2.2]
        have hy_le1 : y w ≤ 1 := prod_le_one (fun _ _ => (hg01 _).1) (fun _ _ => (hg01 _).2)
        rw [htot_w, Nat.cast_mul, Nat.cast_prod, prod_div_distrib, prod_const_one, ← mul_div_mul_comm, one_mul]
        exact div_le_div_of_nonneg_right hy_le1 (by positivity)
      have hinj : Set.InjOn (fun w : Fin r → ℕ => fun i => w i / d i)
          ((D.filter (fun w => ∀ i, d i ∣ w i) : Finset (Fin r → ℕ)) : Set (Fin r → ℕ)) := by
        intro w₁ hw₁ w₂ hw₂ heq
        rw [mem_coe, mem_filter] at hw₁ hw₂
        funext i
        have := congrFun heq i
        dsimp only at this
        rw [← Nat.mul_div_cancel' (hw₁.2 i), ← Nat.mul_div_cancel' (hw₂.2 i), this]
      have hmaps : ∀ w ∈ D.filter (fun w => ∀ i, d i ∣ w i),
          (fun i => w i / d i) ∈ Fintype.piFinset (fun _ : Fin r => S_sqf) := by
        intro w hw
        have hwf := mem_filter.mp (mem_filter.mp hw).1
        have hdw := (mem_filter.mp hw).2
        refine Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_Icc.mpr ?_, ?_, ?_⟩
        · have hwI := mem_Icc.mp ((Fintype.mem_piFinset.mp hwf.1) i)
          exact ⟨Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hwI.1) (hdw i))
            (Nat.lt_of_lt_of_le Nat.zero_lt_one (hd_pos i)), (Nat.div_le_self _ _).trans hwI.2⟩
        · exact hwf.2.1.squarefree_of_dvd ((Nat.div_dvd_of_dvd (hdw i)).trans (dvd_prod_of_mem w (mem_univ i)))
        · exact hwf.2.2.1.coprime_dvd_left ((Nat.div_dvd_of_dvd (hdw i)).trans (dvd_prod_of_mem w (mem_univ i)))
      calc ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
          ≤ ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i),
              ((1 : ℝ) / ((∏ i, d i).totient : ℝ)) * ∏ i : Fin r, (1 : ℝ) / ((w i / d i).totient : ℝ) :=
            sum_le_sum hterm_le
        _ = ((1 : ℝ) / ((∏ i, d i).totient : ℝ)) *
              ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), ∏ i : Fin r, (1 : ℝ) / ((w i / d i).totient : ℝ) :=
            (mul_sum _ _ _).symm
        _ = ((1 : ℝ) / ((∏ i, d i).totient : ℝ)) *
              ∑ t ∈ (D.filter (fun w => ∀ i, d i ∣ w i)).image (fun w i => w i / d i),
                ∏ i : Fin r, (1 : ℝ) / ((t i).totient : ℝ) := by
            rw [sum_image (f := fun t : Fin r → ℕ => ∏ i : Fin r, (1 : ℝ) / ((t i).totient : ℝ)) hinj]
        _ ≤ ((1 : ℝ) / ((∏ i, d i).totient : ℝ)) *
              ∑ t ∈ Fintype.piFinset (fun _ : Fin r => S_sqf), ∏ i : Fin r, (1 : ℝ) / ((t i).totient : ℝ) :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) fun _ _ _ => prod_nonneg fun _ _ => by positivity)
              (by positivity)
        _ = ((1 : ℝ) / ((∏ i, d i).totient : ℝ)) * (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r := by
            rw [← prod_univ_sum (t := fun _ : Fin r => S_sqf) (f := fun _ n => (1 : ℝ) / (n.totient : ℝ)),
              prod_const, card_univ, Fintype.card_fin]
    dsimp only [lam]
    rw [abs_mul, abs_mul, abs_of_nonneg (a := ((∏ i, d i : ℕ) : ℝ)) (Nat.cast_nonneg _), abs_of_nonneg hsum_nn]
    have hstep1 : |(ArithmeticFunction.moebius (∏ i, d i) : ℝ)| * ((∏ i, d i : ℕ) : ℝ) *
          (∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)) ≤
        ((∏ i, d i : ℕ) : ℝ) * (((1 : ℝ) / ((∏ i, d i).totient : ℝ)) *
          (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r) := by
      have h1 : |(ArithmeticFunction.moebius (∏ i, d i) : ℝ)| * ((∏ i, d i : ℕ) : ℝ) ≤ ((∏ i, d i : ℕ) : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hμ_le (Nat.cast_nonneg (∏ i, d i))
      exact mul_le_mul h1 hsum_w_le hsum_nn (Nat.cast_nonneg _)
    calc _ ≤ (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ)) * (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r := by
          linarith [show ((∏ i, d i : ℕ) : ℝ) * (((1 : ℝ) / ((∏ i, d i).totient : ℝ)) *
            (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r) =
            (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ)) * (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r by ring]
      _ ≤ exp (2 * (U + 5)) * exp ((r : ℝ) * U) :=
          mul_le_mul hratio hS_sqf_pow (pow_nonneg (sum_nonneg fun _ _ => by positivity) _) (exp_pos _).le
      _ = exp (2 * (U + 5) + (r : ℝ) * U) := (exp_add _ _).symm
  -- Step 3: Bound D.card ≤ R * exp(r * U) and hence ∑ d ∈ D, |lam d|!
  have hD_card_le : (D.card : ℝ) ≤ (R : ℝ) * exp ((r : ℝ) * U) := by
    have h1 : (D.card : ℝ) ≤ (R : ℝ) * ∑ d ∈ D, (1 : ℝ) / ((∏ i, d i).totient : ℝ) := by
      rw [mul_sum]
      calc (D.card : ℝ) = ∑ _d ∈ D, (1 : ℝ) := by simp
        _ ≤ ∑ d ∈ D, (R : ℝ) * ((1 : ℝ) / ((∏ i, d i).totient : ℝ)) := by
            apply sum_le_sum; intro d hd
            have hdf := mem_filter.mp hd
            have hd_pos : 0 < ∏ i, d i := prod_pos fun i _ =>
              Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp ((Fintype.mem_piFinset.mp hdf.1) i)).1
            have htot_pos : (0 : ℝ) < ((∏ i, d i).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd_pos
            have htot_le : ((∏ i, d i).totient : ℝ) ≤ (R : ℝ) := by
              exact_mod_cast (Nat.totient_le _).trans hdf.2.2.2
            rw [mul_one_div, one_le_div htot_pos]; exact htot_le
    have hD_sub : D ⊆ Fintype.piFinset (fun _ : Fin r => S_sqf) := by
      intro d hd
      have hdf := mem_filter.mp hd
      refine Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨(Fintype.mem_piFinset.mp hdf.1) i,
        hdf.2.1.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i)),
        hdf.2.2.1.coprime_dvd_left (dvd_prod_of_mem d (mem_univ i))⟩
    have hsum_D_le : ∑ d ∈ D, (1 : ℝ) / ((∏ i, d i).totient : ℝ) ≤ (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r := by
      have hterm : ∀ d ∈ D, (1 : ℝ) / ((∏ i, d i).totient : ℝ) = ∏ i : Fin r, (1 : ℝ) / ((d i).totient : ℝ) := by
        intro d hd
        have hdf := mem_filter.mp hd
        rw [htot_prod (fun i => (mem_Icc.mp ((Fintype.mem_piFinset.mp hdf.1) i)).1) hdf.2.1,
          Nat.cast_prod, prod_div_distrib, prod_const_one]
      rw [sum_congr rfl hterm]
      refine (sum_le_sum_of_subset_of_nonneg hD_sub fun _ _ _ => prod_nonneg fun _ _ => by positivity).trans_eq ?_
      rw [← prod_univ_sum (t := fun _ : Fin r => S_sqf) (f := fun _ n => (1 : ℝ) / (n.totient : ℝ)),
        prod_const, card_univ, Fintype.card_fin]
    exact h1.trans (mul_le_mul_of_nonneg_left (hsum_D_le.trans hS_sqf_pow) (Nat.cast_nonneg R))
  refine ⟨hlam_bd, ?_⟩
  calc ∑ d ∈ D, |lam d| ≤ ∑ _d ∈ D, exp (2 * (U + 5) + (r : ℝ) * U) := sum_le_sum hlam_bd
    _ = (D.card : ℝ) * exp (2 * (U + 5) + (r : ℝ) * U) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((R : ℝ) * exp ((r : ℝ) * U)) * exp (2 * (U + 5) + (r : ℝ) * U) :=
          mul_le_mul_of_nonneg_right hD_card_le (exp_pos _).le
    _ = (R : ℝ) * exp (2 * (U + 5) + 2 * (r : ℝ) * U) := by
          rw [mul_assoc, ← exp_add]; congr 2; ring


end Fgkmt

section Asym



lemma hrev_lemma (d₁ : ℝ) (hd₁ : 0 < d₁) : ∀ᶠ r : ℕ in Filter.atTop,
    16 ≤ r ∧ 20 / √(r : ℝ) ≤ 1 / 4 ∧ 2000 ≤ d₁ * Real.log r := by
  filter_upwards [Filter.eventually_ge_atTop 6400,
    Filter.eventually_ge_atTop ⌈Real.exp (2000 / d₁)⌉₊] with r h1 h2
  have hr : (6400 : ℝ) ≤ r := by exact_mod_cast h1
  refine ⟨by omega, ?_, ?_⟩
  · have h80 : (80 : ℝ) ≤ √(r : ℝ) := by
      rw [show (80:ℝ) = √(80^2) by rw [Real.sqrt_sq]; norm_num]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [div_le_iff₀ (by linarith)]
    linarith
  · have h3 : Real.exp (2000 / d₁) ≤ r := le_trans (Nat.le_ceil _) (by exact_mod_cast h2)
    have h4 : 2000 / d₁ ≤ Real.log r := (Real.le_log_iff_exp_le (by linarith)).2 h3
    rw [div_le_iff₀ hd₁] at h4
    linarith

lemma poly_exp (n : ℕ) (c : ℝ) (hc : 0 < c) : ∀ᶠ u : ℝ in Filter.atTop, c * u ^ n ≤ Real.exp u := by
  have h := (isLittleO_pow_exp_atTop (n := n)).def (inv_pos.2 hc)
  filter_upwards [h, Filter.eventually_ge_atTop 0] with u hu hu0
  rw [Real.norm_of_nonneg (pow_nonneg hu0 n), Real.norm_of_nonneg (Real.exp_pos u).le] at hu
  have := mul_le_mul_of_nonneg_left hu hc.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this

lemma L_floor1 (K : ℝ) : ∀ᶠ L : ℝ in Filter.atTop, K ≤ (⌊√L⌋₊ : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop ((|K| + 1) ^ 2)] with L hL
  have h1 : |K| + 1 ≤ √L := by
    rw [show |K| + 1 = √((|K|+1)^2) by rw [Real.sqrt_sq]; positivity]
    exact Real.sqrt_le_sqrt hL
  have h2 := Nat.lt_floor_add_one (√L)
  have := le_abs_self K
  linarith

lemma L_floor2 (c : ℝ) (hc : 0 ≤ c) : ∀ᶠ L : ℝ in Filter.atTop,
    c * Real.logb 2 (L ^ 2) ≤ (⌊√L⌋₊ : ℝ) := by
  have hlog := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).def
    (show 0 < Real.log 2 / (4 * c + 1) by positivity)
  filter_upwards [hlog, Filter.eventually_ge_atTop 4] with L hL hL4
  have hL0 : 0 < L := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
    Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), ← Real.sqrt_eq_rpow] at hL
  have hs : 2 ≤ √L := by
    rw [show (2:ℝ) = √(2^2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 := Nat.lt_floor_add_one (√L)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.log_pow]
  rw [show c * (((2:ℕ):ℝ) * Real.log L / Real.log 2) = (2 * c) * Real.log L / Real.log 2 by
    push_cast; ring]
  rw [div_le_iff₀ hl2]
  have h3 : 2 * c * Real.log L ≤ 2 * c * (Real.log 2 / (4 * c + 1) * √L) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  have h4 : 2 * c * (Real.log 2 / (4 * c + 1) * √L) ≤ (√L / 2) * Real.log 2 := by
    rw [show 2 * c * (Real.log 2 / (4 * c + 1) * √L) = (2 * c / (4 * c + 1)) * (Real.log 2 * √L) by
      field_simp]
    have : 2 * c / (4 * c + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h5 : 0 ≤ Real.log 2 * √L := by positivity
    nlinarith
  have h6 : √L / 2 ≤ (⌊√L⌋₊ : ℝ) := by linarith
  nlinarith

lemma L_pow4 (ε₀ : ℝ) (hε₀ : 0 < ε₀) : ∀ᶠ L : ℝ in Filter.atTop,
    (4 : ℝ) ^ ⌊√L⌋₊ ≤ Real.exp (L * ε₀) := by
  filter_upwards [Filter.eventually_ge_atTop (max 1 ((Real.log 4 / ε₀) ^ 2))] with L hL
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL2 := le_trans (le_max_right _ _) hL
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hs : Real.log 4 / ε₀ ≤ √L := by
    rw [show Real.log 4 / ε₀ = √((Real.log 4 / ε₀)^2) by rw [Real.sqrt_sq]; positivity]
    exact Real.sqrt_le_sqrt hL2
  have hsq : √L * √L = L := Real.mul_self_sqrt (by linarith)
  have hn : (⌊√L⌋₊ : ℝ) ≤ √L := Nat.floor_le (Real.sqrt_nonneg _)
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.2
  rw [div_le_iff₀ hε₀] at hs
  have hs0 : 0 ≤ √L := Real.sqrt_nonneg _
  calc Real.log 4 * (⌊√L⌋₊ : ℝ) ≤ Real.log 4 * √L := mul_le_mul_of_nonneg_left hn hl4
    _ ≤ (√L * ε₀) * √L := mul_le_mul_of_nonneg_right hs hs0
    _ = (√L * √L) * ε₀ := by ring
    _ = L * ε₀ := by rw [hsq]

lemma L_exp10 : ∀ᶠ L : ℝ in Filter.atTop, √L + 1 ≤ Real.exp (L / 10) := by
  filter_upwards [Filter.eventually_ge_atTop 1000] with L hL
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L / 10 by linarith)
  have hsq : √L * √L = L := Real.mul_self_sqrt (by linarith)
  have hs : 1 ≤ √L := by
    rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have : √L ≤ L := by nlinarith
  nlinarith


lemma U_b : ∀ᶠ U : ℝ in Filter.atTop, 8 * U ^ 2 + 8 ≤ Real.exp U / 2 := by
  filter_upwards [poly_exp 2 32 (by norm_num), Filter.eventually_ge_atTop 1] with U h hU
  nlinarith

lemma U_c : ∀ᶠ U : ℝ in Filter.atTop,
    2 + 2 * U * (Real.log 2 + Real.log U + 7) ≤ 4 * U ^ 2 + 2 := by
  filter_upwards [Filter.eventually_ge_atTop 10] with U hU
  have h1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have h2 : Real.log U ≤ U - 1 := Real.log_le_sub_one_of_pos (by linarith)
  nlinarith

lemma U_g (r : ℕ) (hr : 16 ≤ r) (γ : ℝ) (hγ : 0 < γ) : ∀ᶠ U : ℝ in Filter.atTop,
    1000 * ((r : ℝ) + 1) * (4 * U ^ 2 + 6) ≤
      (Real.exp (-14) / (8 * U ^ 2)) * (Real.exp U / 10 / r) * γ := by
  have hr0 : (16 : ℝ) ≤ r := by exact_mod_cast hr
  have hrp : (0 : ℝ) < r := by linarith
  set c : ℝ := 800000 * ((r : ℝ) + 1) * r / (Real.exp (-14) * γ) with hcdef
  have hcpos : 0 < c := by positivity
  filter_upwards [poly_exp 4 c hcpos, Filter.eventually_ge_atTop 1] with U h hU
  have hU2 : 1 ≤ U ^ 2 := by nlinarith
  have hUp : 0 < U := by linarith
  have key : (Real.exp (-14) / (8 * U ^ 2)) * (Real.exp U / 10 / r) * γ
      = (Real.exp (-14) * γ * Real.exp U) / (80 * r * U ^ 2) := by
    field_simp; ring
  rw [key, le_div_iff₀ (by positivity)]
  have hc : Real.exp (-14) * γ * c = 800000 * ((r : ℝ) + 1) * r := by
    rw [hcdef]; field_simp
  have h2 : Real.exp (-14) * γ * (c * U ^ 4) ≤ Real.exp (-14) * γ * Real.exp U :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have h4 : Real.exp (-14) * γ * (c * U ^ 4) = 800000 * ((r : ℝ) + 1) * r * U ^ 4 := by
    rw [← hc]; ring
  have h5 : 0 ≤ ((r : ℝ) + 1) * r * U ^ 2 * (U ^ 2 - 1) := by
    apply mul_nonneg (by positivity); linarith
  nlinarith

lemma U_h (r : ℕ) (hr : 16 ≤ r) : ∀ᶠ U : ℝ in Filter.atTop,
    (r : ℝ) * (Real.exp 10 * (Real.exp U) ^ (r + 2)) ^ 2 ≤
      (1 / 10) * (Real.exp (-14) / (8 * U ^ 2)) * (Real.exp U) ^ (2 * r + 10) := by
  have hr0 : (16 : ℝ) ≤ r := by exact_mod_cast hr
  have hrp : (0 : ℝ) < r := by linarith
  set c : ℝ := (r : ℝ) * Real.exp 20 * 80 / Real.exp (-14) with hcdef
  have hcpos : 0 < c := by positivity
  filter_upwards [poly_exp 2 c hcpos, Filter.eventually_ge_atTop 1] with U h hU
  have hUp : 0 < U := by linarith
  have hE : 1 ≤ Real.exp U := Real.one_le_exp (by linarith)
  have hE6 : Real.exp U ≤ Real.exp U ^ 6 := by
    calc Real.exp U = Real.exp U ^ 1 := (pow_one _).symm
      _ ≤ Real.exp U ^ 6 := pow_le_pow_right₀ hE (by norm_num)
  have e20 : Real.exp 10 ^ 2 = Real.exp 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlhs : (r : ℝ) * (Real.exp 10 * (Real.exp U) ^ (r + 2)) ^ 2
      = Real.exp U ^ (2 * r + 4) * ((r : ℝ) * Real.exp 20) := by
    rw [mul_pow, e20]; ring
  have hrhs : (1 / 10) * (Real.exp (-14) / (8 * U ^ 2)) * (Real.exp U) ^ (2 * r + 10)
      = Real.exp U ^ (2 * r + 4) * (Real.exp (-14) * Real.exp U ^ 6 / (80 * U ^ 2)) := by
    field_simp; ring
  rw [hlhs, hrhs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have hc : Real.exp (-14) * c = (r : ℝ) * Real.exp 20 * 80 := by
    rw [hcdef]; field_simp
  have h2 : Real.exp (-14) * (c * U ^ 2) ≤ Real.exp (-14) * Real.exp U ^ 6 :=
    mul_le_mul_of_nonneg_left (le_trans h hE6) (by positivity)
  have h3 : Real.exp (-14) * (c * U ^ 2) = (r : ℝ) * Real.exp 20 * (80 * U ^ 2) := by
    rw [← mul_assoc, hc]; ring
  linarith

lemma U_i (r : ℕ) : ∀ᶠ U : ℝ in Filter.atTop,
    10 * Real.exp 20 * (Real.exp U) ^ (4 * r + 4) ≤ Real.exp (Real.exp U * (39 / 50)) := by
  filter_upwards [poly_exp 1 (((4 : ℝ) * r + 28) * 50 / 39) (by positivity),
    Filter.eventually_ge_atTop 1] with U h hU
  have h10 : (10 : ℝ) ≤ Real.exp 4 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 4 by norm_num); nlinarith
  have hp : Real.exp U ^ (4 * r + 4) = Real.exp (((4 * r + 4 : ℕ) : ℝ) * U) :=
    (Real.exp_nat_mul U _).symm
  rw [hp]
  calc 10 * Real.exp 20 * Real.exp (((4 * r + 4 : ℕ) : ℝ) * U)
      ≤ Real.exp 4 * Real.exp 20 * Real.exp (((4 * r + 4 : ℕ) : ℝ) * U) := by gcongr
    _ = Real.exp (4 + 20 + ((4 * r + 4 : ℕ) : ℝ) * U) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.2
      push_cast
      rw [pow_one] at h
      nlinarith

lemma core (r : ℕ) (hr : 16 ≤ r) (ε₀ γ : ℝ) (hε₀ : 0 < ε₀) (hγ : 0 < γ) :
    ∀ᶠ U : ℝ in Filter.atTop, ∀ X L κl : ℝ, X = Real.exp L → L = Real.exp U →
      κl = Real.exp (-14) / (8 * U ^ 2) →
      1000 ≤ L ∧ 10 ≤ U ∧ 8 * U ^ 2 + 8 ≤ L / 2 ∧
      (4 : ℝ) ^ ⌊√L⌋₊ ≤ X ^ ε₀ ∧
      800 * (r : ℝ) ^ 2 + 24 ≤ (⌊√L⌋₊ : ℝ) ∧
      10 * (r : ℝ) ^ 2 * Real.logb 2 (L ^ 2) ≤ (⌊√L⌋₊ : ℝ) ∧
      2 + 2 * U * (Real.log 2 + Real.log U + 7) ≤ 4 * U ^ 2 + 2 ∧
      1000 * ((r : ℝ) + 1) * (4 * U ^ 2 + 6) ≤ κl * (L / 10 / r) * γ ∧
      (r : ℝ) * (Real.exp 10 * L ^ (r + 2)) ^ 2 ≤ (1 / 10) * κl * L ^ (2 * r + 10) ∧
      10 * Real.exp 20 * L ^ (4 * r + 4) ≤ X ^ (39 / 50 : ℝ) ∧
      √L + 1 ≤ Real.exp (L / 10) := by
  filter_upwards [Filter.eventually_ge_atTop 10, U_b, U_c, U_g r hr γ hγ, U_h r hr, U_i r,
    Real.tendsto_exp_atTop.eventually (Filter.eventually_ge_atTop 1000),
    Real.tendsto_exp_atTop.eventually (L_pow4 ε₀ hε₀),
    Real.tendsto_exp_atTop.eventually (L_floor1 (800 * (r : ℝ) ^ 2 + 24)),
    Real.tendsto_exp_atTop.eventually (L_floor2 (10 * (r : ℝ) ^ 2) (by positivity)),
    Real.tendsto_exp_atTop.eventually L_exp10] with U h1 hb hc hg hh hi h1000 hp4 hf1 hf2 he10
    X L κl hX hL hκ
  subst hX hL hκ
  refine ⟨h1000, h1, hb, ?_, hf1, hf2, hc, hg, hh, ?_, he10⟩
  · rw [← Real.exp_mul]; exact hp4
  · rw [← Real.exp_mul]; exact hi

lemma hXbig_lemma (r : ℕ) (hr : 16 ≤ r) (ε₀ γ A : ℝ) (hε₀ : 0 < ε₀) (hγ : 0 < γ)
    (hA : A = 2 * r + 10) :
    ∀ᶠ X : ℕ in Filter.atTop,
      let L := Real.log (X : ℝ)
      let U := Real.log L
      let κl := Real.exp (-14) / (8 * U ^ 2)
      16 ≤ X ∧ 1000 ≤ L ∧ 10 ≤ U ∧ 8 * U ^ 2 + 8 ≤ L / 2 ∧
      (4 : ℝ) ^ ⌊√L⌋₊ ≤ (X : ℝ) ^ ε₀ ∧
      800 * (r : ℝ) ^ 2 + 24 ≤ (⌊√L⌋₊ : ℝ) ∧
      10 * (r : ℝ) ^ 2 * Real.logb 2 (L ^ 2) ≤ (⌊√L⌋₊ : ℝ) ∧
      2 + 2 * U * (Real.log 2 + Real.log U + 7) ≤ 4 * U ^ 2 + 2 ∧
      1000 * ((r : ℝ) + 1) * (4 * U ^ 2 + 6) ≤ κl * (L / 10 / r) * γ ∧
      (r : ℝ) * (Real.exp 10 * L ^ (r + 2)) ^ 2 ≤ (1 / 10) * κl * L ^ A ∧
      10 * Real.exp 20 * L ^ (4 * r + 4) ≤ (X : ℝ) ^ (39 / 50 : ℝ) ∧
      √L + 1 ≤ Real.exp (L / 10) := by
  have tU : Filter.Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 16, tU.eventually (core r hr ε₀ γ hε₀ hγ)]
    with X hX h
  intro L U κl
  have hX16 : (16 : ℝ) ≤ X := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X := by linarith
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hX' : (X : ℝ) = Real.exp L := (Real.exp_log hXpos).symm
  have hL' : L = Real.exp U := (Real.exp_log hLpos).symm
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h (X : ℝ) L κl hX' hL' rfl
  have hAeq : L ^ A = L ^ (2 * r + 10) := by
    rw [hA, ← Real.rpow_natCast]; push_cast; ring_nf
  refine ⟨hX, a1, a2, a3, a4, a5, a6, a7, a8, ?_, a10, a11⟩
  rw [hAeq]; exact a9

end Asym

section MainHelpers

lemma lg_pow_le (n : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ n ≤ c * x := by
  have hb := (isLittleO_pow_log_id_atTop (n := n)).bound hc
  filter_upwards [hb, eventually_ge_atTop (0:ℝ)] with x hx h0
  simp only [id] at hx
  have h1 : Real.log x ^ n ≤ ‖Real.log x ^ n‖ := by
    rw [Real.norm_eq_abs]; exact le_abs_self _
  have h2 : ‖x‖ = x := by simp [Real.norm_eq_abs, abs_of_nonneg h0]
  rw [h2] at hx; linarith

lemma pow_le_exp_ev (k : ℕ) (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, x ^ k ≤ c * Real.exp (b * x) := by
  have hb' := (isLittleO_pow_exp_pos_mul_atTop k hb).bound hc
  filter_upwards [hb', eventually_ge_atTop (0:ℝ)] with x hx h0
  have h1 : x ^ k ≤ ‖x ^ k‖ := by
    rw [Real.norm_eq_abs]; exact le_abs_self _
  have h2 : ‖Real.exp (b * x)‖ = Real.exp (b * x) := by
    simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [h2] at hx; linarith

lemma floor_sqrt_ge_ev (c : ℝ) : ∀ᶠ L : ℝ in atTop, c ≤ (⌊√L⌋₊ : ℝ) := by
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop (c + 1)] with L hL
  have := Nat.lt_floor_add_one (√L)
  linarith

set_option maxHeartbeats 1600000 in
lemma xbig_real (r : ℕ) (ε₀ γ : ℝ) (hε₀ : 0 < ε₀) (hγ : 0 < γ) (hr : 16 ≤ r) :
    ∀ᶠ L : ℝ in atTop,
      let U := Real.log L
      let κl := Real.exp (-14) / (8 * U ^ 2)
      1000 ≤ L ∧ 10 ≤ U ∧ 8 * U ^ 2 + 8 ≤ L / 2 ∧
      (4 : ℝ) ^ ⌊√L⌋₊ ≤ Real.exp (ε₀ * L) ∧
      800 * (r : ℝ) ^ 2 + 24 ≤ (⌊√L⌋₊ : ℝ) ∧
      10 * (r : ℝ) ^ 2 * Real.logb 2 (L ^ 2) ≤ (⌊√L⌋₊ : ℝ) ∧
      2 + 2 * U * (Real.log 2 + Real.log U + 7) ≤ 4 * U ^ 2 + 2 ∧
      1000 * ((r : ℝ) + 1) * (4 * U ^ 2 + 6) ≤ κl * (L / 10 / r) * γ ∧
      (r : ℝ) * (Real.exp 10 * L ^ (r + 2)) ^ 2 ≤ (1 / 10) * κl * L ^ (2 * r + 10) ∧
      10 * Real.exp 20 * L ^ (4 * r + 4) ≤ Real.exp (39 / 50 * L) ∧
      √L + 1 ≤ Real.exp (L / 10) := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- (c)
  have e1 := lg_pow_le 2 (1 / 32) (by norm_num)
  have e2 := lg_pow_le 4 (Real.exp (-14) * γ / (8e5 * r * (r + 1))) (by positivity)
  have e3 := lg_pow_le 2 1 (by norm_num)
  have e4 := pow_le_exp_ev (4 * r + 4) (39 / 50) (1 / (10 * Real.exp 20)) (by norm_num) (by positivity)
  have e5 := pow_le_exp_ev 1 (1 / 10) 1 (by norm_num) (by norm_num)
  have e6 := floor_sqrt_ge_ev (800 * (r : ℝ) ^ 2 + 24)
  have e7 := lg_pow_le 1 (Real.log 2 / (160 * r ^ 2)) (by positivity)
  have e7' := Real.tendsto_sqrt_atTop.eventually e7
  have e8 := Real.tendsto_log_atTop.eventually_ge_atTop 10
  have e9 := eventually_ge_atTop (max 1000 (max (Real.log 4 / ε₀) 4) ^ 2)
  have e10 := eventually_ge_atTop (80 * (r : ℝ) * Real.exp 34 + 1000)
  have e11 := floor_sqrt_ge_ev 2
  filter_upwards [e1, e2, e3, e4, e5, e6, e7', e8, e9, e10, e11, eventually_ge_atTop (1000:ℝ)]
    with L h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  intro U κl
  have hLpos : 0 < L := by linarith
  have hUpos : 0 < U := by linarith
  have hs9 := Real.sqrt_le_sqrt h9
  rw [Real.sqrt_sq (by positivity)] at hs9
  have hs1000 : (1000:ℝ) ≤ √L := le_trans (le_max_left _ _) hs9
  have hsL : √L * √L = L := Real.mul_self_sqrt hLpos.le
  have hfl := Nat.lt_floor_add_one (√L)
  refine ⟨h12, h8, ?_, ?_, h6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : U ^ 2 ≤ 1 / 32 * L := h1
    linarith
  · have hlog4 : Real.log 4 / ε₀ ≤ √L :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs9
    have h4' : Real.log 4 ≤ √L * ε₀ := (div_le_iff₀ hε₀).mp hlog4
    have hn : (⌊√L⌋₊ : ℝ) ≤ √L := Nat.floor_le (Real.sqrt_nonneg _)
    have : (4:ℝ) ^ ⌊√L⌋₊ = Real.exp ((⌊√L⌋₊ : ℝ) * Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    apply Real.exp_le_exp.mpr
    have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    calc (⌊√L⌋₊ : ℝ) * Real.log 4 ≤ √L * Real.log 4 := by gcongr
      _ ≤ √L * (√L * ε₀) := by gcongr
      _ = ε₀ * (√L * √L) := by ring
      _ = ε₀ * L := by rw [hsL]
  · have hlogL : Real.log L = 2 * Real.log (√L) := by
      rw [Real.log_sqrt hLpos.le]; ring
    have h7' : Real.log (√L) ≤ Real.log 2 / (160 * r ^ 2) * √L := by simpa using h7
    have hl2 : Real.logb 2 (L ^ 2) = 2 * (2 * Real.log (√L)) / Real.log 2 := by
      rw [Real.logb, Real.log_pow, hlogL]; push_cast; ring
    rw [hl2]
    have hr2 : (0:ℝ) < (r:ℝ) ^ 2 := by positivity
    have : 10 * (r : ℝ) ^ 2 * (2 * (2 * Real.log (√L)) / Real.log 2) ≤ √L / 4 := by
      rw [mul_div_assoc', div_le_iff₀ hlog2p]
      have h8' : 2 * (2 * Real.log (√L)) ≤ 4 * (Real.log 2 / (160 * r ^ 2) * √L) := by linarith
      have : 10 * (r : ℝ) ^ 2 * (4 * (Real.log 2 / (160 * r ^ 2) * √L)) = Real.log 2 * √L / 4 := by
        field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left h8' (by positivity : (0:ℝ) ≤ 10 * (r : ℝ) ^ 2)]
    linarith
  · have hl : Real.log U ≤ U - 1 := Real.log_le_sub_one_of_pos hUpos
    have : Real.log 2 + Real.log U + 7 ≤ U + 7 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ 2 * U)]
  · have hc : 8e5 * (r:ℝ) * (r + 1) * (Real.exp (-14) * γ / (8e5 * r * (r + 1))) =
        Real.exp (-14) * γ := by field_simp
    have h2' : 8e5 * (r:ℝ) * (r + 1) * U ^ 4 ≤ Real.exp (-14) * γ * L := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 8e5 * r * (r + 1))
      calc 8e5 * (r:ℝ) * (r + 1) * U ^ 4 ≤ 8e5 * r * (r + 1) *
          (Real.exp (-14) * γ / (8e5 * r * (r + 1)) * L) := this
        _ = Real.exp (-14) * γ * L := by rw [← mul_assoc, hc]
    have hU1 : 1 ≤ U ^ 2 := by nlinarith
    have : κl * (L / 10 / r) * γ = Real.exp (-14) * L * γ / (80 * U ^ 2 * r) := by
      simp only [κl]; field_simp; ring
    rw [this, le_div_iff₀ (by positivity)]
    have hr1 : (0:ℝ) < r + 1 := by linarith
    have : 1000 * ((r : ℝ) + 1) * (4 * U ^ 2 + 6) * (80 * U ^ 2 * r) ≤
        8e5 * (r:ℝ) * (r + 1) * U ^ 4 := by
      have h46 : 4 * U ^ 2 + 6 ≤ 10 * U ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_left h46 (by positivity : (0:ℝ) ≤ 1000 * ((r : ℝ) + 1) * (80 * U ^ 2 * r))
      nlinarith
    nlinarith
  · have hP : 0 < L ^ (2 * r + 4) := by positivity
    have e20 : Real.exp 10 ^ 2 = Real.exp 20 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hk : 80 * (r:ℝ) * Real.exp 34 * U ^ 2 ≤ L ^ 6 := by
      have hM : 80 * (r:ℝ) * Real.exp 34 ≤ L := by linarith
      have hL5 : L ≤ L ^ 5 := by
        have : (1:ℝ) ≤ L := by linarith
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 5 := pow_le_pow_right₀ this (by norm_num)
      have hr0' : 0 ≤ 80 * (r:ℝ) * Real.exp 34 := by positivity
      calc 80 * (r:ℝ) * Real.exp 34 * U ^ 2 ≤ 80 * (r:ℝ) * Real.exp 34 * L :=
            mul_le_mul_of_nonneg_left (by simpa using h3) hr0'
        _ ≤ L * L := by nlinarith
        _ ≤ L * L ^ 5 := by gcongr
        _ = L ^ 6 := by ring
    have key : (r:ℝ) * Real.exp 20 ≤ (1 / 10) * κl * L ^ 6 := by
      have : (1 / 10) * κl * L ^ 6 = Real.exp (-14) * L ^ 6 / (80 * U ^ 2) := by
        simp only [κl]; field_simp; ring
      rw [this, le_div_iff₀ (by positivity)]
      have e14 : Real.exp (-14) * Real.exp 34 = Real.exp 20 := by
        rw [← Real.exp_add]; norm_num
      have := mul_le_mul_of_nonneg_left hk (Real.exp_pos (-14)).le
      calc (r:ℝ) * Real.exp 20 * (80 * U ^ 2) = Real.exp (-14) * (80 * r * Real.exp 34 * U ^ 2) := by
            rw [← e14]; ring
        _ ≤ _ := this
    calc (r:ℝ) * (Real.exp 10 * L ^ (r + 2)) ^ 2
        = ((r:ℝ) * Real.exp 20) * L ^ (2 * r + 4) := by
          rw [mul_pow, e20, ← pow_mul]; ring_nf
      _ ≤ ((1 / 10) * κl * L ^ 6) * L ^ (2 * r + 4) := mul_le_mul_of_nonneg_right key hP.le
      _ = (1 / 10) * κl * L ^ (2 * r + 10) := by ring
  · have := mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ 10 * Real.exp 20)
    calc 10 * Real.exp 20 * L ^ (4 * r + 4)
        ≤ 10 * Real.exp 20 * (1 / (10 * Real.exp 20) * Real.exp (39 / 50 * L)) := this
      _ = Real.exp (39 / 50 * L) := by field_simp
  · have : L ^ 1 ≤ 1 * Real.exp (1 / 10 * L) := h5
    have h' : √L + 1 ≤ L := by nlinarith
    have : L / 10 = 1 / 10 * L := by ring
    rw [this]; simp only [pow_one, one_mul] at *; linarith


lemma hV_aux (W p₀ D₀ : ℕ) (Xr L ε₀ : ℝ) (hX : 1 ≤ Xr) (hε₀ : 0 ≤ ε₀)
    (hprim : ∀ N : ℕ, ∏ p ∈ Nat.primesLE N, (p : ℝ) ≤ 4 ^ N)
    (hW1 : 1 ≤ W) (hWsq : Squarefree W) (hWle : (W : ℝ) ≤ Xr ^ ε₀)
    (hWsm : ∀ p : ℕ, p.Prime → p ∣ W → (p : ℝ) ≤ L ^ 2)
    (hp₀W : p₀.Prime → ¬ p₀ ∣ W) (h4D : (4 : ℝ) ^ D₀ ≤ Xr ^ ε₀) (hDL : (D₀ : ℝ) ≤ L ^ 2) :
    let S₁ : Finset ℕ := (Finset.range (D₀ + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ W ∧ p ≠ p₀)
    let V : ℕ := W * ∏ p ∈ S₁, p
    0 < V ∧ Squarefree V ∧ (V : ℝ) ≤ Xr ^ (2 * ε₀) ∧
      (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ L ^ 2) ∧ (p₀.Prime → ¬ p₀ ∣ V) ∧ W ∣ V := by
  intro S₁ V
  have hS : ∀ p ∈ S₁, p.Prime ∧ ¬ p ∣ W := fun p hp => by
    have := (Finset.mem_filter.mp hp).2; exact ⟨this.1, this.2.1⟩
  have hsub : S₁ ⊆ Nat.primesLE D₀ := by
    intro p hp
    obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hp
    rw [Nat.mem_primesLE]
    exact ⟨by have := Finset.mem_range.mp h1; omega, h2⟩
  have hprodpos : 0 < ∏ p ∈ S₁, p := Finset.prod_pos fun p hp => (hS p hp).1.pos
  have hdvd : (∏ p ∈ S₁, p) ∣ ∏ p ∈ Nat.primesLE D₀, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hple : (∏ p ∈ S₁, p) ≤ ∏ p ∈ Nat.primesLE D₀, p :=
    Nat.le_of_dvd (Finset.prod_pos fun p hp => (Nat.mem_primesLE.mp hp).2.pos) hdvd
  have hpr : ((∏ p ∈ S₁, p : ℕ) : ℝ) ≤ 4 ^ D₀ := by
    calc ((∏ p ∈ S₁, p : ℕ) : ℝ) ≤ ((∏ p ∈ Nat.primesLE D₀, p : ℕ) : ℝ) := by exact_mod_cast hple
      _ = ∏ p ∈ Nat.primesLE D₀, (p : ℝ) := by push_cast; rfl
      _ ≤ 4 ^ D₀ := hprim D₀
  refine ⟨Nat.mul_pos hW1 hprodpos, squarefree_mul_prod W S₁ hWsq hS, ?_, ?_, ?_,
    dvd_mul_right _ _⟩
  · have hXp : 0 < Xr := by linarith
    have : Xr ^ (2 * ε₀) = Xr ^ ε₀ * Xr ^ ε₀ := by
      rw [two_mul, Real.rpow_add hXp]
    rw [this]
    have hV : (V : ℝ) = (W : ℝ) * ((∏ p ∈ S₁, p : ℕ) : ℝ) := by simp [V]
    rw [hV]
    exact mul_le_mul hWle (hpr.trans h4D) (by positivity) (by positivity)
  · intro p hp hpV
    rcases (Nat.Prime.dvd_mul hp).1 hpV with h | h
    · exact hWsm p hp h
    · rw [Prime.dvd_finset_prod_iff hp.prime] at h
      obtain ⟨q, hq, hpq⟩ := h
      have := (Nat.prime_dvd_prime_iff_eq hp (hS q hq).1).1 hpq
      subst this
      have h1 := (Finset.mem_filter.mp hq).1
      have : p ≤ D₀ := by have := Finset.mem_range.mp h1; omega
      exact (Nat.cast_le.2 this).trans hDL
  · intro hp hpV
    rcases (Nat.Prime.dvd_mul hp).1 hpV with h | h
    · exact hp₀W hp h
    · rw [Prime.dvd_finset_prod_iff hp.prime] at h
      obtain ⟨q, hq, hpq⟩ := h
      have := (Nat.prime_dvd_prime_iff_eq hp (hS q hq).1).1 hpq
      subst this
      exact (Finset.mem_filter.mp hq).2.2.2 rfl

lemma hΔdvd_aux {r : ℕ} (h : Fin r → ℕ) (hh : StrictMono h) (K : ℕ)
    (hΔK : (∏ ij ∈ (Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2)),
      (h ij.2 - h ij.1)) ∣ K) :
    ∀ p : ℕ, p.Prime → ∀ i j : Fin r, i ≠ j → (p : ℤ) ∣ (h i : ℤ) - h j → p ∣ K := by
  intro p hp i j hij hd
  have key : ∀ i j : Fin r, i < j → (p : ℤ) ∣ (h i : ℤ) - h j → p ∣ K := by
    intro i j hlt hd
    have hlt' : h i < h j := hh hlt
    have h1 : (p : ℤ) ∣ ((h j - h i : ℕ) : ℤ) := by
      rw [Nat.cast_sub hlt'.le]
      have := dvd_neg.mpr hd
      simpa using this
    have h2 : p ∣ h j - h i := Int.natCast_dvd_natCast.1 h1
    refine dvd_trans (dvd_trans h2 ?_) hΔK
    exact Finset.dvd_prod_of_mem (fun ij : Fin r × Fin r => h ij.2 - h ij.1)
      (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), hlt⟩)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt hd
  · exact key j i hlt (by
      have := dvd_neg.mpr hd
      simpa using this)

lemma hΔpos_aux {r : ℕ} (h : Fin r → ℕ) (hh : StrictMono h) :
    0 < ∏ ij ∈ (Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2)), (h ij.2 - h ij.1) := by
  apply Finset.prod_pos
  intro ij hij
  have := (Finset.mem_filter.1 hij).2
  have := hh this
  omega

lemma hp₀K_aux (p₀ V Δ K : ℕ) (hK : K = V * (if p₀.Prime then p₀ else 1) * Δ) :
    p₀.Prime → p₀ ∣ K := by
  intro hp
  rw [hK, if_pos hp]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

lemma hKpos_aux (p₀ V Δ K : ℕ) (hK : K = V * (if p₀.Prime then p₀ else 1) * Δ)
    (hV : 0 < V) (hΔ : 0 < Δ) : 0 < K := by
  rw [hK]
  apply Nat.mul_pos (Nat.mul_pos hV _) hΔ
  split_ifs with hp
  · exact hp.pos
  · exact one_pos

lemma hKprimes_aux (W p₀ D₀ V K : ℕ) (hVdef : V = W * ∏ p ∈ ((Finset.range (D₀ + 1)).filter
      (fun p => p.Prime ∧ ¬ p ∣ W ∧ p ≠ p₀)), p)
    (hVK : V ∣ K) (hp₀K : p₀.Prime → p₀ ∣ K) :
    ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K := by
  intro p hp hpD
  by_cases hW : p ∣ W
  · exact dvd_trans (by rw [hVdef]; exact dvd_mul_of_dvd_left hW _) hVK
  by_cases hq : p = p₀
  · subst hq; exact hp₀K hp
  refine dvd_trans ?_ hVK
  rw [hVdef]
  refine dvd_mul_of_dvd_right ?_ _
  exact Finset.dvd_prod_of_mem (fun p => p) (Finset.mem_filter.2
    ⟨Finset.mem_range.2 (by omega), hp, hW, hq⟩)

lemma hVprimes_aux (W p₀ D₀ V : ℕ) (hVdef : V = W * ∏ p ∈ ((Finset.range (D₀ + 1)).filter
      (fun p => p.Prime ∧ ¬ p ∣ W ∧ p ≠ p₀)), p) :
    ∀ p : ℕ, p.Prime → p ≤ D₀ → p ≠ p₀ → p ∣ V := by
  intro p hp hpD hq
  rw [hVdef]
  by_cases hW : p ∣ W
  · exact dvd_mul_of_dvd_left hW _
  refine dvd_mul_of_dvd_right ?_ _
  exact Finset.dvd_prod_of_mem (fun p => p) (Finset.mem_filter.2
    ⟨Finset.mem_range.2 (by omega), hp, hW, hq⟩)

lemma logbΔ_aux {r : ℕ} (h : Fin r → ℕ) (hh : StrictMono h) (L : ℝ) (hL1 : 1 ≤ L)
    (hhle : ∀ i, (h i : ℝ) ≤ L ^ 2) :
    Real.logb 2 ((∏ ij ∈ (Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2)),
      (h ij.2 - h ij.1) : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 * Real.logb 2 (L ^ 2) := by
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
  set Δ : ℕ := ∏ ij ∈ (Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2)),
      (h ij.2 - h ij.1) with hΔ
  have hpos : 0 < Δ := hΔpos_aux h hh
  have hle : (Δ : ℝ) ≤ (L ^ 2) ^ (r ^ 2) := by
    rw [hΔ, Nat.cast_prod]
    calc ∏ ij ∈ (Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2)),
          (((h ij.2 - h ij.1 : ℕ)) : ℝ)
        ≤ ∏ ij ∈ (Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2)), (L ^ 2) := by
          apply Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
          intro ij _
          exact (Nat.cast_le.2 (Nat.sub_le _ _)).trans (hhle ij.2)
      _ = (L ^ 2) ^ (Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2)).card := by
          rw [Finset.prod_const]
      _ ≤ (L ^ 2) ^ (r ^ 2) := by
          apply pow_le_pow_right₀ hL2
          calc (Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2)).card
              ≤ (Finset.univ : Finset (Fin r × Fin r)).card := Finset.card_filter_le _ _
            _ = r ^ 2 := by simp [sq]
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hpos
  calc Real.logb 2 (Δ : ℝ) ≤ Real.logb 2 ((L ^ 2) ^ (r ^ 2)) :=
        Real.logb_le_logb_of_le (by norm_num) hΔr hle
    _ = (r : ℝ) ^ 2 * Real.logb 2 (L ^ 2) := by
        rw [Real.logb_pow]; push_cast; ring

lemma hκratio_aux {r : ℕ} (h : Fin r → ℕ) (hh : StrictMono h) (p₀ D₀ V p₀' Δ K : ℕ) (L : ℝ)
    (hL1 : 1 ≤ L) (hD₀ : 0 < D₀) (hK : K = V * p₀' * Δ)
    (hp₀' : p₀' = if p₀.Prime then p₀ else 1)
    (hΔ : Δ = ∏ ij ∈ (Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2)),
      (h ij.2 - h ij.1))
    (hVpos : 0 < V) (hKpos : 0 < K)
    (hVprimes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ≠ p₀ → p ∣ V)
    (hhle : ∀ i, (h i : ℝ) ≤ L ^ 2)
    (hDΔ : 10 * (r : ℝ) ^ 2 * Real.logb 2 (L ^ 2) ≤ (D₀ : ℝ)) :
    2 / 5 ≤ (K.totient : ℝ) / K * ((V : ℝ) / V.totient) := by
  have hVK : V ∣ K := ⟨p₀' * Δ, by rw [hK]; ring⟩
  rw [totient_ratio_eq V K hVpos hKpos hVK]
  set T := K.primeFactors \ V.primeFactors with hT
  have hΔpos : 0 < Δ := by rw [hΔ]; exact hΔpos_aux h hh
  have hlog : Real.logb 2 (Δ : ℝ) ≤ (r : ℝ) ^ 2 * Real.logb 2 (L ^ 2) := by
    rw [hΔ]; exact logbΔ_aux h hh L hL1 hhle
  have hTprime : ∀ p ∈ T, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hp).1
  -- split
  have hsplit : ∑ p ∈ T, 1 / (p : ℝ) =
      ∑ p ∈ T.filter (fun p => p = p₀), 1 / (p : ℝ) +
        ∑ p ∈ T.filter (fun p => ¬ p = p₀), 1 / (p : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not T (fun p => p = p₀) _).symm
  have hA : ∑ p ∈ T.filter (fun p => p = p₀), 1 / (p : ℝ) ≤ 1 / 2 := by
    by_cases hmem : p₀ ∈ T
    · have : T.filter (fun p => p = p₀) = {p₀} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨hmem, rfl⟩
      rw [this, Finset.sum_singleton]
      have := (hTprime p₀ hmem).two_le
      have h2 : (2 : ℝ) ≤ p₀ := by exact_mod_cast this
      exact one_div_le_one_div_of_le (by norm_num) h2
    · have : T.filter (fun p => p = p₀) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨h1, rfl⟩; exact hmem h1
      rw [this]; simp
  have hB : ∑ p ∈ T.filter (fun p => ¬ p = p₀), 1 / (p : ℝ) ≤ 1 / 10 := by
    have hsub : T.filter (fun p => ¬ p = p₀) ⊆ Δ.primeFactors.filter (fun p => D₀ < p) := by
      intro p hp
      obtain ⟨hpT, hpn⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpK, hpV⟩ := Finset.mem_sdiff.1 hpT
      have hpp := Nat.prime_of_mem_primeFactors hpK
      have hpd : p ∣ K := Nat.dvd_of_mem_primeFactors hpK
      have hpV' : ¬ p ∣ V := fun hh => hpV (Nat.mem_primeFactors.2 ⟨hpp, hh, hVpos.ne'⟩)
      rw [hK] at hpd
      have hpΔ : p ∣ Δ := by
        rcases (Nat.Prime.dvd_mul hpp).1 hpd with h1 | h1
        · rcases (Nat.Prime.dvd_mul hpp).1 h1 with h2 | h2
          · exact absurd h2 hpV'
          · exfalso
            rw [hp₀'] at h2
            split_ifs at h2 with hp0
            · exact hpn ((Nat.prime_dvd_prime_iff_eq hpp hp0).1 h2)
            · exact hpp.one_lt.ne' (Nat.dvd_one.1 h2)
        · exact h1
      refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hpp, hpΔ, hΔpos.ne'⟩, ?_⟩
      by_contra hle
      exact hpV' (hVprimes p hpp (not_lt.1 hle) hpn)
    calc ∑ p ∈ T.filter (fun p => ¬ p = p₀), 1 / (p : ℝ)
        ≤ ∑ p ∈ Δ.primeFactors.filter (fun p => D₀ < p), 1 / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ Real.logb 2 Δ / D₀ := sum_inv_large_primeFactors_le Δ D₀ hΔpos hD₀
      _ ≤ 1 / 10 := by
          have hDr : (0 : ℝ) < D₀ := by exact_mod_cast hD₀
          rw [div_le_iff₀ hDr]
          linarith
  have := one_sub_sum_le_prod T (fun p hp => (hTprime p hp).one_lt.le)
  linarith

lemma totient_ratio_low (hmert : ∀ A B : ℕ, 2 ≤ A → A ≤ B →
      ∑ p ∈ Nat.primesLE B \ Nat.primesLE A, (1 : ℝ) / p ≤
        Real.log (Real.log B) - Real.log (Real.log A) + 5)
    (n p₀ : ℕ) (hn : 0 < n) (L U : ℝ) (hL : 1000 ≤ L) (hU : U = Real.log L)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ p₀ → (p : ℝ) ≤ L ^ 2) :
    Real.exp (-14) / (8 * U ^ 2) ≤ (n.totient : ℝ) / n := by
  have hLpos : 0 < L := by linarith
  have hU1 : 1 < U := by
    rw [hU]; rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by
      have := Real.exp_one_lt_d9; linarith)
  have hUpos : 0 < U := by linarith
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set N : ℕ := ⌊L ^ 2⌋₊ with hN
  have hL2 : (2 : ℝ) ≤ L ^ 2 := by nlinarith
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hL2)
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNle : (N : ℝ) ≤ L ^ 2 := Nat.floor_le (by positivity)
  have hlogN : Real.log N ≤ 2 * U := by
    calc Real.log N ≤ Real.log (L ^ 2) := Real.log_le_log (by linarith) hNle
      _ = 2 * U := by rw [Real.log_pow, hU]; push_cast; ring
  have hlogNpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hll : Real.log (Real.log N) ≤ Real.log 2 + Real.log U := by
    calc Real.log (Real.log N) ≤ Real.log (2 * U) := Real.log_le_log hlogNpos hlogN
      _ = Real.log 2 + Real.log U := Real.log_mul (by norm_num) hUpos.ne'
  have hll2 : -Real.log (Real.log 2) ≤ Real.log 2 := by
    have : Real.log (1 / 2) ≤ Real.log (Real.log 2) :=
      Real.log_le_log (by norm_num) (by have := Real.log_two_gt_d9; linarith)
    rw [one_div, Real.log_inv] at this
    linarith
  set T := n.primeFactors with hT
  have hTprime : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hsplit : ∑ p ∈ T, 1 / (p : ℝ) =
      ∑ p ∈ T.filter (fun p => p = p₀), 1 / (p : ℝ) +
        ∑ p ∈ T.filter (fun p => ¬ p = p₀), 1 / (p : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not T (fun p => p = p₀) _).symm
  have hA : ∑ p ∈ T.filter (fun p => p = p₀), 1 / (p : ℝ) ≤ 1 / 2 := by
    by_cases hmem : p₀ ∈ T
    · have : T.filter (fun p => p = p₀) = {p₀} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨hmem, rfl⟩
      rw [this, Finset.sum_singleton]
      have h2 : (2 : ℝ) ≤ p₀ := by exact_mod_cast (hTprime p₀ hmem).two_le
      exact one_div_le_one_div_of_le (by norm_num) h2
    · have : T.filter (fun p => p = p₀) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨h1, rfl⟩; exact hmem h1
      rw [this]; simp
  have hsub2 : Nat.primesLE 2 ⊆ Nat.primesLE N := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hN2, hp.2⟩
  have hB0 : ∑ p ∈ T.filter (fun p => ¬ p = p₀), 1 / (p : ℝ) ≤ ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpT, hpn⟩ := Finset.mem_filter.1 hp
      rw [Nat.mem_primesLE]
      have hpp := hTprime p hpT
      refine ⟨Nat.le_floor ?_, hpp⟩
      exact hsm p hpp (Nat.dvd_of_mem_primeFactors hpT) hpn
    · intros; positivity
  have hB1 : ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) =
      ∑ p ∈ Nat.primesLE N \ Nat.primesLE 2, 1 / (p : ℝ) + ∑ p ∈ Nat.primesLE 2, 1 / (p : ℝ) :=
    (Finset.sum_sdiff hsub2).symm
  have hB2 : ∑ p ∈ Nat.primesLE 2, 1 / (p : ℝ) ≤ 1 / 2 := by
    have hsub : Nat.primesLE 2 ⊆ {2} := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      rw [Finset.mem_singleton]
      have := hp.2.two_le; omega
    calc ∑ p ∈ Nat.primesLE 2, 1 / (p : ℝ) ≤ ∑ p ∈ ({2} : Finset ℕ), 1 / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 / 2 := by simp
  have hB3 := hmert 2 N le_rfl hN2
  have hS : ∑ p ∈ T, 1 / (p : ℝ) ≤ 6 + 2 * Real.log 2 + Real.log U := by linarith
  rw [totient_div_eq_prod n hn]
  refine le_trans ?_ (prod_one_sub_ge_exp T (fun p hp => (hTprime p hp).two_le))
  have e1 : Real.exp (-(4 * Real.log 2)) = 1 / 16 := by
    rw [Real.exp_neg, show 4 * Real.log 2 = ((4 : ℕ) : ℝ) * Real.log 2 by norm_num,
      Real.exp_nat_mul, Real.exp_log two_pos]; norm_num
  have e2 : Real.exp (-(2 * Real.log U)) = 1 / U ^ 2 := by
    rw [Real.exp_neg, show 2 * Real.log U = ((2 : ℕ) : ℝ) * Real.log U by norm_num,
      Real.exp_nat_mul, Real.exp_log hUpos]; simp
  have e3 : Real.exp (-14) ≤ Real.exp (-12) / 2 := by
    have : Real.exp (-14) = Real.exp (-12) * Real.exp (-2) := by rw [← Real.exp_add]; norm_num
    rw [this]
    have h2 : Real.exp (-2) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have := Real.add_one_le_exp (2 : ℝ)
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have := Real.exp_pos (-12)
    nlinarith
  have e4 : Real.exp (-12 + -(4 * Real.log 2) + -(2 * Real.log U)) ≤
      Real.exp (-2 * ∑ p ∈ T, 1 / (p : ℝ)) := by
    apply Real.exp_le_exp.2
    linarith
  rw [Real.exp_add, Real.exp_add, e1, e2] at e4
  refine le_trans ?_ e4
  rw [div_le_iff₀ (by positivity)]
  have hU2 : 0 < U ^ 2 := by positivity
  calc Real.exp (-14) ≤ Real.exp (-12) / 2 := e3
    _ = Real.exp (-12) * (1 / 16) * (1 / U ^ 2) * (8 * U ^ 2) := by field_simp; ring

lemma hKsm_aux {r : ℕ} (h : Fin r → ℕ) (hh : StrictMono h) (p₀ V p₀' Δ K : ℕ) (L : ℝ)
    (hK : K = V * p₀' * Δ)
    (hp₀' : p₀' = if p₀.Prime then p₀ else 1)
    (hΔ : Δ = ∏ ij ∈ (Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2)),
      (h ij.2 - h ij.1))
    (hVsm : ∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ L ^ 2)
    (hhle : ∀ i, (h i : ℝ) ≤ L ^ 2) :
    ∀ p : ℕ, p.Prime → p ∣ K → p ≠ p₀ → (p : ℝ) ≤ L ^ 2 := by
  intro p hp hpK hne
  rw [hK] at hpK
  rcases (Nat.Prime.dvd_mul hp).1 hpK with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · exact hVsm p hp h2
    · exfalso
      rw [hp₀'] at h2
      split_ifs at h2 with hp0
      · exact hne ((Nat.prime_dvd_prime_iff_eq hp hp0).1 h2)
      · exact hp.one_lt.ne' (Nat.dvd_one.1 h2)
  · rw [hΔ, Prime.dvd_finset_prod_iff hp.prime] at h1
    obtain ⟨ij, hij, hd⟩ := h1
    have hlt := (Finset.mem_filter.1 hij).2
    have hlt' := hh hlt
    have hpos : 0 < h ij.2 - h ij.1 := by omega
    have h3 : p ≤ h ij.2 - h ij.1 := Nat.le_of_dvd hpos hd
    have h4 : p ≤ h ij.2 := h3.trans (Nat.sub_le _ _)
    exact (Nat.cast_le.2 h4).trans (hhle _)

lemma E0_aux (hmert : ∀ A B : ℕ, 2 ≤ A → A ≤ B →
      ∑ p ∈ Nat.primesLE B \ Nat.primesLE A, (1 : ℝ) / p ≤
        Real.log (Real.log B) - Real.log (Real.log A) + 5)
    (K p₀ : ℕ) (L U : ℝ) (hL : 1000 ≤ L) (hU : U = Real.log L)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ K → p ≠ p₀ → (p : ℝ) ≤ L ^ 2)
    (hE0U : 2 + 2 * U * (Real.log 2 + Real.log U + 7) ≤ 4 * U ^ 2 + 2) :
    1 + ∑ p ∈ K.primeFactors, Real.log p / ((p : ℝ) - 1) ≤ 4 * U ^ 2 + 2 := by
  have hLpos : 0 < L := by linarith
  have hU1 : 1 < U := by
    rw [hU]; rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by
      have := Real.exp_one_lt_d9; linarith)
  have hUpos : 0 < U := by linarith
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2g : 2 / 3 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  set N : ℕ := ⌊L ^ 2⌋₊ with hN
  have hL2 : (2 : ℝ) ≤ L ^ 2 := by nlinarith
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hL2)
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNle : (N : ℝ) ≤ L ^ 2 := Nat.floor_le (by positivity)
  have hlogN : Real.log N ≤ 2 * U := by
    calc Real.log N ≤ Real.log (L ^ 2) := Real.log_le_log (by linarith) hNle
      _ = 2 * U := by rw [Real.log_pow, hU]; push_cast; ring
  have hlogNpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hll : Real.log (Real.log N) ≤ Real.log 2 + Real.log U := by
    calc Real.log (Real.log N) ≤ Real.log (2 * U) := Real.log_le_log hlogNpos hlogN
      _ = Real.log 2 + Real.log U := Real.log_mul (by norm_num) hUpos.ne'
  have hll2 : -Real.log (Real.log 2) ≤ 1 / 2 := by
    have h1 : Real.log (1 / Real.log 2) ≤ 1 / Real.log 2 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : 1 / Real.log 2 ≤ 3 / 2 := by
      rw [div_le_iff₀ hl2p]; linarith
    rw [one_div, Real.log_inv] at h1
    rw [one_div] at h2
    linarith
  have hsub2 : Nat.primesLE 2 ⊆ Nat.primesLE N := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hN2, hp.2⟩
  have hB1 : ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) =
      ∑ p ∈ Nat.primesLE N \ Nat.primesLE 2, 1 / (p : ℝ) + ∑ p ∈ Nat.primesLE 2, 1 / (p : ℝ) :=
    (Finset.sum_sdiff hsub2).symm
  have hB2 : ∑ p ∈ Nat.primesLE 2, 1 / (p : ℝ) ≤ 1 / 2 := by
    have hsub : Nat.primesLE 2 ⊆ {2} := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      rw [Finset.mem_singleton]
      have := hp.2.two_le; omega
    calc ∑ p ∈ Nat.primesLE 2, 1 / (p : ℝ) ≤ ∑ p ∈ ({2} : Finset ℕ), 1 / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 / 2 := by simp
  have hB3 := hmert 2 N le_rfl hN2
  have hI := sum_inv_pred_le N
  have hSig : ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) - 1) ≤ 7 + Real.log 2 + Real.log U := by
    linarith
  have hSig0 : 0 ≤ ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) - 1) := by
    apply Finset.sum_nonneg
    intro p hp
    have := (Nat.mem_primesLE.1 hp).2.two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    apply div_nonneg zero_le_one; linarith
  have hcard : ((K.primeFactors.filter (fun p => N < p)).card : ℝ) ≤ 1 := by
    have : (K.primeFactors.filter (fun p => N < p)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have key : ∀ x ∈ K.primeFactors.filter (fun p => N < p), x = p₀ := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
        by_contra hne
        have := hsm x (Nat.prime_of_mem_primeFactors hx1) (Nat.dvd_of_mem_primeFactors hx1) hne
        have h3 : x ≤ N := Nat.le_floor this
        omega
      rw [key a ha, key b hb]
    exact_mod_cast this
  have h1 := sum_log_div_pred_le K N hN2
  have h2 : Real.log N * ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) - 1) ≤
      (2 * U) * (7 + Real.log 2 + Real.log U) :=
    mul_le_mul hlogN hSig hSig0 (by linarith)
  nlinarith

lemma E0nn_aux (K : ℕ) : 0 ≤ 1 + ∑ p ∈ K.primeFactors, Real.log p / ((p : ℝ) - 1) := by
  have : 0 ≤ ∑ p ∈ K.primeFactors, Real.log p / ((p : ℝ) - 1) := by
    apply Finset.sum_nonneg
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  linarith

lemma hR_aux (X r D₀ : ℕ) (L α_s : ℝ) (hLdef : L = Real.log (X : ℝ)) (hX16 : 16 ≤ X)
    (hrα : (r : ℝ) * α_s = L / 10) (hD₀ : D₀ = ⌊√L⌋₊) (hD₀24 : 24 ≤ D₀)
    (hDR : √L + 1 ≤ Real.exp (L / 10)) :
    D₀ ≤ ⌊Real.exp ((r : ℝ) * α_s)⌋₊ ∧ 1 ≤ ⌊Real.exp ((r : ℝ) * α_s)⌋₊ ∧
      ⌊Real.exp ((r : ℝ) * α_s)⌋₊ < X ∧
      ((⌊Real.exp ((r : ℝ) * α_s)⌋₊ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
  rw [hrα]
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hD1 : D₀ ≤ ⌊Real.exp (L / 10)⌋₊ := by
    apply Nat.le_floor
    have : (D₀ : ℝ) ≤ √L := by rw [hD₀]; exact Nat.floor_le (Real.sqrt_nonneg _)
    linarith
  have hexp : Real.exp (L / 10) = (X : ℝ) ^ (1 / 10 : ℝ) := by
    rw [Real.rpow_def_of_pos hXpos, hLdef]; congr 1; ring
  have hle : ((⌊Real.exp (L / 10)⌋₊ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
    rw [← hexp]; exact Nat.floor_le (Real.exp_pos _).le
  refine ⟨hD1, by omega, ?_, hle⟩
  have hlt : (X : ℝ) ^ (1 / 10 : ℝ) < X := by
    calc (X : ℝ) ^ (1 / 10 : ℝ) < (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num)
      _ = X := Real.rpow_one _
  have : ((⌊Real.exp (L / 10)⌋₊ : ℕ) : ℝ) < X := lt_of_le_of_lt hle hlt
  exact_mod_cast this



lemma hsum_aux {r : ℕ} (N : Finset ℕ) (h : Fin r → ℕ) (F : ℕ → ℝ)
    (hle : ∀ n ∈ N, (Finset.univ.filter (fun i : Fin r => (n + h i).Prime)).card ≤ 1) :
    ∑ i, ∑ n ∈ N.filter (fun n => (n + h i).Prime), F n ^ 2 ≤ ∑ n ∈ N, F n ^ 2 := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : ((Finset.univ.filter (fun i : Fin r => (n + h i).Prime)).card : ℝ) ≤ 1 := by
    exact_mod_cast hle n hn
  exact mul_le_of_le_one_left (sq_nonneg _) this

lemma Lam_eq (L : ℝ) (hL : 0 < L) (n : ℕ) :
    Real.exp (2 * (Real.log L + 5) + (n : ℝ) * Real.log L) = Real.exp 10 * L ^ (n + 2) := by
  have : 2 * (Real.log L + 5) + (n : ℝ) * Real.log L = 10 + ((n + 2 : ℕ) : ℝ) * Real.log L := by
    push_cast; ring
  rw [this, Real.exp_add, Real.exp_nat_mul, Real.exp_log hL]

lemma h15_aux (r : ℕ) (X V φV LA κl Λ S2g : ℝ) (hX : 0 < X) (hV : 0 < V) (hφ : 0 < φV)
    (hLA : 0 < LA) (hκl : 0 < κl) (hErr : (r : ℝ) * Λ ^ 2 ≤ (1 / 10) * κl * LA)
    (hVφ : V / φV ≤ 1 / κl) (hS : 1 ≤ S2g ^ r) :
    (r : ℝ) * (Λ ^ 2 * X / (φV * LA)) ≤ (1 / 10) * (X / V * S2g ^ r) := by
  have hκV : κl * V ≤ φV := by
    rw [div_le_div_iff₀ hφ hκl] at hVφ; linarith
  have e : (r : ℝ) * (Λ ^ 2 * X / (φV * LA)) = ((r : ℝ) * Λ ^ 2) * X / (φV * LA) := by ring
  have s1 : ((r : ℝ) * Λ ^ 2) * X / (φV * LA) ≤ (1 / 10 * κl * LA) * X / (φV * LA) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hErr hX.le
  have s2 : (1 / 10 * κl * LA) * X / (φV * LA) = (1 / 10) * (κl * X / φV) := by
    field_simp
  have s3 : κl * X / φV ≤ X / V := by
    rw [div_le_div_iff₀ hφ hV]
    nlinarith
  have s4 : X / V ≤ X / V * S2g ^ r := le_mul_of_one_le_right (by positivity) hS
  rw [e]
  nlinarith

lemma h16_aux (r : ℕ) (X V R Sl Q S2g ε₀ : ℝ) (hX : 1 ≤ X) (hV : 0 < V) (hSl0 : 0 ≤ Sl)
    (hSl : Sl ≤ R * Q) (hR0 : 0 ≤ R) (hR : R ≤ X ^ (1 / 10 : ℝ)) (hQ : 10 * Q ^ 2 ≤ X ^ (39 / 50 : ℝ))
    (hVle : V ≤ X ^ (2 * ε₀)) (hε : ε₀ ≤ 1 / 100) (hS : 1 ≤ S2g ^ r) :
    Sl ^ 2 ≤ (1 / 10) * (X / V * S2g ^ r) := by
  have hXp : 0 < X := by linarith
  have hQ0 : 0 ≤ Q ^ 2 := sq_nonneg _
  have h1 : Sl ^ 2 ≤ (X ^ (1 / 10 : ℝ)) ^ 2 * Q ^ 2 := by
    have : Sl ^ 2 ≤ (R * Q) ^ 2 := pow_le_pow_left₀ hSl0 hSl 2
    refine this.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR0 hR 2) hQ0
  have e1 : (X ^ (1 / 10 : ℝ)) ^ 2 = X ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le]; norm_num
  have h2 : X ^ (1 / 5 : ℝ) * (10 * Q ^ 2) ≤ X ^ (49 / 50 : ℝ) := by
    calc X ^ (1 / 5 : ℝ) * (10 * Q ^ 2) ≤ X ^ (1 / 5 : ℝ) * X ^ (39 / 50 : ℝ) :=
          mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = X ^ (49 / 50 : ℝ) := by rw [← Real.rpow_add hXp]; norm_num
  have h3 : X ^ (49 / 50 : ℝ) * V ≤ X := by
    have : V ≤ X ^ (1 / 50 : ℝ) :=
      hVle.trans (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
    calc X ^ (49 / 50 : ℝ) * V ≤ X ^ (49 / 50 : ℝ) * X ^ (1 / 50 : ℝ) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = X := by rw [← Real.rpow_add hXp]; norm_num
  have h4 : X ^ (49 / 50 : ℝ) ≤ X / V := by
    rw [le_div_iff₀ hV]; exact h3
  have h5 : X / V ≤ X / V * S2g ^ r := le_mul_of_one_le_right (by positivity) hS
  rw [e1] at h1
  nlinarith



lemma hq_aux {r : ℕ} (X V K R p₀ : ℕ) (d e : Fin r → ℕ) (hX : 1 ≤ X) (hVK : V ∣ K)
    (hp₀K : p₀.Prime → p₀ ∣ K)
    (hd : (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K)
    (he : (∀ i, 1 ≤ e i) ∧ Squarefree (∏ i, e i) ∧ (∏ i, e i).Coprime K)
    (hd4 : ∏ i, d i ≤ R) (he4 : ∏ i, e i ≤ R)
    (hcp : ∀ i j, i ≠ j → (d i).Coprime (e j)) (hR : (R : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ)) :
    (∏ i, (d i).lcm (e i)) ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
      (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)) := by
  obtain ⟨hsq, hcK, hle, h1⟩ := lcm_prod_props K d e hd he hcp
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, ?_⟩, hsq, ?_, ?_⟩
  · apply Nat.le_floor
    have h2 : ∏ i, (d i).lcm (e i) ≤ R * R := hle.trans (Nat.mul_le_mul hd4 he4)
    have h3 : ((∏ i, (d i).lcm (e i) : ℕ) : ℝ) ≤ (R : ℝ) * R := by exact_mod_cast h2
    have h4 : (R : ℝ) * R ≤ (X : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) :=
      mul_le_mul hR hR (Nat.cast_nonneg _) (by positivity)
    have h5 : (X : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) = (X : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have h6 : (X : ℝ) ^ (1 / 5 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hXr (by norm_num)
    linarith
  · exact Nat.Coprime.coprime_dvd_right hVK hcK
  · intro hp hpq
    have hpK := hp₀K hp
    have := Nat.eq_one_of_dvd_coprimes hcK hpq hpK
    exact hp.one_lt.ne' this

lemma hLX_aux (X : ℕ) (L : ℝ) (hLdef : L = Real.log (X : ℝ)) (hX : 1 ≤ X)
    (hL : 1 ≤ L) (hDR : √L + 1 ≤ Real.exp (L / 10)) : L ^ 2 ≤ X := by
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X := by linarith
  have hexp : Real.exp (L / 10) = (X : ℝ) ^ (1 / 10 : ℝ) := by
    rw [Real.rpow_def_of_pos hXpos, ← hLdef]; congr 1; ring
  have h1 : √L ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by rw [← hexp]; linarith
  have h2 : L ^ 2 = (√L) ^ 4 := by
    have := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ L)
    calc L ^ 2 = (√L ^ 2) ^ 2 := by rw [this]
      _ = √L ^ 4 := by ring
  have h3 : (√L) ^ 4 ≤ ((X : ℝ) ^ (1 / 10 : ℝ)) ^ 4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 4
  have h4 : ((X : ℝ) ^ (1 / 10 : ℝ)) ^ 4 = (X : ℝ) ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
  have h5 : (X : ℝ) ^ (2 / 5 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hXr (by norm_num)
  rw [Real.rpow_one] at h5
  linarith

lemma hS2_aux {r : ℕ} (X V ν K R p₀ : ℕ) (h : Fin r → ℕ) (D : Finset (Fin r → ℕ))
    (lam : (Fin r → ℕ) → ℝ) (A Λ ε₀ : ℝ)
    (hVpos : 0 < V) (hVsq : Squarefree V) (hVle : (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀))
    (hVsm : ∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log (X : ℝ) ^ 2)
    (hp₀V : p₀.Prime → ¬ p₀ ∣ V) (hVK : V ∣ K) (hp₀K : p₀.Prime → p₀ ∣ K)
    (hD : ∀ d ∈ D, (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K)
    (hDR : ∀ d ∈ D, ∀ i, d i ≤ R) (hDprod : ∀ d ∈ D, ∏ i, d i ≤ R) (hRX : R < X)
    (hR10 : (R : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ))
    (hΔ : ∀ p : ℕ, p.Prime → ∀ i j : Fin r, i ≠ j → (p : ℤ) ∣ (h i : ℤ) - h j → p ∣ K)
    (hνcop : ∀ i, Nat.Coprime (ν + h i) V) (hhX : ∀ i, h i ≤ X)
    (hlam : ∀ d ∈ D, |lam d| ≤ Λ) (hX1 : 1 ≤ X)
    (hp₀ : ∀ (V s a : ℕ), 1 ≤ V → Squarefree V → (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀) →
        (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ Real.log (X : ℝ) ^ 2) →
        (p₀.Prime → ¬ p₀ ∣ V) → s ≤ X → Nat.Coprime a V →
        (X : ℝ) / (2 * (V.totient : ℝ) * Real.log (X : ℝ)) ≤
          (((Finset.Ioc (X + s) (2 * X + s)).filter
            (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) ∧
        ∀ f : ℕ → ℕ, (∀ q : ℕ, 1 ≤ q → f q % V = a % V ∧ Nat.Coprime (f q) (V * q)) →
          ∑ q ∈ (Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
              (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)),
            (((4 ^ r : ℕ) : ℝ)) ^ q.primeFactors.card *
              |(((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % (V * q) = f q % (V * q))).card : ℝ) -
                (((Finset.Ioc (X + s) (2 * X + s)).filter
                  (fun p => p.Prime ∧ p % V = a % V)).card : ℝ) / (q.totient : ℝ)| ≤
            (X : ℝ) / ((V.totient : ℝ) * Real.log (X : ℝ) ^ A)) (i₀ : Fin r) :
    (((Finset.Ioc (X + h i₀) (2 * X + h i₀)).filter
        (fun p => p.Prime ∧ p % V = (ν + h i₀) % V)).card : ℝ) *
      (∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
        if (∀ i j, i ≠ j → (d i).Coprime (e j)) then
          lam d * lam e / (∏ i, (d i).lcm (e i)).totient else 0) -
      Λ ^ 2 * X / ((V.totient : ℝ) * Real.log (X : ℝ) ^ A) ≤
    ∑ n ∈ ((Finset.Ioc X (2 * X)).filter (fun n => n % V = ν % V)).filter
        (fun n => (n + h i₀).Prime),
      (∑ d ∈ D.filter (fun d => ∀ i, d i ∣ n + h i), lam d) ^ 2 ∧
    (X : ℝ) / (2 * (V.totient : ℝ) * Real.log (X : ℝ)) ≤
      (((Finset.Ioc (X + h i₀) (2 * X + h i₀)).filter
        (fun p => p.Prime ∧ p % V = (ν + h i₀) % V)).card : ℝ) := by
  obtain ⟨c, hc1, hc2⟩ := sieve_S2 X V ν K R h D lam i₀ hVpos hVK hD hDR hRX hΔ hνcop
  have HA := hp₀ V (h i₀) (ν + h i₀) hVpos hVsq hVle hVsm hp₀V (hhX i₀) (hνcop i₀)
  refine ⟨?_, HA.1⟩
  have key := S2_lower V (ν + h i₀) D lam i₀ Λ
    ((((Finset.Ioc (X + h i₀) (2 * X + h i₀)).filter
        (fun p => p.Prime ∧ p % V = (ν + h i₀) % V)).card : ℝ))
    ((X : ℝ) / ((V.totient : ℝ) * Real.log (X : ℝ) ^ A))
    (fun m c => (((Finset.Ioc (X + h i₀) (2 * X + h i₀)).filter
        (fun p => p.Prime ∧ p % m = c % m)).card : ℝ)) c
    ((Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter
      (fun q => Squarefree q ∧ Nat.Coprime q V ∧ (p₀.Prime → ¬ p₀ ∣ q)))
    hVpos (hνcop i₀) (Nat.cast_nonneg _) hlam
    (fun d hd e he hd1 he1 hcp => ⟨hq_aux X V K R p₀ d e hX1 hVK hp₀K (hD d hd) (hD e he)
      (hDprod d hd) (hDprod e he) hcp hR10, (hc1 d hd e he hd1 he1 hcp).1,
      (hc1 d hd e he hd1 he1 hcp).2⟩)
    (fun q hq => by
      obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hq
      exact ⟨h2, (Finset.mem_Icc.1 h1).1⟩)
    HA.2
  simp only [] at key
  rw [hc2]
  have e : Λ ^ 2 * (X : ℝ) / ((V.totient : ℝ) * Real.log (X : ℝ) ^ A) =
      Λ ^ 2 * ((X : ℝ) / ((V.totient : ℝ) * Real.log (X : ℝ) ^ A)) := by ring
  rw [e]
  exact key

lemma g_int (g : ℝ → ℝ) (M : ℝ) (hm : Measurable g) (h01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (hs : ∀ u, u < 0 ∨ M ≤ u → g u = 0) : MeasureTheory.Integrable g := by
  have hb : MeasureTheory.Integrable (Set.indicator (Set.Icc 0 M) (fun _ => (1 : ℝ))) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
    exact MeasureTheory.integrableOn_const measure_Icc_lt_top.ne
  refine MeasureTheory.Integrable.mono' hb hm.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h01 u).1]
  by_cases hu : u ∈ Set.Icc 0 M
  · rw [Set.indicator_of_mem hu]; exact (h01 u).2
  · rw [Set.indicator_of_notMem hu]
    have : u < 0 ∨ M ≤ u := by
      rw [Set.mem_Icc] at hu; push_neg at hu
      by_cases h0 : 0 ≤ u
      · right; exact (hu h0).le
      · left; linarith
    rw [hs u this]

lemma g_int_sq (g : ℝ → ℝ) (M : ℝ) (hm : Measurable g) (h01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (hs : ∀ u, u < 0 ∨ M ≤ u → g u = 0) :
    MeasureTheory.Integrable (fun u => g u ^ 2) ∧
      ∫ u : ℝ, g u ^ 2 ≤ ∫ u : ℝ, g u := by
  have hi := g_int g M hm h01 hs
  have hi2 : MeasureTheory.Integrable (fun u => g u ^ 2) := by
    refine MeasureTheory.Integrable.mono' hi (hm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [(h01 u).1, (h01 u).2]
  refine ⟨hi2, MeasureTheory.integral_mono hi2 hi fun u => ?_⟩
  show g u ^ 2 ≤ g u
  nlinarith [(h01 u).1, (h01 u).2]

lemma h1D_arith (r D₀ κ α a γ E₀ S1g S2g N1 N2 I1 I2 M s : ℝ) (hr16 : 16 ≤ r) (hD24 : 24 ≤ D₀)
    (hE : 0 ≤ E₀) (hκ : 0 ≤ κ) (hα : 0 < α) (hγ : 0 < γ)
    (ht : 1000 * (r + 1) * (E₀ + 2) ≤ κ * α * γ) (hag : γ ≤ a)
    (hS1 : κ * α * a - 2 ≤ S1g)
    (hS2u : S2g ≤ (1 + 2 / D₀) * κ * α * γ + 2 * (E₀ + 2))
    (hS2l : κ * α * γ - 2 ≤ S2g)
    (hN1 : N1 ≤ (1 + 2 * ((1 + 1 : ℕ) : ℝ) / D₀) * κ * α * I1 + 2 * M * (E₀ + 2))
    (hI1 : I1 ≤ 1 / 4 * γ)
    (hN2 : N2 ≤ (1 + 2 * ((2 + 1 : ℕ) : ℝ) / D₀) * κ * α * I2 + 2 * M ^ 2 * (E₀ + 2))
    (hI2 : I2 ≤ s * γ) (hs : 0 ≤ s) (hMs : M ^ 2 = s) (hM : M ≤ r) (hM0 : 0 ≤ M) :
    κ * α * a - 2 ≤ S1g ∧ S2g ≤ (1 + 2 / D₀) * κ * α * γ + 2 * (E₀ + 2) ∧
      κ * α * γ - 2 ≤ S2g ∧ N1 / S2g ≤ 1 / 3 ∧ N2 / S2g ≤ 2 * s ∧ 0 < S2g ∧ 0 < S1g ∧
      1000 * (E₀ + 2) ≤ κ * α * γ ∧ 1000 ≤ κ * α * γ := by
  have hD0 : 0 < D₀ := by linarith
  set t := κ * α * γ with htdef
  have hκα : 0 ≤ κ * α := mul_nonneg hκ hα.le
  have hE2 : 0 ≤ E₀ + 2 := by linarith
  have ht1 : 1000 * (E₀ + 2) ≤ t := by nlinarith
  have ht2 : 34000 ≤ t := by nlinarith
  have hS2pos : 0 < S2g := by linarith
  have hS1pos : 0 < S1g := by
    have : κ * α * γ ≤ κ * α * a := mul_le_mul_of_nonneg_left hag hκα
    linarith
  have c1 : (1 + 2 * ((1 + 1 : ℕ) : ℝ) / D₀) ≤ 7 / 6 := by
    have : 2 * ((1 + 1 : ℕ) : ℝ) / D₀ ≤ 1 / 6 := by
      rw [div_le_iff₀ hD0]; push_cast; linarith
    linarith
  have c2 : (1 + 2 * ((2 + 1 : ℕ) : ℝ) / D₀) ≤ 5 / 4 := by
    have : 2 * ((2 + 1 : ℕ) : ℝ) / D₀ ≤ 1 / 4 := by
      rw [div_le_iff₀ hD0]; push_cast; linarith
    linarith
  have c1n : 0 ≤ (1 + 2 * ((1 + 1 : ℕ) : ℝ) / D₀) := by positivity
  have c2n : 0 ≤ (1 + 2 * ((2 + 1 : ℕ) : ℝ) / D₀) := by positivity
  refine ⟨hS1, hS2u, hS2l, ?_, ?_, hS2pos, hS1pos, ht1, by linarith⟩
  · rw [div_le_iff₀ hS2pos]
    have a1 : (1 + 2 * ((1 + 1 : ℕ) : ℝ) / D₀) * κ * α * I1 ≤ 7 / 6 * κ * α * (1 / 4 * γ) := by
      have h1 : 0 ≤ (1 + 2 * ((1 + 1 : ℕ) : ℝ) / D₀) * κ * α := by positivity
      calc (1 + 2 * ((1 + 1 : ℕ) : ℝ) / D₀) * κ * α * I1
          ≤ (1 + 2 * ((1 + 1 : ℕ) : ℝ) / D₀) * κ * α * (1 / 4 * γ) :=
            mul_le_mul_of_nonneg_left hI1 h1
        _ ≤ 7 / 6 * κ * α * (1 / 4 * γ) := by
            have : (1 + 2 * ((1 + 1 : ℕ) : ℝ) / D₀) * (κ * α) ≤ 7 / 6 * (κ * α) :=
              mul_le_mul_of_nonneg_right c1 hκα
            have h2 : 0 ≤ 1 / 4 * γ := by positivity
            have := mul_le_mul_of_nonneg_right this h2
            linarith
    have a2 : 2 * M * (E₀ + 2) ≤ t / 500 := by
      have : 2 * M * (E₀ + 2) ≤ 2 * r * (E₀ + 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hE2
      nlinarith
    have : 7 / 6 * κ * α * (1 / 4 * γ) = 7 / 24 * t := by rw [htdef]; ring
    nlinarith
  · rw [div_le_iff₀ hS2pos]
    have a1 : (1 + 2 * ((2 + 1 : ℕ) : ℝ) / D₀) * κ * α * I2 ≤ 5 / 4 * s * t := by
      have h1 : 0 ≤ (1 + 2 * ((2 + 1 : ℕ) : ℝ) / D₀) * κ * α := by positivity
      calc (1 + 2 * ((2 + 1 : ℕ) : ℝ) / D₀) * κ * α * I2
          ≤ (1 + 2 * ((2 + 1 : ℕ) : ℝ) / D₀) * κ * α * (s * γ) :=
            mul_le_mul_of_nonneg_left hI2 h1
        _ ≤ 5 / 4 * κ * α * (s * γ) := by
            have : (1 + 2 * ((2 + 1 : ℕ) : ℝ) / D₀) * (κ * α) ≤ 5 / 4 * (κ * α) :=
              mul_le_mul_of_nonneg_right c2 hκα
            have h2 : 0 ≤ s * γ := by positivity
            have := mul_le_mul_of_nonneg_right this h2
            linarith
        _ = 5 / 4 * s * t := by rw [htdef]; ring
    rw [hMs] at hN2
    have a2 : 2 * s * (E₀ + 2) ≤ s * (t / 500) := by
      have : 2 * (E₀ + 2) ≤ t / 500 := by linarith
      nlinarith
    have : N2 ≤ s * (2 * (t - 2)) := by nlinarith
    calc N2 ≤ s * (2 * (t - 2)) := this
      _ ≤ s * (2 * S2g) := by
          apply mul_le_mul_of_nonneg_left _ hs
          linarith
      _ = 2 * s * S2g := by ring


end MainHelpers

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R1.H1 := by
  intro hHA hH2 hH3 hH4
  obtain ⟨hprim, hmert, habel⟩ := hH2
  obtain ⟨d₁, d₂, hd₁, -, hGev⟩ := hH4
  have hrev : ∀ᶠ r : ℕ in Filter.atTop,
      16 ≤ r ∧ 20 / √(r : ℝ) ≤ 1 / 4 ∧ 2000 ≤ d₁ * Real.log r := hrev_lemma d₁ hd₁
  obtain ⟨r, ⟨g, hgm, hg01, hganti, hgsupp, hγlow, hmom1, hmom2, hα2, -⟩, hr16, hrsq, hrlog⟩ :=
    (hGev.and hrev).exists
  set γ : ℝ := ∫ u : ℝ, (g u) ^ 2 with hγdef
  set a : ℝ := ∫ u : ℝ, g u with hadef
  have hγpos : 0 < γ := by
    have hr1 : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
    have := Real.log_pos hr1
    exact lt_of_lt_of_le (by positivity) hγlow
  set A : ℝ := 2 * r + 10 with hAdef
  obtain ⟨ε₀, hε₀, hε₀1, hXev⟩ := hHA (4 ^ r) A
  refine ⟨ε₀, hε₀, hε₀1, r, by omega, ?_⟩
  -- conditions on `X` alone (`L = log X`, `U = log L`)
  have hXbig : ∀ᶠ X : ℕ in Filter.atTop,
      let L := Real.log (X : ℝ)
      let U := Real.log L
      let κl := Real.exp (-14) / (8 * U ^ 2)
      16 ≤ X ∧ 1000 ≤ L ∧ 10 ≤ U ∧ 8 * U ^ 2 + 8 ≤ L / 2 ∧
      (4 : ℝ) ^ ⌊√L⌋₊ ≤ (X : ℝ) ^ ε₀ ∧
      800 * (r : ℝ) ^ 2 + 24 ≤ (⌊√L⌋₊ : ℝ) ∧
      10 * (r : ℝ) ^ 2 * Real.logb 2 (L ^ 2) ≤ (⌊√L⌋₊ : ℝ) ∧
      2 + 2 * U * (Real.log 2 + Real.log U + 7) ≤ 4 * U ^ 2 + 2 ∧
      1000 * ((r : ℝ) + 1) * (4 * U ^ 2 + 6) ≤ κl * (L / 10 / r) * γ ∧
      (r : ℝ) * (Real.exp 10 * L ^ (r + 2)) ^ 2 ≤ (1 / 10) * κl * L ^ A ∧
      10 * Real.exp 20 * L ^ (4 * r + 4) ≤ (X : ℝ) ^ (39 / 50 : ℝ) ∧
      √L + 1 ≤ Real.exp (L / 10) :=
    hXbig_lemma r hr16 ε₀ γ A hε₀ hγpos hAdef
  filter_upwards [hXev, hXbig] with X hXA hXb
  obtain ⟨hX16, hL1000, hU10, hU2, h4D, hDbig, hDΔ, hE0U, hT, hErr1, hErr2, hDR⟩ := hXb
  obtain ⟨p₀, hp₀⟩ := hXA
  refine ⟨p₀, ?_⟩
  intro W b h hW1 hWsq hWle hWsm hp₀W hh hhle hadm hcop
  set L : ℝ := Real.log (X : ℝ) with hLdef
  set U : ℝ := Real.log L with hUdef
  set D₀ : ℕ := ⌊√L⌋₊ with hD₀def
  set S₁ : Finset ℕ := (Finset.range (D₀ + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ W ∧ p ≠ p₀)
    with hS₁def
  set V : ℕ := W * ∏ p ∈ S₁, p with hVdef
  set p₀' : ℕ := if p₀.Prime then p₀ else 1 with hp₀'def
  set Δ : ℕ := ∏ ij ∈ (Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2)),
    (h ij.2 - h ij.1) with hΔdef
  set K : ℕ := V * p₀' * Δ with hKdef
  set α_s : ℝ := L / 10 / r with hαdef
  set R : ℕ := ⌊Real.exp ((r : ℝ) * α_s)⌋₊ with hRdef
  have hS₁ : ∀ p ∈ S₁, p.Prime ∧ ¬ p ∣ W := fun p hp => by
    have := (Finset.mem_filter.mp hp).2; exact ⟨this.1, this.2.1⟩
  obtain ⟨ν, hνW, hνcop⟩ := exists_nu W b S₁ h (by omega) hS₁ hadm hcop
  -- basic facts
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hLpos : 0 < L := by linarith
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hα_pos : 0 < α_s := by rw [hαdef]; positivity
  have hrα : (r : ℝ) * α_s = L / 10 := by rw [hαdef]; field_simp
  have hD₀24 : 24 ≤ D₀ := by
    have : (24 : ℝ) ≤ D₀ := by nlinarith [sq_nonneg (r : ℝ)]
    exact_mod_cast this
  have hD₀r : 4 * r ^ 2 ≤ D₀ := by
    have : ((4 * r ^ 2 : ℕ) : ℝ) ≤ D₀ := by push_cast; nlinarith [sq_nonneg (r : ℝ)]
    exact_mod_cast this
  have hsqrtL : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hDL : (D₀ : ℝ) ≤ L ^ 2 := by
    have : (D₀ : ℝ) ≤ √L := Nat.floor_le (Real.sqrt_nonneg _)
    nlinarith
  -- the modulus `V`
  have hV : 0 < V ∧ Squarefree V ∧ (V : ℝ) ≤ (X : ℝ) ^ (2 * ε₀) ∧
      (∀ p : ℕ, p.Prime → p ∣ V → (p : ℝ) ≤ L ^ 2) ∧ (p₀.Prime → ¬ p₀ ∣ V) ∧ W ∣ V :=
    hV_aux W p₀ D₀ (X : ℝ) L ε₀ (by exact_mod_cast (show 1 ≤ X by omega)) hε₀.le hprim hW1 hWsq
      hWle hWsm hp₀W h4D hDL
  obtain ⟨hVpos, hVsq, hVle, hVsm, hp₀V, hWV⟩ := hV
  -- `Δ` and `K`
  have hΔdvd : ∀ p : ℕ, p.Prime → ∀ i j : Fin r, i ≠ j → (p : ℤ) ∣ (h i : ℤ) - h j → p ∣ K :=
    hΔdvd_aux h hh K (Dvd.intro_left (V * p₀') (by rw [hKdef]))
  have hKpos : 0 < K :=
    hKpos_aux p₀ V Δ K hKdef hVpos (hΔpos_aux h hh)
  have hVK : V ∣ K := ⟨p₀' * Δ, by rw [hKdef]; ring⟩
  have hp₀K : p₀.Prime → p₀ ∣ K := hp₀K_aux p₀ V Δ K hKdef
  have hKprimes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K :=
    hKprimes_aux W p₀ D₀ V K hVdef hVK hp₀K
  set κ : ℝ := (K.totient : ℝ) / K with hκdef
  set κl : ℝ := Real.exp (-14) / (8 * U ^ 2) with hκldef
  set E₀ : ℝ := 1 + ∑ p ∈ K.primeFactors, Real.log p / ((p : ℝ) - 1) with hE₀def
  have hVprimes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ≠ p₀ → p ∣ V :=
    hVprimes_aux W p₀ D₀ V hVdef
  have hKsm : ∀ p : ℕ, p.Prime → p ∣ K → p ≠ p₀ → (p : ℝ) ≤ L ^ 2 :=
    hKsm_aux h hh p₀ V p₀' Δ K L hKdef hp₀'def hΔdef hVsm hhle
  have hκratio : 2 / 5 ≤ κ * ((V : ℝ) / V.totient) :=
    hκratio_aux h hh p₀ D₀ V p₀' Δ K L (by linarith) (by omega) hKdef hp₀'def hΔdef hVpos hKpos
      hVprimes hhle hDΔ
  have hκl_pos : 0 < κl := by rw [hκldef]; positivity
  have hκlow : κl ≤ κ :=
    totient_ratio_low hmert K p₀ hKpos L U hL1000 hUdef hKsm
  have hVφ : (V : ℝ) / V.totient ≤ 1 / κl := by
    have h1 : κl ≤ (V.totient : ℝ) / V :=
      totient_ratio_low hmert V p₀ hVpos L U hL1000 hUdef (fun p hp hpV _ => hVsm p hp hpV)
    have hφ : 0 < (V.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hVpos
    have hVr : (0 : ℝ) < V := by exact_mod_cast hVpos
    rw [show (V : ℝ) / V.totient = 1 / ((V.totient : ℝ) / V) by field_simp]
    exact one_div_le_one_div_of_le hκl_pos h1
  have hE₀ : E₀ ≤ 4 * U ^ 2 + 2 :=
    E0_aux hmert K p₀ L U hL1000 hUdef hKsm hE0U
  have hE₀nn : 0 ≤ E₀ := E0nn_aux K
  have hR : D₀ ≤ R ∧ 1 ≤ R ∧ R < X ∧ (R : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) :=
    hR_aux X r D₀ L α_s hLdef hX16 hrα hD₀def hD₀24 hDR
  obtain ⟨hD₀R, hR1, hRX, hRX10⟩ := hR
  have hLX : L ^ 2 ≤ X := hLX_aux X L hLdef (by omega) (by linarith) hDR
  have hhX : ∀ i, h i ≤ X := fun i => by
    have : (h i : ℝ) ≤ X := (hhle i).trans hLX
    exact_mod_cast this
  -- one-dimensional sums
  set Us := (Icc 1 ⌊Real.exp ((r : ℝ) ^ (1 / 4 : ℝ) * α_s)⌋₊).filter
    (fun n => Squarefree n ∧ n.Coprime K) with hUsdef
  set S2g : ℝ := ∑ n ∈ Us, (g (Real.log n / α_s)) ^ 2 / n.totient with hS2gdef
  set S1g : ℝ := ∑ n ∈ Us, g (Real.log n / α_s) / n.totient with hS1gdef
  have h1D : κ * α_s * a - 2 ≤ S1g ∧ S2g ≤ (1 + 2 / (D₀ : ℝ)) * κ * α_s * γ + 2 * (E₀ + 2) ∧
      κ * α_s * γ - 2 ≤ S2g ∧
      (∑ n ∈ Us, (Real.log n / α_s) * (g (Real.log n / α_s)) ^ 2 / n.totient) / S2g ≤ 1 / 3 ∧
      (∑ n ∈ Us, (Real.log n / α_s) ^ 2 * (g (Real.log n / α_s)) ^ 2 / n.totient) / S2g ≤
        2 * (r : ℝ) ^ (1 / 2 : ℝ) ∧ 0 < S2g ∧ 0 < S1g ∧ 1000 * (E₀ + 2) ≤ κ * α_s * γ ∧
      1000 ≤ κ * α_s * γ := by
    have hMpos : 0 < (r : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hr_pos _
    obtain ⟨hA1, -, -⟩ := habel K D₀ α_s _ g (by omega) hα_pos hMpos hKprimes hgm hg01 hganti hgsupp
    have hg201 : ∀ u, 0 ≤ g u ^ 2 ∧ g u ^ 2 ≤ 1 := fun u =>
      ⟨sq_nonneg _, by nlinarith [(hg01 u).1, (hg01 u).2]⟩
    have hg2anti : AntitoneOn (fun u => g u ^ 2) (Set.Ici 0) := fun x hx y hy hxy =>
      pow_le_pow_left₀ (hg01 y).1 (hganti hx hy hxy) 2
    have hg2supp : ∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → (fun u => g u ^ 2) u = 0 :=
      fun u hu => by simp only [hgsupp u hu]; norm_num
    obtain ⟨hA2, hB2, hC2⟩ := habel K D₀ α_s _ (fun u => g u ^ 2) (by omega) hα_pos hMpos hKprimes
      (hgm.pow_const 2) hg201 hg2anti hg2supp
    have hmom1' := hC2 1 le_rfl
    have hmom2' := hC2 2 (by norm_num)
    simp only [pow_one] at hmom1'
    have hγa : γ ≤ a := (g_int_sq g _ hgm hg01 hgsupp).2
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have hκnn : 0 ≤ κ := by rw [hκdef]; positivity
    have hT' : 1000 * ((r : ℝ) + 1) * (E₀ + 2) ≤ κ * α_s * γ := by
      have h1 : κl * (L / 10 / r) * γ ≤ κ * α_s * γ := by
        rw [hαdef]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκlow
          (by positivity)) hγpos.le
      have h2 : 1000 * ((r : ℝ) + 1) * (E₀ + 2) ≤ 1000 * ((r : ℝ) + 1) * (4 * U ^ 2 + 6) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hMr : (r : ℝ) ^ (1 / 4 : ℝ) ≤ r := by
      calc (r : ℝ) ^ (1 / 4 : ℝ) ≤ (r : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
        _ = r := Real.rpow_one _
    have hMs : ((r : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (r : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
    exact h1D_arith r D₀ κ α_s a γ E₀ S1g S2g _ _ _ _ ((r : ℝ) ^ (1 / 4 : ℝ))
      ((r : ℝ) ^ (1 / 2 : ℝ)) (by exact_mod_cast hr16) (by exact_mod_cast hD₀24) hE₀nn hκnn
      hα_pos hγpos hT' hγa hA1 hB2 hA2 hmom1' hmom1 hmom2' hmom2 (by positivity) hMs hMr
      hMpos.le
  obtain ⟨hS1g, hS2gu, hS2gl, hμ, hσ, hS2gpos, hS1gpos, h14, h14'⟩ := h1D
  -- the sieve weights
  set D := (Fintype.piFinset (fun _ : Fin r => Icc 1 R)).filter
      (fun d => Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K ∧ ∏ i, d i ≤ R) with hDdef
  set y : (Fin r → ℕ) → ℝ := fun d => ∏ i, g (Real.log (d i) / α_s) with hydef
  set lam : (Fin r → ℕ) → ℝ := fun d =>
      (ArithmeticFunction.moebius (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
        ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / (∏ i, w i).totient with hlamdef
  set cp : (Fin r → ℕ) → (Fin r → ℕ) → Prop := fun d e => ∀ i j, i ≠ j → (d i).Coprime (e j)
    with hcpdef
  set Q1 : ℝ := ∑ d ∈ D, ∑ e ∈ D,
      if cp d e then lam d * lam e / (∏ i, (d i).lcm (e i) : ℕ) else 0 with hQ1def
  set Q2 : Fin r → ℝ := fun i₀ => ∑ d ∈ D.filter (fun d => d i₀ = 1),
      ∑ e ∈ D.filter (fun e => e i₀ = 1),
        if cp d e then lam d * lam e / (∏ i, (d i).lcm (e i)).totient else 0 with hQ2def
  have hSel : |Q1 - S2g ^ r| ≤ (20 * (r : ℝ) ^ 2 / D₀ + 20 / √(r : ℝ)) * S2g ^ r ∧
      ∀ i₀ : Fin r, |Q2 i₀ - S2g ^ (r - 1) * S1g ^ 2| ≤
        (200 * (r : ℝ) ^ 2 / D₀ + 20 / √(r : ℝ)) * (S2g ^ (r - 1) * S1g ^ 2) :=
    hH3 r K D₀ R α_s g hr16 (by omega) hD₀r hR1 hKprimes hα_pos rfl hg01 hganti hgsupp
      hS2gpos hS1gpos hμ hσ
  set Λ : ℝ := Real.exp (2 * (U + 5) + (r : ℝ) * U) with hΛdef
  have hlamb : (∀ d ∈ D, |lam d| ≤ Λ) ∧
      ∑ d ∈ D, |lam d| ≤ (R : ℝ) * Real.exp (2 * (U + 5) + 2 * (r : ℝ) * U) :=
    lam_and_D_bounds hmert habel hr16 (by omega) hD₀R hKprimes hα_pos rfl hrα hU10 rfl hL1000
      hE₀ hU2 hg01
  -- the sieve sums
  set N := (Ioc X (2 * X)).filter (fun n => n % V = ν % V) with hNdef
  set F : ℕ → ℝ := fun n => ∑ d ∈ D.filter (fun d => ∀ i, d i ∣ n + h i), lam d with hFdef
  have hDprops : ∀ d ∈ D, (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K := by
    intro d hd
    obtain ⟨h1, h2, h3, -⟩ := Finset.mem_filter.1 hd
    exact ⟨fun i => (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 h1 i)).1, h2, h3⟩
  have hDR : ∀ d ∈ D, ∀ i, d i ≤ R := by
    intro d hd i
    obtain ⟨h1, -⟩ := Finset.mem_filter.1 hd
    exact (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 h1 i)).2
  have hS1 : ∑ n ∈ N, F n ^ 2 ≤ (X : ℝ) / V * Q1 + (∑ d ∈ D, |lam d|) ^ 2 :=
    sieve_S1 X V ν K h D lam hVpos hVK hDprops hΔdvd
  set φV : ℝ := (V.totient : ℝ) with hφVdef
  set πv : Fin r → ℝ := fun i => (((Ioc (X + h i) (2 * X + h i)).filter
      (fun p => p.Prime ∧ p % V = (ν + h i) % V)).card : ℝ) with hπvdef
  have hφVpos : 0 < φV := by rw [hφVdef]; exact_mod_cast Nat.totient_pos.mpr hVpos
  have hS2 : ∀ i₀ : Fin r, πv i₀ * Q2 i₀ - Λ ^ 2 * X / (φV * L ^ A) ≤
      ∑ n ∈ N.filter (fun n => (n + h i₀).Prime), F n ^ 2 ∧
      X / (2 * φV * L) ≤ πv i₀ := fun i₀ =>
    hS2_aux X V ν K R p₀ h D lam A Λ ε₀ hVpos hVsq hVle hVsm hp₀V hVK hp₀K hDprops hDR
      (fun d hd => (Finset.mem_filter.1 hd).2.2.2) hRX hRX10 hΔdvd (fun i => hνcop i) hhX
      hlamb.1 (by omega) hp₀ i₀
  -- conclusion by contradiction
  by_contra hno
  have hsum : ∑ i, ∑ n ∈ N.filter (fun n => (n + h i).Prime), F n ^ 2 ≤ ∑ n ∈ N, F n ^ 2 := by
    apply hsum_aux N h F
    intro n hn
    by_contra hc
    push_neg at hc
    obtain ⟨hnN, hnV⟩ := Finset.mem_filter.1 hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.1 hnN
    apply hno
    exact ⟨n, hn1.le, hn2, (Nat.ModEq.of_dvd hWV hnV).trans hνW, hc⟩
  have hS2g1 : 1 ≤ S2g ^ r := one_le_pow₀ (by linarith)
  have hΛeq : Λ = Real.exp 10 * L ^ (r + 2) := Lam_eq L hLpos r
  have h15 : (r : ℝ) * (Λ ^ 2 * X / (φV * L ^ A)) ≤ (1 / 10) * (X / V * S2g ^ r) :=
    h15_aux r X V φV (L ^ A) κl Λ S2g hXpos (by exact_mod_cast hVpos) hφVpos
      (Real.rpow_pos_of_pos hLpos A) hκl_pos (by rw [hΛeq]; exact hErr1) hVφ hS2g1
  have h16 : (∑ d ∈ D, |lam d|) ^ 2 ≤ (1 / 10) * (X / V * S2g ^ r) := by
    have hQe : Real.exp (2 * (U + 5) + 2 * (r : ℝ) * U) = Real.exp 10 * L ^ (2 * r + 2) := by
      have := Lam_eq L hLpos (2 * r)
      push_cast at this
      exact this
    have e20 : Real.exp 10 ^ 2 = Real.exp 20 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hQ2 : (Real.exp 10 * L ^ (2 * r + 2)) ^ 2 = Real.exp 20 * L ^ (4 * r + 4) := by
      have : (2 * r + 2) * 2 = 4 * r + 4 := by ring
      rw [mul_pow, ← pow_mul, this, e20]
    refine h16_aux r X V R _ (Real.exp 10 * L ^ (2 * r + 2)) S2g ε₀ (by exact_mod_cast (show 1 ≤ X by omega))
      (by exact_mod_cast hVpos) (Finset.sum_nonneg fun d _ => abs_nonneg _)
      (by rw [← hQe]; exact hlamb.2) (Nat.cast_nonneg _) hRX10 ?_ hVle hε₀1 hS2g1
    rw [hQ2]
    linarith
  have hD₀pos : (0 : ℝ) < D₀ := by exact_mod_cast (show 0 < D₀ by omega)
  have h12 : 20 * (r : ℝ) ^ 2 / D₀ + 20 / √(r : ℝ) ≤ 1 / 2 := by
    have : 20 * (r : ℝ) ^ 2 / D₀ ≤ 1 / 4 := by
      rw [div_le_iff₀ hD₀pos]; nlinarith [sq_nonneg (r : ℝ)]
    linarith
  have h12' : 200 * (r : ℝ) ^ 2 / D₀ + 20 / √(r : ℝ) ≤ 1 / 2 := by
    have : 200 * (r : ℝ) ^ 2 / D₀ ≤ 1 / 4 := by
      rw [div_le_iff₀ hD₀pos]; nlinarith [sq_nonneg (r : ℝ)]
    linarith
  have hγa' : γ ≤ a := (g_int_sq g _ hgm hg01 hgsupp).2
  have ha0 : 0 ≤ a := le_trans hγpos.le hγa'
  have hca : 20 ≤ κ * α_s * a := by
    have := mul_le_mul_of_nonneg_left hγa'
      (le_of_lt (mul_pos (lt_of_lt_of_le hκl_pos hκlow) hα_pos))
    linarith
  have hfin := final_ineq (r := r) hr16 X V φV L A κ α_s a γ d₁ S1g S2g Q1 (∑ n ∈ N, F n ^ 2) Λ
    (∑ d ∈ D, |lam d|) D₀ E₀ Q2 πv
    (fun i => ∑ n ∈ N.filter (fun n => (n + h i).Prime), F n ^ 2)
    hXpos (by exact_mod_cast hVpos) hφVpos (by linarith) (lt_of_lt_of_le hκl_pos hκlow) hα_pos
    hγpos ha0 hca (by exact_mod_cast hD₀24) hE₀nn hS1 (fun i => (hS2 i).1) hSel.1 hSel.2
    (fun i => (hS2 i).2) hS1g hS2gu hS2gl hα2 hrα hκratio h12 h12' hrlog h14 h14' h15 h16
  linarith

end OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R1_H1_R1
