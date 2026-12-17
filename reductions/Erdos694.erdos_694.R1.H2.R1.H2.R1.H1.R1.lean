import OMAReductions.R_Erdos694_erdos_694_R1_H2_R1_H2_R1

-- Reduction Erdos694.erdos_694.R1.H2.R1.H2.R1.H1.R1 of step Erdos694.erdos_694.R1.H2.R1.H2.R1.H1
-- Credit: @ennui2342

/-! The sieve lower bound of Matomäki–Merikoski–Teräväinen (arXiv:2401.17570, Lemmas 4.1 and 8.1
and the start of Section 10) for `aₙ = 1_{n ≡ 1 (q)}`, reduced to one statement about the main
term of Rosser's lower sieve.

For each `n ≡ 1 (mod q)` in `(x^{1/2}, x]`, `x = q^B`, take the level `D = n / (q log² x)` and
`z = D^{1/2}`. Pointwise,
`1_{n prime} ≥ Σ_{d ∣ n, d ∈ 𝓡⁻(D, z)} μ(d) + S₂(n) − #{p ∣ n : z ≤ p ≤ n^{1/2}}`,
where the first two terms come from Rosser's identity (`H2`, keeping only the pairs `p₁p₂` that
fail at the second step) and the last from Buchstab's identity. Summing with weight `1/n`:

* the Rosser main term becomes `(1/q) Σₙ (1/n) Σ_{d ∈ 𝓡⁻(D,z), (d,q)=1} μ(d)/d` up to `O(1/(q log x))`,
  and `H1` (the linear sieve at `s = 2`: `f(2) = 0`, uniformly for the density `1_{p ∤ q}/p`) makes
  it `≥ -ε/φ(q)`;
* `S₂` contains every triple of the target with `p₁ < z`; the remaining corner has mass
  `O((6/B)² · 3/B)/φ(q)` by `H3` and `H4`;
* the Buchstab pairs `n = pm`, `m ≤ p q log² x`, cost at most
  `(2/φ(q)) (1 + h + δ) (1/(B/4 - 3/2 - h - δ) - 1/(B/2 - 1))` (grid `h = 1/10`, Brun–Titchmarsh `H3`
  on each cell, Mertens `H4` for the cell masses), which is below `J_B` on `[250, 1000]`. -/

open scoped Classical

namespace OMA.R_Erdos694_erdos_694_R1_H2_R1_H2_R1_H1_R1

open Finset

/-- The linear sieve at `s = 2` for the primes not dividing `q`: the main term of Rosser's lower
sieve of level `y` and sifting range `y^{1/2}`, restricted to `d` coprime to `q`, is at least
`-ε q / (φ(q) log y)` (that is, `≥ -ε' ∏_{p < √y, p ∤ q} (1 - 1/p)`, as `f(2) = 0`).
The lower Rosser set: squarefree `d = p₁ ⋯ p_r` (`p₁ > ⋯ > p_r`, all `< y^{1/2}`) with
`p₁ ⋯ p_{m-1} p_m³ < y` for every even `m`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ^ 100 ≤ y →
    -ε * q / ((Nat.totient q : ℝ) * Real.log y) ≤
      ∑ d ∈ (range ⌈y⌉₊).filter (fun d => d.Coprime q ∧ Squarefree d ∧
          (∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) < Real.sqrt y) ∧
          ∀ p : ℕ, p ∈ d.primeFactors → Even (d.primeFactors.filter (fun r : ℕ => p ≤ r)).card →
            ((∏ r ∈ d.primeFactors.filter (fun r : ℕ => p ≤ r), r : ℕ) : ℝ) * (p : ℝ) ^ 2 < y),
        (ArithmeticFunction.moebius d : ℝ) / d

/-- Rosser's identity for the lower sieve, pointwise, keeping the terms that fail at the second
step: `Σ_{d ∣ n, d ∈ 𝓡⁻(y, z)} μ(d) + #{p₂ < p₁ < z : p₁p₂ ∣ n, p₁p₂³ ≥ y, n/(p₁p₂) has no prime
factor below p₂} ≤ 1_{n has no prime factor below z}`. -/
def H2 : Prop :=
  ∀ (y z : ℝ) (n : ℕ), 0 < n →
    (∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ (∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) < z) ∧
          ∀ p : ℕ, p ∈ d.primeFactors → Even (d.primeFactors.filter (fun r : ℕ => p ≤ r)).card →
            ((∏ r ∈ d.primeFactors.filter (fun r : ℕ => p ≤ r), r : ℕ) : ℝ) * (p : ℝ) ^ 2 < y),
        (ArithmeticFunction.moebius d : ℝ)) +
      ∑ p₁ ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < z),
        ∑ p₂ ∈ n.primeFactors.filter (fun p : ℕ => p < p₁ ∧ y ≤ (p₁ : ℝ) * (p : ℝ) ^ 3),
          (if ∀ r ∈ (n / (p₁ * p₂) : ℕ).primeFactors, p₂ ≤ r then (1 : ℝ) else 0) ≤
    if ∀ r : ℕ, r ∈ n.primeFactors → z ≤ (r : ℝ) then (1 : ℝ) else 0

/-- Sharp Brun–Titchmarsh for the reciprocal-prime mass of a reduced class. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ u v : ℝ, 1 < u → u < v → ∃ q₀ : ℕ, ∀ q b : ℕ, q₀ ≤ q → b.Coprime q →
    (∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ p ≡ b [MOD q]),
      (1 / p : ℝ)) ≤ 2 / (Nat.totient q : ℝ) * (Real.log ((v - 1) / (u - 1)) + ε)

/-- Mertens' second theorem with an error term `O(1 / log x)`. -/
def H4 : Prop :=
  ∃ B K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x) - B|
      ≤ K / Real.log x

namespace APLemma
open Finset

lemma gap {Q a b : ℕ} (_hQ : 0 < Q) (h : a % Q = b % Q) (hab : a < b) : a + Q ≤ b := by
  have h1 : Q ∣ b - a := (Nat.modEq_iff_dvd' hab.le).mp h
  have := Nat.le_of_dvd (by omega) h1
  omega

lemma ne_gap {Q a b : ℕ} (hQ : 0 < Q) (h : a % Q = b % Q) (hab : a ≠ b) :
    a + Q ≤ b ∨ b + Q ≤ a := by
  rcases lt_or_gt_of_ne hab with h' | h'
  · exact Or.inl (gap hQ h h')
  · exact Or.inr (gap hQ h.symm h')

theorem ap_sum_le (f : ℕ → ℝ) (hf : Antitone f) (hf0 : ∀ n, 0 ≤ f n) (Q c L R : ℕ) (hQ : 0 < Q) :
    ∑ n ∈ (Finset.Icc L R).filter (fun n => n % Q = c % Q), f n ≤ f L + (1 / (Q : ℝ)) * ∑ n ∈ Finset.Icc L R, f n := by
  obtain ⟨A, hA⟩ : ∃ A, A = (Finset.Icc L R).filter (fun n => n % Q = c % Q) := ⟨_, rfl⟩
  rw [← hA]
  rw [← Finset.sum_filter_add_sum_filter_not A (fun n : ℕ => n < L + Q) f]
  have h1 : ∑ n ∈ A.filter (fun n : ℕ => n < L + Q), f n ≤ f L := by
    have hcard : (A.filter (fun n : ℕ => n < L + Q)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [hA, mem_filter, mem_Icc] at ha hb
      by_contra hne
      rcases ne_gap hQ (ha.1.2.trans hb.1.2.symm) hne with h | h <;> omega
    calc ∑ n ∈ A.filter (fun n : ℕ => n < L + Q), f n
        ≤ ∑ n ∈ A.filter (fun n : ℕ => n < L + Q), f L :=
          sum_le_sum (fun n hn => hf (by simp [hA] at hn; omega))
      _ = ((A.filter (fun n : ℕ => n < L + Q)).card : ℝ) * f L := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 1 * f L := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf0 L)
      _ = f L := one_mul _
  have h2 : ∑ n ∈ A.filter (fun n : ℕ => ¬ n < L + Q), f n ≤
      (1 / (Q : ℝ)) * ∑ n ∈ Icc L R, f n := by
    obtain ⟨B, hB⟩ : ∃ B, B = A.filter (fun n : ℕ => ¬ n < L + Q) := ⟨_, rfl⟩
    rw [← hB]
    have hdisj : (B : Set ℕ).PairwiseDisjoint (fun n => Ico (n - Q) n) := by
      intro a ha b hb hne
      simp only [Finset.mem_coe, hB, hA, mem_filter, mem_Icc] at ha hb
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi hi'
      simp only [mem_Ico] at hi hi'
      rcases ne_gap hQ (ha.1.2.trans hb.1.2.symm) hne with h | h <;> omega
    have hsub : B.biUnion (fun n => Ico (n - Q) n) ⊆ Icc L R := by
      intro i hi
      simp only [mem_biUnion, hB, hA, mem_filter, mem_Icc, mem_Ico] at hi ⊢
      obtain ⟨n, hn, hi⟩ := hi
      omega
    have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
    calc ∑ n ∈ B, f n ≤ ∑ n ∈ B, (1 / (Q:ℝ)) * ∑ i ∈ Ico (n - Q) n, f i := by
          apply sum_le_sum
          intro n hn
          have hn' : L + Q ≤ n := by simp [hB, hA] at hn; omega
          have key : (Q:ℝ) * f n ≤ ∑ i ∈ Ico (n - Q) n, f i := by
            calc (Q:ℝ) * f n = ∑ i ∈ Ico (n - Q) n, f n := by
                  rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
                  have : n - (n - Q) = Q := by omega
                  rw [this]
              _ ≤ _ := sum_le_sum (fun i hi => hf (by simp at hi; omega))
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hQr]
          linarith
      _ = (1 / (Q:ℝ)) * ∑ i ∈ B.biUnion (fun n => Ico (n - Q) n), f i := by
          rw [sum_biUnion hdisj, mul_sum]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf0 i)
  linarith

theorem le_ap_sum (f : ℕ → ℝ) (hf : Antitone f) (hf0 : ∀ n, 0 ≤ f n) (Q c L R : ℕ) (hQ : 0 < Q) :
    (1 / (Q : ℝ)) * ∑ n ∈ Finset.Icc L R, f n ≤ f L + ∑ n ∈ (Finset.Icc L R).filter (fun n => n % Q = c % Q), f n := by
  obtain ⟨A, hA⟩ : ∃ A, A = (Finset.Icc L R).filter (fun n => n % Q = c % Q) := ⟨_, rfl⟩
  rw [← hA]
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hT : ∑ n ∈ Icc L R, f n ≤ (Q:ℝ) * f L + (Q:ℝ) * ∑ n ∈ A, f n := by
    rw [← Finset.sum_filter_add_sum_filter_not (Icc L R) (fun n : ℕ => n < L + Q) f]
    have h1 : ∑ n ∈ (Icc L R).filter (fun n : ℕ => n < L + Q), f n ≤ (Q:ℝ) * f L := by
      have hcard : ((Icc L R).filter (fun n : ℕ => n < L + Q)).card ≤ Q := by
        calc _ ≤ (Ico L (L + Q)).card := by
              apply card_le_card
              intro i hi
              simp only [mem_filter, mem_Icc, mem_Ico] at hi ⊢
              omega
          _ = Q := by simp
      calc ∑ n ∈ (Icc L R).filter (fun n : ℕ => n < L + Q), f n
          ≤ ∑ n ∈ (Icc L R).filter (fun n : ℕ => n < L + Q), f L :=
            sum_le_sum (fun n hn => hf (by simp at hn; omega))
        _ = (((Icc L R).filter (fun n : ℕ => n < L + Q)).card : ℝ) * f L := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (Q:ℝ) * f L := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf0 L)
    have hdisj : (A : Set ℕ).PairwiseDisjoint (fun n => Ico n (n + Q)) := by
      intro a ha b hb hne
      simp only [Finset.mem_coe, hA, mem_filter, mem_Icc] at ha hb
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi hi'
      simp only [mem_Ico] at hi hi'
      rcases ne_gap hQ (ha.2.trans hb.2.symm) hne with h | h <;> omega
    have hsub : (Icc L R).filter (fun n : ℕ => ¬ n < L + Q) ⊆ A.biUnion (fun n => Ico n (n + Q)) := by
      intro i hi
      simp only [mem_filter, mem_Icc] at hi
      simp only [mem_biUnion, hA, mem_filter, mem_Icc, mem_Ico]
      obtain ⟨q, a, hia, ha⟩ : ∃ q a, i = Q * q + a ∧ a < Q :=
        ⟨i / Q, i % Q, (Nat.div_add_mod i Q).symm, Nat.mod_lt _ hQ⟩
      have hr : c % Q < Q := Nat.mod_lt _ hQ
      by_cases har : c % Q ≤ a
      · refine ⟨Q * q + c % Q, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
        all_goals first | omega | simp
      · cases q with
        | zero => simp at hia; omega
        | succ q' =>
          rw [Nat.mul_succ] at hia
          refine ⟨Q * q' + c % Q, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
          all_goals first | omega | simp
    have h2 : ∑ n ∈ (Icc L R).filter (fun n : ℕ => ¬ n < L + Q), f n ≤ (Q:ℝ) * ∑ n ∈ A, f n := by
      calc _ ≤ ∑ i ∈ A.biUnion (fun n => Ico n (n + Q)), f i :=
            sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf0 i)
        _ = ∑ n ∈ A, ∑ i ∈ Ico n (n + Q), f i := sum_biUnion hdisj
        _ ≤ ∑ n ∈ A, (Q:ℝ) * f n := by
            apply sum_le_sum
            intro n _
            calc ∑ i ∈ Ico n (n + Q), f i ≤ ∑ i ∈ Ico n (n + Q), f n :=
                  sum_le_sum (fun i hi => hf (by simp at hi; omega))
              _ = (Q:ℝ) * f n := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; simp
        _ = _ := by rw [mul_sum]
    linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hQr]
  linarith

end APLemma
namespace MainTerm
open Finset

lemma harm_real (N : ℕ) : ∑ i ∈ Icc 1 N, (1 / (i : ℝ)) ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  have : ((∑ i ∈ Icc 1 N, ((i : ℚ))⁻¹ : ℚ) : ℝ) = ∑ i ∈ Icc 1 N, (1 / (i : ℝ)) := by
    push_cast; simp [one_div]
  rw [← this]; exact h

/-- Sum of `1/n` over any set of naturals in `[0, N]`. -/
lemma sum_inv_le (N : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, n ≤ N) :
    ∑ n ∈ s, (1 / (n : ℝ)) ≤ 1 + Real.log N := by
  calc ∑ n ∈ s, (1 / (n : ℝ)) = ∑ n ∈ s.filter (fun n => n ≠ 0), (1 / (n : ℝ)) := by
        rw [sum_filter]; refine sum_congr rfl fun n _ => ?_; split_ifs with h <;> simp_all
    _ ≤ ∑ i ∈ Icc 1 N, (1 / (i : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn; simp only [mem_filter] at hn; simp only [mem_Icc]
          exact ⟨Nat.one_le_iff_ne_zero.mpr hn.2, hs n hn.1⟩
        · intros; positivity
    _ ≤ _ := harm_real N

/-- `d ∣ n` and `q ∣ n - 1` (for `n ≥ 1`, `d` coprime to `q`) is one residue class mod `q d`. -/
lemma crt_class (q d : ℕ) (hcop : d.Coprime q) :
    ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → ((d ∣ n ∧ q ∣ n - 1) ↔ n % (q * d) = c % (q * d)) := by
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder (Nat.Coprime.symm hcop) 1 0
  refine ⟨c, fun n hn => ?_⟩
  have key : n ≡ c [MOD q * d] ↔ n ≡ c [MOD q] ∧ n ≡ c [MOD d] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.symm hcop)).symm
  change _ ↔ n ≡ c [MOD q * d]
  rw [key]
  have e1 : q ∣ n - 1 ↔ n ≡ c [MOD q] := by
    rw [← Nat.modEq_iff_dvd' hn]
    exact ⟨fun h => h.symm.trans hc1.symm, fun h => (h.trans hc1).symm⟩
  have e2 : d ∣ n ↔ n ≡ c [MOD d] := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => h.trans hc2.symm, fun h => h.trans hc2⟩
  rw [e1, e2]; tauto

theorem main_term (q N : ℕ) (hq : 1 ≤ q) (lo Lx c0 : ℝ) (hLx : 1 ≤ Lx) (hlo : (q : ℝ) * Lx ≤ lo)
    (hc0 : 0 ≤ c0) (P : ℝ → ℕ → Prop)
    (hPmono : ∀ y y' : ℝ, ∀ d : ℕ, y ≤ y' → P y d → P y' d)
    (hPlt : ∀ y : ℝ, ∀ d : ℕ, 1 < y → P y d → 1 ≤ d ∧ (d : ℝ) < y)
    (hK : ∀ n : ℕ, lo < n → n ≤ N →
      -c0 ≤ ∑ d ∈ (range ⌈(n : ℝ) / (q * Lx)⌉₊).filter
        (fun d : ℕ => d.Coprime q ∧ P ((n : ℝ) / (q * Lx)) d), (ArithmeticFunction.moebius d : ℝ) / d) :
    -(c0 / q) * (1 + Real.log N) - (1 + Real.log N) / (q * Lx) ≤
      ∑ n ∈ (Iic N).filter (fun n : ℕ => lo < n ∧ q ∣ n - 1),
        (1 / (n : ℝ)) * ∑ d ∈ n.divisors.filter (fun d : ℕ => P ((n : ℝ) / (q * Lx)) d),
          (ArithmeticFunction.moebius d : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqL : (0 : ℝ) < q * Lx := by positivity
  have hqL1 : (1 : ℝ) ≤ q * Lx := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  -- `D n > 1` above `lo`
  have hD1 : ∀ n : ℕ, lo < n → 1 < (n : ℝ) / (q * Lx) := by
    intro n hn; rw [lt_div_iff₀ hqL]; linarith
  have hDle : ∀ n : ℕ, (n : ℝ) / (q * Lx) ≤ n := fun n =>
    div_le_self (Nat.cast_nonneg n) hqL1
  -- shorthand
  obtain ⟨A, hA⟩ : ∃ A, A = (Iic N).filter (fun n : ℕ => lo < n ∧ q ∣ n - 1) := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A', A' = (Iic N).filter (fun n : ℕ => lo < n) := ⟨_, rfl⟩
  rw [← hA]
  -- swap the main sum
  have swap1 : ∑ n ∈ A, (1 / (n : ℝ)) * ∑ d ∈ n.divisors.filter (fun d : ℕ => P ((n : ℝ) / (q * Lx)) d),
        (ArithmeticFunction.moebius d : ℝ) =
      ∑ d ∈ range (N + 1), (ArithmeticFunction.moebius d : ℝ) *
        ∑ n ∈ A.filter (fun n : ℕ => d ∣ n ∧ P ((n : ℝ) / (q * Lx)) d), (1 / (n : ℝ)) := by
    simp_rw [mul_sum]
    rw [sum_comm' (t' := range (N + 1))
      (s' := fun d => A.filter (fun n : ℕ => d ∣ n ∧ P ((n : ℝ) / (q * Lx)) d))]
    · refine sum_congr rfl fun d _ => sum_congr rfl fun n _ => by ring
    · intro n d
      simp only [hA, mem_filter, mem_Iic, Nat.mem_divisors, mem_range]
      constructor
      · rintro ⟨⟨hnN, hlon, hqn⟩, ⟨hdn, hn0⟩, hP⟩
        exact ⟨⟨⟨hnN, hlon, hqn⟩, hdn, hP⟩, by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn; omega⟩
      · rintro ⟨⟨⟨hnN, hlon, hqn⟩, hdn, hP⟩, _⟩
        have hn0 : n ≠ 0 := by
          intro h; rw [h] at hlon; push_cast at hlon
          linarith [hqL1.trans hlo]
        exact ⟨⟨hnN, hlon, hqn⟩, ⟨hdn, hn0⟩, hP⟩
  -- swap the model sum
  have swap2 : ∑ n ∈ A', (1 / (n : ℝ)) * ∑ d ∈ (range ⌈(n : ℝ) / (q * Lx)⌉₊).filter
        (fun d : ℕ => d.Coprime q ∧ P ((n : ℝ) / (q * Lx)) d), (ArithmeticFunction.moebius d : ℝ) / d =
      ∑ d ∈ range (N + 1), ((ArithmeticFunction.moebius d : ℝ) / d) *
        ∑ n ∈ A'.filter (fun n : ℕ => d.Coprime q ∧ P ((n : ℝ) / (q * Lx)) d), (1 / (n : ℝ)) := by
    simp_rw [mul_sum]
    rw [sum_comm' (t' := range (N + 1))
      (s' := fun d => A'.filter (fun n : ℕ => d.Coprime q ∧ P ((n : ℝ) / (q * Lx)) d))]
    · refine sum_congr rfl fun d _ => sum_congr rfl fun n _ => by ring
    · intro n d
      simp only [hA', mem_filter, mem_Iic, mem_range]
      constructor
      · rintro ⟨⟨hnN, hlon⟩, hd, hcop, hP⟩
        refine ⟨⟨⟨hnN, hlon⟩, hcop, hP⟩, ?_⟩
        have := (hPlt _ d (hD1 n hlon) hP).2
        have h2 := hDle n
        have : (d : ℝ) < N + 1 := by
          have : (n : ℝ) ≤ N := by exact_mod_cast hnN
          linarith
        exact_mod_cast this
      · rintro ⟨⟨⟨hnN, hlon⟩, hcop, hP⟩, _⟩
        refine ⟨⟨hnN, hlon⟩, ?_, hcop, hP⟩
        exact Nat.lt_ceil.mpr (hPlt _ d (hD1 n hlon) hP).2
  -- per-`d` comparison
  have perd : ∀ d ∈ range (N + 1),
      ((ArithmeticFunction.moebius d : ℝ) / d) * (1 / q) *
          ∑ n ∈ A'.filter (fun n : ℕ => d.Coprime q ∧ P ((n : ℝ) / (q * Lx)) d), (1 / (n : ℝ))
        - (if d = 0 then 0 else 1 / ((d : ℝ) * (q * Lx))) ≤
      (ArithmeticFunction.moebius d : ℝ) *
        ∑ n ∈ A.filter (fun n : ℕ => d ∣ n ∧ P ((n : ℝ) / (q * Lx)) d), (1 / (n : ℝ)) := by
    intro d _
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0; simp
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have hite : (if d = 0 then (0 : ℝ) else 1 / ((d : ℝ) * (q * Lx))) = 1 / ((d : ℝ) * (q * Lx)) :=
      if_neg (by omega)
    rw [hite]
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := d)
      exact_mod_cast this
    by_cases hcop : d.Coprime q
    swap
    · -- both sums vanish
      have h1 : A'.filter (fun n : ℕ => d.Coprime q ∧ P ((n : ℝ) / (q * Lx)) d) = ∅ :=
        filter_false_of_mem fun n _ h => hcop h.1
      have h2 : A.filter (fun n : ℕ => d ∣ n ∧ P ((n : ℝ) / (q * Lx)) d) = ∅ := by
        refine filter_false_of_mem fun n hn h => hcop ?_
        rw [hA, mem_filter] at hn
        have hn1 : 1 ≤ n := by
          by_contra h0; push Not at h0
          have : n = 0 := by omega
          subst this; push_cast at hn; linarith [hqL1.trans hlo, hn.2.1]
        rw [Nat.coprime_iff_gcd_eq_one]
        have g1 : Nat.gcd d q ∣ n := (Nat.gcd_dvd_left d q).trans h.1
        have g2 : Nat.gcd d q ∣ n - 1 := (Nat.gcd_dvd_right d q).trans hn.2.2
        have g3 : Nat.gcd d q ∣ n - (n - 1) := Nat.dvd_sub g1 g2
        rw [show n - (n - 1) = 1 by omega] at g3
        exact Nat.dvd_one.mp g3
      rw [h1, h2]; simp; positivity
    -- coprime case
    obtain ⟨S, hS⟩ : ∃ S, S = A'.filter (fun n : ℕ => d.Coprime q ∧ P ((n : ℝ) / (q * Lx)) d) := ⟨_, rfl⟩
    rw [← hS]
    have hsub : A.filter (fun n : ℕ => d ∣ n ∧ P ((n : ℝ) / (q * Lx)) d) =
        S.filter (fun n : ℕ => d ∣ n ∧ q ∣ n - 1) := by
      ext n; simp only [hA, hA', hS, mem_filter]; tauto
    rw [hsub]
    rcases S.eq_empty_or_nonempty with hE | hne
    · rw [hE]; simp; positivity
    obtain ⟨L, hL⟩ : ∃ L, L = S.min' hne := ⟨_, rfl⟩
    have hLS : L ∈ S := hL ▸ min'_mem S hne
    have hLmem := hLS
    rw [hS, hA', mem_filter, mem_filter, mem_Iic] at hLmem
    obtain ⟨⟨hLN, hloL⟩, -, hPL⟩ := hLmem
    have hSI : S = Icc L N := by
      ext n
      simp only [hS, hA', mem_filter, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨⟨hnN, hlon⟩, hc, hP⟩
        refine ⟨?_, hnN⟩
        rw [hL]; apply min'_le
        rw [hS, hA', mem_filter, mem_filter, mem_Iic]; exact ⟨⟨hnN, hlon⟩, hc, hP⟩
      · rintro ⟨hLn, hnN⟩
        have hLn' : (L : ℝ) ≤ n := by exact_mod_cast hLn
        refine ⟨⟨hnN, lt_of_lt_of_le hloL hLn'⟩, hcop, hPmono _ _ d ?_ hPL⟩
        exact div_le_div_of_nonneg_right hLn' hqL.le
    have hLd := (hPlt _ d (hD1 L hloL) hPL).2
    have hL1 : 1 ≤ L := by
      by_contra h0; push Not at h0
      have : L = 0 := by omega
      subst this; push_cast at hloL; linarith [hqL1.trans hlo]
    have hLR : (0 : ℝ) < L := by exact_mod_cast hL1
    have hfL : 1 / (L : ℝ) ≤ 1 / ((d : ℝ) * (q * Lx)) := by
      rw [lt_div_iff₀ hqL] at hLd
      exact one_div_le_one_div_of_le (by positivity) hLd.le
    obtain ⟨c, hc⟩ := crt_class q d hcop
    rw [hSI]
    have hfilt : (Icc L N).filter (fun n : ℕ => d ∣ n ∧ q ∣ n - 1) =
        (Icc L N).filter (fun n : ℕ => n % (q * d) = c % (q * d)) := by
      refine filter_congr fun n hn => hc n ?_
      exact le_trans hL1 (mem_Icc.mp hn).1
    rw [hfilt]
    -- the antitone weight
    have hf : Antitone (fun n : ℕ => 1 / (max (n : ℝ) 1)) := by
      intro a b hab
      apply one_div_le_one_div_of_le (lt_of_lt_of_le one_pos (le_max_right _ _))
      exact max_le_max (by exact_mod_cast hab) le_rfl
    have hf0 : ∀ n : ℕ, 0 ≤ 1 / (max (n : ℝ) 1) := fun n => by positivity
    have hconv : ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ n) →
        ∑ n ∈ s, (1 / (n : ℝ)) = ∑ n ∈ s, 1 / (max (n : ℝ) 1) := by
      intro s hs; refine sum_congr rfl fun n hn => ?_
      have : (1 : ℝ) ≤ n := by exact_mod_cast hs n hn
      rw [max_eq_left this]
    have hIcc1 : ∀ n ∈ Icc L N, 1 ≤ n := fun n hn => le_trans hL1 (mem_Icc.mp hn).1
    rw [hconv _ hIcc1, hconv _ fun n hn => hIcc1 n (mem_of_mem_filter n hn)]
    have hQ : 0 < q * d := Nat.mul_pos (by omega) hd0
    have up := APLemma.ap_sum_le _ hf hf0 (q * d) c L N hQ
    have low := APLemma.le_ap_sum _ hf hf0 (q * d) c L N hQ
    have hfLe : 1 / (max (L : ℝ) 1) = 1 / (L : ℝ) := by
      rw [max_eq_left (by exact_mod_cast hL1)]
    rw [hfLe] at up low
    obtain ⟨T, hT⟩ : ∃ T, T = ∑ n ∈ Icc L N, 1 / (max (n : ℝ) 1) := ⟨_, rfl⟩
    obtain ⟨U, hU⟩ : ∃ U, U = ∑ n ∈ (Icc L N).filter (fun n : ℕ => n % (q * d) = c % (q * d)),
        1 / (max (n : ℝ) 1) := ⟨_, rfl⟩
    rw [← hT, ← hU] at up low ⊢
    have hqd : (1 / ((q * d : ℕ) : ℝ)) = (1 / (d : ℝ)) * (1 / q) := by push_cast; field_simp
    rw [hqd] at up low
    -- |U - T/(qd)| ≤ 1/L, so μ·U ≥ μ·T/(qd) - 1/L
    have hdiff : |U - (1 / (d : ℝ)) * (1 / q) * T| ≤ 1 / (L : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have : (ArithmeticFunction.moebius d : ℝ) / d * (1 / q) * T =
        (ArithmeticFunction.moebius d : ℝ) * ((1 / (d : ℝ)) * (1 / q) * T) := by ring
    rw [this]
    have hm := abs_mul (ArithmeticFunction.moebius d : ℝ) (U - (1 / (d : ℝ)) * (1 / q) * T)
    have hb : |(ArithmeticFunction.moebius d : ℝ) * (U - (1 / (d : ℝ)) * (1 / q) * T)| ≤ 1 / (L : ℝ) := by
      rw [hm]
      calc |(ArithmeticFunction.moebius d : ℝ)| * |U - 1 / ↑d * (1 / ↑q) * T|
          ≤ 1 * (1 / (L : ℝ)) := mul_le_mul hmu hdiff (abs_nonneg _) zero_le_one
        _ = 1 / (L : ℝ) := one_mul _
    have := (abs_le.mp hb).1
    nlinarith
  -- assemble
  rw [swap1]
  have hsum := sum_le_sum perd
  rw [sum_sub_distrib] at hsum
  refine le_trans ?_ hsum
  -- model part
  have hmodel : -(c0 / q) * (1 + Real.log N) ≤ ∑ d ∈ range (N + 1),
      ((ArithmeticFunction.moebius d : ℝ) / d) * (1 / q) *
        ∑ n ∈ A'.filter (fun n : ℕ => d.Coprime q ∧ P ((n : ℝ) / (q * Lx)) d), (1 / (n : ℝ)) := by
    have e : ∑ d ∈ range (N + 1), ((ArithmeticFunction.moebius d : ℝ) / d) * (1 / q) *
        ∑ n ∈ A'.filter (fun n : ℕ => d.Coprime q ∧ P ((n : ℝ) / (q * Lx)) d), (1 / (n : ℝ)) =
        (1 / q) * ∑ d ∈ range (N + 1), ((ArithmeticFunction.moebius d : ℝ) / d) *
          ∑ n ∈ A'.filter (fun n : ℕ => d.Coprime q ∧ P ((n : ℝ) / (q * Lx)) d), (1 / (n : ℝ)) := by
      rw [mul_sum]; refine sum_congr rfl fun d _ => by ring
    rw [e, ← swap2]
    have hle : ∀ n ∈ A', (1 / (n : ℝ)) * (-c0) ≤ (1 / (n : ℝ)) *
        ∑ d ∈ (range ⌈(n : ℝ) / (q * Lx)⌉₊).filter
          (fun d : ℕ => d.Coprime q ∧ P ((n : ℝ) / (q * Lx)) d), (ArithmeticFunction.moebius d : ℝ) / d := by
      intro n hn
      rw [hA', mem_filter, mem_Iic] at hn
      exact mul_le_mul_of_nonneg_left (hK n hn.2 hn.1) (by positivity)
    have h1 := sum_le_sum hle
    rw [← sum_mul] at h1
    have h2 : ∑ n ∈ A', (1 / (n : ℝ)) ≤ 1 + Real.log N :=
      sum_inv_le N A' fun n hn => by rw [hA', mem_filter, mem_Iic] at hn; exact hn.1
    have h3 : -(c0 / q) * (1 + Real.log N) ≤ (1 / q) * ((∑ n ∈ A', (1 / (n : ℝ))) * (-c0)) := by
      have : (1 / q) * ((∑ n ∈ A', (1 / (n : ℝ))) * (-c0)) = -(c0 / q) * ∑ n ∈ A', (1 / (n : ℝ)) := by
        ring
      rw [this]
      exact mul_le_mul_of_nonpos_left h2 (by have : 0 ≤ c0 / q := by positivity
                                             linarith)
    exact h3.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have herr : ∑ d ∈ range (N + 1), (if d = 0 then (0 : ℝ) else 1 / ((d : ℝ) * (q * Lx))) ≤
      (1 + Real.log N) / (q * Lx) := by
    have e : ∑ d ∈ range (N + 1), (if d = 0 then (0 : ℝ) else 1 / ((d : ℝ) * (q * Lx))) =
        (∑ d ∈ range (N + 1), (1 / (d : ℝ))) / (q * Lx) := by
      rw [sum_div]; refine sum_congr rfl fun d _ => ?_
      split_ifs with h
      · subst h; simp
      · field_simp
    rw [e]
    exact div_le_div_of_nonneg_right
      (sum_inv_le N _ fun n hn => by rw [mem_range] at hn; omega) hqL.le
  linarith

end MainTerm

open Finset

namespace MainParts

/-- Elements of the lower Rosser set of level `y` and range `√y` are below `y`. -/
lemma rs_lt (y : ℝ) (hy : 1 < y) (d : ℕ) (hsq : Squarefree d)
    (hz : ∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) < Real.sqrt y)
    (hc : ∀ p : ℕ, p ∈ d.primeFactors → Even (d.primeFactors.filter (fun r : ℕ => p ≤ r)).card →
      ((∏ r ∈ d.primeFactors.filter (fun r : ℕ => p ≤ r), r : ℕ) : ℝ) * (p : ℝ) ^ 2 < y) :
    (d : ℝ) < y := by
  have hd0 : d ≠ 0 := hsq.ne_zero
  have hprod : (∏ r ∈ d.primeFactors, r) = d := Nat.prod_primeFactors_of_squarefree hsq
  obtain ⟨S, hS⟩ : ∃ S, S = d.primeFactors := ⟨_, rfl⟩
  rw [← hS] at hz hc hprod
  have hsqy : Real.sqrt y < y := by
    have h1 : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
    have h2 : 1 < Real.sqrt y := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hy
    nlinarith
  rcases S.eq_empty_or_nonempty with hE | hne
  · rw [hE, prod_empty] at hprod; rw [← hprod]; simpa using hy
  set m := S.min' hne with hm
  have hmS : m ∈ S := min'_mem S hne
  have hpos : ∀ r ∈ S, 0 < r := fun r hr => (Nat.prime_of_mem_primeFactors (hS ▸ hr)).pos
  rcases Nat.even_or_odd S.card with hev | hodd
  · -- the smallest prime has even rank `#S`
    have hfil : S.filter (fun r : ℕ => m ≤ r) = S :=
      filter_true_of_mem fun r hr => min'_le S r hr
    have h := hc m hmS (by rw [hfil]; exact hev)
    rw [hfil] at h
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have := hpos m hmS; exact_mod_cast Nat.one_le_pow _ _ this
    have hP : (0 : ℝ) ≤ ((∏ r ∈ S, r : ℕ) : ℝ) := by positivity
    rw [hprod] at h
    nlinarith
  · by_cases h1 : S.card = 1
    · obtain ⟨a, ha⟩ := card_eq_one.mp h1
      rw [ha, prod_singleton] at hprod
      have := hz a (by rw [ha]; exact mem_singleton_self a)
      rw [← hprod]; linarith
    · -- the second smallest prime has even rank `#S - 1`
      have hcard : 2 ≤ (S.erase m).card + 1 := by
        rw [card_erase_of_mem hmS]; obtain ⟨k, hk⟩ := hodd; omega
      have hne' : (S.erase m).Nonempty := by
        rw [← card_pos]; rw [card_erase_of_mem hmS]; obtain ⟨k, hk⟩ := hodd; omega
      set p := (S.erase m).min' hne' with hp
      have hpS' : p ∈ S.erase m := min'_mem _ hne'
      have hpS : p ∈ S := mem_of_mem_erase hpS'
      have hmp : m < p := lt_of_le_of_ne (min'_le S p hpS) (Ne.symm (ne_of_mem_erase hpS'))
      have hfil : S.filter (fun r : ℕ => p ≤ r) = S.erase m := by
        ext r
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hr, hpr⟩; exact ⟨by omega, hr⟩
        · rintro ⟨hrm, hr⟩; exact ⟨hr, min'_le _ r (mem_erase.mpr ⟨hrm, hr⟩)⟩
      have hev : Even (S.erase m).card := by
        rw [card_erase_of_mem hmS]; obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
      have h := hc p hpS (by rw [hfil]; exact hev)
      rw [hfil] at h
      have hsplit : (∏ r ∈ S, r) = m * ∏ r ∈ S.erase m, r := (mul_prod_erase S id hmS).symm
      have hmp' : (m : ℝ) < (p : ℝ) ^ 2 := by
        have : (m : ℝ) < p := by exact_mod_cast hmp
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hpos p hpS)
        nlinarith
      have hP : (0 : ℝ) < ((∏ r ∈ S.erase m, r : ℕ) : ℝ) := by
        have : 0 < ∏ r ∈ S.erase m, r := prod_pos fun r hr => hpos r (mem_of_mem_erase hr)
        exact_mod_cast this
      rw [← hprod, hsplit]; push_cast
      push_cast at h hP
      nlinarith

/-- The grid bound for the Buchstab pairs is below `J_B` with room `1/2000`. -/
lemma grid_num (B : ℝ) (h1 : 250 ≤ B) (h2 : B ≤ 1000) :
    (111 / 100) * (1 / (B / 4 - 21 / 10) - 1 / (B / 2 - 1)) + 1 / 4000 ≤
      Real.log 2 * Real.log (1 / (1 - 4 / B)) / (1 - 2 / B) := by
  have hB0 : 0 < B := by linarith
  have hl : 4 / B ≤ Real.log (1 / (1 - 4 / B)) := by
    have ht : 0 < 1 - 4 / B := by rw [sub_pos, div_lt_one hB0]; linarith
    rw [one_div, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos ht]
  have hl2 := Real.log_two_gt_d9
  have hden : 0 < 1 - 2 / B := by rw [sub_pos, div_lt_one hB0]; linarith
  have hden1 : 1 - 2 / B ≤ 1 := by have : 0 < 2 / B := by positivity
                                   linarith
  have hJ : Real.log 2 * (4 / B) ≤ Real.log 2 * Real.log (1 / (1 - 4 / B)) / (1 - 2 / B) := by
    rw [le_div_iff₀ hden]
    have hpos : 0 ≤ Real.log 2 * Real.log (1 / (1 - 4 / B)) := by
      have : 0 ≤ Real.log (1 / (1 - 4 / B)) := le_trans (by positivity) hl
      positivity
    calc Real.log 2 * (4 / B) * (1 - 2 / B) ≤ Real.log 2 * (4 / B) := by
          have : 0 ≤ Real.log 2 * (4 / B) := by positivity
          nlinarith
      _ ≤ Real.log 2 * Real.log (1 / (1 - 4 / B)) := by gcongr
  refine le_trans ?_ hJ
  have hd1 : B / 4 - 21 / 10 ≠ 0 := by intro h; linarith
  have hd2 : B / 2 - 1 ≠ 0 := by intro h; linarith
  have hd : 0 < (10 * B - 84) * (B - 2) := by nlinarith
  have e1 : 1 / (B / 4 - 21 / 10) - 1 / (B / 2 - 1) =
      (20 * B + 88) / ((10 * B - 84) * (B - 2)) := by
    rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd.ne']
    ring
  rw [e1]
  obtain ⟨D, hD⟩ : ∃ D, D = (10 * B - 84) * (B - 2) := ⟨_, rfl⟩
  rw [← hD]; rw [← hD] at hd
  obtain ⟨X, hX⟩ : ∃ X, X = (20 * B + 88) / D := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 4 / B := ⟨_, rfl⟩
  rw [← hX, ← hY]
  have hXD : X * D * B = (20 * B + 88) * B := by rw [hX, div_mul_cancel₀ _ hd.ne']
  have hYB : Y * B * D = 4 * D := by rw [hY, div_mul_cancel₀ _ hB0.ne']
  have hY0 : 0 < Y := by rw [hY]; positivity
  have hDB : 0 < D * B := by positivity
  have key : (111 / 100) * X + 1 / 4000 ≤ (6931471803 / 10 ^ 10) * Y := by
    by_contra hcon
    push Not at hcon
    have hm := mul_lt_mul_of_pos_right hcon hDB
    have hBB := mul_nonneg (mul_nonneg hB0.le hB0.le) (sub_nonneg.mpr h2)
    have hB2 := mul_nonneg hB0.le (sub_nonneg.mpr h1)
    nlinarith
  have hc : (6931471803 / 10 ^ 10 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  calc _ ≤ (6931471803 / 10 ^ 10) * Y := key
    _ ≤ Real.log 2 * Y := by gcongr

end MainParts

open Finset

namespace Grid

/-- Cell `j` is `(a j, a (j+1)]` with `a j = B/4 - 1 + j/10`. -/
lemma cover (B : ℝ) (Nb : ℕ) (hNb : B / 2 ≤ B / 4 - 1 + (Nb : ℝ) / 10) (t : ℝ)
    (ht : B / 4 - 1 < t ∧ t ≤ B / 2) :
    ∃ j : ℕ, j < Nb ∧ B / 4 - 1 + (j : ℝ) / 10 < t ∧ t ≤ B / 4 - 1 + ((j : ℝ) + 1) / 10 := by
  obtain ⟨k, hk⟩ : ∃ k, k = ⌈(t - (B / 4 - 1)) * 10⌉₊ := ⟨_, rfl⟩
  have hpos : 0 < (t - (B / 4 - 1)) * 10 := by nlinarith [ht.1]
  have hk1 : 1 ≤ k := by rw [hk]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hup : (t - (B / 4 - 1)) * 10 ≤ k := by rw [hk]; exact Nat.le_ceil _
  have hlo : (k : ℝ) < (t - (B / 4 - 1)) * 10 + 1 := by rw [hk]; exact Nat.ceil_lt_add_one hpos.le
  have hkN : k ≤ Nb := by
    rw [hk, Nat.ceil_le]; nlinarith [ht.2]
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
    rw [this]; linarith
  · have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub hk1]; simp
    rw [this]; linarith

/-- Telescoping: `Σ_{j<N} 1/((a_j - 11/10)(a_j - 1))·(1/10) = 1/(a_0 - 11/10) - 1/(a_{N-1} - 1)`. -/
lemma tele (c : ℝ) (hc : 2 < c) (N : ℕ) :
    ∑ j ∈ range N, (1 / 10) / ((c + (j : ℝ) / 10 - 11 / 10) * (c + (j : ℝ) / 10 - 1)) =
      1 / (c - 11 / 10) - 1 / (c + (N : ℝ) / 10 - 11 / 10) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    obtain ⟨X, hX⟩ : ∃ X, X = c + (n : ℝ) / 10 - 11 / 10 := ⟨_, rfl⟩
    have hX0 : 0 < X := by
      have : (0 : ℝ) ≤ (n : ℝ) / 10 := by positivity
      rw [hX]; linarith
    have e1 : c + (n : ℝ) / 10 - 1 = X + 1 / 10 := by rw [hX]; ring
    have e2 : c + ((n + 1 : ℕ) : ℝ) / 10 - 11 / 10 = X + 1 / 10 := by rw [hX]; push_cast; ring
    rw [e1, e2, ← hX]
    have key : (1 / 10) / (X * (X + 1 / 10)) = 1 / X - 1 / (X + 1 / 10) := by
      field_simp; ring
    rw [key]; ring

theorem grid (B ε η Φ : ℝ) (hB : 250 ≤ B) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hΦ : 0 ≤ Φ)
    (Nb : ℕ) (hNb : B / 2 ≤ B / 4 - 1 + (Nb : ℝ) / 10) (hNb2 : B / 4 - 1 + (Nb : ℝ) / 10 ≤ B / 2 + 1 / 10)
    (S : Finset ℕ) (t g w : ℕ → ℝ) (hg0 : ∀ p, 0 ≤ g p) (hw0 : ∀ p, 0 ≤ w p)
    (ht : ∀ p ∈ S, B / 4 - 1 < t p ∧ t p ≤ B / 2)
    (hW : ∀ j : ℕ, j < Nb → ∀ p ∈ S, B / 4 - 1 + (j : ℝ) / 10 < t p →
      t p ≤ B / 4 - 1 + ((j : ℝ) + 1) / 10 →
      w p ≤ Φ * (Real.log ((B / 4 - 1 + ((j : ℝ) + 1) / 10 + 1 / 100) /
        (B / 4 - 1 + (j : ℝ) / 10 - 1)) + ε))
    (hM : ∀ j : ℕ, j < Nb → ∑ p ∈ S.filter (fun p : ℕ => B / 4 - 1 + (j : ℝ) / 10 < t p ∧
        t p ≤ B / 4 - 1 + ((j : ℝ) + 1) / 10), g p ≤
      Real.log ((B / 4 - 1 + ((j : ℝ) + 1) / 10) / (B / 4 - 1 + (j : ℝ) / 10)) + η) :
    ∑ p ∈ S, g p * w p ≤
      Φ * ((111 / 100) * (1 / (B / 4 - 21 / 10) - 1 / (B / 2 - 1)) +
        ε * ((Nb : ℝ) / 10 / (B / 4 - 1)) + (Nb : ℝ) * η * (1 + ε)) := by
  -- notation
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun j : ℕ => B / 4 - 1 + (j : ℝ) / 10 := ⟨_, rfl⟩
  have haj : ∀ j : ℕ, a j = B / 4 - 1 + (j : ℝ) / 10 := fun j => by rw [ha]
  have haj1 : ∀ j : ℕ, B / 4 - 1 + ((j : ℝ) + 1) / 10 = a j + 1 / 10 := fun j => by
    rw [haj]; ring
  have ha0 : ∀ j : ℕ, B / 4 - 1 ≤ a j := by
    intro j
    have : (0 : ℝ) ≤ (j : ℝ) / 10 := by positivity
    rw [haj]; linarith
  -- block sets
  obtain ⟨Sj, hSj⟩ : ∃ Sj : ℕ → Finset ℕ, Sj = fun j : ℕ => S.filter (fun p : ℕ =>
      B / 4 - 1 + (j : ℝ) / 10 < t p ∧ t p ≤ B / 4 - 1 + ((j : ℝ) + 1) / 10) := ⟨_, rfl⟩
  -- step 1: cover
  have step1 : ∑ p ∈ S, g p * w p ≤ ∑ j ∈ range Nb, ∑ p ∈ Sj j, g p * w p := by
    have h : ∀ p ∈ S, g p * w p ≤ ∑ j ∈ range Nb, if p ∈ Sj j then g p * w p else 0 := by
      intro p hp
      obtain ⟨j, hjN, h1, h2⟩ := cover B Nb hNb (t p) (ht p hp)
      have hmem : p ∈ Sj j := by rw [hSj]; exact mem_filter.mpr ⟨hp, h1, h2⟩
      calc g p * w p = if p ∈ Sj j then g p * w p else 0 := by rw [if_pos hmem]
        _ ≤ ∑ j ∈ range Nb, if p ∈ Sj j then g p * w p else 0 :=
          single_le_sum (f := fun j => if p ∈ Sj j then g p * w p else 0)
            (fun i _ => by split_ifs <;> [exact mul_nonneg (hg0 p) (hw0 p); exact le_rfl])
            (mem_range.mpr hjN)
    calc ∑ p ∈ S, g p * w p ≤ ∑ p ∈ S, ∑ j ∈ range Nb, if p ∈ Sj j then g p * w p else 0 :=
          sum_le_sum h
      _ = ∑ j ∈ range Nb, ∑ p ∈ S, if p ∈ Sj j then g p * w p else 0 := sum_comm
      _ = ∑ j ∈ range Nb, ∑ p ∈ Sj j, g p * w p := by
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_filter]
          congr 1
          ext p; rw [hSj]; simp only [mem_filter]; tauto
  -- logs
  have hL : ∀ j : ℕ, Real.log ((a j + 1 / 10 + 1 / 100) / (a j - 1)) ≤ (111 / 100) / (a j - 1) := by
    intro j
    have hpos : 0 < a j - 1 := by linarith [ha0 j]
    have := Real.log_le_sub_one_of_pos (show 0 < (a j + 1 / 10 + 1 / 100) / (a j - 1) by
      apply div_pos _ hpos; linarith)
    have e : (a j + 1 / 10 + 1 / 100) / (a j - 1) - 1 = (111 / 100) / (a j - 1) := by
      field_simp; ring
    linarith
  have hL0 : ∀ j : ℕ, 0 ≤ Real.log ((a j + 1 / 10 + 1 / 100) / (a j - 1)) := by
    intro j
    have hpos : 0 < a j - 1 := by linarith [ha0 j]
    apply Real.log_nonneg; rw [le_div_iff₀ hpos]; linarith
  have hl : ∀ j : ℕ, Real.log ((a j + 1 / 10) / a j) ≤ (1 / 10) / a j := by
    intro j
    have hpos : 0 < a j := by linarith [ha0 j]
    have := Real.log_le_sub_one_of_pos (show 0 < (a j + 1 / 10) / a j by positivity)
    have e : (a j + 1 / 10) / a j - 1 = (1 / 10) / a j := by field_simp; ring
    linarith
  have hl0 : ∀ j : ℕ, 0 ≤ Real.log ((a j + 1 / 10) / a j) := by
    intro j
    have hpos : 0 < a j := by linarith [ha0 j]
    apply Real.log_nonneg; rw [le_div_iff₀ hpos]; linarith
  -- step 2: per block
  have step2 : ∀ j ∈ range Nb, ∑ p ∈ Sj j, g p * w p ≤
      Φ * (Real.log ((a j + 1 / 10 + 1 / 100) / (a j - 1)) + ε) *
        (Real.log ((a j + 1 / 10) / a j) + η) := by
    intro j hj
    have hj' := mem_range.mp hj
    calc ∑ p ∈ Sj j, g p * w p ≤ ∑ p ∈ Sj j, g p *
          (Φ * (Real.log ((a j + 1 / 10 + 1 / 100) / (a j - 1)) + ε)) := by
          refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hg0 p)
          rw [hSj, mem_filter] at hp
          have := hW j hj' p hp.1 hp.2.1 hp.2.2
          rw [haj1, ← haj] at this
          exact this
      _ = (Φ * (Real.log ((a j + 1 / 10 + 1 / 100) / (a j - 1)) + ε)) * ∑ p ∈ Sj j, g p := by
          rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
      _ ≤ Φ * (Real.log ((a j + 1 / 10 + 1 / 100) / (a j - 1)) + ε) *
          (Real.log ((a j + 1 / 10) / a j) + η) := by
          apply mul_le_mul_of_nonneg_left _ (by have := hL0 j; positivity)
          rw [show Real.log ((a j + 1 / 10) / a j) = Real.log ((B / 4 - 1 + ((j : ℝ) + 1) / 10) /
            (B / 4 - 1 + (j : ℝ) / 10)) by rw [haj1, haj]]
          rw [hSj]; exact hM j hj'
  -- step 3: numerics per block
  have step3 : ∀ j ∈ range Nb,
      (Real.log ((a j + 1 / 10 + 1 / 100) / (a j - 1)) + ε) * (Real.log ((a j + 1 / 10) / a j) + η) ≤
      (111 / 100) * ((1 / 10) / ((a j - 11 / 10) * (a j - 1))) +
        ε * ((1 / 10) / (B / 4 - 1)) + η * (1 + ε) := by
    intro j _
    have h1 := hL j; have h2 := hl j; have h3 := hL0 j; have h4 := hl0 j
    have hp1 : 0 < a j - 1 := by linarith [ha0 j]
    have hp2 : 0 < a j - 11 / 10 := by linarith [ha0 j]
    have hpa : 0 < a j := by linarith [ha0 j]
    have hLle1 : Real.log ((a j + 1 / 10 + 1 / 100) / (a j - 1)) ≤ 1 := by
      refine h1.trans ?_; rw [div_le_one hp1]; linarith [ha0 j]
    have hlx : (1 / 10) / a j ≤ (1 / 10) / (B / 4 - 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (ha0 j)
    have hprod : Real.log ((a j + 1 / 10 + 1 / 100) / (a j - 1)) * Real.log ((a j + 1 / 10) / a j) ≤
        (111 / 100) * ((1 / 10) / ((a j - 11 / 10) * (a j - 1))) := by
      calc _ ≤ ((111 / 100) / (a j - 1)) * ((1 / 10) / a j) := mul_le_mul h1 h2 h4 (by positivity)
        _ ≤ ((111 / 100) / (a j - 1)) * ((1 / 10) / (a j - 11 / 10)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact div_le_div_of_nonneg_left (by norm_num) hp2 (by linarith)
        _ = _ := by field_simp
    have hεl : ε * Real.log ((a j + 1 / 10) / a j) ≤ ε * ((1 / 10) / (B / 4 - 1)) :=
      mul_le_mul_of_nonneg_left (h2.trans hlx) hε
    have hηL : Real.log ((a j + 1 / 10 + 1 / 100) / (a j - 1)) * η ≤ η := by nlinarith
    nlinarith
  -- assemble
  have htele := tele (B / 4 - 1) (by linarith) Nb
  have hsumj : ∑ j ∈ range Nb, ((111 / 100) * ((1 / 10) / ((a j - 11 / 10) * (a j - 1))) +
      ε * ((1 / 10) / (B / 4 - 1)) + η * (1 + ε)) =
      (111 / 100) * (1 / (B / 4 - 1 - 11 / 10) - 1 / (B / 4 - 1 + (Nb : ℝ) / 10 - 11 / 10)) +
        ε * ((Nb : ℝ) / 10 / (B / 4 - 1)) + (Nb : ℝ) * η * (1 + ε) := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, sum_const, card_range]
    simp only [haj] at *
    rw [htele]; simp only [nsmul_eq_mul]; ring
  have hfin : (111 / 100) * (1 / (B / 4 - 1 - 11 / 10) - 1 / (B / 4 - 1 + (Nb : ℝ) / 10 - 11 / 10)) ≤
      (111 / 100) * (1 / (B / 4 - 21 / 10) - 1 / (B / 2 - 1)) := by
    have e : B / 4 - 1 - 11 / 10 = B / 4 - 21 / 10 := by ring
    rw [e]
    have hge : 1 / (B / 2 - 1) ≤ 1 / (B / 4 - 1 + (Nb : ℝ) / 10 - 11 / 10) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  calc ∑ p ∈ S, g p * w p ≤ ∑ j ∈ range Nb, ∑ p ∈ Sj j, g p * w p := step1
    _ ≤ ∑ j ∈ range Nb, Φ * (Real.log ((a j + 1 / 10 + 1 / 100) / (a j - 1)) + ε) *
        (Real.log ((a j + 1 / 10) / a j) + η) := sum_le_sum step2
    _ = Φ * ∑ j ∈ range Nb, (Real.log ((a j + 1 / 10 + 1 / 100) / (a j - 1)) + ε) *
        (Real.log ((a j + 1 / 10) / a j) + η) := by
        rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    _ ≤ Φ * ∑ j ∈ range Nb, ((111 / 100) * ((1 / 10) / ((a j - 11 / 10) * (a j - 1))) +
        ε * ((1 / 10) / (B / 4 - 1)) + η * (1 + ε)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum step3) hΦ
    _ ≤ _ := by
        rw [hsumj]
        apply mul_le_mul_of_nonneg_left _ hΦ
        linarith

end Grid

open Finset

namespace Pointwise

/-- If all prime factors of `n` are `≥ z` and `n < z³`, then `n` is prime or `n = p m` with
`z ≤ p ≤ m`, `m` prime. -/
lemma sift_split (n : ℕ) (z : ℝ) (hn : 2 ≤ n) (hz : 0 < z) (hz3 : (n : ℝ) < z ^ 3)
    (hall : ∀ r : ℕ, r ∈ n.primeFactors → z ≤ r) :
    1 ≤ (if n.Prime then (1 : ℝ) else 0) +
      ((n.primeFactors.filter (fun p : ℕ => z ≤ p ∧ p * p ≤ n ∧ (n / p).Prime)).card : ℝ) := by
  by_cases hp : n.Prime
  · rw [if_pos hp]; have : (0 : ℝ) ≤ _ := Nat.cast_nonneg ((n.primeFactors.filter
      (fun p : ℕ => z ≤ p ∧ p * p ≤ n ∧ (n / p).Prime)).card); linarith
  rw [if_neg hp, zero_add]
  obtain ⟨p, hpdef⟩ : ∃ p, p = n.minFac := ⟨_, rfl⟩
  have hn1 : n ≠ 1 := by omega
  have hpp : p.Prime := hpdef ▸ Nat.minFac_prime hn1
  have hpn : p ∣ n := hpdef ▸ Nat.minFac_dvd n
  have hsq : p ^ 2 ≤ n := hpdef ▸ Nat.minFac_sq_le_self (by omega) hp
  have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpn, by omega⟩
  have hzp : z ≤ p := hall p hpmem
  obtain ⟨m, hm⟩ := hpn
  have hp2 := hpp.two_le
  have hmp : p ≤ m := by
    have : p * p ≤ p * m := by rw [← hm]; nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hdiv : n / p = m := by rw [hm, Nat.mul_div_cancel_left _ (by omega)]
  have hmprime : m.Prime := by
    by_contra hmp'
    have hm1 : m ≠ 1 := by omega
    have hq := Nat.minFac_prime hm1
    have hq2 : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hmp'
    have hqn : m.minFac ∣ n := by rw [hm]; exact Dvd.dvd.mul_left (Nat.minFac_dvd m) p
    have hle : p ≤ m.minFac := by rw [hpdef]; exact Nat.minFac_le_of_dvd hq.two_le hqn
    have hm3 : p ^ 3 ≤ n := by
      have : p ^ 2 ≤ m := le_trans (Nat.pow_le_pow_left hle 2) hq2
      rw [hm]; calc p ^ 3 = p * p ^ 2 := by ring
        _ ≤ p * m := Nat.mul_le_mul_left p this
    have : z ^ 3 ≤ (n : ℝ) := by
      calc z ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ hz.le hzp 3
        _ ≤ n := by exact_mod_cast hm3
    linarith
  have hmem : p ∈ n.primeFactors.filter (fun p : ℕ => z ≤ p ∧ p * p ≤ n ∧ (n / p).Prime) := by
    refine mem_filter.mpr ⟨hpmem, hzp, by nlinarith, by rw [hdiv]; exact hmprime⟩
  have := card_pos.mpr ⟨p, hmem⟩
  exact_mod_cast this

/-- Pointwise: Rosser (`H2`) plus Buchstab. -/
theorem pointwise (hH2 : ∀ (y z : ℝ) (n : ℕ), 0 < n →
    (∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ (∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) < z) ∧
          ∀ p : ℕ, p ∈ d.primeFactors → Even (d.primeFactors.filter (fun r : ℕ => p ≤ r)).card →
            ((∏ r ∈ d.primeFactors.filter (fun r : ℕ => p ≤ r), r : ℕ) : ℝ) * (p : ℝ) ^ 2 < y),
        (ArithmeticFunction.moebius d : ℝ)) +
      ∑ p₁ ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < z),
        ∑ p₂ ∈ n.primeFactors.filter (fun p : ℕ => p < p₁ ∧ y ≤ (p₁ : ℝ) * (p : ℝ) ^ 3),
          (if ∀ r ∈ (n / (p₁ * p₂) : ℕ).primeFactors, p₂ ≤ r then (1 : ℝ) else 0) ≤
    if ∀ r : ℕ, r ∈ n.primeFactors → z ≤ (r : ℝ) then (1 : ℝ) else 0)
    (n : ℕ) (y : ℝ) (hn : 2 ≤ n) (hy : 0 < y) (hz3 : (n : ℝ) < Real.sqrt y ^ 3) :
    (∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧
          (∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) < Real.sqrt y) ∧
          ∀ p : ℕ, p ∈ d.primeFactors → Even (d.primeFactors.filter (fun r : ℕ => p ≤ r)).card →
            ((∏ r ∈ d.primeFactors.filter (fun r : ℕ => p ≤ r), r : ℕ) : ℝ) * (p : ℝ) ^ 2 < y),
        (ArithmeticFunction.moebius d : ℝ)) +
      (∑ p₁ ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < Real.sqrt y),
        ∑ p₂ ∈ n.primeFactors.filter (fun p : ℕ => p < p₁ ∧ y ≤ (p₁ : ℝ) * (p : ℝ) ^ 3),
          (if ∀ r ∈ (n / (p₁ * p₂) : ℕ).primeFactors, p₂ ≤ r then (1 : ℝ) else 0)) -
      ((n.primeFactors.filter (fun p : ℕ => Real.sqrt y ≤ p ∧ p * p ≤ n ∧ (n / p).Prime)).card : ℝ) ≤
    (if n.Prime then (1 : ℝ) else 0) := by
  have h := hH2 y (Real.sqrt y) n (by omega)
  have hz : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hc : (0 : ℝ) ≤ ((n.primeFactors.filter
      (fun p : ℕ => Real.sqrt y ≤ p ∧ p * p ≤ n ∧ (n / p).Prime)).card : ℝ) := Nat.cast_nonneg _
  have hpr : (0 : ℝ) ≤ if n.Prime then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  split_ifs at h with hall
  · have := sift_split n (Real.sqrt y) hn hz hz3 hall
    linarith
  · linarith

end Pointwise

open Finset

namespace Pairs

lemma rpow_sq (q a : ℝ) (hq : 0 < q) : ((q : ℝ) ^ a) ^ 2 = q ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; push_cast; ring_nf

theorem pairs (q : ℕ) (B Lx : ℝ) (hq : 2 ≤ q) (hB : 4 ≤ B) (hLx : 1 ≤ Lx) (hLxq : Lx ≤ q) :
    ∑ n ∈ (Iic ⌊(q : ℝ) ^ B⌋₊).filter (fun n : ℕ => (q : ℝ) ^ (B / 2) < n ∧ q ∣ n - 1),
      (1 / (n : ℝ)) * ((n.primeFactors.filter (fun p : ℕ =>
        Real.sqrt ((n : ℝ) / (q * Lx)) ≤ p ∧ p * p ≤ n ∧ (n / p).Prime)).card : ℝ) ≤
    ∑ p ∈ (Iic ⌊(q : ℝ) ^ B⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 4 - 1) < p ∧
        (p : ℝ) ≤ (q : ℝ) ^ (B / 2)),
      (1 / (p : ℝ)) * ∑ m ∈ (Iic ⌊(q : ℝ) ^ B⌋₊).filter (fun m : ℕ => m.Prime ∧ p ≤ m ∧
        (m : ℝ) ≤ p * q * Lx ∧ q ∣ p * m - 1), (1 / (m : ℝ)) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hqL : (0 : ℝ) < q * Lx := by positivity
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊(q : ℝ) ^ B⌋₊ := ⟨_, rfl⟩
  rw [← hN]
  obtain ⟨A, hA⟩ : ∃ A, A = (Iic N).filter (fun n : ℕ => (q : ℝ) ^ (B / 2) < n ∧ q ∣ n - 1) :=
    ⟨_, rfl⟩
  rw [← hA]
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Finset ℕ, F = fun n : ℕ => n.primeFactors.filter (fun p : ℕ =>
      Real.sqrt ((n : ℝ) / (q * Lx)) ≤ p ∧ p * p ≤ n ∧ (n / p).Prime) := ⟨_, rfl⟩
  have hFn : ∀ n, n.primeFactors.filter (fun p : ℕ =>
      Real.sqrt ((n : ℝ) / (q * Lx)) ≤ p ∧ p * p ≤ n ∧ (n / p).Prime) = F n := fun n => by rw [hF]
  simp_rw [hFn]
  obtain ⟨Ps, hPs⟩ : ∃ Ps, Ps = (Iic N).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 4 - 1) < p ∧
      (p : ℝ) ≤ (q : ℝ) ^ (B / 2)) := ⟨_, rfl⟩
  rw [← hPs]
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ, W = fun p : ℕ => ∑ m ∈ (Iic N).filter (fun m : ℕ => m.Prime ∧ p ≤ m ∧
      (m : ℝ) ≤ p * q * Lx ∧ q ∣ p * m - 1), (1 / (m : ℝ)) := ⟨_, rfl⟩
  have hWp : ∀ p, ∑ m ∈ (Iic N).filter (fun m : ℕ => m.Prime ∧ p ≤ m ∧
      (m : ℝ) ≤ p * q * Lx ∧ q ∣ p * m - 1), (1 / (m : ℝ)) = W p := fun p => by rw [hW]
  simp_rw [hWp]
  have hW0 : ∀ p, 0 ≤ W p := fun p => by rw [hW]; exact sum_nonneg fun m _ => by positivity
  -- facts about a pair
  have hxN : ∀ n ∈ A, (n : ℝ) ≤ (q : ℝ) ^ B := by
    intro n hn; rw [hA, mem_filter, mem_Iic, hN] at hn
    exact le_trans (by exact_mod_cast hn.1) (Nat.floor_le (by positivity))
  have key : ∀ n ∈ A, ∀ p ∈ F n, p ∈ Ps ∧ n / p ∈ (Iic N).filter (fun m : ℕ => m.Prime ∧ p ≤ m ∧
      (m : ℝ) ≤ p * q * Lx ∧ q ∣ p * m - 1) ∧ n = p * (n / p) := by
    intro n hn p hp
    have hnA := hn
    rw [hA, mem_filter, mem_Iic] at hn
    obtain ⟨hnN, hlo, hqn⟩ := hn
    rw [hF, mem_filter, Nat.mem_primeFactors] at hp
    obtain ⟨⟨hpp, hpn, hn0⟩, hz, hpsq, hmpr⟩ := hp
    have hp0 : 0 < p := hpp.pos
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
    have hnm : n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
    obtain ⟨m, hm⟩ : ∃ m, m = n / p := ⟨_, rfl⟩
    rw [← hm] at hnm hmpr ⊢
    have hnR : (n : ℝ) = p * m := by rw [hnm]; push_cast; ring
    -- n/(qL) ≤ p²
    have hD : (n : ℝ) / (q * Lx) ≤ (p : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (n : ℝ) / (q * Lx) := by positivity
      calc (n : ℝ) / (q * Lx) = Real.sqrt ((n : ℝ) / (q * Lx)) ^ 2 := (Real.sq_sqrt h0).symm
        _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2
    have hmle : (m : ℝ) ≤ p * q * Lx := by
      rw [div_le_iff₀ hqL, hnR] at hD
      have : (p : ℝ) * m ≤ p * (p * q * Lx) := by nlinarith
      exact le_of_mul_le_mul_left this hpR
    have hpm : p ≤ m := by
      have : p * p ≤ p * m := by rw [← hnm]; exact hpsq
      exact Nat.le_of_mul_le_mul_left this hp0
    refine ⟨?_, ?_, hnm⟩
    · rw [hPs, mem_filter, mem_Iic]
      refine ⟨le_trans (Nat.le_of_dvd (by omega) hpn) hnN, hpp, ?_, ?_⟩
      · -- p > q^(B/4-1)
        have h1 : (q : ℝ) ^ (B / 2) / (q * q) < (p : ℝ) ^ 2 := by
          calc (q : ℝ) ^ (B / 2) / (q * q) ≤ (q : ℝ) ^ (B / 2) / (q * Lx) := by
                apply div_le_div_of_nonneg_left (by positivity) hqL
                exact mul_le_mul_of_nonneg_left hLxq hq0.le
            _ < (n : ℝ) / (q * Lx) := div_lt_div_of_pos_right hlo hqL
            _ ≤ _ := hD
        have h2 : (q : ℝ) ^ (B / 2) / (q * q) = ((q : ℝ) ^ (B / 4 - 1)) ^ 2 := by
          rw [rpow_sq _ _ hq0, show 2 * (B / 4 - 1) = B / 2 - 2 by ring, Real.rpow_sub hq0,
            Real.rpow_two]; ring
        rw [h2] at h1
        exact lt_of_pow_lt_pow_left₀ 2 hpR.le h1
      · -- p ≤ q^(B/2)
        have h1 : (p : ℝ) ^ 2 ≤ ((q : ℝ) ^ (B / 2)) ^ 2 := by
          rw [rpow_sq _ _ hq0, show 2 * (B / 2) = B by ring]
          calc (p : ℝ) ^ 2 = ((p * p : ℕ) : ℝ) := by push_cast; ring
            _ ≤ n := by exact_mod_cast hpsq
            _ ≤ _ := hxN n hnA
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
    · rw [mem_filter, mem_Iic]
      refine ⟨le_trans (by rw [hnm]; exact Nat.le_mul_of_pos_left m hp0) hnN, hmpr, hpm, hmle, ?_⟩
      rw [← hnm]; exact hqn
  -- swap
  have swap : ∑ n ∈ A, (1 / (n : ℝ)) * ((F n).card : ℝ) =
      ∑ p ∈ Iic N, ∑ n ∈ A.filter (fun n => p ∈ F n), (1 / (n : ℝ)) := by
    simp_rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, mul_sum, mul_one]
    rw [sum_comm' (t' := Iic N) (s' := fun p => A.filter (fun n => p ∈ F n))]
    intro n p
    constructor
    · rintro ⟨hn, hp⟩
      refine ⟨mem_filter.mpr ⟨hn, hp⟩, ?_⟩
      have h1 := (key n hn p hp).1
      rw [hPs] at h1
      exact (mem_filter.mp h1).1
    · rintro ⟨h, _⟩; exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2⟩
  rw [swap]
  have perp : ∀ p ∈ Iic N, ∑ n ∈ A.filter (fun n => p ∈ F n), (1 / (n : ℝ)) ≤
      if p ∈ Ps then (1 / (p : ℝ)) * W p else 0 := by
    intro p _
    rcases (A.filter (fun n => p ∈ F n)).eq_empty_or_nonempty with hE | ⟨n0, hn0⟩
    · rw [hE, sum_empty]; split_ifs <;> [exact mul_nonneg (by positivity) (hW0 p); exact le_rfl]
    have hn0' := mem_filter.mp hn0
    have hpPs := (key n0 hn0'.1 p hn0'.2).1
    rw [if_pos hpPs]
    have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors (mem_filter.mp (by
      have := hn0'.2; rw [hF] at this; exact this)).1).pos
    have hinj : Set.InjOn (fun n => n / p) ↑(A.filter (fun n => p ∈ F n)) := by
      intro a ha b hb hab
      have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
      rw [(key a ha'.1 p ha'.2).2.2, (key b hb'.1 p hb'.2).2.2]
      simp only at hab; rw [hab]
    calc ∑ n ∈ A.filter (fun n => p ∈ F n), (1 / (n : ℝ))
        = ∑ n ∈ A.filter (fun n => p ∈ F n), (1 / (p : ℝ)) * (1 / ((n / p : ℕ) : ℝ)) := by
          refine sum_congr rfl fun n hn => ?_
          have hn' := mem_filter.mp hn
          have he := (key n hn'.1 p hn'.2).2.2
          conv_lhs => rw [he]
          push_cast; rw [one_div_mul_one_div]
      _ = (1 / (p : ℝ)) * ∑ m ∈ (A.filter (fun n => p ∈ F n)).image (fun n => n / p),
            (1 / (m : ℝ)) := by
          rw [sum_image hinj, mul_sum]
      _ ≤ (1 / (p : ℝ)) * W p := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hW]
          apply sum_le_sum_of_subset_of_nonneg
          · intro m hm
            obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
            have hn' := mem_filter.mp hn
            exact (key n hn'.1 p hn'.2).2.1
          · intros; positivity
  calc ∑ p ∈ Iic N, ∑ n ∈ A.filter (fun n => p ∈ F n), (1 / (n : ℝ))
      ≤ ∑ p ∈ Iic N, if p ∈ Ps then (1 / (p : ℝ)) * W p else 0 := sum_le_sum perp
    _ = ∑ p ∈ Ps, (1 / (p : ℝ)) * W p := by
        rw [← sum_filter]; congr 1; rw [hPs]; ext p; simp only [mem_filter]; tauto

end Pairs

open Finset

namespace Blocks

/-- The partners `m` of a prime `p ∈ (q^a, q^(a+1/10)]` lie in one Brun–Titchmarsh window. -/
theorem W_le (q p N : ℕ) (a Lx β : ℝ) (hq : 2 ≤ q) (hLx : 0 ≤ Lx)
    (hLxq : Lx ≤ (q : ℝ) ^ ((1 : ℝ) / 100))
    (hp : (q : ℝ) ^ a < p) (hp2 : (p : ℝ) ≤ (q : ℝ) ^ (a + 1 / 10)) (hβ : 0 ≤ β)
    (hBT : ∀ b : ℕ, b.Coprime q →
      ∑ m ∈ (Iic ⌊(q : ℝ) ^ (a + 1 / 10 + 1 + 1 / 100)⌋₊).filter
        (fun m : ℕ => m.Prime ∧ (q : ℝ) ^ a < m ∧ m ≡ b [MOD q]), (1 / (m : ℝ)) ≤ β) :
    ∑ m ∈ (Iic N).filter (fun m : ℕ => m.Prime ∧ p ≤ m ∧ (m : ℝ) ≤ p * q * Lx ∧ q ∣ p * m - 1),
      (1 / (m : ℝ)) ≤ β := by
  have hq0 : (0 : ℝ) < q := by have : (2 : ℝ) ≤ q := by exact_mod_cast hq
                               linarith
  obtain ⟨M, hM⟩ : ∃ M, M = (Iic N).filter (fun m : ℕ => m.Prime ∧ p ≤ m ∧
      (m : ℝ) ≤ p * q * Lx ∧ q ∣ p * m - 1) := ⟨_, rfl⟩
  rw [← hM]
  rcases M.eq_empty_or_nonempty with hE | ⟨m0, hm0⟩
  · rw [hE, sum_empty]; exact hβ
  have hm0' := hm0; rw [hM, mem_filter] at hm0'
  obtain ⟨-, hm0p, hpm0, -, hq0'⟩ := hm0'
  have hp1 : 1 ≤ p := by
    have : (0 : ℝ) < p := lt_of_le_of_lt (by positivity) hp
    exact_mod_cast this
  have hpm0pos : 1 ≤ p * m0 := Nat.one_le_iff_ne_zero.mpr (by
    have := hm0p.pos; positivity)
  -- p * m0 ≡ 1, so m0 is coprime to q
  have hmod0 : p * m0 ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' hpm0pos).mpr hq0').symm
  have h1 : Nat.Coprime (p * m0) q := (Nat.ModEq.gcd_eq hmod0).trans (Nat.gcd_one_left q)
  have hcop : m0.Coprime q := Nat.Coprime.coprime_mul_left h1
  have hpcop : p.Coprime q := Nat.Coprime.coprime_mul_right h1
  refine le_trans ?_ (hBT m0 hcop)
  apply sum_le_sum_of_subset_of_nonneg
  · intro m hm
    rw [hM, mem_filter, mem_Iic] at hm
    obtain ⟨-, hmp, hpm, hmle, hqm⟩ := hm
    have hpm1 : 1 ≤ p * m := Nat.one_le_iff_ne_zero.mpr (by
      have := hmp.pos; positivity)
    have hmod : p * m ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' hpm1).mpr hqm).symm
    have hmm0 : m ≡ m0 [MOD q] := by
      have : p * m ≡ p * m0 [MOD q] := hmod.trans hmod0.symm
      exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hpcop) this
    rw [mem_filter, mem_Iic]
    refine ⟨?_, hmp, ?_, hmm0⟩
    · apply Nat.le_floor
      calc (m : ℝ) ≤ p * q * Lx := hmle
        _ ≤ (q : ℝ) ^ (a + 1 / 10) * q * (q : ℝ) ^ ((1 : ℝ) / 100) := by
            gcongr
        _ = (q : ℝ) ^ (a + 1 / 10 + 1 + 1 / 100) := by
            rw [Real.rpow_add hq0 (a + 1 / 10 + 1), Real.rpow_add hq0 (a + 1 / 10), Real.rpow_one]
    · calc (q : ℝ) ^ a < p := hp
        _ ≤ m := by exact_mod_cast hpm
  · intros; positivity

/-- Mertens on a window `(q^a, q^a']`. -/
theorem mert_block (B0 K : ℝ) (hK : 0 ≤ K)
    (hMert : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x) - B0|
        ≤ K / Real.log x)
    (q : ℕ) (a a' : ℝ) (hq : 2 ≤ q) (ha : 1 ≤ a) (haa : a ≤ a') :
    ∑ p ∈ (Iic ⌊(q : ℝ) ^ a'⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ a < p), (1 / (p : ℝ)) ≤
      Real.log (a' / a) + 2 * K / (a * Real.log q) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hxa : (2 : ℝ) ≤ (q : ℝ) ^ a := by
    calc (2 : ℝ) ≤ q := hqR
      _ = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (q : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_le (by linarith) ha
  have hxa' : (2 : ℝ) ≤ (q : ℝ) ^ a' :=
    hxa.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) haa)
  have hloga : Real.log ((q : ℝ) ^ a) = a * Real.log q := Real.log_rpow hq0 a
  have hloga' : Real.log ((q : ℝ) ^ a') = a' * Real.log q := Real.log_rpow hq0 a'
  have h1 := hMert _ hxa
  have h2 := hMert _ hxa'
  rw [abs_le] at h1 h2
  -- the window sum is a difference of two Mertens sums
  have hsplit : ∑ p ∈ (Iic ⌊(q : ℝ) ^ a'⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ a < p),
      (1 / (p : ℝ)) + ∑ p ∈ Finset.Icc 0 ⌊(q : ℝ) ^ a⌋₊ with p.Prime, (1 / p : ℝ) ≤
      ∑ p ∈ Finset.Icc 0 ⌊(q : ℝ) ^ a'⌋₊ with p.Prime, (1 / p : ℝ) := by
    rw [← sum_union]
    · apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rw [mem_union, mem_filter, mem_filter, mem_Iic, mem_Icc] at hp
        rw [mem_filter, mem_Icc]
        rcases hp with ⟨h, hpp, _⟩ | ⟨⟨_, h⟩, hpp⟩
        · exact ⟨⟨Nat.zero_le _, h⟩, hpp⟩
        · exact ⟨⟨Nat.zero_le _, h.trans (Nat.floor_le_floor
            (Real.rpow_le_rpow_of_exponent_le (by linarith) haa))⟩, hpp⟩
      · intros; positivity
    · rw [disjoint_left]
      intro p hp hp'
      rw [mem_filter] at hp hp'
      have := (mem_Icc.mp hp'.1).2
      have h3 : (p : ℝ) ≤ (q : ℝ) ^ a :=
        le_trans (by exact_mod_cast this) (Nat.floor_le (by positivity))
      linarith [hp.2.2]
  have hll : Real.log (Real.log ((q : ℝ) ^ a')) - Real.log (Real.log ((q : ℝ) ^ a)) =
      Real.log (a' / a) := by
    rw [hloga, hloga', Real.log_mul (by linarith) hlq.ne', Real.log_mul (by linarith) hlq.ne',
      Real.log_div (by linarith) (by linarith)]; ring
  have hK1 : K / Real.log ((q : ℝ) ^ a') ≤ K / (a * Real.log q) := by
    rw [hloga']; apply div_le_div_of_nonneg_left hK (by positivity)
    exact mul_le_mul_of_nonneg_right haa hlq.le
  have hK2 : K / Real.log ((q : ℝ) ^ a) = K / (a * Real.log q) := by rw [hloga]
  have e2 : 2 * K / (a * Real.log q) = K / (a * Real.log q) + K / (a * Real.log q) := by ring
  linarith

end Blocks

open Finset

namespace Triples

lemma rpow_split (q : ℕ) (hq : 2 ≤ q) (x y : ℝ) :
    (q : ℝ) ^ (x + y) = (q : ℝ) ^ x * (q : ℝ) ^ y := by
  have : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact Real.rpow_add this x y

theorem s2_lower (q : ℕ) (B Lx : ℝ) (hq : 2 ≤ q) (hB : 250 ≤ B) (hLx : 1 ≤ Lx) :
    (∑ p₁ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
      ∑ p₂ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
      ∑ p₃ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
        if p₂ < p₁ ∧ p₂ < p₃ ∧ q ∣ p₁ * p₂ * p₃ - 1 ∧
            (p₁ : ℝ) < Real.sqrt (((p₁ * p₂ * p₃ : ℕ) : ℝ) / (q * Lx))
        then (1 / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) else 0) ≤
    ∑ n ∈ (Iic ⌊(q : ℝ) ^ B⌋₊).filter (fun n : ℕ => (q : ℝ) ^ (B / 2) < n ∧ q ∣ n - 1),
      (1 / (n : ℝ)) *
        ∑ p₁ ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < Real.sqrt ((n : ℝ) / (q * Lx))),
          ∑ p₂ ∈ n.primeFactors.filter (fun p : ℕ => p < p₁ ∧ (n : ℝ) / (q * Lx) ≤ (p₁ : ℝ) * (p : ℝ) ^ 3),
            (if ∀ r ∈ (n / (p₁ * p₂) : ℕ).primeFactors, p₂ ≤ r then (1 : ℝ) else 0) := by
  obtain ⟨P, hPdef⟩ : ∃ P : Finset ℕ, P = (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q) := ⟨_, rfl⟩
  rw [← hPdef]
  obtain ⟨N, hNdef⟩ : ∃ N : Finset ℕ, N = (Iic ⌊(q : ℝ) ^ B⌋₊).filter
      (fun n : ℕ => (q : ℝ) ^ (B / 2) < n ∧ q ∣ n - 1) := ⟨_, rfl⟩
  rw [← hNdef]
  set S1 : ℕ → Finset ℕ := fun n =>
    n.primeFactors.filter (fun p : ℕ => (p : ℝ) < Real.sqrt ((n : ℝ) / (q * Lx))) with hS1
  set S2 : ℕ → ℕ → Finset ℕ := fun n p₁ =>
    n.primeFactors.filter (fun p : ℕ => p < p₁ ∧ (n : ℝ) / (q * Lx) ≤ (p₁ : ℝ) * (p : ℝ) ^ 3) with hS2
  set ind : ℕ → ℕ → ℕ → ℝ := fun n p₁ p₂ =>
    (if ∀ r ∈ (n / (p₁ * p₂) : ℕ).primeFactors, p₂ ≤ r then (1 : ℝ) else 0) with hind
  set cond : ℕ × ℕ × ℕ → Prop := fun t => t.2.1 < t.1 ∧ t.2.1 < t.2.2 ∧ q ∣ t.1 * t.2.1 * t.2.2 - 1 ∧
            (t.1 : ℝ) < Real.sqrt (((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) / (q * Lx)) with hcond
  set T := (P ×ˢ P ×ˢ P).filter cond with hT
  set g : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℝ := fun y => (1 / (y.1 : ℝ)) * ind y.1 y.2.1 y.2.2 with hg
  set Y := N.sigma (fun n => (S1 n).sigma (fun a => S2 n a)) with hY
  set φ : ℕ × ℕ × ℕ → (Σ _ : ℕ, Σ _ : ℕ, ℕ) := fun t => ⟨t.1 * t.2.1 * t.2.2, ⟨t.1, t.2.1⟩⟩ with hφ
  have hRHS : (∑ n ∈ N, (1 / (n : ℝ)) * ∑ a ∈ S1 n, ∑ b ∈ S2 n a, ind n a b) = ∑ y ∈ Y, g y := by
    rw [hY, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  have hLHS : (∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P,
        if p₂ < p₁ ∧ p₂ < p₃ ∧ q ∣ p₁ * p₂ * p₃ - 1 ∧
            (p₁ : ℝ) < Real.sqrt (((p₁ * p₂ * p₃ : ℕ) : ℝ) / (q * Lx))
        then (1 / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) else 0) =
      ∑ t ∈ T, (1 / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)) := by
    rw [hT, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_product]
  change _ ≤ ∑ n ∈ N, (1 / (n : ℝ)) * ∑ a ∈ S1 n, ∑ b ∈ S2 n a, ind n a b
  rw [hLHS, hRHS]
  -- basic real facts
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (q : ℝ) ^ (B / 6) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos hq0 _
  have h3 : (q : ℝ) ^ (B / 3) = s * s := by
    rw [hs, ← rpow_split q hq]; congr 1; ring
  have h2 : (q : ℝ) ^ (B / 2) = s * s * s := by
    rw [hs, ← rpow_split q hq, ← rpow_split q hq]; congr 1; ring
  have hBB : (q : ℝ) ^ B = s * s * s * s * s * s := by
    rw [hs, ← rpow_split q hq, ← rpow_split q hq, ← rpow_split q hq, ← rpow_split q hq,
      ← rpow_split q hq]; congr 1; ring
  have hqL : 1 ≤ (q : ℝ) * Lx := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have memP : ∀ p ∈ P, p.Prime ∧ s < p ∧ (p : ℝ) ≤ s * s ∧ p.Coprime q := by
    intro p hp
    rw [hPdef, Finset.mem_filter, Finset.mem_Iic] at hp
    obtain ⟨h1, h2, h3', h4⟩ := hp
    refine ⟨h2, hs ▸ h3', ?_, h4⟩
    rw [← h3]
    exact (Nat.le_floor_iff (Real.rpow_nonneg hq0.le _)).mp h1
  -- main
  have key : ∀ t ∈ T, φ t ∈ Y ∧ g (φ t) = 1 / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) := by
    rintro ⟨a, b, c⟩ ht
    rw [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht
    obtain ⟨⟨ha, hb, hc⟩, hba, hbc, hdvd, hsq⟩ := ht
    simp only at hba hbc hdvd hsq
    obtain ⟨paP, saP, aleP, _⟩ := memP a ha
    obtain ⟨pbP, sbP, bleP, _⟩ := memP b hb
    obtain ⟨pcP, scP, cleP, _⟩ := memP c hc
    have hn0 : a * b * c ≠ 0 := by
      have := paP.pos; have := pbP.pos; have := pcP.pos; positivity
    have hdiv : a * b * c / (a * b) = c := Nat.mul_div_cancel_left c (by
      have := paP.pos; have := pbP.pos; positivity)
    have hind : ind (a * b * c) a b = 1 := by
      rw [hind]; simp only
      rw [if_pos]
      rw [hdiv, pcP.primeFactors]
      intro r hr; rw [Finset.mem_singleton] at hr; omega
    refine ⟨?_, ?_⟩
    · simp only [hφ, hY, Finset.mem_sigma, hNdef, hS1, hS2, Finset.mem_filter, Finset.mem_Iic,
        Nat.mem_primeFactors]
      have hsa : (s : ℝ) ≤ a := saP.le
      refine ⟨⟨?_, ?_, hdvd⟩, ⟨⟨paP, ?_, hn0⟩, hsq⟩, ⟨pbP, ?_, hn0⟩, hba, ?_⟩
      · apply Nat.le_floor
        rw [hBB]; push_cast
        have e1 : (a : ℝ) * b ≤ (s * s) * (s * s) :=
          mul_le_mul aleP bleP (by positivity) (by positivity)
        have e2 : (a : ℝ) * b * c ≤ (s * s) * (s * s) * (s * s) :=
          mul_le_mul e1 cleP (by positivity) (by positivity)
        linarith
      · rw [h2]; push_cast
        have e1 : s * s < (a : ℝ) * b := mul_lt_mul'' saP sbP hs0.le hs0.le
        exact mul_lt_mul'' e1 scP (by positivity) hs0.le
      · exact ⟨b * c, by ring⟩
      · exact ⟨a * c, by ring⟩
      · push_cast
        have hn : (0 : ℝ) ≤ (a : ℝ) * b * c := by positivity
        have e1 : (a : ℝ) * b * c / (q * Lx) ≤ a * b * c :=
          div_le_self hn hqL
        have hcb : (c : ℝ) < (b : ℝ) ^ 2 := by nlinarith
        have : (a : ℝ) * b * c ≤ a * b ^ 3 := by
          have hab : (0 : ℝ) ≤ a * b := by positivity
          nlinarith
        linarith
    · simp only [hg, hφ]
      rw [hind, mul_one]
  have hinj : Set.InjOn φ (T : Set (ℕ × ℕ × ℕ)) := by
    rintro ⟨a, b, c⟩ ht ⟨a', b', c'⟩ ht' he
    simp only [hφ, Sigma.mk.inj_iff, heq_eq_eq] at he
    obtain ⟨hn, rfl, rfl⟩ := he
    have ht2 := Finset.mem_coe.mp ht
    rw [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at ht2
    have hpa := (memP a ht2.1.1).1.pos
    have hpb := (memP b ht2.1.2.1).1.pos
    have hab : 0 < a * b := Nat.mul_pos hpa hpb
    have : c = c' := by
      have h1 := Nat.mul_div_cancel_left c hab
      have h2 := Nat.mul_div_cancel_left c' hab
      rw [← h1, ← h2, hn]
    rw [this]
  calc ∑ t ∈ T, (1 / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ))
      = ∑ t ∈ T, g (φ t) := Finset.sum_congr rfl fun t ht => ((key t ht).2).symm
    _ = ∑ y ∈ T.image φ, g y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ Y, g y := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro y hy
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
        exact (key t ht).1
      · intro y _ _
        simp only [hg, hind]
        split_ifs <;> positivity


theorem corner (q : ℕ) (B Lx β μ₀ : ℝ) (hq : 2 ≤ q) (hB : 250 ≤ B) (hLx : 1 ≤ Lx)
    (hLxq : Lx ≤ (q : ℝ) ^ ((1 : ℝ) / 100))
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ₀)
    (hBT : ∀ b : ℕ, b.Coprime q →
      ∑ p ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 3 - 101 / 100) < p ∧ p ≡ b [MOD q]), (1 / (p : ℝ)) ≤ β)
    (hP : ∑ p ∈ (Iic ⌊(q : ℝ) ^ (B / 6 + 101 / 100)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p), (1 / (p : ℝ)) ≤ μ₀) :
    (∑ p₁ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
      ∑ p₂ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
      ∑ p₃ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
        if p₂ < p₁ ∧ p₂ < p₃ ∧ q ∣ p₁ * p₂ * p₃ - 1 ∧
            ¬ (p₁ : ℝ) < Real.sqrt (((p₁ * p₂ * p₃ : ℕ) : ℝ) / (q * Lx))
        then (1 / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) else 0) ≤ μ₀ ^ 2 * β := by
  obtain ⟨P, hPdef⟩ : ∃ P : Finset ℕ, P = (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q) := ⟨_, rfl⟩
  rw [← hPdef]
  obtain ⟨Q, hQdef⟩ : ∃ Q : Finset ℕ, Q = (Iic ⌊(q : ℝ) ^ (B / 6 + 101 / 100)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p) := ⟨_, rfl⟩
  rw [← hQdef] at hP
  set F : ℕ → ℕ → ℕ → ℝ := fun p₁ p₂ p₃ =>
    if p₂ < p₁ ∧ p₂ < p₃ ∧ q ∣ p₁ * p₂ * p₃ - 1 ∧
            ¬ (p₁ : ℝ) < Real.sqrt (((p₁ * p₂ * p₃ : ℕ) : ℝ) / (q * Lx))
        then (1 / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) else 0 with hF
  change ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, F p₁ p₂ p₃ ≤ _
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (q : ℝ) ^ (B / 6) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (q : ℝ) ^ ((101 : ℝ) / 100) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos hq0 _
  have he0 : 0 < e := by rw [he]; exact Real.rpow_pos_of_pos hq0 _
  have h3 : (q : ℝ) ^ (B / 3) = s * s := by
    rw [hs, ← rpow_split q hq]; congr 1; ring
  have hQe : (q : ℝ) ^ (B / 6 + 101 / 100) = s * e := by
    rw [hs, he, ← rpow_split q hq]
  have hR : (q : ℝ) ^ (B / 3 - 101 / 100) = s * s / e := by
    rw [Real.rpow_sub hq0, h3, he]
  have hqLe : (q : ℝ) * Lx ≤ e := by
    have : e = (q : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 100) := by
      rw [he]
      have := rpow_split q hq 1 (1 / 100)
      rw [Real.rpow_one] at this
      rw [← this]; norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_left hLxq hq0.le
  have hqL0 : 0 < (q : ℝ) * Lx := by positivity
  have memP : ∀ p ∈ P, p ≤ ⌊(q : ℝ) ^ (B / 3)⌋₊ ∧ p.Prime ∧ s < p ∧ (p : ℝ) ≤ s * s ∧ p.Coprime q := by
    intro p hp
    rw [hPdef, Finset.mem_filter, Finset.mem_Iic] at hp
    obtain ⟨h1, h2, h3', h4⟩ := hp
    refine ⟨h1, h2, hs ▸ h3', ?_, h4⟩
    rw [← h3]
    exact (Nat.le_floor_iff (Real.rpow_nonneg hq0.le _)).mp h1
  have facts : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P,
      ¬ (a : ℝ) < Real.sqrt (((a * b * c : ℕ) : ℝ) / (q * Lx)) →
      b ∈ Q ∧ c ∈ Q ∧ (q : ℝ) ^ (B / 3 - 101 / 100) < a := by
    intro a ha b hb c hc hsq
    obtain ⟨_, paP, saP, aleP, _⟩ := memP a ha
    obtain ⟨_, pbP, sbP, _, _⟩ := memP b hb
    obtain ⟨_, pcP, scP, _, _⟩ := memP c hc
    push Not at hsq
    push_cast at hsq
    have hX0 : (0 : ℝ) ≤ (a : ℝ) * b * c / (q * Lx) := by positivity
    have hX : (a : ℝ) * b * c / (q * Lx) ≤ (a : ℝ) ^ 2 := by
      rw [← Real.sq_sqrt hX0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    rw [div_le_iff₀ hqL0] at hX
    have ha0 : (0 : ℝ) < a := lt_trans hs0 saP
    have hbc : (b : ℝ) * c ≤ a * (q * Lx) := by
      have : (a : ℝ) * (b * c) ≤ a * (a * (q * Lx)) := by nlinarith
      exact le_of_mul_le_mul_left this ha0
    have hbc2 : (b : ℝ) * c ≤ s * s * e :=
      hbc.trans (mul_le_mul aleP hqLe hqL0.le (by positivity))
    have hss : s * s < (b : ℝ) * c := mul_lt_mul'' sbP scP hs0.le hs0.le
    refine ⟨?_, ?_, ?_⟩
    · rw [hQdef, Finset.mem_filter, Finset.mem_Iic]
      refine ⟨Nat.le_floor ?_, pbP, hs ▸ sbP⟩
      rw [hQe]
      have : (b : ℝ) * s ≤ (s * e) * s := by nlinarith
      exact le_of_mul_le_mul_right this hs0
    · rw [hQdef, Finset.mem_filter, Finset.mem_Iic]
      refine ⟨Nat.le_floor ?_, pcP, hs ▸ scP⟩
      rw [hQe]
      have : (c : ℝ) * s ≤ (s * e) * s := by nlinarith
      exact le_of_mul_le_mul_right this hs0
    · rw [hR, div_lt_iff₀ he0]
      have : (a : ℝ) * (q * Lx) ≤ a * e := mul_le_mul_of_nonneg_left hqLe ha0.le
      linarith
  set u : ℕ → ℝ := fun b => if b ∈ Q then 1 / (b : ℝ) else 0 with hu
  have hu0 : ∀ b, 0 ≤ u b := by intro b; simp only [hu]; split_ifs <;> positivity
  have inner : ∀ b ∈ P, ∀ c ∈ P, ∑ a ∈ P, F a b c ≤ β * (u b * u c) := by
    intro b hb c hc
    by_cases hex : ∃ a₀ ∈ P, q ∣ a₀ * b * c - 1 ∧
        ¬ (a₀ : ℝ) < Real.sqrt (((a₀ * b * c : ℕ) : ℝ) / (q * Lx))
    · obtain ⟨a₀, ha₀, hd₀, hsq₀⟩ := hex
      obtain ⟨hbQ, hcQ, _⟩ := facts a₀ ha₀ b hb c hc hsq₀
      have hub : u b = 1 / (b : ℝ) := by simp only [hu]; rw [if_pos hbQ]
      have huc : u c = 1 / (c : ℝ) := by simp only [hu]; rw [if_pos hcQ]
      obtain ⟨_, pa₀, _, _, ca₀⟩ := memP a₀ ha₀
      obtain ⟨_, pbP, _, _, cb⟩ := memP b hb
      obtain ⟨_, pcP, _, _, cc⟩ := memP c hc
      have hcop : Nat.gcd q (b * c) = 1 := Nat.Coprime.mul_right cb.symm cc.symm
      have hm0 : 1 ≡ a₀ * (b * c) [MOD q] := by
        rw [← mul_assoc]
        exact (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero (Nat.mul_ne_zero pa₀.ne_zero pbP.ne_zero) pcP.ne_zero))).mpr hd₀
      obtain ⟨R, hRdef⟩ : ∃ R : Finset ℕ, R = (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 3 - 101 / 100) < p ∧ p ≡ a₀ [MOD q]) := ⟨_, rfl⟩
      have hRb : ∑ p ∈ R, (1 / (p : ℝ)) ≤ β := by rw [hRdef]; exact hBT a₀ ca₀
      obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 1 / (b : ℝ) * (1 / (c : ℝ)) := ⟨_, rfl⟩
      have hX0 : 0 ≤ X := by rw [hX]; positivity
      calc ∑ a ∈ P, F a b c ≤ ∑ a ∈ P, (if a ∈ R then X * (1 / (a : ℝ)) else 0) := by
            apply Finset.sum_le_sum
            intro a ha
            simp only [hF]
            split_ifs with h1 h2
            · rw [hX]; push_cast; ring_nf; exact le_rfl
            · exfalso; apply h2
              obtain ⟨_, _, hd, hsq⟩ := h1
              obtain ⟨hale, paP, _, _, _⟩ := memP a ha
              rw [hRdef, Finset.mem_filter, Finset.mem_Iic]
              refine ⟨hale, paP, (facts a ha b hb c hc hsq).2.2, ?_⟩
              have hm : 1 ≡ a * (b * c) [MOD q] := by
                rw [← mul_assoc]
                exact (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr
                  (Nat.mul_ne_zero (Nat.mul_ne_zero paP.ne_zero pbP.ne_zero) pcP.ne_zero))).mpr hd
              exact Nat.ModEq.cancel_right_of_coprime hcop (hm.symm.trans hm0)
            · positivity
            · exact le_rfl
        _ = ∑ a ∈ P.filter (fun a => a ∈ R), X * (1 / (a : ℝ)) := (Finset.sum_filter _ _).symm
        _ ≤ ∑ a ∈ R, X * (1 / (a : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro a ha; exact (Finset.mem_filter.mp ha).2
            · intro a _ _; positivity
        _ = X * ∑ a ∈ R, (1 / (a : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ X * β := mul_le_mul_of_nonneg_left hRb hX0
        _ = β * (u b * u c) := by rw [hub, huc, hX]; ring
    · push Not at hex
      have : ∑ a ∈ P, F a b c = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        simp only [hF]
        rw [if_neg]
        rintro ⟨_, _, hd, hsq⟩
        exact hsq (hex a ha hd)
      rw [this]
      exact mul_nonneg hβ (mul_nonneg (hu0 b) (hu0 c))
  have hU : ∑ b ∈ P, u b ≤ μ₀ := by
    calc ∑ b ∈ P, u b = ∑ b ∈ P.filter (fun b => b ∈ Q), 1 / (b : ℝ) := by
          rw [Finset.sum_filter]
      _ ≤ ∑ b ∈ Q, 1 / (b : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a ha; exact (Finset.mem_filter.mp ha).2
          · intro a _ _; positivity
      _ ≤ μ₀ := hP
  have hU0 : 0 ≤ ∑ b ∈ P, u b := Finset.sum_nonneg fun b _ => hu0 b
  calc ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, F p₁ p₂ p₃
      = ∑ b ∈ P, ∑ c ∈ P, ∑ a ∈ P, F a b c := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ b ∈ P, ∑ c ∈ P, β * (u b * u c) :=
        Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc => inner b hb c hc
    _ = β * ((∑ b ∈ P, u b) * (∑ c ∈ P, u c)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
    _ ≤ β * (μ₀ * μ₀) := mul_le_mul_of_nonneg_left (mul_le_mul hU hU hU0 hμ) hβ
    _ = μ₀ ^ 2 * β := by ring

end Triples

open Finset

lemma ite_split3 (A B C X : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable X] (v : ℝ) :
    (if A ∧ B ∧ C then v else 0) = (if A ∧ B ∧ C ∧ X then v else 0) + (if A ∧ B ∧ C ∧ ¬ X then v else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hX : X <;> simp [hA, hB, hC, hX]

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos694_erdos_694_R1_H2_R1_H2_R1.H1 := by
  intro hK hR hBT hMt ε hε B hB1 hB2
  obtain ⟨y0, hy0⟩ := hK (ε / 10) (by positivity)
  obtain ⟨B0, K, hK0, hMert⟩ := hMt
  obtain ⟨Nb, hNb⟩ : ∃ Nb : ℕ, Nb = ⌈(B / 4 + 1) * 10⌉₊ := ⟨_, rfl⟩
  have hNb1 : B / 2 ≤ B / 4 - 1 + (Nb : ℝ) / 10 := by
    have := Nat.le_ceil ((B / 4 + 1) * 10); rw [← hNb] at this; linarith
  have hNb2 : B / 4 - 1 + (Nb : ℝ) / 10 ≤ B / 2 + 1 / 10 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (B / 4 + 1) * 10 by positivity)
    rw [← hNb] at this; linarith
  have hcellex := fun j : ℕ => hBT (ε / 10) (by positivity) (B / 4 - 1 + (j : ℝ) / 10)
    (B / 4 - 1 + (j : ℝ) / 10 + 1 / 10 + 1 + 1 / 100)
    (by have : (0 : ℝ) ≤ (j : ℝ) / 10 := by positivity
        linarith) (by linarith)
  choose Q0 hQ0 using hcellex
  obtain ⟨qc, hqc⟩ := hBT (1 / 100) (by norm_num) (B / 3 - 101 / 100) (B / 3) (by linarith)
    (by linarith)
  obtain ⟨Lmin, hLmin⟩ : ∃ Lmin : ℝ, Lmin = 1 + 20 / (B * ε) +
      40000 * (Nb : ℝ) * K * (1 + ε / 10) / (B / 4 - 1) + 1200 * K / B + 6000000 * B ^ 2 :=
    ⟨_, rfl⟩
  refine ⟨max (max 3 ⌈y0⌉₊) (max ((range Nb).sup Q0) (max qc ⌈Real.exp Lmin⌉₊)), fun q hq => ?_⟩
  simp only [max_le_iff] at hq
  obtain ⟨⟨hq3, hqy0⟩, hqQ, hqqc, hqexp⟩ := hq
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : (1 : ℝ) < q := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log q := ⟨_, rfl⟩
  have hLmin' : Lmin ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hq0]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hqexp)
  have hBε : 0 < B * ε := by positivity
  have hB4 : 0 < B / 4 - 1 := by linarith
  have t1 : 0 ≤ 20 / (B * ε) := by positivity
  have t2 : 0 ≤ 40000 * (Nb : ℝ) * K * (1 + ε / 10) / (B / 4 - 1) := by positivity
  have t3 : 0 ≤ 1200 * K / B := by positivity
  have t4 : 0 ≤ 6000000 * B ^ 2 := by positivity
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLB : 6000000 * B ^ 2 ≤ L := by linarith
  have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by
    have := Nat.totient_pos.mpr (by omega : 0 < q); exact_mod_cast this
  have hφq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hqinv : 1 / (q : ℝ) ≤ 1 / (Nat.totient q : ℝ) := one_div_le_one_div_of_le hφ hφq
  -- x, Lx
  have hlogx : Real.log ((q : ℝ) ^ B) = B * L := by rw [Real.log_rpow hq0, hLdef]
  obtain ⟨Lx, hLxdef⟩ : ∃ Lx, Lx = (Real.log ((q : ℝ) ^ B)) ^ 2 := ⟨_, rfl⟩
  have hLxBL : Lx = B ^ 2 * L ^ 2 := by rw [hLxdef, hlogx]; ring
  have hLx1 : 1 ≤ Lx := by
    have : 250 ≤ B * L := by nlinarith
    rw [hLxBL]; nlinarith
  have hq100 : (q : ℝ) ^ ((1 : ℝ) / 100) = Real.exp (L / 100) := by
    rw [Real.rpow_def_of_pos hq0, hLdef]; ring_nf
  have hLxq : Lx ≤ (q : ℝ) ^ ((1 : ℝ) / 100) := by
    rw [hq100, hLxBL]
    have h := Real.pow_div_factorial_le_exp (L / 100) (by positivity) 3
    have h6 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h6] at h
    have : B ^ 2 * L ^ 2 ≤ (L / 100) ^ 3 / 6 := by
      have hL2 : 0 ≤ L ^ 2 := by positivity
      nlinarith
    linarith
  have hqge1 : (1 : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 100) := Real.one_le_rpow hq1.le (by norm_num)
  have hLxq' : Lx ≤ q := by
    refine hLxq.trans ?_
    calc (q : ℝ) ^ ((1 : ℝ) / 100) ≤ (q : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq1.le (by norm_num)
      _ = q := Real.rpow_one _
  have hlogLx : Real.log Lx ≤ L / 100 := by
    have := Real.log_le_log (by linarith) hLxq
    rwa [hq100, Real.log_exp] at this
  have hqLx : (0 : ℝ) < q * Lx := by positivity
  -- the level at the bottom of the range
  have hDlo : (q : ℝ) ^ (B / 2 - 101 / 100) ≤ (q : ℝ) ^ (B / 2) / (q * Lx) := by
    rw [le_div_iff₀ hqLx]
    calc (q : ℝ) ^ (B / 2 - 101 / 100) * (q * Lx) ≤ (q : ℝ) ^ (B / 2 - 101 / 100) *
          (q * (q : ℝ) ^ ((1 : ℝ) / 100)) := by gcongr
      _ = (q : ℝ) ^ (B / 2) := by
          rw [← Real.rpow_one_add' hq0.le (by norm_num), ← Real.rpow_add hq0]
          congr 1; ring
  have hqpow : ∀ a b : ℝ, a ≤ b → (q : ℝ) ^ a ≤ (q : ℝ) ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hq1.le h
  have hDlo100 : (q : ℝ) ^ (100 : ℝ) ≤ (q : ℝ) ^ (B / 2) / (q * Lx) :=
    (hqpow _ _ (by linarith)).trans hDlo
  have hDloq : (q : ℝ) ≤ (q : ℝ) ^ (B / 2) / (q * Lx) := by
    refine le_trans ?_ hDlo100
    calc (q : ℝ) = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := hqpow _ _ (by norm_num)
  have hlogDlo : (B / 2 - 101 / 100) * L ≤ Real.log ((q : ℝ) ^ (B / 2) / (q * Lx)) := by
    have := Real.log_le_log (by positivity) hDlo
    rwa [Real.log_rpow hq0, ← hLdef] at this
  have hDlo1 : 1 < (q : ℝ) ^ (B / 2) / (q * Lx) := by linarith
  -- N
  obtain ⟨N, hNdef⟩ : ∃ N, N = ⌊(q : ℝ) ^ B⌋₊ := ⟨_, rfl⟩
  have hlogN : Real.log N ≤ B * L := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0]; simp; positivity
    have : (N : ℝ) ≤ (q : ℝ) ^ B := by rw [hNdef]; exact Nat.floor_le (by positivity)
    have := Real.log_le_log (by exact_mod_cast h0) this
    rwa [hlogx] at this
  have hlogN0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  ----------------------------------------------------------------
  -- the Rosser predicate
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℕ → Prop, P = fun y d => Squarefree d ∧
      (∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) < Real.sqrt y) ∧
      ∀ p : ℕ, p ∈ d.primeFactors → Even (d.primeFactors.filter (fun r : ℕ => p ≤ r)).card →
        ((∏ r ∈ d.primeFactors.filter (fun r : ℕ => p ≤ r), r : ℕ) : ℝ) * (p : ℝ) ^ 2 < y :=
    ⟨_, rfl⟩
  have hPmono : ∀ y y' : ℝ, ∀ d : ℕ, y ≤ y' → P y d → P y' d := by
    intro y y' d hyy h
    rw [hP] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, fun p hp => lt_of_lt_of_le (h2 p hp) (Real.sqrt_le_sqrt hyy),
      fun p hp he => lt_of_lt_of_le (h3 p hp he) hyy⟩
  have hPlt : ∀ y : ℝ, ∀ d : ℕ, 1 < y → P y d → 1 ≤ d ∧ (d : ℝ) < y := by
    intro y d hy h
    rw [hP] at h
    exact ⟨Nat.one_le_iff_ne_zero.mpr h.1.ne_zero, MainParts.rs_lt y hy d h.1 h.2.1 h.2.2⟩
  -- the main term
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (ε / 10) * q /
      ((Nat.totient q : ℝ) * Real.log ((q : ℝ) ^ (B / 2) / (q * Lx))) := ⟨_, rfl⟩
  have hlDlo0 : 0 < Real.log ((q : ℝ) ^ (B / 2) / (q * Lx)) := Real.log_pos hDlo1
  have hMT := MainTerm.main_term q N (by omega) ((q : ℝ) ^ (B / 2)) Lx c0 hLx1
    ((one_lt_div hqLx).mp hDlo1).le (by rw [hc0]; positivity) P hPmono hPlt (by
      intro n hn hnN
      have hy : (q : ℝ) ^ (B / 2) / (q * Lx) ≤ (n : ℝ) / (q * Lx) :=
        div_le_div_of_nonneg_right hn.le hqLx.le
      have hk := hy0 ((n : ℝ) / (q * Lx))
        (by have : y0 ≤ (q : ℝ) := (Nat.le_ceil y0).trans (by exact_mod_cast hqy0)
            linarith) q (by omega)
        (by have : ((q : ℝ) ^ (100 : ℕ)) = (q : ℝ) ^ (100 : ℝ) := by norm_cast
            rw [this]; linarith)
      have hlog : Real.log ((q : ℝ) ^ (B / 2) / (q * Lx)) ≤ Real.log ((n : ℝ) / (q * Lx)) :=
        Real.log_le_log (by linarith) hy
      have hc : -c0 ≤ -(ε / 10) * q / ((Nat.totient q : ℝ) * Real.log ((n : ℝ) / (q * Lx))) := by
        rw [hc0, neg_mul, neg_div, neg_le_neg_iff]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hlog hφ.le
      refine hc.trans (le_of_le_of_eq hk ?_)
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext d; simp only [Finset.mem_filter, hP])
  ----------------------------------------------------------------
  -- pointwise and summation
  obtain ⟨A, hA⟩ : ∃ A, A = (Iic N).filter (fun n : ℕ => (q : ℝ) ^ (B / 2) < n ∧ q ∣ n - 1) :=
    ⟨_, rfl⟩
  have hqcube : (q * Lx) ^ 3 < (q : ℝ) ^ (B / 2) := by
    calc (q * Lx) ^ 3 ≤ ((q : ℝ) ^ (1 + (1 : ℝ) / 100)) ^ 3 := by
          gcongr
          calc (q : ℝ) * Lx ≤ (q : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 100) := by gcongr
            _ = (q : ℝ) ^ (1 + (1 : ℝ) / 100) := by rw [Real.rpow_one_add' hq0.le (by norm_num)]
      _ = (q : ℝ) ^ (3 * (1 + (1 : ℝ) / 100)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; push_cast; ring_nf
      _ < (q : ℝ) ^ (B / 2) := Real.rpow_lt_rpow_of_exponent_lt hq1 (by linarith)
  have hpt : ∀ n ∈ A,
      (1 / (n : ℝ)) * (∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧
          (∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) < Real.sqrt ((n : ℝ) / (q * Lx))) ∧
          ∀ p : ℕ, p ∈ d.primeFactors → Even (d.primeFactors.filter (fun r : ℕ => p ≤ r)).card →
            ((∏ r ∈ d.primeFactors.filter (fun r : ℕ => p ≤ r), r : ℕ) : ℝ) * (p : ℝ) ^ 2 <
              (n : ℝ) / (q * Lx)), (ArithmeticFunction.moebius d : ℝ)) +
      (1 / (n : ℝ)) * (∑ p₁ ∈ n.primeFactors.filter
          (fun p : ℕ => (p : ℝ) < Real.sqrt ((n : ℝ) / (q * Lx))),
        ∑ p₂ ∈ n.primeFactors.filter
          (fun p : ℕ => p < p₁ ∧ (n : ℝ) / (q * Lx) ≤ (p₁ : ℝ) * (p : ℝ) ^ 3),
          (if ∀ r ∈ (n / (p₁ * p₂) : ℕ).primeFactors, p₂ ≤ r then (1 : ℝ) else 0)) -
      (1 / (n : ℝ)) * ((n.primeFactors.filter (fun p : ℕ =>
          Real.sqrt ((n : ℝ) / (q * Lx)) ≤ p ∧ p * p ≤ n ∧ (n / p).Prime)).card : ℝ) ≤
      (1 / (n : ℝ)) * (if n.Prime then (1 : ℝ) else 0) := by
    intro n hn
    rw [hA, mem_filter] at hn
    have hnq : (q : ℝ) ^ (B / 2) < n := hn.2.1
    have hn2 : 2 ≤ n := by
      have : (2 : ℝ) < n := lt_of_le_of_lt (by
        calc (2 : ℝ) ≤ q := by linarith
          _ = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := hqpow _ _ (by linarith)) hnq
      exact_mod_cast this.le
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hy : 0 < (n : ℝ) / (q * Lx) := by positivity
    have hz3 : (n : ℝ) < Real.sqrt ((n : ℝ) / (q * Lx)) ^ 3 := by
      have hbig : (q * Lx) ^ 3 < (n : ℝ) := hqcube.trans hnq
      have hs := Real.sq_sqrt hy.le
      have hs0 := Real.sqrt_nonneg ((n : ℝ) / (q * Lx))
      have key : (n : ℝ) ^ 2 < ((n : ℝ) / (q * Lx)) ^ 3 := by
        rw [div_pow, lt_div_iff₀ (by positivity)]
        have : (n : ℝ) ^ 2 * (q * Lx) ^ 3 < (n : ℝ) ^ 2 * n := mul_lt_mul_of_pos_left hbig (by positivity)
        nlinarith
      have : (n : ℝ) ^ 2 < (Real.sqrt ((n : ℝ) / (q * Lx)) ^ 3) ^ 2 := by
        rw [show (Real.sqrt ((n : ℝ) / (q * Lx)) ^ 3) ^ 2 = (Real.sqrt ((n : ℝ) / (q * Lx)) ^ 2) ^ 3 by ring,
          hs]
        exact key
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
    have h := Pointwise.pointwise hR n ((n : ℝ) / (q * Lx)) hn2 hy hz3
    have hn0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left h hn0
    rw [mul_sub, mul_add] at this
    exact this
  have hsum := sum_le_sum hpt
  rw [sum_sub_distrib, sum_add_distrib] at hsum
  -- primes
  have hPr : ∑ n ∈ A, (1 / (n : ℝ)) * (if n.Prime then (1 : ℝ) else 0) =
      ∑ p ∈ (Iic ⌊(q : ℝ) ^ B⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 2) < p ∧ q ∣ p - 1), (1 / p : ℝ) := by
    rw [← hNdef, show (Iic N).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 2) < p ∧ q ∣ p - 1) =
      A.filter (fun p : ℕ => p.Prime) by rw [hA, filter_filter]; congr 1; ext p; tauto, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  -- the triple terms
  have hS2 := Triples.s2_lower q B Lx (by omega) hB1 hLx1
  rw [← hNdef, ← hA] at hS2
  -- the Buchstab pairs
  have hpairs := Pairs.pairs q B Lx (by omega) (by linarith) hLx1 hLxq'
  rw [← hNdef, ← hA] at hpairs
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 2 * K / ((B / 4 - 1) * L) := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hgrid := Grid.grid B (ε / 10) η (2 / (Nat.totient q : ℝ)) hB1 (by positivity) hη0
    (by positivity) Nb hNb1 hNb2
    ((Iic N).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 4 - 1) < p ∧ (p : ℝ) ≤ (q : ℝ) ^ (B / 2)))
    (fun p : ℕ => Real.log p / L) (fun p : ℕ => 1 / (p : ℝ))
    (fun p : ℕ => ∑ m ∈ (Iic N).filter (fun m : ℕ => m.Prime ∧ p ≤ m ∧
        (m : ℝ) ≤ p * q * Lx ∧ q ∣ p * m - 1), (1 / (m : ℝ)))
    (fun p => by positivity) (fun p => sum_nonneg fun m _ => by positivity)
    (by
      intro p hp
      rw [mem_filter] at hp
      obtain ⟨-, hpp, h1, h2⟩ := hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      constructor
      · rw [lt_div_iff₀ hL0]
        have := Real.log_lt_log (by positivity) h1
        rwa [Real.log_rpow hq0, ← hLdef] at this
      · rw [div_le_iff₀ hL0]
        have := Real.log_le_log hp0 h2
        rwa [Real.log_rpow hq0, ← hLdef] at this)
    (by
      intro j hj p hp h1 h2
      rw [mem_filter] at hp
      obtain ⟨-, hpp, -, -⟩ := hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hp1 : (q : ℝ) ^ (B / 4 - 1 + (j : ℝ) / 10) < p := by
        rw [lt_div_iff₀ hL0] at h1
        rw [← Real.exp_log hp0, Real.rpow_def_of_pos hq0, Real.exp_lt_exp, ← hLdef]; linarith
      have hp2 : (p : ℝ) ≤ (q : ℝ) ^ (B / 4 - 1 + (j : ℝ) / 10 + 1 / 10) := by
        rw [div_le_iff₀ hL0] at h2
        rw [← Real.exp_log hp0, Real.rpow_def_of_pos hq0, Real.exp_le_exp, ← hLdef]; linarith
      have hQj : Q0 j ≤ q := le_trans (le_sup (f := Q0) (mem_range.mpr hj)) hqQ
      have hw := Blocks.W_le q p N (B / 4 - 1 + (j : ℝ) / 10) Lx _ (by omega) (by linarith) hLxq
        hp1 hp2 (by
          apply mul_nonneg (by positivity)
          apply add_nonneg _ (by positivity)
          apply Real.log_nonneg
          rw [le_div_iff₀ (by have : (0 : ℝ) ≤ (j : ℝ) / 10 := by positivity
                              linarith)]
          linarith) (fun b hb => hQ0 j q b hQj hb)
      refine le_of_le_of_eq hw ?_
      congr 3; ring)
    (by
      intro j hj
      have hj0 : (0 : ℝ) ≤ (j : ℝ) / 10 := by positivity
      have ha1 : 1 ≤ B / 4 - 1 + (j : ℝ) / 10 := by linarith
      have hm := Blocks.mert_block B0 K hK0 hMert q (B / 4 - 1 + (j : ℝ) / 10)
        (B / 4 - 1 + ((j : ℝ) + 1) / 10) (by omega) ha1 (by linarith)
      have hsub : ∑ p ∈ ((Iic N).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 4 - 1) < p ∧
            (p : ℝ) ≤ (q : ℝ) ^ (B / 2))).filter (fun p : ℕ => B / 4 - 1 + (j : ℝ) / 10 <
              Real.log p / L ∧ Real.log p / L ≤ B / 4 - 1 + ((j : ℝ) + 1) / 10), 1 / (p : ℝ) ≤
          ∑ p ∈ (Iic ⌊(q : ℝ) ^ (B / 4 - 1 + ((j : ℝ) + 1) / 10)⌋₊).filter
            (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 4 - 1 + (j : ℝ) / 10) < p), (1 / (p : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [mem_filter, mem_Iic] at hp ⊢
          obtain ⟨⟨-, hpp, -, -⟩, h1, h2⟩ := hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
          refine ⟨Nat.le_floor ?_, hpp, ?_⟩
          · rw [div_le_iff₀ hL0] at h2
            rw [← Real.exp_log hp0, Real.rpow_def_of_pos hq0, Real.exp_le_exp, ← hLdef]; linarith
          · rw [lt_div_iff₀ hL0] at h1
            rw [← Real.exp_log hp0, Real.rpow_def_of_pos hq0, Real.exp_lt_exp, ← hLdef]; linarith
        · intros; positivity
      refine hsub.trans (hm.trans ?_)
      rw [← hLdef]
      have : 2 * K / ((B / 4 - 1 + (j : ℝ) / 10) * L) ≤ η := by
        rw [hη]; apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) hL0.le
      linarith)
  -- the corner
  have hμ := Blocks.mert_block B0 K hK0 hMert q (B / 6) (B / 6 + 101 / 100) (by omega)
    (by linarith) (by linarith)
  have hcorner := Triples.corner q B Lx (2 / (Nat.totient q : ℝ) *
      (Real.log ((B / 3 - 1) / (B / 3 - 101 / 100 - 1)) + 1 / 100))
    (Real.log ((B / 6 + 101 / 100) / (B / 6)) + 2 * K / (B / 6 * Real.log q))
    (by omega) hB1 hLx1 hLxq (by
      apply mul_nonneg (by positivity); apply add_nonneg _ (by norm_num)
      apply Real.log_nonneg; rw [le_div_iff₀ (by linarith)]; linarith)
    (by apply add_nonneg _ (by positivity); apply Real.log_nonneg
        rw [le_div_iff₀ (by linarith)]; linarith)
    (fun b hb => by
      have := hqc q b hqqc hb
      convert this using 3) hμ
  -- split the target triple sum
  have hsplit : (∑ p₁ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
      ∑ p₂ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
      ∑ p₃ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
        if p₂ < p₁ ∧ p₂ < p₃ ∧ q ∣ p₁ * p₂ * p₃ - 1 then (1 / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) else 0) =
      (∑ p₁ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
        ∑ p₂ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
        ∑ p₃ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
          if p₂ < p₁ ∧ p₂ < p₃ ∧ q ∣ p₁ * p₂ * p₃ - 1 ∧
              (p₁ : ℝ) < Real.sqrt (((p₁ * p₂ * p₃ : ℕ) : ℝ) / (q * Lx))
          then (1 / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) else 0) +
      (∑ p₁ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
        ∑ p₂ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
        ∑ p₃ ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q),
          if p₂ < p₁ ∧ p₂ < p₃ ∧ q ∣ p₁ * p₂ * p₃ - 1 ∧
              ¬ (p₁ : ℝ) < Real.sqrt (((p₁ * p₂ * p₃ : ℕ) : ℝ) / (q * Lx))
          then (1 / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) else 0) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]; refine sum_congr rfl fun b _ => ?_
    rw [← sum_add_distrib]; refine sum_congr rfl fun c _ => ?_
    convert ite_split3 (b < a) (b < c) (q ∣ a * b * c - 1)
      ((a : ℝ) < Real.sqrt (((a * b * c : ℕ) : ℝ) / (q * Lx))) (1 / ((a * b * c : ℕ) : ℝ))
  -- numerics
  have hgn := MainParts.grid_num B hB1 hB2
  have hφinv : 0 < 1 / (Nat.totient q : ℝ) := by positivity
  -- (a) main term loss
  have ha : c0 / q * (1 + Real.log N) ≤ (ε / 2) * (1 / (Nat.totient q : ℝ)) := by
    rw [hc0]
    have h5 : 1 + Real.log N ≤ 5 * Real.log ((q : ℝ) ^ (B / 2) / (q * Lx)) := by nlinarith
    have e : (ε / 10) * q / ((Nat.totient q : ℝ) * Real.log ((q : ℝ) ^ (B / 2) / (q * Lx))) / q *
        (1 + Real.log N) = (ε / 10) * (1 / (Nat.totient q : ℝ)) *
          ((1 + Real.log N) / Real.log ((q : ℝ) ^ (B / 2) / (q * Lx))) := by
      field_simp
    rw [e]
    have : (1 + Real.log N) / Real.log ((q : ℝ) ^ (B / 2) / (q * Lx)) ≤ 5 := by
      rw [div_le_iff₀ hlDlo0]; linarith
    have hε10 : 0 ≤ (ε / 10) * (1 / (Nat.totient q : ℝ)) := by positivity
    nlinarith
  -- (b) remainder
  have hb : (1 + Real.log N) / (q * Lx) ≤ (ε / 10) * (1 / (Nat.totient q : ℝ)) := by
    have h1 : (1 + Real.log N) / Lx ≤ ε / 10 := by
      rw [div_le_iff₀ (by linarith), hLxBL]
      have hBL : 20 / (B * ε) ≤ L := by linarith
      rw [div_le_iff₀ hBε] at hBL
      nlinarith
    calc (1 + Real.log N) / (q * Lx) = (1 + Real.log N) / Lx * (1 / q) := by field_simp
      _ ≤ (ε / 10) * (1 / (Nat.totient q : ℝ)) :=
          mul_le_mul h1 hqinv (by positivity) (by positivity)
  -- (c) corner
  have hc : (Real.log ((B / 6 + 101 / 100) / (B / 6)) + 2 * K / (B / 6 * Real.log q)) ^ 2 *
      (2 / (Nat.totient q : ℝ) * (Real.log ((B / 3 - 1) / (B / 3 - 101 / 100 - 1)) + 1 / 100)) ≤
      2 / (Nat.totient q : ℝ) * (1 / 10000) := by
    have l1 : Real.log ((B / 6 + 101 / 100) / (B / 6)) ≤ 1 / 40 := by
      have := Real.log_le_sub_one_of_pos (show 0 < (B / 6 + 101 / 100) / (B / 6) by positivity)
      have e : (B / 6 + 101 / 100) / (B / 6) - 1 = (606 / 100) / B := by field_simp; ring
      have : (606 / 100) / B ≤ 1 / 40 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have l1' : 0 ≤ Real.log ((B / 6 + 101 / 100) / (B / 6)) := by
      apply Real.log_nonneg; rw [le_div_iff₀ (by linarith)]; linarith
    have l2 : 2 * K / (B / 6 * Real.log q) ≤ 1 / 100 := by
      rw [← hLdef, div_le_iff₀ (by positivity)]
      have : 1200 * K / B ≤ L := by linarith
      rw [div_le_iff₀ (by linarith)] at this; nlinarith
    have l2' : 0 ≤ 2 * K / (B / 6 * Real.log q) := by rw [← hLdef]; positivity
    have l3 : Real.log ((B / 3 - 1) / (B / 3 - 101 / 100 - 1)) ≤ 1 / 50 := by
      have := Real.log_le_sub_one_of_pos (show 0 < (B / 3 - 1) / (B / 3 - 101 / 100 - 1) by
        apply div_pos <;> linarith)
      have hne1 : B / 3 - 101 / 100 - 1 ≠ 0 := by intro h; linarith
      have hne2 : B / 3 - 201 / 100 ≠ 0 := by intro h; linarith
      have e : (B / 3 - 1) / (B / 3 - 101 / 100 - 1) - 1 = (101 / 100) / (B / 3 - 201 / 100) := by
        rw [div_sub_one hne1, div_eq_div_iff hne1 hne2]; ring
      have : (101 / 100) / (B / 3 - 201 / 100) ≤ 1 / 50 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have l3' : 0 ≤ Real.log ((B / 3 - 1) / (B / 3 - 101 / 100 - 1)) := by
      apply Real.log_nonneg; rw [le_div_iff₀ (by linarith)]; linarith
    have hm : (Real.log ((B / 6 + 101 / 100) / (B / 6)) + 2 * K / (B / 6 * Real.log q)) ^ 2 ≤
        (1 / 25) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity); linarith
    have hβ : Real.log ((B / 3 - 1) / (B / 3 - 101 / 100 - 1)) + 1 / 100 ≤ 3 / 100 := by linarith
    have h2φ : 0 ≤ 2 / (Nat.totient q : ℝ) := by positivity
    calc _ ≤ (1 / 25) ^ 2 * (2 / (Nat.totient q : ℝ) * (3 / 100)) := by
          apply mul_le_mul hm _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hβ h2φ
      _ ≤ _ := by nlinarith
  -- (d) grid extras
  have hd1 : ε / 10 * ((Nb : ℝ) / 10 / (B / 4 - 1)) ≤ ε / 5 := by
    have : (Nb : ℝ) / 10 / (B / 4 - 1) ≤ 2 := by rw [div_le_iff₀ hB4]; linarith
    nlinarith
  have hd2 : (Nb : ℝ) * η * (1 + ε / 10) ≤ 1 / 20000 := by
    rw [hη]
    have h := (show 40000 * (Nb : ℝ) * K * (1 + ε / 10) / (B / 4 - 1) ≤ L by linarith)
    rw [div_le_iff₀ hB4] at h
    rw [show (Nb : ℝ) * (2 * K / ((B / 4 - 1) * L)) * (1 + ε / 10) =
      (2 * ((Nb : ℝ) * K * (1 + ε / 10))) / ((B / 4 - 1) * L) by ring]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  -- final
  rw [hsplit, ← hPr]
  have hG : 2 / (Nat.totient q : ℝ) * ((111 / 100) * (1 / (B / 4 - 21 / 10) - 1 / (B / 2 - 1)) +
        ε / 10 * ((Nb : ℝ) / 10 / (B / 4 - 1)) + (Nb : ℝ) * η * (1 + ε / 10)) ≤
      2 / (Nat.totient q : ℝ) * (Real.log 2 * Real.log (1 / (1 - 4 / B)) / (1 - 2 / B) - 1 / 4000 +
        ε / 5 + 1 / 20000) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  have hfin : (ε / 2) * (1 / (Nat.totient q : ℝ)) + (ε / 10) * (1 / (Nat.totient q : ℝ)) +
      2 / (Nat.totient q : ℝ) * (1 / 10000) +
      2 / (Nat.totient q : ℝ) * (Real.log 2 * Real.log (1 / (1 - 4 / B)) / (1 - 2 / B) - 1 / 4000 +
        ε / 5 + 1 / 20000) ≤
      2 / (Nat.totient q : ℝ) * (Real.log 2 * Real.log (1 / (1 - 4 / B)) / (1 - 2 / B) + ε) := by
    have e1 : ∀ c : ℝ, 2 / (Nat.totient q : ℝ) * c = (1 / (Nat.totient q : ℝ)) * (2 * c) := by
      intro c; ring
    rw [e1, e1, e1]
    nlinarith
  have hMT' : -(c0 / q) * (1 + Real.log N) - (1 + Real.log N) / (q * Lx) ≤
      ∑ n ∈ A, (1 / (n : ℝ)) * (∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧
          (∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) < Real.sqrt ((n : ℝ) / (q * Lx))) ∧
          ∀ p : ℕ, p ∈ d.primeFactors → Even (d.primeFactors.filter (fun r : ℕ => p ≤ r)).card →
            ((∏ r ∈ d.primeFactors.filter (fun r : ℕ => p ≤ r), r : ℕ) : ℝ) * (p : ℝ) ^ 2 <
              (n : ℝ) / (q * Lx)), (ArithmeticFunction.moebius d : ℝ)) := by
    rw [hA]; convert hMT using 4; subst hP; ext d; simp only [Finset.mem_filter]
  have hneg : -(c0 / q) * (1 + Real.log N) = -(c0 / q * (1 + Real.log N)) := by ring
  rw [hneg] at hMT'
  linarith [hgrid, hpairs, hcorner, hS2, hsum, hMT', hG, hfin, ha, hb, hc, hd1, hd2]

end OMA.R_Erdos694_erdos_694_R1_H2_R1_H2_R1_H1_R1
