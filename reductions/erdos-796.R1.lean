import OMAStatements.S_erdos_796
import Mathlib

/-!
# Reduction `erdos-796.R1`: Structural, Variational, and Baseline Decomposition for Erdős Problem 796

Following R. Gajjala (2026), *On Erdős's Multiplicative Representation Problem*
(initial proofs by OpenAI GPT 5.6 Sol; refining Erdős 1964 and Tang 2026),
this reduction decomposes `OMA.S_erdos_796.main` into four independent,
self-contained hypotheses:

- `H1`: Structural reduction `g_3(n) = G(n) + o(n / log n)`, where `G(n)` is
  the finite compatible-cofactor optimization value over large-prime buckets
  `N_j(n) = #{√n < q ≤ n prime : ⌊n / q⌋ = j}`.
- `H2`: Assuming the Prime Number Theorem, the normalized excess `(G(n) - B(n)) / (n / log n)`
  converges to a finite variational constant `Γ`, where `B(n) = ∑_j N_j(n) (1 + π(j))`.
- `H3`: Assuming the Prime Number Theorem, the prime-and-semiprime baseline
  `B(n)` satisfies `(B(n) - (log log n / log n) * n) / (n / log n) → 1 + M`
  for the Meissel–Mertens constant `M`.
- `H4`: The Prime Number Theorem `π(n) / (n / log n) → 1`.

Combining `H1`, `H2`, `H3`, and `H4` yields `c = 1 + M + Γ` and
`g_3(n) = (log log n / log n) * n + (c + o(1)) * (n / log n)`.
-/

namespace OMA.R_erdos_796_R1

open Filter OMA.S_erdos_796
open scoped Topology

/-- Structural reduction: `g_3(n) = G(n) + o(n / log n)` where `G(n)` is the maximum of
`∑_{j=1}^n N_j(n) |U_j|` over compatible cofactor families `U_j ⊆ [1, j]`. -/
def H1 : Prop :=
  let compatible : (ℕ → Finset ℕ) → Prop := fun U =>
    (∀ j, U j ⊆ Finset.Icc 1 j) ∧
      ∀ i j m, ((U i ×ˢ U j).filter fun p => p.1 * p.2 = m).card ≤ 2
  let N_j : ℕ → ℕ → ℕ := fun n j =>
    ((Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j).card
  let G : ℕ → ℕ := fun n =>
    sSup {s : ℕ | ∃ U : ℕ → Finset ℕ, compatible U ∧
      s = ∑ j ∈ Finset.Icc 1 n, N_j n j * (U j).card}
  Tendsto (fun n : ℕ => ((g 3 n : ℝ) - (G n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)))
    atTop (𝓝 0)

/-- Cofactor variational limit: conditional on the Prime Number Theorem,
`(G(n) - B(n)) / (n / log n)` converges to a finite constant `Γ`. -/
def H2 : Prop :=
  let compatible : (ℕ → Finset ℕ) → Prop := fun U =>
    (∀ j, U j ⊆ Finset.Icc 1 j) ∧
      ∀ i j m, ((U i ×ˢ U j).filter fun p => p.1 * p.2 = m).card ≤ 2
  let N_j : ℕ → ℕ → ℕ := fun n j =>
    ((Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j).card
  let G : ℕ → ℕ := fun n =>
    sSup {s : ℕ | ∃ U : ℕ → Finset ℕ, compatible U ∧
      s = ∑ j ∈ Finset.Icc 1 n, N_j n j * (U j).card}
  let B : ℕ → ℕ := fun n =>
    ∑ j ∈ Finset.Icc 1 n, N_j n j * (1 + Nat.primeCounting j)
  Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1) →
    ∃ Γ : ℝ, Tendsto (fun n : ℕ => ((G n : ℝ) - (B n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 Γ)

/-- Prime-and-semiprime baseline: conditional on the Prime Number Theorem,
`(B(n) - (log log n / log n) * n) / (n / log n) → 1 + M`. -/
def H3 : Prop :=
  let N_j : ℕ → ℕ → ℕ := fun n j =>
    ((Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j).card
  let B : ℕ → ℕ := fun n =>
    ∑ j ∈ Finset.Icc 1 n, N_j n j * (1 + Nat.primeCounting j)
  Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1) →
    ∃ M : ℝ, Tendsto (fun n : ℕ =>
        ((B n : ℝ) - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * (n : ℝ)) /
          ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (1 + M))

/-- The Prime Number Theorem: `π(n) / (n / log n) → 1`. -/
def H4 : Prop :=
  Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_erdos_796.main := by
  intro h1 h2 h3 h4
  obtain ⟨Γ, hΓ⟩ := h2 h4
  obtain ⟨M, hM⟩ := h3 h4
  let c : ℝ := 1 + M + Γ
  let ε : ℕ → ℝ := fun n =>
    ((g 3 n : ℝ) - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * (n : ℝ)) /
      ((n : ℝ) / Real.log (n : ℝ)) - c
  refine ⟨c, ε, ?_, ?_⟩
  · have hsum :
        Tendsto (fun n : ℕ =>
            (((g 3 n : ℝ) -
                ((sSup {s : ℕ | ∃ U : ℕ → Finset ℕ,
                    ((∀ j, U j ⊆ Finset.Icc 1 j) ∧
                      ∀ i j m, ((U i ×ˢ U j).filter fun p => p.1 * p.2 = m).card ≤ 2) ∧
                    s = ∑ j ∈ Finset.Icc 1 n,
                      ((Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j).card *
                        (U j).card} : ℕ) : ℝ)) / ((n : ℝ) / Real.log (n : ℝ))) +
            ((((sSup {s : ℕ | ∃ U : ℕ → Finset ℕ,
                    ((∀ j, U j ⊆ Finset.Icc 1 j) ∧
                      ∀ i j m, ((U i ×ˢ U j).filter fun p => p.1 * p.2 = m).card ≤ 2) ∧
                    s = ∑ j ∈ Finset.Icc 1 n,
                      ((Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j).card *
                        (U j).card} : ℕ) : ℝ) -
                ((∑ j ∈ Finset.Icc 1 n,
                    ((Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j).card *
                      (1 + Nat.primeCounting j) : ℕ) : ℝ)) / ((n : ℝ) / Real.log (n : ℝ))) +
            ((((∑ j ∈ Finset.Icc 1 n,
                    ((Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j).card *
                      (1 + Nat.primeCounting j) : ℕ) : ℝ) -
                Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * (n : ℝ)) /
              ((n : ℝ) / Real.log (n : ℝ))))
          atTop (𝓝 (0 + Γ + (1 + M))) :=
      (h1.add hΓ).add hM
    have hlim : Tendsto (fun n : ℕ =>
        ((g 3 n : ℝ) - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) * (n : ℝ)) /
          ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 c) := by
      have heq : 0 + Γ + (1 + M) = c := by dsimp [c]; ring
      rw [heq] at hsum
      refine hsum.congr fun n => ?_
      ring
    simpa [ε, sub_self] using hlim.sub (tendsto_const_nhds (x := c))
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hden : ((n : ℝ) / Real.log (n : ℝ)) ≠ 0 :=
      div_ne_zero hn_pos.ne' hlog_pos.ne'
    dsimp [ε]
    field_simp [hden]
    ring

end OMA.R_erdos_796_R1
