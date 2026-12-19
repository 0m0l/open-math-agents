import OMAReductions.R_Erdos78_erdos_78_R1_H1_R1

/-!
# Bit-Length Disperser Reduction and Integer Threshold Normalization for `Erdos78.erdos_78.R1.H1.R1.H1`

Unconditionally proves:
1. For any binary bit-length oracle `b : ℕ × ℕ × ℕ → Bool`, setting
   `a (s, u, v) = b (Nat.log2 s.length, u, v)` yields
   `explicitGraph a (2 ^ j) = SimpleGraph.fromRel (fun (u v : Fin (2 ^ j)) => b (j, u, v))`
   for every `j : ℕ` (via `Nat.log2_two_pow`), eliminating the unary `List.replicate (2 ^ j) true`
   encoding completely.
2. For any positive natural constant `C : ℕ`, `⌈(C : ℝ) * (j : ℝ)⌉₊ = C * j`, eliminating real
   constants and ceilings from the Ramsey threshold.

Splits `Erdos78.erdos_78.R1.H1.R1.H1` cleanly into:
- `H1` (provable complexity bridge): pre-composing any polynomial-time oracle `b : ℕ × ℕ × ℕ → Bool`
  with `(s, u, v) ↦ (Nat.log2 s.length, u, v)` preserves `IsPolyTime`;
- `H2` (strongly explicit bit-length Ramsey graph / two-source disperser): existence of a positive
  integer `C` and a polynomial-time oracle `b : ℕ × ℕ × ℕ → Bool` whose induced graph on
  `Fin (2 ^ j)` has no clique or independent set of size `C * j` for all sufficiently large `j`.
-/

namespace OMA.R_Erdos78_erdos_78_R1_H1_R1_H1_R1

open Filter ComplexityTheory Erdos78

/-- Complexity bridge: pre-composing a polynomial-time oracle `b : ℕ × ℕ × ℕ → Bool` with
`Nat.log2` on the unary input list length preserves polynomial-time computability. -/
def H1 : Prop :=
  ∀ b : ℕ × ℕ × ℕ → Bool, IsPolyTime b →
    IsPolyTime (fun x : List Bool × ℕ × ℕ => b (Nat.log2 x.1.length, x.2.1, x.2.2))

/-- Strongly explicit bit-length Ramsey graph with integer threshold `C * j` on `Fin (2 ^ j)`. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∃ b : ℕ × ℕ × ℕ → Bool, IsPolyTime b ∧
    ∀ᶠ j : ℕ in atTop,
      NoHomogeneousSet
        (SimpleGraph.fromRel (fun (u v : Fin (2 ^ j)) => b (j, (u : ℕ), (v : ℕ))))
        (C * j)

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_R1_H1_R1.H1 := by
  rintro hpoly ⟨C, hC, b, hb, hev⟩
  let a : List Bool × ℕ × ℕ → Bool := fun x => b (Nat.log2 x.1.length, x.2.1, x.2.2)
  refine ⟨(C : ℝ), by exact_mod_cast hC, a, hpoly b hb, ?_⟩
  filter_upwards [hev] with j hj
  have hgraph : explicitGraph a (2 ^ j) =
      SimpleGraph.fromRel (fun (u v : Fin (2 ^ j)) => b (j, (u : ℕ), (v : ℕ))) := by
    unfold explicitGraph
    congr 1
    funext u v
    dsimp only [a]
    rw [List.length_replicate, Nat.log2_two_pow]
  have hceil : ⌈(C : ℝ) * (j : ℝ)⌉₊ = C * j := by
    rw [← Nat.cast_mul, Nat.ceil_natCast]
  rw [hgraph, hceil]
  exact hj

end OMA.R_Erdos78_erdos_78_R1_H1_R1_H1_R1
