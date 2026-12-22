import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1
import Mathlib

/-!
# The endpoint-mean transport, split into its two analytic bounds

For a Sidon set `A ⊆ ℕ` of positive integers, every positive difference `i` has at most one
representation `i = y - x` with `x, y ∈ A`. The canonical code `b i` is `x + 1` for that unique
lower endpoint, and `0` when `i` is not a difference. The parent step asks for such a code
together with two-sided bounds `N ≤ m * S(N)` and `S(N) ≤ M * N` for the endpoint mean
`S(N) = ∑_{i ≤ N} ⌊√⌊N / b i⌋⌋`.

`main` builds the canonical code. Its uniqueness is exactly the Sidon property:
`x + (z + i) = z + (x + i)` forces `x = z` when `i > 0`. The code then exists and
satisfies the exact endpoint characterisation. Any code with that characterisation is the
canonical one on positive arguments, so the two bounds can be stated for every such code.

* `H1` (upper bound): only the *upper* dyadic profile bound `c_j ^ 2 * j ≤ C * 2 ^ j` is
  assumed; the lower bound is dropped. Pairs whose lower endpoint is at least `N` contribute
  zero, so `S(N)` is at most `c(2N)` times `∑_{x ∈ A, x < N} √(N / (x + 1))`. The profile
  bound makes the dyadic sum `∑_k c_k 2^{-k/2}` of order `√(C log N)`, which gives
  `S(N) = O(C N)`.
* `H2` (lower bound): with both profile bounds, a positive proportion of `A ∩ [1, 2^n]` lies in
  `(2^{n-t}, 2^n]` for a fixed gap `t ≈ log₂ (8 d C)`. Pairing these top elements with every
  smaller element, weighted by `√(2^n / x)`, gives `S(N) ≫ N / (d t)`.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1_H1_R1

/-- Upper bound for the endpoint mean of any exact difference code of a Sidon set with
eventually bounded dyadic profile (no lower profile bound is assumed). -/
def H1 : Prop :=
  ∀ (A : Set ℕ), (∀ a ∈ A, 1 ≤ a) → IsSidon A → ∀ C J : ℕ,
    (∀ j ≥ J, (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ C * 2 ^ j) →
    ∀ b : ℕ → ℕ, (∀ i, 0 < i → ∀ x, b i = x + 1 ↔ x ∈ A ∧ x + i ∈ A) →
    ∃ M U : ℕ, ∀ N ≥ U, ∑ i ∈ Finset.Icc 1 N, Nat.sqrt (N / b i) ≤ M * N

/-- Lower bound for the endpoint mean of any exact difference code of a Sidon set whose
dyadic profile is eventually bounded above and below. -/
def H2 : Prop :=
  ∀ (A : Set ℕ), (∀ a ∈ A, 1 ≤ a) → IsSidon A → ∀ d C J : ℕ,
    (∀ j ≥ J, 2 ^ j < d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j) →
    (∀ j ≥ J, (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ C * 2 ^ j) →
    ∀ b : ℕ → ℕ, (∀ i, 0 < i → ∀ x, b i = x + 1 ↔ x ∈ A ∧ x + i ∈ A) →
    ∃ m U : ℕ, ∀ N ≥ U, N ≤ m * ∑ i ∈ Finset.Icc 1 N, Nat.sqrt (N / b i)

/-- In a Sidon set a positive difference has at most one lower endpoint. -/
theorem lower_endpoint_unique {A : Set ℕ} (hA : IsSidon A) {i x z : ℕ} (hi : 0 < i)
    (hx : x ∈ A) (hxi : x + i ∈ A) (hz : z ∈ A) (hzi : z + i ∈ A) : x = z := by
  have key := hA x hx z hz (z + i) hzi (x + i) hxi (by omega)
  rcases key with ⟨k1, _⟩ | ⟨k1, _⟩
  · exact k1
  · omega

/-- The canonical exact difference code of a Sidon set. -/
theorem exists_code {A : Set ℕ} (hA : IsSidon A) :
    ∃ b : ℕ → ℕ, ∀ i, 0 < i → ∀ x, b i = x + 1 ↔ x ∈ A ∧ x + i ∈ A := by
  classical
  refine ⟨fun i => if h : ∃ x, x ∈ A ∧ x + i ∈ A then h.choose + 1 else 0, ?_⟩
  intro i hi x
  beta_reduce
  by_cases h : ∃ x, x ∈ A ∧ x + i ∈ A
  · rw [dif_pos h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    constructor
    · intro hx
      have hxe : h.choose = x := by omega
      rw [← hxe]
      exact ⟨h1, h2⟩
    · rintro ⟨hxA, hxiA⟩
      have := lower_endpoint_unique hA hi h1 h2 hxA hxiA
      omega
  · rw [dif_neg h]
    constructor
    · intro hx
      omega
    · intro hx
      exact absurd ⟨x, hx⟩ h

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1.H1 := by
  intro hup hlow A hpos hsid d C J hlo hhi
  obtain ⟨b, hb⟩ := exists_code hsid
  obtain ⟨M, U₁, hM⟩ := hup A hpos hsid C J hhi b hb
  obtain ⟨m, U₂, hm⟩ := hlow A hpos hsid d C J hlo hhi b hb
  refine ⟨b, m, M, max U₁ U₂, hb, ?_⟩
  intro N hN
  exact ⟨hm N (le_of_max_le_right hN), hM N (le_of_max_le_left hN)⟩

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1_H1_R1
