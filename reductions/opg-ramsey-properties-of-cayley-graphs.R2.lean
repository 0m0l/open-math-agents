import OMAStatements.S_opg_ramsey_properties_of_cayley_graphs

/-!
# Alon's Ramsey Cayley graph conjecture: known cases and residual core

The target asks for a single real constant `c` such that every finite abelian group `G` with
`|G| >= 2` has a symmetric `S` whose Cayley graph has clique and independence numbers at most
`c * log |G|`.

The four hypotheses below split the groups according to known results in the literature,
leaving the genuinely exceptional class in `H4`:

* `H1`: cyclic groups.  This is Green's theorem (Green, *Counting sets with small sumset, and
  the clique number of random Cayley graphs*, Combin. Probab. Comput. 2005; see also
  arXiv:math/0304183).  The complement of a uniform random symmetric Cayley graph is again a
  uniform random symmetric Cayley graph, so both clique and independence bounds hold with a
  uniform constant.
* `H2`: elementary abelian `p`-groups for primes `p >= 5`, written additively as finite
  abelian groups of exponent `p`.  This is Theorem 1.12 of Conlon--Fox--Pham--Yepremyan
  (arXiv:2412.21194), which gives a Cayley graph with clique and independence numbers at most
  `(2 + o(1)) log_2 N`, hence with an absolute uniform constant.
* `H3`: finite abelian groups of order `N` whose largest divisor of the form `2^a 3^b` is at
  most `(log N)^(1/1000)`, stated in the integer form `(2^a 3^b)^1000 <= log N`.  This is
  Theorem 1.10 of Conlon--Fox--Pham--Yepremyan (arXiv:2412.21194); the integer form is the
  same condition (or stronger if their logarithm has base 2), so the theorem applies.
* `H4`: the residual class: groups with `|G| > 100` that are neither cyclic nor elementary
  abelian of characteristic `p >= 5`, and whose largest `2^a 3^b` divisor is larger than
  `(log |G|)^(1/1000)`.  This is strictly smaller than the target class: it excludes all
  cyclic groups, all elementary abelian groups of characteristic at least 5, and all orders
  with a small `2^a 3^b` part, which include the density-one family of Corollary 1.11 of
  arXiv:2412.21194.

All groups of order at most `100` are proved outright in this file: taking `S = G \ {0}`
makes the Cayley graph complete, so its clique number is at most `|G|` and its independence
number is at most `1`; the bound `|G| <= 1000 * log |G|` follows from `log |G| >= log 2 > 1/2`.
-/

-- Credit: @MBimrose

namespace OMA.R_opg_ramsey_properties_of_cayley_graphs_R2

open scoped Classical
open OMA.S_opg_ramsey_properties_of_cayley_graphs

/-- Monotonicity of a Ramsey bound in the constant. -/
private lemma good_mono {G : Type} [AddCommGroup G] [Fintype G] {c c' : ℝ}
    (hcard : 2 ≤ Fintype.card G) (hle : c ≤ c')
    (h : ∃ S : Set G, (∀ s ∈ S, -s ∈ S) ∧
      (∀ t : Finset G, (cayley S).IsClique (t : Set G) →
        (t.card : ℝ) ≤ c * Real.log (Fintype.card G)) ∧
      (∀ t : Finset G, (cayley S).IsIndepSet (t : Set G) →
        (t.card : ℝ) ≤ c * Real.log (Fintype.card G))) :
    ∃ S : Set G, (∀ s ∈ S, -s ∈ S) ∧
      (∀ t : Finset G, (cayley S).IsClique (t : Set G) →
        (t.card : ℝ) ≤ c' * Real.log (Fintype.card G)) ∧
      (∀ t : Finset G, (cayley S).IsIndepSet (t : Set G) →
        (t.card : ℝ) ≤ c' * Real.log (Fintype.card G)) := by
  obtain ⟨S, hS, hcl, hind⟩ := h
  have hlog : 0 ≤ Real.log (Fintype.card G) := by
    apply Real.log_nonneg
    have h1nat : (1 : ℕ) ≤ Fintype.card G := le_trans (by norm_num) hcard
    have h1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast h1nat
    linarith
  refine ⟨S, hS, ?_, ?_⟩
  · intro t ht
    exact le_trans (hcl t ht) (mul_le_mul_of_nonneg_right hle hlog)
  · intro t ht
    exact le_trans (hind t ht) (mul_le_mul_of_nonneg_right hle hlog)

/-- Every finite abelian group of order at most `100` satisfies the target with constant
`1000`: take the complement of `{0}`, which makes the Cayley graph complete. -/
private lemma good_small (G : Type) [AddCommGroup G] [Fintype G]
    (h2 : 2 ≤ Fintype.card G) (h100 : Fintype.card G ≤ 100) :
    ∃ S : Set G, (∀ s ∈ S, -s ∈ S) ∧
      (∀ t : Finset G, (cayley S).IsClique (t : Set G) →
        (t.card : ℝ) ≤ (1000 : ℝ) * Real.log (Fintype.card G)) ∧
      (∀ t : Finset G, (cayley S).IsIndepSet (t : Set G) →
        (t.card : ℝ) ≤ (1000 : ℝ) * Real.log (Fintype.card G)) := by
  refine ⟨{x : G | x ≠ 0}, ?_, ?_, ?_⟩
  · intro s hs
    simpa using hs
  · intro t _ht
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hcardR : (2 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast h2
    have hlog_le : Real.log 2 ≤ Real.log (Fintype.card G : ℝ) :=
      Real.log_le_log (by norm_num) hcardR
    have hlog : (1 / 2 : ℝ) ≤ Real.log (Fintype.card G : ℝ) := by linarith
    have hN : (Fintype.card G : ℝ) ≤ 100 := by exact_mod_cast h100
    have ht : (t.card : ℝ) ≤ (Fintype.card G : ℝ) := by
      exact_mod_cast Finset.card_le_univ t
    nlinarith
  · intro t ht
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hcardR : (2 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast h2
    have hlog_le : Real.log 2 ≤ Real.log (Fintype.card G : ℝ) :=
      Real.log_le_log (by norm_num) hcardR
    have hlog : (1 / 2 : ℝ) ≤ Real.log (Fintype.card G : ℝ) := by linarith
    have hcard1 : t.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      by_contra hxy
      have hxS : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hadj : (cayley {z : G | z ≠ 0}).Adj x y := by
        rw [cayley, SimpleGraph.fromRel_adj]
        exact ⟨hxy, Or.inl hxS⟩
      rw [SimpleGraph.isIndepSet_iff] at ht
      exact ht hx hy hxy hadj
    have htR : (t.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
    nlinarith

/-- Known theorem (Green): cyclic finite abelian groups. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G], 2 ≤ Fintype.card G →
    (∃ g : G, ∀ x : G, ∃ k : ℤ, k • g = x) →
    ∃ S : Set G, (∀ s ∈ S, -s ∈ S) ∧
      (∀ t : Finset G, (cayley S).IsClique (t : Set G) →
        (t.card : ℝ) ≤ C * Real.log (Fintype.card G)) ∧
      (∀ t : Finset G, (cayley S).IsIndepSet (t : Set G) →
        (t.card : ℝ) ≤ C * Real.log (Fintype.card G))

/-- Known theorem (Conlon--Fox--Pham--Yepremyan, Theorem 1.12): elementary abelian
`p`-groups with `p >= 5`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (p : ℕ), p.Prime → 5 ≤ p →
    ∀ (G : Type) [AddCommGroup G] [Fintype G], 2 ≤ Fintype.card G →
      (∀ x : G, p • x = 0) →
      ∃ S : Set G, (∀ s ∈ S, -s ∈ S) ∧
        (∀ t : Finset G, (cayley S).IsClique (t : Set G) →
          (t.card : ℝ) ≤ C * Real.log (Fintype.card G)) ∧
        (∀ t : Finset G, (cayley S).IsIndepSet (t : Set G) →
          (t.card : ℝ) ≤ C * Real.log (Fintype.card G))

/-- Known theorem (Conlon--Fox--Pham--Yepremyan, Theorem 1.10): abelian groups whose
largest `2^a 3^b` factor is at most `(log |G|)^(1/1000)`. -/
def H3 : Prop :=
  ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G], 2 ≤ Fintype.card G →
    (((2 ^ (Fintype.card G).factorization 2 * 3 ^ (Fintype.card G).factorization 3 : ℕ) : ℝ) ^ (1000 : ℕ)
      ≤ Real.log (Fintype.card G : ℝ)) →
    ∃ S : Set G, (∀ s ∈ S, -s ∈ S) ∧
      (∀ t : Finset G, (cayley S).IsClique (t : Set G) →
        (t.card : ℝ) ≤ C * Real.log (Fintype.card G)) ∧
      (∀ t : Finset G, (cayley S).IsIndepSet (t : Set G) →
        (t.card : ℝ) ≤ C * Real.log (Fintype.card G))

/-- The residual exceptional class: large groups that are neither cyclic nor elementary
abelian of characteristic at least `5`, and whose `2,3`-part is not small. -/
def H4 : Prop :=
  ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G], 2 ≤ Fintype.card G →
    100 < Fintype.card G →
    ¬ (∃ g : G, ∀ x : G, ∃ k : ℤ, k • g = x) →
    ¬ (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ ∀ x : G, p • x = 0) →
    ¬ (((2 ^ (Fintype.card G).factorization 2 * 3 ^ (Fintype.card G).factorization 3 : ℕ) : ℝ) ^ (1000 : ℕ)
      ≤ Real.log (Fintype.card G : ℝ)) →
    ∃ S : Set G, (∀ s ∈ S, -s ∈ S) ∧
      (∀ t : Finset G, (cayley S).IsClique (t : Set G) →
        (t.card : ℝ) ≤ C * Real.log (Fintype.card G)) ∧
      (∀ t : Finset G, (cayley S).IsIndepSet (t : Set G) →
        (t.card : ℝ) ≤ C * Real.log (Fintype.card G))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_opg_ramsey_properties_of_cayley_graphs.main := by
  intro h1 h2 h3 h4
  rcases h1 with ⟨C1, hC1⟩
  rcases h2 with ⟨C2, hC2⟩
  rcases h3 with ⟨C3, hC3⟩
  rcases h4 with ⟨C4, hC4⟩
  let C : ℝ := max 1000 (max (max C1 C2) (max C3 C4))
  have h1000 : (1000 : ℝ) ≤ C := by
    dsimp [C]
    exact le_max_left 1000 _
  have hC1le : C1 ≤ C := by
    dsimp [C]
    exact le_trans (le_max_left C1 C2)
      (le_trans (le_max_left (max C1 C2) (max C3 C4))
        (le_max_right 1000 (max (max C1 C2) (max C3 C4))))
  have hC2le : C2 ≤ C := by
    dsimp [C]
    exact le_trans (le_max_right C1 C2)
      (le_trans (le_max_left (max C1 C2) (max C3 C4))
        (le_max_right 1000 (max (max C1 C2) (max C3 C4))))
  have hC3le : C3 ≤ C := by
    dsimp [C]
    exact le_trans (le_max_left C3 C4)
      (le_trans (le_max_right (max C1 C2) (max C3 C4))
        (le_max_right 1000 (max (max C1 C2) (max C3 C4))))
  have hC4le : C4 ≤ C := by
    dsimp [C]
    exact le_trans (le_max_right C3 C4)
      (le_trans (le_max_right (max C1 C2) (max C3 C4))
        (le_max_right 1000 (max (max C1 C2) (max C3 C4))))
  refine ⟨C, ?_⟩
  intro G _ _ hcard
  by_cases hsmall : Fintype.card G ≤ 100
  · exact good_mono hcard h1000 (good_small G hcard hsmall)
  · by_cases hcyc : (∃ g : G, ∀ x : G, ∃ k : ℤ, k • g = x)
    · exact good_mono hcard hC1le (hC1 G hcard hcyc)
    · by_cases hele : (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ ∀ x : G, p • x = 0)
      · rcases hele with ⟨p, hp, hp5, hexp⟩
        exact good_mono hcard hC2le (hC2 p hp hp5 G hcard hexp)
      · by_cases h23 : (((2 ^ (Fintype.card G).factorization 2 * 3 ^ (Fintype.card G).factorization 3 : ℕ) : ℝ) ^ (1000 : ℕ)
            ≤ Real.log (Fintype.card G : ℝ))
        · exact good_mono hcard hC3le (hC3 G hcard h23)
        · exact good_mono hcard hC4le (hC4 G hcard (by omega) hcyc hele h23)

end OMA.R_opg_ramsey_properties_of_cayley_graphs_R2
