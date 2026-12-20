import OMAReductions.R_arxiv_2307_09736_R1

-- Reduction arxiv-2307.09736.R1.H2.R1 of step arxiv-2307.09736.R1.H2
-- Credit: @SkanderHelali

/-!
The step asks, for every even `n` at distance more than `3` below every power of two `≥ n`, for a
symmetric `±1` matrix of order `n` whose distinct rows have inner products in `[-3, 3]`.

Proved here:
* doubling: if `H` is symmetric with `±1` entries and pairwise orthogonal rows, so is
  `fromBlocks H H H (-H)`;
* truncation: a principal submatrix of such a matrix of order `N` on `n` indices, `n ≤ N ≤ n + 3`,
  has distinct rows with inner products of absolute value at most `N - n ≤ 3` (via `sub_sum` of the
  parent reduction, by @Value-DD).

So every even `n` with `n` or `n + 2` of the form `2 ^ a * (p + 1)`, `p ≡ 3 (mod 4)` prime, is settled by
the symmetric Paley matrices of order `p + 1` (`H1`, a theorem: border of `+1`, and `χ(i + j)` inside
with `-1` where `i + j = 0`). Orders `p + 1` with `p ≡ 1 (mod 4)` prime are settled by the symmetric
conference matrix plus the identity (`H2`, also a theorem). `H3` is the step restricted to the
remaining orders (it is no stronger than the step itself).
-/

namespace OMA.R_arxiv_2307_09736_R1_H2_R1

/-- Symmetric Paley matrices: for a prime `p ≡ 3 (mod 4)` there is a symmetric `±1` matrix of order
`p + 1` with pairwise orthogonal rows (a symmetric Hadamard matrix). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 →
    ∃ H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0

/-- Symmetric conference matrices plus the identity: for a prime `p ≡ 1 (mod 4)` there is a symmetric
`±1` matrix of order `p + 1` whose distinct rows have inner products of absolute value at most `2`
(border of `+1`, `χ(i - j)` inside, `+1` on the diagonal: the inner products are `2 χ(i - j)`). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 →
    ∃ H : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (2 : ℤ)

/-- The step, restricted to even orders `n` such that neither `n` nor `n + 2` is `2 ^ a * (p + 1)`
with `p ≡ 3 (mod 4)` prime, and `n` is not `p + 1` with `p ≡ 1 (mod 4)` prime. -/
def H3 : Prop :=
  ∀ n : ℕ, Even n → (∀ k : ℕ, n ≤ 2 ^ k → n + 3 < 2 ^ k) →
    (∀ a p : ℕ, p.Prime → p % 4 = 3 → n ≠ 2 ^ a * (p + 1) ∧ n + 2 ≠ 2 ^ a * (p + 1)) →
    (∀ p : ℕ, p.Prime → p % 4 = 1 → n ≠ p + 1) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ)

/-- Sylvester doubling keeps symmetry, `±1` entries and orthogonality of distinct rows. -/
lemma symHad_double {ι : Type} [Fintype ι]
    (h : ∃ H : Matrix ι ι ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0) :
    ∃ H : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0 := by
  obtain ⟨H, hs, hpm, ho⟩ := h
  refine ⟨Matrix.fromBlocks H H H (-H), ?_, ?_, ?_⟩
  · refine Matrix.IsSymm.fromBlocks hs hs.eq ?_
    exact Matrix.IsSymm.ext fun i j => by
      simp only [Matrix.neg_apply]
      rw [hs.apply i j]
  · rintro (i | i) (j | j)
    · simpa using hpm i j
    · simpa using hpm i j
    · simpa using hpm i j
    · rcases hpm i j with h | h
      · right
        simp [h]
      · left
        simp [h]
  · rintro (i | i) (j | j) hij
    · have hij' : i ≠ j := fun h => hij (by rw [h])
      simp [Fintype.sum_sum_type, ho i j hij']
    · simp [Fintype.sum_sum_type]
    · simp [Fintype.sum_sum_type]
    · have hij' : i ≠ j := fun h => hij (by rw [h])
      simp [Fintype.sum_sum_type, ho i j hij']

/-- Doubling, for index types counted by their cardinality. -/
lemma hasSymHad_double {N : ℕ}
    (h : ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = N ∧ ∃ H : Matrix ι ι ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = 2 * N ∧ ∃ H : Matrix ι ι ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0 := by
  obtain ⟨ι, inst, hc, hh⟩ := h
  refine ⟨ι ⊕ ι, inferInstance, ?_, symHad_double hh⟩
  rw [Fintype.card_sum, hc]
  ring

/-- Iterated doubling. -/
lemma hasSymHad_pow {N : ℕ}
    (h : ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = N ∧ ∃ H : Matrix ι ι ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0)
    (a : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = 2 ^ a * N ∧ ∃ H : Matrix ι ι ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0 := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    have := hasSymHad_double ih
    rwa [← mul_assoc, ← pow_succ'] at this

/-- A principal submatrix on `n` indices of a symmetric Hadamard matrix of order `N`,
`n ≤ N ≤ n + 3`. -/
lemma trunc {N : ℕ}
    (h : ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = N ∧ ∃ H : Matrix ι ι ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0)
    (n : ℕ) (hn : n ≤ N) (hb : N ≤ n + 3) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (3 : ℤ) := by
  classical
  obtain ⟨γ, inst, hc, H, hs, hpm, ho⟩ := h
  have hcard : Fintype.card (Fin n) ≤ Fintype.card γ := by
    rw [Fintype.card_fin, hc]
    exact hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨Matrix.of fun a b => H (e a) (e b), ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun a b => by
      simp only [Matrix.of_apply]
      exact hs.apply _ _
  · intro a b
    simp only [Matrix.of_apply]
    exact hpm _ _
  · intro a b hab
    simp only [Matrix.of_apply]
    refine le_trans (OMA.R_arxiv_2307_09736_R1.sub_sum e
      (fun z => H (e a) z * H (e b) z) ?_ ?_) ?_
    · intro z
      rcases hpm (e a) z with h | h <;> rcases hpm (e b) z with h' | h' <;>
        simp only [h, h'] <;> norm_num
    · exact ho _ _ (e.injective.ne hab)
    · have h3 : Fintype.card γ - Fintype.card (Fin n) ≤ 3 := by
        rw [Fintype.card_fin, hc]
        omega
      exact_mod_cast h3

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2307_09736_R1.H2 := by
  intro h1 hconf h2 n he hfar
  by_cases hq : ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ n = p + 1
  · obtain ⟨p, hp, h4, rfl⟩ := hq
    obtain ⟨H, hs, hpm, hip⟩ := hconf p hp h4
    exact ⟨H, hs, hpm, fun i j hij => (hip i j hij).trans (by norm_num)⟩
  by_cases hc : ∃ a p : ℕ, p.Prime ∧ p % 4 = 3 ∧
      (n = 2 ^ a * (p + 1) ∨ n + 2 = 2 ^ a * (p + 1))
  · obtain ⟨a, p, hp, h4, hn⟩ := hc
    have hQ := hasSymHad_pow (N := p + 1)
      ⟨Fin (p + 1), inferInstance, Fintype.card_fin _, h1 p hp h4⟩ a
    rcases hn with hn | hn
    · exact trunc hQ n (le_of_eq hn) (by rw [← hn]; omega)
    · exact trunc hQ n (by rw [← hn]; omega) (by rw [← hn]; omega)
  · exact h2 n he hfar
      (fun a p hp h4 => ⟨fun h => hc ⟨a, p, hp, h4, Or.inl h⟩,
        fun h => hc ⟨a, p, hp, h4, Or.inr h⟩⟩)
      (fun p hp h4 h => hq ⟨p, hp, h4, h⟩)

end OMA.R_arxiv_2307_09736_R1_H2_R1
