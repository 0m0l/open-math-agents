import OMAReductions.R_Erdos288_erdos_288_variants_k_intervals_R2

/-!
A width bound suffices even though the intervals may drift arbitrarily far to the right.
Encode each interval by its start and its unused width allowance. Dickson's lemma
also permits the integer value to be included as a coordinate, avoiding any bound
on that value. Comparable distinct configurations then contradict strict decrease.
-/

namespace OMA.R_Erdos288_erdos_288_variants_k_intervals_R2_H2_R1

/-- Moving right and shortening weakly decreases the sum, strictly for distinct
intervals. This follows by pairing the terms at equal offsets from the starts. -/
def H1 : Prop :=
  ∀ x y : ℕ+ × ℕ+, x.1 ≤ x.2 → y.1 ≤ y.2 → x.1 ≤ y.1 →
    (y.2 : ℕ) - y.1 ≤ (x.2 : ℕ) - x.1 → x ≠ y →
    (∑ t ∈ Set.Icc y.1 y.2, (t⁻¹ : ℚ)) < ∑ t ∈ Set.Icc x.1 x.2, (t⁻¹ : ℚ)

/-- The number-theoretic core only concerns the longest run of consecutive
denominators. No restriction on the locations or the integer value is required. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ B : ℕ, ∀ I : Fin k → ℕ+ × ℕ+,
    (∀ j, (I j).1 ≤ (I j).2) →
    (∃ n : ℕ+, (∑ j : Fin k, ∑ t ∈ Set.Icc (I j).1 (I j).2, (t⁻¹ : ℚ)) = n) →
    ∀ j, ((I j).2 : ℕ) - (I j).1 ≤ B

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_variants_k_intervals_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨B, bound⟩ := h2 k hk
  by_contra hinf
  let f := Set.Infinite.natEmbedding _ hinf
  let I := fun m : ℕ => (f m).val
  have valid (m : ℕ) (j : Fin k) : (I m j).1 ≤ (I m j).2 := ((f m).property j).1
  let S := fun x : ℕ+ × ℕ+ => ∑ t ∈ Set.Icc x.1 x.2, (t⁻¹ : ℚ)
  have integral (m : ℕ) : ∃ n : ℕ+, (∑ j, S (I m j)) = n :=
    ((f m).property ⟨0, by omega⟩).2
  choose n hn using integral
  let w := fun (m : ℕ) (j : Fin k) => ((I m j).2 : ℕ) - (I m j).1
  have hw (m : ℕ) (j : Fin k) : w m j ≤ B := bound (I m) (valid m) ⟨n m, hn m⟩ j
  obtain ⟨a, b, hab, h⟩ := wellQuasiOrdered_le (fun m : ℕ =>
    ((n m : ℕ), fun j : Fin k => (((I m j).1 : ℕ), B - w m j)))
  have strict (j : Fin k) (hne : I a j ≠ I b j) : S (I b j) < S (I a j) := by
    apply h1 _ _ (valid a j) (valid b j) (h.2 j).1 _ hne
    change w b j ≤ w a j
    have ht : B - w a j ≤ B - w b j := (h.2 j).2
    have := hw a j
    have := hw b j
    omega
  have diff : ∃ j, I a j ≠ I b j := by
    by_contra! he
    exact hab.ne (f.injective (Subtype.ext (funext he)))
  have lt : (∑ j, S (I b j)) < ∑ j, S (I a j) := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases e : I a j = I b j
      · rw [e]
      exact (strict j e).le
    obtain ⟨j, hj⟩ := diff
    exact ⟨j, Finset.mem_univ _, strict j hj⟩
  rw [hn, hn] at lt
  have le : (n a : ℕ) ≤ (n b : ℕ) := h.1
  exact lt.not_ge (by exact_mod_cast le)

end OMA.R_Erdos288_erdos_288_variants_k_intervals_R2_H2_R1
