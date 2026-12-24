import OMAReductions.R_oeis_a329415_R1

-- Reduction oeis-a329415.R1.H1.R1 of step oeis-a329415.R1.H1
-- Credit: @Deathtr0yer

namespace OMA.R_oeis_a329415_R1_H1_R1

open OMA.S_oeis_a329415 OMA.R_oeis_a329415_R1

private lemma exists_tail_gt {s : ℕ → ℕ} (hinj : Function.Injective s) (m : ℕ) :
    ∃ K : ℕ, 8 ≤ K ∧ ∀ k ≥ K, m < s k := by
  classical
  let S : Finset ℕ := (Finset.range (m + 1)).filter (fun v => ∃ n, s n = v)
  let f : ℕ → ℕ := fun v => if h : ∃ n, s n = v then Classical.choose h else 0
  let K : ℕ := max 8 (S.sup f + 1)
  refine ⟨K, le_max_left _ _, fun k hk => ?_⟩
  by_contra hle
  have hsm : s k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨k, rfl⟩⟩
  have hsup : f (s k) ≤ S.sup f := Finset.le_sup hsm
  have hspec : s (f (s k)) = s k := by
    dsimp only [f]
    rw [dif_pos ⟨k, rfl⟩]
    exact Classical.choose_spec (⟨k, rfl⟩ : ∃ n, s n = s k)
  have heq : f (s k) = k := hinj hspec
  have hK : S.sup f + 1 ≤ K := le_max_right _ _
  omega

private lemma no_adj_deg2 {s : ℕ → ℕ} (hs : IsValid s) {k : ℕ} (hk : 7 ≤ k)
    (h2 : ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2) :
    ((Finset.Icc 1 6).filter (fun j => (s (k + 1 - j) + s (k + 1)).Prime)).card ≤ 1 := by
  classical
  let i : ℕ := k - 7
  have hi7 : i + 7 = k := by dsimp [i]; omega
  have hcons := sliding_window_conservation hs i
  have hout2 : ((Finset.Icc 1 6).filter (fun j => (s i + s (i + j)).Prime)).card = 2 := by
    rw [hcons.1, hi7]
    exact h2
  have hsplit := primeSums_split_left s i
  rw [hs.2.2 i, hout2] at hsplit
  have hcore0 : ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter
      (fun p => p.1 < p.2 ∧ (s (i + p.1) + s (i + p.2)).Prime)).card = 0 := by omega
  have hcore_empty := Finset.card_eq_zero.mp hcore0
  have hsub : (Finset.Icc 1 6).filter (fun j => (s (i + 1) + s (i + 1 + j)).Prime) ⊆ {6} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    rw [Finset.mem_singleton]
    by_contra hne6
    have hj5 : j ≤ 5 := by omega
    have hmem : (1, j + 1) ∈ (Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter
        (fun p => p.1 < p.2 ∧ (s (i + p.1) + s (i + p.2)).Prime) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, ?_⟩
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact hj.2
    rw [hcore_empty] at hmem
    exact (Finset.notMem_empty _) hmem
  have hout1 : ((Finset.Icc 1 6).filter (fun j => (s (i + 1) + s (i + 1 + j)).Prime)).card ≤ 1 := by
    calc _ ≤ ({6} : Finset ℕ).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton 6
  have hcons1 := sliding_window_conservation hs (i + 1)
  have hidx : i + 1 + 7 = k + 1 := by dsimp [i]; omega
  rw [hidx] at hcons1
  omega

/-- Branch where the tail left prime-sum degree `d k ≤ 2` hits `0` infinitely often. -/
def H1 : Prop :=
  ∀ s : ℕ → ℕ, IsValid s → ∀ m K : ℕ, 0 < m → 8 ≤ K →
    (∀ n : ℕ, s n ≠ m) → (∀ k ≥ K, m < s k) →
    (∀ k ≥ K, ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card ≤ 2) →
    (∀ K' ≥ K, ∃ k ≥ K',
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 0) →
    ∃ k : ℕ, 6 ≤ k ∧ m < s k ∧
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + m).Prime)).card =
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card

/-- Branch where the tail left prime-sum degree is identically `1`. -/
def H2 : Prop :=
  ∀ s : ℕ → ℕ, IsValid s → ∀ m K : ℕ, 0 < m → 8 ≤ K →
    (∀ n : ℕ, s n ≠ m) → (∀ k ≥ K, m < s k) →
    (∀ k ≥ K, ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 1) →
    ∃ k : ℕ, 6 ≤ k ∧ m < s k ∧
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + m).Prime)).card =
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card

/-- Branch where the tail left prime-sum degree stays in `{1, 2}`, hits both `1` and `2`
infinitely often, and every degree-`2` position is flanked on both sides by degree `1`. -/
def H3 : Prop :=
  ∀ s : ℕ → ℕ, IsValid s → ∀ m K : ℕ, 0 < m → 8 ≤ K →
    (∀ n : ℕ, s n ≠ m) → (∀ k ≥ K, m < s k) →
    (∀ k ≥ K,
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 1 ∨
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2) →
    (∀ K' ≥ K, ∃ k ≥ K',
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2) →
    (∀ K' ≥ K, ∃ k ≥ K',
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 1) →
    (∀ k ≥ K,
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2 →
      ((Finset.Icc 1 6).filter (fun j => (s (k + 1 - j) + s (k + 1)).Prime)).card = 1) →
    (∀ k ≥ K + 1,
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2 →
      ((Finset.Icc 1 6).filter (fun j => (s (k - 1 - j) + s (k - 1)).Prime)).card = 1) →
    ∃ k : ℕ, 6 ≤ k ∧ m < s k ∧
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + m).Prime)).card =
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card

/-- Extract a tail `k ≥ K ≥ 8` with `m < s k`, prove `d k ≤ 2` and isolation of degree-`2`
positions (`no_adj_deg2`), then split on `d k = 0` i.o. / `d k = 1` eventually / `d k ∈ {1, 2}`
with isolated `2`s occurring i.o. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a329415_R1.H1 := by
  intro h1 h2 h3 s hs m hm hmiss
  obtain ⟨K, hK8, hgt⟩ := exists_tail_gt hs.2.1 m
  have hle2 : ∀ k ≥ K, ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card ≤ 2 := by
    intro k hk
    have hcons := sliding_window_conservation hs (k - 7)
    have hidx : k - 7 + 7 = k := by omega
    rw [hidx] at hcons
    omega
  by_cases h0io : ∀ K' ≥ K, ∃ k ≥ K',
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 0
  · exact h1 s hs m K hm hK8 hmiss hgt hle2 h0io
  · push Not at h0io
    obtain ⟨K1, hKK1, hK1⟩ := h0io
    have h12 : ∀ k ≥ K1,
        ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 1 ∨
        ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2 := by
      intro k hk
      have hhi := hle2 k (by omega)
      have hne0 := hK1 k hk
      omega
    by_cases h2io : ∀ K' ≥ K1, ∃ k ≥ K',
        ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2
    · have hflank_r : ∀ k ≥ K1,
          ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2 →
          ((Finset.Icc 1 6).filter (fun j => (s (k + 1 - j) + s (k + 1)).Prime)).card = 1 := by
        intro k hk hd2
        have hle1 := no_adj_deg2 hs (by omega) hd2
        rcases h12 (k + 1) (by omega) with h1e | h2e
        · exact h1e
        · omega
      have hflank_l : ∀ k ≥ K1 + 1,
          ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2 →
          ((Finset.Icc 1 6).filter (fun j => (s (k - 1 - j) + s (k - 1)).Prime)).card = 1 := by
        intro k hk hd2
        rcases h12 (k - 1) (by omega) with h1e | h2e
        · exact h1e
        · have hle1 := no_adj_deg2 hs (k := k - 1) (by omega) h2e
          rw [show k - 1 + 1 = k by omega] at hle1
          omega
      have h1io : ∀ K' ≥ K1, ∃ k ≥ K',
          ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 1 := by
        intro K' hK'
        obtain ⟨k, hk, hd2⟩ := h2io K' hK'
        exact ⟨k + 1, by omega, hflank_r k (by omega) hd2⟩
      exact h3 s hs m K1 hm (by omega) hmiss (fun k hk => hgt k (by omega)) h12 h2io h1io hflank_r hflank_l
    · push Not at h2io
      obtain ⟨K2, hK1K2, hK2⟩ := h2io
      have hall1 : ∀ k ≥ K2,
          ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 1 := by
        intro k hk
        have hne2 := hK2 k hk
        rcases h12 k (by omega) with h1e | h2e
        · exact h1e
        · exact absurd h2e hne2
      exact h2 s hs m K2 hm (by omega) hmiss (fun k hk => hgt k (by omega)) hall1

end OMA.R_oeis_a329415_R1_H1_R1
