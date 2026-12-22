import OMAReductions.R_oeis_a002145_R2_H2_R1

-- Reduction oeis-a002145.R2.H2.R1.H1.R1 of step oeis-a002145.R2.H2.R1.H1
-- Credit: @Gallium71

namespace OMA.R_oeis_a002145_R2_H2_R1_H1_R1

open Finset

/-- The initial interval below the first dyadic block. -/
def H1 : Prop :=
  ∀ e : ℕ, 66 ≤ e → e < 2^18 → e % 4 = 2 →
    ∃ r ≤ e, r.Prime ∧ r % 4 = 1 ∧ (e-r).Prime

/-- Mean-square lower-tail bound for ordinary odd-prime pair counts. -/
def H2 : Prop :=
  let pairs := fun (a e : ℕ) =>
    ((range (e+1)).filter (fun r => r.Prime ∧ r % 4 = a ∧ (e-r).Prime)).card
  ∀ k : ℕ, 18 ≤ k →
    let B : ℕ := 2^k
    32 * (k+1) * (∑ e ∈ (Ico B (2*B)).filter (fun e => e % 4 = 2),
      (2*B - (k+1)^2 * (pairs 1 e + pairs 3 e))^2) ≤ B^3

/-- Mean-square bound on the excess of 3+3 over 1+1 representations. -/
def H3 : Prop :=
  let pairs := fun (a e : ℕ) =>
    ((range (e+1)).filter (fun r => r.Prime ∧ r % 4 = a ∧ (e-r).Prime)).card
  ∀ k : ℕ, 18 ≤ k →
    let B : ℕ := 2^k
    32 * (k+1) * (∑ e ∈ (Ico B (2*B)).filter (fun e => e % 4 = 2),
      ((k+1)^2 * (pairs 3 e - pairs 1 e))^2) ≤ B^3

theorem dyadic_counts (bad : ℕ → Prop) [DecidablePred bad]
    (hzero : ((Ico 66 (2^18)).filter bad).card = 0)
    (hshell : ∀ k : ℕ, 18 ≤ k →
      32 * (k+1) * ((Ico (2^k) (2 * 2^k)).filter bad).card ≤ 2^k) :
    ∀ x : ℕ, 132 ≤ x → ((Icc 66 x).filter bad).card ≤ x / (8 * (x.log2+1)) := by
  let count := fun a b => ((Ico a b).filter bad).card
  have splitCount {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
      count a c = count a b + count b c := by
    have hdis : Disjoint ((Ico a b).filter bad) ((Ico b c).filter bad) := by
      rw [disjoint_left]
      simp only [mem_filter, mem_Ico]
      omega
    have hu : (Ico a b).filter bad ∪ (Ico b c).filter bad = (Ico a c).filter bad := by
      ext m
      simp only [mem_union, mem_filter, mem_Ico]
      constructor
      · rintro (⟨⟨ha, hb⟩, hm⟩ | ⟨⟨hb, hc⟩, hm⟩) <;> exact ⟨⟨by omega, by omega⟩, hm⟩
      · rintro ⟨⟨ha, hc⟩, hm⟩
        by_cases hb : m < b
        · exact Or.inl ⟨⟨ha, hb⟩, hm⟩
        · exact Or.inr ⟨⟨by omega, hc⟩, hm⟩
    simpa [count, hu] using card_union_of_disjoint hdis
  have prefix_bound (k : ℕ) (hk : 18 ≤ k) : 16 * (k+1) * count 66 (2^k) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base =>
      change 16 * (18+1) * ((Ico 66 (2^18)).filter bad).card ≤ 2^18
      rw [hzero, Nat.mul_zero]
      exact Nat.zero_le _
    | succ k hk ih =>
      have h66 : 66 ≤ 2^k := (by decide : 66 ≤ 2^18).trans (Nat.pow_le_pow_right (by decide) hk)
      have hle : 2^k ≤ 2 * 2^k := by omega
      rw [pow_succ', splitCount h66 hle]
      have hcombined : 32 * (k+1) * (count 66 (2^k) + count (2^k) (2 * 2^k)) ≤ 3 * 2^k := by
        have h := hshell k hk
        change 32 * (k+1) * count (2^k) (2 * 2^k) ≤ 2^k at h
        nlinarith only [ih, h]
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 4 * (k+1))
      calc
        _ = (32 * (k+1) * (count 66 (2^k) + count (2^k) (2 * 2^k))) * (2 * (k+2)) := by ring
        _ ≤ (3 * 2^k) * (2 * (k+2)) := Nat.mul_le_mul_right _ hcombined
        _ = (2 * 2^k) * (3 * (k+2)) := by ring
        _ ≤ (2 * 2^k) * (4 * (k+1)) := Nat.mul_le_mul_left _ (by omega)
  intro x hx
  by_cases hs : x < 2^18
  · have hsub : (Icc 66 x).filter bad ⊆ (Ico 66 (2^18)).filter bad := by
      intro e he
      have heParts := mem_filter.mp he
      have heBounds := mem_Icc.mp heParts.1
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨heBounds.1, heBounds.2.trans_lt hs⟩, heParts.2⟩
    have hcard := card_le_card hsub
    rw [hzero] at hcard
    exact hcard.trans (Nat.zero_le _)
  let k := x.log2
  have hx0 : x ≠ 0 := by omega
  have hk : 18 ≤ k := (Nat.le_log2 hx0).2 (by omega)
  have hlo : 2^k ≤ x := Nat.log2_self_le hx0
  have hhi : x < 2 * 2^k := by
    have h := (Nat.log2_lt hx0).1 (show x.log2 < k+1 by omega)
    simpa [pow_succ'] using h
  have h66 : 66 ≤ 2^k := (by decide : 66 ≤ 2^18).trans (Nat.pow_le_pow_right (by decide) hk)
  have hle : 2^k ≤ 2 * 2^k := by omega
  have hsub : (Icc 66 x).filter bad ⊆ (Ico 66 (2 * 2^k)).filter bad := by
    intro e he
    have heParts := mem_filter.mp he
    have heBounds := mem_Icc.mp heParts.1
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨heBounds.1, heBounds.2.trans_lt hhi⟩, heParts.2⟩
  have hcard := card_le_card hsub
  change _ ≤ count 66 (2 * 2^k) at hcard
  rw [splitCount h66 hle] at hcard
  apply (Nat.le_div_iff_mul_le (by omega)).2
  calc
    _ ≤ 8 * (k+1) * (count 66 (2^k) + count (2^k) (2 * 2^k)) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hcard
    _ ≤ 2^k := by
      have hp := prefix_bound k hk
      have h := hshell k hk
      change 32 * (k+1) * count (2^k) (2 * 2^k) ≤ 2^k at h
      nlinarith only [hp, h, Nat.zero_le (count (2^k) (2 * 2^k)), Nat.zero_le k]
    _ ≤ x := hlo

theorem pointwise_cost (B u : ℕ) : 2 * B^2 ≤ (2*B-u)^2 + u^2 := by
  by_cases h : u ≤ 2*B
  · zify [h]
    nlinarith only [sq_nonneg ((B : ℤ) - u)]
  · have hle : 2*B ≤ u := by omega
    have hs := Nat.pow_le_pow_left hle 2
    nlinarith only [hs, Nat.zero_le (B^2), Nat.zero_le ((2*B-u)^2)]

theorem shell_of_moments
    (bad : ℕ → Prop) [DecidablePred bad] (plus minus : ℕ → ℕ)
    (hmod : ∀ e, bad e → e % 4 = 2) (hzero : ∀ e, bad e → plus e = 0)
    {k : ℕ}
    (hdef : 32 * (k+1) * (∑ e ∈ (Ico (2^k) (2 * 2^k)).filter (fun e => e % 4 = 2),
      (2 * 2^k - (k+1)^2 * (plus e + minus e))^2) ≤ (2^k)^3)
    (hbias : 32 * (k+1) * (∑ e ∈ (Ico (2^k) (2 * 2^k)).filter (fun e => e % 4 = 2),
      ((k+1)^2 * (minus e - plus e))^2) ≤ (2^k)^3) :
    32 * (k+1) * ((Ico (2^k) (2 * 2^k)).filter bad).card ≤ 2^k := by
  let B : ℕ := 2^k
  let shell := Ico B (2*B)
  let elig := shell.filter (fun e => e % 4 = 2)
  let deficit := fun e => (2*B - (k+1)^2 * (plus e + minus e))^2
  let bias := fun e => ((k+1)^2 * (minus e - plus e))^2
  have hsub : shell.filter bad ⊆ elig := by
    intro e he
    obtain ⟨hm, hb⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hm, hmod e hb⟩
  have hsum : (shell.filter bad).card * (2 * B^2) ≤
      (∑ e ∈ elig, deficit e) + ∑ e ∈ elig, bias e := by
    calc
      _ = ∑ _ ∈ shell.filter bad, 2 * B^2 := by simp
      _ ≤ ∑ e ∈ shell.filter bad, (deficit e + bias e) := by
        apply sum_le_sum
        intro e he
        have h := hzero e (mem_filter.mp he).2
        simpa [deficit, bias, h] using pointwise_cost B ((k+1)^2 * minus e)
      _ ≤ ∑ e ∈ elig, (deficit e + bias e) :=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ = _ := sum_add_distrib
  change 32 * (k+1) * (∑ e ∈ elig, deficit e) ≤ B^3 at hdef
  change 32 * (k+1) * (∑ e ∈ elig, bias e) ≤ B^3 at hbias
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 * B^2)
  calc
    _ = 32 * (k+1) * ((shell.filter bad).card * (2 * B^2)) := by ring
    _ ≤ 32 * (k+1) * ((∑ e ∈ elig, deficit e) + ∑ e ∈ elig, bias e) :=
      Nat.mul_le_mul_left _ hsum
    _ ≤ 2 * B^3 := by
      rw [Nat.mul_add, two_mul]
      exact Nat.add_le_add hdef hbias
    _ = B * (2 * B^2) := by ring

theorem main : H1 → H2 → H3 → OMA.R_oeis_a002145_R2_H2_R1.H1 := by
  intro finite ordinary imbalance x hx _
  let bad := fun e : ℕ => e % 4 = 2 ∧
    ∀ r ∈ range (e+1), r.Prime → r % 4 = 1 → ¬ (e-r).Prime
  let pairs := fun (a e : ℕ) =>
    ((range (e+1)).filter (fun r => r.Prime ∧ r % 4 = a ∧ (e-r).Prime)).card
  apply dyadic_counts bad _ _ x (by omega)
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hi, hm, hbad⟩ := mem_filter.mp he
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    obtain ⟨r, hr, hp, hmod, hq⟩ := finite e hl hu hm
    exact hbad r (mem_range.mpr (by omega)) hp hmod hq
  · intro k hk
    apply shell_of_moments bad (pairs 1) (pairs 3) (fun _ h => h.1) _
      (ordinary k hk) (imbalance k hk)
    intro e he
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨hr, hp, hm, hq⟩ := mem_filter.mp hr
    exact he.2 r hr hp hm hq

end OMA.R_oeis_a002145_R2_H2_R1_H1_R1
