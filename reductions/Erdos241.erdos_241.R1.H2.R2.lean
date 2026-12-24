import OMAReductions.R_Erdos241_erdos_241_R1

namespace OMA.R_Erdos241_erdos_241_R1_H2_R2

open Filter Finset Asymptotics

/-- Cauchy-Schwarz on the N bins containing L |A|³ shifted triples. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (N L : ℕ), 0 < N →
    let count := fun i r : ℕ =>
      (((A ×ˢ A ×ˢ A).filter fun t =>
        (t.1 + t.2.1 + t.2.2 + i) % N = r).card : ℝ)
    ((L : ℝ) * (A.card : ℝ)^3)^2 ≤ N * (∑ r ∈ range N, (∑ i ∈ range L, count i r) ^ 2)

/-- For equal shifts there are at most three integer lifts per residue
and at most six permutations per lift. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (N L : ℕ), 0 < N → A ⊆ Icc 1 N → (∀ m₁ m₂ : Multiset ℕ, m₁.card = 3 → m₂.card = 3 →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂) →
    let count := fun i r : ℕ =>
      (((A ×ˢ A ×ˢ A).filter fun t =>
        (t.1 + t.2.1 + t.2.2 + i) % N = r).card : ℝ)
    (∑ r ∈ range N, ∑ i ∈ range L, (count i r) ^ 2) ≤ 18 * L * (A.card : ℝ)^3

/-- Open local correlation estimate. For dense sets find a short window
where collisions between different shifts average at most (1+δ)|A|³
with normalization L². The lower cutoff absorbs equal-shift collisions. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Icc 1 N → (∀ m₁ m₂ : Multiset ℕ, m₁.card = 3 → m₂.card = 3 →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂) → (N : ℝ) ≤ (A.card : ℝ)^3 →
    let count := fun i r : ℕ =>
      (((A ×ˢ A ×ˢ A).filter fun t =>
        (t.1 + t.2.1 + t.2.2 + i) % N = r).card : ℝ)
    ∃ L : ℕ, 18 ≤ δ * L ∧ (L : ℝ) ≤ δ * N ∧
      (∑ r ∈ range N, (∑ i ∈ range L, count i r) ^ 2) - (∑ r ∈ range N, ∑ i ∈ range L, (count i r) ^ 2) ≤ (1 + δ) * (L : ℝ)^2 * (A.card : ℝ)^3

theorem main : H1 → H2 → H3 → OMA.R_Erdos241_erdos_241_R1.H2 := by
  classical
  intro h₁ h₂ h₃
  let p : ℕ → ℝ := fun n => (n : ℝ) ^ ((1 : ℝ) / 3)
  have bound (c : ℝ) (hc : 0 < c) :
      ∀ᶠ n : ℕ in atTop, (Erdos241.f n 3 : ℝ) ≤ (1 + c) * p n := by
    filter_upwards [h₃ c hc, eventually_gt_atTop 0] with n h hn
    have hp : 0 < p n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have he : p n ^ 3 = (n : ℝ) := by
      unfold p
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    suffices ∀ A : Finset ℕ, A ⊆ Icc 1 n → (∀ m₁ m₂ : Multiset ℕ, m₁.card = 3 → m₂.card = 3 →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂) →
        (A.card : ℝ) ≤ (1 + c) * p n by
      unfold Erdos241.f
      rw [← Nat.le_floor_iff (by positivity), Finset.sup_le_iff]
      intro A hA
      obtain ⟨ha, hb⟩ := mem_filter.mp hA
      exact (Nat.le_floor_iff (by positivity)).mpr (this A (mem_powerset.mp ha) hb)
    intro A ha hb
    by_contra! hlarge
    have hcube := pow_lt_pow_left₀ hlarge (by positivity) (by decide : (3 : ℕ) ≠ 0)
    rw [mul_pow, he] at hcube
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hx : (1 + 2*c) * n < (A.card : ℝ)^3 := by
      apply lt_trans _ hcube
      apply mul_lt_mul_of_pos_right _ hn'
      nlinarith [sq_nonneg c, pow_pos hc 3]
    have hd : (n : ℝ) ≤ (A.card : ℝ)^3 := by nlinarith
    obtain ⟨L, hl, _, hu⟩ := h A ha hb hd
    have hl' : (0 : ℝ) < L := by by_contra! hle; nlinarith
    have hm : 0 < (A.card : ℝ)^3 := hn'.trans_le hd
    have hdia := h₂ A n L hn ha hb
    have ht := mul_le_mul_of_nonneg_right hl (show 0 ≤ (L : ℝ) * (A.card : ℝ)^3 by positivity)
    have hub : let count := fun i r : ℕ =>
      (((A ×ˢ A ×ˢ A).filter fun t =>
        (t.1 + t.2.1 + t.2.2 + i) % n = r).card : ℝ)
    (∑ r ∈ range n, (∑ i ∈ range L, count i r) ^ 2) ≤ (1 + 2*c) * (L : ℝ)^2 * (A.card : ℝ)^3 := by
      dsimp only at hu hdia ⊢
      linarith only [hu, hdia, ht]
    have hlow := (h₁ A n L hn).trans (mul_le_mul_of_nonneg_left hub hn'.le)
    have hbad := mul_lt_mul_of_pos_right hx (show 0 < (L : ℝ)^2 * (A.card : ℝ)^3 by positivity)
    linarith only [hlow, hbad]
  refine ⟨fun n => max 0 ((Erdos241.f n 3 : ℝ) / p n - 1), isLittleO_iff.mpr ?_, ?_⟩
  · intro c hc
    filter_upwards [bound c hc, eventually_gt_atTop 0] with n h hn
    have hp : 0 < p n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    rw [norm_one, mul_one, Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le hc.le (by linarith [(div_le_iff₀ hp).mpr h])
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < p n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    apply (div_le_iff₀ hp).mp
    linarith [le_max_right (0 : ℝ) ((Erdos241.f n 3 : ℝ) / p n - 1)]

end OMA.R_Erdos241_erdos_241_R1_H2_R2
