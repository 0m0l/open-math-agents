import OMAReductions.R_Erdos241_erdos_241_variants_generalization_R2

namespace OMA.R_Erdos241_erdos_241_variants_generalization_R2_H2_R1

open Filter Finset

/-- Consequence of the prime number theorem by bracketing the r-th root. -/
def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ r ≤ N ∧ N ≤ q ^ r ∧
      (q : ℝ) ≤ (1 + δ) * p

/-- Finite Bose–Chowla construction, only for prime field sizes. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ p : ℕ, p.Prime →
    ∃ A : Finset ℕ, A ⊆ Icc 1 (p ^ r) ∧ A.card = p ∧
      ∀ s t : Multiset ℕ, s.card = r → t.card = r →
        (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) → s.sum = t.sum → s = t

/-- The remaining sharp packing problem on the sparse sequence of prime powers. -/
def H3 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ δ : ℝ, 0 < δ → ∀ᶠ q : ℕ in atTop,
    q.Prime → ∀ A : Finset ℕ, A ⊆ Icc 1 (q ^ r) →
      (1 + δ) * q < (A.card : ℝ) →
        ∃ s t : Multiset ℕ, s.card = r ∧ t.card = r ∧
          (∀ x ∈ s, x ∈ A) ∧ (∀ x ∈ t, x ∈ A) ∧ s.sum = t.sum ∧ s ≠ t

theorem main : H1 → H2 → H3 → OMA.R_Erdos241_erdos_241_variants_generalization_R2.H2 := by
  classical
  intro gaps build collide r hr ε he he'
  have hd : 0 < ε / 3 := by positivity
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 (collide r hr _ hd)
  filter_upwards [gaps r hr _ hd, eventually_ge_atTop (Q ^ r)] with N hN hlarge
  obtain ⟨p, q, hp, hq, hpn, hnq, hgap⟩ := hN
  have hQq : Q ≤ q := by
    by_contra! h
    exact (Nat.pow_lt_pow_left h (by omega : r ≠ 0)).not_ge (hlarge.trans hnq)
  have lower : p ≤ Erdos241.f N r := by
    obtain ⟨A, hA, hc, hs⟩ := build r hr p hp
    unfold Erdos241.f
    exact hc.ge.trans (Finset.le_sup (f := Finset.card)
      (mem_filter.mpr ⟨mem_powerset.mpr (hA.trans (Icc_subset_Icc le_rfl hpn)), hs⟩))
  have upper : (Erdos241.f N r : ℝ) ≤ (1 + ε / 3) * q := by
    rw [← Nat.le_floor_iff (by positivity)]
    unfold Erdos241.f
    apply Finset.sup_le
    intro A hA
    obtain ⟨hsub, hs⟩ := mem_filter.mp hA
    rw [Nat.le_floor_iff (by positivity)]
    by_contra! h
    obtain ⟨s, t, h₁, h₂, h₃, h₄, h₅, hne⟩ :=
      hQ q hQq hq A ((mem_powerset.mp hsub).trans (Icc_subset_Icc le_rfl hnq)) h
    exact hne (hs s t h₁ h₂ h₃ h₄ h₅)
  have hl : (1 - ε) * q ≤ (Erdos241.f N r : ℝ) := calc
    _ ≤ (1 - ε) * ((1 + ε / 3) * p) := by gcongr
    _ = ((1 - ε) * (1 + ε / 3)) * p := by ring
    _ ≤ 1 * (p : ℝ) := by gcongr; nlinarith
    _ ≤ _ := by rw [one_mul]; exact_mod_cast lower
  have hu : (Erdos241.f N r : ℝ) ≤ (1 + ε) * p := calc
    _ ≤ (1 + ε / 3) * ((1 + ε / 3) * p) := upper.trans (by gcongr)
    _ = ((1 + ε / 3) * (1 + ε / 3)) * p := by ring
    _ ≤ _ := by gcongr; nlinarith
  have hnp : (p : ℝ) ^ r ≤ N := by exact_mod_cast hpn
  have hnq' : (N : ℝ) ≤ (q : ℝ) ^ r := by exact_mod_cast hnq
  constructor
  · calc
      _ ≤ (1 - ε) ^ r * (q : ℝ) ^ r := by gcongr
      _ ≤ _ := by rw [← mul_pow]; gcongr
  · calc
      _ ≤ ((1 + ε) * (p : ℝ)) ^ r := by gcongr
      _ ≤ _ := by rw [mul_pow]; gcongr

end OMA.R_Erdos241_erdos_241_variants_generalization_R2_H2_R1
