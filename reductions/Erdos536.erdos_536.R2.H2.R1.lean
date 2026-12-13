import OMAReductions.R_Erdos536_erdos_536_R2

/-!
Write each positive integer uniquely as d²b with b squarefree. For H1 the
fibres d > D cost at most N/D by summing N/d² and telescoping. Take D = 2k,
pigeonhole the remaining fibres, then split the large fibre into dyadic
intervals. Intervals below a fixed cutoff cost only a bounded number of points.
H2 asks for a union pattern in a single band of squarefree products.
-/

namespace OMA.R_Erdos536_erdos_536_R2_H2_R1

open Finset

private lemma union_prod (a b : ℕ) (ha : Squarefree a) (hb : Squarefree b) :
    a.lcm b = ∏ p ∈ a.primeFactors ∪ b.primeFactors, p := by
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd
    · have h := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
        (show a.primeFactors ⊆ a.primeFactors ∪ b.primeFactors from subset_union_left)
      rwa [Nat.prod_primeFactors_of_squarefree ha] at h
    · have h := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
        (show b.primeFactors ⊆ a.primeFactors ∪ b.primeFactors from subset_union_right)
      rwa [Nat.prod_primeFactors_of_squarefree hb] at h
  · have hn := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
    exact dvd_trans (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
      (union_subset (Nat.primeFactors_mono (Nat.dvd_lcm_left a b) hn)
        (Nat.primeFactors_mono (Nat.dvd_lcm_right a b) hn))) (Nat.prod_primeFactors_dvd _)

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ K : ℕ, 0 < K ∧ ∀ L : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ A : Finset ℕ, A ⊆ Icc 1 N → N ≤ k * A.card →
      ∃ d M : ℕ, 0 < d ∧ L ≤ M ∧ ∃ B : Finset ℕ, M ≤ K * B.card ∧
        ∀ b ∈ B, Squarefree b ∧ b ∈ Ioc M (2 * M) ∧ d^2 * b ∈ A

def H2 : Prop :=
  ∀ K : ℕ, 0 < K → ∃ L : ℕ, ∀ M ≥ L, ∀ F : Finset (Finset ℕ),
    M ≤ K * F.card →
    (∀ s ∈ F, (∀ p ∈ s, Nat.Prime p) ∧ (∏ p ∈ s, p) ∈ Ioc M (2 * M)) →
    ∃ x ∈ F, ∃ y ∈ F, ∃ z ∈ F, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x ∪ y = y ∪ z ∧ y ∪ z = x ∪ z

theorem main : H1 → H2 → OMA.R_Erdos536_erdos_536_R2.H2 := by
  intro extract pattern k hk
  obtain ⟨K, hK, h⟩ := extract k hk
  obtain ⟨L, hl⟩ := pattern K hK
  obtain ⟨N₀, hn⟩ := h L
  refine ⟨N₀, ?_⟩
  intro N hN A hA hd
  obtain ⟨d, M, hpos, hm, B, hc, hb⟩ := hn N hN A hA hd
  have hi : Set.InjOn Nat.primeFactors (B : Set ℕ) := by
    intro a ha b hbb he
    rw [← Nat.prod_primeFactors_of_squarefree (hb a ha).1, he,
      Nat.prod_primeFactors_of_squarefree (hb b hbb).1]
  have hf := hl M hm (B.image Nat.primeFactors) (by rwa [card_image_of_injOn hi])
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hu, hv⟩ := hf (by
    intro s hs
    obtain ⟨b, hbb, rfl⟩ := mem_image.mp hs
    exact ⟨fun p hp => (Nat.mem_primeFactors.mp hp).1, by
      rw [Nat.prod_primeFactors_of_squarefree (hb b hbb).1]
      exact (hb b hbb).2.1⟩)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hbb, rfl⟩ := mem_image.mp hy
  obtain ⟨c, hcc, rfl⟩ := mem_image.mp hz
  obtain ⟨sa, _, ma⟩ := hb a ha
  obtain ⟨sb, _, mb⟩ := hb b hbb
  obtain ⟨sc, _, mc⟩ := hb c hcc
  refine ⟨_, ma, _, mb, _, mc, ?_, ?_, ?_⟩
  · have inj : Function.Injective (fun n : ℕ => d^2 * n) :=
      fun _ _ he => Nat.eq_of_mul_eq_mul_left (pow_pos hpos 2) he
    have ab := inj.ne (ne_of_apply_ne Nat.primeFactors hxy)
    have ac := inj.ne (ne_of_apply_ne Nat.primeFactors hxz)
    have bc := inj.ne (ne_of_apply_ne Nat.primeFactors hyz)
    simp [ab, ac, bc]
  · rw [Nat.lcm_mul_left, Nat.lcm_mul_left, union_prod a b sa sb, union_prod b c sb sc, hu]
  · rw [Nat.lcm_mul_left, Nat.lcm_mul_left, union_prod b c sb sc, union_prod a c sa sc, hv]

end OMA.R_Erdos536_erdos_536_R2_H2_R1
