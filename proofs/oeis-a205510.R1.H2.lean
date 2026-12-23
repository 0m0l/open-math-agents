import OMAReductions.R_oeis_a205510_R1

-- Step oeis-a205510.R1.H2: hypothesis H2 of reduction oeis-a205510.R1
-- Credit: @PhantasticUniverse

namespace OeisA205510H2

private lemma proper_prime_pow_bounds {x : ℕ} (hpp : IsPrimePow x) (hnp : ¬ x.Prime) {B : ℕ}
    (hxB : x ≤ B) :
    ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = x ∧ p ≤ Nat.sqrt B ∧ k ≤ Nat.log 2 B := by
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, k, hp, hk_pos, hpk⟩ := hpp
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    rw [pow_one] at hpk
    exact hnp (hpk ▸ hp)
  have hp_sq : p * p ≤ B := by
    calc p * p = p ^ 2 := (sq p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      _ = x := hpk
      _ ≤ B := hxB
  have hp_le : p ≤ Nat.sqrt B := Nat.le_sqrt.mpr hp_sq
  have hk_pow : 2 ^ k ≤ B := by
    calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      _ = x := hpk
      _ ≤ B := hxB
  have hB_pos : B ≠ 0 := by
    have : 0 < 2 ^ k := by positivity
    omega
  have hk_le : k ≤ Nat.log 2 B := (Nat.le_log_iff_pow_le (by norm_num) hB_pos).mpr hk_pow
  exact ⟨p, k, hp, hk2, hpk, hp_le, hk_le⟩

theorem proper_prime_pow_card_le : OMA.R_oeis_a205510_R1.H2 := by
  intro N
  classical
  set B := 8 * N + 3
  set S1 := (Finset.Ioc N (2 * N)).filter fun m => IsPrimePow (4 * m + 1) ∧ ¬ Nat.Prime (4 * m + 1)
  set S2 := (Finset.Ioc N (2 * N)).filter fun m => IsPrimePow (4 * m + 3) ∧ ¬ Nat.Prime (4 * m + 3)
  have hsub : ((Finset.Ioc N (2 * N)).filter fun m =>
      (IsPrimePow (4 * m + 1) ∧ ¬ Nat.Prime (4 * m + 1)) ∨
      (IsPrimePow (4 * m + 3) ∧ ¬ Nat.Prime (4 * m + 3))) ⊆ S1 ∪ S2 := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_union, S1, S2] at hm ⊢
    rcases hm.2 with h | h
    · left; exact ⟨hm.1, h⟩
    · right; exact ⟨hm.1, h⟩
  have hcard_box : (Finset.Icc 0 (Nat.sqrt B) ×ˢ Finset.Icc 0 (Nat.log 2 B)).card =
      (Nat.sqrt B + 1) * (Nat.log 2 B + 1) := by
    simp [Finset.card_product]
  have hbound : ∀ (c : ℕ), c ≤ 3 →
      ((Finset.Ioc N (2 * N)).filter fun m =>
        IsPrimePow (4 * m + c) ∧ ¬ Nat.Prime (4 * m + c)).card ≤
        (Nat.sqrt B + 1) * (Nat.log 2 B + 1) := by
    intro c hc
    set S := (Finset.Ioc N (2 * N)).filter fun m =>
      IsPrimePow (4 * m + c) ∧ ¬ Nat.Prime (4 * m + c)
    rw [← hcard_box]
    have hmap : ∀ m ∈ S, ∃ pk ∈ Finset.Icc 0 (Nat.sqrt B) ×ˢ Finset.Icc 0 (Nat.log 2 B),
        pk.1 ^ pk.2 = 4 * m + c := by
      intro m hm
      simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hm
      obtain ⟨p, k, _, _, hpk, hp, hk⟩ :=
        proper_prime_pow_bounds hm.2.1 hm.2.2 (show 4 * m + c ≤ B by omega)
      exact ⟨(p, k), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp⟩,
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk⟩⟩, hpk⟩
    let f (m : ℕ) : ℕ × ℕ :=
      if hm : m ∈ S then (hmap m hm).choose else (0, 0)
    have hf_mem : ∀ m ∈ S, f m ∈ Finset.Icc 0 (Nat.sqrt B) ×ˢ Finset.Icc 0 (Nat.log 2 B) := by
      intro m hm
      simp only [f, dif_pos hm]
      exact (hmap m hm).choose_spec.1
    have hf_inj : Set.InjOn f S := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 : (f m₁).1 ^ (f m₁).2 = 4 * m₁ + c := by
        have hm₁' : m₁ ∈ S := Finset.mem_coe.mp hm₁
        simp only [f, dif_pos hm₁']; exact (hmap m₁ hm₁').choose_spec.2
      have h2 : (f m₂).1 ^ (f m₂).2 = 4 * m₂ + c := by
        have hm₂' : m₂ ∈ S := Finset.mem_coe.mp hm₂
        simp only [f, dif_pos hm₂']; exact (hmap m₂ hm₂').choose_spec.2
      rw [heq] at h1
      omega
    exact Finset.card_le_card_of_injOn f hf_mem hf_inj
  have h1 := hbound 1 (by omega)
  have h3 := hbound 3 (by omega)
  have hu : (S1 ∪ S2).card ≤ S1.card + S2.card := Finset.card_union_le S1 S2
  have hle := Finset.card_le_card hsub
  have hgoal : (S1 ∪ S2).card ≤ 2 * (Nat.sqrt B + 1) * (Nat.log 2 B + 1) := by
    calc (S1 ∪ S2).card ≤ S1.card + S2.card := hu
      _ ≤ (Nat.sqrt B + 1) * (Nat.log 2 B + 1) + (Nat.sqrt B + 1) * (Nat.log 2 B + 1) :=
          Nat.add_le_add h1 h3
      _ = 2 * (Nat.sqrt B + 1) * (Nat.log 2 B + 1) := by ring
  exact hle.trans hgoal

end OeisA205510H2

theorem OMA.solution : OMA.R_oeis_a205510_R1.H2 :=
  OeisA205510H2.proper_prime_pow_card_le
