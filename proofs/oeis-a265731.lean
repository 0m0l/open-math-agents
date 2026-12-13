import OMAStatements.S_oeis_a265731
import Mathlib

theorem Yexp (a m x : ℕ) (ha : 0 < a) (hx : 1 < x) (hm : a ^ x ≤ m) (hm2 : 2 ≤ m) :
    ∃ x' ∈ Finset.Icc 2 m, a ^ x' = a ^ x := by
  by_cases h1 : a = 1
  · subst h1
    refine ⟨2, Finset.mem_Icc.2 ⟨le_rfl, ?_⟩, by simp⟩
    exact hm2
  · refine ⟨x, Finset.mem_Icc.2 ⟨hx, ?_⟩, rfl⟩
    have h2 : 2 ^ x ≤ a ^ x := Nat.pow_le_pow_left (by omega) x
    have h3 := Nat.lt_two_pow_self (n := x)
    omega

theorem Ybq (m : ℕ) : OMA.S_oeis_a265731.Bounded m ↔ OMA.S_oeis_a265731.Qualifies m := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, x, hx, y, hy, z, hz, h1, h2⟩
    simp only [Finset.mem_Icc] at ha hb hc hx hy hz
    exact ⟨a, b, c, x, y, z, by omega, by omega, by omega, by omega, by omega, by omega, h1, h2⟩
  · rintro ⟨a, b, c, x, y, z, ha, hb, hc, hx, hy, hz, h1, h2⟩
    have hax : a ^ x ≥ 1 := Nat.one_le_pow _ _ ha
    have hby : b ^ y ≥ 1 := Nat.one_le_pow _ _ hb
    obtain ⟨x', hx', ex⟩ := Yexp a m x ha hx (by omega) (by omega)
    obtain ⟨y', hy', ey⟩ := Yexp b m y hb hy (by omega) (by omega)
    have hc2 : c ≠ 1 := by
      rintro rfl; simp at h1; omega
    have hz' : z ∈ Finset.Icc 2 m := by
      refine Finset.mem_Icc.2 ⟨hz, ?_⟩
      have h3 : 2 ^ z ≤ c ^ z := Nat.pow_le_pow_left (by omega) z
      have h4 := Nat.lt_two_pow_self (n := z)
      omega
    have hale : a ≤ m := by
      have := Nat.le_self_pow (by omega : x ≠ 0) a; omega
    have hble : b ≤ m := by
      have := Nat.le_self_pow (by omega : y ≠ 0) b; omega
    have hcle : c ≤ m := by
      have := Nat.le_self_pow (by omega : z ≠ 0) c; omega
    refine ⟨a, Finset.mem_Icc.2 ⟨ha, hale⟩, b, Finset.mem_Icc.2 ⟨hb, hble⟩,
      c, Finset.mem_Icc.2 ⟨hc, hcle⟩, x', hx', y', hy', z, hz', h1, ?_⟩
    rw [ex, ey]; exact h2

theorem OMA.solution : type_of% @OMA.S_oeis_a265731.main := by
  constructor
  · intro N
    refine ⟨Finset.pairwise_sort _ _, Finset.sort_nodup _ _, fun m => ?_⟩
    rw [OMA.S_oeis_a265731.termsThrough, Finset.mem_sort, Finset.mem_filter, Finset.mem_Icc,
      Ybq]
    constructor
    · rintro ⟨⟨-, h⟩, hq⟩; exact ⟨hq, h⟩
    · rintro ⟨hq, h⟩
      refine ⟨⟨?_, h⟩, hq⟩
      obtain ⟨a, b, c, x, y, z, ha, hb, hc, hx, hy, hz, h1, h2⟩ := hq
      have := Nat.one_le_pow x a ha
      omega
  · intro n hn
    rw [OMA.S_oeis_a265731.termsThrough, Finset.length_sort]
    have hsub : (Finset.Icc 1 n).image (fun k => 25 * k ^ 2) ⊆
        (Finset.Icc 1 (25 * n ^ 2)).filter OMA.S_oeis_a265731.Bounded := by
      intro m hm
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hk2 : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hk.2 2
      have hk1 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hkk : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
      refine ⟨3 * k, Finset.mem_Icc.2 ⟨by omega, by omega⟩, 4 * k,
        Finset.mem_Icc.2 ⟨by omega, by omega⟩, 5 * k, Finset.mem_Icc.2 ⟨by omega, by omega⟩,
        2, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, 2, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩,
        2, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, by ring, by ring⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective] at this
    · simpa using this
    · intro k l hkl
      simp only at hkl
      have : k ^ 2 = l ^ 2 := by omega
      exact Nat.pow_left_injective (by norm_num) this
