import OMAReductions.R_oeis_a263321_R1
import Mathlib

-- Reduction oeis-a263321.R1.H3.R1: tighten occupancy bound using even half-values,
-- eliminate n = 8, 9, 10 via a(10) <= 19 and evenCount(8) = 5,
-- and split the remaining 4 | a(n) case by 2-adic valuation (a(n) % 8 = 4 vs 8 | a(n)).

namespace OMA.R_oeis_a263321_R1_H3_R1

open OMA.S_oeis_a263321

private theorem evenValue {k : ℕ} (hk : 1 ≤ k) :
    Even (Nat.totient k * Nat.primeCounting (k ^ 2)) := by
  by_cases h : 2 < k
  · exact (Nat.totient_even h).mul_right _
  · interval_cases k <;> decide +kernel

private theorem doubleHalf {k : ℕ} (hk : 1 ≤ k) :
    Nat.totient k * Nat.primeCounting (k ^ 2) =
      2 * ((Nat.totient k * Nat.primeCounting (k ^ 2)) / 2) := by
  obtain ⟨d, hd⟩ := evenValue hk
  omega

private theorem four_dvd_of_even_half {k : ℕ} (hk : 1 ≤ k)
    (he : Even ((Nat.totient k * Nat.primeCounting (k ^ 2)) / 2)) :
    4 ∣ Nat.totient k * Nat.primeCounting (k ^ 2) := by
  have hd := doubleHalf hk
  obtain ⟨t, ht⟩ := he
  exact ⟨t, by omega⟩

private theorem goodAtLeast {n : ℕ} (h : 0 < a n) :
    0 < a n ∧ Set.InjOn (fun k => Nat.totient k * Nat.primeCounting (k ^ 2) % a n)
      (Finset.Icc 1 n : Set ℕ) := by
  by_cases hne : {m : ℕ | 0 < m ∧
      Set.InjOn (fun k => Nat.totient k * Nat.primeCounting (k ^ 2) % m)
        (Finset.Icc 1 n : Set ℕ)}.Nonempty
  · exact Nat.sInf_mem hne
  · change 0 < sInf {m : ℕ | 0 < m ∧
        Set.InjOn (fun k => Nat.totient k * Nat.primeCounting (k ^ 2) % m)
          (Finset.Icc 1 n : Set ℕ)} at h
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty] at h
    omega

private theorem four_mul_evenCount_le {n : ℕ} (hpos : 0 < a n) (hfour : 4 ∣ a n) :
    4 * ((Finset.Icc 1 n).filter
      (fun k => Even ((Nat.totient k * Nat.primeCounting (k ^ 2)) / 2))).card ≤ a n := by
  obtain ⟨e, he⟩ := hfour
  have he_pos : 0 < e := by omega
  have hg := (goodAtLeast hpos).2
  rw [he] at hg
  let S : Finset ℕ := (Finset.Icc 1 n).filter
    (fun k => Even ((Nat.totient k * Nat.primeCounting (k ^ 2)) / 2))
  let h : ℕ → ℕ := fun k => (Nat.totient k * Nat.primeCounting (k ^ 2) / 4) % e
  have hinj : Set.InjOn h (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxS := Finset.mem_filter.mp hx
    have hyS := Finset.mem_filter.mp hy
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hxS.1).1
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hyS.1).1
    have hx4 : 4 ∣ Nat.totient x * Nat.primeCounting (x ^ 2) :=
      four_dvd_of_even_half hx1 hxS.2
    have hy4 : 4 ∣ Nat.totient y * Nat.primeCounting (y ^ 2) :=
      four_dvd_of_even_half hy1 hyS.2
    apply hg (Finset.mem_coe.mpr hxS.1) (Finset.mem_coe.mpr hyS.1)
    change Nat.totient x * Nat.primeCounting (x ^ 2) ≡
      Nat.totient y * Nat.primeCounting (y ^ 2) [MOD 4 * e]
    have hm : Nat.totient x * Nat.primeCounting (x ^ 2) / 4 ≡
        Nat.totient y * Nat.primeCounting (y ^ 2) / 4 [MOD e] := hxy
    have hm4 := hm.mul_left' 4
    rwa [Nat.mul_div_cancel' hx4, Nat.mul_div_cancel' hy4] at hm4
  have hsub : S.image h ⊆ Finset.range e := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (Nat.mod_lt _ he_pos)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_iff.mpr hinj, Finset.card_range] at hcard
  change 4 * S.card ≤ a n
  omega

private theorem val_le_10 {k : ℕ} (hk : k ≤ 10) :
    Nat.totient k * Nat.primeCounting (k ^ 2) =
      [0, 0, 2, 8, 12, 36, 22, 90, 72, 132, 100][k]! := by
  interval_cases k <;> decide +kernel

private theorem good_10_19 :
    0 < 19 ∧ Set.InjOn (fun k => Nat.totient k * Nat.primeCounting (k ^ 2) % 19)
      (Finset.Icc 1 10 : Set ℕ) := by
  refine ⟨by decide, ?_⟩
  intro x hx y hy hxy
  obtain ⟨hx1, hx10⟩ := Finset.mem_Icc.mp hx
  obtain ⟨hy1, hy10⟩ := Finset.mem_Icc.mp hy
  change Nat.totient x * Nat.primeCounting (x ^ 2) % 19 =
    Nat.totient y * Nat.primeCounting (y ^ 2) % 19 at hxy
  rw [val_le_10 hx10, val_le_10 hy10] at hxy
  interval_cases x <;> interval_cases y <;> (try rfl) <;> simp_all

private theorem a_le_19 {n : ℕ} (hn : n ≤ 10) : a n ≤ 19 := by
  apply Nat.sInf_le
  refine ⟨good_10_19.1, ?_⟩
  exact good_10_19.2.mono (by
    intro k hk
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hn⟩)

private theorem evenCount_ge_five {n : ℕ} (hn : 8 ≤ n) :
    5 ≤ ((Finset.Icc 1 n).filter
      (fun k => Even ((Nat.totient k * Nat.primeCounting (k ^ 2)) / 2))).card := by
  have hsub : ({1, 3, 4, 5, 8} : Finset ℕ) ⊆ (Finset.Icc 1 n).filter
      (fun k => Even ((Nat.totient k * Nat.primeCounting (k ^ 2)) / 2)) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · rw [val_le_10 (by omega)]; decide
    · rw [val_le_10 (by omega)]; decide
    · rw [val_le_10 (by omega)]; decide
    · rw [val_le_10 (by omega)]; decide
    · rw [val_le_10 (by omega)]; decide
  calc
    5 = ({1, 3, 4, 5, 8} : Finset ℕ).card := by decide
    _ ≤ _ := Finset.card_le_card hsub

def H1 : Prop :=
  ∀ n : ℕ, 10 < n →
    4 * ((Finset.Icc 1 n).filter
      (fun k => Even ((Nat.totient k * Nat.primeCounting (k ^ 2)) / 2))).card ≤ a n →
    a n % 8 = 4 →
    False

def H2 : Prop :=
  ∀ n : ℕ, 10 < n →
    4 * ((Finset.Icc 1 n).filter
      (fun k => Even ((Nat.totient k * Nat.primeCounting (k ^ 2)) / 2))).card ≤ a n →
    8 ∣ a n →
    False

theorem main : H1 → H2 → OMA.R_oeis_a263321_R1.H3 := by
  intro h1 h2 n h7 hmin hfour
  have hpos : 0 < a n := by omega
  have hle : 4 * ((Finset.Icc 1 n).filter
      (fun k => Even ((Nat.totient k * Nat.primeCounting (k ^ 2)) / 2))).card ≤ a n :=
    four_mul_evenCount_le hpos hfour
  by_cases h10 : 10 < n
  · by_cases h8 : 8 ∣ a n
    · exact h2 n h10 hle h8
    · exact h1 n h10 hle (by omega)
  · have ha_le : a n ≤ 19 := a_le_19 (by omega)
    have hec : 5 ≤ ((Finset.Icc 1 n).filter
        (fun k => Even ((Nat.totient k * Nat.primeCounting (k ^ 2)) / 2))).card :=
      evenCount_ge_five (by omega)
    omega

end OMA.R_oeis_a263321_R1_H3_R1
