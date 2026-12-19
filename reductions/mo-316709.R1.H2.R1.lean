import OMAReductions.R_mo_316709_R1
import Mathlib

/-! In a smallest counterexample, deleting any coset leaves a pair whose
index gcd is exactly one below the size of the original family. These pairs
have at least three distinct endpoints. After dividing the indices at
these endpoints by their common divisor, the resulting indices are
pairwise coprime. The coset-size budget also forces two indices at least as
large as the family size. They must be incomparable under divisibility.
The base cases are the ones treated by Wan-Jie Zhu, arXiv:0807.2207. -/

namespace DisjointCosetsLargeIndices

open scoped Pointwise

theorem sum_card_le {G : Type*} [Group G] [Finite G] {k : ℕ}
    (H : Fin k → Subgroup G) (a : Fin k → G)
    (disjoint : Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G)))) :
    (∑ i, Nat.card (H i)) ≤ Nat.card G := by
  let C (i : Fin k) : Set G := a i • (H i : Set G)
  have union_card := Set.ncard_iUnion_of_finite (s := C) (fun i => Set.toFinite (C i)) disjoint
  have coset_card (i : Fin k) : (C i).ncard = Nat.card (H i) :=
    Nat.card_congr (Subgroup.leftCosetEquivSubgroup (s := H i) (a i))
  rw [finsum_eq_sum_of_fintype] at union_card
  simp only [coset_card] at union_card
  rw [← union_card]
  exact Set.ncard_le_card _

/-- After omitting any coset, some remaining subgroup has index at least the original family size. -/
theorem exists_large_index_ne {G : Type*} [Group G] [Finite G] {k : ℕ} (hk : 2 ≤ k)
    (H : Fin k → Subgroup G) (a : Fin k → G)
    (disjoint : Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))))
    (t : Fin k) : ∃ i : Fin k, i ≠ t ∧ k ≤ (H i).index := by
  classical
  by_contra! small
  have total := sum_card_le H a disjoint
  have positive : 0 < Nat.card (H t) := Nat.card_pos
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t)] at total
  have strict : (∑ i ∈ Finset.univ.erase t, Nat.card (H i)) < Nat.card G := by
    omega
  have lower : (∑ _i ∈ Finset.univ.erase t, Nat.card G) ≤
      ∑ i ∈ Finset.univ.erase t, (k - 1) * Nat.card (H i) := by
    apply Finset.sum_le_sum
    intro i hi
    have index_le : (H i).index ≤ k - 1 := by
      have := small i (Finset.mem_erase.mp hi).1
      omega
    rw [← (H i).index_mul_card]
    exact Nat.mul_le_mul_right _ index_le
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ t),
    Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum] at lower
  exact (not_lt_of_ge lower) (Nat.mul_lt_mul_of_pos_left strict (by omega))

theorem two_large_indices {G : Type*} [Group G] [Finite G] {k : ℕ} (hk : 2 ≤ k)
    (H : Fin k → Subgroup G) (a : Fin k → G)
    (disjoint : Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G)))) :
    ∃ i j : Fin k, i < j ∧ k ≤ (H i).index ∧ k ≤ (H j).index := by
  obtain ⟨i, _, hi⟩ := exists_large_index_ne hk H a disjoint ⟨0, by omega⟩
  obtain ⟨j, hji, hj⟩ := exists_large_index_ne hk H a disjoint i
  rcases lt_or_gt_of_ne hji with h | h
  · exact ⟨j, i, h, hj, hi⟩
  · exact ⟨i, j, h, hi, hj⟩

end DisjointCosetsLargeIndices

namespace OMA.R_mo_316709_R1_H2_R1

open scoped Pointwise

/-- Zhu's cases of three or four cosets, specialized to finite groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (k : ℕ), 2 < k → k ≤ 4 →
    ∀ (H : Fin k → Subgroup G) (a : Fin k → G),
    Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) →
    ∃ i j : Fin k, i < j ∧ k ≤ Nat.gcd (H i).index (H j).index

/-- The residual families have the deletion property, three pairwise
coprime index quotients, and two incomparable indices at least n+1. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ), 4 ≤ n →
    ∀ (H : Fin (n + 1) → Subgroup G) (a : Fin (n + 1) → G),
    Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) →
    (∀ t : Fin (n + 1), ∃ i j : Fin (n + 1), i < j ∧ i ≠ t ∧ j ≠ t ∧
      Nat.gcd (H i).index (H j).index = n) →
    (∃ i j l : Fin (n + 1), i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      n ∣ (H i).index ∧ n ∣ (H j).index ∧ n ∣ (H l).index ∧
      Nat.Coprime ((H i).index / n) ((H j).index / n) ∧
      Nat.Coprime ((H i).index / n) ((H l).index / n) ∧
      Nat.Coprime ((H j).index / n) ((H l).index / n)) →
    (∃ u v : Fin (n + 1), u < v ∧ n + 1 ≤ (H u).index ∧ n + 1 ≤ (H v).index ∧
      ¬ ((H u).index ∣ (H v).index) ∧ ¬ ((H v).index ∣ (H u).index)) →
    ∃ i j : Fin (n + 1), i < j ∧ n + 1 ≤ Nat.gcd (H i).index (H j).index

theorem three_multiples {n : ℕ} (d : Fin (n + 1) → ℕ)
    (after_delete : ∀ t : Fin (n + 1), ∃ i j : Fin (n + 1),
      i < j ∧ i ≠ t ∧ j ≠ t ∧ Nat.gcd (d i) (d j) = n) :
    ∃ i j l : Fin (n + 1), i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      n ∣ d i ∧ n ∣ d j ∧ n ∣ d l := by
  obtain ⟨i, j, hij, _, _, eq⟩ := after_delete 0
  have di : n ∣ d i := by simpa only [eq] using Nat.gcd_dvd_left (d i) (d j)
  have dj : n ∣ d j := by simpa only [eq] using Nat.gcd_dvd_right (d i) (d j)
  obtain ⟨r, s, hrs, hri, hsi, eq'⟩ := after_delete i
  by_cases hrj : r = j
  · have hjs : j ≠ s := hrj ▸ ne_of_lt hrs
    have ds : n ∣ d s := by simpa only [eq'] using Nat.gcd_dvd_right (d r) (d s)
    exact ⟨i, j, s, ne_of_lt hij, hsi.symm, hjs, di, dj, ds⟩
  · have dr : n ∣ d r := by simpa only [eq'] using Nat.gcd_dvd_left (d r) (d s)
    exact ⟨i, j, r, ne_of_lt hij, hri.symm, (fun h => hrj h.symm), di, dj, dr⟩

private theorem quotient_coprime {n x y : ℕ} (pos : 0 < x)
    (nx : n ∣ x) (ny : n ∣ y) (upper : Nat.gcd x y < n + 1) :
    Nat.Coprime (x / n) (y / n) := by
  have gcd_pos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y pos
  have lower := Nat.le_of_dvd gcd_pos (Nat.dvd_gcd nx ny)
  have eq : Nat.gcd x y = n := by omega
  rw [← eq]
  exact Nat.coprime_div_gcd_div_gcd gcd_pos

theorem main : H1 → H2 → OMA.R_mo_316709_R1.H2 := by
  intro small large G _ _ k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk H a disjoint
    by_cases low : k ≤ 4
    · exact small G k hk low H a disjoint
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    by_contra not_found
    have upper (i j : Fin (n + 1)) (hij : i < j) :
        Nat.gcd (H i).index (H j).index < n + 1 :=
      lt_of_not_ge fun he => not_found ⟨i, j, hij, he⟩
    have delete (t : Fin (n + 1)) : ∃ i j : Fin (n + 1), i < j ∧ i ≠ t ∧ j ≠ t ∧
        Nat.gcd (H i).index (H j).index = n := by
      have subdisj : Pairwise (fun i j : Fin n =>
          Disjoint (a (t.succAbove i) • (H (t.succAbove i) : Set G))
            (a (t.succAbove j) • (H (t.succAbove j) : Set G))) :=
        fun _ _ hne => disjoint ((Fin.strictMono_succAbove t).injective.ne hne)
      obtain ⟨i, j, hij, lower⟩ := ih n (Nat.lt_succ_self n) (by omega)
        (fun i => H (t.succAbove i)) (fun i => a (t.succAbove i)) subdisj
      have order := Fin.strictMono_succAbove t hij
      have cap := upper _ _ order
      exact ⟨t.succAbove i, t.succAbove j, order, Fin.succAbove_ne t i, Fin.succAbove_ne t j,
        by omega⟩
    obtain ⟨i, j, l, hij, hil, hjl, di, dj, dl⟩ :=
      three_multiples (fun t => (H t).index) delete
    have pair {u v : Fin (n + 1)} (hne : u ≠ v) (du : n ∣ (H u).index)
        (dv : n ∣ (H v).index) : Nat.Coprime ((H u).index / n) ((H v).index / n) := by
      have hp : 0 < (H u).index :=
        Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      apply quotient_coprime hp du dv
      rcases lt_or_gt_of_ne hne with huv | hvu
      · exact upper _ _ huv
      · simpa only [Nat.gcd_comm] using upper _ _ hvu
    obtain ⟨u, v, huv, hu, hv⟩ :=
      DisjointCosetsLargeIndices.two_large_indices (by omega) H a disjoint
    have uv : ¬ ((H u).index ∣ (H v).index) := by
      intro dvd
      exact (not_le_of_gt (upper u v huv)) (by simpa only [Nat.gcd_eq_left dvd] using hu)
    have vu : ¬ ((H v).index ∣ (H u).index) := by
      intro dvd
      exact (not_le_of_gt (upper u v huv)) (by simpa only [Nat.gcd_eq_right dvd] using hv)
    exact not_found (large G n (by omega) H a disjoint delete
      ⟨i, j, l, hij, hil, hjl, di, dj, dl, pair hij di dj, pair hil di dl, pair hjl dj dl⟩
      ⟨u, v, huv, hu, hv, uv, vu⟩)

end OMA.R_mo_316709_R1_H2_R1
