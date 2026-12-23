import OMAReductions.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1

namespace OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1_H2_R1

open Finset EuclideanGeometry

/-- A line containing m + 1 points supplies at least m distances. -/
def H1 : Prop :=
  ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))) (f : ℝ → EuclideanSpace ℝ (Fin 2)),
    Isometry f → ∀ S : Finset ℝ, (∀ x ∈ S, f x ∈ P) →
      S.card - 1 ≤ distinctDistances P

/-- Only dyadic configurations are needed. Every line must fall strictly below
the threshold at which its distances alone suffice. -/
def H2 : Prop :=
  ∃ C K : ℕ, 1 ≤ C ∧ ∀ k : ℕ, K ≤ k →
    ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = 2 * 2 ^ k →
      (∀ f : ℝ → EuclideanSpace ℝ (Fin 2), Isometry f →
        ∀ S : Finset ℝ, (∀ x ∈ S, f x ∈ P) →
          k * (S.card - 1) ^ 2 < (2 ^ k) ^ 2) →
      (2 ^ k) ^ 2 ≤ C * k * (distinctDistances P) ^ 2

theorem line_bound : H1 := by
  classical
  intro P f hf S hs
  obtain h | h := S.eq_empty_or_nonempty
  · simp [h]
  let a := S.min' h
  have ha : a ∈ S := S.min'_mem h
  rw [← card_erase_of_mem ha]
  apply Finset.card_le_card_of_injOn (fun x => dist (f x) (f a))
  · intro x hx
    obtain ⟨hne, hx'⟩ := mem_erase.mp hx
    exact mem_image.mpr ⟨(f x, f a), mem_offDiag.mpr
      ⟨hs x hx', hs a ha, hf.injective.ne hne⟩, rfl⟩
  · intro x hx y hy he
    change dist (f x) (f a) = dist (f y) (f a) at he
    have ax : a ≤ x := S.min'_le x (mem_erase.mp hx).2
    have ay : a ≤ y := S.min'_le y (mem_erase.mp hy).2
    rw [hf.dist_eq, hf.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr ax), abs_of_nonneg (sub_nonneg.mpr ay)] at he
    linarith only [he]

theorem main : H1 → H2 → OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1.H2 := by
  intro lines sparse
  obtain ⟨C, K, hc, h⟩ := sparse
  refine ⟨4 * C, 2 ^ K, by omega, ?_⟩
  intro n hn
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  let k := Nat.log 2 n
  have hk : K ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by positivity : n ≠ 0)).mpr hn
  obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq (EuclideanSpace ℝ (Fin 2)) (2 * n)
  obtain ⟨Q, hQ, hm⟩ := Nat.sInf_mem (s := {m | ∃ points : Finset (EuclideanSpace ℝ (Fin 2)),
    points.card = 2 * n ∧ distinctDistances points = m}) ⟨_, A, hA, rfl⟩
  have hsize : 2 * 2 ^ k ≤ Q.card := by
    rw [hQ]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by positivity))
  obtain ⟨P, hp, hcard⟩ := Finset.exists_subset_card_eq hsize
  have hd : distinctDistances P ≤ distinctDistances Q := by
    apply Finset.card_le_card
    apply Finset.image_mono
    intro p hp'
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hp'
    exact mem_offDiag.mpr ⟨hp hx, hp hy, hne⟩
  have bound : (2 ^ k) ^ 2 ≤ C * k * (distinctDistances P) ^ 2 := by
    by_contra! bad
    apply bad.not_ge
    apply h k hk P hcard
    intro f hf S hs
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_mul_of_pos_left k hc)
      (Nat.pow_le_pow_left (lines P f hf S hs) 2)) bad
  have hu : n ≤ 2 * 2 ^ k := by
    rw [mul_comm, ← pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  calc
    n ^ 2 ≤ (2 * 2 ^ k) ^ 2 := Nat.pow_le_pow_left hu 2
    _ = 4 * (2 ^ k) ^ 2 := by ring
    _ ≤ 4 * (C * k * (distinctDistances Q) ^ 2) :=
      Nat.mul_le_mul_left 4 (bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)))
    _ = _ := by rw [hm]; simp only [Nat.mul_assoc]; rfl

end OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1_H2_R1
