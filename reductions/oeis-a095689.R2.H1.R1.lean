import OMAReductions.R_oeis_a095689_R2

-- Reduction oeis-a095689.R2.H1.R1 of step oeis-a095689.R2.H1
-- Credit: @theopavlove

namespace OMA.R_oeis_a095689_R2_H1_R1

open Finset
open OMA.S_oeis_a095689 (A094870)

-- The two extremal problems concern only the support of the reflection map
-- (j,k) ↦ (2*k-j, 2*b(k)-b(j)), j < k. No condition about which values
-- have already been chosen is imposed on Y. The two orders of the off-diagonal
-- rectangle correspond to opposite signs of the extrapolation error.
def H1 : Prop := ∀ K : ℕ, 0 < K → ∃ M : ℕ, ∀ N ≥ M,
    ∀ X Y : Finset ℕ, X ⊆ Icc 1 N → Y ⊆ Icc 1 (2*N) → N/K < X.card →
    (∀ n ∈ X, ∀ t ∈ Y, t + N/K < n ∧
      ∃ i : ℕ, 0 < i ∧ 2*i < n ∧ 2*A094870 (n-i) = t + A094870 (n-2*i)) →
    Y.card ≤ N/K

def H2 : Prop := ∀ K : ℕ, 0 < K → ∃ M : ℕ, ∀ N ≥ M,
    ∀ X Y : Finset ℕ, X ⊆ Icc 1 N → Y ⊆ Icc 1 (2*N) → N/K < X.card →
    (∀ n ∈ X, ∀ t ∈ Y, n + N/K < t ∧
      ∃ i : ℕ, 0 < i ∧ 2*i < n ∧ 2*A094870 (n-i) = t + A094870 (n-2*i)) →
    Y.card ≤ N/K

-- Partition into 4*K buckets of width floor(q/4)+1.
lemma dense_window {K N q c : ℕ} (hK : 0 < K) (hq : q = N/K)
    (hc : c = q/(16*K)) (S : Finset ℕ) (hs : S ⊆ Icc 1 N) (hbig : q < S.card) :
    ∃ l : ℕ, ∃ X ⊆ S, c < X.card ∧ ∀ n ∈ X, l ≤ n ∧ n ≤ l + q/4 := by
  let d := q/4 + 1
  have hd : 0 < d := by omega
  have hdiv : N < (q+1)*K := (Nat.div_lt_iff_lt_mul hK).mp (by omega)
  have hbound : N < (4*K)*d := by
    calc
      N < (q+1)*K := hdiv
      _ ≤ (4*d)*K := Nat.mul_le_mul_right _ (by dsimp [d]; omega)
      _ = _ := by ring
  have hmap : ∀ n ∈ S, n/d ∈ range (4*K) := by
    intro n hn
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr
      (lt_of_le_of_lt (mem_Icc.mp (hs hn)).2 hbound))
  have hsize : (range (4*K)).card * c < S.card := by
    rw [card_range, hc]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_right _ (show 4*K ≤ 16*K by omega)).trans
      (Nat.mul_div_le q (16*K))) hbig
  obtain ⟨j, _, hj⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun n : ℕ => n/d) hmap hsize
  refine ⟨j*d, S.filter fun n => n/d = j, filter_subset _ _, hj, ?_⟩
  intro n hn
  have he := (mem_filter.mp hn).2
  have hl := Nat.div_mul_le_self n d
  have hu : n < (j+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  rw [Nat.add_mul, one_mul] at hu
  rw [he] at hl
  dsimp [d] at hu hl ⊢
  omega

-- The greedy blocker lemma of @parton69 in the imported parent reduction.
open private GreedyDisplacement.actualGreedy from OMAReductions.R_oeis_a095689_R2

theorem main : H1 → H2 → OMA.R_oeis_a095689_R2.H1 := by
  intro low high K hK
  let J := K*(16*K)
  have hJ : 0 < J := by unfold J; positivity
  obtain ⟨A, ha⟩ := low J hJ
  obtain ⟨B, hb⟩ := high J hJ
  refine ⟨max (max A B) (8*K), ?_⟩
  intro N hN
  let q := N/K
  let c := N/J
  have hq : 8 ≤ q := (Nat.le_div_iff_mul_le hK).mpr (by omega)
  have hc : c = q/(16*K) := (Nat.div_div_eq_div_mul N K (16*K)).symm
  have hsmall : 16*c ≤ q := by
    rw [hc]
    exact (Nat.mul_le_mul_right _ (show 16 ≤ 16*K by omega)).trans (Nat.mul_div_le _ _)
  let S := (Icc 1 N).filter fun n => n + q < A094870 n
  change S.card ≤ q
  by_contra! hmany
  obtain ⟨l, X, hxs, hx, hwin⟩ := dense_window hK rfl hc S (filter_subset _ _) hmany
  have hxN : X ⊆ Icc 1 N := hxs.trans (filter_subset _ _)
  have hl : l ≤ N := by
    obtain ⟨n, hn⟩ := card_pos.mp (by omega : 0 < X.card)
    exact (hwin n hn).1.trans (mem_Icc.mp (hxN hn)).2
  let U := (Icc 1 (l+q/4)).image A094870
  let D := Icc (l-c) (l+q/4+c)
  let Y := Icc 1 (l+q) \ (U ∪ D)
  have hY : Y ⊆ Icc 1 (2*N) := by
    have : q ≤ N := Nat.div_le_self _ _
    exact sdiff_subset.trans (Icc_subset_Icc le_rfl (by omega))
  have refls (n : ℕ) (hn : n ∈ X) (t : ℕ) (ht : t ∈ Y) :
      ∃ i : ℕ, 0 < i ∧ 2*i < n ∧ 2*A094870 (n-i) = t + A094870 (n-2*i) := by
    obtain ⟨htp, htn⟩ := mem_Icc.mp (mem_sdiff.mp ht).1
    have hnpos := (mem_Icc.mp (hxN hn)).1
    obtain ⟨hnl, hnr⟩ := hwin n hn
    have hout := (mem_filter.mp (hxs hn)).2
    rcases GreedyDisplacement.actualGreedy n t hnpos htp (by omega) with
      ⟨j,hj,e⟩ | block
    · obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
      exact ((mem_sdiff.mp ht).2 (mem_union_left D (mem_image.mpr
        ⟨j, mem_Icc.mpr ⟨hj1,by omega⟩,e⟩))).elim
    · exact block
  let L := Y.filter fun t => t+c < l
  let R := Y.filter fun t => l+q/4+c < t
  have hL : L.card ≤ c := by
    apply ha N (by omega) X L hxN ((filter_subset _ _).trans hY) hx
    intro n hn t ht
    obtain ⟨hy,he⟩ := mem_filter.mp ht
    exact ⟨lt_of_lt_of_le he (hwin n hn).1, refls n hn t hy⟩
  have hR : R.card ≤ c := by
    apply hb N (by omega) X R hxN ((filter_subset _ _).trans hY) hx
    intro n hn t ht
    obtain ⟨hy,he⟩ := mem_filter.mp ht
    exact ⟨lt_of_le_of_lt (Nat.add_le_add_right (hwin n hn).2 c) he, refls n hn t hy⟩
  have hsub : Y ⊆ L ∪ R := by
    intro t ht
    have hd : t ∉ D := fun h => (mem_sdiff.mp ht).2 (mem_union_right _ h)
    simp only [D, mem_Icc] at hd
    by_cases he : t+c < l
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,by omega⟩)
  have hy := (card_le_card hsub).trans (card_union_le L R)
  have hu : U.card ≤ l+q/4 := by
    simpa [Nat.card_Icc] using card_image_le (s := Icc 1 (l+q/4)) (f := A094870)
  have hd : D.card ≤ q/4 + 2*c + 1 := by
    simp only [D,Nat.card_Icc]
    omega
  have htotal : l+q - (U ∪ D).card ≤ Y.card := by
    simpa [Y,Nat.card_Icc] using le_card_sdiff (U ∪ D) (Icc 1 (l+q))
  have hun := card_union_le U D
  omega

end OMA.R_oeis_a095689_R2_H1_R1
