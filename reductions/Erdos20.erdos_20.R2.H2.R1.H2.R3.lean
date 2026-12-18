import OMAReductions.R_Erdos20_erdos_20_R2_H2_R1

/-!
# Packing sets with small intersections before applying Ramsey's theorem

A maximal subfamily with pairwise overlaps below a quarter of the rank
covers the original family by large-overlap neighborhoods. Inside a largest
neighborhood, one of at most 2^m traces gives a large link. Strict spread
bounds that link and forces the packing to have exponential size.

The remaining extremal estimate concerns only intersecting families with
small pairwise overlaps. A disjoint subfamily already has empty kernel.
-/

namespace OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R3

open Finset

private lemma large_fiber {α β : Type} [DecidableEq β] (U : Finset α) (V : Finset β)
    (f : α → Finset β) (hV : V.Nonempty) (h : V ⊆ U.biUnion f) :
    ∃ a ∈ U, V.card ≤ U.card * (f a).card := by
  obtain ⟨b, hb⟩ := hV
  obtain ⟨x, hx, _⟩ := mem_biUnion.mp (h hb)
  obtain ⟨a, ha, hmax⟩ := exists_max_image U (fun i => (f i).card) ⟨x, hx⟩
  refine ⟨a, ha, (card_le_card h).trans (card_biUnion_le.trans ?_)⟩
  simpa only [sum_const, smul_eq_mul] using
    (sum_le_sum (s := U) (f := fun i => (f i).card) (g := fun _ => (f a).card) hmax)

private lemma pack {n m s : ℕ} (G : Finset (Finset (Fin n))) (hm : 2 ≤ m)
    (hs : 0 < s) (hne : G.Nonempty) (hu : ∀ A ∈ G, A.card = m)
    (hspread : ∀ T : Finset (Fin n), T.Nonempty →
      ((2 * s) ^ 4) ^ T.card * (G.filter (fun B => T ⊆ B)).card < G.card) :
    ∃ F ⊆ G, s ^ m < F.card ∧
      ∀ A ∈ F, ∀ B ∈ F, A ≠ B → 4 * (A ∩ B).card < m := by
  classical
  let P := fun F : Finset (Finset (Fin n)) =>
    ∀ A ∈ F, ∀ B ∈ F, A ≠ B → 4 * (A ∩ B).card < m
  obtain ⟨F, hF, hmax⟩ := exists_max_image (G.powerset.filter P) Finset.card
    ⟨∅, by simp [P]⟩
  obtain ⟨hsub, hpair⟩ := mem_filter.mp hF
  have hFG := mem_powerset.mp hsub
  refine ⟨F, hFG, ?_, hpair⟩
  let ball := fun A : Finset (Fin n) => G.filter (fun B => m ≤ 4 * (A ∩ B).card)
  have cover : G ⊆ F.biUnion ball := by
    intro B hB
    by_cases hb : B ∈ F
    · exact mem_biUnion.mpr ⟨B, hb, mem_filter.mpr ⟨hB, by rw [inter_self, hu B hB]; omega⟩⟩
    by_contra hmiss
    have small (A) (hA : A ∈ F) : 4 * (A ∩ B).card < m :=
      lt_of_not_ge fun h => hmiss (mem_biUnion.mpr ⟨A, hA, mem_filter.mpr ⟨hB, h⟩⟩)
    have hnew : P (insert B F) := by
      intro X hX Y hY hne'
      rcases mem_insert.mp hX with rfl | hx <;> rcases mem_insert.mp hY with rfl | hy
      · exact (hne' rfl).elim
      · rw [inter_comm]; exact small Y hy
      · exact small X hx
      · exact hpair X hx Y hy hne'
    have hle := hmax (insert B F) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hB, hFG⟩), hnew⟩)
    rw [card_insert_of_notMem hb] at hle
    omega
  obtain ⟨A, hA, hball⟩ := large_fiber F G ball hne cover
  have hpos := card_pos.mpr hne
  have hballne : (ball A).Nonempty := by
    apply card_pos.mp
    by_contra! hz
    rw [show (ball A).card = 0 by omega, mul_zero] at hball
    omega
  let U := A.powerset.filter (fun T => m ≤ 4 * T.card)
  let link := fun T : Finset (Fin n) => G.filter (fun B => T ⊆ B)
  have hcov : ball A ⊆ U.biUnion link := by
    intro B hB
    obtain ⟨hBG, ht⟩ := mem_filter.mp hB
    exact mem_biUnion.mpr ⟨A ∩ B, mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, ht⟩,
      mem_filter.mpr ⟨hBG, inter_subset_right⟩⟩
  obtain ⟨T, ht, hlink⟩ := large_fiber U (ball A) link hballne hcov
  have ht4 : m ≤ 4 * T.card := (mem_filter.mp ht).2
  have hub : U.card ≤ 2 ^ m := by
    have h := card_le_card (filter_subset (fun T => m ≤ 4 * T.card) A.powerset)
    rwa [card_powerset, hu A (hFG hA)] at h
  have hstrict := hspread T (card_pos.mp (by omega))
  by_contra! hsmall
  apply (not_lt_of_ge (a := G.card) (b := ((2*s)^4)^T.card * (link T).card) ?_) hstrict
  calc
    G.card ≤ F.card * (ball A).card := hball
    _ ≤ s ^ m * (2 ^ m * (link T).card) :=
      Nat.mul_le_mul hsmall (hlink.trans (Nat.mul_le_mul_right _ hub))
    _ = (2 * s) ^ m * (link T).card := by rw [mul_pow]; ring
    _ ≤ ((2*s)^4)^T.card * (link T).card := by
      rw [← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) ht4)

/-- A polynomial Ramsey bound for the disjointness graph. -/
def H1 : Prop :=
  ∀ k t n : ℕ, 3 ≤ k → k ≤ t → ∀ F : Finset (Finset (Fin n)), t ^ k < F.card →
    (∃ S ⊆ F, S.card = k ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = ∅) ∨
    (∃ S ⊆ F, t < S.card ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → 0 < (A ∩ B).card)

/-- The exponential sunflower bound restricted to positive, small intersections. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ D : ℕ, ∀ n m : ℕ, 2 ≤ m → ∀ F : Finset (Finset (Fin n)),
    (∀ A ∈ F, A.card = m) →
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → 0 < (A ∩ B).card ∧ 4 * (A ∩ B).card < m) →
    D ^ m < F.card →
    ∃ S ⊆ F, S.card = k ∧ ∃ K : Finset (Fin n), ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R2_H2_R1.H2 := by
  intro ramsey intersecting k hk
  obtain ⟨D, hD⟩ := intersecting k hk
  let d := max k D
  have hkd : k ≤ d := le_max_left _ _
  have hd : 0 < d := by omega
  refine ⟨(2 * d ^ k) ^ 4, Nat.succ_le_of_lt (by positivity), ?_⟩
  intro n m G hm hu hcard hspread
  obtain ⟨F, hFG, hsize, hp⟩ := pack (s := d ^ k) G hm (by positivity)
    (card_pos.mp (by omega)) hu hspread
  rw [← pow_mul, Nat.mul_comm k m, pow_mul] at hsize
  have hkt : k ≤ d ^ m := hkd.trans (Nat.le_self_pow (by omega) d)
  rcases ramsey k (d ^ m) n hk hkt F hsize with ⟨S, hS, hs, hdis⟩ | ⟨I, hI, hi, hmeet⟩
  · exact ⟨S, hS.trans hFG, hs, ∅, hdis⟩
  · obtain ⟨S, hS, hs, hK⟩ := hD n m hm I (fun A ha => hu A (hFG (hI ha)))
      (fun A ha B hb hne => ⟨hmeet A ha B hb hne, hp A (hI ha) B (hI hb) hne⟩)
      (lt_of_le_of_lt (Nat.pow_le_pow_left (le_max_right k D) m) hi)
    exact ⟨S, (hS.trans hI).trans hFG, hs, hK⟩

end OMA.R_Erdos20_erdos_20_R2_H2_R1_H2_R3
