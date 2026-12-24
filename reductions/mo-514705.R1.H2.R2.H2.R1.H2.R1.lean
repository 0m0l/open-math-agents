import OMAReductions.R_mo_514705_R1_H2_R2_H2_R1
import Mathlib

-- Reduction mo-514705.R1.H2.R2.H2.R1.H2.R1 of step mo-514705.R1.H2.R2.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
# Codimension at least six: codimension six reduced to three cases

Let `m` be the positive degree, `n` the number of points, and `D` the family of complements of the
members of `F`. `D` is closed under intersection and contains the empty set. Suppose that no point works.

* Normal form in each codimension. Each member has at least three points. Some set `C` with
  `m + 2 |Cᶜ| < n` is not a member (reflection, `Reflect.top_layers_excess_nonneg`). Each point has
  a Hall obstruction (`Level.hall`) and is missed by a member with at least `m + 3` points, or by a
  maximal proper member with `m + 2` points (`Level.level`). There is no polynomial certificate
  (`Cert.good_of_cert`).
* Codimension six, all members with at least `m + 2` points: some point works, for arbitrary
  nonnegative coefficients (`Low.low`). Points are put in one class if the least members of `D` through
  them agree. A point alone in its class has weight two, each other point weight one. This contains
  the case of degree one.
* Codimension six, each point in an atom of `D`: average over one point from each atom
  (`Atoms.atoms_six`). This leaves one exceptional configuration (`H2`).

What is left in codimension six: degree two (`H1`), the exceptional configuration (`H2`), and degree
at least three when some least member of `D` is not an atom (`H3`). `H4` is codimension at least
seven. It contains the general problem, because the usual constructions that embed the union-closed
sets conjecture in a fixed positive degree have unbounded codimension. All four remain open.

The parts are taken from the reductions below mo-514705.R1.H2.R1, where they were first proved.
-/

namespace OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1

namespace Reflect


/-- Extend a sum on the rank-`m` subsets of a member to the corresponding layer of
the whole ground set. -/
private lemma layer_restrict {α : Type*} [DecidableEq α] {A U : Finset α} (h : A ⊆ U)
    (m : ℕ) (c : Finset α → ℝ) :
    ∑ B ∈ A.powersetCard m, c B =
      ∑ B ∈ U.powersetCard m, if B ⊆ A then c B else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext B
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun ⟨hB, hm⟩ => ⟨⟨hB.trans h, hm⟩, hB⟩, fun ⟨⟨_, hm⟩, hB⟩ => ⟨hB, hm⟩⟩

/-- Pair each negative summand injectively with a summand of the opposite sign. -/
private lemma sum_nonneg_of_reflection {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℝ) (flip : ι → ι)
    (h : ∀ i ∈ S, f i < 0 → flip i ∈ S ∧ f (flip i) = -f i ∧ flip (flip i) = i) :
    0 ≤ ∑ i ∈ S, f i := by
  classical
  let N := S.filter (fun i => f i < 0)
  let P := S.filter (fun i => ¬ f i < 0)
  have pair (i) (hi : i ∈ N) := h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have hp : N.image flip ⊆ P := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hn := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨(pair i hi).1, by rw [(pair i hi).2.1]; linarith⟩
  have opposite : (∑ i ∈ N.image flip, f i) = -(∑ i ∈ N, f i) := by
    rw [Finset.sum_image, ← Finset.sum_neg_distrib]
    · exact Finset.sum_congr rfl fun i hi => (pair i hi).2.1
    · intro i hi j hj heq
      simpa only [(pair i hi).2.2, (pair j hj).2.2] using congrArg flip heq
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hp
    (fun i hi _ => le_of_not_gt (Finset.mem_filter.mp hi).2)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => f i < 0) f]
  change 0 ≤ (∑ i ∈ N, f i) + ∑ i ∈ P, f i
  linarith only [opposite, bound]

/-- The reflection of a member in the interval from `B` to `U` swaps its two
distances to the ends of the interval. -/
private lemma reflect_diffs {α : Type*} [DecidableEq α] {B A U : Finset α}
    (hBA : B ⊆ A) (hAU : A ⊆ U) :
    (B ∪ (U \ A)) \ B = U \ A ∧ U \ (B ∪ (U \ A)) = A \ B := by
  constructor <;> ext i <;> simp only [Finset.mem_sdiff, Finset.mem_union] <;>
    by_cases hB : i ∈ B <;> by_cases hA : i ∈ A <;> by_cases hU : i ∈ U <;>
      first | exact False.elim (hA (hBA hB)) | exact False.elim (hU (hAU hA)) | simp [*]

/-- Reflecting the lower half of each rank interval into the family gives
nonnegative total excess for arbitrary nonnegative coefficients on the layer. -/
private theorem layer_excess_nonneg_of_reflection {α : Type*} [DecidableEq α] {U : Finset α}
    (F : Finset (Finset α)) (hsub : ∀ A ∈ F, A ⊆ U) (m : ℕ)
    (href : ∀ B ∈ U.powersetCard m, ∀ A ∈ F, B ⊆ A →
      (A \ B).card < (U \ A).card → B ∪ (U \ A) ∈ F)
    (c : Finset α → ℝ) (hc : ∀ B, 0 ≤ c B) :
    (∑ k ∈ U, ∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ k ∈ U, ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  let sgn (B A : Finset α) (k : α) : ℝ :=
    if B ⊆ A ∧ k ∉ B then (if k ∈ A then 1 else -1) else 0
  have count (B A : Finset α) (hBA : B ⊆ A) (hAU : A ⊆ U) :
      ∑ k ∈ U, sgn B A k = ((A \ B).card : ℝ) - (U \ A).card := by
    calc
      _ = ∑ k ∈ U, ((if k ∈ A \ B then (1 : ℝ) else 0) -
          (if k ∈ U \ A then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;>
          first | exact False.elim (ha (hBA hb)) | simp [sgn, hBA, ha, hb, hk]
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        have hi : U ∩ (A \ B) = A \ B := Finset.inter_eq_right.mpr
          (Finset.sdiff_subset.trans hAU)
        rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.filter_mem_eq_inter, hi, Finset.inter_eq_right.mpr Finset.sdiff_subset]
        simp
  have fiber (B : Finset α) (hB : B ∈ U.powersetCard m) :
      0 ≤ ∑ A ∈ F, ∑ k ∈ U, sgn B A k := by
    let flip (A : Finset α) := B ∪ (U \ A)
    apply sum_nonneg_of_reflection F _ flip
    intro A hA hn
    have hBA : B ⊆ A := by
      by_contra h
      simp [sgn, h] at hn
    have hAU := hsub A hA
    have hBU := Finset.mem_powersetCard.mp hB |>.1
    have hneg : (A \ B).card < (U \ A).card := by
      rw [count B A hBA hAU] at hn
      exact_mod_cast (sub_neg.mp hn)
    obtain ⟨h₁, h₂⟩ := reflect_diffs hBA hAU
    refine ⟨href B hB A hA hBA hneg, ?_, ?_⟩
    · rw [count B A hBA hAU, count B (flip A) Finset.subset_union_left
        (Finset.union_subset hBU Finset.sdiff_subset)]
      dsimp [flip]
      rw [h₁, h₂]
      abel
    · dsimp [flip]
      rw [h₂, Finset.union_sdiff_of_subset hBA]
  have total : 0 ≤ ∑ k ∈ U, ∑ A ∈ F, ∑ B ∈ U.powersetCard m, c B * sgn B A k := by
    calc
      0 ≤ ∑ B ∈ U.powersetCard m, c B * ∑ A ∈ F, ∑ k ∈ U, sgn B A k :=
        Finset.sum_nonneg fun B hB => mul_nonneg (hc B) (fiber B hB)
      _ = ∑ A ∈ F, ∑ B ∈ U.powersetCard m, ∑ k ∈ U, c B * sgn B A k := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ A ∈ F, ∑ k ∈ U, ∑ B ∈ U.powersetCard m, c B * sgn B A k := by
        apply Finset.sum_congr rfl
        intro A _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  apply sub_nonneg.mp
  rw [← Finset.sum_sub_distrib]
  apply le_of_le_of_eq total
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro A hA
  have hAU := hsub A hA
  by_cases hkA : k ∈ A
  · simp only [hkA, not_true_eq_false, if_false, if_true, sub_zero]
    rw [layer_restrict ((Finset.erase_subset k A).trans hAU) m c]
    apply Finset.sum_congr rfl
    intro B _
    by_cases h : B ⊆ A ∧ k ∉ B <;> simp [sgn, hkA, Finset.subset_erase, h]
  · simp only [hkA, not_false_eq_true, if_true, if_false, zero_sub]
    rw [layer_restrict hAU m c, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro B _
    by_cases h : B ⊆ A
    · have hkB : k ∉ B := fun hb => hkA (h hb)
      simp [sgn, h, hkB, hkA]
    · simp [sgn, h]

/-- If all subsets missing at most `t` points of the top are present, every degree
with `|U| ≤ m + 2*t + 2` has nonnegative total excess. Setting `t = 0` only
requires the top. Setting `t = 1` also uses its one-element deletions. -/
private theorem top_layers_excess_nonneg {α : Type*} [DecidableEq α] {U : Finset α}
    (F : Finset (Finset α)) (hsub : ∀ A ∈ F, A ⊆ U) (m t : ℕ)
    (hd : U.card ≤ m + 2 * t + 2)
    (hfull : ∀ C ⊆ U, (U \ C).card ≤ t → C ∈ F)
    (c : Finset α → ℝ) (hc : ∀ B, 0 ≤ c B) :
    (∑ k ∈ U, ∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ k ∈ U, ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  apply layer_excess_nonneg_of_reflection F hsub m _ c hc
  intro B hB A hA hBA hn
  obtain ⟨hBU, hm⟩ := Finset.mem_powersetCard.mp hB
  have hAU := hsub A hA
  apply hfull _ (Finset.union_subset hBU Finset.sdiff_subset)
  rw [(reflect_diffs hBA hAU).2, Finset.card_sdiff_of_subset hBA]
  rw [Finset.card_sdiff_of_subset hBA, Finset.card_sdiff_of_subset hAU] at hn
  have := Finset.card_le_card hBA
  have := Finset.card_le_card hAU
  omega

end Reflect

namespace Level

open Finset

private theorem sum_out {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) (c : Finset (Fin n) → ℝ) (k : Fin n) :
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∈ T)).card : ℝ) * c B else 0 := by
  have h1 (A : Finset (Fin n)) : ∑ B ∈ A.powersetCard m, c B =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if B ⊆ A then c B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp [mem_powersetCard, and_comm]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, filter_image,
    card_image_of_injective _ compl_injective]
  have e : (F.filter fun A => k ∉ A ∧ B ⊆ A) = F.filter fun A => Aᶜ ⊆ Bᶜ ∧ k ∈ Aᶜ := by
    ext A
    simp only [mem_filter, compl_subset_compl, mem_compl]
    tauto
  rw [e]
  split_ifs with h
  · rfl
  · rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_mul]
    intro A _ h'
    exact h (h'.1 h'.2)

private theorem sum_in {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) (c : Finset (Fin n) → ℝ) (k : Fin n) :
    (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∉ T)).card : ℝ) * c B else 0 := by
  have h1 (A : Finset (Fin n)) : ∑ B ∈ (A.erase k).powersetCard m, c B =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if B ⊆ A.erase k then c B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp [mem_powersetCard, and_comm]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, filter_image,
    card_image_of_injective _ compl_injective]
  split_ifs with h
  · congr 3
    ext A
    rw [mem_compl] at h
    simp only [mem_filter, compl_subset_compl, mem_compl, subset_erase, not_not]
    tauto
  · rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_mul]
    intro A _ h'
    exact h (mem_compl.mpr (subset_erase.mp h'.2).2)

/-- If the point `k` fails, Hall's condition fails for the members without `k`. -/
private theorem hall {n m : ℕ} (F : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ)
    (hc : ∀ B, 0 ≤ c B) (k : Fin n)
    (hbad : ¬ (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) :
    ∃ S ⊆ F, (∀ A ∈ S, k ∉ A) ∧ (F.filter fun C => k ∈ C ∧ ∃ A ∈ S, A ⊆ C).card < S.card := by
  classical
  by_contra hno
  push Not at hno
  apply hbad
  let t : {A // A ∈ F.filter (k ∉ ·)} → Finset (Finset (Fin n)) :=
    fun A => F.filter fun C => k ∈ C ∧ A.1 ⊆ C
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp (by
    intro S
    have h := hno (S.map (Function.Embedding.subtype _)) (by
      intro A hA
      obtain ⟨B, _, rfl⟩ := mem_map.mp hA
      exact (mem_filter.mp B.2).1) (by
      intro A hA
      obtain ⟨B, _, rfl⟩ := mem_map.mp hA
      exact (mem_filter.mp B.2).2)
    rw [card_map] at h
    refine h.trans (card_le_card ?_)
    intro C hC
    obtain ⟨hCF, hkC, A, hA, hAC⟩ := mem_filter.mp hC
    obtain ⟨B, hB, rfl⟩ := mem_map.mp hA
    exact mem_biUnion.mpr ⟨B, hB, mem_filter.mpr ⟨hCF, hkC, hAC⟩⟩)
  rw [← sum_attach]
  calc ∑ A ∈ (F.filter (k ∉ ·)).attach, ∑ B ∈ A.1.powersetCard m, c B
      ≤ ∑ A ∈ (F.filter (k ∉ ·)).attach, ∑ B ∈ ((f A).erase k).powersetCard m, c B := by
        refine sum_le_sum fun A _ => ?_
        have hA := (mem_filter.mp (hft A)).2
        exact sum_le_sum_of_subset_of_nonneg (powersetCard_mono (subset_erase.mpr
          ⟨hA.2, (mem_filter.mp A.2).2⟩)) fun B _ _ => hc B
    _ = ∑ C ∈ (F.filter (k ∉ ·)).attach.image f, ∑ B ∈ (C.erase k).powersetCard m, c B :=
        (sum_image (g := f) (f := fun C => ∑ B ∈ (C.erase k).powersetCard m, c B)
          fun _ _ _ _ h => hf h).symm
    _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro C hC
          obtain ⟨A, _, rfl⟩ := mem_image.mp hC
          have hA := mem_filter.mp (hft A)
          exact mem_filter.mpr ⟨hA.1, hA.2.1⟩
        · exact fun C _ _ => sum_nonneg fun B _ => hc B

/-- In an intersection-closed family let `V` be the least member through `k`. Assume that each
point is in a member with at most `|V|` points. Inside a set `Q` with at most `|V| + 1` points,
at least half of the members avoid `k`. The same holds for `|V| + 2` points if `V` contains a
smaller nonempty member. -/
private theorem local_level {α : Type*} [DecidableEq α] (D : Finset (Finset α)) (h0 : ∅ ∈ D)
    (hD : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) (Q V : Finset α) (k : α) (hkV : k ∈ V)
    (hmin : ∀ T ∈ D, k ∈ T → V ⊆ T) (hc : ∀ p, ∃ T ∈ D, p ∈ T ∧ T.card ≤ V.card)
    (hQ : Q.card ≤ V.card + 2)
    (hE : Q.card = V.card + 2 → ∃ E ∈ D, E ⊆ V ∧ k ∉ E ∧ E.Nonempty) :
    (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card ≤ (D.filter (fun T => T ⊆ Q ∧ k ∉ T)).card := by
  classical
  have side (T : Finset α) (hT : T ∈ D) (hkT : k ∈ T) (hne : T ≠ V) :
      ∃ S ∈ D, S ⊆ T ∧ k ∉ S ∧ ¬ S ⊆ V := by
    obtain ⟨a, haT, haV⟩ := exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hmin T hT hkT, hne.symm⟩)
    obtain ⟨W, hW, haW, hWc⟩ := hc a
    refine ⟨W ∩ T, hD W hW T hT, inter_subset_right, fun hk => ?_, fun h =>
      haV (h (mem_inter.mpr ⟨haW, haT⟩))⟩
    have := eq_of_subset_of_card_le (hmin W hW (mem_inter.mp hk).1) hWc
    exact haV (this ▸ haW)
  have pick (T : Finset α) : ∃ S : Finset α, T ∈ D → T ⊆ Q → k ∈ T →
      (S ∈ D ∧ S ⊆ T ∧ k ∉ S) ∧ (T = V → S = ∅) ∧ (T.card = V.card + 1 → ¬ S ⊆ V) ∧
        (T.card = V.card + 2 → S ⊆ V ∧ S.Nonempty) := by
    by_cases h : T ∈ D ∧ T ⊆ Q ∧ k ∈ T
    · obtain ⟨hT, hTQ, hkT⟩ := h
      by_cases e : T = V
      · subst e
        exact ⟨∅, fun _ _ _ => ⟨⟨h0, empty_subset _, notMem_empty k⟩, fun _ => rfl,
          fun h => by omega, fun h => by omega⟩⟩
      by_cases e2 : T.card = V.card + 2
      · obtain ⟨E, h1, h2, h3, h4⟩ := hE (le_antisymm hQ (e2 ▸ card_le_card hTQ))
        exact ⟨E, fun _ _ _ => ⟨⟨h1, h2.trans (hmin T hT hkT), h3⟩, fun h => absurd h e,
          fun h => by omega, fun _ => ⟨h2, h4⟩⟩⟩
      · obtain ⟨S, h1, h2, h3, h4⟩ := side T hT hkT e
        exact ⟨S, fun _ _ _ => ⟨⟨h1, h2, h3⟩, fun h => absurd h e, fun _ => h4,
          fun h => absurd h e2⟩⟩
    · exact ⟨∅, fun a b d => absurd ⟨a, b, d⟩ h⟩
  choose g hg using pick
  have cases (T : Finset α) (hT : T ∈ D) (hTQ : T ⊆ Q) (hkT : k ∈ T) :
      T = V ∨ T.card = V.card + 1 ∨ T.card = V.card + 2 := by
    by_cases e : T = V
    · exact Or.inl e
    · have h1 := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmin T hT hkT, Ne.symm e⟩)
      have h2 := card_le_card hTQ
      omega
  refine card_le_card_of_injOn g ?_ ?_
  · intro T hT
    obtain ⟨a, b, d⟩ := mem_filter.mp (mem_coe.mp hT)
    obtain ⟨⟨h1, h2, h3⟩, _⟩ := hg T a b d
    exact mem_coe.mpr (mem_filter.mpr ⟨h1, h2.trans b, h3⟩)
  · intro T hT T' hT' e
    obtain ⟨a, b, d⟩ := mem_filter.mp (mem_coe.mp hT)
    obtain ⟨a', b', d'⟩ := mem_filter.mp (mem_coe.mp hT')
    obtain ⟨⟨h1, h2, h3⟩, hV, hone, htwo⟩ := hg T a b d
    obtain ⟨⟨h1', h2', h3'⟩, hV', hone', htwo'⟩ := hg T' a' b' d'
    rw [← e] at h1' h2' h3' hV' hone' htwo'
    rcases cases T a b d with c | c | c <;> rcases cases T' a' b' d' with c' | c' | c'
    · exact c.trans c'.symm
    · exact absurd (hV c ▸ empty_subset V) (hone' c')
    · exact absurd (hV c) (htwo' c').2.ne_empty
    · exact absurd (hV' c' ▸ empty_subset V) (hone c)
    · have hsub : V ⊆ T ∩ T' := subset_inter (hmin T a d) (hmin T' a' d')
      have hne : V ≠ T ∩ T' := fun h => hone c (h ▸ subset_inter h2 h2')
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      have e1 : T ∩ T' = T := eq_of_subset_of_card_le inter_subset_left (by omega)
      have e2 : T ∩ T' = T' := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact e1.symm.trans e2
    · exact absurd (htwo' c').1 (hone c)
    · exact absurd (hV' c') (htwo c).2.ne_empty
    · exact absurd (htwo c).1 (hone' c')
    · have hle := card_le_card b
      have hle' := card_le_card b'
      exact (eq_of_subset_of_card_le b (by omega)).trans
        (eq_of_subset_of_card_le b' (by omega)).symm

/-- If no point works, each point is missed by a member with at least `m + 3` points, or by a
maximal proper member with `m + 2` points. -/
private theorem level {n m : ℕ} (F : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ)
    (hc : ∀ B, 0 ≤ c B) (hU : univ ∈ F) (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmiss : ∀ k : Fin n, ∃ A ∈ F, k ∉ A)
    (hbad : ∀ k : Fin n, ¬ (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) (k : Fin n) :
    ∃ A ∈ F, k ∉ A ∧
      (m + 3 ≤ A.card ∨ A.card = m + 2 ∧ ∀ B ∈ F, A ⊂ B → B = univ) := by
  classical
  have top (k : Fin n) : ∃ V ∈ F, k ∉ V ∧ ∀ A ∈ F, k ∉ A → A ⊆ V := by
    obtain ⟨A, hA, hkA⟩ := hmiss k
    obtain ⟨V, hV, hmax⟩ := (F.filter (k ∉ ·)).exists_max_image card
      ⟨A, mem_filter.mpr ⟨hA, hkA⟩⟩
    obtain ⟨hVF, hkV⟩ := mem_filter.mp hV
    refine ⟨V, hVF, hkV, fun B hB hkB => ?_⟩
    have h := eq_of_subset_of_card_le (subset_union_right (s₁ := B) (s₂ := V))
      (hmax (B ∪ V) (mem_filter.mpr ⟨hF B hB V hVF, by simp [hkB, hkV]⟩))
    exact h.symm ▸ subset_union_left
  choose V hVF hkV hVmax using top
  have hcc (A : Finset (Fin n)) : Aᶜ.card + A.card = n := by
    rw [card_compl, Fintype.card_fin]
    have := card_le_univ A
    rw [Fintype.card_fin] at this
    omega
  -- A point with a smallest greatest avoiding member works in the low cases.
  have key (j : Fin n) (hj : ∀ p, (V j).card ≤ (V p).card) (hle : (V j).card ≤ m + 2)
      (hE : (V j).card = m + 2 → ∃ B ∈ F, V j ⊂ B ∧ B ≠ univ) : False := by
    apply hbad j
    rw [sum_out, sum_in]
    refine sum_le_sum fun B hB => ?_
    split_ifs with hjB
    · refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (hc B)
      have hBc := hcc B
      rw [(mem_powersetCard.mp hB).2] at hBc
      have hVc := hcc (V j)
      refine local_level (F.image compl) (mem_image.mpr ⟨univ, hU, compl_univ⟩) ?_ Bᶜ (V j)ᶜ j
        (mem_compl.mpr (hkV j)) ?_ ?_ (by omega) ?_
      · intro S hS T hT
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
        obtain ⟨C, hC, rfl⟩ := mem_image.mp hT
        exact mem_image.mpr ⟨A ∪ C, hF A hA C hC, compl_union A C⟩
      · intro T hT hjT
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hT
        exact compl_subset_compl.mpr (hVmax j A hA (mem_compl.mp hjT))
      · intro p
        refine ⟨(V p)ᶜ, mem_image_of_mem _ (hVF p), mem_compl.mpr (hkV p), ?_⟩
        have := hcc (V p)
        have := hj p
        omega
      · intro hq
        obtain ⟨C, hC, hlt, hne⟩ := hE (by omega)
        refine ⟨Cᶜ, mem_image_of_mem _ hC, compl_subset_compl.mpr hlt.1, ?_, ?_⟩
        · intro h
          exact hlt.2 (hVmax j C hC (mem_compl.mp h))
        · rw [nonempty_iff_ne_empty]
          exact fun h => hne (compl_eq_empty_iff C |>.mp h)
    · exact le_rfl
  obtain ⟨j, _, hj⟩ := exists_min_image univ (fun p => (V p).card) ⟨k, mem_univ k⟩
  have hlow : m + 2 ≤ (V j).card := by
    by_contra h
    exact key j (fun p => hj p (mem_univ p)) (by omega) (fun h => by omega)
  have hk := hlow.trans (hj k (mem_univ k))
  refine ⟨V k, hVF k, hkV k, ?_⟩
  by_cases h3 : m + 3 ≤ (V k).card
  · exact Or.inl h3
  refine Or.inr ⟨by omega, fun B hB hlt => ?_⟩
  by_contra hne
  exact key k (fun p => by have := hj p (mem_univ p); omega) (by omega)
    fun _ => ⟨B, hB, hlt, hne⟩

end Level

namespace Cert

open Finset

/-- A polynomial with nonnegative coefficients is nonnegative at a positive point. -/
private lemma eval_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (q : MvPolynomial (Fin n) ℝ) (hq : ∀ d, 0 ≤ q.coeff d) : 0 ≤ MvPolynomial.eval x q := by
  rw [MvPolynomial.eval_eq]
  exact sum_nonneg fun d _ => mul_nonneg (hq d) (prod_nonneg fun i _ => pow_nonneg (hx i).le _)

/-- A nonzero polynomial with nonnegative coefficients is positive at a positive point. -/
private lemma eval_pos {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (q : MvPolynomial (Fin n) ℝ) (hq : ∀ d, 0 ≤ q.coeff d) (h : q ≠ 0) :
    0 < MvPolynomial.eval x q := by
  rw [MvPolynomial.eval_eq]
  refine sum_pos (fun d hd => mul_pos ?_ (prod_pos fun i _ => pow_pos (hx i) _))
    (MvPolynomial.support_nonempty.mpr h)
  exact lt_of_le_of_ne (hq d) (Ne.symm (MvPolynomial.mem_support_iff.mp hd))

/-- A polynomial certificate gives a point with nonnegative excess at each positive weight. -/
private theorem good_of_cert {n m : ℕ} (F : Finset (Finset (Fin n))) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (p : Fin n → MvPolynomial (Fin n) ℝ)
    (hp : ∀ k d, 0 ≤ (p k).coeff d) (hne : ∃ k, p k ≠ 0)
    (h : ∀ d, 0 ≤ (∑ k, p k *
      ((∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, MvPolynomial.X i) -
        ∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, MvPolynomial.X i)).coeff d) :
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i := by
  by_contra! hbad
  have key := eval_nonneg hx _ h
  simp only [map_sum, map_mul, map_sub, map_prod, MvPolynomial.eval_X] at key
  obtain ⟨j, hj⟩ := hne
  refine absurd key (not_le.mpr (sum_neg' (fun k _ => ?_) ⟨j, mem_univ j, ?_⟩))
  · exact mul_nonpos_of_nonneg_of_nonpos (eval_nonneg hx _ (hp k)) (sub_nonpos.mpr (hbad k).le)
  · exact mul_neg_of_pos_of_neg (eval_pos hx _ (hp j) hj) (sub_neg.mpr (hbad j))

end Cert

namespace Low

open Finset

private theorem toNat_le {x y : Bool} (h : x = true → y = true) : x.toNat ≤ y.toNat := by
  cases x <;> cases y <;> simp_all

private theorem guard_aux {x y z : Bool} (h : x = true → y = true → z = true) :
    (x && y && !z) = false := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- Four-point sets in a closed family on six points, coded by the masks of the sets. The second
sum counts pairs which are intersections of two or three of them. -/
private theorem check_six : ∀ q15 q23 q27 q29 q30 q39 q43 q45 q46 q51 q53 q54 q57 q58 q60 : Bool,
    (Nat.ble ((q15).toNat + (q23).toNat + (q27).toNat + (q29).toNat + (q30).toNat + (q39).toNat + (q43).toNat + (q45).toNat + (q46).toNat + (q51).toNat + (q53).toNat + (q54).toNat + (q57).toNat + (q58).toNat + (q60).toNat) 3 ||
      (Nat.ble 1 ((((((((q60 && q51) || (q58 && q53)) || (q54 && q57)) || ((q60 && q58) && q54)) || ((q60 && q57) && q53)) || ((q58 && q57) && q51)) || ((q54 && q53) && q51)).toNat + (((((((q60 && q43) || (q58 && q45)) || (q46 && q57)) || ((q60 && q58) && q46)) || ((q60 && q57) && q45)) || ((q58 && q57) && q43)) || ((q46 && q45) && q43)).toNat + (((((((q60 && q27) || (q58 && q29)) || (q30 && q57)) || ((q60 && q58) && q30)) || ((q60 && q57) && q29)) || ((q58 && q57) && q27)) || ((q30 && q29) && q27)).toNat + (((((((q60 && q39) || (q54 && q45)) || (q46 && q53)) || ((q60 && q54) && q46)) || ((q60 && q53) && q45)) || ((q54 && q53) && q39)) || ((q46 && q45) && q39)).toNat + (((((((q60 && q23) || (q54 && q29)) || (q30 && q53)) || ((q60 && q54) && q30)) || ((q60 && q53) && q29)) || ((q54 && q53) && q23)) || ((q30 && q29) && q23)).toNat + (((((((q60 && q15) || (q46 && q29)) || (q30 && q45)) || ((q60 && q46) && q30)) || ((q60 && q45) && q29)) || ((q46 && q45) && q15)) || ((q30 && q29) && q15)).toNat + (((((((q58 && q39) || (q54 && q43)) || (q46 && q51)) || ((q58 && q54) && q46)) || ((q58 && q51) && q43)) || ((q54 && q51) && q39)) || ((q46 && q43) && q39)).toNat + (((((((q58 && q23) || (q54 && q27)) || (q30 && q51)) || ((q58 && q54) && q30)) || ((q58 && q51) && q27)) || ((q54 && q51) && q23)) || ((q30 && q27) && q23)).toNat + (((((((q58 && q15) || (q46 && q27)) || (q30 && q43)) || ((q58 && q46) && q30)) || ((q58 && q43) && q27)) || ((q46 && q43) && q15)) || ((q30 && q27) && q15)).toNat + (((((((q54 && q15) || (q46 && q23)) || (q30 && q39)) || ((q54 && q46) && q30)) || ((q54 && q39) && q23)) || ((q46 && q39) && q15)) || ((q30 && q23) && q15)).toNat + (((((((q57 && q39) || (q53 && q43)) || (q45 && q51)) || ((q57 && q53) && q45)) || ((q57 && q51) && q43)) || ((q53 && q51) && q39)) || ((q45 && q43) && q39)).toNat + (((((((q57 && q23) || (q53 && q27)) || (q29 && q51)) || ((q57 && q53) && q29)) || ((q57 && q51) && q27)) || ((q53 && q51) && q23)) || ((q29 && q27) && q23)).toNat + (((((((q57 && q15) || (q45 && q27)) || (q29 && q43)) || ((q57 && q45) && q29)) || ((q57 && q43) && q27)) || ((q45 && q43) && q15)) || ((q29 && q27) && q15)).toNat + (((((((q53 && q15) || (q45 && q23)) || (q29 && q39)) || ((q53 && q45) && q29)) || ((q53 && q39) && q23)) || ((q45 && q39) && q15)) || ((q29 && q23) && q15)).toNat + (((((((q51 && q15) || (q43 && q23)) || (q27 && q39)) || ((q51 && q43) && q27)) || ((q51 && q39) && q23)) || ((q43 && q39) && q15)) || ((q27 && q23) && q15)).toNat) &&
        Nat.ble ((q15).toNat + (q23).toNat + (q27).toNat + (q29).toNat + (q30).toNat + (q39).toNat + (q43).toNat + (q45).toNat + (q46).toNat + (q51).toNat + (q53).toNat + (q54).toNat + (q57).toNat + (q58).toNat + (q60).toNat) (5 + ((((((((q60 && q51) || (q58 && q53)) || (q54 && q57)) || ((q60 && q58) && q54)) || ((q60 && q57) && q53)) || ((q58 && q57) && q51)) || ((q54 && q53) && q51)).toNat + (((((((q60 && q43) || (q58 && q45)) || (q46 && q57)) || ((q60 && q58) && q46)) || ((q60 && q57) && q45)) || ((q58 && q57) && q43)) || ((q46 && q45) && q43)).toNat + (((((((q60 && q27) || (q58 && q29)) || (q30 && q57)) || ((q60 && q58) && q30)) || ((q60 && q57) && q29)) || ((q58 && q57) && q27)) || ((q30 && q29) && q27)).toNat + (((((((q60 && q39) || (q54 && q45)) || (q46 && q53)) || ((q60 && q54) && q46)) || ((q60 && q53) && q45)) || ((q54 && q53) && q39)) || ((q46 && q45) && q39)).toNat + (((((((q60 && q23) || (q54 && q29)) || (q30 && q53)) || ((q60 && q54) && q30)) || ((q60 && q53) && q29)) || ((q54 && q53) && q23)) || ((q30 && q29) && q23)).toNat + (((((((q60 && q15) || (q46 && q29)) || (q30 && q45)) || ((q60 && q46) && q30)) || ((q60 && q45) && q29)) || ((q46 && q45) && q15)) || ((q30 && q29) && q15)).toNat + (((((((q58 && q39) || (q54 && q43)) || (q46 && q51)) || ((q58 && q54) && q46)) || ((q58 && q51) && q43)) || ((q54 && q51) && q39)) || ((q46 && q43) && q39)).toNat + (((((((q58 && q23) || (q54 && q27)) || (q30 && q51)) || ((q58 && q54) && q30)) || ((q58 && q51) && q27)) || ((q54 && q51) && q23)) || ((q30 && q27) && q23)).toNat + (((((((q58 && q15) || (q46 && q27)) || (q30 && q43)) || ((q58 && q46) && q30)) || ((q58 && q43) && q27)) || ((q46 && q43) && q15)) || ((q30 && q27) && q15)).toNat + (((((((q54 && q15) || (q46 && q23)) || (q30 && q39)) || ((q54 && q46) && q30)) || ((q54 && q39) && q23)) || ((q46 && q39) && q15)) || ((q30 && q23) && q15)).toNat + (((((((q57 && q39) || (q53 && q43)) || (q45 && q51)) || ((q57 && q53) && q45)) || ((q57 && q51) && q43)) || ((q53 && q51) && q39)) || ((q45 && q43) && q39)).toNat + (((((((q57 && q23) || (q53 && q27)) || (q29 && q51)) || ((q57 && q53) && q29)) || ((q57 && q51) && q27)) || ((q53 && q51) && q23)) || ((q29 && q27) && q23)).toNat + (((((((q57 && q15) || (q45 && q27)) || (q29 && q43)) || ((q57 && q45) && q29)) || ((q57 && q43) && q27)) || ((q45 && q43) && q15)) || ((q29 && q27) && q15)).toNat + (((((((q53 && q15) || (q45 && q23)) || (q29 && q39)) || ((q53 && q45) && q29)) || ((q53 && q39) && q23)) || ((q45 && q39) && q15)) || ((q29 && q23) && q15)).toNat + (((((((q51 && q15) || (q43 && q23)) || (q27 && q39)) || ((q51 && q43) && q27)) || ((q51 && q39) && q23)) || ((q43 && q39) && q15)) || ((q27 && q23) && q15)).toNat)))) = true := by
  decide +kernel

private theorem layers (b : ℕ → Bool)
    (hcl : ∀ s t, s < 64 → t < 64 → b s = true → b t = true → b (s &&& t) = true) :
    ((b 15).toNat + (b 23).toNat + (b 27).toNat + (b 29).toNat + (b 30).toNat + (b 39).toNat + (b 43).toNat + (b 45).toNat + (b 46).toNat + (b 51).toNat + (b 53).toNat + (b 54).toNat + (b 57).toNat + (b 58).toNat + (b 60).toNat ≤ 3) ∨
      (1 ≤ (b 3).toNat + (b 5).toNat + (b 6).toNat + (b 9).toNat + (b 10).toNat + (b 12).toNat + (b 17).toNat + (b 18).toNat + (b 20).toNat + (b 24).toNat + (b 33).toNat + (b 34).toNat + (b 36).toNat + (b 40).toNat + (b 48).toNat ∧
        (b 15).toNat + (b 23).toNat + (b 27).toNat + (b 29).toNat + (b 30).toNat + (b 39).toNat + (b 43).toNat + (b 45).toNat + (b 46).toNat + (b 51).toNat + (b 53).toNat + (b 54).toNat + (b 57).toNat + (b 58).toNat + (b 60).toNat ≤ 5 + ((b 3).toNat + (b 5).toNat + (b 6).toNat + (b 9).toNat + (b 10).toNat + (b 12).toNat + (b 17).toNat + (b 18).toNat + (b 20).toNat + (b 24).toNat + (b 33).toNat + (b 34).toNat + (b 36).toNat + (b 40).toNat + (b 48).toNat)) := by
  have f48 : (((((((b 60 && b 51) || (b 58 && b 53)) || (b 54 && b 57)) || ((b 60 && b 58) && b 54)) || ((b 60 && b 57) && b 53)) || ((b 58 && b 57) && b 51)) || ((b 54 && b 53) && b 51)).toNat ≤ (b 48).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 60 51 (by decide) (by decide) h.1 h.2
      · exact hcl 58 53 (by decide) (by decide) h.1 h.2
      · exact hcl 54 57 (by decide) (by decide) h.1 h.2
      · exact hcl 56 54 (by decide) (by decide) (hcl 60 58 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 56 53 (by decide) (by decide) (hcl 60 57 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 56 51 (by decide) (by decide) (hcl 58 57 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 52 51 (by decide) (by decide) (hcl 54 53 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f40 : (((((((b 60 && b 43) || (b 58 && b 45)) || (b 46 && b 57)) || ((b 60 && b 58) && b 46)) || ((b 60 && b 57) && b 45)) || ((b 58 && b 57) && b 43)) || ((b 46 && b 45) && b 43)).toNat ≤ (b 40).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 60 43 (by decide) (by decide) h.1 h.2
      · exact hcl 58 45 (by decide) (by decide) h.1 h.2
      · exact hcl 46 57 (by decide) (by decide) h.1 h.2
      · exact hcl 56 46 (by decide) (by decide) (hcl 60 58 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 56 45 (by decide) (by decide) (hcl 60 57 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 56 43 (by decide) (by decide) (hcl 58 57 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 44 43 (by decide) (by decide) (hcl 46 45 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f24 : (((((((b 60 && b 27) || (b 58 && b 29)) || (b 30 && b 57)) || ((b 60 && b 58) && b 30)) || ((b 60 && b 57) && b 29)) || ((b 58 && b 57) && b 27)) || ((b 30 && b 29) && b 27)).toNat ≤ (b 24).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 60 27 (by decide) (by decide) h.1 h.2
      · exact hcl 58 29 (by decide) (by decide) h.1 h.2
      · exact hcl 30 57 (by decide) (by decide) h.1 h.2
      · exact hcl 56 30 (by decide) (by decide) (hcl 60 58 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 56 29 (by decide) (by decide) (hcl 60 57 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 56 27 (by decide) (by decide) (hcl 58 57 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 28 27 (by decide) (by decide) (hcl 30 29 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f36 : (((((((b 60 && b 39) || (b 54 && b 45)) || (b 46 && b 53)) || ((b 60 && b 54) && b 46)) || ((b 60 && b 53) && b 45)) || ((b 54 && b 53) && b 39)) || ((b 46 && b 45) && b 39)).toNat ≤ (b 36).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 60 39 (by decide) (by decide) h.1 h.2
      · exact hcl 54 45 (by decide) (by decide) h.1 h.2
      · exact hcl 46 53 (by decide) (by decide) h.1 h.2
      · exact hcl 52 46 (by decide) (by decide) (hcl 60 54 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 52 45 (by decide) (by decide) (hcl 60 53 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 52 39 (by decide) (by decide) (hcl 54 53 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 44 39 (by decide) (by decide) (hcl 46 45 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f20 : (((((((b 60 && b 23) || (b 54 && b 29)) || (b 30 && b 53)) || ((b 60 && b 54) && b 30)) || ((b 60 && b 53) && b 29)) || ((b 54 && b 53) && b 23)) || ((b 30 && b 29) && b 23)).toNat ≤ (b 20).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 60 23 (by decide) (by decide) h.1 h.2
      · exact hcl 54 29 (by decide) (by decide) h.1 h.2
      · exact hcl 30 53 (by decide) (by decide) h.1 h.2
      · exact hcl 52 30 (by decide) (by decide) (hcl 60 54 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 52 29 (by decide) (by decide) (hcl 60 53 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 52 23 (by decide) (by decide) (hcl 54 53 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 28 23 (by decide) (by decide) (hcl 30 29 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f12 : (((((((b 60 && b 15) || (b 46 && b 29)) || (b 30 && b 45)) || ((b 60 && b 46) && b 30)) || ((b 60 && b 45) && b 29)) || ((b 46 && b 45) && b 15)) || ((b 30 && b 29) && b 15)).toNat ≤ (b 12).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 60 15 (by decide) (by decide) h.1 h.2
      · exact hcl 46 29 (by decide) (by decide) h.1 h.2
      · exact hcl 30 45 (by decide) (by decide) h.1 h.2
      · exact hcl 44 30 (by decide) (by decide) (hcl 60 46 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 44 29 (by decide) (by decide) (hcl 60 45 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 44 15 (by decide) (by decide) (hcl 46 45 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 28 15 (by decide) (by decide) (hcl 30 29 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f34 : (((((((b 58 && b 39) || (b 54 && b 43)) || (b 46 && b 51)) || ((b 58 && b 54) && b 46)) || ((b 58 && b 51) && b 43)) || ((b 54 && b 51) && b 39)) || ((b 46 && b 43) && b 39)).toNat ≤ (b 34).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 58 39 (by decide) (by decide) h.1 h.2
      · exact hcl 54 43 (by decide) (by decide) h.1 h.2
      · exact hcl 46 51 (by decide) (by decide) h.1 h.2
      · exact hcl 50 46 (by decide) (by decide) (hcl 58 54 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 50 43 (by decide) (by decide) (hcl 58 51 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 50 39 (by decide) (by decide) (hcl 54 51 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 42 39 (by decide) (by decide) (hcl 46 43 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f18 : (((((((b 58 && b 23) || (b 54 && b 27)) || (b 30 && b 51)) || ((b 58 && b 54) && b 30)) || ((b 58 && b 51) && b 27)) || ((b 54 && b 51) && b 23)) || ((b 30 && b 27) && b 23)).toNat ≤ (b 18).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 58 23 (by decide) (by decide) h.1 h.2
      · exact hcl 54 27 (by decide) (by decide) h.1 h.2
      · exact hcl 30 51 (by decide) (by decide) h.1 h.2
      · exact hcl 50 30 (by decide) (by decide) (hcl 58 54 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 50 27 (by decide) (by decide) (hcl 58 51 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 50 23 (by decide) (by decide) (hcl 54 51 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 26 23 (by decide) (by decide) (hcl 30 27 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f10 : (((((((b 58 && b 15) || (b 46 && b 27)) || (b 30 && b 43)) || ((b 58 && b 46) && b 30)) || ((b 58 && b 43) && b 27)) || ((b 46 && b 43) && b 15)) || ((b 30 && b 27) && b 15)).toNat ≤ (b 10).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 58 15 (by decide) (by decide) h.1 h.2
      · exact hcl 46 27 (by decide) (by decide) h.1 h.2
      · exact hcl 30 43 (by decide) (by decide) h.1 h.2
      · exact hcl 42 30 (by decide) (by decide) (hcl 58 46 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 42 27 (by decide) (by decide) (hcl 58 43 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 42 15 (by decide) (by decide) (hcl 46 43 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 26 15 (by decide) (by decide) (hcl 30 27 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f6 : (((((((b 54 && b 15) || (b 46 && b 23)) || (b 30 && b 39)) || ((b 54 && b 46) && b 30)) || ((b 54 && b 39) && b 23)) || ((b 46 && b 39) && b 15)) || ((b 30 && b 23) && b 15)).toNat ≤ (b 6).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 54 15 (by decide) (by decide) h.1 h.2
      · exact hcl 46 23 (by decide) (by decide) h.1 h.2
      · exact hcl 30 39 (by decide) (by decide) h.1 h.2
      · exact hcl 38 30 (by decide) (by decide) (hcl 54 46 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 38 23 (by decide) (by decide) (hcl 54 39 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 38 15 (by decide) (by decide) (hcl 46 39 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 22 15 (by decide) (by decide) (hcl 30 23 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f33 : (((((((b 57 && b 39) || (b 53 && b 43)) || (b 45 && b 51)) || ((b 57 && b 53) && b 45)) || ((b 57 && b 51) && b 43)) || ((b 53 && b 51) && b 39)) || ((b 45 && b 43) && b 39)).toNat ≤ (b 33).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 57 39 (by decide) (by decide) h.1 h.2
      · exact hcl 53 43 (by decide) (by decide) h.1 h.2
      · exact hcl 45 51 (by decide) (by decide) h.1 h.2
      · exact hcl 49 45 (by decide) (by decide) (hcl 57 53 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 49 43 (by decide) (by decide) (hcl 57 51 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 49 39 (by decide) (by decide) (hcl 53 51 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 41 39 (by decide) (by decide) (hcl 45 43 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f17 : (((((((b 57 && b 23) || (b 53 && b 27)) || (b 29 && b 51)) || ((b 57 && b 53) && b 29)) || ((b 57 && b 51) && b 27)) || ((b 53 && b 51) && b 23)) || ((b 29 && b 27) && b 23)).toNat ≤ (b 17).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 57 23 (by decide) (by decide) h.1 h.2
      · exact hcl 53 27 (by decide) (by decide) h.1 h.2
      · exact hcl 29 51 (by decide) (by decide) h.1 h.2
      · exact hcl 49 29 (by decide) (by decide) (hcl 57 53 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 49 27 (by decide) (by decide) (hcl 57 51 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 49 23 (by decide) (by decide) (hcl 53 51 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 25 23 (by decide) (by decide) (hcl 29 27 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f9 : (((((((b 57 && b 15) || (b 45 && b 27)) || (b 29 && b 43)) || ((b 57 && b 45) && b 29)) || ((b 57 && b 43) && b 27)) || ((b 45 && b 43) && b 15)) || ((b 29 && b 27) && b 15)).toNat ≤ (b 9).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 57 15 (by decide) (by decide) h.1 h.2
      · exact hcl 45 27 (by decide) (by decide) h.1 h.2
      · exact hcl 29 43 (by decide) (by decide) h.1 h.2
      · exact hcl 41 29 (by decide) (by decide) (hcl 57 45 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 41 27 (by decide) (by decide) (hcl 57 43 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 41 15 (by decide) (by decide) (hcl 45 43 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 25 15 (by decide) (by decide) (hcl 29 27 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f5 : (((((((b 53 && b 15) || (b 45 && b 23)) || (b 29 && b 39)) || ((b 53 && b 45) && b 29)) || ((b 53 && b 39) && b 23)) || ((b 45 && b 39) && b 15)) || ((b 29 && b 23) && b 15)).toNat ≤ (b 5).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 53 15 (by decide) (by decide) h.1 h.2
      · exact hcl 45 23 (by decide) (by decide) h.1 h.2
      · exact hcl 29 39 (by decide) (by decide) h.1 h.2
      · exact hcl 37 29 (by decide) (by decide) (hcl 53 45 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 37 23 (by decide) (by decide) (hcl 53 39 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 37 15 (by decide) (by decide) (hcl 45 39 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 21 15 (by decide) (by decide) (hcl 29 23 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f3 : (((((((b 51 && b 15) || (b 43 && b 23)) || (b 27 && b 39)) || ((b 51 && b 43) && b 27)) || ((b 51 && b 39) && b 23)) || ((b 43 && b 39) && b 15)) || ((b 27 && b 23) && b 15)).toNat ≤ (b 3).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 51 15 (by decide) (by decide) h.1 h.2
      · exact hcl 43 23 (by decide) (by decide) h.1 h.2
      · exact hcl 27 39 (by decide) (by decide) h.1 h.2
      · exact hcl 35 27 (by decide) (by decide) (hcl 51 43 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 35 23 (by decide) (by decide) (hcl 51 39 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 35 15 (by decide) (by decide) (hcl 43 39 (by decide) (by decide) h.1.1 h.1.2) h.2
      · exact hcl 19 15 (by decide) (by decide) (hcl 27 23 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have c := check_six (b 15) (b 23) (b 27) (b 29) (b 30) (b 39) (b 43) (b 45) (b 46) (b 51) (b 53) (b 54) (b 57) (b 58) (b 60)
  rw [Bool.or_eq_true, Bool.and_eq_true] at c
  rcases c with c | ⟨c, d⟩
  · exact Or.inl (by have c := Nat.le_of_ble_eq_true c; omega)
  · have c := Nat.le_of_ble_eq_true c
    have d := Nat.le_of_ble_eq_true d
    exact Or.inr ⟨by omega, by omega⟩

private theorem coded_six (b : ℕ → Bool) (h0 : b 0 = true)
    (hcl : ∀ s t, s < 64 → t < 64 → b s = true → b t = true → b (s &&& t) = true)
    (h : (b 1 = true ∧ b 2 = true ∧ b 4 = true ∧ b 8 = true ∧ b 16 = true ∧ b 32 = true) ∧ ((b 31).toNat + (b 47).toNat + (b 55).toNat + (b 59).toNat + (b 61).toNat + (b 62).toNat ≤ 3 ∨ b 63 = false) ∨
      (b 31 = false ∧ b 47 = false ∧ b 55 = false ∧ b 59 = false ∧ b 61 = false ∧ b 62 = false ∧ b 63 = false) ∧
      ((b 3 = true → b 1 = true ∨ b 2 = true) ∧ (b 5 = true → b 1 = true ∨ b 4 = true) ∧ (b 9 = true → b 1 = true ∨ b 8 = true) ∧ (b 17 = true → b 1 = true ∨ b 16 = true) ∧ (b 33 = true → b 1 = true ∨ b 32 = true) ∧ (b 6 = true → b 2 = true ∨ b 4 = true) ∧ (b 10 = true → b 2 = true ∨ b 8 = true) ∧ (b 18 = true → b 2 = true ∨ b 16 = true) ∧ (b 34 = true → b 2 = true ∨ b 32 = true) ∧ (b 12 = true → b 4 = true ∨ b 8 = true) ∧ (b 20 = true → b 4 = true ∨ b 16 = true) ∧ (b 36 = true → b 4 = true ∨ b 32 = true) ∧ (b 24 = true → b 8 = true ∨ b 16 = true) ∧ (b 40 = true → b 8 = true ∨ b 32 = true) ∧ (b 48 = true → b 16 = true ∨ b 32 = true))) :
    2 * (0 + (b 0).toNat * 0 + (b 1).toNat * 1 + (b 2).toNat * 1 + (b 3).toNat * 2 + (b 4).toNat * 1 + (b 5).toNat * 2 + (b 6).toNat * 2 + (b 7).toNat * 3 + (b 8).toNat * 1 + (b 9).toNat * 2 + (b 10).toNat * 2 + (b 11).toNat * 3 + (b 12).toNat * 2 + (b 13).toNat * 3 + (b 14).toNat * 3 + (b 15).toNat * 4 + (b 16).toNat * 1 + (b 17).toNat * 2 + (b 18).toNat * 2 + (b 19).toNat * 3 + (b 20).toNat * 2 + (b 21).toNat * 3 + (b 22).toNat * 3 + (b 23).toNat * 4 + (b 24).toNat * 2 + (b 25).toNat * 3 + (b 26).toNat * 3 + (b 27).toNat * 4 + (b 28).toNat * 3 + (b 29).toNat * 4 + (b 30).toNat * 4 + (b 31).toNat * 5 + (b 32).toNat * 1 + (b 33).toNat * 2 + (b 34).toNat * 2 + (b 35).toNat * 3 + (b 36).toNat * 2 + (b 37).toNat * 3 + (b 38).toNat * 3 + (b 39).toNat * 4 + (b 40).toNat * 2 + (b 41).toNat * 3 + (b 42).toNat * 3 + (b 43).toNat * 4 + (b 44).toNat * 3 + (b 45).toNat * 4 + (b 46).toNat * 4 + (b 47).toNat * 5 + (b 48).toNat * 2 + (b 49).toNat * 3 + (b 50).toNat * 3 + (b 51).toNat * 4 + (b 52).toNat * 3 + (b 53).toNat * 4 + (b 54).toNat * 4 + (b 55).toNat * 5 + (b 56).toNat * 3 + (b 57).toNat * 4 + (b 58).toNat * 4 + (b 59).toNat * 5 + (b 60).toNat * 4 + (b 61).toNat * 5 + (b 62).toNat * 5 + (b 63).toNat * 6) ≤ 6 * (0 + (b 0).toNat * 1 + (b 1).toNat * 1 + (b 2).toNat * 1 + (b 3).toNat * 1 + (b 4).toNat * 1 + (b 5).toNat * 1 + (b 6).toNat * 1 + (b 7).toNat * 1 + (b 8).toNat * 1 + (b 9).toNat * 1 + (b 10).toNat * 1 + (b 11).toNat * 1 + (b 12).toNat * 1 + (b 13).toNat * 1 + (b 14).toNat * 1 + (b 15).toNat * 1 + (b 16).toNat * 1 + (b 17).toNat * 1 + (b 18).toNat * 1 + (b 19).toNat * 1 + (b 20).toNat * 1 + (b 21).toNat * 1 + (b 22).toNat * 1 + (b 23).toNat * 1 + (b 24).toNat * 1 + (b 25).toNat * 1 + (b 26).toNat * 1 + (b 27).toNat * 1 + (b 28).toNat * 1 + (b 29).toNat * 1 + (b 30).toNat * 1 + (b 31).toNat * 1 + (b 32).toNat * 1 + (b 33).toNat * 1 + (b 34).toNat * 1 + (b 35).toNat * 1 + (b 36).toNat * 1 + (b 37).toNat * 1 + (b 38).toNat * 1 + (b 39).toNat * 1 + (b 40).toNat * 1 + (b 41).toNat * 1 + (b 42).toNat * 1 + (b 43).toNat * 1 + (b 44).toNat * 1 + (b 45).toNat * 1 + (b 46).toNat * 1 + (b 47).toNat * 1 + (b 48).toNat * 1 + (b 49).toNat * 1 + (b 50).toNat * 1 + (b 51).toNat * 1 + (b 52).toNat * 1 + (b 53).toNat * 1 + (b 54).toNat * 1 + (b 55).toNat * 1 + (b 56).toNat * 1 + (b 57).toNat * 1 + (b 58).toNat * 1 + (b 59).toNat * 1 + (b 60).toNat * 1 + (b 61).toNat * 1 + (b 62).toNat * 1 + (b 63).toNat * 1) := by
  have e0 : (b 0).toNat = 1 := by rw [h0]; rfl
  have l := layers b hcl
  rcases h with ⟨⟨s1, s2, s4, s8, s16, s32⟩, h⟩ | ⟨⟨n31, n47, n55, n59, n61, n62, n63⟩, h⟩
  · have z63 := Bool.toNat_le (b 63)
    have z1 : (b 1).toNat = 1 := by rw [s1]; rfl
    have z2 : (b 2).toNat = 1 := by rw [s2]; rfl
    have z4 : (b 4).toNat = 1 := by rw [s4]; rfl
    have z8 : (b 8).toNat = 1 := by rw [s8]; rfl
    have z16 : (b 16).toNat = 1 := by rw [s16]; rfl
    have z32 : (b 32).toNat = 1 := by rw [s32]; rfl
    have y31 := Bool.toNat_le (b 31)
    have y47 := Bool.toNat_le (b 47)
    have y55 := Bool.toNat_le (b 55)
    have y59 := Bool.toNat_le (b 59)
    have y61 := Bool.toNat_le (b 61)
    have y62 := Bool.toNat_le (b 62)
    by_cases h6 : (b 31).toNat + (b 47).toNat + (b 55).toNat + (b 59).toNat + (b 61).toNat + (b 62).toNat = 6
    · have z : (b 63).toNat = 0 := by
        rcases h with h | h
        · omega
        · rw [h]; rfl
      have w31 : b 31 = true := by cases e : b 31 with | true => rfl | false => (rw [e] at h6; simp only [Bool.toNat_false] at h6; omega)
      have w47 : b 47 = true := by cases e : b 47 with | true => rfl | false => (rw [e] at h6; simp only [Bool.toNat_false] at h6; omega)
      have w55 : b 55 = true := by cases e : b 55 with | true => rfl | false => (rw [e] at h6; simp only [Bool.toNat_false] at h6; omega)
      have w59 : b 59 = true := by cases e : b 59 with | true => rfl | false => (rw [e] at h6; simp only [Bool.toNat_false] at h6; omega)
      have w61 : b 61 = true := by cases e : b 61 with | true => rfl | false => (rw [e] at h6; simp only [Bool.toNat_false] at h6; omega)
      have w62 : b 62 = true := by cases e : b 62 with | true => rfl | false => (rw [e] at h6; simp only [Bool.toNat_false] at h6; omega)
      have v60 : b 60 = true := hcl 62 61 (by decide) (by decide) w62 w61
      have v58 : b 58 = true := hcl 62 59 (by decide) (by decide) w62 w59
      have v54 : b 54 = true := hcl 62 55 (by decide) (by decide) w62 w55
      have v46 : b 46 = true := hcl 62 47 (by decide) (by decide) w62 w47
      have v30 : b 30 = true := hcl 62 31 (by decide) (by decide) w62 w31
      have v57 : b 57 = true := hcl 61 59 (by decide) (by decide) w61 w59
      have v53 : b 53 = true := hcl 61 55 (by decide) (by decide) w61 w55
      have v45 : b 45 = true := hcl 61 47 (by decide) (by decide) w61 w47
      have v29 : b 29 = true := hcl 61 31 (by decide) (by decide) w61 w31
      have v51 : b 51 = true := hcl 59 55 (by decide) (by decide) w59 w55
      have v43 : b 43 = true := hcl 59 47 (by decide) (by decide) w59 w47
      have v27 : b 27 = true := hcl 59 31 (by decide) (by decide) w59 w31
      have v39 : b 39 = true := hcl 55 47 (by decide) (by decide) w55 w47
      have v23 : b 23 = true := hcl 55 31 (by decide) (by decide) w55 w31
      have v15 : b 15 = true := hcl 47 31 (by decide) (by decide) w47 w31
      have x48 : (b 48).toNat = 1 := congrArg Bool.toNat (hcl 60 51 (by decide) (by decide) v60 v51)
      have x40 : (b 40).toNat = 1 := congrArg Bool.toNat (hcl 60 43 (by decide) (by decide) v60 v43)
      have x24 : (b 24).toNat = 1 := congrArg Bool.toNat (hcl 60 27 (by decide) (by decide) v60 v27)
      have x36 : (b 36).toNat = 1 := congrArg Bool.toNat (hcl 60 39 (by decide) (by decide) v60 v39)
      have x20 : (b 20).toNat = 1 := congrArg Bool.toNat (hcl 60 23 (by decide) (by decide) v60 v23)
      have x12 : (b 12).toNat = 1 := congrArg Bool.toNat (hcl 60 15 (by decide) (by decide) v60 v15)
      have x34 : (b 34).toNat = 1 := congrArg Bool.toNat (hcl 58 39 (by decide) (by decide) v58 v39)
      have x18 : (b 18).toNat = 1 := congrArg Bool.toNat (hcl 58 23 (by decide) (by decide) v58 v23)
      have x10 : (b 10).toNat = 1 := congrArg Bool.toNat (hcl 58 15 (by decide) (by decide) v58 v15)
      have x6 : (b 6).toNat = 1 := congrArg Bool.toNat (hcl 54 15 (by decide) (by decide) v54 v15)
      have x33 : (b 33).toNat = 1 := congrArg Bool.toNat (hcl 57 39 (by decide) (by decide) v57 v39)
      have x17 : (b 17).toNat = 1 := congrArg Bool.toNat (hcl 57 23 (by decide) (by decide) v57 v23)
      have x9 : (b 9).toNat = 1 := congrArg Bool.toNat (hcl 57 15 (by decide) (by decide) v57 v15)
      have x5 : (b 5).toNat = 1 := congrArg Bool.toNat (hcl 53 15 (by decide) (by decide) v53 v15)
      have x3 : (b 3).toNat = 1 := congrArg Bool.toNat (hcl 51 15 (by decide) (by decide) v51 v15)
      have r15 := Bool.toNat_le (b 15)
      have r23 := Bool.toNat_le (b 23)
      have r27 := Bool.toNat_le (b 27)
      have r29 := Bool.toNat_le (b 29)
      have r30 := Bool.toNat_le (b 30)
      have r39 := Bool.toNat_le (b 39)
      have r43 := Bool.toNat_le (b 43)
      have r45 := Bool.toNat_le (b 45)
      have r46 := Bool.toNat_le (b 46)
      have r51 := Bool.toNat_le (b 51)
      have r53 := Bool.toNat_le (b 53)
      have r54 := Bool.toNat_le (b 54)
      have r57 := Bool.toNat_le (b 57)
      have r58 := Bool.toNat_le (b 58)
      have r60 := Bool.toNat_le (b 60)
      omega
    · rcases h with h | h
      · omega
      · have z : (b 63).toNat = 0 := by rw [h]; rfl
        omega
  · have z31 : (b 31).toNat = 0 := by rw [n31]; rfl
    have z47 : (b 47).toNat = 0 := by rw [n47]; rfl
    have z55 : (b 55).toNat = 0 := by rw [n55]; rfl
    have z59 : (b 59).toNat = 0 := by rw [n59]; rfl
    have z61 : (b 61).toNat = 0 := by rw [n61]; rfl
    have z62 : (b 62).toNat = 0 := by rw [n62]; rfl
    have z63 : (b 63).toNat = 0 := by rw [n63]; rfl
    obtain ⟨t3, t5, t9, t17, t33, t6, t10, t18, t34, t12, t20, t36, t24, t40, t48⟩ := h
    have u3 : (b 3).toNat ≤ (b 1).toNat + (b 2).toNat := by
      cases e : b 3
      · exact Nat.zero_le _
      · rcases t3 e with h | h <;> rw [h] <;> simp
    have u5 : (b 5).toNat ≤ (b 1).toNat + (b 4).toNat := by
      cases e : b 5
      · exact Nat.zero_le _
      · rcases t5 e with h | h <;> rw [h] <;> simp
    have u9 : (b 9).toNat ≤ (b 1).toNat + (b 8).toNat := by
      cases e : b 9
      · exact Nat.zero_le _
      · rcases t9 e with h | h <;> rw [h] <;> simp
    have u17 : (b 17).toNat ≤ (b 1).toNat + (b 16).toNat := by
      cases e : b 17
      · exact Nat.zero_le _
      · rcases t17 e with h | h <;> rw [h] <;> simp
    have u33 : (b 33).toNat ≤ (b 1).toNat + (b 32).toNat := by
      cases e : b 33
      · exact Nat.zero_le _
      · rcases t33 e with h | h <;> rw [h] <;> simp
    have u6 : (b 6).toNat ≤ (b 2).toNat + (b 4).toNat := by
      cases e : b 6
      · exact Nat.zero_le _
      · rcases t6 e with h | h <;> rw [h] <;> simp
    have u10 : (b 10).toNat ≤ (b 2).toNat + (b 8).toNat := by
      cases e : b 10
      · exact Nat.zero_le _
      · rcases t10 e with h | h <;> rw [h] <;> simp
    have u18 : (b 18).toNat ≤ (b 2).toNat + (b 16).toNat := by
      cases e : b 18
      · exact Nat.zero_le _
      · rcases t18 e with h | h <;> rw [h] <;> simp
    have u34 : (b 34).toNat ≤ (b 2).toNat + (b 32).toNat := by
      cases e : b 34
      · exact Nat.zero_le _
      · rcases t34 e with h | h <;> rw [h] <;> simp
    have u12 : (b 12).toNat ≤ (b 4).toNat + (b 8).toNat := by
      cases e : b 12
      · exact Nat.zero_le _
      · rcases t12 e with h | h <;> rw [h] <;> simp
    have u20 : (b 20).toNat ≤ (b 4).toNat + (b 16).toNat := by
      cases e : b 20
      · exact Nat.zero_le _
      · rcases t20 e with h | h <;> rw [h] <;> simp
    have u36 : (b 36).toNat ≤ (b 4).toNat + (b 32).toNat := by
      cases e : b 36
      · exact Nat.zero_le _
      · rcases t36 e with h | h <;> rw [h] <;> simp
    have u24 : (b 24).toNat ≤ (b 8).toNat + (b 16).toNat := by
      cases e : b 24
      · exact Nat.zero_le _
      · rcases t24 e with h | h <;> rw [h] <;> simp
    have u40 : (b 40).toNat ≤ (b 8).toNat + (b 32).toNat := by
      cases e : b 40
      · exact Nat.zero_le _
      · rcases t40 e with h | h <;> rw [h] <;> simp
    have u48 : (b 48).toNat ≤ (b 16).toNat + (b 32).toNat := by
      cases e : b 48
      · exact Nat.zero_le _
      · rcases t48 e with h | h <;> rw [h] <;> simp
    omega

private theorem expand_six (b : ℕ → Bool) (w : ℕ → ℕ) : ∑ s ∈ range 64, (b s).toNat * w s =
    0 + (b 0).toNat * w 0 + (b 1).toNat * w 1 + (b 2).toNat * w 2 + (b 3).toNat * w 3 + (b 4).toNat * w 4 + (b 5).toNat * w 5 + (b 6).toNat * w 6 + (b 7).toNat * w 7 + (b 8).toNat * w 8 + (b 9).toNat * w 9 + (b 10).toNat * w 10 + (b 11).toNat * w 11 + (b 12).toNat * w 12 + (b 13).toNat * w 13 + (b 14).toNat * w 14 + (b 15).toNat * w 15 + (b 16).toNat * w 16 + (b 17).toNat * w 17 + (b 18).toNat * w 18 + (b 19).toNat * w 19 + (b 20).toNat * w 20 + (b 21).toNat * w 21 + (b 22).toNat * w 22 + (b 23).toNat * w 23 + (b 24).toNat * w 24 + (b 25).toNat * w 25 + (b 26).toNat * w 26 + (b 27).toNat * w 27 + (b 28).toNat * w 28 + (b 29).toNat * w 29 + (b 30).toNat * w 30 + (b 31).toNat * w 31 + (b 32).toNat * w 32 + (b 33).toNat * w 33 + (b 34).toNat * w 34 + (b 35).toNat * w 35 + (b 36).toNat * w 36 + (b 37).toNat * w 37 + (b 38).toNat * w 38 + (b 39).toNat * w 39 + (b 40).toNat * w 40 + (b 41).toNat * w 41 + (b 42).toNat * w 42 + (b 43).toNat * w 43 + (b 44).toNat * w 44 + (b 45).toNat * w 45 + (b 46).toNat * w 46 + (b 47).toNat * w 47 + (b 48).toNat * w 48 + (b 49).toNat * w 49 + (b 50).toNat * w 50 + (b 51).toNat * w 51 + (b 52).toNat * w 52 + (b 53).toNat * w 53 + (b 54).toNat * w 54 + (b 55).toNat * w 55 + (b 56).toNat * w 56 + (b 57).toNat * w 57 + (b 58).toNat * w 58 + (b 59).toNat * w 59 + (b 60).toNat * w 60 + (b 61).toNat * w 61 + (b 62).toNat * w 62 + (b 63).toNat * w 63 := by
  simp only [sum_range_succ, sum_range_zero]

private def dec6 (s : ℕ) : Finset (Fin 6) := univ.filter fun i => s.testBit i = true
private theorem dec6_and (s t : ℕ) : dec6 (s &&& t) = dec6 s ∩ dec6 t := by
  ext i; simp [dec6, Nat.testBit_and]
private theorem dec6_inj : ∀ s ∈ range 64, ∀ t ∈ range 64, dec6 s = dec6 t → s = t := by
  decide +kernel
private theorem dec6_surj : ∀ T : Finset (Fin 6), ∃ s < 64, dec6 s = T := by decide +kernel

/-- Mean size at most three for a closed family on six points: with all singletons and either at
most three members of size five or without the full set; or with members of size at most four
and no atom of size two. -/
private theorem six_fin (G : Finset (Finset (Fin 6))) (h0 : ∅ ∈ G)
    (hG : ∀ S ∈ G, ∀ T ∈ G, S ∩ T ∈ G)
    (h : ((∀ i, {i} ∈ G) ∧ ((univ.filter fun i => univ.erase i ∈ G).card ≤ 3 ∨ univ ∉ G)) ∨
      ((∀ T ∈ G, T.card ≤ 4) ∧ ∀ i j, i ≠ j → {i, j} ∈ G → {i} ∈ G ∨ {j} ∈ G)) :
    2 * ∑ T ∈ G, T.card ≤ 6 * G.card := by
  classical
  let b : ℕ → Bool := fun s => decide (dec6 s ∈ G)
  have hb (s : ℕ) : b s = true ↔ dec6 s ∈ G := by simp [b]
  have key (g : Finset (Fin 6) → ℕ) : ∑ T ∈ G, g T = ∑ s ∈ range 64, (b s).toNat * g (dec6 s) := by
    have e : G = ((range 64).filter (fun s => b s = true)).image dec6 := by
      ext T
      simp only [mem_image, mem_filter, mem_range, hb]
      constructor
      · intro hT
        obtain ⟨s, hs, rfl⟩ := dec6_surj T
        exact ⟨s, ⟨hs, hT⟩, rfl⟩
      · rintro ⟨s, ⟨_, hT⟩, rfl⟩
        exact hT
    conv_lhs => rw [e]
    rw [sum_image (fun s hs t ht e => dec6_inj s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 e),
      sum_filter]
    refine sum_congr rfl fun s _ => ?_
    cases b s <;> simp
  have hc : ∀ s ∈ range 64, (dec6 s).card = (List.range 6).countP fun i => s.testBit i := by
    decide +kernel
  have k1 := key card
  have k2 := key fun _ => 1
  have k1' : ∑ s ∈ range 64, (b s).toNat * (dec6 s).card =
      ∑ s ∈ range 64, (b s).toNat * (List.range 6).countP fun i => s.testBit i :=
    sum_congr rfl fun s hs => by rw [hc s hs]
  rw [k1'] at k1
  rw [expand_six b (fun s => (List.range 6).countP fun i => s.testBit i)] at k1
  rw [expand_six b fun _ => 1] at k2
  rw [← card_eq_sum_ones] at k2
  rw [k1, k2]
  refine coded_six b ((hb 0).mpr (by simpa [dec6] using h0)) (fun s t _ _ hs ht => (hb _).mpr ?_) ?_
  · rw [dec6_and]
    exact hG _ ((hb s).mp hs) _ ((hb t).mp ht)
  · have no (s : ℕ) (hs : dec6 s ∉ G) : b s = false := by
      rw [← Bool.not_eq_true, hb]
      exact hs
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · refine Or.inl ⟨⟨(hb _).mpr ?_, (hb _).mpr ?_, (hb _).mpr ?_, (hb _).mpr ?_, (hb _).mpr ?_,
        (hb _).mpr ?_⟩, ?_⟩
      · exact (by decide : dec6 1 = {0}) ▸ h 0
      · exact (by decide : dec6 2 = {1}) ▸ h 1
      · exact (by decide : dec6 4 = {2}) ▸ h 2
      · exact (by decide : dec6 8 = {3}) ▸ h 3
      · exact (by decide : dec6 16 = {4}) ▸ h 4
      · exact (by decide : dec6 32 = {5}) ▸ h 5
      · refine h'.imp (fun h' => ?_) fun h' => no _ ((by decide : dec6 63 = univ) ▸ h')
        have hn (s : ℕ) : (b s).toNat = if dec6 s ∈ G then 1 else 0 := by
          by_cases e : dec6 s ∈ G <;> simp [b, e]
        rw [card_filter, Fin.sum_univ_six,
          (by decide : univ.erase (0 : Fin 6) = dec6 62), (by decide : univ.erase (1 : Fin 6) = dec6 61),
          (by decide : univ.erase (2 : Fin 6) = dec6 59), (by decide : univ.erase (3 : Fin 6) = dec6 55),
          (by decide : univ.erase (4 : Fin 6) = dec6 47), (by decide : univ.erase (5 : Fin 6) = dec6 31),
          ← hn, ← hn, ← hn, ← hn, ← hn, ← hn] at h'
        omega
    · have no' (s : ℕ) (hs : 4 < (dec6 s).card) : b s = false :=
        no s fun hT => absurd (h _ hT) (not_le.mpr hs)
      have pr (i j : Fin 6) (s u v : ℕ) (hij : i ≠ j) (hs : dec6 s = {i, j}) (hu : dec6 u = {i})
          (hv : dec6 v = {j}) : b s = true → b u = true ∨ b v = true := by
        rw [hb, hb, hb, hs, hu, hv]
        exact h' i j hij
      refine Or.inr ⟨⟨no' _ (by decide), no' _ (by decide), no' _ (by decide), no' _ (by decide),
        no' _ (by decide), no' _ (by decide), no' _ (by decide)⟩, ?_⟩
      exact ⟨pr 0 1 3 1 2 (by decide) (by decide) (by decide) (by decide),
        pr 0 2 5 1 4 (by decide) (by decide) (by decide) (by decide),
        pr 0 3 9 1 8 (by decide) (by decide) (by decide) (by decide),
        pr 0 4 17 1 16 (by decide) (by decide) (by decide) (by decide),
        pr 0 5 33 1 32 (by decide) (by decide) (by decide) (by decide),
        pr 1 2 6 2 4 (by decide) (by decide) (by decide) (by decide),
        pr 1 3 10 2 8 (by decide) (by decide) (by decide) (by decide),
        pr 1 4 18 2 16 (by decide) (by decide) (by decide) (by decide),
        pr 1 5 34 2 32 (by decide) (by decide) (by decide) (by decide),
        pr 2 3 12 4 8 (by decide) (by decide) (by decide) (by decide),
        pr 2 4 20 4 16 (by decide) (by decide) (by decide) (by decide),
        pr 2 5 36 4 32 (by decide) (by decide) (by decide) (by decide),
        pr 3 4 24 8 16 (by decide) (by decide) (by decide) (by decide),
        pr 3 5 40 8 32 (by decide) (by decide) (by decide) (by decide),
        pr 4 5 48 16 32 (by decide) (by decide) (by decide) (by decide)⟩

/-- The same statement on a set of six points. -/
private theorem six {α : Type*} [DecidableEq α] (P : Finset α) (G : Finset (Finset α))
    (h6 : P.card = 6) (hs : ∀ T ∈ G, T ⊆ P) (h0 : ∅ ∈ G) (hG : ∀ S ∈ G, ∀ T ∈ G, S ∩ T ∈ G)
    (h : ((∀ i ∈ P, {i} ∈ G) ∧ ((P.filter fun i => P.erase i ∈ G).card ≤ 3 ∨ P ∉ G)) ∨
      ((∀ T ∈ G, T.card ≤ 4) ∧ ∀ i j, i ≠ j → {i, j} ∈ G → {i} ∈ G ∨ {j} ∈ G)) :
    2 * ∑ T ∈ G, T.card ≤ P.card * G.card := by
  classical
  let e : Fin 6 ↪ α := (P.equivFinOfCardEq h6).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he : univ.map e = P := by
    ext x
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ((P.equivFinOfCardEq h6).symm i).2
    · intro hx
      exact ⟨P.equivFinOfCardEq h6 ⟨x, hx⟩, by simp [e]⟩
  let G' : Finset (Finset (Fin 6)) := univ.filter fun T => T.map e ∈ G
  have mG (T : Finset (Fin 6)) : T ∈ G' ↔ T.map e ∈ G := by simp [G']
  have hG' : G'.map (mapEmbedding e).toEmbedding = G := by
    ext S
    constructor
    · intro hS
      obtain ⟨T, hT, rfl⟩ := mem_map.mp hS
      exact (mG T).mp hT
    · intro hS
      obtain ⟨T, _, rfl⟩ := subset_map_iff.mp (he.symm ▸ hs S hS)
      exact mem_map.mpr ⟨T, (mG T).mpr hS, rfl⟩
  have r := six_fin G' (by simpa [G'] using h0) (by
    intro S hS T hT
    rw [mG] at hS hT ⊢
    rw [map_inter]
    exact hG _ hS _ hT) (by
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · refine Or.inl ⟨fun i => ?_, h'.imp (fun h' => ?_) fun h' => ?_⟩
      · rw [mG, map_singleton]
        exact h _ (he ▸ mem_map_of_mem e (mem_univ i))
      · refine le_trans ?_ h'
        rw [← card_map e]
        refine card_le_card fun x hx => ?_
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
        have h1 := (mG _).mp (mem_filter.mp hi).2
        rw [map_erase, he] at h1
        exact mem_filter.mpr ⟨he ▸ mem_map_of_mem e (mem_univ i), h1⟩
      · rw [mG, he]
        exact h'
    · refine Or.inr ⟨fun T hT => ?_, fun i j hij => ?_⟩
      · have := h _ ((mG T).mp hT)
        rwa [card_map] at this
      · rw [mG, mG, mG, map_insert, map_singleton, map_singleton]
        exact h' _ _ fun h => hij (e.injective h))
  rw [h6, ← hG', sum_map, card_map]
  simpa using r

/-- Weight of a class of `a` points: a single point counts twice. -/
private def om (a : ℕ) : ℕ := if a = 0 then 0 else max 2 a

private theorem om0 : om 0 = 0 := rfl
private theorem om1 : om 1 = 2 := rfl
private theorem om2 : om 2 = 2 := rfl
private theorem om3 : om 3 = 3 := rfl
private theorem om4 : om 4 = 4 := rfl
private theorem om5 : om 5 = 5 := rfl
private theorem om6 : om 6 = 6 := rfl

private theorem sizes_mem : ∀ (a : Fin 2) (b : Fin 3) (c : Fin 4) (d : Fin 7), a.val ≤ b.val → b.val ≤ c.val →
    c.val ≤ d.val → a.val + b.val + c.val + d.val ≤ 6 → (a.val, b.val, c.val, d.val) ∈ [(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 2), (0, 0, 0, 3), (0, 0, 0, 4), (0, 0, 0, 5), (0, 0, 0, 6), (0, 0, 1, 1), (0, 0, 1, 2), (0, 0, 1, 3), (0, 0, 1, 4), (0, 0, 1, 5), (0, 0, 2, 2), (0, 0, 2, 3), (0, 0, 2, 4), (0, 0, 3, 3), (0, 1, 1, 1), (0, 1, 1, 2), (0, 1, 1, 3), (0, 1, 1, 4), (0, 1, 2, 2), (0, 1, 2, 3), (0, 2, 2, 2), (1, 1, 1, 1), (1, 1, 1, 2), (1, 1, 1, 3), (1, 1, 2, 2)] := by
  decide +kernel

private theorem meet {x y z : Bool} (h : x = true → y = true → z = true) :
    x.toNat + y.toNat ≤ 1 + z.toNat := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- At most four classes, with sizes in increasing order. -/
private theorem coded_four (b : ℕ → Bool) (h0 : b 0 = true)
    (hcl : ∀ s t, s < 16 → t < 16 → b s = true → b t = true → b (s &&& t) = true)
    (h : (b 3 = true → b 1 = true ∨ b 2 = true) ∧ (b 5 = true → b 1 = true ∨ b 4 = true) ∧ (b 9 = true → b 1 = true ∨ b 8 = true) ∧ (b 6 = true → b 2 = true ∨ b 4 = true) ∧ (b 10 = true → b 2 = true ∨ b 8 = true) ∧ (b 12 = true → b 4 = true ∨ b 8 = true))
    (s0 s1 s2 s3 : ℕ) (h01 : s0 ≤ s1) (h12 : s1 ≤ s2) (h23 : s2 ≤ s3) (hs : s0 + s1 + s2 + s3 ≤ 6)
    (hz : (b 1 = true → s0 ≤ 4 ∧ 1 ≤ s0) ∧
    (b 2 = true → s1 ≤ 4 ∧ 1 ≤ s1) ∧
    (b 3 = true → s0 + s1 ≤ 4 ∧ 1 ≤ s0 ∧ 1 ≤ s1) ∧
    (b 4 = true → s2 ≤ 4 ∧ 1 ≤ s2) ∧
    (b 5 = true → s0 + s2 ≤ 4 ∧ 1 ≤ s0 ∧ 1 ≤ s2) ∧
    (b 6 = true → s1 + s2 ≤ 4 ∧ 1 ≤ s1 ∧ 1 ≤ s2) ∧
    (b 7 = true → s0 + s1 + s2 ≤ 4 ∧ 1 ≤ s0 ∧ 1 ≤ s1 ∧ 1 ≤ s2) ∧
    (b 8 = true → s3 ≤ 4 ∧ 1 ≤ s3) ∧
    (b 9 = true → s0 + s3 ≤ 4 ∧ 1 ≤ s0 ∧ 1 ≤ s3) ∧
    (b 10 = true → s1 + s3 ≤ 4 ∧ 1 ≤ s1 ∧ 1 ≤ s3) ∧
    (b 11 = true → s0 + s1 + s3 ≤ 4 ∧ 1 ≤ s0 ∧ 1 ≤ s1 ∧ 1 ≤ s3) ∧
    (b 12 = true → s2 + s3 ≤ 4 ∧ 1 ≤ s2 ∧ 1 ≤ s3) ∧
    (b 13 = true → s0 + s2 + s3 ≤ 4 ∧ 1 ≤ s0 ∧ 1 ≤ s2 ∧ 1 ≤ s3) ∧
    (b 14 = true → s1 + s2 + s3 ≤ 4 ∧ 1 ≤ s1 ∧ 1 ≤ s2 ∧ 1 ≤ s3) ∧
    (b 15 = true → s0 + s1 + s2 + s3 ≤ 4 ∧ 1 ≤ s0 ∧ 1 ≤ s1 ∧ 1 ≤ s2 ∧ 1 ≤ s3)) :
    2 * ((b 1).toNat * (om s0) + (b 2).toNat * (om s1) + (b 3).toNat * (om s0 + om s1) + (b 4).toNat * (om s2) + (b 5).toNat * (om s0 + om s2) + (b 6).toNat * (om s1 + om s2) + (b 7).toNat * (om s0 + om s1 + om s2) + (b 8).toNat * (om s3) + (b 9).toNat * (om s0 + om s3) + (b 10).toNat * (om s1 + om s3) + (b 11).toNat * (om s0 + om s1 + om s3) + (b 12).toNat * (om s2 + om s3) + (b 13).toNat * (om s0 + om s2 + om s3) + (b 14).toNat * (om s1 + om s2 + om s3) + (b 15).toNat * (om s0 + om s1 + om s2 + om s3)) ≤
      ((b 0).toNat + (b 1).toNat + (b 2).toNat + (b 3).toNat + (b 4).toNat + (b 5).toNat + (b 6).toNat + (b 7).toNat + (b 8).toNat + (b 9).toNat + (b 10).toNat + (b 11).toNat + (b 12).toNat + (b 13).toNat + (b 14).toNat + (b 15).toNat) *
        (om s0 + om s1 + om s2 + om s3 + (6 - (s0 + s1 + s2 + s3))) := by
  have e0 : (b 0).toNat = 1 := by rw [h0]; rfl
  obtain ⟨t3, t5, t9, t6, t10, t12⟩ := h
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩ := hz
  have u3 : (b 3).toNat ≤ (b 1).toNat + (b 2).toNat := by
    cases e : b 3
    · exact Nat.zero_le _
    · rcases t3 e with h | h <;> rw [h] <;> simp
  have u5 : (b 5).toNat ≤ (b 1).toNat + (b 4).toNat := by
    cases e : b 5
    · exact Nat.zero_le _
    · rcases t5 e with h | h <;> rw [h] <;> simp
  have u9 : (b 9).toNat ≤ (b 1).toNat + (b 8).toNat := by
    cases e : b 9
    · exact Nat.zero_le _
    · rcases t9 e with h | h <;> rw [h] <;> simp
  have u6 : (b 6).toNat ≤ (b 2).toNat + (b 4).toNat := by
    cases e : b 6
    · exact Nat.zero_le _
    · rcases t6 e with h | h <;> rw [h] <;> simp
  have u10 : (b 10).toNat ≤ (b 2).toNat + (b 8).toNat := by
    cases e : b 10
    · exact Nat.zero_le _
    · rcases t10 e with h | h <;> rw [h] <;> simp
  have u12 : (b 12).toNat ≤ (b 4).toNat + (b 8).toNat := by
    cases e : b 12
    · exact Nat.zero_le _
    · rcases t12 e with h | h <;> rw [h] <;> simp
  have c2x1 : (b 2).toNat + (b 1).toNat ≤ 1 + (b 0).toNat := meet (hcl 2 1 (by decide) (by decide))
  have c4x1 : (b 4).toNat + (b 1).toNat ≤ 1 + (b 0).toNat := meet (hcl 4 1 (by decide) (by decide))
  have c4x2 : (b 4).toNat + (b 2).toNat ≤ 1 + (b 0).toNat := meet (hcl 4 2 (by decide) (by decide))
  have c4x3 : (b 4).toNat + (b 3).toNat ≤ 1 + (b 0).toNat := meet (hcl 4 3 (by decide) (by decide))
  have c5x2 : (b 5).toNat + (b 2).toNat ≤ 1 + (b 0).toNat := meet (hcl 5 2 (by decide) (by decide))
  have c5x3 : (b 5).toNat + (b 3).toNat ≤ 1 + (b 1).toNat := meet (hcl 5 3 (by decide) (by decide))
  have c6x1 : (b 6).toNat + (b 1).toNat ≤ 1 + (b 0).toNat := meet (hcl 6 1 (by decide) (by decide))
  have c6x3 : (b 6).toNat + (b 3).toNat ≤ 1 + (b 2).toNat := meet (hcl 6 3 (by decide) (by decide))
  have c6x5 : (b 6).toNat + (b 5).toNat ≤ 1 + (b 4).toNat := meet (hcl 6 5 (by decide) (by decide))
  have c8x1 : (b 8).toNat + (b 1).toNat ≤ 1 + (b 0).toNat := meet (hcl 8 1 (by decide) (by decide))
  have c8x2 : (b 8).toNat + (b 2).toNat ≤ 1 + (b 0).toNat := meet (hcl 8 2 (by decide) (by decide))
  have c8x3 : (b 8).toNat + (b 3).toNat ≤ 1 + (b 0).toNat := meet (hcl 8 3 (by decide) (by decide))
  have c8x4 : (b 8).toNat + (b 4).toNat ≤ 1 + (b 0).toNat := meet (hcl 8 4 (by decide) (by decide))
  have c8x5 : (b 8).toNat + (b 5).toNat ≤ 1 + (b 0).toNat := meet (hcl 8 5 (by decide) (by decide))
  have c8x6 : (b 8).toNat + (b 6).toNat ≤ 1 + (b 0).toNat := meet (hcl 8 6 (by decide) (by decide))
  have c8x7 : (b 8).toNat + (b 7).toNat ≤ 1 + (b 0).toNat := meet (hcl 8 7 (by decide) (by decide))
  have c9x2 : (b 9).toNat + (b 2).toNat ≤ 1 + (b 0).toNat := meet (hcl 9 2 (by decide) (by decide))
  have c9x3 : (b 9).toNat + (b 3).toNat ≤ 1 + (b 1).toNat := meet (hcl 9 3 (by decide) (by decide))
  have c9x4 : (b 9).toNat + (b 4).toNat ≤ 1 + (b 0).toNat := meet (hcl 9 4 (by decide) (by decide))
  have c9x5 : (b 9).toNat + (b 5).toNat ≤ 1 + (b 1).toNat := meet (hcl 9 5 (by decide) (by decide))
  have c9x6 : (b 9).toNat + (b 6).toNat ≤ 1 + (b 0).toNat := meet (hcl 9 6 (by decide) (by decide))
  have c9x7 : (b 9).toNat + (b 7).toNat ≤ 1 + (b 1).toNat := meet (hcl 9 7 (by decide) (by decide))
  have c10x1 : (b 10).toNat + (b 1).toNat ≤ 1 + (b 0).toNat := meet (hcl 10 1 (by decide) (by decide))
  have c10x3 : (b 10).toNat + (b 3).toNat ≤ 1 + (b 2).toNat := meet (hcl 10 3 (by decide) (by decide))
  have c10x4 : (b 10).toNat + (b 4).toNat ≤ 1 + (b 0).toNat := meet (hcl 10 4 (by decide) (by decide))
  have c10x5 : (b 10).toNat + (b 5).toNat ≤ 1 + (b 0).toNat := meet (hcl 10 5 (by decide) (by decide))
  have c10x6 : (b 10).toNat + (b 6).toNat ≤ 1 + (b 2).toNat := meet (hcl 10 6 (by decide) (by decide))
  have c10x7 : (b 10).toNat + (b 7).toNat ≤ 1 + (b 2).toNat := meet (hcl 10 7 (by decide) (by decide))
  have c10x9 : (b 10).toNat + (b 9).toNat ≤ 1 + (b 8).toNat := meet (hcl 10 9 (by decide) (by decide))
  have c11x4 : (b 11).toNat + (b 4).toNat ≤ 1 + (b 0).toNat := meet (hcl 11 4 (by decide) (by decide))
  have c11x5 : (b 11).toNat + (b 5).toNat ≤ 1 + (b 1).toNat := meet (hcl 11 5 (by decide) (by decide))
  have c11x6 : (b 11).toNat + (b 6).toNat ≤ 1 + (b 2).toNat := meet (hcl 11 6 (by decide) (by decide))
  have c11x7 : (b 11).toNat + (b 7).toNat ≤ 1 + (b 3).toNat := meet (hcl 11 7 (by decide) (by decide))
  have c12x1 : (b 12).toNat + (b 1).toNat ≤ 1 + (b 0).toNat := meet (hcl 12 1 (by decide) (by decide))
  have c12x2 : (b 12).toNat + (b 2).toNat ≤ 1 + (b 0).toNat := meet (hcl 12 2 (by decide) (by decide))
  have c12x3 : (b 12).toNat + (b 3).toNat ≤ 1 + (b 0).toNat := meet (hcl 12 3 (by decide) (by decide))
  have c12x5 : (b 12).toNat + (b 5).toNat ≤ 1 + (b 4).toNat := meet (hcl 12 5 (by decide) (by decide))
  have c12x6 : (b 12).toNat + (b 6).toNat ≤ 1 + (b 4).toNat := meet (hcl 12 6 (by decide) (by decide))
  have c12x7 : (b 12).toNat + (b 7).toNat ≤ 1 + (b 4).toNat := meet (hcl 12 7 (by decide) (by decide))
  have c12x9 : (b 12).toNat + (b 9).toNat ≤ 1 + (b 8).toNat := meet (hcl 12 9 (by decide) (by decide))
  have c12x10 : (b 12).toNat + (b 10).toNat ≤ 1 + (b 8).toNat := meet (hcl 12 10 (by decide) (by decide))
  have c12x11 : (b 12).toNat + (b 11).toNat ≤ 1 + (b 8).toNat := meet (hcl 12 11 (by decide) (by decide))
  have c13x2 : (b 13).toNat + (b 2).toNat ≤ 1 + (b 0).toNat := meet (hcl 13 2 (by decide) (by decide))
  have c13x3 : (b 13).toNat + (b 3).toNat ≤ 1 + (b 1).toNat := meet (hcl 13 3 (by decide) (by decide))
  have c13x6 : (b 13).toNat + (b 6).toNat ≤ 1 + (b 4).toNat := meet (hcl 13 6 (by decide) (by decide))
  have c13x7 : (b 13).toNat + (b 7).toNat ≤ 1 + (b 5).toNat := meet (hcl 13 7 (by decide) (by decide))
  have c13x10 : (b 13).toNat + (b 10).toNat ≤ 1 + (b 8).toNat := meet (hcl 13 10 (by decide) (by decide))
  have c13x11 : (b 13).toNat + (b 11).toNat ≤ 1 + (b 9).toNat := meet (hcl 13 11 (by decide) (by decide))
  have c14x1 : (b 14).toNat + (b 1).toNat ≤ 1 + (b 0).toNat := meet (hcl 14 1 (by decide) (by decide))
  have c14x3 : (b 14).toNat + (b 3).toNat ≤ 1 + (b 2).toNat := meet (hcl 14 3 (by decide) (by decide))
  have c14x5 : (b 14).toNat + (b 5).toNat ≤ 1 + (b 4).toNat := meet (hcl 14 5 (by decide) (by decide))
  have c14x7 : (b 14).toNat + (b 7).toNat ≤ 1 + (b 6).toNat := meet (hcl 14 7 (by decide) (by decide))
  have c14x9 : (b 14).toNat + (b 9).toNat ≤ 1 + (b 8).toNat := meet (hcl 14 9 (by decide) (by decide))
  have c14x11 : (b 14).toNat + (b 11).toNat ≤ 1 + (b 10).toNat := meet (hcl 14 11 (by decide) (by decide))
  have c14x13 : (b 14).toNat + (b 13).toNat ≤ 1 + (b 12).toNat := meet (hcl 14 13 (by decide) (by decide))
  have z1 : (b 1).toNat * (s0) ≤ 4 * (b 1).toNat ∧
      (b 1).toNat ≤ s0 := by
    cases e : b 1
    · simp
    · have := y1 e
      simpa using this
  have z2 : (b 2).toNat * (s1) ≤ 4 * (b 2).toNat ∧
      (b 2).toNat ≤ s1 := by
    cases e : b 2
    · simp
    · have := y2 e
      simpa using this
  have z3 : (b 3).toNat * (s0 + s1) ≤ 4 * (b 3).toNat ∧
      (b 3).toNat ≤ s0 ∧
      (b 3).toNat ≤ s1 := by
    cases e : b 3
    · simp
    · have := y3 e
      simpa using this
  have z4 : (b 4).toNat * (s2) ≤ 4 * (b 4).toNat ∧
      (b 4).toNat ≤ s2 := by
    cases e : b 4
    · simp
    · have := y4 e
      simpa using this
  have z5 : (b 5).toNat * (s0 + s2) ≤ 4 * (b 5).toNat ∧
      (b 5).toNat ≤ s0 ∧
      (b 5).toNat ≤ s2 := by
    cases e : b 5
    · simp
    · have := y5 e
      simpa using this
  have z6 : (b 6).toNat * (s1 + s2) ≤ 4 * (b 6).toNat ∧
      (b 6).toNat ≤ s1 ∧
      (b 6).toNat ≤ s2 := by
    cases e : b 6
    · simp
    · have := y6 e
      simpa using this
  have z7 : (b 7).toNat * (s0 + s1 + s2) ≤ 4 * (b 7).toNat ∧
      (b 7).toNat ≤ s0 ∧
      (b 7).toNat ≤ s1 ∧
      (b 7).toNat ≤ s2 := by
    cases e : b 7
    · simp
    · have := y7 e
      simpa using this
  have z8 : (b 8).toNat * (s3) ≤ 4 * (b 8).toNat ∧
      (b 8).toNat ≤ s3 := by
    cases e : b 8
    · simp
    · have := y8 e
      simpa using this
  have z9 : (b 9).toNat * (s0 + s3) ≤ 4 * (b 9).toNat ∧
      (b 9).toNat ≤ s0 ∧
      (b 9).toNat ≤ s3 := by
    cases e : b 9
    · simp
    · have := y9 e
      simpa using this
  have z10 : (b 10).toNat * (s1 + s3) ≤ 4 * (b 10).toNat ∧
      (b 10).toNat ≤ s1 ∧
      (b 10).toNat ≤ s3 := by
    cases e : b 10
    · simp
    · have := y10 e
      simpa using this
  have z11 : (b 11).toNat * (s0 + s1 + s3) ≤ 4 * (b 11).toNat ∧
      (b 11).toNat ≤ s0 ∧
      (b 11).toNat ≤ s1 ∧
      (b 11).toNat ≤ s3 := by
    cases e : b 11
    · simp
    · have := y11 e
      simpa using this
  have z12 : (b 12).toNat * (s2 + s3) ≤ 4 * (b 12).toNat ∧
      (b 12).toNat ≤ s2 ∧
      (b 12).toNat ≤ s3 := by
    cases e : b 12
    · simp
    · have := y12 e
      simpa using this
  have z13 : (b 13).toNat * (s0 + s2 + s3) ≤ 4 * (b 13).toNat ∧
      (b 13).toNat ≤ s0 ∧
      (b 13).toNat ≤ s2 ∧
      (b 13).toNat ≤ s3 := by
    cases e : b 13
    · simp
    · have := y13 e
      simpa using this
  have z14 : (b 14).toNat * (s1 + s2 + s3) ≤ 4 * (b 14).toNat ∧
      (b 14).toNat ≤ s1 ∧
      (b 14).toNat ≤ s2 ∧
      (b 14).toNat ≤ s3 := by
    cases e : b 14
    · simp
    · have := y14 e
      simpa using this
  have z15 : (b 15).toNat * (s0 + s1 + s2 + s3) ≤ 4 * (b 15).toNat ∧
      (b 15).toNat ≤ s0 ∧
      (b 15).toNat ≤ s1 ∧
      (b 15).toNat ≤ s2 ∧
      (b 15).toNat ≤ s3 := by
    cases e : b 15
    · simp
    · have := y15 e
      simpa using this
  clear y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 t3 t5 t9 t6 t10 t12 hcl
  have l1 := Bool.toNat_le (b 1)
  have l2 := Bool.toNat_le (b 2)
  have l3 := Bool.toNat_le (b 3)
  have l4 := Bool.toNat_le (b 4)
  have l5 := Bool.toNat_le (b 5)
  have l6 := Bool.toNat_le (b 6)
  have l7 := Bool.toNat_le (b 7)
  have l8 := Bool.toNat_le (b 8)
  have l9 := Bool.toNat_le (b 9)
  have l10 := Bool.toNat_le (b 10)
  have l11 := Bool.toNat_le (b 11)
  have l12 := Bool.toNat_le (b 12)
  have l13 := Bool.toNat_le (b 13)
  have l14 := Bool.toNat_le (b 14)
  have l15 := Bool.toNat_le (b 15)
  generalize (b 0).toNat = v0 at * ; generalize (b 1).toNat = v1 at * ; generalize (b 2).toNat = v2 at * ; generalize (b 3).toNat = v3 at * ; generalize (b 4).toNat = v4 at * ; generalize (b 5).toNat = v5 at * ; generalize (b 6).toNat = v6 at * ; generalize (b 7).toNat = v7 at * ; generalize (b 8).toNat = v8 at * ; generalize (b 9).toNat = v9 at * ; generalize (b 10).toNat = v10 at * ; generalize (b 11).toNat = v11 at * ; generalize (b 12).toNat = v12 at * ; generalize (b 13).toNat = v13 at * ; generalize (b 14).toNat = v14 at * ; generalize (b 15).toNat = v15 at *
  have hm := sizes_mem ⟨s0, by omega⟩ ⟨s1, by omega⟩ ⟨s2, by omega⟩ ⟨s3, by omega⟩ h01 h12 h23 hs
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  clear hs h01 h12 h23
  rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, z1.2, z2.2, z3.2.1, z4.2, z5.2.1, z6.2.1, z7.2.1, z8.2, z9.2.1, z10.2.1, z11.2.1, z12.2.1, z13.2.1, z14.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, z1.2, z2.2, z3.2.1, z4.2, z5.2.1, z6.2.1, z7.2.1, z9.2.1, z10.2.1, z11.2.1, z12.2.1, z13.2.1, z14.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, z1.2, z2.2, z3.2.1, z4.2, z5.2.1, z6.2.1, z7.2.1, z9.2.1, z10.2.1, z11.2.1, z12.2.1, z13.2.1, z14.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, z1.2, z2.2, z3.2.1, z4.2, z5.2.1, z6.2.1, z7.2.1, z9.2.1, z10.2.1, z11.2.1, z12.2.1, z13.2.1, z14.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, l8, z1.2, z2.2, z3.2.1, z4.2, z5.2.1, z6.2.1, z7.2.1, z9.2.1, z10.2.1, z11.2.1, z12.2.1, z13.2.1, z14.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, z1.2, z2.2, z3.2.1, z4.2, z5.2.1, z6.2.1, z7.2.1, z8.1, z9.2.1, z10.2.1, z11.2.1, z12.2.1, z13.2.1, z14.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, z1.2, z2.2, z3.2.1, z4.2, z5.2.1, z6.2.1, z7.2.1, z8.1, z9.2.1, z10.2.1, z11.2.1, z12.2.1, z13.2.1, z14.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, z1.2, z2.2, z3.2.1, z5.2.1, z6.2.1, z7.2.1, z9.2.1, z10.2.1, z11.2.1, z13.2.1, z14.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, u12, z1.2, z2.2, z3.2.1, z5.2.1, z6.2.1, z7.2.1, z9.2.1, z10.2.1, z11.2.1, z13.2.1, z14.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, u12, l12, z1.2, z2.2, z3.2.1, z5.2.1, z6.2.1, z7.2.1, z9.2.1, z10.2.1, z11.2.1, z13.2.1, z14.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, l8, z1.2, z2.2, z3.2.1, z5.2.1, z6.2.1, z7.2.1, z9.2.1, z10.2.1, z11.2.1, z12.1, z13.2.1, z14.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, z1.2, z2.2, z3.2.1, z5.2.1, z6.2.1, z7.2.1, z8.1, z9.2.1, z10.2.1, z11.2.1, z12.1, z13.2.1, z14.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, u12, z1.2, z2.2, z3.2.1, z5.2.1, z6.2.1, z7.2.1, z9.2.1, z10.2.1, z11.2.1, z13.2.1, z14.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, z1.2, z2.2, z3.2.1, z5.2.1, z6.2.1, z7.2.1, z9.2.1, z10.2.1, z11.2.1, z12.1, z13.2.1, z14.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, l8, z1.2, z2.2, z3.2.1, z5.2.1, z6.2.1, z7.2.1, z9.2.1, z10.2.1, z11.2.1, z12.1, z13.2.1, z14.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, z1.2, z2.2, z3.2.1, z5.2.1, z6.2.1, z7.2.1, z9.2.1, z10.2.1, z11.2.1, z12.1, z13.2.1, z14.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, l14, z1.2, z3.2.1, z5.2.1, z7.2.1, z9.2.1, z11.2.1, z13.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, l14, z1.2, z3.2.1, z5.2.1, z7.2.1, z9.2.1, z11.2.1, z13.2.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, u12, l10, z1.2, z3.2.1, z5.2.1, z7.2.1, z9.2.1, z11.2.1, z13.2.1, z14.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, z1.2, z3.2.1, z5.2.1, z7.2.1, z9.2.1, z10.1, z11.2.1, z12.1, z13.2.1, z14.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, u6, u10, u12, z1.2, z3.2.1, z5.2.1, z7.2.1, z9.2.1, z11.2.1, z13.2.1, z14.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, c10x6, u10, l10, z1.2, z3.2.1, z5.2.1, z7.2.1, z9.2.1, z11.2.1, z12.1, z13.2.1, z14.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, c10x6, u12, z1.2, z3.2.1, z5.2.1, z7.2.1, z9.2.1, z11.2.1, z13.2.1, z14.1, z15.2.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, c13x11, c14x7, l15]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, c11x7, c13x7, c13x11, c14x7, c14x11, c14x13, z15.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, c12x7, u9, u10, l7, z11.1, z13.1, z14.1, z15.1]
  · simp only [om0, om1, om2, om3, om4, om5, om6, Nat.reduceAdd, Nat.reduceSub]
    linarith only [e0, c11x7, u3, z13.1, z14.1, z15.1]

/-- Sets of size three and four in a closed family on five points, coded by masks. -/
private theorem check_five : ∀ q15 q23 q27 q29 q30 q7 q11 q13 q14 q19 q21 q22 q25 q26 q28 : Bool,
    (Nat.ble ((q7).toNat + (q11).toNat + (q13).toNat + (q14).toNat + (q19).toNat + (q21).toNat + (q22).toNat + (q25).toNat + (q26).toNat + (q28).toNat + 5 * ((q15).toNat + (q23).toNat + (q27).toNat + (q29).toNat + (q30).toNat)) 11 ||
      (Nat.ble 1 ((((((((q15 && q19) || (q23 && q11)) || (q27 && q7)) || (q7 && q11)) || (q7 && q19)) || (q11 && q19)) || ((q15 && q23) && q27)).toNat + (((((((q15 && q21) || (q23 && q13)) || (q29 && q7)) || (q7 && q13)) || (q7 && q21)) || (q13 && q21)) || ((q15 && q23) && q29)).toNat + (((((((q15 && q22) || (q23 && q14)) || (q30 && q7)) || (q7 && q14)) || (q7 && q22)) || (q14 && q22)) || ((q15 && q23) && q30)).toNat + (((((((q15 && q25) || (q27 && q13)) || (q29 && q11)) || (q11 && q13)) || (q11 && q25)) || (q13 && q25)) || ((q15 && q27) && q29)).toNat + (((((((q15 && q26) || (q27 && q14)) || (q30 && q11)) || (q11 && q14)) || (q11 && q26)) || (q14 && q26)) || ((q15 && q27) && q30)).toNat + (((((((q15 && q28) || (q29 && q14)) || (q30 && q13)) || (q13 && q14)) || (q13 && q28)) || (q14 && q28)) || ((q15 && q29) && q30)).toNat + (((((((q23 && q25) || (q27 && q21)) || (q29 && q19)) || (q19 && q21)) || (q19 && q25)) || (q21 && q25)) || ((q23 && q27) && q29)).toNat + (((((((q23 && q26) || (q27 && q22)) || (q30 && q19)) || (q19 && q22)) || (q19 && q26)) || (q22 && q26)) || ((q23 && q27) && q30)).toNat + (((((((q23 && q28) || (q29 && q22)) || (q30 && q21)) || (q21 && q22)) || (q21 && q28)) || (q22 && q28)) || ((q23 && q29) && q30)).toNat + (((((((q27 && q28) || (q29 && q26)) || (q30 && q25)) || (q25 && q26)) || (q25 && q28)) || (q26 && q28)) || ((q27 && q29) && q30)).toNat) &&
        Nat.ble ((q7).toNat + (q11).toNat + (q13).toNat + (q14).toNat + (q19).toNat + (q21).toNat + (q22).toNat + (q25).toNat + (q26).toNat + (q28).toNat + 5 * ((q15).toNat + (q23).toNat + (q27).toNat + (q29).toNat + (q30).toNat)) (18 + 3 * ((((((((q15 && q19) || (q23 && q11)) || (q27 && q7)) || (q7 && q11)) || (q7 && q19)) || (q11 && q19)) || ((q15 && q23) && q27)).toNat + (((((((q15 && q21) || (q23 && q13)) || (q29 && q7)) || (q7 && q13)) || (q7 && q21)) || (q13 && q21)) || ((q15 && q23) && q29)).toNat + (((((((q15 && q22) || (q23 && q14)) || (q30 && q7)) || (q7 && q14)) || (q7 && q22)) || (q14 && q22)) || ((q15 && q23) && q30)).toNat + (((((((q15 && q25) || (q27 && q13)) || (q29 && q11)) || (q11 && q13)) || (q11 && q25)) || (q13 && q25)) || ((q15 && q27) && q29)).toNat + (((((((q15 && q26) || (q27 && q14)) || (q30 && q11)) || (q11 && q14)) || (q11 && q26)) || (q14 && q26)) || ((q15 && q27) && q30)).toNat + (((((((q15 && q28) || (q29 && q14)) || (q30 && q13)) || (q13 && q14)) || (q13 && q28)) || (q14 && q28)) || ((q15 && q29) && q30)).toNat + (((((((q23 && q25) || (q27 && q21)) || (q29 && q19)) || (q19 && q21)) || (q19 && q25)) || (q21 && q25)) || ((q23 && q27) && q29)).toNat + (((((((q23 && q26) || (q27 && q22)) || (q30 && q19)) || (q19 && q22)) || (q19 && q26)) || (q22 && q26)) || ((q23 && q27) && q30)).toNat + (((((((q23 && q28) || (q29 && q22)) || (q30 && q21)) || (q21 && q22)) || (q21 && q28)) || (q22 && q28)) || ((q23 && q29) && q30)).toNat + (((((((q27 && q28) || (q29 && q26)) || (q30 && q25)) || (q25 && q26)) || (q25 && q28)) || (q26 && q28)) || ((q27 && q29) && q30)).toNat)))) = true := by
  decide +kernel

private theorem check_five' : ∀ q15 q23 q27 q29 q30 q7 q11 q13 q14 q19 q21 q22 q25 q26 q28 : Bool,
    (Nat.ble 2 ((q15).toNat + (q23).toNat + (q27).toNat + (q29).toNat + (q30).toNat) ||
      Nat.ble (2 * ((q7).toNat + (q11).toNat + (q13).toNat + (q14).toNat + (q19).toNat + (q21).toNat + (q22).toNat + (q25).toNat + (q26).toNat + (q28).toNat) + 6 * ((q15).toNat + (q23).toNat + (q27).toNat + (q29).toNat + (q30).toNat)) (10 + 2 * ((((((((q15 && q19) || (q23 && q11)) || (q27 && q7)) || (q7 && q11)) || (q7 && q19)) || (q11 && q19)) || ((q15 && q23) && q27)).toNat + (((((((q15 && q21) || (q23 && q13)) || (q29 && q7)) || (q7 && q13)) || (q7 && q21)) || (q13 && q21)) || ((q15 && q23) && q29)).toNat + (((((((q15 && q22) || (q23 && q14)) || (q30 && q7)) || (q7 && q14)) || (q7 && q22)) || (q14 && q22)) || ((q15 && q23) && q30)).toNat + (((((((q15 && q25) || (q27 && q13)) || (q29 && q11)) || (q11 && q13)) || (q11 && q25)) || (q13 && q25)) || ((q15 && q27) && q29)).toNat + (((((((q15 && q26) || (q27 && q14)) || (q30 && q11)) || (q11 && q14)) || (q11 && q26)) || (q14 && q26)) || ((q15 && q27) && q30)).toNat + (((((((q15 && q28) || (q29 && q14)) || (q30 && q13)) || (q13 && q14)) || (q13 && q28)) || (q14 && q28)) || ((q15 && q29) && q30)).toNat + (((((((q23 && q25) || (q27 && q21)) || (q29 && q19)) || (q19 && q21)) || (q19 && q25)) || (q21 && q25)) || ((q23 && q27) && q29)).toNat + (((((((q23 && q26) || (q27 && q22)) || (q30 && q19)) || (q19 && q22)) || (q19 && q26)) || (q22 && q26)) || ((q23 && q27) && q30)).toNat + (((((((q23 && q28) || (q29 && q22)) || (q30 && q21)) || (q21 && q22)) || (q21 && q28)) || (q22 && q28)) || ((q23 && q29) && q30)).toNat + (((((((q27 && q28) || (q29 && q26)) || (q30 && q25)) || (q25 && q26)) || (q25 && q28)) || (q26 && q28)) || ((q27 && q29) && q30)).toNat))) = true := by
  decide +kernel

private theorem coded_five (b : ℕ → Bool) (h0 : b 0 = true) (h31 : b 31 = false)
    (hcl : ∀ s t, s < 32 → t < 32 → b s = true → b t = true → b (s &&& t) = true)
    (h : (b 3 = true → b 1 = true ∨ b 2 = true) ∧ (b 5 = true → b 1 = true ∨ b 4 = true) ∧ (b 9 = true → b 1 = true ∨ b 8 = true) ∧ (b 17 = true → b 1 = true ∨ b 16 = true) ∧ (b 6 = true → b 2 = true ∨ b 4 = true) ∧ (b 10 = true → b 2 = true ∨ b 8 = true) ∧ (b 18 = true → b 2 = true ∨ b 16 = true) ∧ (b 12 = true → b 4 = true ∨ b 8 = true) ∧ (b 20 = true → b 4 = true ∨ b 16 = true) ∧ (b 24 = true → b 8 = true ∨ b 16 = true)) :
    4 * (0 + (b 0).toNat * 0 + (b 1).toNat * 1 + (b 2).toNat * 1 + (b 3).toNat * 2 + (b 4).toNat * 1 + (b 5).toNat * 2 + (b 6).toNat * 2 + (b 7).toNat * 3 + (b 8).toNat * 1 + (b 9).toNat * 2 + (b 10).toNat * 2 + (b 11).toNat * 3 + (b 12).toNat * 2 + (b 13).toNat * 3 + (b 14).toNat * 3 + (b 15).toNat * 4 + (b 16).toNat * 1 + (b 17).toNat * 2 + (b 18).toNat * 2 + (b 19).toNat * 3 + (b 20).toNat * 2 + (b 21).toNat * 3 + (b 22).toNat * 3 + (b 23).toNat * 4 + (b 24).toNat * 2 + (b 25).toNat * 3 + (b 26).toNat * 3 + (b 27).toNat * 4 + (b 28).toNat * 3 + (b 29).toNat * 4 + (b 30).toNat * 4 + (b 31).toNat * 5) ≤ 11 * (0 + (b 0).toNat * 1 + (b 1).toNat * 1 + (b 2).toNat * 1 + (b 3).toNat * 1 + (b 4).toNat * 1 + (b 5).toNat * 1 + (b 6).toNat * 1 + (b 7).toNat * 1 + (b 8).toNat * 1 + (b 9).toNat * 1 + (b 10).toNat * 1 + (b 11).toNat * 1 + (b 12).toNat * 1 + (b 13).toNat * 1 + (b 14).toNat * 1 + (b 15).toNat * 1 + (b 16).toNat * 1 + (b 17).toNat * 1 + (b 18).toNat * 1 + (b 19).toNat * 1 + (b 20).toNat * 1 + (b 21).toNat * 1 + (b 22).toNat * 1 + (b 23).toNat * 1 + (b 24).toNat * 1 + (b 25).toNat * 1 + (b 26).toNat * 1 + (b 27).toNat * 1 + (b 28).toNat * 1 + (b 29).toNat * 1 + (b 30).toNat * 1 + (b 31).toNat * 1) ∧
    ((b 15).toNat + (b 23).toNat + (b 27).toNat + (b 29).toNat + (b 30).toNat ≤ 1 →
    4 * (0 + (b 0).toNat * 0 + (b 1).toNat * 1 + (b 2).toNat * 1 + (b 3).toNat * 2 + (b 4).toNat * 1 + (b 5).toNat * 2 + (b 6).toNat * 2 + (b 7).toNat * 3 + (b 8).toNat * 1 + (b 9).toNat * 2 + (b 10).toNat * 2 + (b 11).toNat * 3 + (b 12).toNat * 2 + (b 13).toNat * 3 + (b 14).toNat * 3 + (b 15).toNat * 4 + (b 16).toNat * 1 + (b 17).toNat * 2 + (b 18).toNat * 2 + (b 19).toNat * 3 + (b 20).toNat * 2 + (b 21).toNat * 3 + (b 22).toNat * 3 + (b 23).toNat * 4 + (b 24).toNat * 2 + (b 25).toNat * 3 + (b 26).toNat * 3 + (b 27).toNat * 4 + (b 28).toNat * 3 + (b 29).toNat * 4 + (b 30).toNat * 4 + (b 31).toNat * 5) ≤ 10 * (0 + (b 0).toNat * 1 + (b 1).toNat * 1 + (b 2).toNat * 1 + (b 3).toNat * 1 + (b 4).toNat * 1 + (b 5).toNat * 1 + (b 6).toNat * 1 + (b 7).toNat * 1 + (b 8).toNat * 1 + (b 9).toNat * 1 + (b 10).toNat * 1 + (b 11).toNat * 1 + (b 12).toNat * 1 + (b 13).toNat * 1 + (b 14).toNat * 1 + (b 15).toNat * 1 + (b 16).toNat * 1 + (b 17).toNat * 1 + (b 18).toNat * 1 + (b 19).toNat * 1 + (b 20).toNat * 1 + (b 21).toNat * 1 + (b 22).toNat * 1 + (b 23).toNat * 1 + (b 24).toNat * 1 + (b 25).toNat * 1 + (b 26).toNat * 1 + (b 27).toNat * 1 + (b 28).toNat * 1 + (b 29).toNat * 1 + (b 30).toNat * 1 + (b 31).toNat * 1)) := by
  have e0 : (b 0).toNat = 1 := by rw [h0]; rfl
  have e31 : (b 31).toNat = 0 := by rw [h31]; rfl
  have f3 : (((((((b 15 && b 19) || (b 23 && b 11)) || (b 27 && b 7)) || (b 7 && b 11)) || (b 7 && b 19)) || (b 11 && b 19)) || ((b 15 && b 23) && b 27)).toNat ≤ (b 3).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 15 19 (by decide) (by decide) h.1 h.2
      · exact hcl 23 11 (by decide) (by decide) h.1 h.2
      · exact hcl 27 7 (by decide) (by decide) h.1 h.2
      · exact hcl 7 11 (by decide) (by decide) h.1 h.2
      · exact hcl 7 19 (by decide) (by decide) h.1 h.2
      · exact hcl 11 19 (by decide) (by decide) h.1 h.2
      · exact hcl 7 27 (by decide) (by decide) (hcl 15 23 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f5 : (((((((b 15 && b 21) || (b 23 && b 13)) || (b 29 && b 7)) || (b 7 && b 13)) || (b 7 && b 21)) || (b 13 && b 21)) || ((b 15 && b 23) && b 29)).toNat ≤ (b 5).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 15 21 (by decide) (by decide) h.1 h.2
      · exact hcl 23 13 (by decide) (by decide) h.1 h.2
      · exact hcl 29 7 (by decide) (by decide) h.1 h.2
      · exact hcl 7 13 (by decide) (by decide) h.1 h.2
      · exact hcl 7 21 (by decide) (by decide) h.1 h.2
      · exact hcl 13 21 (by decide) (by decide) h.1 h.2
      · exact hcl 7 29 (by decide) (by decide) (hcl 15 23 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f6 : (((((((b 15 && b 22) || (b 23 && b 14)) || (b 30 && b 7)) || (b 7 && b 14)) || (b 7 && b 22)) || (b 14 && b 22)) || ((b 15 && b 23) && b 30)).toNat ≤ (b 6).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 15 22 (by decide) (by decide) h.1 h.2
      · exact hcl 23 14 (by decide) (by decide) h.1 h.2
      · exact hcl 30 7 (by decide) (by decide) h.1 h.2
      · exact hcl 7 14 (by decide) (by decide) h.1 h.2
      · exact hcl 7 22 (by decide) (by decide) h.1 h.2
      · exact hcl 14 22 (by decide) (by decide) h.1 h.2
      · exact hcl 7 30 (by decide) (by decide) (hcl 15 23 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f9 : (((((((b 15 && b 25) || (b 27 && b 13)) || (b 29 && b 11)) || (b 11 && b 13)) || (b 11 && b 25)) || (b 13 && b 25)) || ((b 15 && b 27) && b 29)).toNat ≤ (b 9).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 15 25 (by decide) (by decide) h.1 h.2
      · exact hcl 27 13 (by decide) (by decide) h.1 h.2
      · exact hcl 29 11 (by decide) (by decide) h.1 h.2
      · exact hcl 11 13 (by decide) (by decide) h.1 h.2
      · exact hcl 11 25 (by decide) (by decide) h.1 h.2
      · exact hcl 13 25 (by decide) (by decide) h.1 h.2
      · exact hcl 11 29 (by decide) (by decide) (hcl 15 27 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f10 : (((((((b 15 && b 26) || (b 27 && b 14)) || (b 30 && b 11)) || (b 11 && b 14)) || (b 11 && b 26)) || (b 14 && b 26)) || ((b 15 && b 27) && b 30)).toNat ≤ (b 10).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 15 26 (by decide) (by decide) h.1 h.2
      · exact hcl 27 14 (by decide) (by decide) h.1 h.2
      · exact hcl 30 11 (by decide) (by decide) h.1 h.2
      · exact hcl 11 14 (by decide) (by decide) h.1 h.2
      · exact hcl 11 26 (by decide) (by decide) h.1 h.2
      · exact hcl 14 26 (by decide) (by decide) h.1 h.2
      · exact hcl 11 30 (by decide) (by decide) (hcl 15 27 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f12 : (((((((b 15 && b 28) || (b 29 && b 14)) || (b 30 && b 13)) || (b 13 && b 14)) || (b 13 && b 28)) || (b 14 && b 28)) || ((b 15 && b 29) && b 30)).toNat ≤ (b 12).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 15 28 (by decide) (by decide) h.1 h.2
      · exact hcl 29 14 (by decide) (by decide) h.1 h.2
      · exact hcl 30 13 (by decide) (by decide) h.1 h.2
      · exact hcl 13 14 (by decide) (by decide) h.1 h.2
      · exact hcl 13 28 (by decide) (by decide) h.1 h.2
      · exact hcl 14 28 (by decide) (by decide) h.1 h.2
      · exact hcl 13 30 (by decide) (by decide) (hcl 15 29 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f17 : (((((((b 23 && b 25) || (b 27 && b 21)) || (b 29 && b 19)) || (b 19 && b 21)) || (b 19 && b 25)) || (b 21 && b 25)) || ((b 23 && b 27) && b 29)).toNat ≤ (b 17).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 23 25 (by decide) (by decide) h.1 h.2
      · exact hcl 27 21 (by decide) (by decide) h.1 h.2
      · exact hcl 29 19 (by decide) (by decide) h.1 h.2
      · exact hcl 19 21 (by decide) (by decide) h.1 h.2
      · exact hcl 19 25 (by decide) (by decide) h.1 h.2
      · exact hcl 21 25 (by decide) (by decide) h.1 h.2
      · exact hcl 19 29 (by decide) (by decide) (hcl 23 27 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f18 : (((((((b 23 && b 26) || (b 27 && b 22)) || (b 30 && b 19)) || (b 19 && b 22)) || (b 19 && b 26)) || (b 22 && b 26)) || ((b 23 && b 27) && b 30)).toNat ≤ (b 18).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 23 26 (by decide) (by decide) h.1 h.2
      · exact hcl 27 22 (by decide) (by decide) h.1 h.2
      · exact hcl 30 19 (by decide) (by decide) h.1 h.2
      · exact hcl 19 22 (by decide) (by decide) h.1 h.2
      · exact hcl 19 26 (by decide) (by decide) h.1 h.2
      · exact hcl 22 26 (by decide) (by decide) h.1 h.2
      · exact hcl 19 30 (by decide) (by decide) (hcl 23 27 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f20 : (((((((b 23 && b 28) || (b 29 && b 22)) || (b 30 && b 21)) || (b 21 && b 22)) || (b 21 && b 28)) || (b 22 && b 28)) || ((b 23 && b 29) && b 30)).toNat ≤ (b 20).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 23 28 (by decide) (by decide) h.1 h.2
      · exact hcl 29 22 (by decide) (by decide) h.1 h.2
      · exact hcl 30 21 (by decide) (by decide) h.1 h.2
      · exact hcl 21 22 (by decide) (by decide) h.1 h.2
      · exact hcl 21 28 (by decide) (by decide) h.1 h.2
      · exact hcl 22 28 (by decide) (by decide) h.1 h.2
      · exact hcl 21 30 (by decide) (by decide) (hcl 23 29 (by decide) (by decide) h.1.1 h.1.2) h.2)
  have f24 : (((((((b 27 && b 28) || (b 29 && b 26)) || (b 30 && b 25)) || (b 25 && b 26)) || (b 25 && b 28)) || (b 26 && b 28)) || ((b 27 && b 29) && b 30)).toNat ≤ (b 24).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((h | h) | h) | h) | h) | h) | h
      · exact hcl 27 28 (by decide) (by decide) h.1 h.2
      · exact hcl 29 26 (by decide) (by decide) h.1 h.2
      · exact hcl 30 25 (by decide) (by decide) h.1 h.2
      · exact hcl 25 26 (by decide) (by decide) h.1 h.2
      · exact hcl 25 28 (by decide) (by decide) h.1 h.2
      · exact hcl 26 28 (by decide) (by decide) h.1 h.2
      · exact hcl 25 30 (by decide) (by decide) (hcl 27 29 (by decide) (by decide) h.1.1 h.1.2) h.2)
  obtain ⟨t3, t5, t9, t17, t6, t10, t18, t12, t20, t24⟩ := h
  have u3 : (b 3).toNat ≤ (b 1).toNat + (b 2).toNat := by
    cases e : b 3
    · exact Nat.zero_le _
    · rcases t3 e with h | h <;> rw [h] <;> simp
  have u5 : (b 5).toNat ≤ (b 1).toNat + (b 4).toNat := by
    cases e : b 5
    · exact Nat.zero_le _
    · rcases t5 e with h | h <;> rw [h] <;> simp
  have u9 : (b 9).toNat ≤ (b 1).toNat + (b 8).toNat := by
    cases e : b 9
    · exact Nat.zero_le _
    · rcases t9 e with h | h <;> rw [h] <;> simp
  have u17 : (b 17).toNat ≤ (b 1).toNat + (b 16).toNat := by
    cases e : b 17
    · exact Nat.zero_le _
    · rcases t17 e with h | h <;> rw [h] <;> simp
  have u6 : (b 6).toNat ≤ (b 2).toNat + (b 4).toNat := by
    cases e : b 6
    · exact Nat.zero_le _
    · rcases t6 e with h | h <;> rw [h] <;> simp
  have u10 : (b 10).toNat ≤ (b 2).toNat + (b 8).toNat := by
    cases e : b 10
    · exact Nat.zero_le _
    · rcases t10 e with h | h <;> rw [h] <;> simp
  have u18 : (b 18).toNat ≤ (b 2).toNat + (b 16).toNat := by
    cases e : b 18
    · exact Nat.zero_le _
    · rcases t18 e with h | h <;> rw [h] <;> simp
  have u12 : (b 12).toNat ≤ (b 4).toNat + (b 8).toNat := by
    cases e : b 12
    · exact Nat.zero_le _
    · rcases t12 e with h | h <;> rw [h] <;> simp
  have u20 : (b 20).toNat ≤ (b 4).toNat + (b 16).toNat := by
    cases e : b 20
    · exact Nat.zero_le _
    · rcases t20 e with h | h <;> rw [h] <;> simp
  have u24 : (b 24).toNat ≤ (b 8).toNat + (b 16).toNat := by
    cases e : b 24
    · exact Nat.zero_le _
    · rcases t24 e with h | h <;> rw [h] <;> simp
  have c := check_five (b 15) (b 23) (b 27) (b 29) (b 30) (b 7) (b 11) (b 13) (b 14) (b 19) (b 21) (b 22) (b 25) (b 26) (b 28)
  have d := check_five' (b 15) (b 23) (b 27) (b 29) (b 30) (b 7) (b 11) (b 13) (b 14) (b 19) (b 21) (b 22) (b 25) (b 26) (b 28)
  rw [Bool.or_eq_true] at c d
  have hd : (b 15).toNat + (b 23).toNat + (b 27).toNat + (b 29).toNat + (b 30).toNat ≤ 1 →
      2 * ((b 7).toNat + (b 11).toNat + (b 13).toNat + (b 14).toNat + (b 19).toNat + (b 21).toNat + (b 22).toNat + (b 25).toNat + (b 26).toNat + (b 28).toNat) + 6 * ((b 15).toNat + (b 23).toNat + (b 27).toNat + (b 29).toNat + (b 30).toNat) ≤ 10 + 2 * ((b 3).toNat + (b 5).toNat + (b 6).toNat + (b 9).toNat + (b 10).toNat + (b 12).toNat + (b 17).toNat + (b 18).toNat + (b 20).toNat + (b 24).toNat) := by
    intro hq
    rcases d with d | d
    · have d := Nat.le_of_ble_eq_true d
      omega
    · have d := Nat.le_of_ble_eq_true d
      omega
  have hc : (b 7).toNat + (b 11).toNat + (b 13).toNat + (b 14).toNat + (b 19).toNat + (b 21).toNat + (b 22).toNat + (b 25).toNat + (b 26).toNat + (b 28).toNat + 5 * ((b 15).toNat + (b 23).toNat + (b 27).toNat + (b 29).toNat + (b 30).toNat) ≤ 11 ∨
      (1 ≤ (b 1).toNat + (b 2).toNat + (b 4).toNat + (b 8).toNat + (b 16).toNat ∧
        (b 7).toNat + (b 11).toNat + (b 13).toNat + (b 14).toNat + (b 19).toNat + (b 21).toNat + (b 22).toNat + (b 25).toNat + (b 26).toNat + (b 28).toNat + 5 * ((b 15).toNat + (b 23).toNat + (b 27).toNat + (b 29).toNat + (b 30).toNat) ≤ 18 + 3 * ((b 3).toNat + (b 5).toNat + (b 6).toNat + (b 9).toNat + (b 10).toNat + (b 12).toNat + (b 17).toNat + (b 18).toNat + (b 20).toNat + (b 24).toNat)) := by
    rcases c with c | c
    · exact Or.inl (Nat.le_of_ble_eq_true c)
    · rw [Bool.and_eq_true] at c
      have a := Nat.le_of_ble_eq_true c.1
      have c := Nat.le_of_ble_eq_true c.2
      have a : 1 ≤ (b 3).toNat + (b 5).toNat + (b 6).toNat + (b 9).toNat + (b 10).toNat + (b 12).toNat + (b 17).toNat + (b 18).toNat + (b 20).toNat + (b 24).toNat := by
        clear c hd d u3 u5 u6 u9 u10 u12 u17 u18 u20 u24
        omega
      refine Or.inr ⟨?_, ?_⟩
      · clear c hd d f3 f5 f6 f9 f10 f12 f17 f18 f20 f24
        omega
      · clear a hd d u3 u5 u6 u9 u10 u12 u17 u18 u20 u24
        omega
  clear c d u3 f3 u5 f5 u6 f6 u9 f9 u10 f10 u12 f12 u17 f17 u18 f18 u20 f20 u24 f24
  refine ⟨?_, fun hq => ?_⟩
  · clear hd
    omega
  · have hd := hd hq
    clear hc hq
    omega

private theorem expand_five (b : ℕ → Bool) (w : ℕ → ℕ) : ∑ s ∈ range 32, (b s).toNat * w s =
    0 + (b 0).toNat * w 0 + (b 1).toNat * w 1 + (b 2).toNat * w 2 + (b 3).toNat * w 3 + (b 4).toNat * w 4 + (b 5).toNat * w 5 + (b 6).toNat * w 6 + (b 7).toNat * w 7 + (b 8).toNat * w 8 + (b 9).toNat * w 9 + (b 10).toNat * w 10 + (b 11).toNat * w 11 + (b 12).toNat * w 12 + (b 13).toNat * w 13 + (b 14).toNat * w 14 + (b 15).toNat * w 15 + (b 16).toNat * w 16 + (b 17).toNat * w 17 + (b 18).toNat * w 18 + (b 19).toNat * w 19 + (b 20).toNat * w 20 + (b 21).toNat * w 21 + (b 22).toNat * w 22 + (b 23).toNat * w 23 + (b 24).toNat * w 24 + (b 25).toNat * w 25 + (b 26).toNat * w 26 + (b 27).toNat * w 27 + (b 28).toNat * w 28 + (b 29).toNat * w 29 + (b 30).toNat * w 30 + (b 31).toNat * w 31 := by
  simp only [sum_range_succ, sum_range_zero]

/-! ### Transfer from finite sets of classes -/

private def dec4 (s : ℕ) : Finset (Fin 4) := univ.filter fun i => s.testBit i = true
private theorem dec4_and (s t : ℕ) : dec4 (s &&& t) = dec4 s ∩ dec4 t := by
  ext i; simp [dec4, Nat.testBit_and]
private theorem dec4_inj : ∀ s ∈ range 16, ∀ t ∈ range 16, dec4 s = dec4 t → s = t := by
  decide +kernel
private theorem dec4_surj : ∀ T : Finset (Fin 4), ∃ s < 16, dec4 s = T := by decide +kernel

private theorem four_fin (G : Finset (Finset (Fin 4))) (h0 : ∅ ∈ G)
    (hG : ∀ S ∈ G, ∀ T ∈ G, S ∩ T ∈ G)
    (h : ∀ i j, i ≠ j → {i, j} ∈ G → {i} ∈ G ∨ {j} ∈ G) (s : Fin 4 → ℕ) (hs : Monotone s)
    (hsum : ∑ i, s i ≤ 6) (h1 : ∀ T ∈ G, ∀ i ∈ T, 1 ≤ s i) (h4 : ∀ T ∈ G, ∑ i ∈ T, s i ≤ 4) :
    2 * ∑ T ∈ G, ∑ i ∈ T, om (s i) ≤ G.card * (∑ i, om (s i) + (6 - ∑ i, s i)) := by
  classical
  let b : ℕ → Bool := fun s => decide (dec4 s ∈ G)
  have hb (s : ℕ) : b s = true ↔ dec4 s ∈ G := by simp [b]
  have key (g : Finset (Fin 4) → ℕ) : ∑ T ∈ G, g T = ∑ s ∈ range 16, (b s).toNat * g (dec4 s) := by
    have e : G = ((range 16).filter (fun s => b s = true)).image dec4 := by
      ext T
      simp only [mem_image, mem_filter, mem_range, hb]
      constructor
      · intro hT
        obtain ⟨s, hs, rfl⟩ := dec4_surj T
        exact ⟨s, ⟨hs, hT⟩, rfl⟩
      · rintro ⟨s, ⟨_, hT⟩, rfl⟩
        exact hT
    conv_lhs => rw [e]
    rw [sum_image (fun s hs t ht e => dec4_inj s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 e),
      sum_filter]
    refine sum_congr rfl fun s _ => ?_
    cases b s <;> simp
  have ev (f : Fin 4 → ℕ) (x : ℕ) : ∑ i ∈ dec4 x, f i = (if x.testBit 0 = true then f 0 else 0) +
      (if x.testBit 1 = true then f 1 else 0) + (if x.testBit 2 = true then f 2 else 0) +
      (if x.testBit 3 = true then f 3 else 0) := by
    simp [dec4, sum_filter, Fin.sum_univ_four]
  have v0 (f : Fin 4 → ℕ) : ∑ i ∈ dec4 0, f i = 0 := by
    rw [ev]
    simp only [show Nat.testBit 0 0 = false from rfl, show Nat.testBit 0 1 = false from rfl, show Nat.testBit 0 2 = false from rfl, show Nat.testBit 0 3 = false from rfl,
      if_true, Bool.false_eq_true, if_false, add_zero, zero_add]
  have v1 (f : Fin 4 → ℕ) : ∑ i ∈ dec4 1, f i = f 0 := by
    rw [ev]
    simp only [show Nat.testBit 1 0 = true from rfl, show Nat.testBit 1 1 = false from rfl, show Nat.testBit 1 2 = false from rfl, show Nat.testBit 1 3 = false from rfl,
      if_true, Bool.false_eq_true, if_false, add_zero, zero_add]
  have v2 (f : Fin 4 → ℕ) : ∑ i ∈ dec4 2, f i = f 1 := by
    rw [ev]
    simp only [show Nat.testBit 2 0 = false from rfl, show Nat.testBit 2 1 = true from rfl, show Nat.testBit 2 2 = false from rfl, show Nat.testBit 2 3 = false from rfl,
      if_true, Bool.false_eq_true, if_false, add_zero, zero_add]
  have v3 (f : Fin 4 → ℕ) : ∑ i ∈ dec4 3, f i = f 0 + f 1 := by
    rw [ev]
    simp only [show Nat.testBit 3 0 = true from rfl, show Nat.testBit 3 1 = true from rfl, show Nat.testBit 3 2 = false from rfl, show Nat.testBit 3 3 = false from rfl,
      if_true, Bool.false_eq_true, if_false, add_zero, zero_add]
  have v4 (f : Fin 4 → ℕ) : ∑ i ∈ dec4 4, f i = f 2 := by
    rw [ev]
    simp only [show Nat.testBit 4 0 = false from rfl, show Nat.testBit 4 1 = false from rfl, show Nat.testBit 4 2 = true from rfl, show Nat.testBit 4 3 = false from rfl,
      if_true, Bool.false_eq_true, if_false, add_zero, zero_add]
  have v5 (f : Fin 4 → ℕ) : ∑ i ∈ dec4 5, f i = f 0 + f 2 := by
    rw [ev]
    simp only [show Nat.testBit 5 0 = true from rfl, show Nat.testBit 5 1 = false from rfl, show Nat.testBit 5 2 = true from rfl, show Nat.testBit 5 3 = false from rfl,
      if_true, Bool.false_eq_true, if_false, add_zero, zero_add]
  have v6 (f : Fin 4 → ℕ) : ∑ i ∈ dec4 6, f i = f 1 + f 2 := by
    rw [ev]
    simp only [show Nat.testBit 6 0 = false from rfl, show Nat.testBit 6 1 = true from rfl, show Nat.testBit 6 2 = true from rfl, show Nat.testBit 6 3 = false from rfl,
      if_true, Bool.false_eq_true, if_false, add_zero, zero_add]
  have v7 (f : Fin 4 → ℕ) : ∑ i ∈ dec4 7, f i = f 0 + f 1 + f 2 := by
    rw [ev]
    simp only [show Nat.testBit 7 0 = true from rfl, show Nat.testBit 7 1 = true from rfl, show Nat.testBit 7 2 = true from rfl, show Nat.testBit 7 3 = false from rfl,
      if_true, Bool.false_eq_true, if_false, add_zero, zero_add]
  have v8 (f : Fin 4 → ℕ) : ∑ i ∈ dec4 8, f i = f 3 := by
    rw [ev]
    simp only [show Nat.testBit 8 0 = false from rfl, show Nat.testBit 8 1 = false from rfl, show Nat.testBit 8 2 = false from rfl, show Nat.testBit 8 3 = true from rfl,
      if_true, Bool.false_eq_true, if_false, add_zero, zero_add]
  have v9 (f : Fin 4 → ℕ) : ∑ i ∈ dec4 9, f i = f 0 + f 3 := by
    rw [ev]
    simp only [show Nat.testBit 9 0 = true from rfl, show Nat.testBit 9 1 = false from rfl, show Nat.testBit 9 2 = false from rfl, show Nat.testBit 9 3 = true from rfl,
      if_true, Bool.false_eq_true, if_false, add_zero, zero_add]
  have v10 (f : Fin 4 → ℕ) : ∑ i ∈ dec4 10, f i = f 1 + f 3 := by
    rw [ev]
    simp only [show Nat.testBit 10 0 = false from rfl, show Nat.testBit 10 1 = true from rfl, show Nat.testBit 10 2 = false from rfl, show Nat.testBit 10 3 = true from rfl,
      if_true, Bool.false_eq_true, if_false, add_zero, zero_add]
  have v11 (f : Fin 4 → ℕ) : ∑ i ∈ dec4 11, f i = f 0 + f 1 + f 3 := by
    rw [ev]
    simp only [show Nat.testBit 11 0 = true from rfl, show Nat.testBit 11 1 = true from rfl, show Nat.testBit 11 2 = false from rfl, show Nat.testBit 11 3 = true from rfl,
      if_true, Bool.false_eq_true, if_false, add_zero, zero_add]
  have v12 (f : Fin 4 → ℕ) : ∑ i ∈ dec4 12, f i = f 2 + f 3 := by
    rw [ev]
    simp only [show Nat.testBit 12 0 = false from rfl, show Nat.testBit 12 1 = false from rfl, show Nat.testBit 12 2 = true from rfl, show Nat.testBit 12 3 = true from rfl,
      if_true, Bool.false_eq_true, if_false, add_zero, zero_add]
  have v13 (f : Fin 4 → ℕ) : ∑ i ∈ dec4 13, f i = f 0 + f 2 + f 3 := by
    rw [ev]
    simp only [show Nat.testBit 13 0 = true from rfl, show Nat.testBit 13 1 = false from rfl, show Nat.testBit 13 2 = true from rfl, show Nat.testBit 13 3 = true from rfl,
      if_true, Bool.false_eq_true, if_false, add_zero, zero_add]
  have v14 (f : Fin 4 → ℕ) : ∑ i ∈ dec4 14, f i = f 1 + f 2 + f 3 := by
    rw [ev]
    simp only [show Nat.testBit 14 0 = false from rfl, show Nat.testBit 14 1 = true from rfl, show Nat.testBit 14 2 = true from rfl, show Nat.testBit 14 3 = true from rfl,
      if_true, Bool.false_eq_true, if_false, add_zero, zero_add]
  have v15 (f : Fin 4 → ℕ) : ∑ i ∈ dec4 15, f i = f 0 + f 1 + f 2 + f 3 := by
    rw [ev]
    simp only [show Nat.testBit 15 0 = true from rfl, show Nat.testBit 15 1 = true from rfl, show Nat.testBit 15 2 = true from rfl, show Nat.testBit 15 3 = true from rfl,
      if_true, Bool.false_eq_true, if_false, add_zero, zero_add]
  have k1 := key fun T => ∑ i ∈ T, om (s i)
  have k2 := key fun _ => 1
  rw [← card_eq_sum_ones] at k2
  simp only [sum_range_succ, sum_range_zero, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, mul_one, mul_zero, zero_add, add_zero] at k1 k2
  have pr (i j : Fin 4) (s u v : ℕ) (hij : i ≠ j) (hs : dec4 s = {i, j}) (hu : dec4 u = {i})
      (hv : dec4 v = {j}) : b s = true → b u = true ∨ b v = true := by
    rw [hb, hb, hb, hs, hu, hv]
    exact h i j hij
  have r := coded_four b ((hb 0).mpr (by simpa [dec4] using h0)) (fun s t _ _ hs ht => (hb _).mpr (by
      rw [dec4_and]
      exact hG _ ((hb s).mp hs) _ ((hb t).mp ht)))
    ⟨pr 0 1 3 1 2 (by decide) (by decide) (by decide) (by decide),
      pr 0 2 5 1 4 (by decide) (by decide) (by decide) (by decide),
      pr 0 3 9 1 8 (by decide) (by decide) (by decide) (by decide),
      pr 1 2 6 2 4 (by decide) (by decide) (by decide) (by decide),
      pr 1 3 10 2 8 (by decide) (by decide) (by decide) (by decide),
      pr 2 3 12 4 8 (by decide) (by decide) (by decide) (by decide)⟩
    (s 0) (s 1) (s 2) (s 3) (hs (by decide)) (hs (by decide)) (hs (by decide))
    (by rwa [Fin.sum_univ_four] at hsum)
    ⟨fun e => ⟨by have := h4 _ ((hb 1).mp e); rwa [v1] at this, h1 _ ((hb 1).mp e) 0 (by decide)⟩,
      fun e => ⟨by have := h4 _ ((hb 2).mp e); rwa [v2] at this, h1 _ ((hb 2).mp e) 1 (by decide)⟩,
      fun e => ⟨by have := h4 _ ((hb 3).mp e); rwa [v3] at this, h1 _ ((hb 3).mp e) 0 (by decide), h1 _ ((hb 3).mp e) 1 (by decide)⟩,
      fun e => ⟨by have := h4 _ ((hb 4).mp e); rwa [v4] at this, h1 _ ((hb 4).mp e) 2 (by decide)⟩,
      fun e => ⟨by have := h4 _ ((hb 5).mp e); rwa [v5] at this, h1 _ ((hb 5).mp e) 0 (by decide), h1 _ ((hb 5).mp e) 2 (by decide)⟩,
      fun e => ⟨by have := h4 _ ((hb 6).mp e); rwa [v6] at this, h1 _ ((hb 6).mp e) 1 (by decide), h1 _ ((hb 6).mp e) 2 (by decide)⟩,
      fun e => ⟨by have := h4 _ ((hb 7).mp e); rwa [v7] at this, h1 _ ((hb 7).mp e) 0 (by decide), h1 _ ((hb 7).mp e) 1 (by decide), h1 _ ((hb 7).mp e) 2 (by decide)⟩,
      fun e => ⟨by have := h4 _ ((hb 8).mp e); rwa [v8] at this, h1 _ ((hb 8).mp e) 3 (by decide)⟩,
      fun e => ⟨by have := h4 _ ((hb 9).mp e); rwa [v9] at this, h1 _ ((hb 9).mp e) 0 (by decide), h1 _ ((hb 9).mp e) 3 (by decide)⟩,
      fun e => ⟨by have := h4 _ ((hb 10).mp e); rwa [v10] at this, h1 _ ((hb 10).mp e) 1 (by decide), h1 _ ((hb 10).mp e) 3 (by decide)⟩,
      fun e => ⟨by have := h4 _ ((hb 11).mp e); rwa [v11] at this, h1 _ ((hb 11).mp e) 0 (by decide), h1 _ ((hb 11).mp e) 1 (by decide), h1 _ ((hb 11).mp e) 3 (by decide)⟩,
      fun e => ⟨by have := h4 _ ((hb 12).mp e); rwa [v12] at this, h1 _ ((hb 12).mp e) 2 (by decide), h1 _ ((hb 12).mp e) 3 (by decide)⟩,
      fun e => ⟨by have := h4 _ ((hb 13).mp e); rwa [v13] at this, h1 _ ((hb 13).mp e) 0 (by decide), h1 _ ((hb 13).mp e) 2 (by decide), h1 _ ((hb 13).mp e) 3 (by decide)⟩,
      fun e => ⟨by have := h4 _ ((hb 14).mp e); rwa [v14] at this, h1 _ ((hb 14).mp e) 1 (by decide), h1 _ ((hb 14).mp e) 2 (by decide), h1 _ ((hb 14).mp e) 3 (by decide)⟩,
      fun e => ⟨by have := h4 _ ((hb 15).mp e); rwa [v15] at this, h1 _ ((hb 15).mp e) 0 (by decide), h1 _ ((hb 15).mp e) 1 (by decide), h1 _ ((hb 15).mp e) 2 (by decide), h1 _ ((hb 15).mp e) 3 (by decide)⟩⟩
  rw [k1, k2, Fin.sum_univ_four, Fin.sum_univ_four]
  exact r

private def dec5 (s : ℕ) : Finset (Fin 5) := univ.filter fun i => s.testBit i = true
private theorem dec5_and (s t : ℕ) : dec5 (s &&& t) = dec5 s ∩ dec5 t := by
  ext i; simp [dec5, Nat.testBit_and]
private theorem dec5_inj : ∀ s ∈ range 32, ∀ t ∈ range 32, dec5 s = dec5 t → s = t := by
  decide +kernel
private theorem dec5_surj : ∀ T : Finset (Fin 5), ∃ s < 32, dec5 s = T := by decide +kernel

private theorem five_fin (G : Finset (Finset (Fin 5))) (h0 : ∅ ∈ G)
    (hG : ∀ S ∈ G, ∀ T ∈ G, S ∩ T ∈ G)
    (h : ∀ i j, i ≠ j → {i, j} ∈ G → {i} ∈ G ∨ {j} ∈ G) (h4 : ∀ T ∈ G, T.card ≤ 4) :
    4 * ∑ T ∈ G, T.card ≤ 11 * G.card ∧
      ((G.filter (·.card = 4)).card ≤ 1 → 4 * ∑ T ∈ G, T.card ≤ 10 * G.card) := by
  classical
  let b : ℕ → Bool := fun s => decide (dec5 s ∈ G)
  have hb (s : ℕ) : b s = true ↔ dec5 s ∈ G := by simp [b]
  have key (g : Finset (Fin 5) → ℕ) : ∑ T ∈ G, g T = ∑ s ∈ range 32, (b s).toNat * g (dec5 s) := by
    have e : G = ((range 32).filter (fun s => b s = true)).image dec5 := by
      ext T
      simp only [mem_image, mem_filter, mem_range, hb]
      constructor
      · intro hT
        obtain ⟨s, hs, rfl⟩ := dec5_surj T
        exact ⟨s, ⟨hs, hT⟩, rfl⟩
      · rintro ⟨s, ⟨_, hT⟩, rfl⟩
        exact hT
    conv_lhs => rw [e]
    rw [sum_image (fun s hs t ht e => dec5_inj s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 e),
      sum_filter]
    refine sum_congr rfl fun s _ => ?_
    cases b s <;> simp
  have hc : ∀ s ∈ range 32, (dec5 s).card = (List.range 5).countP fun i => s.testBit i := by
    decide +kernel
  have k1 := key card
  have k2 := key fun _ => 1
  have k3 := key fun T => if T.card = 4 then 1 else 0
  have k1' : ∑ s ∈ range 32, (b s).toNat * (dec5 s).card =
      ∑ s ∈ range 32, (b s).toNat * (List.range 5).countP fun i => s.testBit i :=
    sum_congr rfl fun s hs => by rw [hc s hs]
  have k3' : ∑ s ∈ range 32, (b s).toNat * (if (dec5 s).card = 4 then 1 else 0) =
      ∑ s ∈ range 32, (b s).toNat *
        (if ((List.range 5).countP fun i => s.testBit i) = 4 then 1 else 0) :=
    sum_congr rfl fun s hs => by rw [hc s hs]
  rw [k1'] at k1
  rw [k3', expand_five b (fun s => if ((List.range 5).countP fun i => s.testBit i) = 4 then 1 else 0),
    ← card_filter] at k3
  rw [expand_five b (fun s => (List.range 5).countP fun i => s.testBit i)] at k1
  rw [expand_five b fun _ => 1] at k2
  rw [← card_eq_sum_ones] at k2
  have pr (i j : Fin 5) (s u v : ℕ) (hij : i ≠ j) (hs : dec5 s = {i, j}) (hu : dec5 u = {i})
      (hv : dec5 v = {j}) : b s = true → b u = true ∨ b v = true := by
    rw [hb, hb, hb, hs, hu, hv]
    exact h i j hij
  have r := coded_five b ((hb 0).mpr (by simpa [dec5] using h0)) (by
      rw [← Bool.not_eq_true, hb]
      exact fun hT => absurd (h4 _ hT) (by decide)) (fun s t _ _ hs ht => (hb _).mpr (by
      rw [dec5_and]
      exact hG _ ((hb s).mp hs) _ ((hb t).mp ht)))
    ⟨pr 0 1 3 1 2 (by decide) (by decide) (by decide) (by decide),
      pr 0 2 5 1 4 (by decide) (by decide) (by decide) (by decide),
      pr 0 3 9 1 8 (by decide) (by decide) (by decide) (by decide),
      pr 0 4 17 1 16 (by decide) (by decide) (by decide) (by decide),
      pr 1 2 6 2 4 (by decide) (by decide) (by decide) (by decide),
      pr 1 3 10 2 8 (by decide) (by decide) (by decide) (by decide),
      pr 1 4 18 2 16 (by decide) (by decide) (by decide) (by decide),
      pr 2 3 12 4 8 (by decide) (by decide) (by decide) (by decide),
      pr 2 4 20 4 16 (by decide) (by decide) (by decide) (by decide),
      pr 3 4 24 8 16 (by decide) (by decide) (by decide) (by decide)⟩
  rw [k1, k2]
  refine ⟨r.1, fun hq => r.2 ?_⟩
  rw [k3] at hq
  have e1 (s : ℕ) (hs : ((List.range 5).countP fun i => s.testBit i) = 4) :
      (b s).toNat * (if ((List.range 5).countP fun i => s.testBit i) = 4 then 1 else 0) = (b s).toNat := by
    rw [if_pos hs, mul_one]
  have e0 (s : ℕ) (hs : ((List.range 5).countP fun i => s.testBit i) ≠ 4) :
      (b s).toNat * (if ((List.range 5).countP fun i => s.testBit i) = 4 then 1 else 0) = 0 := by
    rw [if_neg hs, mul_zero]
  rw [e0 0 (by decide), e0 1 (by decide), e0 2 (by decide), e0 3 (by decide), e0 4 (by decide), e0 5 (by decide), e0 6 (by decide), e0 7 (by decide), e0 8 (by decide), e0 9 (by decide), e0 10 (by decide), e0 11 (by decide), e0 12 (by decide), e0 13 (by decide), e0 14 (by decide), e1 15 (by decide), e0 16 (by decide), e0 17 (by decide), e0 18 (by decide), e0 19 (by decide), e0 20 (by decide), e0 21 (by decide), e0 22 (by decide), e1 23 (by decide), e0 24 (by decide), e0 25 (by decide), e0 26 (by decide), e1 27 (by decide), e0 28 (by decide), e1 29 (by decide), e1 30 (by decide), e0 31 (by decide)] at hq
  omega

/-- Classes: at most six classes of sizes `s i` with six points in total. -/
private theorem classes {α : Type*} [DecidableEq α] (P : Finset α) (G : Finset (Finset α))
    (s : α → ℕ) (hP : P.card ≤ 6) (hs : ∀ T ∈ G, T ⊆ P) (h0 : ∅ ∈ G)
    (hG : ∀ S ∈ G, ∀ T ∈ G, S ∩ T ∈ G)
    (hT : ∀ i j, i ≠ j → {i, j} ∈ G → {i} ∈ G ∨ {j} ∈ G) (h1 : ∀ i ∈ P, 1 ≤ s i)
    (hsum : ∑ i ∈ P, s i ≤ 6) (h4 : ∀ T ∈ G, ∑ i ∈ T, s i ≤ 4) :
    2 * ∑ T ∈ G, ∑ i ∈ T, om (s i) ≤ G.card * (∑ i ∈ P, om (s i) + (6 - ∑ i ∈ P, s i)) := by
  classical
  have hcs (T : Finset α) (hTP : T ⊆ P) : T.card ≤ ∑ i ∈ T, s i := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun i hi => h1 i (hTP hi)
  have hc4 (T : Finset α) (hT : T ∈ G) : T.card ≤ 4 := (hcs T (hs T hT)).trans (h4 T hT)
  have two (h2 : ∀ i ∈ P, s i ≤ 2) (T : Finset α) (hTP : T ⊆ P) : ∑ i ∈ T, om (s i) = 2 * T.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi => ?_
    have a := h1 i (hTP hi)
    have b := h2 i (hTP hi)
    rcases (by omega : s i = 1 ∨ s i = 2) with e | e <;> rw [e] <;> rfl
  have hPs := hcs P subset_rfl
  have small (i : α) (hi : i ∈ P) : s i + (P.card - 1) ≤ ∑ i ∈ P, s i := by
    rw [← add_sum_erase P s hi, ← card_erase_of_mem hi]
    have : (P.erase i).card ≤ ∑ j ∈ P.erase i, s j := hcs _ (erase_subset _ _)
    omega
  by_cases h6 : P.card = 6
  · have h2 : ∀ i ∈ P, s i ≤ 2 := fun i hi => by have := small i hi; omega
    have r := six P G h6 hs h0 hG (Or.inr ⟨hc4, hT⟩)
    rw [sum_congr rfl fun T hT => two h2 T (hs T hT), two h2 P subset_rfl, ← mul_sum, h6]
    rw [h6] at r
    have : 6 - ∑ i ∈ P, s i = 0 := by omega
    rw [this]
    linarith only [r]
  by_cases h5 : P.card = 5
  · have h2 : ∀ i ∈ P, s i ≤ 2 := fun i hi => by have := small i hi; omega
    let e : Fin 5 ↪ α := (P.equivFinOfCardEq h5).symm.toEmbedding.trans (Function.Embedding.subtype _)
    have he : univ.map e = P := by
      ext x
      simp only [mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ((P.equivFinOfCardEq h5).symm i).2
      · intro hx
        exact ⟨P.equivFinOfCardEq h5 ⟨x, hx⟩, by simp [e]⟩
    let G' : Finset (Finset (Fin 5)) := univ.filter fun T => T.map e ∈ G
    have mG (T : Finset (Fin 5)) : T ∈ G' ↔ T.map e ∈ G := by simp [G']
    have hG' : G'.map (mapEmbedding e).toEmbedding = G := by
      ext S
      constructor
      · intro hS
        obtain ⟨T, hT, rfl⟩ := mem_map.mp hS
        exact (mG T).mp hT
      · intro hS
        obtain ⟨T, _, rfl⟩ := subset_map_iff.mp (he.symm ▸ hs S hS)
        exact mem_map.mpr ⟨T, (mG T).mpr hS, rfl⟩
    have r := five_fin G' (by simpa [G'] using h0) (by
      intro S hS T hT
      rw [mG] at hS hT ⊢
      rw [map_inter]
      exact hG _ hS _ hT) (fun i j hij => by
        rw [mG, mG, mG, map_insert, map_singleton, map_singleton]
        exact hT _ _ fun h => hij (e.injective h)) (fun T hT => by
        have := hc4 _ ((mG T).mp hT)
        rwa [card_map] at this)
    have q1 : ∑ T ∈ G, T.card = ∑ T ∈ G', T.card := by
      rw [← hG', sum_map]
      simp
    have q2 : G.card = G'.card := by rw [← hG', card_map]
    rw [← q1, ← q2] at r
    rw [sum_congr rfl fun T hT => two h2 T (hs T hT), two h2 P subset_rfl, ← mul_sum, h5]
    by_cases hS : ∑ i ∈ P, s i = 5
    · rw [hS]
      linarith only [r.1]
    · have hS6 : ∑ i ∈ P, s i = 6 := by omega
      rw [hS6, Nat.sub_self]
      obtain ⟨a, ha, hsa⟩ : ∃ a ∈ P, s a = 2 := by
        by_contra! hno
        have : ∑ i ∈ P, s i = ∑ i ∈ P, 1 := sum_congr rfl fun i hi => by
          have x := h1 i hi
          have y := h2 i hi
          have z := hno i hi
          omega
        rw [← card_eq_sum_ones] at this
        omega
      have hq : (G'.filter (·.card = 4)).card ≤ 1 := by
        rw [← card_map (mapEmbedding e).toEmbedding, ← card_singleton (P.erase a)]
        refine card_le_card fun S hS => ?_
        obtain ⟨T, hT, rfl⟩ := mem_map.mp hS
        obtain ⟨hT1, hT2⟩ := mem_filter.mp hT
        have hT1 := (mG T).mp hT1
        have hT3 : (T.map e).card = 4 := by rw [card_map, hT2]
        have hTP := hs _ hT1
        change T.map e ∈ ({P.erase a} : Finset (Finset α))
        refine mem_singleton.mpr (eq_of_subset_of_card_le (subset_erase.mpr ⟨hTP, fun haT => ?_⟩) ?_)
        · have t1 := h4 _ hT1
          rw [← add_sum_erase _ s haT, hsa] at t1
          have t2 := hcs ((T.map e).erase a) ((erase_subset _ _).trans hTP)
          rw [card_erase_of_mem haT, hT3] at t2
          omega
        · rw [card_erase_of_mem ha, h5]
          exact hT3.ge
      linarith only [r.2 hq]
  have h4' : P.card ≤ 4 := by omega
  let φ : α → Fin 4 := fun x => if h : x ∈ P then Fin.castLE h4' (P.equivFin ⟨x, h⟩) else 0
  have hφ : ∀ x ∈ P, ∀ y ∈ P, φ x = φ y → x = y := by
    intro x hx y hy h
    simp only [φ, hx, hy, dif_pos] at h
    exact congrArg Subtype.val (P.equivFin.injective (Fin.castLE_injective h4' h))
  let s₀ : Fin 4 → ℕ := fun j => ∑ i ∈ P.filter (φ · = j), s i
  have hs₀ (x : α) (hx : x ∈ P) : s₀ (φ x) = s x := by
    have : P.filter (φ · = φ x) = {x} := by
      ext y
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h => hφ y h.1 x hx h.2, fun h => ⟨h.symm ▸ hx, by rw [h]⟩⟩
    simp only [s₀, this, sum_singleton]
  let τ := Tuple.sort s₀
  let ψ : α → Fin 4 := fun x => τ.symm (φ x)
  have hψ : ∀ x ∈ P, ∀ y ∈ P, ψ x = ψ y → x = y := fun x hx y hy h =>
    hφ x hx y hy (τ.symm.injective h)
  have hsψ (x : α) (hx : x ∈ P) : (s₀ ∘ τ) (ψ x) = s x := by
    simp only [Function.comp, ψ, Equiv.apply_symm_apply]
    exact hs₀ x hx
  have hout (j : Fin 4) (hj : j ∉ P.image ψ) : (s₀ ∘ τ) j = 0 := by
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨a, b⟩ := mem_filter.mp hi
    exact absurd (mem_image.mpr ⟨i, a, by simp only [ψ]; rw [b, Equiv.symm_apply_apply]⟩) hj
  have tr (f : ℕ → ℕ) (T : Finset α) (hTP : T ⊆ P) :
      ∑ j ∈ T.image ψ, f ((s₀ ∘ τ) j) = ∑ i ∈ T, f (s i) := by
    rw [sum_image fun x hx y hy h => hψ x (hTP hx) y (hTP hy) h]
    exact sum_congr rfl fun i hi => by rw [hsψ i (hTP hi)]
  have trU (f : ℕ → ℕ) (hf : f 0 = 0) : ∑ j, f ((s₀ ∘ τ) j) = ∑ i ∈ P, f (s i) := by
    rw [← tr f P subset_rfl]
    exact (sum_subset (subset_univ _) fun j _ hj => by rw [hout j hj, hf]).symm
  have trid := trU id rfl
  simp only [id] at trid
  have inj : ∀ S ∈ G, ∀ T ∈ G, S.image ψ = T.image ψ → S = T := by
    have sub (S T : Finset α) (hS : S ∈ G) (hT : T ∈ G) (h : S.image ψ = T.image ψ) : S ⊆ T := by
      intro x hx
      obtain ⟨y, hy, e⟩ := mem_image.mp (h ▸ mem_image_of_mem ψ hx)
      exact hψ y (hs T hT hy) x (hs S hS hx) e ▸ hy
    exact fun S hS T hT h => (sub S T hS hT h).antisymm (sub T S hT hS h.symm)
  have r := four_fin (G.image (image ψ)) (mem_image.mpr ⟨∅, h0, image_empty _⟩) (by
      intro S' hS' T' hT'
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hS'
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hT'
      refine mem_image.mpr ⟨S ∩ T, hG S hS T hT, ?_⟩
      ext j
      simp only [mem_image, mem_inter]
      constructor
      · rintro ⟨x, ⟨a, b⟩, rfl⟩
        exact ⟨⟨x, a, rfl⟩, ⟨x, b, rfl⟩⟩
      · rintro ⟨⟨x, a, rfl⟩, ⟨y, b, e⟩⟩
        exact ⟨x, ⟨a, hψ y (hs T hT b) x (hs S hS a) e ▸ b⟩, rfl⟩) (by
      intro i j hij h
      obtain ⟨S, hS, e⟩ := mem_image.mp h
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (e ▸ mem_insert_self i {j} : i ∈ S.image ψ)
      obtain ⟨y, hy, rfl⟩ := mem_image.mp
        (e ▸ mem_insert_of_mem (mem_singleton_self j) : j ∈ S.image ψ)
      have hxy : x ≠ y := fun h => hij (h ▸ rfl)
      have eS : S = {x, y} := by
        ext z
        constructor
        · intro hz
          have := mem_image_of_mem ψ hz
          rw [e, mem_insert, mem_singleton] at this
          rcases this with h | h
          · exact hψ z (hs S hS hz) x (hs S hS hx) h ▸ mem_insert_self _ _
          · exact hψ z (hs S hS hz) y (hs S hS hy) h ▸ mem_insert_of_mem (mem_singleton_self _)
        · intro hz
          rcases mem_insert.mp hz with rfl | hz
          · exact hx
          · exact mem_singleton.mp hz ▸ hy
      rcases hT x y hxy (eS ▸ hS) with h | h
      · exact Or.inl (mem_image.mpr ⟨_, h, image_singleton _ _⟩)
      · exact Or.inr (mem_image.mpr ⟨_, h, image_singleton _ _⟩)) (s₀ ∘ τ) (Tuple.monotone_sort s₀)
    (by rw [trid]; exact hsum) (by
      intro T' hT' i hi
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hT'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      rw [hsψ x (hs T hT hx)]
      exact h1 x (hs T hT hx)) (by
      intro T' hT'
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hT'
      have := tr id T (hs T hT)
      simp only [id] at this
      rw [this]
      exact h4 T hT)
  rw [sum_image inj, card_image_of_injOn inj, trU om rfl, trid,
    sum_congr rfl fun T hT => tr om T (hs T hT)] at r
  exact r

private theorem sum_out {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) (c : Finset (Fin n) → ℝ) (k : Fin n) :
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∈ T)).card : ℝ) * c B else 0 := by
  have h1 (A : Finset (Fin n)) : ∑ B ∈ A.powersetCard m, c B =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if B ⊆ A then c B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp [mem_powersetCard, and_comm]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, filter_image,
    card_image_of_injective _ compl_injective]
  have e : (F.filter fun A => k ∉ A ∧ B ⊆ A) = F.filter fun A => Aᶜ ⊆ Bᶜ ∧ k ∈ Aᶜ := by
    ext A
    simp only [mem_filter, compl_subset_compl, mem_compl]
    tauto
  rw [e]
  split_ifs with h
  · rfl
  · rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_mul]
    intro A _ h'
    exact h (h'.1 h'.2)

private theorem sum_in {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) (c : Finset (Fin n) → ℝ) (k : Fin n) :
    (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∉ T)).card : ℝ) * c B else 0 := by
  have h1 (A : Finset (Fin n)) : ∑ B ∈ (A.erase k).powersetCard m, c B =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if B ⊆ A.erase k then c B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp [mem_powersetCard, and_comm]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, filter_image,
    card_image_of_injective _ compl_injective]
  split_ifs with h
  · congr 3
    ext A
    rw [mem_compl] at h
    simp only [mem_filter, compl_subset_compl, mem_compl, subset_erase, not_not]
    tauto
  · rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_mul]
    intro A _ h'
    exact h (mem_compl.mpr (subset_erase.mp h'.2).2)


/-- The weighted local inequality: a point which is alone in its class has weight two, each other
point has weight one. -/
private theorem weighted {n : ℕ} (D : Finset (Finset (Fin n))) (h0 : ∅ ∈ D)
    (hD : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) (h4 : ∀ T ∈ D, T.card ≤ 4) (V : Fin n → Finset (Fin n))
    (hVD : ∀ k, V k ∈ D) (hkV : ∀ k, k ∈ V k) (hmin : ∀ k, ∀ T ∈ D, k ∈ T → V k ⊆ T)
    (w : Fin n → ℕ) (hw : ∀ k, w k = if ∀ j, V j = V k → j = k then 2 else 1)
    (Q : Finset (Fin n)) (hQ : Q.card = 6) :
    ∑ k ∈ Q, w k * (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card ≤
      ∑ k ∈ Q, w k * (D.filter (fun T => T ⊆ Q ∧ k ∉ T)).card := by
  classical
  let cl : Fin n → Finset (Fin n) := fun k => univ.filter fun j => V j = V k
  have mcl (j k : Fin n) : j ∈ cl k ↔ V j = V k := by simp [cl]
  let rep : Fin n → Fin n := fun k => (cl k).min' ⟨k, (mcl k k).mpr rfl⟩
  have hrep (k : Fin n) : V (rep k) = V k := (mcl _ _).mp (min'_mem _ _)
  have hcl (j k : Fin n) (h : V j = V k) : cl j = cl k := by
    ext i
    rw [mcl, mcl, h]
  have hrepc (j k : Fin n) (h : V j = V k) : rep j = rep k := by simp only [rep, hcl j k h]
  let s : Fin n → ℕ := fun k => (cl k).card
  let U := Q.filter fun k => V k ⊆ Q
  let P := U.filter fun k => rep k = k
  -- Sums over a union of classes.
  have fib (f : Fin n → ℕ) (X : Finset (Fin n)) (hX : ∀ k ∈ X, V k ⊆ X) :
      ∑ k ∈ X, f k = ∑ i ∈ X.filter (fun k => rep k = k), ∑ k ∈ cl i, f k := by
    have maps : ∀ k ∈ X, rep k ∈ X.filter (fun k => rep k = k) := fun k hk =>
      mem_filter.mpr ⟨hX k hk (hrep k ▸ hkV (rep k)), hrepc _ _ (hrep k)⟩
    rw [← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hiX, hi⟩ := mem_filter.mp hi
    refine sum_congr ?_ fun _ _ => rfl
    ext k
    rw [mem_filter, mcl]
    constructor
    · rintro ⟨_, h⟩
      rw [← hrep k, h]
    · intro h
      exact ⟨hX i hiX (h ▸ hkV k), (hrepc _ _ h).trans hi⟩
  have hclw (i : Fin n) : ∑ k ∈ cl i, w k = om (s i) := by
    have hi : i ∈ cl i := (mcl i i).mpr rfl
    by_cases h : ∀ j, V j = V i → j = i
    · have e : cl i = {i} := by
        ext j
        rw [mcl, mem_singleton]
        exact ⟨h j, fun h => h ▸ rfl⟩
      simp only [s, e, sum_singleton, card_singleton]
      rw [hw, if_pos h]
      rfl
    · push Not at h
      obtain ⟨j, hj, hji⟩ := h
      have c2 : 2 ≤ (cl i).card := by
        rw [← card_pair hji]
        refine card_le_card fun x hx => ?_
        rcases mem_insert.mp hx with rfl | hx
        · exact (mcl _ _).mpr hj
        · exact mem_singleton.mp hx ▸ hi
      have e : ∀ k ∈ cl i, w k = 1 := by
        intro k hk
        rw [hw, if_neg]
        intro hall
        have hk := (mcl _ _).mp hk
        exact hji ((hall j (hj.trans hk.symm)).trans (hall i hk.symm).symm)
      rw [sum_congr rfl e, ← card_eq_sum_ones]
      simp only [om, s]
      rw [if_neg (by omega), max_eq_right c2]
  have hcls (i : Fin n) : ∑ k ∈ cl i, 1 = s i := by rw [← card_eq_sum_ones]
  let E := D.filter (· ⊆ Q)
  have hED (T) (hT : T ∈ E) : T ∈ D ∧ T ⊆ Q := mem_filter.mp hT
  have hsat (T) (hT : T ∈ E) : ∀ k ∈ T, V k ⊆ T := fun k hk => hmin k T (hED T hT).1 hk
  have hTP (T) (hT : T ∈ E) : T.filter (fun k => rep k = k) = T ∩ P := by
    ext k
    simp only [mem_filter, mem_inter, P, U]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨a, ⟨(hED T hT).2 a, (hsat T hT k a).trans (hED T hT).2⟩, b⟩
    · rintro ⟨a, _, b⟩
      exact ⟨a, b⟩
  have hUsat : ∀ k ∈ U, V k ⊆ U := by
    intro k hk j hj
    have h := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨h hj, (hmin j _ (hVD k) hj).trans h⟩
  have wT (T) (hT : T ∈ E) : ∑ i ∈ T ∩ P, om (s i) = ∑ k ∈ T, w k := by
    rw [fib w T (hsat T hT), hTP T hT]
    exact sum_congr rfl fun i _ => (hclw i).symm
  have cT (T) (hT : T ∈ E) : ∑ i ∈ T ∩ P, s i = T.card := by
    rw [card_eq_sum_ones, fib _ T (hsat T hT), hTP T hT]
    exact sum_congr rfl fun i _ => (hcls i).symm
  have wU : ∑ i ∈ P, om (s i) = ∑ k ∈ U, w k := by
    rw [fib w U hUsat]
    exact sum_congr rfl fun i _ => (hclw i).symm
  have cU : ∑ i ∈ P, s i = U.card := by
    rw [card_eq_sum_ones, fib _ U hUsat]
    exact sum_congr rfl fun i _ => (hcls i).symm
  have hUQ : U ⊆ Q := filter_subset _ _
  have wQ : ∑ i ∈ P, om (s i) + (6 - ∑ i ∈ P, s i) ≤ ∑ k ∈ Q, w k := by
    rw [wU, cU, ← sum_sdiff hUQ, add_comm]
    refine Nat.add_le_add_right ?_ _
    rw [← hQ, ← card_sdiff_of_subset hUQ, card_eq_sum_ones]
    refine sum_le_sum fun k _ => ?_
    rw [hw]
    split_ifs <;> omega
  have hPU : P ⊆ U := filter_subset _ _
  let G := E.image (· ∩ P)
  have inj : ∀ S ∈ E, ∀ T ∈ E, S ∩ P = T ∩ P → S = T := by
    have sub (S T : Finset (Fin n)) (hS : S ∈ E) (hT : T ∈ E) (e : S ∩ P = T ∩ P) : S ⊆ T := by
      intro x hx
      have h1 : rep x ∈ S := hsat S hS x hx (hrep x ▸ hkV (rep x))
      have h2 : rep x ∈ S ∩ P := by
        rw [← hTP S hS]
        exact mem_filter.mpr ⟨h1, hrepc _ _ (hrep x)⟩
      rw [e] at h2
      exact (hrep x ▸ hsat T hT _ (mem_inter.mp h2).1) (hkV x)
    exact fun S hS T hT e => (sub S T hS hT e).antisymm (sub T S hT hS e.symm)
  have h0E : ∅ ∈ E := mem_filter.mpr ⟨h0, empty_subset _⟩
  have hVE (k) (S) (hS : S ∈ E) (hk : k ∈ S) : V k ∈ E :=
    mem_filter.mpr ⟨hVD k, (hsat S hS k hk).trans (hED S hS).2⟩
  have hUc : U.card ≤ 6 := hQ ▸ card_le_card hUQ
  have r := classes P G s ((card_le_card hPU).trans hUc) (by
      intro T' hT'
      obtain ⟨T, _, rfl⟩ := mem_image.mp hT'
      exact inter_subset_right) (mem_image.mpr ⟨∅, h0E, empty_inter _⟩) (by
      intro S' hS' T' hT'
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hS'
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hT'
      refine mem_image.mpr ⟨S ∩ T, mem_filter.mpr ⟨hD S (hED S hS).1 T (hED T hT).1,
        inter_subset_left.trans (hED S hS).2⟩, ?_⟩
      ext x
      simp only [mem_inter]
      tauto) (by
      intro i j hij h
      obtain ⟨S, hS, e⟩ := mem_image.mp h
      have e : S ∩ P = {i, j} := e
      have hi : i ∈ S ∩ P := e ▸ mem_insert_self _ _
      have hj : j ∈ S ∩ P := e ▸ mem_insert_of_mem (mem_singleton_self _)
      have fixed (x : Fin n) (hx : x ∈ P) : rep x = x := (mem_filter.mp hx).2
      have one (x y : Fin n) (hx : x ∈ S ∩ P) (hxy : ∀ z ∈ S ∩ P, z = x ∨ z = y) (hy : y ∉ V x) :
          {x} ∈ G := by
        refine mem_image.mpr ⟨V x, hVE x S hS (mem_inter.mp hx).1, ?_⟩
        ext z
        simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨a, b⟩
          refine (hxy z (mem_inter.mpr ⟨hsat S hS x (mem_inter.mp hx).1 a, b⟩)).resolve_right ?_
          rintro rfl
          exact hy a
        · rintro rfl
          exact ⟨hkV _, (mem_inter.mp hx).2⟩
      by_cases h1 : j ∈ V i
      · refine Or.inr (one j i hj (fun z hz => ?_) fun h2 => hij ?_)
        · rw [e, mem_insert, mem_singleton] at hz
          exact hz.symm
        · have h3 : V i = V j := (hmin i _ (hVD j) h2).antisymm (hmin j _ (hVD i) h1)
          rw [← fixed i (mem_inter.mp hi).2, ← fixed j (mem_inter.mp hj).2]
          exact hrepc _ _ h3
      · refine Or.inl (one i j hi (fun z hz => ?_) h1)
        rwa [e, mem_insert, mem_singleton] at hz) (fun i _ => card_pos.mpr ⟨i, (mcl i i).mpr rfl⟩)
    (cU ▸ hUc) (by
      intro T' hT'
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hT'
      exact (cT T hT).trans_le (h4 T (hED T hT).1))
  rw [sum_image inj, card_image_of_injOn inj, sum_congr rfl wT] at r
  have r := r.trans (Nat.mul_le_mul_left _ wQ)
  have h2 : ∑ k ∈ Q, w k * (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card = ∑ T ∈ E, ∑ k ∈ T, w k := by
    have : ∀ T ∈ E, ∑ k ∈ T, w k = ∑ k ∈ Q, if k ∈ T then w k else 0 := by
      intro T hT
      rw [sum_ite_mem, inter_eq_right.mpr (hED T hT).2]
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← filter_filter, ← sum_filter, sum_const, smul_eq_mul, mul_comm]
  have h3 : ∑ k ∈ Q, w k * (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card +
      ∑ k ∈ Q, w k * (D.filter (fun T => T ⊆ Q ∧ k ∉ T)).card = E.card * ∑ k ∈ Q, w k := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_add, ← filter_filter, ← filter_filter, card_filter_add_card_filter_not, mul_comm]
  rw [h2] at h3 ⊢
  linarith only [r, h3]

/-- Weighted local averages give one good point. -/
private theorem average {n m : ℕ} (F : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ)
    (hc : ∀ B, 0 ≤ c B) (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (hn : 0 < n)
    (h : ∀ B : Finset (Fin n), B.card = m →
      ∑ k ∈ Bᶜ, w k * ((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∈ T)).card ≤
        ∑ k ∈ Bᶜ, w k * ((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∉ T)).card) :
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  have key : ∑ k, (w k : ℝ) * (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ k, (w k : ℝ) * (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) := by
    simp only [sum_out, sum_in, mul_sum]
    rw [sum_comm, sum_comm (s := univ (α := Fin n))]
    refine sum_le_sum fun B hB => ?_
    have aux (g : Fin n → ℕ) : ∑ k, (w k : ℝ) * (if k ∈ Bᶜ then (g k : ℝ) * c B else 0) =
        ((∑ k ∈ Bᶜ, w k * g k : ℕ) : ℝ) * c B := by
      simp only [mul_ite, mul_zero]
      rw [sum_ite_mem, univ_inter, Nat.cast_sum, sum_mul]
      exact sum_congr rfl fun k _ => by rw [Nat.cast_mul, mul_assoc]
    rw [aux, aux]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h B (mem_powersetCard.mp hB).2) (hc B)
  obtain ⟨k, _, hk⟩ := exists_le_of_sum_le ⟨⟨0, hn⟩, mem_univ _⟩ key
  exact ⟨k, le_of_mul_le_mul_left hk (by exact_mod_cast hw k)⟩

/-- Codimension six when no complement has more than four points, for arbitrary nonnegative
coefficients on the layer of degree `m`. -/
private theorem low {n m : ℕ} (F : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ)
    (hc : ∀ B, 0 ≤ c B) (hn : n = m + 6) (hU : univ ∈ F) (hF : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hs : ∀ A ∈ F, m + 2 ≤ A.card) (hcov : ∀ k : Fin n, ∃ A ∈ F, k ∉ A) :
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  have hcc (A : Finset (Fin n)) : Aᶜ.card + A.card = n := by
    have := card_compl_add_card A
    rwa [Fintype.card_fin] at this
  have top (k : Fin n) : ∃ V ∈ F, k ∉ V ∧ ∀ A ∈ F, k ∉ A → A ⊆ V := by
    obtain ⟨A, hA, hkA⟩ := hcov k
    obtain ⟨V, hV, hmax⟩ := (F.filter (k ∉ ·)).exists_max_image card
      ⟨A, mem_filter.mpr ⟨hA, hkA⟩⟩
    obtain ⟨hVF, hkV⟩ := mem_filter.mp hV
    refine ⟨V, hVF, hkV, fun B hB hkB => ?_⟩
    have h := eq_of_subset_of_card_le (subset_union_right (s₁ := B) (s₂ := V))
      (hmax (B ∪ V) (mem_filter.mpr ⟨hF B hB V hVF, by simp [hkB, hkV]⟩))
    exact h.symm ▸ subset_union_left
  choose V hVF hkV hVmax using top
  refine average F c hc (fun k => if ∀ j, (V j)ᶜ = (V k)ᶜ → j = k then 2 else 1)
    (fun k => by split_ifs <;> omega) (by omega) fun B hB => ?_
  have hBc := hcc B
  refine weighted (F.image compl) (mem_image.mpr ⟨univ, hU, compl_univ⟩) ?_ ?_ (fun k => (V k)ᶜ)
    (fun k => mem_image_of_mem _ (hVF k)) (fun k => mem_compl.mpr (hkV k)) ?_ _ (fun k => rfl) Bᶜ
    (by omega)
  · intro S hS T hT
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hT
    exact mem_image.mpr ⟨A ∪ C, hF A hA C hC, compl_union A C⟩
  · intro T hT
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hT
    have := hcc A
    have := hs A hA
    omega
  · intro k T hT hkT
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hT
    exact compl_subset_compl.mpr (hVmax k A hA (mem_compl.mp hkT))

end Low

namespace Atoms

open Finset Low

/-- Three-point sets, two-point sets and four-point sets in a closed family on five points. -/

private theorem check_one : ∀ b15 b23 b27 b29 b30 : Bool, ∀ b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool,
    ((b15 && b23 && !b7) || (b15 && b27 && !b11) || (b15 && b29 && !b13) || (b15 && b30 && !b14) || (b23 && b27 && !b19) || (b23 && b29 && !b21) || (b23 && b30 && !b22) || (b27 && b29 && !b25) || (b27 && b30 && !b26) || (b29 && b30 && !b28) ||
      Nat.ble (b7.toNat + b11.toNat + b13.toNat + b14.toNat + b19.toNat + b21.toNat + b22.toNat + b25.toNat + b26.toNat + b28.toNat + 3 * (b15.toNat + b23.toNat + b27.toNat + b29.toNat + b30.toNat))
        (15 + (((b7 && b11) || (b7 && b19) || (b7 && b27) || (b11 && b19) || (b11 && b23) || (b19 && b15)).toNat + ((b7 && b13) || (b7 && b21) || (b7 && b29) || (b13 && b21) || (b13 && b23) || (b21 && b15)).toNat + ((b7 && b14) || (b7 && b22) || (b7 && b30) || (b14 && b22) || (b14 && b23) || (b22 && b15)).toNat + ((b11 && b13) || (b11 && b25) || (b11 && b29) || (b13 && b25) || (b13 && b27) || (b25 && b15)).toNat + ((b11 && b14) || (b11 && b26) || (b11 && b30) || (b14 && b26) || (b14 && b27) || (b26 && b15)).toNat + ((b13 && b14) || (b13 && b28) || (b13 && b30) || (b14 && b28) || (b14 && b29) || (b28 && b15)).toNat + ((b19 && b21) || (b19 && b25) || (b19 && b29) || (b21 && b25) || (b21 && b27) || (b25 && b23)).toNat + ((b19 && b22) || (b19 && b26) || (b19 && b30) || (b22 && b26) || (b22 && b27) || (b26 && b23)).toNat + ((b21 && b22) || (b21 && b28) || (b21 && b30) || (b22 && b28) || (b22 && b29) || (b28 && b23)).toNat + ((b25 && b26) || (b25 && b28) || (b25 && b30) || (b26 && b28) || (b26 && b29) || (b28 && b27)).toNat))) = true := by
  decide +kernel

private theorem check_two : ∀ b7 b11 b13 b14 b19 b21 b22 b25 b26 b28 : Bool,
    Nat.ble (b7.toNat + b11.toNat + b13.toNat + b14.toNat + b19.toNat + b21.toNat + b22.toNat + b25.toNat + b26.toNat + b28.toNat)
        (5 + (((b7 && b11) || (b7 && b19) || (b11 && b19)).toNat + ((b7 && b13) || (b7 && b21) || (b13 && b21)).toNat + ((b7 && b14) || (b7 && b22) || (b14 && b22)).toNat + ((b11 && b13) || (b11 && b25) || (b13 && b25)).toNat + ((b11 && b14) || (b11 && b26) || (b14 && b26)).toNat + ((b13 && b14) || (b13 && b28) || (b14 && b28)).toNat + ((b19 && b21) || (b19 && b25) || (b21 && b25)).toNat + ((b19 && b22) || (b19 && b26) || (b22 && b26)).toNat + ((b21 && b22) || (b21 && b28) || (b22 && b28)).toNat + ((b25 && b26) || (b25 && b28) || (b26 && b28)).toNat) +
          3 * (((b7 && b25) || (b11 && b21) || (b13 && b19)).toNat + ((b7 && b26) || (b11 && b22) || (b14 && b19)).toNat + ((b7 && b28) || (b13 && b22) || (b14 && b21)).toNat + ((b11 && b28) || (b13 && b26) || (b14 && b25)).toNat + ((b19 && b28) || (b21 && b26) || (b22 && b25)).toNat)) = true := by
  decide +kernel

/-- The five-point inequality in coded form. -/

private theorem coded (b : ℕ → Bool) (h0 : b 0 = true)
    (hcl : ∀ s t, s < 32 → t < 32 → b s = true → b t = true → b (s &&& t) = true)
    (h : (b 1 = true ∧ b 2 = true ∧ b 4 = true ∧ b 8 = true ∧ b 16 = true) ∨
      (b 15 = false ∧ b 23 = false ∧ b 27 = false ∧ b 29 = false ∧ b 30 = false ∧ b 31 = false)) :
    2 * (0 + (b 0).toNat * 0 + (b 1).toNat * 1 + (b 2).toNat * 1 + (b 3).toNat * 2 + (b 4).toNat * 1 + (b 5).toNat * 2 + (b 6).toNat * 2 + (b 7).toNat * 3 + (b 8).toNat * 1 + (b 9).toNat * 2 + (b 10).toNat * 2 + (b 11).toNat * 3 + (b 12).toNat * 2 + (b 13).toNat * 3 + (b 14).toNat * 3 + (b 15).toNat * 4 + (b 16).toNat * 1 + (b 17).toNat * 2 + (b 18).toNat * 2 + (b 19).toNat * 3 + (b 20).toNat * 2 + (b 21).toNat * 3 + (b 22).toNat * 3 + (b 23).toNat * 4 + (b 24).toNat * 2 + (b 25).toNat * 3 + (b 26).toNat * 3 + (b 27).toNat * 4 + (b 28).toNat * 3 + (b 29).toNat * 4 + (b 30).toNat * 4 + (b 31).toNat * 5) ≤ 5 * (0 + (b 0).toNat * 1 + (b 1).toNat * 1 + (b 2).toNat * 1 + (b 3).toNat * 1 + (b 4).toNat * 1 + (b 5).toNat * 1 + (b 6).toNat * 1 + (b 7).toNat * 1 + (b 8).toNat * 1 + (b 9).toNat * 1 + (b 10).toNat * 1 + (b 11).toNat * 1 + (b 12).toNat * 1 + (b 13).toNat * 1 + (b 14).toNat * 1 + (b 15).toNat * 1 + (b 16).toNat * 1 + (b 17).toNat * 1 + (b 18).toNat * 1 + (b 19).toNat * 1 + (b 20).toNat * 1 + (b 21).toNat * 1 + (b 22).toNat * 1 + (b 23).toNat * 1 + (b 24).toNat * 1 + (b 25).toNat * 1 + (b 26).toNat * 1 + (b 27).toNat * 1 + (b 28).toNat * 1 + (b 29).toNat * 1 + (b 30).toNat * 1 + (b 31).toNat * 1) := by
  have e0 : (b 0).toNat = 1 := by rw [h0]; rfl
  have e31 := Bool.toNat_le (b 31)
  rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · have c := check_one (b 15) (b 23) (b 27) (b 29) (b 30) (b 7) (b 11) (b 13) (b 14) (b 19) (b 21) (b 22) (b 25) (b 26) (b 28)
    have hg : ((b 15 && b 23 && !b 7) || (b 15 && b 27 && !b 11) || (b 15 && b 29 && !b 13) || (b 15 && b 30 && !b 14) || (b 23 && b 27 && !b 19) || (b 23 && b 29 && !b 21) || (b 23 && b 30 && !b 22) || (b 27 && b 29 && !b 25) || (b 27 && b 30 && !b 26) || (b 29 && b 30 && !b 28)) = false := by
      simp only [Bool.or_eq_false_iff]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨guard_aux (hcl 15 23 (by decide) (by decide)), guard_aux (hcl 15 27 (by decide) (by decide))⟩, guard_aux (hcl 15 29 (by decide) (by decide))⟩, guard_aux (hcl 15 30 (by decide) (by decide))⟩, guard_aux (hcl 23 27 (by decide) (by decide))⟩, guard_aux (hcl 23 29 (by decide) (by decide))⟩, guard_aux (hcl 23 30 (by decide) (by decide))⟩, guard_aux (hcl 27 29 (by decide) (by decide))⟩, guard_aux (hcl 27 30 (by decide) (by decide))⟩, guard_aux (hcl 29 30 (by decide) (by decide))⟩
    rw [hg, Bool.false_or] at c
    have c := Nat.le_of_ble_eq_true c
    have f3 : ((b 7 && b 11) || (b 7 && b 19) || (b 7 && b 27) || (b 11 && b 19) || (b 11 && b 23) || (b 19 && b 15)).toNat ≤ (b 3).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 7 11 (by decide) (by decide) h.1 h.2
      · exact hcl 7 19 (by decide) (by decide) h.1 h.2
      · exact hcl 7 27 (by decide) (by decide) h.1 h.2
      · exact hcl 11 19 (by decide) (by decide) h.1 h.2
      · exact hcl 11 23 (by decide) (by decide) h.1 h.2
      · exact hcl 19 15 (by decide) (by decide) h.1 h.2)
    have f5 : ((b 7 && b 13) || (b 7 && b 21) || (b 7 && b 29) || (b 13 && b 21) || (b 13 && b 23) || (b 21 && b 15)).toNat ≤ (b 5).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 7 13 (by decide) (by decide) h.1 h.2
      · exact hcl 7 21 (by decide) (by decide) h.1 h.2
      · exact hcl 7 29 (by decide) (by decide) h.1 h.2
      · exact hcl 13 21 (by decide) (by decide) h.1 h.2
      · exact hcl 13 23 (by decide) (by decide) h.1 h.2
      · exact hcl 21 15 (by decide) (by decide) h.1 h.2)
    have f6 : ((b 7 && b 14) || (b 7 && b 22) || (b 7 && b 30) || (b 14 && b 22) || (b 14 && b 23) || (b 22 && b 15)).toNat ≤ (b 6).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 7 14 (by decide) (by decide) h.1 h.2
      · exact hcl 7 22 (by decide) (by decide) h.1 h.2
      · exact hcl 7 30 (by decide) (by decide) h.1 h.2
      · exact hcl 14 22 (by decide) (by decide) h.1 h.2
      · exact hcl 14 23 (by decide) (by decide) h.1 h.2
      · exact hcl 22 15 (by decide) (by decide) h.1 h.2)
    have f9 : ((b 11 && b 13) || (b 11 && b 25) || (b 11 && b 29) || (b 13 && b 25) || (b 13 && b 27) || (b 25 && b 15)).toNat ≤ (b 9).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 11 13 (by decide) (by decide) h.1 h.2
      · exact hcl 11 25 (by decide) (by decide) h.1 h.2
      · exact hcl 11 29 (by decide) (by decide) h.1 h.2
      · exact hcl 13 25 (by decide) (by decide) h.1 h.2
      · exact hcl 13 27 (by decide) (by decide) h.1 h.2
      · exact hcl 25 15 (by decide) (by decide) h.1 h.2)
    have f10 : ((b 11 && b 14) || (b 11 && b 26) || (b 11 && b 30) || (b 14 && b 26) || (b 14 && b 27) || (b 26 && b 15)).toNat ≤ (b 10).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 11 14 (by decide) (by decide) h.1 h.2
      · exact hcl 11 26 (by decide) (by decide) h.1 h.2
      · exact hcl 11 30 (by decide) (by decide) h.1 h.2
      · exact hcl 14 26 (by decide) (by decide) h.1 h.2
      · exact hcl 14 27 (by decide) (by decide) h.1 h.2
      · exact hcl 26 15 (by decide) (by decide) h.1 h.2)
    have f12 : ((b 13 && b 14) || (b 13 && b 28) || (b 13 && b 30) || (b 14 && b 28) || (b 14 && b 29) || (b 28 && b 15)).toNat ≤ (b 12).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 13 14 (by decide) (by decide) h.1 h.2
      · exact hcl 13 28 (by decide) (by decide) h.1 h.2
      · exact hcl 13 30 (by decide) (by decide) h.1 h.2
      · exact hcl 14 28 (by decide) (by decide) h.1 h.2
      · exact hcl 14 29 (by decide) (by decide) h.1 h.2
      · exact hcl 28 15 (by decide) (by decide) h.1 h.2)
    have f17 : ((b 19 && b 21) || (b 19 && b 25) || (b 19 && b 29) || (b 21 && b 25) || (b 21 && b 27) || (b 25 && b 23)).toNat ≤ (b 17).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 19 21 (by decide) (by decide) h.1 h.2
      · exact hcl 19 25 (by decide) (by decide) h.1 h.2
      · exact hcl 19 29 (by decide) (by decide) h.1 h.2
      · exact hcl 21 25 (by decide) (by decide) h.1 h.2
      · exact hcl 21 27 (by decide) (by decide) h.1 h.2
      · exact hcl 25 23 (by decide) (by decide) h.1 h.2)
    have f18 : ((b 19 && b 22) || (b 19 && b 26) || (b 19 && b 30) || (b 22 && b 26) || (b 22 && b 27) || (b 26 && b 23)).toNat ≤ (b 18).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 19 22 (by decide) (by decide) h.1 h.2
      · exact hcl 19 26 (by decide) (by decide) h.1 h.2
      · exact hcl 19 30 (by decide) (by decide) h.1 h.2
      · exact hcl 22 26 (by decide) (by decide) h.1 h.2
      · exact hcl 22 27 (by decide) (by decide) h.1 h.2
      · exact hcl 26 23 (by decide) (by decide) h.1 h.2)
    have f20 : ((b 21 && b 22) || (b 21 && b 28) || (b 21 && b 30) || (b 22 && b 28) || (b 22 && b 29) || (b 28 && b 23)).toNat ≤ (b 20).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 21 22 (by decide) (by decide) h.1 h.2
      · exact hcl 21 28 (by decide) (by decide) h.1 h.2
      · exact hcl 21 30 (by decide) (by decide) h.1 h.2
      · exact hcl 22 28 (by decide) (by decide) h.1 h.2
      · exact hcl 22 29 (by decide) (by decide) h.1 h.2
      · exact hcl 28 23 (by decide) (by decide) h.1 h.2)
    have f24 : ((b 25 && b 26) || (b 25 && b 28) || (b 25 && b 30) || (b 26 && b 28) || (b 26 && b 29) || (b 28 && b 27)).toNat ≤ (b 24).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact hcl 25 26 (by decide) (by decide) h.1 h.2
      · exact hcl 25 28 (by decide) (by decide) h.1 h.2
      · exact hcl 25 30 (by decide) (by decide) h.1 h.2
      · exact hcl 26 28 (by decide) (by decide) h.1 h.2
      · exact hcl 26 29 (by decide) (by decide) h.1 h.2
      · exact hcl 28 27 (by decide) (by decide) h.1 h.2)
    have s1 : (b 1).toNat = 1 := by rw [h1]; rfl
    have s2 : (b 2).toNat = 1 := by rw [h2]; rfl
    have s4 : (b 4).toNat = 1 := by rw [h3]; rfl
    have s8 : (b 8).toNat = 1 := by rw [h4]; rfl
    have s16 : (b 16).toNat = 1 := by rw [h5]; rfl
    omega
  · have c := Nat.le_of_ble_eq_true (check_two (b 7) (b 11) (b 13) (b 14) (b 19) (b 21) (b 22) (b 25) (b 26) (b 28))
    have f3 : ((b 7 && b 11) || (b 7 && b 19) || (b 11 && b 19)).toNat ≤ (b 3).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 7 11 (by decide) (by decide) h.1 h.2
      · exact hcl 7 19 (by decide) (by decide) h.1 h.2
      · exact hcl 11 19 (by decide) (by decide) h.1 h.2)
    have f5 : ((b 7 && b 13) || (b 7 && b 21) || (b 13 && b 21)).toNat ≤ (b 5).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 7 13 (by decide) (by decide) h.1 h.2
      · exact hcl 7 21 (by decide) (by decide) h.1 h.2
      · exact hcl 13 21 (by decide) (by decide) h.1 h.2)
    have f6 : ((b 7 && b 14) || (b 7 && b 22) || (b 14 && b 22)).toNat ≤ (b 6).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 7 14 (by decide) (by decide) h.1 h.2
      · exact hcl 7 22 (by decide) (by decide) h.1 h.2
      · exact hcl 14 22 (by decide) (by decide) h.1 h.2)
    have f9 : ((b 11 && b 13) || (b 11 && b 25) || (b 13 && b 25)).toNat ≤ (b 9).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 11 13 (by decide) (by decide) h.1 h.2
      · exact hcl 11 25 (by decide) (by decide) h.1 h.2
      · exact hcl 13 25 (by decide) (by decide) h.1 h.2)
    have f10 : ((b 11 && b 14) || (b 11 && b 26) || (b 14 && b 26)).toNat ≤ (b 10).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 11 14 (by decide) (by decide) h.1 h.2
      · exact hcl 11 26 (by decide) (by decide) h.1 h.2
      · exact hcl 14 26 (by decide) (by decide) h.1 h.2)
    have f12 : ((b 13 && b 14) || (b 13 && b 28) || (b 14 && b 28)).toNat ≤ (b 12).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 13 14 (by decide) (by decide) h.1 h.2
      · exact hcl 13 28 (by decide) (by decide) h.1 h.2
      · exact hcl 14 28 (by decide) (by decide) h.1 h.2)
    have f17 : ((b 19 && b 21) || (b 19 && b 25) || (b 21 && b 25)).toNat ≤ (b 17).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 19 21 (by decide) (by decide) h.1 h.2
      · exact hcl 19 25 (by decide) (by decide) h.1 h.2
      · exact hcl 21 25 (by decide) (by decide) h.1 h.2)
    have f18 : ((b 19 && b 22) || (b 19 && b 26) || (b 22 && b 26)).toNat ≤ (b 18).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 19 22 (by decide) (by decide) h.1 h.2
      · exact hcl 19 26 (by decide) (by decide) h.1 h.2
      · exact hcl 22 26 (by decide) (by decide) h.1 h.2)
    have f20 : ((b 21 && b 22) || (b 21 && b 28) || (b 22 && b 28)).toNat ≤ (b 20).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 21 22 (by decide) (by decide) h.1 h.2
      · exact hcl 21 28 (by decide) (by decide) h.1 h.2
      · exact hcl 22 28 (by decide) (by decide) h.1 h.2)
    have f24 : ((b 25 && b 26) || (b 25 && b 28) || (b 26 && b 28)).toNat ≤ (b 24).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 25 26 (by decide) (by decide) h.1 h.2
      · exact hcl 25 28 (by decide) (by decide) h.1 h.2
      · exact hcl 26 28 (by decide) (by decide) h.1 h.2)
    have f1 : ((b 7 && b 25) || (b 11 && b 21) || (b 13 && b 19)).toNat ≤ (b 1).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 7 25 (by decide) (by decide) h.1 h.2
      · exact hcl 11 21 (by decide) (by decide) h.1 h.2
      · exact hcl 13 19 (by decide) (by decide) h.1 h.2)
    have f2 : ((b 7 && b 26) || (b 11 && b 22) || (b 14 && b 19)).toNat ≤ (b 2).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 7 26 (by decide) (by decide) h.1 h.2
      · exact hcl 11 22 (by decide) (by decide) h.1 h.2
      · exact hcl 14 19 (by decide) (by decide) h.1 h.2)
    have f4 : ((b 7 && b 28) || (b 13 && b 22) || (b 14 && b 21)).toNat ≤ (b 4).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 7 28 (by decide) (by decide) h.1 h.2
      · exact hcl 13 22 (by decide) (by decide) h.1 h.2
      · exact hcl 14 21 (by decide) (by decide) h.1 h.2)
    have f8 : ((b 11 && b 28) || (b 13 && b 26) || (b 14 && b 25)).toNat ≤ (b 8).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 11 28 (by decide) (by decide) h.1 h.2
      · exact hcl 13 26 (by decide) (by decide) h.1 h.2
      · exact hcl 14 25 (by decide) (by decide) h.1 h.2)
    have f16 : ((b 19 && b 28) || (b 21 && b 26) || (b 22 && b 25)).toNat ≤ (b 16).toNat := toNat_le (by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | h
      · exact hcl 19 28 (by decide) (by decide) h.1 h.2
      · exact hcl 21 26 (by decide) (by decide) h.1 h.2
      · exact hcl 22 25 (by decide) (by decide) h.1 h.2)
    have s15 : (b 15).toNat = 0 := by rw [h1]; rfl
    have s23 : (b 23).toNat = 0 := by rw [h2]; rfl
    have s27 : (b 27).toNat = 0 := by rw [h3]; rfl
    have s29 : (b 29).toNat = 0 := by rw [h4]; rfl
    have s30 : (b 30).toNat = 0 := by rw [h5]; rfl
    have s31 : (b 31).toNat = 0 := by rw [h6]; rfl
    omega

private theorem expand (b : ℕ → Bool) (w : ℕ → ℕ) : ∑ s ∈ range 32, (b s).toNat * w s =
    0 + (b 0).toNat * w 0 + (b 1).toNat * w 1 + (b 2).toNat * w 2 + (b 3).toNat * w 3 + (b 4).toNat * w 4 + (b 5).toNat * w 5 + (b 6).toNat * w 6 + (b 7).toNat * w 7 + (b 8).toNat * w 8 + (b 9).toNat * w 9 + (b 10).toNat * w 10 + (b 11).toNat * w 11 + (b 12).toNat * w 12 + (b 13).toNat * w 13 + (b 14).toNat * w 14 + (b 15).toNat * w 15 + (b 16).toNat * w 16 + (b 17).toNat * w 17 + (b 18).toNat * w 18 + (b 19).toNat * w 19 + (b 20).toNat * w 20 + (b 21).toNat * w 21 + (b 22).toNat * w 22 + (b 23).toNat * w 23 + (b 24).toNat * w 24 + (b 25).toNat * w 25 + (b 26).toNat * w 26 + (b 27).toNat * w 27 + (b 28).toNat * w 28 + (b 29).toNat * w 29 + (b 30).toNat * w 30 + (b 31).toNat * w 31 := by
  simp only [sum_range_succ, sum_range_zero]

private def dec (s : ℕ) : Finset (Fin 5) := univ.filter fun i => s.testBit i = true

private theorem dec_and (s t : ℕ) : dec (s &&& t) = dec s ∩ dec t := by
  ext i; simp [dec, Nat.testBit_and]

private theorem dec_inj : ∀ s ∈ range 32, ∀ t ∈ range 32, dec s = dec t → s = t := by decide +kernel

private theorem dec_surj : ∀ T : Finset (Fin 5), ∃ s < 32, dec s = T := by decide +kernel

/-- Mean size at most half of the ground set, for five points. -/

private theorem five_fin (G : Finset (Finset (Fin 5))) (h0 : ∅ ∈ G)
    (hG : ∀ S ∈ G, ∀ T ∈ G, S ∩ T ∈ G) (h : (∀ i, {i} ∈ G) ∨ ∀ T ∈ G, T.card ≤ 3) :
    2 * ∑ T ∈ G, T.card ≤ 5 * G.card := by
  classical
  let b : ℕ → Bool := fun s => decide (dec s ∈ G)
  have hb (s : ℕ) : b s = true ↔ dec s ∈ G := by simp [b]
  have key (g : Finset (Fin 5) → ℕ) : ∑ T ∈ G, g T = ∑ s ∈ range 32, (b s).toNat * g (dec s) := by
    have e : G = ((range 32).filter (fun s => b s = true)).image dec := by
      ext T
      simp only [mem_image, mem_filter, mem_range, hb]
      constructor
      · intro hT
        obtain ⟨s, hs, rfl⟩ := dec_surj T
        exact ⟨s, ⟨hs, hT⟩, rfl⟩
      · rintro ⟨s, ⟨_, hT⟩, rfl⟩
        exact hT
    conv_lhs => rw [e]
    rw [sum_image (fun s hs t ht e => dec_inj s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 e),
      sum_filter]
    refine sum_congr rfl fun s _ => ?_
    cases b s <;> simp
  have hc : ∀ s ∈ range 32, (dec s).card = (List.range 5).countP fun i => s.testBit i := by
    decide +kernel
  have k1 := key card
  have k2 := key fun _ => 1
  have k1' : ∑ s ∈ range 32, (b s).toNat * (dec s).card =
      ∑ s ∈ range 32, (b s).toNat * (List.range 5).countP fun i => s.testBit i :=
    sum_congr rfl fun s hs => by rw [hc s hs]
  rw [k1'] at k1
  rw [expand b (fun s => (List.range 5).countP fun i => s.testBit i)] at k1
  rw [expand b fun _ => 1] at k2
  rw [← card_eq_sum_ones] at k2
  rw [k1, k2]
  refine coded b ((hb 0).mpr (by simpa [dec] using h0)) (fun s t _ _ hs ht => (hb _).mpr ?_) ?_
  · rw [dec_and]
    exact hG _ ((hb s).mp hs) _ ((hb t).mp ht)
  · rcases h with h | h
    · refine Or.inl ⟨(hb _).mpr ?_, (hb _).mpr ?_, (hb _).mpr ?_, (hb _).mpr ?_, (hb _).mpr ?_⟩
      · exact (by decide : dec 1 = {0}) ▸ h 0
      · exact (by decide : dec 2 = {1}) ▸ h 1
      · exact (by decide : dec 4 = {2}) ▸ h 2
      · exact (by decide : dec 8 = {3}) ▸ h 3
      · exact (by decide : dec 16 = {4}) ▸ h 4
    · have no (s : ℕ) (hs : 3 < (dec s).card) : b s = false := by
        rw [← Bool.not_eq_true, hb]
        exact fun hT => absurd (h _ hT) (not_le.mpr hs)
      exact Or.inr ⟨no _ (by decide), no _ (by decide), no _ (by decide), no _ (by decide),
        no _ (by decide), no _ (by decide)⟩

/-- An intersection-closed family on at most five points which contains the empty set has mean
size at most half of the number of points if it contains all singletons, or if there are five
points and no member has more than three. -/

private theorem five {α : Type*} [DecidableEq α] (P : Finset α) (G : Finset (Finset α))
    (hP : P.card ≤ 5) (hs : ∀ T ∈ G, T ⊆ P) (h0 : ∅ ∈ G) (hG : ∀ S ∈ G, ∀ T ∈ G, S ∩ T ∈ G)
    (h : (∀ i ∈ P, {i} ∈ G) ∨ P.card = 5 ∧ ∀ T ∈ G, T.card ≤ 3) :
    2 * ∑ T ∈ G, T.card ≤ P.card * G.card := by
  classical
  by_cases h5 : P.card = 5
  · let e : Fin 5 ↪ α := (P.equivFinOfCardEq h5).symm.toEmbedding.trans (Function.Embedding.subtype _)
    have he : univ.map e = P := by
      ext x
      simp only [mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ((P.equivFinOfCardEq h5).symm i).2
      · intro hx
        exact ⟨P.equivFinOfCardEq h5 ⟨x, hx⟩, by simp [e]⟩
    let G' : Finset (Finset (Fin 5)) := univ.filter fun T => T.map e ∈ G
    have hG' : G'.map (mapEmbedding e).toEmbedding = G := by
      ext S
      constructor
      · intro hS
        obtain ⟨T, hT, rfl⟩ := mem_map.mp hS
        exact (mem_filter.mp hT).2
      · intro hS
        obtain ⟨T, _, rfl⟩ := subset_map_iff.mp (he.symm ▸ hs S hS)
        exact mem_map.mpr ⟨T, mem_filter.mpr ⟨mem_univ _, hS⟩, rfl⟩
    have r := five_fin G' (by simpa [G'] using h0) (by
      intro S hS T hT
      simp only [G', mem_filter, mem_univ, true_and] at hS hT ⊢
      rw [map_inter]
      exact hG _ hS _ hT) (by
      rcases h with h | h
      · refine Or.inl fun i => ?_
        simp only [G', mem_filter, mem_univ, true_and, map_singleton]
        exact h _ (he ▸ mem_map_of_mem e (mem_univ i))
      · refine Or.inr fun T hT => ?_
        have := h.2 _ (mem_filter.mp hT).2
        rwa [card_map] at this)
    rw [h5, ← hG', sum_map, card_map]
    simpa using r
  · have h1 : ∀ i ∈ P, {i} ∈ G := h.resolve_right fun h => h5 h.1
    let H := G.filter fun T => P \ T ∈ G
    have hcard (T : Finset α) (hT : T ∈ G) : T.card + (P \ T).card = P.card := by
      rw [card_sdiff_of_subset (hs T hT)]
      have := card_le_card (hs T hT)
      omega
    have hinv : ∑ T ∈ H, T.card = ∑ T ∈ H, (P \ T).card := by
      refine sum_nbij' (P \ ·) (P \ ·) ?_ ?_ ?_ ?_ ?_
      · intro T hT
        obtain ⟨a, b⟩ := mem_filter.mp hT
        exact mem_filter.mpr ⟨b, by rwa [Finset.sdiff_sdiff_eq_self (hs T a)]⟩
      · intro T hT
        obtain ⟨a, b⟩ := mem_filter.mp hT
        exact mem_filter.mpr ⟨b, by rwa [Finset.sdiff_sdiff_eq_self (hs T a)]⟩
      · intro T hT
        exact Finset.sdiff_sdiff_eq_self (hs T (mem_filter.mp hT).1)
      · intro T hT
        exact Finset.sdiff_sdiff_eq_self (hs T (mem_filter.mp hT).1)
      · intro T hT
        rw [Finset.sdiff_sdiff_eq_self (hs T (mem_filter.mp hT).1)]
    have hout : ∑ T ∈ G.filter (fun T => ¬ P \ T ∈ G), T.card ≤
        ∑ T ∈ G.filter (fun T => ¬ P \ T ∈ G), (P \ T).card := by
      refine sum_le_sum fun T hT => ?_
      obtain ⟨a, b⟩ := mem_filter.mp hT
      have hc := hcard T a
      have : 2 ≤ (P \ T).card := by
        by_contra hlt
        rcases (by omega : (P \ T).card = 0 ∨ (P \ T).card = 1) with z | z
        · exact b (card_eq_zero.mp z ▸ h0)
        · obtain ⟨x, hx⟩ := card_eq_one.mp z
          have hxP : x ∈ P := (mem_sdiff.mp (hx ▸ mem_singleton_self x : x ∈ P \ T)).1
          exact b (hx ▸ h1 x hxP)
      omega
    have s1 := sum_filter_add_sum_filter_not G (fun T => P \ T ∈ G) card
    have s2 := sum_filter_add_sum_filter_not G (fun T => P \ T ∈ G) fun T => (P \ T).card
    have s3 : ∑ T ∈ G, (T.card + (P \ T).card) = P.card * G.card := by
      rw [sum_congr rfl hcard, sum_const, smul_eq_mul, mul_comm]
    rw [sum_add_distrib] at s3
    change ∑ T ∈ G.filter (fun T => P \ T ∈ G), T.card =
      ∑ T ∈ G.filter (fun T => P \ T ∈ G), (P \ T).card at hinv
    omega

/-- Double counting. -/

private theorem count {α : Type*} [DecidableEq α] (P : Finset α) (G : Finset (Finset α))
    (hs : ∀ T ∈ G, T ⊆ P) (h1 : 2 * ∑ T ∈ G, T.card ≤ P.card * G.card) :
    ∑ k ∈ P, (G.filter (k ∈ ·)).card ≤ ∑ k ∈ P, (G.filter (k ∉ ·)).card := by
  classical
  have h2 : ∑ k ∈ P, (G.filter (k ∈ ·)).card = ∑ T ∈ G, T.card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun T hT => ?_
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hs T hT)]
  have h3 : ∑ k ∈ P, ((G.filter (k ∈ ·)).card + (G.filter (k ∉ ·)).card) = P.card * G.card := by
    rw [sum_congr rfl fun k _ => card_filter_add_card_filter_not (s := G) (k ∈ ·), sum_const,
      smul_eq_mul]
  rw [sum_add_distrib] at h3
  omega

/-- Double counting of `five`. -/

private theorem five_points {α : Type*} [DecidableEq α] (P : Finset α) (G : Finset (Finset α))
    (hP : P.card ≤ 5) (hs : ∀ T ∈ G, T ⊆ P) (h0 : ∅ ∈ G) (hG : ∀ S ∈ G, ∀ T ∈ G, S ∩ T ∈ G)
    (h : (∀ i ∈ P, {i} ∈ G) ∨ P.card = 5 ∧ ∀ T ∈ G, T.card ≤ 3) :
    ∑ k ∈ P, (G.filter (k ∈ ·)).card ≤ ∑ k ∈ P, (G.filter (k ∉ ·)).card := by
  classical
  have h1 := five P G hP hs h0 hG h
  have h2 : ∑ k ∈ P, (G.filter (k ∈ ·)).card = ∑ T ∈ G, T.card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun T hT => ?_
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hs T hT)]
  have h3 : ∑ k ∈ P, ((G.filter (k ∈ ·)).card + (G.filter (k ∉ ·)).card) = P.card * G.card := by
    rw [sum_congr rfl fun k _ => card_filter_add_card_filter_not (s := G) (k ∈ ·), sum_const,
      smul_eq_mul]
  rw [sum_add_distrib] at h3
  omega

/-- One point from each atom: the sum of the local excesses is nonnegative. -/

private theorem atoms_six {α : Type*} [DecidableEq α] (D : Finset (Finset α)) (h0 : ∅ ∈ D)
    (hD : ∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) (V : α → Finset α) (hVD : ∀ k, V k ∈ D)
    (hkV : ∀ k, k ∈ V k) (hmin : ∀ k, ∀ T ∈ D, k ∈ T → V k ⊆ T)
    (hsame : ∀ j k, j ∈ V k → V j = V k) (rep : α → α) (hrep : ∀ k, rep k ∈ V k)
    (hrepc : ∀ j k, V j = V k → rep j = rep k) (Q : Finset α) (hQ : Q.card ≤ 6)
    (hbad : Q.card = 6 → (∀ k ∈ Q, {k} ∈ D) → Q ∈ D →
      (Q.filter fun k => Q.erase k ∈ D).card ≤ 3) :
    ∑ k ∈ Q.filter (fun k => rep k = k), (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card ≤
      ∑ k ∈ Q.filter (fun k => rep k = k), (D.filter (fun T => T ⊆ Q ∧ k ∉ T)).card := by
  classical
  let P := (Q.filter fun k => rep k = k).filter fun k => V k ⊆ Q
  have hPQ : P ⊆ Q := (filter_subset _ _).trans (filter_subset _ _)
  let E := D.filter (· ⊆ Q)
  let G := E.image (· ∩ P)
  have inj : Set.InjOn (· ∩ P) (E : Set (Finset α)) := by
    have sub (S T : Finset α) (hS : S ∈ E) (hT : T ∈ E) (e : S ∩ P = T ∩ P) : S ⊆ T := by
      intro x hx
      obtain ⟨hSD, hSQ⟩ := mem_filter.mp hS
      have h1 := hmin x S hSD hx
      have h2 := hsame _ _ (hrep x)
      have h3 : rep x ∈ P := mem_filter.mpr ⟨mem_filter.mpr ⟨hSQ (h1 (hrep x)), hrepc _ _ h2⟩,
        h2 ▸ h1.trans hSQ⟩
      have h4 : rep x ∈ T ∩ P := e ▸ mem_inter.mpr ⟨h1 (hrep x), h3⟩
      exact (h2 ▸ hmin _ T (mem_filter.mp hT).1 (mem_inter.mp h4).1) (hkV x)
    intro S hS T hT e
    exact (sub S T (mem_coe.mp hS) (mem_coe.mp hT) e).antisymm
      (sub T S (mem_coe.mp hT) (mem_coe.mp hS) e.symm)
  have cin (k : α) (hk : k ∈ P) :
      (G.filter (k ∈ ·)).card = (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card := by
    rw [filter_image, card_image_of_injOn (inj.mono fun _ h => mem_coe.mpr (mem_filter.mp (mem_coe.mp h)).1), filter_filter]
    simp [hk]
  have cout (k : α) (hk : k ∈ P) :
      (G.filter (k ∉ ·)).card = (D.filter (fun T => T ⊆ Q ∧ k ∉ T)).card := by
    rw [filter_image, card_image_of_injOn (inj.mono fun _ h => mem_coe.mpr (mem_filter.mp (mem_coe.mp h)).1), filter_filter]
    simp [hk]
  have g1 : ∀ T ∈ G, T ⊆ P := fun T hT => by
      obtain ⟨S, _, rfl⟩ := mem_image.mp hT
      exact inter_subset_right
  have g2 : ∅ ∈ G := mem_image.mpr ⟨∅, mem_filter.mpr ⟨h0, empty_subset _⟩, empty_inter _⟩
  have g3 : ∀ S ∈ G, ∀ T ∈ G, S ∩ T ∈ G := by
      intro S hS T hT
      obtain ⟨S, hS', rfl⟩ := mem_image.mp hS
      obtain ⟨T, hT', rfl⟩ := mem_image.mp hT
      obtain ⟨a, b⟩ := mem_filter.mp hS'
      refine mem_image.mpr ⟨S ∩ T, mem_filter.mpr ⟨hD S a T (mem_filter.mp hT').1,
        inter_subset_left.trans b⟩, ?_⟩
      ext x
      simp only [mem_inter]
      tauto
  have g4 : ∀ k ∈ P, {k} ∈ G := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
      refine mem_image.mpr ⟨V k, mem_filter.mpr ⟨hVD k, hk2⟩, ?_⟩
      ext x
      simp only [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hx, hxP⟩
        have h1 := hrepc _ _ (hsame _ _ hx)
        rwa [(mem_filter.mp (mem_filter.mp hxP).1).2, (mem_filter.mp hk1).2] at h1
      · rintro rfl
        exact ⟨hkV _, hk⟩
  have main : ∑ k ∈ P, (G.filter (k ∈ ·)).card ≤ ∑ k ∈ P, (G.filter (k ∉ ·)).card := by
    by_cases h5 : P.card ≤ 5
    · exact five_points P G h5 g1 g2 g3 (Or.inl g4)
    have hPc := card_le_card hPQ
    have hP : P = Q := eq_of_subset_of_card_le hPQ (by omega)
    have hGE (T : Finset α) : T ∈ G ↔ T ∈ D ∧ T ⊆ Q := by
      constructor
      · intro hT
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
        obtain ⟨a, b⟩ := mem_filter.mp hS
        have e : S ∩ P = S := by rw [hP]; exact inter_eq_left.mpr b
        exact ⟨by simpa only [e] using a, by simpa only [e] using b⟩
      · rintro ⟨a, b⟩
        exact mem_image.mpr ⟨T, mem_filter.mpr ⟨a, b⟩, by rw [hP]; exact inter_eq_left.mpr b⟩
    refine count P G g1 (six P G (by omega) g1 g2 g3 (Or.inl ⟨g4, ?_⟩))
    by_cases hQD : Q ∈ D
    · refine Or.inl ?_
      have h1 := hbad (by omega) (fun k hk => ((hGE _).mp (g4 k (hP ▸ hk))).1) hQD
      rw [hP]
      refine le_trans (card_le_card fun k hk => ?_) h1
      obtain ⟨a, b⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨a, ((hGE _).mp b).1⟩
    · exact Or.inr fun h => hQD (hP ▸ ((hGE _).mp h).1)
  rw [sum_congr rfl cin, sum_congr rfl cout] at main
  calc ∑ k ∈ Q.filter (fun k => rep k = k), (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card
      = ∑ k ∈ P, (D.filter (fun T => T ⊆ Q ∧ k ∈ T)).card := by
        symm
        refine sum_subset (filter_subset _ _) fun k hk hkP => ?_
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro T hT ⟨hTQ, hkT⟩
        exact hkP (mem_filter.mpr ⟨hk, (hmin k T hT hkT).trans hTQ⟩)
    _ ≤ _ := main
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

/-- Local averages over a set `R` of points give one good point. -/

private theorem average {n m : ℕ} (F : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ)
    (hc : ∀ B, 0 ≤ c B) (R : Finset (Fin n)) (hR : R.Nonempty)
    (h : ∀ B : Finset (Fin n), B.card = m →
      ∑ k ∈ Bᶜ.filter (· ∈ R), ((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∈ T)).card ≤
        ∑ k ∈ Bᶜ.filter (· ∈ R), ((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∉ T)).card) :
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  simp only [sum_out, sum_in]
  refine Exists.imp (fun _ h => h.2) (exists_le_of_sum_le hR ?_)
  rw [sum_comm, sum_comm (s := R)]
  refine sum_le_sum fun B hB => ?_
  have e : R.filter (· ∈ Bᶜ) = Bᶜ.filter (· ∈ R) := by
    ext x
    simp only [mem_filter]
    tauto
  rw [← sum_filter, ← sum_filter, ← sum_mul, ← sum_mul, e]
  refine mul_le_mul_of_nonneg_right ?_ (hc B)
  exact_mod_cast h B (mem_powersetCard.mp hB).2

end Atoms

open Finset

/-- Degree two in codimension six: eight points, a member with three points, and a least complement
through some point which is not an atom. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    m = 2 → n = 8 → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, 3 ≤ A.card ∧ m ≤ A.card) → (∀ i, 0 < x i) →
    (∃ C : Finset (Fin n), C ∉ F ∧ m + 2 * Cᶜ.card < n) →
    (∀ k : Fin n, ∃ A ∈ F, k ∉ A ∧
      (m + 3 ≤ A.card ∨ A.card = m + 2 ∧ ∀ B ∈ F, A ⊂ B → B = univ)) →
    (∀ k : Fin n, ∃ S ⊆ F, (∀ A ∈ S, k ∉ A) ∧
      (F.filter fun C => k ∈ C ∧ ∃ A ∈ S, A ⊆ C).card < S.card) →
    (∀ a b : Fin n, a ≠ b → ∃ A ∈ F, insert a (insert b A) ∉ F) →
    (∃ A ∈ F, A.card ≤ m + 1) →
    (∃ k : Fin n, ∃ A ∈ F, k ∉ A ∧ (∀ C ∈ F, k ∉ C → C ⊆ A) ∧ ∃ B ∈ F, A ⊂ B ∧ B ≠ univ) →
    (∀ p : Fin n → MvPolynomial (Fin n) ℝ, (∀ k d, 0 ≤ (p k).coeff d) → (∃ k, p k ≠ 0) →
      ∃ d, (∑ k, p k *
        ((∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, MvPolynomial.X i) -
          ∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, MvPolynomial.X i)).coeff d
            < 0) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

/-- Degree at least three in codimension six, when each point is in an atom: a member `B` of size
`m`, all one-point deletions of the top outside `B`, and `insert k B` for at least four `k`. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    3 ≤ m → n = m + 6 → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, 3 ≤ A.card ∧ m ≤ A.card) → (∀ i, 0 < x i) →
    (∃ C : Finset (Fin n), C ∉ F ∧ m + 2 * Cᶜ.card < n) →
    (∀ k : Fin n, ∃ A ∈ F, k ∉ A ∧
      (m + 3 ≤ A.card ∨ A.card = m + 2 ∧ ∀ B ∈ F, A ⊂ B → B = univ)) →
    (∀ k : Fin n, ∃ S ⊆ F, (∀ A ∈ S, k ∉ A) ∧
      (F.filter fun C => k ∈ C ∧ ∃ A ∈ S, A ⊆ C).card < S.card) →
    (∀ a b : Fin n, a ≠ b → ∃ A ∈ F, insert a (insert b A) ∉ F) →
    (∃ B ∈ F, B.card = m ∧ (∀ k ∉ B, {k}ᶜ ∈ F) ∧
      4 ≤ (Bᶜ.filter fun k => insert k B ∈ F).card) →
    ¬ (∃ k : Fin n, ∃ A ∈ F, k ∉ A ∧ (∀ C ∈ F, k ∉ C → C ⊆ A) ∧ ∃ B ∈ F, A ⊂ B ∧ B ≠ univ) →
    (∀ p : Fin n → MvPolynomial (Fin n) ℝ, (∀ k d, 0 ≤ (p k).coeff d) → (∃ k, p k ≠ 0) →
      ∃ d, (∑ k, p k *
        ((∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, MvPolynomial.X i) -
          ∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, MvPolynomial.X i)).coeff d
            < 0) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

/-- Degree at least three in codimension six, when the least complement through some point is not
an atom, and some member has at most `m + 1` points. -/
def H3 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    3 ≤ m → n = m + 6 → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, 3 ≤ A.card ∧ m ≤ A.card) → (∀ i, 0 < x i) →
    (∃ C : Finset (Fin n), C ∉ F ∧ m + 2 * Cᶜ.card < n) →
    (∀ k : Fin n, ∃ A ∈ F, k ∉ A ∧
      (m + 3 ≤ A.card ∨ A.card = m + 2 ∧ ∀ B ∈ F, A ⊂ B → B = univ)) →
    (∀ k : Fin n, ∃ S ⊆ F, (∀ A ∈ S, k ∉ A) ∧
      (F.filter fun C => k ∈ C ∧ ∃ A ∈ S, A ⊆ C).card < S.card) →
    (∀ a b : Fin n, a ≠ b → ∃ A ∈ F, insert a (insert b A) ∉ F) →
    (∃ A ∈ F, A.card ≤ m + 1) →
    (∃ k : Fin n, ∃ A ∈ F, k ∉ A ∧ (∀ C ∈ F, k ∉ C → C ⊆ A) ∧ ∃ B ∈ F, A ⊂ B ∧ B ≠ univ) →
    (∀ p : Fin n → MvPolynomial (Fin n) ℝ, (∀ k d, 0 ≤ (p k).coeff d) → (∃ k, p k ≠ 0) →
      ∃ d, (∑ k, p k *
        ((∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, MvPolynomial.X i) -
          ∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, MvPolynomial.X i)).coeff d
            < 0) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

/-- Codimension at least seven, in the same normal form. This contains the general problem. -/
def H4 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    0 < m → m + 7 ≤ n → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, 3 ≤ A.card ∧ m ≤ A.card) → (∀ i, 0 < x i) →
    (∃ C : Finset (Fin n), C ∉ F ∧ m + 2 * Cᶜ.card < n) →
    (∀ k : Fin n, ∃ A ∈ F, k ∉ A ∧
      (m + 3 ≤ A.card ∨ A.card = m + 2 ∧ ∀ B ∈ F, A ⊂ B → B = univ)) →
    (∀ k : Fin n, ∃ S ⊆ F, (∀ A ∈ S, k ∉ A) ∧
      (F.filter fun C => k ∈ C ∧ ∃ A ∈ S, A ⊆ C).card < S.card) →
    (∀ a b : Fin n, a ≠ b → ∃ A ∈ F, insert a (insert b A) ∉ F) →
    (∀ p : Fin n → MvPolynomial (Fin n) ℝ, (∀ k d, 0 ≤ (p k).coeff d) → (∃ k, p k ≠ 0) →
      ∃ d, (∑ k, p k *
        ((∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, MvPolynomial.X i) -
          ∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, MvPolynomial.X i)).coeff d
            < 0) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_514705_R1_H2_R2_H2_R1.H2 := by
  classical
  intro h₁ h₂ h₃ h₄ n m F y hm hn hU hF hsize' hy hmiss' hpoint hpair
  -- Real weights.
  let x : Fin n → ℝ := fun i => (y i : ℝ)
  have hx : ∀ i, 0 < x i := fun i => Nat.cast_pos.mpr (hy i)
  suffices hgoal : ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i by
    obtain ⟨k, hk⟩ := hgoal
    refine ⟨k, ?_⟩
    simp only [x] at hk
    exact_mod_cast hk
  clear_value x
  have hc (B : Finset (Fin n)) : 0 ≤ ∏ i ∈ B, x i := prod_nonneg fun i _ => (hx i).le
  by_contra hbad
  have hbad' := not_exists.mp hbad
  have hmiss (k : Fin n) : ∃ A ∈ F, k ∉ A := by
    obtain ⟨A, hA, hk, _⟩ := hmiss' k
    exact ⟨A, hA, hk⟩
  have hsize : ∀ A ∈ F, 3 ≤ A.card ∧ m ≤ A.card := by
    refine fun A hA => ⟨?_, hsize' A hA⟩
    by_contra hlt
    have hpos : A.card ≠ 0 := by have := hsize' A hA; omega
    rcases (show A.card = 1 ∨ A.card = 2 by omega) with h | h
    · obtain ⟨a, rfl⟩ := card_eq_one.mp h
      obtain ⟨C, hC, hCn⟩ := hpoint a
      exact hCn (by simpa using hF _ hA C hC)
    · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h
      obtain ⟨C, hC, hCn⟩ := hpair a b hab
      exact hCn (by simpa using hF _ hA C hC)
  have hhall := fun k => Level.hall F (fun B => ∏ i ∈ B, x i) hc k (hbad' k)
  have hlevel := Level.level F (fun B => ∏ i ∈ B, x i) hc hU hF hmiss hbad'
  have hhole : ∃ C : Finset (Fin n), C ∉ F ∧ m + 2 * Cᶜ.card < n := by
    by_contra hno
    push Not at hno
    have htotal := Reflect.top_layers_excess_nonneg F (U := univ) (fun A _ => subset_univ A) m
      ((n - (m + 1)) / 2) (by rw [card_univ, Fintype.card_fin]; omega)
      (fun C _ h => by
        by_contra hCF
        have := hno C hCF
        rw [← compl_eq_univ_sdiff] at h
        omega) (fun B => ∏ i ∈ B, x i) hc
    obtain ⟨k, _, hk⟩ := exists_le_of_sum_le ⟨(⟨0, by omega⟩ : Fin n), mem_univ _⟩ htotal
    exact hbad ⟨k, hk⟩
  have hcert : ∀ p : Fin n → MvPolynomial (Fin n) ℝ, (∀ k d, 0 ≤ (p k).coeff d) →
      (∃ k, p k ≠ 0) → ∃ d, (∑ k, p k *
        ((∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, MvPolynomial.X i) -
          ∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, MvPolynomial.X i)).coeff d
            < 0 := by
    intro p hp hne
    by_contra! h
    exact hbad (Cert.good_of_cert F hx p hp hne h)
  apply hbad
  clear hbad hbad' hmiss' hpoint hsize' hy
  by_cases h6 : n = m + 6
  swap
  · exact h₄ n m F x hm (by omega) hU hF hsize hx hhole hlevel hhall hpair hcert
  subst h6
  by_cases hsmall : ∃ A ∈ F, A.card ≤ m + 1
  swap
  · refine Low.low F _ hc rfl hU hF (fun A hA => ?_) hmiss
    by_contra h
    exact hsmall ⟨A, hA, by omega⟩
  by_cases hna : ∃ k : Fin (m + 6), ∃ A ∈ F, k ∉ A ∧ (∀ C ∈ F, k ∉ C → C ⊆ A) ∧
      ∃ B ∈ F, A ⊂ B ∧ B ≠ univ
  · have hm1 : m ≠ 1 := by
      rintro rfl
      obtain ⟨A, hA, h⟩ := hsmall
      have := (hsize A hA).1
      omega
    by_cases hm2 : m = 2
    · subst hm2
      exact h₁ _ 2 F x rfl rfl hU hF hsize hx hhole hlevel hhall hpair hsmall hna hcert
    exact h₃ _ m F x (by omega) rfl hU hF hsize hx hhole hlevel hhall hpair hsmall hna hcert
  by_cases hcube : ∃ B ∈ F, B.card = m ∧ (∀ k ∉ B, {k}ᶜ ∈ F) ∧
      4 ≤ (Bᶜ.filter fun k => insert k B ∈ F).card
  · refine h₂ _ m F x ?_ rfl hU hF hsize hx hhole hlevel hhall hpair hcube hna hcert
    obtain ⟨B, hB, h, _⟩ := hcube
    have := (hsize B hB).1
    omega
  have hcc (A : Finset (Fin (m + 6))) : Aᶜ.card + A.card = m + 6 := by
    have := card_compl_add_card A
    rwa [Fintype.card_fin] at this
  have h0 : ∅ ∈ F.image compl := mem_image.mpr ⟨univ, hU, compl_univ⟩
  have hD : ∀ S ∈ F.image compl, ∀ T ∈ F.image compl, S ∩ T ∈ F.image compl := by
    intro S hS T hT
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hT
    exact mem_image.mpr ⟨A ∪ C, hF A hA C hC, compl_union A C⟩
  have memD (T : Finset (Fin (m + 6))) : T ∈ F.image compl ↔ Tᶜ ∈ F := by
    constructor
    · intro hT
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hT
      rwa [compl_compl]
    · exact fun hT => mem_image.mpr ⟨Tᶜ, hT, compl_compl T⟩
  -- Each point is in an atom.
  have top (k : Fin (m + 6)) : ∃ V ∈ F, k ∉ V ∧ ∀ A ∈ F, k ∉ A → A ⊆ V := by
    obtain ⟨A, hA, hkA, _⟩ := hlevel k
    obtain ⟨V, hV, hmax⟩ := (F.filter (k ∉ ·)).exists_max_image card
      ⟨A, mem_filter.mpr ⟨hA, hkA⟩⟩
    obtain ⟨hVF, hkV⟩ := mem_filter.mp hV
    refine ⟨V, hVF, hkV, fun B hB hkB => ?_⟩
    have h := eq_of_subset_of_card_le (subset_union_right (s₁ := B) (s₂ := V))
      (hmax (B ∪ V) (mem_filter.mpr ⟨hF B hB V hVF, by simp [hkB, hkV]⟩))
    exact h.symm ▸ subset_union_left
  have atom (k : Fin (m + 6)) : ∃ V ∈ F.image compl, k ∈ V ∧
      ∀ T ∈ F.image compl, T ⊆ V → T.Nonempty → T = V := by
    obtain ⟨A, hA, hkA, hmax⟩ := top k
    refine ⟨Aᶜ, mem_image_of_mem _ hA, mem_compl.mpr hkA, fun T hT hTA hTne => ?_⟩
    by_contra hne'
    have hT' := (memD T).mp hT
    have h1 : A ⊂ Tᶜ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun e => hne' (by rw [e, compl_compl])⟩
      have := compl_subset_compl.mpr hTA
      rwa [compl_compl] at this
    exact hna ⟨k, A, hA, hkA, hmax, Tᶜ, hT', h1, fun e =>
      hTne.ne_empty (by rw [← compl_compl T, e, compl_univ])⟩
  choose V hVD hkV hVatom using atom
  have hmin (k : Fin (m + 6)) (T) (hT : T ∈ F.image compl) (hkT : k ∈ T) : V k ⊆ T := by
    have h := hVatom k (V k ∩ T) (hD _ (hVD k) T hT) inter_subset_left
      ⟨k, mem_inter.mpr ⟨hkV k, hkT⟩⟩
    exact h ▸ inter_subset_right
  have hsame (j k : Fin (m + 6)) (hj : j ∈ V k) : V j = V k :=
    hVatom k (V j) (hVD j) (hmin j _ (hVD k) hj) ⟨j, hkV j⟩
  let rep : Fin (m + 6) → Fin (m + 6) := fun k => (V k).min' ⟨k, hkV k⟩
  have hrep (k : Fin (m + 6)) : rep k ∈ V k := min'_mem _ _
  have hrepc (j k : Fin (m + 6)) (h : V j = V k) : rep j = rep k := by
    simp only [rep, h]
  refine Atoms.average F _ hc (univ.filter fun k => rep k = k)
    ⟨rep 0, mem_filter.mpr ⟨mem_univ _, hrepc _ _ (hsame _ _ (hrep 0))⟩⟩ fun B hB => ?_
  have hBc := hcc B
  have r := Atoms.atoms_six (F.image compl) h0 hD V hVD hkV hmin hsame rep hrep hrepc Bᶜ (by omega)
    fun _ h1 h2 => by
      by_contra h3
      refine hcube ⟨B, by simpa using (memD _).mp h2, hB, fun k hk =>
        (memD _).mp (h1 k (mem_compl.mpr hk)), ?_⟩
      refine le_trans (Nat.lt_of_not_le h3) (card_le_card fun k hk => ?_)
      obtain ⟨a, b⟩ := mem_filter.mp hk
      refine mem_filter.mpr ⟨a, ?_⟩
      have := (memD _).mp b
      rwa [compl_erase, compl_compl] at this
  simpa only [mem_filter, mem_univ, true_and] using r

end OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1
