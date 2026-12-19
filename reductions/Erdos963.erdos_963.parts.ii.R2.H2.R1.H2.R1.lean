import OMAReductions.R_Erdos963_erdos_963_parts_ii_R2_H2_R1
import Mathlib

/-!
Reduce the sharp signed integer bound to its positive form. A collection
of `2^(k+1)` distinct labels has at least `2^k` distinct positive absolute
values. Choosing one original label for each member of a dissociated
positive subcollection preserves dissociation. Toggling membership at
every chosen negative label changes all subset sums by the same constant.

The positive bound and the special ratio `4/3` are discussed at
https://erdosproblems.ai/wiki/research/sharp_dissociated_subset/proof_sketch.
-/

namespace OMA.R_Erdos963_erdos_963_parts_ii_R2_H2_R1_H2_R1

open scoped BigOperators symmDiff

private theorem label_card {I : Type} [Fintype I] (encode : I ↪ ℤ) (P : Finset ℕ)
    (hP : ∀ i : I, encode i ≠ 0 → (encode i).natAbs ∈ P) :
    Fintype.card I ≤ 2 * P.card + 1 := by
  let code (i : I) : Option (P × Bool) :=
    if hi : encode i = 0 then none else
      some (⟨(encode i).natAbs, hP i hi⟩, decide (encode i < 0))
  have hinj : Function.Injective code := by
    intro i j h
    by_cases hi : encode i = 0 <;> by_cases hj : encode j = 0
    · exact encode.injective (hi.trans hj.symm)
    · simp [code, hi, hj] at h
    · simp [code, hi, hj] at h
    · have hmag : (encode i).natAbs = (encode j).natAbs := by
        simpa [code, hi, hj] using congrArg (Option.map (fun p : P × Bool => p.1.val)) h
      have hsign : decide (encode i < 0) = decide (encode j < 0) := by
        simpa [code, hi, hj] using congrArg (Option.map Prod.snd) h
      have hneg : encode i < 0 ↔ encode j < 0 := by
        constructor <;> intro ha
        · exact of_decide_eq_true (hsign.symm.trans (decide_eq_true ha))
        · exact of_decide_eq_true (hsign.trans (decide_eq_true ha))
      rcases Int.natAbs_eq_natAbs_iff.mp hmag with he | he
      · exact encode.injective he
      · exfalso
        by_cases hn : encode i < 0
        · have hjn := hneg.mp hn
          omega
        · have hjn := mt hneg.mpr hn
          omega
  have hcount := Fintype.card_le_of_injective code hinj
  simpa only [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
    Nat.mul_comm P.card 2] using hcount

private theorem signed_sum_shift {I : Type} [DecidableEq I] (encode : I → ℤ)
    (S U : Finset I) (hU : U ⊆ S) :
    let N := S.filter fun i => encode i < 0
    (∑ i ∈ U ∆ N, |encode i|) = (∑ i ∈ U, encode i) + ∑ i ∈ N, |encode i| := by
  let N := S.filter fun i => encode i < 0
  change (∑ i ∈ U ∆ N, |encode i|) = (∑ i ∈ U, encode i) + ∑ i ∈ N, |encode i|
  have hpos : (∑ i ∈ U \ N, |encode i|) = ∑ i ∈ U \ N, encode i := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hiU, hiN⟩ := Finset.mem_sdiff.mp hi
    exact abs_eq_self.mpr <| not_lt.mp <| fun h => hiN (Finset.mem_filter.mpr ⟨hU hiU, h⟩)
  have hneg : (∑ i ∈ U ∩ N, |encode i|) = -(∑ i ∈ U ∩ N, encode i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact abs_of_neg (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
  have hsumU := Finset.sum_inter_add_sum_sdiff U N encode
  have hsumN := Finset.sum_inter_add_sum_sdiff N U (fun i => |encode i|)
  rw [Finset.inter_comm N U] at hsumN
  rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff]
  omega

private theorem choose_signs {I : Type} [Fintype I] (encode : I ↪ ℤ) (B : Finset ℕ)
    (hB : ∀ b ∈ B, ∃ i : I, (encode i).natAbs = b)
    (hD : ∀ U V : Finset ℕ, U ⊆ B → V ⊆ B → (∑ i ∈ U, i) = (∑ i ∈ V, i) → U = V) :
    ∃ S : Finset I, S.card = B.card ∧
      ∀ U V : Finset I, U ⊆ S → V ⊆ S →
        (∑ i ∈ U, encode i) = (∑ i ∈ V, encode i) → U = V := by
  classical
  let lab (i : I) := (encode i).natAbs
  have hrep : ∀ b : B, ∃ i : I, lab i = b := fun b => hB b b.property
  choose rep hrepValue using hrep
  let emb : B ↪ I := ⟨rep, fun b c h => Subtype.ext ((hrepValue b).symm.trans
    ((congrArg lab h).trans (hrepValue c)))⟩
  have hval (b : B) : lab (emb b) = b := hrepValue b
  let S := B.attach.map emb
  have habs : Set.InjOn lab (S : Set I) := by
    intro i hi j hj h
    change i ∈ B.attach.map emb at hi
    change j ∈ B.attach.map emb at hj
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hj
    exact congrArg emb (Subtype.ext ((hval b).symm.trans (h.trans (hval c))))
  have hcover (C : Finset I) (hC : C ⊆ S) : C.image lab ⊆ B := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp (hC hi)
    simpa only [hval] using c.property
  have hsum (C : Finset I) (hC : C ⊆ S) : (∑ b ∈ C.image lab, b) = ∑ i ∈ C, lab i :=
    Finset.sum_image fun _ hi _ hj e => habs (hC hi) (hC hj) e
  refine ⟨S, by simp [S], ?_⟩
  intro U V hU hV hEq
  let N := S.filter fun i => encode i < 0
  have hsub (C : Finset I) (hC : C ⊆ S) : C ∆ N ⊆ S := by
    intro i hi
    rcases Finset.mem_symmDiff.mp hi with h | h
    · exact hC h.1
    · exact (Finset.mem_filter.mp h.1).1
  have hU' := hsub U hU
  have hV' := hsub V hV
  have hUA : (∑ i ∈ U ∆ N, |encode i|) = (∑ i ∈ U, encode i) + ∑ i ∈ N, |encode i| :=
    signed_sum_shift encode S U hU
  have hVA : (∑ i ∈ V ∆ N, |encode i|) = (∑ i ∈ V, encode i) + ∑ i ∈ N, |encode i| :=
    signed_sum_shift encode S V hV
  have hCast : (∑ i ∈ U ∆ N, (lab i : ℤ)) = ∑ i ∈ V ∆ N, (lab i : ℤ) := by
    simp only [lab, Int.natCast_natAbs]
    omega
  have hAbs : (∑ i ∈ U ∆ N, lab i) = ∑ i ∈ V ∆ N, lab i := by exact_mod_cast hCast
  have hImage : (U ∆ N).image lab = (V ∆ N).image lab :=
    hD _ _ (hcover _ hU') (hcover _ hV')
      ((hsum _ hU').trans (hAbs.trans (hsum _ hV').symm))
  exact (symmDiff_left_injective N) ((Finset.image_injOn_powerset_of_injOn habs)
    (Finset.mem_powerset.mpr hU') (Finset.mem_powerset.mpr hV') hImage)

/-- Positive labels within a factor of `4/3` satisfy the sharp positive bound. -/
def H1 : Prop :=
  ∀ (k : ℕ) (P : Finset ℕ), 0 ∉ P → 2 ^ k ≤ P.card →
    (∀ a ∈ P, ∀ b ∈ P, 3 * b ≤ 4 * a) →
    ∃ B ⊆ P, k + 1 ≤ B.card ∧
      ∀ U V : Finset ℕ, U ⊆ B → V ⊆ B → (∑ i ∈ U, i) = (∑ i ∈ V, i) → U = V

/-- The complementary case of positive labels spanning more than a factor of `4/3`. -/
def H2 : Prop :=
  ∀ (k : ℕ) (P : Finset ℕ), 0 ∉ P → 2 ^ k ≤ P.card →
    (∃ a ∈ P, ∃ b ∈ P, 4 * a < 3 * b) →
    ∃ B ⊆ P, k + 1 ≤ B.card ∧
      ∀ U V : Finset ℕ, U ⊆ B → V ⊆ B → (∑ i ∈ U, i) = (∑ i ∈ V, i) → U = V

theorem main : H1 → H2 → OMA.R_Erdos963_erdos_963_parts_ii_R2_H2_R1.H2 := by
  classical
  intro h1 h2 k I _ encode hcard
  cases k with
  | zero =>
    refine ⟨∅, Nat.zero_le _, ?_⟩
    intro U V hu hv _
    exact (Finset.subset_empty.mp hu).trans (Finset.subset_empty.mp hv).symm
  | succ k =>
    let P := (Finset.univ.image fun i : I => (encode i).natAbs).erase 0
    have hP (i : I) (hi : encode i ≠ 0) : (encode i).natAbs ∈ P :=
      Finset.mem_erase.mpr ⟨mt Int.natAbs_eq_zero.mp hi,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    have hsmall := label_card encode P hP
    have hPcard : 2 ^ k ≤ P.card := by
      rw [pow_succ] at hcard
      omega
    have hzero : 0 ∉ P := Finset.notMem_erase _ _
    have hex : ∃ B ⊆ P, k + 1 ≤ B.card ∧
        ∀ U V : Finset ℕ, U ⊆ B → V ⊆ B → (∑ i ∈ U, i) = (∑ i ∈ V, i) → U = V := by
      by_cases hratio : ∀ a ∈ P, ∀ b ∈ P, 3 * b ≤ 4 * a
      · exact h1 k P hzero hPcard hratio
      · push Not at hratio
        exact h2 k P hzero hPcard hratio
    obtain ⟨B, hBP, hlarge, hD⟩ := hex
    have hB (b : ℕ) (hb : b ∈ B) : ∃ i : I, (encode i).natAbs = b := by
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (hBP hb)).2
      exact ⟨i, he⟩
    obtain ⟨S, hS, hsep⟩ := choose_signs encode B hB hD
    exact ⟨S, hS.symm ▸ hlarge, hsep⟩

end OMA.R_Erdos963_erdos_963_parts_ii_R2_H2_R1_H2_R1
