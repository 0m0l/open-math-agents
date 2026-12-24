import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1

/-
# Doubled Czedli complement cap and universal missing-set threshold for union-closed families

We prove `OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1`.
1. **Missing-set power threshold**: Suppose `C` is a nonempty subset of `Fin m` with `C ∉ F`,
   `Finset.univ ∈ F`, `F` union-closed, and `2 ^ m ≤ F.card + 2 ^ C.card`. Since `univ ∈ F` and
   `C ∉ F`, pick `j ∉ C`. Let `U` be the union of all `A ∈ F` with `A ⊆ C`. Either no such `A`
   exists (so all `2 ^ C.card` subsets of `C` lie in `Fᶜ` and omit `j`), or `U ∈ F` by union
   closure, so `U ⊊ C` and some `k ∈ C \ U` gives `2 ^ (C.card - 1)` subsets of `C` containing `k`
   that all lie in `Fᶜ` and omit `j`. Either way `Fᶜ.card ≤ 2 ^ C.card ≤ 2 * #{B ∈ Fᶜ | j ∉ B}`,
   so `2 * #{B ∈ Fᶜ | j ∈ B} ≤ Fᶜ.card`, whence `F.card ≤ 2 * #{A ∈ F | j ∈ A}`.
2. **Doubled Czedli complement cap**: Suppose `2 ^ m ≤ F.card + 2 ^ (m / 2 + 1)`. If any `C ∉ F`
   has `C.card ≥ m / 2 + 1`, the first part applies immediately. Otherwise every `B ∈ Fᶜ` satisfies
   `2 * B.card ≤ m`, so double-counting incidences gives `m * F.card ≤ ∑ k, 2 * #{A ∈ F | k ∈ A}`,
   and averaging over `k : Fin m` produces an abundant coordinate.
-/

namespace OMA.UnionClosedCap

open Finset

private lemma biUnion_id_mem_of_union_closed {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    {S : Finset (Finset α)} (hSF : S ⊆ F) (hne : S.Nonempty) :
    S.biUnion id ∈ F := by
  induction S using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | insert A S hA ih =>
    have hAF : A ∈ F := hSF (Finset.mem_insert_self A S)
    have hSF' : S ⊆ F := fun B hB => hSF (Finset.mem_insert_of_mem hB)
    rw [Finset.biUnion_insert, id_eq]
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simpa using hAF
    · exact huc A hAF (S.biUnion id) (ih hSF' hSne)

private lemma card_powerset_filter_mem {α : Type*} [DecidableEq α]
    (C : Finset α) {k : α} (hk : k ∈ C) :
    2 * (C.powerset.filter (fun B => k ∈ B)).card = 2 ^ C.card := by
  have hbij : (C.powerset.filter (fun B => k ∈ B)).card = (C.erase k).powerset.card := by
    refine Finset.card_bij (fun B _ => B.erase k) ?_ ?_ ?_
    · intro B hB
      simp only [mem_filter, mem_powerset] at hB ⊢
      exact Finset.erase_subset_erase k hB.1
    · intro B1 hB1 B2 hB2 heq
      simp only [mem_filter, mem_powerset] at hB1 hB2
      rw [← Finset.insert_erase hB1.2, ← Finset.insert_erase hB2.2, heq]
    · intro B hB
      simp only [mem_powerset] at hB
      have hkB : k ∉ B := fun h => (Finset.mem_erase.mp (hB h)).1 rfl
      refine ⟨insert k B, ?_, Finset.erase_insert hkB⟩
      simp only [mem_filter, mem_powerset]
      refine ⟨Finset.insert_subset hk (hB.trans (Finset.erase_subset k C)),
        Finset.mem_insert_self k B⟩
  rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem hk]
  have hpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨k, hk⟩
  calc 2 * 2 ^ (C.card - 1) = 2 ^ (C.card - 1 + 1) := by rw [pow_succ, mul_comm]
    _ = 2 ^ C.card := by rw [Nat.sub_add_cancel hpos]

private lemma card_univ_filter_mem (m : ℕ) (j : Fin m) :
    2 * ((Finset.univ : Finset (Finset (Fin m))).filter (fun A => j ∈ A)).card = 2 ^ m := by
  have hpow : (Finset.univ : Finset (Finset (Fin m))) = (Finset.univ : Finset (Fin m)).powerset := by
    ext A; simp
  rw [hpow]
  simpa using card_powerset_filter_mem (Finset.univ : Finset (Fin m)) (Finset.mem_univ j)

private lemma abundant_of_missing_set {m : ℕ} {F : Finset (Finset (Fin m))}
    (huniv : Finset.univ ∈ F) (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    {C : Finset (Fin m)} (hCne : C.Nonempty) (hCnot : C ∉ F)
    (hcap : 2 ^ m ≤ F.card + 2 ^ C.card) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  have hCne_univ : C ≠ Finset.univ := fun h => hCnot (h ▸ huniv)
  have hj_ex : ∃ j : Fin m, j ∉ C := by
    by_contra hall
    push Not at hall
    apply hCne_univ
    ext x
    simp [hall x]
  obtain ⟨j, hjC⟩ := hj_ex
  let Fc : Finset (Finset (Fin m)) := Finset.univ \ F
  have hFc_card : F.card + Fc.card = 2 ^ m := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F)
    simpa [Fc, Nat.add_comm] using h1
  have hFc_le : Fc.card ≤ 2 ^ C.card := by omega
  have hnotj_ge : 2 ^ C.card ≤ 2 * (Fc.filter (fun B => j ∉ B)).card := by
    let S := F.filter (fun A => A ⊆ C)
    rcases S.eq_empty_or_nonempty with hSempty | hSne
    · have hsub : C.powerset ⊆ Fc.filter (fun B => j ∉ B) := by
        intro B hB
        have hBC : B ⊆ C := Finset.mem_powerset.mp hB
        have hBnotF : B ∉ F := by
          intro hBF
          have : B ∈ S := Finset.mem_filter.mpr ⟨hBF, hBC⟩
          rw [hSempty] at this
          exact Finset.notMem_empty B this
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ B, hBnotF⟩,
          fun hjB => hjC (hBC hjB)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_powerset] at hle
      omega
    · let U := S.biUnion id
      have hUF : U ∈ F := biUnion_id_mem_of_union_closed huc (Finset.filter_subset _ F) hSne
      have hUC : U ⊆ C := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨A, hAS, hxA⟩
        exact (Finset.mem_filter.mp hAS).2 hxA
      have hUneC : U ≠ C := fun h => hCnot (h ▸ hUF)
      have hk_ex : ∃ k ∈ C, k ∉ U := by
        by_contra hall
        push Not at hall
        exact hUneC (Finset.Subset.antisymm hUC hall)
      obtain ⟨k, hkC, hkU⟩ := hk_ex
      have hsub : C.powerset.filter (fun B => k ∈ B) ⊆ Fc.filter (fun B => j ∉ B) := by
        intro B hB
        rcases Finset.mem_filter.mp hB with ⟨hBCp, hkB⟩
        have hBC : B ⊆ C := Finset.mem_powerset.mp hBCp
        have hBnotF : B ∉ F := by
          intro hBF
          have hBS : B ∈ S := Finset.mem_filter.mpr ⟨hBF, hBC⟩
          exact hkU (Finset.mem_biUnion.mpr ⟨B, hBS, hkB⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ B, hBnotF⟩,
          fun hjB => hjC (hBC hjB)⟩
      have hle := Finset.card_le_card hsub
      have hpow := card_powerset_filter_mem C hkC
      omega
  have hFc_split : (Fc.filter (fun B => j ∈ B)).card + (Fc.filter (fun B => j ∉ B)).card =
      Fc.card := Finset.card_filter_add_card_filter_not (fun B => j ∈ B)
  have hmem_split : (F.filter (fun A => j ∈ A)).card + (Fc.filter (fun B => j ∈ B)).card =
      ((Finset.univ : Finset (Finset (Fin m))).filter (fun A => j ∈ A)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext A
      simp only [Fc, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hA2).1).2 (Finset.mem_filter.mp hA1).1
  have huniv_j := card_univ_filter_mem m j
  refine ⟨j, ?_⟩
  omega

theorem main_proof : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro m F hm huniv huc hdisj
  rcases hdisj with hcap | ⟨C, hCne, hCnot, hCcap⟩
  · by_cases hex : ∃ C : Finset (Fin m), C ∉ F ∧ m / 2 + 1 ≤ C.card
    · obtain ⟨C, hCnot, hCcard⟩ := hex
      have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
      have hpow : 2 ^ (m / 2 + 1) ≤ 2 ^ C.card := Nat.pow_le_pow_right (by omega) hCcard
      exact abundant_of_missing_set huniv huc hCne hCnot (by omega)
    · push Not at hex
      let Fc : Finset (Finset (Fin m)) := Finset.univ \ F
      have hFc_card : F.card + Fc.card = 2 ^ m := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F)
        simpa [Fc, Nat.add_comm] using h1
      have hFc_sum : ∑ B ∈ Fc, 2 * B.card ≤ m * Fc.card := by
        calc ∑ B ∈ Fc, 2 * B.card ≤ ∑ _B ∈ Fc, m := by
              refine Finset.sum_le_sum fun B hB => ?_
              have hBnot : B ∉ F := (Finset.mem_sdiff.mp hB).2
              have hlt := hex B hBnot
              omega
          _ = m * Fc.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hall_sum : ∑ A : Finset (Fin m), 2 * A.card = m * 2 ^ m := by
        calc ∑ A : Finset (Fin m), 2 * A.card
            = 2 * ∑ A : Finset (Fin m), ∑ k : Fin m, if k ∈ A then 1 else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun A _ => ?_
              simp [Finset.sum_boole]
          _ = ∑ k : Fin m, 2 * ((Finset.univ : Finset (Finset (Fin m))).filter (fun A => k ∈ A)).card := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp
          _ = ∑ _k : Fin m, 2 ^ m := Finset.sum_congr rfl fun k _ => card_univ_filter_mem m k
          _ = m * 2 ^ m := by simp
      have hsplit_sum : (∑ A ∈ F, 2 * A.card) + (∑ B ∈ Fc, 2 * B.card) =
          ∑ A : Finset (Fin m), 2 * A.card := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff)]
        congr 1
        exact Finset.union_sdiff_of_subset (Finset.subset_univ F)
      have hF_sum : m * F.card ≤ ∑ k : Fin m, 2 * (F.filter (k ∈ ·)).card := by
        have hswap : ∑ k : Fin m, 2 * (F.filter (k ∈ ·)).card = ∑ A ∈ F, 2 * A.card := by
          calc ∑ k : Fin m, 2 * (F.filter (k ∈ ·)).card
              = 2 * ∑ k : Fin m, ∑ A ∈ F, if k ∈ A then 1 else 0 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp
            _ = 2 * ∑ A ∈ F, ∑ k : Fin m, if k ∈ A then 1 else 0 := by rw [Finset.sum_comm]
            _ = ∑ A ∈ F, 2 * A.card := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun A _ => ?_
                simp [Finset.sum_boole]
        rw [hswap]
        have hmul : m * F.card + m * Fc.card = m * 2 ^ m := by
          rw [← Nat.mul_add, hFc_card]
        omega
      by_contra hno
      push Not at hno
      have hlt_sum : ∑ k : Fin m, 2 * (F.filter (k ∈ ·)).card < ∑ _k : Fin m, F.card :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          fun k _ => hno k
      have hconst : ∑ _k : Fin m, F.card = m * F.card := by simp
      omega
  · exact abundant_of_missing_set huniv huc hCne hCnot hCcap

end OMA.UnionClosedCap

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 :=
  OMA.UnionClosedCap.main_proof
