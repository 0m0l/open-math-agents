import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Doubled Czedli exponential cube-complement cap and universal missing-set power threshold for
union-closed families containing the ground set
(mo-514705.R1.H2.R2.H1.R1.H2.R1.H4.R1.H1).

* If C is a nonempty set missing from a union-closed family F with univ in F, then C omits at
  least one coordinate i. Among the i-avoiding members of F, those not contained in C inject into
  (univ.erase i).powerset \ C.powerset of size 2 ^ (n - 1) - 2 ^ C.card, while those contained in C
  have join strictly inside C and hence number at most 2 ^ (C.card - 1). Whenever i is not abundant,
  F.card < 2 * (F.filter (i notin .)).card <= 2 ^ n - 2 ^ C.card.
* Averaging over the complementary family G = univ.powerset \ F when no coordinate is abundant
  forces a missing set Y0 not in F of cardinality at least n / 2 + 1, yielding
  F.card + 2 ^ (n / 2 + 1) < 2 ^ n.
-/

namespace OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H1

open Finset

private lemma pow2_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [Nat.pow_succ]
    omega

private lemma biUnion_mem {α : Type*} [DecidableEq α] {F B : Finset (Finset α)}
    (huc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F) (hsub : B ⊆ F) (hne : B.Nonempty) :
    B.biUnion id ∈ F := by
  classical
  induction B using Finset.induction_on with
  | empty => simp at hne
  | @insert X B _ ih =>
    have hXF : X ∈ F := hsub (mem_insert_self X B)
    by_cases hBne : B.Nonempty
    · rw [biUnion_insert]
      exact huc X hXF (B.biUnion id) (ih (fun Y hY => hsub (mem_insert_of_mem hY)) hBne)
    · rw [not_nonempty_iff_eq_empty.mp hBne]
      simpa using hXF

private lemma powerset_half {n : ℕ} (i : Fin n) :
    2 * (((univ : Finset (Fin n)).powerset).filter (i ∈ ·)).card = 2 ^ n := by
  classical
  let P : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powerset
  have hPcard : P.card = 2 ^ n := by
    dsimp [P]
    rw [card_powerset, card_univ, Fintype.card_fin]
  have hpart := card_filter_add_card_filter_not (s := P) (p := (i ∈ ·))
  have hle1 : (P.filter (i ∉ ·)).card ≤ (P.filter (i ∈ ·)).card := by
    apply card_le_card_of_injOn (insert i)
    · intro X hX
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), mem_insert_self i X⟩)
    · intro X hX Y hY heq
      have hx : i ∉ X := (mem_filter.mp (mem_coe.mp hX)).2
      have hy : i ∉ Y := (mem_filter.mp (mem_coe.mp hY)).2
      have h1 : (insert i X).erase i = X := erase_insert hx
      have h2 : (insert i Y).erase i = Y := erase_insert hy
      rw [← h1, ← h2, heq]
  have hle2 : (P.filter (i ∈ ·)).card ≤ (P.filter (i ∉ ·)).card := by
    apply card_le_card_of_injOn (fun X => X.erase i)
    · intro X _
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), notMem_erase i X⟩)
    · intro X hX Y hY heq
      have hx : i ∈ X := (mem_filter.mp (mem_coe.mp hX)).2
      have hy : i ∈ Y := (mem_filter.mp (mem_coe.mp hY)).2
      have h1 : insert i (X.erase i) = X := insert_erase hx
      have h2 : insert i (Y.erase i) = Y := insert_erase hy
      dsimp only at heq
      rw [← h1, ← h2, heq]
  change 2 * (P.filter (i ∈ ·)).card = 2 ^ n
  omega

private lemma incidence_sum {n : ℕ} (G : Finset (Finset (Fin n))) :
    (∑ i : Fin n, (G.filter (i ∈ ·)).card) = ∑ Y ∈ G, Y.card := by
  calc
    _ = ∑ i : Fin n, ∑ Y ∈ G, if i ∈ Y then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp
    _ = ∑ Y ∈ G, ∑ i : Fin n, if i ∈ Y then 1 else 0 := sum_comm
    _ = ∑ Y ∈ G, Y.card := by
      apply sum_congr rfl
      intro Y _
      have h : (univ : Finset (Fin n)).filter (· ∈ Y) = Y := by ext; simp
      rw [← sum_filter, h]
      simp

private lemma missing_set_strict_bound {n : ℕ} (F : Finset (Finset (Fin n)))
    (_hn10 : 10 ≤ n) (huniv : (univ : Finset (Fin n)) ∈ F)
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hstrict : ∀ i : Fin n, 2 * (F.filter (i ∈ ·)).card < F.card)
    (C : Finset (Fin n)) (hCne : C.Nonempty) (hCF : C ∉ F) :
    F.card + 2 ^ C.card < 2 ^ n := by
  classical
  have hnotUniv : ¬ (univ : Finset (Fin n)) ⊆ C :=
    fun h => hCF (Subset.antisymm (subset_univ C) h ▸ huniv)
  obtain ⟨i, _, hiC⟩ := not_subset.mp hnotUniv
  let Ai : Finset (Finset (Fin n)) := F.filter (i ∉ ·)
  have hpart := card_filter_add_card_filter_not (s := F) (p := (i ∈ ·))
  have havoid : F.card < 2 * Ai.card := by
    have hst := hstrict i
    change (F.filter (i ∈ ·)).card + Ai.card = F.card at hpart
    omega
  let FinC : Finset (Finset (Fin n)) := Ai.filter (· ⊆ C)
  let FoutC : Finset (Finset (Fin n)) := Ai.filter (fun X => ¬ X ⊆ C)
  have hsplitC : FinC.card + FoutC.card = Ai.card :=
    card_filter_add_card_filter_not (s := Ai) (p := (· ⊆ C))
  let Pi : Finset (Finset (Fin n)) := ((univ : Finset (Fin n)).erase i).powerset
  let PC : Finset (Finset (Fin n)) := C.powerset
  have hCsub : C ⊆ (univ : Finset (Fin n)).erase i :=
    subset_erase.mpr ⟨subset_univ C, hiC⟩
  have hPCsub : PC ⊆ Pi := powerset_mono.mpr hCsub
  have hPi_card : Pi.card = 2 ^ (n - 1) := by
    dsimp [Pi]
    rw [card_powerset, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hPC_card : PC.card = 2 ^ C.card := card_powerset C
  have hFout_sub : FoutC ⊆ Pi \ PC := by
    intro X hX
    obtain ⟨hXAi, hnotC⟩ := mem_filter.mp hX
    have hiX : i ∉ X := (mem_filter.mp hXAi).2
    refine mem_sdiff.mpr ⟨mem_powerset.mpr (subset_erase.mpr ⟨subset_univ X, hiX⟩), ?_⟩
    intro hXPC
    exact hnotC (mem_powerset.mp hXPC)
  have hFout_add : FoutC.card + 2 ^ C.card ≤ 2 ^ (n - 1) := by
    have hle : FoutC.card ≤ (Pi \ PC).card := card_le_card hFout_sub
    have hsd : (Pi \ PC).card + PC.card = Pi.card := card_sdiff_add_card_eq_card hPCsub
    omega
  have hFin_le : FinC.card ≤ 2 ^ (C.card - 1) := by
    by_cases hne : FinC.Nonempty
    · let M : Finset (Fin n) := FinC.biUnion id
      have hFinF : FinC ⊆ F := (filter_subset _ Ai).trans (filter_subset _ F)
      have hMF : M ∈ F := biUnion_mem huc hFinF hne
      have hMC : M ⊆ C := by
        intro x hx
        obtain ⟨X, hX, hxX⟩ := mem_biUnion.mp hx
        exact (mem_filter.mp hX).2 hxX
      have hMneC : M ≠ C := fun heq => hCF (heq ▸ hMF)
      have hMlt : M.card < C.card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hMC, hMneC⟩)
      have hCpos : 0 < C.card := hCne.card_pos
      have hMle : M.card ≤ C.card - 1 := by omega
      have hsubM : FinC ⊆ M.powerset := by
        intro X hX
        apply mem_powerset.mpr
        intro x hx
        exact mem_biUnion.mpr ⟨X, hX, hx⟩
      calc
        FinC.card ≤ M.powerset.card := card_le_card hsubM
        _ = 2 ^ M.card := card_powerset M
        _ ≤ 2 ^ (C.card - 1) := pow2_mono hMle
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
      exact Nat.zero_le _
  have hCpos : 0 < C.card := hCne.card_pos
  have hpowC : 2 ^ C.card = 2 * 2 ^ (C.card - 1) := by
    have hc1 : C.card = (C.card - 1) + 1 := by omega
    conv_lhs => rw [hc1]
    rw [Nat.pow_succ]
    ring
  have hpowN : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn1]
    rw [Nat.pow_succ]
    ring
  omega

lemma prove_h1 : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1.H1 := by
  classical
  intro n F hn10 huniv huc hcond
  by_contra hcounter
  have hstrict : ∀ i : Fin n, 2 * (F.filter (i ∈ ·)).card < F.card :=
    fun i => lt_of_not_ge (fun hle => hcounter ⟨i, hle⟩)
  rcases hcond with hcap | ⟨C, hCne, hCF, hCpow⟩
  · let P : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powerset
    let G : Finset (Finset (Fin n)) := P \ F
    have hFP : F ⊆ P := fun A _ => mem_powerset.mpr (subset_univ A)
    have hPcard : P.card = 2 ^ n := by
      dsimp [P]
      rw [card_powerset, card_univ, Fintype.card_fin]
    have hGF : G.card + F.card = 2 ^ n :=
      (card_sdiff_add_card_eq_card hFP).trans hPcard
    have hGfreq (i : Fin n) : G.card + 1 ≤ 2 * (G.filter (i ∈ ·)).card := by
      have hsplit : G.filter (i ∈ ·) = (P.filter (i ∈ ·)) \ (F.filter (i ∈ ·)) := by
        ext X
        simp only [G, mem_filter, mem_sdiff]
        tauto
      have hsubf : F.filter (i ∈ ·) ⊆ P.filter (i ∈ ·) := filter_subset_filter _ hFP
      have hfsum : (G.filter (i ∈ ·)).card + (F.filter (i ∈ ·)).card =
          (P.filter (i ∈ ·)).card := by
        rw [hsplit]
        exact card_sdiff_add_card_eq_card hsubf
      have hPhalf : 2 * (P.filter (i ∈ ·)).card = 2 ^ n := powerset_half i
      have hst := hstrict i
      omega
    have hsumG : n * (G.card + 1) ≤ 2 * (∑ Y ∈ G, Y.card) := by
      have h1 : (∑ _i : Fin n, (G.card + 1)) ≤ ∑ i : Fin n, 2 * (G.filter (i ∈ ·)).card :=
        sum_le_sum (fun i _ => hGfreq i)
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
        ← mul_sum] at h1
      rwa [incidence_sum] at h1
    have hGne : G.Nonempty := by
      by_contra hno
      rw [not_nonempty_iff_eq_empty] at hno
      rw [hno] at hsumG
      simp at hsumG
      omega
    obtain ⟨Y₀, hY₀G, hY₀max⟩ := G.exists_max_image Finset.card hGne
    have hY₀large : n + 1 ≤ 2 * Y₀.card := by
      by_contra hle
      have hbound : ∑ Y ∈ G, Y.card ≤ ∑ _Y ∈ G, Y₀.card :=
        sum_le_sum (fun Y hY => hY₀max Y hY)
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at hbound
      have hmul : 2 * (∑ Y ∈ G, Y.card) ≤ G.card * (2 * Y₀.card) := by
        have h2 : 2 * (∑ Y ∈ G, Y.card) ≤ 2 * (G.card * Y₀.card) :=
          Nat.mul_le_mul_left 2 hbound
        have h3 : 2 * (G.card * Y₀.card) = G.card * (2 * Y₀.card) := by ring
        omega
      have hmul2 : G.card * (2 * Y₀.card) ≤ G.card * n :=
        Nat.mul_le_mul_left G.card (by omega)
      have hring : n * (G.card + 1) = G.card * n + n := by ring
      omega
    have hY₀half : n / 2 + 1 ≤ Y₀.card := by omega
    have hY₀ne : Y₀.Nonempty := card_pos.mp (by omega)
    have hY₀notF : Y₀ ∉ F := (mem_sdiff.mp hY₀G).2
    have hlt := missing_set_strict_bound F hn10 huniv huc hstrict Y₀ hY₀ne hY₀notF
    have hpow : 2 ^ (n / 2 + 1) ≤ 2 ^ Y₀.card := pow2_mono hY₀half
    omega
  · have hlt := missing_set_strict_bound F hn10 huniv huc hstrict C hCne hCF
    omega

end OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1.H1 :=
  OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H1.prove_h1
