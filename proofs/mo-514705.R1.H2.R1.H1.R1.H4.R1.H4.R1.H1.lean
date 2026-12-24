import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Czedli exponential cube-complement cap and half-cube missing-coatom theorem for union-closed
families (mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H1).

* If every coordinate has frequency strictly below F.card / 2, then in the complementary family
  G = univ.powerset \ F every coordinate has frequency strictly above G.card / 2. Averaging over
  coordinates forces a missing set Y0 not in F of cardinality > m / 2, and pairing subsets of
  Y0.erase a0 with their complements inside Y0 injects 2 ^ (Y0.card - 1) >= 2 ^ (m / 2) distinct
  subsets into G, proving F.card + 2 ^ (m / 2) <= 2 ^ m.
* If some coatom univ.erase i is absent from F, the join M of all i-avoiding members of F lies in
  F and avoids i, hence has size at most m - 2, bounding (F.filter (i notin .)).card by 2 ^ (m - 2)
  and forcing F.card < 2 ^ (m - 1) whenever i is not abundant.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1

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

private lemma powerset_half {m : ℕ} (i : Fin m) :
    2 * (((univ : Finset (Fin m)).powerset).filter (i ∈ ·)).card = 2 ^ m := by
  classical
  let P : Finset (Finset (Fin m)) := (univ : Finset (Fin m)).powerset
  have hPcard : P.card = 2 ^ m := by
    dsimp [P]
    rw [card_powerset, card_univ, Fintype.card_fin]
  have hpart := card_filter_add_card_filter_not (s := P) (p := (i ∈ ·))
  have hle1 : (P.filter (i ∉ ·)).card ≤ (P.filter (i ∈ ·)).card := by
    apply card_le_card_of_injOn (insert i)
    · intro X hX
      have hx := mem_filter.mp (mem_coe.mp hX)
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
  change 2 * (P.filter (i ∈ ·)).card = 2 ^ m
  omega

private lemma incidence_sum {m : ℕ} (G : Finset (Finset (Fin m))) :
    (∑ i : Fin m, (G.filter (i ∈ ·)).card) = ∑ Y ∈ G, Y.card := by
  calc
    _ = ∑ i : Fin m, ∑ Y ∈ G, if i ∈ Y then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp
    _ = ∑ Y ∈ G, ∑ i : Fin m, if i ∈ Y then 1 else 0 := sum_comm
    _ = ∑ Y ∈ G, Y.card := by
      apply sum_congr rfl
      intro Y _
      have h : (univ : Finset (Fin m)).filter (· ∈ Y) = Y := by ext; simp
      rw [← sum_filter, h]
      simp

private lemma czedli_bound {m : ℕ} (F : Finset (Finset (Fin m)))
    (hm10 : 10 ≤ m) (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hbig : 2 ^ m < F.card + 2 ^ (m / 2)) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  by_contra hcounter
  have hstrict : ∀ i : Fin m, 2 * (F.filter (i ∈ ·)).card < F.card :=
    fun i => lt_of_not_ge (fun hle => hcounter ⟨i, hle⟩)
  let P : Finset (Finset (Fin m)) := (univ : Finset (Fin m)).powerset
  let G : Finset (Finset (Fin m)) := P \ F
  have hFP : F ⊆ P := fun A _ => mem_powerset.mpr (subset_univ A)
  have hPcard : P.card = 2 ^ m := by
    dsimp [P]
    rw [card_powerset, card_univ, Fintype.card_fin]
  have hGF : G.card + F.card = 2 ^ m :=
    (card_sdiff_add_card_eq_card hFP).trans hPcard
  have hGfreq (i : Fin m) : G.card + 1 ≤ 2 * (G.filter (i ∈ ·)).card := by
    have hsplit : G.filter (i ∈ ·) = (P.filter (i ∈ ·)) \ (F.filter (i ∈ ·)) := by
      ext X
      simp only [G, mem_filter, mem_sdiff]
      tauto
    have hsubf : F.filter (i ∈ ·) ⊆ P.filter (i ∈ ·) := filter_subset_filter _ hFP
    have hfsum : (G.filter (i ∈ ·)).card + (F.filter (i ∈ ·)).card = (P.filter (i ∈ ·)).card := by
      rw [hsplit]
      exact card_sdiff_add_card_eq_card hsubf
    have hPhalf : 2 * (P.filter (i ∈ ·)).card = 2 ^ m := powerset_half i
    have hst := hstrict i
    omega
  have hsumG : m * (G.card + 1) ≤ 2 * (∑ Y ∈ G, Y.card) := by
    have h1 : (∑ _i : Fin m, (G.card + 1)) ≤ ∑ i : Fin m, 2 * (G.filter (i ∈ ·)).card :=
      sum_le_sum (fun i _ => hGfreq i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, ← mul_sum] at h1
    rwa [incidence_sum] at h1
  have hGne : G.Nonempty := by
    by_contra hno
    rw [not_nonempty_iff_eq_empty] at hno
    rw [hno] at hsumG
    simp at hsumG
    omega
  obtain ⟨Y₀, hY₀G, hY₀max⟩ := G.exists_max_image Finset.card hGne
  have hY₀large : m + 1 ≤ 2 * Y₀.card := by
    by_contra hle
    have hbound : ∑ Y ∈ G, Y.card ≤ ∑ _Y ∈ G, Y₀.card :=
      sum_le_sum (fun Y hY => hY₀max Y hY)
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at hbound
    have hmul : 2 * (∑ Y ∈ G, Y.card) ≤ G.card * (2 * Y₀.card) := by
      have h2 : 2 * (∑ Y ∈ G, Y.card) ≤ 2 * (G.card * Y₀.card) :=
        Nat.mul_le_mul_left 2 hbound
      have h3 : 2 * (G.card * Y₀.card) = G.card * (2 * Y₀.card) := by ring
      omega
    have hmul2 : G.card * (2 * Y₀.card) ≤ G.card * m := Nat.mul_le_mul_left G.card (by omega)
    have hring : m * (G.card + 1) = G.card * m + m := by ring
    omega
  have hY₀half : m / 2 + 1 ≤ Y₀.card := by omega
  have hY₀ne : Y₀.Nonempty := card_pos.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := hY₀ne
  let D : Finset (Finset (Fin m)) := (Y₀.erase a₀).powerset
  have hDcard : D.card = 2 ^ (Y₀.card - 1) := by
    dsimp [D]
    rw [card_powerset, card_erase_of_mem ha₀]
  have hpow : 2 ^ (m / 2) ≤ D.card := by
    rw [hDcard]
    exact pow2_mono (by omega)
  have hY₀notF : Y₀ ∉ F := (mem_sdiff.mp hY₀G).2
  let f : Finset (Fin m) → Finset (Fin m) := fun X => if X ∈ G then X else Y₀ \ X
  have hinj : D.card ≤ G.card := by
    apply card_le_card_of_injOn f
    · intro X hXD
      have hXsub : X ⊆ Y₀ :=
        (mem_powerset.mp (mem_coe.mp hXD)).trans (erase_subset a₀ Y₀)
      dsimp only [f]
      by_cases hXG : X ∈ G
      · rw [if_pos hXG]
        exact mem_coe.mpr hXG
      · rw [if_neg hXG]
        have hXP : X ∈ P := mem_powerset.mpr (subset_univ X)
        have hXF : X ∈ F := by
          by_contra hXF
          exact hXG (mem_sdiff.mpr ⟨hXP, hXF⟩)
        have hCnotF : Y₀ \ X ∉ F := by
          intro hCF
          have hun : X ∪ (Y₀ \ X) = Y₀ := union_sdiff_of_subset hXsub
          exact hY₀notF (hun ▸ huc X hXF (Y₀ \ X) hCF)
        exact mem_coe.mpr (mem_sdiff.mpr ⟨mem_powerset.mpr (subset_univ _), hCnotF⟩)
    · intro X₁ hX₁ X₂ hX₂ heq
      have hsub1 : X₁ ⊆ Y₀.erase a₀ := mem_powerset.mp (mem_coe.mp hX₁)
      have hsub2 : X₂ ⊆ Y₀.erase a₀ := mem_powerset.mp (mem_coe.mp hX₂)
      have ha1 : a₀ ∉ X₁ := fun h => notMem_erase a₀ Y₀ (hsub1 h)
      have ha2 : a₀ ∉ X₂ := fun h => notMem_erase a₀ Y₀ (hsub2 h)
      have hY1 : X₁ ⊆ Y₀ := hsub1.trans (erase_subset a₀ Y₀)
      have hY2 : X₂ ⊆ Y₀ := hsub2.trans (erase_subset a₀ Y₀)
      dsimp only [f] at heq
      by_cases h1 : X₁ ∈ G <;> by_cases h2 : X₂ ∈ G
      · simpa [h1, h2] using heq
      · rw [if_pos h1, if_neg h2] at heq
        have haR : a₀ ∈ Y₀ \ X₂ := mem_sdiff.mpr ⟨ha₀, ha2⟩
        exact (ha1 (heq.symm ▸ haR)).elim
      · rw [if_neg h1, if_pos h2] at heq
        have haL : a₀ ∈ Y₀ \ X₁ := mem_sdiff.mpr ⟨ha₀, ha1⟩
        exact (ha2 (heq ▸ haL)).elim
      · rw [if_neg h1, if_neg h2] at heq
        ext x
        constructor
        · intro hx
          have hxY : x ∈ Y₀ := hY1 hx
          have hnx : x ∉ Y₀ \ X₂ := by
            rw [← heq]
            exact fun hm => (mem_sdiff.mp hm).2 hx
          by_contra hx2
          exact hnx (mem_sdiff.mpr ⟨hxY, hx2⟩)
        · intro hx
          have hxY : x ∈ Y₀ := hY2 hx
          have hnx : x ∉ Y₀ \ X₁ := by
            rw [heq]
            exact fun hm => (mem_sdiff.mp hm).2 hx
          by_contra hx1
          exact hnx (mem_sdiff.mpr ⟨hxY, hx1⟩)
  omega

private lemma missing_coatom_bound {m : ℕ} (F : Finset (Finset (Fin m)))
    (hm10 : 10 ≤ m) (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hge : 2 ^ (m - 1) ≤ F.card) (i : Fin m) (hmiss : (univ : Finset (Fin m)).erase i ∉ F) :
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card := by
  classical
  by_contra hcounter
  have hstrict : 2 * (F.filter (i ∈ ·)).card < F.card :=
    lt_of_not_ge (fun hle => hcounter ⟨i, hle⟩)
  have hpart := card_filter_add_card_filter_not (s := F) (p := (i ∈ ·))
  have hpow_split : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    have hm1 : m - 1 = (m - 2) + 1 := by omega
    rw [hm1, Nat.pow_succ]
    ring
  have havoid_gt : 2 ^ (m - 2) < (F.filter (i ∉ ·)).card := by omega
  have hpos : 0 < 2 ^ (m - 2) := Nat.two_pow_pos (m - 2)
  have hne : (F.filter (i ∉ ·)).Nonempty := card_pos.mp (by omega)
  let M : Finset (Fin m) := (F.filter (i ∉ ·)).biUnion id
  have hMF : M ∈ F := biUnion_mem huc (filter_subset _ _) hne
  have hiM : i ∉ M := by
    intro hi
    obtain ⟨X, hX, hiX⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hX).2 hiX
  have hMsub : M ⊆ (univ : Finset (Fin m)).erase i :=
    subset_erase.mpr ⟨subset_univ M, hiM⟩
  have hMne : M ≠ (univ : Finset (Fin m)).erase i := fun heq => hmiss (heq ▸ hMF)
  have hMlt : M.card < ((univ : Finset (Fin m)).erase i).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hMsub, hMne⟩)
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at hMlt
  have hMle : M.card ≤ m - 2 := by omega
  have hsubP : F.filter (i ∉ ·) ⊆ M.powerset := by
    intro X hX
    apply mem_powerset.mpr
    intro x hx
    exact mem_biUnion.mpr ⟨X, hX, hx⟩
  have hcardP : (F.filter (i ∉ ·)).card ≤ 2 ^ (m - 2) := by
    calc
      (F.filter (i ∉ ·)).card ≤ M.powerset.card := card_le_card hsubP
      _ = 2 ^ M.card := card_powerset M
      _ ≤ 2 ^ (m - 2) := pow2_mono hMle
  omega

lemma prove_h1 : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro m F hm10 huc hcases
  rcases hcases with hbig | ⟨hge, i, hmiss⟩
  · exact czedli_bound F hm10 huc hbig
  · exact missing_coatom_bound F hm10 huc hge i hmiss

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1.prove_h1
