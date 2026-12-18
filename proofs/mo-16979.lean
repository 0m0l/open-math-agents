import OMAStatements.S_mo_16979
import Mathlib

open OMA.S_mo_16979

theorem OMA.solution : type_of% @OMA.S_mo_16979.main := by
  classical
  constructor
  · let TX : Finset (Finset (Fin 3)) :=
      Finset.univ.filter (fun s : Finset (Fin 3) => s.card ≤ 1)
    let TY : Finset (Finset (Fin 2)) :=
      Finset.univ.filter (fun s : Finset (Fin 2) => s.card ≤ 1)
    refine ⟨TX, TY, ?_, ?_, ?_, ?_⟩
    · intro s t hst ht
      simp [TX] at ht ⊢
      exact le_trans (Finset.card_le_card hst) ht
    · intro s t hst ht
      simp [TY] at ht ⊢
      exact le_trans (Finset.card_le_card hst) ht
    · right
      intro s
      by_cases hs : s.Nonempty
      · rcases hs with ⟨x, hx⟩
        refine ⟨{x}, ?_, ?_⟩
        · simp [TY]
        · have hcard : s.card ≤ 2 := by
            calc
              s.card ≤ (Finset.univ : Finset (Fin 2)).card :=
                Finset.card_le_card (Finset.subset_univ s)
              _ = 2 := by simp
          have hinter : s ∩ ({x} : Finset (Fin 2)) = {x} := by
            ext y
            constructor
            · intro hy
              exact (Finset.mem_inter.mp hy).2
            · intro hy
              have hyx : y = x := by simpa using hy
              subst y
              exact Finset.mem_inter.mpr ⟨hx, by simp⟩
          rw [hinter]
          simpa using hcard
      · refine ⟨∅, ?_, ?_⟩
        · simp [TY]
        · have hs_empty : s = ∅ := by
            ext x
            constructor
            · intro hx
              exact False.elim (hs ⟨x, hx⟩)
            · intro hx
              exfalso
              simpa using hx
          rw [hs_empty]
          simp
    · intro h
      rcases h with ⟨A, B, hunion, hArow, hBcol⟩
      have hrowcard : ∀ x : Fin 3,
          (Finset.univ.filter (fun y : Fin 2 => (x, y) ∈ A)).card ≤ 1 := by
        intro x
        have hx := hArow x
        simp [TY] at hx
        exact hx
      have hcolcard : ∀ y : Fin 2,
          (Finset.univ.filter (fun x : Fin 3 => (x, y) ∈ B)).card ≤ 1 := by
        intro y
        have hy := hBcol y
        simp [TX] at hy
        exact hy
      have hA3 : A.card ≤ 3 := by
        have hAinj : Set.InjOn (fun p : Fin 3 × Fin 2 => p.1)
            (A : Set (Fin 3 × Fin 2)) := by
          intro p hp q hq hpq
          have hpA : p ∈ A := by simpa using hp
          have hqA : q ∈ A := by simpa using hq
          have hprow : p.2 ∈ Finset.univ.filter (fun y : Fin 2 => (p.1, y) ∈ A) := by
            simpa using hpA
          have hqrow : q.2 ∈ Finset.univ.filter (fun y : Fin 2 => (q.1, y) ∈ A) := by
            simpa using hqA
          have hqrow' : q.2 ∈ Finset.univ.filter (fun y : Fin 2 => (p.1, y) ∈ A) := by
            simpa [← hpq] using hqrow
          have heq2 : p.2 = q.2 :=
            (Finset.card_le_one.mp (hrowcard p.1)) p.2 hprow q.2 hqrow'
          exact Prod.ext hpq heq2
        calc
          A.card = (A.image (fun p : Fin 3 × Fin 2 => p.1)).card :=
            (Finset.card_image_of_injOn hAinj).symm
          _ ≤ 3 := by
            have hle := Finset.card_le_card
              (Finset.subset_univ (A.image (fun p : Fin 3 × Fin 2 => p.1)))
            simpa using hle
      have hB2 : B.card ≤ 2 := by
        have hBinj : Set.InjOn (fun p : Fin 3 × Fin 2 => p.2)
            (B : Set (Fin 3 × Fin 2)) := by
          intro p hp q hq hpq
          have hpB : p ∈ B := by simpa using hp
          have hqB : q ∈ B := by simpa using hq
          have hpcol : p.1 ∈ Finset.univ.filter (fun x : Fin 3 => (x, p.2) ∈ B) := by
            simpa using hpB
          have hqcol : q.1 ∈ Finset.univ.filter (fun x : Fin 3 => (x, q.2) ∈ B) := by
            simpa using hqB
          have hqcol' : q.1 ∈ Finset.univ.filter (fun x : Fin 3 => (x, p.2) ∈ B) := by
            simpa [← hpq] using hqcol
          have heq1 : p.1 = q.1 :=
            (Finset.card_le_one.mp (hcolcard p.2)) p.1 hpcol q.1 hqcol'
          exact Prod.ext heq1 hpq
        calc
          B.card = (B.image (fun p : Fin 3 × Fin 2 => p.2)).card :=
            (Finset.card_image_of_injOn hBinj).symm
          _ ≤ 2 := by
            have hle := Finset.card_le_card
              (Finset.subset_univ (B.image (fun p : Fin 3 × Fin 2 => p.2)))
            simpa using hle
      have hU : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
      have hUeq : (A ∪ B).card = 6 := by
        rw [hunion]
        simp
      have h6 : 6 ≤ A.card + B.card := by omega
      have h5 : A.card + B.card ≤ 5 := by omega
      omega
  · intro X Y _ _ _ _ TX TY hX hY
    rcases hX with ⟨S1, hS1, S2, hS2, hS12⟩
    rcases hY with ⟨T1, hT1, T2, hT2, hT12⟩
    let A : Finset (X × Y) :=
      Finset.univ.filter (fun p : X × Y =>
        (p.1 ∈ S1 ∧ p.2 ∈ T1) ∨ (p.1 ∉ S1 ∧ p.2 ∈ T2))
    let B : Finset (X × Y) :=
      Finset.univ.filter (fun p : X × Y =>
        (p.2 ∈ T1 ∧ p.1 ∈ S2) ∨ (p.2 ∉ T1 ∧ p.1 ∈ S1))
    refine ⟨A, B, ?_, ?_, ?_⟩
    · ext p
      by_cases hx : p.1 ∈ S1
      · by_cases hy : p.2 ∈ T1
        · simp [A, B, hx, hy]
        · have hy2 : p.2 ∈ T2 := by
            have hmem : p.2 ∈ T1 ∪ T2 := by
              rw [hT12]
              exact Finset.mem_univ _
            exact (Finset.mem_union.mp hmem).resolve_left hy
          simp [A, B, hx, hy, hy2]
      · have hx2 : p.1 ∈ S2 := by
          have hmem : p.1 ∈ S1 ∪ S2 := by
            rw [hS12]
            exact Finset.mem_univ _
          exact (Finset.mem_union.mp hmem).resolve_left hx
        by_cases hy : p.2 ∈ T1
        · simp [A, B, hx, hx2, hy]
        · have hy2 : p.2 ∈ T2 := by
            have hmem : p.2 ∈ T1 ∪ T2 := by
              rw [hT12]
              exact Finset.mem_univ _
            exact (Finset.mem_union.mp hmem).resolve_left hy
          simp [A, B, hx, hx2, hy, hy2]
    · intro x
      by_cases hx : x ∈ S1
      · have hrow : (Finset.univ.filter (fun y : Y => (x, y) ∈ A)) = T1 := by
          ext y
          simp [A, hx]
        rw [hrow]
        exact hT1
      · have hrow : (Finset.univ.filter (fun y : Y => (x, y) ∈ A)) = T2 := by
          ext y
          simp [A, hx]
        rw [hrow]
        exact hT2
    · intro y
      by_cases hy : y ∈ T1
      · have hcol : (Finset.univ.filter (fun x : X => (x, y) ∈ B)) = S2 := by
          ext x
          simp [B, hy]
        rw [hcol]
        exact hS2
      · have hcol : (Finset.univ.filter (fun x : X => (x, y) ∈ B)) = S1 := by
          ext x
          simp [B, hy]
        rw [hcol]
        exact hS1
