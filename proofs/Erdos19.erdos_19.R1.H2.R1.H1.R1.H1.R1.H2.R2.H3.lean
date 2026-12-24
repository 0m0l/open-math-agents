import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H1_R1_H2_R2

-- Reused by lts-wiki: OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H1_R1_H2_R2.H3 states the same proposition as OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.H3,
-- solved in proofs/Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2.H3.lean (LTS fe1fc17). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe1fc17874676052c76fb962008214de5429db6f/proofs/Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2.H3.lean (via LTS Wiki)

-- Step Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2.H3: hypothesis H3 of reduction Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2
-- Credit: @survexman
-- A pairwise-intersecting linear family of sets of size >= 2 on n points has at most n members
-- (Fisher / de Bruijn-Erdos: the incidence vectors are linearly independent over Q),
-- so the hypothesis of a clique with more than n blocks is contradictory.

open Finset

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H1_R1_H2_R2.H3 := by
  have fisher_le : ∀ {n : ℕ} (C : Finset (Finset (Fin n))),
      (∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Nonempty) →
      (∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ A ∈ C, 2 ≤ A.card) → C.card ≤ n := by
    intro n C hcl hle h2
    classical
    let f : C → (Fin n → ℚ) := fun A v => if v ∈ A.1 then 1 else 0
    have hli : LinearIndependent ℚ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hv : ∀ v : Fin n, ∑ B : C, g B * (if v ∈ B.1 then (1:ℚ) else 0) = 0 := by
        intro v
        have := congrFun hg v
        simpa [f, Finset.sum_apply] using this
      set s := ∑ B : C, g B with hs
      have key : ∀ A : C, g A * ((A.1.card : ℚ) - 1) + s = 0 := by
        intro A
        have h0 : ∑ v ∈ A.1, ∑ B : C, g B * (if v ∈ B.1 then (1:ℚ) else 0) = 0 :=
          Finset.sum_eq_zero (fun v _ => hv v)
        rw [Finset.sum_comm] at h0
        have hB : ∀ B : C, ∑ v ∈ A.1, g B * (if v ∈ B.1 then (1:ℚ) else 0)
            = g B * (if B = A then (A.1.card : ℚ) else 1) := by
          intro B
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
          split_ifs with hBA
          · subst hBA; simp
          · have hne : A.1 ≠ B.1 := fun h => hBA (Subtype.ext h.symm)
            have c1 := hle A.1 A.2 B.1 B.2 hne
            have c2 := (hcl A.1 A.2 B.1 B.2 hne).card_pos
            have : (A.1 ∩ B.1).card = 1 := by omega
            rw [this]; simp
        rw [Finset.sum_congr rfl (fun B _ => hB B)] at h0
        have h1 : ∑ B : C, g B * (if B = A then (A.1.card : ℚ) else 1)
            = g A * ((A.1.card : ℚ) - 1) + s := by
          have : ∀ B : C, g B * (if B = A then (A.1.card : ℚ) else 1)
              = g B + (if B = A then g A * ((A.1.card : ℚ) - 1) else 0) := by
            intro B; split_ifs with h
            · subst h; ring
            · ring
          rw [Finset.sum_congr rfl (fun B _ => this B), Finset.sum_add_distrib,
            Finset.sum_ite_eq' Finset.univ A]
          simp [hs]; ring
        linarith
      have hpos : ∀ A : C, (0:ℚ) < (A.1.card : ℚ) - 1 := by
        intro A
        have := h2 A.1 A.2
        have : (2:ℚ) ≤ A.1.card := by exact_mod_cast this
        linarith
      have hs0 : s = 0 := by
        rcases lt_trichotomy s 0 with h | h | h
        · have : 0 < s := by
            have : ∀ B ∈ (Finset.univ : Finset C), 0 ≤ g B := by
              intro B _
              have k := key B
              have p := hpos B
              by_contra hn
              rw [not_le] at hn
              nlinarith
            by_contra hn
            rw [not_lt] at hn
            have := Finset.sum_nonneg this
            linarith
          linarith
        · exact h
        · exfalso
          have : ∀ B ∈ (Finset.univ : Finset C), g B ≤ 0 := by
            intro B _
            have k := key B
            have p := hpos B
            by_contra hn
            rw [not_le] at hn
            nlinarith
          have := Finset.sum_nonpos this
          linarith
      intro A
      have k := key A
      have p := hpos A
      rw [hs0, add_zero] at k
      rcases mul_eq_zero.mp k with h | h
      · exact h
      · linarith
    have := hli.fintype_card_le_finrank
    simpa using this
  intro n r K _ hC
  obtain ⟨C, hCK, hcl, hlt⟩ := hC
  intro B S hr _ _ _ hcard hint
  exfalso
  have hle := fisher_le C hcl
    (fun A hA B hB hAB => hint A (hCK hA) B (hCK hB) hAB)
    (fun A hA => le_trans (by omega) (hcard A (hCK hA)))
  omega
