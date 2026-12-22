import OMAStatements.S_mo_176852
import Mathlib.Tactic

open OMA.S_mo_176852

theorem OMA.solution : type_of% @OMA.S_mo_176852.main := by
  classical
  constructor
  · intro ι κ _ r color a hs ha
    let A (c : κ) := {i : ι // color i = c}
    let g (c : κ) : A c → Fin r := fun i => a i.val
    let S (c : κ) := Set.range (g c)
    have hg (c : κ) : Function.Injective (g c) := by
      intro i j h
      exact Subtype.ext (ha i.val j.val (i.property.trans j.property.symm) h)
    have he (c : κ) : Nonempty (A c ↪ ↥((S c)ᶜ)) := by
      letI : Fintype (A c) := Fintype.ofFinite _
      letI : Fintype (S c) := Fintype.ofFinite _
      letI : Fintype (↥(S c)ᶜ) := Fintype.ofFinite _
      have hc : Fintype.card (A c) = Fintype.card (S c) :=
        Fintype.card_congr (Equiv.ofInjective (g c) (hg c))
      have h := hs c
      change 2 * Nat.card (A c) ≤ r at h
      rw [Nat.card_eq_fintype_card] at h
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_compl_set, Fintype.card_fin, ← hc]
      omega
    let e (c : κ) := Classical.choice (he c)
    let b (i : ι) : Fin r := (e (color i) ⟨i, rfl⟩).val
    have hb (i : ι) (c : κ) (h : color i = c) :
        b i = (e c ⟨i, h⟩).val := by
      subst c
      rfl
    have hba (i j : ι) (h : color i = color j) : b i ≠ a j := by
      intro hq
      have hn := (e (color i) ⟨i, rfl⟩).property
      change b i ∉ S (color i) at hn
      exact hn ⟨⟨j, h.symm⟩, hq.symm⟩
    have hbb (i j : ι) (h : color i = color j) (hq : b i = b j) : i = j := by
      rw [hb j (color i) h.symm] at hq
      change (e (color i) ⟨i, rfl⟩).val = (e (color i) ⟨j, h.symm⟩).val at hq
      exact congrArg Subtype.val ((e (color i)).injective (Subtype.ext hq))
    refine ⟨b, fun i => hba i i rfl, ?_⟩
    intro f hf i j hij heq
    rcases hf i with hi | hi <;> rcases hf j with hj | hj
    · exact ha i j hij (hi.symm.trans (heq.trans hj))
    · exact (hba j i hij.symm (hj.symm.trans (heq.symm.trans hi))).elim
    · exact (hba i j hij (hi.symm.trans (heq.trans hj))).elim
    · exact hbb i j hij (hi.symm.trans (heq.trans hj))
  · let x : Fin 3 → ℝ := ![-1, 0, 1]
    let a : Fin 3 → Fin 2 := ![0, 1, 0]
    refine ⟨x, a, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> norm_num [x] at h <;> rfl
    · intro c
      change 2 * Nat.card {i : Fin 3 // i = c} ≤ 2
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_eq]
    · intro i j h _
      exact h
    · refine ⟨0, ?_⟩
      intro j
      fin_cases j
      · have h₀ : (-1 : ℝ) ∈ convexHull ℝ (x '' {i | a i = 0}) := by
          exact subset_convexHull ℝ _ ⟨0, rfl, rfl⟩
        have h₂ : (1 : ℝ) ∈ convexHull ℝ (x '' {i | a i = 0}) := by
          exact subset_convexHull ℝ _ ⟨2, rfl, rfl⟩
        have hm := (convex_convexHull ℝ _).midpoint_mem h₀ h₂
        have hz : midpoint ℝ (-1 : ℝ) 1 = 0 := by norm_num [midpoint_eq_smul_add, smul_eq_mul]
        rwa [hz] at hm
      · exact subset_convexHull ℝ _ ⟨1, rfl, rfl⟩
    · intro b hb
      refine ⟨Equiv.swap 0 1, ?_, ?_⟩
      · intro h
        have h0 := congrFun h 0
        simpa [a, Function.comp_def] using h0
      · intro i
        right
        have h := hb i
        generalize h₁ : a i = u at *
        generalize h₂ : b i = v at *
        fin_cases u <;> fin_cases v <;> simp_all [Function.comp_def]
