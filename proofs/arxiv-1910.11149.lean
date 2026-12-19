import OMAStatements.S_arxiv_1910_11149
import Mathlib

open OMA.S_arxiv_1910_11149 Module

namespace OMA.P_arxiv_1910_11149

lemma firstLine_le_lastHyperplane (m : ℕ) : firstLine m ≤ lastHyperplane m := by
  unfold firstLine lastHyperplane
  rw [Submodule.span_le]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  simp

lemma firstLine_le_exchanged (m r : ℕ) : firstLine m ≤ exchangedFlag m r := by
  unfold firstLine exchangedFlag
  rw [Submodule.span_le]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  simp

lemma exchanged_le_lastHyperplane (m r : ℕ) : exchangedFlag m r ≤ lastHyperplane m := by
  intro x hx
  unfold exchangedFlag at hx
  unfold lastHyperplane
  simp only [Submodule.mem_prod] at hx ⊢
  exact ⟨trivial, trivial, hx.2.2⟩

lemma finrank_firstLine (m : ℕ) : finrank ℝ (firstLine m) = 1 := by
  unfold firstLine
  apply finrank_span_singleton
  intro h
  have := congrArg Prod.fst h
  simp at this

lemma key (m r : ℕ) (U : Submodule ℝ (Ambient m)) (hL : firstLine m ≤ U)
    (hH : U ≤ lastHyperplane m) :
    finrank ℝ ↥(U ⊓ exchangedFlag m r) = finrank ℝ ↥(U ⊓ oppositeFlag m r) + 1 := by
  have heq : U ⊓ exchangedFlag m r = firstLine m ⊔ (U ⊓ oppositeFlag m r) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨hxU, hxE⟩ := Submodule.mem_inf.mp hx
      have hxE' := hxE
      unfold exchangedFlag at hxE'
      simp only [Submodule.mem_prod] at hxE'
      have h1 : ((x.1, (0 : Fin m → ℝ), (0 : ℝ)) : Ambient m) ∈ firstLine m := by
        unfold firstLine
        rw [Submodule.mem_span_singleton]
        exact ⟨x.1, by simp⟩
      have h2 : x - (x.1, (0 : Fin m → ℝ), (0 : ℝ)) ∈ U ⊓ oppositeFlag m r := by
        refine Submodule.mem_inf.mpr ⟨U.sub_mem hxU (hL h1), ?_⟩
        unfold oppositeFlag
        simp only [Submodule.mem_prod, Prod.fst_sub, Prod.snd_sub, sub_self, sub_zero]
        exact ⟨Submodule.zero_mem _, hxE'.2.1, trivial⟩
      have : x = (x.1, (0 : Fin m → ℝ), (0 : ℝ)) + (x - (x.1, (0 : Fin m → ℝ), (0 : ℝ))) := by
        abel
      rw [this]
      exact Submodule.add_mem_sup h1 h2
    · apply sup_le
      · exact le_inf hL (firstLine_le_exchanged m r)
      · intro x hx
        obtain ⟨hxU, hxO⟩ := Submodule.mem_inf.mp hx
        refine Submodule.mem_inf.mpr ⟨hxU, ?_⟩
        have hxH := hH hxU
        unfold lastHyperplane at hxH
        unfold oppositeFlag at hxO
        unfold exchangedFlag
        simp only [Submodule.mem_prod] at hxH hxO ⊢
        exact ⟨trivial, hxO.2.1, hxH.2.2⟩
  have hdisj : firstLine m ⊓ (U ⊓ oppositeFlag m r) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxL, hxUO⟩ := Submodule.mem_inf.mp hx
    have hxO := (Submodule.mem_inf.mp hxUO).2
    unfold firstLine at hxL
    rw [Submodule.mem_span_singleton] at hxL
    obtain ⟨a, rfl⟩ := hxL
    unfold oppositeFlag at hxO
    simp only [Submodule.mem_prod, Submodule.mem_bot] at hxO
    have ha : a = 0 := by simpa using hxO.1
    simp [ha]
  have := Submodule.finrank_sup_add_finrank_inf_eq (firstLine m) (U ⊓ oppositeFlag m r)
  rw [hdisj, finrank_bot, finrank_firstLine, ← heq] at this
  omega

end OMA.P_arxiv_1910_11149

open OMA.P_arxiv_1910_11149 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11149.main := by
  intro m t I
  ext U
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hdim, hL, hH, hI⟩
    refine ⟨hdim, ?_, ?_⟩
    · rw [inf_eq_right.mpr hL, finrank_firstLine]
    · intro i
      rw [key m _ U hL hH]
      have := hI i
      omega
  · rintro ⟨hdim, hL1, hI⟩
    have hL : firstLine m ≤ U := by
      have hle : U ⊓ firstLine m ≤ firstLine m := inf_le_right
      have heq : U ⊓ firstLine m = firstLine m :=
        Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_firstLine]; exact hL1)
      rw [← heq]
      exact inf_le_left
    have hH : U ≤ lastHyperplane m := by
      rcases Nat.eq_zero_or_pos t with ht | ht
      · subst ht
        have : firstLine m = U :=
          Submodule.eq_of_le_of_finrank_le hL (by rw [finrank_firstLine, hdim])
        rw [← this]
        exact firstLine_le_lastHyperplane m
      · have h := hI ⟨t - 1, by omega⟩
        have hle : U ⊓ exchangedFlag m ((I ⟨t - 1, by omega⟩).val + 1) ≤ U := inf_le_left
        have heq := Submodule.eq_of_le_of_finrank_le hle (by
          rw [hdim]; simp only at h; omega)
        rw [← heq]
        exact inf_le_right.trans (exchanged_le_lastHyperplane m _)
    refine ⟨hdim, hL, hH, ?_⟩
    intro i
    have := hI i
    rw [key m _ U hL hH] at this
    omega
