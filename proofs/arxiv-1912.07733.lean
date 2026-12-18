import OMAStatements.S_arxiv_1912_07733
import Mathlib

namespace P1912

open OMA.S_arxiv_1912_07733

theorem splice (w : ℤ × ℤ → ℝ) (a b m n : ℤ) (p q' : ℤ → ℤ)
    (hp : IsGeodesic w a b (p a) (p b) p) (ham : a ≤ m) (hmn : m ≤ n) (hnb : n ≤ b)
    (hq : IsPath m n (p m) (p n) q') :
    score w m n q' ≤ score w m n p ∧
      (score w m n q' = score w m n p → Set.EqOn q' p (Set.Icc m n)) := by
  classical
  set p' : ℤ → ℤ := fun t => if t ∈ Set.Icc m n then q' t else p t with hp'
  obtain ⟨hq1, hq2, hq3⟩ := hq
  obtain ⟨⟨hp1, hp2, hp3⟩, hgeo⟩ := hp
  have hpath : IsPath a b (p a) (p b) p' := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [hp']
      split_ifs with h
      · rw [Set.mem_Icc] at h
        have : a = m := by omega
        rw [this]; exact hq1
      · rfl
    · simp only [hp']
      split_ifs with h
      · rw [Set.mem_Icc] at h
        have : b = n := by omega
        rw [this]; exact hq2
      · rfl
    · intro t ht
      rw [Set.mem_Ico] at ht
      by_cases h1 : t ∈ Set.Icc m n <;> by_cases h2 : t + 1 ∈ Set.Icc m n
      · simp only [hp', if_pos h1, if_pos h2]
        rw [Set.mem_Icc] at h1 h2
        exact hq3 t (Set.mem_Ico.2 ⟨h1.1, by omega⟩)
      · simp only [hp', if_pos h1, if_neg h2]
        rw [Set.mem_Icc] at h1 h2
        have htn : t = n := by omega
        rw [htn, hq2]
        rw [htn] at ht
        exact hp3 n (Set.mem_Ico.2 ⟨by omega, by omega⟩)
      · simp only [hp', if_neg h1, if_pos h2]
        rw [Set.mem_Icc] at h1 h2
        have htm : t + 1 = m := by omega
        rw [htm, hq1, ← htm]
        exact hp3 t (Set.mem_Ico.2 ⟨by omega, by omega⟩)
      · simp only [hp', if_neg h1, if_neg h2]
        exact hp3 t (Set.mem_Ico.2 ht)
  have hdiff : score w a b p' - score w a b p = score w m n q' - score w m n p := by
    unfold score
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have e1 : ∑ t ∈ Finset.Ico m n, (w (vertex q' t) - w (vertex p t)) =
        ∑ t ∈ Finset.Ico m n, (w (vertex p' t) - w (vertex p t)) := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [Finset.mem_Ico] at ht
      have : p' t = q' t := if_pos (Set.mem_Icc.2 ⟨ht.1, ht.2.le⟩)
      simp only [vertex, this]
    rw [e1]
    symm
    apply Finset.sum_subset
    · intro t ht
      rw [Finset.mem_Ico] at ht ⊢
      omega
    · intro t _ hnot
      rw [Finset.mem_Ico] at hnot
      have : p' t = p t := by
        simp only [hp']
        split_ifs with h
        · rw [Set.mem_Icc] at h
          have htn : t = n := by omega
          rw [htn, hq2]
        · rfl
      simp only [vertex, this, sub_self]
  have hcmp := hgeo p' hpath
  constructor
  · linarith [hcmp.1]
  · intro heq
    have h2 := hcmp.2 (by linarith)
    intro t ht
    have h3 := h2 (show t ∈ Set.Icc a b from
      Set.mem_Icc.2 ⟨le_trans ham (Set.mem_Icc.1 ht).1, le_trans (Set.mem_Icc.1 ht).2 hnb⟩)
    simp only [hp', if_pos ht] at h3
    exact h3

theorem restrict (a b m n : ℤ) (x y : ℤ) (p : ℤ → ℤ) (hp : IsPath a b x y p)
    (ham : a ≤ m) (hnb : n ≤ b) (x' y' : ℤ) (hx : p m = x') (hy : p n = y') :
    IsPath m n x' y' p :=
  ⟨hx, hy, fun t ht => hp.2.2 t (Set.mem_Ico.2 ⟨le_trans ham (Set.mem_Ico.1 ht).1,
    lt_of_lt_of_le (Set.mem_Ico.1 ht).2 hnb⟩)⟩

end P1912

open OMA.S_arxiv_1912_07733 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_07733.main := by
  intro w a b c d p q hab hcd hp hq
  classical
  by_cases hS : ∃ t, t ∈ Set.Icc a b ∧ t ∈ Set.Icc c d ∧ p t = q t
  · right
    set S := (Finset.Icc (max a c) (min b d)).filter (fun t => p t = q t) with hSdef
    have hmemS : ∀ t, t ∈ S ↔ t ∈ Set.Icc a b ∧ t ∈ Set.Icc c d ∧ p t = q t := by
      intro t
      simp only [hSdef, Finset.mem_filter, Finset.mem_Icc, Set.mem_Icc, max_le_iff, le_min_iff]
      tauto
    have hne : S.Nonempty := by
      obtain ⟨t, ht⟩ := hS
      exact ⟨t, (hmemS t).2 ht⟩
    set m := S.min' hne
    set n := S.max' hne
    have hm := (hmemS m).1 (S.min'_mem hne)
    have hn := (hmemS n).1 (S.max'_mem hne)
    have hmn : m ≤ n := S.min'_le_max' hne
    obtain ⟨⟨ham, hmb⟩, ⟨hcm, hmd⟩, hpqm⟩ := hm
    obtain ⟨⟨han, hnb⟩, ⟨hcn, hnd⟩, hpqn⟩ := hn
    have agree : Set.EqOn q p (Set.Icc m n) := by
      have h1 := P1912.splice w a b m n p q hp ham hmn hnb
        (P1912.restrict c d m n _ _ q hq.1 hcm hnd _ _ hpqm.symm hpqn.symm)
      have h2 := P1912.splice w c d m n q p hq hcm hmn hnd
        (P1912.restrict a b m n _ _ p hp.1 ham hnb _ _ hpqm hpqn)
      exact h1.2 (le_antisymm h1.1 h2.1)
    have geo : IsGeodesic w m n (p m) (p n) p :=
      ⟨P1912.restrict a b m n _ _ p hp.1 ham hnb _ _ rfl rfl,
        fun r hr => P1912.splice w a b m n p r hp ham hmn hnb hr⟩
    refine ⟨m, n, p, hmn, geo, ?_⟩
    ext z
    simp only [trace, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have hz : z.1 + z.2 ∈ S := (hmemS _).2 ⟨Set.mem_Icc.2 h1, Set.mem_Icc.2 h3, h2.trans h4.symm⟩
      exact ⟨⟨S.min'_le _ hz, S.le_max' _ hz⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨⟨by omega, by omega⟩, h3⟩, ⟨⟨by omega, by omega⟩, ?_⟩⟩
      rw [agree (Set.mem_Icc.2 ⟨h1, h2⟩)]
      exact h3
  · left
    ext z
    simp only [trace, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact hS ⟨_, h1, h3, h2.trans h4.symm⟩
