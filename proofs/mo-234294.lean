import OMAStatements.S_mo_234294
import Mathlib

namespace OMA.Aux234294

open Finset

theorem aux (m n k : ℕ) (l μ : Fin m → ℕ) (hl : Antitone l) (hμ : Antitone μ)
    (hln : ∀ i, l i ≤ n) (hμn : ∀ i, μ i ≤ n)
    (hsum : (∑ i, l i) + (∑ i, μ i) + k = m * n) :
    (((∀ i, μ i.rev + l i ≤ n) ∧
        (∀ i j : Fin m, j.val = i.val + 1 → n ≤ l i + μ j.rev)) ↔
      ((∀ i, l i ≤ n - μ i.rev) ∧
        (∀ i j : Fin m, i < j → ∀ c, l i < c → c ≤ n - μ i.rev → l j < c →
          c ≤ n - μ j.rev → False) ∧
        (∑ i, (n - μ i.rev - l i)) = k)) ∧
    (((∀ i, μ i.rev + l i ≤ n) ∧
        (∀ i j : Fin m, j.val = i.val + 1 → n ≤ l i + μ j.rev)) ↔
      ((∀ i : Fin m, (Icc (μ i.rev + i.val + 1) (n + i.val + 1 - l i)).Nonempty) ∧
        (∀ i j : Fin m, i < j →
          Disjoint (Icc (μ i.rev + i.val + 1) (n + i.val + 1 - l i))
            (Icc (μ j.rev + j.val + 1) (n + j.val + 1 - l j))))) := by
  have hmono : ∀ i j : Fin m, i ≤ j → μ i.rev ≤ μ j.rev :=
    fun i j hij => hμ (Fin.rev_le_rev.mpr hij)
  have hrevsum : ∑ i : Fin m, μ i.rev = ∑ i, μ i := Equiv.sum_comp Fin.revPerm μ
  have hnext : ∀ i j : Fin m, i < j → ∃ i' : Fin m, i'.val = i.val + 1 ∧ i' ≤ j := by
    intro i j hij
    have h1 : i.val < j.val := Fin.lt_def.mp hij
    have h2 := j.isLt
    exact ⟨⟨i.val + 1, by omega⟩, rfl, Fin.le_def.mpr (by simp only []; omega)⟩
  have hpair : (∀ i j : Fin m, j.val = i.val + 1 → n ≤ l i + μ j.rev) →
      ∀ i j : Fin m, i < j → n ≤ l i + μ j.rev := by
    intro h2 i j hij
    obtain ⟨i', hi', hle⟩ := hnext i j hij
    have h3 := h2 i i' hi'
    have h4 := hmono i' j hle
    omega
  constructor
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, ?_, ?_⟩
      · have := h1 i
        omega
      · intro i j hij c hc1 hc2 hc3 hc4
        have := hpair h2 i j hij
        omega
      · have hterm : ∀ i : Fin m, (n - μ i.rev - l i) + l i + μ i.rev = n := fun i => by
          have := h1 i
          omega
        have hs : ∑ i : Fin m, ((n - μ i.rev - l i) + l i + μ i.rev) = m * n := by
          simp only [hterm]
          simp
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hrevsum] at hs
        omega
    · rintro ⟨g1, g2, g3⟩
      refine ⟨fun i => ?_, ?_⟩
      · have := g1 i
        have := hμn i.rev
        omega
      · intro i j hj
        by_contra hcon
        have hij : i < j := Fin.lt_def.mpr (by omega)
        have h1 := hmono i j hij.le
        have h2 : l j ≤ l i := hl hij.le
        have h3 := hμn j.rev
        exact g2 i j hij (n - μ j.rev) (by omega) (by omega) (by omega) le_rfl
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, ?_⟩
      · rw [Finset.nonempty_Icc]
        have := h1 i
        omega
      · intro i j hij
        rw [Finset.disjoint_left]
        intro x hx hx'
        rw [Finset.mem_Icc] at hx hx'
        have h3 := hpair h2 i j hij
        have h4 : i.val < j.val := Fin.lt_def.mp hij
        have h5 := hln i
        omega
    · rintro ⟨g1, g2⟩
      have h1 : ∀ i : Fin m, μ i.rev + l i ≤ n := fun i => by
        have := Finset.nonempty_Icc.mp (g1 i)
        omega
      refine ⟨h1, ?_⟩
      intro i j hj
      by_contra hcon
      have hij : i < j := Fin.lt_def.mpr (by omega)
      have hm := hmono i j hij.le
      have hd := Finset.disjoint_left.mp (g2 i j hij)
      have hj1 := h1 j
      refine hd (a := μ j.rev + j.val + 1) ?_ ?_
      · rw [Finset.mem_Icc]
        constructor <;> omega
      · rw [Finset.mem_Icc]
        constructor <;> omega

end OMA.Aux234294

theorem OMA.solution : type_of% @OMA.S_mo_234294.main := by
  intro m n k l μ hl hμ hln hμn hk hsum
  exact OMA.Aux234294.aux m n k l μ hl hμ hln hμn hsum
