import OMAStatements.S_mo_234294

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_234294.main := by
  intro m n k l μ hl hμ hln hμn hk hsum
  have hν : ∀ i j : Fin m, i ≤ j → μ i.rev ≤ μ j.rev := by
    intro i j hij
    exact hμ (Fin.rev_le_rev.mpr hij)
  have hsν : ∑ i : Fin m, μ i.rev = ∑ i, μ i :=
    Equiv.sum_comp Fin.revPerm μ
  have hext : (∀ i j : Fin m, j.val = i.val + 1 → n ≤ l i + μ j.rev) →
      ∀ i j : Fin m, i < j → n ≤ l i + μ j.rev := by
    intro h i j hij
    have h1 : i.val + 1 < m := by have := j.isLt; have : i.val < j.val := hij; omega
    have h2 := h i ⟨i.val + 1, h1⟩ rfl
    have h3 := hν ⟨i.val + 1, h1⟩ j (by
      have : i.val < j.val := hij
      exact Fin.mk_le_of_le_val (by omega))
    omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have := h1 i; show l i ≤ n - μ i.rev; omega
    · intro i j hij c a1 a2 a3 a4
      have := hext h2 i j hij
      have a4' : c ≤ n - μ j.rev := a4
      omega
    · show ∑ i : Fin m, (n - μ i.rev - l i) = k
      have e : ∑ i : Fin m, (n - μ i.rev - l i) + ∑ i, l i + ∑ i : Fin m, μ i.rev
          = ∑ _i : Fin m, n := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := h1 i
        omega
      rw [hsν] at e
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e
      omega
  · rintro ⟨h1, h2, -⟩
    refine ⟨fun i => ?_, ?_⟩
    · have : l i ≤ n - μ i.rev := h1 i
      have := hμn i.rev
      omega
    · intro i j hij
      by_contra hc
      have hlt : i < j := by show i.val < j.val; omega
      have a := hν i j hlt.le
      have b := hl hlt.le
      refine h2 i j hlt (l i + 1) (by omega) ?_ (by omega) ?_
      · show l i + 1 ≤ n - μ i.rev; omega
      · show l i + 1 ≤ n - μ j.rev; omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, ?_⟩
    · show (Icc (μ i.rev + i.val + 1) (n + i.val + 1 - l i)).Nonempty
      rw [Finset.nonempty_Icc]
      have := h1 i
      omega
    · intro i j hij
      show Disjoint (Icc (μ i.rev + i.val + 1) (n + i.val + 1 - l i))
        (Icc (μ j.rev + j.val + 1) (n + j.val + 1 - l j))
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_Icc] at hx hx'
      have := hext h2 i j hij
      have : i.val < j.val := hij
      omega
  · rintro ⟨h1, h2⟩
    have hne : ∀ i : Fin m, μ i.rev + i.val + 1 ≤ n + i.val + 1 - l i := by
      intro i
      have := h1 i
      exact Finset.nonempty_Icc.mp this
    refine ⟨fun i => ?_, ?_⟩
    · have := hne i
      omega
    · intro i j hij
      by_contra hc
      have hlt : i < j := by show i.val < j.val; omega
      have a := hν i j hlt.le
      have b := hne j
      have d : Disjoint (Icc (μ i.rev + i.val + 1) (n + i.val + 1 - l i))
        (Icc (μ j.rev + j.val + 1) (n + j.val + 1 - l j)) := h2 i j hlt
      rw [Finset.disjoint_left] at d
      refine d (a := μ j.rev + j.val + 1) ?_ ?_
      · rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_Icc]; omega
