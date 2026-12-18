import OMAStatements.S_mo_389353
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389353.main := by
  intro X _ _ f V hV hdec hfin z hz N hcrit r hr ε hε hδ
  rintro ⟨n, y, hy0, hyn, hchain⟩
  set x0 := f^[N] z with hx0def
  have hx0 : f x0 ≠ x0 := by
    intro h
    apply hz
    have hinj : Function.Injective (f^[N]) := Function.Injective.iterate f.injective N
    apply hinj
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact h
  have hab : V (f x0) < V x0 := hdec x0 hx0
  have hbnc : V (f x0) ∉ V '' {p : X | f p = p} := by
    intro hc
    apply hcrit (N + 1) (by omega) _ hc
    rw [Function.iterate_succ_apply']
    exact Set.right_mem_uIcc
  obtain ⟨hr0, hrb⟩ := hr _ hbnc
  set δ := min (min (r (V (f x0))) (r (V x0))) ((V x0 - V (f x0)) / 2) with hδdef
  have hδ1 : δ ≤ r (V (f x0)) := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (V x0 - V (f x0)) / 2 := min_le_right _ _
  have key : ∀ i, i ≤ n → V (y (i + 1)) < V (f x0) + δ := by
    intro i
    induction i with
    | zero =>
      intro _
      have h := hδ _ _ (hchain 0 (Nat.zero_le _))
      rw [hy0] at h
      have := (abs_lt.1 h).1
      linarith
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : V (f (y (k + 1))) < V (f x0) := hrb _ (by linarith)
      have h := hδ _ _ (hchain (k + 1) hk)
      have := (abs_lt.1 h).1
      linarith
  have hfin' := key n le_rfl
  rw [hyn] at hfin'
  linarith
