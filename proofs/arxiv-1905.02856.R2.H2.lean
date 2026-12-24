import OMAReductions.R_arxiv_1905_02856_R2

-- Credit: @longvvy

open Finset

namespace OMA.P_arxiv_1905_02856_R2_H2

private lemma update_quad_le {V : Type} [DecidableEq V] (E : Finset (V × V))
    (hloop : ∀ e ∈ E, e.1 ≠ e.2) (z : V → ℝ) (v : V) (hv : |z v| ≤ 2) :
    ∃ c : ℝ, (c = 2 ∨ c = -2) ∧
      ∑ e ∈ E, Function.update z v c e.1 * Function.update z v c e.2 ≤
        ∑ e ∈ E, z e.1 * z e.2 := by
  let A : ℝ := ∑ e ∈ E,
    if e.1 = v then z e.2 else if e.2 = v then z e.1 else 0
  let C : ℝ := ∑ e ∈ E,
    if e.1 = v ∨ e.2 = v then 0 else z e.1 * z e.2
  have heval : ∀ x : ℝ,
      ∑ e ∈ E, Function.update z v x e.1 * Function.update z v x e.2 = A * x + C := by
    intro x
    dsimp only [A, C]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have hne : e.1 ≠ e.2 := hloop e he
    by_cases h1 : e.1 = v
    · have h2 : e.2 ≠ v := fun h => hne (h1.trans h.symm)
      simp [h1, h2, Function.update_of_ne, mul_comm]
    · by_cases h2 : e.2 = v
      · simp [h1, h2, Function.update_of_ne]
      · simp [h1, h2, Function.update_of_ne]
  have hbase : ∑ e ∈ E, z e.1 * z e.2 = A * z v + C := by
    simpa [Function.update_eq_self] using heval (z v)
  have hbounds := abs_le.mp hv
  by_cases hA : 0 ≤ A
  · refine ⟨-2, Or.inr rfl, ?_⟩
    rw [heval (-2), hbase]
    nlinarith
  · refine ⟨2, Or.inl rfl, ?_⟩
    rw [heval 2, hbase]
    nlinarith

end OMA.P_arxiv_1905_02856_R2_H2

theorem OMA.solution : OMA.R_arxiv_1905_02856_R2.H2 := by
  classical
  open OMA.P_arxiv_1905_02856_R2_H2 in
  intro V _ E hloop z hz
  have hstep : ∀ S : Finset V, ∃ w : V → ℝ,
      (∀ i ∈ S, w i = 2 ∨ w i = -2) ∧
      (∀ i, |w i| ≤ 2) ∧
      ∑ e ∈ E, w e.1 * w e.2 ≤ ∑ e ∈ E, z e.1 * z e.2 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨z, by simp, hz, le_rfl⟩
    | @insert v S hvS ih =>
      obtain ⟨w, hwS, hwb, hwsum⟩ := ih
      obtain ⟨c, hc, hcsum⟩ := update_quad_le E hloop w v (hwb v)
      refine ⟨Function.update w v c, ?_, ?_, hcsum.trans hwsum⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · simpa using hc
        · have hne : i ≠ v := fun h => hvS (h ▸ hiS)
          simpa [Function.update_of_ne hne] using hwS i hiS
      · intro i
        by_cases hiv : i = v
        · subst hiv
          rcases hc with rfl | rfl <;> norm_num
        · simpa [Function.update_of_ne hiv] using hwb i
  obtain ⟨w, hw_corner, _, hw_le⟩ := hstep Finset.univ
  let side : V → Bool := fun i => decide (w i = 2)
  refine ⟨side, ?_⟩
  have hval : ∀ i, w i = if side i then (2 : ℝ) else -2 := by
    intro i
    rcases hw_corner i (Finset.mem_univ i) with h2 | hm2
    · simp [side, h2]
    · simp [side, hm2]
  have hsum_eq : ∑ e ∈ E, w e.1 * w e.2 =
      4 * (E.card : ℝ) - 8 * ((E.filter (fun e => side e.1 ≠ side e.2)).card : ℝ) := by
    have hterm : ∀ e ∈ E, w e.1 * w e.2 =
        (4 : ℝ) - if side e.1 ≠ side e.2 then 8 else 0 := by
      intro e _
      rw [hval e.1, hval e.2]
      cases side e.1 <;> cases side e.2 <;> norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith
