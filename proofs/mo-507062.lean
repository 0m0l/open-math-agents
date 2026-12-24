import OMAStatements.S_mo_507062
import Mathlib

open OMA.S_mo_507062 in
theorem OMA.W224.memPoly (b : Fin 4 → ℝ) (p : ℝ × ℝ) :
    p ∈ poly ![((1:ℝ), (0:ℝ)), (-1, 0), (0, 1), (0, -1)] b ↔
      (p.1 ≤ b 0 ∧ -p.1 ≤ b 1 ∧ p.2 ≤ b 2 ∧ -p.2 ≤ b 3) := by
  simp [poly, dot, Fin.forall_fin_succ]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507062.main) := by
  intro H
  have key := H 4 ![((1:ℝ), (0:ℝ)), (-1, 0), (0, 1), (0, -1)] ![2, -1, 2, -1]
    (OMA.S_mo_507062.poly ![((1:ℝ), (0:ℝ)), (-1, 0), (0, 1), (0, -1)] ![2, -1, 2, -1])
    ⟨((3:ℝ)/2, (3:ℝ)/2), by
      simp [Fin.forall_fin_succ, OMA.S_mo_507062.dot]; norm_num⟩
    (by
      intro i
      fin_cases i
      · refine ⟨(3, 3/2), ?_, ?_⟩
        · simp [OMA.S_mo_507062.dot]; norm_num
        · simp [Fin.forall_fin_succ, OMA.S_mo_507062.dot]; norm_num
      · refine ⟨(0, 3/2), ?_, ?_⟩
        · simp [OMA.S_mo_507062.dot]
        · simp [Fin.forall_fin_succ, OMA.S_mo_507062.dot]; norm_num
      · refine ⟨(3/2, 3), ?_, ?_⟩
        · simp [OMA.S_mo_507062.dot]; norm_num
        · simp [Fin.forall_fin_succ, OMA.S_mo_507062.dot]; norm_num
      · refine ⟨(3/2, 0), ?_, ?_⟩
        · simp [OMA.S_mo_507062.dot]
        · simp [Fin.forall_fin_succ, OMA.S_mo_507062.dot]; norm_num)
    ⟨2, by
      intro p hp
      rw [OMA.W224.memPoly] at hp
      simp at hp
      obtain ⟨h0, h1, h2, h3⟩ := hp
      constructor <;> rw [abs_le] <;> constructor <;> linarith⟩
    (by
      ext p
      constructor
      · intro hp
        exact ⟨p, hp, 0, by intro x hx; simpa using hx, by simp⟩
      · rintro ⟨x, hx, s, hs, rfl⟩
        rw [add_comm]; exact hs x hx)
  obtain ⟨ε, hε, hdec⟩ := key
  set d := min ε 1 with hd
  have hd0 : 0 < d := lt_min hε one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdε : d ≤ ε := min_le_left _ _
  have h := hdec ![d/4, 3*d/4, d/4, 3*d/4] (by
    intro i; fin_cases i <;> simp <;> constructor <;> linarith)
  have hq : ((7:ℝ)/4, (7:ℝ)/4) ∈ OMA.S_mo_507062.poly ![((1:ℝ), (0:ℝ)), (-1, 0), (0, 1), (0, -1)]
      (fun i => (![2, -1, 2, -1] : Fin 4 → ℝ) i * (1 + (![d/4, 3*d/4, d/4, 3*d/4] : Fin 4 → ℝ) i)) := by
    rw [OMA.W224.memPoly]
    simp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  rw [h] at hq
  obtain ⟨x, -, s, hs, -⟩ := hq
  have e1 := hs ((1:ℝ), (1:ℝ)) (by rw [OMA.W224.memPoly]; simp)
  have e2 := hs ((2:ℝ), (2:ℝ)) (by rw [OMA.W224.memPoly]; simp)
  rw [OMA.W224.memPoly] at e1 e2
  simp at e1 e2
  obtain ⟨-, a1, -, -⟩ := e1
  obtain ⟨a2, -, -, -⟩ := e2
  nlinarith
