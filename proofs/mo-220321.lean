import OMAStatements.S_mo_220321
open OMA.S_mo_220321 Finset

lemma mo220321_proj_univ {n : ℕ} (A : Finset (Fin n)) :
    proj univ A = univ := by
  ext f
  simp only [proj, mem_image, mem_univ, true_and, iff_true]
  refine ⟨fun j => if h : j ∈ A then f ⟨j, h⟩ else false, ?_⟩
  funext j
  simp [j.2]

lemma mo220321_card_proj_univ {n : ℕ} (A : Finset (Fin n)) :
    (proj univ A).card = 2 ^ A.card := by
  rw [mo220321_proj_univ, card_univ, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_bool]

lemma mo220321_hyp {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) :
    (2 : ℝ) ^ ((1 / 2 : ℝ) * A.card) <
      (proj univ A).card := by
  rw [mo220321_card_proj_univ]
  have hk : (0 : ℝ) < A.card := by positivity
  push_cast
  rw [← Real.rpow_natCast]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220321.main) := by
  intro h
  obtain ⟨M, hM⟩ := h (1 / 2) (by norm_num)
  rcases Nat.eq_zero_or_pos M with rfl | hpos
  · obtain ⟨g, -⟩ := hM 1 univ mo220321_hyp
    exact (g 0).elim0
  · obtain ⟨g, hg⟩ := hM 0 ∅ (fun _ hA => hA.elim fun x _ => x.elim0)
    have := hg ⟨0, hpos⟩
    simp [proj] at this
