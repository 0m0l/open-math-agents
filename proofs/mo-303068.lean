import OMAStatements.S_mo_303068

open OMA.S_mo_303068
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_303068.main := by
  intro k _ f p
  dsimp only
  let emb : Fin 2 → Fin 4 := Fin.natAdd 2
  let F : MvPolynomial (Fin 4) k := X 0 * X 1 + rename emb f
  change (eval p F = 0 ∧ ∀ i, eval p (pderiv i F) = 0) ↔
    (p 0 = 0 ∧ p 1 = 0 ∧ eval (p ∘ emb) f = 0 ∧
      ∀ j, eval (p ∘ emb) (pderiv j f) = 0)
  have emb_ne_zero : ∀ j, emb j ≠ 0 := by decide
  have emb_ne_one : ∀ j, emb j ≠ 1 := by decide
  have outside (i : Fin 4) (hi : ∀ j, emb j ≠ i) :
      pderiv i (rename emb f) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro h
    obtain ⟨j, _, hj⟩ := mem_vars_rename emb f h
    exact hi j hj
  have at_zero : eval p (pderiv 0 F) = p 1 := by
    simp [F, pderiv_mul, outside 0 emb_ne_zero,
      pderiv_X_of_ne (show (1 : Fin 4) ≠ 0 by decide)]
  have at_one : eval p (pderiv 1 F) = p 0 := by
    simp [F, pderiv_mul, outside 1 emb_ne_one,
      pderiv_X_of_ne (show (0 : Fin 4) ≠ 1 by decide)]
  have at_emb (j : Fin 2) :
      eval p (pderiv (emb j) F) = eval (p ∘ emb) (pderiv j f) := by
    have hinj : Function.Injective emb := Fin.natAdd_injective 2 2
    simp [F, pderiv_mul, pderiv_rename hinj, eval_rename,
      pderiv_X_of_ne (emb_ne_zero j).symm, pderiv_X_of_ne (emb_ne_one j).symm]
  have eval_F : eval p F = p 0 * p 1 + eval (p ∘ emb) f := by
    simp [F, eval_rename]
  constructor
  · rintro ⟨hF, hd⟩
    have h0 : p 0 = 0 := at_one ▸ hd 1
    have h1 : p 1 = 0 := at_zero ▸ hd 0
    refine ⟨h0, h1, ?_, fun j => at_emb j ▸ hd (emb j)⟩
    simpa [eval_F, h0] using hF
  · rintro ⟨h0, h1, hf, hd⟩
    refine ⟨by simp [eval_F, h0, hf], ?_⟩
    have cases_index : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ ∃ j, emb j = i := by decide
    intro i
    rcases cases_index i with rfl | rfl | ⟨j, rfl⟩
    · exact at_zero.trans h1
    · exact at_one.trans h0
    · exact (at_emb j).trans (hd j)
