import OMAStatements.S_arxiv_2601_03437
import Mathlib

open OMA.S_arxiv_2601_03437

theorem OMA.actLetter_fst {n : ℕ} (k : ℕ) (l : ℕ × ℕ) (σ : Equiv.Perm (Fin n)) (e : Fin n → ℕ) :
    (actLetter k l (σ, e)).map Prod.fst = (actLetter k l (σ, 0)).map Prod.fst := by
  simp only [actLetter]
  split_ifs <;> rfl

theorem OMA.zero_act (k : ℕ) (hk1 : 0 < k) (hk2 : k < 3) (s : State 3) :
    act k (some [(2,1),(1,0)]) s = none := by
  obtain ⟨σ, e⟩ := s
  have key : ∀ τ : Equiv.Perm (Fin 3), ((actLetter k (1,0) (τ, (0 : Fin 3 → ℕ))).map Prod.fst).bind
      (fun ρ => (actLetter k (2,1) (ρ, (0 : Fin 3 → ℕ))).map Prod.fst) = none := by
    interval_cases k <;> decide
  simp only [act, List.foldr, Option.bind_some]
  rcases h1 : actLetter k (1,0) (σ, e) with _ | ⟨ρ, e1⟩
  · rfl
  · have hfst := OMA.actLetter_fst k (1,0) σ e
    rw [h1] at hfst
    have k2 := key σ
    rw [← hfst] at k2
    simp only [Option.map_some, Option.bind_some] at k2
    have hfst2 := OMA.actLetter_fst k (2,1) ρ e1
    rw [k2] at hfst2
    simp only [Option.bind_some]
    exact Option.map_eq_none_iff.mp hfst2

-- Invariant of the merged proof: a relation never changes whether a word in context equals [(2,1),(1,0)].
theorem OMA.gen_inv {u v : Operator} (h : Generated 3 u v) (b a : Word) :
    inContext b a u = some [(2,1),(1,0)] ↔ inContext b a v = some [(2,1),(1,0)] := by
  induction h generalizing b a with
  | refl => rfl
  | symm _ ih => exact (ih b a).symm
  | trans _ _ ih1 ih2 => exact (ih1 b a).trans (ih2 b a)
  | context b' a' _ _ _ ih =>
    simpa only [inContext, Option.map_map, Function.comp_def, List.append_assoc] using ih (b ++ b') (a' ++ a)
  | @relation m l r h shift hor ver embed hmono hlt =>
    have hm : m < 4 := by
      by_contra
      have h i j (hj : j < m) (hij : i < j) := hmono (Set.mem_Iio.2 (hij.trans hj)) (Set.mem_Iio.2 hj) hij
      have := h 0 1; have := h 1 2; have := h 2 3; have := hlt 3; omega
    cases h with
    | short hmem =>
      unfold shortRelations at hmem
      repeat' rcases hmem with _ | ⟨_, hmem⟩
      all_goals first | omega | simp only [inContext, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq, iff_false]
      all_goals cases hor <;> cases ver <;> simp [transform, List.append_eq_cons_iff, List.cons_eq_append_iff] <;> omega
    | _ => omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_03437.main) := by
  intro hmain
  have hv : Operator.Valid 3 (some [(2,1),(1,0)]) := by
    simp [Operator.Valid, Word.Valid]
  have hn : Operator.Valid 3 (none : Operator) := trivial
  have heq : Equivalent 3 (some [(2,1),(1,0)]) none := by
    intro k hk1 hk2 s
    rw [OMA.zero_act k hk1 hk2 s]
    rfl
  have hg := (hmain 3 (by norm_num) _ _ hv hn).mp heq
  simpa [inContext] using (OMA.gen_inv hg [] []).mp rfl
