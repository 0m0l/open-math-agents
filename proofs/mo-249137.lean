import OMAStatements.S_mo_249137
import Mathlib

open OMA.S_mo_249137

theorem unit249137 {a : ℕ} (i : Fin a) (x : Coloring a) : unitRow i ⬝ᵥ x = x i := by
  simp [unitRow, dotProduct]

theorem kerCard249137 {a : ℕ} (rows : List (Coloring a)) :
    ((Finset.univ.filter (fun x : Coloring a => ∀ r ∈ rows, r ⬝ᵥ x = 0)).card : ℤ) =
      3 ^ (a - Matrix.rank (fun i : Fin rows.length => rows.get i :
        Matrix (Fin rows.length) (Fin a) (ZMod 3))) := by
  classical
  set M : Matrix (Fin rows.length) (Fin a) (ZMod 3) := fun i => rows.get i with hM
  have hset : Finset.univ.filter (fun x : Coloring a => ∀ r ∈ rows, r ⬝ᵥ x = 0) =
      (LinearMap.ker M.mulVecLin : Set (Coloring a)).toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, SetLike.mem_coe,
      LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h
      ext i
      exact h _ (List.get_mem rows i)
    · intro h r hr
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hr
      exact congrFun h i
  rw [hset, Set.toFinset_card]
  have hc := Module.card_eq_pow_finrank (K := ZMod 3) (V := LinearMap.ker M.mulVecLin)
  rw [ZMod.card] at hc
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hr : M.rank = Module.finrank (ZMod 3) (LinearMap.range M.mulVecLin) := rfl
  rw [← hr] at hrn
  have : Module.finrank (ZMod 3) (LinearMap.ker M.mulVecLin) = a - M.rank := by omega
  rw [← this]
  exact_mod_cast hc

theorem vert249137 (a b c : ZMod 3) :
    Function.Injective ![a, b, c] ↔ (a + b + c = 0 ∧ ¬ (a = b ∧ a = c)) := by
  revert a b c
  decide

theorem cross249137 (a b c : ZMod 3) :
    ((a = b ∧ b = c) ∨ Function.Injective ![a, b, c]) ↔ b + c - 2 • a = 0 := by
  revert a b c
  decide

theorem vec249137 {a : ℕ} (x : Coloring a) (p : ArcTriple a) :
    (fun j => x (p j)) = ![x (p 0), x (p 1), x (p 2)] := by
  funext j
  fin_cases j <;> rfl

theorem crossdot249137 {a : ℕ} (x : Coloring a) (p : ArcTriple a) :
    crossRow p ⬝ᵥ x = x (p 1) + x (p 2) - 2 • x (p 0) := by
  rw [crossRow, sub_dotProduct, add_dotProduct, smul_dotProduct, unit249137, unit249137, unit249137]

theorem vertdot249137 {a : ℕ} (x : Coloring a) (p : ArcTriple a) :
    vertexRow p ⬝ᵥ x = x (p 0) + x (p 1) + x (p 2) := by
  simp [vertexRow, add_dotProduct, unit249137]

theorem OMA.solution : type_of% @OMA.S_mo_249137.main := by
  classical
  intro a v c vertices crossings
  let Lin : Coloring a → Prop := fun x =>
    (∀ i, crossRow (crossings i) ⬝ᵥ x = 0) ∧ (∀ i, vertexRow (vertices i) ⬝ᵥ x = 0)
  let E : Fin v → Finset (Coloring a) := fun i => Finset.univ.filter (fun x =>
    x (vertices i 0) = x (vertices i 1) ∧ x (vertices i 0) = x (vertices i 2))
  have hcol : ∀ x, IsColoring vertices crossings x ↔ Lin x ∧ ∀ i,
      ¬ (x (vertices i 0) = x (vertices i 1) ∧ x (vertices i 0) = x (vertices i 2)) := by
    intro x
    simp only [IsColoring, Lin, crossdot249137, vertdot249137, vec249137, cross249137]
    simp only [vert249137]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, fun i => (h1 i).1⟩, fun i => (h1 i).2⟩
    · rintro ⟨⟨h2, h3⟩, h4⟩
      exact ⟨fun i => ⟨h3 i, h4 i⟩, h2⟩
  have hrows : ∀ (t : Finset (Fin v)) x, (∀ r ∈ constraintRows vertices crossings t, r ⬝ᵥ x = 0) ↔
      Lin x ∧ ∀ i ∈ t, (x (vertices i 0) = x (vertices i 1) ∧ x (vertices i 0) = x (vertices i 2)) := by
    intro t x
    simp only [constraintRows, List.forall_mem_append, List.forall_mem_ofFn_iff, List.mem_flatMap,
      Finset.mem_toList, Lin]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, h2⟩, fun i hi => ?_⟩
      have e1 := h3 (unitRow (vertices i 0) - unitRow (vertices i 1)) ⟨i, hi, by simp⟩
      have e2 := h3 (unitRow (vertices i 0) - unitRow (vertices i 2)) ⟨i, hi, by simp⟩
      simp only [sub_dotProduct, unit249137, sub_eq_zero] at e1 e2
      exact ⟨e1, e2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      rintro r ⟨i, hi, hr⟩
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      obtain ⟨e1, e2⟩ := h3 i hi
      rcases hr with rfl | rfl
      · rw [sub_dotProduct, unit249137, unit249137, e1, sub_self]
      · rw [sub_dotProduct, unit249137, unit249137, e2, sub_self]
  have key : ∀ t : Finset (Fin v), (∑ x ∈ t.inf E, (if Lin x then (1:ℤ) else 0)) =
      3 ^ (a - constraintRank vertices crossings t) := by
    intro t
    have hk := kerCard249137 (constraintRows vertices crossings t)
    simp only [constraintRank]
    rw [← hk, Finset.sum_boole]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_inf, Finset.mem_univ, true_and, E, hrows t x]
    tauto
  have lhs : (Nat.card {x // IsColoring vertices crossings x} : ℤ) =
      ∑ x ∈ Finset.univ.inf (fun i => (E i)ᶜ), (if Lin x then (1:ℤ) else 0) := by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_inf, Finset.mem_univ, true_and, Finset.mem_compl, E,
      hcol x]
    tauto
  rw [lhs, Finset.inclusion_exclusion_sum_inf_compl]
  apply Finset.sum_congr rfl
  intro t _
  rw [key t, smul_eq_mul]
