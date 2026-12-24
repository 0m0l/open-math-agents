import OMAStatements.S_mo_472504
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Credit @bigdegenenergy. -/

namespace OMA.R_mo_472504_R1

open OMA.S_mo_472504 (IsBig nextSubfield tower unitCongruenceElements)

/-- A finite first iterate forces stabilization by finite-dimensional descent. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K],
    FiniteDimensional ℚ (tower (K := K) 1) →
    ∃ n : ℕ, tower (K := K) (n + 1) = tower n

/-- The remaining case: a big algebraic extension with an infinite first iterate. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K],
    IsBig K → ¬ FiniteDimensional ℚ (tower (K := K) 1) →
    ∃ n : ℕ, tower (K := K) (n + 1) = tower n

lemma next_le {K : Type*} [Field K] [Algebra ℚ K]
    (L : IntermediateField ℚ K) : nextSubfield L ≤ L := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨x, _, rfl⟩
  exact x.property

/-- Minimize the degree among the stages starting at the first iterate. -/
theorem finite_first_stabilizes : H1 := by
  classical
  intro K _ _ hfin
  let : FiniteDimensional ℚ (tower (K := K) 1) := hfin
  have step (n : ℕ) : tower (K := K) (n + 1) ≤ tower n := next_le _
  have below (j : ℕ) : tower (K := K) (j + 1) ≤ tower 1 := by
    induction j with
    | zero => exact le_refl _
    | succ j ih => exact (step (j + 1)).trans ih
  have attained : ∃ d : ℕ, ∃ j : ℕ, Module.finrank ℚ (tower (K := K) (j + 1)) = d :=
    ⟨_, 0, rfl⟩
  obtain ⟨j, hj⟩ := Nat.find_spec attained
  let : FiniteDimensional ℚ (tower (K := K) (j + 1)) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion (below j)).toLinearMap
      (IntermediateField.inclusion_injective (below j))
  refine ⟨j + 1, IntermediateField.eq_of_le_of_finrank_eq (step (j + 1)) ?_⟩
  apply le_antisymm (IntermediateField.finrank_le_of_le_right (step (j + 1)))
  rw [hj]
  exact Nat.find_min' attained ⟨j + 1, rfl⟩

private theorem qualifying_map {A B : Type*} [Field A] [Field B] [Algebra ℚ A] [Algebra ℚ B]
    (e : A ≃ₐ[ℚ] B) {a : A} (ha : a ∈ unitCongruenceElements A) :
    e a ∈ unitCongruenceElements B := by
  let g := (e.restrictScalars ℤ).mapIntegralClosure
  obtain ⟨x, rfl, hx⟩ := ha
  refine ⟨g x, AlgEquiv.coe_mapIntegralClosure _ _, ?_⟩
  intro ε
  obtain ⟨δ, w, hw⟩ := hx (ε.map g.symm.toRingEquiv.toMonoidHom)
  refine ⟨δ.map g.toRingEquiv.toMonoidHom, g w, ?_⟩
  have he : g (↑(ε.map g.symm.toRingEquiv.toMonoidHom)) = ↑ε := g.apply_symm_apply _
  change g ↑δ - 1 - (↑ε - 1) * g x = (↑ε - 1) ^ 2 * g w
  simpa only [map_sub, map_one, map_mul, map_pow, he] using congrArg g hw

private theorem next_map {A B : Type*} [Field A] [Field B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (L : IntermediateField ℚ A) :
    (nextSubfield L).map f = nextSubfield (L.map f) := by
  let e := L.equivMap f
  unfold nextSubfield
  rw [IntermediateField.adjoin_map]
  congr 1
  ext b
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨e x, qualifying_map e hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨↑(e.symm y), ⟨e.symm y, qualifying_map e.symm hy, rfl⟩,
      congrArg Subtype.val (e.apply_symm_apply y)⟩

private theorem tower_map {A B : Type*} [Field A] [Field B] [Algebra ℚ A] [Algebra ℚ B]
    (e : A ≃ₐ[ℚ] B) (n : ℕ) : (tower (K := A) n).map e.toAlgHom = tower (K := B) n := by
  induction n with
  | zero =>
    change (⊤ : IntermediateField ℚ A).map e.toAlgHom = ⊤
    rw [← AlgHom.fieldRange_eq_map]
    exact e.fieldRange_eq_top
  | succ n ih =>
    change (nextSubfield (tower n)).map e.toAlgHom = nextSubfield (tower (K := B) n)
    rw [next_map, ih]

private theorem big_map {A B : Type*} [Field A] [Field B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (h : IsBig A) : IsBig B := by
  intro n hn
  obtain ⟨L, hL, hd⟩ := h n hn
  let : FiniteDimensional ℚ L := hL
  let e := (L.equivMap f).toLinearEquiv
  refine ⟨L.map f, e.finiteDimensional, ?_⟩
  rwa [← e.finrank_eq]

theorem main : H1 → H2 → type_of% @OMA.S_mo_472504.main := by
  intro h1 h2 K _ _ _ hbig
  -- A field range in the algebraic closure of ℚ gives a model in Type.
  let f : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let e := f.equivFieldRange
  let B := f.fieldRange
  have hb : IsBig B := big_map e.toAlgHom hbig
  have hs : ∃ n : ℕ, tower (K := B) (n + 1) = tower n := by
    by_cases h : FiniteDimensional ℚ (tower (K := B) 1)
    · exact h1 B h
    · exact h2 B hb h
  obtain ⟨n, hn⟩ := hs
  refine ⟨n, IntermediateField.map_injective e.toAlgHom ?_⟩
  rwa [tower_map e, tower_map e]

end OMA.R_mo_472504_R1
