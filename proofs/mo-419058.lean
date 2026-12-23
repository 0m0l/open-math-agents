import OMAStatements.S_mo_419058
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.RingDivision

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419058.main) := by
  intro h
  obtain ⟨e⟩ := h ℚ
  let g : Polynomial (Polynomial ℚ) := e 1
  have hg : (g.eval 0).eval 0 = 0 := (e 1).property
  have divides (p : OMA.S_mo_419058.originIdeal ℚ) :
      g ∣ (p : Polynomial (Polynomial ℚ)) := by
    refine ⟨e.symm p, ?_⟩
    have he := congrArg Subtype.val (e.map_smul (e.symm p) 1)
    simpa [g, smul_eq_mul, mul_comm] using he
  have hX : (X : Polynomial (Polynomial ℚ)) ∈ OMA.S_mo_419058.originIdeal ℚ := by
    change ((X : Polynomial (Polynomial ℚ)).eval 0).eval 0 = 0
    simp
  have hC : C (X : Polynomial ℚ) ∈ OMA.S_mo_419058.originIdeal ℚ := by
    change ((C (X : Polynomial ℚ)).eval 0).eval 0 = 0
    simp
  obtain ⟨a, ha⟩ := divides ⟨_, hC⟩
  have hga : (X : Polynomial ℚ) = g.eval 0 * a.eval 0 := by
    simpa only [eval_C, eval_mul] using
      congrArg (fun p : Polynomial (Polynomial ℚ) => p.eval 0) ha
  have hg₀ : g.eval 0 ≠ 0 := by
    intro hz
    simp [hz] at hga
  obtain ⟨b, hb⟩ := divides ⟨_, hX⟩
  rcases (irreducible_X : Irreducible (X : Polynomial (Polynomial ℚ))).isUnit_or_isUnit hb with
    hu | hu
  · have hv := (hu.map (evalRingHom 0)).map (evalRingHom 0)
    change IsUnit ((g.eval 0).eval 0) at hv
    simp [hg] at hv
  · have hz : (0 : Polynomial ℚ) = g.eval 0 * b.eval 0 := by
      simpa only [eval_X, eval_mul] using
        congrArg (fun p : Polynomial (Polynomial ℚ) => p.eval 0) hb
    have hb₀ := (mul_eq_zero.mp hz.symm).resolve_left hg₀
    have hv := hu.map (evalRingHom 0)
    change IsUnit (b.eval 0) at hv
    simp [hb₀] at hv
