import OMAStatements.S_mo_303082
import Mathlib

-- Problem: mo-303082
-- Upstream: https://mathoverflow.net/questions/303082
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_303082
open MvPowerSeries OMA.S_mo_303082
variable {R : Type*} [CommRing R] {n : ℕ}

noncomputable def shift (a : Fin n → R) (ha : ∀ j, IsNilpotent (a j)) :=
  substAlgHom (R := R) (a := fun j => (X j + C (a j) : MvPowerSeries (Fin n) R))
    (hasSubst_of_constantCoeff_nilpotent (by simpa using ha))

lemma back (a b : Fin n → R) (ha : ∀ j, IsNilpotent (a j))
    (hb : ∀ j, IsNilpotent (b j)) (e : ∀ j, b j + a j = 0)
    (f : MvPowerSeries (Fin n) R) : shift b hb (shift a ha f) = f := by
  unfold shift
  generalize_proofs h k
  rw [substAlgHom_apply, substAlgHom_apply, subst_comp_subst_apply k h]
  simp only [subst_add h, subst_X h, subst_C, add_assoc, ← map_add, e, map_zero, add_zero]
  rw [subst_self, id_eq]

lemma bij (a : Fin n → R) (ha : ∀ j, IsNilpotent (a j)) :
    Function.Bijective (shift a ha) := by
  have hb : ∀ j, IsNilpotent ((-a) j) := fun j => (ha j).neg
  exact ⟨Function.LeftInverse.injective (back a (-a) ha hb (by simp)),
    Function.RightInverse.surjective (back (-a) a hb ha (by simp))⟩

lemma eqX (a : Fin n → R) (ha : ∀ j, IsNilpotent (a j)) (i : Fin n) :
    shift a ha (X i - C (a i)) = X i := by
  rw [map_sub]
  unfold shift
  rw [substAlgHom_X, substAlgHom_apply, subst_C, add_sub_cancel_right]

lemma reg (i : Fin n) :
    Function.Injective (fun f : MvPowerSeries (Fin n) R => X i * f) := by
  intro f g h
  ext d
  have t := congrArg (coeff (d + Finsupp.single i 1)) h
  simpa [MvPowerSeries.X, coeff_monomial_mul] using t

lemma oneDim (a : Fin 1 → R) (ha : ∀ j, IsNilpotent (a j)) :
    sectionIdeal a ha = Ideal.span {sectionEquation a} ∧
    Function.Injective (fun f => sectionEquation a * f) := by
  have hx : shift a ha (sectionEquation a) = X 0 := eqX a ha 0
  constructor
  · ext f
    rw [Ideal.mem_span_singleton]
    change constantCoeff (shift a ha f) = 0 ↔ _
    constructor
    · intro h
      have hd : X 0 ∣ shift a ha f := by
        apply X_dvd_iff.mpr
        intro m hm
        have em : m = 0 := by
          apply Finsupp.ext
          intro i
          rw [Subsingleton.elim i 0]
          exact hm
        rw [em, coeff_zero_eq_constantCoeff_apply, h]
      obtain ⟨g, hg⟩ := hd
      obtain ⟨u, rfl⟩ := (bij a ha).2 g
      exact ⟨u, (bij a ha).1 (by rw [map_mul, hx, hg])⟩
    · rintro ⟨g, rfl⟩
      simp [hx]
  · intro f g h
    apply (bij a ha).1
    apply reg 0
    simpa only [map_mul, hx] using congrArg (shift a ha) h

lemma impossible [Nontrivial R] (i j : Fin n) (hne : j ≠ i)
    (f g h : MvPowerSeries (Fin n) R) (hf : constantCoeff f = 0)
    (eg : X i = f * g) (eh : X j = f * h) : False := by
  have t : X i * h = X j * g := by rw [eg, eh, mul_right_comm]
  have z := congrArg (fun u => constantCoeff (pderiv R i u)) t
  have hz : constantCoeff h = 0 := by
    simpa [Derivation.leibniz, smul_eq_mul, pderiv_X_self, pderiv_X_of_ne hne] using z
  have w := congrArg (fun u => constantCoeff (pderiv R j u)) eh
  simp [Derivation.leibniz, smul_eq_mul, pderiv_X_self, hf, hz] at w

end OMA.Aux_mo_303082

open OMA.Aux_mo_303082 OMA.S_mo_303082 MvPowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_303082.main := by
  intro R inst
  refine ⟨oneDim, ?_, ?_⟩
  · intro ι s a ha
    constructor
    · simp_rw [fun i => (oneDim (a i) (ha i)).1]
      exact Ideal.prod_span_singleton _ _
    · classical
      induction s using Finset.induction_on with
      | empty => simp [Function.Injective]
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        intro f g h
        simp only [mul_assoc] at h
        exact ih ((oneDim (a i) (ha i)).2 h)
  · intro nt n hn a ha
    rintro ⟨f, hf⟩
    have hz : constantCoeff (shift a ha f) = 0 := by
      change f ∈ sectionIdeal a ha
      rw [hf]
      exact Ideal.subset_span (by simp)
    have hd (i : Fin n) : shift a ha f ∣ X i := by
      have hm : X i - C (a i) ∈ sectionIdeal a ha := by
        change constantCoeff (shift a ha (X i - C (a i))) = 0
        rw [eqX, constantCoeff_X]
      rw [hf, Ideal.mem_span_singleton] at hm
      rw [← eqX a ha i]
      exact map_dvd (shift a ha) hm
    obtain ⟨g, hg⟩ := hd ⟨0, by omega⟩
    obtain ⟨h, hh⟩ := hd ⟨1, by omega⟩
    exact impossible _ _ (by simp) _ _ _ hz hg hh
