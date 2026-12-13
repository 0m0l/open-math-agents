import OMAStatements.S_mo_336313
import Mathlib

namespace OMA.P336313

open Cardinal

lemma padic_le (p : ℕ) [Fact p.Prime] : #ℚ_[p] ≤ 𝔠 := by
  have h1 : #ℚ_[p] ≤ #(CauSeq ℚ (padicNorm p)) :=
    Cardinal.mk_le_of_surjective (f := (CauSeq.Completion.mk : CauSeq ℚ (padicNorm p) → ℚ_[p]))
      (fun x => Quotient.inductionOn x fun a => ⟨a, rfl⟩)
  have h2 : #(CauSeq ℚ (padicNorm p)) ≤ #(ℕ → ℚ) := Cardinal.mk_subtype_le _
  have h3 : #(ℕ → ℚ) = 𝔠 := by
    rw [Cardinal.mk_arrow, Cardinal.mk_eq_aleph0 ℚ, Cardinal.mk_eq_aleph0 ℕ]
    simp
  exact h1.trans (h2.trans h3.le)

lemma padic_ge (p : ℕ) [Fact p.Prime] : 𝔠 ≤ #ℚ_[p] := by
  have : PerfectSpace ℚ_[p] :=
    perfectSpace_iff_forall_not_isolated.2 fun x => NormedField.nhdsNE_neBot x
  obtain ⟨f, -, -, hf⟩ :=
    (PerfectSpace.univ_perfect (α := ℚ_[p])).exists_nat_bool_injection Set.univ_nonempty
  have := Cardinal.mk_le_of_injective hf
  simpa using this

lemma emb (p : ℕ) [Fact p.Prime] : Nonempty (ℚ_[p] →+* ℂ) := by
  have : CharZero (AlgebraicClosure ℚ_[p]) :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective
  have hK1 : #(AlgebraicClosure ℚ_[p]) ≤ #ℚ_[p] :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (AlgebraicClosure ℚ_[p])).trans
      (max_le le_rfl (aleph0_le_continuum.trans (padic_ge p)))
  have hK2 : #ℚ_[p] ≤ #(AlgebraicClosure ℚ_[p]) :=
    Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective
  have hKc : #(AlgebraicClosure ℚ_[p]) = #ℂ := by
    rw [Cardinal.mk_complex]
    exact le_antisymm (hK1.trans (padic_le p)) ((padic_ge p).trans hK2)
  have hK0 : ℵ₀ < #(AlgebraicClosure ℚ_[p]) := by
    rw [hKc, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hK0 (Cardinal.eq.1 hKc)
  exact ⟨(e : AlgebraicClosure ℚ_[p] →+* ℂ).comp (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))⟩

variable {p : ℕ} [Fact p.Prime]

noncomputable def rho (φ : ℚ_[p] →+* ℂ) :
    Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) ℚ_[p]) (Fin 2 → ℂ) where
  toFun g := Matrix.toLin' ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).map φ)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' a b := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul, Matrix.toLin'_mul,
      Module.End.mul_eq_comp]

noncomputable def Uu : Matrix.SpecialLinearGroup (Fin 2) ℚ_[p] := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

noncomputable def Ll : Matrix.SpecialLinearGroup (Fin 2) ℚ_[p] := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

lemma rhoU (φ : ℚ_[p] →+* ℂ) (v : Fin 2 → ℂ) : rho φ Uu v = ![v 0 + v 1, v 1] := by
  ext i; fin_cases i <;>
    simp [rho, Uu, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma rhoL (φ : ℚ_[p] →+* ℂ) (v : Fin 2 → ℂ) : rho φ Ll v = ![v 0, v 0 + v 1] := by
  ext i; fin_cases i <;>
    simp [rho, Ll, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma key (W : Submodule ℂ (Fin 2 → ℂ)) (hU : ∀ v ∈ W, ![v 0 + v 1, v 1] ∈ W)
    (hL : ∀ v ∈ W, ![v 0, v 0 + v 1] ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hsU : ∀ w ∈ W, ![w 1, 0] ∈ W := by
    intro w hw
    have := W.sub_mem (hU w hw) hw
    convert this using 1; ext i; fin_cases i <;> simp
  have hsL : ∀ w ∈ W, ![0, w 0] ∈ W := by
    intro w hw
    have := W.sub_mem (hL w hw) hw
    convert this using 1; ext i; fin_cases i <;> simp
  have hb : ![(1 : ℂ), 0] ∈ W ∧ ![(0 : ℂ), 1] ∈ W := by
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro h0; apply hv0; ext i; fin_cases i <;> simp [h0, h1]
      have e1 : ![(0 : ℂ), 1] ∈ W := by
        have := W.smul_mem (v 0)⁻¹ (hsL v hv)
        convert this using 1; ext i; fin_cases i <;> simp [h0]
      have e0 : ![(1 : ℂ), 0] ∈ W := by
        have := hsU _ e1; simpa using this
      exact ⟨e0, e1⟩
    · have e0 : ![(1 : ℂ), 0] ∈ W := by
        have := W.smul_mem (v 1)⁻¹ (hsU v hv)
        convert this using 1; ext i; fin_cases i <;> simp [h1]
      have e1 : ![(0 : ℂ), 1] ∈ W := by
        have := hsL _ e0; simpa using this
      exact ⟨e0, e1⟩
  rw [eq_top_iff]
  intro x _
  have : x = x 0 • ![(1 : ℂ), 0] + x 1 • ![(0 : ℂ), 1] := by
    ext i; fin_cases i <;> simp
  rw [this]
  exact W.add_mem (W.smul_mem _ hb.1) (W.smul_mem _ hb.2)

lemma irr (φ : ℚ_[p] →+* ℂ) : (rho φ).IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · have h' := congrArg Subrepresentation.toSubmodule h
    exact (bot_ne_top : (⊥ : Submodule ℂ (Fin 2 → ℂ)) ≠ ⊤) h'
  · have := key W.toSubmodule
      (fun v hv => by rw [← rhoU φ]; exact W.apply_mem_toSubmodule Uu hv)
      (fun v hv => by rw [← rhoL φ]; exact W.apply_mem_toSubmodule Ll hv)
    rcases this with h | h
    · left; exact Subrepresentation.toSubmodule_injective h
    · right; exact Subrepresentation.toSubmodule_injective h

end OMA.P336313

open OMA.P336313 in
theorem OMA.solution : type_of% @OMA.S_mo_336313.main := by
  intro p _
  obtain ⟨φ⟩ := emb p
  exact ⟨rho φ, irr φ⟩
