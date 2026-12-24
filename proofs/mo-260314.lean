import OMAStatements.S_mo_260314
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
Compare the contraction invariants of vectors and covectors in Kraft and
Procesi, Classical Invariant Theory: A Primer, section on the First
Fundamental Theorem for GL. Here the covariant slots belong to a single
bilinear form. We give a direct proof with a section on the frame locus
and an extension argument along scalar translates of any matrix.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_260314

open Matrix MvPolynomial

variable {n : ℕ}

private theorem act_mul (g h : (Mat n)ˣ) (x : Mat n × Mat n) :
    act (g * h) x = act g (act h x) := by
  simp only [act, Units.val_mul, _root_.mul_inv_rev, transpose_mul, mul_assoc]

private theorem unchanged (g : (Mat n)ˣ) (x : Mat n × Mat n) :
    gram (act g x) = gram x := by
  have left : (g : Mat n)ᵀ * (↑(g⁻¹) : Mat n)ᵀ = 1 := by
    rw [← transpose_mul, Units.inv_mul, transpose_one]
  have right : (↑(g⁻¹) : Mat n) * ((g : Mat n) * x.1) = x.1 := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  simp only [gram, act, transpose_mul, mul_assoc]
  rw [right, ← mul_assoc (g : Mat n)ᵀ, left, one_mul]

private theorem section_eq (B : Mat n) : gram (1, B) = B := by
  simp [gram]

private theorem normalize (u : (Mat n)ˣ) (S : Mat n) :
    act u⁻¹ ((u : Mat n), S) = (1, gram ((u : Mat n), S)) := by
  simp [act, gram]

private theorem restrict_regular {f : Mat n × Mat n → ℂ} (hf : RegularPair f) :
    Regular (fun B => f (1, B)) := by
  obtain ⟨p, hp⟩ := hf
  let s : ((Fin n × Fin n) ⊕ (Fin n × Fin n)) → MvPolynomial (Fin n × Fin n) ℂ :=
    Sum.elim (fun i => C (entry (1 : Mat n) i)) X
  refine ⟨bind₁ s p, fun B => ?_⟩
  have e : (fun i => aeval (entry B) (s i)) = pairEntry (1, B) := by
    funext i
    cases i <;> simp [s, pairEntry]
  change f (1, B) = _
  rw [hp, aeval_bind₁, e]

private theorem pull_regular {F : Mat n → ℂ} (hF : Regular F) :
    RegularPair (fun x => F (gram x)) := by
  obtain ⟨p, hp⟩ := hF
  let q (i : Fin n × Fin n) : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ :=
    ∑ k : Fin n, (∑ j : Fin n, X (.inl (j, i.1)) * X (.inr (j, k))) * X (.inl (k, i.2))
  refine ⟨bind₁ q p, fun x => ?_⟩
  have e : (fun i => aeval (pairEntry x) (q i)) = entry (gram x) := by
    funext i
    simp [q, pairEntry, entry, gram, Matrix.mul_apply]
  change F (gram x) = _
  rw [hp, aeval_bind₁, e]

private theorem regular_continuous {f : Mat n × Mat n → ℂ} (hf : RegularPair f) :
    Continuous f := by
  obtain ⟨p, hp⟩ := hf
  have hc : Continuous (pairEntry (n := n)) := by
    apply continuous_pi
    intro i
    cases i with
    | inl a => exact continuous_fst.matrix_elem a.1 a.2
    | inr a => exact continuous_snd.matrix_elem a.1 a.2
  rw [funext hp]
  exact p.continuous_eval.comp hc

private theorem factor {f : Mat n × Mat n → ℂ} (hf : RegularPair f)
    (hinv : ∀ (g : (Mat n)ˣ) x, f (act g x) = f x) (x : Mat n × Mat n) :
    f x = f (1, gram x) := by
  obtain ⟨A, S⟩ := x
  let curve (t : ℂ) : Mat n × Mat n := (Matrix.scalar _ t - -A, S)
  have hc : Continuous curve := by
    have hs : Continuous (fun t : ℂ => Matrix.scalar (Fin n) t) := by
      simp only [Matrix.scalar_apply]
      exact Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id)
    exact (hs.sub continuous_const).prodMk continuous_const
  let E := {t : ℂ | (-A).charpoly.IsRoot t}
  have hd : Dense (Set.univ \ E) :=
    dense_univ.sdiff_finite (Polynomial.finite_setOfPred_isRoot (-A).charpoly_monic.ne_zero)
  let f' (z : Mat n × Mat n) := f (1, gram z)
  have he : Set.EqOn (f ∘ curve) (f' ∘ curve) (Set.univ \ E) := by
    intro t ht
    have hu : IsUnit (Matrix.scalar (Fin n) t - -A) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← Matrix.eval_charpoly]
      exact ht.2
    have h := (hinv hu.unit⁻¹ ((hu.unit : Mat n), S)).symm
    rw [normalize] at h
    exact h
  have h0 := he.closure ((regular_continuous hf).comp hc)
    ((regular_continuous (pull_regular (restrict_regular hf))).comp hc) (hd (0 : ℂ))
  simpa [Function.comp, curve, f'] using h0

private theorem fibers (x y : Mat n × Mat n) (hx : IsUnit x.1) (hy : IsUnit y.1) :
    gram x = gram y ↔ ∃! g : (Mat n)ˣ, act g x = y := by
  constructor
  · intro h
    have nx : act hx.unit⁻¹ x = (1, gram x) := normalize hx.unit x.2
    have ny : act hy.unit⁻¹ y = (1, gram y) := normalize hy.unit y.2
    refine ⟨hy.unit * hx.unit⁻¹, ?_, ?_⟩
    · change act (hy.unit * hx.unit⁻¹) x = y
      rw [act_mul, nx, h, ← ny, ← act_mul, mul_inv_cancel]
      simp [act]
    · intro g hg
      apply Units.ext
      change (g : Mat n) = y.1 * (↑(hx.unit⁻¹) : Mat n)
      have h₁ : (g : Mat n) * (hx.unit : Mat n) = y.1 := congrArg Prod.fst hg
      rw [← h₁, mul_assoc, Units.mul_inv, mul_one]
  · rintro ⟨g, rfl, _⟩
    exact (unchanged _ _).symm

end OMA.S_mo_260314

open OMA.S_mo_260314

theorem OMA.solution : type_of% @OMA.S_mo_260314.main := by
  intro n
  refine ⟨?_, act_mul, ?_, ?_, unchanged, section_eq, ?_, fibers⟩
  · intro x
    simp [act]
  · intro g x y
    simp [act, mul_add, add_mul]
  · intro g z x
    simp [act]
  · intro f
    constructor
    · rintro ⟨hf, h⟩
      refine ⟨fun B => f (1, B), ⟨restrict_regular hf, factor hf h⟩, ?_⟩
      intro F hF
      funext B
      simpa only [section_eq] using (hF.2 (1, B)).symm
    · rintro ⟨F, ⟨hF, he⟩, _⟩
      refine ⟨?_, fun g x => ?_⟩
      · rw [funext he]
        exact pull_regular hF
      · rw [he, he, unchanged]
