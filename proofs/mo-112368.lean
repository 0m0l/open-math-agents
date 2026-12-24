import OMAStatements.S_mo_112368
import Mathlib

-- Problem: mo-112368
-- Upstream: https://mathoverflow.net/questions/112368
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Matrix OMA.S_mo_112368
open scoped ComplexOrder MatrixOrder

namespace OMA.Aux_mo_112368

variable {n r d : ℕ}

lemma block_eq (X T : Fin r → Mat n) (Y K : Fin d → Mat n)
    (a b p q : Fin n) :
    completion X T Y K (a,p) (b,q) =
      ((∑ i, T i q p • X i) + ∑ j, K j p q • Y j) a b := by
  simp [completion, Matrix.sum_apply, kroneckerMap_apply, mul_comm]

lemma gram_kraus (B : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (a b p q : Fin n) :
    (B * Bᴴ) (a,p) (b,q) =
      kraus (fun k => Matrix.of fun x y => B (x,y) k) (single p q 1) a b := by
  simp [kraus, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply,
    ite_and, mul_ite, ite_mul]

lemma coeff (X T : Fin r → Mat n) (Y : Fin d → Mat n)
    (hx : ∀ i i', pairing (X i) (T i') = if i = i' then 1 else 0)
    (hy : ∀ j i, pairing (Y j) (T i) = 0)
    (c : Fin r → ℂ) (e : Fin d → ℂ) (i : Fin r) :
    pairing ((∑ l, c l • X l) + ∑ j, e j • Y j) (T i) = c i := by
  unfold pairing at *
  simp [add_mul, Finset.sum_mul, trace_add, trace_sum,
    trace_smul, hx, hy]

end OMA.Aux_mo_112368

open OMA.Aux_mo_112368

theorem OMA.solution : type_of% @OMA.S_mo_112368.main := by
  intro n r d X T Y U _ _ _ _ hx hy _ _ _
  constructor
  · rintro ⟨K, hK⟩
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.nonneg
    refine ⟨fun k => Matrix.of fun x y => Bᴴ (x,y) k, ?_⟩
    intro p q
    have he : kraus (fun k => Matrix.of fun x y => Bᴴ (x,y) k) (single p q 1) =
        (∑ i, T i q p • X i) + ∑ j, K j p q • Y j := by
      ext a b
      rw [← gram_kraus, conjTranspose_conjTranspose, ← block_eq, hB]
      rfl
    rw [he]
    exact ⟨⟨_, _, rfl⟩, coeff X T Y hx hy _ _⟩
  · rintro ⟨W, hW⟩
    choose c e hc using fun p q => (hW p q).1
    let K : Fin d → Mat n := fun j => Matrix.of fun p q => e p q j
    let B := Matrix.of fun (z : Fin n × Fin n) k => W k z.1 z.2
    have he : completion X T Y K = B * Bᴴ := by
      ext ⟨a,p⟩ ⟨b,q⟩
      rw [block_eq, gram_kraus]
      change _ = kraus W (single p q 1) a b
      have ht : c p q = fun i => T i q p := by
        funext i
        rw [← (hW p q).2 i, hc, coeff X T Y hx hy]
      rw [hc, ht]
      rfl
    exact ⟨K, he.symm ▸ posSemidef_self_mul_conjTranspose B⟩
