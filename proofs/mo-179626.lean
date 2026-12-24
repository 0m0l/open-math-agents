import OMAStatements.S_mo_179626
import Mathlib

open OMA.S_mo_179626

namespace OMA.P_mo_179626

def swapAut : Z3PairAut where
  toFun u := (u.2, u.1)
  invFun u := (u.2, u.1)
  left_inv := by decide
  right_inv := by decide
  map_add := by decide

def negYAut : Z3PairAut where
  toFun u := (u.1, z3Add u.2 u.2)
  invFun u := (u.1, z3Add u.2 u.2)
  left_inv := by decide
  right_inv := by decide
  map_add := by decide

def shearAut : Z3PairAut where
  toFun u := (z3Add u.1 u.2, u.2)
  invFun u := (z3Add u.1 (z3Add u.2 u.2), u.2)
  left_inv := by decide
  right_inv := by decide
  map_add := by decide

lemma char_zero (Φ : (Z3 × Z3) → (Z3 × Z3 → Z3))
    (hc : ∀ v, IsZ3Char (Φ v))
    (he : ∀ (g : Z3PairAut) (v w : Z3 × Z3), Φ (g.toFun v) (g.toFun w) = Φ v w) :
    ∀ v w : Z3 × Z3, v ≠ (0, 0) → Φ v w = 0 := by
  let χ := Φ (1, 0)
  have hc' : IsZ3Char χ := hc _
  have hcancel : ∀ a b : Z3, z3Add a b = b → a = 0 := by decide
  have h0 : χ (0, 0) = 0 := hcancel _ _ (hc' (0, 0) (0, 0)).symm
  have hn : χ (0, 2) = χ (0, 1) := he negYAut (1, 0) (0, 1)
  have hs : χ (1, 1) = χ (0, 1) := he shearAut (1, 0) (0, 1)
  have h01 : χ (0, 1) = 0 :=
    hcancel _ _ ((hc' (0, 1) (0, 1)).symm.trans hn)
  have h10 : χ (1, 0) = 0 :=
    hcancel _ _ ((hc' (1, 0) (0, 1)).symm.trans hs)
  have h02 : χ (0, 2) = 0 := hn.trans h01
  have h20 : χ (2, 0) = 0 := by
    calc
      χ (2, 0) = z3Add (χ (1, 0)) (χ (1, 0)) := hc' (1, 0) (1, 0)
      _ = 0 := by rw [h10]; rfl
  have hx (x : Z3) : χ (x, 0) = 0 := by
    fin_cases x
    · exact h0
    · exact h10
    · exact h20
  have hy (y : Z3) : χ (0, y) = 0 := by
    fin_cases y
    · exact h0
    · exact h01
    · exact h02
  have hadd : ∀ x y : Z3, z3PairAdd (x, 0) (0, y) = (x, y) := by decide
  have z10 : ∀ w, Φ (1, 0) w = 0 := by
    rintro ⟨x, y⟩
    change χ (x, y) = 0
    rw [← hadd x y, hc' (x, 0) (0, y), hx, hy]
    rfl
  have step (g : Z3PairAut) (v : Z3 × Z3) (hv : ∀ w, Φ v w = 0) :
      ∀ w, Φ (g.toFun v) w = 0 := by
    intro w
    have h := he g v (g.invFun w)
    rw [g.right_inv] at h
    exact h.trans (hv _)
  have z01 : ∀ w, Φ (0, 1) w = 0 := step swapAut (1, 0) z10
  have z02 : ∀ w, Φ (0, 2) w = 0 := step negYAut (0, 1) z01
  have z20 : ∀ w, Φ (2, 0) w = 0 := step swapAut (0, 2) z02
  have z11 : ∀ w, Φ (1, 1) w = 0 := step shearAut (0, 1) z01
  have z12 : ∀ w, Φ (1, 2) w = 0 := step negYAut (1, 1) z11
  have z21 : ∀ w, Φ (2, 1) w = 0 := step swapAut (1, 2) z12
  have z22 : ∀ w, Φ (2, 2) w = 0 := step negYAut (2, 1) z21
  rintro ⟨x, y⟩ w hv
  fin_cases x <;> fin_cases y
  · exact (hv rfl).elim
  · exact z01 _
  · exact z02 _
  · exact z10 _
  · exact z11 _
  · exact z12 _
  · exact z20 _
  · exact z21 _
  · exact z22 _

end OMA.P_mo_179626

open OMA.P_mo_179626

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_179626.main := by
  refine ⟨char_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ f g x y
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [BinCubic.actS, BinCubic.actT, BinCubic.eval, cubicDisc, sympPairing] <;> ring
  · intro g
    constructor
    · rintro ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ f
      refine ⟨f.a * g.d - f.d * g.a - (f.b * c - f.c * b), ?_⟩
      simp only [sympPairing, hb, hc]
      ring
    · intro h
      obtain ⟨k, hk⟩ := h ⟨0, 0, 1, 0⟩
      obtain ⟨l, hl⟩ := h ⟨0, 1, 0, 0⟩
      refine ⟨⟨k, ?_⟩, ⟨-l, ?_⟩⟩
      · simpa [sympPairing] using hk
      · simp [sympPairing] at hl
        linarith
  · intro a b c d
    refine ⟨⟨-c, b, ?_, ?_⟩, ⟨a + b, a + 2 * b + c, ?_, ?_⟩⟩ <;>
      simp only [dualForm, BinCubic.actS, BinCubic.actT] <;> ring
  · intro R _ f x y
    constructor <;> simp only [quadDisc, hessian, jacobian, cubicDisc, BinCubic.eval, BinQuad.eval] <;> ring
  · intro R _ a b c d x y
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [dualForm, cubicDisc, dualDisc, hessian, dualHessian, quadDisc,
        jacobian, dualJacobian, BinCubic.eval, BinQuad.eval] <;> ring
