import OMAStatements.S_mo_131982
import Mathlib
namespace OMA.P_mo_131982
open Lean.Grind OMA.S_mo_131982
variable {K : Type} [IntModule K]
theorem D_sub (D : K → K) (hadd : ∀ x y, D (x+y) = D x + D y) (x y : K) :
    D (x - y) = D x - D y := by
  have h := hadd (x - y) y
  have e : x - y + y = x := by grind
  rw [e] at h
  grind
theorem D_neg (D : K → K) (h0 : D 0 = 0) (hadd : ∀ x y, D (x+y) = D x + D y) (x : K) :
    D (-x) = -D x := by
  have h := D_sub D hadd 0 x
  have e : (0:K) - x = -x := by grind
  rw [e, h0] at h
  grind
theorem total_dEdge (D : K → K) (h0 : D 0 = 0) (hadd : ∀ x y, D (x+y) = D x + D y)
    (n : Nat) (a b : Nat → K) (m : Nat) :
    total (dEdge D n a b) m = total (edge n a) m - D (total b m) := by
  induction m with
  | zero => simp only [total, h0]; grind
  | succ m ih =>
    simp only [total, ih, dEdge, hadd]
    grind
theorem total_edge (n : Nat) (a : Nat → K) : ∀ i, i ≤ n → total (edge n a) i = a i - a 0 := by
  intro i
  induction i with
  | zero => intro _; simp only [total]; grind
  | succ i ih =>
    intro hi
    simp only [total]
    rw [ih (by omega)]
    have : i ≠ n := by omega
    simp only [edge, this, if_false]
    grind
theorem total_edge_full (n : Nat) (a : Nat → K) : total (edge n a) (n+1) = 0 := by
  simp only [total]
  rw [total_edge n a n le_rfl]
  simp only [edge, if_true]
  grind
theorem total_incl (n : Nat) (c : K) : ∀ i, i ≤ n → total (incl n c) i = 0 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    simp only [total]
    rw [ih (by omega)]
    have : i ≠ n := by omega
    simp only [incl, this, if_false]
    grind
end OMA.P_mo_131982
/-- Make D additive-linear (D_sub, D_neg), then telescoping sums of polygon edges and the
explicit inclusion give each component by induction on the vertex index. -/
theorem OMA.solution : type_of% @OMA.S_mo_131982.main := by
  intro K _ D h0 hadd hDD n a b
  have hsub := OMA.P_mo_131982.D_sub D hadd
  have hneg := OMA.P_mo_131982.D_neg D h0 hadd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [OMA.S_mo_131982.dEdge, OMA.S_mo_131982.edge]
    split <;> simp only [hsub, hDD] <;> grind
  · intro c
    simp only [OMA.S_mo_131982.total]
    rw [OMA.P_mo_131982.total_incl n c n le_rfl]
    simp only [OMA.S_mo_131982.incl, if_true]
    grind
  · rw [OMA.P_mo_131982.total_dEdge D h0 hadd, OMA.P_mo_131982.total_edge_full]
    grind
  · intro x c i
    simp only [OMA.S_mo_131982.dEdge, OMA.S_mo_131982.edge, OMA.S_mo_131982.incl]
    split <;> (try rw [h0]) <;> grind
  · intro i hi
    refine ⟨?_, ?_⟩
    · rw [OMA.P_mo_131982.total_dEdge D h0 hadd, OMA.P_mo_131982.total_edge n a i hi]
      grind
    · simp only [OMA.S_mo_131982.edge, OMA.S_mo_131982.incl]
      split
      · subst i
        simp only [OMA.S_mo_131982.total]
        grind
      · simp only [OMA.S_mo_131982.total]
        grind
  · intro A d f g
    constructor
    · intro h
      refine ⟨fun x => ?_, fun x => ?_⟩
      · have := h x; simp only [Prod.mk.injEq] at this; exact this.1
      · have := h x; simp only [Prod.mk.injEq] at this; grind
    · rintro ⟨h1, h2⟩ x
      simp only [Prod.mk.injEq]
      refine ⟨h1 x, ?_⟩
      have := h2 x; grind
