import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R3

open ComplexityTheory BitstringEncoding
open scoped Classical

/- Independent bit queries for a function injective on every length slice.
The output length may vary. The inverter receives the original length in
unary. The hardness assumption is worst-case and has no advice.
Unlike a prefix search, the queries never depend on earlier answers. -/

-- Monomial time conversion adapted from @zxcipo753, PR #286680.
lemma machine_time (D : List Bool → Bool) (M : Turing.TM2ComputableAux Bool Bool)
    (c : ℕ) (h : ∀ x : List Bool, Nonempty (Turing.TM2OutputsInTime M.tm
      (List.map M.inputAlphabet.invFun (BitstringEncoding.bitEncode x))
      (some (List.map M.outputAlphabet.invFun [D x])) ((x.length + 2) ^ c))) :
    IsPolyTime D := by
  have bound (x : List Bool) : x.length ≤ (BitstringEncoding.bitEncode x).length := by
    induction x with
    | nil => exact le_rfl
    | cons b t ih =>
      change t.length + 1 ≤ (true :: b :: false :: BitstringEncoding.bitEncode t).length
      simp only [List.length_cons]
      omega
  refine ⟨⟨M, (Polynomial.X + Polynomial.C 2) ^ c, fun x => ?_⟩⟩
  let run := Classical.choice (h x)
  refine ⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩
  rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (bound x) 2) c

def H1 : Prop :=
  ∃ F : List Bool → List Bool, IsPolyTime F ∧
    (∀ x y, x.length = y.length → F x = F y → x = y) ∧
    ∀ I : List Bool × List Bool → List Bool, IsPolyTime I →
      ∃ x, I (F x, List.replicate x.length true) ≠ x

def H2 : Prop :=
  ∀ F : List Bool → List Bool, IsPolyTime F →
    IsPolyTime (fun p : List Bool × List Bool =>
      let split := fun raw => (undelimit raw).getD ([],[])
      let a := split p.1
      let b := split a.2
      let w := p.2.take a.1.length
      decide (p.2.length = p.1.length + 1) && decide (F w = b.1) &&
        w[b.2.length]?.getD false)

def H3 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTime D →
    IsPolyTime (fun p : List Bool × List Bool =>
      List.ofFn fun i : Fin p.2.length =>
        D (delimit p.2 ++ (delimit p.1 ++ List.replicate i.val true)))

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1.H2 := by
  rintro ⟨F, fast, inj, hard⟩ verify gather
  let split := fun raw => (undelimit raw).getD ([],[])
  let V := fun p : List Bool × List Bool =>
    let a := split p.1
    let b := split a.2
    let w := p.2.take a.1.length
    decide (p.2.length = p.1.length + 1) && decide (F w = b.1) &&
      w[b.2.length]?.getD false
  let D := fun z : List Bool =>
    if ∃ w : Fin (z.length ^ 1 + 1) → Bool, V (z,List.ofFn w) = true then true else false
  refine ⟨1,V,verify F fast,?_,?_⟩
  · intro z w hw
    simp only [V, Bool.and_eq_true, decide_eq_true_eq] at hw
    simpa using hw.1.1
  intro M c
  by_contra! h
  have hd : IsPolyTime D := machine_time D M c h
  obtain ⟨x,hx⟩ := hard _ (gather D hd)
  apply hx
  let width := List.replicate x.length true
  change (List.ofFn fun i : Fin width.length =>
    D (delimit width ++ (delimit (F x) ++ List.replicate i.val true))) = x
  have wl : width.length = x.length := List.length_replicate
  apply List.ext_getElem
  · simp [wl]
  intro i hi hj
  rw [List.getElem_ofFn]
  let z := delimit width ++ (delimit (F x) ++ List.replicate i true)
  have bound : x.length ≤ z.length ^ 1 + 1 := by
    simp only [z, List.length_append, length_delimit, wl, pow_one]
    omega
  have spec (w : List Bool) (hw : w.length = z.length ^ 1 + 1) :
      V (z,w) = true ↔ F (w.take x.length) = F x ∧
        (w.take x.length)[i]?.getD false = true := by
    have hlen : w.length = z.length + 1 := by simpa using hw
    simp [V, hlen, z, split, wl]
  change D z = x[i]
  apply Bool.eq_iff_iff.mpr
  simp only [D, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
  constructor
  · rintro ⟨w,hw⟩
    have size : (List.ofFn w).length = z.length ^ 1 + 1 := List.length_ofFn
    obtain ⟨eq,bit⟩ := (spec _ size).mp hw
    have same : (List.ofFn w).take x.length = x :=
      inj _ _ (by rw [List.length_take, size, min_eq_left bound]) eq
    rw [same, List.getElem?_eq_getElem hj] at bit
    exact bit
  · intro bit
    let pad := x ++ List.replicate (z.length ^ 1 + 1 - x.length) false
    have size : pad.length = z.length ^ 1 + 1 := by
      simp only [pad, List.length_append, List.length_replicate]
      omega
    have repr : ∃ w : Fin (z.length ^ 1 + 1) → Bool, List.ofFn w = pad := by
      exact ⟨fun j => pad[j.val]'(by omega), by
        apply List.ext_getElem
        · simp [size]
        · intro j h1 h2; simp only [List.getElem_ofFn]⟩
    obtain ⟨w,hw⟩ := repr
    refine ⟨w,?_⟩
    rw [hw, spec pad size]
    simp [pad, List.getElem?_eq_getElem hj, bit]

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R3
