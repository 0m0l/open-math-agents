import OMAStatements.S_mo_126277
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.LinearAlgebra.LinearIndependent.Basic

open OMA.S_mo_126277

namespace OMA.P_mo_126277

abbrev asField (F : OMA.S_mo_126277.Field) [DecidableEq F.K] : _root_.Field F.K := by
  letI : Add F.K := ⟨F.add⟩
  letI : Mul F.K := ⟨F.mul⟩
  letI : Neg F.K := ⟨F.neg⟩
  letI : Zero F.K := ⟨F.zero⟩
  letI : One F.K := ⟨F.one⟩
  letI : Inv F.K := ⟨fun x => if x = F.zero then F.zero else F.inv x⟩
  refine _root_.Field.ofMinimalAxioms F.K F.add_assoc F.zero_add F.neg_add
    F.mul_assoc F.mul_comm F.one_mul ?_ ?_ F.left_distrib ⟨_, _, F.zero_ne_one⟩
  · intro x hx
    change x ≠ F.zero at hx
    change F.mul x (if x = F.zero then F.zero else F.inv x) = F.one
    rw [if_neg hx, F.mul_comm]
    exact F.inv_mul x hx
  · change (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero
    exact if_pos rfl

abbrev withOne (M : OMA.S_mo_126277.Monoid) : MulOneClass (Option M.M) where
  one := none
  mul x y := match x, y with
    | none, y => y
    | some x, none => some x
    | some x, some y => some (M.mul x y)
  one_mul _ := rfl
  mul_one x := by cases x <;> rfl

def extendChar {M : OMA.S_mo_126277.Monoid} {F : OMA.S_mo_126277.Field}
    [DecidableEq F.K] (χ : Character M F) :
    letI := withOne M
    letI := asField F
    Option M.M →* F.K := by
  letI := withOne M
  letI := asField F
  exact
    { toFun := fun x => x.elim F.one χ.toFun
      map_one' := rfl
      map_mul' := by
        intro x y
        cases x <;> cases y
        · exact (F.one_mul _).symm
        · exact (F.one_mul _).symm
        · exact (mul_one _).symm
        · exact χ.map_mul _ _ }

theorem sum_eq (M : OMA.S_mo_126277.Monoid) (F : OMA.S_mo_126277.Field) [DecidableEq F.K]
    (n : Nat) (c : Fin n → F.K) (χ : Fin n → Character M F) (a : M.M) :
    letI := asField F
    charSum M F n c χ a = ∑ i, c i * (χ i).toFun a := by
  letI := asField F
  induction n with
  | zero => simp [charSum]; rfl
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      change charSum M F n (fun i => c i.castSucc) (fun i => χ i.castSucc) a +
        c (Fin.last n) * (χ (Fin.last n)).toFun a = _
      rw [ih]

theorem independent (M : OMA.S_mo_126277.Monoid) (F : OMA.S_mo_126277.Field)
    (n : Nat) (c : Fin n → F.K) (χ : Fin n → Character M F)
    (hd : PairwiseDistinct χ) (hz : ∀ a, charSum M F n c χ a = F.zero) :
    ∀ i, c i = F.zero := by
  classical
  letI := asField F
  letI := withOne M
  let e (i : Fin n) := extendChar (χ i)
  have he : Function.Injective e := by
    intro i j h
    by_contra hij
    obtain ⟨a, ha⟩ := hd i j hij
    exact ha (congrArg (fun g : Option M.M →* F.K => g (some a)) h)
  have hl := (linearIndependent_monoidHom (Option M.M) F.K).comp e he
  have hs : (∑ i, c i • (e i : Option M.M → F.K)) = 0 := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    cases x with
    | some a => exact (sum_eq M F n c χ a).symm.trans (hz a)
    | none =>
        have h := (sum_eq M F n c χ M.one).symm.trans (hz M.one)
        change (∑ i, c i * F.one) = F.zero
        simpa only [Character.map_one] using h
  intro i
  exact linearIndependent_iff'.mp hl Finset.univ c hs i (Finset.mem_univ i)

end OMA.P_mo_126277

theorem OMA.solution : type_of% @OMA.S_mo_126277.main := by
  refine ⟨?_, OMA.P_mo_126277.independent, ?_⟩
  · intro f hn hp
    have h (n : Nat) : partialSumNat f (n + 1) ≥ f 0 := by
      induction n with
      | zero => simp [partialSumNat]
      | succ n ih =>
          have hnn := hn (n + 1)
          simp only [partialSumNat] at ⊢
          change f 0 ≤ partialSumNat f (n + 1) + f (n + 1)
          omega
    refine ⟨?_, fun L hL => lt_of_lt_of_le hp (le_trans (h 0) (hL 1 (Nat.le_refl 1)))⟩
    intro N hN
    cases N with
    | zero => omega
    | succ n => exact h n
  · intro M F m E
    by_contra! h
    exact E.leading_ne_zero (OMA.P_mo_126277.independent M F _ _ _ E.distinct h ⟨0, Nat.zero_lt_succ m⟩)
