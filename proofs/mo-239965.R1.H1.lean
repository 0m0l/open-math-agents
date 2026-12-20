import OMAReductions.R_mo_239965_R1
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.OfFn

/-! Agent: codex
Model: gpt-6
-/

open OMA.S_mo_239965 OMA.R_mo_239965_R1
open Polynomial

namespace Mo239965H1

variable {R : Type} [CommRing R] {r : ℕ}

def coeffHom (A : CommRAlg R) : R →+* A.carrier where
  toFun := A.algebraMap
  map_zero' := A.map_zero
  map_one' := A.map_one
  map_add' := A.map_add
  map_mul' := A.map_mul

def ringHom {A B : CommRAlg R} (f : RAlgHom A B) : A.carrier →+* B.carrier where
  toFun := f.toFun
  map_one' := f.map_one
  map_add' := f.map_add
  map_mul' := f.map_mul
  map_zero' := by
    have h : f.toFun 0 + f.toFun 0 = f.toFun 0 + 0 := by
      rw [← f.map_add, zero_add, add_zero]
    exact add_left_cancel h

noncomputable def poly (c : Fin (r+1) → R) : R[X] := by
  classical
  exact Polynomial.ofFn (r+1) (fun i => c ⟨r - i.val, by omega⟩)

lemma eval_poly (c : Fin (r+1) → R) (A : CommRAlg R) (x : A.carrier) :
    (poly c).eval₂ (coeffHom A) x = evalChernPoly c A x := by
  classical
  simp [poly, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_monomial, evalChernPoly, OMA.R_mo_239965_R1.sum_fin, coeffHom]

theorem construct : H1 := by
  classical
  intro R _ r hr c hc
  by_cases hR : Subsingleton R
  · letI := hR
    let A : CommRAlg R := ⟨R, inferInstance, id, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    refine ⟨A, 0, id, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · exact Subsingleton.elim _ _
      · intro S s hs
        have hz : (0 : S.carrier) = 1 := by
          exact S.map_zero.symm.trans ((congrArg S.algebraMap (Subsingleton.elim (0 : R) 1)).trans S.map_one)
        letI : Subsingleton S.carrier := subsingleton_of_zero_eq_one hz
        let f : RAlgHom A S := ⟨S.algebraMap, S.map_one, S.map_add, S.map_mul, fun _ => rfl⟩
        exact ⟨f, Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩
      · intro x
        exact ⟨fun _ => 0, Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩
    · exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
        fun _ => Subsingleton.elim _ _⟩
  · letI : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
    let f := poly c
    have hcoeff : f.coeff r = 1 := by
      dsimp [f, poly]
      rw [Polynomial.ofFn_coeff_eq_val_of_lt _ (by omega : r < r+1)]
      simpa using hc
    have hdeg : f.natDegree = r := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · change (Polynomial.ofFn (r+1) (fun i : Fin (r+1) => c ⟨r - i.val, by omega⟩)).natDegree ≤ r
        exact Nat.lt_succ_iff.mp (Polynomial.ofFn_natDegree_lt (by omega) _)
      · rw [hcoeff]
        exact one_ne_zero
    have hf : f.Monic := by
      change f.leadingCoeff = 1
      rw [Polynomial.leadingCoeff, hdeg, hcoeff]
    let A : CommRAlg R := ⟨AdjoinRoot f, inferInstance, AdjoinRoot.of f,
      map_zero _, map_one _, map_add _, map_mul _⟩
    let b : Module.Basis (Fin r) R (AdjoinRoot f) :=
      (AdjoinRoot.powerBasis' hf).basis.reindex (finCongr hdeg)
    have hb (i : Fin r) : b i = AdjoinRoot.root f ^ i.val := by
      dsimp [b]
      rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
      rfl
    let t : AdjoinRoot f → R := fun x => b.repr x ⟨r-1, by omega⟩
    have rep (x : AdjoinRoot f) :
        x = finSum (fun i : Fin r => AdjoinRoot.of f (b.repr x i) * AdjoinRoot.root f ^ i.val) := by
      rw [OMA.R_mo_239965_R1.sum_fin]
      simpa only [Algebra.smul_def, AdjoinRoot.algebraMap_eq, hb] using (b.sum_repr x).symm
    have repr_sum (a : Fin r → R) (i : Fin r) :
        b.repr (finSum (fun j : Fin r => AdjoinRoot.of f (a j) * AdjoinRoot.root f ^ j.val)) i = a i := by
      rw [OMA.R_mo_239965_R1.sum_fin]
      simp only [← hb, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def,
        map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        Module.Basis.repr_self_apply, smul_eq_mul]
      simp
    refine ⟨A, AdjoinRoot.root f, t, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · change evalChernPoly c A (AdjoinRoot.root f) = 0
        rw [← eval_poly]
        exact AdjoinRoot.eval₂_root f
      · intro S s hs
        have hs' : f.eval₂ (coeffHom S) s = 0 := (eval_poly c S s).trans hs
        let g := AdjoinRoot.lift (coeffHom S) s hs'
        let φ : RAlgHom A S := ⟨g, map_one _, map_add _, map_mul _, fun a => by
          change g (AdjoinRoot.of f a) = S.algebraMap a
          exact AdjoinRoot.lift_of hs'⟩
        refine ⟨φ, AdjoinRoot.lift_root hs', ?_⟩
        intro ψ hψ x
        have he : (ringHom ψ : AdjoinRoot f →+* S.carrier) = g := by
          apply AdjoinRoot.ringHom_ext
          · ext a
            change ψ.toFun (AdjoinRoot.of f a) = g (AdjoinRoot.of f a)
            exact (ψ.commutes a).trans (AdjoinRoot.lift_of hs').symm
          · exact hψ.trans (AdjoinRoot.lift_root hs').symm
        exact DFunLike.congr_fun he x
      · intro x
        refine ⟨fun i => b.repr x i, rep x, ?_⟩
        intro a ha i
        change x = finSum (fun j : Fin r => AdjoinRoot.of f (a j) * AdjoinRoot.root f ^ j.val) at ha
        exact (repr_sum a i).symm.trans (congrArg (fun y => b.repr y i) ha.symm)
    · refine ⟨?_, ?_, ?_⟩
      · intro x y
        exact congrArg (fun z => z ⟨r-1, by omega⟩) (map_add b.repr x y)
      · intro a x
        change b.repr (AdjoinRoot.of f a * x) _ = _
        rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul]
        rfl
      · intro k
        change b.repr (AdjoinRoot.root f ^ k.val) _ = _
        rw [← hb k, Module.Basis.repr_self_apply]
        by_cases hk : k.val = r-1
        · have : k = (⟨r-1, by omega⟩ : Fin r) := Fin.ext hk
          simp [this]
        · have : k ≠ (⟨r-1, by omega⟩ : Fin r) := fun h => hk (congrArg Fin.val h)
          simp [hk, this]

end Mo239965H1

theorem OMA.solution : OMA.R_mo_239965_R1.H1 := Mo239965H1.construct
