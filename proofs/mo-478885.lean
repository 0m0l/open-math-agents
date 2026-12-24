import OMAStatements.S_mo_478885
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Prime.Basic

open OMA.S_mo_478885
open Finset

namespace OMA.P_mo_478885

theorem pow_add' (p a b : ℕ) : pPow p (a + b) = pPow p a * pPow p b := by
  unfold pPow
  rw [pow_add, Nat.cast_mul]

theorem loc_bij {p : ℕ} {M N : PadicMod p} (f : PadicHom M N)
    (hi : Function.Injective f.toAddHom)
    (hs : ∀ b : N.carrier, ∃ k a, f.toAddHom a = N.smul (pPow p k) b) :
    Function.Bijective (locPMap f).toAddHom := by
  constructor
  · intro x y
    induction x using Quotient.ind with | _ x =>
    induction y using Quotient.ind with | _ y =>
    intro h
    change Quotient.mk (locPSetoid N) (f.toAddHom x.1, x.2) =
      Quotient.mk (locPSetoid N) (f.toAddHom y.1, y.2) at h
    obtain ⟨m, hm⟩ := Quotient.exact h
    apply Quotient.sound
    refine ⟨m, hi ?_⟩
    rw [f.map_smul, f.map_smul]
    exact hm
  · intro b
    induction b using Quotient.ind with | _ b =>
    obtain ⟨k, a, ha⟩ := hs b.1
    refine ⟨Quotient.mk (locPSetoid M) (a, b.2 + k), ?_⟩
    change Quotient.mk (locPSetoid N) (f.toAddHom a, b.2 + k) =
      Quotient.mk (locPSetoid N) b
    apply Quotient.sound
    refine ⟨0, ?_⟩
    change N.smul (pPow p (0 + b.2)) (f.toAddHom a) =
      N.smul (pPow p (0 + (b.2 + k))) b.1
    rw [Nat.zero_add, Nat.zero_add, ha, pow_add', N.mul_smul]

theorem lim_bij {p n : ℕ} {d : ℕ → ℕ} {N : ℕ → ModSys p} {P : ModSys p}
    (K : LevelKunneth n d N P) (h : ∀ s, Function.Bijective (K.κ s)) :
    Function.Bijective (kunnethLim K).toAddHom := by
  constructor
  · intro u v huv
    funext i j
    apply Subtype.ext
    funext s
    have hh : K.κ s (fun i j => (u i j).1 s) = K.κ s (fun i j => (v i j).1 s) :=
      congrArg (fun z : (invLim P).carrier => z.1 s) huv
    exact congrFun (congrFun ((h s).1 hh) i) j
  · intro z
    choose v hv using fun s => (h s).2 (z.1 s)
    have hc (s : ℕ) : (fun i j => (N (n - i.1)).proj s (v (s+1) i j)) = v s := by
      apply (h s).1
      rw [← K.compat, hv, hv]
      exact z.2 s
    refine ⟨fun i j => ⟨fun s => v s i j, fun s => congrFun (congrFun (hc s) i) j⟩, ?_⟩
    apply Subtype.ext
    funext s
    exact hv s

theorem torsion_local {p : ℕ} {K P T : PadicMod p} (f : PadicHom K P) (g : PadicHom P T)
    (hi : Function.Injective f.toAddHom) (he : ExactAt f g) (ht : IsPPowerTorsion T) :
    Function.Bijective (locPMap f).toAddHom := by
  apply loc_bij f hi
  intro b
  obtain ⟨k, hk⟩ := ht (g.toAddHom b)
  obtain ⟨a, ha⟩ := (he (P.smul (pPow p k) b)).1 (by rw [g.map_smul, hk])
  exact ⟨k, a, ha⟩

theorem list_sum_get {α β : Type*} [AddCommMonoid β] (L : List α) (f : α → β) :
    (∑ i : Fin L.length, f (L.get i)) = (L.map f).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map L f)

theorem diagonal_not (p : ℕ) (hp : Nat.Prime p) :
    ¬ ∃ L : List (InfFreeLim p × InfFreeLim p), evalTensorList p L = diagElem p := by
  classical
  rintro ⟨L, hL⟩
  let m := L.length
  let t := ∑ i : Fin (m+1), i.val
  let s := t + m + 1
  let A : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod (p^s)) :=
    fun i k => if hk : k.val < m then ((L.get ⟨k.val,hk⟩).1.1 s).1 i.val else 0
  let B : Matrix (Fin (m+1)) (Fin (m+1)) (ZMod (p^s)) :=
    fun k j => if hk : k.val < m then ((L.get ⟨k.val,hk⟩).2.1 s).1 j.val else 0
  have hA : A.det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (Fin.last m)
    intro i
    simp [A]
  have hab : A * B = Matrix.diagonal (fun i : Fin (m+1) => ((p : ZMod (p^s)) ^ i.val)) := by
    ext i j
    have hh := congrArg (fun F : InfFreeSqLim p => (F.1 s).1 i.val j.val) hL
    change (L.map (fun uv => (uv.1.1 s).1 i.val * (uv.2.1 s).1 j.val)).sum =
      (if i.val = j.val ∧ i.val < s then ((p ^ i.val : ℕ) : ZMod (p^s)) else 0) at hh
    have his : i.val < s := by dsimp [s]; omega
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [A, B, Fin.val_castSucc,
      Fin.isLt, dite_true, Fin.val_last, lt_irrefl, dite_false, mul_zero, add_zero]
    exact (list_sum_get L (fun uv => (uv.1.1 s).1 i.val * (uv.2.1 s).1 j.val)).trans
      (hh.trans (by simp [Matrix.diagonal, his, Fin.ext_iff, Nat.cast_pow]))
  have hd := congrArg Matrix.det hab
  rw [Matrix.det_mul, hA, zero_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum] at hd
  change 0 = (p : ZMod (p^s)) ^ t at hd
  rw [← Nat.cast_pow, eq_comm, ZMod.natCast_eq_zero_iff] at hd
  have hlt : p^t < p^s := Nat.pow_lt_pow_right hp.one_lt (by dsimp [s]; omega)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (pow_pos hp.pos _) hd)

end OMA.P_mo_478885
open OMA.P_mo_478885

theorem OMA.solution : type_of% @OMA.S_mo_478885.main := by
  refine ⟨?_, ?_, ?_, diagonal_not⟩
  · intro p n d N P K h
    have hb := lim_bij K h
    refine ⟨hb, loc_bij _ hb.1 ?_⟩
    intro b
    obtain ⟨a, ha⟩ := hb.2 b
    refine ⟨0, a, ?_⟩
    rw [show pPow p 0 = 1 by simp [pPow], (invLim P).one_smul, ha]
  · exact fun p K P T f g => torsion_local f g
  · intro p hp
    have ht : IsPPowerTorsion (zmodPadicMod p) := by
      intro b
      refine ⟨1, ?_⟩
      change @HMul.hMul (ZMod p) (ZMod p) (ZMod p) inferInstance
        (ZMod.castHom (by rw [pow_one]) (ZMod p) ((p ^ 1 : ℕ) : ZMod (p^1))) b = (0 : ZMod p)
      rw [map_natCast, pow_one, ZMod.natCast_self]
      exact @zero_mul (ZMod p) inferInstance b
    refine ⟨?_, ?_, ht, ?_, ?_⟩
    · intro a b _
      cases a
      cases b
      rfl
    · intro b
      change b = 0 ↔ ∃ a : PUnit, 0 = b
      simp [eq_comm]
    · intro hs
      letI : Fact (1 < p) := ⟨by omega⟩
      obtain ⟨a, ha⟩ := hs (1 : ZMod p)
      change (0 : ZMod p) = 1 at ha
      exact zero_ne_one ha
    · apply torsion_local (zeroToPadicHom (zmodPadicMod p)) (idPadicHom (zmodPadicMod p))
      · intro a b _
        cases a
        cases b
        rfl
      · intro b
        change b = 0 ↔ ∃ a : PUnit, 0 = b
        simp [eq_comm]
      · exact ht
