import OMAStatements.S_mo_63484
import Mathlib

-- Problem: mo-63484
-- Upstream: https://mathoverflow.net/questions/63484
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_63484

namespace OMA.Aux_mo_63484

variable {V : SymplecticModule} {A B : SymplecticAuto V}

lemma oz (z : V.Carrier) : V.omega z V.zero = 0 := by
  have h := V.omega_add_right z V.zero V.zero
  rw [V.zero_add] at h
  omega

lemma ker {u : V.Carrier × V.Carrier} (h : InMeyerKernel A B u) (z : V.Carrier) :
    V.omega z (smSub V (A.invFun u.1) u.1) =
    V.omega z (smSub V u.2 (B.toFun u.2)) := by
  have e := congrArg (V.omega z) h
  simp only [smSub, V.omega_add_right, V.omega_neg_right, oz] at e ⊢
  omega

lemma diff (P : SymplecticAuto V) (x y : V.Carrier) :
    V.omega x (smSub V (P.toFun y) y) - V.omega y (smSub V (P.toFun x) x) =
    - V.omega (smSub V (P.toFun x) x) (smSub V (P.toFun y) y) := by
  simp only [smSub, V.omega_add_left, V.omega_neg_left, V.omega_add_right,
    V.omega_neg_right, P.map_omega]
  rw [V.omega_skew y (P.toFun x), V.omega_skew y x]
  omega

lemma cancel (a b c : V.Carrier) (h : V.add a b = V.add a c) : b = c := by
  have e := congrArg (V.add (V.neg a)) h
  simpa only [← V.add_assoc, V.add_comm (V.neg a) a, V.add_neg, V.zero_add] using e

lemma mz (P : SymplecticAuto V) : P.toFun V.zero = V.zero := by
  apply cancel (P.toFun V.zero)
  rw [← P.map_add, V.zero_add, V.add_comm, V.zero_add]

lemma mn (P : SymplecticAuto V) (x : V.Carrier) :
    P.toFun (V.neg x) = V.neg (P.toFun x) := by
  apply cancel (P.toFun x)
  rw [← P.map_add, V.add_neg, mz, V.add_neg]

end OMA.Aux_mo_63484

open OMA.Aux_mo_63484

theorem OMA.solution : type_of% @OMA.S_mo_63484.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V A B u v hu hv
    have e := diff (autoInv A) u.1 v.1
    simp only [autoInv] at e
    rw [ker hv, ker hu, ker hv, V.omega_skew (smSub V (A.invFun u.1) u.1),
      ker hu] at e
    have f := diff B u.2 v.2
    unfold meyerForm
    rw [V.omega_add_left, V.omega_add_left]
    rw [V.omega_skew (smSub V v.2 (B.toFun v.2)) (smSub V u.2 (B.toFun u.2))] at e
    simp only [smSub, V.omega_add_left, V.omega_neg_left, V.omega_add_right,
      V.omega_neg_right] at e f ⊢
    omega
  · intro V B u w v t
    constructor <;> simp only [meyerForm, smSub, B.map_add, V.omega_add_left,
      V.omega_add_right, V.omega_neg_right] <;> omega
  · intro V P A B u v hu
    simp only [InMeyerKernel, meyerForm, smSub, autoConj, autoComp, autoInv,
      P.left_inv, ← mn P, ← P.map_add, P.map_omega]
    exact ⟨(congrArg P.toFun hu).trans (mz P), trivial⟩
  · intro V A B u v hu hv
    constructor
    · unfold InMeyerKernel
      rw [V.add_comm]
      exact hu
    · have e := ker hv (V.add u.1 u.2)
      simp only [meyerForm, autoInv, V.add_comm u.2 u.1, smSub, V.omega_add_right,
        V.omega_neg_right] at e ⊢
      omega
  · intro V A B u v
    refine ⟨?_, ?_, ?_⟩
    · intro h
      unfold meyerForm
      rw [← ker h]
      simp only [autoId, smSub, V.add_neg, oz]
    · simp only [meyerForm, autoId, smSub, V.add_neg, oz]
    · intro h
      have e := congrArg (fun z => V.omega z (A.invFun v.2)) h
      have z := V.omega_skew V.zero (A.invFun v.2)
      rw [oz] at z
      have p := (autoInv A).map_omega
      simp only [autoInv] at p
      simp only [autoInv, meyerForm, smSub, V.omega_add_left, V.omega_neg_left,
        V.omega_add_right, V.omega_neg_right, p] at e ⊢
      omega
  · intros
    rfl
