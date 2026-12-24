import OMAStatements.S_mo_415372
import Mathlib

-- Problem: mo-415372
-- Upstream: https://mathoverflow.net/questions/415372
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_415372
namespace OMA.Aux_mo_415372
open Matrix

variable (K : CharNeTwoField)

instance ringK : CommRing K.Carrier :=
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : One K.Carrier := ⟨K.one⟩
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add
    (fun a => (K.add_comm _ _).trans (K.add_neg a))
    K.mul_assoc K.mul_comm K.one_mul K.left_distrib

abbrev Mx (m k : ℕ) := Matrix (Fin m) (Fin k) K.Carrier
variable {m k p : ℕ}

lemma sums {n : ℕ} (f : Fin n → K.Carrier) : sumFin K f = ∑ i, f i := by
  induction n with
  | zero => rw [sumFin, Fin.sum_univ_zero]; rfl
  | succ n ih =>
    rw [sumFin, Fin.sum_univ_castSucc, ih]
    rfl

lemma prodEq (X : Mx K m p) (Y : Mx K p k) : matMul K X Y = X * Y := by
  funext i j
  exact sums K _

lemma idEq (n : ℕ) : matId K n = (1 : Mx K n n) := by
  funext i j
  change (if i.val = j.val then (1 : K.Carrier) else 0) = (1 : Mx K n n) i j
  simp [Matrix.one_apply, Fin.ext_iff]

lemma elementary (i j : Fin m) :
    ∃ B : Mx K m m, (1 + single i j 1) * B = 1 ∧ B * (1 + single i j 1) = 1 := by
  suffices ∃ B : Mx K m m, (1 + single i j 1) * B = 1 by
    obtain ⟨B,h⟩ := this
    exact ⟨B,h,mul_eq_one_comm.mp h⟩
  by_cases h : j = i
  · subst j
    let t := K.inv (K.add K.one K.one)
    have ht : t + t = 1 := by
      have e : (1 + 1 : K.Carrier) * t = 1 := K.mul_inv_cancel _ K.two_ne_zero
      simpa [add_mul] using e
    refine ⟨1 - single i i t, ?_⟩
    rw [mul_sub, mul_one, add_mul, one_mul, single_mul_single_same, one_mul,
      ← single_add, ht, add_sub_cancel_right]
  · refine ⟨1 - single i j 1, ?_⟩
    rw [mul_sub, mul_one, add_mul, one_mul, single_mul_single_of_ne _ _ _ _ h,
      add_zero, add_sub_cancel_right]

def Stable (R : Mx K m k → Mx K m k → Prop) : Prop :=
  (∀ X Y U V, R X Y → R U V → R (X - U) (Y - V)) ∧
  ∀ (D E : Mx K m m) (A B : Mx K k k), D * E = 1 → E * D = 1 →
    A * B = 1 → B * A = 1 → ∀ X Y, R X Y → R (D * X * B) (D * Y * B)

lemma isolate {R : Mx K m k → Mx K m k → Prop} (h : Stable K R)
    {X Y} (r : R X Y) (a i : Fin m) (b j : Fin k) :
    R (single i j (X a b)) (single i j (Y a b)) := by
  obtain ⟨E,e,f⟩ := elementary K i a
  obtain ⟨A,g,l⟩ := elementary K b j
  have s := h.1 _ _ _ _ (h.2 _ E 1 1 e f (one_mul _) (one_mul _) _ _ r) r
  simp only [Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, add_sub_cancel_left] at s
  have u := h.1 _ _ _ _ (h.2 1 1 A _ (one_mul _) (one_mul _) l g _ _ s) s
  simpa only [Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, add_sub_cancel_left,
    single_mul_mul_single, one_mul, mul_one] using u

lemma inverseEq {D E : Mx K m m} (h : D * E = 1) : matMul K D E = matId K m :=
  (prodEq K D E).trans (h.trans (idEq K m).symm)

lemma actionEq (D : Mx K m m) (X : Mx K m k) (B : Mx K k k) :
    matMul K (matMul K D X) B = D * X * B := by
  rw [prodEq K D X, prodEq K (D * X) B]

lemma scalar (a : Fin m) (b : Fin k) (Φ : Mat K m k → Mat K m k)
    (lin : IsLinearMap K Φ) (eqv : IsLeviEquivariant K Φ) :
    ∃ c : K.Carrier, (∀ X, Φ X = matSmul K c X) ∧
      (∀ d : K.Carrier, (∀ X, Φ X = matSmul K d X) → d = c) := by
  let F : Mx K m k →ₗ[K.Carrier] Mx K m k :=
    { toFun := Φ
      map_add' := lin.1
      map_smul' := lin.2 }
  have h : Stable K (fun X Y => F X = Y) := by
    constructor
    · rintro X Y U V r s
      exact (map_sub F X U).trans (congrArg₂ (· - ·) r s)
    · intro D E A B e f g l X Y r
      change F X = Y at r
      subst Y
      have t := eqv D E A B (inverseEq K e) (inverseEq K f)
        (inverseEq K g) (inverseEq K l) X
      rw [actionEq K D X B, actionEq K D (Φ X) B] at t
      exact t
  let T : Mx K m k := single a b 1
  let c := F T a b
  have hc (X : Mx K m k) : F X = c • X := by
    ext i j
    have s := isolate K h (X := X) (Y := F X) rfl i a j b
    change F (single a b (X i j)) = single a b (F X i j) at s
    have t : single a b (X i j) = X i j • T := by simp [T, smul_single]
    rw [t, map_smul] at s
    have u := congrArg (fun Z : Mx K m k => Z a b) s
    simpa [c, mul_comm] using u.symm
  refine ⟨c, hc, ?_⟩
  intro d hd
  have e : F T = d • T := hd T
  simpa [T, c] using (congrArg (fun Z : Mx K m k => Z a b) e).symm

lemma full (W : Mat K m k → Prop) (hw : IsInvariantSubspace K W)
    (hne : ∃ X, W X ∧ X ≠ matZero K m k) (N : Mx K m k) : W N := by
  let S : Submodule K.Carrier (Mx K m k) :=
    { carrier := {X | W X}
      zero_mem' := hw.1
      add_mem' := fun {X Y} => hw.2.1 X Y
      smul_mem' := hw.2.2.1 }
  have h : Stable K (fun X _ => X ∈ S) := by
    constructor
    · exact fun _ _ _ _ r s => S.sub_mem r s
    · intro D E A B e f g l X Y r
      have t := hw.2.2.2 D E A B (inverseEq K e) (inverseEq K f)
        (inverseEq K g) (inverseEq K l) X r
      rw [actionEq K D X B] at t
      exact t
  obtain ⟨X,hx,ne⟩ := hne
  obtain ⟨a,b,hab⟩ : ∃ a b, X a b ≠ K.zero := by
    by_contra! hzero
    exact ne (funext fun i => funext fun j => hzero i j)
  change N ∈ S
  rw [matrix_eq_sum_single N]
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  have s : single i j (X a b) ∈ S := isolate K h (X := X) (Y := X) hx a i b j
  have e : K.inv (X a b) * X a b = 1 := (mul_comm _ _).trans (K.mul_inv_cancel _ hab)
  simpa only [smul_single, smul_eq_mul, e, mul_one] using
    S.smul_mem (N i j) (S.smul_mem (K.inv (X a b)) s)

lemma idem (a : Fin m) (b : Fin k) (Φ : Mat K m k → Mat K m k)
    (lin : IsLinearMap K Φ) (eqv : IsLeviEquivariant K Φ) (hi : ∀ X, Φ (Φ X) = Φ X) :
    (∀ X, Φ X = matZero K m k) ∨ (∀ X, Φ X = X) := by
  obtain ⟨c,hc,hu⟩ := scalar K a b Φ lin eqv
  have e : c * c = c := by
    apply hu
    intro X
    calc
      Φ X = Φ (Φ X) := (hi X).symm
      _ = matSmul K c (matSmul K c X) := by rw [hc (Φ X), hc X]
      _ = matSmul K (c * c) X := by
        funext i j
        exact (K.mul_assoc _ _ _).symm
  by_cases z : c = 0
  · left
    intro X
    rw [hc, z]
    funext i j
    exact zero_mul (X i j)
  · have u : c * K.inv c = 1 := K.mul_inv_cancel _ z
    have v : c = 1 := by
      calc
        c = c * (c * K.inv c) := by rw [u, mul_one]
        _ = 1 := by rw [← mul_assoc, e, u]
    right
    intro X
    rw [hc, v]
    funext i j
    exact K.one_mul _

end OMA.Aux_mo_415372

open OMA.Aux_mo_415372

theorem OMA.solution : type_of% @OMA.S_mo_415372.main := by
  refine ⟨?_, ?_, ⟨?_, ⟨2, 2, 2, by norm_num⟩⟩, ?_⟩
  · intro K m k hm hk
    let a : Fin m := ⟨0, hm⟩
    let b : Fin k := ⟨0, hk⟩
    refine ⟨scalar K a b, idem K a b, ?_, ?_⟩
    · intro W hw hn N
      exact full K W hw hn N
    · rintro ⟨W, hw, hn, N, hN⟩
      exact hN (full K W hw hn N)
  · intro k n hk h
    unfold grassmannRank grassmannDeg
    refine ⟨Nat.mul_pos hk (Nat.sub_pos_of_lt h), by omega, ?_⟩
    rw [show n - (n - k) = k by omega, Nat.mul_comm]
  · rintro a b ⟨h,e⟩
    nlinarith [sq_nonneg (a - b)]
  · refine ⟨{
      Carrier := ZMod 3
      decEq := inferInstance
      zero := 0
      one := 1
      add := (· + ·)
      neg := Neg.neg
      mul := (· * ·)
      inv := Inv.inv
      add_assoc := add_assoc
      add_comm := add_comm
      zero_add := zero_add
      add_neg := add_neg_cancel
      mul_assoc := mul_assoc
      mul_comm := mul_comm
      one_mul := one_mul
      left_distrib := mul_add
      one_ne_zero := one_ne_zero
      two_ne_zero := by decide
      mul_inv_cancel := fun _ h => mul_inv_cancel₀ h }, trivial⟩
