import OMAStatements.S_mo_457383
import Mathlib
-- Credit: @pankajarm

namespace OMA.X224W4C
open OMA.S_mo_457383

theorem part1 (A1 A2 A3 : Type*) [Ring A1] [Ring A2] [Ring A3]
    (Q : QuasiBialgData A1 A2 A3) (F G : GaugeElem A2) (x : A1) :
      twistCoprod Q GaugeElem.one x = Q.Delta x ∧
      twistR Q GaugeElem.one = Q.R ∧
      twistPhi Q GaugeElem.one = Q.Phi ∧
      twistCoprod Q (G.mul F) x = G.val * twistCoprod Q F x * G.inv ∧
      twistR Q (G.mul F) = Q.tau G.val * twistR Q F * G.inv ∧
      twistPhi Q (G.mul F) =
        Q.iota23 G.val * (Q.iota23 F.val * Q.DeltaR G.val * Q.iota23 F.inv) *
          twistPhi Q F * (Q.iota12 F.val * Q.DeltaL G.inv * Q.iota12 F.inv) * Q.iota12 G.inv ∧
      (∀ (S : GaugeElem A2), Q.tau S.val = S.val → S.val * Q.R = Q.R * S.val →
        twistR Q (F.mul S) = twistR Q F) := by
  have i23 : Q.iota23 F.inv * Q.iota23 F.val = 1 := by
    rw [← Q.iota23_mul, F.inv_mul, Q.iota23_one]
  have i12 : Q.iota12 F.inv * Q.iota12 F.val = 1 := by
    rw [← Q.iota12_mul, F.inv_mul, Q.iota12_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [twistCoprod, GaugeElem.one]
  · simp [twistR, GaugeElem.one, Q.tau_one]
  · simp [twistPhi, GaugeElem.one, Q.iota23_one, Q.DeltaR_one, Q.DeltaL_one, Q.iota12_one]
  · simp only [twistCoprod, GaugeElem.mul]; noncomm_ring
  · simp only [twistR, GaugeElem.mul, Q.tau_mul]; noncomm_ring
  · simp only [twistPhi, GaugeElem.mul, Q.iota23_mul, Q.DeltaR_mul, Q.DeltaL_mul, Q.iota12_mul]
    linear_combination (norm := noncomm_ring)
      -(Q.iota23 G.val * Q.iota23 F.val * Q.DeltaR G.val) * i23 *
        (Q.DeltaR F.val * Q.Phi * Q.DeltaL F.inv * Q.DeltaL G.inv * Q.iota12 F.inv * Q.iota12 G.inv)
      - (Q.iota23 G.val * Q.iota23 F.val * Q.DeltaR G.val * (Q.iota23 F.inv * Q.iota23 F.val) *
        Q.DeltaR F.val * Q.Phi * Q.DeltaL F.inv) * i12 *
        (Q.DeltaL G.inv * Q.iota12 F.inv * Q.iota12 G.inv)
  · intro S h1 h2
    simp only [twistR, GaugeElem.mul, Q.tau_mul, h1]
    calc Q.tau F.val * S.val * Q.R * (S.inv * F.inv)
        = Q.tau F.val * (S.val * Q.R) * S.inv * F.inv := by noncomm_ring
      _ = Q.tau F.val * Q.R * (S.val * S.inv) * F.inv := by rw [h2]; noncomm_ring
      _ = _ := by rw [S.mul_inv]; noncomm_ring

section sl2
variable {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2)

theorem sc_two : S.sc 2 = 2 := by
  rw [show (2 : k) = 1 + 1 by norm_num, S.sc_add, S.sc_one]; norm_num

theorem c_two : S.sc S.half * 2 = 1 := by
  rw [← sc_two S, ← S.sc_mul, mul_comm, S.two_half, S.sc_one]

theorem q_two : S.sc (S.half * S.half) * 2 = S.sc S.half := by
  rw [← sc_two S, ← S.sc_mul, mul_comm, ← mul_assoc, S.two_half, one_mul]

theorem c_c : S.sc S.half * S.sc S.half = S.sc (S.half * S.half) := (S.sc_mul _ _).symm

def tauHom : A2 →+ A2 := AddMonoidHom.mk' S.tau S.tau_add

theorem tau_sub' (x y : A2) : S.tau (x - y) = S.tau x - S.tau y := (tauHom S).map_sub x y

theorem tau_e2 : S.tau S.e2 = S.e1 := by rw [← S.tau_e1, S.tau_invol]
theorem tau_f2 : S.tau S.f2 = S.f1 := by rw [← S.tau_f1, S.tau_invol]
theorem tau_h2 : S.tau S.h2 = S.h1 := by rw [← S.tau_h1, S.tau_invol]


theorem part2 :
      S.tau (sl2CasimirT S) = sl2CasimirT S ∧
      sl2ClassicalR S + S.tau (sl2ClassicalR S) = sl2CasimirT S ∧
      (S.h1 + S.h2) * sl2CasimirT S = sl2CasimirT S * (S.h1 + S.h2) ∧
      (S.e1 + S.e2) * sl2CasimirT S = sl2CasimirT S * (S.e1 + S.e2) ∧
      (S.f1 + S.f2) * sl2CasimirT S = sl2CasimirT S * (S.f1 + S.f2) ∧
      dualMul (1, sl2CanF1 S) (1, -sl2CanF1 S) = (1, 0) ∧
      dualMul (1, -sl2CanF1 S) (1, sl2CanF1 S) = (1, 0) ∧
      dualMul (1, S.tau (sl2CanF1 S))
        (dualMul (1, S.sc S.half * sl2CasimirT S) (1, -sl2CanF1 S)) =
        (1, sl2ClassicalR S) ∧
      dualMul (1, sl2CanF1 S) (dualMul (S.h1 + S.h2, 0) (1, -sl2CanF1 S)) =
        (S.h1 + S.h2, 0) ∧
      dualMul (1, sl2CanF1 S) (dualMul (S.e1 + S.e2, 0) (1, -sl2CanF1 S)) =
        (S.e1 + S.e2, S.sc (S.half * S.half) * (S.e1 * S.h2 - S.h1 * S.e2)) ∧
      dualMul (1, sl2CanF1 S) (dualMul (S.f1 + S.f2, 0) (1, -sl2CanF1 S)) =
        (S.f1 + S.f2, S.sc (S.half * S.half) * (S.f1 * S.h2 - S.h1 * S.f2)) ∧
      (∀ (f1 : A2),
        dualMul (1, S.tau f1) (dualMul (1, S.sc S.half * sl2CasimirT S) (1, -f1)) =
          (1, sl2ClassicalR S) ↔
        S.tau (f1 - sl2CanF1 S) = f1 - sl2CanF1 S) := by
  have he1 := S.he1
  have hf1 := S.hf1
  have ef1 := S.ef1
  have he2 := S.he2
  have hf2 := S.hf2
  have ef2 := S.ef2
  rw [sc_two] at he1 hf1 he2 hf2
  have c_hh : S.h1 * S.h2 = S.h2 * S.h1 := S.comm12 _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
  have c_h1e2 : S.h1 * S.e2 = S.e2 * S.h1 := S.comm12 _ _ (Or.inr (Or.inr rfl)) (Or.inl rfl)
  have c_h1f2 : S.h1 * S.f2 = S.f2 * S.h1 := S.comm12 _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
  have c_e1h2 : S.e1 * S.h2 = S.h2 * S.e1 := S.comm12 _ _ (Or.inl rfl) (Or.inr (Or.inr rfl))
  have c_e1e2 : S.e1 * S.e2 = S.e2 * S.e1 := S.comm12 _ _ (Or.inl rfl) (Or.inl rfl)
  have c_e1f2 : S.e1 * S.f2 = S.f2 * S.e1 := S.comm12 _ _ (Or.inl rfl) (Or.inr (Or.inl rfl))
  have c_f1h2 : S.f1 * S.h2 = S.h2 * S.f1 := S.comm12 _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have c_f1e2 : S.f1 * S.e2 = S.e2 * S.f1 := S.comm12 _ _ (Or.inr (Or.inl rfl)) (Or.inl rfl)
  have c_f1f2 : S.f1 * S.f2 = S.f2 * S.f1 := S.comm12 _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  have hc2 := c_two S
  have hq2 := q_two S
  have hcc := c_c S
  have hT : sl2CasimirT S = S.sc S.half * (S.h1 * S.h2 + 2 * (S.e1 * S.f2) + 2 * (S.f1 * S.e2)) := by
    simp only [sl2CasimirT]
    linear_combination (norm := noncomm_ring) -hc2 * (S.e1 * S.f2) - hc2 * (S.f1 * S.e2)
  have commT : ∀ x : A2, x * (S.h1 * S.h2 + 2 * (S.e1 * S.f2) + 2 * (S.f1 * S.e2)) = (S.h1 * S.h2 + 2 * (S.e1 * S.f2) + 2 * (S.f1 * S.e2)) * x → x * sl2CasimirT S = sl2CasimirT S * x := by
    intro x hx
    rw [hT, ← mul_assoc, ← S.sc_comm, mul_assoc, hx, mul_assoc]
  have hF : sl2CanF1 S = S.sc (S.half * S.half) * (S.f1 * S.e2 - S.e1 * S.f2) := rfl
  have tauF : S.tau (sl2CanF1 S) = S.sc (S.half * S.half) * (S.f2 * S.e1 - S.e2 * S.f1) := by
    rw [hF, S.tau_mul, S.tau_sc, tau_sub', S.tau_mul, S.tau_mul, S.tau_f1, S.tau_e1, tau_e2, tau_f2]
  have conjF : ∀ H Y : A2, (S.f1 * S.e2 - S.e1 * S.f2) * H - H * (S.f1 * S.e2 - S.e1 * S.f2) = Y →
      dualMul (1, sl2CanF1 S) (dualMul (H, 0) (1, -sl2CanF1 S)) = (H, S.sc (S.half * S.half) * Y) := by
    intro H Y hX
    have hqH : S.sc (S.half * S.half) * H = H * S.sc (S.half * S.half) := S.sc_comm _ _
    simp only [dualMul, Prod.mk.injEq, hF]
    constructor
    · noncomm_ring
    · linear_combination (norm := noncomm_ring) S.sc (S.half * S.half) * hX + hqH * (S.f1 * S.e2 - S.e1 * S.f2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sl2CasimirT, S.tau_add, S.tau_mul, S.tau_sc, S.tau_e1, S.tau_f1, S.tau_h1,
      tau_e2, tau_f2, tau_h2]
    linear_combination (norm := noncomm_ring) -S.sc S.half * c_hh - c_f1e2 - c_e1f2
  · simp only [sl2CasimirT, sl2ClassicalR, S.tau_add, S.tau_mul, S.tau_sc, S.tau_e1, S.tau_f1,
      S.tau_h1, tau_e2, tau_f2, tau_h2]
    linear_combination (norm := noncomm_ring) -S.sc (S.half * S.half) * c_hh - c_f1e2 + hq2 * (S.h1 * S.h2)
  · apply commT
    linear_combination (norm := noncomm_ring) S.h1 * c_hh - c_hh * S.h2 +
      2 * (he1 * S.f2 + S.e1 * c_h1f2 - c_e1h2 * S.f2 + S.e1 * hf2) +
      2 * (hf1 * S.e2 + S.f1 * c_h1e2 - c_f1h2 * S.e2 + S.f1 * he2)
  · apply commT
    linear_combination (norm := noncomm_ring) -he1 * S.h2 + S.h1 * c_e1h2 - c_h1e2 * S.h2 -
      S.h1 * he2 + 2 * (S.e1 * c_e1f2 - c_e1e2 * S.f2 + S.e1 * ef2 + ef1 * S.e2 +
      S.f1 * c_e1e2 - c_f1e2 * S.e2)
  · apply commT
    linear_combination (norm := noncomm_ring) -hf1 * S.h2 + S.h1 * c_f1h2 - c_h1f2 * S.h2 -
      S.h1 * hf2 + 2 * (-ef1 * S.f2 + S.e1 * c_f1f2 - c_e1f2 * S.f2 + S.f1 * c_f1e2 -
      c_f1f2 * S.e2 - S.f1 * ef2)
  · simp only [dualMul, Prod.mk.injEq]; constructor <;> noncomm_ring
  · simp only [dualMul, Prod.mk.injEq]; constructor <;> noncomm_ring
  · rw [tauF]
    simp only [dualMul, Prod.mk.injEq, sl2ClassicalR, hF, sl2CasimirT]
    constructor
    · noncomm_ring
    · linear_combination (norm := noncomm_ring) -hq2 * (S.f1 * S.e2) + hq2 * (S.e1 * S.f2) +
        hc2 * (S.e1 * S.f2) + hcc * (S.h1 * S.h2) - S.sc (S.half * S.half) * c_e1f2 + S.sc (S.half * S.half) * c_f1e2
  · have := conjF (S.h1 + S.h2) 0 (by
      linear_combination (norm := noncomm_ring)
        -(hf1 * S.e2 + S.f1 * c_h1e2 - c_f1h2 * S.e2 + S.f1 * he2) +
        (he1 * S.f2 + S.e1 * c_h1f2 - c_e1h2 * S.f2 + S.e1 * hf2))
    rw [this, mul_zero]
  · apply conjF
    linear_combination (norm := noncomm_ring)
      -(ef1 * S.e2 + S.f1 * c_e1e2 - c_f1e2 * S.e2) + (S.e1 * c_e1f2 - c_e1e2 * S.f2 + S.e1 * ef2)
  · apply conjF
    linear_combination (norm := noncomm_ring)
      -(S.f1 * c_f1e2 - c_f1f2 * S.e2 - S.f1 * ef2) + (-ef1 * S.f2 + S.e1 * c_f1f2 - c_e1f2 * S.f2)
  · intro f
    have base : -sl2CanF1 S + S.sc S.half * sl2CasimirT S + S.tau (sl2CanF1 S) = sl2ClassicalR S := by
      rw [tauF]
      simp only [sl2ClassicalR, hF, sl2CasimirT]
      linear_combination (norm := noncomm_ring) -hq2 * (S.f1 * S.e2) + hq2 * (S.e1 * S.f2) +
        hc2 * (S.e1 * S.f2) + hcc * (S.h1 * S.h2) - S.sc (S.half * S.half) * c_e1f2 + S.sc (S.half * S.half) * c_f1e2
    rw [tau_sub']
    simp only [dualMul, Prod.mk.injEq, mul_one, one_mul, true_and]
    constructor
    · intro h
      linear_combination (norm := noncomm_ring) h - base
    · intro h
      linear_combination (norm := noncomm_ring) h + base

end sl2


theorem addhom_neg {A B : Type*} [Ring A] [Ring B] (f : A → B)
    (hf : ∀ x y, f (x + y) = f x + f y) (x : A) : f (-x) = -f x :=
  (AddMonoidHom.mk' f hf).map_neg x

theorem addhom_sub {A B : Type*} [Ring A] [Ring B] (f : A → B)
    (hf : ∀ x y, f (x + y) = f x + f y) (x y : A) : f (x - y) = f x - f y :=
  (AddMonoidHom.mk' f hf).map_sub x y

theorem part3 (A1 A2 A3 : Type*) [Ring A1] [Ring A2] [Ring A3]
        (Q : QuasiBialgData A1 A2 A3) (f1 f2 : A2) (phi2 : A3) :
      dHoch Q f1 = 0 →
      let F3 : A2 × A2 × A2 := (1, f1, f2)
      let F3inv : A2 × A2 × A2 := (1, -f1, f1 * f1 - f2)
      let PhiF : A3 × A3 × A3 :=
        trunc3Mul (mapTrunc3 Q.iota23 F3)
          (trunc3Mul (mapTrunc3 Q.DeltaR F3)
            (trunc3Mul (1, 0, phi2)
              (trunc3Mul (mapTrunc3 Q.DeltaL F3inv) (mapTrunc3 Q.iota12 F3inv))))
      PhiF = (1, 0, dHoch Q f2 + phi2 + Q.iota23 f1 * Q.DeltaR f1 - Q.iota12 f1 * Q.DeltaL f1) ∧
      (PhiF = (1, 0, 0) ↔
        dHoch Q f2 = -(phi2 + Q.iota23 f1 * Q.DeltaR f1 - Q.iota12 f1 * Q.DeltaL f1)) := by
  intro hd
  have hd' : Q.iota23 f1 + Q.DeltaR f1 - Q.DeltaL f1 - Q.iota12 f1 = 0 := hd
  have key : trunc3Mul (mapTrunc3 Q.iota23 ((1, f1, f2) : A2 × A2 × A2))
          (trunc3Mul (mapTrunc3 Q.DeltaR ((1, f1, f2) : A2 × A2 × A2))
            (trunc3Mul (1, 0, phi2)
              (trunc3Mul (mapTrunc3 Q.DeltaL ((1, -f1, f1 * f1 - f2) : A2 × A2 × A2))
                (mapTrunc3 Q.iota12 ((1, -f1, f1 * f1 - f2) : A2 × A2 × A2))))) =
      (1, 0, dHoch Q f2 + phi2 + Q.iota23 f1 * Q.DeltaR f1 - Q.iota12 f1 * Q.DeltaL f1) := by
    simp only [trunc3Mul, mapTrunc3, Q.iota23_one, Q.DeltaR_one, Q.DeltaL_one, Q.iota12_one,
      addhom_neg _ Q.DeltaL_add, addhom_neg _ Q.iota12_add, addhom_sub _ Q.DeltaL_add,
      addhom_sub _ Q.iota12_add, Q.DeltaL_mul, Q.iota12_mul, dHoch, Prod.mk.injEq]
    refine ⟨by noncomm_ring, ?_, ?_⟩
    · linear_combination (norm := noncomm_ring) hd'
    · linear_combination (norm := noncomm_ring) -hd' * (Q.DeltaL f1 + Q.iota12 f1)
  intro F3 F3inv PhiF
  refine ⟨key, ?_⟩
  show trunc3Mul _ _ = _ ↔ _
  rw [key]
  simp only [Prod.mk.injEq, true_and]
  constructor
  · intro h; rw [← sub_eq_zero]; rw [← h]; noncomm_ring
  · intro h; rw [h]; noncomm_ring

section p4
variable {R : Type*} [CommRing R] (half s si : R) (h2 : 2 * half = 1) (hs : s * si = 1)
include h2 hs

theorem p4R (lam : R) :
    mat4Mul (mat4Mul flip4 (mat4Mul (gauge4 half s si lam) flip4)) (rKZ4 half s si) =
      mat4Mul (rQ4 s si) (gauge4 half s si lam) := by
  funext i j
  fin_cases i <;> fin_cases j
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (half*lam*si^4 + half*s^2 - half*s*si^3 + half*si^2) * h2 + (2*half^2*si^2) * hs
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (-half*lam*si^4 + half*s^2 - half*s*si^3 + half*si^2) * h2 + (2*half^2*si^2) * hs
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (-half*lam*si^2 + half*s*si) * h2 + (-2*half^2*lam*si^2) * hs
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (half*lam*si^2 + half*s*si) * h2 + (2*half^2*lam*si^2) * hs
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination

theorem p4H (lam : R) :
    mat4Mul (gauge4 half s si lam) d0H = mat4Mul d0H (gauge4 half s si lam) := by
  funext i j
  fin_cases i <;> fin_cases j
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination

theorem p4E (lam : R) :
    mat4Mul (gauge4 half s si lam) (mat4Scale (gamma4 half s si) d0E) =
      mat4Mul (dqE s si) (gauge4 half s si lam) := by
  funext i j
  fin_cases i <;> fin_cases j
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (half*s^2*si + half*si^3) * h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (half*s^3 + half*s*si^2) * h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination

theorem p4F (lam : R) :
    mat4Mul (gauge4 half s si lam) d0F = mat4Mul (dqF s si) (gauge4 half s si lam) := by
  funext i j
  fin_cases i <;> fin_cases j
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (si) * h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (s) * h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination

theorem p4I1 (lam li gi : R) (hl : lam * li = 1) (hg : gamma4 half s si * gi = 1) :
    mat4Mul (gauge4 half s si lam) (gauge4Inv half s si lam li gi) = mat4Id := by
  have hg' : half * (s * s + si * si) * gi = 1 := hg
  clear hg
  have hg := hg'
  funext i j
  fin_cases i <;> fin_cases j
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (half * (s * s + si * si) * gi * (2 * half)) * hl + (2 * half) * hg + h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (half * (s * s + si * si) * gi * (2 * half)) * hl + (2 * half) * hg + h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination hg

theorem p4I2 (lam li gi : R) (hl : lam * li = 1) (hg : gamma4 half s si * gi = 1) :
    mat4Mul (gauge4Inv half s si lam li gi) (gauge4 half s si lam) = mat4Id := by
  have hg' : half * (s * s + si * si) * gi = 1 := hg
  clear hg
  have hg := hg'
  funext i j
  fin_cases i <;> fin_cases j
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (half * (s * s + si * si) * gi * (2 * half)) * hl + (2 * half) * hg + h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (half * (s * s + si * si) * gi * (2 * half)) * hl + (2 * half) * hg + h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination hg

theorem p4CL (M : Mat4 R) (h0 : M 0 0 = 1) (hH : mat4Mul M d0H = mat4Mul d0H M)
    (hE : mat4Mul M (mat4Scale (gamma4 half s si) d0E) = mat4Mul (dqE s si) M)
    (hF : mat4Mul M d0F = mat4Mul (dqF s si) M) :
    M = gauge4 half s si ((M 1 1 - M 1 2) * si) := by
  have hM0 : M 0 0 = 1 := h0
  have H01 : 0 = 2*M 0 1 := by
    have := congrFun (congrFun hH 0) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have H02 : 0 = 2*M 0 2 := by
    have := congrFun (congrFun hH 0) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have H03 : -2*M 0 3 = 2*M 0 3 := by
    have := congrFun (congrFun hH 0) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have H10 : 2*M 1 0 = 0 := by
    have := congrFun (congrFun hH 1) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have H13 : -2*M 1 3 = 0 := by
    have := congrFun (congrFun hH 1) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have H20 : 2*M 2 0 = 0 := by
    have := congrFun (congrFun hH 2) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have H23 : -2*M 2 3 = 0 := by
    have := congrFun (congrFun hH 2) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have H30 : 2*M 3 0 = -2*M 3 0 := by
    have := congrFun (congrFun hH 3) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have H31 : 0 = -2*M 3 1 := by
    have := congrFun (congrFun hH 3) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have H32 : 0 = -2*M 3 2 := by
    have := congrFun (congrFun hH 3) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E00 : 0 = M 1 0*si + M 2 0*s := by
    have := congrFun (congrFun hE 0) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E01 : half*M 0 0*s^2 + half*M 0 0*si^2 = M 1 1*si + M 2 1*s := by
    have := congrFun (congrFun hE 0) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E02 : half*M 0 0*s^2 + half*M 0 0*si^2 = M 2 2*s + M 1 2*si := by
    have := congrFun (congrFun hE 0) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E03 : half*M 0 1*s^2 + half*M 0 1*si^2 + half*M 0 2*s^2 + half*M 0 2*si^2 = M 2 3*s + M 1 3*si := by
    have := congrFun (congrFun hE 0) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E10 : 0 = M 3 0*si := by
    have := congrFun (congrFun hE 1) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E11 : half*M 1 0*s^2 + half*M 1 0*si^2 = M 3 1*si := by
    have := congrFun (congrFun hE 1) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E12 : half*M 1 0*s^2 + half*M 1 0*si^2 = M 3 2*si := by
    have := congrFun (congrFun hE 1) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E13 : half*M 1 1*s^2 + half*M 1 1*si^2 + half*M 1 2*s^2 + half*M 1 2*si^2 = M 3 3*si := by
    have := congrFun (congrFun hE 1) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E20 : 0 = M 3 0*s := by
    have := congrFun (congrFun hE 2) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E21 : half*M 2 0*s^2 + half*M 2 0*si^2 = M 3 1*s := by
    have := congrFun (congrFun hE 2) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E22 : half*M 2 0*s^2 + half*M 2 0*si^2 = M 3 2*s := by
    have := congrFun (congrFun hE 2) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E23 : half*M 2 2*s^2 + half*M 2 2*si^2 + half*M 2 1*s^2 + half*M 2 1*si^2 = M 3 3*s := by
    have := congrFun (congrFun hE 2) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E31 : half*M 3 0*s^2 + half*M 3 0*si^2 = 0 := by
    have := congrFun (congrFun hE 3) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E32 : half*M 3 0*s^2 + half*M 3 0*si^2 = 0 := by
    have := congrFun (congrFun hE 3) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E33 : half*M 3 1*s^2 + half*M 3 1*si^2 + half*M 3 2*s^2 + half*M 3 2*si^2 = 0 := by
    have := congrFun (congrFun hE 3) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F00 : M 0 1 + M 0 2 = 0 := by
    have := congrFun (congrFun hF 0) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F01 : M 0 3 = 0 := by
    have := congrFun (congrFun hF 0) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F02 : M 0 3 = 0 := by
    have := congrFun (congrFun hF 0) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F10 : M 1 1 + M 1 2 = M 0 0*si := by
    have := congrFun (congrFun hF 1) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F11 : M 1 3 = M 0 1*si := by
    have := congrFun (congrFun hF 1) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F12 : M 1 3 = M 0 2*si := by
    have := congrFun (congrFun hF 1) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F13 : 0 = M 0 3*si := by
    have := congrFun (congrFun hF 1) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F20 : M 2 2 + M 2 1 = M 0 0*s := by
    have := congrFun (congrFun hF 2) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F21 : M 2 3 = M 0 1*s := by
    have := congrFun (congrFun hF 2) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F22 : M 2 3 = M 0 2*s := by
    have := congrFun (congrFun hF 2) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F23 : 0 = M 0 3*s := by
    have := congrFun (congrFun hF 2) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F30 : M 3 1 + M 3 2 = M 1 0*si + M 2 0*s := by
    have := congrFun (congrFun hF 3) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F31 : M 3 3 = M 1 1*si + M 2 1*s := by
    have := congrFun (congrFun hF 3) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F32 : M 3 3 = M 2 2*s + M 1 2*si := by
    have := congrFun (congrFun hF 3) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F33 : 0 = M 2 3*s + M 1 3*si := by
    have := congrFun (congrFun hF 3) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  funext i j
  fin_cases i <;> fin_cases j
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (1) * hM0
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (-half) * H01 + (-M 0 1) * h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (-half) * H02 + (-M 0 2) * h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (-half^2) * H03 + (-2*half*M 0 3 - M 0 3) * h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (half) * H10 + (-M 1 0) * h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (half) * F10 + (half*si) * hM0 + (-M 1 1) * h2 + (-half*M 1 1 + half*M 1 2) * hs
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (half) * F10 + (half*si) * hM0 + (-M 1 2) * h2 + (half*M 1 1 - half*M 1 2) * hs
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (-half) * H13 + (-M 1 3) * h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (half) * H20 + (-M 2 0) * h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (-si) * E01 + (-half*si^2) * F10 + (half*s) * hM0 + (M 1 1*si^2 + M 2 1*s*si - M 2 1) * h2 + (half*M 0 0*s - 2*half*M 2 1) * hs
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (-si) * E02 + (-half*si^2) * F10 + (half*s) * hM0 + (M 2 2*s*si - M 2 2 + M 1 2*si^2) * h2 + (half*M 0 0*s - 2*half*M 2 2) * hs
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (-half) * H23 + (-M 2 3) * h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (half^2) * H30 + (-2*half*M 3 0 - M 3 0) * h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (half) * H31 + (-M 3 1) * h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (half) * H32 + (-M 3 2) * h2
  · simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] <;>
      linear_combination (-s) * E13 + (half*s^3 + half*si) * F10 + (half*s^2 + half*si^2) * hM0 + (M 3 3*s*si - M 3 3) * h2 + (half*M 0 0*s^2 - 2*half*M 3 3 + half*M 1 1*si + half*M 1 2*si) * hs

theorem p4LAST (M : Mat4 R) (hE : mat4Mul M d0E = mat4Mul (dqE s si) M)
    (hF : mat4Mul M d0F = mat4Mul (dqF s si) M) :
    (s - si) * (s - si) * M 0 0 = 0 := by
  have E00 : 0 = M 1 0*si + M 2 0*s := by
    have := congrFun (congrFun hE 0) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E01 : M 0 0 = M 1 1*si + M 2 1*s := by
    have := congrFun (congrFun hE 0) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E02 : M 0 0 = M 2 2*s + M 1 2*si := by
    have := congrFun (congrFun hE 0) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E03 : M 0 1 + M 0 2 = M 2 3*s + M 1 3*si := by
    have := congrFun (congrFun hE 0) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E10 : 0 = M 3 0*si := by
    have := congrFun (congrFun hE 1) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E11 : M 1 0 = M 3 1*si := by
    have := congrFun (congrFun hE 1) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E12 : M 1 0 = M 3 2*si := by
    have := congrFun (congrFun hE 1) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E13 : M 1 1 + M 1 2 = M 3 3*si := by
    have := congrFun (congrFun hE 1) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E20 : 0 = M 3 0*s := by
    have := congrFun (congrFun hE 2) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E21 : M 2 0 = M 3 1*s := by
    have := congrFun (congrFun hE 2) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E22 : M 2 0 = M 3 2*s := by
    have := congrFun (congrFun hE 2) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E23 : M 2 2 + M 2 1 = M 3 3*s := by
    have := congrFun (congrFun hE 2) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E31 : M 3 0 = 0 := by
    have := congrFun (congrFun hE 3) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E32 : M 3 0 = 0 := by
    have := congrFun (congrFun hE 3) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have E33 : M 3 1 + M 3 2 = 0 := by
    have := congrFun (congrFun hE 3) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F00 : M 0 1 + M 0 2 = 0 := by
    have := congrFun (congrFun hF 0) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F01 : M 0 3 = 0 := by
    have := congrFun (congrFun hF 0) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F02 : M 0 3 = 0 := by
    have := congrFun (congrFun hF 0) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F10 : M 1 1 + M 1 2 = M 0 0*si := by
    have := congrFun (congrFun hF 1) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F11 : M 1 3 = M 0 1*si := by
    have := congrFun (congrFun hF 1) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F12 : M 1 3 = M 0 2*si := by
    have := congrFun (congrFun hF 1) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F13 : 0 = M 0 3*si := by
    have := congrFun (congrFun hF 1) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F20 : M 2 2 + M 2 1 = M 0 0*s := by
    have := congrFun (congrFun hF 2) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F21 : M 2 3 = M 0 1*s := by
    have := congrFun (congrFun hF 2) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F22 : M 2 3 = M 0 2*s := by
    have := congrFun (congrFun hF 2) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F23 : 0 = M 0 3*s := by
    have := congrFun (congrFun hF 2) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F30 : M 3 1 + M 3 2 = M 1 0*si + M 2 0*s := by
    have := congrFun (congrFun hF 3) 0
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F31 : M 3 3 = M 1 1*si + M 2 1*s := by
    have := congrFun (congrFun hF 3) 1
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F32 : M 3 3 = M 2 2*s + M 1 2*si := by
    have := congrFun (congrFun hF 3) 2
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  have F33 : 0 = M 2 3*s + M 1 3*si := by
    have := congrFun (congrFun hF 3) 3
    simp only [mat4Mul, flip4, gauge4, gauge4Inv, gamma4, rKZ4, rQ4, d0H, d0E, d0F, dqE, dqF, mat4Scale, mat4Id, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ↓reduceIte, Fin.reduceEq] at this
    linear_combination this
  linear_combination (-1) * E01 + (-1) * E02 + (s^3) * E13 + (-s) * E23 + (-s^3 - si) * F10 + (-M 0 0*s^2 - 2*M 0 0 + M 3 3*s^2) * hs

end p4

end OMA.X224W4C

open OMA.X224W4C in
theorem OMA.solution : type_of% @OMA.S_mo_457383.main :=
  ⟨fun A1 A2 A3 _ _ _ Q F G x => part1 A1 A2 A3 Q F G x,
   fun _ _ _ _ S => part2 S,
   fun A1 A2 A3 _ _ _ Q f1 f2 phi2 => part3 A1 A2 A3 Q f1 f2 phi2,
   fun _ _ half s si h2 hs =>
     ⟨fun lam => ⟨p4R half s si h2 hs lam, p4H half s si h2 hs lam, p4E half s si h2 hs lam,
        p4F half s si h2 hs lam, fun li gi hl hg =>
          ⟨p4I1 half s si h2 hs lam li gi hl hg, p4I2 half s si h2 hs lam li gi hl hg⟩⟩,
      fun M h0 hH hE hF => p4CL half s si h2 hs M h0 hH hE hF,
      fun M hE hF => p4LAST half s si h2 hs M hE hF⟩⟩
