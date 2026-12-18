/-
Copyright 2026 The Open Math Agents Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import OMAStatements.S_mo_423832
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Proof of `mo-423832`

We construct an explicit smooth `(2, 2, 2)` Wehler K3 surface `X = V(F₀) ⊆ (ℙ¹_ℂ)³`:
`F₀(x, y, z) = z₁² (x₀² y₁² - 3 x₀ x₁ y₀ y₁ + x₁² y₀² + x₁² y₁²) + z₀ z₁ x₀² y₀²`
`            + z₀² (x₀² y₀² + x₀² y₁² + x₁² y₀² - x₁² y₁²)`.
1. Prove closure of `IsTriHomogeneous` under arithmetic and polynomial substitution, hence closure
   of `IsRegularMap` and `RegularAut` under composition and iteration.
2. Verify `IsSmoothWehlerK3 F₀` directly on all homogeneous/affine strata using algebraic
   elimination and explicit Bézout identities.
3. Construct the Vieta deck involution `σ₁ ∈ RegularAut F₀` (covered by four principal Zariski
   opens) and the coordinate swap `swapXY ∈ RegularAut F₀`, yielding `σ₂ = swapXY ∘ σ₁ ∘ swapXY`.
4. Show that `τ n = (σ₂ ∘ σ₁)^n ∘ σ₂` are pairwise distinct order-2 regular automorphisms of `X`
   by tracking their action on the point `([1 : 1], [2 : 1], [0 : 1])` in the fiber `z = [0 : 1]`,
   where the orbit follows a strictly increasing integer recurrence.
-/

namespace OMA.P_mo_423832

open OMA.S_mo_423832

/-! ## Section 1: Trihomogeneous polynomials and composition of regular maps -/

section RegularMaps

private def vec2 (u v : ℂ) : Fin 2 → ℂ :=
  fun j => if j = 0 then u else v

private lemma vec2_zero (u v : ℂ) : vec2 u v 0 = u := rfl
private lemma vec2_one (u v : ℂ) : vec2 u v 1 = v := rfl

private lemma mk_exists (p : P1C) :
    ∃ (v : Fin 2 → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p :=
  ⟨p.rep, Projectivization.rep_nonzero p, Projectivization.mk_rep p⟩

private lemma vec2_ne_zero_of_fst {u v : ℂ} (hu : u ≠ 0) : vec2 u v ≠ 0 := by
  intro h
  exact hu (by simpa [vec2] using congr_fun h 0)

private lemma vec2_ne_zero_of_snd {u v : ℂ} (hv : v ≠ 0) : vec2 u v ≠ 0 := by
  intro h
  exact hv (by simpa [vec2] using congr_fun h 1)

private lemma vec2_eq_self (v : Fin 2 → ℂ) : vec2 (v 0) (v 1) = v := by
  funext j
  fin_cases j <;> rfl

private lemma proj_mk_eq_of_cross {u₁ v₁ u₂ v₂ : ℂ}
    (h₁ : vec2 u₁ v₁ ≠ 0) (h₂ : vec2 u₂ v₂ ≠ 0)
    (hcross : u₁ * v₂ = v₁ * u₂) :
    Projectivization.mk ℂ (vec2 u₁ v₁) h₁ = Projectivization.mk ℂ (vec2 u₂ v₂) h₂ := by
  rw [Projectivization.mk_eq_mk_iff]
  by_cases hu₂ : u₂ = 0
  · have hv₂ : v₂ ≠ 0 := by
      intro hv
      apply h₂
      funext j; fin_cases j <;> simp [vec2, hu₂, hv]
    have hu₁ : u₁ = 0 := by
      have : u₁ * v₂ = 0 := by rw [hcross, hu₂, mul_zero]
      exact (mul_eq_zero.mp this).resolve_right hv₂
    have hv₁ : v₁ ≠ 0 := by
      intro hv
      apply h₁
      funext j; fin_cases j <;> simp [vec2, hu₁, hv]
    refine ⟨Units.mk0 (v₁ / v₂) (div_ne_zero hv₁ hv₂), ?_⟩
    funext j; fin_cases j
    · simp [vec2, hu₁, hu₂]
    · simp [vec2, Units.smul_def, smul_eq_mul, div_mul_cancel₀ _ hv₂]
  · have hu₁ : u₁ ≠ 0 := by
      intro hu
      have hv₁ : v₁ ≠ 0 := by
        intro hv
        apply h₁
        funext j; fin_cases j <;> simp [vec2, hu, hv]
      have : v₁ * u₂ = 0 := by rw [← hcross, hu, zero_mul]
      exact (mul_eq_zero.mp this).elim hv₁ hu₂
    refine ⟨Units.mk0 (u₁ / u₂) (div_ne_zero hu₁ hu₂), ?_⟩
    funext j; fin_cases j
    · simp [vec2, Units.smul_def, smul_eq_mul, div_mul_cancel₀ _ hu₂]
    · change (u₁ / u₂) * v₂ = v₁
      rw [div_mul_eq_mul_div, hcross, mul_div_cancel_right₀ _ hu₂]

private lemma eval6_smul {d₁ d₂ d₃ : ℕ} {P : MvPolynomial (Fin 6) ℂ}
    (hP : IsTriHomogeneous d₁ d₂ d₃ P) (a b c : ℂ) (x y z : Fin 2 → ℂ) :
    eval6 P (a • x) (b • y) (c • z) = a ^ d₁ * b ^ d₂ * c ^ d₃ * eval6 P x y z := by
  unfold eval6
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨h1, h2, h3⟩ := hP m hm
  rw [Fin.prod_univ_six, Fin.prod_univ_six]
  change P.coeff m *
      ((a * x 0) ^ (m 0) * (a * x 1) ^ (m 1) * (b * y 0) ^ (m 2) * (b * y 1) ^ (m 3) *
        (c * z 0) ^ (m 4) * (c * z 1) ^ (m 5)) =
    a ^ d₁ * b ^ d₂ * c ^ d₃ *
      (P.coeff m * (x 0 ^ (m 0) * x 1 ^ (m 1) * y 0 ^ (m 2) * y 1 ^ (m 3) *
        z 0 ^ (m 4) * z 1 ^ (m 5)))
  simp only [mul_pow]
  have hpow : a ^ (m 0) * a ^ (m 1) = a ^ d₁ := by rw [← pow_add, h1]
  have hpow2 : b ^ (m 2) * b ^ (m 3) = b ^ d₂ := by rw [← pow_add, h2]
  have hpow3 : c ^ (m 4) * c ^ (m 5) = c ^ d₃ := by rw [← pow_add, h3]
  calc
    P.coeff m *
        ((a ^ (m 0) * x 0 ^ (m 0)) * (a ^ (m 1) * x 1 ^ (m 1)) *
          (b ^ (m 2) * y 0 ^ (m 2)) * (b ^ (m 3) * y 1 ^ (m 3)) *
          (c ^ (m 4) * z 0 ^ (m 4)) * (c ^ (m 5) * z 1 ^ (m 5)))
      = (a ^ (m 0) * a ^ (m 1)) * (b ^ (m 2) * b ^ (m 3)) * (c ^ (m 4) * c ^ (m 5)) *
        (P.coeff m * (x 0 ^ (m 0) * x 1 ^ (m 1) * y 0 ^ (m 2) * y 1 ^ (m 3) *
          z 0 ^ (m 4) * z 1 ^ (m 5))) := by ring
    _ = a ^ d₁ * b ^ d₂ * c ^ d₃ *
        (P.coeff m * (x 0 ^ (m 0) * x 1 ^ (m 1) * y 0 ^ (m 2) * y 1 ^ (m 3) *
          z 0 ^ (m 4) * z 1 ^ (m 5))) := by rw [hpow, hpow2, hpow3]

private lemma vanishesAt_iff_of_triHomogeneous {d₁ d₂ d₃ : ℕ} {P : MvPolynomial (Fin 6) ℂ}
    (hP : IsTriHomogeneous d₁ d₂ d₃ P) {x y z : Fin 2 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    VanishesAt P
      (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy, Projectivization.mk ℂ z hz) ↔
      eval6 P x y z = 0 := by
  constructor
  · intro h
    exact h x y z hx hy hz rfl
  · intro h0 x' y' z' hx' hy' hz' heq
    have hpx : Projectivization.mk ℂ x hx = Projectivization.mk ℂ x' hx' :=
      congrArg Prod.fst heq
    have hpy : Projectivization.mk ℂ y hy = Projectivization.mk ℂ y' hy' :=
      congrArg (fun t => t.2.1) heq
    have hpz : Projectivization.mk ℂ z hz = Projectivization.mk ℂ z' hz' :=
      congrArg (fun t => t.2.2) heq
    rw [Projectivization.mk_eq_mk_iff] at hpx hpy hpz
    obtain ⟨a, ha⟩ := hpx
    obtain ⟨b, hb⟩ := hpy
    obtain ⟨c, hc⟩ := hpz
    have hev := eval6_smul hP (a : ℂ) (b : ℂ) (c : ℂ) x' y' z'
    rw [← Units.smul_def, ← Units.smul_def, ← Units.smul_def, ha, hb, hc, h0] at hev
    have hne : (a : ℂ) ^ d₁ * (b : ℂ) ^ d₂ * (c : ℂ) ^ d₃ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ a.ne_zero) (pow_ne_zero _ b.ne_zero))
        (pow_ne_zero _ c.ne_zero)
    exact (mul_eq_zero.mp hev.symm).resolve_left hne

private lemma isTriHomogeneous_C (c : ℂ) :
    IsTriHomogeneous 0 0 0 (MvPolynomial.C c) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  have hm0 : 0 = m := by
    by_contra hne
    exact hm (if_neg hne)
  subst hm0
  simp

private lemma isTriHomogeneous_X0 : IsTriHomogeneous 1 0 0 (MvPolynomial.X 0) := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp

private lemma isTriHomogeneous_X1 : IsTriHomogeneous 1 0 0 (MvPolynomial.X 1) := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp

private lemma isTriHomogeneous_X2 : IsTriHomogeneous 0 1 0 (MvPolynomial.X 2) := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp

private lemma isTriHomogeneous_X3 : IsTriHomogeneous 0 1 0 (MvPolynomial.X 3) := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp

private lemma isTriHomogeneous_X4 : IsTriHomogeneous 0 0 1 (MvPolynomial.X 4) := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp

private lemma isTriHomogeneous_X5 : IsTriHomogeneous 0 0 1 (MvPolynomial.X 5) := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp

private lemma isTriHomogeneous_add {d₁ d₂ d₃ : ℕ} {P Q : MvPolynomial (Fin 6) ℂ}
    (hP : IsTriHomogeneous d₁ d₂ d₃ P) (hQ : IsTriHomogeneous d₁ d₂ d₃ Q) :
    IsTriHomogeneous d₁ d₂ d₃ (P + Q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

private lemma isTriHomogeneous_neg {d₁ d₂ d₃ : ℕ} {P : MvPolynomial (Fin 6) ℂ}
    (hP : IsTriHomogeneous d₁ d₂ d₃ P) :
    IsTriHomogeneous d₁ d₂ d₃ (-P) := by
  intro m hm
  apply hP m
  rw [MvPolynomial.mem_support_iff] at hm ⊢
  intro h0
  apply hm
  have hsum : MvPolynomial.coeff m (-P) + MvPolynomial.coeff m P = 0 := by
    rw [← MvPolynomial.coeff_add, neg_add_cancel, MvPolynomial.coeff_zero]
  rw [h0, add_zero] at hsum
  exact hsum

private lemma isTriHomogeneous_sub {d₁ d₂ d₃ : ℕ} {P Q : MvPolynomial (Fin 6) ℂ}
    (hP : IsTriHomogeneous d₁ d₂ d₃ P) (hQ : IsTriHomogeneous d₁ d₂ d₃ Q) :
    IsTriHomogeneous d₁ d₂ d₃ (P - Q) := by
  rw [sub_eq_add_neg]
  exact isTriHomogeneous_add hP (isTriHomogeneous_neg hQ)

private lemma isTriHomogeneous_mul {d₁ d₂ d₃ e₁ e₂ e₃ : ℕ} {P Q : MvPolynomial (Fin 6) ℂ}
    (hP : IsTriHomogeneous d₁ d₂ d₃ P) (hQ : IsTriHomogeneous e₁ e₂ e₃ Q) :
    IsTriHomogeneous (d₁ + e₁) (d₂ + e₂) (d₃ + e₃) (P * Q) := by
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  obtain ⟨h1, h2, h3⟩ := hP m₁ hm₁
  obtain ⟨k1, k2, k3⟩ := hQ m₂ hm₂
  simp only [Finsupp.add_apply]
  omega

private lemma isTriHomogeneous_pow {d₁ d₂ d₃ : ℕ} {P : MvPolynomial (Fin 6) ℂ}
    (hP : IsTriHomogeneous d₁ d₂ d₃ P) (n : ℕ) :
    IsTriHomogeneous (n * d₁) (n * d₂) (n * d₃) (P ^ n) := by
  induction n with
  | zero =>
    simpa [pow_zero] using isTriHomogeneous_C 1
  | succ k ih =>
    rw [pow_succ]
    have h := isTriHomogeneous_mul ih hP
    simpa [Nat.succ_mul] using h

private lemma isTriHomogeneous_smul {d₁ d₂ d₃ : ℕ} {P : MvPolynomial (Fin 6) ℂ}
    (c : ℂ) (hP : IsTriHomogeneous d₁ d₂ d₃ P) :
    IsTriHomogeneous d₁ d₂ d₃ (MvPolynomial.C c * P) := by
  simpa using isTriHomogeneous_mul (isTriHomogeneous_C c) hP

private noncomputable def subst6 (H P₀ P₁ Q₀ Q₁ R₀ R₁ : MvPolynomial (Fin 6) ℂ) :
    MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.aeval (fun i : Fin 6 =>
    match i.val with
    | 0 => P₀
    | 1 => P₁
    | 2 => Q₀
    | 3 => Q₁
    | 4 => R₀
    | _ => R₁) H

private lemma eval6_subst6 (H P₀ P₁ Q₀ Q₁ R₀ R₁ : MvPolynomial (Fin 6) ℂ)
    (x y z : Fin 2 → ℂ) :
    eval6 (subst6 H P₀ P₁ Q₀ Q₁ R₀ R₁) x y z =
      eval6 H
        (vec2 (eval6 P₀ x y z) (eval6 P₁ x y z))
        (vec2 (eval6 Q₀ x y z) (eval6 Q₁ x y z))
        (vec2 (eval6 R₀ x y z) (eval6 R₁ x y z)) := by
  unfold eval6 subst6
  let ev : MvPolynomial (Fin 6) ℂ →+* ℂ := MvPolynomial.eval (fun i : Fin 6 =>
    match i.val with
    | 0 => x 0
    | 1 => x 1
    | 2 => y 0
    | 3 => y 1
    | 4 => z 0
    | _ => z 1)
  change ev (MvPolynomial.aeval _ H) = _
  rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  have hcomp : ev.comp (algebraMap ℂ (MvPolynomial (Fin 6) ℂ)) = RingHom.id ℂ := by
    ext c
    simp [ev]
  rw [hcomp]
  change MvPolynomial.eval _ H = MvPolynomial.eval _ H
  congr 1
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma isTriHomogeneous_subst6
    {d₁ d₂ d₃ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℕ}
    {H P₀ P₁ Q₀ Q₁ R₀ R₁ : MvPolynomial (Fin 6) ℂ}
    (hH : IsTriHomogeneous d₁ d₂ d₃ H)
    (hP₀ : IsTriHomogeneous a₁ a₂ a₃ P₀) (hP₁ : IsTriHomogeneous a₁ a₂ a₃ P₁)
    (hQ₀ : IsTriHomogeneous b₁ b₂ b₃ Q₀) (hQ₁ : IsTriHomogeneous b₁ b₂ b₃ Q₁)
    (hR₀ : IsTriHomogeneous c₁ c₂ c₃ R₀) (hR₁ : IsTriHomogeneous c₁ c₂ c₃ R₁) :
    IsTriHomogeneous
      (d₁ * a₁ + d₂ * b₁ + d₃ * c₁)
      (d₁ * a₂ + d₂ * b₂ + d₃ * c₂)
      (d₁ * a₃ + d₂ * b₃ + d₃ * c₃)
      (subst6 H P₀ P₁ Q₀ Q₁ R₀ R₁) := by
  classical
  have hsum : subst6 H P₀ P₁ Q₀ Q₁ R₀ R₁ =
      ∑ m ∈ H.support, MvPolynomial.C (H.coeff m) *
        (P₀ ^ (m 0) * P₁ ^ (m 1) * Q₀ ^ (m 2) * Q₁ ^ (m 3) * R₀ ^ (m 4) * R₁ ^ (m 5)) := by
    unfold subst6
    conv_lhs => rw [MvPolynomial.as_sum H]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_six]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rfl
  rw [hsum]
  intro k hk
  have hsupp := MvPolynomial.support_sum (s := H.support)
    (f := fun m => MvPolynomial.C (H.coeff m) *
      (P₀ ^ (m 0) * P₁ ^ (m 1) * Q₀ ^ (m 2) * Q₁ ^ (m 3) * R₀ ^ (m 4) * R₁ ^ (m 5)))
  obtain ⟨m, hm, hkm⟩ := Finset.mem_biUnion.mp (hsupp hk)
  obtain ⟨h1, h2, h3⟩ := hH m hm
  have hterm : IsTriHomogeneous
      ((m 0 + m 1) * a₁ + (m 2 + m 3) * b₁ + (m 4 + m 5) * c₁)
      ((m 0 + m 1) * a₂ + (m 2 + m 3) * b₂ + (m 4 + m 5) * c₂)
      ((m 0 + m 1) * a₃ + (m 2 + m 3) * b₃ + (m 4 + m 5) * c₃)
      (MvPolynomial.C (H.coeff m) *
        (P₀ ^ (m 0) * P₁ ^ (m 1) * Q₀ ^ (m 2) * Q₁ ^ (m 3) * R₀ ^ (m 4) * R₁ ^ (m 5))) := by
    have hp := isTriHomogeneous_mul (isTriHomogeneous_pow hP₀ (m 0)) (isTriHomogeneous_pow hP₁ (m 1))
    have hq := isTriHomogeneous_mul (isTriHomogeneous_pow hQ₀ (m 2)) (isTriHomogeneous_pow hQ₁ (m 3))
    have hr := isTriHomogeneous_mul (isTriHomogeneous_pow hR₀ (m 4)) (isTriHomogeneous_pow hR₁ (m 5))
    have hpq := isTriHomogeneous_mul hp hq
    have hpqr := isTriHomogeneous_mul hpq hr
    have hall := isTriHomogeneous_smul (H.coeff m) hpqr
    have heq1 : m 0 * a₁ + m 1 * a₁ + (m 2 * b₁ + m 3 * b₁) + (m 4 * c₁ + m 5 * c₁) =
        (m 0 + m 1) * a₁ + (m 2 + m 3) * b₁ + (m 4 + m 5) * c₁ := by ring
    have heq2 : m 0 * a₂ + m 1 * a₂ + (m 2 * b₂ + m 3 * b₂) + (m 4 * c₂ + m 5 * c₂) =
        (m 0 + m 1) * a₂ + (m 2 + m 3) * b₂ + (m 4 + m 5) * c₂ := by ring
    have heq3 : m 0 * a₃ + m 1 * a₃ + (m 2 * b₃ + m 3 * b₃) + (m 4 * c₃ + m 5 * c₃) =
        (m 0 + m 1) * a₃ + (m 2 + m 3) * b₃ + (m 4 + m 5) * c₃ := by ring
    rw [heq1, heq2, heq3] at hall
    simpa [mul_assoc] using hall
  rw [h1, h2, h3] at hterm
  exact hterm k hkm

private lemma isRegularMap_id (F : MvPolynomial (Fin 6) ℂ) :
    IsRegularMap F id := by
  intro p
  refine ⟨0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1,
    MvPolynomial.C 1,
    MvPolynomial.X 0, MvPolynomial.X 1,
    MvPolynomial.X 2, MvPolynomial.X 3,
    MvPolynomial.X 4, MvPolynomial.X 5,
    isTriHomogeneous_C 1, ?_,
    isTriHomogeneous_X0, isTriHomogeneous_X1,
    isTriHomogeneous_X2, isTriHomogeneous_X3,
    isTriHomogeneous_X4, isTriHomogeneous_X5, ?_⟩
  · intro hvan
    obtain ⟨x, hx, hpx⟩ := mk_exists p.1.1
    obtain ⟨y, hy, hpy⟩ := mk_exists p.1.2.1
    obtain ⟨z, hz, hpz⟩ := mk_exists p.1.2.2
    have h1 := hvan x y z hx hy hz (by ext <;> simp [hpx, hpy, hpz])
    simp [eval6] at h1
  · intro q x y z hx hy hz _ hq
    have hP : (fun j : Fin 2 => if j = 0 then eval6 (MvPolynomial.X 0) x y z
        else eval6 (MvPolynomial.X 1) x y z) = x := by
      funext j; fin_cases j <;> simp [eval6]
    have hQ : (fun j : Fin 2 => if j = 0 then eval6 (MvPolynomial.X 2) x y z
        else eval6 (MvPolynomial.X 3) x y z) = y := by
      funext j; fin_cases j <;> simp [eval6]
    have hR : (fun j : Fin 2 => if j = 0 then eval6 (MvPolynomial.X 4) x y z
        else eval6 (MvPolynomial.X 5) x y z) = z := by
      funext j; fin_cases j <;> simp [eval6]
    refine ⟨by rw [hP]; exact hx, by rw [hQ]; exact hy, by rw [hR]; exact hz, ?_⟩
    simp only [id_eq, hq]
    congr 1 <;> [skip; congr 1]
    · simp only [hP]
    · simp only [hQ]
    · simp only [hR]

private lemma isRegularMap_comp {F : MvPolynomial (Fin 6) ℂ}
    {f g : WehlerSurface F → WehlerSurface F}
    (hg : IsRegularMap F g) (hf : IsRegularMap F f) :
    IsRegularMap F (g ∘ f) := by
  intro p
  obtain ⟨g₁, g₂, g₃, a₁, a₂, a₃, b₁, b₂, b₃, c₁, c₂, c₃,
    G₁, P₀, P₁, Q₀, Q₁, R₀, R₁,
    hG₁, hG₁p, hP₀, hP₁, hQ₀, hQ₁, hR₀, hR₁, hf_eq⟩ := hf p
  obtain ⟨h₁, h₂, h₃, u₁, u₂, u₃, v₁, v₂, v₃, w₁, w₂, w₃,
    G₂, U₀, U₁, V₀, V₁, W₀, W₁,
    hG₂, hG₂fp, hU₀, hU₁, hV₀, hV₁, hW₀, hW₁, hg_eq⟩ := hg (f p)
  let G₂' := subst6 G₂ P₀ P₁ Q₀ Q₁ R₀ R₁
  let G := G₁ * G₂'
  let U₀' := subst6 U₀ P₀ P₁ Q₀ Q₁ R₀ R₁
  let U₁' := subst6 U₁ P₀ P₁ Q₀ Q₁ R₀ R₁
  let V₀' := subst6 V₀ P₀ P₁ Q₀ Q₁ R₀ R₁
  let V₁' := subst6 V₁ P₀ P₁ Q₀ Q₁ R₀ R₁
  let W₀' := subst6 W₀ P₀ P₁ Q₀ Q₁ R₀ R₁
  let W₁' := subst6 W₁ P₀ P₁ Q₀ Q₁ R₀ R₁
  have hG₂' := isTriHomogeneous_subst6 hG₂ hP₀ hP₁ hQ₀ hQ₁ hR₀ hR₁
  have hG := isTriHomogeneous_mul hG₁ hG₂'
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    G, U₀', U₁', V₀', V₁', W₀', W₁',
    hG, ?_,
    isTriHomogeneous_subst6 hU₀ hP₀ hP₁ hQ₀ hQ₁ hR₀ hR₁,
    isTriHomogeneous_subst6 hU₁ hP₀ hP₁ hQ₀ hQ₁ hR₀ hR₁,
    isTriHomogeneous_subst6 hV₀ hP₀ hP₁ hQ₀ hQ₁ hR₀ hR₁,
    isTriHomogeneous_subst6 hV₁ hP₀ hP₁ hQ₀ hQ₁ hR₀ hR₁,
    isTriHomogeneous_subst6 hW₀ hP₀ hP₁ hQ₀ hQ₁ hR₀ hR₁,
    isTriHomogeneous_subst6 hW₁ hP₀ hP₁ hQ₀ hQ₁ hR₀ hR₁,
    ?_⟩
  · intro hvan
    obtain ⟨x, hx, hpx⟩ := mk_exists p.1.1
    obtain ⟨y, hy, hpy⟩ := mk_exists p.1.2.1
    obtain ⟨z, hz, hpz⟩ := mk_exists p.1.2.2
    have hp_eq : p.1 = (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy,
        Projectivization.mk ℂ z hz) := by
      ext <;> simp [hpx, hpy, hpz]
    have hG_zero : eval6 G x y z = 0 := hvan x y z hx hy hz hp_eq
    have hG₁_ne : eval6 G₁ x y z ≠ 0 := by
      intro h0
      exact hG₁p ((vanishesAt_iff_of_triHomogeneous hG₁ hx hy hz).mpr h0 |> fun hv => by
        rwa [hp_eq])
    have hmul : eval6 G x y z = eval6 G₁ x y z * eval6 G₂' x y z := by
      simp [G, eval6]
    rw [hmul] at hG_zero
    have hG₂'_zero : eval6 G₂' x y z = 0 := (mul_eq_zero.mp hG_zero).resolve_left hG₁_ne
    obtain ⟨hP, hQ, hR, hfp⟩ := hf_eq p x y z hx hy hz hG₁p hp_eq
    have hG₂_eval : eval6 G₂
        (vec2 (eval6 P₀ x y z) (eval6 P₁ x y z))
        (vec2 (eval6 Q₀ x y z) (eval6 Q₁ x y z))
        (vec2 (eval6 R₀ x y z) (eval6 R₁ x y z)) = 0 := by
      rw [← eval6_subst6]; exact hG₂'_zero
    apply hG₂fp
    rw [hfp]
    exact (vanishesAt_iff_of_triHomogeneous hG₂ hP hQ hR).mpr hG₂_eval
  · intro q x y z hx hy hz hGq hq
    have hG_ne : eval6 G x y z ≠ 0 := by
      intro h0
      apply hGq
      rw [hq]
      exact (vanishesAt_iff_of_triHomogeneous hG hx hy hz).mpr h0
    have hmul : eval6 G x y z = eval6 G₁ x y z * eval6 G₂' x y z := by
      simp [G, eval6]
    rw [hmul] at hG_ne
    have hG₁_ne : eval6 G₁ x y z ≠ 0 := left_ne_zero_of_mul hG_ne
    have hG₂'_ne : eval6 G₂' x y z ≠ 0 := right_ne_zero_of_mul hG_ne
    have hG₁q : ¬ VanishesAt G₁ q.1 := by
      intro hv
      exact hG₁_ne (hv x y z hx hy hz hq)
    obtain ⟨hP, hQ, hR, hfq⟩ := hf_eq q x y z hx hy hz hG₁q hq
    have hG₂fq : ¬ VanishesAt G₂ (f q).1 := by
      intro hv
      apply hG₂'_ne
      rw [show G₂' = subst6 G₂ P₀ P₁ Q₀ Q₁ R₀ R₁ from rfl, eval6_subst6]
      exact hv _ _ _ hP hQ hR hfq
    obtain ⟨hU, hV, hW, hgfq⟩ := hg_eq (f q) _ _ _ hP hQ hR hG₂fq hfq
    have hUeq : (fun j : Fin 2 => if j = 0 then eval6 U₀' x y z else eval6 U₁' x y z) =
        (fun j : Fin 2 => if j = 0 then eval6 U₀ (vec2 (eval6 P₀ x y z) (eval6 P₁ x y z))
            (vec2 (eval6 Q₀ x y z) (eval6 Q₁ x y z)) (vec2 (eval6 R₀ x y z) (eval6 R₁ x y z))
          else eval6 U₁ (vec2 (eval6 P₀ x y z) (eval6 P₁ x y z))
            (vec2 (eval6 Q₀ x y z) (eval6 Q₁ x y z)) (vec2 (eval6 R₀ x y z) (eval6 R₁ x y z))) := by
      funext j; fin_cases j <;> simp [U₀', U₁', eval6_subst6]
    have hVeq : (fun j : Fin 2 => if j = 0 then eval6 V₀' x y z else eval6 V₁' x y z) =
        (fun j : Fin 2 => if j = 0 then eval6 V₀ (vec2 (eval6 P₀ x y z) (eval6 P₁ x y z))
            (vec2 (eval6 Q₀ x y z) (eval6 Q₁ x y z)) (vec2 (eval6 R₀ x y z) (eval6 R₁ x y z))
          else eval6 V₁ (vec2 (eval6 P₀ x y z) (eval6 P₁ x y z))
            (vec2 (eval6 Q₀ x y z) (eval6 Q₁ x y z)) (vec2 (eval6 R₀ x y z) (eval6 R₁ x y z))) := by
      funext j; fin_cases j <;> simp [V₀', V₁', eval6_subst6]
    have hWeq : (fun j : Fin 2 => if j = 0 then eval6 W₀' x y z else eval6 W₁' x y z) =
        (fun j : Fin 2 => if j = 0 then eval6 W₀ (vec2 (eval6 P₀ x y z) (eval6 P₁ x y z))
            (vec2 (eval6 Q₀ x y z) (eval6 Q₁ x y z)) (vec2 (eval6 R₀ x y z) (eval6 R₁ x y z))
          else eval6 W₁ (vec2 (eval6 P₀ x y z) (eval6 P₁ x y z))
            (vec2 (eval6 Q₀ x y z) (eval6 Q₁ x y z)) (vec2 (eval6 R₀ x y z) (eval6 R₁ x y z))) := by
      funext j; fin_cases j <;> simp [W₀', W₁', eval6_subst6]
    refine ⟨by rw [hUeq]; exact hU, by rw [hVeq]; exact hV, by rw [hWeq]; exact hW, ?_⟩
    simp only [Function.comp_apply, hgfq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [hUeq]; rfl
    · simp only [hVeq]; rfl
    · simp only [hWeq]; rfl

private def regAutId (F : MvPolynomial (Fin 6) ℂ) : RegularAut F where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  regular_toFun := isRegularMap_id F
  regular_invFun := isRegularMap_id F

private def regAutComp {F : MvPolynomial (Fin 6) ℂ} (g f : RegularAut F) : RegularAut F where
  toFun := g.toFun ∘ f.toFun
  invFun := f.invFun ∘ g.invFun
  left_inv x := by simp only [Function.comp_apply]; rw [g.left_inv, f.left_inv]
  right_inv x := by simp only [Function.comp_apply]; rw [f.right_inv, g.right_inv]
  regular_toFun := isRegularMap_comp g.regular_toFun f.regular_toFun
  regular_invFun := isRegularMap_comp f.regular_invFun g.regular_invFun

private def regAutPow {F : MvPolynomial (Fin 6) ℂ} (f : RegularAut F) : ℕ → RegularAut F
  | 0 => regAutId F
  | n + 1 => regAutComp f (regAutPow f n)

private lemma regAutPow_toFun {F : MvPolynomial (Fin 6) ℂ} (f : RegularAut F) (n : ℕ) :
    (regAutPow f n).toFun = f.toFun^[n] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    funext x
    simp [regAutPow, regAutComp, ih, Function.iterate_succ_apply']

end RegularMaps

/-! ## Section 2: Explicit smooth `(2, 2, 2)` Wehler K3 surface `F₀` -/

section WehlerK3

private noncomputable abbrev X0 : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 0
private noncomputable abbrev X1 : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 1
private noncomputable abbrev X2 : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 2
private noncomputable abbrev X3 : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 3
private noncomputable abbrev X4 : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 4
private noncomputable abbrev X5 : MvPolynomial (Fin 6) ℂ := MvPolynomial.X 5

/-- Coefficients of `F₀` as a quadratic form in `(x₀, x₁)`. -/
private noncomputable def A1 : MvPolynomial (Fin 6) ℂ :=
  X2 ^ 2 * X4 ^ 2 + X2 ^ 2 * X4 * X5 + X3 ^ 2 * X4 ^ 2 + X3 ^ 2 * X5 ^ 2

private noncomputable def B1 : MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.C (-3) * X2 * X3 * X5 ^ 2

private noncomputable def C1 : MvPolynomial (Fin 6) ℂ :=
  X2 ^ 2 * X4 ^ 2 + X2 ^ 2 * X5 ^ 2 - X3 ^ 2 * X4 ^ 2 + X3 ^ 2 * X5 ^ 2

/-- The defining `(2, 2, 2)` polynomial of our smooth Wehler K3 surface. -/
private noncomputable def F0 : MvPolynomial (Fin 6) ℂ :=
  A1 * X0 ^ 2 + B1 * X0 * X1 + C1 * X1 ^ 2

private lemma isTriHomogeneous_A1 : IsTriHomogeneous 0 2 2 A1 := by
  unfold A1
  have h1 : IsTriHomogeneous 0 2 2 (X2 ^ 2 * X4 ^ 2) := by
    simpa using isTriHomogeneous_mul (isTriHomogeneous_pow isTriHomogeneous_X2 2)
      (isTriHomogeneous_pow isTriHomogeneous_X4 2)
  have h2 : IsTriHomogeneous 0 2 2 (X2 ^ 2 * X4 * X5) := by
    simpa using isTriHomogeneous_mul
      (isTriHomogeneous_mul (isTriHomogeneous_pow isTriHomogeneous_X2 2) isTriHomogeneous_X4)
      isTriHomogeneous_X5
  have h3 : IsTriHomogeneous 0 2 2 (X3 ^ 2 * X4 ^ 2) := by
    simpa using isTriHomogeneous_mul (isTriHomogeneous_pow isTriHomogeneous_X3 2)
      (isTriHomogeneous_pow isTriHomogeneous_X4 2)
  have h4 : IsTriHomogeneous 0 2 2 (X3 ^ 2 * X5 ^ 2) := by
    simpa using isTriHomogeneous_mul (isTriHomogeneous_pow isTriHomogeneous_X3 2)
      (isTriHomogeneous_pow isTriHomogeneous_X5 2)
  exact isTriHomogeneous_add (isTriHomogeneous_add (isTriHomogeneous_add h1 h2) h3) h4

private lemma isTriHomogeneous_B1 : IsTriHomogeneous 0 2 2 B1 := by
  unfold B1
  have h := isTriHomogeneous_mul
    (isTriHomogeneous_mul (isTriHomogeneous_smul (-3) isTriHomogeneous_X2) isTriHomogeneous_X3)
    (isTriHomogeneous_pow isTriHomogeneous_X5 2)
  simpa using h

private lemma isTriHomogeneous_C1 : IsTriHomogeneous 0 2 2 C1 := by
  unfold C1
  have h1 : IsTriHomogeneous 0 2 2 (X2 ^ 2 * X4 ^ 2) := by
    simpa using isTriHomogeneous_mul (isTriHomogeneous_pow isTriHomogeneous_X2 2)
      (isTriHomogeneous_pow isTriHomogeneous_X4 2)
  have h2 : IsTriHomogeneous 0 2 2 (X2 ^ 2 * X5 ^ 2) := by
    simpa using isTriHomogeneous_mul (isTriHomogeneous_pow isTriHomogeneous_X2 2)
      (isTriHomogeneous_pow isTriHomogeneous_X5 2)
  have h3 : IsTriHomogeneous 0 2 2 (X3 ^ 2 * X4 ^ 2) := by
    simpa using isTriHomogeneous_mul (isTriHomogeneous_pow isTriHomogeneous_X3 2)
      (isTriHomogeneous_pow isTriHomogeneous_X4 2)
  have h4 : IsTriHomogeneous 0 2 2 (X3 ^ 2 * X5 ^ 2) := by
    simpa using isTriHomogeneous_mul (isTriHomogeneous_pow isTriHomogeneous_X3 2)
      (isTriHomogeneous_pow isTriHomogeneous_X5 2)
  exact isTriHomogeneous_add (isTriHomogeneous_sub (isTriHomogeneous_add h1 h2) h3) h4

private lemma isTriHomogeneous_F0 : IsTriHomogeneous 2 2 2 F0 := by
  unfold F0
  have h1 : IsTriHomogeneous 2 2 2 (A1 * X0 ^ 2) := by
    simpa using isTriHomogeneous_mul isTriHomogeneous_A1
      (isTriHomogeneous_pow isTriHomogeneous_X0 2)
  have h2 : IsTriHomogeneous 2 2 2 (B1 * X0 * X1) := by
    simpa using isTriHomogeneous_mul
      (isTriHomogeneous_mul isTriHomogeneous_B1 isTriHomogeneous_X0) isTriHomogeneous_X1
  have h3 : IsTriHomogeneous 2 2 2 (C1 * X1 ^ 2) := by
    simpa using isTriHomogeneous_mul isTriHomogeneous_C1
      (isTriHomogeneous_pow isTriHomogeneous_X1 2)
  exact isTriHomogeneous_add (isTriHomogeneous_add h1 h2) h3

private lemma eval6_A1 (x y z : Fin 2 → ℂ) :
    eval6 A1 x y z =
      y 0 ^ 2 * z 0 ^ 2 + y 0 ^ 2 * z 0 * z 1 + y 1 ^ 2 * z 0 ^ 2 + y 1 ^ 2 * z 1 ^ 2 := by
  simp [A1, eval6]

private lemma eval6_B1 (x y z : Fin 2 → ℂ) :
    eval6 B1 x y z = -3 * y 0 * y 1 * z 1 ^ 2 := by
  simp [B1, eval6]

private lemma eval6_C1 (x y z : Fin 2 → ℂ) :
    eval6 C1 x y z =
      y 0 ^ 2 * z 0 ^ 2 + y 0 ^ 2 * z 1 ^ 2 - y 1 ^ 2 * z 0 ^ 2 + y 1 ^ 2 * z 1 ^ 2 := by
  simp [C1, eval6]

private lemma eval6_F0 (x y z : Fin 2 → ℂ) :
    eval6 F0 x y z =
      eval6 A1 x y z * x 0 ^ 2 + eval6 B1 x y z * x 0 * x 1 + eval6 C1 x y z * x 1 ^ 2 := by
  simp [F0, eval6]

private lemma eval6_F0_symm (x y z : Fin 2 → ℂ) :
    eval6 F0 y x z = eval6 F0 x y z := by
  rw [eval6_F0, eval6_F0, eval6_A1, eval6_B1, eval6_C1, eval6_A1, eval6_B1, eval6_C1]
  ring

private lemma eval6_pderiv0_F0 (x y z : Fin 2 → ℂ) :
    eval6 (MvPolynomial.pderiv 0 F0) x y z =
      2 * x 0 * (y 0 ^ 2 * z 0 ^ 2 + y 0 ^ 2 * z 0 * z 1 + y 1 ^ 2 * z 0 ^ 2 + y 1 ^ 2 * z 1 ^ 2) -
        3 * x 1 * y 0 * y 1 * z 1 ^ 2 := by
  simp [F0, A1, B1, C1, eval6, MvPolynomial.pderiv_X]
  ring

private lemma eval6_pderiv1_F0 (x y z : Fin 2 → ℂ) :
    eval6 (MvPolynomial.pderiv 1 F0) x y z =
      -3 * x 0 * y 0 * y 1 * z 1 ^ 2 +
        2 * x 1 * (y 0 ^ 2 * z 0 ^ 2 + y 0 ^ 2 * z 1 ^ 2 - y 1 ^ 2 * z 0 ^ 2 + y 1 ^ 2 * z 1 ^ 2) := by
  simp [F0, A1, B1, C1, eval6, MvPolynomial.pderiv_X]
  ring

private lemma eval6_pderiv2_F0 (x y z : Fin 2 → ℂ) :
    eval6 (MvPolynomial.pderiv 2 F0) x y z =
      2 * y 0 * (x 0 ^ 2 * z 0 ^ 2 + x 0 ^ 2 * z 0 * z 1 + x 1 ^ 2 * z 0 ^ 2 + x 1 ^ 2 * z 1 ^ 2) -
        3 * x 0 * x 1 * y 1 * z 1 ^ 2 := by
  simp [F0, A1, B1, C1, eval6, MvPolynomial.pderiv_X]
  ring

private lemma eval6_pderiv3_F0 (x y z : Fin 2 → ℂ) :
    eval6 (MvPolynomial.pderiv 3 F0) x y z =
      -3 * x 0 * x 1 * y 0 * z 1 ^ 2 +
        2 * y 1 * (x 0 ^ 2 * z 0 ^ 2 + x 0 ^ 2 * z 1 ^ 2 - x 1 ^ 2 * z 0 ^ 2 + x 1 ^ 2 * z 1 ^ 2) := by
  simp [F0, A1, B1, C1, eval6, MvPolynomial.pderiv_X]
  ring

private lemma eval6_pderiv4_F0 (x y z : Fin 2 → ℂ) :
    eval6 (MvPolynomial.pderiv 4 F0) x y z =
      x 0 ^ 2 * y 0 ^ 2 * z 1 +
        2 * z 0 * (x 0 ^ 2 * y 0 ^ 2 + x 0 ^ 2 * y 1 ^ 2 + x 1 ^ 2 * y 0 ^ 2 - x 1 ^ 2 * y 1 ^ 2) := by
  simp [F0, A1, B1, C1, eval6, MvPolynomial.pderiv_X]
  ring

private lemma eval6_pderiv5_F0 (x y z : Fin 2 → ℂ) :
    eval6 (MvPolynomial.pderiv 5 F0) x y z =
      x 0 ^ 2 * y 0 ^ 2 * z 0 +
        2 * z 1 * (x 0 ^ 2 * y 1 ^ 2 - 3 * x 0 * x 1 * y 0 * y 1 + x 1 ^ 2 * y 0 ^ 2 + x 1 ^ 2 * y 1 ^ 2) := by
  simp [F0, A1, B1, C1, eval6, MvPolynomial.pderiv_X]
  ring

/-- Main affine chart `(x₁ = y₁ = z₁ = 1)` smoothness contradiction. -/
private lemma smooth_affine_main {x y z : ℂ}
    (hF : x ^ 2 * y ^ 2 * z + x ^ 2 - 3 * x * y + y ^ 2 + 1 +
        z ^ 2 * (x ^ 2 * y ^ 2 + x ^ 2 + y ^ 2 - 1) = 0)
    (hFx : 2 * x * y ^ 2 * z + 2 * x - 3 * y + z ^ 2 * (2 * x * y ^ 2 + 2 * x) = 0)
    (hFy : 2 * x ^ 2 * y * z - 3 * x + 2 * y + z ^ 2 * (2 * x ^ 2 * y + 2 * y) = 0)
    (hFz : x ^ 2 * y ^ 2 + 2 * z * (x ^ 2 * y ^ 2 + x ^ 2 + y ^ 2 - 1) = 0) : False := by
  have hfac : 2 * (x - y) * (x + y) * (z ^ 2 + 1) = 0 := by
    linear_combination x * hFx - y * hFy
  rcases mul_eq_zero.mp hfac with hxy | hz2
  · rcases mul_eq_zero.mp hxy with h2xy | hplus
    · have hxy_eq : x = y := by
        have hsub : x - y = 0 := (mul_eq_zero.mp h2xy).resolve_left two_ne_zero
        exact sub_eq_zero.mp hsub
      subst hxy_eq
      have hFx' : x * (2 * x ^ 2 * (z ^ 2 + z) + 2 * z ^ 2 - 1) = 0 := by
        linear_combination hFx
      rcases mul_eq_zero.mp hFx' with hx0 | hu
      · subst hx0
        have hz0 : z = 0 := by linear_combination -(1 / 2 : ℂ) * hFz
        subst hz0
        norm_num at hF
      · have hp2 : -8 * z ^ 4 - 4 * z ^ 3 + 8 * z ^ 2 + 4 * z - 1 = 0 := by
          linear_combination 4 * (z ^ 2 + z) * hF - (2 * x ^ 2 * (z ^ 2 + z) + (2 * z ^ 2 - 1)) * hu
        have hq2 : -16 * z ^ 5 - 28 * z ^ 4 - 8 * z ^ 3 + 4 * z ^ 2 + 2 * z + 1 = 0 := by
          linear_combination
            4 * (z ^ 2 + z) ^ 2 * hFz -
              ((2 * z + 1) * (2 * x ^ 2 * (z ^ 2 + z) - (2 * z ^ 2 - 1)) +
                8 * z * (z ^ 2 + z)) * hu
        have h571 : (571 : ℂ) = 0 := by
          linear_combination
            (6128 * z ^ 4 + 6772 * z ^ 3 - 540 * z ^ 2 - 164 * z - 617) * hp2 +
              (-3064 * z ^ 3 + 444 * z ^ 2 + 2396 * z - 46) * hq2
        norm_num at h571
    · have hy_eq : y = -x := eq_neg_of_add_eq_zero_right hplus
      subst hy_eq
      have hFx' : x * (2 * x ^ 2 * (z ^ 2 + z) + 2 * z ^ 2 + 5) = 0 := by
        linear_combination hFx
      rcases mul_eq_zero.mp hFx' with hx0 | hu
      · subst hx0
        have hz0 : z = 0 := by linear_combination -(1 / 2 : ℂ) * hFz
        subst hz0
        norm_num at hF
      · have hp3 : -8 * z ^ 4 - 4 * z ^ 3 - 16 * z ^ 2 + 4 * z - 25 = 0 := by
          linear_combination 4 * (z ^ 2 + z) * hF - (2 * x ^ 2 * (z ^ 2 + z) + (2 * z ^ 2 + 5)) * hu
        have hq3 : -16 * z ^ 5 - 28 * z ^ 4 - 8 * z ^ 3 - 20 * z ^ 2 + 50 * z + 25 = 0 := by
          linear_combination
            4 * (z ^ 2 + z) ^ 2 * hFz -
              ((2 * z + 1) * (2 * x ^ 2 * (z ^ 2 + z) - (2 * z ^ 2 + 5)) +
                8 * z * (z ^ 2 + z)) * hu
        have hbig : (931493675 : ℂ) = 0 := by
          linear_combination
            (2578288 * z ^ 4 + 5873204 * z ^ 3 + 7058844 * z ^ 2 - 1602340 * z - 33106225) * hp3 +
              (-1289144 * z ^ 3 - 1325172 * z ^ 2 - 4612388 * z + 4153522) * hq3
        norm_num at hbig
  · have hFx' : y * (2 * x * y * (z - 1) - 3) = 0 := by
      linear_combination hFx - (2 * x * y ^ 2 + 2 * x) * hz2
    rcases mul_eq_zero.mp hFx' with hy0 | hxyz
    · subst hy0
      have hx0 : x = 0 := by
        have : -3 * x = 0 := by linear_combination hFy
        linear_combination -(1 / 3 : ℂ) * this
      subst hx0
      have h2 : (2 : ℂ) = 0 := by linear_combination hF + hz2
      norm_num at h2
    · have hxy_z : 4 * x * y + 3 * (z + 1) = 0 := by
        linear_combination -(z + 1) * hxyz + 2 * x * y * hz2
      have h8F : 9 * z + 25 = 0 := by
        linear_combination
          8 * hF - 8 * (x ^ 2 * y ^ 2 + x ^ 2 + y ^ 2 - 1) * hz2 -
            4 * x * y * hxyz + 3 * hxy_z
      have h706 : (706 : ℂ) = 0 := by
        linear_combination -(9 * z - 25) * h8F + 81 * hz2
      norm_num at h706

private lemma smooth_F0_aux {x y z : Fin 2 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hF : eval6 F0 x y z = 0)
    (h0 : eval6 (MvPolynomial.pderiv 0 F0) x y z = 0)
    (h1 : eval6 (MvPolynomial.pderiv 1 F0) x y z = 0)
    (h2 : eval6 (MvPolynomial.pderiv 2 F0) x y z = 0)
    (h3 : eval6 (MvPolynomial.pderiv 3 F0) x y z = 0)
    (h4 : eval6 (MvPolynomial.pderiv 4 F0) x y z = 0)
    (h5 : eval6 (MvPolynomial.pderiv 5 F0) x y z = 0) : False := by
  rw [eval6_F0, eval6_A1, eval6_B1, eval6_C1] at hF
  rw [eval6_pderiv0_F0] at h0
  rw [eval6_pderiv1_F0] at h1
  rw [eval6_pderiv2_F0] at h2
  rw [eval6_pderiv3_F0] at h3
  rw [eval6_pderiv4_F0] at h4
  rw [eval6_pderiv5_F0] at h5
  have hne_pair : ∀ v : Fin 2 → ℂ, v ≠ 0 → v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    intro v hv
    by_contra h
    push Not at h
    apply hv
    funext j; fin_cases j <;> simp [h.1, h.2]
  by_cases hz1 : z 1 = 0
  · have hz0 : z 0 ≠ 0 := (hne_pair z hz).resolve_right (not_not.mpr hz1)
    rw [hz1] at h0 h1 h2 h3 h4 h5 hF
    have hxy0 : x 0 ^ 2 * y 0 ^ 2 * z 0 = 0 := by linear_combination h5
    have hxy : x 0 = 0 ∨ y 0 = 0 := by
      have hsq : x 0 ^ 2 * y 0 ^ 2 = 0 := (mul_eq_zero.mp hxy0).resolve_right hz0
      rcases mul_eq_zero.mp hsq with hx0 | hy0
      · exact Or.inl (eq_zero_of_pow_eq_zero hx0)
      · exact Or.inr (eq_zero_of_pow_eq_zero hy0)
    rcases hxy with hx0 | hy0
    · have hx1 : x 1 ≠ 0 := (hne_pair x hx).resolve_left (not_not.mpr hx0)
      rw [hx0] at h1 h2
      have hy0_eq : 2 * y 0 * x 1 ^ 2 * z 0 ^ 2 = 0 := by linear_combination h2
      have hy0' : y 0 = 0 := by
        have h1' : 2 * y 0 * x 1 ^ 2 = 0 := (mul_eq_zero.mp hy0_eq).resolve_right (pow_ne_zero 2 hz0)
        have h2' : 2 * y 0 = 0 := (mul_eq_zero.mp h1').resolve_right (pow_ne_zero 2 hx1)
        exact (mul_eq_zero.mp h2').resolve_left two_ne_zero
      have hy1 : y 1 ≠ 0 := (hne_pair y hy).resolve_left (not_not.mpr hy0')
      rw [hy0'] at h1
      have hbot : 2 * x 1 * y 1 ^ 2 * z 0 ^ 2 = 0 := by linear_combination -h1
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hx1) (pow_ne_zero 2 hy1))
        (pow_ne_zero 2 hz0) hbot
    · have hy1 : y 1 ≠ 0 := (hne_pair y hy).resolve_left (not_not.mpr hy0)
      rw [hy0] at h0 h3
      have hx0_eq : 2 * x 0 * y 1 ^ 2 * z 0 ^ 2 = 0 := by linear_combination h0
      have hx0' : x 0 = 0 := by
        have h1' : 2 * x 0 * y 1 ^ 2 = 0 := (mul_eq_zero.mp hx0_eq).resolve_right (pow_ne_zero 2 hz0)
        have h2' : 2 * x 0 = 0 := (mul_eq_zero.mp h1').resolve_right (pow_ne_zero 2 hy1)
        exact (mul_eq_zero.mp h2').resolve_left two_ne_zero
      have hx1 : x 1 ≠ 0 := (hne_pair x hx).resolve_left (not_not.mpr hx0')
      rw [hx0'] at h3
      have hbot : 2 * y 1 * x 1 ^ 2 * z 0 ^ 2 = 0 := by linear_combination -h3
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hy1) (pow_ne_zero 2 hx1))
        (pow_ne_zero 2 hz0) hbot
  · by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := (hne_pair x hx).resolve_right (not_not.mpr hx1)
      rw [hx1] at h0 h1 h2 h3 h4 h5 hF
      have hy01 : -3 * x 0 * y 0 * y 1 * z 1 ^ 2 = 0 := by linear_combination h1
      have hy0_or_y1 : y 0 = 0 ∨ y 1 = 0 := by
        have h1' : -3 * x 0 * y 0 * y 1 = 0 := (mul_eq_zero.mp hy01).resolve_right (pow_ne_zero 2 hz1)
        rcases mul_eq_zero.mp h1' with h2' | hy1
        · have h3' : -3 * x 0 ≠ 0 := mul_ne_zero (by norm_num) hx0
          exact Or.inl ((mul_eq_zero.mp h2').resolve_left h3')
        · exact Or.inr hy1
      rcases hy0_or_y1 with hy0 | hy1
      · have hy1 : y 1 ≠ 0 := (hne_pair y hy).resolve_left (not_not.mpr hy0)
        rw [hy0] at h4 h5
        have hz0_eq : 2 * z 0 * x 0 ^ 2 * y 1 ^ 2 = 0 := by linear_combination h4
        have hz0 : z 0 = 0 := by
          have h1' : 2 * z 0 * x 0 ^ 2 = 0 := (mul_eq_zero.mp hz0_eq).resolve_right (pow_ne_zero 2 hy1)
          have h2' : 2 * z 0 = 0 := (mul_eq_zero.mp h1').resolve_right (pow_ne_zero 2 hx0)
          exact (mul_eq_zero.mp h2').resolve_left two_ne_zero
        rw [hz0] at h5
        have hbot : 2 * z 1 * x 0 ^ 2 * y 1 ^ 2 = 0 := by linear_combination h5
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hz1) (pow_ne_zero 2 hx0))
          (pow_ne_zero 2 hy1) hbot
      · have hy0 : y 0 ≠ 0 := (hne_pair y hy).resolve_right (not_not.mpr hy1)
        rw [hy1] at h4 h5
        have hz0_eq : x 0 ^ 2 * y 0 ^ 2 * z 0 = 0 := by linear_combination h5
        have hz0 : z 0 = 0 := (mul_eq_zero.mp hz0_eq).resolve_left
          (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hy0))
        rw [hz0] at h4
        have hbot : x 0 ^ 2 * y 0 ^ 2 * z 1 = 0 := by linear_combination h4
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hy0)) hz1 hbot
    · by_cases hy1 : y 1 = 0
      · have hy0 : y 0 ≠ 0 := (hne_pair y hy).resolve_right (not_not.mpr hy1)
        rw [hy1] at h0 h1 h2 h3 h4 h5 hF
        have hx0_eq : -3 * x 0 * x 1 * y 0 * z 1 ^ 2 = 0 := by linear_combination h3
        have hx0 : x 0 = 0 := by
          have h1' : -3 * x 0 * x 1 * y 0 = 0 := (mul_eq_zero.mp hx0_eq).resolve_right (pow_ne_zero 2 hz1)
          have h2' : -3 * x 0 * x 1 = 0 := (mul_eq_zero.mp h1').resolve_right hy0
          have h3' : -3 * x 0 = 0 := (mul_eq_zero.mp h2').resolve_right hx1
          exact (mul_eq_zero.mp h3').resolve_left (by norm_num)
        rw [hx0] at h4 h5
        have hz0_eq : 2 * z 0 * x 1 ^ 2 * y 0 ^ 2 = 0 := by linear_combination h4
        have hz0 : z 0 = 0 := by
          have h1' : 2 * z 0 * x 1 ^ 2 = 0 := (mul_eq_zero.mp hz0_eq).resolve_right (pow_ne_zero 2 hy0)
          have h2' : 2 * z 0 = 0 := (mul_eq_zero.mp h1').resolve_right (pow_ne_zero 2 hx1)
          exact (mul_eq_zero.mp h2').resolve_left two_ne_zero
        rw [hz0] at h5
        have hbot : 2 * z 1 * x 1 ^ 2 * y 0 ^ 2 = 0 := by linear_combination h5
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hz1) (pow_ne_zero 2 hx1))
          (pow_ne_zero 2 hy0) hbot
      · -- Main affine chart: x 1 ≠ 0, y 1 ≠ 0, z 1 ≠ 0
        let X : ℂ := x 0 / x 1
        let Y : ℂ := y 0 / y 1
        let Z : ℂ := z 0 / z 1
        have hx0_eq : x 0 = X * x 1 := (div_mul_cancel₀ _ hx1).symm
        have hy0_eq : y 0 = Y * y 1 := (div_mul_cancel₀ _ hy1).symm
        have hz0_eq : z 0 = Z * z 1 := (div_mul_cancel₀ _ hz1).symm
        have hscaleF : x 1 ^ 2 * y 1 ^ 2 * z 1 ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx1) (pow_ne_zero 2 hy1)) (pow_ne_zero 2 hz1)
        have hscaleX : x 1 * y 1 ^ 2 * z 1 ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero hx1 (pow_ne_zero 2 hy1)) (pow_ne_zero 2 hz1)
        have hscaleY : x 1 ^ 2 * y 1 * z 1 ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx1) hy1) (pow_ne_zero 2 hz1)
        have hscaleZ : x 1 ^ 2 * y 1 ^ 2 * z 1 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx1) (pow_ne_zero 2 hy1)) hz1
        have hF' : X ^ 2 * Y ^ 2 * Z + X ^ 2 - 3 * X * Y + Y ^ 2 + 1 +
            Z ^ 2 * (X ^ 2 * Y ^ 2 + X ^ 2 + Y ^ 2 - 1) = 0 := by
          apply (mul_eq_zero.mp _).resolve_left hscaleF
          rw [hx0_eq, hy0_eq, hz0_eq] at hF
          linear_combination hF
        have hFx' : 2 * X * Y ^ 2 * Z + 2 * X - 3 * Y + Z ^ 2 * (2 * X * Y ^ 2 + 2 * X) = 0 := by
          apply (mul_eq_zero.mp _).resolve_left hscaleX
          rw [hx0_eq, hy0_eq, hz0_eq] at h0
          linear_combination h0
        have hFy' : 2 * X ^ 2 * Y * Z - 3 * X + 2 * Y + Z ^ 2 * (2 * X ^ 2 * Y + 2 * Y) = 0 := by
          apply (mul_eq_zero.mp _).resolve_left hscaleY
          rw [hx0_eq, hy0_eq, hz0_eq] at h2
          linear_combination h2
        have hFz' : X ^ 2 * Y ^ 2 + 2 * Z * (X ^ 2 * Y ^ 2 + X ^ 2 + Y ^ 2 - 1) = 0 := by
          apply (mul_eq_zero.mp _).resolve_left hscaleZ
          rw [hx0_eq, hy0_eq, hz0_eq] at h4
          linear_combination h4
        exact smooth_affine_main hF' hFx' hFy' hFz'

private lemma smooth_F0 : IsSmoothWehlerK3 F0 := by
  refine ⟨isTriHomogeneous_F0, ?_⟩
  intro p x y z hx hy hz hp
  by_contra h
  push Not at h
  have hF : eval6 F0 x y z = 0 := p.2 x y z hx hy hz hp
  exact smooth_F0_aux hx hy hz hF (h 0) (h 1) (h 2) (h 3) (h 4) (h 5)

end WehlerK3

/-! ## Section 3: Regular Vieta involutions `σ₁`, `swapXY`, and `σ₂` -/

section VietaInvolutions

private lemma no_fiber_x {x y z : Fin 2 → ℂ} (hy : y ≠ 0) (hz : z ≠ 0) :
    eval6 A1 x y z ≠ 0 ∨ eval6 B1 x y z ≠ 0 ∨ eval6 C1 x y z ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨hA, hB, hC⟩ := h
  rw [eval6_A1] at hA
  rw [eval6_B1] at hB
  rw [eval6_C1] at hC
  have hne : ∀ v : Fin 2 → ℂ, v ≠ 0 → v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    intro v hv
    by_contra hc
    push Not at hc
    apply hv; funext j; fin_cases j <;> simp [hc.1, hc.2]
  have hB' : y 0 = 0 ∨ y 1 = 0 ∨ z 1 = 0 := by
    rcases mul_eq_zero.mp hB with h1 | hz1
    · rcases mul_eq_zero.mp h1 with h2 | hy1
      · exact Or.inl ((mul_eq_zero.mp h2).resolve_left (by norm_num))
      · exact Or.inr (Or.inl hy1)
    · exact Or.inr (Or.inr (eq_zero_of_pow_eq_zero hz1))
  rcases hB' with hy0 | hy1 | hz1
  · have hy1 : y 1 ≠ 0 := (hne y hy).resolve_left (not_not.mpr hy0)
    rw [hy0] at hA hC
    have hz1sq : 2 * y 1 ^ 2 * z 1 ^ 2 = 0 := by linear_combination hA + hC
    have hz0sq : 2 * y 1 ^ 2 * z 0 ^ 2 = 0 := by linear_combination hA - hC
    have hz1 : z 1 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz1sq).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hy1)))
    have hz0 : z 0 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz0sq).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hy1)))
    exact (hne z hz).elim (fun h => h hz0) (fun h => h hz1)
  · have hy0 : y 0 ≠ 0 := (hne y hy).resolve_right (not_not.mpr hy1)
    rw [hy1] at hA hC
    have hA' : z 0 * (z 0 + z 1) = 0 := by
      have : y 0 ^ 2 * (z 0 * (z 0 + z 1)) = 0 := by linear_combination hA
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hy0)
    have hC' : z 0 ^ 2 + z 1 ^ 2 = 0 := by
      have : y 0 ^ 2 * (z 0 ^ 2 + z 1 ^ 2) = 0 := by linear_combination hC
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hy0)
    rcases mul_eq_zero.mp hA' with hz0 | hz01
    · rw [hz0] at hC'
      have hz1 : z 1 = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination hC')
      exact (hne z hz).elim (fun h => h hz0) (fun h => h hz1)
    · have hz0sq : 2 * z 0 ^ 2 = 0 := by linear_combination hC' - (z 1 - z 0) * hz01
      have hz0 : z 0 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz0sq).resolve_left two_ne_zero)
      have hz1 : z 1 = 0 := by linear_combination hz01 - hz0
      exact (hne z hz).elim (fun h => h hz0) (fun h => h hz1)
  · have hz0 : z 0 ≠ 0 := (hne z hz).resolve_right (not_not.mpr hz1)
    rw [hz1] at hA hC
    have hy0sq : 2 * y 0 ^ 2 * z 0 ^ 2 = 0 := by linear_combination hA + hC
    have hy1sq : 2 * y 1 ^ 2 * z 0 ^ 2 = 0 := by linear_combination hA - hC
    have hy0 : y 0 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ((mul_eq_zero.mp hy0sq).resolve_right (pow_ne_zero 2 hz0))).resolve_left two_ne_zero)
    have hy1 : y 1 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ((mul_eq_zero.mp hy1sq).resolve_right (pow_ne_zero 2 hz0))).resolve_left two_ne_zero)
    exact (hne y hy).elim (fun h => h hy0) (fun h => h hy1)

/-- The four chart polynomials for the first Vieta involution `σ₁`. -/
private noncomputable def P1a : MvPolynomial (Fin 6) ℂ := -(A1 * X0 + B1 * X1)
private noncomputable def P1b : MvPolynomial (Fin 6) ℂ := A1 * X1
private noncomputable def Q1a : MvPolynomial (Fin 6) ℂ := C1 * X0
private noncomputable def Q1b : MvPolynomial (Fin 6) ℂ := -(B1 * X0 + C1 * X1)

private lemma isTriHomogeneous_P1a : IsTriHomogeneous 1 2 2 P1a := by
  unfold P1a
  exact isTriHomogeneous_neg (isTriHomogeneous_add
    (by simpa using isTriHomogeneous_mul isTriHomogeneous_A1 isTriHomogeneous_X0)
    (by simpa using isTriHomogeneous_mul isTriHomogeneous_B1 isTriHomogeneous_X1))

private lemma isTriHomogeneous_P1b : IsTriHomogeneous 1 2 2 P1b := by
  unfold P1b
  simpa using isTriHomogeneous_mul isTriHomogeneous_A1 isTriHomogeneous_X1

private lemma isTriHomogeneous_Q1a : IsTriHomogeneous 1 2 2 Q1a := by
  unfold Q1a
  simpa using isTriHomogeneous_mul isTriHomogeneous_C1 isTriHomogeneous_X0

private lemma isTriHomogeneous_Q1b : IsTriHomogeneous 1 2 2 Q1b := by
  unfold Q1b
  exact isTriHomogeneous_neg (isTriHomogeneous_add
    (by simpa using isTriHomogeneous_mul isTriHomogeneous_B1 isTriHomogeneous_X0)
    (by simpa using isTriHomogeneous_mul isTriHomogeneous_C1 isTriHomogeneous_X1))

private lemma chart1_or_chart2_ne_zero {x y z : Fin 2 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    vec2 (eval6 P1a x y z) (eval6 P1b x y z) ≠ 0 ∨
    vec2 (eval6 Q1a x y z) (eval6 Q1b x y z) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨hP, hQ⟩ := h
  have hp0 : -(eval6 A1 x y z * x 0 + eval6 B1 x y z * x 1) = 0 := by
    simpa [vec2, P1a, eval6] using congr_fun hP 0
  have hp1 : eval6 A1 x y z * x 1 = 0 := by
    simpa [vec2, P1b, eval6] using congr_fun hP 1
  have hq0 : eval6 C1 x y z * x 0 = 0 := by
    simpa [vec2, Q1a, eval6] using congr_fun hQ 0
  have hq1 : -(eval6 B1 x y z * x 0 + eval6 C1 x y z * x 1) = 0 := by
    simpa [vec2, Q1b, eval6] using congr_fun hQ 1
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hc; push Not at hc
    apply hx; funext j; fin_cases j <;> simp [hc.1, hc.2]
  have hABC : eval6 A1 x y z = 0 ∧ eval6 B1 x y z = 0 ∧ eval6 C1 x y z = 0 := by
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := hne.resolve_left (not_not.mpr hx0)
      have hA : eval6 A1 x y z = 0 := (mul_eq_zero.mp hp1).resolve_right hx1
      rw [hx0] at hp0 hq1
      have hB : eval6 B1 x y z = 0 :=
        (mul_eq_zero.mp (by linear_combination -hp0 : eval6 B1 x y z * x 1 = 0)).resolve_right hx1
      have hC : eval6 C1 x y z = 0 :=
        (mul_eq_zero.mp (by linear_combination -hq1 : eval6 C1 x y z * x 1 = 0)).resolve_right hx1
      exact ⟨hA, hB, hC⟩
    · have hC : eval6 C1 x y z = 0 := (mul_eq_zero.mp hq0).resolve_right hx0
      by_cases hx1 : x 1 = 0
      · rw [hx1] at hp0 hq1
        have hA : eval6 A1 x y z = 0 :=
          (mul_eq_zero.mp (by linear_combination -hp0 : eval6 A1 x y z * x 0 = 0)).resolve_right hx0
        have hB : eval6 B1 x y z = 0 :=
          (mul_eq_zero.mp (by linear_combination -hq1 : eval6 B1 x y z * x 0 = 0)).resolve_right hx0
        exact ⟨hA, hB, hC⟩
      · have hA : eval6 A1 x y z = 0 := (mul_eq_zero.mp hp1).resolve_right hx1
        rw [hA] at hp0
        have hB : eval6 B1 x y z = 0 :=
          (mul_eq_zero.mp (by linear_combination -hp0 : eval6 B1 x y z * x 1 = 0)).resolve_right hx1
        exact ⟨hA, hB, hC⟩
  rcases no_fiber_x (x := x) hy hz with hA | hB | hC
  · exact hA hABC.1
  · exact hB hABC.2.1
  · exact hC hABC.2.2

private lemma charts_agree_on_F0 {x y z : Fin 2 → ℂ} (hF : eval6 F0 x y z = 0)
    (hP : vec2 (eval6 P1a x y z) (eval6 P1b x y z) ≠ 0)
    (hQ : vec2 (eval6 Q1a x y z) (eval6 Q1b x y z) ≠ 0) :
    Projectivization.mk ℂ (vec2 (eval6 P1a x y z) (eval6 P1b x y z)) hP =
      Projectivization.mk ℂ (vec2 (eval6 Q1a x y z) (eval6 Q1b x y z)) hQ := by
  apply proj_mk_eq_of_cross hP hQ
  rw [eval6_F0] at hF
  have h1 : eval6 P1a x y z = -(eval6 A1 x y z * x 0 + eval6 B1 x y z * x 1) := by simp [P1a, eval6]
  have h2 : eval6 P1b x y z = eval6 A1 x y z * x 1 := by simp [P1b, eval6]
  have h3 : eval6 Q1a x y z = eval6 C1 x y z * x 0 := by simp [Q1a, eval6]
  have h4 : eval6 Q1b x y z = -(eval6 B1 x y z * x 0 + eval6 C1 x y z * x 1) := by simp [Q1b, eval6]
  rw [h1, h2, h3, h4]
  linear_combination eval6 B1 x y z * hF

private lemma chart1_on_F0 {x y z : Fin 2 → ℂ} (hF : eval6 F0 x y z = 0) :
    eval6 F0 (vec2 (eval6 P1a x y z) (eval6 P1b x y z)) y z = 0 := by
  rw [eval6_F0] at hF ⊢
  have hA : eval6 A1 (vec2 (eval6 P1a x y z) (eval6 P1b x y z)) y z = eval6 A1 x y z := by
    simp [eval6_A1]
  have hB : eval6 B1 (vec2 (eval6 P1a x y z) (eval6 P1b x y z)) y z = eval6 B1 x y z := by
    simp [eval6_B1]
  have hC : eval6 C1 (vec2 (eval6 P1a x y z) (eval6 P1b x y z)) y z = eval6 C1 x y z := by
    simp [eval6_C1]
  rw [hA, hB, hC]
  have h1 : vec2 (eval6 P1a x y z) (eval6 P1b x y z) 0 =
      -(eval6 A1 x y z * x 0 + eval6 B1 x y z * x 1) := by simp [vec2, P1a, eval6]
  have h2 : vec2 (eval6 P1a x y z) (eval6 P1b x y z) 1 =
      eval6 A1 x y z * x 1 := by simp [vec2, P1b, eval6]
  rw [h1, h2]
  linear_combination eval6 A1 x y z ^ 2 * hF

private lemma chart2_on_F0 {x y z : Fin 2 → ℂ} (hF : eval6 F0 x y z = 0) :
    eval6 F0 (vec2 (eval6 Q1a x y z) (eval6 Q1b x y z)) y z = 0 := by
  rw [eval6_F0] at hF ⊢
  have hA : eval6 A1 (vec2 (eval6 Q1a x y z) (eval6 Q1b x y z)) y z = eval6 A1 x y z := by
    simp [eval6_A1]
  have hB : eval6 B1 (vec2 (eval6 Q1a x y z) (eval6 Q1b x y z)) y z = eval6 B1 x y z := by
    simp [eval6_B1]
  have hC : eval6 C1 (vec2 (eval6 Q1a x y z) (eval6 Q1b x y z)) y z = eval6 C1 x y z := by
    simp [eval6_C1]
  rw [hA, hB, hC]
  have h1 : vec2 (eval6 Q1a x y z) (eval6 Q1b x y z) 0 =
      eval6 C1 x y z * x 0 := by simp [vec2, Q1a, eval6]
  have h2 : vec2 (eval6 Q1a x y z) (eval6 Q1b x y z) 1 =
      -(eval6 B1 x y z * x 0 + eval6 C1 x y z * x 1) := by simp [vec2, Q1b, eval6]
  rw [h1, h2]
  linear_combination eval6 C1 x y z ^ 2 * hF

private noncomputable def sigma1X (p : WehlerSurface F0) : P1C := by
  classical
  let x := p.1.1.rep
  let y := p.1.2.1.rep
  let z := p.1.2.2.rep
  exact if hP : vec2 (eval6 P1a x y z) (eval6 P1b x y z) ≠ 0 then
    Projectivization.mk ℂ (vec2 (eval6 P1a x y z) (eval6 P1b x y z)) hP
  else
    Projectivization.mk ℂ (vec2 (eval6 Q1a x y z) (eval6 Q1b x y z))
      ((chart1_or_chart2_ne_zero (Projectivization.rep_nonzero p.1.1)
        (Projectivization.rep_nonzero p.1.2.1) (Projectivization.rep_nonzero p.1.2.2)).resolve_left hP)

private lemma sigma1X_eq_chart1 {p : WehlerSurface F0} {x y z : Fin 2 → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hp : p.1 = (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy, Projectivization.mk ℂ z hz))
    (hP : vec2 (eval6 P1a x y z) (eval6 P1b x y z) ≠ 0) :
    sigma1X p = Projectivization.mk ℂ (vec2 (eval6 P1a x y z) (eval6 P1b x y z)) hP := by
  classical
  let x0 := p.1.1.rep
  let y0 := p.1.2.1.rep
  let z0 := p.1.2.2.rep
  have hx0 : Projectivization.mk ℂ x0 (Projectivization.rep_nonzero p.1.1) =
      Projectivization.mk ℂ x hx := by
    rw [Projectivization.mk_rep, congrArg Prod.fst hp]
  have hy0 : Projectivization.mk ℂ y0 (Projectivization.rep_nonzero p.1.2.1) =
      Projectivization.mk ℂ y hy := by
    rw [Projectivization.mk_rep, congrArg (fun t => t.2.1) hp]
  have hz0 : Projectivization.mk ℂ z0 (Projectivization.rep_nonzero p.1.2.2) =
      Projectivization.mk ℂ z hz := by
    rw [Projectivization.mk_rep, congrArg (fun t => t.2.2) hp]
  rw [Projectivization.mk_eq_mk_iff] at hx0 hy0 hz0
  obtain ⟨a, ha⟩ := hx0
  obtain ⟨b, hb⟩ := hy0
  obtain ⟨c, hc⟩ := hz0
  have hne : (a : ℂ) ^ 1 * (b : ℂ) ^ 2 * (c : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ a.ne_zero) (pow_ne_zero _ b.ne_zero))
      (pow_ne_zero _ c.ne_zero)
  have hscale : ((a : ℂ) ^ 1 * (b : ℂ) ^ 2 * (c : ℂ) ^ 2) • vec2 (eval6 P1a x y z) (eval6 P1b x y z) =
      vec2 (eval6 P1a x0 y0 z0) (eval6 P1b x0 y0 z0) := by
    have h1 := eval6_smul isTriHomogeneous_P1a (a : ℂ) (b : ℂ) (c : ℂ) x y z
    have h2 := eval6_smul isTriHomogeneous_P1b (a : ℂ) (b : ℂ) (c : ℂ) x y z
    rw [← Units.smul_def, ← Units.smul_def, ← Units.smul_def, ha, hb, hc] at h1 h2
    funext j; fin_cases j
    · simp only [Pi.smul_apply, smul_eq_mul]; exact h1.symm
    · simp only [Pi.smul_apply, smul_eq_mul]; exact h2.symm
  have hP0 : vec2 (eval6 P1a x0 y0 z0) (eval6 P1b x0 y0 z0) ≠ 0 := by
    rw [← hscale]
    exact smul_ne_zero hne hP
  unfold sigma1X
  dsimp only
  rw [dif_pos hP0, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 ((a : ℂ) ^ 1 * (b : ℂ) ^ 2 * (c : ℂ) ^ 2) hne, ?_⟩
  rw [Units.smul_def, Units.val_mk0, hscale]

private lemma sigma1X_eq_chart2 {p : WehlerSurface F0} {x y z : Fin 2 → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hp : p.1 = (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy, Projectivization.mk ℂ z hz))
    (hQ : vec2 (eval6 Q1a x y z) (eval6 Q1b x y z) ≠ 0) :
    sigma1X p = Projectivization.mk ℂ (vec2 (eval6 Q1a x y z) (eval6 Q1b x y z)) hQ := by
  by_cases hP : vec2 (eval6 P1a x y z) (eval6 P1b x y z) ≠ 0
  · rw [sigma1X_eq_chart1 hx hy hz hp hP]
    exact charts_agree_on_F0 (p.2 x y z hx hy hz hp) hP hQ
  · classical
    let x0 := p.1.1.rep
    let y0 := p.1.2.1.rep
    let z0 := p.1.2.2.rep
    have hx0 : Projectivization.mk ℂ x0 (Projectivization.rep_nonzero p.1.1) =
        Projectivization.mk ℂ x hx := by
      rw [Projectivization.mk_rep, congrArg Prod.fst hp]
    have hy0 : Projectivization.mk ℂ y0 (Projectivization.rep_nonzero p.1.2.1) =
        Projectivization.mk ℂ y hy := by
      rw [Projectivization.mk_rep, congrArg (fun t => t.2.1) hp]
    have hz0 : Projectivization.mk ℂ z0 (Projectivization.rep_nonzero p.1.2.2) =
        Projectivization.mk ℂ z hz := by
      rw [Projectivization.mk_rep, congrArg (fun t => t.2.2) hp]
    rw [Projectivization.mk_eq_mk_iff] at hx0 hy0 hz0
    obtain ⟨a, ha⟩ := hx0
    obtain ⟨b, hb⟩ := hy0
    obtain ⟨c, hc⟩ := hz0
    have hne : (a : ℂ) ^ 1 * (b : ℂ) ^ 2 * (c : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ a.ne_zero) (pow_ne_zero _ b.ne_zero))
        (pow_ne_zero _ c.ne_zero)
    have hP0_eq : vec2 (eval6 P1a x0 y0 z0) (eval6 P1b x0 y0 z0) = 0 := by
      have h1 := eval6_smul isTriHomogeneous_P1a (a : ℂ) (b : ℂ) (c : ℂ) x y z
      have h2 := eval6_smul isTriHomogeneous_P1b (a : ℂ) (b : ℂ) (c : ℂ) x y z
      rw [← Units.smul_def, ← Units.smul_def, ← Units.smul_def, ha, hb, hc] at h1 h2
      have hPz := not_not.mp hP
      have hp0 : eval6 P1a x y z = 0 := by simpa [vec2_zero] using congr_fun hPz 0
      have hp1 : eval6 P1b x y z = 0 := by simpa [vec2_one] using congr_fun hPz 1
      rw [hp0, mul_zero] at h1
      rw [hp1, mul_zero] at h2
      funext j; fin_cases j
      · simpa [vec2_zero] using h1
      · simpa [vec2_one] using h2
    have hQscale : ((a : ℂ) ^ 1 * (b : ℂ) ^ 2 * (c : ℂ) ^ 2) • vec2 (eval6 Q1a x y z) (eval6 Q1b x y z) =
        vec2 (eval6 Q1a x0 y0 z0) (eval6 Q1b x0 y0 z0) := by
      have h1 := eval6_smul isTriHomogeneous_Q1a (a : ℂ) (b : ℂ) (c : ℂ) x y z
      have h2 := eval6_smul isTriHomogeneous_Q1b (a : ℂ) (b : ℂ) (c : ℂ) x y z
      rw [← Units.smul_def, ← Units.smul_def, ← Units.smul_def, ha, hb, hc] at h1 h2
      funext j; fin_cases j
      · simp only [Pi.smul_apply, smul_eq_mul]; exact h1.symm
      · simp only [Pi.smul_apply, smul_eq_mul]; exact h2.symm
    unfold sigma1X
    dsimp only
    rw [dif_neg (not_not.mpr hP0_eq), Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 ((a : ℂ) ^ 1 * (b : ℂ) ^ 2 * (c : ℂ) ^ 2) hne, ?_⟩
    rw [Units.smul_def, Units.val_mk0, hQscale]

private noncomputable def sigma1Fun (p : WehlerSurface F0) : WehlerSurface F0 :=
  ⟨(sigma1X p, p.1.2.1, p.1.2.2), by
    obtain ⟨x, hx, hpx⟩ := mk_exists p.1.1
    obtain ⟨y, hy, hpy⟩ := mk_exists p.1.2.1
    obtain ⟨z, hz, hpz⟩ := mk_exists p.1.2.2
    have hp : p.1 = (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy,
        Projectivization.mk ℂ z hz) := by
      ext <;> simp [hpx, hpy, hpz]
    have hF := p.2 x y z hx hy hz hp
    rcases chart1_or_chart2_ne_zero hx hy hz with hP | hQ
    · rw [sigma1X_eq_chart1 hx hy hz hp hP, ← hpy, ← hpz]
      exact (vanishesAt_iff_of_triHomogeneous isTriHomogeneous_F0 hP hy hz).mpr (chart1_on_F0 hF)
    · rw [sigma1X_eq_chart2 hx hy hz hp hQ, ← hpy, ← hpz]
      exact (vanishesAt_iff_of_triHomogeneous isTriHomogeneous_F0 hQ hy hz).mpr (chart2_on_F0 hF)⟩

private lemma eval6_A1_indep (u x y z : Fin 2 → ℂ) : eval6 A1 u y z = eval6 A1 x y z := by
  simp [eval6_A1]

private lemma eval6_B1_indep (u x y z : Fin 2 → ℂ) : eval6 B1 u y z = eval6 B1 x y z := by
  simp [eval6_B1]

private lemma eval6_C1_indep (u x y z : Fin 2 → ℂ) : eval6 C1 u y z = eval6 C1 x y z := by
  simp [eval6_C1]

private lemma eval6_P1a (x y z : Fin 2 → ℂ) :
    eval6 P1a x y z = -(eval6 A1 x y z * x 0 + eval6 B1 x y z * x 1) := by
  simp [P1a, eval6]

private lemma eval6_P1b (x y z : Fin 2 → ℂ) :
    eval6 P1b x y z = eval6 A1 x y z * x 1 := by
  simp [P1b, eval6]

private lemma eval6_Q1a (x y z : Fin 2 → ℂ) :
    eval6 Q1a x y z = eval6 C1 x y z * x 0 := by
  simp [Q1a, eval6]

private lemma eval6_Q1b (x y z : Fin 2 → ℂ) :
    eval6 Q1b x y z = -(eval6 B1 x y z * x 0 + eval6 C1 x y z * x 1) := by
  simp [Q1b, eval6]

private lemma sigma1Fun_involutive : Function.Involutive sigma1Fun := by
  intro p
  apply Subtype.ext
  obtain ⟨x, hx, hpx⟩ := mk_exists p.1.1
  obtain ⟨y, hy, hpy⟩ := mk_exists p.1.2.1
  obtain ⟨z, hz, hpz⟩ := mk_exists p.1.2.2
  have hp : p.1 = (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy,
      Projectivization.mk ℂ z hz) := by
    ext <;> simp [hpx, hpy, hpz]
  have hF := p.2 x y z hx hy hz hp
  have hF_exp : eval6 A1 x y z * x 0 ^ 2 + eval6 B1 x y z * x 0 * x 1 +
      eval6 C1 x y z * x 1 ^ 2 = 0 := by rwa [eval6_F0] at hF
  have hres : sigma1X (sigma1Fun p) = p.1.1 := by
    rcases chart1_or_chart2_ne_zero hx hy hz with hP | hQ
    · let u := vec2 (eval6 P1a x y z) (eval6 P1b x y z)
      have hsp : (sigma1Fun p).1 = (Projectivization.mk ℂ u hP, Projectivization.mk ℂ y hy,
          Projectivization.mk ℂ z hz) := by
        simp [sigma1Fun, sigma1X_eq_chart1 hx hy hz hp hP, hpy, hpz, u]
      rcases chart1_or_chart2_ne_zero hP hy hz with hP' | hQ'
      · rw [sigma1X_eq_chart1 hP hy hz hsp hP', ← hpx]
        have hx_eq : Projectivization.mk ℂ x hx =
            Projectivization.mk ℂ (vec2 (x 0) (x 1)) (by rwa [vec2_eq_self]) := by
          simp only [vec2_eq_self]
        rw [hx_eq]
        apply proj_mk_eq_of_cross hP' (by rwa [vec2_eq_self])
        have h1 : eval6 P1a u y z = eval6 A1 x y z ^ 2 * x 0 := by
          rw [eval6_P1a, eval6_A1_indep u x, eval6_B1_indep u x]
          simp only [u, vec2_zero, vec2_one, eval6_P1a, eval6_P1b]; ring
        have h2 : eval6 P1b u y z = eval6 A1 x y z ^ 2 * x 1 := by
          rw [eval6_P1b, eval6_A1_indep u x]
          simp only [u, vec2_one, eval6_P1b]; ring
        rw [h1, h2]; ring
      · rw [sigma1X_eq_chart2 hP hy hz hsp hQ', ← hpx]
        have hx_eq : Projectivization.mk ℂ x hx =
            Projectivization.mk ℂ (vec2 (x 0) (x 1)) (by rwa [vec2_eq_self]) := by
          simp only [vec2_eq_self]
        rw [hx_eq]
        apply proj_mk_eq_of_cross hQ' (by rwa [vec2_eq_self])
        have h1 : eval6 Q1a u y z = -(eval6 C1 x y z * (eval6 A1 x y z * x 0 + eval6 B1 x y z * x 1)) := by
          rw [eval6_Q1a, eval6_C1_indep u x]
          simp only [u, vec2_zero, eval6_P1a]; ring
        have h2 : eval6 Q1b u y z =
            eval6 B1 x y z * (eval6 A1 x y z * x 0 + eval6 B1 x y z * x 1) -
              eval6 C1 x y z * (eval6 A1 x y z * x 1) := by
          rw [eval6_Q1b, eval6_B1_indep u x, eval6_C1_indep u x]
          simp only [u, vec2_zero, vec2_one, eval6_P1a, eval6_P1b]; ring
        rw [h1, h2]
        linear_combination -eval6 B1 x y z * hF_exp
    · let u := vec2 (eval6 Q1a x y z) (eval6 Q1b x y z)
      have hsp : (sigma1Fun p).1 = (Projectivization.mk ℂ u hQ, Projectivization.mk ℂ y hy,
          Projectivization.mk ℂ z hz) := by
        simp [sigma1Fun, sigma1X_eq_chart2 hx hy hz hp hQ, hpy, hpz, u]
      rcases chart1_or_chart2_ne_zero hQ hy hz with hP' | hQ'
      · rw [sigma1X_eq_chart1 hQ hy hz hsp hP', ← hpx]
        have hx_eq : Projectivization.mk ℂ x hx =
            Projectivization.mk ℂ (vec2 (x 0) (x 1)) (by rwa [vec2_eq_self]) := by
          simp only [vec2_eq_self]
        rw [hx_eq]
        apply proj_mk_eq_of_cross hP' (by rwa [vec2_eq_self])
        have h1 : eval6 P1a u y z =
            eval6 B1 x y z * (eval6 B1 x y z * x 0 + eval6 C1 x y z * x 1) -
              eval6 A1 x y z * (eval6 C1 x y z * x 0) := by
          rw [eval6_P1a, eval6_A1_indep u x, eval6_B1_indep u x]
          simp only [u, vec2_zero, vec2_one, eval6_Q1a, eval6_Q1b]; ring
        have h2 : eval6 P1b u y z = -(eval6 A1 x y z * (eval6 B1 x y z * x 0 + eval6 C1 x y z * x 1)) := by
          rw [eval6_P1b, eval6_A1_indep u x]
          simp only [u, vec2_one, eval6_Q1b]; ring
        rw [h1, h2]
        linear_combination eval6 B1 x y z * hF_exp
      · rw [sigma1X_eq_chart2 hQ hy hz hsp hQ', ← hpx]
        have hx_eq : Projectivization.mk ℂ x hx =
            Projectivization.mk ℂ (vec2 (x 0) (x 1)) (by rwa [vec2_eq_self]) := by
          simp only [vec2_eq_self]
        rw [hx_eq]
        apply proj_mk_eq_of_cross hQ' (by rwa [vec2_eq_self])
        have h1 : eval6 Q1a u y z = eval6 C1 x y z ^ 2 * x 0 := by
          rw [eval6_Q1a, eval6_C1_indep u x]
          simp only [u, vec2_zero, eval6_Q1a]; ring
        have h2 : eval6 Q1b u y z = eval6 C1 x y z ^ 2 * x 1 := by
          rw [eval6_Q1b, eval6_B1_indep u x, eval6_C1_indep u x]
          simp only [u, vec2_zero, vec2_one, eval6_Q1a, eval6_Q1b]; ring
        rw [h1, h2]; ring
  change (sigma1X (sigma1Fun p), p.1.2.1, p.1.2.2) = p.1
  rw [hres]

private lemma sigma1Fun_regular : IsRegularMap F0 sigma1Fun := by
  intro p
  obtain ⟨x, hx, hpx⟩ := mk_exists p.1.1
  obtain ⟨y, hy, hpy⟩ := mk_exists p.1.2.1
  obtain ⟨z, hz, hpz⟩ := mk_exists p.1.2.2
  have hp : p.1 = (Projectivization.mk ℂ x hx, Projectivization.mk ℂ y hy,
      Projectivization.mk ℂ z hz) := by
    ext <;> simp [hpx, hpy, hpz]
  have h4 : eval6 P1a x y z ≠ 0 ∨ eval6 P1b x y z ≠ 0 ∨ eval6 Q1a x y z ≠ 0 ∨ eval6 Q1b x y z ≠ 0 := by
    rcases chart1_or_chart2_ne_zero hx hy hz with hP | hQ
    · by_cases h0 : eval6 P1a x y z = 0
      · right; left
        intro h1
        apply hP; funext j; fin_cases j <;> simp [vec2, h0, h1]
      · exact Or.inl h0
    · by_cases h0 : eval6 Q1a x y z = 0
      · right; right; right
        intro h1
        apply hQ; funext j; fin_cases j <;> simp [vec2, h0, h1]
      · exact Or.inr (Or.inr (Or.inl h0))
  have mk_chart1 : ∀ (G : MvPolynomial (Fin 6) ℂ) (hG : IsTriHomogeneous 1 2 2 G),
      eval6 G x y z ≠ 0 →
      (∀ (x' y' z' : Fin 2 → ℂ), eval6 G x' y' z' ≠ 0 →
        vec2 (eval6 P1a x' y' z') (eval6 P1b x' y' z') ≠ 0) →
      ∃ (g₁ g₂ g₃ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℕ)
        (G' P₀ P₁ Q₀ Q₁ R₀ R₁ : MvPolynomial (Fin 6) ℂ),
        IsTriHomogeneous g₁ g₂ g₃ G' ∧ ¬ VanishesAt G' p.1 ∧
        IsTriHomogeneous a₁ a₂ a₃ P₀ ∧ IsTriHomogeneous a₁ a₂ a₃ P₁ ∧
        IsTriHomogeneous b₁ b₂ b₃ Q₀ ∧ IsTriHomogeneous b₁ b₂ b₃ Q₁ ∧
        IsTriHomogeneous c₁ c₂ c₃ R₀ ∧ IsTriHomogeneous c₁ c₂ c₃ R₁ ∧
        ∀ (q : WehlerSurface F0) (x' y' z' : Fin 2 → ℂ) (hx' : x' ≠ 0) (hy' : y' ≠ 0) (hz' : z' ≠ 0),
          ¬ VanishesAt G' q.1 →
          q.1 = (Projectivization.mk ℂ x' hx', Projectivization.mk ℂ y' hy',
            Projectivization.mk ℂ z' hz') →
          ∃ (hP' : (fun j : Fin 2 => if j = 0 then eval6 P₀ x' y' z' else eval6 P₁ x' y' z') ≠ 0)
            (hQ' : (fun j : Fin 2 => if j = 0 then eval6 Q₀ x' y' z' else eval6 Q₁ x' y' z') ≠ 0)
            (hR' : (fun j : Fin 2 => if j = 0 then eval6 R₀ x' y' z' else eval6 R₁ x' y' z') ≠ 0),
            (sigma1Fun q).1 =
              (Projectivization.mk ℂ (fun j => if j = 0 then eval6 P₀ x' y' z' else eval6 P₁ x' y' z') hP',
               Projectivization.mk ℂ (fun j => if j = 0 then eval6 Q₀ x' y' z' else eval6 Q₁ x' y' z') hQ',
               Projectivization.mk ℂ (fun j => if j = 0 then eval6 R₀ x' y' z' else eval6 R₁ x' y' z') hR') := by
    intro G hG hGp hGne
    refine ⟨1, 2, 2, 1, 2, 2, 0, 1, 0, 0, 0, 1,
      G, P1a, P1b, X2, X3, X4, X5,
      hG, fun hv => hGp (hv x y z hx hy hz hp),
      isTriHomogeneous_P1a, isTriHomogeneous_P1b,
      isTriHomogeneous_X2, isTriHomogeneous_X3,
      isTriHomogeneous_X4, isTriHomogeneous_X5, ?_⟩
    intro q x' y' z' hx' hy' hz' hGq hq
    have hGe : eval6 G x' y' z' ≠ 0 := by
      intro h0
      apply hGq; rw [hq]
      exact (vanishesAt_iff_of_triHomogeneous hG hx' hy' hz').mpr h0
    have hP' : vec2 (eval6 P1a x' y' z') (eval6 P1b x' y' z') ≠ 0 := hGne x' y' z' hGe
    have hQeq : (fun j : Fin 2 => if j = 0 then eval6 X2 x' y' z' else eval6 X3 x' y' z') = y' := by
      funext j; fin_cases j <;> simp [eval6]
    have hReq : (fun j : Fin 2 => if j = 0 then eval6 X4 x' y' z' else eval6 X5 x' y' z') = z' := by
      funext j; fin_cases j <;> simp [eval6]
    refine ⟨hP', by rw [hQeq]; exact hy', by rw [hReq]; exact hz', ?_⟩
    simp only [sigma1Fun, sigma1X_eq_chart1 hx' hy' hz' hq hP']
    have hqy : q.1.2.1 = Projectivization.mk ℂ y' hy' := congrArg (fun t => t.2.1) hq
    have hqz : q.1.2.2 = Projectivization.mk ℂ z' hz' := congrArg (fun t => t.2.2) hq
    rw [hqy, hqz]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [hQeq]
    · simp only [hReq]
  have mk_chart2 : ∀ (G : MvPolynomial (Fin 6) ℂ) (hG : IsTriHomogeneous 1 2 2 G),
      eval6 G x y z ≠ 0 →
      (∀ (x' y' z' : Fin 2 → ℂ), eval6 G x' y' z' ≠ 0 →
        vec2 (eval6 Q1a x' y' z') (eval6 Q1b x' y' z') ≠ 0) →
      ∃ (g₁ g₂ g₃ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℕ)
        (G' P₀ P₁ Q₀ Q₁ R₀ R₁ : MvPolynomial (Fin 6) ℂ),
        IsTriHomogeneous g₁ g₂ g₃ G' ∧ ¬ VanishesAt G' p.1 ∧
        IsTriHomogeneous a₁ a₂ a₃ P₀ ∧ IsTriHomogeneous a₁ a₂ a₃ P₁ ∧
        IsTriHomogeneous b₁ b₂ b₃ Q₀ ∧ IsTriHomogeneous b₁ b₂ b₃ Q₁ ∧
        IsTriHomogeneous c₁ c₂ c₃ R₀ ∧ IsTriHomogeneous c₁ c₂ c₃ R₁ ∧
        ∀ (q : WehlerSurface F0) (x' y' z' : Fin 2 → ℂ) (hx' : x' ≠ 0) (hy' : y' ≠ 0) (hz' : z' ≠ 0),
          ¬ VanishesAt G' q.1 →
          q.1 = (Projectivization.mk ℂ x' hx', Projectivization.mk ℂ y' hy',
            Projectivization.mk ℂ z' hz') →
          ∃ (hP' : (fun j : Fin 2 => if j = 0 then eval6 P₀ x' y' z' else eval6 P₁ x' y' z') ≠ 0)
            (hQ' : (fun j : Fin 2 => if j = 0 then eval6 Q₀ x' y' z' else eval6 Q₁ x' y' z') ≠ 0)
            (hR' : (fun j : Fin 2 => if j = 0 then eval6 R₀ x' y' z' else eval6 R₁ x' y' z') ≠ 0),
            (sigma1Fun q).1 =
              (Projectivization.mk ℂ (fun j => if j = 0 then eval6 P₀ x' y' z' else eval6 P₁ x' y' z') hP',
               Projectivization.mk ℂ (fun j => if j = 0 then eval6 Q₀ x' y' z' else eval6 Q₁ x' y' z') hQ',
               Projectivization.mk ℂ (fun j => if j = 0 then eval6 R₀ x' y' z' else eval6 R₁ x' y' z') hR') := by
    intro G hG hGp hGne
    refine ⟨1, 2, 2, 1, 2, 2, 0, 1, 0, 0, 0, 1,
      G, Q1a, Q1b, X2, X3, X4, X5,
      hG, fun hv => hGp (hv x y z hx hy hz hp),
      isTriHomogeneous_Q1a, isTriHomogeneous_Q1b,
      isTriHomogeneous_X2, isTriHomogeneous_X3,
      isTriHomogeneous_X4, isTriHomogeneous_X5, ?_⟩
    intro q x' y' z' hx' hy' hz' hGq hq
    have hGe : eval6 G x' y' z' ≠ 0 := by
      intro h0
      apply hGq; rw [hq]
      exact (vanishesAt_iff_of_triHomogeneous hG hx' hy' hz').mpr h0
    have hQ' : vec2 (eval6 Q1a x' y' z') (eval6 Q1b x' y' z') ≠ 0 := hGne x' y' z' hGe
    have hQeq : (fun j : Fin 2 => if j = 0 then eval6 X2 x' y' z' else eval6 X3 x' y' z') = y' := by
      funext j; fin_cases j <;> simp [eval6]
    have hReq : (fun j : Fin 2 => if j = 0 then eval6 X4 x' y' z' else eval6 X5 x' y' z') = z' := by
      funext j; fin_cases j <;> simp [eval6]
    refine ⟨hQ', by rw [hQeq]; exact hy', by rw [hReq]; exact hz', ?_⟩
    simp only [sigma1Fun, sigma1X_eq_chart2 hx' hy' hz' hq hQ']
    have hqy : q.1.2.1 = Projectivization.mk ℂ y' hy' := congrArg (fun t => t.2.1) hq
    have hqz : q.1.2.2 = Projectivization.mk ℂ z' hz' := congrArg (fun t => t.2.2) hq
    rw [hqy, hqz]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [hQeq]
    · simp only [hReq]
  rcases h4 with h1 | h2 | h3 | h4
  · exact mk_chart1 P1a isTriHomogeneous_P1a h1 (fun _ _ _ h => vec2_ne_zero_of_fst h)
  · exact mk_chart1 P1b isTriHomogeneous_P1b h2 (fun _ _ _ h => vec2_ne_zero_of_snd h)
  · exact mk_chart2 Q1a isTriHomogeneous_Q1a h3 (fun _ _ _ h => vec2_ne_zero_of_fst h)
  · exact mk_chart2 Q1b isTriHomogeneous_Q1b h4 (fun _ _ _ h => vec2_ne_zero_of_snd h)

private noncomputable def sigma1 : RegularAut F0 where
  toFun := sigma1Fun
  invFun := sigma1Fun
  left_inv := sigma1Fun_involutive
  right_inv := sigma1Fun_involutive
  regular_toFun := sigma1Fun_regular
  regular_invFun := sigma1Fun_regular

private def swapXYFun (p : WehlerSurface F0) : WehlerSurface F0 :=
  ⟨(p.1.2.1, p.1.1, p.1.2.2), by
    intro x y z hx hy hz heq
    have h1 : p.1.2.1 = Projectivization.mk ℂ x hx := congrArg Prod.fst heq
    have h2 : p.1.1 = Projectivization.mk ℂ y hy := congrArg (fun t => t.2.1) heq
    have h3 : p.1.2.2 = Projectivization.mk ℂ z hz := congrArg (fun t => t.2.2) heq
    rw [eval6_F0_symm]
    exact p.2 y x z hy hx hz (by ext <;> simp [h1, h2, h3])⟩

private lemma swapXYFun_involutive : Function.Involutive swapXYFun := by
  intro p; rfl

private lemma swapXYFun_regular : IsRegularMap F0 swapXYFun := by
  intro p
  refine ⟨0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1,
    MvPolynomial.C 1,
    X2, X3, X0, X1, X4, X5,
    isTriHomogeneous_C 1, ?_,
    isTriHomogeneous_X2, isTriHomogeneous_X3,
    isTriHomogeneous_X0, isTriHomogeneous_X1,
    isTriHomogeneous_X4, isTriHomogeneous_X5, ?_⟩
  · intro hvan
    obtain ⟨x, hx, hpx⟩ := mk_exists p.1.1
    obtain ⟨y, hy, hpy⟩ := mk_exists p.1.2.1
    obtain ⟨z, hz, hpz⟩ := mk_exists p.1.2.2
    have h1 := hvan x y z hx hy hz (by ext <;> simp [hpx, hpy, hpz])
    simp [eval6] at h1
  · intro q x y z hx hy hz _ hq
    have hP : (fun j : Fin 2 => if j = 0 then eval6 X2 x y z else eval6 X3 x y z) = y := by
      funext j; fin_cases j <;> simp [eval6]
    have hQ : (fun j : Fin 2 => if j = 0 then eval6 X0 x y z else eval6 X1 x y z) = x := by
      funext j; fin_cases j <;> simp [eval6]
    have hR : (fun j : Fin 2 => if j = 0 then eval6 X4 x y z else eval6 X5 x y z) = z := by
      funext j; fin_cases j <;> simp [eval6]
    refine ⟨by rw [hP]; exact hy, by rw [hQ]; exact hx, by rw [hR]; exact hz, ?_⟩
    have hqx : q.1.1 = Projectivization.mk ℂ x hx := congrArg Prod.fst hq
    have hqy : q.1.2.1 = Projectivization.mk ℂ y hy := congrArg (fun t => t.2.1) hq
    have hqz : q.1.2.2 = Projectivization.mk ℂ z hz := congrArg (fun t => t.2.2) hq
    simp only [swapXYFun, hqx, hqy, hqz]
    congr 1 <;> [skip; congr 1]
    · simp only [hP]
    · simp only [hQ]
    · simp only [hR]

private def swapXY : RegularAut F0 where
  toFun := swapXYFun
  invFun := swapXYFun
  left_inv := swapXYFun_involutive
  right_inv := swapXYFun_involutive
  regular_toFun := swapXYFun_regular
  regular_invFun := swapXYFun_regular

/-- The second Vieta involution `σ₂ = swapXY ∘ σ₁ ∘ swapXY`. -/
private noncomputable def sigma2 : RegularAut F0 :=
  regAutComp swapXY (regAutComp sigma1 swapXY)

private lemma sigma2_involutive : Function.Involutive sigma2.toFun := by
  intro p
  simp only [sigma2, regAutComp, Function.comp_apply, swapXY, sigma1]
  rw [swapXYFun_involutive, sigma1Fun_involutive, swapXYFun_involutive]

end VietaInvolutions

/-! ## Section 4: Infinitely many distinct order-2 automorphisms via the fiber `z = [0 : 1]` -/

section InfiniteOrderTwo

private noncomputable def phi : RegularAut F0 :=
  regAutComp sigma2 sigma1

private noncomputable def tau (n : ℕ) : RegularAut F0 :=
  regAutComp (regAutPow phi n) sigma2

private lemma tau_sq (n : ℕ) : (tau n).toFun^[2] = id := by
  have hiter : ∀ k : ℕ, ∀ p : WehlerSurface F0,
      phi.toFun^[k] (sigma2.toFun (phi.toFun^[k] (sigma2.toFun p))) = p := by
    intro k
    induction k with
    | zero =>
      intro p
      exact sigma2_involutive p
    | succ m ih =>
      intro p
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      have hinner : phi.toFun (sigma2.toFun p) = sigma2.toFun (sigma1.toFun (sigma2.toFun p)) := rfl
      rw [hinner, ih (sigma1.toFun (sigma2.toFun p))]
      simp only [phi, regAutComp, Function.comp_apply, sigma1]
      rw [sigma1Fun_involutive, sigma2_involutive]
  funext p
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    tau, regAutComp, regAutPow_toFun]
  exact hiter n p

/-- Integer recurrence on the fiber `z = [0 : 1]`: `(a₀, b₀) = (1, 1)`, `(a', b') = (3b - a, 8b - 3a)`. -/
private def orb : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
    let ab := orb n
    (3 * ab.2 - ab.1, 8 * ab.2 - 3 * ab.1)

private lemma orb_props (n : ℕ) :
    0 < (orb n).1 ∧ (orb n).1 ≤ (orb n).2 ∧
    ((orb n).1 : ℂ) ^ 2 - 3 * ((orb n).1 : ℂ) * ((orb n).2 : ℂ) + ((orb n).2 : ℂ) ^ 2 + 1 = 0 := by
  induction n with
  | zero =>
    refine ⟨by decide, by decide, ?_⟩
    norm_num [orb]
  | succ k ih =>
    obtain ⟨hpos, hle, heq⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp only [orb]; omega
    · simp only [orb]; omega
    · have h1 : ((3 * (orb k).2 - (orb k).1 : ℕ) : ℂ) = 3 * ((orb k).2 : ℂ) - ((orb k).1 : ℂ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      have h2 : ((8 * (orb k).2 - 3 * (orb k).1 : ℕ) : ℂ) = 8 * ((orb k).2 : ℂ) - 3 * ((orb k).1 : ℂ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
      simp only [orb, h1, h2]
      linear_combination heq

private lemma orb_fst_strictMono : StrictMono (fun n => (orb n).1) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  obtain ⟨hpos, hle, _⟩ := orb_props n
  simp only [orb]
  omega

private noncomputable def fiberPt (a b : ℂ) (hab : a ^ 2 - 3 * a * b + b ^ 2 + 1 = 0) :
    WehlerSurface F0 :=
  ⟨(Projectivization.mk ℂ (vec2 a 1) (vec2_ne_zero_of_snd one_ne_zero),
    Projectivization.mk ℂ (vec2 b 1) (vec2_ne_zero_of_snd one_ne_zero),
    Projectivization.mk ℂ (vec2 0 1) (vec2_ne_zero_of_snd one_ne_zero)), by
    rw [vanishesAt_iff_of_triHomogeneous isTriHomogeneous_F0]
    simp only [eval6_F0, eval6_A1, eval6_B1, eval6_C1, vec2_zero, vec2_one]
    linear_combination hab⟩

private lemma sigma1_fiberPt {a b : ℂ} (hab : a ^ 2 - 3 * a * b + b ^ 2 + 1 = 0) :
    sigma1.toFun (fiberPt a b hab) =
      fiberPt (3 * b - a) b (by linear_combination hab) := by
  apply Subtype.ext
  have hA : eval6 A1 (vec2 a 1) (vec2 b 1) (vec2 0 1) = 1 := by
    simp [eval6_A1, vec2_zero, vec2_one]
  have hB : eval6 B1 (vec2 a 1) (vec2 b 1) (vec2 0 1) = -3 * b := by
    simp [eval6_B1, vec2_zero, vec2_one]
  have hP1a : eval6 P1a (vec2 a 1) (vec2 b 1) (vec2 0 1) = 3 * b - a := by
    have h : eval6 P1a (vec2 a 1) (vec2 b 1) (vec2 0 1) =
        -(eval6 A1 (vec2 a 1) (vec2 b 1) (vec2 0 1) * a +
          eval6 B1 (vec2 a 1) (vec2 b 1) (vec2 0 1) * 1) := by
      simp [P1a, eval6, vec2_zero, vec2_one]
    rw [h, hA, hB]; ring
  have hP1b : eval6 P1b (vec2 a 1) (vec2 b 1) (vec2 0 1) = 1 := by
    have h : eval6 P1b (vec2 a 1) (vec2 b 1) (vec2 0 1) =
        eval6 A1 (vec2 a 1) (vec2 b 1) (vec2 0 1) * 1 := by
      simp [P1b, eval6, vec2_one]
    rw [h, hA]; ring
  have hP : vec2 (eval6 P1a (vec2 a 1) (vec2 b 1) (vec2 0 1))
      (eval6 P1b (vec2 a 1) (vec2 b 1) (vec2 0 1)) ≠ 0 := by
    apply vec2_ne_zero_of_snd
    rw [hP1b]; exact one_ne_zero
  have hx := sigma1X_eq_chart1 (p := fiberPt a b hab)
    (vec2_ne_zero_of_snd one_ne_zero) (vec2_ne_zero_of_snd one_ne_zero)
    (vec2_ne_zero_of_snd one_ne_zero) rfl hP
  change (sigma1X (fiberPt a b hab), _, _) = _
  rw [hx]
  congr 1
  apply proj_mk_eq_of_cross hP (vec2_ne_zero_of_snd one_ne_zero)
  rw [hP1a, hP1b]; ring

private lemma swapXY_fiberPt {a b : ℂ} (hab : a ^ 2 - 3 * a * b + b ^ 2 + 1 = 0) :
    swapXY.toFun (fiberPt a b hab) =
      fiberPt b a (by linear_combination hab) := by
  apply Subtype.ext
  rfl

private lemma sigma2_fiberPt {a b : ℂ} (hab : a ^ 2 - 3 * a * b + b ^ 2 + 1 = 0) :
    sigma2.toFun (fiberPt a b hab) =
      fiberPt a (3 * a - b) (by linear_combination hab) := by
  simp only [sigma2, regAutComp, Function.comp_apply]
  rw [swapXY_fiberPt, sigma1_fiberPt, swapXY_fiberPt]

private lemma phi_fiberPt {a b : ℂ} (hab : a ^ 2 - 3 * a * b + b ^ 2 + 1 = 0) :
    phi.toFun (fiberPt a b hab) =
      fiberPt (3 * b - a) (8 * b - 3 * a) (by linear_combination hab) := by
  simp only [phi, regAutComp, Function.comp_apply]
  rw [sigma1_fiberPt, sigma2_fiberPt]
  apply Subtype.ext
  have heq : 3 * (3 * b - a) - b = 8 * b - 3 * a := by ring
  simp [fiberPt, heq]

private noncomputable def basePt : WehlerSurface F0 :=
  fiberPt 1 2 (by norm_num)

private lemma tau_basePt (n : ℕ) :
    (tau n).toFun basePt =
      fiberPt ((orb n).1 : ℂ) ((orb n).2 : ℂ) (orb_props n).2.2 := by
  simp only [tau, regAutComp, Function.comp_apply, regAutPow_toFun]
  have h0 : sigma2.toFun basePt = fiberPt ((orb 0).1 : ℂ) ((orb 0).2 : ℂ) (orb_props 0).2.2 := by
    rw [basePt, sigma2_fiberPt]
    apply Subtype.ext
    simp [fiberPt, orb]
    norm_num
  rw [h0]
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, phi_fiberPt]
    apply Subtype.ext
    obtain ⟨_, hle, _⟩ := orb_props k
    have h1 : ((3 * (orb k).2 - (orb k).1 : ℕ) : ℂ) = 3 * ((orb k).2 : ℂ) - ((orb k).1 : ℂ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    have h2 : ((8 * (orb k).2 - 3 * (orb k).1 : ℕ) : ℂ) = 8 * ((orb k).2 : ℂ) - 3 * ((orb k).1 : ℂ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    simp [fiberPt, orb, h1, h2]

private lemma tau_injective : Function.Injective (fun n => (tau n).toFun) := by
  intro m n hmn
  have hpt : (tau m).toFun basePt = (tau n).toFun basePt := congrFun hmn basePt
  rw [tau_basePt, tau_basePt] at hpt
  have hpx : Projectivization.mk ℂ (vec2 ((orb m).1 : ℂ) 1) (vec2_ne_zero_of_snd one_ne_zero) =
      Projectivization.mk ℂ (vec2 ((orb n).1 : ℂ) 1) (vec2_ne_zero_of_snd one_ne_zero) :=
    congrArg (fun p => p.1.1) hpt
  rw [Projectivization.mk_eq_mk_iff] at hpx
  obtain ⟨c, hc⟩ := hpx
  have hc1 : (c : ℂ) = 1 := by
    have h := congr_fun hc 1
    simpa [vec2, Units.smul_def, smul_eq_mul] using h
  have hc0 : ((orb m).1 : ℂ) = ((orb n).1 : ℂ) := by
    have h := congr_fun hc 0
    simp only [vec2, Units.smul_def, smul_eq_mul, Pi.smul_apply, ↓reduceIte, hc1, one_mul] at h
    exact h.symm
  exact orb_fst_strictMono.injective (Nat.cast_injective hc0)

end InfiniteOrderTwo

end OMA.P_mo_423832

theorem OMA.solution : type_of% @OMA.S_mo_423832.main := by
  refine ⟨OMA.P_mo_423832.F0, OMA.P_mo_423832.smooth_F0, OMA.P_mo_423832.tau,
    OMA.P_mo_423832.tau_injective, fun n => ⟨2, by decide, OMA.P_mo_423832.tau_sq n⟩⟩
