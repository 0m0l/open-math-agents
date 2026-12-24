import OMAStatements.S_mo_514092
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_514092.X303

open UniformSpace NormedSpace

section banach
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem sl2_pow (H E : A) (c : ℝ) (h : H * E - E * H = c • E) :
    ∀ n : ℕ, H * E ^ n - E ^ n * H = ((n : ℝ) * c) • E ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := sl2_pow H E c h n
    have : H * E ^ (n + 1) - E ^ (n + 1) * H =
        (H * E ^ n - E ^ n * H) * E + E ^ n * (H * E - E * H) := by
      rw [pow_succ]
      noncomm_ring
    rw [this, ih, h, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul]
    congr 1
    push_cast; ring

theorem sl2_nil (H E : A) (c : ℝ) (h : H * E - E * H = c • E) (n : ℕ)
    (hn : 2 * ‖H‖ < n * |c|) : E ^ n = 0 := by
  have e := sl2_pow H E c h n
  have h1 : ‖((n : ℝ) * c) • E ^ n‖ ≤ 2 * ‖H‖ * ‖E ^ n‖ := by
    rw [← e]
    calc ‖H * E ^ n - E ^ n * H‖ ≤ ‖H * E ^ n‖ + ‖E ^ n * H‖ := norm_sub_le _ _
      _ ≤ ‖H‖ * ‖E ^ n‖ + ‖E ^ n‖ * ‖H‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖H‖ * ‖E ^ n‖ := by ring
  rw [norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast] at h1
  have h2 : (n * |c| - 2 * ‖H‖) * ‖E ^ n‖ ≤ 0 := by nlinarith
  have h3 : ‖E ^ n‖ ≤ 0 := by
    by_contra hh
    push Not at hh
    have := mul_pos (sub_pos.mpr hn) hh
    linarith
  exact norm_le_zero_iff.mp h3

theorem ww_pow (X Y : A) (h : X * Y - Y * X = 1) :
    ∀ n : ℕ, X * Y ^ (n + 1) - Y ^ (n + 1) * X = ((n : ℝ) + 1) • Y ^ n
  | 0 => by simp [h]
  | n + 1 => by
    have ih := ww_pow X Y h n
    have : X * Y ^ (n + 1 + 1) - Y ^ (n + 1 + 1) * X =
        (X * Y ^ (n + 1) - Y ^ (n + 1) * X) * Y + Y ^ (n + 1) * (X * Y - Y * X) := by
      rw [pow_succ _ (n + 1)]
      noncomm_ring
    rw [this, ih, h, smul_mul_assoc, ← pow_succ, mul_one]
    push_cast
    simp only [add_smul, one_smul]

theorem ww (hA : Nontrivial A) (X Y : A) : X * Y - Y * X ≠ 1 := by
  intro h
  have hex : ∃ N : ℕ, Y ^ N = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖X‖ * ‖Y‖)
    have e := ww_pow X Y h n
    have h1 : ‖((n : ℝ) + 1) • Y ^ n‖ ≤ 2 * ‖X‖ * ‖Y‖ * ‖Y ^ n‖ := by
      rw [← e]
      calc ‖X * Y ^ (n + 1) - Y ^ (n + 1) * X‖ ≤ ‖X * Y ^ (n + 1)‖ + ‖Y ^ (n + 1) * X‖ :=
            norm_sub_le _ _
        _ ≤ ‖X‖ * ‖Y ^ (n + 1)‖ + ‖Y ^ (n + 1)‖ * ‖X‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ ‖X‖ * (‖Y‖ * ‖Y ^ n‖) + (‖Y‖ * ‖Y ^ n‖) * ‖X‖ := by
            have : ‖Y ^ (n + 1)‖ ≤ ‖Y‖ * ‖Y ^ n‖ := by
              rw [pow_succ']; exact norm_mul_le _ _
            gcongr
        _ = 2 * ‖X‖ * ‖Y‖ * ‖Y ^ n‖ := by ring
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
    have hpos : 0 < ‖Y ^ n‖ := norm_pos_iff.mpr (hne n)
    have : ((n : ℝ) + 1) ≤ 2 * ‖X‖ * ‖Y‖ := le_of_mul_le_mul_right (by linarith) hpos
    linarith
  classical
  let N := Nat.find hex
  have hN : Y ^ N = 0 := Nat.find_spec hex
  have hN0 : N ≠ 0 := by
    intro e
    rw [e, pow_zero] at hN
    exact one_ne_zero hN
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hlt : ¬ Y ^ M = 0 := Nat.find_min hex (by omega)
  have e := ww_pow X Y h M
  rw [← hM, hN, mul_zero, zero_mul, sub_zero] at e
  have : Y ^ M = 0 := by
    have hne : ((M : ℝ) + 1) ≠ 0 := by positivity
    have := congrArg (fun z => ((M : ℝ) + 1)⁻¹ • z) e
    simp only [smul_zero, smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    exact this.symm
  exact hlt this


open NormedSpace in
theorem expAdd {x y : A} (h : Commute x y) : exp (x + y) = exp x * exp y :=
  exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    ((expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)

open NormedSpace in
theorem exp_smul_inv (a : A) (s : ℝ) : exp (s • a) * exp ((-s) • a) = 1 := by
  rw [← expAdd ((Commute.refl a).smul_left s |>.smul_right (-s)), neg_smul,
    add_neg_cancel, exp_zero]

open NormedSpace in
theorem conj_lemma (a b : A) (hc : Commute a (a * b - b * a)) (t : ℝ) :
    exp (t • a) * b * exp ((-t) • a) = b + t • (a * b - b * a) := by
  set C := a * b - b * a with hC
  let f : ℝ → A := fun t => exp (t • a) * b * exp ((-t) • a) - t • C
  have hd : ∀ t : ℝ, HasDerivAt f
      (exp (t • a) * a * b * exp ((-t) • a) + exp (t • a) * b * ((-1 : ℝ) • (exp ((-t) • a) * a)) - (1 : ℝ) • C) t := by
    intro t
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) a t).mul_const b
    have h2 : HasDerivAt (fun u : ℝ => exp ((-u) • a)) ((-1 : ℝ) • (exp ((-t) • a) * a)) t :=
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) a (-t)).scomp t (hasDerivAt_neg t)
    exact (h1.fun_mul h2).sub ((hasDerivAt_id t).smul_const C)
  have h0 : ∀ t : ℝ,
      exp (t • a) * a * b * exp ((-t) • a) + exp (t • a) * b * ((-1 : ℝ) • (exp ((-t) • a) * a)) - (1 : ℝ) • C = 0 := by
    intro t
    have e1 : exp ((-t) • a) * a = a * exp ((-t) • a) :=
      (((Commute.refl a).smul_left (-t)).exp_left).eq
    have e2 : exp (t • a) * C = C * exp (t • a) := ((hc.symm.smul_right t).exp_right).eq.symm
    rw [e1, one_smul, neg_one_smul]
    have : exp (t • a) * a * b * exp ((-t) • a) + exp (t • a) * b * -(a * exp ((-t) • a)) =
        exp (t • a) * C * exp ((-t) • a) := by rw [hC]; noncomm_ring
    rw [this, e2, mul_assoc, exp_smul_inv, mul_one, sub_self]
  have hconst := is_const_of_deriv_eq_zero (f := f) (fun t => (hd t).differentiableAt)
    (fun t => by rw [(hd t).deriv, h0]) t 0
  simp only [f, zero_smul, neg_zero, exp_zero, mul_one, sub_zero] at hconst
  rw [sub_eq_iff_eq_add] at hconst
  rw [hconst, one_mul, add_comm]


theorem alg4 (e1 e2 e3 e4 X Y W Z : A) (t : ℝ) (c1 : X * e2 = e2 * (X + t • Z))
    (c2 : e3 * W = W * e3) (c4 : e3 * Z = Z * e3) (c3 : e4 * Z = Z * e4) (hW : W = X + Y) :
    ((e1 * X * e2 + e1 * (e2 * Y)) * e3 + e1 * e2 * (e3 * (-W))) * e4 +
      e1 * e2 * e3 * (t • (e4 * (-Z))) = 0 := by
  have c2' : e3 * (W * e4) = W * (e3 * e4) := by rw [← mul_assoc, c2, mul_assoc]
  have c34 : e3 * (e4 * Z) = Z * (e3 * e4) := by rw [c3, ← mul_assoc, c4, mul_assoc]
  have c1' : X * (e2 * (e3 * e4)) = e2 * ((X + t • Z) * (e3 * e4)) := by
    rw [← mul_assoc, c1, mul_assoc]
  simp only [mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [c1', c2', c34, hW]
  simp only [mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
    smul_add, smul_neg]
  abel

open NormedSpace in
theorem bch (X Y : A) (hX : Commute X (X * Y - Y * X)) (hY : Commute Y (X * Y - Y * X)) :
    exp X * exp Y = exp (X + Y + (1 / 2 : ℝ) • (X * Y - Y * X)) := by
  set Z := X * Y - Y * X with hZ
  set W := X + Y with hW
  have hWZ : Commute W Z := hX.add_left hY
  have xmove : ∀ t : ℝ, X * exp (t • Y) = exp (t • Y) * (X + t • Z) := by
    intro t
    have hc : Commute Y (Y * X - X * Y) := by
      rw [show Y * X - X * Y = -Z by rw [hZ, neg_sub]]
      exact hY.neg_right
    have e := conj_lemma Y X hc (-t)
    rw [neg_neg] at e
    calc X * exp (t • Y) = (exp (t • Y) * exp ((-t) • Y)) * X * exp (t • Y) := by
          rw [exp_smul_inv, one_mul]
      _ = exp (t • Y) * (exp ((-t) • Y) * X * exp (t • Y)) := by noncomm_ring
      _ = exp (t • Y) * (X + t • Z) := by
          rw [e, show Y * X - X * Y = -Z by rw [hZ, neg_sub], smul_neg, neg_smul, neg_neg]
  let F : ℝ → A := fun t =>
    exp (t • X) * exp (t • Y) * exp (t • (-W)) * exp ((t ^ 2 / 2) • (-Z))
  have hd : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X t
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y t
    have h3 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-W) t
    have hq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      exact this.congr_deriv (by norm_num)
    have h4 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Z) (t ^ 2 / 2)).scomp t hq
    have := ((h1.fun_mul h2).fun_mul h3).fun_mul h4
    refine HasDerivAt.congr_deriv this ?_
    apply alg4 _ _ _ _ X Y W Z t (xmove t)
    · exact (((Commute.refl W).neg_right.smul_right t).exp_right).eq.symm
    · exact ((hWZ.symm.neg_right.smul_right t).exp_right).eq.symm
    · exact (((Commute.refl Z).neg_right.smul_right _).exp_right).eq.symm
    · rfl
  have hconst := is_const_of_deriv_eq_zero (f := F) (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  simp only [F, one_smul, zero_smul, exp_zero, mul_one, one_pow] at hconst
  rw [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num, zero_smul, exp_zero, mul_one] at hconst
  have i1 : exp (-W) * exp W = 1 := by
    have := exp_smul_inv W (-1)
    simpa using this
  have i2 : exp ((1 / 2 : ℝ) • (-Z)) * exp ((1 / 2 : ℝ) • Z) = 1 := by
    have := exp_smul_inv Z (-(1 / 2 : ℝ))
    rw [neg_neg] at this
    rw [smul_neg, ← neg_smul]
    exact this
  calc exp X * exp Y
      = exp X * exp Y * exp (-W) * exp ((1 / 2 : ℝ) • (-Z)) * (exp ((1 / 2 : ℝ) • Z) * exp W) := by
        rw [mul_assoc (exp X * exp Y * exp (-W)), ← mul_assoc (exp ((1 / 2 : ℝ) • (-Z))), i2,
          one_mul, mul_assoc (exp X * exp Y), i1, mul_one]
    _ = exp ((1 / 2 : ℝ) • Z) * exp W := by
        rw [hconst, one_mul]
    _ = exp (W + (1 / 2 : ℝ) • Z) := by
        rw [← expAdd ((hWZ.symm.smul_left _)), add_comm]


open NormedSpace in
theorem exp_nil3 (N : A) (h : N ^ 3 = 0) : exp N = 1 + N + (1 / 2 : ℝ) • N ^ 2 := by
  rw [exp_eq_tsum ℝ]
  show ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • N ^ n = _
  rw [tsum_eq_sum (s := Finset.range 3) (fun n hn => by
    have : 3 ≤ n := by simpa using hn
    rw [show N ^ n = N ^ 3 * N ^ (n - 3) by rw [← pow_add]; congr 1; omega, h, zero_mul,
      smul_zero])]
  simp [Finset.sum_range_succ]

end banach

section am
variable {R : Type} [Ring R] [Algebra ℝ R]

noncomputable instance instNAB (p : SubmultSeminorm R) : NormedAlgebra ℝ (BanachAlg R p) where
  norm_smul_le := norm_smul_le

def gHom (p q : SubmultSeminorm R) : WithSeminorm R q →+* WithSeminorm R p where
  toFun x := ⟨x.val⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem gUC (p q : SubmultSeminorm R) (C : ℝ) (h : ∀ x : R, p.toFun x ≤ C * q.toFun x) :
    UniformContinuous (gHom p q) :=
  AddMonoidHomClass.uniformContinuous_of_bound (gHom p q) C (fun x => h x.val)

theorem gC (p q : SubmultSeminorm R) (C : ℝ) (h : ∀ x : R, p.toFun x ≤ C * q.toFun x) :
    Continuous (gHom p q) := (gUC p q C h).continuous

def Compat (f : ∀ p : SubmultSeminorm R, BanachAlg R p) : Prop :=
  ∀ (p q : SubmultSeminorm R) (C : ℝ), 0 ≤ C → (∀ x : R, p.toFun x ≤ C * q.toFun x) →
    UniformSpace.Completion.map (fun x : WithSeminorm R q => (⟨x.val⟩ : WithSeminorm R p)) (f q) = f p

theorem map_eq (p q : SubmultSeminorm R) (C : ℝ) (h : ∀ x : R, p.toFun x ≤ C * q.toFun x)
    (y : BanachAlg R q) :
    UniformSpace.Completion.map (fun x : WithSeminorm R q => (⟨x.val⟩ : WithSeminorm R p)) y =
      Completion.mapRingHom (gHom p q) (gC p q C h) y := rfl

variable (R) in
def amS : Subalgebra ℝ (∀ p : SubmultSeminorm R, BanachAlg R p) where
  carrier := {f | Compat f}
  mul_mem' {a b} ha hb := fun p q C hC h => by
    show _ = a p * b p
    rw [map_eq p q C h, ← ha p q C hC h, ← hb p q C hC h, map_eq p q C h, map_eq p q C h]
    exact map_mul _ _ _
  one_mem' := fun p q C hC h => by
    show _ = (1 : BanachAlg R p)
    rw [map_eq p q C h]
    exact map_one _
  add_mem' {a b} ha hb := fun p q C hC h => by
    show _ = a p + b p
    rw [map_eq p q C h, ← ha p q C hC h, ← hb p q C hC h, map_eq p q C h, map_eq p q C h]
    exact map_add _ _ _
  zero_mem' := fun p q C hC h => by
    show _ = (0 : BanachAlg R p)
    rw [map_eq p q C h]
    exact map_zero _
  algebraMap_mem' c := fun p q C hC h => by
    show Completion.map _ (algebraMap ℝ (BanachAlg R q) c) = algebraMap ℝ (BanachAlg R p) c
    rw [Completion.algebraMap_def, Completion.algebraMap_def]
    exact Completion.map_coe (gUC p q C h) _

noncomputable instance amRing : Ring (ArensMichaelEnv R) := (amS R).toRing

noncomputable instance amAlg : Algebra ℝ (ArensMichaelEnv R) := (amS R).algebra

variable (R) in
noncomputable def amIota : R →ₐ[ℝ] ArensMichaelEnv R :=
  { toFun := fun r => ⟨fun p => ((⟨r⟩ : WithSeminorm R p) : BanachAlg R p), fun p q C _ h =>
        Completion.map_coe (gUC p q C h) (⟨r⟩ : WithSeminorm R q)⟩
    map_one' := by
      apply Subtype.ext; funext p
      exact (Completion.coe_one _)
    map_mul' := fun r s => by
      apply Subtype.ext; funext p
      exact Completion.coe_mul (⟨r⟩ : WithSeminorm R p) ⟨s⟩
    map_zero' := by
      apply Subtype.ext; funext p
      exact Completion.coe_zero
    map_add' := fun r s => by
      apply Subtype.ext; funext p
      exact Completion.coe_add (⟨r⟩ : WithSeminorm R p) ⟨s⟩
    commutes' := fun c => by
      apply Subtype.ext; funext p
      rfl }


theorem expMap (p q : SubmultSeminorm R) (C : ℝ) (h : ∀ x : R, p.toFun x ≤ C * q.toFun x)
    (y : BanachAlg R q) :
    UniformSpace.Completion.map (fun x : WithSeminorm R q => (⟨x.val⟩ : WithSeminorm R p)) (exp y) =
      exp (UniformSpace.Completion.map (fun x : WithSeminorm R q => (⟨x.val⟩ : WithSeminorm R p)) y) := by
  rw [map_eq p q C h, map_eq p q C h]
  exact map_exp_of_mem_ball (𝕂 := ℝ) _ Completion.continuous_map y
    ((expSeries_radius_eq_top ℝ (BanachAlg R q)).symm ▸ edist_lt_top _ _)

noncomputable def amExpE (x : ArensMichaelEnv R) : ArensMichaelEnv R :=
  ⟨fun p => exp (x.val p), fun p q C hC h => by rw [expMap p q C h, x.2 p q C hC h]⟩

theorem amExpE_mul_neg (x : ArensMichaelEnv R) : amExpE x * amExpE (-x) = 1 := by
  apply Subtype.ext; funext p
  show exp (x.val p) * exp (-(x.val p)) = 1
  rw [← expAdd (Commute.refl _).neg_right, add_neg_cancel, exp_zero]

noncomputable def amExp (x : ArensMichaelEnv R) : (ArensMichaelEnv R)ˣ where
  val := amExpE x
  inv := amExpE (-x)
  val_inv := amExpE_mul_neg x
  inv_val := by
    have := amExpE_mul_neg (-x)
    rwa [neg_neg] at this

theorem amExp_add (x y : ArensMichaelEnv R) (h : Commute x y) :
    amExp (x + y) = amExp x * amExp y := by
  apply Units.ext; apply Subtype.ext; funext p
  show exp (x.val p + y.val p) = exp (x.val p) * exp (y.val p)
  have hc : Commute (x.val p) (y.val p) := congrArg (fun z : ArensMichaelEnv R => z.val p) h.eq
  exact expAdd hc

section univ
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def pOf (φ : R →ₐ[ℝ] A) : SubmultSeminorm R where
  toFun r := ‖φ r‖
  nonneg' _ := norm_nonneg _
  map_zero' := by simp
  add_le' x y := by rw [map_add]; exact norm_add_le _ _
  smul' c x := by rw [map_smul, norm_smul]
  mul_le' x y := by rw [map_mul]; exact norm_mul_le _ _

def psi (φ : R →ₐ[ℝ] A) : WithSeminorm R (pOf φ) →+* A where
  toFun w := φ w.val
  map_one' := φ.map_one
  map_mul' a b := φ.map_mul a.val b.val
  map_zero' := φ.map_zero
  map_add' a b := φ.map_add a.val b.val

theorem psiC (φ : R →ₐ[ℝ] A) : Continuous (psi φ) :=
  AddMonoidHomClass.continuous_of_bound (psi φ) 1 (fun w => by
    show ‖φ w.val‖ ≤ 1 * ‖φ w.val‖
    rw [one_mul])

noncomputable def hatOf (φ : R →ₐ[ℝ] A) : ArensMichaelEnv R →ₐ[ℝ] A where
  toFun x := Completion.extensionHom (psi φ) (psiC φ) (x.val (pOf φ))
  map_one' := map_one (Completion.extensionHom (psi φ) (psiC φ))
  map_mul' x y := map_mul (Completion.extensionHom (psi φ) (psiC φ)) (x.val _) (y.val _)
  map_zero' := map_zero (Completion.extensionHom (psi φ) (psiC φ))
  map_add' x y := map_add (Completion.extensionHom (psi φ) (psiC φ)) (x.val _) (y.val _)
  commutes' c := by
    show Completion.extensionHom (psi φ) (psiC φ) (algebraMap ℝ (BanachAlg R (pOf φ)) c) = _
    rw [Completion.algebraMap_def, Completion.extensionHom_coe]
    exact φ.commutes c

theorem hatOf_iota (φ : R →ₐ[ℝ] A) (r : R) : hatOf φ (amIota R r) = φ r :=
  Completion.extensionHom_coe (psi φ) (psiC φ) _

theorem hatOf_exp (φ : R →ₐ[ℝ] A) (x : ArensMichaelEnv R) :
    hatOf φ (amExp x : ArensMichaelEnv R) = exp (hatOf φ x) :=
  map_exp_of_mem_ball (𝕂 := ℝ) (Completion.extensionHom (psi φ) (psiC φ))
    Completion.continuous_extension (x.val (pOf φ))
    ((expSeries_radius_eq_top ℝ (BanachAlg R (pOf φ))).symm ▸ edist_lt_top _ _)

end univ

end am


section heis

abbrev UH := UniversalEnvelopingAlgebra ℝ HeisenbergLie

theorem hlext (a b : HeisenbergLie) (h1 : a.x = b.x) (h2 : a.y = b.y) (h3 : a.z = b.z) : a = b := by
  cases a; cases b; simp_all

theorem hl_add_x (a b : HeisenbergLie) : (a + b).x = a.x + b.x := rfl
theorem hl_add_y (a b : HeisenbergLie) : (a + b).y = a.y + b.y := rfl
theorem hl_add_z (a b : HeisenbergLie) : (a + b).z = a.z + b.z := rfl
theorem hl_smul_x (c : ℝ) (a : HeisenbergLie) : (c • a).x = c * a.x := rfl
theorem hl_smul_y (c : ℝ) (a : HeisenbergLie) : (c • a).y = c * a.y := rfl
theorem hl_smul_z (c : ℝ) (a : HeisenbergLie) : (c • a).z = c * a.z := rfl
theorem hl_lie_x (a b : HeisenbergLie) : (⁅a, b⁆).x = 0 := rfl
theorem hl_lie_y (a b : HeisenbergLie) : (⁅a, b⁆).y = 0 := rfl
theorem hl_lie_z (a b : HeisenbergLie) : (⁅a, b⁆).z = a.x * b.y - a.y * b.x := rfl
theorem hl_zero_x : (0 : HeisenbergLie).x = 0 := rfl
theorem hl_zero_y : (0 : HeisenbergLie).y = 0 := rfl
theorem hl_zero_z : (0 : HeisenbergLie).z = 0 := rfl

def vec (g : HeisenbergGroup) : HeisenbergLie := ⟨g.x, g.y, g.z⟩

theorem vec_mul (g h : HeisenbergGroup) :
    vec (g * h) = vec g + vec h + (1 / 2 : ℝ) • ⁅vec g, vec h⁆ := by
  apply hlext
  · show g.x + h.x = g.x + h.x + (1 / 2 : ℝ) * 0; ring
  · show g.y + h.y = g.y + h.y + (1 / 2 : ℝ) * 0; ring
  · show g.z + h.z + (1 / 2 : ℝ) * (g.x * h.y - g.y * h.x) =
      g.z + h.z + (1 / 2 : ℝ) * (g.x * h.y - g.y * h.x); rfl

theorem vec_one : vec 1 = 0 := hlext _ _ rfl rfl rfl

theorem lie_lie (a b c : HeisenbergLie) : ⁅a, ⁅b, c⁆⁆ = 0 :=
  hlext _ _ rfl rfl (by rw [hl_lie_z, hl_lie_x, hl_lie_y, hl_zero_z]; ring)

noncomputable def T (u : HeisenbergLie) : ArensMichaelEnv UH :=
  amIota UH (UniversalEnvelopingAlgebra.ι ℝ u)

theorem T_lie (a b : HeisenbergLie) : T ⁅a, b⁆ = T a * T b - T b * T a := by
  letI : LieRing UH := LieRing.ofAssociativeRing
  letI : LieAlgebra ℝ UH := LieAlgebra.ofAssociativeAlgebra
  have h := (UniversalEnvelopingAlgebra.ι ℝ (L := HeisenbergLie)).map_lie a b
  unfold T
  rw [h]
  show amIota UH (UniversalEnvelopingAlgebra.ι ℝ a * UniversalEnvelopingAlgebra.ι ℝ b -
    UniversalEnvelopingAlgebra.ι ℝ b * UniversalEnvelopingAlgebra.ι ℝ a) = _
  rw [map_sub, map_mul, map_mul]

theorem T_comm (a b : HeisenbergLie) : Commute (T a) (T a * T b - T b * T a) := by
  rw [← T_lie]
  have : T a * T ⁅a, b⁆ - T ⁅a, b⁆ * T a = 0 := by
    rw [← T_lie, lie_lie]; unfold T; rw [map_zero, map_zero]
  exact sub_eq_zero.mp this

theorem T_comm' (a b : HeisenbergLie) : Commute (T b) (T a * T b - T b * T a) := by
  have := T_comm b a
  rw [show T a * T b - T b * T a = -(T b * T a - T a * T b) by abel]
  exact this.neg_right

noncomputable def PhiH : HeisenbergGroup →* (ArensMichaelEnv UH)ˣ where
  toFun g := amExp (T (vec g))
  map_one' := by
    apply Units.ext; apply Subtype.ext; funext p
    show exp ((T (vec 1)).val p) = 1
    rw [vec_one]
    unfold T
    rw [map_zero, map_zero]
    exact exp_zero
  map_mul' g h := by
    apply Units.ext; apply Subtype.ext; funext p
    show exp ((T (vec (g * h))).val p) = exp ((T (vec g)).val p) * exp ((T (vec h)).val p)
    have key : T (vec (g * h)) = T (vec g) + T (vec h) +
        (1 / 2 : ℝ) • (T (vec g) * T (vec h) - T (vec h) * T (vec g)) := by
      rw [vec_mul, ← T_lie]
      unfold T
      rw [map_add, map_add, map_smul, map_add, map_add, map_smul]
    rw [key]
    have hX := congrArg (fun z : ArensMichaelEnv UH => z.val p) (T_comm (vec g) (vec h)).eq
    have hY := congrArg (fun z : ArensMichaelEnv UH => z.val p) (T_comm' (vec g) (vec h)).eq
    exact (bch _ _ hX hY).symm


def Mx (u : HeisenbergLie) : Matrix (Fin 3) (Fin 3) ℝ := !![0, u.x, u.z; 0, 0, u.y; 0, 0, 0]

noncomputable def rhoH : UH →ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  letI : LieRing (Matrix (Fin 3) (Fin 3) ℝ) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) := LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift ℝ
    { toFun := Mx
      map_add' := fun u v => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Mx, hl_add_x, hl_add_y, hl_add_z]
      map_smul' := fun c u => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Mx, hl_smul_x, hl_smul_y, hl_smul_z]
      map_lie' := fun {u v} => by
        show Mx ⁅u, v⁆ = Mx u * Mx v - Mx v * Mx u
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Mx, hl_lie_x, hl_lie_y, hl_lie_z, Matrix.mul_apply, Fin.sum_univ_three] <;> ring }

theorem rho_iota (u : HeisenbergLie) : rhoH (UniversalEnvelopingAlgebra.ι ℝ u) = Mx u := by
  letI : LieRing (Matrix (Fin 3) (Fin 3) ℝ) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) := LieAlgebra.ofAssociativeAlgebra
  exact UniversalEnvelopingAlgebra.lift_ι_apply ℝ _ u

theorem Mx3 (u : HeisenbergLie) : Mx u ^ 3 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Mx, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

theorem inj_both : Function.Injective T ∧ Function.Injective PhiH := by
  letI i1 : NormedRing (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.linftyOpNormedRing
  letI i2 : NormedAlgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.linftyOpNormedAlgebra
  have hT : ∀ u, hatOf rhoH (T u) = Mx u := fun u => (hatOf_iota rhoH _).trans (rho_iota u)
  refine ⟨fun u v h => ?_, fun g h hgh => ?_⟩
  · have e := congrArg (hatOf rhoH) h
    rw [hT, hT] at e
    have e1 := congrFun (congrFun e 0) 1
    have e2 := congrFun (congrFun e 1) 2
    have e3 := congrFun (congrFun e 0) 2
    simp [Mx] at e1 e2 e3
    exact hlext _ _ e1 e2 e3
  · have e := congrArg (fun w : (ArensMichaelEnv UH)ˣ => hatOf rhoH (w : ArensMichaelEnv UH)) hgh
    change hatOf rhoH (amExp (T (vec g)) : ArensMichaelEnv UH) =
      hatOf rhoH (amExp (T (vec h)) : ArensMichaelEnv UH) at e
    rw [hatOf_exp, hatOf_exp, hT, hT, exp_nil3 _ (Mx3 _), exp_nil3 _ (Mx3 _)] at e
    have e1 := congrFun (congrFun e 0) 1
    have e2 := congrFun (congrFun e 1) 2
    have e3 := congrFun (congrFun e 0) 2
    simp [Mx, vec, sq, Matrix.mul_apply, Fin.sum_univ_three] at e1 e2 e3
    rw [e1, e2] at e3
    have e3' : g.z = h.z := by linarith
    rcases g with ⟨gx, gy, gz⟩
    rcases h with ⟨hx, hy, hz⟩
    simp_all

end heis

end OMA.S_mo_514092.X303

open OMA.S_mo_514092 OMA.S_mo_514092.X303 in
theorem OMA.solution : type_of% @OMA.S_mo_514092.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _
    exact ⟨amRing, amAlg, amIota R, amExp, fun r p => rfl, fun x p => rfl, amExp_add,
      fun A _ _ _ φ => ⟨hatOf φ, hatOf_iota φ, hatOf_exp φ⟩⟩
  · exact ⟨amRing, amAlg, amIota UH, PhiH, inj_both.1, inj_both.2, fun g p => rfl⟩
  · intro A _ _ _
    refine ⟨fun H E F h1 h2 h3 => ?_, fun hA X Y => ww hA X Y⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖H‖
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (norm_nonneg _) hn
    refine ⟨n, by exact_mod_cast hn0, sl2_nil H E 2 h1 n ?_, sl2_nil H F (-2) h2 n ?_⟩
    · rw [abs_two]; linarith
    · rw [abs_neg, abs_two]; linarith
