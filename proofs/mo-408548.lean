import OMAStatements.S_mo_408548
import Mathlib
open OMA.S_mo_408548 MeasureTheory Real CliffordAlgebra Equiv
namespace Hopf
noncomputable section

def D {n : ℕ} (u : Fin n → ℝ) := 1 + ∑ i, u i ^ 2
lemma dp {n : ℕ} (u : Fin n → ℝ) : 0 < D u := by unfold D; positivity

def K {n : ℕ} (t : ℝ) (u : Fin n → ℝ) :=
  t ^ ((n : ℝ) - 1) * exp (-(D u * t))

lemma gauss (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ u : Fin n → ℝ, K t u) =
    π ^ ((n : ℝ)/2) * (t ^ ((n : ℝ)/2 - 1) * exp (-(1*t))) := by
  have e : K (n := n) t = fun u =>
      (t ^ ((n : ℝ)-1) * exp (-t)) * ∏ i, exp (-t * u i ^ 2) := by
    funext u
    rw [K, mul_assoc, ← Real.exp_sum, ← exp_add, ← Finset.mul_sum, D]
    ring_nf
  rw [e, integral_const_mul, integral_fintype_prod_volume_eq_pow
    (fun x : ℝ => exp (-t * x^2)), integral_gaussian, Fintype.card_fin,
    Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
    one_div, show (2:ℝ)⁻¹ * n = n / 2 by ring, Real.div_rpow pi_pos.le ht.le,
    show (n:ℝ)-1 = (n/2-1)+n/2 by ring, Real.rpow_add ht]
  field_simp

lemma mass (n : ℕ) (hn : 1 ≤ n) :
    (∫ u : Fin n → ℝ, (1 / D u)^n * Gamma n) =
    π ^ ((n : ℝ)/2) * Gamma ((n : ℝ)/2) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh : 0 < (n : ℝ)/2 := by positivity
  have ev : (∫ t in Set.Ioi (0:ℝ), ∫ u : Fin n → ℝ, K t u) =
      π ^ ((n : ℝ)/2) * Gamma ((n : ℝ)/2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => gauss n ht),
      integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hh one_pos]
    simp
  rw [← ev]
  have hi : Integrable (Function.uncurry (K (n := n)))
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
    apply (integrable_prod_iff (by unfold Function.uncurry K D; fun_prop)).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      apply Integrable.of_integral_ne_zero
      change (∫ u : Fin n → ℝ, K t u) ≠ 0
      rw [gauss n ht]
      change 0 < t at ht
      positivity
    · apply Integrable.of_integral_ne_zero
      refine ne_of_eq_of_ne (integral_congr_ae ?_) (ne_of_eq_of_ne ev ?_)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        change 0 < t at ht
        apply integral_congr_ae
        filter_upwards with u
        exact Real.norm_of_nonneg (by change 0 ≤ K t u; unfold K; positivity)
      · exact (mul_pos (by positivity) (Gamma_pos_of_pos hh)).ne'
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with u
  simp only [K, integral_rpow_mul_exp_neg_mul_Ioi hp (dp u), Real.rpow_natCast]

lemma area (n : ℕ) (hn : 1 ≤ n) :
    (∫ u : Fin n → ℝ, (2 / D u)^n / sphereSurfaceArea n) = 1 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh : 0 < (n : ℝ)/2 := by positivity
  have g := Gamma_mul_Gamma_add_half_of_pos hh
  rw [show 2*((n:ℝ)/2) = n by ring, Real.rpow_sub (by norm_num : (0:ℝ)<2),
    Real.rpow_one, Real.rpow_natCast] at g
  have m := mass n hn
  rw [integral_mul_const] at m
  have a : (0:ℝ) < Gamma n := Gamma_pos_of_pos hp
  have b := Gamma_pos_of_pos (show 0 < (n:ℝ)/2+1/2 by positivity)
  have c := Gamma_pos_of_pos hh
  simp_rw [show ∀ x : ℝ, 2 / x = 2 * (1 / x) from fun x => by ring, mul_pow]
  rw [integral_div, integral_const_mul, sphereSurfaceArea, add_div,
    Real.rpow_add pi_pos, ← Real.sqrt_eq_rpow, (eq_div_iff a.ne').mpr m]
  rw [div_eq_iff (by positivity), one_mul]
  field_simp
  field_simp at g
  nlinarith

lemma coord {n m : ℕ} {f : (Fin n → ℝ) → Fin m → ℝ} {u : Fin n → ℝ}
    (h : DifferentiableAt ℝ f u) (i : Fin m) (v : Fin n → ℝ) :
    fderiv ℝ f u v i = fderiv ℝ (fun x => f x i) u v := by
  rw [(hasFDerivAt_pi'.mp h.hasFDerivAt i).fderiv]
  rfl

set_option maxHeartbeats 1000000 in
lemma jac {n : ℕ} (u : Fin n → ℝ) :
    sphereVolPullback n (stereoParam n) u = (2 / D u)^n := by
  let w : Fin (n+1) → ℝ := Fin.cons 1 u
  let d : Fin (n+1) → ℝ := Fin.cons (-1) (fun _ => 2 / D u)
  let r := fun j => -(2 / D u) * w j
  have hd := (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun (i : Fin n) _ => (hasFDerivAt_apply (𝕜 := ℝ) i u).pow 2)).const_add (1:ℝ)
  have hn := (dp u).ne'
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt u hd
  have h0 := ((hasFDerivAt_const (2:ℝ) u).sub hd).mul hi
  have hs := fun j : Fin n => ((hasFDerivAt_apply (𝕜 := ℝ) j u).const_mul 2).mul hi
  have e0 : (fun x => stereoParam n x 0) = fun x => (2 - D x) * (D x)⁻¹ := by
    funext x
    simp [stereoParam, D, div_eq_mul_inv]
    ring_nf
    simp
  have es (j : Fin n) : (fun x => stereoParam n x j.succ) =
      fun x => (2 * x j) * (D x)⁻¹ := by
    funext x
    simp [stereoParam, D, div_eq_mul_inv]
  have hf : DifferentiableAt ℝ (stereoParam n) u := by
    apply differentiableAt_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => rw [e0]; exact h0.differentiableAt
    | succ j => rw [es]; exact (hs j).differentiableAt
  have he : Matrix.of (Fin.cons (stereoParam n u) (fun k : Fin n =>
        fderiv ℝ (stereoParam n) u (Pi.single k 1)) ) =
      Matrix.diagonal d * (1 + Matrix.replicateCol Unit w * Matrix.replicateRow Unit r) := by
    ext i j
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases <;> simp [show ∀ i : Fin n, (0 : Fin (n+1)) ≠ i.succ from fun i => (Fin.succ_ne_zero i).symm, stereoParam, d, w, r, D, Matrix.replicateCol, Matrix.replicateRow]
      all_goals unfold D at hn; field_simp <;> ring
    | succ i =>
      rw [Fin.cons_succ, coord hf]
      cases j using Fin.cases
      case' zero => rw [e0]; erw [h0.fderiv]
      case' succ j => rw [es]; erw [(hs j).fderiv]
      all_goals
        simp [d, w, r, Matrix.replicateCol, Matrix.replicateRow,
          Pi.single_apply, D, eq_comm]
        unfold D at hn
        try split_ifs
        all_goals skip <;> field_simp <;> ring
  refine (congrArg Matrix.det he).trans ?_
  rw [ Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hr : r ⬝ᵥ w = -2 := by
    simp only [dotProduct, r, mul_assoc, ← Finset.mul_sum, ← pow_two]
    rw [Fin.sum_univ_succ]
    simp [w]
    change 2 / D u * D u = 2
    field_simp
  rw [hr, Fin.prod_univ_succ]
  simp [d]
  ring

lemma circle (a : ℝ) (p : Fin 1 → ℝ) :
    sphereVolPullback 1 (fun u => ![cos (a * u 0), sin (a * u 0)]) p = a := by
  let f : (Fin 1 → ℝ) → Fin 2 → ℝ := fun u => ![cos (a * u 0), sin (a * u 0)]
  have h := (hasFDerivAt_apply (𝕜 := ℝ) 0 p).const_mul a
  have hc := (Real.hasDerivAt_cos _).comp_hasFDerivAt p h
  have hs := (Real.hasDerivAt_sin _).comp_hasFDerivAt p h
  have hf : DifferentiableAt ℝ f p := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact hc.differentiableAt
    · exact hs.differentiableAt
  have e0 : fderiv ℝ f p (Pi.single 0 1) 0 = -sin (a * p 0) * a := by
    rw [coord hf]
    change fderiv ℝ (Real.cos ∘ fun u : Fin 1 → ℝ => a * u 0) p _ = _
    rw [hc.fderiv]
    simp
  have e1 : fderiv ℝ f p (Pi.single 0 1) 1 = cos (a * p 0) * a := by
    rw [coord hf]
    change fderiv ℝ (Real.sin ∘ fun u : Fin 1 → ℝ => a * u 0) p _ = _
    rw [hs.fderiv]
    simp
  change sphereVolPullback 1 f p = _
  refine (Matrix.det_fin_two (Matrix.of (Fin.cons (f p) (fun k : Fin 1 => fderiv ℝ f p (Pi.single k 1))))).trans ?_
  simp [Fin.cons_one, e0, e1]
  simp [f]
  nlinarith [congrArg (fun x => x * a) (Real.sin_sq_add_cos_sq (a * p 0))]

variable {m : ℕ}
def ins (p : Fin (m+1) × Perm (Fin m)) : Perm (Fin (m+1)) :=
  Perm.decomposeFin.symm (0,p.2) * p.1.cycleRange

lemma insAt (p : Fin (m+1) × Perm (Fin m)) : ins p p.1 = 0 := by
  simp [ins, Fin.cycleRange_self]

def splitPerm (m : ℕ) : Fin (m+1) × Perm (Fin m) ≃ Perm (Fin (m+1)) :=
  Equiv.ofBijective ins ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    have e : i = j := (ins (i,s)).injective ((insAt _).trans (by rw [h]; exact (insAt _).symm))
    subst j
    have := Perm.decomposeFin.symm.injective (mul_right_cancel (show
        Perm.decomposeFin.symm (0,s) * i.cycleRange =
        Perm.decomposeFin.symm (0,t) * i.cycleRange from h))
    simpa using this, Fintype.card_congr Perm.decomposeFin.symm⟩)

variable {A : Type} [Ring A] [Algebra ℝ A]
def P (v : Fin m → A) := (List.ofFn v).prod

omit [Algebra ℝ A] in
lemma pc (x : A) (v : Fin m → A) : P (Fin.cons x v) = x * P v := by
  simp [P, List.ofFn_succ]

lemma insertP (x : A) (v : Fin m → A) (h : ∀ i, v i * x = -(x * v i))
    (i : Fin (m+1)) :
    P (i.insertNth x v) = ((-1:ℝ)^i.val) • (x * P v) := by
  induction m with
  | zero =>
    have : i = 0 := by omega
    simp [this, Fin.insertNth_zero', pc]
  | succ m ih =>
    cases i using Fin.cases with
    | zero => simp [Fin.insertNth_zero', pc]
    | succ i =>
      have e : v = Fin.cons (v 0) (v ∘ Fin.succ) := by
        funext j
        cases j using Fin.cases <;> simp
      rw [e, Fin.insertNth_succ_cons, pc, ih (v ∘ Fin.succ) (fun j => h j.succ), pc,
        mul_smul_comm, ← mul_assoc, h, neg_mul, mul_assoc, Fin.val_succ, pow_succ]
      simp

lemma insP (x : A) (v : Fin m → A) (h : ∀ i, v i * x = -(x * v i))
    (i : Fin (m+1)) (s : Perm (Fin m)) :
    (↑(Perm.sign (ins (i,s))) : ℝ) • P (Fin.cons x v ∘ ins (i,s)) =
    x * ((↑(Perm.sign s) : ℝ) • P (v ∘ s)) := by
  have e : Fin.cons x v ∘ ins (i,s) = i.insertNth x (v ∘ s) := by
    funext j
    obtain ⟨k,rfl⟩ := i.cycleRange.symm.surjective j
    rw [Fin.insertNth_apply_cycleRange_symm]
    cases k using Fin.cases <;> simp [ins, Perm.decomposeFin_symm_apply_succ]
  rw [e, insertP x (v ∘ s) (fun j => h (s j)), smul_smul, mul_smul_comm]
  simp only [ins, map_mul, Perm.decomposeFin.symm_sign,
    Fin.sign_cycleRange, Units.val_mul, Units.val_pow_eq_pow_val, Int.cast_mul, Int.cast_pow]
  simp [mul_assoc, ← mul_pow]

def S (v : Fin m → A) := ∑ s : Perm (Fin m), (↑(Perm.sign s) : ℝ) • P (v ∘ s)

lemma sc (x : A) (v : Fin m → A) (h : ∀ i, v i * x = -(x * v i)) :
    S (Fin.cons x v) = ((m+1 : ℕ) : ℝ) • (x * S v) := by
  unfold S
  rw [← (splitPerm m).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  change (∑ i, ∑ s, (↑(Perm.sign (ins (i,s))) : ℝ) • P (Fin.cons x v ∘ ins (i,s))) = _
  simp_rw [insP x v h]
  simp [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]

lemma sp (v : Fin m → A) (h : ∀ i j, i ≠ j → v i * v j = -(v j * v i)) :
    S v = (m.factorial : ℝ) • P v := by
  induction m with
  | zero =>
    simp [S, P, List.ofFn_zero]
  | succ m ih =>
    have e : v = Fin.cons (v 0) (v ∘ Fin.succ) := by
      funext j
      cases j using Fin.cases <;> simp
    rw [e, sc _ (v ∘ Fin.succ) (fun j => h j.succ 0 (Fin.succ_ne_zero _)), pc,
      ih (v ∘ Fin.succ) (fun i j ne => h i.succ j.succ (by simpa using ne)), mul_smul_comm, smul_smul,
      Nat.factorial_succ, Nat.cast_mul]

lemma topS (L : (Fin m → ℝ) →ₗ[ℝ] A) (v : Fin m → Fin m → ℝ) :
    S (L ∘ v) = Matrix.det v • S (L ∘ Pi.basisFun ℝ (Fin m)) := by
  let F := MultilinearMap.alternatization
    ((MultilinearMap.mkPiAlgebraFin ℝ m A).compLinearMap fun _ => L)
  have he (u : Fin m → Fin m → ℝ) : F u = S (L ∘ u) := by
    unfold F S
    rw [MultilinearMap.alternatization_apply]
    apply Finset.sum_congr rfl
    intro s _
    rw [Units.smul_def, Int.cast_smul_eq_zsmul ℝ]
    rfl
  let b := Pi.basisFun ℝ (Fin m)
  let G := (LinearMap.id (R := ℝ) (M := ℝ) |>.smulRight (F b)).compAlternatingMap b.det
  have eq : F = G := by
    apply b.ext_alternating
    intro i hi
    let s := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change F (b ∘ s) = G (b ∘ s)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    simp [G, Module.Basis.det_self]
  rw [← he, ← he]
  refine (congrArg (fun H => H v) eq).trans ?_
  simp [G, b, Pi.basisFun_det, Matrix.det]

omit [Algebra ℝ A] in
lemma foldP (v : Fin m → A) :
    (List.finRange m).foldl (fun a i => a * v i) 1 = P v := by
  rw [P, List.ofFn_eq_map, List.prod_eq_foldl, List.foldl_map]

variable {n : ℕ}
abbrev L (n : ℕ) := ι (negNormSq n)
lemma qval (x : Fin (n+1) → ℝ) : negNormSq n x = -(∑ i, x i ^ 2) := by
  simp [negNormSq, QuadraticMap.weightedSumSquares_apply, sq]

lemma unitSq (x : Fin (n+1) → ℝ) (h : ∑ i, x i ^ 2 = 1) :
    L n x * L n x = -1 := by
  rw [L, ι_sq_scalar, qval, h, map_neg, map_one]

lemma anti (x y : Fin (n+1) → ℝ) (h : ∑ i, x i * y i = 0) :
    L n x * L n y = -(L n y * L n x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [L, ι_mul_ι_add_swap, QuadraticMap.polar, qval, qval, qval]
  simp only [Pi.add_apply, add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, h]
  ring_nf
  simp

lemma tangent (f : (Fin n → ℝ) → Fin (n+1) → ℝ) (p : Fin n → ℝ)
    (hf : ∀ q, ∑ i, f q i ^ 2 = 1) (hd : DifferentiableAt ℝ f p) (v : Fin n → ℝ) :
    ∑ i, fderiv ℝ f p v i * f p i = 0 := by
  have H := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hasFDerivAt_pi'.mp hd.hasFDerivAt i).pow 2)
  rw [show (fun q => ∑ i, f q i ^ 2) = fun _ => 1 from funext hf] at H
  have e := DFunLike.congr_fun (H.unique (hasFDerivAt_const _ _)) v
  simp [mul_assoc, ← Finset.mul_sum] at e
  simpa [mul_comm] using e

lemma omegaUnit (n : ℕ) : IsUnit (cliffordPseudoscalar n) := by
  unfold cliffordPseudoscalar
  rw [foldP (fun i => L n (Pi.single i 1)), P]
  apply List.prod_isUnit
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  have e := unitSq (n := n) (Pi.single i 1) (by simp [Pi.single_apply])
  exact ⟨⟨_, -L n (Pi.single i 1), by rw [mul_neg, e, neg_neg],
    by rw [neg_mul, e, neg_neg]⟩, rfl⟩

lemma frame (x : Fin (n+1) → ℝ) (v : Fin n → Fin (n+1) → ℝ)
    (h : ∀ i, ∑ j, v i j * x j = 0) :
    L n x * S (L n ∘ v) =
    (n.factorial : ℝ) • (Matrix.det (Fin.cons x v) • cliffordPseudoscalar n) := by
  let b := Pi.basisFun ℝ (Fin (n+1))
  have hb : S (L n ∘ b) = ((n+1).factorial : ℝ) • cliffordPseudoscalar n := by
    rw [sp]
    · unfold cliffordPseudoscalar
      rw [foldP (fun i => L n (Pi.single i 1))]
      simp [b, Function.comp_def, Pi.basisFun_apply]
    · intro i j hij
      apply anti
      simp [b, Pi.basisFun_apply, Pi.single_apply, hij, Ne.symm hij]
  have e := topS (L n) (Fin.cons x v)
  have ec : L n ∘ Fin.cons x v = Fin.cons (L n x) (L n ∘ v) := by
    funext j
    cases j using Fin.cases <;> simp
  rw [ec, sc _ (L n ∘ v) (fun i => anti _ _ (h i)), hb, Nat.factorial_succ,
    Nat.cast_mul, mul_smul, smul_comm] at e
  rw [smul_comm]
  exact smul_right_injective _ (by positivity : ((n+1:ℕ):ℝ) ≠ 0) e

lemma point (f : (Fin n → ℝ) → Fin (n+1) → ℝ) (p : Fin n → ℝ)
    (hf : ∀ q, ∑ i, f q i ^ 2 = 1) (hd : DifferentiableAt ℝ f p)
    (z : CliffordAlgebra (negNormSq n)) (hz : z * cliffordPseudoscalar n = 1) :
    (-(1 / (n.factorial : ℝ))) • (z * cliffordHopfForm n f p) =
      algebraMap ℝ _ (sphereVolPullback n f p) := by
  let v := fun i : Fin n => fderiv ℝ f p (Pi.single i 1)
  have e : cliffordHopfForm n f p = -(L n (f p) * S (L n ∘ v)) := by
    rw [cliffordHopfForm, neg_mul, S]
    congr 2
    apply Finset.sum_congr rfl
    intro s _
    rw [← foldP]
    rfl
  rw [e, frame _ v (fun i => tangent f p hf hd _), mul_neg, mul_smul_comm,
    mul_smul_comm, hz, neg_smul, smul_neg, neg_neg, smul_smul,
    one_div, inv_mul_cancel₀ (by positivity), one_smul, Algebra.algebraMap_eq_smul_one]
  rfl

end
end Hopf

open Hopf

theorem OMA.solution : type_of% @OMA.S_mo_408548.main := by
  constructor
  · intro n hn
    obtain ⟨w, hw⟩ := omegaUnit n
    have hl : ↑(w⁻¹) * cliffordPseudoscalar n = (1 : CliffordAlgebra (negNormSq n)) := by
      rw [← hw, Units.inv_mul]
    refine ⟨↑(w⁻¹), hl, by rw [← hw, Units.mul_inv], ?_, ?_⟩
    · intro f p hf hd
      have e := unitSq (f p) (hf p)
      exact ⟨by rw [neg_mul, e, neg_neg], by rw [mul_neg, e, neg_neg], point f p hf hd _ hl⟩
    · simp_rw [jac]
      exact area n hn
  · intro k
    simp_rw [circle]
    rw [intervalIntegral.integral_const]
    simp
