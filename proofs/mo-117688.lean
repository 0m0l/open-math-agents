import OMAStatements.S_mo_117688
import Mathlib

namespace OMA.S_mo_117688.Proof

open Complex
open scoped BigOperators

variable {V : Type} [AddCommGroup V] [Module ℝ V]

private lemma czero (a : ℂ) : cSmul a (0 : V × V) = 0 := by
  simp [cSmul]

private lemma scalar_zero (z : V × V) : cSmul 0 z = 0 := by
  simp [cSmul]

private lemma scalar_one (z : V × V) : cSmul 1 z = z := by
  simp [cSmul]

private lemma scalar_real (a : ℝ) (z : V × V) :
    cSmul (a : ℂ) z = a • z := by
  apply Prod.ext <;> simp [cSmul]

private lemma scalar_mul (a b : ℂ) (z : V × V) :
    cSmul a (cSmul b z) = cSmul (a * b) z := by
  apply Prod.ext <;>
    simp only [cSmul, Complex.mul_re, Complex.mul_im] <;> module

private lemma scalar_add (a : ℂ) (z w : V × V) :
    cSmul a (z + w) = cSmul a z + cSmul a w := by
  apply Prod.ext <;>
    simp only [cSmul, Prod.fst_add, Prod.snd_add] <;> module

private lemma conj_scalar (a : ℂ) (z : V × V) :
    cConj (cSmul a z) = cSmul (starRingEnd ℂ a) (cConj z) := by
  apply Prod.ext
  all_goals simp [cConj, cSmul, sub_eq_add_neg]
  all_goals abel

omit [Module ℝ V] in
private lemma sum_prod {ι : Type} [Fintype ι] (f : ι → V × V) :
    (∑ i, f i) = (∑ i, (f i).1, ∑ i, (f i).2) := by
  exact Prod.ext (map_sum (AddMonoidHom.fst V V) f _) (map_sum (AddMonoidHom.snd V V) f _)

omit [Module ℝ V] in
private lemma csum_eq {m : ℕ} (f : Fin m → V × V) : cSum f = ∑ i, f i :=
  (sum_prod f).symm

private lemma map_add_sum {A B ι : Type*} [AddCommGroup A] [AddCommMonoid B] [Fintype ι]
    (f : A → B) (h0 : f 0 = 0) (ha : ∀ a b, f (a + b) = f a + f b)
    (g : ι → A) : f (∑ i, g i) = ∑ i, f (g i) :=
  map_sum ({ toFun := f, map_zero' := h0, map_add' := ha } : A →+ B) g _

private def flip {n : ℕ} : Equiv.Perm (Fin (n + 1)) where
  toFun p := ⟨n - p.val, by omega⟩
  invFun p := ⟨n - p.val, by omega⟩
  left_inv p := by apply Fin.ext; simp; omega
  right_inv p := by apply Fin.ext; simp; omega

private lemma flip_val {n : ℕ} (p : Fin (n + 1)) : (flip p).val = n - p.val := rfl

variable {n : ℕ} (H : HodgeStructure n V)

private def act (a : Fin (n + 1) → ℂ) (z : V × V) : V × V :=
  ∑ p, cSmul (a p) (H.proj p z)

private lemma pzero (p : Fin (n + 1)) : H.proj p 0 = 0 := by
  simpa only [scalar_zero] using H.proj_smul p 0 (0 : V × V)

private lemma act_add (a : Fin (n + 1) → ℂ) (z w : V × V) :
    act H a (z + w) = act H a z + act H a w := by
  simp only [act, ← Finset.sum_add_distrib, show z + w = cAdd z w from rfl, H.proj_add]
  apply Finset.sum_congr rfl
  intro p _
  exact scalar_add _ _ _

private lemma act_smul (a : Fin (n + 1) → ℂ) (b : ℂ) (z : V × V) :
    act H a (cSmul b z) = cSmul b (act H a z) := by
  simp only [act, map_add_sum (cSmul b (V := V)) (czero b) (scalar_add b), H.proj_smul, scalar_mul]
  exact Finset.sum_congr rfl fun p _ => by rw [mul_comm (a p)]

private lemma act_scale (a : Fin (n + 1) → ℂ) (b : ℂ) (z : V × V) :
    act H (fun p => b * a p) z = cSmul b (act H a z) := by
  simp only [act, map_add_sum (cSmul b (V := V)) (czero b) (scalar_add b), scalar_mul]

private lemma proj_act (a : Fin (n + 1) → ℂ) (p : Fin (n + 1)) (z : V × V) :
    H.proj p (act H a z) = cSmul (a p) (H.proj p z) := by
  unfold act
  rw [map_add_sum (H.proj p) (pzero H p) (H.proj_add p)]
  simp only [H.proj_smul]
  rw [Finset.sum_eq_single p]
  · rw [H.proj_idem]
  · intro j _ hj
    rw [H.proj_orth _ _ _ (Ne.symm hj)]
    exact czero _
  · simp

private lemma act_eigen (a : Fin (n + 1) → ℂ) (p : Fin (n + 1)) (z : V × V)
    (h : H.proj p z = z) : act H a z = cSmul (a p) z := by
  unfold act
  rw [Finset.sum_eq_single p, h]
  · intro j _ hj
    have hz : H.proj j z = 0 := by
      rw [← h]
      exact H.proj_orth j p z hj
    rw [hz, czero]
  · simp

private lemma act_comp (a b : Fin (n + 1) → ℂ) (z : V × V) :
    act H a (act H b z) = act H (fun p => a p * b p) z := by
  change (∑ p, cSmul (a p) (H.proj p (act H b z))) = _
  simp only [proj_act, scalar_mul]
  rfl

private lemma act_one (z : V × V) : act H (fun _ => 1) z = z := by
  simpa only [act, scalar_one, csum_eq] using H.proj_sum z

private lemma act_conj (a : Fin (n + 1) → ℂ)
    (ha : ∀ p, starRingEnd ℂ (a p) = a (flip p)) (z : V × V) :
    cConj (act H a z) = act H a (cConj z) := by
  have hadd (x y : V × V) : cConj (x + y) = cConj x + cConj y := by
    exact Prod.ext rfl (neg_add _ _)
  unfold act
  rw [map_add_sum cConj (by simp [cConj]) hadd]
  simp only [conj_scalar, ha, H.proj_conj]
  exact Equiv.sum_comp flip (fun p => cSmul (a p) (H.proj p (cConj z)))

private lemma root_cases {r : ℂ} (hr : r ^ 2 = -1) : r = I ∨ r = -I := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [hr, Complex.I_sq]

private lemma root_conj {r : ℂ} (hr : r ^ 2 = -1) : starRingEnd ℂ r = -r := by
  rcases root_cases hr with rfl | rfl <;> simp

private lemma root_inv {r : ℂ} (hr : r ^ 2 = -1) : r⁻¹ = -r := by
  apply inv_eq_of_mul_eq_one_right
  calc
    r * -r = -(r ^ 2) := by ring
    _ = 1 := by rw [hr]; simp

private def weight (n : ℕ) (r : ℂ) (p : Fin (n + 1)) :=
  r ^ p.val * (-r) ^ (n - p.val)

private lemma weight_conj {r : ℂ} (hr : r ^ 2 = -1) (p : Fin (n + 1)) :
    starRingEnd ℂ (weight n r p) = weight n r (flip p) := by
  have hs : n - (n - p.val) = p.val := by omega
  simp only [weight, map_mul, map_pow, map_neg, root_conj hr, neg_neg, flip_val, hs, mul_comm]

private lemma weight_neg (r : ℂ) (p : Fin (n + 1)) :
    weight n (-r) p = (-1 : ℂ) ^ n * weight n r p := by
  have hp : p.val + (n - p.val) = n := by omega
  have hs : (-1 : ℂ) ^ n = (-1 : ℂ) ^ p.val * (-1 : ℂ) ^ (n - p.val) := by
    conv_lhs => rw [← hp, pow_add]
  have hm : (-1 : ℂ) ^ (n - p.val) * (-1 : ℂ) ^ (n - p.val) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hs]
  simp only [weight, neg_neg, neg_pow r]
  calc
    _ = _ := by
      conv_rhs => rw [show
        ((-1 : ℂ) ^ p.val * (-1 : ℂ) ^ (n - p.val)) *
          (r ^ p.val * ((-1 : ℂ) ^ (n - p.val) * r ^ (n - p.val))) =
        ((-1 : ℂ) ^ (n - p.val) * (-1 : ℂ) ^ (n - p.val)) *
          (((-1 : ℂ) ^ p.val * r ^ p.val) * r ^ (n - p.val)) by ring, hm, one_mul]

private lemma weight_pair {r : ℂ} (hr : r ^ 2 = -1) (p : Fin (n + 1)) :
    weight n r p * weight n r (flip p) = 1 := by
  have hs : n - (n - p.val) = p.val := by omega
  simp only [weight, flip_val, hs]
  calc
    _ = (r * -r) ^ p.val * (r * -r) ^ (n - p.val) := by rw [mul_pow, mul_pow]; ring
    _ = 1 := by rw [show r * -r = 1 by rw [mul_neg, ← pow_two, hr, neg_neg]]; simp

private lemma del_eq {r : ℂ} (hr : r ^ 2 = -1) (z : V × V) :
    deligneAction H r z = act H (weight n r) z := by
  simp [deligneAction, csum_eq, act, weight, root_conj hr]

private lemma cor_eq {r : ℂ} (hr : r ^ 2 = -1) (z : V × V) :
    corvallisAction H r z = act H (weight n (-r)) z := by
  simp [corvallisAction, csum_eq, act, weight, root_conj hr, root_inv hr]

private lemma act_real {r : ℂ} (hr : r ^ 2 = -1) (x : V) :
    act H (weight n r) (x, 0) = (weilOp H r x, 0) := by
  have h := act_conj H (weight n r) (weight_conj hr) (x, 0)
  rw [show cConj (x, (0 : V)) = (x, 0) by simp [cConj]] at h
  have hs := congrArg Prod.snd h
  change -(act H (weight n r) (x, 0)).2 = (act H (weight n r) (x, 0)).2 at hs
  have hz : (act H (weight n r) (x, 0)).2 = 0 := by
    have hh : (2 : ℝ) • (act H (weight n r) (x, 0)).2 = 0 := by
      rw [two_smul, ← neg_eq_iff_add_eq_zero]
      exact hs
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  exact Prod.ext (by rw [weilOp, del_eq H hr]) hz

private lemma act_components {r : ℂ} (hr : r ^ 2 = -1) (z : V × V) :
    act H (weight n r) z = (weilOp H r z.1, weilOp H r z.2) := by
  have hz : z = (z.1, 0) + cSmul I (z.2, 0) := by simp [cSmul, Prod.mk_add_mk]
  conv_lhs => rw [hz]
  rw [act_add, act_smul, act_real H hr, act_real H hr]
  simp [cSmul, Prod.mk_add_mk]

private lemma neg_root {r : ℂ} (hr : r ^ 2 = -1) : (-r) ^ 2 = -1 := by
  simpa only [neg_sq] using hr

private lemma cast_sign (n : ℕ) : (((-1 : ℝ) ^ n : ℝ) : ℂ) = (-1 : ℂ) ^ n := by
  push_cast
  norm_num

private lemma sign_square (n : ℕ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

private lemma weil_neg {r : ℂ} (hr : r ^ 2 = -1) (x : V) :
    weilOp H (-r) x = (-1 : ℝ) ^ n • weilOp H r x := by
  unfold weilOp
  rw [del_eq H (neg_root hr), del_eq H hr]
  rw [show weight n (-r) = (fun p => (-1 : ℂ) ^ n * weight n r p) from funext (weight_neg r),
    act_scale, ← cast_sign, scalar_real]
  rfl

private lemma cor_neg {r : ℂ} (hr : r ^ 2 = -1) (x : V) :
    corvallisWeilOp H r x = weilOp H (-r) x := by
  simp only [corvallisWeilOp, weilOp, cor_eq H hr, del_eq H (neg_root hr)]

private lemma weil_inverse {r : ℂ} (hr : r ^ 2 = -1) (x : V) :
    weilOp H (-r) (weilOp H r x) = x := by
  have hw (p : Fin (n + 1)) : weight n (-r) p = weight n r (flip p) := by
    have hs : n - (n - p.val) = p.val := by omega
    simp [weight, flip_val, hs, mul_comm]
  have h : act H (weight n (-r)) (act H (weight n r) (x, 0)) = (x, 0) := by
    rw [act_comp]
    convert act_one H (x, 0) using 2
    funext p
    rw [hw, mul_comm, weight_pair hr]
  rw [act_real H hr, act_real H (neg_root hr)] at h
  exact congrArg Prod.fst h


section Bilinear

variable {H} {π : ℝ} {ψ : V → V → ℂ} (h : IsHodgeBilin n π H ψ)
include h

private def leftHom (y : V) : V →+ ℂ where
  toFun x := ψ x y
  map_zero' := by simpa using h.smul_left 0 y y
  map_add' x x' := h.add_left x x' y

private def rightHom (x : V) : V →+ ℂ where
  toFun y := ψ x y
  map_zero' := by simpa using h.smul_right 0 x x
  map_add' y y' := h.add_right x y y'

private lemma left_zero (y : V) : ψ 0 y = 0 := (leftHom h y).map_zero
private lemma right_zero (x : V) : ψ x 0 = 0 := (rightHom h x).map_zero

private lemma left_sub (x x' y : V) : ψ (x - x') y = ψ x y - ψ x' y :=
  map_sub (leftHom h y) x x'

private lemma right_sub (x y y' : V) : ψ x (y - y') = ψ x y - ψ x y' :=
  map_sub (rightHom h x) y y'

private lemma right_neg (x y : V) : ψ x (-y) = -ψ x y :=
  map_neg (rightHom h x) y

private lemma ext_real (x y : V) : extendC ψ (x, 0) (y, 0) = ψ x y := by
  simp [extendC, left_zero h, right_zero h]

omit h in
private lemma c_cart (a : ℂ) : a = (a.re : ℂ) + I * (a.im : ℂ) := by
  simpa only [mul_comm I] using (Complex.re_add_im a).symm

private lemma ext_scal_left (a : ℂ) (z w : V × V) :
    extendC ψ (cSmul a z) w = a * extendC ψ z w := by
  simp only [extendC, cSmul, left_sub h, h.add_left, h.smul_left]
  conv_rhs => rw [c_cart a]
  linear_combination -((a.im : ℂ) * (ψ z.1 w.2 + ψ z.2 w.1)) * Complex.I_mul_I

private lemma ext_scal_right (a : ℂ) (z w : V × V) :
    extendC ψ z (cSmul a w) = a * extendC ψ z w := by
  simp only [extendC, cSmul, right_sub h, h.add_right, h.smul_right]
  conv_rhs => rw [c_cart a]
  linear_combination -((a.im : ℂ) * (ψ z.1 w.2 + ψ z.2 w.1)) * Complex.I_mul_I

private lemma ext_sum_left {ι : Type} [Fintype ι] (f : ι → V × V) (w : V × V) :
    extendC ψ (∑ i, f i) w = ∑ i, extendC ψ (f i) w := by
  have hh (g : ι → V) (y : V) : ψ (∑ i, g i) y = ∑ i, ψ (g i) y :=
    map_sum (leftHom h y) g _
  rw [sum_prod]
  simp only [extendC, hh, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

private lemma ext_sum_right {ι : Type} [Fintype ι] (z : V × V) (f : ι → V × V) :
    extendC ψ z (∑ i, f i) = ∑ i, extendC ψ z (f i) := by
  have hh (x : V) (g : ι → V) : ψ x (∑ i, g i) = ∑ i, ψ x (g i) :=
    map_sum (rightHom h x) g _
  rw [sum_prod]
  simp only [extendC, hh, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

omit h in
private lemma flip_eq (p j : Fin (n + 1)) (hp : p.val + j.val = n) : j = flip p := by
  apply Fin.ext
  rw [flip_val]
  omega

private lemma weil_pair {r : ℂ} (hr : r ^ 2 = -1) (x y : V) :
    ψ (weilOp H r x) (weilOp H r y) = ψ x y := by
  have he (z w : V × V) : extendC ψ (act H (weight n r) z) (act H (weight n r) w) =
      extendC ψ z w := by
    conv_rhs => rw [← H.proj_sum z, ← H.proj_sum w]
    simp only [act, csum_eq, ext_sum_left h, ext_sum_right h]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro j _
    rw [ext_scal_left h, ext_scal_right h, ← mul_assoc]
    by_cases hj : p.val + j.val = n
    · simp only [flip_eq p j hj, weight_pair hr, one_mul]
    · simp only [h.hodge_orth p j z w hj, mul_zero]
  have hh := he (x, 0) (y, 0)
  simpa only [act_real H hr, ext_real h] using hh

private lemma weil_move {r : ℂ} (hr : r ^ 2 = -1) (x y : V) :
    ψ (weilOp H (-r) x) y = ψ x (weilOp H r y) := by
  rw [← weil_pair h hr (weilOp H (-r) x) y]
  have hi := weil_inverse H (neg_root hr) x
  rw [neg_neg] at hi
  rw [hi]

private def tate (n : ℕ) (π : ℝ) (r : ℂ) : ℂ := (2 * (π : ℂ) * r) ^ n

omit h in
private lemma tate_neg (r : ℂ) : tate n π (-r) = (-1 : ℂ) ^ n * tate n π r := by
  unfold tate
  rw [mul_neg, neg_pow]

private lemma tate_real {r : ℂ} (hr : r ^ 2 = -1) (x y : V) :
    (tate n π r * ψ x y).im = 0 := by
  rcases root_cases hr with rfl | rfl
  · exact h.in_tate x y
  · have hh := h.in_tate x y
    change (tate n π I * ψ x y).im = 0 at hh
    rw [tate_neg, mul_assoc, ← cast_sign n, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hh, zero_mul, mul_zero, add_zero]

private lemma tate_eq {r : ℂ} (hr : r ^ 2 = -1) (x y : V) :
    tate n π (-r) * ψ x (weilOp H (-r) y) = tate n π r * ψ x (weilOp H r y) := by
  rw [tate_neg, weil_neg H hr, h.smul_right, cast_sign]
  rw [show ∀ a b c : ℂ, a * b * (a * c) = (a * a) * (b * c) by intros; ring,
    sign_square, one_mul]

private lemma scaled_bilin (s : ℝ) :
    IsHodgeBilin n π H (fun x y => (s : ℂ) * ψ x y) := by
  constructor
  · intro x x' y
    rw [h.add_left, mul_add]
  · intro a x y
    rw [h.smul_left]; ring
  · intro x y y'
    rw [h.add_right, mul_add]
  · intro a x y
    rw [h.smul_right]; ring
  · intro x y
    conv_lhs => rw [show ∀ a b c : ℂ, a * (b * c) = b * (a * c) by intros; ring]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h.in_tate, mul_zero,
      zero_mul, add_zero]
  · intro p j z w hp
    have hc (z w : V × V) :
        extendC (fun x y => (s : ℂ) * ψ x y) z w = (s : ℂ) * extendC ψ z w := by
      unfold extendC
      ring
    rw [hc, h.hodge_orth p j z w hp, mul_zero]

private lemma symm_iff {r : ℂ} (hr : r ^ 2 = -1) (hπ : 0 < π) :
    (∀ x y : V, (tate n π r * ψ x (weilOp H r y)).re =
      (tate n π r * ψ y (weilOp H r x)).re) ↔
      (∀ x y : V, ψ y x = (-1 : ℂ) ^ n * ψ x y) := by
  have ht : tate n π r ≠ 0 := by
    have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    have hr' : r ≠ 0 := by
      intro hz
      simp [hz] at hr
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) hπ') hr')
  have hm (x y : V) : ψ y (weilOp H r x) = (-1 : ℂ) ^ n * ψ (weilOp H r y) x := by
    rw [← weil_move h hr, weil_neg H hr, h.smul_left, cast_sign]
  constructor
  · intro hs x y
    have he (x y : V) : ψ x (weilOp H r y) = ψ y (weilOp H r x) := by
      apply mul_left_cancel₀ ht
      exact Complex.ext (hs x y) ((tate_real h hr _ _).trans (tate_real h hr _ _).symm)
    have hh := (he y (weilOp H (-r) x)).trans (hm y (weilOp H (-r) x))
    rw [show weilOp H r (weilOp H (-r) x) = x by
      simpa only [neg_neg] using weil_inverse H (neg_root hr) x] at hh
    exact hh
  · intro hs x y
    rw [hm x y, hs x (weilOp H r y), ← mul_assoc ((-1 : ℂ) ^ n), sign_square, one_mul]

omit h [Module ℝ V] in
private lemma type_diag {r : ℂ} (p : Fin (n + 1)) (z : V × V) :
    tate n π r * (weight n r (flip p) * extendC ψ z (cConj z)) =
      (2 * (π : ℂ) * r) ^ n * r ^ (n - p.val) * (-r) ^ p.val *
        extendC ψ z (cConj z) := by
  simp only [tate, weight, flip_val, show n - (n - p.val) = p.val by omega]
  ring

private lemma diagonal_real {r : ℂ} (hr : r ^ 2 = -1)
    (hs : ∀ x y : V, ψ y x = (-1 : ℂ) ^ n * ψ x y) (z : V × V) :
    tate n π r * extendC ψ z (act H (weight n r) (cConj z)) =
      tate n π r * ψ z.1 (weilOp H r z.1) +
        tate n π r * ψ z.2 (weilOp H r z.2) := by
  have hn (y : V) : weilOp H r (-y) = -weilOp H r y := by
    have he := act_conj H (weight n r) (weight_conj hr) ((0 : V), y)
    simp only [act_components H hr, cConj] at he
    exact (congrArg Prod.snd he).symm
  have hh : ψ z.2 (weilOp H r z.1) = ψ z.1 (weilOp H r z.2) := by
    rw [← weil_move h hr, weil_neg H hr, h.smul_left, cast_sign,
      hs z.1 (weilOp H r z.2), ← mul_assoc, sign_square, one_mul]
  simp only [act_components H hr, cConj, extendC, hn, right_neg h, hh, neg_add_cancel,
    mul_zero, add_zero, sub_neg_eq_add, mul_add]

private lemma type_iff {r : ℂ} (hr : r ^ 2 = -1) (hπ : 0 < π) :
    IsDelignePolarization n π H r ψ ↔
      (∀ x y : V, ψ y x = (-1 : ℂ) ^ n * ψ x y) ∧
      (∀ (p : Fin (n + 1)) (z : V × V),
        H.proj p z = z → z ≠ (0, 0) →
        ((2 * (π : ℂ) * r) ^ n * r ^ (n - p.val) * (-r) ^ p.val *
          extendC ψ z (cConj z)).im = 0 ∧
        0 < ((2 * (π : ℂ) * r) ^ n * r ^ (n - p.val) * (-r) ^ p.val *
          extendC ψ z (cConj z)).re) := by
  constructor
  · rintro ⟨_, hs, hp⟩
    have hs' := (symm_iff h hr hπ).mp hs
    refine ⟨hs', fun p z hz hn => ?_⟩
    have hc : H.proj (flip p) (cConj z) = cConj z := by
      simpa only [hz, flip, Equiv.coe_fn_mk] using (H.proj_conj p z).symm
    rw [← type_diag (π := π), ← ext_scal_right h,
      ← act_eigen H (weight n r) (flip p) (cConj z) hc, diagonal_real h hr hs']
    refine ⟨by simp [Complex.add_im, tate_real h hr], ?_⟩
    have hnn (x : V) : 0 ≤ (tate n π r * ψ x (weilOp H r x)).re := by
      by_cases hx : x = 0
      · simp [hx, left_zero h]
      · exact le_of_lt (hp x hx)
    rw [Complex.add_re]
    by_cases hz1 : z.1 = 0
    · have hz2 : z.2 ≠ 0 := fun hh => hn (Prod.ext hz1 hh)
      exact add_pos_of_nonneg_of_pos (hnn _) (hp _ hz2)
    · exact add_pos_of_pos_of_nonneg (hp _ hz1) (hnn _)
  · rintro ⟨hs, hp⟩
    refine ⟨h, (symm_iff h hr hπ).mpr hs, fun x hx => ?_⟩
    let z : V × V := (x, 0)
    have hcz : cConj z = z := by simp [z, cConj]
    have hc (p : Fin (n + 1)) : cConj (H.proj p z) = H.proj (flip p) z := by
      simpa only [hcz, flip, Equiv.coe_fn_mk] using H.proj_conj p z
    have he : tate n π r * ψ x (weilOp H r x) =
        ∑ p, tate n π r * (weight n r (flip p) *
          extendC ψ (H.proj p z) (cConj (H.proj p z))) := by
      rw [← ext_real h x (weilOp H r x)]
      change tate n π r * extendC ψ z (weilOp H r x, 0) = _
      rw [← act_real H hr, act]
      conv_lhs => rw [← H.proj_sum z]
      simp only [csum_eq, ext_sum_left h, ext_sum_right h, Finset.mul_sum, ext_scal_right h]
      apply Finset.sum_congr rfl
      intro p _
      rw [hc p, Finset.sum_eq_single (flip p)]
      · intro j _ hj
        have hj' : p.val + j.val ≠ n := fun hh => hj (flip_eq p j hh)
        rw [h.hodge_orth p j z z hj']
        simp
      · intro hh
        exact (hh (Finset.mem_univ _)).elim
    change 0 < (tate n π r * ψ x (weilOp H r x)).re
    rw [he]
    change 0 < Complex.reAddGroupHom (∑ p, tate n π r * (weight n r (flip p) *
      extendC ψ (H.proj p z) (cConj (H.proj p z))))
    rw [map_sum]
    change 0 < ∑ p, (tate n π r * (weight n r (flip p) *
      extendC ψ (H.proj p z) (cConj (H.proj p z)))).re
    have h0 (p : Fin (n + 1)) (hh : H.proj p z = (0, 0)) :
        (tate n π r * (weight n r (flip p) *
          extendC ψ (H.proj p z) (cConj (H.proj p z)))).re = 0 := by
      simp [hh, cConj, ext_real h, left_zero h]
    have hpos (p : Fin (n + 1)) (hh : H.proj p z ≠ (0, 0)) :
        0 < (tate n π r * (weight n r (flip p) *
          extendC ψ (H.proj p z) (cConj (H.proj p z)))).re := by
      rw [type_diag]
      exact (hp p _ (H.proj_idem p z) hh).2
    have hex : ∃ p, H.proj p z ≠ (0, 0) := by
      by_contra! hh
      have hz := H.proj_sum z
      simp only [hh, cSum, Finset.sum_const_zero] at hz
      exact hx (congrArg Prod.fst hz.symm)
    obtain ⟨p, hp'⟩ := hex
    refine Finset.sum_pos' (fun j _ => ?_) ⟨p, Finset.mem_univ _, hpos p hp'⟩
    by_cases hj : H.proj j z = (0, 0)
    · rw [h0 j hj]
    · exact le_of_lt (hpos j hj)

end Bilinear

section Conventions

variable {H} {π : ℝ} {ψ : V → V → ℂ}

private lemma del_neg {r : ℂ} (hr : r ^ 2 = -1) (h : IsHodgeBilin n π H ψ) :
    IsDelignePolarization n π H (-r) ψ ↔ IsDelignePolarization n π H r ψ := by
  unfold IsDelignePolarization
  change (IsHodgeBilin n π H ψ ∧
    (∀ x y, (tate n π (-r) * ψ x (weilOp H (-r) y)).re =
      (tate n π (-r) * ψ y (weilOp H (-r) x)).re) ∧
    ∀ x, x ≠ 0 → 0 < (tate n π (-r) * ψ x (weilOp H (-r) x)).re) ↔ _
  simp only [tate_eq h hr]
  rfl

private lemma cor_second {r : ℂ} (hr : r ^ 2 = -1) (h : IsHodgeBilin n π H ψ) :
    IsCorvallisPolarization n π H r ψ ↔
      IsDelignePolarization n π H r (fun x y => (-1 : ℂ) ^ n * ψ x y) := by
  have hh (x y : V) :
      ψ x (corvallisWeilOp H r y) = (-1 : ℂ) ^ n * ψ x (weilOp H r y) := by
    rw [cor_neg H hr, weil_neg H hr, h.smul_right, cast_sign]
  have hs : IsHodgeBilin n π H (fun x y => (-1 : ℂ) ^ n * ψ x y) := by
    simpa only [cast_sign] using scaled_bilin h ((-1 : ℝ) ^ n)
  simp only [IsCorvallisPolarization, IsDelignePolarization, hh, h, hs, true_and]

private lemma cor_first {r : ℂ} (hr : r ^ 2 = -1) (h : IsHodgeBilin n π H ψ) :
    IsDelignePolarization n π H r ψ ↔
      (IsHodgeBilin n π H ψ ∧
        (∀ x y : V,
          ((2 * (π : ℂ) * r) ^ n * ψ (corvallisWeilOp H r x) y).re =
          ((2 * (π : ℂ) * r) ^ n * ψ (corvallisWeilOp H r y) x).re) ∧
        ∀ x : V, x ≠ 0 →
          0 < ((2 * (π : ℂ) * r) ^ n * ψ (corvallisWeilOp H r x) x).re) := by
  simp only [IsDelignePolarization, cor_neg H hr, weil_move h hr]

end Conventions

section Permutation

open Finset

private def lower (p q j : ℕ) :=
  if j < p + q then p + q
  else j - (p + q) + if j - (p + q) < p then 1 else 0

private lemma inversion (p q : ℕ) (i j : Fin (2 * (p + q))) (h : i < j) :
    ¬ ghPerm p q i < ghPerm p q j ↔ lower p q j.val ≤ i.val ∧ i.val < p + q := by
  change i.val < j.val at h
  simp only [ghPerm, Equiv.coe_fn_mk, Fin.lt_def, lower]
  split_ifs <;> simp only [Fin.val_mk] <;> omega

private lemma inner_prod (p q : ℕ) (j : Fin (2 * (p + q))) :
    (∏ i ∈ Iio j, (if ghPerm p q i < ghPerm p q j then (1 : ℤˣ) else -1)) =
      (-1 : ℤˣ) ^ (p + q - lower p q j.val) := by
  classical
  let s := (Iio j).filter (fun i => ¬ ghPerm p q i < ghPerm p q j)
  have hc : s.card = p + q - lower p q j.val := by
    let e : Fin (2 * (p + q)) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    have hmap : s.map e = Ico (lower p q j.val) (p + q) := by
      ext k
      simp only [mem_map, mem_Ico, mem_filter, mem_Iio, s]
      constructor
      · rintro ⟨i, ⟨hij, hi⟩, rfl⟩
        exact (inversion p q i j hij).mp hi
      · rintro ⟨hlo, hhi⟩
        have hkj : k < j.val := by
          unfold lower at hlo
          split_ifs at hlo <;> omega
        let i : Fin (2 * (p + q)) := ⟨k, by omega⟩
        exact ⟨i, ⟨hkj, (inversion p q i j hkj).mpr ⟨hlo, hhi⟩⟩, rfl⟩
    rw [← card_map e, hmap, Nat.card_Ico]
  rw [← hc, ← prod_const]
  change _ = ∏ i ∈ (Iio j).filter (fun i => ¬ ghPerm p q i < ghPerm p q j), (-1 : ℤˣ)
  rw [prod_filter]
  exact prod_congr rfl fun i _ => by by_cases hi : ghPerm p q i < ghPerm p q j <;> simp [hi]

private lemma count_inversions (p q : ℕ) :
    (∑ j ∈ range (2 * (p + q)), (p + q - lower p q j)) =
      (p + q) * (p + q - 1) / 2 + q := by
  rw [two_mul, sum_range_add]
  have hfirst : (∑ j ∈ range (p + q), (p + q - lower p q j)) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [lower, mem_range.mp hj]
  rw [hfirst, zero_add]
  have hs : (∑ j ∈ range (p + q), (p + q - lower p q (p + q + j))) =
      ∑ j ∈ range (p + q), (p + q - 1 - j + if j < p then 0 else 1) := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    unfold lower
    split_ifs <;> omega
  have htri := sum_range_reflect (fun j : ℕ => j) (p + q)
  change (∑ j ∈ range (p + q), (p + q - 1 - j)) = ∑ j ∈ range (p + q), j at htri
  rw [hs, sum_add_distrib, htri, sum_range_id]
  congr 1
  rw [sum_range_add]
  have hp : (∑ j ∈ range p, (if j < p then 0 else 1 : ℕ)) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [mem_range.mp hj]
  have hq : (∑ j ∈ range q, (if p + j < p then 0 else 1 : ℕ)) = q := by
    calc
      _ = ∑ _j ∈ range q, (1 : ℕ) := by
        apply sum_congr rfl
        intro j _
        simp
      _ = _ := by simp
  rw [hp, hq, zero_add]

private lemma gh_sign (p q : ℕ) :
    Equiv.Perm.sign (ghPerm p q) = (-1 : ℤˣ) ^ ((p + q) * (p + q - 1) / 2 + q) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  simp_rw [inner_prod]
  rw [Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun j => p + q - lower p q j), count_inversions]

private def phase (p q : ℕ) : ℂ := I ^ p * (-I) ^ q
private def triangular (n : ℕ) : ℕ := n * (n - 1) / 2

private lemma triangular_succ (n : ℕ) : n * (n + 1) / 2 = triangular n + n := by
  have hh := Finset.sum_range_succ (fun j : ℕ => j) n
  rw [Finset.sum_range_id, Finset.sum_range_id] at hh
  simpa only [triangular, Nat.add_sub_cancel, mul_comm (n + 1) n] using hh

private lemma phase_eq (p q : ℕ) : phase p q = (-1 : ℂ) ^ q * I ^ (p + q) := by
  rw [phase, neg_pow I, pow_add]
  ring

private lemma wedge_eq (p q : ℕ) :
    wedgeCoeff p q = (-1 : ℂ) ^ (triangular (p + q) + q) * (-2 * I) ^ (p + q) := by
  rw [wedgeCoeff, gh_sign]
  norm_num [triangular]

private lemma phase_wedge (p q : ℕ) :
    phase p q * wedgeCoeff p q = (-1 : ℂ) ^ triangular (p + q) * (2 : ℂ) ^ (p + q) := by
  have hi : I ^ (p + q) * (-I) ^ (p + q) = 1 := by
    rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
  rw [phase_eq, wedge_eq, show (-2 : ℂ) * I = 2 * -I by ring, mul_pow, pow_add]
  calc
    _ = ((-1 : ℂ) ^ q * (-1 : ℂ) ^ q) * (I ^ (p + q) * (-I) ^ (p + q)) *
        ((-1 : ℂ) ^ triangular (p + q) * 2 ^ (p + q)) := by ring
    _ = _ := by rw [sign_square, hi, one_mul, one_mul]

private lemma phase_swap (p q : ℕ) : phase q p = (-1 : ℂ) ^ (p + q) * phase p q := by
  rw [phase_eq q p, phase_eq p q, Nat.add_comm q p]
  conv_rhs => rw [pow_add (-1 : ℂ) p q]
  calc
    _ = _ := by
      rw [show ∀ a b c : ℂ, a * b * (b * c) = (b * b) * (a * c) by intros; ring,
        sign_square, one_mul]

private lemma gh_first (p q : ℕ) :
    (-1 : ℂ) ^ triangular (p + q) * phase p q * wedgeCoeff p q = (2 : ℂ) ^ (p + q) := by
  rw [mul_assoc, phase_wedge, ← mul_assoc, sign_square, one_mul]

private lemma gh_second (p q : ℕ) :
    (-1 : ℂ) ^ ((p + q) * (p + q + 1) / 2) * phase q p * wedgeCoeff p q =
      (2 : ℂ) ^ (p + q) := by
  rw [triangular_succ, pow_add, phase_swap]
  calc
    _ = ((-1 : ℂ) ^ (p + q) * (-1 : ℂ) ^ (p + q)) *
        ((-1 : ℂ) ^ triangular (p + q) * phase p q * wedgeCoeff p q) := by ring
    _ = _ := by rw [sign_square, one_mul, gh_first]

private lemma gh_two (p q : ℕ) (h : p + q = 2) :
    phase p q * wedgeCoeff p q = -4 ∧ phase q p * wedgeCoeff p q = -4 := by
  have hh := phase_wedge p q
  rw [h] at hh
  norm_num [triangular] at hh
  exact ⟨hh, by rw [phase_swap, h, neg_one_sq, one_mul]; exact hh⟩

end Permutation

end OMA.S_mo_117688.Proof

open OMA.S_mo_117688 OMA.S_mo_117688.Proof

theorem OMA.solution : type_of% @OMA.S_mo_117688.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n π V _ _ H r ψ hπ hr h
    exact type_iff h hr hπ
  · intro n π V _ _ H r ψ hr h
    exact ⟨weil_neg H hr, tate_eq h hr, del_neg hr h⟩
  · intro n π V _ _ H r ψ hr h
    refine ⟨fun x => (cor_neg H hr x).trans (weil_neg H hr x), ?_, cor_second hr h, cor_first hr h⟩
    intro x
    rw [cor_neg H hr, weil_inverse H hr]
  · intro p q
    exact ⟨gh_sign p q, gh_first p q, gh_second p q⟩
  · exact gh_two
