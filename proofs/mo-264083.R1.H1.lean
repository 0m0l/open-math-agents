import OMAReductions.R_mo_264083_R1

/- Credit: @bigdegenenergy -/

open OMA.S_mo_264083
open scoped ContDiff BigOperators

namespace Conformal264083

variable {n : ℕ}

private def D (i j : Fin n) : ℝ := if i = j then 1 else 0
private noncomputable def e (i : Fin n) : Point n := Pi.single i 1
private noncomputable def dot (u v : Point n) : ℝ := ∑ i, u i * v i
private noncomputable def P (w : Point n → ℝ) (x : Point n) : Point n :=
  fun i => partialAt w x i
private noncomputable def M (w : Point n → ℝ) : Coefficients n :=
  fun x => Real.exp (-2 * w x) • 1

private lemma dsym (i j : Fin n) : D i j = D j i := by simp [D, eq_comm]
@[simp] private lemma ee (i j : Fin n) : e i j = D j i := by simp [e, D, Pi.single_apply, eq_comm]
@[simp] private lemma mm (w : Point n → ℝ) (x : Point n) (i j : Fin n) :
    M w x i j = Real.exp (-2 * w x) * D i j := by simp [M, D, Matrix.one_apply]
private lemma dc (u v : Point n) : dot u v = dot v u := by simp [dot, mul_comm]
@[simp] private lemma da (u v z : Point n) : dot (u + v) z = dot u z + dot v z := by
  simp [dot, add_mul, Finset.sum_add_distrib]
@[simp] private lemma db (u v z : Point n) : dot u (v + z) = dot u v + dot u z := by
  simp [dot, mul_add, Finset.sum_add_distrib]
@[simp] private lemma ds (u v z : Point n) : dot (u - v) z = dot u z - dot v z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]
@[simp] private lemma dt (u v z : Point n) : dot u (v - z) = dot u v - dot u z := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]
@[simp] private lemma dm (a : ℝ) (u v : Point n) : dot (a • u) v = a * dot u v := by
  simp [dot, Finset.mul_sum, mul_assoc]
@[simp] private lemma dn (a : ℝ) (u v : Point n) : dot u (a • v) = a * dot u v := by
  rw [dc u, dm, dc v]
@[simp] private lemma de (u : Point n) (i : Fin n) : dot u (e i) = u i := by
  simp [dot, D, mul_ite, Finset.sum_ite_eq']
@[simp] private lemma ed (u : Point n) (i : Fin n) : dot (e i) u = u i := by rw [dc, de]
private lemma dot_nonneg (u : Point n) : 0 ≤ dot u u := by
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
private lemma dot_pos (u : Point n) (hu : u ≠ 0) : 0 < dot u u := by
  have hi : ∃ i, u i ≠ 0 := by
    by_contra! hh
    exact hu (funext hh)
  obtain ⟨i, hi⟩ := hi
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg (u i)) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

private lemma diffD (w : Point n → ℝ) (h : ContDiff ℝ ∞ w) (x : Point n) :
    DifferentiableAt ℝ w x := (h.differentiable (by simp)) x

private lemma partLin (f g : Point n → ℝ) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (a b : ℝ) (i : Fin n) :
    partialAt (fun y => a * f y + b * g y) x i =
      a * partialAt f x i + b * partialAt g x i := by
  change fderiv ℝ ((fun y => a * f y) + fun y => b * g y) x (e i) = _
  rw [((hf.hasFDerivAt.const_mul a).add (hg.hasFDerivAt.const_mul b)).fderiv]
  rfl

private lemma pSmooth (w : Point n → ℝ) (h : ContDiff ℝ ∞ w) (i : Fin n) :
    ContDiff ℝ ∞ (fun y => P w y i) := by
  change ContDiff ℝ ∞ (fun y => fderiv ℝ w y (e i))
  exact (h.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const

private noncomputable def H (w : Point n → ℝ) (x : Point n) (u : Point n) : Point n :=
  fun l => dot u (fun i => partialAt (fun y => P w y l) x i)

private noncomputable def roundW (x : Point n) : ℝ := Real.log ((1 + dot x x) / 2)
private lemma normSmooth : ContDiff ℝ ∞ (fun x : Point n => dot x x) := by
  unfold dot
  fun_prop
private lemma roundSmooth : ContDiff ℝ ∞ (roundW : Point n → ℝ) := by
  unfold roundW
  exact (contDiff_const.add normSmooth |>.div_const 2).log
    (fun x => by have := dot_nonneg x; positivity)

private lemma partCoord (x : Point n) (a i : Fin n) :
    partialAt (fun y : Point n => y a) x i = D a i := by
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a) x (e i) = D a i
  rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a).hasFDerivAt.fderiv]
  exact ee _ _

private lemma partNorm (x : Point n) (i : Fin n) : partialAt (fun y => dot y y) x i = 2 * x i := by
  unfold partialAt dot
  rw [fderiv_fun_sum]
  · simp only [sum_apply]
    simp_rw [show ∀ j : Fin n, fderiv ℝ (fun y : Point n => y j * y j) x (Pi.single i 1) =
        x j * D j i + x j * D j i by
          intro j
          rw [fderiv_fun_mul (by fun_prop) (by fun_prop)]
          simp [smul_eq_mul,
            show fderiv ℝ (fun y : Point n => y j) x (Pi.single i 1) = D j i from partCoord x j i]]
    simp [D, mul_ite, Finset.sum_add_distrib, Finset.sum_ite_eq', two_mul]
  · intro j hj
    fun_prop

private lemma pRound (x : Point n) (i : Fin n) : P roundW x i = 2 * x i / (1 + dot x x) := by
  have h : 0 < 1 + dot x x := by have := dot_nonneg x; linarith
  change partialAt (fun y => Real.log ((1 + dot y y) / 2)) x i = _
  unfold partialAt
  simp only [div_eq_mul_inv]
  have hd := (((diffD _ normSmooth x).hasFDerivAt.const_add 1).mul_const ((2 : ℝ)⁻¹))
  rw [(hd.log (by positivity)).fderiv]
  simp only [smul_apply, smul_eq_mul,
    show fderiv ℝ (fun y => dot y y) x (Pi.single i 1) = 2 * x i from partNorm x i]
  field_simp
  <;> ring

private lemma partDiv (f g : Point n → ℝ) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (h : g x ≠ 0) (i : Fin n) :
    partialAt (fun y => f y / g y) x i =
      partialAt f x i / g x - f x * partialAt g x i / (g x)^2 := by
  simp only [partialAt, div_eq_mul_inv]
  have hh := (hasDerivAt_inv h).comp_hasFDerivAt x hg.hasFDerivAt
  change fderiv ℝ (f * ((fun y => y⁻¹) ∘ g)) x (Pi.single i 1) = _
  rw [(hf.hasFDerivAt.mul hh).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  ring

private lemma hRound (x u : Point n) : H roundW x u =
    (2 / (1 + dot x x)) • u - (4 * dot u x / (1 + dot x x)^2) • x := by
  have h : 0 < 1 + dot x x := by have := dot_nonneg x; linarith
  have hp (l i : Fin n) : partialAt (fun y => P roundW y l) x i =
      2 / (1 + dot x x) * D i l - (4 * x l / (1 + dot x x)^2) * x i := by
    simp_rw [pRound]
    have ha : DifferentiableAt ℝ (fun y : Point n => y l) x := by fun_prop
    have hb := (diffD _ normSmooth x).const_add 1
    rw [partDiv _ _ (ha.const_mul 2) hb h.ne']
    have hc : partialAt (fun y => 2 * y l) x i = 2 * D l i := by
      unfold partialAt
      rw [(ha.hasFDerivAt.const_mul 2).fderiv]
      exact congrArg (fun a : ℝ => 2 * a) (partCoord x l i)
    have hd : partialAt (fun y => 1 + dot y y) x i = 2 * x i := by
      unfold partialAt
      rw [fderiv_const_add]
      exact partNorm x i
    rw [hc, hd, dsym l i]
    field_simp
    ring
  ext l
  change dot u (fun i => partialAt (fun y => P roundW y l) x i) =
    (2 / (1 + dot x x)) * u l - (4 * dot u x / (1 + dot x x)^2) * x l
  rw [show dot u (fun i => partialAt (fun y => P roundW y l) x i) =
      ∑ i, u i * partialAt (fun y => P roundW y l) x i from rfl]
  simp only [hp, mul_sub, Finset.sum_sub_distrib]
  calc
    _ = (∑ i, (2 / (1 + dot x x)) * (u i * D i l)) -
        ∑ i, (4 * x l / (1 + dot x x)^2) * (u i * x i) := by
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have he : (∑ i, u i * D i l) = u l := by simpa only [dot, ee] using de u l
      rw [he]
      change (2 / (1 + dot x x)) * u l - _ * dot u x = _
      ring

private noncomputable def C (p u v : Point n) : Point n :=
  dot u v • p - dot p u • v - dot p v • u

private lemma invM (w : Point n → ℝ) (x : Point n) :
    (M w x)⁻¹ = (Real.exp (-2 * w x))⁻¹ • 1 := by
  let a : ℝˣ := Units.mk0 _ (Real.exp_ne_zero (-2 * w x))
  have hh := Matrix.inv_smul' (A := (1 : Matrix (Fin n) (Fin n) ℝ)) a (by simp)
  simpa [M, a, Units.smul_def] using hh

private lemma partM (w : Point n → ℝ) (hw : ContDiff ℝ ∞ w) (x : Point n) (i j k : Fin n) :
    partialAt (fun y => M w y j k) x i = -2 * Real.exp (-2 * w x) * P w x i * D j k := by
  simp only [mm, partialAt, P]
  have ha := ((diffD w hw x).hasFDerivAt.const_mul (-2)).exp
  rw [(ha.mul_const (D j k)).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

private lemma gamma (w : Point n → ℝ) (hw : ContDiff ℝ ∞ w) (x : Point n) (l i j : Fin n) :
    christoffel (M w) x l i j = C (P w x) (e i) (e j) l := by
  rw [christoffel, invM]
  simp only [partM w hw, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp only [mul_ite, ite_mul, zero_mul, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [C, de, ee, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dsym j l, dsym i l, dsym j i]
  have h := Real.exp_ne_zero (-2 * w x)
  field_simp
  <;> ring

private lemma gammaD (w : Point n → ℝ) (hw : ContDiff ℝ ∞ w) (x : Point n) (l i j k : Fin n) :
    partialAt (fun y => christoffel (M w) y l j k) x i =
      C (fun a => partialAt (fun y => P w y a) x i) (e j) (e k) l := by
  simp_rw [gamma w hw]
  simp only [C, de, ee, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have he (a : Fin n) := diffD _ (pSmooth w hw a) x
  have hf : (fun y => D k j * P w y l - P w y j * D l k - P w y k * D l j) =
      (fun y => 1 * (D k j * P w y l + (-D l k) * P w y j) + (-D l j) * P w y k) := by
    funext y; ring
  rw [hf, partLin (fun y => D k j * P w y l + (-D l k) * P w y j) (fun y => P w y k)
    (((he l).const_mul (D k j)).add ((he j).const_mul (-D l k))) (he k) 1 (-D l j) i,
    partLin _ _ (he l) (he j)]
  ring

private lemma dmul (a : ℝ) (u v : Point n) : dot u (fun i => a * v i) = a * dot u v := dn a u v
private lemma dsub (u v z : Point n) : dot u (fun i => v i - z i) = dot u v - dot u z := dt u v z
private lemma dsum {ι : Type*} (s : Finset ι) (u : Point n) (f : ι → Fin n → ℝ) :
    dot u (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, dot u (f j) := by
  simp only [dot, Finset.mul_sum]
  exact Finset.sum_comm

private lemma c1 (u : Point n) (p : Fin n → Point n) (v z : Point n) (l : Fin n) :
    dot u (fun i => C (p i) v z l) = C (fun l => dot u (fun i => p i l)) v z l := by
  simp only [C, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dsub, dmul]
  have h (v : Point n) : dot u (fun i => dot (p i) v) = dot (fun l => dot u (fun i => p i l)) v := by
    simp only [dot, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  simp only [mul_comm _ (z l), mul_comm _ (v l), dmul, h]

private lemma c2 (p u v : Point n) (l : Fin n) :
    dot u (fun i => C p (e i) v l) = C p u v l := by
  simp only [C, ed, de, ee, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dsub]
  rw [show (fun i => v i * p l) = (fun i => p l * v i) by ext i; ring,
      show (fun i => p i * v l) = (fun i => v l * p i) by ext i; ring]
  simp only [dmul, dc u p]
  have he : D l = e l := funext fun i => (dsym l i).trans (ee l i).symm
  rw [he, de]
  ring

private lemma cs (p u v : Point n) (l : Fin n) : C p u v l = C p v u l := by
  simp only [C, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dc u v]
  ring

private lemma c3 (p u v : Point n) (l : Fin n) :
    dot v (fun i => C p u (e i) l) = C p u v l := by
  simp_rw [cs p u]
  exact c2 p v u l

private lemma cProd (p u v z : Point n) (l : Fin n) :
    dot u (fun i => dot v (fun j => dot z (fun k =>
      ∑ a, C p (e i) (e a) l * C p (e j) (e k) a))) = C p u (C p v z) l := by
  simp_rw [dsum, dmul, c3, c2]
  rw [← c3 p u (C p v z) l]
  change (∑ a, dot u (fun i => C p (e i) (e a) l * C p v z a)) =
    ∑ a, C p v z a * C p u (e a) l
  apply Finset.sum_congr rfl
  intro a ha
  simp_rw [mul_comm _ (C p v z a), dmul, c2]

private lemma cSwap {f : Fin n → Fin n → ℝ} (u v : Point n) :
    dot u (fun i => dot v (fun j => f i j)) = dot v (fun j => dot u (fun i => f i j)) := by
  simp only [dot, Finset.mul_sum, ← mul_assoc, mul_comm (u _) (v _)]
  exact Finset.sum_comm

private noncomputable def gram (u v : Point n) := dot u u * dot v v - dot u v ^ 2
private noncomputable def loss (u v p : Point n) :=
  gram u v * dot p p - (dot v v * dot u p ^ 2 + dot u u * dot v p ^ 2 -
    2 * dot u v * dot u p * dot v p)
private noncomputable def traceH (u v a b : Point n) :=
  dot v v * dot u a + dot u u * dot v b - 2 * dot u v * dot v a
private noncomputable def curv (w : Point n → ℝ) (x u v : Point n) :=
  traceH u v (H w x u) (H w x v) - loss u v (P w x)

private lemma curvature (w : Point n → ℝ) (hw : ContDiff ℝ ∞ w) (x u v : Point n) :
    sectionalNumerator (M w) x u v = Real.exp (-2 * w x) * curv w x u v := by
  have hl (l : Fin n) : (∑ a, M w x l a * u a) = Real.exp (-2 * w x) * u l := by
    simp only [mm, mul_assoc, ← Finset.mul_sum, D, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hcontr (f : Fin n → Fin n → Fin n → ℝ) :
      (∑ i, ∑ j, ∑ k, u i * v j * v k * f i j k) =
        dot u (fun i => dot v (fun j => dot v (fun k => f i j k))) := by
    simp only [dot, Finset.mul_sum, mul_assoc]
  have hr (l : Fin n) : dot u (fun i => dot v (fun j => dot v (fun k =>
      curvatureComponent (M w) x l i j k))) =
      C (H w x u) v v l - C (H w x v) u v l +
        (C (P w x) u (C (P w x) v v) l - C (P w x) v (C (P w x) u v) l) := by
    simp only [curvatureComponent]
    simp only [gammaD w hw]
    simp only [gamma w hw, Finset.sum_sub_distrib]
    simp only [show ∀ (a b c : Point n), dot a (fun i => b i + c i) =
        dot a b + dot a c from db, dsub]
    congr 1
    · congr 1
      · simp_rw [c3, c2, c1]; rfl
      · rw [cSwap u v]
        simp_rw [c3, c2, c1]; rfl
    · congr 1
      · rw [cProd]
      · rw [cSwap u v, cProd]
  simp_rw [sectionalNumerator, hl, hcontr, hr, mul_assoc, ← Finset.mul_sum]
  congr 1
  change dot u (C (H w x u) v v - C (H w x v) u v +
        (C (P w x) u (C (P w x) v v) - C (P w x) v (C (P w x) u v))) = _
  simp only [C, db, dt, dn, curv, traceH, loss, gram]
  simp only [dc v u, dc (P w x) u, dc (P w x) v,
    dc (H w x u) v, dc (H w x v) u, dc (H w x v) v]
  ring

private lemma gram_pos (u v : Point n)
    (h : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) : 0 < gram u v := by
  have hu : u ≠ 0 := by
    intro he
    have := (h 1 0 (by simp [he])).1
    norm_num at this
  have ha := dot_pos u hu
  have hz : dot u u • v - dot u v • u ≠ 0 := by
    intro he
    have hh : (-dot u v) • u + dot u u • v = 0 := by
      rw [neg_smul, add_comm, ← sub_eq_add_neg, he]
    exact ha.ne' (h _ _ hh).2
  have hp := dot_pos _ hz
  simp only [ds, dt, dm, dn, dc v u] at hp
  have he : dot u u * gram u v =
      dot u u * (dot u u * dot v v - dot u v * dot u v) -
        dot u v * (dot u u * dot u v - dot u v * dot u u) := by
    unfold gram
    ring
  rw [← he] at hp
  exact pos_of_mul_pos_right hp ha.le

private lemma loss_nonneg (u v p : Point n) (h : 0 < gram u v) : 0 ≤ loss u v p := by
  let a := dot v v * dot u p - dot u v * dot v p
  let b := dot u u * dot v p - dot u v * dot u p
  have hp := dot_nonneg (gram u v • p - a • u - b • v)
  have he : dot (gram u v • p - a • u - b • v) (gram u v • p - a • u - b • v) =
      gram u v * loss u v p := by
    simp only [ds, dt, dm, dn, dc p u, dc p v, dc v u, loss, gram, a, b]
    ring
  rw [he] at hp
  exact nonneg_of_mul_nonneg_right hp h

private lemma loss_mix (u v p q : Point n) (t : ℝ) :
    loss u v ((1-t) • p + t • q) =
      (1-t) * loss u v p + t * loss u v q - t * (1-t) * loss u v (p-q) := by
  simp only [loss, da, db, dm, dn, ds, dt]
  ring

private noncomputable def mix (w : Point n → ℝ) (t : ℝ) (x : Point n) :=
  (1-t) * w x + t * roundW x
private lemma mixSmooth (w : Point n → ℝ) (hw : ContDiff ℝ ∞ w) (t : ℝ) :
    ContDiff ℝ ∞ (mix w t) :=
  (contDiff_const.mul hw).add (contDiff_const.mul roundSmooth)
private lemma pMix (w : Point n → ℝ) (hw : ContDiff ℝ ∞ w) (x : Point n) (t : ℝ) :
    P (mix w t) x = (1-t) • P w x + t • P roundW x := by
  ext i
  exact partLin _ _ (diffD w hw x) (diffD _ roundSmooth x) _ _ _
private lemma hMix (w : Point n → ℝ) (hw : ContDiff ℝ ∞ w) (x u : Point n) (t : ℝ) :
    H (mix w t) x u = (1-t) • H w x u + t • H roundW x u := by
  ext l
  have he (y : Point n) : P (mix w t) y l = (1-t) * P w y l + t * P roundW y l :=
    congrFun (pMix w hw y t) l
  simp only [H, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he,
    partLin _ _ (diffD _ (pSmooth w hw l) x) (diffD _ (pSmooth _ roundSmooth l) x)]
  exact (db u _ _).trans (by rw [dmul, dmul])

private lemma curvMix (w : Point n → ℝ) (hw : ContDiff ℝ ∞ w) (x u v : Point n) (t : ℝ) :
    curv (mix w t) x u v = (1-t) * curv w x u v + t * curv roundW x u v +
      t * (1-t) * loss u v (P w x - P roundW x) := by
  simp only [curv, pMix w hw, hMix w hw, loss_mix, traceH, db, dn]
  ring

private lemma curvRound (x u v : Point n) :
    curv roundW x u v = 4 / (1 + dot x x)^2 * gram u v := by
  have he : P roundW x = (2 / (1 + dot x x)) • x := by
    ext i
    rw [pRound]
    change _ = (2 / (1 + dot x x)) * x i
    ring
  have h : 1 + dot x x ≠ 0 := by have := dot_nonneg x; linarith
  simp only [curv, he, hRound, loss, traceH, gram, dt, dm, dn, dc v u]
  field_simp
  <;> ring

private lemma transitionD (x : Point n) (hx : x ≠ 0) (i : Fin n) :
    (fun a => partialAt (fun y => transition y a) x i) =
      (dot x x)⁻¹ • e i - (2 * x i / (dot x x)^2) • x := by
  ext a
  have ha : DifferentiableAt ℝ (fun y : Point n => y a) x := by fun_prop
  have htr : (fun y : Point n => transition y a) = fun y => y a / dot y y := by
    funext y; simp only [transition, dot, pow_two]
  rw [htr, partDiv _ _ ha (diffD _ normSmooth x) (dot_pos x hx).ne']
  simp only [smul_eq_mul, partCoord, partNorm, Pi.sub_apply, Pi.smul_apply, ee]
  field_simp [(dot_pos x hx).ne']
  <;> ring

private lemma transitionDot (x : Point n) (hx : x ≠ 0) (i j : Fin n) :
    dot (fun a => partialAt (fun y => transition y a) x i)
      (fun a => partialAt (fun y => transition y a) x j) = (dot x x)⁻¹ ^ 2 * D i j := by
  rw [transitionD x hx i, transitionD x hx j]
  simp only [dt, ds, dm, dn, ed, de, ee, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dsym j i]
  field_simp [(dot_pos x hx).ne']
  <;> ring

private lemma roundOverlap (x : Point n) (hx : x ≠ 0) :
    roundW x = roundW (transition x) + Real.log (dot x x) := by
  have hp := dot_pos x hx
  have ht : transition x = (dot x x)⁻¹ • x := by
    ext i
    simp [transition, dot, pow_two, div_eq_mul_inv, mul_comm]
  rw [roundW, roundW, ← Real.log_mul (by have := dot_nonneg (transition x); positivity) hp.ne', ht, dm, dn]
  congr 1
  field_simp [hp.ne']
  <;> ring

private lemma pullM (w : Point n → ℝ) (x : Point n) (hx : x ≠ 0) (i j : Fin n) :
    (∑ a, ∑ b, M w (transition x) a b * partialAt (fun y => transition y a) x i *
      partialAt (fun y => transition y b) x j) =
      Real.exp (-2 * w (transition x)) * ((dot x x)⁻¹ ^ 2 * D i j) := by
  have he (a : Fin n) : (∑ b, M w (transition x) a b * partialAt (fun y => transition y a) x i *
      partialAt (fun y => transition y b) x j) =
      Real.exp (-2 * w (transition x)) * (partialAt (fun y => transition y a) x i *
      partialAt (fun y => transition y a) x j) := by
    simp only [mm, D, ← mul_assoc, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [he, ← Finset.mul_sum]
  rw [← transitionDot x hx i j]
  rfl

private lemma expLog (q : ℝ) (hq : 0 < q) : Real.exp (-2 * Real.log q) = q⁻¹ ^ 2 := by
  rw [show -2 * Real.log q = -(Real.log q + Real.log q) by ring,
    Real.exp_neg, Real.exp_add, Real.exp_log hq]
  ring

private lemma getOverlap (w : Bool → Point n → ℝ) (hg : SphereMetric (fun c => M (w c)))
    (i : Fin n) (x : Point n) (hx : x ≠ 0) :
    w false x = w true (transition x) + Real.log (dot x x) := by
  have he := hg.2.2 x hx i i
  change M (w false) x i i = _ at he
  rw [pullM (w true) x hx i i, mm] at he
  simp only [D, if_true, mul_one, ← expLog _ (dot_pos x hx), ← Real.exp_add] at he
  have hh := Real.exp_injective he
  linarith

private lemma makeMetric (w : Bool → Point n → ℝ) (hw : ∀ c, ContDiff ℝ ∞ (w c))
    (h : ∀ x : Point n, x ≠ 0 → w false x = w true (transition x) + Real.log (dot x x)) :
    SphereMetric (fun c => M (w c)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c i j
    simp only [mm]
    exact ((contDiff_const.mul (hw c)).exp).mul contDiff_const
  · intro c x
    exact Matrix.PosDef.one.smul (Real.exp_pos _)
  · intro x hx i j
    change M (w false) x i j = _
    rw [pullM (w true) x hx i j, mm, h x hx, ← expLog _ (dot_pos x hx), mul_add, Real.exp_add, mul_assoc]

private lemma pathSmooth (w : Bool → Point n → ℝ) (hw : ∀ c, ContDiff ℝ ∞ (w c)) :
    SmoothTopologyPath (fun t c => M (mix (w c) t)) := by
  intro c i j k
  let G : ℝ × Point n → ℝ := fun tx => Real.exp (-2 * mix (w c) tx.1 tx.2) * D i j
  have hG : ContDiff ℝ ∞ G := by
    have ha := (hw c).comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × Point n → Point n))
    have hb := roundSmooth.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × Point n → Point n))
    unfold G mix
    fun_prop
  let L : Point n →L[ℝ] ℝ × Point n := (0 : Point n →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  have hk : (k : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  have he (t : unitInterval) (x : Point n) :
      iteratedFDeriv ℝ k (fun y => M (mix (w c) t) y i j) x =
      (iteratedFDeriv ℝ k G (t, x)).compContinuousLinearMap (fun _ => L) := by
    let a : ℝ × Point n := ((t : ℝ), 0)
    let F : (ℝ × Point n) → ℝ := fun z => G (z + a)
    have hF : ContDiff ℝ ∞ F := hG.comp (contDiff_id.add (contDiff_const (c := a)))
    have heq : (fun y => M (mix (w c) t) y i j) = F ∘ L := by
      funext y
      simp [F, a, L, G]
    rw [heq, L.iteratedFDeriv_comp_right hF x hk]
    change (iteratedFDeriv ℝ k (fun z => G (z + a)) (L x)).compContinuousLinearMap _ = _
    rw [iteratedFDeriv_comp_add_right]
    simp [L, a]
  simp_rw [he]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)).continuous.comp
    ((hG.continuous_iteratedFDeriv hk).comp (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd))

end Conformal264083

open Conformal264083

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_264083_R1.H1 := by
  intro n hn g w hg hk hw
  have hn' : 0 < n := by omega
  let i : Fin n := ⟨0, hn'⟩
  have hg' : g = fun c => M (w c) := by funext c x; exact hw c x
  rw [hg'] at hg hk
  have hs (c : Bool) : ContDiff ℝ ∞ (w c) := by
    have he := hg.1 c i i
    change ContDiff ℝ ∞ (fun x => M (w c) x i i) at he
    simp only [mm, D, if_true, mul_one] at he
    have hl := he.log (fun x => Real.exp_ne_zero _)
    simp only [Real.log_exp] at hl
    have heq : w c = fun x => (-1/2 : ℝ) * (-2 * w c x) := by
      funext x; ring
    rw [heq]
    exact contDiff_const.mul hl
  have heq (x : Point n) : Real.log ((1 + ∑ j, (x j)^2) / 2) = roundW x := by
    simp only [roundW, dot, pow_two]
  dsimp only
  simp only [heq]
  change SmoothTopologyPath (fun t c => M (mix (w c) t)) ∧ _
  have hm (t : unitInterval) : SphereMetric (fun c => M (mix (w c) t)) := by
    apply makeMetric _ (fun c => mixSmooth _ (hs c) _)
    intro x hx
    simp only [mix, getOverlap w hg i x hx, roundOverlap x hx]
    ring
  have hc (t : unitInterval) (c : Bool) (x u v : Point n)
      (h : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) :
      (t : ℝ) * curv roundW x u v ≤ curv (mix (w c) t) x u v := by
    have hstart := hk c x u v h
    change 0 ≤ sectionalNumerator (M (w c)) x u v at hstart
    rw [curvature _ (hs c)] at hstart
    have h1 := nonneg_of_mul_nonneg_right hstart (Real.exp_pos _)
    have h2 := loss_nonneg u v (P (w c) x - P roundW x) (gram_pos u v h)
    have ht0 := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    rw [curvMix _ (hs c)]
    linarith [mul_nonneg ht1 h1, mul_nonneg (mul_nonneg ht0 ht1) h2]
  have hr (x u v : Point n) (h : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) :
      0 < curv roundW x u v := by
    rw [curvRound]
    have := dot_nonneg x
    exact mul_pos (by positivity) (gram_pos u v h)
  refine ⟨pathSmooth _ hs, ⟨?_, ?_⟩⟩
  · intro t
    refine ⟨hm t, ?_⟩
    intro c x u v h
    change 0 ≤ sectionalNumerator (M (mix (w c) t)) x u v
    rw [curvature _ (mixSmooth _ (hs c) _)]
    exact mul_nonneg (Real.exp_pos _).le
      ((mul_nonneg t.2.1 (hr x u v h).le).trans (hc t c x u v h))
  · intro t ht c x u v h
    change 0 < sectionalNumerator (M (mix (w c) t)) x u v
    rw [curvature _ (mixSmooth _ (hs c) _)]
    exact mul_pos (Real.exp_pos _) ((mul_pos ht (hr x u v h)).trans_le (hc t c x u v h))
