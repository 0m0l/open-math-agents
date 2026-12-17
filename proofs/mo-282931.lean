import OMAStatements.S_mo_282931

open OMA.S_mo_282931

namespace OMA.P_mo_282931

private def x : V := (1, 0, 0, 0)
private def y : V := (0, 1, 0, 0)
private def z : V := (0, 0, 1, 0)
private def w : V := (0, 0, 0, 1)

private lemma coords {A : Type} [AddCommGroup A] [Module ℂ A]
    (e : V →ₗ[ℂ] A) (u : V) :
    e u = u.1 • e x + u.2.1 • e y + u.2.2.1 • e z + u.2.2.2 • e w := by
  have h : u = u.1 • x + u.2.1 • y + u.2.2.1 • z + u.2.2.2 • w := by
    ext <;> simp [x, y, z, w]
  exact (congrArg e h).trans (by simp)

private lemma noEngelProduct {A : Type} [NonUnitalRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (e : V ≃ₗ[ℂ] A)
    (h : ∀ u v, e (engelBracket u v) = e u * e v - e v * e u) : False := by
  let X := e x
  let Y := e y
  let Z := e z
  let W := e w
  have hW : W ≠ 0 := by
    intro he
    have hw : w = 0 := e.injective (by simpa [W] using he)
    have := congrArg (fun u : V => u.2.2.2) hw
    norm_num [w] at this
  have hXY : X * Y - Y * X = Z := by
    rw [← h x y]
    simp [engelBracket, x, y, Z, z]
  have hXZ : X * Z - Z * X = W := by
    rw [← h x z]
    simp [engelBracket, x, z, W, w]
  have hYZ : Y * Z = Z * Y := by
    apply sub_eq_zero.mp
    rw [← h y z]
    simp [engelBracket, y, z]
  have hcenter (u : A) : u * W = W * u := by
    obtain ⟨v, rfl⟩ := e.surjective u
    apply sub_eq_zero.mp
    rw [← h v w]
    simp [engelBracket, w]
  have brX (u : V) : e (engelBracket x u) = u.2.1 • Z + u.2.2.1 • W := by
    have hv : engelBracket x u = u.2.1 • z + u.2.2.1 • w := by
      ext <;> simp [engelBracket, x, z, w]
    rw [hv, map_add, map_smul, map_smul]
  have brY (u : V) : e (engelBracket u y) = u.1 • Z := by
    have hv : engelBracket u y = u.1 • z := by
      ext <;> simp [engelBracket, y, z]
    rw [hv, map_smul]
  have brZ (u : V) : e (engelBracket u z) = u.1 • W := by
    have hv : engelBracket u z = u.1 • w := by
      ext <;> simp [engelBracket, z, w]
    rw [hv, map_smul]
  have linSep {a b : ℂ} (hab : a • Z + b • W = 0) : a = 0 ∧ b = 0 := by
    have hv : a • z + b • w = 0 := e.injective (by simpa [Z, W] using hab)
    exact ⟨by simpa [z, w] using congrArg (fun u : V => u.2.2.1) hv,
      by simpa [z, w] using congrArg (fun u : V => u.2.2.2) hv⟩
  let q := e.symm (X * X)
  have hq : e q = X * X := e.apply_symm_apply _
  have hqbr : q.2.1 • Z + q.2.2.1 • W = 0 := by
    rw [← brX, h, hq, sub_eq_zero]
    exact (mul_assoc X X X).symm
  obtain ⟨hqb, hqc⟩ := linSep hqbr
  let a := q.1
  let b := q.2.2.2
  have hXX : X * X = a • X + b • W := by
    simpa [X, Y, Z, W, hqb, hqc, a, b, hq] using coords e.toLinearMap q
  have habZ : X * Z + Z * X = a • Z := by
    calc
      X * Z + Z * X = (X * X) * Y - Y * (X * X) := by rw [← hXY]; noncomm_ring
      _ = a • Z := by rw [← hq, ← h, brY]
  have habW : X * W + W * X = a • W := by
    calc
      X * W + W * X = (X * X) * Z - Z * (X * X) := by rw [← hXZ]; noncomm_ring
      _ = a • W := by rw [← hq, ← h, brZ]
  have hXW : X * W = (a / 2) • W := by
    rw [← hcenter X] at habW
    linear_combination (norm := module) (1 / 2 : ℂ) • habW
  have hXz : X * Z = (a / 2) • Z + (1 / 2 : ℂ) • W := by
    linear_combination (norm := module) (1 / 2 : ℂ) • habZ + (1 / 2 : ℂ) • hXZ
  have hZW : Z * W = 0 := by
    calc
      Z * W = (X * W) * Y - Y * (X * W) := by
        rw [← hXY, sub_mul, mul_assoc X Y W, hcenter Y, ← mul_assoc X W Y, mul_assoc Y X W]
      _ = 0 := by rw [hXW, smul_mul_assoc, mul_smul_comm, hcenter Y, sub_self]
  have ha : a = 0 := by
    have H : (X * X) * Z = X * (X * Z) := mul_assoc X X Z
    nth_rw 1 [hXX] at H
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, ← hcenter Z, hZW, smul_zero,
      add_zero] at H
    nth_rw 2 [hXz] at H
    rw [mul_add, mul_smul_comm, mul_smul_comm, hXW, hXz] at H
    have hh : ((a * a / 4) : ℂ) • Z + (0 : ℂ) • W = 0 := by
      linear_combination (norm := module) H
    exact mul_self_eq_zero.mp (by have := (linSep hh).1; linear_combination 4 * this)
  have hXX' : X * X = b • W := by simpa [ha] using hXX
  have hXz' : X * Z = (1 / 2 : ℂ) • W := by simpa [ha] using hXz
  have hXW' : X * W = 0 := by simpa [ha] using hXW
  let r := e.symm (X * Y)
  have hr : e r = X * Y := e.apply_symm_apply _
  have hrbr : r.2.1 • Z + (r.2.2.1 - 1 / 2) • W = 0 := by
    rw [sub_smul, ← add_sub_assoc, ← brX, h, hr]
    have hs : X * (X * Y) - (X * Y) * X = X * Z := by rw [← hXY]; noncomm_ring
    rw [hs, hXz', sub_self]
  obtain ⟨hrb, hrc⟩ := linSep hrbr
  let c := r.1
  let d := r.2.2.2
  have hXY' : X * Y = c • X + (1 / 2 : ℂ) • Z + d • W := by
    simpa [X, Y, Z, W, hrb, sub_eq_zero.mp hrc, c, d, hr] using coords e.toLinearMap r
  have hWY : W * Y = c • W := by
    calc
      W * Y = (X * Y) * Z - Z * (X * Y) := by rw [← hXZ, sub_mul, mul_assoc X Z Y, ← hYZ, ← mul_assoc X Y Z, mul_assoc Z X Y]
      _ = c • W := by rw [← hr, ← h, brZ]
  have H : (X * X) * Y = X * (X * Y) := mul_assoc X X Y
  nth_rw 1 [hXX'] at H
  nth_rw 1 [hXY'] at H
  rw [smul_mul_assoc, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
    hXX', hXz', hXW', smul_zero, add_zero, hWY] at H
  have hzero : (1 / 4 : ℂ) • W = 0 := by linear_combination (norm := module) -H
  exact hW ((smul_eq_zero.mp hzero).resolve_left (by norm_num))


private lemma quadraticCurve {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c a b : F) : HasDerivAt (fun t : ℂ => c + t • a + t ^ 2 • b) a 0 := by
  have hi : HasDerivAt (fun t : ℂ => t) 1 0 := hasDerivAt_id' _
  have hab := (((hasDerivAt_const (0 : ℂ) c).add (hi.smul_const a)).add
    ((hi.pow 2).smul_const b))
  change HasDerivAt (fun t : ℂ => c + t • a + t ^ 2 • b) _ 0 at hab
  simpa using hab

private noncomputable def leftTangent (u v : V) : V :=
  (v.1, v.2.1, v.2.2.1 + u.1 * v.2.1,
    v.2.2.2 + u.1 * v.2.2.1 + u.1 ^ 2 / 2 * v.2.1)

private def rightTangent (u v : V) : V :=
  (v.1, v.2.1, v.2.2.1 + v.1 * u.2.1,
    v.2.2.2 + v.1 * u.2.2.1)

private lemma leftCurve (u v : V) :
    HasDerivAt (fun t : ℂ => engelMul u (t • v)) (leftTangent u v) 0 := by
  apply (quadraticCurve u (leftTangent u v) 0).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  ext <;> simp [engelMul, leftTangent, smul_eq_mul] <;> ring

private lemma rightCurve (u v : V) :
    HasDerivAt (fun t : ℂ => engelMul (t • v) u) (rightTangent u v) 0 := by
  apply (quadraticCurve u (rightTangent u v)
    (0, 0, 0, v.1 ^ 2 / 2 * u.2.1)).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  ext <;> simp [engelMul, rightTangent, smul_eq_mul] <;> ring

private lemma tangentBracket {A : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (f : V → A) (hf : ContDiff ℂ 2 f)
    (hm : ∀ u v, f (engelMul u v) = f u + f v + f u * f v) :
    ∀ u v, fderiv ℂ f 0 (engelBracket u v) =
      fderiv ℂ f 0 u * fderiv ℂ f 0 v - fderiv ℂ f 0 v * fderiv ℂ f 0 u := by
  let D := fderiv ℂ f
  have hF (u : V) : HasFDerivAt f (D u) u :=
    (hf.differentiable (by norm_num) u).hasFDerivAt
  have hs (u : V) : HasDerivAt (fun t : ℂ => t • u) u 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).smul_const u
  have hfs (u : V) : HasDerivAt (fun t : ℂ => f (t • u)) (D 0 u) 0 := by
    exact (hF 0).comp_hasDerivAt_of_eq 0 (hs u) (by simp)
  have mulLeft (c : A) (v : V) :
      HasDerivAt (fun t : ℂ => c * f (t • v)) (c * D 0 v) 0 :=
    ((ContinuousLinearMap.mul ℂ A) c).hasFDerivAt.comp_hasDerivAt 0 (hfs v)
  have mulRight (c : A) (v : V) :
      HasDerivAt (fun t : ℂ => f (t • v) * c) (D 0 v * c) 0 :=
    ((ContinuousLinearMap.mul ℂ A).flip c).hasFDerivAt.comp_hasDerivAt 0 (hfs v)
  have diff (u v : V) :
      D u (leftTangent u v - rightTangent u v) = f u * D 0 v - D 0 v * f u := by
    have hl := (hF u).comp_hasDerivAt_of_eq 0 (leftCurve u v) (by
      ext <;> simp [engelMul])
    have hr := (hF u).comp_hasDerivAt_of_eq 0 (rightCurve u v) (by
      ext <;> simp [engelMul])
    have hl' := ((hasDerivAt_const (0 : ℂ) (f u)).add (hfs v)).add (mulLeft (f u) v)
    have hr' := ((hfs v).add (hasDerivAt_const (0 : ℂ) (f u))).add (mulRight (f u) v)
    have eql := hl.unique (hl'.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => hm u (t • v)))
    have eqr := hr.unique (hr'.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => hm (t • v) u))
    rw [map_sub, eql, eqr]
    abel
  intro u v
  let B := engelBracket u v
  let C : V := (0, 0, 0, u.1 ^ 2 / 2 * v.2.1)
  have hcurve (t : ℂ) :
      leftTangent (t • u) v - rightTangent (t • u) v = t • B + t ^ 2 • C := by
    ext <;> simp [leftTangent, rightTangent, B, C, engelBracket, smul_eq_mul] <;> ring
  have hD : DifferentiableAt ℂ D 0 :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) 0
  have hd := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hs u) (by simp)
  have hc : HasDerivAt (fun t : ℂ => t • B + t ^ 2 • C) B 0 := by
    simpa using quadraticCurve 0 B C
  have hleft := hd.clm_apply hc
  have hright := (mulRight (D 0 v) u).sub (mulLeft (D 0 v) u)
  have heq := hleft.unique (hright.congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun t => by
      change D (t • u) (t • B + t ^ 2 • C) =
        f (t • u) * D 0 v - D 0 v * f (t • u)
      rw [← hcurve]
      exact diff (t • u) v))
  simpa [B, D] using heq

end OMA.P_mo_282931

open OMA.P_mo_282931 in
theorem OMA.solution : type_of% @OMA.S_mo_282931.main := by
  have hcoord : Function.LeftInverse engelCoordinates engelMatrix := by
    intro u
    rfl
  have hrange : Set.range engelMatrix = {m | engelMatrix (engelCoordinates m) = m} := by
    ext m
    constructor
    · rintro ⟨u, rfl⟩
      exact congrArg engelMatrix (hcoord u)
    · intro hm
      exact ⟨engelCoordinates m, hm⟩
  have hmatrix : Continuous engelMatrix := by
    apply continuous_matrix
    intro i j
    have ha : Continuous (fun u : V => u.1) := continuous_fst
    have hb : Continuous (fun u : V => u.2.1) := continuous_snd.fst
    have hc : Continuous (fun u : V => u.2.2.1) := continuous_snd.snd.fst
    have hd : Continuous (fun u : V => u.2.2.2) := continuous_snd.snd.snd
    have hsq : Continuous (fun u : V => u.1 ^ 2 / 2) := (ha.pow 2).div_const 2
    fin_cases i <;> fin_cases j <;>
      first | exact continuous_const | exact ha | exact hb | exact hc | exact hd | exact hsq
  have hcoords : Continuous engelCoordinates := by
    have entry (i j : Fin 4) : Continuous (fun m : Matrix (Fin 4) (Fin 4) ℂ => m i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact (entry 0 1).prodMk ((entry 2 3).prodMk ((entry 1 3).prodMk (entry 0 3)))
  refine ⟨hcoord.injective, ?_, ?_, hrange, ?_, isConnected_range hmatrix, ?_, ?_, ?_⟩
  · intro u v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [engelMatrix, engelMul, Matrix.mul_apply,
      Fin.sum_univ_four] <;> ring
  · intro u i j
    fin_cases i <;> fin_cases j <;> simp [engelMatrix]
  · rw [hrange]
    exact isClosed_eq (hmatrix.comp hcoords) continuous_id
  · intro u v w
    ext <;> simp [engelMul] <;> ring
  · intro u
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [engelMul, engelInv] <;> ring
  · intro A _ _ _ _ f hf hg hm
    let D := fderiv ℂ (f : V → A) 0
    let E := fderiv ℂ (f.symm : A → V) (f 0)
    have hD : HasFDerivAt (f : V → A) D 0 :=
      (hf.differentiable (by norm_num) 0).hasFDerivAt
    have hE : HasFDerivAt (f.symm : A → V) E (f 0) := hg.hasFDerivAt
    have hED : E.comp D = ContinuousLinearMap.id ℂ V := by
      have hc := (hE.comp 0 hD).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => (f.symm_apply_apply x).symm)
      exact hc.unique (hasFDerivAt_id _)
    have hDE : D.comp E = ContinuousLinearMap.id ℂ A := by
      have hD' : HasFDerivAt (f : V → A) D (f.symm (f 0)) := by
        simpa only [f.symm_apply_apply] using hD
      have hc := (hD'.comp (f 0) hE).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => (f.apply_symm_apply u).symm)
      exact hc.unique (hasFDerivAt_id _)
    let e : V ≃ₗ[ℂ] A :=
      { D.toLinearMap with
        invFun := E
        left_inv := fun x => DFunLike.congr_fun hED x
        right_inv := fun u => DFunLike.congr_fun hDE u }
    exact noEngelProduct e (tangentBracket f hf hm)
