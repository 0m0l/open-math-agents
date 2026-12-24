import OMAStatements.S_mo_271232

open OMA.S_mo_271232 MulOpposite Matrix

namespace OMA.P_mo_271232

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

lemma cyclicColumn (X Y Z : Mat) (u v s : V)
    (hxy : X * Y - Y * X = Z) (hzx : Z * X - X * Z = Y)
    (fxy : X *ᵥ v - Y *ᵥ u = s) (fzx : Z *ᵥ u - X *ᵥ s = v) :
    X *ᵥ (X *ᵥ u + Y *ᵥ v + Z *ᵥ s) = (X * X + Y * Y + Z * Z) *ᵥ u := by
  have p := congrArg (fun T : Mat => T *ᵥ v) hxy
  have q := congrArg (fun T : Mat => T *ᵥ s) hzx
  simp only [sub_mulVec, ← mulVec_mulVec] at p q
  have q' : X *ᵥ (Z *ᵥ s) = Z *ᵥ (X *ᵥ s) - Y *ᵥ s := by rw [← q]; abel
  have f' : X *ᵥ s = Z *ᵥ u - v := by rw [← fzx]; abel
  simp only [mulVec_add, add_mulVec, ← mulVec_mulVec]
  rw [sub_eq_iff_eq_add.mp p, q', sub_eq_iff_eq_add.mp fxy, f', mulVec_add, mulVec_sub]
  abel

lemma traceBracket (X Y Z : Mat) :
    trace ((X * Y - Y * X) * Z) = trace (X * (Y * Z - Z * Y)) := by
  simp only [sub_mul, mul_sub, trace_sub, Matrix.mul_assoc]
  rw [trace_mul_cycle' X Z Y]

set_option maxHeartbeats 2000000 in
lemma cubeZero (X : Mat) (t1 : trace X = 0) (t2 : trace (X * X) = 0)
    (t3 : trace (X * X * X) = 0) : X * X * X = 0 := by
  have h : (6 : ℝ) • (X * X * X) - (6 * trace X) • (X * X) +
      (3 * (trace X ^ 2 - trace (X * X))) • X =
      (trace X ^ 3 - 3 * trace X * trace (X * X) + 2 * trace (X * X * X)) • (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [trace, Matrix.mul_apply, dotProduct, Fin.sum_univ_three, Matrix.one_apply] <;> ring
  simp only [t1, t2, t3, mul_zero, zero_smul, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), zero_sub, neg_zero, sub_zero, add_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

lemma zeroGenerator (X Y Z : Mat) (hxy : X * Y - Y * X = Z)
    (hyz : Y * Z - Z * Y = X) (hzx : Z * X - X * Z = Y)
    (t : trace (X * X + Y * Y + Z * Z) = 0) : Y = 0 := by
  have tx : trace X = 0 := by rw [← hyz, trace_sub, trace_mul_comm Y Z, sub_self]
  have txy : trace (X * X) = trace (Y * Y) := by
    calc
      _ = trace ((Y * Z - Z * Y) * X) := congrArg (fun A : Mat => trace (A * X)) hyz.symm
      _ = _ := by rw [traceBracket, hzx]
  have txz : trace (Z * Z) = trace (X * X) := by
    calc
      _ = trace ((X * Y - Y * X) * Z) := congrArg (fun A : Mat => trace (A * Z)) hxy.symm
      _ = _ := by rw [traceBracket, hyz]
  have txx : trace (X * X) = 0 := by simp only [trace_add, ← txy, txz] at t; linarith
  have tyxx : trace (Y * (Y * X)) = 0 := by
    have rot : trace ((Y * Z) * (Y * Y)) = trace ((Z * Y) * (Y * Y)) := by
      calc
        _ = trace ((Z * (Y * Y)) * Y) := by rw [Matrix.mul_assoc Y, trace_mul_comm Y]
        _ = _ := congrArg trace (by noncomm_ring)
    rw [← Matrix.mul_assoc, trace_mul_comm, ← hyz, sub_mul, trace_sub, rot, sub_self]
  have txxx : trace (X * X * X) = 0 := by
    have p : Z * (X * X) - X * X * Z = Y * X + X * Y := by
      rw [← hzx]; noncomm_ring
    calc
      _ = trace ((Y * Z - Z * Y) * (X * X)) := by rw [hyz, Matrix.mul_assoc]
      _ = 0 := by rw [traceBracket, p, mul_add, trace_add, trace_mul_cycle' Y X Y, tyxx, add_zero]
  have cx := cubeZero X tx txx txxx
  let D (B : Mat) := X * B - B * X
  have dz : D Z = -Y := by dsimp [D]; rw [← hzx]; abel
  have dn : D (-Y) = -Z := by dsimp [D]; rw [← hxy]; noncomm_ring
  have dnz : D (-Z) = Y := by dsimp [D]; rw [← hzx]; noncomm_ring
  have h : D (D (D (D (D Z)))) = 0 := by
    dsimp [D]
    have p : X * X * X * X * X * Z - 5 * (X * X * X * X * Z * X) +
        10 * (X * X * X * Z * X * X) - 10 * (X * X * Z * (X * X * X)) +
        5 * (X * Z * (X * X * X) * X) - Z * (X * X * X) * X * X = 0 := by
      simp [cx]
    convert p using 1 <;> noncomm_ring
  rwa [dz, dn, dnz, show D Y = Z from hxy, dz, neg_eq_zero] at h

set_option maxHeartbeats 1000000 in
lemma obstruction (X Y Z : Mat) (hxy : X * Y - Y * X = Z)
    (hyz : Y * Z - Z * Y = X) (hzx : Z * X - X * Z = Y)
    (fxy : X *ᵥ ![0,1,0] - Y *ᵥ ![1,0,0] = ![0,0,1])
    (fyz : Y *ᵥ ![0,0,1] - Z *ᵥ ![0,1,0] = ![1,0,0])
    (fzx : Z *ᵥ ![1,0,0] - X *ᵥ ![0,0,1] = ![0,1,0]) : False := by
  let b : V := X *ᵥ ![1,0,0] + Y *ᵥ ![0,1,0] + Z *ᵥ ![0,0,1]
  let C := X * X + Y * Y + Z * Z
  have g0 : X *ᵥ b = C *ᵥ ![1,0,0] := cyclicColumn X Y Z _ _ _ hxy hzx fxy fzx
  have g1 : Y *ᵥ b = C *ᵥ ![0,1,0] := by
    convert cyclicColumn Y Z X _ _ _ hyz hxy fyz fxy using 1 <;>
      simp only [b, C, mulVec_add, add_mulVec] <;> abel
  have g2 : Z *ᵥ b = C *ᵥ ![0,0,1] := by
    convert cyclicColumn Z X Y _ _ _ hzx hyz fzx fyz using 1 <;>
      simp only [b, C, mulVec_add, add_mulVec] <;> abel
  have hx : trace X = 0 := by rw [← hyz, trace_sub, trace_mul_comm Y Z, sub_self]
  have hy : trace Y = 0 := by rw [← hzx, trace_sub, trace_mul_comm Z X, sub_self]
  have hz : trace Z = 0 := by rw [← hxy, trace_sub, trace_mul_comm X Y, sub_self]
  have t : trace C = 0 := by
    have a0 := congrFun g0 0
    have a1 := congrFun g1 1
    have a2 := congrFun g2 2
    have xy0 := congrFun fxy 0
    have xy1 := congrFun fxy 1
    have yz1 := congrFun fyz 1
    have yz2 := congrFun fyz 2
    have zx0 := congrFun fzx 0
    have zx2 := congrFun fzx 2
    simp [trace, mulVec_apply, dotProduct, Fin.sum_univ_three] at a0 a1 a2 xy0 xy1 yz1 yz2 zx0 zx2 hx hy hz ⊢
    linear_combination -a0 - a1 - a2 + b 0 * (hx - xy1 + zx2) +
      b 1 * (hy + xy0 - yz2) + b 2 * (hz + yz1 - zx0)
  have y0 := zeroGenerator X Y Z hxy hyz hzx t
  have z0 : Z = 0 := by rw [← hxy, y0, mul_zero, zero_mul, sub_self]
  have x0 : X = 0 := by rw [← hyz, y0, mul_zero, zero_mul, sub_self]
  have f := congrFun fxy 2
  simp only [x0, y0, zero_mulVec, sub_self] at f
  change (0 : ℝ) = 1 at f
  exact zero_ne_one f

end OMA.P_mo_271232

open OMA.P_mo_271232

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_271232.main := by
  intro A M _ _ _ _ _ h x y z d P L e w hi hh hp hl hd dh hw eh ep wx wy wz span pxy pyz pzx
  let D (a : A) (m : M) := a • m - op a • m
  have dl (a : A) (m : M) : D a m = h • L a m := hl a m
  have hleft (a : A) (m : M) : a • (h • m) = h • (a • m) := by
    rw [← hh m, smul_comm a (op h), hh]
  have hright (a : A) (m : M) : op a • (h • m) = h • (op a • m) := (smul_comm h (op a) m).symm
  have slide (a : A) (m : M) : D a (h • m) = h • D a m := by
    simp only [D, hleft, hright, smul_sub]
  have lh (a : A) (m : M) : L a (h • m) = h • L a m := by
    apply hi
    exact (dl a _).symm.trans ((slide a m).trans (congrArg (fun n : M => h • n) (dl a m)))
  have la (a : A) (m n : M) : L a (m + n) = L a m + L a n := by
    apply hi
    dsimp only
    rw [smul_add, ← dl, ← dl, ← dl]
    simp only [D, smul_add]
    abel
  have ls (a b : A) (m : M) : L a (b • m) = P a b • m + b • L a m := by
    apply hi
    dsimp only
    rw [smul_add, ← hleft b (L a m), ← dl, ← mul_smul h (P a b), ← hp, ← dl]
    simp only [D, sub_smul, mul_smul, smul_sub, ← smul_comm b (op a)]
    abel
  have ld (a b : A) (m : M) : L (a + b) m = L a m + L b m := by
    apply hi
    dsimp only
    rw [smul_add, ← dl, ← dl, ← dl]
    simp only [D, op_add, add_smul]
    abel
  have lhr (r : A) (m : M) : L (h * r) m = h • L r m := by
    apply hi
    change h • L (h * r) m = h • (h • L r m)
    rw [← dl (h * r), ← dl r]
    simp only [D, op_mul, mul_smul, hh, hright, smul_sub]
  have jac (a b : A) (m : M) : L a (L b m) - L b (L a m) = L (P a b) m := by
    apply hi
    dsimp only
    rw [smul_sub, ← dl, ← dl, ← lhr, ← hp]
    apply hi
    dsimp only
    rw [smul_sub, ← slide, ← slide, ← dl, ← dl, ← dl]
    simp only [D, op_sub, op_mul, sub_smul, mul_smul, smul_sub,
      ← smul_comm b (op a), ← smul_comm a (op b)]
    abel
  have w0 (m : M) : w (h • m) = 0 := by simp [hw, eh]
  have wl (a b : A) (m : M) : w (L a (b • m)) = e b • w (L a m) := by
    simp [ls, hw, ep]
  have wp (a b c : A) (p : ∃ r, P a b = c + h * r) (m : M) :
      w (L (P a b) m) = w (L c m) := by
    obtain ⟨r, pr⟩ := p
    rw [pr, ld, map_add, lhr, w0, add_zero]
  have wd (a b c : A) (p : ∃ r, P a b = c + h * r) :
      w (L a (d b)) - w (L b (d a)) = w (d c) := by
    obtain ⟨r, pr⟩ := p
    have ee : L a (d b) - L b (d a) = d (P a b) := by
      apply hi
      dsimp only
      rw [smul_sub, ← hl, ← hl, ← dh, ← hp, map_sub, hd, hd]
      abel
    rw [← map_sub, ee, pr, map_add, dh, map_add, w0, add_zero]
  let T (a : A) : Mat := fun i j => w (L a (![d x, d y, d z] j)) i
  have ww (j : Fin 3) : w (![d x, d y, d z] j) = Pi.single j 1 := by
    fin_cases j <;> ext k <;> fin_cases k <;> simp [wx, wy, wz, Pi.single_apply]
  have basis (a : A) (j : Fin 3) :
      T a *ᵥ w (![d x, d y, d z] j) = w (L a (![d x, d y, d z] j)) := by
    rw [ww, mulVec_single_one]
    rfl
  have act (a : A) (m : M) : T a *ᵥ w m = w (L a m) := by
    obtain ⟨k, l, n, r, hm⟩ := span m
    have ex : T a *ᵥ w (d x) = w (L a (d x)) := basis a 0
    have ey : T a *ᵥ w (d y) = w (L a (d y)) := basis a 1
    have ez : T a *ᵥ w (d z) = w (L a (d z)) := basis a 2
    rw [hm]
    simp only [map_add, la, lh, w0, add_zero, wl, hw, mulVec_add, mulVec_smul, ex, ey, ez]
  have bracket (a b c : A) (p : ∃ r, P a b = c + h * r) : T a * T b - T b * T a = T c := by
    ext i j
    have r : (T a * T b - T b * T a) *ᵥ w (![d x, d y, d z] j) =
        T c *ᵥ w (![d x, d y, d z] j) := by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, act, act, act, act, act,
        ← map_sub, jac, wp a b c p]
    simpa only [ww, mulVec_single_one, Matrix.col_apply] using congrFun r i
  apply obstruction (T x) (T y) (T z) (bracket x y z pxy) (bracket y z x pyz) (bracket z x y pzx)
  · rw [← wy, ← wx, act, act, wd x y z pxy, wz]
  · rw [← wz, ← wy, act, act, wd y z x pyz, wx]
  · rw [← wx, ← wz, act, act, wd z x y pzx, wy]
