import OMAStatements.S_mo_299838
import Mathlib

-- Problem: mo-299838
-- Upstream: https://mathoverflow.net/questions/299838
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P299838

abbrev inst (R : S_mo_299838.CommRing) : _root_.CommRing R.carrier where
  nsmul := letI : Zero R.carrier := ⟨R.zero⟩; letI : Add R.carrier := ⟨R.add⟩; nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := letI : Zero R.carrier := ⟨R.zero⟩; letI : Add R.carrier := ⟨R.add⟩
    letI : Neg R.carrier := ⟨R.neg⟩; zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub := fun a b => R.add a (R.neg b)
  sub_eq_add_neg := fun _ _ => rfl
  zero := R.zero
  one := R.one
  add := R.add
  neg := R.neg
  mul := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  neg_add_cancel := R.add_left_neg
  add_comm := R.add_comm
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib := R.right_distrib
  zero_mul := fun a => by
    change R.mul R.zero a = R.zero
    have h1 := R.right_distrib R.zero R.zero a
    rw [R.zero_add] at h1
    have h2 := congrArg (R.add (R.neg (R.mul R.zero a))) h1
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
    exact h2.symm
  mul_zero := fun a => by
    change R.mul a R.zero = R.zero
    have h1 := R.left_distrib a R.zero R.zero
    rw [R.zero_add] at h1
    have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
    exact h2.symm

def ev (R : S_mo_299838.CommRing) (f : S_mo_299838.FPS R) (n : Nat) : R.carrier := f n

def toPS (R : S_mo_299838.CommRing) (f : S_mo_299838.FPS R) :
    (letI := inst R; PowerSeries R.carrier) :=
  letI := inst R; PowerSeries.mk (ev R f)

theorem coeff_toPS (R : S_mo_299838.CommRing) (f : S_mo_299838.FPS R) (n : Nat) :
    (letI := inst R; PowerSeries.coeff n (toPS R f) = ev R f n) := by
  letI := inst R
  exact PowerSeries.coeff_mk n (ev R f)

theorem cauchy (R : S_mo_299838.CommRing) (f g : Nat → R.carrier) (n k : Nat) :
    S_mo_299838.cauchySum R f g n k =
      (letI := inst R; ∑ i ∈ Finset.range (k + 1), f i * g (n - i)) := by
  letI := inst R
  induction k with
  | zero =>
    rw [Finset.sum_range_one]
    rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem mk_mul (R : S_mo_299838.CommRing) (f g : S_mo_299838.FPS R) :
    (letI := inst R; toPS R (S_mo_299838.fpsMul R f g) = toPS R f * toPS R g) := by
  letI := inst R
  ext n
  rw [coeff_toPS, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_toPS]
  exact cauchy R f g n n

theorem mk_one (R : S_mo_299838.CommRing) :
    (letI := inst R; toPS R (S_mo_299838.fpsOne R) = 1) := by
  letI := inst R
  ext n
  rw [coeff_toPS, PowerSeries.coeff_one]
  cases n <;> rfl

theorem mk_inj (R : S_mo_299838.CommRing) (f g : S_mo_299838.FPS R)
    (h : toPS R f = toPS R g) : f = g := by
  letI := inst R
  funext n
  have h2 := congrArg (PowerSeries.coeff n) h
  rw [coeff_toPS, coeff_toPS] at h2
  exact h2

theorem geom (R : S_mo_299838.CommRing) (a : R.carrier) :
    S_mo_299838.fpsMul R (S_mo_299838.fpsLinear R a) (S_mo_299838.fpsGeom R a)
      = S_mo_299838.fpsOne R := by
  letI := inst R
  apply mk_inj
  rw [mk_mul, mk_one]
  have h1 : toPS R (S_mo_299838.fpsLinear R a) = 1 - PowerSeries.C a * PowerSeries.X := by
    ext n
    rw [coeff_toPS, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
      PowerSeries.coeff_X]
    rcases n with _ | _ | n
    · simp; rfl
    · simp; rfl
    · simp; rfl
  rw [h1, sub_mul, one_mul, mul_assoc]
  ext n
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, coeff_toPS]
  rcases n with _ | n
  · simp; rfl
  · rw [PowerSeries.coeff_succ_X_mul, coeff_toPS]
    have : ev R (S_mo_299838.fpsGeom R a) (n + 1) = ev R (S_mo_299838.fpsGeom R a) n * a := rfl
    rw [this]
    simp [mul_comm]

theorem idem (G : S_mo_299838.Grp) (a : G.carrier) (h : a = G.mul a a) : a = G.one := by
  have h2 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, G.inv_mul, G.one_mul] at h2
  exact h2.symm

theorem conj_comm (T : S_mo_299838.CommGrp) (t a : T.carrier) :
    a = T.mul (T.mul t a) (T.inv t) := by
  rw [T.mul_comm t, T.mul_assoc, T.mul_inv, T.mul_one]

theorem conj_mul (G : S_mo_299838.Grp) (p x : G.carrier) :
    G.mul p x = G.mul (G.mul (G.mul p x) (G.inv p)) p := by
  rw [G.mul_assoc (G.mul p x), G.inv_mul, G.mul_one]

theorem lparam_ext {W : S_mo_299838.Grp} {A : S_mo_299838.TorusDualAction W}
    (x y : S_mo_299838.LParam A) (h : ∀ w, (x.hom.toFun w).1 = (y.hom.toFun w).1) : x = y := by
  obtain ⟨⟨f, f1, f2⟩, hf⟩ := x
  obtain ⟨⟨g, g1, g2⟩, hg⟩ := y
  have : f = g := by
    funext w
    exact Prod.ext (h w) ((hf w).trans (hg w).symm)
  subst this
  rfl

theorem p1 (W : S_mo_299838.Grp) (A : S_mo_299838.TorusDualAction W) :
    ∃ e : S_mo_299838.LParam A → S_mo_299838.Cocycle1 A, S_mo_299838.IsBijective e := by
  refine ⟨fun φ => ⟨fun w => (φ.hom.toFun w).1, fun w1 w2 => ?_⟩, ?_, ?_⟩
  · rw [φ.hom.map_mul]
    change A.T_hat.mul _ (A.act (φ.hom.toFun w1).2 _) = _
    rw [φ.proj_eq_id]
  · intro x y h
    exact lparam_ext x y (fun w => congrFun (congrArg S_mo_299838.Cocycle1.toFun h) w)
  · intro c
    refine ⟨⟨⟨fun w => (c.toFun w, w), ?_, ?_⟩, fun _ => rfl⟩, rfl⟩
    · refine Prod.ext ?_ rfl
      apply idem A.T_hat.toGrp
      have := c.cocycle_law W.one W.one
      rw [W.one_mul, A.act_one_grp] at this
      exact this
    · intro a b
      exact Prod.ext (c.cocycle_law a b) rfl

theorem p2 (W : S_mo_299838.Grp) (T : S_mo_299838.CommGrp) :
    ∃ e : S_mo_299838.LParamClass (S_mo_299838.splitTorusAction W T) →
      S_mo_299838.GrpHom W T.toGrp, S_mo_299838.IsBijective e := by
  refine ⟨Quot.lift (fun φ => ⟨fun w => (φ.hom.toFun w).1, ?_, fun a b => ?_⟩) ?_, ?_, ?_⟩
  · rw [φ.hom.map_one]; rfl
  · rw [φ.hom.map_mul]; rfl
  · rintro x y ⟨t, ht⟩
    have : x = y := by
      apply lparam_ext
      intro w
      rw [ht w]
      exact conj_comm T t _
    rw [this]
  · intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    intro h
    exact congrArg _ (lparam_ext _ _ (fun w => congrFun (congrArg S_mo_299838.GrpHom.toFun h) w))
  · intro c
    refine ⟨Quot.mk _ ⟨⟨fun w => (c.toFun w, w), ?_, ?_⟩, fun _ => rfl⟩, rfl⟩
    · exact Prod.ext c.map_one rfl
    · intro a b
      exact Prod.ext (c.map_mul a b) rfl

theorem p3 (W : S_mo_299838.Grp) (A : S_mo_299838.TorusDualAction W)
    (R : S_mo_299838.CommRing) (r : S_mo_299838.Rep (S_mo_299838.lGroup A) R)
    (φ1 φ2 : S_mo_299838.LParam A) (h : S_mo_299838.LParamConj A φ1 φ2) :
    S_mo_299838.RepIso (S_mo_299838.pullbackRep r φ1) (S_mo_299838.pullbackRep r φ2) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨r.mat (t, W.one), r.mat ((S_mo_299838.lGroup A).inv (t, W.one)), ?_, ?_, ?_⟩
  · exact (r.mat_mul _ _).symm.trans
      ((congrArg r.mat ((S_mo_299838.lGroup A).mul_inv _)).trans r.mat_one)
  · exact (r.mat_mul _ _).symm.trans
      ((congrArg r.mat ((S_mo_299838.lGroup A).inv_mul _)).trans r.mat_one)
  · intro w
    refine (r.mat_mul _ _).symm.trans ((congrArg r.mat ?_).trans (r.mat_mul _ _))
    rw [ht w]
    exact conj_mul (S_mo_299838.lGroup A) _ _

theorem p5 (R : S_mo_299838.CommRing) (l1 l2 : List (Bool × R.carrier)) :
    S_mo_299838.splitTorusL R (l1 ++ l2) =
      S_mo_299838.fpsMul R (S_mo_299838.splitTorusL R l1) (S_mo_299838.splitTorusL R l2) := by
  letI := inst R
  induction l1 with
  | nil =>
    apply mk_inj
    rw [mk_mul]
    change _ = toPS R (S_mo_299838.fpsOne R) * _
    rw [mk_one, one_mul]
    rfl
  | cons p l ih =>
    obtain ⟨b, a⟩ := p
    change S_mo_299838.fpsMul R _ (S_mo_299838.splitTorusL R (l ++ l2)) =
      S_mo_299838.fpsMul R (S_mo_299838.fpsMul R _ _) _
    rw [ih]
    apply mk_inj
    simp only [mk_mul, mul_assoc]

theorem p6 (R : S_mo_299838.CommRing) (l : List R.carrier) :
    S_mo_299838.fpsMul R (S_mo_299838.eulerPoly R l)
      (S_mo_299838.splitTorusL R (l.map (fun a => (true, a)))) = S_mo_299838.fpsOne R := by
  letI := inst R
  induction l with
  | nil =>
    apply mk_inj
    rw [mk_mul]
    change toPS R (S_mo_299838.fpsOne R) * toPS R (S_mo_299838.fpsOne R) = _
    rw [mk_one, one_mul]
  | cons a l ih =>
    change S_mo_299838.fpsMul R (S_mo_299838.fpsMul R _ _)
      (S_mo_299838.fpsMul R (S_mo_299838.fpsGeom R a) _) = _
    have h1 := congrArg (toPS R) ih
    have h2 := congrArg (toPS R) (geom R a)
    apply mk_inj
    rw [mk_mul, mk_one] at h1 h2
    rw [mk_mul, mk_mul, mk_mul, mk_one, mul_mul_mul_comm, h1, h2, one_mul]

end OMA.P299838

theorem OMA.solution : type_of% @OMA.S_mo_299838.main := by
  refine ⟨OMA.P299838.p1, OMA.P299838.p2, OMA.P299838.p3, ?_, ?_⟩
  · intro W R A F
    refine ⟨fun c r => Quot.lift (fun φ => F.L_factor (OMA.S_mo_299838.pullbackRep r φ))
        (fun x y h => F.L_iso_inv _ _ (OMA.P299838.p3 _ A R r x y h)) c,
      fun c r => Quot.lift (fun φ => F.eps_factor (OMA.S_mo_299838.pullbackRep r φ))
        (fun x y h => F.eps_iso_inv _ _ (OMA.P299838.p3 _ A R r x y h)) c,
      fun φ r => ⟨rfl, rfl⟩, ?_⟩
    intro c r1 r2
    induction c using Quot.ind with
    | mk φ =>
      exact ⟨F.L_direct_sum (OMA.S_mo_299838.pullbackRep r1 φ) (OMA.S_mo_299838.pullbackRep r2 φ),
        F.eps_direct_sum (OMA.S_mo_299838.pullbackRep r1 φ) (OMA.S_mo_299838.pullbackRep r2 φ)⟩
  · intro R
    exact ⟨fun a => ⟨OMA.P299838.geom R a, rfl⟩, OMA.P299838.p5 R, OMA.P299838.p6 R⟩
