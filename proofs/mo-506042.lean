import OMAStatements.S_mo_506042
import Mathlib

-- Problem: mo-506042
-- Upstream: https://mathoverflow.net/questions/506042
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_506042
open OMA.S_mo_506042

abbrev Z : AbGroup :=
  ⟨ℤ, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_comm, neg_add_cancel⟩
abbrev P : AbGroup :=
  ⟨ℤ × ℤ, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_comm, neg_add_cancel⟩
def ident (A : AbGroup) : AbHom A A := ⟨id, rfl, fun _ _ => rfl⟩
def inc : AbHom Z P := ⟨fun x => (x, 0), rfl, fun _ _ => rfl⟩
def fst : AbHom P Z := ⟨Prod.fst, rfl, fun _ _ => rfl⟩
def snd : AbHom P Z := ⟨Prod.snd, rfl, fun _ _ => rfl⟩
def proj : AbHom P P := ⟨fun x => (x.1, 0), rfl, fun _ _ => rfl⟩
def model : QuillenGysinSetup where
  hPt _ := Z
  hBZ _ := P
  hDL _ := P
  hSL _ := P
  hPairL _ := P
  hD0 _ := Z
  hS0 _ := P
  hPair0 _ := Z
  onePt := 1
  mul0Pt _ _ x := x
  one_mul0Pt _ _ := rfl
  mul0BZ _ _ x := (x.1, 0)
  mul2BZ _ _ x := (0, x.2)
  relMulL _ _ x := x
  relMul0 _ _ x := x
  cStar _ := inc
  pStar _ := fst
  pStar_cStar _ _ := rfl
  piDL _ := ident P
  zL _ := ident P
  zL_piDL _ _ := rfl
  piDL_zL _ _ := rfl
  iL _ := proj
  jL _ := ⟨fun x => (0, x.2), rfl, fun _ _ => rfl⟩
  deltaL _ := ⟨fun x => (x.2, 0), rfl, fun _ _ => rfl⟩
  bL _ := fst
  bL_section _ _ := rfl
  piD0 _ := ident Z
  z0 _ := ident Z
  z0_piD0 _ _ := rfl
  piD0_z0 _ _ := rfl
  i0 _ := inc
  j0 _ := ⟨fun _ => 0, rfl, fun _ _ => rfl⟩
  delta0 _ := snd
  b0 _ := fst
  b0_section _ _ := rfl
  pTildePairStar _ := fst
  uL := (1, 1)
  u0 := 1
  thom_natural := rfl
  thomInvL _ := ident P
  thomInvL_left _ _ := rfl
  thomInvL_right _ _ := rfl
  thomInv0 _ := ident Z
  thomInv0_left _ _ := rfl
  thomInv0_right _ _ := rfl
  zL_jL_relMulL _ _ _ := rfl
  deltaL_iL _ _ := rfl
  exact_L_at_Pair _ w := by
    constructor
    · intro h
      exact ⟨(0, w.1), Prod.ext rfl (congrArg Prod.snd h).symm⟩
    · rintro ⟨s, rfl⟩
      rfl
  exact_0_at_S0 _ s := by
    constructor
    · intro h
      exact ⟨s.1, Prod.ext rfl h.symm⟩
    · rintro ⟨d, rfl⟩
      rfl
  exact_0_at_Pair _ w := ⟨fun _ => ⟨(0,w), rfl⟩, fun _ => rfl⟩
  i0_j0 _ _ := rfl
  pPush _ := inc
  pDPush _ := inc
  pTildePush _ := inc
  pSPush _ := ident P
  divK := (1,0)
  proj_pPush _ _ _ := rfl
  proj_pTildePush _ _ _ := rfl
  base_change _ _ := rfl
  push_delta _ _ := rfl
  quillen_torsor_one := rfl
  pSPush_reduced_maps _ _ h := h
  pSPush_reduced_surj _ t h := ⟨t,h,rfl⟩

lemma cancel (A : AbGroup) (x y : A.Carrier) (h : A.add (A.neg x) y = A.zero) : y = x := by
  have e : A.add x (A.neg x) = A.zero := by rw [A.add_comm, A.neg_add_cancel]
  have t := congrArg (A.add x) h
  rw [← A.add_assoc, e, A.zero_add, A.add_comm, A.zero_add] at t
  exact t


lemma diff {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) (h : f.toFun x = f.toFun y) :
    f.toFun (A.add (A.neg x) y) = B.zero := by
  rw [f.map_add, ← h, ← f.map_add, A.neg_add_cancel, f.map_zero]

lemma reduce {A B C : AbGroup} (b : AbHom A B) (d : AbHom A C)
    (i : B.Carrier → A.Carrier) (hb : ∀ x, b.toFun (i x) = x)
    (hd : ∀ x, d.toFun (i x) = C.zero) (s : A.Carrier) :
    ∃ t, b.toFun t = B.zero ∧ d.toFun t = d.toFun s := by
  let x := i (b.toFun s)
  refine ⟨A.add (A.neg x) s, diff b x s (hb _), ?_⟩
  have e := diff d x A.zero ((hd _).trans d.map_zero.symm)
  rw [A.add_comm, A.zero_add] at e
  rw [d.map_add, e, C.zero_add]

variable (S : QuillenGysinSetup) (q : Int)

lemma pushEq (x : (S.hPt q).Carrier) :
    (S.pPush q).toFun x = S.mul0BZ q S.divK ((S.cStar q).toFun x) := by
  rw [← S.quillen_torsor_one, ← S.proj_pPush, S.one_mul0Pt, S.pStar_cStar]

lemma square (s : (S.hS0 (q+1)).Carrier) :
    S.gysinBoundaryL q ((S.pSPush (q+1)).toFun s) =
      (S.pPush q).toFun (S.gysinBoundary0 q s) := by
  unfold QuillenGysinSetup.gysinBoundaryL QuillenGysinSetup.gysinBoundary0
  rw [← S.push_delta]
  generalize (S.delta0 q).toFun s = w
  nth_rw 1 [← S.thomInv0_right q w]
  rw [← S.thom_natural, S.proj_pTildePush, S.base_change, S.thomInvL_left]

lemma ker (y : (S.hBZ q).Carrier) :
    S.mul2BZ q S.eulerClass y = (S.hBZ (q+2)).zero ↔
      ∃ s, S.gysinBoundaryL q s = y := by
  unfold QuillenGysinSetup.eulerClass QuillenGysinSetup.gysinBoundaryL
  rw [← S.zL_jL_relMulL]
  constructor
  · intro h
    apply_fun (S.piDL (q+2)).toFun at h
    rw [S.piDL_zL, AbHom.map_zero] at h
    obtain ⟨s,hs⟩ := (S.exact_L_at_Pair q _).mp h
    exact ⟨s, by rw [hs, S.thomInvL_left]⟩
  · rintro ⟨s,rfl⟩
    rw [S.thomInvL_right, (S.exact_L_at_Pair q _).mpr ⟨s,rfl⟩, AbHom.map_zero]

lemma inj0 (r : Int) (d : (S.hD0 r).Carrier) :
    (S.b0 r).toFun ((S.i0 r).toFun d) = (S.z0 r).toFun d := by
  have e := S.b0_section r ((S.z0 r).toFun d)
  rwa [S.piD0_z0] at e

lemma lift0 (w : (S.hPair0 (q+2)).Carrier) :
    ∃ s, (S.b0 (q+1)).toFun s = (S.hPt (q+1)).zero ∧ (S.delta0 q).toFun s = w := by
  have e := inj0 S (q+2) ((S.j0 (q+2)).toFun w)
  rw [S.i0_j0, AbHom.map_zero] at e
  apply_fun (S.piD0 (q+2)).toFun at e
  rw [AbHom.map_zero, S.piD0_z0] at e
  obtain ⟨s,hs⟩ := (S.exact_0_at_Pair q w).mp e.symm
  rw [← hs]
  exact reduce _ _ (fun x => (S.i0 _).toFun ((S.piD0 _).toFun x))
    (S.b0_section _) (fun x => (S.exact_0_at_S0 q _).mpr ⟨_,rfl⟩) s

lemma unique0 (s t : (S.hS0 (q+1)).Carrier)
    (hb : (S.b0 _).toFun s = (S.b0 _).toFun t)
    (hd : S.gysinBoundary0 q s = S.gysinBoundary0 q t) : t = s := by
  unfold QuillenGysinSetup.gysinBoundary0 at hd
  apply_fun (fun x => S.relMul0 q S.u0 ((S.piD0 q).toFun x)) at hd
  simp only [S.thomInv0_right] at hd
  obtain ⟨d,hd'⟩ := (S.exact_0_at_S0 q _).mp (diff _ _ _ hd)
  have e := diff _ _ _ hb
  rw [← hd', inj0] at e
  apply_fun (S.piD0 (q+1)).toFun at e
  rw [S.piD0_z0, AbHom.map_zero] at e
  apply cancel
  rw [← hd', e, AbHom.map_zero]


variable (R : CommRingData)

lemma mz (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have e := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at e
  have h := congrArg (R.add (R.neg (R.mul a R.zero))) e
  rw [R.neg_add_cancel, ← R.add_assoc, R.neg_add_cancel, R.zero_add] at h
  exact h.symm

lemma zm (a : R.Carrier) : R.mul R.zero a = R.zero := by rw [R.mul_comm, mz]
lemma az (a : R.Carrier) : R.add a R.zero = a := by rw [R.add_comm, R.zero_add]
lemma mo (a : R.Carrier) : R.mul a R.one = a := by rw [R.mul_comm, R.one_mul]

lemma splitSum (f : FPS R) (n : Nat) :
    sumTo R f (n+1) = R.add (f 0) (sumTo R (fun i => f (i+1)) n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, R.add_assoc]; rfl

lemma shift (f g : FPS R) (h : f 0 = R.zero) (n : Nat) :
    fpsMul R f g (n+1) = fpsMul R (fun i => f (i+1)) g n := by
  unfold fpsMul
  rw [splitSum, h, zm, R.zero_add]
  simp only [Nat.succ_sub_succ_eq_sub]

lemma varMul (g : FPS R) (n : Nat) : fpsMul R (fpsVar R) g (n+1) = g n := by
  rw [shift R _ _ rfl]
  suffices ∀ m, sumTo R (fun i => R.mul (fpsVar R (i+1)) (g (n-i))) m = g n from this n
  intro m
  induction m with
  | zero => exact R.one_mul _
  | succ m ih =>
    rw [sumTo, ih]
    exact (congrArg (R.add (g n)) (zm R _)).trans (az R _)

variable (F : FormalGroupLaw R) (k : Nat)

lemma constK : kSeries R F k 0 = R.zero := by
  cases k with
  | zero => rfl
  | succ k => simp only [kSeries, fpsEvalFGL, Nat.sub_zero, sumTo, F.coeff_zero_zero, zm]

lemma linearK : kSeries R F k 1 = natCast R k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [kSeries, natCast]
    simp only [fpsEvalFGL, Nat.sub_zero, Nat.sub_self, sumTo, F.coeff_zero_zero,
      F.coeff_one_zero, F.coeff_zero_one, zm, R.one_mul, R.zero_add, fpsPow,
      fpsMul, fpsOne, fpsVar, mz, az, mo, ih]
    exact R.add_comm _ _

lemma decomp (g : FPS R) :
    fpsMul R (dividedKSeries R F k) g =
      fpsAdd R (fpsScale R (g 0) (dividedKSeries R F k))
        (fpsMul R (kSeries R F k) (fun i => g (i+1))) := by
  funext n
  unfold fpsAdd fpsScale
  rw [R.add_comm, R.mul_comm]
  cases n with
  | zero => simp only [fpsMul, sumTo, constK, zm, R.zero_add, Nat.sub_zero]
  | succ n =>
    rw [shift R _ _ (constK R F k)]
    unfold fpsMul
    rw [sumTo, Nat.sub_self]
    congr 1
    suffices ∀ m ≤ n, sumTo R (fun i => R.mul (dividedKSeries R F k i) (g (n+1-i))) m =
        sumTo R (fun i => R.mul (kSeries R F k (i+1)) (g (n-i+1))) m from this n le_rfl
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [sumTo, sumTo, ih (by omega), show n+1-(m+1) = n-(m+1)+1 by omega]
      rfl


lemma factor (f g : FPS R) :
    fpsMul R (fpsVar R) f = fpsMul R (kSeries R F k) g ↔
      f = fpsMul R (dividedKSeries R F k) g := by
  constructor
  · intro h
    funext n
    have e := congrFun h (n+1)
    rw [varMul, shift R _ _ (constK R F k)] at e
    exact e
  · intro h
    funext n
    cases n with
    | zero => simp only [fpsMul, fpsVar, sumTo, constK, zm]
    | succ n => rw [varMul, shift R _ _ (constK R F k), h]; rfl

end OMA.Aux_mo_506042

open OMA.S_mo_506042 OMA.Aux_mo_506042

theorem OMA.solution : type_of% @OMA.S_mo_506042.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S q
    refine ⟨pushEq S q, ?_, ?_⟩
    · intro x
      obtain ⟨s,hb,hd⟩ := lift0 S q (S.relMul0 q S.u0 ((S.piD0 q).toFun x))
      have e : S.gysinBoundary0 q s = x := by
        rw [QuillenGysinSetup.gysinBoundary0, hd, S.thomInv0_left]
      exact ⟨s, ⟨hb,e⟩, fun t ht he => unique0 S q s t (hb.trans ht.symm) (e.trans he.symm)⟩
    · intro x s _ h
      rw [square, h, pushEq]
  · intro S q y
    rw [ker]
    constructor
    · rintro ⟨s,rfl⟩
      obtain ⟨t,hb,hd⟩ := reduce (S.bL (q+1)) (S.deltaL q)
        (fun x => (S.iL _).toFun ((S.piDL _).toFun ((S.cStar _).toFun x)))
        (S.bL_section _) (fun _ => S.deltaL_iL q _) s
      obtain ⟨u,_,hu⟩ := S.pSPush_reduced_surj _ t hb
      refine ⟨S.gysinBoundary0 q u, ?_⟩
      rw [← pushEq, ← square, hu, QuillenGysinSetup.gysinBoundaryL, hd]
      rfl
    · rintro ⟨x,rfl⟩
      obtain ⟨s,_,hd⟩ := lift0 S q (S.relMul0 q S.u0 ((S.piD0 q).toFun x))
      refine ⟨(S.pSPush _).toFun s, ?_⟩
      rw [square, QuillenGysinSetup.gysinBoundary0, hd, S.thomInv0_left, pushEq]
  · intro _ _
    exact ⟨model, fun h => one_ne_zero (α := ℤ) (congrArg Prod.snd h),
      fun h => one_ne_zero (α := ℤ) (congrArg Prod.fst h)⟩
  · intro R F k
    refine ⟨?_, linearK R F k, ?_⟩
    · funext n
      cases n with
      | zero => simp only [constK, fpsMul, sumTo, fpsVar, zm]
      | succ n => exact (varMul R (dividedKSeries R F k) n).symm
    · intro f
      constructor
      · rintro ⟨g,hg⟩
        exact ⟨g 0, fun i => g (i+1), ((factor R F k f g).mp hg).trans (decomp R F k g)⟩
      · rintro ⟨c,h,rfl⟩
        let g : FPS R := fun n => Nat.casesOn (motive := fun _ => R.Carrier) n c h
        exact ⟨g, (factor R F k _ g).mpr (decomp R F k g).symm⟩

