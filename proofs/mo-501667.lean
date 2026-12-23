import OMAStatements.S_mo_501667
import Mathlib

-- Problem: mo-501667
-- Upstream: https://mathoverflow.net/questions/501667
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_501667
namespace OMA.Aux_mo_501667

local instance (K : FieldCharNe2) : CommRing K.Carrier :=
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : One K.Carrier := ⟨K.one⟩
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add K.add_left_neg K.mul_assoc
    K.mul_comm K.one_mul K.left_distrib

variable {K : FieldCharNe2}
lemma ma (K : FieldCharNe2) (x y : K.Carrier) : K.add x y = x + y := rfl
lemma mm (K : FieldCharNe2) (x y : K.Carrier) : K.mul x y = x * y := rfl
lemma mn (K : FieldCharNe2) (x : K.Carrier) : K.neg x = -x := rfl
lemma mz (K : FieldCharNe2) : K.zero = 0 := rfl
lemma mo (K : FieldCharNe2) : K.one = 1 := rfl

lemma det (x : SL2Mat K) : x.a*x.d + -(x.b*x.c) = 1 := x.det_one

def prod (x y : SL2Mat K) : SL2Mat K :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d, by
    simp only [fSub, ma, mm, mn, mo]
    linear_combination (y.a*y.d + -(y.b*y.c)) * det x + det y⟩

def adj (x : SL2Mat K) : SL2Mat K :=
  ⟨x.d,-x.b,-x.c,x.a,by
    simp only [fSub, ma, mm, mn, mo]
    linear_combination det x⟩

lemma eqm {x y : SL2Mat K} (a : x.a = y.a) (b : x.b = y.b)
    (c : x.c = y.c) (d : x.d = y.d) : x = y := by
  cases x
  cases y
  congr

def matGroup (K : FieldCharNe2) : Grp where
  Carrier := SL2Mat K
  one := sl2Id K
  mul := prod
  inv := adj
  mul_assoc := by intros; apply eqm <;> simp only [prod] <;> ring
  one_mul := by intros; apply eqm <;> simp [prod, sl2Id, mo, mz]
  mul_one := by intros; apply eqm <;> simp [prod, sl2Id, mo, mz]
  mul_left_inv := by
    intro x
    apply eqm <;> simp only [prod, adj, sl2Id, mo, mz] <;>
      first | ring1 | linear_combination det x
  mul_right_inv := by
    intro x
    apply eqm <;> simp only [prod, adj, sl2Id, mo, mz] <;>
      first | ring1 | linear_combination det x

lemma half (x : K.Carrier) : K.add (fHalf K x) (fHalf K x) = x := by
  have h := K.mul_inv_cancel _ K.two_ne_zero
  simp only [ma, mm, mo] at h
  simp only [fHalf, ma, mm, mo]
  linear_combination x * h

local instance (G : Grp) : Group G.Carrier :=
  letI : Mul G.Carrier := ⟨G.mul⟩
  letI : Inv G.Carrier := ⟨G.inv⟩
  letI : One G.Carrier := ⟨G.one⟩
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.mul_left_inv

variable {G : Grp} (e : CentralMu2Ext G)
def p : e.E.Carrier →* G.Carrier :=
  MonoidHom.mk' e.proj e.proj_mul

lemma i0 : e.iota false = 1 := by
  apply mul_left_cancel (a := e.iota false)
  rw [mul_one]
  exact e.iota_mul false false

lemma sq {x y : e.E.Carrier} (h : e.proj x = e.proj y) : x*x = y*y := by
  have k : p e (x*y⁻¹) = 1 := by
    rw [map_mul, map_inv, show p e x = p e y from h, mul_inv_cancel]
  obtain ⟨b,hb⟩ : ∃ b, x = e.iota b * y :=
    ⟨_, (eq_mul_inv_iff_mul_eq.mp (e.ker_eq_iota _ k).symm).symm⟩
  have hc : e.iota b * y = y * e.iota b := e.iota_central _ _
  have hd : e.iota b * e.iota b = 1 := by
    change e.E.mul _ _ = _
    rw [e.iota_mul, Bool.xor_self, i0]
  rw [hb, mul_assoc, ← mul_assoc y, ← hc, mul_assoc, ← mul_assoc, hd, one_mul]

variable (u : K.Carrier → G.Carrier)
    (hu : ∀ x y, u (K.add x y) = G.mul (u x) (u y))
include hu in
lemma projects (x : K.Carrier) : e.proj (canonUnipSplit e u x) = u x := by
  rw [canonUnipSplit, e.proj_mul, e.proj_sec, ← hu, half]

include hu in
lemma commutes (x y : e.E.Carrier) (a b : K.Carrier)
    (hx : x = canonUnipSplit e u a) (hy : e.proj y = u b) : x*y = y*x := by
  let z := e.sec (u (fHalf K a))
  have hz : p e z = u (fHalf K a) := e.proj_sec _
  have h : p e (y*z*y⁻¹) = p e z := by
    rw [map_mul, map_mul, map_inv, hz, show p e y = u b from hy]
    apply mul_inv_eq_iff_eq_mul.mpr
    exact (hu _ _).symm.trans ((congrArg u (K.add_comm _ _)).trans (hu _ _))
  have hs : z*z = x := hx.symm
  rw [← hs]
  have hc := sq e (x := y*z*y⁻¹) (y := z) h
  calc
    _ = (y*z*y⁻¹)*(y*z*y⁻¹)*y := by rw [hc]
    _ = _ := by group

include hu in
lemma splits (a b : K.Carrier) : canonUnipSplit e u (K.add a b) =
    e.E.mul (canonUnipSplit e u a) (canonUnipSplit e u b) := by
  let x := e.sec (u (fHalf K a))
  let y := e.sec (u (fHalf K b))
  let t := canonUnipSplit e u (fHalf K a)
  have ht : p e t = u (fHalf K a) := projects e u hu _
  have hx : p e x = u (fHalf K a) := e.proj_sec _
  have hy : p e y = u (fHalf K b) := e.proj_sec _
  have hk : p e (x*t⁻¹) = 1 := by rw [map_mul, map_inv, hx, ht, mul_inv_cancel]
  have hc : x*t⁻¹*y = y*(x*t⁻¹) := by
    rw [e.ker_eq_iota _ hk]
    exact e.iota_central _ _
  have hty := commutes e u hu t y _ _ rfl hy
  have hxy : x*y = y*x := by
    calc
      _ = x*t⁻¹*(t*y) := by group
      _ = _ := by rw [hty, ← mul_assoc, hc]; group
  have hh : fHalf K (K.add a b) = K.add (fHalf K a) (fHalf K b) := by
    simp only [fHalf, ma, mm, add_mul]
  change _ = x*x*(y*y)
  refine (sq e (x := e.sec (u (fHalf K (K.add a b)))) (y := x*y) ?_).trans ?_
  · rw [e.proj_sec, hh, hu]
    exact (show p e (x*y) = _ by rw [map_mul, hx, hy]; rfl).symm
  · rw [mul_assoc, ← mul_assoc y, ← hxy, mul_assoc, mul_assoc]

include hu in
lemma negSplit (a : K.Carrier) :
    canonUnipSplit e u (K.neg a) = (canonUnipSplit e u a)⁻¹ := by
  have h : canonUnipSplit e u K.zero = 1 := by
    apply mul_left_cancel (a := canonUnipSplit e u K.zero)
    rw [mul_one]
    exact (splits e u hu _ _).symm.trans (congrArg _ (K.zero_add _))
  apply eq_inv_of_mul_eq_one_left
  exact (splits e u hu _ _).symm.trans ((congrArg _ (K.add_left_neg _)).trans h)

def emb (h : IsSL2Group K G) (x : SL2Mat K) : G.Carrier := cast h.1.symm x
lemma emul (h : IsSL2Group K G) (x y : SL2Mat K) :
    G.mul (emb h x) (emb h y) = emb h (prod x y) := by
  have ci : ∀ {A B : Type} (q : A = B), Function.Injective (cast q) := by
    intro A B q; subst B; exact Function.injective_id
  apply ci h.1
  unfold emb
  rw [cast_cast, cast_eq]
  have he := h.2.2 h.1 x y
  simp only [sl2MulEntry, Prod.mk.injEq] at he
  exact eqm he.1 he.2.1 he.2.2.1 he.2.2.2

lemma plus (h : IsSL2Group K G) (x y : K.Carrier) :
    emb h (sl2UPlus K (K.add x y)) = G.mul (emb h (sl2UPlus K x)) (emb h (sl2UPlus K y)) := by
  rw [emul]
  congr 1
  apply eqm <;> simp [sl2UPlus, prod, ma, mz, mo, add_comm]

lemma minus (h : IsSL2Group K G) (x y : K.Carrier) :
    emb h (sl2UMinus K (K.add x y)) = G.mul (emb h (sl2UMinus K x)) (emb h (sl2UMinus K y)) := by
  rw [emul]
  congr 1
  apply eqm <;> simp [sl2UMinus, prod, ma, mz, mo, add_comm]

lemma invu (a : KUnit K) : a.val * K.inv a.val = 1 := K.mul_inv_cancel _ a.ne_zero
lemma invOne (K : FieldCharNe2) : K.inv K.one = K.one := by
  simpa only [kUnitOne, K.one_mul] using K.mul_inv_cancel _ (kUnitOne K).ne_zero
lemma invNeg (K : FieldCharNe2) : K.inv (- (1 : K.Carrier)) = -1 := by
  have hn : (- (1 : K.Carrier)) ≠ K.zero := by
    simpa only [mz, neg_ne_zero] using (show (1 : K.Carrier) ≠ 0 from K.zero_ne_one.symm)
  have h := K.mul_inv_cancel _ hn
  simp only [mm, mo, neg_mul, one_mul] at h
  simpa using congrArg Neg.neg h

lemma diagMul (a b : KUnit K) :
    prod (sl2Diag K a) (sl2Diag K b) = sl2Diag K (kUnitMul K a b) := by
  have h := invu (kUnitMul K a b)
  simp only [kUnitMul, mm] at h
  apply eqm <;> simp [prod, sl2Diag, kUnitMul, mm, mz]
  linear_combination -(K.inv a.val * K.inv b.val) * h +
    (K.inv (a.val*b.val) * b.val * K.inv b.val) * invu a +
    K.inv (a.val*b.val) * invu b

variable (h : IsSL2Group K G)
def up (h : IsSL2Group K G) := fun x => emb h (sl2UPlus K x)
def dn (h : IsSL2Group K G) := fun x => emb h (sl2UMinus K x)

lemma torProj (a : KUnit K) :
    e.proj (canonTorusLift e (up h) (dn h) a) = emb h (sl2Diag K a) := by
  simp only [canonTorusLift, canonWeylLift, e.proj_mul,
    projects e (up h) (plus h), projects e (dn h) (minus h)]
  simp only [up, dn, emul]
  apply congrArg
  have ha := invu a
  have hb : K.inv a.val * a.val = 1 := (mul_comm _ _).trans ha
  apply eqm <;> simp [prod, sl2Diag, sl2UPlus, sl2UMinus, mz, mo, mn, invNeg, ha, hb]

lemma torOne :
    canonTorusLift e (up h) (dn h) (kUnitOne K) = 1 := by
  simp only [canonTorusLift, canonWeylLift, kUnitOne, invOne,
    show K.inv (K.neg K.one) = K.neg K.one from invNeg K,
    show K.neg (K.neg K.one) = K.one from neg_neg (1 : K.Carrier),
    negSplit e (up h) (plus h), negSplit e (dn h) (minus h)]
  change ((_ * _) * _) * ((_ * _) * _) = (1 : e.E.Carrier)
  group

lemma torMul (A : AnalyticConnectedExt K e (up h) (dn h)) (a b : KUnit K) :
    e.E.mul (canonTorusLift e (up h) (dn h) a) (canonTorusLift e (up h) (dn h) b) =
      canonTorusLift e (up h) (dn h) (kUnitMul K a b) := by
  let t := canonTorusLift e (up h) (dn h)
  let f := fun x y => e.E.mul (e.E.mul (t x) (t y)) (e.E.inv (t (kUnitMul K x y)))
  have ht : A.IsAnalyticGm t :=
    A.mul_gm_analytic (A.mul_gm_analytic
      (A.mul_gm_analytic A.sPlus_analytic A.sMinus_neg_inv_analytic)
      A.sPlus_analytic) (A.const_analytic _)
  have hf : A.IsAnalyticGm2 f :=
    A.mul_gm2_analytic (A.mul_gm2_analytic (A.pullback_fst ht) (A.pullback_snd ht))
      (A.inv_gm2_analytic (A.pullback_mul ht))
  have hk (x y : KUnit K) : f x y = e.iota (e.kerSign (f x y)) := by
    apply e.ker_eq_iota
    change p e (t x * t y * (t (kUnitMul K x y))⁻¹) = 1
    have hp (z) : p e (t z) = emb h (sl2Diag K z) := torProj e h z
    rw [map_mul, map_mul, map_inv, hp, hp, hp]
    apply mul_inv_eq_one.mpr
    exact (emul h _ _).trans (congrArg _ (diagMul x y))
  have hc := A.gm2_connected (A.factor_mu2 (c := fun x y => e.kerSign (f x y)) hf hk) a b
  let o := kUnitOne K
  have ho : kUnitMul K o o = o := by
    unfold o kUnitMul kUnitOne
    simp only [K.one_mul]
  have h1 : t o = 1 := torOne e h
  apply mul_inv_eq_one.mp
  calc
    f a b = _ := hk a b
    _ = f o o := (congrArg e.iota hc).trans (hk o o).symm
    _ = 1 := by
      change t o * t o * (t (kUnitMul K o o))⁻¹ = 1
      rw [ho, h1, mul_one, inv_one, mul_one]

end OMA.Aux_mo_501667
open OMA.Aux_mo_501667

theorem OMA.solution : type_of% @OMA.S_mo_501667.main := by
  refine ⟨fun K => ⟨matGroup K, rfl, HEq.rfl, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h M N
    rfl
  · intro K G e u hu
    refine ⟨projects e u hu, splits e u hu, ?_⟩
    intro s hs hm x
    have h := hm (fHalf K x) (fHalf K x)
    rw [half] at h
    exact h.trans (sq e ((hs _).trans (e.proj_sec _).symm))
  · intro K G h e _ _ A
    exact ⟨torProj e h, torMul e h A⟩
  · refine ⟨by decide, by decide, rfl, rfl, ?_⟩
    rintro ⟨f, hf⟩
    have h := hf (false,false) (false,false)
    have k := hf (true,false) (true,false)
    simp [hilbert3] at h k
    exact Bool.false_ne_true (h.symm.trans k)
  · refine ⟨by decide, by decide, rfl, ?_⟩
    rintro ⟨f, hf⟩
    have h := hf false false
    have k := hf true true
    simp [hilbertReal] at h k
    exact Bool.false_ne_true (h.symm.trans k)
  · rintro G H e d φ z _ _ h k ⟨ψ, hm, hp, hi⟩
    have he := hm (e.sec z) (e.sec z)
    rw [h _ (e.proj_sec _), hi, k _ ((hp _).trans (congrArg φ (e.proj_sec _)))] at he
    exact Bool.false_ne_true (d.iota_inj _ _ he.symm)
