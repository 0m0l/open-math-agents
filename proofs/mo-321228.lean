import OMAStatements.S_mo_321228
import Mathlib

-- Problem: mo-321228
-- Upstream: https://mathoverflow.net/questions/321228
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_321228
namespace OMA.Aux_mo_321228

lemma pw (n : ℕ) : (pow2Int n : ℚ) = 2 ^ n := by
  induction n with
  | zero => simp [pow2Int]
  | succ n ih => simp [pow2Int, ih, pow_succ']

lemma rel (p q : ℤ × ℕ) : DyadicRel p q ↔
    (p.1 : ℚ) / 2 ^ p.2 = (q.1 : ℚ) / 2 ^ q.2 := by
  rw [div_eq_div_iff (by positivity) (by positivity), ← pw, ← pw]
  unfold DyadicRel
  norm_cast

def val : OMA.S_mo_321228.Dyadic → ℚ :=
  Quot.lift (fun p => (p.1 : ℚ) / 2 ^ p.2) (fun p q => (rel p q).mp)

lemma inj : Function.Injective val := by
  intro x y
  induction x using Quot.inductionOn
  induction y using Quot.inductionOn
  exact fun h => Quot.sound ((rel _ _).mpr h)

lemma vz : val dyadicZero = 0 := by
  simp [val, dyadicZero]

lemma va (u v : OMA.S_mo_321228.Dyadic) : val (dyadicAdd u v) = val u + val v := by
  induction u using Quot.inductionOn
  induction v using Quot.inductionOn
  simp [val, dyadicAdd, dyadicAddAux, pw, pow_add]
  field_simp

lemma vn (u : OMA.S_mo_321228.Dyadic) : val (dyadicNeg u) = -val u := by
  induction u using Quot.inductionOn
  simp [val, dyadicNeg, neg_div]

lemma vd (u : OMA.S_mo_321228.Dyadic) : val (dyadicDouble u) = 2 * val u := by
  induction u using Quot.inductionOn
  simp [val, dyadicDouble, mul_div_assoc]

lemma vh (u : OMA.S_mo_321228.Dyadic) : val (dyadicHalf u) = val u / 2 := by
  induction u using Quot.inductionOn
  simp [val, dyadicHalf, pow_succ]
  field_simp

lemma vs (k : ℤ) (u : OMA.S_mo_321228.Dyadic) : val (dyadicScalePow2 k u) = 2 ^ k * val u := by
  cases k with
  | ofNat n =>
    simp only [dyadicScalePow2, Int.ofNat_eq_natCast, zpow_natCast]
    induction n with
    | zero => simp [iterFn]
    | succ n ih => rw [iterFn, vd, ih, pow_succ', mul_assoc]
  | negSucc n =>
    rw [dyadicScalePow2, zpow_negSucc]
    generalize n + 1 = m
    induction m with
    | zero => simp [iterFn]
    | succ m ih => rw [iterFn, vh, ih, pow_succ]; field_simp

def B : GrpStruct (OMA.S_mo_321228.Dyadic × ℤ) where
  mul := bs12Mul
  one := bs12One
  inv := bs12Inv
  mul_assoc := by
    intro x y z
    apply Prod.ext
    · apply inj
      simp only [bs12Mul, va, vs, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      ring
    · exact add_assoc _ _ _
  one_mul := by
    intro x
    exact Prod.ext (inj (by simp [bs12Mul, bs12One, va, vs, vz])) (zero_add _)
  mul_one := by
    intro x
    exact Prod.ext (inj (by simp [bs12Mul, bs12One, va, vs, vz])) (add_zero _)
  inv_mul_cancel := by
    intro x
    apply Prod.ext
    · apply inj
      simp [bs12Mul, bs12One, bs12Inv, va, vn, vs, vz]
    · exact neg_add_cancel _
  mul_inv_cancel := by
    intro x
    apply Prod.ext
    · apply inj
      simp only [bs12Mul, bs12One, bs12Inv, va, vn, vs, vz, zpow_neg]
      field_simp
      ring
    · exact add_neg_cancel _

lemma ab {G : Type} (g : GrpStruct G) (d : EckmannHiltonData g) : IsAbelian g := by
  have he := d.interchange d.e g.one g.one d.e
  rw [g.mul_one, g.one_mul, d.e_op, d.e_op, d.op_e, g.one_mul] at he
  intro a b
  have h := d.interchange a d.e d.e b
  have k := d.interchange d.e a b d.e
  rw [d.op_e, d.e_op, he, g.mul_one, g.one_mul] at h
  rw [d.e_op, d.op_e, he, g.one_mul, g.mul_one] at k
  exact h.symm.trans k

lemma trivialComm {G : Type} (g : GrpStruct G) (P : Subgrp g)
    (hc : ∀ a b, P.mem a → P.mem b → g.mul a b = g.mul b a)
    (x : G) (hx : InCommSubgrp g P x) : x = g.one := by
  induction hx with
  | comm a b ha hb =>
    rw [hc a b ha hb, g.mul_assoc b a, g.mul_inv_cancel, g.mul_one, g.mul_inv_cancel]
  | one => rfl
  | mul _ _ i j => rw [i, j, g.one_mul]
  | inv _ i => rw [i, ← g.mul_one (g.inv g.one), g.inv_mul_cancel]

lemma sndZero (P : Subgrp B) (x) (hx : InCommSubgrp B P x) : x.2 = 0 := by
  induction hx with
  | comm a b _ _ => change a.2 + b.2 + -a.2 + -b.2 = 0; omega
  | one => rfl
  | mul _ _ i j => exact (congrArg₂ (· + ·) i j).trans (zero_add _)
  | inv _ i => exact (congrArg Neg.neg i).trans neg_zero

lemma derived (x : OMA.S_mo_321228.Dyadic × ℤ) : InCommSubgrp B (topSubgrp B) x ↔ x.2 = 0 := by
  refine ⟨sndZero _ _, ?_⟩
  rcases x with ⟨u,n⟩
  change n = 0 → _
  rintro rfl
  have h := InCommSubgrp.comm (gG := B) (P := topSubgrp B) (dyadicZero,1) (u,0) trivial trivial
  convert h using 1
  apply Prod.ext
  · apply inj
    norm_num [B, bs12Mul, bs12Inv, va, vn, vs, vz]
    ring
  · rfl

lemma nonab : ¬ IsAbelian B := by
  intro h
  have e := congrArg (fun x => val x.1) (h (dyadicZero,1) (Quot.mk DyadicRel (1,0),0))
  let u : OMA.S_mo_321228.Dyadic := Quot.mk DyadicRel (1,0)
  change val (dyadicAdd dyadicZero (dyadicScalePow2 1 u)) =
    val (dyadicAdd u (dyadicScalePow2 0 dyadicZero)) at e
  rw [va, va, vs, vs, vz] at e
  norm_num [u, val] at e

lemma fixed {M : CommMon} {R L : MMod M} {f : MModHom R L}
    (h : IsHomologyLocalization f) (g : MModHom L L)
    (hg : ∀ x, g.toFun (f.toFun x) = f.toFun x) (y) : g.toFun y = y := by
  obtain ⟨_, _, hu⟩ := h.2 L h.1 f
  exact (hu g hg y).trans (hu ⟨id, fun _ _ => rfl⟩ (fun _ => rfl) y).symm

def comp {M : CommMon} {R L N : MMod M} (f : MModHom L N) (g : MModHom R L) :
    MModHom R N :=
  ⟨fun x => f.toFun (g.toFun x), by intros; rw [g.map_act, f.map_act]⟩

end OMA.Aux_mo_321228

open OMA.Aux_mo_321228

theorem OMA.solution : type_of% @OMA.S_mo_321228.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G g d
    exact ⟨ab g d, fun P hp x hx =>
      trivialComm g P (fun a b _ _ => ab g d a b) x (hp x hx)⟩
  · intro M R L N f g hf hg
    obtain ⟨a, ha, hu⟩ := hf.2 N hg.1 g
    obtain ⟨b, hb, _⟩ := hg.2 L hf.1 f
    exact ⟨a, b, ha, fixed hf (comp b a) (fun x =>
      (congrArg b.toFun (ha x)).trans (hb x)), fixed hg (comp a b) (fun x =>
      (congrArg a.toFun (hb x)).trans (ha x)), hu⟩
  · let i : GrpHom intGrp B := ⟨fun n => (dyadicZero,n), by
      intro a b
      apply Prod.ext
      · apply inj
        simp [B, bs12Mul, va, vs, vz]
      · rfl⟩
    refine ⟨B, i, ⟨Prod.snd, fun _ _ => rfl⟩, fun _ _ => rfl, rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, nonab, fun ⟨d⟩ => nonab (ab B d), derived, ?_, ?_, ?_, ?_⟩
    · have hr : ∀ x y, AbelianizationRel B x y → x.2 = y.2 := by
        intro x y h
        have e := (derived _).mp h
        change x.2 + -y.2 = 0 at e
        omega
      refine ⟨fun n => Quot.mk _ (i.toFun n), Quot.lift Prod.snd hr,
        fun _ => rfl, fun _ => rfl, ?_⟩
      intro q
      induction q using Quot.inductionOn with
      | _ x =>
        apply Quot.sound
        apply (derived _).mpr
        exact add_neg_cancel x.2
    · have hd : ∀ u, dyadicAdd (dyadicDouble u) (dyadicNeg u) = u := by
        intro u
        apply inj
        rw [va, vd, vn]
        ring
      exact ⟨fun u v h => (hd u).symm.trans (h.trans (hd v)), fun w => ⟨w, hd w⟩⟩
    · intro P hp x hx
      refine trivialComm B P ?_ x (hp x hx)
      intro a b ha hb
      have ea := sndZero P a (hp a ha)
      have eb := sndZero P b (hp b hb)
      apply Prod.ext
      · apply inj
        simp [B, bs12Mul, va, vs, ea, eb, add_comm]
      · exact add_comm _ _
    · rintro ⟨e⟩
      apply nonab
      intro x y
      have h := congrArg e.toHom.toFun (add_comm (e.invHom.toFun x) (e.invHom.toFun y))
      change e.toHom.toFun (intGrp.mul _ _) = e.toHom.toFun (intGrp.mul _ _) at h
      rwa [e.toHom.map_mul, e.toHom.map_mul, e.right_inv, e.right_inv] at h
