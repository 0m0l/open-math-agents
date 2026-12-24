import OMAStatements.S_mo_280523
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic
open OMA.S_mo_280523
open CategoryTheory CategoryTheory.Abelian

/-- The path algebra of the quiver `0→1 (a), 0→2 (b), 1→2 (c), 1→4 (d), 2→1 (e), 2→3 (f), 3→0 (g), 4→0 (h)`
modulo `ac, be, bf, ce, ed, fg, ga, hb, had, adha` (paths read left to right), by coordinates on its 22 nonzero paths.
The product `x * y` is first `y`, then `x`, so left modules are representations of the quiver. -/
structure Q (K : Type) where
  xe0 : K
  xe1 : K
  xe2 : K
  xe3 : K
  xe4 : K
  xa : K
  xb : K
  xc : K
  xd : K
  xe : K
  xf : K
  xg : K
  xh : K
  xad : K
  xdh : K
  xha : K
  xec : K
  xcf : K
  xgb : K
  xadh : K
  xdha : K
  xecf : K

namespace Q
variable {K : Type}

theorem ext' {x y : Q K} (he0 : x.xe0 = y.xe0) (he1 : x.xe1 = y.xe1) (he2 : x.xe2 = y.xe2) (he3 : x.xe3 = y.xe3) (he4 : x.xe4 = y.xe4) (ha : x.xa = y.xa) (hb : x.xb = y.xb) (hc : x.xc = y.xc) (hd : x.xd = y.xd) (he : x.xe = y.xe) (hf : x.xf = y.xf) (hg : x.xg = y.xg) (hh : x.xh = y.xh) (had : x.xad = y.xad) (hdh : x.xdh = y.xdh) (hha : x.xha = y.xha) (hec : x.xec = y.xec) (hcf : x.xcf = y.xcf) (hgb : x.xgb = y.xgb) (hadh : x.xadh = y.xadh) (hdha : x.xdha = y.xdha) (hecf : x.xecf = y.xecf) : x = y := by
  cases x; cases y; simp_all

instance [Field K] : Zero (Q K) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance [Field K] : One (Q K) := ⟨⟨1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance [Field K] : Add (Q K) := ⟨fun x y => ⟨x.xe0 + y.xe0, x.xe1 + y.xe1, x.xe2 + y.xe2, x.xe3 + y.xe3, x.xe4 + y.xe4, x.xa + y.xa, x.xb + y.xb, x.xc + y.xc, x.xd + y.xd, x.xe + y.xe, x.xf + y.xf, x.xg + y.xg, x.xh + y.xh, x.xad + y.xad, x.xdh + y.xdh, x.xha + y.xha, x.xec + y.xec, x.xcf + y.xcf, x.xgb + y.xgb, x.xadh + y.xadh, x.xdha + y.xdha, x.xecf + y.xecf⟩⟩
instance [Field K] : Neg (Q K) := ⟨fun x => ⟨-x.xe0, -x.xe1, -x.xe2, -x.xe3, -x.xe4, -x.xa, -x.xb, -x.xc, -x.xd, -x.xe, -x.xf, -x.xg, -x.xh, -x.xad, -x.xdh, -x.xha, -x.xec, -x.xcf, -x.xgb, -x.xadh, -x.xdha, -x.xecf⟩⟩
instance [Field K] : SMul K (Q K) := ⟨fun r x => ⟨r * x.xe0, r * x.xe1, r * x.xe2, r * x.xe3, r * x.xe4, r * x.xa, r * x.xb, r * x.xc, r * x.xd, r * x.xe, r * x.xf, r * x.xg, r * x.xh, r * x.xad, r * x.xdh, r * x.xha, r * x.xec, r * x.xcf, r * x.xgb, r * x.xadh, r * x.xdha, r * x.xecf⟩⟩
instance [Field K] : Mul (Q K) := ⟨fun x y => ⟨y.xe0 * x.xe0, y.xe1 * x.xe1, y.xe2 * x.xe2, y.xe3 * x.xe3, y.xe4 * x.xe4, y.xe0 * x.xa + y.xa * x.xe1, y.xe0 * x.xb + y.xb * x.xe2, y.xe1 * x.xc + y.xc * x.xe2, y.xe1 * x.xd + y.xd * x.xe4, y.xe2 * x.xe + y.xe * x.xe1, y.xe2 * x.xf + y.xf * x.xe3, y.xe3 * x.xg + y.xg * x.xe0, y.xe4 * x.xh + y.xh * x.xe0, y.xe0 * x.xad + y.xa * x.xd + y.xad * x.xe4, y.xe1 * x.xdh + y.xd * x.xh + y.xdh * x.xe0, y.xe4 * x.xha + y.xh * x.xa + y.xha * x.xe1, y.xe2 * x.xec + y.xe * x.xc + y.xec * x.xe2, y.xe1 * x.xcf + y.xc * x.xf + y.xcf * x.xe3, y.xe3 * x.xgb + y.xg * x.xb + y.xgb * x.xe2, y.xe0 * x.xadh + y.xa * x.xdh + y.xad * x.xh + y.xadh * x.xe0, y.xe1 * x.xdha + y.xd * x.xha + y.xdh * x.xa + y.xdha * x.xe1, y.xe2 * x.xecf + y.xe * x.xcf + y.xec * x.xf + y.xecf * x.xe3⟩⟩

section simps
variable [Field K] (x y : Q K) (r : K)
@[simp] theorem zero_e0 : (0 : Q K).xe0 = 0 := rfl
@[simp] theorem one_e0 : (1 : Q K).xe0 = 1 := rfl
@[simp] theorem add_e0 : (x + y).xe0 = x.xe0 + y.xe0 := rfl
@[simp] theorem neg_e0 : (-x).xe0 = -x.xe0 := rfl
@[simp] theorem smul_e0 : (r • x).xe0 = r * x.xe0 := rfl
@[simp] theorem mul_e0 : (x * y).xe0 = y.xe0 * x.xe0 := rfl
@[simp] theorem zero_e1 : (0 : Q K).xe1 = 0 := rfl
@[simp] theorem one_e1 : (1 : Q K).xe1 = 1 := rfl
@[simp] theorem add_e1 : (x + y).xe1 = x.xe1 + y.xe1 := rfl
@[simp] theorem neg_e1 : (-x).xe1 = -x.xe1 := rfl
@[simp] theorem smul_e1 : (r • x).xe1 = r * x.xe1 := rfl
@[simp] theorem mul_e1 : (x * y).xe1 = y.xe1 * x.xe1 := rfl
@[simp] theorem zero_e2 : (0 : Q K).xe2 = 0 := rfl
@[simp] theorem one_e2 : (1 : Q K).xe2 = 1 := rfl
@[simp] theorem add_e2 : (x + y).xe2 = x.xe2 + y.xe2 := rfl
@[simp] theorem neg_e2 : (-x).xe2 = -x.xe2 := rfl
@[simp] theorem smul_e2 : (r • x).xe2 = r * x.xe2 := rfl
@[simp] theorem mul_e2 : (x * y).xe2 = y.xe2 * x.xe2 := rfl
@[simp] theorem zero_e3 : (0 : Q K).xe3 = 0 := rfl
@[simp] theorem one_e3 : (1 : Q K).xe3 = 1 := rfl
@[simp] theorem add_e3 : (x + y).xe3 = x.xe3 + y.xe3 := rfl
@[simp] theorem neg_e3 : (-x).xe3 = -x.xe3 := rfl
@[simp] theorem smul_e3 : (r • x).xe3 = r * x.xe3 := rfl
@[simp] theorem mul_e3 : (x * y).xe3 = y.xe3 * x.xe3 := rfl
@[simp] theorem zero_e4 : (0 : Q K).xe4 = 0 := rfl
@[simp] theorem one_e4 : (1 : Q K).xe4 = 1 := rfl
@[simp] theorem add_e4 : (x + y).xe4 = x.xe4 + y.xe4 := rfl
@[simp] theorem neg_e4 : (-x).xe4 = -x.xe4 := rfl
@[simp] theorem smul_e4 : (r • x).xe4 = r * x.xe4 := rfl
@[simp] theorem mul_e4 : (x * y).xe4 = y.xe4 * x.xe4 := rfl
@[simp] theorem zero_a : (0 : Q K).xa = 0 := rfl
@[simp] theorem one_a : (1 : Q K).xa = 0 := rfl
@[simp] theorem add_a : (x + y).xa = x.xa + y.xa := rfl
@[simp] theorem neg_a : (-x).xa = -x.xa := rfl
@[simp] theorem smul_a : (r • x).xa = r * x.xa := rfl
@[simp] theorem mul_a : (x * y).xa = y.xe0 * x.xa + y.xa * x.xe1 := rfl
@[simp] theorem zero_b : (0 : Q K).xb = 0 := rfl
@[simp] theorem one_b : (1 : Q K).xb = 0 := rfl
@[simp] theorem add_b : (x + y).xb = x.xb + y.xb := rfl
@[simp] theorem neg_b : (-x).xb = -x.xb := rfl
@[simp] theorem smul_b : (r • x).xb = r * x.xb := rfl
@[simp] theorem mul_b : (x * y).xb = y.xe0 * x.xb + y.xb * x.xe2 := rfl
@[simp] theorem zero_c : (0 : Q K).xc = 0 := rfl
@[simp] theorem one_c : (1 : Q K).xc = 0 := rfl
@[simp] theorem add_c : (x + y).xc = x.xc + y.xc := rfl
@[simp] theorem neg_c : (-x).xc = -x.xc := rfl
@[simp] theorem smul_c : (r • x).xc = r * x.xc := rfl
@[simp] theorem mul_c : (x * y).xc = y.xe1 * x.xc + y.xc * x.xe2 := rfl
@[simp] theorem zero_d : (0 : Q K).xd = 0 := rfl
@[simp] theorem one_d : (1 : Q K).xd = 0 := rfl
@[simp] theorem add_d : (x + y).xd = x.xd + y.xd := rfl
@[simp] theorem neg_d : (-x).xd = -x.xd := rfl
@[simp] theorem smul_d : (r • x).xd = r * x.xd := rfl
@[simp] theorem mul_d : (x * y).xd = y.xe1 * x.xd + y.xd * x.xe4 := rfl
@[simp] theorem zero_e : (0 : Q K).xe = 0 := rfl
@[simp] theorem one_e : (1 : Q K).xe = 0 := rfl
@[simp] theorem add_e : (x + y).xe = x.xe + y.xe := rfl
@[simp] theorem neg_e : (-x).xe = -x.xe := rfl
@[simp] theorem smul_e : (r • x).xe = r * x.xe := rfl
@[simp] theorem mul_e : (x * y).xe = y.xe2 * x.xe + y.xe * x.xe1 := rfl
@[simp] theorem zero_f : (0 : Q K).xf = 0 := rfl
@[simp] theorem one_f : (1 : Q K).xf = 0 := rfl
@[simp] theorem add_f : (x + y).xf = x.xf + y.xf := rfl
@[simp] theorem neg_f : (-x).xf = -x.xf := rfl
@[simp] theorem smul_f : (r • x).xf = r * x.xf := rfl
@[simp] theorem mul_f : (x * y).xf = y.xe2 * x.xf + y.xf * x.xe3 := rfl
@[simp] theorem zero_g : (0 : Q K).xg = 0 := rfl
@[simp] theorem one_g : (1 : Q K).xg = 0 := rfl
@[simp] theorem add_g : (x + y).xg = x.xg + y.xg := rfl
@[simp] theorem neg_g : (-x).xg = -x.xg := rfl
@[simp] theorem smul_g : (r • x).xg = r * x.xg := rfl
@[simp] theorem mul_g : (x * y).xg = y.xe3 * x.xg + y.xg * x.xe0 := rfl
@[simp] theorem zero_h : (0 : Q K).xh = 0 := rfl
@[simp] theorem one_h : (1 : Q K).xh = 0 := rfl
@[simp] theorem add_h : (x + y).xh = x.xh + y.xh := rfl
@[simp] theorem neg_h : (-x).xh = -x.xh := rfl
@[simp] theorem smul_h : (r • x).xh = r * x.xh := rfl
@[simp] theorem mul_h : (x * y).xh = y.xe4 * x.xh + y.xh * x.xe0 := rfl
@[simp] theorem zero_ad : (0 : Q K).xad = 0 := rfl
@[simp] theorem one_ad : (1 : Q K).xad = 0 := rfl
@[simp] theorem add_ad : (x + y).xad = x.xad + y.xad := rfl
@[simp] theorem neg_ad : (-x).xad = -x.xad := rfl
@[simp] theorem smul_ad : (r • x).xad = r * x.xad := rfl
@[simp] theorem mul_ad : (x * y).xad = y.xe0 * x.xad + y.xa * x.xd + y.xad * x.xe4 := rfl
@[simp] theorem zero_dh : (0 : Q K).xdh = 0 := rfl
@[simp] theorem one_dh : (1 : Q K).xdh = 0 := rfl
@[simp] theorem add_dh : (x + y).xdh = x.xdh + y.xdh := rfl
@[simp] theorem neg_dh : (-x).xdh = -x.xdh := rfl
@[simp] theorem smul_dh : (r • x).xdh = r * x.xdh := rfl
@[simp] theorem mul_dh : (x * y).xdh = y.xe1 * x.xdh + y.xd * x.xh + y.xdh * x.xe0 := rfl
@[simp] theorem zero_ha : (0 : Q K).xha = 0 := rfl
@[simp] theorem one_ha : (1 : Q K).xha = 0 := rfl
@[simp] theorem add_ha : (x + y).xha = x.xha + y.xha := rfl
@[simp] theorem neg_ha : (-x).xha = -x.xha := rfl
@[simp] theorem smul_ha : (r • x).xha = r * x.xha := rfl
@[simp] theorem mul_ha : (x * y).xha = y.xe4 * x.xha + y.xh * x.xa + y.xha * x.xe1 := rfl
@[simp] theorem zero_ec : (0 : Q K).xec = 0 := rfl
@[simp] theorem one_ec : (1 : Q K).xec = 0 := rfl
@[simp] theorem add_ec : (x + y).xec = x.xec + y.xec := rfl
@[simp] theorem neg_ec : (-x).xec = -x.xec := rfl
@[simp] theorem smul_ec : (r • x).xec = r * x.xec := rfl
@[simp] theorem mul_ec : (x * y).xec = y.xe2 * x.xec + y.xe * x.xc + y.xec * x.xe2 := rfl
@[simp] theorem zero_cf : (0 : Q K).xcf = 0 := rfl
@[simp] theorem one_cf : (1 : Q K).xcf = 0 := rfl
@[simp] theorem add_cf : (x + y).xcf = x.xcf + y.xcf := rfl
@[simp] theorem neg_cf : (-x).xcf = -x.xcf := rfl
@[simp] theorem smul_cf : (r • x).xcf = r * x.xcf := rfl
@[simp] theorem mul_cf : (x * y).xcf = y.xe1 * x.xcf + y.xc * x.xf + y.xcf * x.xe3 := rfl
@[simp] theorem zero_gb : (0 : Q K).xgb = 0 := rfl
@[simp] theorem one_gb : (1 : Q K).xgb = 0 := rfl
@[simp] theorem add_gb : (x + y).xgb = x.xgb + y.xgb := rfl
@[simp] theorem neg_gb : (-x).xgb = -x.xgb := rfl
@[simp] theorem smul_gb : (r • x).xgb = r * x.xgb := rfl
@[simp] theorem mul_gb : (x * y).xgb = y.xe3 * x.xgb + y.xg * x.xb + y.xgb * x.xe2 := rfl
@[simp] theorem zero_adh : (0 : Q K).xadh = 0 := rfl
@[simp] theorem one_adh : (1 : Q K).xadh = 0 := rfl
@[simp] theorem add_adh : (x + y).xadh = x.xadh + y.xadh := rfl
@[simp] theorem neg_adh : (-x).xadh = -x.xadh := rfl
@[simp] theorem smul_adh : (r • x).xadh = r * x.xadh := rfl
@[simp] theorem mul_adh : (x * y).xadh = y.xe0 * x.xadh + y.xa * x.xdh + y.xad * x.xh + y.xadh * x.xe0 := rfl
@[simp] theorem zero_dha : (0 : Q K).xdha = 0 := rfl
@[simp] theorem one_dha : (1 : Q K).xdha = 0 := rfl
@[simp] theorem add_dha : (x + y).xdha = x.xdha + y.xdha := rfl
@[simp] theorem neg_dha : (-x).xdha = -x.xdha := rfl
@[simp] theorem smul_dha : (r • x).xdha = r * x.xdha := rfl
@[simp] theorem mul_dha : (x * y).xdha = y.xe1 * x.xdha + y.xd * x.xha + y.xdh * x.xa + y.xdha * x.xe1 := rfl
@[simp] theorem zero_ecf : (0 : Q K).xecf = 0 := rfl
@[simp] theorem one_ecf : (1 : Q K).xecf = 0 := rfl
@[simp] theorem add_ecf : (x + y).xecf = x.xecf + y.xecf := rfl
@[simp] theorem neg_ecf : (-x).xecf = -x.xecf := rfl
@[simp] theorem smul_ecf : (r • x).xecf = r * x.xecf := rfl
@[simp] theorem mul_ecf : (x * y).xecf = y.xe2 * x.xecf + y.xe * x.xcf + y.xec * x.xf + y.xecf * x.xe3 := rfl
end simps

instance [Field K] : AddCommGroup (Q K) where
  add_assoc x y z := by apply ext' <;> simp [add_assoc]
  zero_add x := by apply ext' <;> simp
  add_zero x := by apply ext' <;> simp
  add_comm x y := by apply ext' <;> simp [add_comm]
  neg_add_cancel x := by apply ext' <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance [Field K] : Ring (Q K) where
  left_distrib x y z := by apply ext' <;> simp <;> ring
  right_distrib x y z := by apply ext' <;> simp <;> ring
  zero_mul x := by apply ext' <;> simp
  mul_zero x := by apply ext' <;> simp
  mul_assoc x y z := by apply ext' <;> simp <;> ring
  one_mul x := by apply ext' <;> simp
  mul_one x := by apply ext' <;> simp
  neg_add_cancel := neg_add_cancel
  zsmul := zsmulRec

instance [Field K] : Module K (Q K) where
  one_smul x := by apply ext' <;> simp
  mul_smul r s x := by apply ext' <;> simp [mul_assoc]
  smul_zero r := by apply ext' <;> simp
  smul_add r x y := by apply ext' <;> simp [mul_add]
  add_smul r s x := by apply ext' <;> simp [add_mul]
  zero_smul x := by apply ext' <;> simp

instance [Field K] : Algebra K (Q K) := Algebra.ofModule
  (fun r x y => by apply ext' <;> simp <;> ring) (fun r x y => by apply ext' <;> simp <;> ring)

section elements
variable (K) [Field K]
/-- The path `e0`. -/
def pe0 : Q K := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[simp] theorem pe0_e0 : (pe0 K).xe0 = 1 := rfl
@[simp] theorem pe0_e1 : (pe0 K).xe1 = 0 := rfl
@[simp] theorem pe0_e2 : (pe0 K).xe2 = 0 := rfl
@[simp] theorem pe0_e3 : (pe0 K).xe3 = 0 := rfl
@[simp] theorem pe0_e4 : (pe0 K).xe4 = 0 := rfl
@[simp] theorem pe0_a : (pe0 K).xa = 0 := rfl
@[simp] theorem pe0_b : (pe0 K).xb = 0 := rfl
@[simp] theorem pe0_c : (pe0 K).xc = 0 := rfl
@[simp] theorem pe0_d : (pe0 K).xd = 0 := rfl
@[simp] theorem pe0_e : (pe0 K).xe = 0 := rfl
@[simp] theorem pe0_f : (pe0 K).xf = 0 := rfl
@[simp] theorem pe0_g : (pe0 K).xg = 0 := rfl
@[simp] theorem pe0_h : (pe0 K).xh = 0 := rfl
@[simp] theorem pe0_ad : (pe0 K).xad = 0 := rfl
@[simp] theorem pe0_dh : (pe0 K).xdh = 0 := rfl
@[simp] theorem pe0_ha : (pe0 K).xha = 0 := rfl
@[simp] theorem pe0_ec : (pe0 K).xec = 0 := rfl
@[simp] theorem pe0_cf : (pe0 K).xcf = 0 := rfl
@[simp] theorem pe0_gb : (pe0 K).xgb = 0 := rfl
@[simp] theorem pe0_adh : (pe0 K).xadh = 0 := rfl
@[simp] theorem pe0_dha : (pe0 K).xdha = 0 := rfl
@[simp] theorem pe0_ecf : (pe0 K).xecf = 0 := rfl
/-- The path `e1`. -/
def pe1 : Q K := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[simp] theorem pe1_e0 : (pe1 K).xe0 = 0 := rfl
@[simp] theorem pe1_e1 : (pe1 K).xe1 = 1 := rfl
@[simp] theorem pe1_e2 : (pe1 K).xe2 = 0 := rfl
@[simp] theorem pe1_e3 : (pe1 K).xe3 = 0 := rfl
@[simp] theorem pe1_e4 : (pe1 K).xe4 = 0 := rfl
@[simp] theorem pe1_a : (pe1 K).xa = 0 := rfl
@[simp] theorem pe1_b : (pe1 K).xb = 0 := rfl
@[simp] theorem pe1_c : (pe1 K).xc = 0 := rfl
@[simp] theorem pe1_d : (pe1 K).xd = 0 := rfl
@[simp] theorem pe1_e : (pe1 K).xe = 0 := rfl
@[simp] theorem pe1_f : (pe1 K).xf = 0 := rfl
@[simp] theorem pe1_g : (pe1 K).xg = 0 := rfl
@[simp] theorem pe1_h : (pe1 K).xh = 0 := rfl
@[simp] theorem pe1_ad : (pe1 K).xad = 0 := rfl
@[simp] theorem pe1_dh : (pe1 K).xdh = 0 := rfl
@[simp] theorem pe1_ha : (pe1 K).xha = 0 := rfl
@[simp] theorem pe1_ec : (pe1 K).xec = 0 := rfl
@[simp] theorem pe1_cf : (pe1 K).xcf = 0 := rfl
@[simp] theorem pe1_gb : (pe1 K).xgb = 0 := rfl
@[simp] theorem pe1_adh : (pe1 K).xadh = 0 := rfl
@[simp] theorem pe1_dha : (pe1 K).xdha = 0 := rfl
@[simp] theorem pe1_ecf : (pe1 K).xecf = 0 := rfl
/-- The path `e2`. -/
def pe2 : Q K := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[simp] theorem pe2_e0 : (pe2 K).xe0 = 0 := rfl
@[simp] theorem pe2_e1 : (pe2 K).xe1 = 0 := rfl
@[simp] theorem pe2_e2 : (pe2 K).xe2 = 1 := rfl
@[simp] theorem pe2_e3 : (pe2 K).xe3 = 0 := rfl
@[simp] theorem pe2_e4 : (pe2 K).xe4 = 0 := rfl
@[simp] theorem pe2_a : (pe2 K).xa = 0 := rfl
@[simp] theorem pe2_b : (pe2 K).xb = 0 := rfl
@[simp] theorem pe2_c : (pe2 K).xc = 0 := rfl
@[simp] theorem pe2_d : (pe2 K).xd = 0 := rfl
@[simp] theorem pe2_e : (pe2 K).xe = 0 := rfl
@[simp] theorem pe2_f : (pe2 K).xf = 0 := rfl
@[simp] theorem pe2_g : (pe2 K).xg = 0 := rfl
@[simp] theorem pe2_h : (pe2 K).xh = 0 := rfl
@[simp] theorem pe2_ad : (pe2 K).xad = 0 := rfl
@[simp] theorem pe2_dh : (pe2 K).xdh = 0 := rfl
@[simp] theorem pe2_ha : (pe2 K).xha = 0 := rfl
@[simp] theorem pe2_ec : (pe2 K).xec = 0 := rfl
@[simp] theorem pe2_cf : (pe2 K).xcf = 0 := rfl
@[simp] theorem pe2_gb : (pe2 K).xgb = 0 := rfl
@[simp] theorem pe2_adh : (pe2 K).xadh = 0 := rfl
@[simp] theorem pe2_dha : (pe2 K).xdha = 0 := rfl
@[simp] theorem pe2_ecf : (pe2 K).xecf = 0 := rfl
/-- The path `e3`. -/
def pe3 : Q K := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[simp] theorem pe3_e0 : (pe3 K).xe0 = 0 := rfl
@[simp] theorem pe3_e1 : (pe3 K).xe1 = 0 := rfl
@[simp] theorem pe3_e2 : (pe3 K).xe2 = 0 := rfl
@[simp] theorem pe3_e3 : (pe3 K).xe3 = 1 := rfl
@[simp] theorem pe3_e4 : (pe3 K).xe4 = 0 := rfl
@[simp] theorem pe3_a : (pe3 K).xa = 0 := rfl
@[simp] theorem pe3_b : (pe3 K).xb = 0 := rfl
@[simp] theorem pe3_c : (pe3 K).xc = 0 := rfl
@[simp] theorem pe3_d : (pe3 K).xd = 0 := rfl
@[simp] theorem pe3_e : (pe3 K).xe = 0 := rfl
@[simp] theorem pe3_f : (pe3 K).xf = 0 := rfl
@[simp] theorem pe3_g : (pe3 K).xg = 0 := rfl
@[simp] theorem pe3_h : (pe3 K).xh = 0 := rfl
@[simp] theorem pe3_ad : (pe3 K).xad = 0 := rfl
@[simp] theorem pe3_dh : (pe3 K).xdh = 0 := rfl
@[simp] theorem pe3_ha : (pe3 K).xha = 0 := rfl
@[simp] theorem pe3_ec : (pe3 K).xec = 0 := rfl
@[simp] theorem pe3_cf : (pe3 K).xcf = 0 := rfl
@[simp] theorem pe3_gb : (pe3 K).xgb = 0 := rfl
@[simp] theorem pe3_adh : (pe3 K).xadh = 0 := rfl
@[simp] theorem pe3_dha : (pe3 K).xdha = 0 := rfl
@[simp] theorem pe3_ecf : (pe3 K).xecf = 0 := rfl
/-- The path `e4`. -/
def pe4 : Q K := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[simp] theorem pe4_e0 : (pe4 K).xe0 = 0 := rfl
@[simp] theorem pe4_e1 : (pe4 K).xe1 = 0 := rfl
@[simp] theorem pe4_e2 : (pe4 K).xe2 = 0 := rfl
@[simp] theorem pe4_e3 : (pe4 K).xe3 = 0 := rfl
@[simp] theorem pe4_e4 : (pe4 K).xe4 = 1 := rfl
@[simp] theorem pe4_a : (pe4 K).xa = 0 := rfl
@[simp] theorem pe4_b : (pe4 K).xb = 0 := rfl
@[simp] theorem pe4_c : (pe4 K).xc = 0 := rfl
@[simp] theorem pe4_d : (pe4 K).xd = 0 := rfl
@[simp] theorem pe4_e : (pe4 K).xe = 0 := rfl
@[simp] theorem pe4_f : (pe4 K).xf = 0 := rfl
@[simp] theorem pe4_g : (pe4 K).xg = 0 := rfl
@[simp] theorem pe4_h : (pe4 K).xh = 0 := rfl
@[simp] theorem pe4_ad : (pe4 K).xad = 0 := rfl
@[simp] theorem pe4_dh : (pe4 K).xdh = 0 := rfl
@[simp] theorem pe4_ha : (pe4 K).xha = 0 := rfl
@[simp] theorem pe4_ec : (pe4 K).xec = 0 := rfl
@[simp] theorem pe4_cf : (pe4 K).xcf = 0 := rfl
@[simp] theorem pe4_gb : (pe4 K).xgb = 0 := rfl
@[simp] theorem pe4_adh : (pe4 K).xadh = 0 := rfl
@[simp] theorem pe4_dha : (pe4 K).xdha = 0 := rfl
@[simp] theorem pe4_ecf : (pe4 K).xecf = 0 := rfl
/-- The path `a`. -/
def pa : Q K := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[simp] theorem pa_e0 : (pa K).xe0 = 0 := rfl
@[simp] theorem pa_e1 : (pa K).xe1 = 0 := rfl
@[simp] theorem pa_e2 : (pa K).xe2 = 0 := rfl
@[simp] theorem pa_e3 : (pa K).xe3 = 0 := rfl
@[simp] theorem pa_e4 : (pa K).xe4 = 0 := rfl
@[simp] theorem pa_a : (pa K).xa = 1 := rfl
@[simp] theorem pa_b : (pa K).xb = 0 := rfl
@[simp] theorem pa_c : (pa K).xc = 0 := rfl
@[simp] theorem pa_d : (pa K).xd = 0 := rfl
@[simp] theorem pa_e : (pa K).xe = 0 := rfl
@[simp] theorem pa_f : (pa K).xf = 0 := rfl
@[simp] theorem pa_g : (pa K).xg = 0 := rfl
@[simp] theorem pa_h : (pa K).xh = 0 := rfl
@[simp] theorem pa_ad : (pa K).xad = 0 := rfl
@[simp] theorem pa_dh : (pa K).xdh = 0 := rfl
@[simp] theorem pa_ha : (pa K).xha = 0 := rfl
@[simp] theorem pa_ec : (pa K).xec = 0 := rfl
@[simp] theorem pa_cf : (pa K).xcf = 0 := rfl
@[simp] theorem pa_gb : (pa K).xgb = 0 := rfl
@[simp] theorem pa_adh : (pa K).xadh = 0 := rfl
@[simp] theorem pa_dha : (pa K).xdha = 0 := rfl
@[simp] theorem pa_ecf : (pa K).xecf = 0 := rfl
/-- The path `b`. -/
def pb : Q K := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[simp] theorem pb_e0 : (pb K).xe0 = 0 := rfl
@[simp] theorem pb_e1 : (pb K).xe1 = 0 := rfl
@[simp] theorem pb_e2 : (pb K).xe2 = 0 := rfl
@[simp] theorem pb_e3 : (pb K).xe3 = 0 := rfl
@[simp] theorem pb_e4 : (pb K).xe4 = 0 := rfl
@[simp] theorem pb_a : (pb K).xa = 0 := rfl
@[simp] theorem pb_b : (pb K).xb = 1 := rfl
@[simp] theorem pb_c : (pb K).xc = 0 := rfl
@[simp] theorem pb_d : (pb K).xd = 0 := rfl
@[simp] theorem pb_e : (pb K).xe = 0 := rfl
@[simp] theorem pb_f : (pb K).xf = 0 := rfl
@[simp] theorem pb_g : (pb K).xg = 0 := rfl
@[simp] theorem pb_h : (pb K).xh = 0 := rfl
@[simp] theorem pb_ad : (pb K).xad = 0 := rfl
@[simp] theorem pb_dh : (pb K).xdh = 0 := rfl
@[simp] theorem pb_ha : (pb K).xha = 0 := rfl
@[simp] theorem pb_ec : (pb K).xec = 0 := rfl
@[simp] theorem pb_cf : (pb K).xcf = 0 := rfl
@[simp] theorem pb_gb : (pb K).xgb = 0 := rfl
@[simp] theorem pb_adh : (pb K).xadh = 0 := rfl
@[simp] theorem pb_dha : (pb K).xdha = 0 := rfl
@[simp] theorem pb_ecf : (pb K).xecf = 0 := rfl
/-- The path `c`. -/
def pc : Q K := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[simp] theorem pc_e0 : (pc K).xe0 = 0 := rfl
@[simp] theorem pc_e1 : (pc K).xe1 = 0 := rfl
@[simp] theorem pc_e2 : (pc K).xe2 = 0 := rfl
@[simp] theorem pc_e3 : (pc K).xe3 = 0 := rfl
@[simp] theorem pc_e4 : (pc K).xe4 = 0 := rfl
@[simp] theorem pc_a : (pc K).xa = 0 := rfl
@[simp] theorem pc_b : (pc K).xb = 0 := rfl
@[simp] theorem pc_c : (pc K).xc = 1 := rfl
@[simp] theorem pc_d : (pc K).xd = 0 := rfl
@[simp] theorem pc_e : (pc K).xe = 0 := rfl
@[simp] theorem pc_f : (pc K).xf = 0 := rfl
@[simp] theorem pc_g : (pc K).xg = 0 := rfl
@[simp] theorem pc_h : (pc K).xh = 0 := rfl
@[simp] theorem pc_ad : (pc K).xad = 0 := rfl
@[simp] theorem pc_dh : (pc K).xdh = 0 := rfl
@[simp] theorem pc_ha : (pc K).xha = 0 := rfl
@[simp] theorem pc_ec : (pc K).xec = 0 := rfl
@[simp] theorem pc_cf : (pc K).xcf = 0 := rfl
@[simp] theorem pc_gb : (pc K).xgb = 0 := rfl
@[simp] theorem pc_adh : (pc K).xadh = 0 := rfl
@[simp] theorem pc_dha : (pc K).xdha = 0 := rfl
@[simp] theorem pc_ecf : (pc K).xecf = 0 := rfl
/-- The path `d`. -/
def pd : Q K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[simp] theorem pd_e0 : (pd K).xe0 = 0 := rfl
@[simp] theorem pd_e1 : (pd K).xe1 = 0 := rfl
@[simp] theorem pd_e2 : (pd K).xe2 = 0 := rfl
@[simp] theorem pd_e3 : (pd K).xe3 = 0 := rfl
@[simp] theorem pd_e4 : (pd K).xe4 = 0 := rfl
@[simp] theorem pd_a : (pd K).xa = 0 := rfl
@[simp] theorem pd_b : (pd K).xb = 0 := rfl
@[simp] theorem pd_c : (pd K).xc = 0 := rfl
@[simp] theorem pd_d : (pd K).xd = 1 := rfl
@[simp] theorem pd_e : (pd K).xe = 0 := rfl
@[simp] theorem pd_f : (pd K).xf = 0 := rfl
@[simp] theorem pd_g : (pd K).xg = 0 := rfl
@[simp] theorem pd_h : (pd K).xh = 0 := rfl
@[simp] theorem pd_ad : (pd K).xad = 0 := rfl
@[simp] theorem pd_dh : (pd K).xdh = 0 := rfl
@[simp] theorem pd_ha : (pd K).xha = 0 := rfl
@[simp] theorem pd_ec : (pd K).xec = 0 := rfl
@[simp] theorem pd_cf : (pd K).xcf = 0 := rfl
@[simp] theorem pd_gb : (pd K).xgb = 0 := rfl
@[simp] theorem pd_adh : (pd K).xadh = 0 := rfl
@[simp] theorem pd_dha : (pd K).xdha = 0 := rfl
@[simp] theorem pd_ecf : (pd K).xecf = 0 := rfl
/-- The path `e`. -/
def pe : Q K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[simp] theorem pe_e0 : (pe K).xe0 = 0 := rfl
@[simp] theorem pe_e1 : (pe K).xe1 = 0 := rfl
@[simp] theorem pe_e2 : (pe K).xe2 = 0 := rfl
@[simp] theorem pe_e3 : (pe K).xe3 = 0 := rfl
@[simp] theorem pe_e4 : (pe K).xe4 = 0 := rfl
@[simp] theorem pe_a : (pe K).xa = 0 := rfl
@[simp] theorem pe_b : (pe K).xb = 0 := rfl
@[simp] theorem pe_c : (pe K).xc = 0 := rfl
@[simp] theorem pe_d : (pe K).xd = 0 := rfl
@[simp] theorem pe_e : (pe K).xe = 1 := rfl
@[simp] theorem pe_f : (pe K).xf = 0 := rfl
@[simp] theorem pe_g : (pe K).xg = 0 := rfl
@[simp] theorem pe_h : (pe K).xh = 0 := rfl
@[simp] theorem pe_ad : (pe K).xad = 0 := rfl
@[simp] theorem pe_dh : (pe K).xdh = 0 := rfl
@[simp] theorem pe_ha : (pe K).xha = 0 := rfl
@[simp] theorem pe_ec : (pe K).xec = 0 := rfl
@[simp] theorem pe_cf : (pe K).xcf = 0 := rfl
@[simp] theorem pe_gb : (pe K).xgb = 0 := rfl
@[simp] theorem pe_adh : (pe K).xadh = 0 := rfl
@[simp] theorem pe_dha : (pe K).xdha = 0 := rfl
@[simp] theorem pe_ecf : (pe K).xecf = 0 := rfl
/-- The path `f`. -/
def pf : Q K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[simp] theorem pf_e0 : (pf K).xe0 = 0 := rfl
@[simp] theorem pf_e1 : (pf K).xe1 = 0 := rfl
@[simp] theorem pf_e2 : (pf K).xe2 = 0 := rfl
@[simp] theorem pf_e3 : (pf K).xe3 = 0 := rfl
@[simp] theorem pf_e4 : (pf K).xe4 = 0 := rfl
@[simp] theorem pf_a : (pf K).xa = 0 := rfl
@[simp] theorem pf_b : (pf K).xb = 0 := rfl
@[simp] theorem pf_c : (pf K).xc = 0 := rfl
@[simp] theorem pf_d : (pf K).xd = 0 := rfl
@[simp] theorem pf_e : (pf K).xe = 0 := rfl
@[simp] theorem pf_f : (pf K).xf = 1 := rfl
@[simp] theorem pf_g : (pf K).xg = 0 := rfl
@[simp] theorem pf_h : (pf K).xh = 0 := rfl
@[simp] theorem pf_ad : (pf K).xad = 0 := rfl
@[simp] theorem pf_dh : (pf K).xdh = 0 := rfl
@[simp] theorem pf_ha : (pf K).xha = 0 := rfl
@[simp] theorem pf_ec : (pf K).xec = 0 := rfl
@[simp] theorem pf_cf : (pf K).xcf = 0 := rfl
@[simp] theorem pf_gb : (pf K).xgb = 0 := rfl
@[simp] theorem pf_adh : (pf K).xadh = 0 := rfl
@[simp] theorem pf_dha : (pf K).xdha = 0 := rfl
@[simp] theorem pf_ecf : (pf K).xecf = 0 := rfl
/-- The path `g`. -/
def pg : Q K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[simp] theorem pg_e0 : (pg K).xe0 = 0 := rfl
@[simp] theorem pg_e1 : (pg K).xe1 = 0 := rfl
@[simp] theorem pg_e2 : (pg K).xe2 = 0 := rfl
@[simp] theorem pg_e3 : (pg K).xe3 = 0 := rfl
@[simp] theorem pg_e4 : (pg K).xe4 = 0 := rfl
@[simp] theorem pg_a : (pg K).xa = 0 := rfl
@[simp] theorem pg_b : (pg K).xb = 0 := rfl
@[simp] theorem pg_c : (pg K).xc = 0 := rfl
@[simp] theorem pg_d : (pg K).xd = 0 := rfl
@[simp] theorem pg_e : (pg K).xe = 0 := rfl
@[simp] theorem pg_f : (pg K).xf = 0 := rfl
@[simp] theorem pg_g : (pg K).xg = 1 := rfl
@[simp] theorem pg_h : (pg K).xh = 0 := rfl
@[simp] theorem pg_ad : (pg K).xad = 0 := rfl
@[simp] theorem pg_dh : (pg K).xdh = 0 := rfl
@[simp] theorem pg_ha : (pg K).xha = 0 := rfl
@[simp] theorem pg_ec : (pg K).xec = 0 := rfl
@[simp] theorem pg_cf : (pg K).xcf = 0 := rfl
@[simp] theorem pg_gb : (pg K).xgb = 0 := rfl
@[simp] theorem pg_adh : (pg K).xadh = 0 := rfl
@[simp] theorem pg_dha : (pg K).xdha = 0 := rfl
@[simp] theorem pg_ecf : (pg K).xecf = 0 := rfl
/-- The path `h`. -/
def ph : Q K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[simp] theorem ph_e0 : (ph K).xe0 = 0 := rfl
@[simp] theorem ph_e1 : (ph K).xe1 = 0 := rfl
@[simp] theorem ph_e2 : (ph K).xe2 = 0 := rfl
@[simp] theorem ph_e3 : (ph K).xe3 = 0 := rfl
@[simp] theorem ph_e4 : (ph K).xe4 = 0 := rfl
@[simp] theorem ph_a : (ph K).xa = 0 := rfl
@[simp] theorem ph_b : (ph K).xb = 0 := rfl
@[simp] theorem ph_c : (ph K).xc = 0 := rfl
@[simp] theorem ph_d : (ph K).xd = 0 := rfl
@[simp] theorem ph_e : (ph K).xe = 0 := rfl
@[simp] theorem ph_f : (ph K).xf = 0 := rfl
@[simp] theorem ph_g : (ph K).xg = 0 := rfl
@[simp] theorem ph_h : (ph K).xh = 1 := rfl
@[simp] theorem ph_ad : (ph K).xad = 0 := rfl
@[simp] theorem ph_dh : (ph K).xdh = 0 := rfl
@[simp] theorem ph_ha : (ph K).xha = 0 := rfl
@[simp] theorem ph_ec : (ph K).xec = 0 := rfl
@[simp] theorem ph_cf : (ph K).xcf = 0 := rfl
@[simp] theorem ph_gb : (ph K).xgb = 0 := rfl
@[simp] theorem ph_adh : (ph K).xadh = 0 := rfl
@[simp] theorem ph_dha : (ph K).xdha = 0 := rfl
@[simp] theorem ph_ecf : (ph K).xecf = 0 := rfl
/-- The path `ad`. -/
def pad : Q K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[simp] theorem pad_e0 : (pad K).xe0 = 0 := rfl
@[simp] theorem pad_e1 : (pad K).xe1 = 0 := rfl
@[simp] theorem pad_e2 : (pad K).xe2 = 0 := rfl
@[simp] theorem pad_e3 : (pad K).xe3 = 0 := rfl
@[simp] theorem pad_e4 : (pad K).xe4 = 0 := rfl
@[simp] theorem pad_a : (pad K).xa = 0 := rfl
@[simp] theorem pad_b : (pad K).xb = 0 := rfl
@[simp] theorem pad_c : (pad K).xc = 0 := rfl
@[simp] theorem pad_d : (pad K).xd = 0 := rfl
@[simp] theorem pad_e : (pad K).xe = 0 := rfl
@[simp] theorem pad_f : (pad K).xf = 0 := rfl
@[simp] theorem pad_g : (pad K).xg = 0 := rfl
@[simp] theorem pad_h : (pad K).xh = 0 := rfl
@[simp] theorem pad_ad : (pad K).xad = 1 := rfl
@[simp] theorem pad_dh : (pad K).xdh = 0 := rfl
@[simp] theorem pad_ha : (pad K).xha = 0 := rfl
@[simp] theorem pad_ec : (pad K).xec = 0 := rfl
@[simp] theorem pad_cf : (pad K).xcf = 0 := rfl
@[simp] theorem pad_gb : (pad K).xgb = 0 := rfl
@[simp] theorem pad_adh : (pad K).xadh = 0 := rfl
@[simp] theorem pad_dha : (pad K).xdha = 0 := rfl
@[simp] theorem pad_ecf : (pad K).xecf = 0 := rfl
/-- The path `dh`. -/
def pdh : Q K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
@[simp] theorem pdh_e0 : (pdh K).xe0 = 0 := rfl
@[simp] theorem pdh_e1 : (pdh K).xe1 = 0 := rfl
@[simp] theorem pdh_e2 : (pdh K).xe2 = 0 := rfl
@[simp] theorem pdh_e3 : (pdh K).xe3 = 0 := rfl
@[simp] theorem pdh_e4 : (pdh K).xe4 = 0 := rfl
@[simp] theorem pdh_a : (pdh K).xa = 0 := rfl
@[simp] theorem pdh_b : (pdh K).xb = 0 := rfl
@[simp] theorem pdh_c : (pdh K).xc = 0 := rfl
@[simp] theorem pdh_d : (pdh K).xd = 0 := rfl
@[simp] theorem pdh_e : (pdh K).xe = 0 := rfl
@[simp] theorem pdh_f : (pdh K).xf = 0 := rfl
@[simp] theorem pdh_g : (pdh K).xg = 0 := rfl
@[simp] theorem pdh_h : (pdh K).xh = 0 := rfl
@[simp] theorem pdh_ad : (pdh K).xad = 0 := rfl
@[simp] theorem pdh_dh : (pdh K).xdh = 1 := rfl
@[simp] theorem pdh_ha : (pdh K).xha = 0 := rfl
@[simp] theorem pdh_ec : (pdh K).xec = 0 := rfl
@[simp] theorem pdh_cf : (pdh K).xcf = 0 := rfl
@[simp] theorem pdh_gb : (pdh K).xgb = 0 := rfl
@[simp] theorem pdh_adh : (pdh K).xadh = 0 := rfl
@[simp] theorem pdh_dha : (pdh K).xdha = 0 := rfl
@[simp] theorem pdh_ecf : (pdh K).xecf = 0 := rfl
/-- The path `ha`. -/
def pha : Q K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
@[simp] theorem pha_e0 : (pha K).xe0 = 0 := rfl
@[simp] theorem pha_e1 : (pha K).xe1 = 0 := rfl
@[simp] theorem pha_e2 : (pha K).xe2 = 0 := rfl
@[simp] theorem pha_e3 : (pha K).xe3 = 0 := rfl
@[simp] theorem pha_e4 : (pha K).xe4 = 0 := rfl
@[simp] theorem pha_a : (pha K).xa = 0 := rfl
@[simp] theorem pha_b : (pha K).xb = 0 := rfl
@[simp] theorem pha_c : (pha K).xc = 0 := rfl
@[simp] theorem pha_d : (pha K).xd = 0 := rfl
@[simp] theorem pha_e : (pha K).xe = 0 := rfl
@[simp] theorem pha_f : (pha K).xf = 0 := rfl
@[simp] theorem pha_g : (pha K).xg = 0 := rfl
@[simp] theorem pha_h : (pha K).xh = 0 := rfl
@[simp] theorem pha_ad : (pha K).xad = 0 := rfl
@[simp] theorem pha_dh : (pha K).xdh = 0 := rfl
@[simp] theorem pha_ha : (pha K).xha = 1 := rfl
@[simp] theorem pha_ec : (pha K).xec = 0 := rfl
@[simp] theorem pha_cf : (pha K).xcf = 0 := rfl
@[simp] theorem pha_gb : (pha K).xgb = 0 := rfl
@[simp] theorem pha_adh : (pha K).xadh = 0 := rfl
@[simp] theorem pha_dha : (pha K).xdha = 0 := rfl
@[simp] theorem pha_ecf : (pha K).xecf = 0 := rfl
/-- The path `ec`. -/
def pec : Q K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
@[simp] theorem pec_e0 : (pec K).xe0 = 0 := rfl
@[simp] theorem pec_e1 : (pec K).xe1 = 0 := rfl
@[simp] theorem pec_e2 : (pec K).xe2 = 0 := rfl
@[simp] theorem pec_e3 : (pec K).xe3 = 0 := rfl
@[simp] theorem pec_e4 : (pec K).xe4 = 0 := rfl
@[simp] theorem pec_a : (pec K).xa = 0 := rfl
@[simp] theorem pec_b : (pec K).xb = 0 := rfl
@[simp] theorem pec_c : (pec K).xc = 0 := rfl
@[simp] theorem pec_d : (pec K).xd = 0 := rfl
@[simp] theorem pec_e : (pec K).xe = 0 := rfl
@[simp] theorem pec_f : (pec K).xf = 0 := rfl
@[simp] theorem pec_g : (pec K).xg = 0 := rfl
@[simp] theorem pec_h : (pec K).xh = 0 := rfl
@[simp] theorem pec_ad : (pec K).xad = 0 := rfl
@[simp] theorem pec_dh : (pec K).xdh = 0 := rfl
@[simp] theorem pec_ha : (pec K).xha = 0 := rfl
@[simp] theorem pec_ec : (pec K).xec = 1 := rfl
@[simp] theorem pec_cf : (pec K).xcf = 0 := rfl
@[simp] theorem pec_gb : (pec K).xgb = 0 := rfl
@[simp] theorem pec_adh : (pec K).xadh = 0 := rfl
@[simp] theorem pec_dha : (pec K).xdha = 0 := rfl
@[simp] theorem pec_ecf : (pec K).xecf = 0 := rfl
/-- The path `cf`. -/
def pcf : Q K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩
@[simp] theorem pcf_e0 : (pcf K).xe0 = 0 := rfl
@[simp] theorem pcf_e1 : (pcf K).xe1 = 0 := rfl
@[simp] theorem pcf_e2 : (pcf K).xe2 = 0 := rfl
@[simp] theorem pcf_e3 : (pcf K).xe3 = 0 := rfl
@[simp] theorem pcf_e4 : (pcf K).xe4 = 0 := rfl
@[simp] theorem pcf_a : (pcf K).xa = 0 := rfl
@[simp] theorem pcf_b : (pcf K).xb = 0 := rfl
@[simp] theorem pcf_c : (pcf K).xc = 0 := rfl
@[simp] theorem pcf_d : (pcf K).xd = 0 := rfl
@[simp] theorem pcf_e : (pcf K).xe = 0 := rfl
@[simp] theorem pcf_f : (pcf K).xf = 0 := rfl
@[simp] theorem pcf_g : (pcf K).xg = 0 := rfl
@[simp] theorem pcf_h : (pcf K).xh = 0 := rfl
@[simp] theorem pcf_ad : (pcf K).xad = 0 := rfl
@[simp] theorem pcf_dh : (pcf K).xdh = 0 := rfl
@[simp] theorem pcf_ha : (pcf K).xha = 0 := rfl
@[simp] theorem pcf_ec : (pcf K).xec = 0 := rfl
@[simp] theorem pcf_cf : (pcf K).xcf = 1 := rfl
@[simp] theorem pcf_gb : (pcf K).xgb = 0 := rfl
@[simp] theorem pcf_adh : (pcf K).xadh = 0 := rfl
@[simp] theorem pcf_dha : (pcf K).xdha = 0 := rfl
@[simp] theorem pcf_ecf : (pcf K).xecf = 0 := rfl
/-- The path `gb`. -/
def pgb : Q K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
@[simp] theorem pgb_e0 : (pgb K).xe0 = 0 := rfl
@[simp] theorem pgb_e1 : (pgb K).xe1 = 0 := rfl
@[simp] theorem pgb_e2 : (pgb K).xe2 = 0 := rfl
@[simp] theorem pgb_e3 : (pgb K).xe3 = 0 := rfl
@[simp] theorem pgb_e4 : (pgb K).xe4 = 0 := rfl
@[simp] theorem pgb_a : (pgb K).xa = 0 := rfl
@[simp] theorem pgb_b : (pgb K).xb = 0 := rfl
@[simp] theorem pgb_c : (pgb K).xc = 0 := rfl
@[simp] theorem pgb_d : (pgb K).xd = 0 := rfl
@[simp] theorem pgb_e : (pgb K).xe = 0 := rfl
@[simp] theorem pgb_f : (pgb K).xf = 0 := rfl
@[simp] theorem pgb_g : (pgb K).xg = 0 := rfl
@[simp] theorem pgb_h : (pgb K).xh = 0 := rfl
@[simp] theorem pgb_ad : (pgb K).xad = 0 := rfl
@[simp] theorem pgb_dh : (pgb K).xdh = 0 := rfl
@[simp] theorem pgb_ha : (pgb K).xha = 0 := rfl
@[simp] theorem pgb_ec : (pgb K).xec = 0 := rfl
@[simp] theorem pgb_cf : (pgb K).xcf = 0 := rfl
@[simp] theorem pgb_gb : (pgb K).xgb = 1 := rfl
@[simp] theorem pgb_adh : (pgb K).xadh = 0 := rfl
@[simp] theorem pgb_dha : (pgb K).xdha = 0 := rfl
@[simp] theorem pgb_ecf : (pgb K).xecf = 0 := rfl
/-- The path `adh`. -/
def padh : Q K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
@[simp] theorem padh_e0 : (padh K).xe0 = 0 := rfl
@[simp] theorem padh_e1 : (padh K).xe1 = 0 := rfl
@[simp] theorem padh_e2 : (padh K).xe2 = 0 := rfl
@[simp] theorem padh_e3 : (padh K).xe3 = 0 := rfl
@[simp] theorem padh_e4 : (padh K).xe4 = 0 := rfl
@[simp] theorem padh_a : (padh K).xa = 0 := rfl
@[simp] theorem padh_b : (padh K).xb = 0 := rfl
@[simp] theorem padh_c : (padh K).xc = 0 := rfl
@[simp] theorem padh_d : (padh K).xd = 0 := rfl
@[simp] theorem padh_e : (padh K).xe = 0 := rfl
@[simp] theorem padh_f : (padh K).xf = 0 := rfl
@[simp] theorem padh_g : (padh K).xg = 0 := rfl
@[simp] theorem padh_h : (padh K).xh = 0 := rfl
@[simp] theorem padh_ad : (padh K).xad = 0 := rfl
@[simp] theorem padh_dh : (padh K).xdh = 0 := rfl
@[simp] theorem padh_ha : (padh K).xha = 0 := rfl
@[simp] theorem padh_ec : (padh K).xec = 0 := rfl
@[simp] theorem padh_cf : (padh K).xcf = 0 := rfl
@[simp] theorem padh_gb : (padh K).xgb = 0 := rfl
@[simp] theorem padh_adh : (padh K).xadh = 1 := rfl
@[simp] theorem padh_dha : (padh K).xdha = 0 := rfl
@[simp] theorem padh_ecf : (padh K).xecf = 0 := rfl
/-- The path `dha`. -/
def pdha : Q K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
@[simp] theorem pdha_e0 : (pdha K).xe0 = 0 := rfl
@[simp] theorem pdha_e1 : (pdha K).xe1 = 0 := rfl
@[simp] theorem pdha_e2 : (pdha K).xe2 = 0 := rfl
@[simp] theorem pdha_e3 : (pdha K).xe3 = 0 := rfl
@[simp] theorem pdha_e4 : (pdha K).xe4 = 0 := rfl
@[simp] theorem pdha_a : (pdha K).xa = 0 := rfl
@[simp] theorem pdha_b : (pdha K).xb = 0 := rfl
@[simp] theorem pdha_c : (pdha K).xc = 0 := rfl
@[simp] theorem pdha_d : (pdha K).xd = 0 := rfl
@[simp] theorem pdha_e : (pdha K).xe = 0 := rfl
@[simp] theorem pdha_f : (pdha K).xf = 0 := rfl
@[simp] theorem pdha_g : (pdha K).xg = 0 := rfl
@[simp] theorem pdha_h : (pdha K).xh = 0 := rfl
@[simp] theorem pdha_ad : (pdha K).xad = 0 := rfl
@[simp] theorem pdha_dh : (pdha K).xdh = 0 := rfl
@[simp] theorem pdha_ha : (pdha K).xha = 0 := rfl
@[simp] theorem pdha_ec : (pdha K).xec = 0 := rfl
@[simp] theorem pdha_cf : (pdha K).xcf = 0 := rfl
@[simp] theorem pdha_gb : (pdha K).xgb = 0 := rfl
@[simp] theorem pdha_adh : (pdha K).xadh = 0 := rfl
@[simp] theorem pdha_dha : (pdha K).xdha = 1 := rfl
@[simp] theorem pdha_ecf : (pdha K).xecf = 0 := rfl
/-- The path `ecf`. -/
def pecf : Q K := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩
@[simp] theorem pecf_e0 : (pecf K).xe0 = 0 := rfl
@[simp] theorem pecf_e1 : (pecf K).xe1 = 0 := rfl
@[simp] theorem pecf_e2 : (pecf K).xe2 = 0 := rfl
@[simp] theorem pecf_e3 : (pecf K).xe3 = 0 := rfl
@[simp] theorem pecf_e4 : (pecf K).xe4 = 0 := rfl
@[simp] theorem pecf_a : (pecf K).xa = 0 := rfl
@[simp] theorem pecf_b : (pecf K).xb = 0 := rfl
@[simp] theorem pecf_c : (pecf K).xc = 0 := rfl
@[simp] theorem pecf_d : (pecf K).xd = 0 := rfl
@[simp] theorem pecf_e : (pecf K).xe = 0 := rfl
@[simp] theorem pecf_f : (pecf K).xf = 0 := rfl
@[simp] theorem pecf_g : (pecf K).xg = 0 := rfl
@[simp] theorem pecf_h : (pecf K).xh = 0 := rfl
@[simp] theorem pecf_ad : (pecf K).xad = 0 := rfl
@[simp] theorem pecf_dh : (pecf K).xdh = 0 := rfl
@[simp] theorem pecf_ha : (pecf K).xha = 0 := rfl
@[simp] theorem pecf_ec : (pecf K).xec = 0 := rfl
@[simp] theorem pecf_cf : (pecf K).xcf = 0 := rfl
@[simp] theorem pecf_gb : (pecf K).xgb = 0 := rfl
@[simp] theorem pecf_adh : (pecf K).xadh = 0 := rfl
@[simp] theorem pecf_dha : (pecf K).xdha = 0 := rfl
@[simp] theorem pecf_ecf : (pecf K).xecf = 1 := rfl
end elements

theorem decomp [Field K] (x : Q K) : x = x.xe0 • pe0 K + x.xe1 • pe1 K + x.xe2 • pe2 K + x.xe3 • pe3 K + x.xe4 • pe4 K + x.xa • pa K + x.xb • pb K + x.xc • pc K + x.xd • pd K + x.xe • pe K + x.xf • pf K + x.xg • pg K + x.xh • ph K + x.xad • pad K + x.xdh • pdh K + x.xha • pha K + x.xec • pec K + x.xcf • pcf K + x.xgb • pgb K + x.xadh • padh K + x.xdha • pdha K + x.xecf • pecf K := by
  apply ext' <;> simp

instance [Field K] : Module.Finite K (Q K) := by
  classical
  refine ⟨⟨{pe0 K, pe1 K, pe2 K, pe3 K, pe4 K, pa K, pb K, pc K, pd K, pe K, pf K, pg K, ph K, pad K, pdh K, pha K, pec K, pcf K, pgb K, padh K, pdha K, pecf K}, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  rw [decomp x]
  repeat' apply Submodule.add_mem
  all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

section relations
variable (K) [Field K]
theorem pa_src : pa K * pe0 K = pa K := by apply ext' <;> simp
theorem pa_tgt : pe1 K * pa K = pa K := by apply ext' <;> simp
theorem pb_src : pb K * pe0 K = pb K := by apply ext' <;> simp
theorem pb_tgt : pe2 K * pb K = pb K := by apply ext' <;> simp
theorem pc_src : pc K * pe1 K = pc K := by apply ext' <;> simp
theorem pc_tgt : pe2 K * pc K = pc K := by apply ext' <;> simp
theorem pd_src : pd K * pe1 K = pd K := by apply ext' <;> simp
theorem pd_tgt : pe4 K * pd K = pd K := by apply ext' <;> simp
theorem pe_src : pe K * pe2 K = pe K := by apply ext' <;> simp
theorem pe_tgt : pe1 K * pe K = pe K := by apply ext' <;> simp
theorem pf_src : pf K * pe2 K = pf K := by apply ext' <;> simp
theorem pf_tgt : pe3 K * pf K = pf K := by apply ext' <;> simp
theorem pg_src : pg K * pe3 K = pg K := by apply ext' <;> simp
theorem pg_tgt : pe0 K * pg K = pg K := by apply ext' <;> simp
theorem ph_src : ph K * pe4 K = ph K := by apply ext' <;> simp
theorem ph_tgt : pe0 K * ph K = ph K := by apply ext' <;> simp
theorem rel_ac : pc K * pa K = 0 := by apply ext' <;> simp
theorem rel_be : pe K * pb K = 0 := by apply ext' <;> simp
theorem rel_bf : pf K * pb K = 0 := by apply ext' <;> simp
theorem rel_ce : pe K * pc K = 0 := by apply ext' <;> simp
theorem rel_ed : pd K * pe K = 0 := by apply ext' <;> simp
theorem rel_fg : pg K * pf K = 0 := by apply ext' <;> simp
theorem rel_ga : pa K * pg K = 0 := by apply ext' <;> simp
theorem rel_hb : pb K * ph K = 0 := by apply ext' <;> simp
theorem rel_had : pd K * (pa K * ph K) = 0 := by apply ext' <;> simp
theorem rel_adha : pa K * (ph K * (pd K * pa K)) = 0 := by apply ext' <;> simp
theorem idem_00 : pe0 K * pe0 K = pe0 K := by apply ext' <;> simp
theorem idem_01 : pe0 K * pe1 K = 0 := by apply ext' <;> simp
theorem idem_02 : pe0 K * pe2 K = 0 := by apply ext' <;> simp
theorem idem_03 : pe0 K * pe3 K = 0 := by apply ext' <;> simp
theorem idem_04 : pe0 K * pe4 K = 0 := by apply ext' <;> simp
theorem idem_10 : pe1 K * pe0 K = 0 := by apply ext' <;> simp
theorem idem_11 : pe1 K * pe1 K = pe1 K := by apply ext' <;> simp
theorem idem_12 : pe1 K * pe2 K = 0 := by apply ext' <;> simp
theorem idem_13 : pe1 K * pe3 K = 0 := by apply ext' <;> simp
theorem idem_14 : pe1 K * pe4 K = 0 := by apply ext' <;> simp
theorem idem_20 : pe2 K * pe0 K = 0 := by apply ext' <;> simp
theorem idem_21 : pe2 K * pe1 K = 0 := by apply ext' <;> simp
theorem idem_22 : pe2 K * pe2 K = pe2 K := by apply ext' <;> simp
theorem idem_23 : pe2 K * pe3 K = 0 := by apply ext' <;> simp
theorem idem_24 : pe2 K * pe4 K = 0 := by apply ext' <;> simp
theorem idem_30 : pe3 K * pe0 K = 0 := by apply ext' <;> simp
theorem idem_31 : pe3 K * pe1 K = 0 := by apply ext' <;> simp
theorem idem_32 : pe3 K * pe2 K = 0 := by apply ext' <;> simp
theorem idem_33 : pe3 K * pe3 K = pe3 K := by apply ext' <;> simp
theorem idem_34 : pe3 K * pe4 K = 0 := by apply ext' <;> simp
theorem idem_40 : pe4 K * pe0 K = 0 := by apply ext' <;> simp
theorem idem_41 : pe4 K * pe1 K = 0 := by apply ext' <;> simp
theorem idem_42 : pe4 K * pe2 K = 0 := by apply ext' <;> simp
theorem idem_43 : pe4 K * pe3 K = 0 := by apply ext' <;> simp
theorem idem_44 : pe4 K * pe4 K = pe4 K := by apply ext' <;> simp
theorem sum_idem : pe0 K + pe1 K + pe2 K + pe3 K + pe4 K = 1 := by apply ext' <;> simp
theorem comp_ad : pad K = pd K * pa K := by apply ext' <;> simp
theorem comp_dh : pdh K = ph K * pd K := by apply ext' <;> simp
theorem comp_ha : pha K = pa K * ph K := by apply ext' <;> simp
theorem comp_ec : pec K = pc K * pe K := by apply ext' <;> simp
theorem comp_cf : pcf K = pf K * pc K := by apply ext' <;> simp
theorem comp_gb : pgb K = pb K * pg K := by apply ext' <;> simp
theorem comp_adh : padh K = ph K * (pd K * pa K) := by apply ext' <;> simp
theorem comp_dha : pdha K = pa K * (ph K * pd K) := by apply ext' <;> simp
theorem comp_ecf : pecf K = pf K * (pc K * pe K) := by apply ext' <;> simp
end relations

end Q

/-! ## String filtrations: shared definitions -/
namespace Rep
open Q

inductive Ar | a | b | c | d | e | f | g | h
  deriving DecidableEq

/-- The arrow as an element of `Q K`. -/
def Ar.el (K : Type) [Field K] : Ar → Q K
  | .a => pa K | .b => pb K | .c => pc K | .d => pd K
  | .e => pe K | .f => pf K | .g => pg K | .h => ph K

/-- The vertex idempotents. -/
def vt (K : Type) [Field K] : Fin 5 → Q K
  | 0 => pe0 K | 1 => pe1 K | 2 => pe2 K | 3 => pe3 K | 4 => pe4 K

def Ar.src : Ar → Fin 5
  | .a => 0 | .b => 0 | .c => 1 | .d => 1 | .e => 2 | .f => 2 | .g => 3 | .h => 4
def Ar.tgt : Ar → Fin 5
  | .a => 1 | .b => 2 | .c => 2 | .d => 4 | .e => 1 | .f => 3 | .g => 0 | .h => 0
/-- `true` is the side `+`, `false` the side `-` (see repfin-plan.md). -/
def Ar.srcSide : Ar → Bool
  | .a => true | .b => false | .c => true | .d => false
  | .e => true | .f => false | .g => true | .h => false
def Ar.tgtSide : Ar → Bool
  | .a => true | .b => false | .c => true | .d => true
  | .e => false | .f => true | .g => true | .h => false

/-- The arrow `q` is incident to `v` on side `s`. -/
def Ar.On (q : Ar) (v : Fin 5) (s : Bool) : Prop :=
  (q.src = v ∧ q.srcSide = s) ∨ (q.tgt = v ∧ q.tgtSide = s)

instance (q : Ar) (v : Fin 5) (s : Bool) : Decidable (q.On v s) := by
  unfold Ar.On; infer_instance

variable {K X : Type} [Field K] [AddCommGroup X] [Module K X] [Module (Q K) X]
  [IsScalarTower K (Q K) X]

variable (K X) in
/-- The space `X_v`. -/
def Xv (v : Fin 5) : Submodule K X := LinearMap.range (Algebra.lsmul K K X (vt K v))

/-- One step of a filtration of `X_v` on side `s`, with string bound `N`. -/
def Good (N : ℕ) (v : Fin 5) (s : Bool) (C C' : Submodule K X) : Prop :=
  C' ≤ Xv K X v ∧ ∀ x ∈ C', ∀ θ : X →ₗ[K] K, (∀ u, θ (vt K v • u) = θ u) → (∀ u ∈ C, θ u = 0) →
    ∃ (ψ : X →ₗ[K] X) (m : ℕ), m ≤ N ∧ LinearMap.trace K X ψ = (m : K) * θ x ∧
      Module.finrank K (LinearMap.range ψ) ≤ N ∧
      (∀ (i : Fin 5) (u : X), ψ (vt K i • u) = vt K i • ψ u) ∧
      (∀ (q : Ar) (u : X), q.el K • ψ u - ψ (q.el K • u) =
        if q.On v s then -(θ u • (q.el K • x) - θ (q.el K • u) • x) else 0)

/-- Finitely many steps. -/
def Chain (N : ℕ) (v : Fin 5) (s : Bool) : Submodule K X → Submodule K X → Prop :=
  Relation.ReflTransGen (Good N v s)

/-- In arrow followed by out arrow on the same side is zero. -/
theorem same_side_zero (q r : Ar) (h : q.tgt = r.src) (hs : q.tgtSide = r.srcSide) :
    r.el K * q.el K = 0 := by
  cases q <;> cases r <;> first
    | (exact absurd h (by decide))
    | (exact absurd hs (by decide))
    | (apply ext' <;> simp [Ar.el])

theorem el_src (q : Ar) : q.el K * vt K q.src = q.el K := by
  cases q <;> apply ext' <;> simp [Ar.el, Ar.src, vt]
theorem tgt_el (q : Ar) : vt K q.tgt * q.el K = q.el K := by
  cases q <;> apply ext' <;> simp [Ar.el, Ar.tgt, vt]

end Rep

/-! ## L1 : bounded indecomposables over a finite ring -/

theorem h3_finite_module_structures (A C : Type) [Ring A] [Finite A] [Finite C] :
    Finite (Σ (_ : AddCommGroup C), Module A C) := by
  have h1 : Finite (AddCommGroup C) :=
    Finite.of_injective
      (fun g : AddCommGroup C => (letI := g; HAdd.hAdd : C → C → C))
      (fun _ _ hg => AddCommGroup.ext hg)
  have h2 : ∀ _ : AddCommGroup C, Finite (Module A C) := fun _ =>
    Finite.of_injective
      (fun P : Module A C => (letI := P; fun (a : A) (x : C) => a • x))
      (fun P Q hPQ => Module.ext' P Q (fun r x => congrFun (congrFun hPQ r) x))
  infer_instance

theorem h3_isRepFinite_of_carriers (A : Type) [Ring A] [Finite A] (ι : Type) [Finite ι]
    (C : ι → Type) [∀ i, Finite (C i)]
    (h : ∀ (X : Type) [AddCommGroup X] [Module A X] [Module.Finite A X],
      IsIndecomposable A X → ∃ i, Nonempty (C i ≃ X)) : IsRepFinite A := by
  let T := Σ (i : ι) (_ : AddCommGroup (C i)), Module A (C i)
  have hT : Finite T := by
    have h3 : ∀ i, Finite (Σ (_ : AddCommGroup (C i)), Module A (C i)) :=
      fun i => h3_finite_module_structures A (C i)
    infer_instance
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  refine ⟨c, fun i => C (e.symm i).1, fun i => (e.symm i).2.1, fun i => (e.symm i).2.2, ?_⟩
  intro X _ _ _ hX
  obtain ⟨i, ⟨f⟩⟩ := h X hX
  let t : T := ⟨i, f.addCommGroup, f.module A⟩
  refine ⟨e t, ?_⟩
  have key : ∀ s : T, s = t →
      (letI := s.2.1; letI := s.2.2; Nonempty (X ≃ₗ[A] C s.1)) := by
    rintro s rfl
    let _ := f.addCommGroup
    let _ := f.module A
    exact ⟨(f.linearEquiv A).symm⟩
  exact key _ (e.symm_apply_apply t)

theorem h3_isRepFinite_of_card_le (A : Type) [Ring A] [Finite A] (N : ℕ)
    (h : ∀ (X : Type) [AddCommGroup X] [Module A X] [Module.Finite A X],
      IsIndecomposable A X → Nat.card X ≤ N) : IsRepFinite A := by
  refine h3_isRepFinite_of_carriers A (Fin (N + 1)) (fun m => Fin m) ?_
  intro X _ _ _ hX
  have : Finite X := Module.finite_of_finite A
  exact ⟨⟨Nat.card X, Nat.lt_succ_of_le (h X hX)⟩, ⟨(Finite.equivFin X).symm⟩⟩

theorem h3_isRepFinite_of_finite_field (K : Type) [Field K] [Finite K] (A : Type) [Ring A]
    [Algebra K A] [Module.Finite K A] (N : ℕ)
    (h : ∀ (X : Type) [AddCommGroup X] [Module A X] [Module.Finite A X],
      IsIndecomposable A X → Nat.card X ≤ N) : IsRepFinite A :=
  haveI : Finite A := Module.finite_of_finite K
  h3_isRepFinite_of_card_le A N h

theorem h3_isRepFinite_of_finrank_le (K : Type) [Field K] [Finite K] (A : Type) [Ring A]
    [Algebra K A] [Module.Finite K A] (N : ℕ)
    (h : ∀ (X : Type) [AddCommGroup X] [Module A X] [Module K X] [IsScalarTower K A X]
      [Module.Finite A X], IsIndecomposable A X → Module.finrank K X ≤ N) : IsRepFinite A := by
  have : Finite A := Module.finite_of_finite K
  refine h3_isRepFinite_of_card_le A (Nat.card K ^ N) ?_
  intro X _ _ _ hX
  let : Module K X := Module.compHom X (algebraMap K A)
  have : IsScalarTower K A X := ⟨fun k a x => by
    change (k • a) • x = algebraMap K A k • (a • x)
    rw [Algebra.smul_def, mul_smul]⟩
  have : Module.Finite K X := Module.Finite.trans A X
  rw [Module.natCard_eq_pow_finrank (K := K) (V := X)]
  exact Nat.pow_le_pow_right Nat.card_pos (h X hX)


/-! ## Helper 5, part 1 : from chains to a dimension bound -/
namespace Rep
open Q

theorem h5_two_chains {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    (R S : Submodule K X → Submodule K X → Prop) (hR : ∀ C C', R C C' → C ≤ C')
    (hS : ∀ C C', S C C' → C ≤ C') (V : Submodule K X) (hV : V ≠ ⊥)
    (h1 : Relation.ReflTransGen R ⊥ V) (h2 : Relation.ReflTransGen S ⊥ V) :
    ∃ C C' D D', R C C' ∧ S D D' ∧ ∃ x, x ∈ C' ∧ x ∈ D' ∧ x ∉ C ⊔ D := by
  by_contra hcon
  have hcon' : ∀ C C' D D', R C C' → S D D' → ∀ x, x ∈ C' → x ∈ D' → x ∈ C ⊔ D := by
    intro C C' D D' hC hD x hx hx'
    by_contra hx2
    exact hcon ⟨C, C', D, D', hC, hD, x, hx, hx', hx2⟩
  have key : ∀ E, Relation.ReflTransGen R ⊥ E → ∀ F, Relation.ReflTransGen S ⊥ F →
      ∀ x, x ∈ E → x ∈ F → x = 0 := by
    intro E hE
    induction hE with
    | refl => intro F _ x hx _; exact (Submodule.mem_bot K).1 hx
    | @tail C C' _ hCC' ihC =>
      intro F hF
      induction hF with
      | refl => intro x _ hx; exact (Submodule.mem_bot K).1 hx
      | @tail D D' hD hDD' ihD =>
        intro x hx hx'
        obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 (hcon' C C' D D' hCC' hDD' x hx hx')
        have hd0 : d = 0 :=
          ihD d (by simpa using C'.sub_mem hx (hR _ _ hCC' hc)) hd
        have hc0 : c = 0 :=
          ihC D' (hD.tail hDD') c hc (by simpa using D'.sub_mem hx' (hS _ _ hDD' hd))
        rw [hc0, hd0, add_zero]
  exact hV ((Submodule.eq_bot_iff _).2 fun x hx => key V h1 V h2 x hx hx)

theorem h5_vt_mul (K : Type) [Field K] (i j : Fin 5) :
    vt K i * vt K j = if i = j then vt K i else 0 := by
  fin_cases i <;> fin_cases j <;> apply ext' <;> simp [vt]

theorem h5_not_both (q : Ar) (v : Fin 5) : ¬ (q.On v true ∧ q.On v false) := by
  revert v; cases q <;> decide

theorem h5_neither (q : Ar) (v : Fin 5) (h1 : ¬ q.On v true) (h2 : ¬ q.On v false) :
    q.src ≠ v ∧ q.tgt ≠ v := by
  revert v; cases q <;> decide

section
variable {K X : Type} [Field K] [AddCommGroup X] [Module K X]

theorem h5_finrank_range_add [Module.Finite K X] (f g : X →ₗ[K] X) :
    Module.finrank K (LinearMap.range (f + g)) ≤
      Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.range g) := by
  refine le_trans (Submodule.finrank_mono (t := LinearMap.range f ⊔ LinearMap.range g) ?_)
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨u, rfl⟩
  exact Submodule.add_mem_sup ⟨u, rfl⟩ ⟨u, rfl⟩

theorem h5_finrank_smulRight [Module.Finite K X] (θ : X →ₗ[K] K) (x : X) :
    Module.finrank K (LinearMap.range (θ.smulRight x)) ≤ 1 := by
  refine le_trans (Submodule.finrank_mono (t := Submodule.span K {x}) ?_) 
    ((finrank_span_le_card ({x} : Set X)).trans (by simp))
  rintro _ ⟨u, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)

theorem h5_trace_smulRight [Module.Finite K X] (θ : X →ₗ[K] K) (x : X) :
    LinearMap.trace K X (θ.smulRight x) = θ x := by
  exact LinearMap.trace_smulRight θ x

end

section
variable {K X : Type} [Field K] [AddCommGroup X] [Module K X] [Module (Q K) X]
  [IsScalarTower K (Q K) X]

theorem h5_vt_smul {v : Fin 5} {u : X} (hu : u ∈ Xv K X v) : vt K v • u = u := by
  obtain ⟨w, rfl⟩ := hu
  change vt K v • (vt K v • w) = vt K v • w
  rw [smul_smul, h5_vt_mul, if_pos rfl]

theorem h5_smul_comm (r : K) (a : Q K) (u : X) : a • (r • u) = r • (a • u) :=
  (map_smul (Algebra.lsmul K K X a) r u)

theorem h5_exists_ne_bot [Nontrivial X] : ∃ v : Fin 5, Xv K X v ≠ ⊥ := by
  by_contra hcon
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have h0 : ∀ v : Fin 5, vt K v • x = 0 := by
    intro v
    have hb : Xv K X v = ⊥ := by
      by_contra hb
      exact hcon ⟨v, hb⟩
    have hm : vt K v • x ∈ Xv K X v := ⟨x, rfl⟩
    rw [hb] at hm
    exact (Submodule.mem_bot K).1 hm
  apply hx
  have h1 : (vt K 0 + vt K 1 + vt K 2 + vt K 3 + vt K 4) • x = x := by
    rw [show vt K 0 + vt K 1 + vt K 2 + vt K 3 + vt K 4 = 1 from sum_idem K, one_smul]
  rw [← h1]
  simp only [add_smul, h0, add_zero]

theorem h5_exists_functional {v : Fin 5} {W : Submodule K X} (hW : W ≤ Xv K X v) {x : X}
    (hx : x ∈ Xv K X v) (hxW : x ∉ W) :
    ∃ θ : X →ₗ[K] K, (∀ u, θ (vt K v • u) = θ u) ∧ (∀ u ∈ W, θ u = 0) ∧ θ x = 1 := by
  obtain ⟨f, hf, hfW⟩ := Submodule.exists_le_ker_of_notMem hxW
  refine ⟨(f x)⁻¹ • (f ∘ₗ (Algebra.lsmul K K X (vt K v) : X →ₗ[K] X)), ?_, ?_, ?_⟩
  · intro u
    change (f x)⁻¹ * f (vt K v • (vt K v • u)) = (f x)⁻¹ * f (vt K v • u)
    rw [smul_smul, h5_vt_mul, if_pos rfl]
  · intro u hu
    change (f x)⁻¹ * f (vt K v • u) = 0
    rw [h5_vt_smul (hW hu), show f u = 0 from hfW hu, mul_zero]
  · change (f x)⁻¹ * f (vt K v • x) = 1
    rw [h5_vt_smul hx, inv_mul_cancel₀ hf]

theorem h5_commutes (φ : X →ₗ[K] X) (hv : ∀ (i : Fin 5) (u : X), φ (vt K i • u) = vt K i • φ u)
    (hq : ∀ (q : Ar) (u : X), φ (q.el K • u) = q.el K • φ u) (a : Q K) (u : X) :
    φ (a • u) = a • φ u := by
  let P : Q K → Prop := fun a => ∀ u, φ (a • u) = a • φ u
  have hadd : ∀ a b, P a → P b → P (a + b) := fun a b ha hb u => by
    rw [add_smul, map_add, ha u, hb u, add_smul]
  have hsm : ∀ (r : K) a, P a → P (r • a) := fun r a ha u => by
    rw [smul_assoc, map_smul, ha u, smul_assoc]
  have hmul : ∀ a b, P a → P b → P (a * b) := fun a b ha hb u => by
    rw [mul_smul, ha, hb, mul_smul]
  have e0 : P (pe0 K) := hv 0
  have e1 : P (pe1 K) := hv 1
  have e2 : P (pe2 K) := hv 2
  have e3 : P (pe3 K) := hv 3
  have e4 : P (pe4 K) := hv 4
  have a1 : P (pa K) := hq .a
  have a2 : P (pb K) := hq .b
  have a3 : P (pc K) := hq .c
  have a4 : P (pd K) := hq .d
  have a5 : P (pe K) := hq .e
  have a6 : P (pf K) := hq .f
  have a7 : P (pg K) := hq .g
  have a8 : P (ph K) := hq .h
  have b1 : P (pad K) := by rw [comp_ad]; exact hmul _ _ a4 a1
  have b2 : P (pdh K) := by rw [comp_dh]; exact hmul _ _ a8 a4
  have b3 : P (pha K) := by rw [comp_ha]; exact hmul _ _ a1 a8
  have b4 : P (pec K) := by rw [comp_ec]; exact hmul _ _ a3 a5
  have b5 : P (pcf K) := by rw [comp_cf]; exact hmul _ _ a6 a3
  have b6 : P (pgb K) := by rw [comp_gb]; exact hmul _ _ a2 a7
  have b7 : P (padh K) := by rw [comp_adh]; exact hmul _ _ a8 (hmul _ _ a4 a1)
  have b8 : P (pdha K) := by rw [comp_dha]; exact hmul _ _ a1 (hmul _ _ a8 a4)
  have b9 : P (pecf K) := by rw [comp_ecf]; exact hmul _ _ a6 (hmul _ _ a3 a5)
  have key : P a := by
    rw [decomp a]
    repeat' apply hadd
    all_goals apply hsm
    all_goals assumption
  exact key u

theorem h5_fitting [Module.Finite K X] (hX : IsIndecomposable (Q K) X) (φ : X →ₗ[Q K] X)
    (φ' : X →ₗ[K] X) (hφ : ∀ u, φ' u = φ u) (ht : LinearMap.trace K X φ' ≠ 0) :
    Function.Injective φ' := by
  have hN : IsNoetherian (Q K) X := isNoetherian_of_tower K inferInstance
  have hA : IsArtinian (Q K) X := isArtinian_of_tower K inferInstance
  rcases hX.2 _ _ (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow φ) with h | h
  · have h1 : LinearMap.ker φ = ⊥ := by
      rw [eq_bot_iff, ← h]
      exact le_iSup_of_le (f := fun n => LinearMap.ker (φ ^ n)) 1 (by rw [pow_one])
    intro u w huw
    exact LinearMap.ker_eq_bot.1 h1 (by rw [← hφ, ← hφ, huw])
  · exfalso
    have h2 := (LinearMap.isCompl_iSup_ker_pow_iInf_range_pow φ).sup_eq_top
    rw [h, sup_bot_eq] at h2
    obtain ⟨n, hn⟩ := (LinearMap.eventually_iSup_ker_pow_eq φ).exists
    rw [h2] at hn
    have hpow : ∀ (n : ℕ) (u : X), (φ' ^ n) u = (φ ^ n) u := by
      intro n
      induction n with
      | zero => intro u; rfl
      | succ n ih => intro u; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hφ]
    have h3 : IsNilpotent φ' := by
      refine ⟨n, LinearMap.ext fun u => ?_⟩
      rw [hpow]
      have : u ∈ LinearMap.ker (φ ^ n) := by rw [← hn]; trivial
      exact this
    exact ht (LinearMap.isNilpotent_trace_of_isNilpotent h3).eq_zero

end

/-- Chains of `Good` steps with inclusions, from `⊥` to every `X_v` on both sides, bound the
dimension of an indecomposable module. -/
theorem h5_bound (K X : Type) [Field K] [AddCommGroup X] [Module K X] [Module (Q K) X]
    [IsScalarTower K (Q K) X] [Module.Finite K X] (N : ℕ)
    (hchar : ∀ m : ℕ, 0 < m → m ≤ 2 * N + 1 → (m : K) ≠ 0)
    (hch : ∀ (v : Fin 5) (s : Bool), Relation.ReflTransGen
      (fun C C' : Submodule K X => C ≤ C' ∧ Good N v s C C') ⊥ (Xv K X v))
    (hX : IsIndecomposable (Q K) X) : Module.finrank K X ≤ 2 * N + 1 := by
  have := hX.1
  obtain ⟨v, hv⟩ := h5_exists_ne_bot (K := K) (X := X)
  obtain ⟨C, C', D, D', ⟨hC, hC'⟩, ⟨hD, hD'⟩, x, hxC, hxD, hx⟩ :=
    h5_two_chains _ _ (fun _ _ h => h.1) (fun _ _ h => h.1) _ hv (hch v true) (hch v false)
  have hxv : x ∈ Xv K X v := hC'.1 hxC
  obtain ⟨θ, hθv, hθ0, hθx⟩ := h5_exists_functional
    (sup_le (hC.trans hC'.1) (hD.trans hD'.1)) hxv hx
  obtain ⟨ψ, m, hm, htr, hrk, hcv, hcq⟩ := hC'.2 x hxC θ hθv
    (fun u hu => hθ0 u (Submodule.mem_sup_left hu))
  obtain ⟨ψ', m', hm', htr', hrk', hcv', hcq'⟩ := hD'.2 x hxD θ hθv
    (fun u hu => hθ0 u (Submodule.mem_sup_right hu))
  let φ' : X →ₗ[K] X := θ.smulRight x + ψ + ψ'
  have hφ' : ∀ u, φ' u = θ u • x + ψ u + ψ' u := fun u => rfl
  have hvx : vt K v • x = x := h5_vt_smul hxv
  have hcomv : ∀ (i : Fin 5) (u : X), φ' (vt K i • u) = vt K i • φ' u := by
    intro i u
    rw [hφ', hφ', hcv, hcv', smul_add, smul_add, h5_smul_comm]
    congr 2
    by_cases hi : i = v
    · subst hi
      rw [hθv, hvx]
    · have h1 : vt K i • x = 0 := by
        rw [← hvx, smul_smul, h5_vt_mul, if_neg hi, zero_smul]
      have h2 : θ (vt K i • u) = 0 := by
        rw [← hθv, smul_smul, h5_vt_mul, if_neg (Ne.symm hi), zero_smul, map_zero]
      rw [h1, h2, smul_zero, zero_smul]
  have hcomq : ∀ (q : Ar) (u : X), φ' (q.el K • u) = q.el K • φ' u := by
    intro q u
    have h1 := hcq q u
    have h2 := hcq' q u
    rw [hφ', hφ', smul_add, smul_add, h5_smul_comm]
    have goal : θ u • (q.el K • x) - θ (q.el K • u) • x + (q.el K • ψ u - ψ (q.el K • u))
        + (q.el K • ψ' u - ψ' (q.el K • u)) = 0 := by
      rw [h1, h2]
      by_cases ht : q.On v true
      · have hf : ¬ q.On v false := fun hf => h5_not_both q v ⟨ht, hf⟩
        rw [if_pos ht, if_neg hf]
        abel
      · by_cases hf : q.On v false
        · rw [if_neg ht, if_pos hf]
          abel
        · obtain ⟨hs, htg⟩ := h5_neither q v ht hf
          have h3 : q.el K • x = 0 := by
            rw [← hvx, smul_smul, ← el_src q, mul_assoc, h5_vt_mul, if_neg hs, mul_zero,
              zero_smul]
          have h4 : θ (q.el K • u) = 0 := by
            rw [← hθv, smul_smul, ← tgt_el q, ← mul_assoc, h5_vt_mul, if_neg (Ne.symm htg),
              zero_mul, zero_smul, map_zero]
          rw [if_neg ht, if_neg hf, h3, h4, smul_zero, zero_smul]
          simp
    refine (sub_eq_zero.1 ?_).symm
    rw [← goal]
    abel
  let φ : X →ₗ[Q K] X :=
    { toFun := φ', map_add' := map_add φ', map_smul' := h5_commutes φ' hcomv hcomq }
  have htrace : LinearMap.trace K X φ' ≠ 0 := by
    have h1 : LinearMap.trace K X φ' = ((1 + m + m' : ℕ) : K) := by
      change LinearMap.trace K X (θ.smulRight x + ψ + ψ') = _
      rw [map_add, map_add, h5_trace_smulRight, htr, htr', hθx]
      push_cast
      ring
    rw [h1]
    exact hchar _ (by omega) (by omega)
  have hinj := h5_fitting hX φ φ' (fun _ => rfl) htrace
  rw [← LinearMap.finrank_range_of_inj hinj]
  have h1 := h5_finrank_range_add (θ.smulRight x + ψ) ψ'
  have h2 := h5_finrank_range_add (θ.smulRight x) ψ
  have h3 := h5_finrank_smulRight θ x
  change Module.finrank K (LinearMap.range (θ.smulRight x + ψ + ψ')) ≤ _
  omega

instance h5_fact : Fact (Nat.Prime 101) := ⟨by norm_num⟩

theorem h5_repFinite (N : ℕ) (hN : N ≤ 20)
    (hch : ∀ (X : Type) [AddCommGroup X] [Module (ZMod 101) X] [Module (Q (ZMod 101)) X]
      [IsScalarTower (ZMod 101) (Q (ZMod 101)) X] [Module.Finite (ZMod 101) X]
      (v : Fin 5) (s : Bool), Relation.ReflTransGen
        (fun C C' : Submodule (ZMod 101) X => C ≤ C' ∧ Good N v s C C') ⊥
        (Xv (ZMod 101) X v)) : IsRepFinite (Q (ZMod 101)) := by
  refine h3_isRepFinite_of_finrank_le (ZMod 101) (Q (ZMod 101)) (2 * N + 1) ?_
  intro X _ _ _ _ _ hX
  have : Module.Finite (ZMod 101) X := Module.Finite.trans (Q (ZMod 101)) X
  refine h5_bound (ZMod 101) X N ?_ (fun v s => hch X v s) hX
  intro m hm hm' h0
  have h1 := (ZMod.natCast_eq_zero_iff m 101).1 h0
  have h2 := Nat.le_of_dvd hm h1
  omega

end Rep

/-! ## Helper 5, part 2 : the algebra has exactly five simple modules -/
namespace Rep
open Q

/-- The five characters of `Q K`. -/
def h5_chi (K : Type) [Field K] (i : Fin 5) : Q K →+* K where
  toFun x := match i with
    | 0 => x.xe0 | 1 => x.xe1 | 2 => x.xe2 | 3 => x.xe3 | 4 => x.xe4
  map_one' := by fin_cases i <;> rfl
  map_mul' x y := by fin_cases i <;> exact mul_comm _ _
  map_zero' := by fin_cases i <;> rfl
  map_add' x y := by fin_cases i <;> rfl

theorem h5_chi_smul {K : Type} [Field K] (i : Fin 5) (r : K) (x : Q K) :
    h5_chi K i (r • x) = r * h5_chi K i x := by
  fin_cases i <;> rfl

theorem h5_chi_vt (K : Type) [Field K] (i j : Fin 5) :
    h5_chi K i (vt K j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem h5_nil {K : Type} [Field K] (y : Q K) (hy : ∀ i, h5_chi K i y = 0) :
    y * (y * (y * y)) = 0 := by
  have h0 : y.xe0 = 0 := hy 0
  have h1 : y.xe1 = 0 := hy 1
  have h2 : y.xe2 = 0 := hy 2
  have h3 : y.xe3 = 0 := hy 3
  have h4 : y.xe4 = 0 := hy 4
  apply ext' <;> simp [h0, h1, h2, h3, h4]

theorem h5_rad {K X : Type} [Field K] [AddCommGroup X] [Module (Q K) X]
    [IsSimpleModule (Q K) X] (y : Q K) (hy : ∀ i, h5_chi K i y = 0) (u : X) : y • u = 0 := by
  by_contra hne
  obtain ⟨b, hb⟩ := IsSimpleModule.toSpanSingleton_surjective (Q K) hne u
  have hb' : (b * y) • u = u := by rw [mul_smul]; exact hb
  have hz := h5_nil (b * y) (fun i => by rw [map_mul, hy, mul_zero])
  generalize b * y = c at hb' hz
  have h1 : (c * (c * (c * c))) • u = u := by
    rw [mul_smul, mul_smul, mul_smul, hb', hb', hb', hb']
  rw [hz, zero_smul] at h1
  exact hne (by rw [← h1, smul_zero])

/-- The simple module at the vertex `i`. -/
def h5_S (K : Type) (_ : Fin 5) : Type := K

instance h5_S_group (K : Type) [Field K] (i : Fin 5) : AddCommGroup (h5_S K i) :=
  inferInstanceAs (AddCommGroup K)

instance h5_S_module (K : Type) [Field K] (i : Fin 5) : Module (Q K) (h5_S K i) :=
  Module.compHom K (h5_chi K i)

/-- An element of `K` as an element of the simple module. -/
def h5_mk {K : Type} (i : Fin 5) (r : K) : h5_S K i := r

theorem h5_smul_mk {K : Type} [Field K] (i : Fin 5) (a : Q K) (r : K) :
    a • h5_mk i r = h5_mk i (h5_chi K i a * r) := rfl

theorem h5_mk_zero {K : Type} [Field K] (i : Fin 5) : h5_mk i (0 : K) = 0 := rfl

theorem h5_S_simple (K : Type) [Field K] (i : Fin 5) : IsSimpleModule (Q K) (h5_S K i) := by
  have : Nontrivial (h5_S K i) := inferInstanceAs (Nontrivial K)
  exact
    { eq_bot_or_eq_top := fun P => by
        by_cases h : P = ⊥
        · exact Or.inl h
        · right
          obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff P).1 h
          have hx0' : (show K from x) ≠ 0 := hx0
          rw [eq_top_iff]
          intro y _
          have h1 : (((show K from y) * (show K from x)⁻¹) • vt K i) • x ∈ P := P.smul_mem _ hx
          have h2 : (((show K from y) * (show K from x)⁻¹) • vt K i) • x = y := by
            change h5_chi K i _ * (show K from x) = (show K from y)
            rw [h5_chi_smul, h5_chi_vt, if_pos rfl, mul_one, inv_mul_cancel_right₀ hx0']
          rwa [h2] at h1 }

theorem h5_S_not_iso (K : Type) [Field K] (i j : Fin 5) (hij : i ≠ j) :
    IsEmpty (h5_S K i ≃ₗ[Q K] h5_S K j) := by
  refine ⟨fun e => ?_⟩
  have h1 : vt K i • h5_mk i (1 : K) = h5_mk i 1 := by
    rw [h5_smul_mk, h5_chi_vt, if_pos rfl, mul_one]
  have h2 : ∀ r : h5_S K j, vt K i • r = 0 := fun r => by
    change vt K i • h5_mk j (show K from r) = 0
    rw [h5_smul_mk, h5_chi_vt, if_neg (Ne.symm hij), zero_mul, h5_mk_zero]
  have h3 : e (h5_mk i 1) = 0 := by rw [← h1, map_smul, h2]
  have h4 : h5_mk i (1 : K) = 0 := e.map_eq_zero_iff.1 h3
  exact one_ne_zero (α := K) h4

theorem h5_exists_vt {K X : Type} [Field K] [AddCommGroup X] [Module (Q K) X] {x : X}
    (hx : x ≠ 0) : ∃ v : Fin 5, vt K v • x ≠ 0 := by
  by_contra hcon
  have h0 : ∀ v : Fin 5, vt K v • x = 0 := fun v => by
    by_contra h
    exact hcon ⟨v, h⟩
  apply hx
  have h1 : (vt K 0 + vt K 1 + vt K 2 + vt K 3 + vt K 4) • x = x := by
    rw [show vt K 0 + vt K 1 + vt K 2 + vt K 3 + vt K 4 = 1 from sum_idem K, one_smul]
  rw [← h1]
  simp only [add_smul, h0, add_zero]

theorem h5_simple_iso (K X : Type) [Field K] [AddCommGroup X] [Module (Q K) X]
    [IsSimpleModule (Q K) X] : ∃ i, Nonempty (X ≃ₗ[Q K] h5_S K i) := by
  have := IsSimpleModule.nontrivial (Q K) X
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨v, hv⟩ := h5_exists_vt (K := K) hx
  have := h5_S_simple K v
  let f : h5_S K v →ₗ[Q K] X :=
    { toFun := fun r => ((show K from r) • vt K v) • x
      map_add' := fun r s => by
        change (((show K from r) + (show K from s)) • vt K v) • x = _
        rw [add_smul, add_smul]
      map_smul' := fun a r => by
        change ((h5_chi K v a * (show K from r)) • vt K v) • x =
          a • (((show K from r) • vt K v) • x)
        rw [smul_smul, eq_comm, ← sub_eq_zero, ← sub_smul]
        refine h5_rad _ (fun i => ?_) x
        rw [map_sub, map_mul, h5_chi_smul, h5_chi_smul, h5_chi_vt]
        by_cases hi : i = v
        · subst hi
          rw [if_pos rfl]
          ring
        · rw [if_neg hi]
          ring }
  have hf : f ≠ 0 := by
    intro h
    apply hv
    have h1 : f (h5_mk v 1) = 0 := by rw [h]; rfl
    have h2 : f (h5_mk v 1) = ((1 : K) • vt K v) • x := rfl
    rw [← h1, h2, one_smul]
  exact ⟨v, ⟨(LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)).symm⟩⟩

theorem h5_numSimple (K : Type) [Field K] : HasNumSimpleModules (Q K) 5 :=
  ⟨h5_S K, h5_S_group K, h5_S_module K, h5_S_simple K, h5_S_not_iso K,
    fun X _ _ _ => h5_simple_iso K X⟩

end Rep


/-! ## Rules R0, R1, R2 and the sixteen chains -/
namespace Rep
open Q
variable {K X : Type} [Field K] [AddCommGroup X] [Module K X] [Module (Q K) X]
  [IsScalarTower K (Q K) X]

theorem h6_idem_self : ∀ i : Fin 5, vt K i * vt K i = vt K i
  | 0 => idem_00 K | 1 => idem_11 K | 2 => idem_22 K | 3 => idem_33 K | 4 => idem_44 K

theorem h6_idem_ne : ∀ i j : Fin 5, i ≠ j → vt K i * vt K j = 0
  | 0, 0, h => absurd rfl h | 0, 1, _ => idem_01 K | 0, 2, _ => idem_02 K
  | 0, 3, _ => idem_03 K | 0, 4, _ => idem_04 K
  | 1, 0, _ => idem_10 K | 1, 1, h => absurd rfl h | 1, 2, _ => idem_12 K
  | 1, 3, _ => idem_13 K | 1, 4, _ => idem_14 K
  | 2, 0, _ => idem_20 K | 2, 1, _ => idem_21 K | 2, 2, h => absurd rfl h
  | 2, 3, _ => idem_23 K | 2, 4, _ => idem_24 K
  | 3, 0, _ => idem_30 K | 3, 1, _ => idem_31 K | 3, 2, _ => idem_32 K
  | 3, 3, h => absurd rfl h | 3, 4, _ => idem_34 K
  | 4, 0, _ => idem_40 K | 4, 1, _ => idem_41 K | 4, 2, _ => idem_42 K
  | 4, 3, _ => idem_43 K | 4, 4, h => absurd rfl h

theorem h6_src_ne_tgt (q : Ar) : q.src ≠ q.tgt := by cases q <;> decide
theorem h6_out_unique (q r : Ar) : r.src = q.src → r.srcSide = q.srcSide → r = q := by
  cases q <;> cases r <;> decide
theorem h6_in_unique (q r : Ar) : r.tgt = q.tgt → r.tgtSide = q.tgtSide → r = q := by
  cases q <;> cases r <;> decide
theorem h6_not_on_src (q : Ar) : ¬ q.On q.src (!q.srcSide) := by cases q <;> decide
theorem h6_not_on_tgt (q : Ar) : ¬ q.On q.tgt (!q.tgtSide) := by cases q <;> decide
theorem h6_bool (a b : Bool) : a ≠ b → a = !b := by cases a <;> cases b <;> decide

theorem h6_mem_Xv {v : Fin 5} {x : X} : x ∈ Xv K X v ↔ vt K v • x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    show vt K v • (vt K v • y) = vt K v • y
    rw [← mul_smul, h6_idem_self]
  · intro h
    exact ⟨x, h⟩

theorem h6_arrow_mem (q : Ar) (u : X) : q.el K • u ∈ Xv K X q.tgt :=
  h6_mem_Xv.2 (by rw [← mul_smul, tgt_el])

theorem h6_smul_zero {q : Ar} {v : Fin 5} {x : X} (hx : x ∈ Xv K X v) (h : q.src ≠ v) :
    q.el K • x = 0 := by
  rw [← h6_mem_Xv.1 hx, ← mul_smul, ← el_src q, mul_assoc, h6_idem_ne _ _ h, mul_zero, zero_smul]

omit [IsScalarTower K (Q K) X] in
theorem h6_theta_zero {q : Ar} {v : Fin 5} {θ : X →ₗ[K] K} (hθ : ∀ u, θ (vt K v • u) = θ u)
    (h : q.tgt ≠ v) (u : X) : θ (q.el K • u) = 0 := by
  rw [← hθ, ← mul_smul, ← tgt_el q, ← mul_assoc, h6_idem_ne _ _ (Ne.symm h), zero_mul, zero_smul,
    map_zero]

theorem h6_comp_zero (q r : Ar) (h : q.tgt = r.src → q.tgtSide = r.srcSide) (u : X) :
    r.el K • q.el K • u = 0 := by
  by_cases h1 : q.tgt = r.src
  · rw [← mul_smul, same_side_zero q r h1 (h h1), zero_smul]
  · exact h6_smul_zero (h6_arrow_mem q u) (Ne.symm h1)

theorem h6_T_comm {v : Fin 5} {y : X} (hy : y ∈ Xv K X v) {θ : X →ₗ[K] K}
    (hθ : ∀ u, θ (vt K v • u) = θ u) (i : Fin 5) (u : X) :
    θ (vt K i • u) • y = vt K i • (θ u • y) := by
  rw [smul_comm (vt K i) (θ u) y]
  by_cases h : i = v
  · subst h
    rw [hθ, h6_mem_Xv.1 hy]
  · have h1 : θ (vt K i • u) = 0 := by
      rw [← hθ, ← mul_smul, h6_idem_ne _ _ (Ne.symm h), zero_smul, map_zero]
    have h2 : vt K i • y = 0 := by
      rw [← h6_mem_Xv.1 hy, ← mul_smul, h6_idem_ne _ _ h, zero_smul]
    rw [h1, h2, zero_smul, smul_zero]

variable (K X) in
/-- The action of an arrow. -/
def h6_act (q : Ar) : X →ₗ[K] X := Algebra.lsmul K K X (q.el K)

omit [Module (Q K) X] [IsScalarTower K (Q K) X] in
theorem h6_sum [Module.Finite K X] (θ : X →ₗ[K] K) (y : X) (ψ : X →ₗ[K] X) {m N : ℕ}
    (htr : LinearMap.trace K X ψ = (m : K) * θ y)
    (hrk : Module.finrank K (LinearMap.range ψ) ≤ N) :
    LinearMap.trace K X (θ.smulRight y + ψ) = ((m + 1 : ℕ) : K) * θ y ∧
      Module.finrank K (LinearMap.range (θ.smulRight y + ψ)) ≤ N + 1 := by
  constructor
  · rw [map_add, htr, LinearMap.trace_smulRight]
    push_cast
    ring
  · have h1 : LinearMap.range (θ.smulRight y + ψ) ≤ Submodule.span K {y} ⊔ LinearMap.range ψ := by
      rintro _ ⟨u, rfl⟩
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)) ⟨u, rfl⟩
    have h2 : Module.finrank K (Submodule.span K {y}) ≤ 1 := by
      simpa using finrank_span_le_card (R := K) ({y} : Set X)
    have h3 := Submodule.finrank_mono h1
    have h4 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span K {y}) (LinearMap.range ψ)
    omega

theorem h6_R1_comm (q r : Ar) {y : X} (hy : y ∈ Xv K X q.src) {θ : X →ₗ[K] K}
    (hθ : ∀ u, θ (vt K q.tgt • u) = θ u) (u : X) :
    (θ (q.el K • u) • (r.el K • y) - θ (q.el K • r.el K • u) • y) +
      (if r.On q.src (!q.srcSide) then
        -(θ (q.el K • u) • (r.el K • y) - θ (q.el K • r.el K • u) • y) else 0) =
      if r.On q.tgt q.tgtSide then
        -(θ u • (r.el K • (q.el K • y)) - θ (r.el K • u) • (q.el K • y)) else 0 := by
  by_cases hr : r = q
  · subst hr
    have hz : ∀ w : X, r.el K • r.el K • w = 0 :=
      h6_comp_zero r r (fun h => absurd h.symm (h6_src_ne_tgt r))
    rw [if_neg (h6_not_on_src r), if_pos (show r.On r.tgt r.tgtSide from Or.inr ⟨rfl, rfl⟩), hz, hz]
    simp
  · have R : (if r.On q.tgt q.tgtSide then
        -(θ u • (r.el K • (q.el K • y)) - θ (r.el K • u) • (q.el K • y)) else 0) = 0 := by
      split_ifs with h
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h6_comp_zero q r (fun _ => h2.symm) y,
            h6_theta_zero hθ (fun h3 => h6_src_ne_tgt r (h1.trans h3.symm)) u]
          simp
        · exact absurd (h6_in_unique q r h1 h2) hr
      · rfl
    rw [R]
    split_ifs with h
    · exact add_neg_cancel _
    · have A : r.el K • y = 0 := h6_smul_zero hy (fun h1 => hr (h6_out_unique q r h1
        (by_contra fun h2 => h (Or.inl ⟨h1, h6_bool _ _ h2⟩))))
      have B : q.el K • r.el K • u = 0 := h6_comp_zero r q (fun h1 =>
        by_contra fun h2 => h (Or.inr ⟨h1, h6_bool _ _ h2⟩)) u
      rw [A, B]
      simp

theorem h6_R2_comm (q r : Ar) {x : X} (hx : x ∈ Xv K X q.src) {θ θ' : X →ₗ[K] K}
    (hθ : ∀ u, θ (vt K q.src • u) = θ u) (hθ' : ∀ u, θ' (vt K q.tgt • u) = θ' u)
    (hq : ∀ u, θ' (q.el K • u) = θ u) (u : X) :
    (θ' u • (r.el K • (q.el K • x)) - θ' (r.el K • u) • (q.el K • x)) +
      (if r.On q.tgt (!q.tgtSide) then
        -(θ' u • (r.el K • (q.el K • x)) - θ' (r.el K • u) • (q.el K • x)) else 0) =
      if r.On q.src q.srcSide then
        -(θ u • (r.el K • x) - θ (r.el K • u) • x) else 0 := by
  by_cases hr : r = q
  · subst hr
    have hz : r.el K • r.el K • x = 0 :=
      h6_comp_zero r r (fun h => absurd h.symm (h6_src_ne_tgt r)) x
    rw [if_neg (h6_not_on_tgt r), if_pos (show r.On r.src r.srcSide from Or.inl ⟨rfl, rfl⟩), hz, hq,
      h6_theta_zero hθ (Ne.symm (h6_src_ne_tgt r)) u]
    simp
  · have R : (if r.On q.src q.srcSide then
        -(θ u • (r.el K • x) - θ (r.el K • u) • x) else 0) = 0 := by
      split_ifs with h
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (h6_out_unique q r h1 h2) hr
        · rw [h6_smul_zero hx (fun h3 => h6_src_ne_tgt r (h3.trans h1.symm)), ← hq (r.el K • u),
            h6_comp_zero r q (fun _ => h2) u]
          simp
      · rfl
    rw [R]
    split_ifs with h
    · exact add_neg_cancel _
    · have A : r.el K • q.el K • x = 0 := h6_comp_zero q r (fun h1 =>
        by_contra fun h2 => h (Or.inl ⟨h1.symm, h6_bool _ _ (Ne.symm h2)⟩)) x
      have B : θ' (r.el K • u) = 0 := h6_theta_zero hθ' (fun h1 => hr (h6_in_unique q r h1
        (by_contra fun h2 => h (Or.inr ⟨h1, h6_bool _ _ h2⟩)))) u
      rw [A, B]
      simp

theorem h6_mono {M N : ℕ} (h : M ≤ N) {v : Fin 5} {s : Bool} {C C' : Submodule K X}
    (H : Good M v s C C') : Good N v s C C' := by
  refine ⟨H.1, fun x hx θ h1 h2 => ?_⟩
  obtain ⟨ψ, m, a, b, c, d⟩ := H.2 x hx θ h1 h2
  exact ⟨ψ, m, a.trans h, b, c.trans h, d⟩

theorem h6_R0 (N : ℕ) {v : Fin 5} {s : Bool} {C C' : Submodule K X} (hC' : C' ≤ Xv K X v)
    (hin : ∀ q : Ar, q.tgt = v → q.tgtSide = s → ∀ u : X, q.el K • u ∈ C)
    (hout : ∀ q : Ar, q.src = v → q.srcSide = s → ∀ x ∈ C', q.el K • x = 0) :
    Good N v s C C' := by
  refine ⟨hC', fun x hx θ hθ hθC => ⟨0, 0, Nat.zero_le _, by simp,
    by rw [LinearMap.range_zero, finrank_bot]; exact Nat.zero_le _,
    fun i u => (smul_zero _).symm, ?_⟩⟩
  intro q u
  split_ifs with h
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hout q h1 h2 x hx,
        h6_theta_zero hθ (fun h3 => h6_src_ne_tgt q (h1.trans h3.symm)) u]
      simp
    · rw [h6_smul_zero (hC' hx) (fun h3 => h6_src_ne_tgt q (h3.trans h1.symm)),
        hθC _ (hin q h1 h2 u)]
      simp
  · simp

theorem h6_R1 [Module.Finite K X] (q : Ar) {N : ℕ} {C C' : Submodule K X}
    (h : Good N q.src (!q.srcSide) C C') :
    Good (N + 1) q.tgt q.tgtSide (C.map (h6_act K X q)) (C'.map (h6_act K X q)) := by
  obtain ⟨hC, H⟩ := h
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact h6_arrow_mem q y
  · rintro _ ⟨y, hy, rfl⟩ θ hθ hθC
    have hθ' : ∀ u, (θ ∘ₗ h6_act K X q) (vt K q.src • u) = (θ ∘ₗ h6_act K X q) u := fun u => by
      show θ (q.el K • vt K q.src • u) = θ (q.el K • u)
      rw [← mul_smul, el_src]
    obtain ⟨ψ, m, hm, htr, hrk, hv, ha⟩ :=
      H y hy (θ ∘ₗ h6_act K X q) hθ' (fun u hu => hθC _ ⟨u, hu, rfl⟩)
    obtain ⟨htr', hrk'⟩ := h6_sum (θ ∘ₗ h6_act K X q) y ψ htr hrk
    refine ⟨(θ ∘ₗ h6_act K X q).smulRight y + ψ, m + 1, by omega, htr', hrk',
      fun i u => ?_, fun r u => ?_⟩
    · show (θ ∘ₗ h6_act K X q) (vt K i • u) • y + ψ (vt K i • u) =
        vt K i • ((θ ∘ₗ h6_act K X q) u • y + ψ u)
      rw [smul_add, hv, h6_T_comm (hC hy) hθ']
    · refine Eq.trans ?_ (h6_R1_comm q r (hC hy) hθ u)
      refine Eq.trans ?_ (congrArg _ (ha r u))
      show r.el K • (θ (q.el K • u) • y + ψ u) - (θ (q.el K • r.el K • u) • y + ψ (r.el K • u)) = _
      rw [smul_add, smul_comm (r.el K) (θ (q.el K • u)) y]
      abel

theorem h6_ext (q : Ar) {C : Submodule K X} (hC : C ≤ Xv K X q.tgt) {θ : X →ₗ[K] K}
    (hθ : ∀ u, θ (vt K q.src • u) = θ u)
    (h0 : ∀ u ∈ C.comap (h6_act K X q) ⊓ Xv K X q.src, θ u = 0) :
    ∃ θ' : X →ₗ[K] K, (∀ u, θ' (vt K q.tgt • u) = θ' u) ∧ (∀ u ∈ C, θ' u = 0) ∧
      ∀ u, θ' (q.el K • u) = θ u := by
  have hk : θ ∈ (LinearMap.ker (C.mkQ ∘ₗ h6_act K X q)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro u hu
    have hu' : q.el K • u ∈ C := (Submodule.Quotient.mk_eq_zero C).1 hu
    rw [← hθ u]
    refine h0 _ ⟨?_, u, rfl⟩
    show q.el K • vt K q.src • u ∈ C
    rwa [← mul_smul, el_src]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hk
  obtain ⟨g, hg⟩ := hk
  have hg' : ∀ u, g (C.mkQ (q.el K • u)) = θ u := fun u => LinearMap.congr_fun hg u
  refine ⟨g ∘ₗ C.mkQ ∘ₗ Algebra.lsmul K K X (vt K q.tgt), ?_, ?_, ?_⟩
  · intro u
    show g (C.mkQ (vt K q.tgt • vt K q.tgt • u)) = g (C.mkQ (vt K q.tgt • u))
    rw [← mul_smul, h6_idem_self]
  · intro u hu
    show g (C.mkQ (vt K q.tgt • u)) = 0
    rw [h6_mem_Xv.1 (hC hu), show C.mkQ u = 0 from (Submodule.Quotient.mk_eq_zero C).2 hu, map_zero]
  · intro u
    show g (C.mkQ (vt K q.tgt • q.el K • u)) = θ u
    rw [← mul_smul, tgt_el, hg']

theorem h6_R2 [Module.Finite K X] (q : Ar) {N : ℕ} {C C' : Submodule K X} (hCC : C ≤ C')
    (h : Good N q.tgt (!q.tgtSide) C C') :
    Good (N + 1) q.src q.srcSide (C.comap (h6_act K X q) ⊓ Xv K X q.src)
      (C'.comap (h6_act K X q) ⊓ Xv K X q.src) := by
  obtain ⟨hC, H⟩ := h
  refine ⟨inf_le_right, ?_⟩
  rintro x ⟨hx, hxv⟩ θ hθ hθC
  obtain ⟨θ', h1, h2, h3⟩ := h6_ext q (hCC.trans hC) hθ hθC
  have hy : q.el K • x ∈ C' := hx
  obtain ⟨ψ, m, hm, htr, hrk, hv, ha⟩ := H _ hy θ' h1 h2
  obtain ⟨htr', hrk'⟩ := h6_sum θ' (q.el K • x) ψ htr hrk
  rw [h3] at htr'
  refine ⟨θ'.smulRight (q.el K • x) + ψ, m + 1, by omega, htr', hrk',
    fun i u => ?_, fun r u => ?_⟩
  · show θ' (vt K i • u) • (q.el K • x) + ψ (vt K i • u) =
      vt K i • (θ' u • (q.el K • x) + ψ u)
    rw [smul_add, hv, h6_T_comm (hC hy) h1]
  · refine Eq.trans ?_ (h6_R2_comm q r hxv hθ h1 h3 u)
    refine Eq.trans ?_ (congrArg _ (ha r u))
    show r.el K • (θ' u • (q.el K • x) + ψ u) -
      (θ' (r.el K • u) • (q.el K • x) + ψ (r.el K • u)) = _
    rw [smul_add, smul_comm (r.el K) (θ' u) (q.el K • x)]
    abel

/-- Finitely many increasing steps. -/
def Chain' (N : ℕ) (v : Fin 5) (s : Bool) : Submodule K X → Submodule K X → Prop :=
  Relation.ReflTransGen (fun C C' => C ≤ C' ∧ Good N v s C C')

theorem h6_tr {N : ℕ} {v : Fin 5} {s : Bool} {A B C : Submodule K X} (h : Chain' N v s A B)
    (h' : Chain' N v s B C) : Chain' N v s A C := Relation.ReflTransGen.trans h h'

theorem h6_mn {M N : ℕ} (h : M ≤ N) {v : Fin 5} {s : Bool} {A B : Submodule K X}
    (H : Chain' M v s A B) : Chain' N v s A B :=
  Relation.ReflTransGen.mono (fun _ _ h' => ⟨h'.1, h6_mono h h'.2⟩) _ _ H

theorem h6_R0c (N : ℕ) {v : Fin 5} {s : Bool} {C C' : Submodule K X} (hCC : C ≤ C')
    (hC' : C' ≤ Xv K X v)
    (hin : ∀ q : Ar, q.tgt = v → q.tgtSide = s → ∀ u : X, q.el K • u ∈ C)
    (hout : ∀ q : Ar, q.src = v → q.srcSide = s → ∀ x ∈ C', q.el K • x = 0) :
    Chain' N v s C C' := Relation.ReflTransGen.single ⟨hCC, h6_R0 N hC' hin hout⟩

theorem h6_R1e [Module.Finite K X] (q : Ar) {N : ℕ} {C C' D D' : Submodule K X}
    (h : Chain' N q.src (!q.srcSide) C C') (e : C.map (h6_act K X q) = D)
    (e' : C'.map (h6_act K X q) = D') : Chain' (N + 1) q.tgt q.tgtSide D D' := by
  subst e
  subst e'
  exact Relation.ReflTransGen.lift (fun A : Submodule K X => A.map (h6_act K X q))
    (fun a b h' => ⟨Submodule.map_mono h'.1, h6_R1 q h'.2⟩) _ _ h

theorem h6_R2e [Module.Finite K X] (q : Ar) {N : ℕ} {C C' D D' : Submodule K X}
    (h : Chain' N q.tgt (!q.tgtSide) C C') (e : C.comap (h6_act K X q) ⊓ Xv K X q.src = D)
    (e' : C'.comap (h6_act K X q) ⊓ Xv K X q.src = D') : Chain' (N + 1) q.src q.srcSide D D' := by
  subst e
  subst e'
  exact Relation.ReflTransGen.lift
    (fun A : Submodule K X => A.comap (h6_act K X q) ⊓ Xv K X q.src)
    (fun a b h' => ⟨inf_le_inf_right _ (Submodule.comap_mono h'.1), h6_R2 q h'.1 h'.2⟩) _ _ h

variable (K X) in
/-- The kernel of an arrow inside the space of its source. -/
def h6_kr (q : Ar) : Submodule K X := (⊥ : Submodule K X).comap (h6_act K X q) ⊓ Xv K X q.src

theorem h6_map_Xv (q : Ar) :
    (Xv K X q.src).map (h6_act K X q) = LinearMap.range (h6_act K X q) := by
  refine le_antisymm LinearMap.map_le_range ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨vt K q.src • u, ⟨u, rfl⟩, ?_⟩
  show q.el K • vt K q.src • u = q.el K • u
  rw [← mul_smul, el_src]

theorem h6_map_im (q p : Ar) (h : q.el K * p.el K = 0) :
    (LinearMap.range (h6_act K X p)).map (h6_act K X q) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  show q.el K • p.el K • u = 0
  rw [← mul_smul, h, zero_smul]

theorem h6_comap_Xv (q : Ar) :
    (Xv K X q.tgt).comap (h6_act K X q) ⊓ Xv K X q.src = Xv K X q.src :=
  inf_eq_right.2 fun u _ => h6_arrow_mem q u

theorem h6_comap_kr (q r : Ar) (h : r.el K * q.el K = 0) (ht : q.tgt = r.src) :
    (h6_kr K X r).comap (h6_act K X q) ⊓ Xv K X q.src = Xv K X q.src := by
  refine inf_eq_right.2 fun u _ => ⟨?_, ?_⟩
  · show r.el K • q.el K • u = 0
    rw [← mul_smul, h, zero_smul]
  · rw [← ht]
    exact h6_arrow_mem q u

theorem h6_Z (N : ℕ) (p r : Ar) (h : p.tgt = r.src) (hs : p.tgtSide = r.srcSide) :
    Chain' N r.src r.srcSide (LinearMap.range (h6_act K X p)) (h6_kr K X r) := by
  refine h6_R0c N ?_ inf_le_right ?_ ?_
  · rintro _ ⟨u, rfl⟩
    refine ⟨?_, ?_⟩
    · show r.el K • p.el K • u = 0
      exact h6_comp_zero p r (fun _ => hs) u
    · rw [← h]
      exact h6_arrow_mem p u
  · intro q h1 h2 u
    obtain rfl := h6_in_unique p q (h1.trans h.symm) (h2.trans hs.symm)
    exact ⟨u, rfl⟩
  · intro q h1 h2 x hx
    obtain rfl := h6_out_unique r q h1 h2
    exact hx.1

theorem h6_A [Module.Finite K X] (q : Ar) {N : ℕ}
    (h : Chain' N q.src (!q.srcSide) ⊥ (Xv K X q.src)) :
    Chain' (N + 1) q.tgt q.tgtSide ⊥ (LinearMap.range (h6_act K X q)) :=
  h6_R1e q h (Submodule.map_bot _) (h6_map_Xv q)

theorem h6_B [Module.Finite K X] (q : Ar) {N : ℕ}
    (h : Chain' N q.tgt (!q.tgtSide) ⊥ (Xv K X q.tgt)) :
    Chain' (N + 1) q.src q.srcSide (h6_kr K X q) (Xv K X q.src) :=
  h6_R2e q h rfl (h6_comap_Xv q)

theorem h6_ch1 : Chain' (K := K) (X := X) 0 3 false ⊥ (Xv K X 3) :=
  h6_R0c 0 bot_le le_rfl
    (fun q h1 h2 => absurd (And.intro h1 h2) (by cases q <;> decide))
    (fun q h1 h2 => absurd (And.intro h1 h2) (by cases q <;> decide))

section chains
variable [Module.Finite K X]

theorem h6_ch2 : Chain' (K := K) (X := X) 1 2 false (LinearMap.range (h6_act K X .b)) (Xv K X 2) :=
  h6_tr (h6_Z 1 .b .f rfl rfl) (h6_B .f h6_ch1)

theorem h6_ch3 : Chain' (K := K) (X := X) 2 1 false ⊥ (h6_kr K X .d) :=
  h6_tr (h6_R1e .e h6_ch2 (h6_map_im .e .b (rel_be K)) (h6_map_Xv .e)) (h6_Z 2 .e .d rfl rfl)

theorem h6_ch4a : Chain' (K := K) (X := X) 1 0 true ⊥ (h6_kr K X .a) :=
  h6_tr (h6_A .g h6_ch1) (h6_Z 1 .g .a rfl rfl)

theorem h6_ch4 : Chain' (K := K) (X := X) 3 0 true ⊥
    ((h6_kr K X .d).comap (h6_act K X .a) ⊓ Xv K X 0) :=
  h6_tr (h6_mn (by norm_num) h6_ch4a) (h6_R2e .a h6_ch3 rfl rfl)

omit [Module K X] [IsScalarTower K (Q K) X] [Module.Finite K X] in
theorem h6_had (u : X) : Ar.d.el K • Ar.a.el K • Ar.h.el K • u = 0 := by
  rw [← mul_smul, ← mul_smul, mul_assoc]
  show (pd K * (pa K * ph K)) • u = 0
  rw [rel_had, zero_smul]

theorem h6_ch5 : Chain' (K := K) (X := X) 4 4 false ⊥ (Xv K X 4) := by
  refine h6_tr (B := h6_kr K X .h) (h6_R0c 4 bot_le inf_le_right ?_ ?_)
    (h6_R2e .h h6_ch4 rfl (inf_eq_right.2 fun u _ => ?_))
  · exact fun q h1 h2 => absurd (And.intro h1 h2) (by cases q <;> decide)
  · intro q h1 h2 x hx
    obtain rfl := h6_out_unique .h q h1 h2
    exact hx.1
  · exact ⟨⟨h6_had u, h6_arrow_mem .a _⟩, h6_arrow_mem .h u⟩

theorem h6_ch6 : Chain' (K := K) (X := X) 5 1 false ⊥ (Xv K X 1) :=
  h6_tr (h6_mn (by norm_num) h6_ch3) (h6_B .d h6_ch5)

theorem h6_ch7 : Chain' (K := K) (X := X) 6 0 true ⊥ (Xv K X 0) :=
  h6_tr (h6_mn (by norm_num) h6_ch4a) (h6_B .a h6_ch6)

theorem h6_ch8 : Chain' (K := K) (X := X) 7 2 false ⊥ (Xv K X 2) :=
  h6_tr (h6_A .b h6_ch7) (h6_mn (by norm_num) h6_ch2)

theorem h6_ch9 : Chain' (K := K) (X := X) 6 2 true ⊥ (h6_kr K X .e) :=
  h6_tr (h6_A .c h6_ch6) (h6_Z 6 .c .e rfl rfl)

theorem h6_ch10 : Chain' (K := K) (X := X) 7 0 false (LinearMap.range (h6_act K X .h)) (Xv K X 0) :=
  h6_tr (h6_Z 7 .h .b rfl rfl) (h6_R2e .b h6_ch9 rfl (h6_comap_kr .b .e (rel_be K) rfl))

theorem h6_ch11 : Chain' (K := K) (X := X) 8 1 true
    ((LinearMap.range (h6_act K X .h)).map (h6_act K X .a)) (Xv K X 1) :=
  h6_tr (h6_R1e .a h6_ch10 rfl (h6_map_Xv .a))
    (h6_tr (h6_Z 8 .a .c rfl rfl) (h6_B .c h6_ch8))

theorem h6_ch12 : Chain' (K := K) (X := X) 9 4 true ⊥ (Xv K X 4) := by
  refine h6_tr (B := LinearMap.range (h6_act K X .d))
    (h6_R1e .d h6_ch11 ?_ (h6_map_Xv .d)) (h6_R0c 9 ?_ le_rfl ?_ ?_)
  · rw [eq_bot_iff]
    rintro _ ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩
    exact h6_had u
  · rintro _ ⟨u, rfl⟩
    exact h6_arrow_mem .d u
  · intro q h1 h2 u
    obtain rfl := h6_in_unique .d q h1 h2
    exact ⟨u, rfl⟩
  · exact fun q h1 h2 => absurd (And.intro h1 h2) (by cases q <;> decide)

theorem h6_ch13 : Chain' (K := K) (X := X) 10 0 false ⊥ (Xv K X 0) :=
  h6_tr (h6_A .h h6_ch12) (h6_mn (by norm_num) h6_ch10)

theorem h6_ch14 : Chain' (K := K) (X := X) 11 1 true ⊥ (Xv K X 1) :=
  h6_tr (h6_A .a h6_ch13)
    (h6_tr (h6_Z 11 .a .c rfl rfl) (h6_mn (M := 7 + 1) (by norm_num) (h6_B .c h6_ch8)))

theorem h6_ch15 : Chain' (K := K) (X := X) 12 2 true ⊥ (Xv K X 2) :=
  h6_tr (h6_mn (by norm_num) h6_ch9) (h6_B .e h6_ch14)

theorem h6_ch16 : Chain' (K := K) (X := X) 13 3 true ⊥ (Xv K X 3) :=
  h6_tr (h6_A .f h6_ch15)
    (h6_tr (h6_Z 13 .f .g rfl rfl) (h6_mn (M := 10 + 1) (by norm_num) (h6_B .g h6_ch13)))

end chains

theorem h6_chains (K X : Type) [Field K] [AddCommGroup X] [Module K X] [Module (Q K) X]
    [IsScalarTower K (Q K) X] [Module.Finite K X] :
    ∀ (v : Fin 5) (s : Bool), Chain' (K := K) (X := X) 13 v s ⊥ (Xv K X v)
  | 0, true => h6_mn (by norm_num) h6_ch7
  | 0, false => h6_mn (by norm_num) h6_ch13
  | 1, true => h6_mn (by norm_num) h6_ch14
  | 1, false => h6_mn (by norm_num) h6_ch6
  | 2, true => h6_mn (by norm_num) h6_ch15
  | 2, false => h6_mn (by norm_num) h6_ch8
  | 3, true => h6_ch16
  | 3, false => h6_mn (by norm_num) h6_ch1
  | 4, true => h6_mn (by norm_num) h6_ch12
  | 4, false => h6_mn (by norm_num) h6_ch5

end Rep

theorem h5_isRepFinite : IsRepFinite (Q (ZMod 101)) :=
  Rep.h5_repFinite 13 (by norm_num) (fun X _ _ _ _ _ v s => Rep.h6_chains (ZMod 101) X v s)


theorem h3_leftGlobalDim_le (A : Type) [Ring A] (d : ℕ)
    (h : ∀ M : ModuleCat.{0} A, HasProjectiveDimensionLE M d) : leftGlobalDim A ≤ d := by
  let : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  unfold leftGlobalDim
  refine iSup_le fun M => iSup_le fun N => iSup_le fun k => iSup_le fun hk => ?_
  by_contra hlt
  have hlt' : d < k := by exact_mod_cast not_le.1 hlt
  have := h M
  exact not_nontrivial_iff_subsingleton.2
    (HasProjectiveDimensionLT.subsingleton M (d + 1) k hlt' N) hk

theorem h3_le_leftGlobalDim (A : Type) [Ring A] [HasExt.{0} (ModuleCat.{0} A)]
    (M N : ModuleCat.{0} A) (k : ℕ) (h : Nontrivial (Ext.{0} M N k)) :
    (k : ℕ∞) ≤ leftGlobalDim A := by
  unfold leftGlobalDim
  exact le_iSup_of_le M (le_iSup_of_le N (le_iSup_of_le k (le_iSup_of_le h le_rfl)))

theorem h3_le_leftGlobalDim_of_not (A : Type) [Ring A] (M : ModuleCat.{0} A) (k : ℕ)
    (h : ¬ HasProjectiveDimensionLT M k) : (k : ℕ∞) ≤ leftGlobalDim A := by
  let : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  by_contra hlt
  refine h (HasProjectiveDimensionLT.mk fun i hi Y e => ?_)
  by_contra he
  have h1 := h3_le_leftGlobalDim A M Y i ⟨e, 0, he⟩
  exact hlt (le_trans (by exact_mod_cast hi) h1)

theorem h3_shortExact {A : Type} [Ring A] {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Module A X] [Module A Y] [Module A Z] (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z)
    (hf : Function.Injective f) (hg : Function.Surjective g) (h : Function.Exact f g) :
    (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (by ext x; exact h.apply_apply_eq_zero x)).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 h
  mono_f := (ModuleCat.mono_iff_injective _).2 hf
  epi_g := (ModuleCat.epi_iff_surjective _).2 hg

section h4_abs
variable {A : Type} [Ring A]

theorem h4_retract {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module A X] [Module A Y]
    (i : X →ₗ[A] Y) (r : Y →ₗ[A] X) (h : ∀ x, r (i x) = x) (n : ℕ)
    (hY : HasProjectiveDimensionLT (ModuleCat.of A Y) n) :
    HasProjectiveDimensionLT (ModuleCat.of A X) n := by
  have R : Retract (ModuleCat.of A X) (ModuleCat.of A Y) :=
    ⟨ModuleCat.ofHom i, ModuleCat.ofHom r, by ext x; exact h x⟩
  exact R.hasProjectiveDimensionLT n

theorem h4_finsupp_exact {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module A X] [Module A Y] [Module A Z] (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z)
    (hf : Function.Injective f) (h : Function.Exact f g) (κ : Type) :
    Function.Exact (Finsupp.mapRange.linearMap (α := κ) f)
      (Finsupp.mapRange.linearMap (α := κ) g) := by
  rw [LinearMap.exact_iff, Finsupp.ker_mapRange,
    Finsupp.range_mapRange_linearMap _ (LinearMap.ker_eq_bot.2 hf), LinearMap.exact_iff.1 h]

/-- All direct sums of copies of `M` have projective dimension at most a common `n`. -/
def h4_P (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∃ n : ℕ, ∀ κ : Type, HasProjectiveDimensionLT (ModuleCat.of A (κ →₀ M)) (n + 1)

theorem h4_P_X3 {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module A X] [Module A Y] [Module A Z] (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z)
    (hf : Function.Injective f) (hg : Function.Surjective g) (h : Function.Exact f g)
    (hX : h4_P A X) (hY : h4_P A Y) : h4_P A Z := by
  obtain ⟨n, hn⟩ := hX
  obtain ⟨m, hm⟩ := hY
  refine ⟨n + m + 1, fun κ => ?_⟩
  have hS := h3_shortExact _ _ (Finsupp.mapRange_injective f (map_zero f) hf)
    (Finsupp.mapRange_surjective g (map_zero g) hg) (h4_finsupp_exact f g hf h κ)
  have h1 := hn κ
  have h2 := hm κ
  exact hS.hasProjectiveDimensionLT_X₃ (n + m + 1)
    (hasProjectiveDimensionLT_of_ge (ModuleCat.of A (κ →₀ X)) (n + 1) _ (by omega))
    (hasProjectiveDimensionLT_of_ge (ModuleCat.of A (κ →₀ Y)) (m + 1) _ (by omega))

theorem h4_P_prod {X Z : Type} [AddCommGroup X] [AddCommGroup Z]
    [Module A X] [Module A Z] (hX : h4_P A X) (hZ : h4_P A Z) : h4_P A (X × Z) := by
  obtain ⟨n, hn⟩ := hX
  obtain ⟨m, hm⟩ := hZ
  refine ⟨n + m, fun κ => ?_⟩
  have h : Function.Exact (LinearMap.inl A X Z) (LinearMap.snd A X Z) :=
    LinearMap.exact_iff.2 (LinearMap.range_inl A X Z).symm
  have hS := h3_shortExact _ _
    (Finsupp.mapRange_injective _ (map_zero (LinearMap.inl A X Z)) LinearMap.inl_injective)
    (Finsupp.mapRange_surjective _ (map_zero (LinearMap.snd A X Z)) LinearMap.snd_surjective)
    (h4_finsupp_exact _ _ LinearMap.inl_injective h κ)
  have h1 := hn κ
  have h2 := hm κ
  exact hS.hasProjectiveDimensionLT_X₂ (n + m + 1)
    (hasProjectiveDimensionLT_of_ge (ModuleCat.of A (κ →₀ X)) (n + 1) _ (by omega))
    (hasProjectiveDimensionLT_of_ge (ModuleCat.of A (κ →₀ Z)) (m + 1) _ (by omega))

theorem h4_P_proj (M : Type) [AddCommGroup M] [Module A M] [Module.Projective A M] :
    h4_P A M := by
  classical
  refine ⟨0, fun κ => ?_⟩
  have h1 : Module.Projective A (κ →₀ M) :=
    Module.Projective.of_equiv (finsuppLequivDFinsupp (ι := κ) (M := M) A).symm
  have : Projective (ModuleCat.of A (κ →₀ M)) := (IsProjective.iff_projective _).1 h1
  exact projective_iff_hasProjectiveDimensionLT_one.1 this

theorem h4_finite_of_P [IsSemiprimaryRing A] (h : h4_P A (A ⧸ Ring.jacobson A)) :
    ∃ n : ℕ, leftGlobalDim A ≤ n := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, h3_leftGlobalDim_le A n fun M => ?_⟩
  suffices H : ∀ (M : Type) [AddCommGroup M] [Module A M],
      HasProjectiveDimensionLT (ModuleCat.of A M) (n + 1) from H M
  intro M _ _
  refine IsSemiprimaryRing.induction ℤ A M
    (P := fun M _ _ _ => HasProjectiveDimensionLT (ModuleCat.of A M) (n + 1)) ?_ ?_
  · intro M _ _ _ _ _ hJ
    let _ : Module (A ⧸ Ring.jacobson A) M := hJ.module
    have : IsScalarTower A (A ⧸ Ring.jacobson A) M := hJ.isScalarTower
    have hp : Module.Projective (A ⧸ Ring.jacobson A) M := Module.projective_of_isSemisimpleRing _ _
    obtain ⟨s, hs⟩ := hp.out
    exact h4_retract (s.restrictScalars A)
      ((Finsupp.linearCombination (A ⧸ Ring.jacobson A) id).restrictScalars A) hs _ (hn M)
  · intro M _ _ _ _ N hN hQ
    have hS := h3_shortExact N.subtype N.mkQ N.injective_subtype (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ N)
    exact hS.hasProjectiveDimensionLT_X₂ (n + 1) hN hQ

/-- The left ideal `A p`. -/
abbrev h4_L (p : A) : Submodule A A := LinearMap.range (LinearMap.toSpanSingleton A A p)

theorem h4_mem {p x : A} : x ∈ h4_L p ↔ ∃ y, y * p = x := Iff.rfl

theorem h4_L_proj {e : A} (he : e * e = e) : Module.Projective A (h4_L e) := by
  refine Module.Projective.of_split (h4_L e).subtype
    ((LinearMap.toSpanSingleton A A e).rangeRestrict) ?_
  ext ⟨x, y, hy⟩
  have hy' : y * e = x := hy
  change x * e = x
  rw [← hy', mul_assoc, he]

theorem h4_resol {e p q r : A} (he : e * e = e) (hp : e * p = p) (hq : q * e = q) (hr : r * e = r)
    (hqp : q * p = 0) (hrp : r * p = 0)
    (hk : ∀ x, x = x * e → x * p = 0 → ∃ y z, x = y * q + z * r)
    (hd : ∀ y z, y * q + z * r = 0 → y * q = 0) :
    ∃ (f : (h4_L q × h4_L r) →ₗ[A] h4_L e) (g : h4_L e →ₗ[A] h4_L p),
      Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g := by
  have hqe : h4_L q ≤ h4_L e := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y * q, by change y * q * e = y * q; rw [mul_assoc, hq]⟩
  have hre : h4_L r ≤ h4_L e := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y * r, by change y * r * e = y * r; rw [mul_assoc, hr]⟩
  refine ⟨(Submodule.inclusion hqe).coprod (Submodule.inclusion hre),
    ((LinearMap.toSpanSingleton A A p) ∘ₗ (h4_L e).subtype).codRestrict (h4_L p)
      (fun x => ⟨x.1, rfl⟩), ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨⟨_, y, rfl⟩, ⟨_, z, rfl⟩⟩ h
    have h0 : y * q + z * r = 0 := congrArg Subtype.val h
    have h1 := hd y z h0
    rw [h1, zero_add] at h0
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h0)
  · rintro ⟨_, y, rfl⟩
    refine ⟨⟨y * e, y, rfl⟩, Subtype.ext ?_⟩
    change y * e * p = y * p
    rw [mul_assoc, hp]
  · rintro ⟨x, x', hx⟩
    have hx' : x' * e = x := hx
    constructor
    · intro h
      have h0 : x * p = 0 := congrArg Subtype.val h
      have hee : x = x * e := by rw [← hx', mul_assoc, he]
      obtain ⟨y, z, hyz⟩ := hk x hee h0
      exact ⟨(⟨y * q, y, rfl⟩, ⟨z * r, z, rfl⟩), Subtype.ext hyz.symm⟩
    · rintro ⟨⟨⟨_, y, rfl⟩, ⟨_, z, rfl⟩⟩, h⟩
      have h0 : y * q + z * r = x := congrArg Subtype.val h
      refine Subtype.ext ?_
      change x * p = 0
      rw [← h0, add_mul, mul_assoc, mul_assoc, hqp, hrp, mul_zero, mul_zero, add_zero]

theorem h4_P_step {e p q r : A} (he : e * e = e) (hp : e * p = p) (hq : q * e = q)
    (hr : r * e = r) (hqp : q * p = 0) (hrp : r * p = 0)
    (hk : ∀ x, x = x * e → x * p = 0 → ∃ y z, x = y * q + z * r)
    (hd : ∀ y z, y * q + z * r = 0 → y * q = 0)
    (h1 : h4_P A (h4_L q)) (h2 : h4_P A (h4_L r)) : h4_P A (h4_L p) := by
  obtain ⟨f, g, hf, hg, hfg⟩ := h4_resol he hp hq hr hqp hrp hk hd
  have := h4_L_proj he
  exact h4_P_X3 f g hf hg hfg (h4_P_prod h1 h2) (h4_P_proj _)

theorem h4_low_step {e p q r : A} (he : e * e = e) (hp : e * p = p) (hq : q * e = q)
    (hr : r * e = r) (hqp : q * p = 0) (hrp : r * p = 0)
    (hk : ∀ x, x = x * e → x * p = 0 → ∃ y z, x = y * q + z * r)
    (hd : ∀ y z, y * q + z * r = 0 → y * q = 0) (n : ℕ)
    (h1 : ¬ HasProjectiveDimensionLT (ModuleCat.of A (h4_L q)) (n + 1)) :
    ¬ HasProjectiveDimensionLT (ModuleCat.of A (h4_L p)) (n + 2) := by
  intro h
  obtain ⟨f, g, hf, hg, hfg⟩ := h4_resol he hp hq hr hqp hrp hk hd
  have := h4_L_proj he
  have hpr : Projective (ModuleCat.of A (h4_L e)) := (IsProjective.iff_projective _).1 this
  have h2 := ((h3_shortExact f g hf hg hfg).hasProjectiveDimensionLT_X₃_iff n hpr).1 h
  exact h1 (h4_retract (LinearMap.inl A _ _) (LinearMap.fst A _ _) (fun _ => rfl) (n + 1) h2)

theorem h4_low_quot (p : A) (n : ℕ)
    (h1 : ¬ HasProjectiveDimensionLT (ModuleCat.of A (h4_L p)) (n + 1)) :
    ((n + 2 : ℕ) : ℕ∞) ≤ leftGlobalDim A := by
  refine h3_le_leftGlobalDim_of_not A (ModuleCat.of A (A ⧸ h4_L p)) (n + 2) fun h => h1 ?_
  have hpr : Projective (ModuleCat.of A A) := (IsProjective.iff_projective _).1 inferInstance
  exact ((h3_shortExact (h4_L p).subtype (h4_L p).mkQ (h4_L p).injective_subtype
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)).hasProjectiveDimensionLT_X₃_iff
      n hpr).1 h

theorem h4_L_not_proj {p d : A} (hd : d * p = 0) (hy : ∀ y, y * p = p → d * y ≠ 0) :
    ¬ HasProjectiveDimensionLT (ModuleCat.of A (h4_L p)) 1 := by
  intro h
  have h1 : Module.Projective A (h4_L p) :=
    (IsProjective.iff_projective _).2 (projective_iff_hasProjectiveDimensionLT_one.2 h)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (LinearMap.toSpanSingleton A A p).rangeRestrict LinearMap.id
    (LinearMap.surjective_rangeRestrict _)
  let u : h4_L p := ⟨p, 1, one_mul p⟩
  have h2 : s u * p = p := congrArg Subtype.val (LinearMap.congr_fun hs u)
  have h3 : d • u = 0 := Subtype.ext hd
  refine hy (s u) h2 ?_
  have h4 : s (d • u) = d * s u := s.map_smul d u
  rw [← h4, h3, map_zero]

end h4_abs

section h4_conc
open Q
variable (K : Type) [Field K]

theorem h4_ext_iff {K : Type} {x y : Q K} : x = y ↔ (x.xe0 = y.xe0 ∧ x.xe1 = y.xe1 ∧ x.xe2 = y.xe2 ∧ x.xe3 = y.xe3 ∧ x.xe4 = y.xe4 ∧ x.xa = y.xa ∧ x.xb = y.xb ∧ x.xc = y.xc ∧ x.xd = y.xd ∧ x.xe = y.xe ∧ x.xf = y.xf ∧ x.xg = y.xg ∧ x.xh = y.xh ∧ x.xad = y.xad ∧ x.xdh = y.xdh ∧ x.xha = y.xha ∧ x.xec = y.xec ∧ x.xcf = y.xcf ∧ x.xgb = y.xgb ∧ x.xadh = y.xadh ∧ x.xdha = y.xdha ∧ x.xecf = y.xecf) := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨he0, he1, he2, he3, he4, ha, hb, hc, hd, he, hf, hg, hh, had, hdh, hha, hec, hcf, hgb, hadh, hdha, hecf⟩
    exact ext' he0 he1 he2 he3 he4 ha hb hc hd he hf hg hh had hdh hha hec hcf hgb hadh hdha hecf

theorem h4_k_d (x : Q K) (h1 : x = x * pe4 K) (h2 : x * pd K = 0) :
    ∃ y z : Q K, x = y * 0 + z * 0 := by
  refine ⟨0, 0, ?_⟩
  rw [h4_ext_iff] at h1 h2 ⊢
  simp at h1 h2 ⊢
  simp [h1, h2]

theorem h4_d_d (y z : Q K) (_ : y * 0 + z * 0 = 0) : y * 0 = 0 := mul_zero y

theorem h4_k_e (x : Q K) (h1 : x = x * pe1 K) (h2 : x * pe K = 0) :
    ∃ y z : Q K, x = y * pd K + z * 0 := by
  refine ⟨x.xd • pe4 K + x.xdh • ph K + x.xdha • pha K, 0, ?_⟩
  rw [h4_ext_iff] at h1 h2 ⊢
  simp at h1 h2 ⊢
  simp [h1, h2]

theorem h4_d_e (y z : Q K) (h : y * pd K + z * 0 = 0) : y * pd K = 0 := by
  rw [h4_ext_iff] at h ⊢
  simp at h ⊢
  try simp [h]

theorem h4_k_c (x : Q K) (h1 : x = x * pe2 K) (h2 : x * pc K = 0) :
    ∃ y z : Q K, x = y * pe K + z * 0 := by
  refine ⟨x.xe • pe1 K + x.xec • pc K + x.xecf • pcf K, 0, ?_⟩
  rw [h4_ext_iff] at h1 h2 ⊢
  simp at h1 h2 ⊢
  simp [h1, h2]

theorem h4_d_c (y z : Q K) (h : y * pe K + z * 0 = 0) : y * pe K = 0 := by
  rw [h4_ext_iff] at h ⊢
  simp at h ⊢
  try simp [h]

theorem h4_k_dha (x : Q K) (h1 : x = x * pe1 K) (h2 : x * pdha K = 0) :
    ∃ y z : Q K, x = y * pc K + z * pd K := by
  refine ⟨x.xc • pe2 K + x.xcf • pf K, x.xd • pe4 K + x.xdh • ph K + x.xdha • pha K, ?_⟩
  rw [h4_ext_iff] at h1 h2 ⊢
  simp at h1 h2 ⊢
  simp [h1, h2]

theorem h4_d_dha (y z : Q K) (h : y * pc K + z * pd K = 0) : y * pc K = 0 := by
  rw [h4_ext_iff] at h ⊢
  simp at h ⊢
  try simp [h]

theorem h4_k_ha (x : Q K) (h1 : x = x * pe1 K) (h2 : x * pha K = 0) :
    ∃ y z : Q K, x = y * pc K + z * pd K := by
  refine ⟨x.xc • pe2 K + x.xcf • pf K, x.xd • pe4 K + x.xdh • ph K + x.xdha • pha K, ?_⟩
  rw [h4_ext_iff] at h1 h2 ⊢
  simp at h1 h2 ⊢
  simp [h1, h2]

theorem h4_d_ha (y z : Q K) (h : y * pc K + z * pd K = 0) : y * pc K = 0 := by
  rw [h4_ext_iff] at h ⊢
  simp at h ⊢
  try simp [h]

theorem h4_k_ad (x : Q K) (h1 : x = x * pe4 K) (h2 : x * pad K = 0) :
    ∃ y z : Q K, x = y * pha K + z * 0 := by
  refine ⟨x.xha • pe1 K, 0, ?_⟩
  rw [h4_ext_iff] at h1 h2 ⊢
  simp at h1 h2 ⊢
  simp [h1, h2]

theorem h4_d_ad (y z : Q K) (h : y * pha K + z * 0 = 0) : y * pha K = 0 := by
  rw [h4_ext_iff] at h ⊢
  simp at h ⊢
  try simp [h]

theorem h4_k_a (x : Q K) (h1 : x = x * pe1 K) (h2 : x * pa K = 0) :
    ∃ y z : Q K, x = y * pdha K + z * pc K := by
  refine ⟨x.xdha • pe1 K, x.xc • pe2 K + x.xcf • pf K, ?_⟩
  rw [h4_ext_iff] at h1 h2 ⊢
  simp at h1 h2 ⊢
  simp [h1, h2]

theorem h4_d_a (y z : Q K) (h : y * pdha K + z * pc K = 0) : y * pdha K = 0 := by
  rw [h4_ext_iff] at h ⊢
  simp at h ⊢
  try simp [h]

theorem h4_k_g (x : Q K) (h1 : x = x * pe0 K) (h2 : x * pg K = 0) :
    ∃ y z : Q K, x = y * pa K + z * 0 := by
  refine ⟨x.xa • pe1 K + x.xad • pd K + x.xadh • pdh K, 0, ?_⟩
  rw [h4_ext_iff] at h1 h2 ⊢
  simp at h1 h2 ⊢
  simp [h1, h2]

theorem h4_d_g (y z : Q K) (h : y * pa K + z * 0 = 0) : y * pa K = 0 := by
  rw [h4_ext_iff] at h ⊢
  simp at h ⊢
  try simp [h]

theorem h4_k_f (x : Q K) (h1 : x = x * pe3 K) (h2 : x * pf K = 0) :
    ∃ y z : Q K, x = y * pg K + z * 0 := by
  refine ⟨x.xg • pe0 K + x.xgb • pb K, 0, ?_⟩
  rw [h4_ext_iff] at h1 h2 ⊢
  simp at h1 h2 ⊢
  simp [h1, h2]

theorem h4_d_f (y z : Q K) (h : y * pg K + z * 0 = 0) : y * pg K = 0 := by
  rw [h4_ext_iff] at h ⊢
  simp at h ⊢
  try simp [h]

theorem h4_k_b (x : Q K) (h1 : x = x * pe2 K) (h2 : x * pb K = 0) :
    ∃ y z : Q K, x = y * pf K + z * pe K := by
  refine ⟨x.xf • pe3 K, x.xe • pe1 K + x.xec • pc K + x.xecf • pcf K, ?_⟩
  rw [h4_ext_iff] at h1 h2 ⊢
  simp at h1 h2 ⊢
  simp [h1, h2]

theorem h4_d_b (y z : Q K) (h : y * pf K + z * pe K = 0) : y * pf K = 0 := by
  rw [h4_ext_iff] at h ⊢
  simp at h ⊢
  try simp [h]

theorem h4_k_h (x : Q K) (h1 : x = x * pe0 K) (h2 : x * ph K = 0) :
    ∃ y z : Q K, x = y * pb K + z * pad K := by
  refine ⟨x.xb • pe2 K, x.xad • pe4 K + x.xadh • ph K, ?_⟩
  rw [h4_ext_iff] at h1 h2 ⊢
  simp at h1 h2 ⊢
  simp [h1, h2]

theorem h4_d_h (y z : Q K) (h : y * pb K + z * pad K = 0) : y * pb K = 0 := by
  rw [h4_ext_iff] at h ⊢
  simp at h ⊢
  try simp [h]

theorem h4_L0 : h4_P (Q K) (h4_L (0 : Q K)) :=
  haveI := h4_L_proj (A := Q K) (e := 0) (mul_zero 0)
  h4_P_proj _

theorem h4_P_d : h4_P (Q K) (h4_L (pd K)) :=
  h4_P_step (e := pe4 K) (q := 0) (r := 0) (idem_44 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_d K) (h4_d_d K) (h4_L0 K) (h4_L0 K)

theorem h4_P_e : h4_P (Q K) (h4_L (pe K)) :=
  h4_P_step (e := pe1 K) (q := pd K) (r := 0) (idem_11 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_e K) (h4_d_e K) (h4_P_d K) (h4_L0 K)

theorem h4_P_c : h4_P (Q K) (h4_L (pc K)) :=
  h4_P_step (e := pe2 K) (q := pe K) (r := 0) (idem_22 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_c K) (h4_d_c K) (h4_P_e K) (h4_L0 K)

theorem h4_P_dha : h4_P (Q K) (h4_L (pdha K)) :=
  h4_P_step (e := pe1 K) (q := pc K) (r := pd K) (idem_11 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_dha K) (h4_d_dha K) (h4_P_c K) (h4_P_d K)

theorem h4_P_ha : h4_P (Q K) (h4_L (pha K)) :=
  h4_P_step (e := pe1 K) (q := pc K) (r := pd K) (idem_11 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_ha K) (h4_d_ha K) (h4_P_c K) (h4_P_d K)

theorem h4_P_ad : h4_P (Q K) (h4_L (pad K)) :=
  h4_P_step (e := pe4 K) (q := pha K) (r := 0) (idem_44 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_ad K) (h4_d_ad K) (h4_P_ha K) (h4_L0 K)

theorem h4_P_a : h4_P (Q K) (h4_L (pa K)) :=
  h4_P_step (e := pe1 K) (q := pdha K) (r := pc K) (idem_11 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_a K) (h4_d_a K) (h4_P_dha K) (h4_P_c K)

theorem h4_P_g : h4_P (Q K) (h4_L (pg K)) :=
  h4_P_step (e := pe0 K) (q := pa K) (r := 0) (idem_00 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_g K) (h4_d_g K) (h4_P_a K) (h4_L0 K)

theorem h4_P_f : h4_P (Q K) (h4_L (pf K)) :=
  h4_P_step (e := pe3 K) (q := pg K) (r := 0) (idem_33 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_f K) (h4_d_f K) (h4_P_g K) (h4_L0 K)

theorem h4_P_b : h4_P (Q K) (h4_L (pb K)) :=
  h4_P_step (e := pe2 K) (q := pf K) (r := pe K) (idem_22 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_b K) (h4_d_b K) (h4_P_f K) (h4_P_e K)

theorem h4_P_h : h4_P (Q K) (h4_L (ph K)) :=
  h4_P_step (e := pe0 K) (q := pb K) (r := pad K) (idem_00 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_h K) (h4_d_h K) (h4_P_b K) (h4_P_ad K)

theorem h4_n_e : ¬ HasProjectiveDimensionLT (ModuleCat.of (Q K) (h4_L (pe K))) 1 := by
  refine h4_L_not_proj (rel_ed K) fun y hy h => ?_
  have h1 := congrArg Q.xe hy
  have h2 := congrArg Q.xd h
  simp at h1 h2
  rw [h2] at h1
  exact zero_ne_one h1

theorem h4_n_c : ¬ HasProjectiveDimensionLT (ModuleCat.of (Q K) (h4_L (pc K))) 2 :=
  h4_low_step (e := pe2 K) (q := pe K) (r := 0) (idem_22 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_c K) (h4_d_c K) 0 (h4_n_e K)

theorem h4_n_dha : ¬ HasProjectiveDimensionLT (ModuleCat.of (Q K) (h4_L (pdha K))) 3 :=
  h4_low_step (e := pe1 K) (q := pc K) (r := pd K) (idem_11 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_dha K) (h4_d_dha K) 1 (h4_n_c K)

theorem h4_n_a : ¬ HasProjectiveDimensionLT (ModuleCat.of (Q K) (h4_L (pa K))) 4 :=
  h4_low_step (e := pe1 K) (q := pdha K) (r := pc K) (idem_11 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_a K) (h4_d_a K) 2 (h4_n_dha K)

theorem h4_n_g : ¬ HasProjectiveDimensionLT (ModuleCat.of (Q K) (h4_L (pg K))) 5 :=
  h4_low_step (e := pe0 K) (q := pa K) (r := 0) (idem_00 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_g K) (h4_d_g K) 3 (h4_n_a K)

theorem h4_n_f : ¬ HasProjectiveDimensionLT (ModuleCat.of (Q K) (h4_L (pf K))) 6 :=
  h4_low_step (e := pe3 K) (q := pg K) (r := 0) (idem_33 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_f K) (h4_d_f K) 4 (h4_n_g K)

theorem h4_n_b : ¬ HasProjectiveDimensionLT (ModuleCat.of (Q K) (h4_L (pb K))) 7 :=
  h4_low_step (e := pe2 K) (q := pf K) (r := pe K) (idem_22 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_b K) (h4_d_b K) 5 (h4_n_f K)

theorem h4_n_h : ¬ HasProjectiveDimensionLT (ModuleCat.of (Q K) (h4_L (ph K))) 8 :=
  h4_low_step (e := pe0 K) (q := pb K) (r := pad K) (idem_00 K) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (by apply ext' <;> simp) (by apply ext' <;> simp)
    (by apply ext' <;> simp) (h4_k_h K) (h4_d_h K) 6 (h4_n_b K)

theorem h4_lower : (9 : ℕ∞) ≤ leftGlobalDim (Q K) := by
  exact_mod_cast h4_low_quot (ph K) 7 (h4_n_h K)

theorem h4_span (x : Q K) (h0 : x.xe0 = 0) (h1 : x.xe1 = 0) (h2 : x.xe2 = 0) (h3 : x.xe3 = 0)
    (h4 : x.xe4 = 0) : ∃ ya yb yc yd ye yf yg yh : Q K, ya * pa K + (yb * pb K + (yc * pc K + (yd * pd K + (ye * pe K + (yf * pf K + (yg * pg K + (yh * ph K))))))) = x := by
  refine ⟨x.xa • pe1 K + x.xad • pd K + x.xadh • pdh K, x.xb • pe2 K, x.xc • pe2 K + x.xcf • pf K, x.xd • pe4 K + x.xdh • ph K + x.xdha • pha K, x.xe • pe1 K + x.xec • pc K + x.xecf • pcf K, x.xf • pe3 K, x.xg • pe0 K + x.xgb • pb K, x.xh • pe0 K + x.xha • pa K, ?_⟩
  rw [h4_ext_iff]
  simp [h0, h1, h2, h3, h4]

theorem h4_indep (ya yb yc yd ye yf yg yh : Q K) (h : ya * pa K + (yb * pb K + (yc * pc K + (yd * pd K + (ye * pe K + (yf * pf K + (yg * pg K + (yh * ph K))))))) = 0) :
    ya * pa K = 0 ∧ yb * pb K = 0 ∧ yc * pc K = 0 ∧ yd * pd K = 0 ∧ ye * pe K = 0 ∧ yf * pf K = 0 ∧ yg * pg K = 0 ∧ yh * ph K = 0 := by
  rw [h4_ext_iff] at h
  simp at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h4_ext_iff] <;> simp [h]

theorem h4_chi (x : Q K) (hx : x ∈ Ring.jacobson (Q K)) :
    x.xe0 = 0 ∧ x.xe1 = 0 ∧ x.xe2 = 0 ∧ x.xe3 = 0 ∧ x.xe4 = 0 := by
  have key : ∀ χ : Q K →+* K, Function.Surjective χ → χ x = 0 := by
    intro χ hχ
    have : RingHomSurjective χ := ⟨hχ⟩
    have h := Ring.le_comap_jacobson χ hx
    rw [IsSemisimpleRing.jacobson_eq_bot] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact key { toFun := Q.xe0, map_one' := rfl, map_zero' := rfl, map_add' := fun _ _ => rfl, map_mul' := fun a b => mul_comm b.xe0 a.xe0 } fun r => ⟨r • pe0 K, by simp⟩
  · exact key { toFun := Q.xe1, map_one' := rfl, map_zero' := rfl, map_add' := fun _ _ => rfl, map_mul' := fun a b => mul_comm b.xe1 a.xe1 } fun r => ⟨r • pe1 K, by simp⟩
  · exact key { toFun := Q.xe2, map_one' := rfl, map_zero' := rfl, map_add' := fun _ _ => rfl, map_mul' := fun a b => mul_comm b.xe2 a.xe2 } fun r => ⟨r • pe2 K, by simp⟩
  · exact key { toFun := Q.xe3, map_one' := rfl, map_zero' := rfl, map_add' := fun _ _ => rfl, map_mul' := fun a b => mul_comm b.xe3 a.xe3 } fun r => ⟨r • pe3 K, by simp⟩
  · exact key { toFun := Q.xe4, map_one' := rfl, map_zero' := rfl, map_add' := fun _ _ => rfl, map_mul' := fun a b => mul_comm b.xe4 a.xe4 } fun r => ⟨r • pe4 K, by simp⟩

theorem h4_nil (x : Q K) (h0 : x.xe0 = 0) (h1 : x.xe1 = 0) (h2 : x.xe2 = 0) (h3 : x.xe3 = 0)
    (h4 : x.xe4 = 0) : x * x * (x * x) = 0 := by
  rw [h4_ext_iff]
  simp [h0, h1, h2, h3, h4]

theorem h4_mem_jac (x : Q K) (h0 : x.xe0 = 0) (h1 : x.xe1 = 0) (h2 : x.xe2 = 0) (h3 : x.xe3 = 0)
    (h4 : x.xe4 = 0) : x ∈ Ring.jacobson (Q K) := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro m hm
  by_contra hx
  obtain ⟨y, i, hi, hyi⟩ := Ideal.IsMaximal.exists_inv hm hx
  have hn := h4_nil K (y * x) (by simp [h0]) (by simp [h1]) (by simp [h2]) (by simp [h3])
    (by simp [h4])
  have h5 : (1 + y * x + y * x * (y * x) + y * x * (y * x) * (y * x)) * i = 1 := by
    have h6 : i = 1 - y * x := eq_sub_of_add_eq' hyi
    have h7 : (1 + y * x + y * x * (y * x) + y * x * (y * x) * (y * x)) * (1 - y * x)
        = 1 - y * x * (y * x) * (y * x * (y * x)) := by noncomm_ring
    rw [h6, h7, hn, sub_zero]
  refine hm.ne_top ((Ideal.eq_top_iff_one m).2 ?_)
  rw [← h5]
  exact m.smul_mem _ hi

theorem h4_P_quot : h4_P (Q K) (Q K ⧸ Ring.jacobson (Q K)) := by
  let f : (h4_L (pa K) × h4_L (pb K) × h4_L (pc K) × h4_L (pd K) × h4_L (pe K) × h4_L (pf K) × h4_L (pg K) × h4_L (ph K)) →ₗ[Q K] Q K :=
    (h4_L (pa K)).subtype.coprod ((h4_L (pb K)).subtype.coprod ((h4_L (pc K)).subtype.coprod ((h4_L (pd K)).subtype.coprod ((h4_L (pe K)).subtype.coprod ((h4_L (pf K)).subtype.coprod ((h4_L (pg K)).subtype.coprod ((h4_L (ph K)).subtype)))))))
  refine h4_P_X3 f (Submodule.mkQ (Ring.jacobson (Q K))) ?_ (Submodule.mkQ_surjective _) ?_
    (h4_P_prod (h4_P_a K) (h4_P_prod (h4_P_b K) (h4_P_prod (h4_P_c K) (h4_P_prod (h4_P_d K) (h4_P_prod (h4_P_e K) (h4_P_prod (h4_P_f K) (h4_P_prod (h4_P_g K) (h4_P_h K)))))))) (h4_P_proj _)
  · rw [injective_iff_map_eq_zero]
    rintro ⟨⟨_, ya, rfl⟩, ⟨_, yb, rfl⟩, ⟨_, yc, rfl⟩, ⟨_, yd, rfl⟩, ⟨_, ye, rfl⟩, ⟨_, yf, rfl⟩, ⟨_, yg, rfl⟩, ⟨_, yh, rfl⟩⟩ h
    obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := h4_indep K ya yb yc yd ye yf yg yh h
    exact Prod.ext (Subtype.ext ha) (Prod.ext (Subtype.ext hb) (Prod.ext (Subtype.ext hc) (Prod.ext (Subtype.ext hd) (Prod.ext (Subtype.ext he) (Prod.ext (Subtype.ext hf) (Prod.ext (Subtype.ext hg) (Subtype.ext hh)))))))
  · rw [LinearMap.exact_iff, Submodule.ker_mkQ]
    ext x
    constructor
    · intro hx
      obtain ⟨h0, h1, h2, h3, h4⟩ := h4_chi K x hx
      obtain ⟨ya, yb, yc, yd, ye, yf, yg, yh, h⟩ := h4_span K x h0 h1 h2 h3 h4
      exact ⟨(⟨_, ya, rfl⟩, ⟨_, yb, rfl⟩, ⟨_, yc, rfl⟩, ⟨_, yd, rfl⟩, ⟨_, ye, rfl⟩, ⟨_, yf, rfl⟩, ⟨_, yg, rfl⟩, ⟨_, yh, rfl⟩), h⟩
    · rintro ⟨⟨⟨_, ya, rfl⟩, ⟨_, yb, rfl⟩, ⟨_, yc, rfl⟩, ⟨_, yd, rfl⟩, ⟨_, ye, rfl⟩, ⟨_, yf, rfl⟩, ⟨_, yg, rfl⟩, ⟨_, yh, rfl⟩⟩, h⟩
      have h' : ya * pa K + (yb * pb K + (yc * pc K + (yd * pd K + (ye * pe K + (yf * pf K + (yg * pg K + (yh * ph K))))))) = x := h
      rw [← h']
      apply h4_mem_jac <;> simp

theorem h4_finite : leftGlobalDim (Q K) < ⊤ := by
  have : IsArtinianRing (Q K) := IsArtinianRing.of_finite K (Q K)
  obtain ⟨n, hn⟩ := h4_finite_of_P (h4_P_quot K)
  exact lt_of_le_of_lt hn (ENat.natCast_lt_top n)

end h4_conc

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280523.main) := by
  intro h
  have h1 := (h (ZMod 101) 5 (by norm_num)).1
  have h2 : leftGlobalDim (Q (ZMod 101)) ≤ ((2 * 5 - 2 : ℕ) : ℕ∞) := by
    rw [← h1]
    exact le_iSup_of_le (Q (ZMod 101)) <| le_iSup_of_le inferInstance <|
      le_iSup_of_le inferInstance <| le_iSup_of_le inferInstance <|
      le_iSup_of_le h5_isRepFinite <| le_iSup_of_le (Rep.h5_numSimple (ZMod 101)) <|
      le_iSup_of_le (h4_finite (ZMod 101)) le_rfl
  have h3 : ((9 : ℕ) : ℕ∞) ≤ ((8 : ℕ) : ℕ∞) := (h4_lower (ZMod 101)).trans h2
  exact absurd (Nat.cast_le.mp h3) (by norm_num)
