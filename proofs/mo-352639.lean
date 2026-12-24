import OMAStatements.S_mo_352639
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF

open OMA.S_mo_352639

namespace OMA.P_mo_352639

section
variable {G T : Type} {g : Grp G} {t : Grp T} (e : CentralZ2Ext G T g t)

def twist (b : Bool) (x : T) : T := t.mul (e.incl b) x

lemma zero_twist (x : T) : twist e false x = x := by
  rw [twist, e.incl_false, t.one_mul]

lemma incl_injective : Function.Injective e.incl := by
  intro a b h
  cases a <;> cases b <;> simp_all [e.incl_false, e.incl_true_ne, e.incl_true_ne.symm]

lemma twist_eq (x : T) {a b : Bool} (h : twist e a x = twist e b x) : a = b := by
  apply incl_injective e
  simpa only [twist, t.mul_assoc, t.mul_inv, t.mul_one] using congrArg (t.mul · (t.inv x)) h

lemma twist_twist (a b : Bool) (x : T) :
    twist e a (twist e b x) = twist e (xor a b) x := by
  unfold twist
  rw [← t.mul_assoc, e.incl_mul]

lemma twist_mul (a b : Bool) (x y : T) :
    t.mul (twist e a x) (twist e b y) = twist e (xor a b) (t.mul x y) := by
  rw [← twist_twist]
  simp only [twist, t.mul_assoc]
  rw [← t.mul_assoc x, ← e.incl_central, t.mul_assoc]

lemma factor (x y : T) (h : e.proj x = e.proj y) : ∃ b, x = twist e b y := by
  obtain ⟨b, hb⟩ := e.ker_exact (t.mul x (t.inv y)) (by rw [e.proj_mul, e.proj_inv, h, g.mul_inv])
  exact ⟨b, by rw [twist, ← hb, t.mul_assoc, t.inv_mul, t.mul_one]⟩

lemma obstruction {I : Type} {cov : CechCover I} (c : Cech1Cocycle g cov) :
    ∃ w, IsW2Obstruction g t e c w ∧ IsZ2Cocycle cov w ∧
      (Nonempty (FlagDoubleCoverLift g t e c) ↔ IsZ2Coboundary cov w) := by
  classical
  let s := fun i j => e.sec (c.g i j)
  have sd (i : I) : s i i = t.one := by simp only [s, c.diag, e.sec_one]
  have sp (i j : I) : e.proj (s i j) = c.g i j := e.proj_sec _
  have hs (i j k : I) : ∃ b, cov.ov3 i j k → t.mul (s i j) (s j k) = twist e b (s i k) := by
    by_cases h : cov.ov3 i j k
    · obtain ⟨b, hb⟩ := factor e (t.mul (s i j) (s j k)) (s i k)
        (by simp only [e.proj_mul, sp, c.cocycle i j k h])
      exact ⟨b, fun _ => hb⟩
    · exact ⟨false, h.elim⟩
  choose w hw using hs
  refine ⟨w, fun i j k h => ?_, fun i j k l hjkl hikl hijl hijk => ?_, ?_⟩
  · change e.incl (w i j k) = t.mul (t.mul (s i j) (s j k)) (t.inv (s i k))
    rw [hw i j k h, twist, t.mul_assoc, t.mul_inv, t.mul_one]
  · apply (by decide : ∀ a b c d : Bool, xor a b = xor d c → xor (xor d b) (xor c a) = false)
    apply twist_eq e (s i l)
    calc
      _ = t.mul (t.mul (s i j) (s j k)) (s k l) := by
        simp only [hw i j k hijk, twist, t.mul_assoc, hw i k l hikl]
        simp only [← t.mul_assoc, e.incl_mul]
      _ = t.mul (s i j) (t.mul (s j k) (s k l)) := t.mul_assoc _ _ _
      _ = _ := by rw [hw j k l hjkl, ← zero_twist e (s i j), twist_mul, hw i j l hijl, twist_twist, Bool.false_xor]
  · have compose (b : I → I → Bool) (i j k : I) (h : cov.ov3 i j k) :
        t.mul (twist e (b i j) (s i j)) (twist e (b j k) (s j k)) =
          twist e (xor (xor (b i j) (b j k)) (w i j k)) (s i k) := by
      rw [twist_mul, hw i j k h, twist_twist]
    constructor
    · rintro ⟨L⟩
      have hf (i j : I) : ∃ b, L.gtilde i j = twist e b (s i j) :=
        factor e _ _ (by rw [L.proj_eq, sp])
      choose b hb using hf
      refine ⟨b, fun i => ?_, fun i j k h => ?_⟩
      · apply twist_eq e (s i i)
        rw [← hb, L.diag, zero_twist, sd]
      · apply (by decide : ∀ a b c d : Bool, xor (xor a b) d = c → d = xor b (xor c a))
        apply twist_eq e (s i k)
        rw [← compose b i j k h, ← hb, ← hb, ← hb, L.cocycle i j k h]
    · rintro ⟨b, bd, bc⟩
      refine ⟨⟨fun i j => twist e (b i j) (s i j), fun i j => ?_, fun i => ?_, fun i j k h => ?_⟩⟩
      · rw [twist, e.proj_mul, e.proj_incl, g.one_mul, sp]
      · rw [bd, zero_twist, sd]
      · rw [compose b i j k h, (by decide : ∀ a b c d : Bool, d = xor b (xor c a) → xor (xor a b) d = c)
          _ _ _ _ (bc i j k h)]

lemma difference {I : Type} {cov : CechCover I} {c : Cech1Cocycle g cov}
    (L₁ L₂ : FlagDoubleCoverLift g t e c) :
    ∃ z : Cech1Cocycle z2Grp cov,
      (∀ i j, L₂.gtilde i j = twist e (z.g i j) (L₁.gtilde i j)) ∧
      (LiftEquivalent g t e L₁ L₂ ↔ ∃ b : I → Bool, ∀ i j, z.g i j = xor (b i) (b j)) := by
  have hf (i j : I) : ∃ b, L₂.gtilde i j = twist e b (L₁.gtilde i j) :=
    factor e _ _ (by rw [L₂.proj_eq, L₁.proj_eq])
  choose b hb using hf
  refine ⟨⟨b, fun i => ?_, fun i j k h => ?_⟩, hb,
    exists_congr fun a => forall₂_congr fun i j => ?_⟩
  · apply twist_eq e (L₁.gtilde i i)
    rw [← hb]
    exact (L₂.diag i).trans ((zero_twist e _).trans (L₁.diag i)).symm
  · apply twist_eq e (L₁.gtilde i k)
    change twist e (xor (b i j) (b j k)) (L₁.gtilde i k) = _
    rw [← L₁.cocycle i j k h, ← twist_mul, ← hb, ← hb, L₂.cocycle i j k h,
      L₁.cocycle i j k h, ← hb]
  · rw [hb]
    exact ⟨twist_eq e _, congrArg (twist e · _)⟩

end

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

lemma nonboundary (w : Fin 6 → Fin 6 → Fin 6 → Bool)
    (hw : IsW2Obstruction z2Grp z4Grp z4Ext witnessNonSpinCocycle w) :
    ¬ IsZ2Coboundary rp2Cover w := by
  rintro ⟨b, _, hb⟩
  have face (i j k : Fin 6) (h : rp2Cover.ov3 i j k) :
      bit (xor (b j k) (xor (b i k) (b i j))) = bit (rp2EdgeVal i j && rp2EdgeVal j k) := by
    rw [← hb i j k h]
    congr 1
    apply incl_injective z4Ext
    rw [hw i j k h]
    revert h
    revert i j k
    unfold rp2Cover
    decide
  have bit_xor (a b : Bool) : bit (xor a b) = bit a + bit b := by
    revert a b
    decide
  simp only [bit_xor] at face
  have h012 := face 0 1 2 rfl
  have h023 := face 0 2 3 rfl
  have h034 := face 0 3 4 rfl
  have h045 := face 0 4 5 rfl
  have h015 := face 0 1 5 rfl
  have h124 := face 1 2 4 rfl
  have h235 := face 2 3 5 rfl
  have h134 := face 1 3 4 rfl
  have h245 := face 2 4 5 rfl
  have h135 := face 1 3 5 rfl
  simp [bit, rp2EdgeVal] at *
  grind

end OMA.P_mo_352639

open OMA.P_mo_352639

theorem OMA.solution : type_of% @OMA.S_mo_352639.main := by
  refine ⟨fun _ _ _ _ e _ _ c => obstruction e c, ?_, ?_, ?_⟩
  · intro GLP GLPt SO Spin BPlus gGL gGLt gSO gSpin gB setup I cov cSO
    refine ⟨fun i j => setup.gs_on_SO _, fun L => ?_, fun L => ?_, difference setup.extSO⟩
    · exact ⟨⟨fun i j => setup.inclSpin (L.trans i j),
        fun i j => (setup.incl_compat _).trans (congrArg setup.inclSO (L.proj_trans i j)),
        fun i => (congrArg setup.inclSpin (L.diag i)).trans setup.inclSpin_one,
        fun i j k h => (setup.inclSpin_mul _ _).symm.trans
          (congrArg setup.inclSpin (L.cocycle i j k h))⟩⟩
    · exact ⟨⟨L.gtilde, L.proj_eq, L.diag, L.cocycle, fun _ _ _ _ => (gSpin.mul_assoc _ _ _).symm⟩⟩
  · intro GLP GLPt W gGL gGLt gW ext rho h₁ h₂ I cov cGL L
    exact ⟨⟨fun i j => rho (L.gtilde i j), fun i => by rw [L.diag, h₁],
      fun i j k h => by rw [← h₂, L.cocycle i j k h]⟩, fun _ _ => rfl⟩
  · obtain ⟨w, hw, _, hlift⟩ := obstruction z4Ext witnessNonSpinCocycle
    have noLift : ¬ Nonempty (FlagDoubleCoverLift z2Grp z4Grp z4Ext witnessNonSpinCocycle) :=
      fun h => nonboundary w hw (hlift.mp h)
    exact ⟨⟨⟨fun _ _ => 0, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩⟩,
      ⟨⟨fun _ _ => 0, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl,
        fun _ _ _ _ => (z4Grp.mul_assoc _ _ _).symm⟩⟩,
      nonboundary, noLift, fun ⟨L⟩ => noLift ⟨⟨L.trans, L.proj_trans, L.diag, L.cocycle⟩⟩⟩
