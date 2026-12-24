import OMAStatements.S_mo_357508
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Separation.Connected
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Module

/-!
A continuous circle-valued function has a real angle lift precisely when its
winding obstruction vanishes. Two uses of that obstruction drive the proof.

* On a cylinder, a lift on a separating set extends to a real function by
  Tietze. Gluing along that set then gives a lift on the bottom circle.
  This proves a crossing lemma and detects an essential level component.
* On the ordered annulus, the midpoint in parameter space is a square root
  of the product of the two endpoints. This distinguishes the two orderings
  and lifts a traversal in the boundary class to a loop of winding one.

For either kind of curve we use charts with squared length as first
coordinate. Below the minimax, the boundary of the lower region accessible
from height zero is open and closed in the level and misses its reversal.
A component with nontrivial winding is a circle, and its projection is a
whole component in the unordered space. Thickening the accessible region
excludes regularity at the minimax.

The smooth case uses the inverse function theorem and a cubic estimate for
differences of critical values. The convex case uses parallel slices, inward
translations of short chords, and local injectivity of squared length at one
endpoint. At minimum width, opposite oriented chords force the two lifted
components to meet the same connected set of support pairs.
-/

open OMA.S_mo_357508
open Topology Set Filter
open scoped ContDiff

noncomputable section

namespace Chord

variable {γ : C(Circle, Plane)} {r : ℝ}

theorem phase_cont : Continuous phase := by
  unfold phase
  fun_prop

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
@[simp] theorem phase_one : phase 1 = 1 := by simp [phase]
theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  simp only [phase, mul_add, Circle.exp_add]

theorem phase_sub (s t : ℝ) : phase (s-t) = phase s / phase t := by
  simp only [phase, mul_sub, Circle.exp_sub]

theorem phase_eq_one {t : ℝ} : phase t = 1 ↔ ∃ k : ℤ, t = k := by
  rw [phase, Circle.exp_eq_one]
  apply exists_congr
  intro k
  rw [mul_comm (k : ℝ), mul_right_inj' (show (2:ℝ)*Real.pi ≠ 0 by positivity)]

theorem phase_half : phase (1/2) ≠ 1 := by
  rw [phase, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  exact Circle.exp_pi_ne_one

theorem length_cont (γ : C(Circle, Plane)) : Continuous (liftedLength γ) := by
  unfold liftedLength phase
  fun_prop

@[simp] theorem length_zero (γ : C(Circle, Plane)) (x : Circle) :
    liftedLength γ (x,0) = 0 := by simp [liftedLength]
@[simp] theorem length_one (γ : C(Circle, Plane)) (x : Circle) :
    liftedLength γ (x,1) = 0 := by simp [liftedLength]

def costs (γ : C(Circle, Plane)) :=
  {v | ∃ c : C(unitInterval, Annulus),
    ((c 0).2 : ℝ) = 0 ∧ ((c 1).2 : ℝ) = 1 ∧
    v = sSup (range fun t => liftedLength γ (c t))}

theorem costs_ne (γ : C(Circle, Plane)) : (costs γ).Nonempty :=
  ⟨_, ⟨fun t => (1,t), by fun_prop⟩, rfl, rfl, rfl⟩

theorem bound_of_crossing {a : ℝ}
    (h : ∀ c : C(unitInterval, Annulus), (c 0).2 = 0 → (c 1).2 = 1 →
      ∃ t, a ≤ liftedLength γ (c t)) : a ≤ annulusThreshold γ := by
  apply le_csInf (costs_ne γ)
  rintro _ ⟨c, h₀, h₁, rfl⟩
  obtain ⟨t, ht⟩ := h c (Subtype.ext h₀) (Subtype.ext h₁)
  exact le_csSup_of_le (isCompact_range ((length_cont γ).comp c.continuous)).bddAbove
    (mem_range_self t) ht

theorem threshold_pos (hγ : Function.Injective γ) : 0 < annulusThreshold γ := by
  let m : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  let f := fun x : Circle => liftedLength γ (x,m)
  have hf : Continuous f := (length_cont γ).comp (continuous_id.prodMk continuous_const)
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  have hpos : 0 < f x := by
    apply dist_pos.mpr
    intro he
    have h : x = x * phase (1/2) := hγ he
    exact phase_half (mul_left_cancel (h.symm.trans (mul_one x).symm))
  apply hpos.trans_le
  apply bound_of_crossing
  intro c h₀ h₁
  have ht : Continuous (fun t => (c t).2) := c.continuous.snd
  obtain ⟨t, -, he⟩ := isPreconnected_univ.intermediate_value
    (mem_univ (0 : unitInterval)) (mem_univ 1) ht.continuousOn
    (show m ∈ Icc (c 0).2 (c 1).2 by rw [h₀, h₁]; exact ⟨m.2.1, m.2.2⟩)
  refine ⟨t, ?_⟩
  change (c t).2 = m at he
  have hk : f x ≤ f (c t).1 := hx (mem_univ (c t).1)
  change f x ≤ liftedLength γ ((c t).1, (c t).2)
  rw [he]
  exact hk

theorem costs_bdd (γ : C(Circle, Plane)) : BddBelow (costs γ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨c, -, -, rfl⟩
  exact le_csSup_of_le (isCompact_range ((length_cont γ).comp c.continuous)).bddAbove
    (mem_range_self (0 : unitInterval)) dist_nonneg

theorem threshold_lt_iff {a : ℝ} : annulusThreshold γ < a ↔
    ∃ c : C(unitInterval, Annulus), (c 0).2 = 0 ∧ (c 1).2 = 1 ∧
      ∀ t, liftedLength γ (c t) < a := by
  rw [show annulusThreshold γ = sInf (costs γ) from rfl,
    csInf_lt_iff (costs_bdd γ) (costs_ne γ)]
  constructor
  · rintro ⟨_, ⟨c, h₀, h₁, rfl⟩, h⟩
    exact ⟨c, Subtype.ext h₀, Subtype.ext h₁, fun t =>
      (le_csSup (isCompact_range ((length_cont γ).comp c.continuous)).bddAbove
        (mem_range_self t)).trans_lt h⟩
  · rintro ⟨c, h₀, h₁, h⟩
    refine ⟨_, ⟨c, by rw [h₀]; rfl, by rw [h₁]; rfl, rfl⟩, ?_⟩
    obtain ⟨t, ht⟩ := (isCompact_range ((length_cont γ).comp c.continuous)).sSup_mem
      (range_nonempty _)
    exact ht ▸ h t

theorem threshold_sup (hp : 0 < annulusThreshold γ)
    (he : ∀ r, IsRegularLength γ r → (Traverses γ r ↔ r < annulusThreshold γ))
    (hd : ∀ a b : ℝ, 0 < a → a < b → ∃ r ∈ Ioo a b, IsRegularLength γ r) :
    sSup {r | IsRegularLength γ r ∧ Traverses γ r} = annulusThreshold γ := by
  let S := {r | IsRegularLength γ r ∧ Traverses γ r}
  have hub : ∀ r ∈ S, r ≤ annulusThreshold γ := fun r h => ((he r h.1).mp h.2).le
  have above : ∀ a < annulusThreshold γ, ∃ r ∈ S, a < r := by
    intro a ha
    obtain ⟨b, hb, hb'⟩ := exists_between (max_lt ha hp)
    obtain ⟨r, hr, hr'⟩ := hd b _ ((le_max_right _ _).trans_lt hb) hb'
    exact ⟨r, ⟨hr', (he r hr').mpr hr.2⟩, ((le_max_left _ _).trans_lt hb).trans hr.1⟩
  obtain ⟨r, hr, -⟩ := above _ hp
  refine le_antisymm (csSup_le (show S.Nonempty from ⟨r, hr⟩) hub) ?_
  by_contra! h
  obtain ⟨t, ht, hlt⟩ := above _ h
  exact hlt.not_ge (le_csSup (show BddAbove S from ⟨_, fun y hy => hub y hy⟩) ht)

end Chord
end

open OMA.S_mo_357508
open Topology Set Filter
open scoped ContDiff

noncomputable section

namespace Chord

variable {γ : C(Circle, Plane)} {r : ℝ}

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def HasLog (f : X → Circle) : Prop := ∃ g : C(X, ℝ), ∀ x, Circle.exp (g x) = f x

theorem HasLog.comp {f : X → Circle} (h : HasLog f) {g : Y → X} (hg : Continuous g) :
    HasLog (fun y => f (g y)) := by
  obtain ⟨l, hl⟩ := h
  exact ⟨⟨fun y => l (g y), l.continuous.comp hg⟩, fun y => hl (g y)⟩

theorem HasLog.mul {f g : X → Circle} (hf : HasLog f) (hg : HasLog g) :
    HasLog (fun x => f x * g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun x => by simp [Circle.exp_add, ha, hb]⟩

theorem HasLog.div {f g : X → Circle} (hf : HasLog f) (hg : HasLog g) :
    HasLog (fun x => f x / g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a - b, fun x => by simp [Circle.exp_sub, ha, hb]⟩

theorem hasLog_const (c : Circle) : HasLog (fun _ : X => c) :=
  ⟨ContinuousMap.const X (Complex.arg c), fun _ => Circle.exp_arg c⟩

theorem no_log_id : ¬ HasLog (fun z : Circle => z) := by
  rintro ⟨l, hl⟩
  have he := Circle.isCoveringMap_exp.eq_of_comp_eq (l.continuous.comp Circle.exp.continuous)
    (show Continuous (fun t : ℝ => t + l 1) by fun_prop)
    (by ext t : 1; simp [hl, Circle.exp_add]) 0 (by simp)
  have ht := congrFun he (2 * Real.pi)
  simp only [Function.comp_apply, Circle.exp_two_pi] at ht
  linarith [Real.pi_pos]

theorem hasLog_of_avoid {f : X → Circle} (hf : Continuous f) (hne : ∀ x, f x ≠ 1) :
    HasLog f := by
  let g := fun x => f x * Circle.exp Real.pi
  have hg : Continuous g := by unfold g; fun_prop
  have ha : Continuous (fun x => Complex.arg (g x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (Complex.continuousAt_arg _).comp (hg.subtype_val.continuousAt)
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun he => hne x ?_, Circle.coe_ne_zero _⟩
    have hm : g x = Circle.exp Real.pi := (Circle.exp_arg (g x)).symm.trans (congrArg _ he)
    exact mul_right_cancel (hm.trans (one_mul _).symm)
  refine ⟨⟨fun x => Complex.arg (g x) - Real.pi, ha.sub continuous_const⟩, fun x => ?_⟩
  change Circle.exp (Complex.arg (g x) - Real.pi) = f x
  rw [Circle.exp_sub, Circle.exp_arg, show g x = _ from rfl, mul_div_cancel_right]

theorem hasLog_flow (F : unitInterval × X → Circle) (hf : Continuous F)
    (h0 : HasLog (fun x => F (0,x))) : HasLog (fun x => F (1,x)) := by
  obtain ⟨l, hl⟩ := h0
  let H : C(unitInterval × X, Circle) := ⟨F,hf⟩
  have hi : ∀ x, H (0,x) = Circle.exp (l x) := fun x => (hl x).symm
  let L := Circle.isCoveringMap_exp.liftHomotopy H l hi
  exact ⟨⟨fun x => L (1,x), by fun_prop⟩, fun x =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H l hi) (1,x)⟩

theorem log_extension [NormalSpace X] {s : Set X} (hs : IsClosed s)
    {f : X → Circle} (hl : HasLog (fun x : s => f x)) :
    ∃ l : C(X, ℝ), ∀ x ∈ s, Circle.exp (l x) = f x := by
  obtain ⟨g, hg⟩ := hl
  obtain ⟨l, el⟩ := ContinuousMap.exists_extension hs.isClosedEmbedding_subtypeVal g
  refine ⟨l, fun x hx => ?_⟩
  have hh : l x = g ⟨x,hx⟩ := DFunLike.congr_fun el ⟨x,hx⟩
  rw [hh, hg]

theorem log_cut [NormalSpace (unitInterval × X)] {F : unitInterval × X → Circle}
    (hf : Continuous F) (s : Set (unitInterval × X)) (k : Set (unitInterval × X))
    (hk : IsClosed k) (hfr : frontier s ⊆ k)
    (h₀ : ∀ x, (0,x) ∈ s ∨ (0,x) ∈ k) (h₁ : ∀ x, (1,x) ∉ s ∨ (1,x) ∈ k)
    (hlog : HasLog (fun p : k => F p)) : HasLog (fun x => F (0,x)) := by
  classical
  obtain ⟨l, hl⟩ := log_extension hk hlog
  let P := fun p => if p ∈ s then F p else Circle.exp (l p)
  have hp : Continuous P := by
    apply continuous_if (p := fun p => p ∈ s) _ hf.continuousOn
      (Circle.exp.continuous.comp l.continuous).continuousOn
    exact fun p h => (hl p (hfr h)).symm
  have h1 : HasLog (fun x => P (1,x)) := by
    refine ⟨⟨fun x => l (1,x), by fun_prop⟩, fun x => ?_⟩
    change Circle.exp (l (1,x)) = P (1,x)
    unfold P
    split_ifs with h
    · exact hl _ ((h₁ x).resolve_left (not_not.mpr h))
    · rfl
  have h0 : (fun x => F (0,x)) = fun x => P (0,x) := by
    funext x
    unfold P
    split_ifs with h
    · rfl
    · exact (hl _ ((h₀ x).resolve_left h)).symm
  rw [h0]
  simpa using hasLog_flow (fun p : unitInterval × X => P (unitInterval.symm p.1, p.2))
    (by fun_prop) (by simpa using h1)

theorem cross [NormalSpace (unitInterval × X)] {g : X → Circle} {h : X → ℝ}
    (cg : Continuous g) (ch : Continuous h) (ng : ¬HasLog g)
    {a : unitInterval → Circle} {b : unitInterval → ℝ}
    (ca : Continuous a) (cb : Continuous b) (lo : ∀ x, b 0 ≤ h x) (hi : ∀ x, h x ≤ b 1) :
    ∃ t x, g x = a t ∧ h x = b t := by
  by_contra! bad
  let F := fun p : unitInterval × X => g p.2 / a p.1
  have cf : Continuous F := by unfold F; fun_prop
  let H := fun p : unitInterval × X => b p.1
  let G := fun p : unitInterval × X => h p.2
  have cH : Continuous H := cb.comp continuous_fst
  have cG : Continuous G := ch.comp continuous_snd
  have hl : HasLog (fun x => F (0,x)) := by
    apply log_cut cf {p | H p ≤ G p} {p | H p = G p} (isClosed_eq cH cG)
      (frontier_le_subset_eq cH cG) (fun x => Or.inl (lo x))
    · intro x
      exact or_iff_not_imp_left.mpr (fun hn => le_antisymm (not_not.mp hn) (hi x))
    · apply hasLog_of_avoid (cf.comp continuous_subtype_val)
      intro p he
      exact bad _ _ (div_eq_one.mp he) (Eq.symm p.property)
  apply ng
  simpa only [F, div_mul_cancel] using hl.mul (hasLog_const (a 0))

end Chord
end

open OMA.S_mo_357508
open Topology Set Filter
open scoped ContDiff

noncomputable section

namespace Chord

variable {γ : C(Circle, Plane)} {r : ℝ}


def prodEnds : ChordSpace → Circle := Sym2.lift ⟨fun x y => x * y, mul_comm⟩

theorem cont_prodEnds : Continuous prodEnds := by
  apply continuous_coinduced_dom.mpr
  exact continuous_fst.mul continuous_snd

instance chordT2 : T2Space ChordSpace := by
  let S : ChordSpace → ℂ := Sym2.lift ⟨fun x y => (x : ℂ) + y, fun x y => add_comm _ _⟩
  have cS : Continuous S := by
    apply continuous_coinduced_dom.mpr
    exact continuous_fst.subtype_val.add continuous_snd.subtype_val
  apply T2Space.of_injective_continuous _ (cS.prodMk cont_prodEnds)
  intro u v
  induction u using Sym2.ind with
  | _ a b =>
  induction v using Sym2.ind with
  | _ c d =>
  intro he
  have hs : (a : ℂ) + b = (c : ℂ) + d := congrArg Prod.fst he
  have hp : a * b = c * d := congrArg Prod.snd he
  have hprod : (a : ℂ) * b = (c : ℂ) * d := congrArg (fun z : Circle => (z : ℂ)) hp
  have h : ((a : ℂ) - c) * (a - d) = 0 := by
    calc
      _ = (a : ℂ) * (a + b - (c + d)) - (a*b - c*d) := by ring
      _ = 0 := by rw [hs, hprod]; ring
  rw [Sym2.eq_iff]
  rcases mul_eq_zero.mp h with h | h
  · have e : a = c := Circle.ext (sub_eq_zero.mp h)
    subst c
    exact .inl ⟨rfl, mul_left_cancel hp⟩
  · have e : a = d := Circle.ext (sub_eq_zero.mp h)
    subst d
    exact .inr ⟨rfl, mul_left_cancel (hp.trans (mul_comm _ _))⟩

def turn (p : Annulus) : Annulus := (p.1 * phase p.2, unitInterval.symm p.2)
def q (p : Annulus) : ChordSpace := Sym2.mk p.1 (turn p).1
def mid (p : Annulus) : Circle := p.1 * phase ((p.2 : ℝ) / 2)

theorem turn_cont : Continuous turn := by unfold turn phase; fun_prop
theorem mid_cont : Continuous mid := by unfold mid phase; fun_prop
theorem q_cont : Continuous q :=
  continuous_coinduced_rng.comp (continuous_fst.prodMk turn_cont.fst)

@[simp] theorem turn_turn (p : Annulus) : turn (turn p) = p := by
  apply Prod.ext
  · change p.1 * phase p.2 * phase (unitInterval.symm p.2) = p.1
    rw [unitInterval.coe_symm_eq, phase_sub, phase_one, mul_assoc, one_div, mul_inv_cancel, mul_one]
  · exact unitInterval.symm_symm _

@[simp] theorem q_turn (p : Annulus) : q (turn p) = q p := by
  rw [q, turn_turn]
  exact Sym2.eq_swap

theorem length_q (γ : C(Circle, Plane)) (p : Annulus) :
    chordLength γ (q p) = liftedLength γ p := rfl

@[simp] theorem length_turn (γ : C(Circle, Plane)) (p : Annulus) :
    liftedLength γ (turn p) = liftedLength γ p := by
  rw [← length_q, q_turn, length_q]

theorem mid_sq (p : Annulus) : mid p ^ 2 = prodEnds (q p) := by
  change (p.1 * phase ((p.2 : ℝ) / 2)) ^ 2 = p.1 * (p.1 * phase p.2)
  rw [mul_pow, pow_two, pow_two, ← phase_add, add_halves, mul_assoc]

@[simp] theorem mid_turn (p : Annulus) : mid (turn p) = mid p * phase (1/2) := by
  change p.1 * phase p.2 * phase ((unitInterval.symm p.2 : ℝ) / 2) =
    p.1 * phase ((p.2 : ℝ) / 2) * phase (1/2)
  rw [unitInterval.coe_symm_eq, mul_assoc, mul_assoc, ← phase_add, ← phase_add]
  congr 2
  ring

theorem no_fixed (p : Annulus) : turn p ≠ p := by
  intro h
  have he := mid_turn p
  rw [h] at he
  exact phase_half (mul_left_cancel (he.symm.trans (mul_one _).symm))

theorem phase_inj_open {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (he : phase s = phase t) : s = t := by
  obtain ⟨k, hk⟩ := phase_eq_one.mp (show phase (s-t) = 1 by rw [phase_sub, div_eq_one.mpr he])
  have lo : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith [hs.1, ht.2])
  have hi : k < (1:ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by linarith [hs.2, ht.1])
  have : k = 0 := by omega
  rw [this, Int.cast_zero] at hk
  exact sub_eq_zero.mp hk

theorem phase_surj (z : Circle) : ∃ t : unitInterval, phase t = z := by
  obtain ⟨s, hs, he⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ (z / phase (1/2)))
  have hp := Real.pi_pos
  have hp' : 0 < 2 * Real.pi := by positivity
  let t := s / (2*Real.pi) + 1/2
  have ht : t ∈ unitInterval := by
    constructor
    · have hb : -(1/2:ℝ) ≤ s / (2*Real.pi) := (le_div_iff₀ hp').mpr (by linarith [hs.1])
      unfold t
      linarith
    · have hb : s / (2*Real.pi) ≤ (1/2:ℝ) := (div_le_iff₀ hp').mpr (by linarith [hs.2])
      unfold t
      linarith
  refine ⟨⟨t,ht⟩, ?_⟩
  change phase (s / (2*Real.pi) + 1/2) = z
  rw [phase_add, phase, mul_div_cancel₀ _ hp'.ne', he, div_mul_cancel]

theorem q_surj : Function.Surjective q := by
  intro z
  induction z using Sym2.ind with
  | _ x y =>
  obtain ⟨t,ht⟩ := phase_surj (y/x)
  refine ⟨(x,t), ?_⟩
  change Sym2.mk x (x * phase t) = Sym2.mk x y
  rw [ht, mul_div_cancel]

theorem height_open {p : Annulus} (hp : 0 < liftedLength γ p) : (p.2 : ℝ) ∈ Ioo (0:ℝ) 1 := by
  have h0 : (p.2 : ℝ) ≠ 0 := by
    intro he
    exact hp.ne (by simp [liftedLength, he])
  have h1 : (p.2 : ℝ) ≠ 1 := by
    intro he
    exact hp.ne (by simp [liftedLength, he])
  exact ⟨lt_of_le_of_ne p.2.2.1 (Ne.symm h0), lt_of_le_of_ne p.2.2.2 h1⟩

theorem endpoints_ext {p a : Annulus} (hp : 0 < liftedLength γ p)
    (ha : 0 < liftedLength γ a) (h : p.1 = a.1) (h' : (turn p).1 = (turn a).1) : p = a := by
  apply Prod.ext h
  apply Subtype.ext
  apply phase_inj_open (height_open hp) (height_open ha)
  change p.1 * phase p.2 = a.1 * phase a.2 at h'
  rw [h] at h'
  exact mul_left_cancel h'

theorem q_fiber {p a : Annulus} (hp : 0 < liftedLength γ p)
    (he : q p = q a) : p = a ∨ p = turn a := by
  have ha : 0 < liftedLength γ a := by rw [← length_q, ← he, length_q]; exact hp
  rcases Sym2.eq_iff.mp he with ⟨h,h'⟩ | ⟨h,h'⟩
  · exact .inl (endpoints_ext hp ha h h')
  · exact .inr (endpoints_ext hp (by rwa [length_turn]) h (by rw [turn_turn]; exact h'))

theorem mid_alternative {p : Annulus} {m : Circle} (h : m^2 = prodEnds (q p)) :
    m = mid p ∨ m = mid (turn p) := by
  have he : (m : ℂ) ^ 2 = (mid p : ℂ) ^ 2 := by
    simpa using congrArg (fun z : Circle => (z : ℂ)) (h.trans (mid_sq p).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e | e
  · exact .inl (Circle.ext e)
  · right
    apply Circle.ext
    rw [mid_turn, Circle.coe_mul, phase, show 2 * Real.pi * (1 / 2) = Real.pi by ring,
      Circle.coe_exp, Complex.exp_pi_mul_I, mul_neg_one]
    exact e

theorem mid_unique {p a : Annulus} (hp : 0 < liftedLength γ p)
    (h : q p = q a) (hm : mid p = mid a) : p = a := by
  rcases q_fiber hp h with he | he
  · exact he
  · rw [he, mid_turn] at hm
    exact (phase_half (mul_left_cancel (hm.trans (mul_one _).symm))).elim

end Chord
end

open OMA.S_mo_357508
open Topology Set Filter
open scoped ContDiff

noncomputable section

namespace Chord

variable {γ : C(Circle, Plane)} {r : ℝ}


theorem lift_center {f : C(Circle, ChordSpace)} (hf : f.Homotopic OMA.S_mo_357508.diagonal) :
    ∃ l : C(Circle, ℝ), ∀ z, (z * Circle.exp (l z)) ^ 2 = prodEnds (f z) := by
  obtain ⟨H⟩ := hf.symm
  let G := fun p : unitInterval × Circle => prodEnds (H p) / p.2 ^ 2
  have cG : Continuous G := by
    have hp := cont_prodEnds.comp H.continuous
    unfold G
    exact hp.div' (continuous_snd.pow 2)
  have hG : HasLog (fun x => G (0,x)) := by
    have hh : (fun x => G (0,x)) = fun _ => (1 : Circle) := by
      funext x
      unfold G
      rw [H.apply_zero]
      exact div_eq_one.mpr (pow_two x).symm
    rw [hh]
    exact hasLog_const _
  obtain ⟨l, hl⟩ := hasLog_flow G cG hG
  refine ⟨⟨fun z => l z / 2, by fun_prop⟩, fun z => ?_⟩
  have h : Circle.exp (l z) = prodEnds (f z) / z ^ 2 := by
    simpa only [G, H.apply_one] using hl z
  change (z * Circle.exp (l z / 2)) ^ 2 = _
  rw [mul_pow, pow_two (Circle.exp _), ← Circle.exp_add, add_halves, h, mul_div_cancel]

theorem lift_q {f : C(Circle, ChordSpace)} {g : C(Circle, Circle)}
    (hf : ∀ z, 0 < chordLength γ (f z)) (hg : ∀ z, g z ^ 2 = prodEnds (f z)) :
    ∃ F : C(Circle, Annulus), ∀ z, q (F z) = f z ∧ mid (F z) = g z := by
  have hex : ∀ z, ∃ p, q p = f z ∧ mid p = g z := by
    intro z
    obtain ⟨p, hp⟩ := q_surj (f z)
    rcases mid_alternative (show g z ^ 2 = prodEnds (q p) by rw [hp, hg]) with he | he
    · exact ⟨p,hp,he.symm⟩
    · exact ⟨turn p, by rw [q_turn, hp], he.symm⟩
  choose F hF using hex
  have cF : Continuous F := by
    apply continuous_iff_isClosed.mpr
    intro s hs
    let R := {a : Circle × Annulus | q a.2 = f a.1} ∩
      {a : Circle × Annulus | mid a.2 = g a.1} ∩ Prod.snd ⁻¹' s
    have hc : IsClosed R := ((isClosed_eq (q_cont.comp continuous_snd)
      (f.continuous.comp continuous_fst)).inter (isClosed_eq (mid_cont.comp continuous_snd)
        (g.continuous.comp continuous_fst))).inter (hs.preimage continuous_snd)
    have he : F ⁻¹' s = Prod.fst '' R := by
      ext z
      constructor
      · intro hz
        exact ⟨(z,F z), ⟨hF z, hz⟩, rfl⟩
      · rintro ⟨⟨z,p⟩, ⟨⟨hq,hm⟩,hps⟩,rfl⟩
        have hp : 0 < liftedLength γ (F z) := by rw [← length_q, (hF z).1]; exact hf _
        have eq : F z = p := mid_unique hp ((hF z).1.trans hq.symm) ((hF z).2.trans hm.symm)
        change F z ∈ s
        rw [eq]
        exact hps
    rw [he]
    exact isClosedMap_fst_of_compactSpace R hc
  exact ⟨⟨F,cF⟩, hF⟩

def level (γ : C(Circle, Plane)) (r : ℝ) := {p | liftedLength γ p = r}

theorem level_closed (γ : C(Circle, Plane)) (r : ℝ) : IsClosed (level γ r) :=
  isClosed_eq (length_cont γ) continuous_const

theorem traversal_ordered (ht : Traverses γ r) :
    ∃ F : C(Circle, Annulus), (∀ z, liftedLength γ (F z) = r) ∧
      (∃ l : C(Circle, ℝ), ∀ z, (F z).1 = z * Circle.exp (l z)) ∧
      ∀ z w, turn (F w) ∉ connectedComponentIn (level γ r) (F z) := by
  obtain ⟨hr, f, he, hf, hcomp⟩ := ht
  have hlen : ∀ z, chordLength γ (f z) = r := by
    intro z
    exact connectedComponentIn_subset _ (f 1) (hcomp ▸ mem_range_self (f := ⇑f) z)
  obtain ⟨l,hl⟩ := lift_center hf
  let g : C(Circle, Circle) := ⟨fun z => z * Circle.exp (l z), by fun_prop⟩
  obtain ⟨F,hF⟩ := lift_q (γ := γ) (f := f) (g := g) (by intro z; rw [hlen]; exact hr) hl
  have hL : ∀ z, liftedLength γ (F z) = r := fun z => by rw [← length_q, (hF z).1, hlen]
  refine ⟨F, hL, ?_, ?_⟩
  · refine ⟨⟨fun z => l z - 2 * Real.pi * (((F z).2 : ℝ) / 2), by fun_prop⟩, fun z => ?_⟩
    change (F z).1 = z * Circle.exp (l z - 2 * Real.pi * (((F z).2 : ℝ) / 2))
    rw [Circle.exp_sub, ← mul_div_assoc, ← show mid (F z) = z * Circle.exp (l z) from (hF z).2]
    exact (mul_div_cancel_right _ _).symm
  intro z w hw
  let C := connectedComponentIn (level γ r) (F z)
  let A := range F
  let B := range (fun v => turn (F v))
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have hab : f a = f b := by rw [← (hF a).1, ← hb, q_turn, (hF b).1]
    have h := he.injective hab
    subst b
    exact no_fixed _ hb
  have hsub : C ⊆ A ∪ B := by
    intro p hp
    have hp' : liftedLength γ p = r := connectedComponentIn_subset (level γ r) (F z) hp
    have hqp : q p ∈ range f := by
      rw [hcomp]
      have hz : f z ∈ connectedComponentIn {p | chordLength γ p = r} (f 1) :=
        hcomp ▸ mem_range_self (f := ⇑f) z
      rw [connectedComponentIn_eq hz, ← (hF z).1]
      refine (isPreconnected_connectedComponentIn.image q q_cont.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem q (mem_connectedComponentIn (show F z ∈ level γ r from hL z))) ?_
        (mem_image_of_mem q hp)
      rintro _ ⟨x,hx,rfl⟩
      exact connectedComponentIn_subset (level γ r) (F z) hx
    obtain ⟨v,hv⟩ := hqp
    rcases q_fiber (show 0 < liftedLength γ p by rwa [hp']) (hv.symm.trans (hF v).1.symm) with hh|hh
    · exact .inl ⟨v, hh.symm⟩
    · exact .inr ⟨v, hh.symm⟩
  have hA : IsClosed A := (isCompact_range F.continuous).isClosed
  have hB : IsClosed B := (isCompact_range (turn_cont.comp F.continuous)).isClosed
  have hcase := isPreconnected_iff_subset_of_disjoint_closed.mp
    (show IsPreconnected C from isPreconnected_connectedComponentIn) A B hA hB hsub
    (by rw [hd.inter_eq, inter_empty])
  rcases hcase with ha|hb
  · exact disjoint_left.mp hd (ha hw) (mem_range_self (f := fun v => turn (F v)) w)
  · exact disjoint_left.mp hd (mem_range_self z) (hb (mem_connectedComponentIn (hL z)))

theorem traversal_bound (ht : Traverses γ r) : r ≤ annulusThreshold γ := by
  obtain ⟨F, hF, ⟨l,hl⟩, -⟩ := traversal_ordered ht
  have h : ¬ HasLog (fun z => (F z).1) := by
    intro hlog
    apply no_log_id
    have hc : HasLog (fun z => Circle.exp (l z)) := ⟨l, fun _ => rfl⟩
    simpa only [hl, mul_div_cancel_right] using hlog.div hc
  apply bound_of_crossing
  intro c hc0 hc1
  obtain ⟨t,z,he,he'⟩ := cross F.continuous.fst F.continuous.snd.subtype_val h
    c.continuous.fst c.continuous.snd.subtype_val
    (fun z => by rw [hc0]; exact (F z).2.2.1)
    (fun z => by rw [hc1]; exact (F z).2.2.2)
  have hz : F z = c t := Prod.ext he (Subtype.ext he')
  exact ⟨t, by rw [← hz, hF]⟩

end Chord
end

open OMA.S_mo_357508
open Topology Set Filter
open scoped ContDiff

noncomputable section

namespace Chord

variable {γ : C(Circle, Plane)} {r : ℝ}

theorem phase_cases {s t : unitInterval} (h : phase s = phase t) :
    s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  obtain ⟨k,hk⟩ := phase_eq_one.mp
    (show phase ((s : ℝ)-t) = 1 by rw [phase_sub, div_eq_one.mpr h])
  have lo : (-1:ℤ) ≤ k := by exact_mod_cast (show (-1:ℝ) ≤ k by linarith [s.2.1,t.2.2])
  have hi : k ≤ (1:ℤ) := by exact_mod_cast (show (k:ℝ) ≤ 1 by linarith [s.2.2,t.2.1])
  have he : k = 0 ∨ k = -1 ∨ k = 1 := by omega
  rcases he with rfl | rfl | rfl
  · left
    exact Subtype.ext (sub_eq_zero.mp (by simpa using hk))
  · right; left
    norm_num at hk
    exact ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1,t.2.2]),
      Subtype.ext (show (t : ℝ) = 1 by linarith [s.2.1,t.2.2])⟩
  · right; right
    norm_num at hk
    exact ⟨Subtype.ext (show (s : ℝ) = 1 by linarith [s.2.2,t.2.1]),
      Subtype.ext (show (t : ℝ) = 0 by linarith [s.2.2,t.2.1])⟩

theorem circle_degree {f : Circle → Circle} (hf : Continuous f) :
    ∃ k : ℤ, ∃ l : C(Circle, ℝ), ∀ z, f z = z ^ k * Circle.exp (l z) := by
  let p : C(unitInterval, Circle) := ⟨fun t => phase t, phase_cont.comp continuous_subtype_val⟩
  have hq := p.continuous.isClosedMap.isQuotientMap p.continuous
    (show Function.Surjective p from phase_surj)
  let g : C(unitInterval, Circle) := ⟨fun t => f (p t), hf.comp p.continuous⟩
  obtain ⟨a,ha⟩ := Circle.exp_surjective (g 0)
  let L := Circle.isCoveringMap_exp.liftPath g a ha.symm
  have hL : ∀ t, Circle.exp (L t) = f (p t) :=
    fun t => congrFun (Circle.isCoveringMap_exp.liftPath_lifts g a ha.symm) t
  have e : Circle.exp (L 1) = Circle.exp (L 0) := by
    rw [hL, hL]
    simp [p]
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp e
  let b : C(unitInterval, ℝ) := ⟨fun t => L t - k * (2 * Real.pi * t), by fun_prop⟩
  have hb : b 1 = b 0 := by simp [b, hk]
  have fac : Function.FactorsThrough b p := by
    intro s t he
    rcases phase_cases (s := s) (t := t) he with h|⟨h,h'⟩|⟨h,h'⟩
    · rw [h]
    · rw [h, h', hb]
    · rw [h, h', hb]
  refine ⟨k, hq.lift b fac, ?_⟩
  intro z
  obtain ⟨t,rfl⟩ := hq.surjective z
  have hl : hq.lift b fac (p t) = b t := DFunLike.congr_fun (hq.lift_comp b fac) t
  rw [hl, ← hL]
  change Circle.exp (L t) = Circle.exp (2 * Real.pi * t) ^ k *
    Circle.exp (L t - k * (2 * Real.pi * t))
  rw [← Circle.exp_zsmul, zsmul_eq_mul, ← Circle.exp_add, add_sub_cancel]

theorem no_log_twist {f : Circle → Circle} {l : C(Circle, ℝ)}
    (he : ∀ z, f z = z * Circle.exp (l z)) : ¬ HasLog f := by
  intro hl
  apply no_log_id
  have h : HasLog (fun z => Circle.exp (l z)) := ⟨l,fun _ => rfl⟩
  simpa only [he, mul_div_cancel_right] using hl.div h

theorem primitive {F : Circle → Annulus} (hc : Continuous F) (hin : Function.Injective F)
    (hlog : ¬ HasLog (fun z => (F z).1)) {k : ℤ} {l : C(Circle, ℝ)}
    (he : ∀ z, (F z).1 = z ^ k * Circle.exp (l z)) : k = 1 ∨ k = -1 := by
  have hn : k ≠ 0 := by
    intro hk
    subst k
    exact hlog ⟨l, fun z => by simp [he]⟩
  have hn' : (k : ℝ) ≠ 0 := by exact_mod_cast hn
  let G := fun z => z * Circle.exp (l z / k)
  have cG : Continuous G := by unfold G; fun_prop
  have ng : ¬ HasLog G :=
    no_log_twist (l := ⟨fun z => l z / k, by fun_prop⟩) (fun _ => rfl)
  have powG (z : Circle) : G z ^ k = (F z).1 := by
    unfold G
    rw [he, mul_zpow, ← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hn']
  let δ := Circle.exp (2 * Real.pi / k)
  have hδ : δ ^ k = 1 := by
    unfold δ
    rw [← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hn', Circle.exp_two_pi]
  let h := fun z => ((F z).2 : ℝ)
  have ch : Continuous h := hc.snd.subtype_val
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty ch.continuousOn
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty ch.continuousOn
  let p := PathConnectedSpace.somePath x y
  obtain ⟨t,z,hz,ht⟩ := cross cG ch ng
    (show Continuous (fun t => δ * G (p t)) by fun_prop) (ch.comp p.continuous)
    (by simpa using isMinOn_univ_iff.mp hx) (by simpa using isMaxOn_univ_iff.mp hy)
  have ez : z = p t := by
    apply hin
    refine Prod.ext ?_ (Subtype.ext ht)
    rw [← powG, ← powG, hz, mul_zpow, hδ, one_mul]
  rw [ez] at hz
  have eδ : δ = 1 := mul_right_cancel (hz.symm.trans (one_mul _).symm)
  obtain ⟨m,hm⟩ := Circle.exp_eq_one.mp eδ
  have hm' : (k : ℝ) * m = 1 := by
    apply mul_right_cancel₀ (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
    rw [mul_assoc, ← hm, mul_div_cancel₀ _ hn', one_mul]
  exact Int.eq_one_or_neg_one_of_mul_eq_one (v := m) (by exact_mod_cast hm')

theorem orient {F : Circle → Annulus} (hc : Continuous F) (hin : Function.Injective F)
    (hlog : ¬ HasLog (fun z => (F z).1)) :
    ∃ G : C(Circle, Annulus), range G = range F ∧ Function.Injective G ∧
      ∃ l : C(Circle, ℝ), ∀ z, (G z).1 = z * Circle.exp (l z) := by
  obtain ⟨k,l,he⟩ := circle_degree hc.fst
  rcases primitive hc hin hlog he with rfl|rfl
  · exact ⟨⟨F,hc⟩,rfl,hin,l,by simpa using he⟩
  · refine ⟨⟨fun z => F z⁻¹, by fun_prop⟩, ?_, hin.comp inv_injective,
      ⟨fun z => l z⁻¹, by fun_prop⟩, ?_⟩
    · ext a
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨z⁻¹,rfl⟩
      · rintro ⟨z,rfl⟩
        exact ⟨z⁻¹,by simp⟩
    · intro z
      simpa using he z⁻¹

theorem homotopic_boundary (G : C(Circle, Annulus))
    (l : C(Circle, ℝ)) (h : ∀ z, (G z).1 = z * Circle.exp (l z)) :
    (⟨fun z => q (G z), q_cont.comp G.continuous⟩ : C(Circle, ChordSpace)).Homotopic
      OMA.S_mo_357508.diagonal := by
  let H := fun p : unitInterval × Circle =>
    (p.2 * Circle.exp ((p.1 : ℝ) * l p.2), p.1 * (G p.2).2)
  have cH : Continuous H := by unfold H; fun_prop
  apply ContinuousMap.Homotopic.symm
  refine ⟨⟨⟨fun p => q (H p), q_cont.comp cH⟩, ?_, ?_⟩⟩
  · intro z
    change q (H (0,z)) = Sym2.mk z z
    simp [q, H, turn]
  · intro z
    change q (H (1,z)) = q (G z)
    have he : H (1,z) = G z := by
      apply Prod.ext
      · simp [H, h]
      · simp [H]
    rw [he]

end Chord
end

open Topology Set

namespace Chord

namespace Charts

variable {X : Type} [TopologicalSpace X]

/-- In a space charted by the line, injective paths are open away from their ends. -/
lemma isOpen_image (hloc : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℝ, x ∈ e.source)
    {s : Set ℝ} {f : ℝ → X} (hs : IsOpen s) (hc : ContinuousOn f s) (hi : InjOn f s) :
    IsOpen (f '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨e, he⟩ := hloc (f t)
  have hu : s ∩ f ⁻¹' e.source ∈ 𝓝 t :=
    Filter.inter_mem (hs.mem_nhds ht)
      ((hc.continuousAt (hs.mem_nhds ht)).preimage_mem_nhds (e.open_source.mem_nhds he))
  obtain ⟨a, b, ht', hn, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hu
  have hab := ht'.1.trans ht'.2
  have h1 : Icc a b ⊆ s := hsub.trans inter_subset_left
  have h2 : MapsTo f (Icc a b) e.source := fun _ hx => (hsub hx).2
  have hcont := e.continuousOn.comp (hc.mono h1) h2
  have hinj := e.injOn.comp (hi.mono h1) h2
  have hopen : IsOpen ((e ∘ f) '' Ioo a b) := by
    rcases hcont.strictMonoOn_of_injOn_Icc' hab hinj with hm | hm
    · rw [hcont.image_Ioo_of_strictMonoOn hab hm]
      exact isOpen_Ioo
    · rw [hcont.image_Ioo_of_strictAntiOn hab hm]
      exact isOpen_Ioo
  have hmem : e (f t) ∈ (e ∘ f) '' Ioo a b := ⟨t, Icc_mem_nhds_iff.mp hn, rfl⟩
  have hn' := e.symm.image_mem_nhds (e.map_source he) (hopen.mem_nhds hmem)
  rw [e.left_inv he] at hn'
  refine Filter.mem_of_superset hn' ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨u, h1 (Ioo_subset_Icc_self hu), (e.left_inv (h2 (Ioo_subset_Icc_self hu))).symm⟩

/-- Identify the ends of a simple closed path, then use connectedness for surjectivity. -/
lemma of_loop [T2Space X] [ConnectedSpace X]
    (hloc : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℝ, x ∈ e.source)
    {f : ℝ → X} {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hi : InjOn f (Ico a b)) (he : f a = f b) : Nonempty (Circle ≃ₜ X) := by
  have hp : 0 < b - a := sub_pos.mpr hab
  let : Fact (0 < b - a) := ⟨hp⟩
  have hb : a + (b - a) = b := add_sub_cancel _ _
  rw [← hb] at hc hi he
  let E := (AddCircle.homeomorphCircle hp.ne').symm
  let g := AddCircle.liftIco (b - a) a f ∘ E
  have hgc : Continuous g := (AddCircle.liftIco_continuous he hc).comp E.continuous
  have hgi : Function.Injective g :=
    (hi.injective.comp (AddCircle.equivIco (b - a) a).injective).comp E.injective
  have ho : IsOpen (range g) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective x
    obtain ⟨s, hs, ht, hsi⟩ := isLocalHomeomorph_circleExp.isLocallyInjective t
    have hu := isOpen_image hloc hs (hgc.comp Circle.exp.continuous).continuousOn
      (hgi.injOn.comp hsi (mapsTo_univ _ _))
    exact Filter.mem_of_superset (hu.mem_nhds (mem_image_of_mem _ ht))
      (by rintro _ ⟨u, _, rfl⟩; exact mem_range_self (Circle.exp u))
  have hcl : IsClopen (range g) := ⟨(isCompact_range hgc).isClosed, ho⟩
  have hgs := range_eq_univ.mp (hcl.eq_univ (range_nonempty g))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hgi, hgs⟩) hgc⟩

/-- The ends of the finitely many chart intervals form a set of marks. -/
def Marked (P : Set X) : Prop :=
  ∀ x : X, ∃ (e : OpenPartialHomeomorph X ℝ) (l r : ℝ),
    x ∈ e.source ∧ e x ∈ Ioo l r ∧ Icc l r ⊆ e.target ∧ e.symm l ∈ P ∧ e.symm r ∈ P

lemma finite_marks [CompactSpace X]
    (hloc : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℝ, x ∈ e.source) :
    ∃ P : Set X, P.Finite ∧ Marked P := by
  choose e he using hloc
  have intervals (x : X) : ∃ l r, e x x ∈ Ioo l r ∧ Icc l r ⊆ (e x).target := by
    obtain ⟨l, r, _, hn, hs⟩ := exists_Icc_mem_subset_of_mem_nhds
      ((e x).open_target.mem_nhds ((e x).map_source (he x)))
    exact ⟨l, r, Icc_mem_nhds_iff.mp hn, hs⟩
  choose l r hx hs using intervals
  let U (x : X) := (e x).symm '' Ioo (l x) (r x)
  have ho (x : X) : IsOpen (U x) :=
    (e x).symm.isOpen_image_of_subset_source isOpen_Ioo (Ioo_subset_Icc_self.trans (hs x))
  have hU : univ ⊆ ⋃ x, U x := fun x _ =>
    mem_iUnion.mpr ⟨x, e x x, hx x, (e x).left_inv (he x)⟩
  obtain ⟨s, hsub⟩ := isCompact_univ.elim_finite_subcover U ho hU
  let L (x : X) := (e x).symm (l x)
  let R (x : X) := (e x).symm (r x)
  refine ⟨L '' s ∪ R '' s, (s.finite_toSet.image L).union (s.finite_toSet.image R), ?_⟩
  intro y
  obtain ⟨x, h⟩ := mem_iUnion.mp (hsub (mem_univ y))
  obtain ⟨hxs, t, ht, rfl⟩ := mem_iUnion.mp h
  have htar := hs x (Ioo_subset_Icc_self ht)
  refine ⟨e x, l x, r x, (e x).map_target htar, ?_, hs x,
    Or.inl ⟨x, hxs, rfl⟩, Or.inr ⟨x, hxs, rfl⟩⟩
  rwa [(e x).right_inv htar]

/-- Pick an arc whose image meets a maximal subset of the marks. -/
lemma maximal_arc [Nonempty X] {P : Set X} (hp : P.Finite) (hcover : Marked P) :
    ∃ (f : ℝ → X) (a b : ℝ), a < b ∧ ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧
      ∀ (g : ℝ → X) (d : ℝ), b < d → ContinuousOn g (Icc a d) → InjOn g (Icc a d) →
        f '' Icc a b ⊆ g '' Icc a d → g d ∈ P → g d ∈ f '' Icc a b := by
  let S : Set (Set X) := {s | ∃ (f : ℝ → X) (a b : ℝ), a < b ∧
    ContinuousOn f (Icc a b) ∧ InjOn f (Icc a b) ∧ P ∩ f '' Icc a b = s}
  have hfin : S.Finite := by
    apply hp.powerset.subset
    rintro _ ⟨_, _, _, _, _, _, rfl⟩
    exact inter_subset_left
  have hne : S.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨e, l, r, _, hx, hs, _⟩ := hcover x
    exact ⟨_, e.symm, l, r, hx.1.trans hx.2, e.continuousOn_symm.mono hs,
      e.symm.injOn.mono hs, rfl⟩
  obtain ⟨_, ⟨f, a, b, hab, hc, hi, rfl⟩, hm⟩ := hfin.exists_maximal hne
  refine ⟨f, a, b, hab, hc, hi, ?_⟩
  intro g d hbd hgc hgi hsub hd
  have hmem : P ∩ g '' Icc a d ∈ S :=
    ⟨g, a, d, hab.trans hbd, hgc, hgi, rfl⟩
  have hs : P ∩ g '' Icc a d ⊆ P ∩ f '' Icc a b :=
    hm hmem (inter_subset_inter_right P hsub)
  exact (hs ⟨hd, d, right_mem_Icc.mpr (hab.trans hbd).le, rfl⟩).2

/-- Continue in the chart of the final point, in the direction opposite to the
incoming arc. The new piece avoids a whole final subarc and ends at a mark. -/
lemma outgoing {P : Set X} (hcover : Marked P) {f : ℝ → X} {a b : ℝ}
    (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) :
    ∃ (g : ℝ → X) (c d : ℝ), a ≤ c ∧ c < b ∧ b < d ∧
      ContinuousOn g (Icc b d) ∧ InjOn g (Icc b d) ∧ g b = f b ∧ g d ∈ P ∧
      ∀ t ∈ Ioc b d, g t ∉ f '' Icc c b := by
  obtain ⟨e, l, r, hb, ⟨hl, hr⟩, hs, hL, hR⟩ := hcover (f b)
  have hn := (hc b (right_mem_Icc.mpr hab.le)).preimage_mem_nhdsWithin
    (e.open_source.mem_nhds hb)
  rw [nhdsWithin_Icc_eq_nhdsLE hab] at hn
  obtain ⟨c, hcb, hsub⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp
    (Filter.inter_mem (Icc_mem_nhdsLE hab) hn)
  have hac := (hsub (left_mem_Icc.mpr hcb.le)).1.1
  have h1 : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac
  have h2 : MapsTo f (Icc c b) e.source := fun _ ht => (hsub ht).2
  have hcont := e.continuousOn.comp (hc.mono h1) h2
  have hinj := e.injOn.comp (hi.mono h1) h2
  have direction : ∃ (u : ℝ → ℝ) (d : ℝ), b < d ∧ Continuous u ∧ Function.Injective u ∧
      u b = e (f b) ∧ e.symm (u d) ∈ P ∧ MapsTo u (Icc b d) (Icc l r) ∧
      ∀ t ∈ Ioc b d, ∀ s ∈ Icc c b, e (f s) ≠ u t := by
    rcases hcont.strictMonoOn_of_injOn_Icc' hcb.le hinj with hm | hm
    · refine ⟨fun t => e (f b) + (t - b), b + (r - e (f b)), by linarith only [hr],
        continuous_const.add (continuous_id'.sub continuous_const),
        (add_right_injective _).comp sub_left_injective, by simp, ?_, ?_, ?_⟩
      · simpa using hR
      · rintro t ⟨ht, ht'⟩
        exact ⟨by linarith only [hl, ht], by linarith only [ht']⟩
      · intro t ht s hs'
        exact ne_of_lt ((hm.monotoneOn hs' (right_mem_Icc.mpr hcb.le) hs'.2).trans_lt
          (lt_add_of_pos_right _ (sub_pos.mpr ht.1)))
    · refine ⟨fun t => e (f b) - (t - b), b + (e (f b) - l), by linarith only [hl],
        continuous_const.sub (continuous_id'.sub continuous_const),
        sub_right_injective.comp sub_left_injective, by simp, ?_, ?_, ?_⟩
      · simpa using hL
      · rintro t ⟨ht, ht'⟩
        exact ⟨by linarith only [ht'], by linarith only [hr, ht]⟩
      · intro t ht s hs'
        exact ne_of_gt ((sub_lt_self _ (sub_pos.mpr ht.1)).trans_le
          (hm.antitoneOn hs' (right_mem_Icc.mpr hcb.le) hs'.2))
  obtain ⟨u, d, hbd, huc, hui, hub, hud, hum, hu⟩ := direction
  have hut : MapsTo u (Icc b d) e.target := fun _ ht => hs (hum ht)
  refine ⟨e.symm ∘ u, c, d, hac, hcb, hbd, e.continuousOn_symm.comp huc.continuousOn hut,
    e.symm.injOn.comp hui.injOn hut, by simp [hub, e.left_inv hb], hud, ?_⟩
  rintro t ht ⟨s, hs', heq⟩
  apply hu t ht s hs'
  rw [heq, Function.comp_apply, e.right_inv (hut (Ioc_subset_Icc_self ht))]

/-- Since the outgoing path avoids the tail, its return times after the junction
are the preimage of the compact earlier subarc. At the least such time the
contact cannot be in the open interior of the original arc. -/
lemma first_return [T2Space X] {f g : ℝ → X} {a b c d : ℝ}
    (hac : a ≤ c) (hcb : c < b) (hc : ContinuousOn f (Icc a b))
    (hi : InjOn f (Icc a b)) (ho : IsOpen (f '' Ioo a b))
    (hgc : ContinuousOn g (Icc b d)) (hgb : g b = f b)
    (haway : ∀ t ∈ Ioc b d, g t ∉ f '' Icc c b)
    (hret : ∃ t ∈ Ioc b d, g t ∈ f '' Icc a b) :
    ∃ t ∈ Ioc b d, f a = g t ∧ ∀ u ∈ Ioo b t, g u ∉ f '' Icc a b := by
  let T := Icc b d ∩ g ⁻¹' (f '' Icc a c)
  have hclosed := (isCompact_Icc.image_of_continuousOn
    (hc.mono (Icc_subset_Icc_right hcb.le))).isClosed
  have hT : IsCompact T := isCompact_Icc.of_isClosed_subset
    (hgc.preimage_isClosed_of_isClosed isClosed_Icc hclosed) inter_subset_left
  have hmem (t : ℝ) (ht : t ∈ Ioc b d) (h : g t ∈ f '' Icc a b) : t ∈ T := by
    rw [← Icc_union_Icc_eq_Icc hac hcb.le, image_union] at h
    exact ⟨Ioc_subset_Icc_self ht, h.resolve_right (haway t ht)⟩
  obtain ⟨t₀, ht₀, hh⟩ := hret
  obtain ⟨t, ht, hleast⟩ := hT.exists_isLeast ⟨t₀, hmem t₀ ht₀ hh⟩
  obtain ⟨s, hs, he⟩ := ht.2
  have hsb := hs.2.trans_lt hcb
  have hbt : b < t := by
    refine ht.1.1.lt_of_ne fun h => hsb.ne ?_
    exact hi ⟨hs.1, hsb.le⟩ (right_mem_Icc.mpr (hac.trans hcb.le))
      (he.trans ((congrArg g h.symm).trans hgb))
  have hfree (u : ℝ) (hu : u ∈ Ioo b t) : g u ∉ f '' Icc a b :=
    fun h => hu.2.not_ge (hleast (hmem u ⟨hu.1, hu.2.le.trans ht.1.2⟩ h))
  refine ⟨t, ⟨hbt, ht.1.2⟩, ?_, hfree⟩
  rcases hs.1.eq_or_lt with h | h
  · exact (congrArg f h).trans he
  have hbd : Icc b d ∈ 𝓝[<] t :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hbt)
      (fun _ hu => ⟨hu.1.le, hu.2.le.trans ht.1.2⟩)
  have hn := ((hgc t ht.1).mono_of_mem_nhdsWithin hbd).preimage_mem_nhdsWithin
    (ho.mem_nhds (show g t ∈ f '' Ioo a b from ⟨s, ⟨h, hsb⟩, he⟩))
  obtain ⟨u, hu, hu'⟩ := Filter.nonempty_of_mem (Filter.inter_mem (Ioo_mem_nhdsLT hbt) hn)
  exact (hfree u hu (image_mono Ioo_subset_Icc_self hu')).elim

/-- Glue the extension onto a maximal arc. If there were no return it would
add a new mark, so stopping at the first return gives a simple closed path. -/
lemma closed_arc [T2Space X] [Nonempty X]
    (hloc : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℝ, x ∈ e.source)
    {P : Set X} (hp : P.Finite) (hcover : Marked P) :
    ∃ (h : ℝ → X) (a t : ℝ), a < t ∧ ContinuousOn h (Icc a t) ∧
      InjOn h (Ico a t) ∧ h a = h t := by
  obtain ⟨f, a, b, hab, hc, hi, hmax⟩ := maximal_arc hp hcover
  obtain ⟨g, c, d, hac, hcb, hbd, hgc, hgi, hgb, hgd, haway⟩ := outgoing hcover hab hc hi
  let h (u : ℝ) := if u ≤ b then f u else g u
  have hleft : EqOn h f (Icc a b) := fun _ hu => if_pos hu.2
  have hright : EqOn h g (Icc b d) := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hlt
    · simp [h, hgb]
    · exact if_neg hlt.not_ge
  have hcont : ContinuousOn h (Icc a d) := by
    rw [← Icc_union_Icc_eq_Icc hab.le hbd.le]
    exact (hc.congr hleft).union_of_isClosed (hgc.congr hright) isClosed_Icc isClosed_Icc
  have hinj (s : Set ℝ) (hs : s ⊆ Ioc b d) (hfree : ∀ t ∈ s, g t ∉ f '' Icc a b) :
      InjOn h (Icc a b ∪ s) := by
    have hs' := hs.trans Ioc_subset_Icc_self
    have hd : Disjoint (Icc a b) s := disjoint_left.mpr fun _ hx hy =>
      (hs hy).1.not_ge hx.2
    refine (injOn_union hd).mpr ⟨hi.congr hleft.symm,
      (hgi.mono hs').congr (hright.symm.mono hs'), ?_⟩
    intro x hx y hy he
    rw [hleft hx, hright (hs' hy)] at he
    exact hfree y hy ⟨x, hx, he⟩
  have hret : ∃ t ∈ Ioc b d, g t ∈ f '' Icc a b := by
    by_contra! hn
    have hinj' := hinj _ Subset.rfl hn
    rw [Icc_union_Ioc_eq_Icc hab.le hbd.le] at hinj'
    have hsub : f '' Icc a b ⊆ h '' Icc a d := by
      rw [← hleft.image_eq]
      exact image_mono (Icc_subset_Icc_right hbd.le)
    have he := hright (right_mem_Icc.mpr hbd.le)
    have hd := hmax h d hbd hcont hinj' hsub (he.symm ▸ hgd)
    exact hn d ⟨hbd, le_rfl⟩ (he ▸ hd)
  have ho := isOpen_image hloc isOpen_Ioo (hc.mono Ioo_subset_Icc_self)
    (hi.mono Ioo_subset_Icc_self)
  obtain ⟨t, ht, he, hf⟩ := first_return hac hcb hc hi ho hgc hgb haway hret
  refine ⟨h, a, t, hab.trans ht.1, hcont.mono (Icc_subset_Icc_right ht.2), ?_, ?_⟩
  · rw [← Icc_union_Ioo_eq_Ico hab.le ht.1]
    exact hinj _ (fun _ hu => ⟨hu.1, hu.2.le.trans ht.2⟩) hf
  · rw [hleft (left_mem_Icc.mpr hab.le), hright (Ioc_subset_Icc_self ht), he]

end Charts

theorem circle_of_charts {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X]
    (hloc : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℝ, x ∈ e.source) :
    Nonempty (Circle ≃ₜ X) := by
  obtain ⟨P, hp, hcover⟩ := Charts.finite_marks hloc
  obtain ⟨f, a, b, hab, hc, hi, he⟩ := Charts.closed_arc hloc hp hcover
  exact Charts.of_loop hloc hab hc hi he

end Chord

open OMA.S_mo_357508
open Topology Set
open scoped ContDiff

namespace Chord
namespace Sard

open scoped NNReal ENNReal

theorem critical_cubic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Differentiable ℝ f) (hd : Differentiable ℝ (fderiv ℝ f))
    {x y : E} (hx : fderiv ℝ f x = 0) (hy : fderiv ℝ f y = 0)
    {K : ℝ≥0} (hl : LipschitzOnWith K (fderiv ℝ (fderiv ℝ f)) (segment ℝ x y)) :
    ‖f y - f x‖ ≤ (2 * (K : ℝ)) * ‖y - x‖ ^ 3 := by
  let H := fderiv ℝ (fderiv ℝ f) x
  have hosc : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ (fderiv ℝ f) z - H‖ ≤ K * ‖y - x‖ := by
    intro z hz
    exact (hl.norm_sub_le hz (left_mem_segment ℝ x y)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) K.coe_nonneg)
  have herror : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ f z - H (z - x)‖ ≤ K * ‖y - x‖ * ‖y - x‖ := by
    intro z hz
    have h := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
      (fun w _ => hd w) hosc (left_mem_segment ℝ x y) hz
    rw [hx, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz)
      (mul_nonneg K.coe_nonneg (norm_nonneg _)))
  have hlin : ‖H (y - x)‖ ≤ K * ‖y - x‖ * ‖y - x‖ := by
    simpa only [hy, zero_sub, norm_neg] using herror y (right_mem_segment ℝ x y)
  have hgrad : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ f z‖ ≤ 2 * (K * ‖y - x‖ * ‖y - x‖) := by
    intro z hz
    rw [two_mul]
    refine (norm_le_norm_sub_add _ (H (z - x))).trans (add_le_add (herror z hz) ?_)
    refine le_trans ?_ hlin
    rw [segment_eq_image'] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  calc
    _ ≤ 2 * (K * ‖y - x‖ * ‖y - x‖) * ‖y - x‖ :=
      (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
        (fun w _ => hf w) hgrad (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    _ = _ := by ring

theorem dense_regular_values {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Dense (f '' {x | fderiv ℝ f x = 0})ᶜ := by
  let S := {x | fderiv ℝ f x = 0}
  obtain ⟨hdf, hf'⟩ := contDiff_infty_iff_fderiv.mp hf
  obtain ⟨hddf, hf''⟩ := contDiff_infty_iff_fderiv.mp hf'
  have hH : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := hf''.of_le (by simp)
  have hlocal : ∀ p ∈ S, ∃ C : ℝ≥0, ∃ t ∈ 𝓝[S] p, HolderOnWith C 3 f t := by
    intro p _
    obtain ⟨K, u, hu, hl⟩ := (hH.contDiffAt (x := p)).exists_lipschitzOnWith
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hu
    refine ⟨2 * K, S ∩ Metric.ball p ε, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds p hε), ?_⟩
    intro y hy x hx
    have hseg := ((convex_ball p ε).segment_subset hx.2 hy.2).trans hsub
    have hc := critical_cubic hdf hddf hx.1 hy.1 (hl.mono hseg)
    rw [NNReal.coe_ofNat, ENNReal.rpow_ofNat, edist_dist, edist_dist,
      ← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, dist_eq_norm] using hc
  have hdim := dimH_image_le_of_locally_holder_on (by norm_num : (0 : ℝ≥0) < 3) hlocal
  apply dense_compl_of_dimH_lt_finrank
  refine lt_of_le_of_lt hdim ?_
  refine lt_of_le_of_lt (ENNReal.div_le_div_right (dimH_mono (subset_univ S)) _) ?_
  rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, Module.finrank_self,
    ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl ENNReal.coe_ne_top)]
  norm_num

end Sard

theorem regular_dense {γ : C(Circle, Plane)} (hs : ContDiff ℝ ∞ (fun t : ℝ => γ (phase t))) :
    ∀ a b : ℝ, 0 < a → a < b → ∃ r ∈ Ioo a b, IsRegularLength γ r := by
  let F := fun p : ℝ × ℝ => dist (γ (phase p.1)) (γ (phase (p.1 + p.2))) ^ 2
  have hF : ContDiff ℝ ∞ F := by
    simp only [F, dist_eq_norm]
    exact ((hs.comp contDiff_fst).sub (hs.comp (contDiff_fst.add contDiff_snd))).norm_sq ℝ
  intro a b ha hab
  have hb := ha.trans hab
  obtain ⟨s, hsreg, hlow, hhigh⟩ := (Sard.dense_regular_values hF).exists_between
    ((sq_lt_sq₀ ha.le hb.le).mpr hab)
  have hs0 := (sq_nonneg a).trans hlow.le
  have har := (Real.lt_sqrt ha.le).mpr hlow
  refine ⟨Real.sqrt s, ⟨har, (Real.sqrt_lt hs0 hb.le).mpr hhigh⟩, ha.trans har, ?_⟩
  intro p hp hcrit
  exact hsreg ⟨p, hcrit, hp.trans (Real.sq_sqrt hs0)⟩

end Chord

open OMA.S_mo_357508
open Topology Set
open scoped ContDiff

namespace Chord
namespace Slices

variable {γ : C(Circle, Plane)} {K : Set Plane}

def det (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

lemma continuous_det {X : Type*} [TopologicalSpace X] {f g : X → Plane}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => det (f x) (g x)) := by
  unfold det
  fun_prop

lemma coord (u x : Plane) :
    inner ℝ u x = u 0 * x 0 + u 1 * x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma norm_pair (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, coord]
  ring

lemma det_zero {u x : Plane} (hu : ‖u‖ = 1) (h : det u x = 0) :
    x = inner ℝ u x • u := by
  have h1 := norm_pair u
  rw [hu, one_pow] at h1
  unfold det at h
  rw [coord]
  ext i
  fin_cases i
  · change x 0 = (u 0 * x 0 + u 1 * x 1) * u 0
    linear_combination x 0 * h1 - u 1 * h
  · change x 1 = (u 0 * x 0 + u 1 * x 1) * u 1
    linear_combination x 1 * h1 + u 0 * h

lemma det_sub (u x y : Plane) : det u (x - y) = det u x - det u y := by
  change u 0 * (x 1 - y 1) - u 1 * (x 0 - y 0) = _
  unfold det
  ring

lemma dist_bound (u x y : Plane) (hu : ‖u‖ = 1) :
    dist x y ≤ |inner ℝ u x - inner ℝ u y| + |det u x - det u y| := by
  rw [dist_eq_norm, ← inner_sub_right, ← det_sub]
  generalize x - y = z
  have hs : ‖z‖ ^ 2 = (inner ℝ u z) ^ 2 + (det u z) ^ 2 := by
    calc
      _ = ‖u‖ ^ 2 * ‖z‖ ^ 2 := by rw [hu, one_pow, one_mul]
      _ = _ := by rw [norm_pair, norm_pair, coord]; unfold det; ring
  nlinarith [abs_nonneg (inner ℝ u z), abs_nonneg (det u z),
    sq_abs (inner ℝ u z), sq_abs (det u z),
    mul_nonneg (abs_nonneg (inner ℝ u z)) (abs_nonneg (det u z))]

lemma interior_height (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    {x y : Plane} (hx : x ∈ frontier K) (hy : y ∈ frontier K)
    {f : Plane → ℝ} (hf : Continuous f) {r : ℝ} (hxr : f x < r) (hyr : r < f y) :
    ∃ z ∈ interior K, f z = r := by
  have he := hv.closure_interior_eq_closure_of_nonempty_interior hi
  have hx' : x ∈ closure (interior K) := he.symm ▸ hx.1
  have hy' : y ∈ closure (interior K) := he.symm ▸ hy.1
  obtain ⟨a, ha, ha'⟩ := mem_closure_iff.mp hx' _ (isOpen_lt hf continuous_const) hxr
  obtain ⟨b, hb, hb'⟩ := mem_closure_iff.mp hy' _ (isOpen_lt continuous_const hf) hyr
  exact hv.interior.isPreconnected.intermediate_value ha' hb' hf.continuousOn
    ⟨le_of_lt ha, le_of_lt hb⟩

lemma support (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    {x : Plane} (hx : x ∈ frontier K) :
    ∃ f : StrongDual ℝ Plane, (∀ a ∈ interior K, f a < f x) ∧
      ∀ a ∈ frontier K, f a ≤ f x := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hv.interior isOpen_interior hx.2
  have hs : closure K ⊆ {a | f a ≤ f x} := by
    rw [← hv.closure_interior_eq_closure_of_nonempty_interior hi]
    exact closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const)
  exact ⟨f, hf, fun _ ha => hs ha.1⟩

/-- A line meeting the interior has at most two boundary points. Each is a
strict extremum of the coordinate along the line among those points. -/
lemma frontier_side (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    {u : Plane} (hu : ‖u‖ = 1) {r : ℝ} {z : Plane} (hz : z ∈ interior K)
    (hzr : det u z = r) {x : Plane} (hx : x ∈ frontier K) (hxr : det u x = r) :
    (∀ y ∈ frontier K, det u y = r → y ≠ x → inner ℝ u y < inner ℝ u x) ∨
    (∀ y ∈ frontier K, det u y = r → y ≠ x → inner ℝ u x < inner ℝ u y) := by
  obtain ⟨f, hf, hs⟩ := support hv hi hx
  have diff (y : Plane) (hy : det u y = r) :
      y - x = (inner ℝ u y - inner ℝ u x) • u := by
    rw [← inner_sub_right]
    exact det_zero hu (by rw [det_sub, hy, hxr, sub_self])
  have val (y : Plane) (hy : det u y = r) :
      f y - f x = (inner ℝ u y - inner ℝ u x) * f u := by
    rw [← map_sub, diff y hy, map_smul, smul_eq_mul]
  have hn : f u ≠ 0 := by
    intro he
    have h := val z hzr
    rw [he, mul_zero] at h
    exact (hf z hz).ne (sub_eq_zero.mp h)
  have lt (y : Plane) (hy : y ∈ frontier K) (hyr : det u y = r) (hne : y ≠ x) :
      (inner ℝ u y - inner ℝ u x) * f u < 0 := by
    refine lt_of_le_of_ne ?_ (mul_ne_zero ?_ hn)
    · rw [← val y hyr]
      exact sub_nonpos.mpr (hs y hy)
    · intro he
      have h := diff y hyr
      rw [he, zero_smul] at h
      exact hne (sub_eq_zero.mp h)
  rcases hn.lt_or_gt with h | h
  · right
    intro y hy hyr hne
    exact sub_pos.mp (pos_of_mul_neg_left (lt y hy hyr hne) h.le)
  · left
    intro y hy hyr hne
    exact sub_neg.mp (neg_of_mul_neg_left (lt y hy hyr hne) h.le)

/-- A decrease would give three distinct points on an intermediate slice. -/
lemma arc_mono (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    {u : Plane} (hu : ‖u‖ = 1) {p : unitInterval → Plane}
    (hp : Continuous p) (hp' : Function.Injective p) (hb : ∀ t, p t ∈ frontier K)
    (h0 : ∀ t, det u (p 0) ≤ det u (p t))
    (h1 : ∀ t, det u (p t) ≤ det u (p 1)) :
    Monotone (fun t => det u (p t)) := by
  intro s t hst
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := exists_between h
  have hs := (h0 t).trans_lt hr
  have ht := hr'.trans_le (h1 s)
  have hf : Continuous (fun a => det u (p a)) := continuous_det continuous_const hp
  obtain ⟨z, hz, hzr⟩ := interior_height hv hi (hb 0) (hb 1)
    (continuous_det (f := fun _ : Plane => u) continuous_const continuous_id) hs ht
  obtain ⟨a, ha, har⟩ := intermediate_value_Ioo (show 0 ≤ s from bot_le)
    hf.continuousOn (show r ∈ Ioo _ _ from ⟨hs, hr'⟩)
  obtain ⟨b, hb', hbr⟩ := intermediate_value_Ioo' hst hf.continuousOn
    (show r ∈ Ioo _ _ from ⟨hr, hr'⟩)
  obtain ⟨c, hc, hcr⟩ := intermediate_value_Ioo (show t ≤ 1 from le_top)
    hf.continuousOn (show r ∈ Ioo _ _ from ⟨hr, ht⟩)
  have ab := hp'.ne (ha.2.trans hb'.1).ne
  have bc := hp'.ne (hb'.2.trans hc.1).ne
  have ac := hp'.ne ((ha.2.trans_le hst).trans hc.1).ne
  have side := @frontier_side K hv hi u hu r z hz hzr
  rcases side (hb a) har with A | A <;>
    rcases side (hb b) hbr with B | B
  · exact (A _ (hb b) hbr ab.symm).asymm (B _ (hb a) har ab)
  · rcases side (hb c) hcr with C | C
    · exact (A _ (hb c) hcr ac.symm).asymm (C _ (hb a) har ac)
    · exact (B _ (hb c) hcr bc.symm).asymm (C _ (hb b) hbr bc)
  · rcases side (hb c) hcr with C | C
    · exact (B _ (hb c) hcr bc.symm).asymm (C _ (hb b) hbr bc)
    · exact (A _ (hb c) hcr ac.symm).asymm (C _ (hb a) har ac)
  · exact (A _ (hb b) hbr ab.symm).asymm (B _ (hb a) har ab)

/-- Adding ε times the parameter makes both heights strictly increasing even
on flat edges. Matching the perturbed heights costs at most ε in height. -/
lemma synchronize {f g : unitInterval → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hm : Monotone f) (hn : Monotone g) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : unitInterval → unitInterval, Continuous s ∧ s 0 = 0 ∧ s 1 = 1 ∧
      ∀ t, |g (s t) - f t| ≤ ε := by
  let G : unitInterval → ℝ := fun t => g t + ε * t
  let F : unitInterval → ℝ := fun t => f t + ε * t
  have strict : StrictMono G := fun _ _ h =>
    add_lt_add_of_le_of_lt (hn h.le) (mul_lt_mul_of_pos_left h hε)
  have hG : Continuous G := hg.add (continuous_const.mul continuous_subtype_val)
  have hF : Continuous F := hf.add (continuous_const.mul continuous_subtype_val)
  have mono : Monotone F := fun _ _ h =>
    add_le_add (hm h) (mul_le_mul_of_nonneg_left h hε.le)
  have eq0 : F 0 = G 0 := by simp only [F, G, h0]
  have eq1 : F 1 = G 1 := by simp only [F, G, h1]
  have exists_s (t : unitInterval) : ∃ b, G b = F t := by
    obtain ⟨b, -, hb⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 from bot_le)
      hG.continuousOn (show F t ∈ Icc (G 0) (G 1) by
        rw [← eq0, ← eq1]
        exact ⟨mono bot_le, mono le_top⟩)
    exact ⟨b, hb⟩
  choose s hs using exists_s
  refine ⟨s, ?_, strict.injective ((hs 0).trans eq0), strict.injective ((hs 1).trans eq1), ?_⟩
  · rw [(hG.isClosedEmbedding strict.injective).isEmbedding.continuous_iff,
      show G ∘ s = F from funext hs]
    exact hF
  · intro t
    have eq := hs t
    dsimp only [F, G] at eq
    have b (a : unitInterval) : 0 ≤ ε * a ∧ ε * a ≤ ε :=
      ⟨mul_nonneg hε.le a.2.1, mul_le_of_le_one_right hε.le a.2.2⟩
    exact abs_le.mpr ⟨by linarith [(b t).1, (b (s t)).2],
      by linarith [(b t).2, (b (s t)).1]⟩

lemma arc_eval (x y : Circle) (t : unitInterval) :
    Circle.path x y t = Circle.exp (x.angleDiff y * t) * x := by
  rw [Circle.path_apply, Path.segment_apply, AffineMap.lineMap_apply]
  change Circle.exp ((t : ℝ) * (x.angleDiff y + _ - _) + _) = _
  rw [add_sub_cancel_right, mul_comm, Circle.exp_add, Circle.exp_arg]

lemma reverse_eval (x y : Circle) (t : unitInterval) :
    (Circle.path y x).symm t = Circle.exp (-(y.angleDiff x * t)) * x := by
  rw [Path.symm_apply, Function.comp_apply, arc_eval, unitInterval.coe_symm_eq]
  calc
    _ = Circle.exp (-(y.angleDiff x * t)) * (Circle.exp (y.angleDiff x) * y) := by
      rw [← mul_assoc, ← Circle.exp_add]
      congr 2
      ring
    _ = _ := by rw [Circle.exp_angleDiff_mul]

/-- The sum of the two travelled angles gives a continuous coordinate from
zero to one on the cut annulus, including the two collapsed chords. -/
lemma cut_arcs {x y : Circle} (hxy : x ≠ y)
    {s : unitInterval → unitInterval} (hs : Continuous s) (h0 : s 0 = 0) (h1 : s 1 = 1) :
    ∃ c : C(unitInterval, Annulus), ((c 0).2 : ℝ) = 0 ∧ ((c 1).2 : ℝ) = 1 ∧
      ∀ t, (c t).1 = (Circle.path y x).symm (s t) ∧
        (c t).1 * phase (c t).2 = Circle.path x y t := by
  let A (t : unitInterval) : ℝ := x.angleDiff y * t + y.angleDiff x * s t
  have hπ := Real.two_pi_pos
  have ha := Circle.angleDiff_nonneg x y
  have hb := Circle.angleDiff_nonneg y x
  have hab := Circle.angleDiff_add_angleDiff hxy
  have hA (t) : A t / (2 * Real.pi) ∈ unitInterval := by
    refine ⟨div_nonneg (add_nonneg (mul_nonneg ha t.2.1)
      (mul_nonneg hb (s t).2.1)) hπ.le, (div_le_one hπ).mpr ?_⟩
    exact (add_le_add (mul_le_of_le_one_right ha t.2.2)
      (mul_le_of_le_one_right hb (s t).2.2)).trans_eq hab
  let c : C(unitInterval, Annulus) :=
    ⟨fun t => ((Circle.path y x).symm (s t), ⟨_, hA t⟩),
      ((Circle.path y x).symm.continuous.comp hs).prodMk
        ((show Continuous (fun t => A t / (2 * Real.pi)) by unfold A; fun_prop).subtype_mk hA)⟩
  refine ⟨c, ?_, ?_, fun t => ⟨rfl, ?_⟩⟩
  · change A 0 / (2 * Real.pi) = 0
    simp [A, h0]
  · change A 1 / (2 * Real.pi) = 1
    simp [A, h1, hab]
  · change (Circle.path y x).symm (s t) * phase (A t / (2 * Real.pi)) = _
    rw [reverse_eval, arc_eval, phase, mul_div_cancel₀ _ hπ.ne', mul_right_comm,
      ← Circle.exp_add]
    congr 2
    unfold A
    ring

lemma synchronized_path (hγ : Function.Injective γ) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) (he : range γ = frontier K) {u : Plane} (hu : ‖u‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : C(unitInterval, Annulus), ((c 0).2 : ℝ) = 0 ∧ ((c 1).2 : ℝ) = 1 ∧
      ∀ t, |det u (γ (c t).1) - det u (γ ((c t).1 * phase (c t).2))| ≤ ε := by
  let H (z : Circle) := det u (γ z)
  have hH : Continuous H := continuous_det continuous_const γ.continuous
  have ex : ∃ x y, x ≠ y ∧ (∀ z, H x ≤ H z) ∧ ∀ z, H z ≤ H y := by
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hH.continuousOn
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hH.continuousOn
    rw [isMinOn_univ_iff] at hx
    rw [isMaxOn_univ_iff] at hy
    by_cases e : x = y
    · subst y
      exact ⟨x, -x, (Circle.neg_ne_self x).symm, hx, fun z => (hy z).trans (hx _)⟩
    exact ⟨x, y, e, hx, hy⟩
  obtain ⟨x, y, hxy, hx, hy⟩ := ex
  have mono (p : Path x y) (hp : Function.Injective p) :
      Monotone (fun t => H (p t)) := by
    refine arc_mono hv hi hu (γ.continuous.comp p.continuous) (hγ.comp hp) ?_ ?_ ?_
    · intro t
      rw [← he]
      exact mem_range_self _
    · intro t
      simp only [p.source]
      exact hx _
    · intro t
      simp only [p.target]
      exact hy _
  let p := Circle.path x y
  let q := (Circle.path y x).symm
  have hp : Function.Injective p := Circle.path_injective_of_ne hxy
  have hq : Function.Injective q :=
    (Circle.path_injective_of_ne hxy.symm).comp unitInterval.symm_bijective.1
  obtain ⟨s, hs, h0, h1, heq⟩ := synchronize (hH.comp p.continuous) (hH.comp q.continuous)
    (mono p hp) (mono q hq) (by simp only [Function.comp_apply, Path.source])
    (by simp only [Function.comp_apply, Path.target]) hε
  obtain ⟨c, hc0, hc1, hc⟩ := cut_arcs hxy hs h0 h1
  refine ⟨c, hc0, hc1, fun t => ?_⟩
  rw [(hc t).2, (hc t).1]
  exact heq t

noncomputable def width (K : Set Plane) (u : Plane) : ℝ :=
  sSup ((fun x => inner ℝ u x) '' K) - sInf ((fun x => inner ℝ u x) '' K)

lemma proj_bound (hc : IsCompact K) {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) (u : Plane) :
    |inner ℝ u x - inner ℝ u y| ≤ width K u := by
  have hf : Continuous (fun x => inner ℝ u x) := continuous_const.inner continuous_id
  have bound (z) (hz : z ∈ K) :=
    (le_csSup (hc.bddAbove_image hf.continuousOn) (mem_image_of_mem _ hz))
  have lower (z) (hz : z ∈ K) :=
    (csInf_le (hc.bddBelow_image hf.continuousOn) (mem_image_of_mem _ hz))
  rw [abs_sub_le_iff]
  exact ⟨sub_le_sub (bound _ hx) (lower _ hy), sub_le_sub (bound _ hy) (lower _ hx)⟩

lemma threshold_le_path (γ : C(Circle, Plane)) {c : C(unitInterval, Annulus)}
    (h0 : ((c 0).2 : ℝ) = 0) (h1 : ((c 1).2 : ℝ) = 1) {b : ℝ}
    (hb : ∀ t, liftedLength γ (c t) ≤ b) : annulusThreshold γ ≤ b := by
  unfold annulusThreshold
  refine le_trans (b := sSup (range fun t => liftedLength γ (c t))) ?_ ?_
  · refine csInf_le ?_ ⟨c, h0, h1, rfl⟩
    refine ⟨0, ?_⟩
    rintro v ⟨d, -, -, rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨t, rfl⟩
    exact dist_nonneg
  · refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact hb t

lemma threshold_le_width (hγ : Function.Injective γ) (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) (he : range γ = frontier K) {u : Plane} (hu : ‖u‖ = 1) :
    annulusThreshold γ ≤ width K u := by
  have hmem (x : Circle) : γ x ∈ K :=
    hc.isClosed.frontier_subset (he ▸ mem_range_self x)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, h0, h1, hh⟩ := synchronized_path hγ hv hi he hu hε
  refine threshold_le_path γ h0 h1 fun t => ?_
  exact (dist_bound u _ _ hu).trans
    (add_le_add (proj_bound hc (hmem _) (hmem _) u) (hh t))

theorem threshold_le_minWidth
    (hγ : Function.Injective γ) (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) (he : Set.range γ = frontier K) :
    annulusThreshold γ ≤ minWidth K := by
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : Plane)) (r := 1)).mpr zero_le_one
  unfold minWidth
  refine le_csInf ⟨_, mem_range_self (⟨u, hu⟩ : Metric.sphere (0 : Plane) 1)⟩ ?_
  rintro _ ⟨v, rfl⟩
  exact threshold_le_width hγ hc hv hi he (mem_sphere_zero_iff_norm.mp v.2)

open scoped Pointwise

lemma minWidth_le (hc : IsCompact K) (hn : K.Nonempty) {u : Plane} (hu : ‖u‖ = 1) :
    minWidth K ≤ width K u := by
  change sInf (range fun v : Metric.sphere (0 : Plane) 1 => width K v) ≤ width K u
  refine csInf_le ?_ (mem_range_self (⟨u, mem_sphere_zero_iff_norm.mpr hu⟩ :
    Metric.sphere (0 : Plane) 1))
  refine ⟨0, ?_⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨x, hx⟩ := hn
  exact (abs_nonneg _).trans (proj_bound hc hx hx v)

lemma unit_direction {x : Plane} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- A vector outside the open difference body has a separating functional.
Its unit direction would have width at most the length of that vector. -/
lemma short_diff (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    {d : Plane} (hd : ‖d‖ < minWidth K) : d ∈ interior K - interior K := by
  by_contra hn
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (hv.interior.sub hv.interior)
    isOpen_interior.sub_left hn
  let v : Plane := (InnerProductSpace.toDual ℝ Plane).symm f
  have hrep (x : Plane) : inner ℝ v x = f x := InnerProductSpace.toDual_symm_apply
  have hvn : v ≠ 0 := by
    obtain ⟨a, ha⟩ := hi
    have h := hf (a - a) (Set.mem_sub.mpr ⟨a, ha, a, ha, rfl⟩)
    intro e
    rw [← hrep, ← hrep, e, inner_zero_left, inner_zero_left] at h
    exact (lt_irrefl _ h)
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := unit_direction hvn
  have hsub : closure (interior K ×ˢ interior K) ⊆
      {p : Plane × Plane | inner ℝ u (p.1 - p.2) ≤ inner ℝ u d} := by
    refine closure_minimal ?_ (isClosed_le (continuous_const.inner
      (continuous_fst.sub continuous_snd)) continuous_const)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change inner ℝ (‖v‖⁻¹ • v) (x - y) ≤ inner ℝ (‖v‖⁻¹ • v) d
    rw [real_inner_smul_left, real_inner_smul_left, hrep, hrep]
    exact mul_le_mul_of_nonneg_left (hf _ (Set.mem_sub.mpr ⟨x, hx, y, hy, rfl⟩)).le
      (inv_nonneg.mpr (norm_nonneg v))
  rw [closure_prod_eq, hv.closure_interior_eq_closure_of_nonempty_interior hi,
      hc.isClosed.closure_eq] at hsub
  have hK : K.Nonempty := hi.mono interior_subset
  have hcont : Continuous (fun x => inner ℝ u x) := continuous_const.inner continuous_id
  obtain ⟨a, ha, ham⟩ := hc.exists_sSup_image_eq hK hcont.continuousOn
  obtain ⟨b, hb, hbm⟩ := hc.exists_sInf_image_eq hK hcont.continuousOn
  have hle : width K u ≤ inner ℝ u d := by
    unfold width
    rw [ham, hbm, ← inner_sub_right]
    exact hsub (show (a,b) ∈ K ×ˢ K from ⟨ha, hb⟩)
  have hbound := (le_abs_self _).trans (abs_real_inner_le_norm u d)
  rw [hu, one_mul] at hbound
  exact hd.not_ge ((minWidth_le hc hK hu).trans (hle.trans hbound))

def Moves (K : Set Plane) (x y z : Plane) : Prop :=
  x + z ∈ interior K ∧ y + z ∈ interior K

lemma short_moves (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    {x y : Plane} (h : dist x y < minWidth K) : ∃ z, Moves K x y z := by
  rw [dist_eq_norm] at h
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp (short_diff hc hv hi h)
  refine ⟨a - x, ?_, ?_⟩
  · rwa [add_sub_cancel]
  · rwa [sub_eq_sub_iff_sub_eq_sub.mp hab, add_sub_cancel]

lemma inward (hv : Convex ℝ K) (hi : (interior K).Nonempty) {x y : Plane}
    (hx : x ∈ frontier K) (hy : y ∈ frontier K) {a : ℝ}
    (ha : x + a • (x - y) ∈ interior K) : a < 0 := by
  obtain ⟨f, hf, hs⟩ := support hv hi hx
  have h := hf _ ha
  rw [map_add, map_smul, map_sub, smul_eq_mul, add_lt_iff_neg_left] at h
  exact neg_of_mul_neg_left h (sub_nonneg.mpr (hs _ hy))

lemma moves_det_ne (hv : Convex ℝ K) (hi : (interior K).Nonempty) {x y z : Plane}
    (hx : x ∈ frontier K) (hy : y ∈ frontier K) (hne : x ≠ y)
    (hz : Moves K x y z) : det (x - y) z ≠ 0 := by
  intro he
  have hzero : det (‖x - y‖⁻¹ • (x - y)) z = 0 := by
    change ‖x - y‖⁻¹ * (x - y) 0 * z 1 - ‖x - y‖⁻¹ * (x - y) 1 * z 0 = 0
    unfold det at he
    rw [mul_assoc, mul_assoc, ← mul_sub, he, mul_zero]
  have eq := det_zero (unit_direction (sub_ne_zero.mpr hne)) hzero
  rw [smul_smul] at eq
  let a := inner ℝ (‖x - y‖⁻¹ • (x - y)) z * ‖x - y‖⁻¹
  change z = a • (x - y) at eq
  have ha : a < 0 := inward hv hi hx hy (by rw [← eq]; exact hz.1)
  have hb : -a < 0 := inward hv hi hy hx (by
    rw [← neg_sub x y, neg_smul_neg, ← eq]
    exact hz.2)
  linarith

lemma moves_convex (hv : Convex ℝ K) (x y : Plane) :
    Convex ℝ {z | Moves K x y z} := by
  have h (p : Plane) : Convex ℝ {z | p + z ∈ interior K} := by
    intro v hv' w hw a b ha hb he
    have hm := hv.interior (show p + v ∈ interior K from hv')
      (show p + w ∈ interior K from hw) ha hb he
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, he, one_smul] at hm
    exact hm
  exact (h x).inter (h y)

def left (K : Set Plane) : Set (Plane × Plane) :=
  {p | ∃ z, Moves K p.1 p.2 z ∧ 0 < det (p.1 - p.2) z}

lemma left_open (K : Set Plane) : IsOpen (left K) := by
  unfold left
  rw [ofPred_exists]
  apply isOpen_iUnion
  intro z
  have h₁ := isOpen_interior (s := K) |>.preimage
    (show Continuous (fun p : Plane × Plane => p.1 + z) by fun_prop)
  have h₂ := isOpen_interior (s := K) |>.preimage
    (show Continuous (fun p : Plane × Plane => p.2 + z) by fun_prop)
  exact (h₁.inter h₂).inter (isOpen_lt continuous_const
    (continuous_det (continuous_fst.sub continuous_snd) continuous_const))

lemma det_swap (x y z : Plane) : det (y - x) z = -det (x - y) z := by
  rw [← neg_sub x y]
  change -(x - y) 0 * z 1 - -(x - y) 1 * z 0 = _
  unfold det
  ring

lemma moves_left_or_right (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    {x y : Plane} (hx : x ∈ frontier K) (hy : y ∈ frontier K) (hne : x ≠ y)
    (hd : dist x y < minWidth K) : (x,y) ∈ left K ∨ (y,x) ∈ left K := by
  obtain ⟨z, hz⟩ := short_moves hc hv hi hd
  rcases (moves_det_ne hv hi hx hy hne hz).lt_or_gt with h | h
  · exact Or.inr ⟨z, ⟨hz.2, hz.1⟩, (neg_pos.mpr h).trans_eq (det_swap x y z).symm⟩
  exact Or.inl ⟨z, hz, h⟩

lemma left_asymm (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    {x y : Plane} (hx : x ∈ frontier K) (hy : y ∈ frontier K) (hne : x ≠ y)
    (h : (x,y) ∈ left K) (h' : (y,x) ∈ left K) : False := by
  obtain ⟨a, ha, ha'⟩ := h
  obtain ⟨b, hb, hb'⟩ := h'
  change 0 < det (y - x) b at hb'
  rw [det_swap, neg_pos] at hb'
  have hcont : Continuous (det (x - y)) := continuous_det continuous_const continuous_id
  obtain ⟨z, hz, he⟩ := (moves_convex hv x y).isPreconnected.intermediate_value
    (show Moves K x y b from ⟨hb.2, hb.1⟩) ha hcont.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hb'.le, le_of_lt ha'⟩)
  exact moves_det_ne hv hi hx hy hne hz he

/-- The determinant sign of an inward translation is locally constant on
short nonzero boundary chords and changes when the endpoints are swapped. -/
lemma no_flip (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    {S : Set (Plane × Plane)} (hs : IsPreconnected S)
    (hb : ∀ p ∈ S, p.1 ∈ frontier K ∧ p.2 ∈ frontier K ∧ p.1 ≠ p.2 ∧
      dist p.1 p.2 < minWidth K)
    {p : Plane × Plane} (hp : p ∈ S) (hp' : p.swap ∈ S) : False := by
  have hcover : S ⊆ left K ∪ Prod.swap ⁻¹' left K := by
    intro q hq
    obtain ⟨hx, hy, hn, hd⟩ := hb q hq
    exact moves_left_or_right hc hv hi hx hy hn hd
  have hboth : (S ∩ left K).Nonempty ∧ (S ∩ Prod.swap ⁻¹' left K).Nonempty := by
    rcases hcover hp with h | h
    · exact ⟨⟨p, hp, h⟩, ⟨p.swap, hp', by rwa [mem_preimage, Prod.swap_swap]⟩⟩
    exact ⟨⟨p.swap, hp', h⟩, ⟨p, hp, h⟩⟩
  obtain ⟨q, hq, hq₁, hq₂⟩ := hs _ _ (left_open K) ((left_open K).preimage continuous_swap)
    hcover hboth.1 hboth.2
  obtain ⟨hx, hy, hn, -⟩ := hb q hq
  exact left_asymm hv hi hx hy hn hq₁ hq₂

noncomputable def pair (γ : C(Circle, Plane)) (x : Circle) (t : ℝ) : Plane × Plane :=
  (γ x, γ (x * phase t))

lemma continuous_pair {X : Type*} [TopologicalSpace X] {f : X → Circle} {g : X → ℝ}
    (γ : C(Circle, Plane)) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => pair γ (f x) (g x)) :=
  (γ.continuous.comp hf).prodMk (γ.continuous.comp
    (hf.mul (Circle.exp.continuous.comp (continuous_const.mul hg))))

lemma pair_ne (hγ : Function.Injective γ) (x : Circle) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (pair γ x t).1 ≠ (pair γ x t).2 := by
  intro he
  have hp : Circle.exp (2 * Real.pi * t) = Circle.exp 0 := by
    rw [Circle.exp_zero]
    exact mul_eq_left.mp (hγ he.symm)
  have hπ := Real.two_pi_pos
  exact (mul_pos hπ ht.1).ne' (Circle.exp_injOn_Ico
    (show 2 * Real.pi - 0 ≤ 2 * Real.pi by simp)
    ⟨(mul_pos hπ ht.1).le, mul_lt_of_lt_one_right hπ ht.2⟩ ⟨le_rfl, hπ⟩ hp)

lemma pair_swap (γ : C(Circle, Plane)) (x : Circle) (t : ℝ) :
    (pair γ x (1 - t)).swap = pair γ (x * phase (1 - t)) t := by
  have h : phase (1 - t) * phase t = 1 := by
    rw [phase, phase, ← Circle.exp_add, ← mul_add, sub_add_cancel, mul_one, Circle.exp_two_pi]
  simp only [pair, Prod.swap_prod_mk, mul_assoc, h, mul_one]

lemma nearby_short {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : ℝ × X → ℝ} (hf : Continuous f) {w : ℝ} (h : ∀ x, f (0,x) < w) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, f (δ,x) < w := by
  have hs : ({0} : Set ℝ) ×ˢ (univ : Set X) ⊆ {z | f z < w} := by
    rintro ⟨a, x⟩ ⟨ha, -⟩
    change a = 0 at ha
    subst a
    exact h x
  obtain ⟨u, v, hu, -, hu0, hv, hd⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (isOpen_lt hf continuous_const) hs
  have hm : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ u :=
    (hu.eventually_mem (hu0 (mem_singleton _))).filter_mono nhdsWithin_le_nhds
  exact hm.mono fun δ hδ x => hd (show (δ,x) ∈ u ×ˢ v from ⟨hδ, hv (mem_univ x)⟩)

/-- Push the angular coordinate into the interval from δ to 1 − δ. Compactness
keeps all chords short. Adding the circle at δ connects the last chord to
its reverse without passing through a zero chord. -/
lemma no_short_path (hγ : Function.Injective γ) (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) (he : range γ = frontier K)
    {c : C(unitInterval, Annulus)} (h0 : ((c 0).2 : ℝ) = 0) (h1 : ((c 1).2 : ℝ) = 1)
    (hshort : ∀ t, liftedLength γ (c t) < minWidth K) : False := by
  let r (δ : ℝ) (t : unitInterval) : ℝ := δ + (1 - 2 * δ) * (c t).2
  let d (p : ℝ × unitInterval) := pair γ (c p.2).1 (r p.1 p.2)
  let e (p : ℝ × Circle) := pair γ p.2 p.1
  have hd : Continuous d := by
    unfold d r
    apply continuous_pair <;> fun_prop
  have he' : Continuous e := continuous_pair γ continuous_snd continuous_fst
  have hd0 : ∀ t, dist (d (0,t)).1 (d (0,t)).2 < minWidth K := by
    intro t
    simpa only [d, r, mul_zero, sub_zero, one_mul, zero_add, pair, liftedLength] using hshort t
  have he0 : ∀ x, dist (e (0,x)).1 (e (0,x)).2 < minWidth K := by
    intro x
    have hp : 0 < minWidth K := dist_nonneg.trans_lt (hd0 0)
    simpa [e, pair, phase] using hp
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) (1/2) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨δ, hδ, hD, hE⟩ := (hsmall.and
    ((nearby_short (hd.fst.dist hd.snd) hd0).and (nearby_short (he'.fst.dist he'.snd) he0))).exists
  let D (t : unitInterval) := d (δ,t)
  let E (x : Circle) := e (δ,x)
  have hD0 : D 0 ∈ range E := by
    refine ⟨(c 0).1, ?_⟩
    simp only [D, E, d, e, r, h0, mul_zero, add_zero]
  have hD1 : (D 1).swap ∈ range E := by
    refine ⟨(c 1).1 * phase (1 - δ), ?_⟩
    have eq : r δ 1 = 1 - δ := by unfold r; rw [h1]; ring
    simp only [D, E, d, e, eq, pair_swap]
  have hS : IsPreconnected (range D ∪ range E) :=
    (isPreconnected_range (show Continuous D from
        hd.comp (continuous_const.prodMk continuous_id))).union (D 0)
      (mem_range_self _) hD0 (isPreconnected_range (show Continuous E from
        he'.comp (continuous_const.prodMk continuous_id)))
  have hr (t : unitInterval) : r δ t ∈ Ioo (0 : ℝ) 1 := by
    have hpos : 0 ≤ 1 - 2 * δ := by linarith [hδ.2]
    unfold r
    exact ⟨add_pos_of_pos_of_nonneg hδ.1 (mul_nonneg hpos (c t).2.2.1),
      by linarith [mul_le_of_le_one_right hpos (c t).2.2.2, hδ.1]⟩
  have hfront (x : Circle) : γ x ∈ frontier K := he ▸ mem_range_self x
  refine no_flip hc hv hi hS ?_ (mem_union_left _ (mem_range_self 1))
    (mem_union_right _ hD1)
  rintro _ (⟨t, rfl⟩ | ⟨x, rfl⟩)
  · exact ⟨hfront _, hfront _, pair_ne hγ _ (hr t), hD t⟩
  · exact ⟨hfront _, hfront _, pair_ne hγ _ (show δ ∈ Ioo (0 : ℝ) 1 from
      ⟨hδ.1, by linarith [hδ.2]⟩), hE x⟩

theorem minWidth_le_threshold
    (hγ : Function.Injective γ) (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) (he : Set.range γ = frontier K) :
    minWidth K ≤ annulusThreshold γ := by
  let c₀ : C(unitInterval, Annulus) :=
    ⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩
  unfold annulusThreshold
  refine le_csInf ⟨_, c₀, rfl, rfl, rfl⟩ ?_
  rintro _ ⟨c, h0, h1, rfl⟩
  by_contra! h
  have hp := continuous_pair γ c.continuous.fst
    (continuous_subtype_val.comp c.continuous.snd)
  have hc' : Continuous (fun t => liftedLength γ (c t)) := hp.fst.dist hp.snd
  apply no_short_path hγ hc hv hi he h0 h1
  intro t
  exact (le_csSup (isCompact_range hc').bddAbove (mem_range_self t)).trans_lt h

end Slices

theorem threshold_width {γ : C(Circle, Plane)} {K : Set Plane} (hγ : Function.Injective γ)
    (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (he : Set.range γ = frontier K) : annulusThreshold γ = minWidth K :=
  le_antisymm (Slices.threshold_le_minWidth hγ hc hv hi he)
    (Slices.minWidth_le_threshold hγ hc hv hi he)

end Chord

open OMA.S_mo_357508
open Topology Set
open scoped ContDiff

namespace Chord
namespace Smooth

theorem regular_chart {F : ℝ × ℝ → ℝ} {a : ℝ × ℝ}
    (hF : ContDiff ℝ ∞ F) (hne : fderiv ℝ F a ≠ 0) :
    ∃ d : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), a ∈ d.source ∧
      ∀ y, (d y).1 = F y := by
  let L := fderiv ℝ F a
  have eval (x y : ℝ) : L (x, y) = x * L (1, 0) + y * L (0, 1) := by
    calc
      L (x, y) = L (x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ)) := by
        simp [Prod.smul_mk, Prod.mk_add_mk]
      _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hcoord : ∃ g : ℝ × ℝ →L[ℝ] ℝ, Function.Injective (L.prod g) := by
    by_cases h : L (1, 0) = 0
    · have h' : L (0, 1) ≠ 0 := by
        intro he
        apply hne
        change L = 0
        apply ContinuousLinearMap.ext
        rintro ⟨x, y⟩
        simp [eval x y, h, he]
      refine ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, ?_⟩
      rintro ⟨x, y⟩ ⟨u, v⟩ hxy
      change (L (x, y), x) = (L (u, v), u) at hxy
      rw [eval x y, eval u v] at hxy
      obtain ⟨hL, rfl⟩ := Prod.mk.inj hxy
      exact Prod.ext rfl (mul_right_cancel₀ h' (add_left_cancel hL))
    · refine ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, ?_⟩
      rintro ⟨x, y⟩ ⟨u, v⟩ hxy
      change (L (x, y), y) = (L (u, v), v) at hxy
      rw [eval x y, eval u v] at hxy
      obtain ⟨hL, rfl⟩ := Prod.mk.inj hxy
      exact Prod.ext (mul_right_cancel₀ h (add_right_cancel hL)) rfl
  obtain ⟨g, hg⟩ := hcoord
  let A := (LinearEquiv.ofInjectiveEndo (L.prod g).toLinearMap hg).toContinuousLinearEquiv
  let G := fun x => (F x, g x)
  have hG : ContDiffAt ℝ ∞ G a := (hF.prodMk g.contDiff).contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  have hd : HasFDerivAt G (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) a :=
    (hF.differentiable hn a).hasFDerivAt.prodMk g.hasFDerivAt
  exact ⟨hG.toOpenPartialHomeomorph G hd hn, hG.mem_toOpenPartialHomeomorph_source hd hn,
    fun _ => rfl⟩

noncomputable def intervalChart : OpenPartialHomeomorph unitInterval ℝ where
  toFun := Subtype.val
  invFun := projIcc 0 1 zero_le_one
  source := Subtype.val ⁻¹' Ioo 0 1
  target := Ioo 0 1
  map_source' _ hx := hx
  map_target' x hx := by
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hx)]
    exact hx
  left_inv' x _ := projIcc_val _ x
  right_inv' x hx := by rw [projIcc_of_mem _ (Ioo_subset_Icc_self hx)]
  open_source := isOpen_Ioo.preimage continuous_subtype_val
  open_target := isOpen_Ioo
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := continuous_projIcc.continuousOn

end Smooth

theorem smooth_chart {γ : C(Circle, Plane)} {r : ℝ}
    (hs : ContDiff ℝ ∞ (fun t : ℝ => γ (phase t))) (hr : IsRegularLength γ r)
    (p : Annulus) (hp : liftedLength γ p = r) :
    ∃ e : OpenPartialHomeomorph Annulus (ℝ × ℝ), p ∈ e.source ∧
      ∀ x ∈ e.source, (e x).1 = liftedLength γ x ^ 2 := by
  let F := fun q : ℝ × ℝ => dist (γ (phase q.1)) (γ (phase (q.1 + q.2))) ^ 2
  have hF : ContDiff ℝ ∞ F := by
    simp only [F, dist_eq_norm]
    exact ((hs.comp contDiff_fst).sub (hs.comp (contDiff_fst.add contDiff_snd))).norm_sq ℝ
  have ht : (p.2 : ℝ) ∈ Ioo 0 1 := by
    have hpos : 0 < liftedLength γ p := hp.symm ▸ hr.1
    refine ⟨lt_of_le_of_ne p.2.property.1 ?_, lt_of_le_of_ne p.2.property.2 ?_⟩
    · intro h
      simp [liftedLength, h.symm, phase] at hpos
    · intro h
      simp [liftedLength, h, phase] at hpos
  have hchart : ∃ e : OpenPartialHomeomorph Annulus (ℝ × ℝ), p ∈ e.source ∧
      ∀ x ∈ e.source, F (e x) = liftedLength γ x ^ 2 := by
    let scale := Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne'
    have hloc : IsLocalHomeomorph phase :=
      isLocalHomeomorph_circleExp.comp scale.isLocalHomeomorph
    have hsurj : Function.Surjective phase := Circle.exp_surjective.comp scale.surjective
    obtain ⟨s, hs⟩ := hsurj p.1
    obtain ⟨u, hu, hu_eq⟩ := hloc s
    have hu' : p.1 ∈ u.target := by
      rw [← hs, hu_eq]
      exact u.map_source hu
    refine ⟨u.symm.prod Smooth.intervalChart, ⟨hu', ht⟩, fun x hx => ?_⟩
    have hphase : phase (u.symm x.1) = x.1 := by
      rw [hu_eq]
      exact u.right_inv hx.1
    have hadd (a b : ℝ) : phase (a + b) = phase a * phase b := by
      rw [phase, mul_add, Circle.exp_add]
      rfl
    change F (u.symm x.1, (x.2 : ℝ)) = _
    simp only [F, hadd, hphase, liftedLength]
  obtain ⟨e, he, hcoord⟩ := hchart
  have hne : fderiv ℝ F (e p) ≠ 0 := hr.2 _ ((hcoord p he).trans (congrArg (· ^ 2) hp))
  obtain ⟨d, hd, hdF⟩ := Smooth.regular_chart hF hne
  refine ⟨e.trans d, ⟨he, hd⟩, fun x hx => ?_⟩
  exact (hdF (e x)).trans (hcoord x hx.1)

end Chord

open OMA.S_mo_357508
namespace Chord
open Topology Set
namespace Short

/-- The line through the first endpoint perpendicular to the chord meets the interior. -/
def Cuts (K : Set Plane) (x y : Plane) : Prop :=
  ∃ c ∈ interior K, inner ℝ (y - x) (c - x) = 0

theorem support_of_not_cuts {K : Set Plane} {x y : Plane} (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) (hy : y ∈ closure K) (hne : y ≠ x)
    (hn : ¬ Cuts K x y) (z : Plane) (hz : z ∈ K) :
    inner ℝ (y - x) x ≤ inner ℝ (y - x) z := by
  let f := fun a : Plane => inner ℝ (y - x) (a - x)
  have hf : Continuous f := by unfold f; fun_prop
  have hd := hv.closure_interior_eq_closure_of_nonempty_interior hi
  have hfy : 0 < f y := real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
  have hcy : y ∈ closure (interior K) := hd.symm ▸ hy
  obtain ⟨b, hb, hbi⟩ := mem_closure_iff.mp hcy _ (isOpen_lt continuous_const hf) hfy
  by_contra! h
  have hfz : f z < 0 := by unfold f; rw [inner_sub_right]; exact sub_neg.mpr h
  have hcz : z ∈ closure (interior K) := hd.symm ▸ subset_closure hz
  obtain ⟨a, ha, hai⟩ := mem_closure_iff.mp hcz _ (isOpen_lt hf continuous_const) hfz
  exact hn (hv.interior.isPreconnected.intermediate_value hai hbi hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨le_of_lt ha, le_of_lt hb⟩))

theorem cuts_or_cuts {K : Set Plane} {x y : Plane} (hc : IsCompact K)
    (hv : Convex ℝ K) (hi : (interior K).Nonempty) (hx : x ∈ frontier K)
    (hy : y ∈ frontier K) (hr : 0 < dist x y) (hw : dist x y < minWidth K) :
    Cuts K x y ∨ Cuts K y x := by
  have hne := dist_pos.mp hr
  rw [dist_comm, dist_eq_norm] at hr hw
  by_contra! hn
  let v := ‖y - x‖⁻¹ • (y - x)
  have hv₁ : v ∈ Metric.sphere (0 : Plane) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  let f := fun z : Plane => inner ℝ v z
  have hK : K.Nonempty := hi.mono interior_subset
  have hwidth : minWidth K ≤ sSup (f '' K) - sInf (f '' K) := by
    unfold minWidth
    refine csInf_le ?_ (mem_range_self (⟨v, hv₁⟩ : Metric.sphere (0 : Plane) 1))
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hcomp := hc.image (show Continuous fun z : Plane => inner ℝ (u : Plane) z by fun_prop)
    exact sub_nonneg.mpr (csInf_le_csSup (hK.image _) hcomp.bddBelow hcomp.bddAbove)
  have hlo : f x ≤ sInf (f '' K) := by
    apply le_csInf (hK.image _)
    rintro _ ⟨z, hz, rfl⟩
    simp only [f, v, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left
      (support_of_not_cuts hv hi hy.1 hne.symm hn.1 z hz) (inv_pos.mpr hr).le
  have hhi : sSup (f '' K) ≤ f y := by
    apply csSup_le (hK.image _)
    rintro _ ⟨z, hz, rfl⟩
    have h := support_of_not_cuts hv hi hx.1 hne hn.2 z hz
    rw [← neg_sub y x, inner_neg_left, inner_neg_left, neg_le_neg_iff] at h
    simp only [f, v, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left h (inv_pos.mpr hr).le
  apply hw.not_ge
  refine hwidth.trans ((sub_le_sub hhi hlo).trans ?_)
  unfold f v
  rw [← inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
    ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

theorem frontier_eq_of_orthogonal {K : Set Plane} (hv : Convex ℝ K)
    {a b c d : Plane} (ha : a ∈ frontier K) (hb : b ∈ frontier K) (hc : c ∈ interior K)
    (hd : d ≠ 0) (ha' : inner ℝ d (c - a) = 0) (hb' : inner ℝ d (c - b) = 0)
    (hp : 0 < inner ℝ (c - a) (c - b)) : a = b := by
  wlog hle : ‖c - a‖ ≤ ‖c - b‖ generalizing a b
  · exact (this hb ha hb' ha' (by rwa [real_inner_comm]) (le_of_not_ge hle)).symm
  let : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp [Plane]⟩
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr (fun h => hb.2 (h ▸ hc))
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hd hcb ha' hb')
  rw [← ht, real_inner_smul_left] at hp
  have ht0 := pos_of_mul_pos_left hp real_inner_self_nonneg
  rw [← ht, norm_smul, Real.norm_of_nonneg ht0.le,
    mul_le_iff_le_one_left (norm_pos_iff.mpr hcb)] at hle
  rcases hle.eq_or_lt with rfl | ht1
  · rw [one_smul] at ht
    exact (sub_right_injective ht).symm
  · have h := hv.combo_closure_interior_mem_interior hb.1 hc ht0.le (sub_pos.mpr ht1)
      (by ring : t + (1 - t) = 1)
    have heq : t • b + (1 - t) • c = a := by
      calc
        _ = c - t • (c - b) := by module
        _ = a := by rw [ht, sub_sub_cancel]
    exact (ha.2 (heq ▸ h)).elim

/-- Project an interior point onto the varying perpendicular bisector. -/
theorem nearby_eq {K : Set Plane} {x y : Plane} (hv : Convex ℝ K)
    (hx : x ∈ frontier K) (hne : y ≠ x) (hcut : Cuts K x y) :
    ∀ᶠ q in 𝓝 (x, x, y), q.1 ∈ frontier K → q.2.1 ∈ frontier K →
      dist q.1 q.2.2 ^ 2 = dist q.2.1 q.2.2 ^ 2 → q.1 = q.2.1 := by
  obtain ⟨c, hc, hcx⟩ := hcut
  let d := fun q : Plane × Plane × Plane => (q.2.2 - q.1) + (q.2.2 - q.2.1)
  let m := fun q => c - (inner ℝ (d q) (c - q.1) / inner ℝ (d q) (d q)) • d q
  have hd : Continuous d := by unfold d; fun_prop
  have hd₀ : d (x, x, y) ≠ 0 := by
    change y - x + (y - x) ≠ 0
    rw [← two_smul ℝ]
    exact smul_ne_zero two_ne_zero (sub_ne_zero.mpr hne)
  have hm₀ : m (x, x, y) = c := by simp [m, d, inner_add_left, hcx]
  have hm : ContinuousAt m (x, x, y) := by
    have hden : inner ℝ (d (x, x, y)) (d (x, x, y)) ≠ 0 := inner_self_ne_zero.mpr hd₀
    unfold m
    fun_prop (disch := exact hden)
  have hmi : ∀ᶠ q in 𝓝 (x, x, y), m q ∈ interior K :=
    hm.preimage_mem_nhds (isOpen_interior.mem_nhds (hm₀.symm ▸ hc))
  have hpos : ∀ᶠ q in 𝓝 (x, x, y), 0 < inner ℝ (m q - q.1) (m q - q.2.1) := by
    apply ContinuousAt.eventually_lt continuousAt_const (by fun_prop)
    rw [hm₀]
    exact real_inner_self_pos.mpr (sub_ne_zero.mpr (fun h : c = x => hx.2 (h ▸ hc)))
  filter_upwards [hd.continuousAt.eventually_ne hd₀, hmi, hpos] with q hdq hmq hp
  intro ha hb heq
  have ha' : inner ℝ (d q) (m q - q.1) = 0 := by
    unfold m
    rw [sub_right_comm, inner_sub_right, real_inner_smul_right,
      div_mul_cancel₀ _ (inner_self_ne_zero.mpr hdq), sub_self]
  refine frontier_eq_of_orthogonal hv ha hb hmq hdq ha' ?_ hp
  have hperp : inner ℝ (d q) (q.1 - q.2.1) = 0 := by
    rw [dist_comm, dist_comm q.2.1, dist_eq_norm, dist_eq_norm] at heq
    rw [show q.1 - q.2.1 = (q.2.2 - q.2.1) - (q.2.2 - q.1) by abel]
    unfold d
    rw [inner_sub_right, inner_add_left, inner_add_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (q.2.2 - q.1) (q.2.2 - q.2.1), heq]
    ring
  rw [← sub_add_sub_cancel (m q) q.1 q.2.1, inner_add_right, ha', hperp, zero_add]

/-- An injective triangular map on an open set is open there. -/
theorem triangular_open {F : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hF : Continuous F) (hs : IsOpen s) (hi : InjOn (fun p => (F p, p.2)) s) :
    IsOpen ((fun p => (F p, p.2)) '' s) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hs.mem_nhds hxy)
  obtain ⟨a, b, hx, hnh, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hU
  obtain ⟨hax, hxb⟩ := Icc_mem_nhds_iff.mp hnh
  have hab := (hax.trans hxb).le
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hcont (z : ℝ) : ContinuousOn (fun t => F (t, z)) (Icc a b) := by fun_prop
  have hinj : InjOn (fun t => F (t, y)) (Icc a b) := by
    intro i hi' j hj' he
    have hmem (t : ℝ) (ht : t ∈ Icc a b) : (t, y) ∈ s :=
      hUV ⟨hsub ht, mem_of_mem_nhds hV⟩
    exact congrArg Prod.fst (hi (hmem i hi') (hmem j hj') (Prod.ext he rfl))
  have hbr : ∃ l ∈ Icc a b, ∃ u ∈ Icc a b, F (l, y) < F (x, y) ∧ F (x, y) < F (u, y) := by
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hab (hcont y) hinj with h | h
    · exact ⟨a, ha, b, hb, h ha hx hax, h hx hb hxb⟩
    · exact ⟨b, hb, a, ha, h hx hb hxb, h ha hx hax⟩
  obtain ⟨l, hl, u, hu, hlx, hxu⟩ := hbr
  have hlo : ∀ᶠ q in 𝓝 (F (x, y), y), F (l, q.2) < q.1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_fst hlx
  have hhi : ∀ᶠ q in 𝓝 (F (x, y), y), q.1 < F (u, q.2) :=
    ContinuousAt.eventually_lt continuousAt_fst (by fun_prop) hxu
  have hv : ∀ᶠ q in 𝓝 (F (x, y), y), q.2 ∈ V := continuousAt_snd.preimage_mem_nhds hV
  filter_upwards [hlo, hhi, hv] with q h₁ h₂ hq
  obtain ⟨t, ht, he⟩ := isPreconnected_Icc.intermediate_value hl hu (hcont q.2)
    (show q.1 ∈ Icc (F (l, q.2)) (F (u, q.2)) from ⟨h₁.le, h₂.le⟩)
  exact ⟨(t, q.2), hUV ⟨hsub ht, hq⟩, Prod.ext he rfl⟩

theorem triangular_chart {F : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hF : Continuous F) (hs : s ∈ 𝓝 p) (hi : InjOn (fun q => (F q, q.2)) s) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), p ∈ e.source ∧
      ∀ q, (e q).1 = F q := by
  let f := fun q => (F q, q.2)
  have hif : InjOn f (interior s) := hi.mono interior_subset
  have ho : IsOpenMap ((interior s).domRestrict f) := by
    intro t ht
    change IsOpen ((f ∘ Subtype.val) '' t)
    rw [image_comp]
    refine triangular_open hF (isOpen_interior.isOpenMap_subtype_val t ht) (hif.mono ?_)
    rintro _ ⟨a, _, rfl⟩
    exact a.property
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hif.toPartialEquiv f _)
    (hF.prodMk continuous_snd).continuousOn ho isOpen_interior,
    mem_interior_iff_mem_nhds.mpr hs, fun _ => rfl⟩

theorem pair_chart {γ : C(Circle, Plane)} {K : Set Plane} {a b : Circle}
    (hγ : Function.Injective γ) (hv : Convex ℝ K) (he : range γ = frontier K)
    (hne : γ b ≠ γ a) (hcut : Cuts K (γ a) (γ b)) :
    ∃ e : OpenPartialHomeomorph (Circle × Circle) (ℝ × ℝ), (a, b) ∈ e.source ∧
      ∀ q ∈ e.source, (e q).1 = dist (γ q.1) (γ q.2) ^ 2 := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective a
  obtain ⟨t, rfl⟩ := Circle.exp_surjective b
  obtain ⟨A, hA, hAe⟩ := isLocalHomeomorph_circleExp s
  obtain ⟨B, hB, hBe⟩ := isLocalHomeomorph_circleExp t
  let g := fun z => γ (Circle.exp z)
  let F := fun q : ℝ × ℝ => dist (g q.1) (g q.2) ^ 2
  have hg : Continuous g := γ.continuous.comp Circle.exp.continuous
  have hgK (z) : g z ∈ frontier K := he ▸ mem_range_self (Circle.exp z)
  have htr : Continuous (fun q : ℝ × ℝ × ℝ => (g q.1, g q.2.1, g q.2.2)) := by fun_prop
  have hloc : ∀ᶠ q in 𝓝 (s, s, t), F (q.1, q.2.2) = F (q.2.1, q.2.2) → g q.1 = g q.2.1 := by
    have h := htr.continuousAt (x := (s, s, t)) |>.tendsto.eventually
      (nearby_eq hv (hgK s) hne hcut)
    exact h.mono fun q hq => hq (hgK _) (hgK _)
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hloc
  obtain ⟨V, hV, T, hT, hVT⟩ := mem_nhds_prod_iff.mp hW
  let S := (A.source ∩ (U ∩ V)) ×ˢ T
  have hS : S ∈ 𝓝 (s, t) :=
    prod_mem_nhds (Filter.inter_mem (A.open_source.mem_nhds hA) (Filter.inter_mem hU hV)) hT
  have hi : InjOn (fun q => (F q, q.2)) S := by
    rintro ⟨i, z⟩ hi ⟨j, w⟩ hj heq
    obtain rfl : z = w := congrArg Prod.snd heq
    have hgj : g i = g j :=
      hUW (show (i, j, z) ∈ U ×ˢ W from ⟨hi.1.2.1, hVT ⟨hj.1.2.2, hi.2⟩⟩)
        (congrArg Prod.fst heq)
    have heij : Circle.exp i = Circle.exp j := hγ hgj
    rw [hAe] at heij
    exact Prod.ext (A.injOn hi.1.1 hj.1.1 heij) rfl
  obtain ⟨e, hpe, heq⟩ := triangular_chart (F := F) (by unfold F; fun_prop) hS hi
  let P := A.prod B
  have hP : (s, t) ∈ P.source := ⟨hA, hB⟩
  have hPq (q : ℝ × ℝ) : P q = (Circle.exp q.1, Circle.exp q.2) :=
    Prod.ext (congrFun hAe.symm _) (congrFun hBe.symm _)
  refine ⟨P.symm.trans e, ?_, ?_⟩
  · rw [← hPq (s, t)]
    exact ⟨P.map_source hP, show P.symm (P (s, t)) ∈ e.source by rwa [P.left_inv hP]⟩
  · intro q hq
    rw [OpenPartialHomeomorph.trans_apply, heq]
    have h := (hPq (P.symm q)).symm.trans (P.right_inv hq.1)
    unfold F g
    rw [show Circle.exp (P.symm q).1 = q.1 from congrArg Prod.fst h,
      show Circle.exp (P.symm q).2 = q.2 from congrArg Prod.snd h]

theorem endpoints_chart (p : Annulus) (h : phase (p.2 : ℝ) ≠ 1) :
    ∃ e : OpenPartialHomeomorph Annulus (Circle × Circle), p ∈ e.source ∧
      ∀ q, e q = (q.1, q.1 * phase (q.2 : ℝ)) := by
  let f : unitInterval → ℝ := Subtype.val
  let U := f ⁻¹' Ioo 0 1
  have hp : p.2 ∈ U := by
    refine ⟨p.2.property.1.lt_of_ne ?_, p.2.property.2.lt_of_ne ?_⟩
    · intro h₀
      exact h (by rw [← h₀]; simp [phase])
    · intro h₁
      exact h (by rw [h₁]; simp [phase])
  have ho : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  have hf : IsOpenEmbedding (U.domRestrict f) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    have he : range (U.domRestrict f) = Ioo 0 1 := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        exact a.property
      · intro hx
        exact ⟨⟨⟨x, Ioo_subset_Icc_self hx⟩, hx⟩, rfl⟩
    rw [he]
    exact isOpen_Ioo
  let L := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (Subtype.val_injective.injOn.toPartialEquiv f U)
    continuous_subtype_val.continuousOn hf.isOpenMap ho
  have hph : IsLocalHomeomorph phase :=
    isLocalHomeomorph_circleExp.comp
      (Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne').isLocalHomeomorph
  obtain ⟨E, hE, he⟩ := hph (p.2 : ℝ)
  let P := (OpenPartialHomeomorph.refl Circle).prod (L.trans E)
  refine ⟨P.transHomeomorph (Homeomorph.shearMulRight Circle), ⟨trivial, hp, hE⟩, ?_⟩
  intro q
  rw [he]
  rfl

end Short

open Short

theorem convex_chart {γ : C(Circle, Plane)} {r : ℝ} {K : Set Plane}
    (hγ : Function.Injective γ) (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty) (he : Set.range γ = frontier K)
    (hr : 0 < r) (hw : r < minWidth K)
    (p : Annulus) (hp : liftedLength γ p = r) :
    ∃ e : OpenPartialHomeomorph Annulus (ℝ × ℝ), p ∈ e.source ∧
      ∀ x ∈ e.source, (e x).1 = liftedLength γ x ^ 2 := by
  let a := p.1
  let b := p.1 * phase (p.2 : ℝ)
  have hdist : dist (γ a) (γ b) = r := hp
  have hpos : 0 < dist (γ a) (γ b) := hdist.symm ▸ hr
  have hne := dist_pos.mp hpos
  have hph : phase (p.2 : ℝ) ≠ 1 := by
    intro h
    exact hne (by simp [a, b, h])
  obtain ⟨E, hpE, hE⟩ := endpoints_chart p hph
  have hfront (z : Circle) : γ z ∈ frontier K := he ▸ mem_range_self z
  have hpair : ∃ e : OpenPartialHomeomorph (Circle × Circle) (ℝ × ℝ), (a, b) ∈ e.source ∧
      ∀ q ∈ e.source, (e q).1 = dist (γ q.1) (γ q.2) ^ 2 := by
    rcases cuts_or_cuts hc hv hi (hfront a) (hfront b) hpos (hdist.symm ▸ hw) with h | h
    · exact pair_chart hγ hv he hne.symm h
    · obtain ⟨e, hpe, heq⟩ := pair_chart hγ hv he hne h
      let S := (Homeomorph.prodComm Circle Circle).toOpenPartialHomeomorph
      refine ⟨S.trans e, ⟨trivial, hpe⟩, ?_⟩
      intro q hq
      rw [OpenPartialHomeomorph.trans_apply, heq (S q) hq.2, dist_comm]
      rfl
  obtain ⟨e, hpe, heq⟩ := hpair
  refine ⟨E.trans e, ⟨hpE, show E p ∈ e.source by rw [hE]; exact hpe⟩, ?_⟩
  intro x hx
  rw [OpenPartialHomeomorph.trans_apply, heq (E x) hx.2, hE]
  rfl

end Chord

open OMA.S_mo_357508
open Topology Set Filter
open scoped ContDiff

noncomputable section

namespace Chord

variable {γ : C(Circle, Plane)} {r : ℝ}

def HasSlices (γ : C(Circle, Plane)) (r : ℝ) : Prop :=
  0 < r ∧ ∀ p, liftedLength γ p = r →
    ∃ e : OpenPartialHomeomorph Annulus (ℝ × ℝ), p ∈ e.source ∧
      ∀ x ∈ e.source, (e x).1 = liftedLength γ x ^ 2

def lower (γ : C(Circle, Plane)) (r : ℝ) := {p | liftedLength γ p < r}

theorem lower_open (γ : C(Circle, Plane)) (r : ℝ) : IsOpen (lower γ r) :=
  isOpen_lt (length_cont γ) continuous_const

theorem eq_level_sq (hr : 0 < r) (x : Annulus) :
    liftedLength γ x ^ 2 = r^2 ↔ x ∈ level γ r :=
  sq_eq_sq₀ (show 0 ≤ liftedLength γ x from dist_nonneg) hr.le

theorem lt_level_sq (hr : 0 < r) (x : Annulus) :
    liftedLength γ x ^ 2 < r^2 ↔ x ∈ lower γ r :=
  sq_lt_sq₀ (show 0 ≤ liftedLength γ x from dist_nonneg) hr.le

theorem HasSlices.lower_local (h : HasSlices γ r) {p : Annulus} (hp : p ∈ level γ r) :
    p ∈ closure (lower γ r) ∧
    ∃ U, IsOpen U ∧ p ∈ U ∧ IsPreconnected (U ∩ lower γ r) := by
  obtain ⟨e, he, heq⟩ := h.2 p hp
  let V : Set (ℝ × ℝ) := Iio (r^2) ×ˢ univ
  have hV : ∀ x ∈ e.source, e x ∈ V ↔ x ∈ lower γ r := by
    intro x hx
    change (e x).1 < r^2 ∧ (e x).2 ∈ (univ : Set ℝ) ↔ _
    rw [heq x hx, lt_level_sq h.1, and_iff_left (mem_univ _)]
  have hep := e.map_source he
  have hV' : MapsTo e.symm (e.target ∩ V) (lower γ r) := by
    intro q hq
    rw [← hV _ (e.map_target hq.1), e.right_inv hq.1]
    exact hq.2
  constructor
  · have hcl : e p ∈ closure V := by
      rw [show V = _ from rfl, closure_prod_eq, closure_Iio, closure_univ]
      exact ⟨le_of_eq ((heq p he).trans (congrArg (· ^ 2) (show liftedLength γ p = r from hp))),
        mem_univ _⟩
    have hcl' := e.open_target.inter_closure (show e p ∈ e.target ∩ closure V from ⟨hep,hcl⟩)
    have ht := (e.continuousAt_symm hep).continuousWithinAt.mem_closure hcl' hV'
    rwa [e.left_inv he] at ht
  · obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hep)
    let B := Metric.ball (e p) ε
    refine ⟨e.symm '' B, e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hball,
      ⟨e p, Metric.mem_ball_self hε, e.left_inv he⟩, ?_⟩
    have eq : e.symm '' B ∩ lower γ r = e.symm '' (B ∩ V) := by
      ext x
      constructor
      · rintro ⟨⟨y,hy,rfl⟩, hx⟩
        have hyt := hball hy
        have hw := (hV _ (e.map_target hyt)).mpr hx
        rw [e.right_inv hyt] at hw
        exact ⟨y, ⟨hy,hw⟩,rfl⟩
      · rintro ⟨y,⟨hy,hv⟩,rfl⟩
        exact ⟨⟨y,hy,rfl⟩,hV' ⟨hball hy,hv⟩⟩
    rw [eq]
    have cv : Convex ℝ V := (convex_Iio _).prod convex_univ
    exact ((convex_ball _ _).inter cv).isPreconnected.image e.symm
      (e.continuousOn_symm.mono (inter_subset_left.trans hball))

theorem HasSlices.level_chart (h : HasSlices γ r) (p : level γ r) :
    ∃ d : OpenPartialHomeomorph (level γ r) ℝ, p ∈ d.source := by
  classical
  obtain ⟨e, he, heq⟩ := h.2 p p.2
  let A := fun t : ℝ => (r ^ 2, t)
  have ca : Continuous A := continuous_const.prodMk continuous_id
  let S : Set (level γ r) := Subtype.val ⁻¹' e.source
  let T := A ⁻¹' e.target
  let f := fun x : level γ r => (e x).2
  have eh : ∀ x ∈ S, A (f x) = e x := by
    intro x hx
    refine Prod.ext ?_ rfl
    exact ((heq x hx).trans (congrArg (· ^ 2) (show liftedLength γ x = r from x.2))).symm
  have ht : ∀ t ∈ T, e.symm (A t) ∈ level γ r := by
    intro t hmem
    have hh : A t ∈ e.target := hmem
    rw [← eq_level_sq (γ := γ) h.1 _, ← heq _ (e.map_target hh), e.right_inv hh]
  let g := fun t : ℝ => if hy : t ∈ T then (⟨e.symm (A t), ht t hy⟩ : level γ r) else p
  have eg : ∀ t ∈ T, (g t).val = e.symm (A t) := by
    intro t hy
    simp [g,hy]
  have mapf : MapsTo f S T := fun x hx => by
    change A (f x) ∈ e.target
    rw [eh _ hx]
    exact e.map_source hx
  have mapg : MapsTo g T S := fun t hy => by
    change (g t).val ∈ e.source
    rw [eg _ hy]
    exact e.map_target hy
  have invf : LeftInvOn g f S := fun x hx => by
    apply Subtype.ext
    rw [eg _ (mapf hx), eh _ hx, e.left_inv hx]
  have invg : LeftInvOn f g T := fun t hy => by
    change (e (g t)).2 = t
    rw [eg _ hy, e.right_inv hy]
  have cf : ContinuousOn f S :=
    (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx)).snd
  have cg : ContinuousOn g T :=
    IsInducing.subtypeVal.continuousOn_iff.mpr
      ((e.continuousOn_symm.comp ca.continuousOn (fun _ hx => hx)).congr eg)
  exact ⟨⟨⟨⟨f,g,S,T,mapf,mapg,invf,invg⟩,cf,cg⟩,
    e.open_source.preimage continuous_subtype_val,e.open_target.preimage ca⟩, he⟩

end Chord
end

open OMA.S_mo_357508
open Topology Set Filter
open scoped ContDiff

noncomputable section

namespace Chord

variable {γ : C(Circle, Plane)} {r : ℝ}

local instance : LocallyPathConnectedSpace Circle :=
  (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
    Circle.exp_surjective).locallyPathConnectedSpace

local instance : LocallyPathConnectedSpace unitInterval :=
  Convex.locallyPathConnectedSpace ℝ (convex_Icc _ _)

def basin (γ : C(Circle, Plane)) (r : ℝ) : Set Annulus :=
  connectedComponentIn (lower γ r) ((1 : Circle),0)

theorem basin_open (γ : C(Circle, Plane)) (r : ℝ) : IsOpen (basin γ r) :=
  (lower_open γ r).connectedComponentIn

theorem basin_lower : basin γ r ⊆ lower γ r := connectedComponentIn_subset _ _

theorem basin_bottom (γ : C(Circle, Plane)) (hr : 0 < r) (z : Circle) :
    (z,0) ∈ basin γ r := by
  let b := fun x : Circle => ((x,0) : Annulus)
  have hb : range b ⊆ lower γ r := by
    rintro _ ⟨x,rfl⟩
    simpa [lower,b] using hr
  exact (isPreconnected_range (show Continuous b by unfold b; fun_prop)).subset_connectedComponentIn
    (mem_range_self (f := b) 1) hb (mem_range_self z)

theorem basin_top (hr : 0 < r) (ht : r ≤ annulusThreshold γ) (z : Circle) :
    (z,1) ∉ basin γ r := by
  intro hz
  have c : IsConnected (basin γ r) :=
    isConnected_connectedComponentIn_iff.mpr (by simpa [lower] using hr)
  have p := ((basin_open γ r).isConnected_iff_isPathConnected.mp c).joinedIn
    _ (basin_bottom γ hr 1) _ hz
  exact ht.not_gt (threshold_lt_iff.mpr ⟨p.somePath.toContinuousMap,
    congrArg Prod.snd p.somePath.source, congrArg Prod.snd p.somePath.target,
    fun t => basin_lower (p.somePath_mem t)⟩)

theorem basin_absorb {V : Set Annulus} (hv : IsPreconnected V)
    (hl : V ⊆ lower γ r) {p : Annulus} (hp : p ∈ V) (hb : p ∈ basin γ r) :
    V ⊆ basin γ r := by
  unfold basin at *
  rw [connectedComponentIn_eq hb]
  exact hv.subset_connectedComponentIn hp hl

theorem basin_closure_lower {p : Annulus} (hc : p ∈ closure (basin γ r))
    (hl : p ∈ lower γ r) : p ∈ basin γ r := by
  let V := connectedComponentIn (lower γ r) p
  have ho : IsOpen V := (lower_open γ r).connectedComponentIn
  have hp : p ∈ V := mem_connectedComponentIn hl
  obtain ⟨q, hq, hb⟩ := mem_closure_iff.mp hc V ho hp
  exact basin_absorb isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    hq hb hp

theorem basin_bound {p : Annulus} (hc : p ∈ closure (basin γ r)) : liftedLength γ p ≤ r :=
  closure_minimal (show basin γ r ⊆ {p | liftedLength γ p ≤ r} from
    fun x hx => (show liftedLength γ x < r from basin_lower hx).le) (isClosed_le (length_cont γ) continuous_const) hc

theorem basin_frontier : frontier (basin γ r) ⊆ level γ r := by
  rw [(basin_open γ r).frontier_eq]
  rintro p ⟨hc,hb⟩
  exact le_antisymm (basin_bound hc) (le_of_not_gt (fun hl => hb (basin_closure_lower hc hl)))

theorem HasSlices.basin_local (h : HasSlices γ r) {p : Annulus}
    (hp : p ∈ closure (basin γ r)) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ∩ lower γ r ⊆ basin γ r := by
  rcases (basin_bound hp).eq_or_lt with he|hl
  · obtain ⟨U,ho,hu,hc⟩ := (h.lower_local he).2
    obtain ⟨q,hq,hb⟩ := mem_closure_iff.mp hp U ho hu
    exact ⟨U,ho,hu,basin_absorb hc inter_subset_right ⟨hq,basin_lower hb⟩ hb⟩
  · exact ⟨_,basin_open γ r,basin_closure_lower hp hl,inter_subset_left⟩

theorem HasSlices.basin_thickening (h : HasSlices γ r) :
    ∃ W, IsOpen W ∧ closure (basin γ r) ⊆ W ∧
      ∀ p ∈ closure W, liftedLength γ p ≤ r → p ∈ closure (basin γ r) := by
  let O := interior {p | liftedLength γ p ≤ r → p ∈ closure (basin γ r)}
  have ho : closure (basin γ r) ⊆ O := by
    intro p hp
    obtain ⟨U, hu, hpU, hU⟩ := h.basin_local hp
    refine mem_interior.mpr ⟨U, ?_, hu, hpU⟩
    intro a ha hle
    have hac : a ∈ closure (lower γ r) := by
      rcases hle.eq_or_lt with he|hl
      · exact (h.lower_local he).1
      · exact subset_closure hl
    exact closure_mono hU (hu.inter_closure ⟨ha,hac⟩)
  obtain ⟨W, hw, hi, hc⟩ := normal_exists_closure_subset isClosed_closure isOpen_interior ho
  exact ⟨W,hw,hi,fun _ hx => interior_subset (hc hx)⟩

theorem HasSlices.separate (h : HasSlices γ r) (ht : r ≤ annulusThreshold γ)
    {p : Annulus} (hp : p ∈ closure (basin γ r)) :
    turn p ∉ closure (basin γ r) := by
  intro hc
  obtain ⟨U,ho,hu,hs⟩ := h.basin_local hp
  have hh : turn p ∈ turn ⁻¹' U := by simpa using hu
  obtain ⟨q,hq,hb⟩ := mem_closure_iff.mp hc _ (ho.preimage turn_cont) hh
  have hqb : turn q ∈ basin γ r := hs ⟨hq, show liftedLength γ (turn q) < r by
    rw [length_turn]; exact basin_lower hb⟩
  have hpre : IsPreconnected (turn '' basin γ r) :=
    isPreconnected_connectedComponentIn.image turn turn_cont.continuousOn
  have hlow : turn '' basin γ r ⊆ lower γ r := by
    rintro _ ⟨x,hx,rfl⟩
    change liftedLength γ (turn x) < r
    rw [length_turn]
    exact basin_lower hx
  have hm := basin_absorb hpre hlow (mem_image_of_mem turn hb) hqb
    (mem_image_of_mem turn (basin_bottom γ h.1 1))
  exact basin_top h.1 ht 1 (by simpa [turn] using hm)

theorem HasSlices.strict (h : HasSlices γ r) (ht : r ≤ annulusThreshold γ) :
    r < annulusThreshold γ := by
  obtain ⟨W,hw,hi,hc⟩ := h.basin_thickening
  have h0 (z : Circle) : (z,0) ∈ W := hi (subset_closure (basin_bottom γ h.1 z))
  have h1 (z : Circle) : (z,1) ∉ W := by
    intro hz
    have hl : (z,(1 : unitInterval)) ∈ lower γ r := by simpa [lower] using h.1
    exact basin_top h.1 ht z (basin_closure_lower
      (hc _ (subset_closure hz) (le_of_lt hl)) hl)
  have ne : (frontier W).Nonempty :=
    nonempty_frontier_iff.mpr ⟨⟨_,h0 1⟩, fun he => h1 1 (by rw [he]; exact mem_univ _)⟩
  obtain ⟨p,hp,hmin⟩ := isClosed_frontier.isCompact.exists_isMinOn ne (length_cont γ).continuousOn
  have hl : r < liftedLength γ p := by
    rw [hw.frontier_eq] at hp
    exact lt_of_not_ge (fun hle => hp.2 (hi (hc _ hp.1 hle)))
  apply hl.trans_le
  apply bound_of_crossing
  intro c h₀ h₁
  have ha : (0 : unitInterval) ∈ c ⁻¹' W := by
    change c 0 ∈ W
    rw [show c 0 = ((c 0).1, (0 : unitInterval)) from Prod.ext rfl h₀]
    exact h0 _
  have hb : (1 : unitInterval) ∉ c ⁻¹' W := by
    change c 1 ∉ W
    rw [show c 1 = ((c 1).1, (1 : unitInterval)) from Prod.ext rfl h₁]
    exact h1 _
  obtain ⟨t,ht⟩ := nonempty_frontier_iff.mpr
    (show (c ⁻¹' W).Nonempty ∧ c ⁻¹' W ≠ univ from
      ⟨⟨_,ha⟩,fun he => hb (he.symm ▸ mem_univ _)⟩)
  exact ⟨t,hmin (c.continuous.frontier_preimage_subset W ht)⟩

end Chord
end

open OMA.S_mo_357508
open Topology Set Filter
open scoped ContDiff

noncomputable section

namespace Chord

variable {γ : C(Circle, Plane)} {r : ℝ}

variable {X : Type} [TopologicalSpace X]

def LineCharts (X : Type) [TopologicalSpace X] :=
  ∀ x : X, ∃ e : OpenPartialHomeomorph X ℝ, x ∈ e.source

theorem LineCharts.restrict (hc : LineCharts X) {S : Set X} (ho : IsOpen S) :
    LineCharts S := by
  intro x
  obtain ⟨e, he⟩ := hc x
  let U : TopologicalSpace.Opens X := ⟨S,ho⟩
  refine ⟨e.subtypeRestr (s := U) ⟨x⟩, ?_⟩
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  exact he

theorem LineCharts.component_open (hc : LineCharts X) (x : X) :
    IsOpen (connectedComponent x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  rw [connectedComponent_eq hy]
  obtain ⟨e, he⟩ := hc y
  have he' := e.map_source he
  obtain ⟨a,b,hm,hn,hs⟩ := exists_Icc_mem_subset_of_mem_nhds (e.open_target.mem_nhds he')
  have hh := e.symm.image_mem_nhds he' hn
  rw [e.left_inv he] at hh
  exact mem_of_superset hh
    ((isPreconnected_Icc.image e.symm (e.continuousOn_symm.mono hs)).subset_connectedComponent
      ⟨e y,hm,e.left_inv he⟩)

theorem nonlog_piece [T2Space X] [CompactSpace X] {f : X → Circle}
    (hc : LineCharts X) (hn : ¬ HasLog f) :
    ∃ x : X, ¬ HasLog (fun z : connectedComponent x => f z) := by
  classical
  by_contra! he
  have h : ∀ S : Set X, ∃ l : C(X,ℝ), ∀ y, S = connectedComponent y → Circle.exp (l y) = f y := by
    intro S
    by_cases hs : ∃ x, S = connectedComponent x
    · obtain ⟨x,rfl⟩ := hs
      obtain ⟨l,hl⟩ := log_extension (f := f) isClosed_connectedComponent (he x)
      exact ⟨l,fun y hy => hl y (hy.symm ▸ mem_connectedComponent)⟩
    · exact ⟨0,fun y hy => (hs ⟨y,hy⟩).elim⟩
  choose L hL using h
  let g := fun x => L (connectedComponent x) x
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (L (connectedComponent x)).continuous.continuousAt.congr_of_eventuallyEq
    filter_upwards [(hc.component_open x).mem_nhds mem_connectedComponent] with y hy
    exact congrArg (fun S => L S y) (connectedComponent_eq hy).symm
  exact hn ⟨⟨g,hg⟩,fun x => hL _ _ rfl⟩

theorem essential_circle [T2Space X] [CompactSpace X] {f : X → Circle}
    (hc : LineCharts X) (hn : ¬ HasLog f) :
    ∃ F : Circle → X, Continuous F ∧ Function.Injective F ∧ IsOpen (range F) ∧
      ¬ HasLog (fun z => f (F z)) := by
  obtain ⟨x,hx⟩ := nonlog_piece hc hn
  let : CompactSpace (connectedComponent x) :=
    isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨e⟩ := circle_of_charts (hc.restrict (hc.component_open x))
  refine ⟨Subtype.val ∘ e, continuous_subtype_val.comp e.continuous,
    Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · rw [e.surjective.range_comp, Subtype.range_val]
    exact hc.component_open x
  · intro h
    apply hx
    simpa only [Function.comp_apply,e.apply_symm_apply] using h.comp e.symm.continuous

def border (γ : C(Circle, Plane)) (r : ℝ) : Set (level γ r) :=
  Subtype.val ⁻¹' closure (basin γ r)

theorem HasSlices.border_open (h : HasSlices γ r) : IsOpen (border γ r) := by
  obtain ⟨W,hw,hsub,hcl⟩ := h.basin_thickening
  have hEq : border γ r = Subtype.val ⁻¹' W := by
    ext x
    exact ⟨fun hx => hsub hx, fun hx => hcl _ (subset_closure hx)
      (le_of_eq (show liftedLength γ x = r from x.2))⟩
  rw [hEq]
  exact hw.preimage continuous_subtype_val

theorem border_no_log (hr : 0 < r) (ht : r ≤ annulusThreshold γ) :
    ¬ HasLog (fun x : border γ r => x.val.val.1) := by
  intro hl
  let R := @Prod.swap unitInterval Circle
  have cr : Continuous R := continuous_swap
  let K := R ⁻¹' frontier (basin γ r)
  let B := fun x : K => (⟨⟨R x, basin_frontier x.2⟩,frontier_subset_closure x.2⟩ : border γ r)
  have cb : Continuous B :=
    IsInducing.subtypeVal.continuous_iff.mpr (IsInducing.subtypeVal.continuous_iff.mpr
      (cr.comp continuous_subtype_val))
  apply no_log_id
  exact log_cut (F := Prod.snd) continuous_snd (R ⁻¹' basin γ r) K
    (isClosed_frontier.preimage cr) (cr.frontier_preimage_subset _)
    (fun z => Or.inl (basin_bottom γ hr z)) (fun z => Or.inl (basin_top hr ht z)) (hl.comp cb)

theorem HasSlices.essential (h : HasSlices γ r) (ht : r ≤ annulusThreshold γ) :
    ∃ F : Circle → Annulus, Continuous F ∧ Function.Injective F ∧
      range F ⊆ level γ r ∧ range F ⊆ closure (basin γ r) ∧
      IsClosed (level γ r \ range F) ∧ ¬ HasLog (fun z => (F z).1) := by
  let : CompactSpace (level γ r) := isCompact_iff_compactSpace.mp (level_closed γ r).isCompact
  have hb : IsClosed (border γ r) := isClosed_closure.preimage continuous_subtype_val
  let : CompactSpace (border γ r) := isCompact_iff_compactSpace.mp hb.isCompact
  have hl : LineCharts (level γ r) := h.level_chart
  obtain ⟨G,cg,ig,og,ng⟩ := essential_circle (hl.restrict h.border_open) (border_no_log h.1 ht)
  let g := fun z => (G z).val
  let F := fun z => (g z).val
  refine ⟨F,cg.subtype_val.subtype_val,Subtype.val_injective.comp (Subtype.val_injective.comp ig),
    ?_, ?_, ?_,ng⟩
  · rintro _ ⟨z,rfl⟩
    exact (g z).2
  · rintro _ ⟨z,rfl⟩
    exact (G z).2
  · have ho : IsOpen (range g) := by
      change IsOpen (range (Subtype.val ∘ G))
      rw [range_comp]
      exact h.border_open.isOpenEmbedding_subtypeVal.isOpenMap _ og
    have eq : level γ r \ range F =
        (Subtype.val : level γ r → Annulus) '' (range g)ᶜ := by
      ext x
      constructor
      · rintro ⟨hx,hx'⟩
        refine ⟨⟨x,hx⟩,?_,rfl⟩
        rintro ⟨z,hz⟩
        exact hx' ⟨z, congrArg Subtype.val hz⟩
      · rintro ⟨y,hy,rfl⟩
        refine ⟨y.2, ?_⟩
        rintro ⟨z,hz⟩
        exact hy ⟨z,Subtype.ext hz⟩
    rw [eq]
    exact (level_closed γ r).isClosedEmbedding_subtypeVal.isClosedMap _ ho.isClosed_compl

end Chord
end

open OMA.S_mo_357508
open Topology Set Filter
open scoped ContDiff

noncomputable section

namespace Chord

variable {γ : C(Circle, Plane)} {r : ℝ}


theorem projected_component (hr : 0 < r) (G : C(Circle, Annulus))
    (hG : range G ⊆ level γ r) (hcl : IsClosed (level γ r \ range G)) :
    range (q ∘ G) = connectedComponentIn {p | chordLength γ p = r} (q (G 1)) := by
  let V := {p | chordLength γ p = r}
  let A := range (q ∘ G)
  let D := level γ r \ range G
  have hA : IsClosed A := (isCompact_range (q_cont.comp G.continuous)).isClosed
  have hsub : A ⊆ V := by
    rintro _ ⟨z, rfl⟩
    exact hG (mem_range_self z)
  have hD : V \ A = q '' (D ∩ turn ⁻¹' D) := by
    ext x
    constructor
    · rintro ⟨hx,ha⟩
      obtain ⟨p,rfl⟩ := q_surj x
      have hp : p ∈ level γ r := hx
      have ht : turn p ∈ level γ r := by
        change liftedLength γ (turn p) = r
        rw [length_turn]
        exact hp
      refine ⟨p, ⟨⟨hp, ?_⟩, ⟨ht, ?_⟩⟩, rfl⟩
      · rintro ⟨z,hz⟩
        exact ha ⟨z,congrArg q hz⟩
      · rintro ⟨z,hz⟩
        exact ha ⟨z,(congrArg q hz).trans (q_turn p)⟩
    · rintro ⟨p,⟨⟨hp,ha⟩,⟨_,hb⟩⟩,rfl⟩
      refine ⟨hp,?_⟩
      rintro ⟨z,hz⟩
      have hpos : 0 < liftedLength γ (G z) :=
        hr.trans_eq (show liftedLength γ (G z) = r from hG (mem_range_self z)).symm
      exact (q_fiber hpos hz).elim (fun e => ha ⟨z,e⟩) (fun e => hb ⟨z,e⟩)
  have hB : IsClosed (V \ A) := by
    rw [hD]
    exact q_cont.isClosedMap _ (hcl.inter (hcl.preimage turn_cont))
  have ha : q (G 1) ∈ A := mem_range_self (f := q ∘ G) 1
  apply Subset.antisymm
  · exact (isPreconnected_range (q_cont.comp G.continuous)).subset_connectedComponentIn ha hsub
  · have hcov : connectedComponentIn V (q (G 1)) ⊆ A ∪ (V \ A) :=
      fun x hx => or_iff_not_imp_left.mpr (fun hn => ⟨connectedComponentIn_subset V _ hx,hn⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn
      A (V \ A) hA hB hcov (by ext; simp) with h|h
    · exact h
    · exact ((h (mem_connectedComponentIn (hsub ha))).2 ha).elim

theorem HasSlices.traverses (h : HasSlices γ r) (ht : r ≤ annulusThreshold γ) :
    Traverses γ r := by
  obtain ⟨F,cf,hf,hl,hb,hc,hn⟩ := h.essential ht
  obtain ⟨G,hg,ig,l,hg'⟩ := orient cf hf hn
  rw [← hg] at hl hb hc
  let f : C(Circle, ChordSpace) := ⟨q ∘ G, q_cont.comp G.continuous⟩
  have hin : Function.Injective f := by
    intro z w he
    have hz : 0 < liftedLength γ (G z) :=
      h.1.trans_eq (show liftedLength γ (G z) = r from hl (mem_range_self z)).symm
    rcases q_fiber (a := G w) hz he with heq|heq
    · exact ig heq
    · exact (h.separate ht (hb (mem_range_self w)) (heq ▸ hb (mem_range_self z))).elim
  exact ⟨h.1, f, (f.continuous.isClosedEmbedding hin).isEmbedding,
    homotopic_boundary G l hg', projected_component h.1 G hl hc⟩

theorem HasSlices.criterion (h : HasSlices γ r) :
    Traverses γ r ↔ r < annulusThreshold γ :=
  ⟨fun ht => h.strict (traversal_bound ht), fun hl => h.traverses hl.le⟩

end Chord
end

open OMA.S_mo_357508
open Topology Set

noncomputable section

namespace Chord
namespace Edge

variable {γ : C(Circle, Plane)} {K : Set Plane} {r : ℝ}

def diff (γ : C(Circle, Plane)) (p : Annulus) : Plane :=
  γ p.1 - γ (turn p).1

lemma diff_turn (γ : C(Circle, Plane)) (p : Annulus) :
    diff γ (turn p) = -diff γ p := by
  rw [diff, turn_turn, diff, neg_sub]

lemma width_attained (hc : IsCompact K) :
    ∃ u : Plane, ‖u‖ = 1 ∧ Slices.width K u = minWidth K := by
  let S := Metric.sphere (0 : Plane) 1
  have hn : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  let _ : Nonempty S := hn.to_subtype
  have h : Continuous fun p : S × Plane => inner ℝ p.1.val p.2 :=
    continuous_fst.subtype_val.inner continuous_snd
  have hw : Continuous fun u : S => Slices.width K u :=
    (hc.continuous_sSup (f := fun u : S => inner ℝ u.val) h).sub
      (hc.continuous_sInf (f := fun u : S => inner ℝ u.val) h)
  obtain ⟨u, hu⟩ := (isCompact_range hw).sInf_mem (range_nonempty _)
  exact ⟨u, mem_sphere_zero_iff_norm.mp u.2, hu⟩

lemma no_log_odd {f : Circle → Circle} (h : ∀ z, f (-z) = -f z) : ¬ HasLog f := by
  rintro ⟨l, hl⟩
  let d (z : Circle) := l (-z) - l z
  have hd (z : Circle) : Circle.exp (d z) = Circle.exp Real.pi := by
    rw [show d z = _ from rfl, Circle.exp_sub, hl, hl, h]
    apply Circle.ext
    rw [Circle.coe_div, Circle.coe_neg, neg_div, div_self (Circle.coe_ne_zero _),
      Circle.coe_exp, Complex.exp_pi_mul_I]
  have hconst : d = fun _ => d 1 :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (by unfold d; fun_prop) continuous_const
      (funext fun z => (hd z).trans (hd 1).symm) 1 rfl
  have hneg : d (-1) = d 1 := congrFun hconst (-1)
  have hzero : d 1 = 0 := by
    simp only [d, neg_neg] at hneg ⊢
    linarith
  exact Circle.exp_pi_ne_one ((hd 1).symm.trans (by rw [hzero, Circle.exp_zero]))

/-- A homotopy of nonzero vectors ending in an odd loop starts with a loop
that meets every ray. -/
lemma meets_ray {D : unitInterval × Circle → Plane} (hD : Continuous D)
    (hne : ∀ p, D p ≠ 0) (hodd : ∀ z, D (1,-z) = -D (1,z))
    {u : Plane} (hu : ‖u‖ = 1) :
    ∃ z : Circle, D (0,z) = ‖D (0,z)‖ • u := by
  let e : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let H : unitInterval × Circle → Circle := fun p =>
    ⟨e (‖D p‖⁻¹ • D p), mem_sphere_zero_iff_norm.mpr
      ((e.norm_map _).trans (Slices.unit_direction (hne p)))⟩
  have cH : Continuous H :=
    (e.continuous.comp ((hD.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (hne p))).smul hD)).subtype_mk _
  have odd (z : Circle) : H (1,-z) = -H (1,z) := by
    apply Circle.ext
    rw [Circle.coe_neg]
    change e (‖D (1,-z)‖⁻¹ • D (1,-z)) = -e (‖D (1,z)‖⁻¹ • D (1,z))
    rw [hodd, norm_neg, smul_neg, map_neg]
  let v : Circle := ⟨e u, mem_sphere_zero_iff_norm.mpr ((e.norm_map _).trans hu)⟩
  by_contra! hmiss
  have hlog : HasLog (fun z => H (0,z) / v) := by
    apply hasLog_of_avoid (by fun_prop)
    intro z hz
    have eq : ‖D (0,z)‖⁻¹ • D (0,z) = u :=
      e.injective (congrArg (fun w : Circle => (w : ℂ)) (div_eq_one.mp hz))
    apply hmiss z
    rw [← eq, smul_inv_smul₀ (norm_ne_zero_iff.mpr (hne _))]
  apply no_log_odd (f := fun z => H (1,z)) odd
  apply hasLog_flow H cH
  simpa only [div_mul_cancel] using hlog.mul (hasLog_const v)

lemma all_directions (hγ : Function.Injective γ) (hr : 0 < r)
    {F : C(Circle, Annulus)} (hF : ∀ z, liftedLength γ (F z) = r)
    {l : C(Circle, ℝ)} (hl : ∀ z, (F z).1 = z * Circle.exp (l z))
    (u : Plane) (hu : ‖u‖ = 1) : ∃ z, diff γ (F z) = r • u := by
  let x (p : unitInterval × Circle) := p.2 * Circle.exp ((1 - (p.1 : ℝ)) * l p.2)
  let t (p : unitInterval × Circle) :=
    (1 - (p.1 : ℝ)) * ((F p.2).2 : ℝ) + (p.1 : ℝ) * (1/2)
  have ht (p) : t p ∈ Ioo (0 : ℝ) 1 :=
    convex_Ioo (0 : ℝ) 1 (height_open (show 0 < liftedLength γ (F p.2) by rwa [hF]))
      (show (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)
      (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel _ _)
  let D (p : unitInterval × Circle) := γ (x p) - γ (x p * phase (t p))
  have cD : Continuous D := by unfold D x t phase; fun_prop
  have hne (p) : D p ≠ 0 := sub_ne_zero.mpr (Slices.pair_ne hγ (x p) (ht p))
  have hhalf (z : Circle) : z * phase (1/2) = -z := by
    apply Circle.ext
    rw [Circle.coe_mul, phase, show 2 * Real.pi * (1 / 2) = Real.pi by ring,
      Circle.coe_exp, Complex.exp_pi_mul_I, mul_neg_one, Circle.coe_neg]
  have odd (z : Circle) : D (1,-z) = -D (1,z) := by
    simp only [D, x, t, show ((1 : unitInterval) : ℝ) = 1 from rfl, sub_self, zero_mul,
      Circle.exp_zero, mul_one, zero_add, one_mul, hhalf, neg_neg, neg_sub]
  obtain ⟨z,hz⟩ := meets_ray cD hne odd hu
  have h0 : D (0,z) = diff γ (F z) := by
    simp [D, x, t, diff, turn, hl]
  have hn : ‖diff γ (F z)‖ = r := by
    rw [diff, ← dist_eq_norm]
    exact hF z
  rw [h0, hn] at hz
  exact ⟨z, hz⟩

open scoped Pointwise

/-- A difference that saturates the projection bound cannot be interior to
the difference body. Consequently both of its endpoints are on the boundary. -/
lemma boundary_pair (hc : IsCompact K) {u : Plane} (hu : ‖u‖ = 1)
    (hw : Slices.width K u = r) {x y : Plane} (hx : x ∈ K) (hy : y ∈ K)
    (hd : x - y = r • u) : x ∈ frontier K ∧ y ∈ frontier K := by
  have hsub : (fun a : ℝ => a • u) ⁻¹' (K - K) ⊆ Iic r := by
    intro a ha
    obtain ⟨v, hv, w, hw', he⟩ := Set.mem_sub.mp ha
    have h := (le_abs_self _).trans (Slices.proj_bound hc hv hw' u)
    change v - w = a • u at he
    rw [← inner_sub_right, he, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu, one_pow, mul_one, hw] at h
    exact h
  have hn : r • u ∉ interior (K - K) := by
    intro h
    have h' : r ∈ interior (Iic r) := interior_mono hsub
      (preimage_interior_subset_interior_preimage (by fun_prop) h)
    rw [interior_Iic] at h'
    exact lt_irrefl r h'
  exact ⟨⟨subset_closure hx, fun h =>
    hn (subset_interior_sub_left (Set.mem_sub.mpr ⟨x, h, y, hy, hd⟩))⟩,
    ⟨subset_closure hy, fun h =>
      hn (subset_interior_sub_right (Set.mem_sub.mpr ⟨x, hx, y, h, hd⟩))⟩⟩

/-- Simultaneous interpolation of both endpoints preserves their difference.
On a positive level the endpoint map is closed and injective, so this
connected family of pairs lifts to a connected family in the annulus. -/
lemma join (hγ : Function.Injective γ) (hc : IsCompact K) (hv : Convex ℝ K)
    (he : range γ = frontier K) (hr : 0 < r) {u : Plane} (hu : ‖u‖ = 1)
    (hw : Slices.width K u = r) {p q : Annulus}
    (hp : diff γ p = r • u) (hq : diff γ q = r • u) :
    q ∈ connectedComponentIn (level γ r) p := by
  let B := {b : Plane × Plane | b.1 ∈ K ∧ b.2 ∈ K ∧ b.1 - b.2 = r • u}
  have hB : Convex ℝ B := by
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩ ⟨v, w⟩ ⟨hv', hw', hvw⟩ a b ha hb hab
    refine ⟨hv hx hv' ha hb hab, hv hy hw' ha hb hab, ?_⟩
    change (a • x + b • v) - (a • y + b • w) = r • u
    change x - y = r • u at hxy
    change v - w = r • u at hvw
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub, hxy, hvw, ← add_smul, hab, one_smul]
  let e (a : level γ r) := (γ a.val.1, γ (turn a.val).1)
  have ce : Continuous e := by unfold e turn phase; fun_prop
  have pos (a : level γ r) : 0 < liftedLength γ a.val :=
    hr.trans_eq (show liftedLength γ a.val = r from a.property).symm
  have inj : Function.Injective e := by
    intro a b h
    exact Subtype.ext (endpoints_ext (pos a) (pos b)
      (hγ (congrArg Prod.fst h)) (hγ (congrArg Prod.snd h)))
  have mem {a : Annulus} (ha : diff γ a = r • u) : a ∈ level γ r := by
    change dist (γ a.1) (γ (turn a).1) = r
    rw [dist_eq_norm, ← diff, ha, norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
  have sub : B ⊆ range e := by
    rintro ⟨x, y⟩ ⟨hx, hy, hd⟩
    obtain ⟨hx', hy'⟩ := boundary_pair hc hu hw hx hy hd
    rw [← he] at hx' hy'
    obtain ⟨a, rfl⟩ := hx'
    obtain ⟨b, rfl⟩ := hy'
    obtain ⟨t, ht⟩ := phase_surj (b / a)
    have hb : (turn (a,t)).1 = b := by
      change a * phase t = b
      rw [ht, mul_div_cancel]
    have hm : diff γ (a,t) = r • u := by
      rw [diff, hb]
      exact hd
    exact ⟨⟨(a,t), mem hm⟩, Prod.ext rfl (congrArg γ hb)⟩
  have _ : CompactSpace (level γ r) := isCompact_iff_compactSpace.mp (level_closed γ r).isCompact
  have hC := hB.isPreconnected.preimage_of_isClosedMap inj ce.isClosedMap sub
  have hmem (z : Circle) : γ z ∈ K := hc.isClosed.frontier_subset (he ▸ mem_range_self z)
  have lift {a : Annulus} (ha : diff γ a = r • u) : a ∈ Subtype.val '' (e ⁻¹' B) :=
    ⟨⟨a, mem ha⟩, ⟨hmem _, hmem _, ha⟩, rfl⟩
  exact (hC.image Subtype.val continuous_subtype_val.continuousOn).subset_connectedComponentIn
    (lift hp) (by rintro _ ⟨a, -, rfl⟩; exact a.property) (lift hq)

end Edge

theorem no_traversal_width {γ : C(Circle, Plane)} {K : Set Plane}
    (hγ : Function.Injective γ) (hc : IsCompact K) (hv : Convex ℝ K)
    (_hi : (interior K).Nonempty) (he : Set.range γ = frontier K) :
    ¬Traverses γ (minWidth K) := by

  intro ht
  obtain ⟨F, hF, ⟨l, hl⟩, sep⟩ := traversal_ordered ht
  have allDir : ∀ u : Plane, ‖u‖ = 1 → ∃ z, Edge.diff γ (F z) = minWidth K • u :=
    Edge.all_directions hγ ht.1 hF hl
  obtain ⟨u, hu, hw⟩ := Edge.width_attained hc
  obtain ⟨z, hz⟩ := allDir u hu
  obtain ⟨w, hw'⟩ := allDir (-u) (by rw [norm_neg, hu])
  have hrev : Edge.diff γ (turn (F w)) = minWidth K • u := by
    rw [Edge.diff_turn, hw', smul_neg, neg_neg]
  exact sep z w (Edge.join hγ hc hv he ht.1 hu hw hz hrev)

end Chord
end

open OMA.S_mo_357508
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_357508.main := by
  intro γ hγ
  constructor
  · intro hs
    have hp := Chord.threshold_pos hγ
    have equiv : ∀ r, IsRegularLength γ r → (Traverses γ r ↔ r < annulusThreshold γ) := by
      intro r hr
      have slices : Chord.HasSlices γ r := ⟨hr.1, Chord.smooth_chart hs hr⟩
      exact slices.criterion
    exact ⟨hp, equiv, Chord.threshold_sup hp equiv (Chord.regular_dense hs)⟩
  · intro K hc hv hi he
    have width := Chord.threshold_width hγ hc hv hi he
    refine ⟨width, fun r => ⟨fun ht => ⟨ht.1, ?_⟩, ?_⟩⟩
    · refine lt_of_le_of_ne ((Chord.traversal_bound ht).trans_eq width) ?_
      intro heq
      exact Chord.no_traversal_width hγ hc hv hi he (heq ▸ ht)
    · rintro ⟨hr,hl⟩
      have slices : Chord.HasSlices γ r := ⟨hr, Chord.convex_chart hγ hc hv hi he hr hl⟩
      exact slices.traverses ((le_of_lt hl).trans_eq width.symm)
