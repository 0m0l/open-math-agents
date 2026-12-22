import OMAStatements.S_mo_54860
import Mathlib
-- Credit: @pankajarm

namespace X211w2B
open OMA.S_mo_54860

theorem actH_inv {Γ : TropicalCurve} {G : Type} {grp : GroupOps G} (act : CurveAction Γ grp)
    (g : G) (h : Fin Γ.numH) : act.actH (grp.inv g) (act.actH g h) = h := by
  rw [← act.actH_mul, grp.inv_mul, act.actH_one]

theorem actV_inv {Γ : TropicalCurve} {G : Type} {grp : GroupOps G} (act : CurveAction Γ grp)
    (g : G) (u : Fin Γ.numV) : act.actV (grp.inv g) (act.actV g u) = u := by
  rw [← act.actV_mul, grp.inv_mul, act.actV_one]

theorem part1 (Γ : TropicalCurve) (G : Type) (grp : GroupOps G) (act : CurveAction Γ grp) :
      QuotientHasNoFiniteLeaves act ↔
        (∀ (g : G) (h h' : Fin Γ.numH), Γ.opp h = some h' → act.actH g h ≠ h') ∧
        (∀ u : Fin Γ.numV, HasTwoStabilizerOrbits act u) := by
  constructor
  · rintro ⟨hinv, hval⟩
    refine ⟨hinv, fun u => ?_⟩
    obtain ⟨h1, h2, ⟨g1, hg1⟩, ⟨g2, hg2⟩, hno⟩ := hval u
    refine ⟨act.actH g1 h1, act.actH g2 h2, by rw [← act.act_anchor, hg1],
      by rw [← act.act_anchor, hg2], fun g _ hg => hno ?_⟩
    refine ⟨grp.mul (grp.inv g2) (grp.mul g g1), ?_⟩
    rw [act.actH_mul, act.actH_mul, hg, actH_inv]
  · rintro ⟨hinv, hval⟩
    refine ⟨hinv, fun u => ?_⟩
    obtain ⟨h1, h2, ha1, ha2, hno⟩ := hval u
    refine ⟨h1, h2, ⟨grp.e, by rw [act.actV_one, ha1]⟩, ⟨grp.e, by rw [act.actV_one, ha2]⟩, ?_⟩
    rintro ⟨g, hg⟩
    apply hno g _ hg
    have : act.actV g (Γ.anchor h1) = Γ.anchor h2 := by rw [act.act_anchor, hg]
    rwa [ha1, ha2] at this

theorem part2 (Γ : TropicalCurve) (G : Type) (grp : GroupOps G) (act : CurveAction Γ grp)
    (hfree : ∀ g u, act.actV g u = u → g = grp.e)
    (hinv : ∀ g h h', Γ.opp h = some h' → act.actH g h ≠ h') :
    QuotientHasNoFiniteLeaves act := by
  rw [part1]
  refine ⟨hinv, fun u => ?_⟩
  obtain ⟨h1, h2, ha1, ha2, hne⟩ := Γ.hno_leaves u
  refine ⟨h1, h2, ha1, ha2, fun g hg => ?_⟩
  rw [hfree g u hg, act.actH_one]
  exact hne

theorem powEven {Γ : TropicalCurve} {G : Type} {grp : GroupOps G} (act : CurveAction Γ grp)
    (g : G) (h h' : Fin Γ.numH) (e1 : act.actH g h = h') (e2 : act.actH g h' = h) (m : Nat) :
    act.actH (grp.pow g (2 * m)) h = h ∧ act.actH (grp.pow g (2 * m)) h' = h' := by
  induction m with
  | zero => exact ⟨act.actH_one h, act.actH_one h'⟩
  | succ m ih =>
    have : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [this]
    simp only [GroupOps.pow, act.actH_mul, e1, e2]
    exact ih

theorem part3 (Γ : TropicalCurve) (G : Type) (grp : GroupOps G) (act : CurveAction Γ grp)
    (hodd : ∀ g : G, ∃ m : Nat, grp.pow g (2 * m + 1) = grp.e) :
    (∀ g h h', Γ.opp h = some h' → act.actH g h ≠ h') ∧
      ((∀ g u, act.actV g u = u → g = grp.e) → QuotientHasNoFiniteLeaves act) := by
  have hinv : ∀ g h h', Γ.opp h = some h' → act.actH g h ≠ h' := by
    intro g h h' ho e1
    have e2 : act.actH g h' = h := by
      have a := act.act_opp g h h' ho
      rw [e1, Γ.hopp_symm h h' ho] at a
      exact (Option.some.inj a).symm
    obtain ⟨m, hm⟩ := hodd g
    have := (powEven act g h h' e1 e2 m).1
    have h3 : act.actH (grp.pow g (2 * m + 1)) h = h' := by
      simp only [GroupOps.pow, act.actH_mul, e1]
      exact (powEven act g h h' e1 e2 m).2
    rw [hm, act.actH_one] at h3
    exact Γ.hopp_ne h h' ho h3
  exact ⟨hinv, fun hfree => part2 Γ G grp act hfree hinv⟩

theorem part4 (Γ : TropicalCurve) (G : Type) (grp : GroupOps G) (act : CurveAction Γ grp)
    (hc : ∀ u v : Fin Γ.numV, PathIn Γ u v) (u v : Fin Γ.numV) : QuotientPath act u v := by
  induction hc u v with
  | refl u => exact QuotientPath.orbit ⟨grp.e, act.actV_one u⟩
  | @step u v w hadj _ ih => exact QuotientPath.step ⟨u, v, ⟨grp.e, act.actV_one u⟩,
      ⟨grp.e, act.actV_one v⟩, hadj⟩ ih

abbrev cyc : TropicalCurve where
  numV := 4
  numH := 8
  anchor := ![0, 1, 1, 2, 2, 3, 3, 0]
  weight := fun _ => 1
  opp := fun h => some (![1, 0, 3, 2, 5, 4, 7, 6] h)
  hweight_pos := by intro h; exact le_refl 1
  hopp_symm := by decide
  hopp_ne := by decide
  hopp_weight := by intro h h' _; rfl
  hno_leaves := by decide

abbrev star : TropicalCurve where
  numV := 1
  numH := 4
  anchor := fun _ => 0
  weight := fun _ => 1
  opp := fun _ => none
  hweight_pos := by intro h; exact le_refl 1
  hopp_symm := by decide
  hopp_ne := by decide
  hopp_weight := by intro h h' _; rfl
  hno_leaves := by decide

def mkAct (Γ : TropicalCurve) (fV : Fin Γ.numV → Fin Γ.numV) (fH : Fin Γ.numH → Fin Γ.numH)
    (hV : ∀ u, fV (fV u) = u) (hH : ∀ h, fH (fH h) = h) (hw : ∀ h, Γ.weight (fH h) = Γ.weight h)
    (ha : ∀ h, fV (Γ.anchor h) = Γ.anchor (fH h))
    (ho : ∀ h h', Γ.opp h = some h' → Γ.opp (fH h) = some (fH h')) : CurveAction Γ z2Group where
  actV := fun g u => if g then fV u else u
  actH := fun g h => if g then fH h else h
  actV_one := by intro u; rfl
  actV_mul := by
    intro g1 g2 u; cases g1 <;> cases g2 <;> simp [z2Group, hV]
  actH_one := by intro h; rfl
  actH_mul := by
    intro g1 g2 h; cases g1 <;> cases g2 <;> simp [z2Group, hH]
  act_anchor := by intro g h; cases g <;> simp [ha]
  act_weight := by intro g h; cases g <;> simp [hw]
  act_opp := by intro g h h' hh; cases g <;> simp [ho h h' hh, hh]

def act1 : CurveAction cyc z2Group :=
  mkAct cyc (fun u => (![2, 3, 0, 1] : Fin 4 → Fin 4) u) (fun h => (![4, 5, 6, 7, 0, 1, 2, 3] : Fin 8 → Fin 8) h)
    (by decide) (by decide) (fun _ => rfl) (by decide) (by decide)

def act2 : CurveAction star z2Group :=
  mkAct star (fun u => u) (fun h => (![1, 0, 3, 2] : Fin 4 → Fin 4) h)
    (by decide) (by decide) (fun _ => rfl) (by decide) (by decide)

def act3 : CurveAction cyc z2Group :=
  mkAct cyc (fun u => (![0, 3, 2, 1] : Fin 4 → Fin 4) u) (fun h => (![7, 6, 5, 4, 3, 2, 1, 0] : Fin 8 → Fin 8) h)
    (by decide) (by decide) (fun _ => rfl) (by decide) (by decide)

def act4 : CurveAction cyc z2Group :=
  mkAct cyc (fun u => (![1, 0, 3, 2] : Fin 4 → Fin 4) u) (fun h => (![1, 0, 7, 6, 5, 4, 3, 2] : Fin 8 → Fin 8) h)
    (by decide) (by decide) (fun _ => rfl) (by decide) (by decide)

theorem w1 : ∃ (Γ : TropicalCurve) (act : CurveAction Γ z2Group),
      Γ.numV = 4 ∧ (∃ u, act.actV true u ≠ u) ∧ QuotientHasNoFiniteLeaves act := by
  refine ⟨cyc, act1, rfl, ⟨0, by decide⟩, ?_⟩
  unfold QuotientHasNoFiniteLeaves sameVOrbit sameHOrbit
  decide

theorem w2 : ∃ (Γ : TropicalCurve) (act : CurveAction Γ z2Group),
      Γ.numV = 1 ∧ (∃ h, act.actH true h ≠ h) ∧ QuotientHasNoFiniteLeaves act := by
  refine ⟨star, act2, rfl, ⟨0, by decide⟩, ?_⟩
  unfold QuotientHasNoFiniteLeaves sameVOrbit sameHOrbit
  decide

theorem w3 : ∃ (Γ : TropicalCurve) (act : CurveAction Γ z2Group),
      Γ.numV = 4 ∧
      (∀ g h h', Γ.opp h = some h' → act.actH g h ≠ h') ∧
      ¬ QuotientHasNoFiniteLeaves act := by
  refine ⟨cyc, act3, rfl, by decide, ?_⟩
  unfold QuotientHasNoFiniteLeaves sameVOrbit sameHOrbit
  decide

theorem w4 : ∃ (Γ : TropicalCurve) (act : CurveAction Γ z2Group),
      Γ.numV = 4 ∧
      (∀ g u, act.actV g u = u → g = false) ∧
      ¬ QuotientHasNoFiniteLeaves act := by
  refine ⟨cyc, act4, rfl, by decide, ?_⟩
  unfold QuotientHasNoFiniteLeaves sameVOrbit sameHOrbit
  decide

end X211w2B

theorem OMA.solution : type_of% @OMA.S_mo_54860.main :=
  ⟨X211w2B.part1, X211w2B.part2, X211w2B.part3, X211w2B.part4, X211w2B.w1, X211w2B.w2,
    X211w2B.w3, X211w2B.w4⟩
