import OMAStatements.S_mo_140747
import Mathlib.Tactic

open OMA.S_mo_140747

namespace OMA.P_mo_140747

theorem fib (C : SmallCat) (F : OFS C) : IsDomFibration C F.isE := by
  intro p X f
  obtain ⟨I, e, m, he, hm, h⟩ := F.factor (C.comp p.mor f)
  refine ⟨⟨X, I, e, he⟩, rfl, ⟨f, m, h.symm⟩, rfl, ?_⟩
  intro q ψ k hk
  change C.comp f k = ψ.top at hk
  have hc : C.comp m (C.comp e k) = C.comp ψ.bot q.mor := by
    rw [← C.comp_assoc, h, C.comp_assoc, hk, ψ.comm]
  obtain ⟨w, hw, hw', hu⟩ := F.orth q.mem hm (C.comp e k) ψ.bot hc
  exact ⟨w, hw.symm, hw', fun w' h₁ h₂ => hu w' h₁.symm h₂⟩

theorem pushE (C : SmallCat) (F : OFS C) {X Y Z : C.Obj}
    {p : C.Hom X Y} {f : C.Hom X Z} (he : F.isE p) (P : Pushout C p f) :
    F.isE P.inr := by
  apply F.left_saturated
  intro A B m hm u v huv
  have hc : C.comp m (C.comp u f) = C.comp (C.comp v P.inl) p := by
    rw [← C.comp_assoc, huv, C.comp_assoc, ← P.comm, ← C.comp_assoc]
  obtain ⟨d, hd, hd', hdu⟩ := F.orth he hm (C.comp u f) (C.comp v P.inl) hc
  obtain ⟨w, wl, wr, wu⟩ := P.univ d u hd
  have hl : C.comp (C.comp m w) P.inl = C.comp v P.inl := by
    rw [C.comp_assoc, wl, hd']
  have hr : C.comp (C.comp m w) P.inr = C.comp v P.inr := by
    rw [C.comp_assoc, wr, huv]
  obtain ⟨t, _, _, ht⟩ := P.univ (C.comp v P.inl) (C.comp v P.inr) (by
    rw [C.comp_assoc, C.comp_assoc, P.comm])
  have hw : C.comp m w = v := (ht _ hl hr).trans (ht v rfl rfl).symm
  refine ⟨w, wr, hw, ?_⟩
  intro w' h₁ h₂
  apply wu
  · apply hdu
    · rw [C.comp_assoc, P.comm, ← C.comp_assoc, h₁]
    · rw [← C.comp_assoc, h₂]
  · exact h₁

theorem opfib (C : SmallCat) (F : OFS C) (hp : HasPushouts C) :
    IsDomOpfibration C F.isE := by
  intro p X f
  obtain ⟨P⟩ := hp p.mor f
  refine ⟨⟨X, P.apex, P.inr, pushE C F p.mem P⟩, rfl, ⟨f, P.inl, P.comm.symm⟩, rfl, ?_⟩
  intro q ψ h hh
  change C.comp h f = ψ.top at hh
  have hc : C.comp ψ.bot p.mor = C.comp (C.comp q.mor h) f := by
    rw [C.comp_assoc, hh, ψ.comm]
  obtain ⟨w, wl, wr, wu⟩ := P.univ ψ.bot (C.comp q.mor h) hc
  exact ⟨w, wr.symm, wl, fun w' h₁ h₂ => wu w' h₂ h₁.symm⟩

theorem reflection (C : SmallCat) (F : OFS C) (hp : HasPushouts C)
    (T : TerminalObj C) : HasGroupObjectReflection C T F.isE := by
  intro p
  obtain ⟨P⟩ := hp p.mor (T.bang p.dom)
  refine ⟨⟨T.one, P.apex, P.inr, pushE C F p.mem P⟩, rfl,
    ⟨T.bang p.dom, P.inl, P.comm.symm⟩, ?_⟩
  intro q hq ψ
  let k : C.Hom T.one q.dom := hq ▸ C.id T.one
  have he : C.comp k (T.bang p.dom) = ψ.top := by
    have termEq (Z : C.Obj) (e : Z = T.one) (k₁ k₂ : C.Hom p.dom Z) : k₁ = k₂ := by
      subst Z
      exact (T.uniq _).trans (T.uniq _).symm
    exact termEq q.dom hq _ _
  have hc : C.comp ψ.bot p.mor = C.comp (C.comp q.mor k) (T.bang p.dom) := by
    rw [C.comp_assoc, he, ψ.comm]
  obtain ⟨w, wl, wr, wu⟩ := P.univ ψ.bot (C.comp q.mor k) hc
  exact ⟨w, wr.symm, wl, fun w' h₁ h₂ => wu w' h₂ h₁.symm⟩

theorem pullEquiv (G H : SmallGpd) (X : Type) (f : X → G.Obj) (h : H.Obj → X) :
    Nonempty (GpdHomOver H (pullbackGpd G f) h ≃ GpdHomOver H G (fun x => f (h x))) := by
  refine ⟨⟨fun ψ => ⟨ψ.onHom, ψ.map_id, ψ.map_comp⟩,
    fun ψ => ⟨ψ.onHom, ψ.map_id, ψ.map_comp⟩, ?_, ?_⟩⟩
  · intro ψ
    cases ψ
    rfl
  · intro ψ
    cases ψ
    rfl

def pathEval {G H : SmallGpd} {Y : Type} {f : G.Obj → Y} {h : Y → H.Obj}
    (φ : GpdHomOver G H (fun x => h (f x))) :
    ∀ {x y : Y}, HPath f x y → H.Hom (h x) (h y)
  | _, _, .nil x => H.id (h x)
  | _, _, .cons m p => H.comp (pathEval φ p) (φ.onHom m)

theorem eval_append {G H : SmallGpd} {Y : Type} {f : G.Obj → Y} {h : Y → H.Obj}
    (φ : GpdHomOver G H (fun x => h (f x))) {x y z : Y}
    (p : HPath f x y) (q : HPath f y z) :
    pathEval φ (p.append q) = H.comp (pathEval φ q) (pathEval φ p) := by
  induction p with
  | nil _ => exact (H.comp_id _).symm
  | cons m rest ih =>
    change H.comp (pathEval φ (rest.append q)) (φ.onHom m) = _
    rw [ih, H.comp_assoc]
    rfl

theorem eval_rel {G H : SmallGpd} {Y : Type} {f : G.Obj → Y} {h : Y → H.Obj}
    (φ : GpdHomOver G H (fun x => h (f x))) {x y : Y} {p q : HPath f x y}
    (r : HRel f p q) : pathEval φ p = pathEval φ q := by
  induction r with
  | id_step p =>
    simp only [pathEval, φ.map_id, H.comp_id]
  | comp_step m₂ m₁ p =>
    simp only [pathEval, φ.map_comp, H.comp_assoc]
  | cong_cons m _ ih =>
    simp only [pathEval, ih]

def extend {G H : SmallGpd} {Y : Type} {f : G.Obj → Y} {h : Y → H.Obj}
    (φ : GpdHomOver G H (fun x => h (f x))) :
    GpdHomOver (higginsGpd G f) H h where
  onHom := fun p => Quot.lift (pathEval φ) (fun _ _ r => eval_rel φ r) p
  map_id _ := rfl
  map_comp q p := by
    induction p using Quot.ind with | _ p =>
    induction q using Quot.ind with | _ q =>
    exact eval_append φ p q

theorem hom_ext {G H : SmallGpd} {u : G.Obj → H.Obj} (φ ψ : GpdHomOver G H u)
    (he : ∀ {a b : G.Obj} (m : G.Hom a b), φ.onHom m = ψ.onHom m) : φ = ψ := by
  cases φ
  cases ψ
  congr
  exact funext fun a => funext fun b => funext fun m => he m

theorem univGpd (G H : SmallGpd) (Y : Type) (f : G.Obj → Y) (h : Y → H.Obj) :
    Nonempty (GpdHomOver (higginsGpd G f) H h ≃ GpdHomOver G H (fun x => h (f x))) := by
  refine ⟨⟨fun ψ => GpdHomOver.comp ψ (higginsInj G f), extend, ?_, ?_⟩⟩
  · intro ψ
    apply hom_ext
    intro a b p
    induction p using Quot.ind with | _ p =>
    change pathEval (GpdHomOver.comp ψ (higginsInj G f)) p = ψ.onHom (Quot.mk _ p)
    induction p with
    | nil y => exact (ψ.map_id y).symm
    | cons m rest ih =>
      change H.comp (pathEval (GpdHomOver.comp ψ (higginsInj G f)) rest)
        (ψ.onHom ((higginsInj G f).onHom m)) = _
      rw [ih]
      exact (ψ.map_comp (Quot.mk _ rest) ((higginsInj G f).onHom m)).symm
  · intro φ
    apply hom_ext
    intro a b m
    change H.comp (H.id _) (φ.onHom m) = _
    exact H.id_comp _

def intGpd : SmallGpd where
  Obj := PUnit
  Hom _ _ := Int
  id _ := 0
  comp g f := g + f
  inv f := -f
  id_comp := by intros; simp
  comp_id := by intros; simp
  comp_assoc := by intros; simp [add_assoc]
  inv_comp := by intros; simp
  comp_inv := by intros; simp

def bitVal (b : Bool) : Int := if b then 1 else 0

def intFun : GpdHomOver intervalGpd intGpd (fun _ => PUnit.unit) where
  onHom {a b} _ := bitVal b - bitVal a
  map_id a := by change bitVal a - bitVal a = 0; omega
  map_comp {a b c} g f := by
    change bitVal c - bitVal a = (bitVal c - bitVal b) + (bitVal b - bitVal a)
    omega

theorem infiniteLoop : ∀ n : Nat, n ≠ 0 →
    gpdPow (higginsGpd intervalGpd (fun _ => PUnit.unit)) freeLoopGen n ≠
      (higginsGpd intervalGpd (fun _ => PUnit.unit)).id PUnit.unit := by
  let φ : GpdHomOver (higginsGpd intervalGpd (fun _ => PUnit.unit)) intGpd id :=
    extend intFun
  have hgen : φ.onHom freeLoopGen = (1 : Int) := by rfl
  have hp : ∀ n : Nat, φ.onHom (gpdPow _ freeLoopGen n) = (n : Int) := by
    intro n
    induction n with
    | zero => exact φ.map_id _
    | succ n ih =>
      have step : φ.onHom (gpdPow _ freeLoopGen (n + 1)) =
        Int.add (φ.onHom freeLoopGen) (φ.onHom (gpdPow _ freeLoopGen n)) :=
        φ.map_comp freeLoopGen (gpdPow _ freeLoopGen n)
      have hsum := congrArg₂ Int.add hgen ih
      exact step.trans (hsum.trans (by
        change (1 : Int) + (n : Int) = ((n + 1 : Nat) : Int)
        omega))
  intro n hn he
  have hh := hp n
  have hzero : φ.onHom ((higginsGpd intervalGpd (fun _ => PUnit.unit)).id PUnit.unit) =
      (0 : Int) := φ.map_id (PUnit.unit : PUnit)
  have hh' := (congrArg (fun g => φ.onHom g) he).trans hzero
  have hnat := hh.symm.trans hh'
  change (n : Int) = 0 at hnat
  omega

theorem notMonoFib : ¬ IsDomFibration finSetCat (@isMonoFin) := by
  intro hf
  let p : ArrObj finSetCat (@isMonoFin) := ⟨(1 : Nat), (1 : Nat), id, fun x y h => h⟩
  obtain ⟨p', hd, φ, _, hc⟩ := hf p (2 : Nat) (fun _ => (0 : Fin 1))
  have hsub : Subsingleton (Fin p'.cod) := by
    let q : ArrObj finSetCat (@isMonoFin) :=
      ⟨(0 : Nat), (1 : Nat), fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩
    let ψ : ArrHom finSetCat q p :=
      ⟨fun x => Fin.elim0 x, fun _ => (0 : Fin 1), funext fun x => Fin.elim0 x⟩
    let h : finSetCat.Hom q.dom p'.dom := fun x => Fin.elim0 x
    obtain ⟨w, _, _, hu⟩ := hc q ψ h (funext fun x => Fin.elim0 x)
    constructor
    intro x y
    have he (z : Fin p'.cod) : (fun _ : Fin 1 => z) = w :=
      hu _ (funext fun x => Fin.elim0 x) (funext fun _ => (Subsingleton.elim (_ : Fin 1) _))
    exact congrFun ((he x).trans (he y).symm) 0
  have hh : Subsingleton (Fin p'.dom) := ⟨fun x y => p'.mem x y (hsub.elim _ _)⟩
  rw [hd] at hh
  have he := hh.elim (0 : Fin 2) 1
  exact (by decide : (0 : Fin 2) ≠ 1) he

end OMA.P_mo_140747

theorem OMA.solution : type_of% @OMA.S_mo_140747.main := by
  open OMA.P_mo_140747 in
  exact ⟨fib, fun C F hp => ⟨opfib C F hp, reflection C F hp⟩,
    pullEquiv, univGpd, infiniteLoop, notMonoFib⟩
