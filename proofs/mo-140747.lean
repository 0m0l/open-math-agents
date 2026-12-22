import OMAStatements.S_mo_140747
import Mathlib.Logic.Equiv.Defs

/-!
# Proof of MathOverflow 140747 — Fibration and Cofibration of the Object Functor for Groupoid Objects

Pure constructive proof (zero `Classical.choice`) of all six clauses of `OMA.S_mo_140747.main`:
1. `dom : Arr_E(C) → C` is a Cartesian fibration for any OFS `(E, M)` on `C`;
2. `E` is closed under pushouts, `dom : Arr_E(C) → C` is a coCartesian opfibration,
   and pushout along `! : X → 1` yields the reflection onto group objects;
3. `pullbackGpd G f` is a strict Cartesian lift for `Ob : Gpd → Type`;
4. `higginsGpd G f` is a strict coCartesian lift for `Ob : Gpd → Type`;
5. `freeLoopGen` in `higginsGpd intervalGpd (fun _ => PUnit.unit)` has infinite order;
6. `dom : Arr_Mono(FinSet) → FinSet` is not a Cartesian fibration.
-/

namespace OMA.P_mo_140747

open OMA.S_mo_140747

/-! ### 1. OFS Fibration (`dom : Arr_E(C) → C`) -/

private theorem ofs_dom_fibration (C : SmallCat) (F : OFS C) :
    IsDomFibration C F.isE := by
  intro p X' f
  rcases F.factor (C.comp p.mor f) with ⟨I, e, m, he, hm, hme⟩
  refine ⟨⟨X', I, e, he⟩, rfl, ⟨f, m, hme.symm⟩, rfl, ?_⟩
  intro q ψ h htop
  have hsq : C.comp m (C.comp e h) = C.comp ψ.bot q.mor := by
    rw [← C.comp_assoc, hme, C.comp_assoc, htop, ψ.comm]
  rcases F.orth q.mem hm (C.comp e h) ψ.bot hsq with ⟨w, hw1, hw2, hwuniq⟩
  refine ⟨w, hw1.symm, hw2, ?_⟩
  intro w' hw1' hw2'
  exact hwuniq w' hw1'.symm hw2'

/-! ### 2. OFS Pushout Closure, Opfibration, and Group-Object Reflection -/

private theorem ofs_pushout_isE (C : SmallCat) (F : OFS C)
    {X Y X' : C.Obj} {p : C.Hom X Y} (hp : F.isE p) (f : C.Hom X X')
    (po : Pushout C p f) : F.isE po.inr := by
  apply F.left_saturated
  intro A B m hm u v huv
  have hsq : C.comp m (C.comp u f) = C.comp (C.comp v po.inl) p := by
    rw [← C.comp_assoc, huv, C.comp_assoc, ← po.comm, ← C.comp_assoc]
  rcases F.orth hp hm (C.comp u f) (C.comp v po.inl) hsq with ⟨d₀, hd₀1, hd₀2, hd₀uniq⟩
  rcases po.univ d₀ u hd₀1 with ⟨d, hd1, hd2, hduniq⟩
  have hmd : C.comp m d = v := by
    have hcomm : C.comp (C.comp v po.inl) p = C.comp (C.comp v po.inr) f := by
      rw [C.comp_assoc, C.comp_assoc, po.comm]
    rcases po.univ (C.comp v po.inl) (C.comp v po.inr) hcomm with ⟨w, _, _, hwuniq⟩
    have h1 : C.comp m d = w := hwuniq (C.comp m d)
      (by rw [C.comp_assoc, hd1, hd₀2])
      (by rw [C.comp_assoc, hd2, huv])
    have h2 : v = w := hwuniq v rfl rfl
    exact h1.trans h2.symm
  refine ⟨d, hd2, hmd, ?_⟩
  intro d' hd'1 hd'2
  have hd'0 : C.comp d' po.inl = d₀ := by
    apply hd₀uniq
    · rw [C.comp_assoc, po.comm, ← C.comp_assoc, hd'1]
    · rw [← C.comp_assoc, hd'2]
  exact hduniq d' hd'0 hd'1

private theorem ofs_dom_opfibration (C : SmallCat) (F : OFS C) (hpo : HasPushouts C) :
    IsDomOpfibration C F.isE := by
  intro p X' f
  rcases hpo p.mor f with ⟨po⟩
  have hinr : F.isE po.inr := ofs_pushout_isE C F p.mem f po
  refine ⟨⟨X', po.apex, po.inr, hinr⟩, rfl, ⟨f, po.inl, po.comm.symm⟩, rfl, ?_⟩
  intro q ψ h htop
  have hcomm : C.comp ψ.bot p.mor = C.comp (C.comp q.mor h) f := by
    rw [← ψ.comm, ← htop, C.comp_assoc]
  rcases po.univ ψ.bot (C.comp q.mor h) hcomm with ⟨w, hw1, hw2, hwuniq⟩
  refine ⟨w, hw2.symm, hw1, ?_⟩
  intro w' hw1' hw2'
  exact hwuniq w' hw2' hw1'.symm

private theorem ofs_group_reflection (C : SmallCat) (F : OFS C) (hpo : HasPushouts C)
    (T : TerminalObj C) : HasGroupObjectReflection C T F.isE := by
  intro p
  rcases ofs_dom_opfibration C F hpo p T.one (T.bang p.dom) with ⟨gObj, hdom, η, _, hcoCart⟩
  refine ⟨gObj, hdom, η, ?_⟩
  intro q hq ψ
  have htop : C.comp (hdom ▸ hq ▸ C.id T.one) η.top = ψ.top := by
    have huniq : ∀ {A : C.Obj} (hA : A = T.one) (u v : C.Hom p.dom A), u = v := by
      intro A hA u v; cases hA; exact (T.uniq u).trans (T.uniq v).symm
    exact huniq hq _ _
  exact hcoCart q ψ (hdom ▸ hq ▸ C.id T.one) htop

/-! ### 3. 1-Categorical Groupoid Fibration (`pullbackGpd`) -/

private def gpdPullbackEquiv (G H : SmallGpd) (X : Type) (f : X → G.Obj) (h : H.Obj → X) :
    GpdHomOver H (pullbackGpd G f) h ≃ GpdHomOver H G (fun x => f (h x)) where
  toFun φ := ⟨φ.onHom, φ.map_id, φ.map_comp⟩
  invFun ψ := ⟨ψ.onHom, ψ.map_id, ψ.map_comp⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### 4. 1-Categorical Groupoid Opfibration (Higgins' Universal Groupoid `higginsGpd`) -/

private def evalHPath {G H : SmallGpd} {Y : Type} {f : G.Obj → Y} {h : Y → H.Obj}
    (φ : GpdHomOver G H (fun x => h (f x))) :
    ∀ {x y : Y}, HPath f x y → H.Hom (h x) (h y)
  | _, _, .nil y => H.id (h y)
  | _, _, .cons m rest => H.comp (evalHPath φ rest) (φ.onHom m)

private theorem evalHPath_sound {G H : SmallGpd} {Y : Type} {f : G.Obj → Y} {h : Y → H.Obj}
    (φ : GpdHomOver G H (fun x => h (f x))) :
    ∀ {x y : Y} {p q : HPath f x y}, HRel f p q → evalHPath φ p = evalHPath φ q := by
  intro x y p q hr
  induction hr with
  | id_step p =>
      change H.comp (evalHPath φ p) (φ.onHom (G.id _)) = evalHPath φ p
      rw [φ.map_id, H.comp_id]
  | comp_step m₂ m₁ p =>
      change H.comp (evalHPath φ p) (φ.onHom (G.comp m₂ m₁)) =
        H.comp (H.comp (evalHPath φ p) (φ.onHom m₂)) (φ.onHom m₁)
      rw [φ.map_comp, H.comp_assoc]
  | cong_cons m _ ih =>
      change H.comp (evalHPath φ _) (φ.onHom m) = H.comp (evalHPath φ _) (φ.onHom m)
      rw [ih]

private theorem evalHPath_append {G H : SmallGpd} {Y : Type} {f : G.Obj → Y} {h : Y → H.Obj}
    (φ : GpdHomOver G H (fun x => h (f x))) :
    ∀ {x y z : Y} (p : HPath f x y) (q : HPath f y z),
      evalHPath φ (p.append q) = H.comp (evalHPath φ q) (evalHPath φ p) := by
  intro x y z p q
  induction p with
  | nil _ => exact (H.comp_id _).symm
  | cons m rest ih =>
      change H.comp (evalHPath φ (rest.append q)) (φ.onHom m) =
        H.comp (evalHPath φ q) (H.comp (evalHPath φ rest) (φ.onHom m))
      rw [ih, H.comp_assoc]

private def higginsLift {G H : SmallGpd} {Y : Type} {f : G.Obj → Y} {h : Y → H.Obj}
    (φ : GpdHomOver G H (fun x => h (f x))) : GpdHomOver (higginsGpd G f) H h where
  onHom p := Quot.lift (evalHPath φ) (fun _ _ hr => evalHPath_sound φ hr) p
  map_id _ := rfl
  map_comp {a b c} q p := by
    induction p using Quot.ind with | _ p' =>
    induction q using Quot.ind with | _ q' =>
    exact evalHPath_append φ p' q'

private theorem gpdHomOver_ext {G H : SmallGpd} {u : G.Obj → H.Obj}
    {φ ψ : GpdHomOver G H u}
    (h : ∀ {a b : G.Obj} (m : G.Hom a b), φ.onHom m = ψ.onHom m) : φ = ψ := by
  cases φ; cases ψ
  congr 1
  funext a b m
  exact h m

private def gpdHigginsEquiv (G H : SmallGpd) (Y : Type) (f : G.Obj → Y) (h : Y → H.Obj) :
    GpdHomOver (higginsGpd G f) H h ≃ GpdHomOver G H (fun x => h (f x)) where
  toFun Φ := Φ.comp (higginsInj G f)
  invFun φ := higginsLift φ
  left_inv Φ := by
    apply gpdHomOver_ext
    intro x y p
    induction p using Quot.ind with | _ p' =>
    induction p' with
    | nil y => exact (Φ.map_id y).symm
    | cons m rest ih =>
        exact (congrArg (fun z => H.comp z (Φ.onHom (Quot.mk _ (HPath.cons m (.nil _))))) ih).trans
          (Φ.map_comp (Quot.mk _ rest) (Quot.mk _ (HPath.cons m (.nil _)))).symm
  right_inv φ := by
    apply gpdHomOver_ext
    intro a b m
    exact H.id_comp (φ.onHom m)

/-! ### 5. Positive Witness: Infinite Order of `freeLoopGen` (`ℤ` Homomorphism) -/

private def intGpd : SmallGpd where
  Obj := PUnit
  Hom _ _ := Int
  id _ := (0 : Int)
  comp a b := a + b
  inv a := -a
  id_comp _ := by omega
  comp_id _ := by omega
  comp_assoc _ _ _ := by omega
  inv_comp _ := by omega
  comp_inv _ := by omega

private def intervalToInt : GpdHomOver intervalGpd intGpd (fun _ => PUnit.unit) where
  onHom {a b} _ := match a, b with
    | false, false => (0 : Int)
    | true, true => (0 : Int)
    | false, true => (1 : Int)
    | true, false => (-1 : Int)
  map_id a := by cases a <;> rfl
  map_comp {a b c} _ _ := by cases a <;> cases b <;> cases c <;> rfl

private theorem freeLoopGen_infinite_order (n : Nat) (hn : n ≠ 0) :
    gpdPow (higginsGpd intervalGpd (fun _ => PUnit.unit)) freeLoopGen n ≠
      (higginsGpd intervalGpd (fun _ => PUnit.unit)).id PUnit.unit := by
  let Φ : GpdHomOver (higginsGpd intervalGpd (fun _ => PUnit.unit)) intGpd (fun _ => PUnit.unit) :=
    higginsLift intervalToInt
  have hpow : ∀ k : Nat,
      Φ.onHom (gpdPow (higginsGpd intervalGpd (fun _ => PUnit.unit)) freeLoopGen k) = (k : Int) := by
    intro k
    induction k with
    | zero => exact Φ.map_id PUnit.unit
    | succ k ih =>
        exact (Φ.map_comp freeLoopGen
          (gpdPow (higginsGpd intervalGpd (fun _ => PUnit.unit)) freeLoopGen k)).trans
          ((congrArg (fun z => (1 : Int) + z) ih).trans (by omega))
  intro heq
  have h0 : (n : Int) = 0 := by
    rw [← hpow n, heq, Φ.map_id PUnit.unit]
    rfl
  omega

/-! ### 6. Negative Witness: `dom : Arr_Mono(FinSet) → FinSet` is NOT a Fibration -/

private theorem mono_not_fibration : ¬ IsDomFibration finSetCat (@isMonoFin) := by
  intro hFib
  let p : ArrObj finSetCat (@isMonoFin) :=
    { dom := (1 : Nat)
      cod := (2 : Nat)
      mor := fun _ => (⟨0, by omega⟩ : Fin 2)
      mem := fun x y _ => by exact Fin.ext (by omega) }
  let f : finSetCat.Hom (2 : Nat) (1 : Nat) := fun _ => (⟨0, by omega⟩ : Fin 1)
  rcases hFib p (2 : Nat) f with ⟨p', hdom, φ, _, hCart⟩
  let q : ArrObj finSetCat (@isMonoFin) :=
    { dom := (0 : Nat)
      cod := (2 : Nat)
      mor := Fin.elim0
      mem := fun x => Fin.elim0 x }
  let ψ : ArrHom finSetCat q p :=
    { top := Fin.elim0
      bot := fun i => i
      comm := funext fun x => Fin.elim0 x }
  let h : finSetCat.Hom (0 : Nat) p'.dom := Fin.elim0
  have htop : finSetCat.comp φ.top h = ψ.top := funext fun x => Fin.elim0 x
  rcases hCart q ψ h htop with ⟨w, _, hw2, hwuniq⟩
  let x0 : Fin p'.dom := hdom ▸ (⟨0, by omega⟩ : Fin 2)
  let x1 : Fin p'.dom := hdom ▸ (⟨1, by omega⟩ : Fin 2)
  have hbot_mor : ∀ x : Fin p'.dom, φ.bot (p'.mor x) = (⟨0, by omega⟩ : Fin 2) := by
    intro x
    exact (congrFun φ.comm x).symm
  let w1 : finSetCat.Hom q.cod p'.cod := fun i => if i.val = 0 then p'.mor x0 else w i
  let w2 : finSetCat.Hom q.cod p'.cod := fun i => if i.val = 0 then p'.mor x1 else w i
  have hw1_eq : w1 = w := by
    apply hwuniq w1 (funext fun x => Fin.elim0 x)
    funext i
    change φ.bot (if i.val = 0 then p'.mor x0 else w i) = i
    split
    · rename_i hi
      rw [hbot_mor x0]
      exact Fin.ext hi.symm
    · exact congrFun hw2 i
  have hw2_eq : w2 = w := by
    apply hwuniq w2 (funext fun x => Fin.elim0 x)
    funext i
    change φ.bot (if i.val = 0 then p'.mor x1 else w i) = i
    split
    · rename_i hi
      rw [hbot_mor x1]
      exact Fin.ext hi.symm
    · exact congrFun hw2 i
  have hmor_eq : p'.mor x0 = p'.mor x1 := by
    have h12 : w1 (⟨0, by omega⟩ : Fin 2) = w2 (⟨0, by omega⟩ : Fin 2) := by rw [hw1_eq, hw2_eq]
    exact h12
  have hx_eq : x0 = x1 := p'.mem x0 x1 hmor_eq
  have hval : ∀ {m : Nat} (hd : m = 2),
      (hd ▸ (⟨0, by omega⟩ : Fin 2) : Fin m) = (hd ▸ (⟨1, by omega⟩ : Fin 2)) → (0 : Nat) = 1 := by
    intro m hd heq
    cases hd
    exact congrArg Fin.val heq
  exact Nat.noConfusion (hval hdom hx_eq)

/-! ### 7. Assembly of `OMA.S_mo_140747.main` -/

theorem proofMain :
    (∀ (C : SmallCat) (F : OFS C), IsDomFibration C F.isE) ∧
    (∀ (C : SmallCat) (F : OFS C), HasPushouts C →
      IsDomOpfibration C F.isE ∧
      (∀ (T : TerminalObj C), HasGroupObjectReflection C T F.isE)) ∧
    (∀ (G H : SmallGpd) (X : Type) (f : X → G.Obj) (h : H.Obj → X),
      Nonempty (GpdHomOver H (pullbackGpd G f) h ≃ GpdHomOver H G (fun x => f (h x)))) ∧
    (∀ (G H : SmallGpd) (Y : Type) (f : G.Obj → Y) (h : Y → H.Obj),
      Nonempty (GpdHomOver (higginsGpd G f) H h ≃ GpdHomOver G H (fun x => h (f x)))) ∧
    (∀ n : Nat, n ≠ 0 →
      gpdPow (higginsGpd intervalGpd (fun _ => PUnit.unit)) freeLoopGen n ≠
        (higginsGpd intervalGpd (fun _ => PUnit.unit)).id PUnit.unit) ∧
    (¬ IsDomFibration finSetCat (@isMonoFin)) :=
  ⟨ofs_dom_fibration,
   fun C F hpo => ⟨ofs_dom_opfibration C F hpo, ofs_group_reflection C F hpo⟩,
   fun G H X f h => ⟨gpdPullbackEquiv G H X f h⟩,
   fun G H Y f h => ⟨gpdHigginsEquiv G H Y f h⟩,
   freeLoopGen_infinite_order,
   mono_not_fibration⟩

end OMA.P_mo_140747

theorem OMA.solution : type_of% @OMA.S_mo_140747.main := OMA.P_mo_140747.proofMain
