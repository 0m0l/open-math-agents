import OMAStatements.S_mo_152341
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Quot
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Cases
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_152341

namespace OMA.P_mo_152341

/-! Section 1: basic simplicial facts -/

theorem ssetMap_ext {X Y : SSet} {f g : SSetMap X Y} (h : ∀ n x, f.app n x = g.app n x) :
    f = g := by
  obtain ⟨fa, _⟩ := f
  obtain ⟨ga, _⟩ := g
  have : fa = ga := funext fun n => funext fun x => h n x
  subst this; rfl

theorem sPShMap_ext {C : SmallCat} {X Y : sPSh C} {f g : sPShMap X Y}
    (h : ∀ c n x, (f.app c).app n x = (g.app c).app n x) : f = g := by
  obtain ⟨fa, _⟩ := f
  obtain ⟨ga, _⟩ := g
  have : fa = ga := funext fun c => ssetMap_ext (h c)
  subst this; rfl

theorem pshMap_ext {C : SmallCat} {F G : PSh C} {f g : PShMap F G}
    (h : ∀ c x, f.app c x = g.app c x) : f = g := by
  obtain ⟨fa, _⟩ := f
  obtain ⟨ga, _⟩ := g
  have : fa = ga := funext fun c => funext fun x => h c x
  subst this; rfl

theorem simplexHom_ext {m n : Nat} {θ φ : SimplexHom m n} (h : ∀ i, θ.toFun i = φ.toFun i) :
    θ = φ := by
  obtain ⟨a, _⟩ := θ
  obtain ⟨b, _⟩ := φ
  have : a = b := funext h
  subst this; rfl

def toZ (n : Nat) : SimplexHom n 0 := ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => Nat.le_refl _⟩
def vtx {n : Nat} (i : Fin (n + 1)) : SimplexHom 0 n := ⟨fun _ => i, fun _ => Nat.le_refl _⟩
def e0 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
def e1 : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩
def cst (m : Nat) (e : Fin 2) : SimplexHom m 1 := ⟨fun _ => e, fun _ => Nat.le_refl _⟩
def f0 (n : Nat) : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩

theorem hom_to_zero_eq {m : Nat} (θ φ : SimplexHom m 0) : θ = φ :=
  simplexHom_ext fun i => Fin.ext (by
    have := (θ.toFun i).isLt; have := (φ.toFun i).isLt; omega)

theorem map_map (X : SSet) {k m n : Nat} (θ : SimplexHom m n) (φ : SimplexHom k m) (x : X.obj n) :
    X.map φ (X.map θ x) = X.map (simplexComp θ φ) x := (X.map_comp θ φ x).symm

theorem map_zero_id (X : SSet) (θ : SimplexHom 0 0) (x : X.obj 0) : X.map θ x = x := by
  rw [hom_to_zero_eq θ (simplexId 0), X.map_id]

theorem map_vtx_toZ (X : SSet) {n : Nat} (i : Fin (n + 1)) (x : X.obj 0) :
    X.map (vtx i) (X.map (toZ n) x) = x := by
  rw [map_map, map_zero_id]

def TotDeg (Y : SSet) : Prop := ∀ n (y : Y.obj n), ∃ y0 : Y.obj 0, Y.map (toZ n) y0 = y

theorem totdeg_eq {Y : SSet} (hY : TotDeg Y) {n : Nat} (y : Y.obj n) (i : Fin (n + 1)) :
    Y.map (toZ n) (Y.map (vtx i) y) = y := by
  obtain ⟨y0, rfl⟩ := hY n y
  rw [map_vtx_toZ]

theorem totdeg_vtx {Y : SSet} (hY : TotDeg Y) {n : Nat} (y : Y.obj n) (i j : Fin (n + 1)) :
    Y.map (vtx i) y = Y.map (vtx j) y := by
  obtain ⟨y0, rfl⟩ := hY n y
  rw [map_vtx_toZ, map_vtx_toZ]

/-- the key vertex fact for a homotopy -/
theorem htpy_vertex {X Y : SSet} (hY : TotDeg Y) (H : SSetMap (ssetProd X (stdSimplex 1)) Y)
    (x : X.obj 0) : H.app 0 (x, cst 0 e0) = H.app 0 (x, cst 0 e1) := by
  have h0 := H.naturality (vtx (f0 1)) (X.map (toZ 1) x, simplexId 1)
  have h1 := H.naturality (vtx (⟨1, Nat.lt_succ_self 1⟩ : Fin 2)) (X.map (toZ 1) x, simplexId 1)
  have hx0 : X.map (vtx (f0 1)) (X.map (toZ 1) x) = x := map_vtx_toZ X _ x
  have hx1 : X.map (vtx (⟨1, Nat.lt_succ_self 1⟩ : Fin 2)) (X.map (toZ 1) x) = x := map_vtx_toZ X _ x
  have a0 : H.app 0 (X.map (vtx (f0 1)) (X.map (toZ 1) x), cst 0 e0) =
      Y.map (vtx (f0 1)) (H.app 1 (X.map (toZ 1) x, simplexId 1)) := h0
  have a1 : H.app 0 (X.map (vtx (⟨1, Nat.lt_succ_self 1⟩ : Fin 2)) (X.map (toZ 1) x), cst 0 e1) =
      Y.map (vtx (⟨1, Nat.lt_succ_self 1⟩ : Fin 2)) (H.app 1 (X.map (toZ 1) x, simplexId 1)) := h1
  rw [hx0] at a0
  rw [hx1] at a1
  rw [a0, a1, totdeg_vtx hY]

theorem simpHom_eq_of_totdeg {X Y : SSet} (hY : TotDeg Y) {f g : SSetMap X Y}
    (h : SimplicialHomotopic f g) : f = g := by
  obtain ⟨H, h0, h1⟩ := h
  subst h0; subst h1
  apply ssetMap_ext
  intro n x
  show H.app n (x, cst n e0) = H.app n (x, cst n e1)
  rw [← totdeg_eq hY (H.app n (x, cst n e0)) (f0 n), ← totdeg_eq hY (H.app n (x, cst n e1)) (f0 n)]
  have a0 : H.app 0 (X.map (vtx (f0 n)) x, cst 0 e0) = Y.map (vtx (f0 n)) (H.app n (x, cst n e0)) :=
    H.naturality (vtx (f0 n)) (x, cst n e0)
  have a1 : H.app 0 (X.map (vtx (f0 n)) x, cst 0 e1) = Y.map (vtx (f0 n)) (H.app n (x, cst n e1)) :=
    H.naturality (vtx (f0 n)) (x, cst n e1)
  rw [← a0, ← a1, htpy_vertex hY]

theorem hrel_eq_of_totdeg {X Y : SSet} (hY : TotDeg Y) {f g : SSetMap X Y}
    (h : HomotopyRel f g) : f = g := by
  induction h with
  | refl => rfl
  | step hs => exact simpHom_eq_of_totdeg hY hs
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem he_iff_bij {A B : SSet} (hA : TotDeg A) (hB : TotDeg B) (F : SSetMap A B) :
    IsHomotopyEquiv F ↔ Function.Bijective (F.app 0) := by
  constructor
  · rintro ⟨G, h1, h2⟩
    have e1 := hrel_eq_of_totdeg hA h1
    have e2 := hrel_eq_of_totdeg hB h2
    refine Function.bijective_iff_has_inverse.mpr ⟨G.app 0, fun a => ?_, fun b => ?_⟩
    · exact congrArg (fun k => SSetMap.app k 0 a) e1
    · exact congrArg (fun k => SSetMap.app k 0 b) e2
  · intro hb
    obtain ⟨g0, hl, hr⟩ := Function.bijective_iff_has_inverse.mp hb
    let G : SSetMap B A :=
      { app := fun n b => A.map (toZ n) (g0 (B.map (vtx (f0 n)) b))
        naturality := by
          intro m n θ b
          show A.map (toZ m) (g0 (B.map (vtx (f0 m)) (B.map θ b))) = A.map θ (A.map (toZ n) (g0 (B.map (vtx (f0 n)) b)))
          rw [map_map B θ (vtx (f0 m)) b, map_map A (toZ n) θ,
            hom_to_zero_eq (simplexComp (toZ n) θ) (toZ m),
            show simplexComp θ (vtx (f0 m)) = vtx (θ.toFun (f0 m)) from rfl,
            totdeg_vtx hB b (θ.toFun (f0 m)) (f0 n)] }
    refine ⟨G, ?_, ?_⟩
    · have : ssetComp G F = ssetId A := by
        apply ssetMap_ext
        intro n a
        show A.map (toZ n) (g0 (B.map (vtx (f0 n)) (F.app n a))) = a
        rw [← F.naturality, hl, totdeg_eq hA]
      rw [this]; exact HomotopyRel.refl _
    · have : ssetComp F G = ssetId B := by
        apply ssetMap_ext
        intro n b
        show F.app n (A.map (toZ n) (g0 (B.map (vtx (f0 n)) b))) = b
        rw [F.naturality, hr, totdeg_eq hB]
      rw [this]; exact HomotopyRel.refl _

/-! whiskering -/

theorem hrel_comp_left {X Y W : SSet} (k : SSetMap Y W) {a b : SSetMap X Y}
    (h : HomotopyRel a b) : HomotopyRel (ssetComp k a) (ssetComp k b) := by
  induction h with
  | refl => exact HomotopyRel.refl _
  | step hs =>
    obtain ⟨H, h0, h1⟩ := hs
    subst h0; subst h1
    exact HomotopyRel.step ⟨ssetComp k H, rfl, rfl⟩
  | symm _ ih => exact HomotopyRel.symm ih
  | trans _ _ ih1 ih2 => exact HomotopyRel.trans ih1 ih2

def prodMapLeft {W X : SSet} (k : SSetMap W X) (K : SSet) :
    SSetMap (ssetProd W K) (ssetProd X K) where
  app := fun n p => (k.app n p.1, p.2)
  naturality := fun θ p => Prod.ext (k.naturality θ p.1) rfl

theorem hrel_comp_right {X Y W : SSet} (k : SSetMap W X) {a b : SSetMap X Y}
    (h : HomotopyRel a b) : HomotopyRel (ssetComp a k) (ssetComp b k) := by
  induction h with
  | refl => exact HomotopyRel.refl _
  | step hs =>
    obtain ⟨H, h0, h1⟩ := hs
    subst h0; subst h1
    exact HomotopyRel.step ⟨ssetComp H (prodMapLeft k _), rfl, rfl⟩
  | symm _ ih => exact HomotopyRel.symm ih
  | trans _ _ ih1 ih2 => exact HomotopyRel.trans ih1 ih2

theorem he_comp {X Y Z : SSet} {f : SSetMap X Y} {g : SSetMap Y Z}
    (hf : IsHomotopyEquiv f) (hg : IsHomotopyEquiv g) : IsHomotopyEquiv (ssetComp g f) := by
  obtain ⟨f', hf1, hf2⟩ := hf
  obtain ⟨g', hg1, hg2⟩ := hg
  refine ⟨ssetComp f' g', ?_, ?_⟩
  · have h1 : HomotopyRel (ssetComp f' (ssetComp (ssetComp g' g) f)) (ssetComp f' (ssetComp (ssetId Y) f)) :=
      hrel_comp_left f' (hrel_comp_right f hg1)
    exact HomotopyRel.trans h1 hf1
  · have h1 : HomotopyRel (ssetComp g (ssetComp (ssetComp f f') g')) (ssetComp g (ssetComp (ssetId Y) g')) :=
      hrel_comp_left g (hrel_comp_right g' hf2)
    exact HomotopyRel.trans h1 hg2

theorem he_of_eq_id {X Y : SSet} (f : SSetMap X Y) (g : SSetMap Y X)
    (h1 : ssetComp g f = ssetId X) (h2 : ssetComp f g = ssetId Y) : IsHomotopyEquiv f :=
  ⟨g, h1 ▸ HomotopyRel.refl _, h2 ▸ HomotopyRel.refl _⟩

/-! π₀ facts -/

def d0' : SimplexHom 0 1 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ }
def d1' : SimplexHom 0 1 := { toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩, mono := fun _ => Nat.le_refl _ }

theorem pi0_step {X Y : SSet} {a b : SSetMap X Y} (h : SimplicialHomotopic a b) (x : X.obj 0) :
    Quot.mk (Pi0Rel Y) (a.app 0 x) = Quot.mk (Pi0Rel Y) (b.app 0 x) := by
  obtain ⟨H, h0, h1⟩ := h
  subst h0; subst h1
  apply Quot.sound
  refine ⟨H.app 1 (X.map (toZ 1) x, simplexId 1), ?_, ?_⟩
  · have := H.naturality d0' (X.map (toZ 1) x, simplexId 1)
    have hx : X.map d0' (X.map (toZ 1) x) = x := by rw [map_map, map_zero_id]
    have h2 : H.app 0 (X.map d0' (X.map (toZ 1) x), cst 0 e0) =
        Y.map d0' (H.app 1 (X.map (toZ 1) x, simplexId 1)) := this
    rw [hx] at h2
    exact h2.symm
  · have := H.naturality d1' (X.map (toZ 1) x, simplexId 1)
    have hx : X.map d1' (X.map (toZ 1) x) = x := by rw [map_map, map_zero_id]
    have h2 : H.app 0 (X.map d1' (X.map (toZ 1) x), cst 0 e1) =
        Y.map d1' (H.app 1 (X.map (toZ 1) x, simplexId 1)) := this
    rw [hx] at h2
    exact h2.symm

theorem pi0_hrel {X Y : SSet} {a b : SSetMap X Y} (h : HomotopyRel a b) :
    pi0Map a = pi0Map b := by
  induction h with
  | refl => rfl
  | step hs => funext q; induction q using Quot.ind; exact pi0_step hs _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem pi0_comp {X Y Z : SSet} (f : SSetMap X Y) (g : SSetMap Y Z) (q : Pi0 X) :
    pi0Map (ssetComp g f) q = pi0Map g (pi0Map f q) := by
  induction q using Quot.ind; rfl

theorem pi0_id {X : SSet} (q : Pi0 X) : pi0Map (ssetId X) q = q := by
  induction q using Quot.ind; rfl

theorem he_pi0_bij {X Y : SSet} {f : SSetMap X Y} (h : IsHomotopyEquiv f) :
    Function.Bijective (pi0Map f) := by
  obtain ⟨g, h1, h2⟩ := h
  refine Function.bijective_iff_has_inverse.mpr ⟨pi0Map g, fun q => ?_, fun q => ?_⟩
  · rw [← pi0_comp, pi0_hrel h1, pi0_id]
  · rw [← pi0_comp, pi0_hrel h2, pi0_id]


/-! Section 2: mapping spaces into discrete presheaves -/

def edge0 {n : Nat} (j : Fin (n + 1)) : SimplexHom 1 n :=
  ⟨fun k => if k.val = 0 then ⟨0, Nat.zero_lt_succ n⟩ else j, by
    intro i k hik
    by_cases hi : i.val = 0
    · simp only [hi, if_true]; exact Nat.zero_le _
    · have hk : ¬ k.val = 0 := by omega
      simp only [hi, hk, if_false]; exact Nat.le_refl _⟩

theorem edge0_d0 {n : Nat} (j : Fin (n + 1)) : simplexComp (edge0 j) d0' = vtx (f0 n) :=
  simplexHom_ext fun _ => rfl

theorem edge0_d1 {n : Nat} (j : Fin (n + 1)) : simplexComp (edge0 j) d1' = vtx j :=
  simplexHom_ext fun _ => rfl

theorem vtx_eta {n : Nat} (v : SimplexHom 0 n) : v = vtx (v.toFun (f0 0)) :=
  simplexHom_ext fun i => by
    have : i = f0 0 := Fin.ext (by have := i.isLt; show i.val = 0; omega)
    rw [this]; rfl

/-- vertex values of a map into a discrete simplicial set do not depend on the simplex coordinate -/
theorem disc_vertex {A : SSet} {B : Type} {n : Nat}
    (ψ : SSetMap (ssetProd A (stdSimplex n)) (discSSet B)) (a : A.obj 0) (v : SimplexHom 0 n) :
    ψ.app 0 (a, v) = ψ.app 0 (a, vtx (f0 n)) := by
  rw [vtx_eta v]
  have h0 : ψ.app 0 (A.map d0' (A.map (toZ 1) a), simplexComp (edge0 (v.toFun (f0 0))) d0') =
      ψ.app 1 (A.map (toZ 1) a, edge0 (v.toFun (f0 0))) :=
    ψ.naturality d0' (A.map (toZ 1) a, edge0 (v.toFun (f0 0)))
  have h1 : ψ.app 0 (A.map d1' (A.map (toZ 1) a), simplexComp (edge0 (v.toFun (f0 0))) d1') =
      ψ.app 1 (A.map (toZ 1) a, edge0 (v.toFun (f0 0))) :=
    ψ.naturality d1' (A.map (toZ 1) a, edge0 (v.toFun (f0 0)))
  rw [edge0_d0, map_map, map_zero_id] at h0
  rw [edge0_d1, map_map, map_zero_id] at h1
  rw [h1, h0]

theorem disc_indep {A : SSet} {B : Type} {n : Nat}
    (ψ : SSetMap (ssetProd A (stdSimplex n)) (discSSet B)) {m : Nat} (a : A.obj m)
    (s : SimplexHom m n) : ψ.app m (a, s) = ψ.app 0 (A.map (vtx (f0 m)) a, vtx (f0 n)) := by
  have h : ψ.app 0 (A.map (vtx (f0 m)) a, simplexComp s (vtx (f0 m))) = ψ.app m (a, s) :=
    ψ.naturality (vtx (f0 m)) (a, s)
  rw [← h, disc_vertex]

theorem totdeg_sHom_disc {C : SmallCat} (X : sPSh C) (G : PSh C) :
    TotDeg (sHom X (discSPSh G)) := by
  intro n φ
  refine ⟨(sHom X (discSPSh G)).map (vtx (f0 n)) φ, ?_⟩
  apply sPShMap_ext
  intro c m p
  show (φ.app c).app m (p.1, simplexComp (vtx (f0 n)) (simplexComp (toZ n) p.2)) = (φ.app c).app m (p.1, p.2)
  rw [disc_indep (φ.app c) p.1, disc_indep (φ.app c) p.1 p.2]

/-- Pi0 vertices of one simplex are all related to vertex 0 -/
theorem vtx_pi0 (X : SSet) {m : Nat} (x : X.obj m) (v : SimplexHom 0 m) :
    Quot.mk (Pi0Rel X) (X.map v x) = Quot.mk (Pi0Rel X) (X.map (vtx (f0 m)) x) := by
  rw [vtx_eta v]
  symm
  apply Quot.sound
  refine ⟨X.map (edge0 (v.toFun (f0 0))) x, ?_, ?_⟩
  · show X.map d0' (X.map (edge0 (v.toFun (f0 0))) x) = _
    rw [map_map, edge0_d0]
  · show X.map d1' (X.map (edge0 (v.toFun (f0 0))) x) = _
    rw [map_map, edge0_d1]

def Ephi {C : SmallCat} {X : sPSh C} {G : PSh C} (φ : (sHom X (discSPSh G)).obj 0) :
    PShMap (pi0PSh X) G where
  app := fun c => Quot.lift (fun x => (φ.app c).app 0 (x, toZ 0)) (by
    intro x y ⟨e, hx, hy⟩
    subst hx; subst hy
    exact ((φ.app c).naturality d0' (e, toZ 1)).trans ((φ.app c).naturality d1' (e, toZ 1)).symm)
  naturality := by
    intro c d g q
    induction q using Quot.ind with
    | _ x =>
      exact congrArg (fun (k : SSetMap ((sPShTensor X (stdSimplex 0)).obj c) ((discSPSh G).obj d)) =>
        k.app 0 (x, toZ 0)) (φ.naturality g)

def Einv {C : SmallCat} {X : sPSh C} {G : PSh C} (h : PShMap (pi0PSh X) G) :
    (sHom X (discSPSh G)).obj 0 where
  app := fun c =>
    { app := fun m p => h.app c (Quot.mk _ ((X.obj c).map (vtx (f0 m)) p.1))
      naturality := by
        intro m n θ p
        show h.app c (Quot.mk _ ((X.obj c).map (vtx (f0 m)) ((X.obj c).map θ p.1))) =
          h.app c (Quot.mk _ ((X.obj c).map (vtx (f0 n)) p.1))
        rw [map_map, vtx_pi0] }
  naturality := by
    intro c d g
    apply ssetMap_ext
    intro n p
    show h.app d (Quot.mk _ ((X.obj d).map (vtx (f0 n)) ((X.map g).app n p.1))) =
      G.map g (h.app c (Quot.mk _ ((X.obj c).map (vtx (f0 n)) p.1)))
    rw [← (X.map g).naturality]
    exact h.naturality g (Quot.mk _ ((X.obj c).map (vtx (f0 n)) p.1))

def Eequiv {C : SmallCat} (X : sPSh C) (G : PSh C) :
    (sHom X (discSPSh G)).obj 0 ≃ PShMap (pi0PSh X) G where
  toFun := Ephi
  invFun := Einv
  left_inv := by
    intro φ
    apply sPShMap_ext
    intro c m p
    show (φ.app c).app 0 ((X.obj c).map (vtx (f0 m)) p.1, toZ 0) = (φ.app c).app m p
    have h2 : (φ.app c).app 0 ((X.obj c).map (vtx (f0 m)) p.1, simplexComp p.2 (vtx (f0 m))) =
        (φ.app c).app m p := (φ.app c).naturality (vtx (f0 m)) p
    rw [hom_to_zero_eq (simplexComp p.2 (vtx (f0 m))) (toZ 0)] at h2
    exact h2
  right_inv := by
    intro h
    apply pshMap_ext
    intro c q
    induction q using Quot.ind with
    | _ x =>
      show h.app c (Quot.mk _ ((X.obj c).map (vtx (f0 0)) x)) = h.app c (Quot.mk _ x)
      rw [map_zero_id]

theorem bij_transfer {α β γ δ : Type} {e1 : β → δ} {e2 : α → γ} (h1 : Function.Bijective e1)
    (h2 : Function.Bijective e2) {Φ : α → β} {Ψ : γ → δ} (hsq : ∀ a, e1 (Φ a) = Ψ (e2 a)) :
    Function.Bijective Φ ↔ Function.Bijective Ψ := by
  have hc : e1 ∘ Φ = Ψ ∘ e2 := funext hsq
  constructor
  · intro hΦ
    have : Function.Bijective (Ψ ∘ e2) := hc ▸ h1.comp hΦ
    exact (Function.Bijective.of_comp_iff Ψ h2).mp this
  · intro hΨ
    have : Function.Bijective (e1 ∘ Φ) := hc ▸ hΨ.comp h2
    exact (Function.Bijective.of_comp_iff' h1 Φ).mp this

/-- D f G : precomposition with `f` is a bijection on maps into `G` -/
def DBij {C : SmallCat} {F F' : PSh C} (f : PShMap F F') (G : PSh C) : Prop :=
  Function.Bijective (fun h : PShMap F' G => pshComp h f)

theorem disc_bridge {C : SmallCat} {X Y : sPSh C} (f : sPShMap X Y) (G : PSh C) :
    IsHomotopyEquiv (sHomPrecomp f (discSPSh G)) ↔ DBij (pi0PShMap f) G := by
  rw [he_iff_bij (totdeg_sHom_disc Y G) (totdeg_sHom_disc X G)]
  refine bij_transfer (Eequiv X G).bijective (Eequiv Y G).bijective ?_
  intro φ
  apply pshMap_ext
  intro c q
  induction q using Quot.ind with
  | _ x => rfl

/-! discrete presheaves: π₀ of a discrete simplicial presheaf -/

def iotaP {C : SmallCat} (P : PSh C) : PShMap P (pi0PSh (discSPSh P)) where
  app := fun _ x => Quot.mk _ x
  naturality := fun _ _ => rfl

def iotaInv {C : SmallCat} {P G : PSh C} (k : PShMap P G) : PShMap (pi0PSh (discSPSh P)) G where
  app := fun c => Quot.lift (k.app c) (by
    intro x y ⟨e, hx, hy⟩
    have hx' : e = x := hx
    have hy' : e = y := hy
    rw [← hx', ← hy'])
  naturality := by
    intro c d g q
    induction q using Quot.ind with
    | _ x => exact k.naturality g x

def iotaEquiv {C : SmallCat} (P G : PSh C) : PShMap (pi0PSh (discSPSh P)) G ≃ PShMap P G where
  toFun := fun h => pshComp h (iotaP P)
  invFun := iotaInv
  left_inv := by
    intro h; apply pshMap_ext; intro c q
    induction q using Quot.ind with
    | _ x => rfl
  right_inv := by
    intro k; apply pshMap_ext; intro c x; rfl

theorem disc_bridge2 {C : SmallCat} {P P' : PSh C} (f : PShMap P P') (G : PSh C) :
    IsHomotopyEquiv (sHomPrecomp (discSPShMap f) (discSPSh G)) ↔ DBij f G := by
  rw [disc_bridge]
  refine bij_transfer (iotaEquiv P G).bijective (iotaEquiv P' G).bijective ?_
  intro h
  apply pshMap_ext
  intro c x; rfl

theorem dbij_of_iso {C : SmallCat} {F F' : PSh C} {f : PShMap F F'} (hf : IsPShIso f) (G : PSh C) :
    DBij f G := by
  obtain ⟨g, h1, h2⟩ := hf
  refine Function.bijective_iff_has_inverse.mpr ⟨fun k => pshComp k g, fun h => ?_, fun k => ?_⟩
  · show pshComp (pshComp h f) g = h
    have : pshComp (pshComp h f) g = pshComp h (pshComp f g) := rfl
    rw [this, h2]; rfl
  · show pshComp (pshComp k g) f = k
    have : pshComp (pshComp k g) f = pshComp k (pshComp g f) := rfl
    rw [this, h1]; rfl

/-- a natural map that is objectwise bijective is an isomorphism -/
theorem iso_of_bij {C : SmallCat} {F G : PSh C} (f : PShMap F G)
    (hb : ∀ c, Function.Bijective (f.app c)) : IsPShIso f := by
  let inv := fun c => Function.surjInv (hb c).2
  have hr : ∀ c y, f.app c (inv c y) = y := fun c => Function.surjInv_eq (hb c).2
  have hl : ∀ c x, inv c (f.app c x) = x := fun c => Function.leftInverse_surjInv (hb c)
  refine ⟨⟨inv, ?_⟩, ?_, ?_⟩
  · intro c d g y
    apply (hb d).1
    rw [hr, f.naturality, hr]
  · apply pshMap_ext; intro c x; exact hl c x
  · apply pshMap_ext; intro c y; exact hr c y

theorem objSHE_pi0_iso {C : SmallCat} {X Y : sPSh C} {f : sPShMap X Y}
    (hf : IsObjectwiseSHE f) : IsPShIso (pi0PShMap f) :=
  iso_of_bij _ fun c => he_pi0_bij (hf c)


/-! Section 3: sheaves and the plus construction -/

theorem sieve_ext {C : SmallCat} {c : C.Obj} {S T : Sieve C c}
    (h : ∀ d (g : C.Hom d c), S.mem g ↔ T.mem g) : S = T := by
  obtain ⟨m1, _⟩ := S
  obtain ⟨m2, _⟩ := T
  have : (fun d => @m1 d) = (fun d => @m2 d) := by
    funext d; funext g; exact propext (h d g)
  have h2 : @m1 = @m2 := this
  subst h2; rfl

section SheafTheory

variable {site : Site}

theorem J_mono {c : site.C.Obj} {R S : Sieve site.C c} (hR : site.top.J c R)
    (h : ∀ d (g : site.C.Hom d c), R.mem g → S.mem g) : site.top.J c S := by
  apply site.top.transitive hR
  intro d g hg
  have : sievePullback S g = maxSieve site.C d :=
    sieve_ext fun e k => ⟨fun _ => trivial, fun _ => S.downward (h d g hg) k⟩
  rw [this]; exact site.top.maximal d

def sieveInter {C : SmallCat} {c : C.Obj} (R1 R2 : Sieve C c) : Sieve C c where
  mem := fun g => R1.mem g ∧ R2.mem g
  downward := fun h k => ⟨R1.downward h.1 k, R2.downward h.2 k⟩

theorem J_inter {c : site.C.Obj} {R1 R2 : Sieve site.C c} (h1 : site.top.J c R1)
    (h2 : site.top.J c R2) : site.top.J c (sieveInter R1 R2) := by
  apply site.top.transitive h1
  intro d g hg
  exact J_mono (site.top.stable h2 g) (fun e k hk => ⟨R1.downward hg k, hk⟩)

theorem plusRel_equiv (F : PSh site.C) (c : site.C.Obj) : Equivalence (PlusRel site F c) where
  refl a := ⟨a.sieve, a.cover, fun _ h => h, fun _ h => h, fun _ _ _ _ => rfl⟩
  symm := fun ⟨R, hR, ha, hb, he⟩ =>
    ⟨R, hR, hb, ha, fun g hb' ha' hr => (he g ha' hb' hr).symm⟩
  trans := fun ⟨R1, hR1, ha1, hb1, he1⟩ ⟨R2, hR2, ha2, hb2, he2⟩ =>
    ⟨sieveInter R1 R2, J_inter hR1 hR2, fun g hg => ha1 g hg.1, fun g hg => hb2 g hg.2,
      fun g ha hc hg => (he1 g ha (hb1 g hg.1) hg.1).trans (he2 g (hb1 g hg.1) hc hg.2)⟩

theorem plus_exact {F : PSh site.C} {c : site.C.Obj} {a b : MatchingPair site F c}
    (h : Quot.mk (PlusRel site F c) a = Quot.mk (PlusRel site F c) b) : PlusRel site F c a b :=
  (plusRel_equiv F c).eqvGen_iff.mp (Quot.eqvGen_exact h)

def yfam (F : PSh site.C) {c : site.C.Obj} (x : F.obj c) :
    PShMap (sievePSh (maxSieve site.C c)) F where
  app := fun _ g => F.map g.1 x
  naturality := fun h g => F.map_comp g.1 h x

def eta (F : PSh site.C) : PShMap F (plusPSh site F) where
  app := fun c x => Quot.mk _ ⟨maxSieve site.C c, site.top.maximal c, yfam F x⟩
  naturality := by
    intro c d g x
    show Quot.mk _ _ = Quot.mk _ (pullbackMatching g _)
    apply Quot.sound
    refine ⟨maxSieve site.C d, site.top.maximal d, fun _ _ => trivial, fun _ _ => trivial, ?_⟩
    intro e h _ _ _
    exact (F.map_comp g h x).symm

theorem eta_locInj (F : PSh site.C) : IsLocallyInjective site (eta F) := by
  intro c x y hxy
  obtain ⟨R, hR, _, _, he⟩ := plus_exact hxy
  exact J_mono hR fun d g hg => he g trivial trivial hg

theorem eta_locSurj (F : PSh site.C) : IsLocallySurjective site (eta F) := by
  intro c q
  induction q using Quot.ind with
  | _ a =>
    refine J_mono a.cover (fun d g hg => ⟨a.family.app d ⟨g, hg⟩, ?_⟩)
    show Quot.mk _ _ = Quot.mk _ (pullbackMatching g a)
    apply Quot.sound
    refine ⟨maxSieve site.C d, site.top.maximal d, fun _ _ => trivial,
      fun h _ => a.sieve.downward hg h, ?_⟩
    intro e h _ hb _
    exact (a.family.naturality h ⟨g, hg⟩).symm

theorem locInj_comp {F G H : PSh site.C} (f : PShMap F G) (g : PShMap G H)
    (hf : IsLocallyInjective site f) (hg : IsLocallyInjective site g) :
    IsLocallyInjective site (pshComp g f) := by
  intro c x y hxy
  apply site.top.transitive (hg c (f.app c x) (f.app c y) hxy)
  intro d k hk
  have hk' : G.map k (f.app c x) = G.map k (f.app c y) := hk
  have : f.app d (F.map k x) = f.app d (F.map k y) := by rw [f.naturality, f.naturality]; exact hk'
  refine J_mono (hf d _ _ this) ?_
  intro e l hl
  have hl' : F.map l (F.map k x) = F.map l (F.map k y) := hl
  show F.map (site.C.comp k l) x = F.map (site.C.comp k l) y
  rw [F.map_comp, F.map_comp]; exact hl'

theorem locSurj_comp {F G H : PSh site.C} (f : PShMap F G) (g : PShMap G H)
    (hf : IsLocallySurjective site f) (hg : IsLocallySurjective site g) :
    IsLocallySurjective site (pshComp g f) := by
  intro c z
  apply site.top.transitive (hg c z)
  intro d k hk
  obtain ⟨w, hw⟩ := hk
  refine J_mono (hf d w) ?_
  intro e l hl
  obtain ⟨v, hv⟩ := hl
  exact ⟨v, by
    show g.app e (f.app e v) = H.map (site.C.comp k l) z
    rw [hv, g.naturality, hw, H.map_comp]⟩

theorem locBij_comp {F G H : PSh site.C} (f : PShMap F G) (g : PShMap G H)
    (hf : IsLocallyBijective site f) (hg : IsLocallyBijective site g) :
    IsLocallyBijective site (pshComp g f) :=
  ⟨locInj_comp f g hf.1 hg.1, locSurj_comp f g hf.2 hg.2⟩

def eta2 (F : PSh site.C) : PShMap F (sheafify site F) := pshComp (eta (plusPSh site F)) (eta F)

theorem eta2_locBij (F : PSh site.C) : IsLocallyBijective site (eta2 F) :=
  locBij_comp _ _ ⟨eta_locInj F, eta_locSurj F⟩ ⟨eta_locInj _, eta_locSurj _⟩

/-! separation and gluing -/

def IsSep (F : PSh site.C) : Prop :=
  ∀ (c : site.C.Obj) (S : Sieve site.C c), site.top.J c S → ∀ x y : F.obj c,
    (∀ d (g : site.C.Hom d c), S.mem g → F.map g x = F.map g y) → x = y

def restrFam {F : PSh site.C} {c : site.C.Obj} (S : Sieve site.C c) (x : F.obj c) :
    PShMap (sievePSh S) F where
  app := fun _ g => F.map g.1 x
  naturality := fun h g => F.map_comp g.1 h x

theorem sheaf_sep {F : PSh site.C} (hF : IsSheaf site F) : IsSep F := by
  intro c S hS x y h
  exact (hF c S hS (restrFam S x)).2 x y fun d g => h d g.1 g.2

theorem plus_sep (F : PSh site.C) : IsSep (plusPSh site F) := by
  intro c S hS q1 q2 h
  induction q1 using Quot.ind with
  | _ a =>
  induction q2 using Quot.ind with
  | _ b =>
  apply Quot.sound
  let T : Sieve site.C c :=
    { mem := fun {d} k => ∃ (ha : a.sieve.mem k) (hb : b.sieve.mem k),
        a.family.app d ⟨k, ha⟩ = b.family.app d ⟨k, hb⟩
      downward := by
        intro d e k hk l
        obtain ⟨ha, hb, he⟩ := hk
        refine ⟨a.sieve.downward ha l, b.sieve.downward hb l, ?_⟩
        have h1 := a.family.naturality l ⟨k, ha⟩
        have h2 := b.family.naturality l ⟨k, hb⟩
        exact h1.trans ((congrArg (F.map l) he).trans h2.symm) }
  refine ⟨T, ?_, fun g hg => hg.1, fun g hg => hg.2.1, fun g ha hb hg => ?_⟩
  · apply site.top.transitive hS
    intro d g hg
    have h' : Quot.mk (PlusRel site F d) (pullbackMatching g a) =
        Quot.mk (PlusRel site F d) (pullbackMatching g b) := h d g hg
    obtain ⟨R, hR, hRa, hRb, he⟩ := plus_exact h'
    exact J_mono hR (fun e k hk => ⟨hRa k hk, hRb k hk, he k (hRa k hk) (hRb k hk) hk⟩)
  · obtain ⟨_, _, he⟩ := hg
    exact he

section Glue

variable {F : PSh site.C} {c : site.C.Obj} (S : Sieve site.C c)
  (rep : ∀ {d : site.C.Obj} (g : site.C.Hom d c), S.mem g → MatchingPair site F d)

structure Dec {e : site.C.Obj} (k : site.C.Hom e c) : Type where
  d : site.C.Obj
  g : site.C.Hom d c
  hg : S.mem g
  h : site.C.Hom e d
  eq : site.C.comp g h = k
  hh : (rep g hg).sieve.mem h

def decVal {e : site.C.Obj} {k : site.C.Hom e c} (D : Dec S rep k) : F.obj e :=
  (rep D.g D.hg).family.app e ⟨D.h, D.hh⟩

def decRestr {e e' : site.C.Obj} {k : site.C.Hom e c} (D : Dec S rep k) (l : site.C.Hom e' e) :
    Dec S rep (site.C.comp k l) :=
  ⟨D.d, D.g, D.hg, site.C.comp D.h l, by rw [← site.C.assoc, D.eq],
    (rep D.g D.hg).sieve.downward D.hh l⟩

def decSieve : Sieve site.C c where
  mem := fun k => Nonempty (Dec S rep k)
  downward := fun ⟨D⟩ l => ⟨decRestr S rep D l⟩

noncomputable def decFam (hW : ∀ {e : site.C.Obj} {k : site.C.Hom e c} (D1 D2 : Dec S rep k),
    decVal S rep D1 = decVal S rep D2) : PShMap (sievePSh (decSieve S rep)) F where
  app := fun e k => decVal S rep (Classical.choice k.2)
  naturality := by
    intro e e' l k
    refine (hW (k := site.C.comp k.1 l) _ (decRestr S rep (Classical.choice k.2) l)).trans ?_
    exact (rep (Classical.choice k.2).g (Classical.choice k.2).hg).family.naturality l
      ⟨(Classical.choice k.2).h, (Classical.choice k.2).hh⟩

end Glue

theorem plus_glue {F : PSh site.C} (hF : IsSep F) (c : site.C.Obj) (S : Sieve site.C c)
    (hS : site.top.J c S) (m : PShMap (sievePSh S) (plusPSh site F)) :
    ∃ q : (plusPSh site F).obj c, ∀ (d : site.C.Obj) (g : (sievePSh S).obj d),
      (plusPSh site F).map g.1 q = m.app d g := by
  let rep : ∀ {d : site.C.Obj} (g : site.C.Hom d c), S.mem g → MatchingPair site F d :=
    fun {d} g hg => Quot.out (r := PlusRel site F d) (m.app d ⟨g, hg⟩)
  have hrep : ∀ {d : site.C.Obj} (g : site.C.Hom d c) (hg : S.mem g),
      Quot.mk (PlusRel site F d) (rep g hg) = m.app d ⟨g, hg⟩ := fun g hg => Quot.out_eq _
  have hW : ∀ {e : site.C.Obj} {k : site.C.Hom e c} (D1 D2 : Dec S rep k),
      decVal S rep D1 = decVal S rep D2 := by
    intro e k D1 D2
    have k1 : (plusPSh site F).map D1.h (m.app D1.d ⟨D1.g, D1.hg⟩) =
        m.app e ⟨site.C.comp D1.g D1.h, S.downward D1.hg D1.h⟩ := (m.naturality D1.h ⟨D1.g, D1.hg⟩).symm
    have k2 : (plusPSh site F).map D2.h (m.app D2.d ⟨D2.g, D2.hg⟩) =
        m.app e ⟨site.C.comp D2.g D2.h, S.downward D2.hg D2.h⟩ := (m.naturality D2.h ⟨D2.g, D2.hg⟩).symm
    have k3 : (⟨site.C.comp D1.g D1.h, S.downward D1.hg D1.h⟩ : (sievePSh S).obj e) =
        ⟨site.C.comp D2.g D2.h, S.downward D2.hg D2.h⟩ := Subtype.ext (D1.eq.trans D2.eq.symm)
    rw [k3, ← k2, ← hrep, ← hrep] at k1
    have k4 : Quot.mk (PlusRel site F e) (pullbackMatching D1.h (rep D1.g D1.hg)) =
        Quot.mk (PlusRel site F e) (pullbackMatching D2.h (rep D2.g D2.hg)) := k1
    obtain ⟨R, hR, hRa, hRb, he⟩ := plus_exact k4
    apply hF e R hR
    intro f r hr
    have n1 := ((rep D1.g D1.hg).family.naturality r ⟨D1.h, D1.hh⟩)
    have n2 := ((rep D2.g D2.hg).family.naturality r ⟨D2.h, D2.hh⟩)
    show F.map r ((rep D1.g D1.hg).family.app e ⟨D1.h, D1.hh⟩) =
      F.map r ((rep D2.g D2.hg).family.app e ⟨D2.h, D2.hh⟩)
    rw [← n1, ← n2]
    exact he r (hRa r hr) (hRb r hr) hr
  have hT : site.top.J c (decSieve S rep) := by
    apply site.top.transitive hS
    intro d g hg
    exact J_mono (rep g hg).cover (fun e k hk => ⟨⟨d, g, hg, k, rfl, hk⟩⟩)
  refine ⟨Quot.mk _ ⟨decSieve S rep, hT, decFam S rep hW⟩, ?_⟩
  intro d g
  obtain ⟨g, hg⟩ := g
  rw [← hrep g hg]
  show Quot.mk _ (pullbackMatching g _) = Quot.mk _ _
  apply Quot.sound
  refine ⟨(rep g hg).sieve, (rep g hg).cover, fun k hk => ⟨⟨d, g, hg, k, rfl, hk⟩⟩,
    fun k hk => hk, ?_⟩
  intro e k ha hb _
  exact hW _ ⟨d, g, hg, k, rfl, hb⟩

theorem sheafify_sheaf (F : PSh site.C) : IsSheaf site (sheafify site F) := by
  intro c S hS m
  exact ⟨plus_glue (plus_sep F) c S hS m,
    fun x y h => plus_sep (plusPSh site F) c S hS x y (fun d g hg => h d ⟨g, hg⟩)⟩

/-! Yoneda and the sheaf condition -/

def yonMap {F : PSh site.C} {c : site.C.Obj} (x : F.obj c) : PShMap (yoneda site.C c) F where
  app := fun _ g => F.map g x
  naturality := fun g h => F.map_comp h g x

theorem yoneda_app {F : PSh site.C} {c : site.C.Obj} (h : PShMap (yoneda site.C c) F)
    {d : site.C.Obj} (g : site.C.Hom d c) : h.app d g = F.map g (h.app c (site.C.id c)) := by
  have := h.naturality g (site.C.id c)
  have e : (yoneda site.C c).map g (site.C.id c) = g := site.C.id_comp g
  rw [e] at this
  exact this

theorem sheaf_iff_dbij (F : PSh site.C) :
    IsSheaf site F ↔ ∀ (c : site.C.Obj) (S : Sieve site.C c), site.top.J c S →
      DBij (sieveIncl S) F := by
  constructor
  · intro hF c S hS
    constructor
    · intro h1 h2 heq
      have hx : h1.app c (site.C.id c) = h2.app c (site.C.id c) := by
        apply (hF c S hS (restrFam S (h1.app c (site.C.id c)))).2
        intro d g
        rw [← yoneda_app, ← yoneda_app]
        exact congrArg (fun k => PShMap.app k d g) heq
      apply pshMap_ext
      intro d g
      exact (yoneda_app h1 g).trans ((congrArg _ hx).trans (yoneda_app h2 g).symm)
    · intro m
      obtain ⟨x, hx⟩ := (hF c S hS m).1
      exact ⟨yonMap x, pshMap_ext fun d g => hx d g⟩
  · intro H c S hS m
    obtain ⟨hinj, hsurj⟩ := H c S hS
    constructor
    · obtain ⟨h, hh⟩ := hsurj m
      refine ⟨h.app c (site.C.id c), fun d g => ?_⟩
      rw [← yoneda_app]
      exact congrArg (fun k => PShMap.app k d g) hh
    · intro x y hxy
      have : yonMap (c := c) x = yonMap y := by
        apply hinj
        exact pshMap_ext fun d g => hxy d g
      have h2 := congrArg (fun k => PShMap.app k c (site.C.id c)) this
      simp only [yonMap] at h2
      rw [F.map_id, F.map_id] at h2
      exact h2

/-! extension along locally bijective maps -/

noncomputable def extFam {F F' G : PSh site.C} (f : PShMap F F') (k : PShMap F G)
    (wd : ∀ d (x x' : F.obj d), f.app d x = f.app d x' → k.app d x = k.app d x')
    {c : site.C.Obj} (z : F'.obj c) : PShMap (sievePSh (imageSieve f z)) G where
  app := fun d g => k.app d (Classical.choose g.2)
  naturality := by
    intro d e l g
    rw [← k.naturality]
    apply wd
    have s1 := Classical.choose_spec ((sievePSh (imageSieve f z)).map l g).2
    have s2 := Classical.choose_spec g.2
    rw [f.naturality, s2]
    exact s1.trans (F'.map_comp g.1 l z)

theorem dbij_of_locBij {F F' G : PSh site.C} (hG : IsSheaf site G) (f : PShMap F F')
    (hf : IsLocallyBijective site f) : DBij f G := by
  have hsep := sheaf_sep hG
  constructor
  · intro h1 h2 heq
    apply pshMap_ext
    intro c z
    apply hsep c (imageSieve f z) (hf.2 c z)
    intro d g hg
    obtain ⟨x, hx⟩ := hg
    rw [← h1.naturality, ← h2.naturality, ← hx]
    exact congrArg (fun k => PShMap.app k d x) heq
  · intro k
    have wd : ∀ d (x x' : F.obj d), f.app d x = f.app d x' → k.app d x = k.app d x' := by
      intro d x x' h
      apply hsep d _ (hf.1 d x x' h)
      intro e l hl
      have hl' : F.map l x = F.map l x' := hl
      rw [← k.naturality, ← k.naturality, hl']
    have hglue : ∀ (c : site.C.Obj) (z : F'.obj c), ∃ y : G.obj c,
        ∀ (d : site.C.Obj) (g : (sievePSh (imageSieve f z)).obj d),
          G.map g.1 y = (extFam f k wd z).app d g :=
      fun c z => (hG c (imageSieve f z) (hf.2 c z) (extFam f k wd z)).1
    let hval : ∀ (c : site.C.Obj), F'.obj c → G.obj c := fun c z => Classical.choose (hglue c z)
    have char : ∀ {c : site.C.Obj} (z : F'.obj c) {d : site.C.Obj} (g : site.C.Hom d c)
        (x : F.obj d), f.app d x = F'.map g z → G.map g (hval c z) = k.app d x := by
      intro c z d g x hx
      rw [Classical.choose_spec (hglue c z) d ⟨g, ⟨x, hx⟩⟩]
      apply wd
      exact (Classical.choose_spec (⟨x, hx⟩ : ∃ x, f.app d x = F'.map g z)).trans hx.symm
    let h : PShMap F' G :=
      { app := hval
        naturality := by
          intro c d g z
          apply hsep d (imageSieve f (F'.map g z)) (hf.2 _ _)
          intro e l hl
          obtain ⟨x, hx⟩ := hl
          rw [char (F'.map g z) l x hx, ← G.map_comp,
            char z (site.C.comp g l) x (hx.trans (F'.map_comp g l z).symm)] }
    refine ⟨h, pshMap_ext fun d x => ?_⟩
    have := char (f.app d x) (site.C.id d) x (by rw [F'.map_id])
    rw [G.map_id] at this
    exact this

/-! the sieve presheaf -/

def OmegaP (C : SmallCat) : PSh C where
  obj := fun c => Sieve C c
  map := fun g S => sievePullback S g
  map_id := fun c S => sieve_ext fun d h => by
    show S.mem (C.comp (C.id c) h) ↔ S.mem h
    rw [C.id_comp]
  map_comp := fun g h S => sieve_ext fun e k => by
    show S.mem (C.comp (C.comp g h) k) ↔ S.mem (C.comp g (C.comp h k))
    rw [C.assoc]

theorem locBij_of_dbij {F F' : PSh site.C} (f : PShMap F F')
    (H : ∀ G : PSh site.C, IsSheaf site G → DBij f G) : IsLocallyBijective site f := by
  constructor
  · intro c x y hxy
    obtain ⟨k, hk⟩ := (H _ (sheafify_sheaf F)).2 (eta2 F)
    have e1 := congrArg (fun j => PShMap.app j c x) hk
    have e2 := congrArg (fun j => PShMap.app j c y) hk
    have : (eta2 F).app c x = (eta2 F).app c y := by
      have e1' : k.app c (f.app c x) = (eta2 F).app c x := e1
      have e2' : k.app c (f.app c y) = (eta2 F).app c y := e2
      rw [← e1', ← e2', hxy]
    exact (eta2_locBij F).1 c x y this
  · intro c z
    let k1 : PShMap F' (OmegaP site.C) :=
      { app := fun c z => imageSieve f z
        naturality := fun g z => sieve_ext fun e h => by
          show (∃ x, f.app e x = F'.map h (F'.map g z)) ↔ ∃ x, f.app e x = F'.map (site.C.comp g h) z
          rw [F'.map_comp] }
    let k2 : PShMap F' (OmegaP site.C) :=
      { app := fun c _ => maxSieve site.C c
        naturality := fun _ _ => sieve_ext fun _ _ => Iff.rfl }
    have hk : pshComp k1 f = pshComp k2 f := by
      apply pshMap_ext
      intro d x
      exact sieve_ext fun e h => ⟨fun _ => trivial, fun _ => ⟨F.map h x, f.naturality h x⟩⟩
    have e : ∀ k, pshComp (pshComp (eta2 (OmegaP site.C)) k) f =
        pshComp (eta2 (OmegaP site.C)) (pshComp k f) := fun _ => rfl
    have h2 : pshComp (eta2 (OmegaP site.C)) k1 = pshComp (eta2 (OmegaP site.C)) k2 := by
      apply (H _ (sheafify_sheaf _)).1
      show pshComp (pshComp (eta2 (OmegaP site.C)) k1) f = pshComp (pshComp (eta2 (OmegaP site.C)) k2) f
      rw [e, e, hk]
    have h3 : (eta2 (OmegaP site.C)).app c (imageSieve f z) =
        (eta2 (OmegaP site.C)).app c (maxSieve site.C c) :=
      congrArg (fun j => PShMap.app j c z) h2
    refine J_mono ((eta2_locBij _).1 c _ _ h3) ?_
    intro d g hg
    have hg' : sievePullback (imageSieve f z) g = sievePullback (maxSieve site.C c) g := hg
    have h4 := congrArg (fun T : Sieve site.C d => T.mem (site.C.id d)) hg'
    have h5 : (sievePullback (imageSieve f z) g).mem (site.C.id d) := by
      rw [h4]; trivial
    have h6 : (imageSieve f z).mem (site.C.comp g (site.C.id d)) := h5
    rw [site.C.comp_id] at h6
    exact h6

theorem dbij_iff_locBij {F F' : PSh site.C} (f : PShMap F F') :
    (∀ G : PSh site.C, IsSheaf site G → DBij f G) ↔ IsLocallyBijective site f :=
  ⟨locBij_of_dbij f, fun hf G hG => dbij_of_locBij hG f hf⟩

theorem plusMap_eta {F F' : PSh site.C} (f : PShMap F F') :
    pshComp (plusMap site f) (eta F) = pshComp (eta F') f := by
  apply pshMap_ext
  intro c x
  apply Quot.sound
  exact ⟨maxSieve site.C c, site.top.maximal c, fun _ _ => trivial, fun _ _ => trivial,
    fun g _ _ _ => f.naturality g x⟩

theorem sheafifyMap_eta2 {F F' : PSh site.C} (f : PShMap F F') :
    pshComp (sheafifyMap site f) (eta2 F) = pshComp (eta2 F') f := by
  show pshComp (pshComp (plusMap site (plusMap site f)) (eta (plusPSh site F))) (eta F) =
    pshComp (eta (plusPSh site F')) (pshComp (eta F') f)
  rw [plusMap_eta (plusMap site f)]
  show pshComp (eta (plusPSh site F')) (pshComp (plusMap site f) (eta F)) = _
  rw [plusMap_eta f]

theorem dbij_sheafify_iff {F F' G : PSh site.C} (hG : IsSheaf site G) (f : PShMap F F') :
    DBij (sheafifyMap site f) G ↔ DBij f G := by
  refine bij_transfer (dbij_of_locBij hG _ (eta2_locBij F)) (dbij_of_locBij hG _ (eta2_locBij F')) ?_
  intro h
  show pshComp h (pshComp (sheafifyMap site f) (eta2 F)) = pshComp h (pshComp (eta2 F') f)
  rw [sheafifyMap_eta2]

theorem locBij_iff_iso {F F' : PSh site.C} (f : PShMap F F') :
    IsLocallyBijective site f ↔ IsPShIso (sheafifyMap site f) := by
  constructor
  · intro hf
    have hD : ∀ G, IsSheaf site G → DBij (sheafifyMap site f) G := fun G hG =>
      (dbij_sheafify_iff hG f).mpr (dbij_of_locBij hG f hf)
    obtain ⟨k, hk⟩ := (hD _ (sheafify_sheaf F)).2 (pshId _)
    have hk' : pshComp k (sheafifyMap site f) = pshId _ := hk
    refine ⟨k, hk', ?_⟩
    apply (hD _ (sheafify_sheaf F')).1
    show pshComp (sheafifyMap site f) (pshComp k (sheafifyMap site f)) = pshComp (pshId _) (sheafifyMap site f)
    rw [hk']; rfl
  · intro hiso
    apply locBij_of_dbij
    intro G hG
    exact (dbij_sheafify_iff hG f).mp (dbij_of_iso hiso G)

end SheafTheory


/-! Section 4: global homotopies and mapping spaces (Part 1) -/

def Lmap {C : SmallCat} {X Y : sPSh C} (H : sPShMap (sPShTensor X (stdSimplex 1)) Y) {n : Nat}
    (t : SimplexHom n 1) : sPShMap (sPShTensor X (stdSimplex n)) (sPShTensor Y (stdSimplex n)) where
  app := fun c =>
    { app := fun m p => ((H.app c).app m (p.1, simplexComp t p.2), p.2)
      naturality := fun θ p => Prod.ext ((H.app c).naturality θ (p.1, simplexComp t p.2)) rfl }
  naturality := by
    intro c d g
    apply ssetMap_ext
    intro m p
    exact Prod.ext (congrArg (fun k : SSetMap ((sPShTensor X (stdSimplex 1)).obj c) (Y.obj d) =>
      k.app m (p.1, simplexComp t p.2)) (H.naturality g)) rfl

def Kmap {C : SmallCat} {X Y : sPSh C} (H : sPShMap (sPShTensor X (stdSimplex 1)) Y) (Z : sPSh C) :
    SSetMap (ssetProd (sHom Y Z) (stdSimplex 1)) (sHom X Z) where
  app := fun n p => sPShComp p.1 (Lmap H p.2)
  naturality := fun _ _ => rfl

theorem precomp_step {C : SmallCat} {X Y : sPSh C} {f g : sPShMap X Y} (Z : sPSh C)
    (h : GlobalHomotopic f g) : SimplicialHomotopic (sHomPrecomp f Z) (sHomPrecomp g Z) := by
  obtain ⟨H, h0, h1⟩ := h
  subst h0; subst h1
  exact ⟨Kmap H Z, rfl, rfl⟩

theorem precomp_hrel {C : SmallCat} {X Y : sPSh C} {f g : sPShMap X Y} (Z : sPSh C)
    (h : GlobalHomotopyRel f g) : HomotopyRel (sHomPrecomp f Z) (sHomPrecomp g Z) := by
  induction h with
  | refl => exact HomotopyRel.refl _
  | step hs => exact HomotopyRel.step (precomp_step Z hs)
  | symm _ ih => exact HomotopyRel.symm ih
  | trans _ _ ih1 ih2 => exact HomotopyRel.trans ih1 ih2

theorem precomp_he_of_global {C : SmallCat} {X Y : sPSh C} {f : sPShMap X Y}
    (hf : IsGlobalHomotopyEquiv f) (Z : sPSh C) : IsHomotopyEquiv (sHomPrecomp f Z) := by
  obtain ⟨g, h1, h2⟩ := hf
  exact ⟨sHomPrecomp g Z, precomp_hrel Z h2, precomp_hrel Z h1⟩

def prS {C : SmallCat} (X : sPSh C) : sPShMap (sPShTensor X (stdSimplex 0)) X where
  app := fun _ => ⟨fun _ p => p.1, fun _ _ => rfl⟩
  naturality := fun _ => rfl

def ioS {C : SmallCat} (X : sPSh C) : sPShMap X (sPShTensor X (stdSimplex 0)) where
  app := fun _ => ⟨fun n x => (x, toZ n), fun _ _ => rfl⟩
  naturality := fun _ => rfl

theorem pi0rel_to_global {C : SmallCat} {X Z : sPSh C} {ψ0 ψ1 : (sHom X Z).obj 0}
    (h : Pi0Rel (sHom X Z) ψ0 ψ1) :
    GlobalHomotopic (sPShComp ψ0 (ioS X)) (sPShComp ψ1 (ioS X)) := by
  obtain ⟨e, h0, h1⟩ := h
  subst h0; subst h1
  exact ⟨e, rfl, rfl⟩

theorem quot_to_global {C : SmallCat} {X Z : sPSh C} {ψ0 ψ1 : (sHom X Z).obj 0}
    (h : Quot.mk (Pi0Rel (sHom X Z)) ψ0 = Quot.mk (Pi0Rel (sHom X Z)) ψ1) :
    GlobalHomotopyRel (sPShComp ψ0 (ioS X)) (sPShComp ψ1 (ioS X)) := by
  have he := Quot.eqvGen_exact h
  clear h
  induction he with
  | rel _ _ hr => exact GlobalHomotopyRel.step (pi0rel_to_global hr)
  | refl => exact GlobalHomotopyRel.refl _
  | symm _ _ _ ih => exact GlobalHomotopyRel.symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact GlobalHomotopyRel.trans ih1 ih2

theorem global_to_quot {C : SmallCat} {X Z : sPSh C} {a b : sPShMap X Z}
    (h : GlobalHomotopyRel a b) :
    Quot.mk (Pi0Rel (sHom X Z)) (sPShComp a (prS X)) = Quot.mk (Pi0Rel (sHom X Z)) (sPShComp b (prS X)) := by
  induction h with
  | refl => rfl
  | step hs =>
    obtain ⟨H, h0, h1⟩ := hs
    subst h0; subst h1
    exact Quot.sound ⟨H, rfl, rfl⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem gwhisker {C : SmallCat} {X Y W : sPSh C} (k : sPShMap Y W) {a b : sPShMap X Y}
    (h : GlobalHomotopyRel a b) : GlobalHomotopyRel (sPShComp k a) (sPShComp k b) := by
  induction h with
  | refl => exact GlobalHomotopyRel.refl _
  | step hs =>
    obtain ⟨H, h0, h1⟩ := hs
    subst h0; subst h1
    exact GlobalHomotopyRel.step ⟨sPShComp k H, rfl, rfl⟩
  | symm _ ih => exact GlobalHomotopyRel.symm ih
  | trans _ _ ih1 ih2 => exact GlobalHomotopyRel.trans ih1 ih2

theorem whitehead (site : Site) {X Y : sPSh site.C} (f : sPShMap X Y)
    (hX : IsCechLocal site X) (hY : IsCechLocal site Y) (hf : IsCechLocalEquiv site f) :
    IsGlobalHomotopyEquiv f := by
  obtain ⟨q, hq⟩ := (he_pi0_bij (hf X hX)).2 (Quot.mk _ (sPShComp (sPShId X) (prS X)))
  induction q using Quot.ind with
  | _ ψ =>
  have h1 : GlobalHomotopyRel (sPShComp (sPShComp ψ (ioS Y)) f) (sPShId X) := quot_to_global hq
  refine ⟨sPShComp ψ (ioS Y), h1, ?_⟩
  have h2 := global_to_quot (gwhisker f h1)
  have h4 : pi0Map (sHomPrecomp f Y) (Quot.mk _ (sPShComp (sPShComp f (sPShComp ψ (ioS Y))) (prS Y))) =
      pi0Map (sHomPrecomp f Y) (Quot.mk _ (sPShComp (sPShId Y) (prS Y))) := h2
  exact quot_to_global ((he_pi0_bij (hf Y hY)).1 h4)

theorem part1 : ∀ (site : Site),
      (∀ {X Y : sPSh site.C} (f : sPShMap X Y),
        IsGlobalHomotopyEquiv f → IsCechLocalEquiv site f) ∧
      (∀ (c : site.C.Obj) (S : Sieve site.C c),
        site.top.J c S → IsCechLocalEquiv site (discSPShMap (sieveIncl S))) ∧
      (∀ {X Y Z : sPSh site.C} (f : sPShMap X Y) (g : sPShMap Y Z),
        IsCechLocalEquiv site f → IsCechLocalEquiv site g →
        IsCechLocalEquiv site (sPShComp g f)) ∧
      (∀ {X Y : sPSh site.C} (f : sPShMap X Y),
        IsCechLocal site X → IsCechLocal site Y →
        (IsCechLocalEquiv site f ↔ IsGlobalHomotopyEquiv f)) := by
  intro site
  refine ⟨fun f hf Z _ => precomp_he_of_global hf Z, fun c S hS Z hZ => hZ c S hS,
    fun f g hf hg Z hZ => he_comp (hg Z hZ) (hf Z hZ), fun f hX hY => ⟨whitehead site f hX hY,
    fun hf Z _ => precomp_he_of_global hf Z⟩⟩

/-! Section 5: Parts 2 and 3 -/

theorem part2a (site : Site) (F : PSh site.C) : IsSheaf site F ↔ IsCechLocal site (discSPSh F) := by
  rw [sheaf_iff_dbij]
  constructor
  · intro h c S hS; exact (disc_bridge2 _ _).mpr (h c S hS)
  · intro h c S hS; exact (disc_bridge2 _ _).mp (h c S hS)

theorem part2 : ∀ (site : Site),
      (∀ F : PSh site.C, IsSheaf site F ↔ IsCechLocal site (discSPSh F)) ∧
      (∀ F : PSh site.C, IsSheaf site (sheafify site F)) ∧
      (∀ {F F' : PSh site.C} (f : PShMap F F'),
        (∀ G : PSh site.C, IsSheaf site G →
          IsHomotopyEquiv (sHomPrecomp (discSPShMap f) (discSPSh G))) ↔
        IsLocallyBijective site f) ∧
      (∀ {F F' : PSh site.C} (f : PShMap F F'),
        IsLocallyBijective site f ↔ IsPShIso (sheafifyMap site f)) := by
  intro site
  refine ⟨part2a site, sheafify_sheaf, fun f => ?_, locBij_iff_iso⟩
  rw [← dbij_iff_locBij]
  constructor
  · intro h G hG; exact (disc_bridge2 _ _).mp (h G hG)
  · intro h G hG; exact (disc_bridge2 _ _).mpr (h G hG)

theorem part3 : ∀ (site : Site) {X Y : sPSh site.C} (f : sPShMap X Y),
      IsCechLocalEquiv site f →
      IsLocallyBijective site (pi0PShMap f) ∧ IsPShIso (sheafifyMap site (pi0PShMap f)) := by
  intro site X Y f hf
  have hD : ∀ G : PSh site.C, IsSheaf site G → DBij (pi0PShMap f) G := fun G hG =>
    (disc_bridge f G).mp (hf _ ((part2a site G).mp hG))
  have hL := locBij_of_dbij _ hD
  exact ⟨hL, (locBij_iff_iso _).mp hL⟩


/-! Section 6: Part 5 (Čech nerve) -/

section Cech

variable {C : SmallCat} {c : C.Obj} {I : Type} {U : I → C.Obj} (u : ∀ i : I, C.Hom (U i) c)

noncomputable def pick {d : C.Obj} (b : C.Hom d c) (hb : (sieveOfFamily u).mem b) :
    Σ i, C.Hom d (U i) :=
  ⟨Classical.choose hb, Classical.choose (Classical.choose_spec hb)⟩

theorem pick_spec {d : C.Obj} (b : C.Hom d c) (hb : (sieveOfFamily u).mem b) :
    C.comp (u (pick u b hb).1) (pick u b hb).2 = b :=
  Classical.choose_spec (Classical.choose_spec hb)

theorem cech_ext {d : C.Obj} {n : Nat} {s1 s2 : CechSimplex u d n} (hb : s1.base = s2.base)
    (h : ∀ k, (⟨s1.idx k, s1.lift k⟩ : Σ i, C.Hom d (U i)) = ⟨s2.idx k, s2.lift k⟩) : s1 = s2 := by
  obtain ⟨b1, i1, l1, c1⟩ := s1
  obtain ⟨b2, i2, l2, c2⟩ := s2
  have hb' : b1 = b2 := hb
  subst hb'
  have hi : i1 = i2 := funext fun k => congrArg Sigma.fst (h k)
  subst hi
  have hl : l1 = l2 := funext fun k => eq_of_heq (Sigma.mk.inj_iff.mp (h k)).2
  subst hl
  rfl

noncomputable def secM (d : C.Obj) :
    SSetMap (discSSet {g : C.Hom d c // (sieveOfFamily u).mem g}) (cechNerveObj u d) where
  app := fun _ x => ⟨x.1, fun _ => (pick u x.1 x.2).1, fun _ => (pick u x.1 x.2).2,
    fun _ => pick_spec u x.1 x.2⟩
  naturality := fun _ _ => rfl

theorem augProof {d : C.Obj} {n : Nat} (s : CechSimplex u d n) : (sieveOfFamily u).mem s.base :=
  ⟨s.idx (f0 n), s.lift (f0 n), s.comm (f0 n)⟩

noncomputable def Pk {d : C.Obj} {n : Nat} (s : CechSimplex u d n) (t : SimplexHom n 1)
    (k : Fin (n + 1)) : Σ i, C.Hom d (U i) :=
  if (t.toFun k).val = 0 then pick u s.base (augProof u s) else ⟨s.idx k, s.lift k⟩

theorem Pk_spec {d : C.Obj} {n : Nat} (s : CechSimplex u d n) (t : SimplexHom n 1)
    (k : Fin (n + 1)) : C.comp (u (Pk u s t k).1) (Pk u s t k).2 = s.base := by
  have key : ∀ p : Σ i, C.Hom d (U i),
      (p = pick u s.base (augProof u s) ∨ p = ⟨s.idx k, s.lift k⟩) → C.comp (u p.1) p.2 = s.base := by
    rintro p (rfl | rfl)
    · exact pick_spec u _ _
    · exact s.comm k
  apply key
  unfold Pk
  split_ifs
  · left; rfl
  · right; rfl

noncomputable def cechH (d : C.Obj) :
    SSetMap (ssetProd (cechNerveObj u d) (stdSimplex 1)) (cechNerveObj u d) where
  app := fun _ p => ⟨p.1.base, fun k => (Pk u p.1 p.2 k).1, fun k => (Pk u p.1 p.2 k).2,
    fun k => Pk_spec u p.1 p.2 k⟩
  naturality := fun _ _ => rfl

theorem part5a : IsObjectwiseSHE (cechAug u) := by
  intro d
  refine ⟨secM u d, ?_, ?_⟩
  · refine HomotopyRel.step ⟨cechH u d, ?_, ?_⟩
    · apply ssetMap_ext
      intro n s
      apply cech_ext u rfl
      intro k
      show Pk u s (cst n e0) k = _
      unfold Pk
      have hc : ((cst n e0).toFun k).val = 0 := rfl
      rw [if_pos hc]
      rfl
    · apply ssetMap_ext
      intro n s
      apply cech_ext u rfl
      intro k
      show Pk u s (cst n e1) k = _
      unfold Pk
      rw [if_neg (show ¬ (((cst n e1).toFun k).val = 0) from Nat.one_ne_zero)]
      rfl
  · have key : ∀ k : SSetMap ((discSPSh (sievePSh (sieveOfFamily u))).obj d)
        ((discSPSh (sievePSh (sieveOfFamily u))).obj d), k = ssetId _ → HomotopyRel k (ssetId _) :=
      fun k hk => hk ▸ HomotopyRel.refl _
    exact key _ (ssetMap_ext fun _ x => Subtype.ext rfl)

end Cech

theorem part5 : ∀ (site : Site) (c : site.C.Obj) (I : Type) (U : I → site.C.Obj)
        (u : ∀ i : I, site.C.Hom (U i) c),
      IsObjectwiseSHE (cechAug u) ∧
      ∀ (G : PSh site.C), IsSheaf site G →
        IsHomotopyEquiv (sHomPrecomp (cechAug u) (discSPSh G)) := by
  intro site c I U u
  refine ⟨part5a u, fun G _ => ?_⟩
  exact (disc_bridge (cechAug u) G).mpr (dbij_of_iso (objSHE_pi0_iso (part5a u)) G)

/-! Section 7: Part 4 (examples) -/

def unitCat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

def siteA : Site := ⟨unitCat,
  { J := fun _ _ => True
    maximal := fun _ => trivial
    stable := fun _ _ => trivial
    transitive := fun _ _ => trivial }⟩

def emptySieve : Sieve unitCat () := ⟨fun _ => False, fun h _ => h⟩

theorem part4a : ∃ (site : Site) (c : site.C.Obj) (S : Sieve site.C c),
        site.top.J c S ∧
        IsCechLocalEquiv site (discSPShMap (sieveIncl S)) ∧
        ¬ IsObjectwiseSHE (discSPShMap (sieveIncl S)) := by
  refine ⟨siteA, (), emptySieve, trivial, fun Z hZ => hZ () emptySieve trivial, ?_⟩
  intro h
  obtain ⟨g, _, _⟩ := h ()
  exact (g.app 0 ()).2

def siteB : Site := ⟨unitCat,
  { J := fun _ S => S.mem (d := ()) ()
    maximal := fun _ => trivial
    stable := fun hS _ => hS
    transitive := fun hS h => h () hS }⟩

theorem global_of_iso {C : SmallCat} {F G : PSh C} {φ : PShMap F G} (h : IsPShIso φ) :
    IsGlobalHomotopyEquiv (discSPShMap φ) := by
  obtain ⟨ψ, h1, h2⟩ := h
  refine ⟨discSPShMap ψ, ?_, ?_⟩
  · have e : sPShComp (discSPShMap ψ) (discSPShMap φ) = sPShId _ := by
      rw [show sPShComp (discSPShMap ψ) (discSPShMap φ) = discSPShMap (pshComp ψ φ) from rfl, h1]
      rfl
    rw [e]; exact GlobalHomotopyRel.refl _
  · have e : sPShComp (discSPShMap φ) (discSPShMap ψ) = sPShId _ := by
      rw [show sPShComp (discSPShMap φ) (discSPShMap ψ) = discSPShMap (pshComp φ ψ) from rfl, h2]
      rfl
    rw [e]; exact GlobalHomotopyRel.refl _

theorem siteB_local (Z : sPSh siteB.C) : IsCechLocal siteB Z := by
  intro c S hS
  apply precomp_he_of_global
  apply global_of_iso
  refine ⟨⟨fun d g => ⟨g, hS⟩, fun _ _ => rfl⟩, ?_, ?_⟩
  · apply pshMap_ext; intro d x; rfl
  · apply pshMap_ext; intro d x; rfl

/-! the circle Δ¹/∂Δ¹ -/

abbrev S1obj (n : Nat) : Type :=
  {x : Fin (n + 1) → Fin 2 // (∀ i j : Fin (n + 1), i.val ≤ j.val → (x i).val ≤ (x j).val) ∧
    (x (f0 n)).val = 0}

def S1map {m n : Nat} (θ : SimplexHom m n) (x : S1obj n) : S1obj m :=
  if h : (x.1 (θ.toFun (f0 m))).val = 0 then
    ⟨fun k => x.1 (θ.toFun k), fun _ _ hij => x.2.1 _ _ (θ.mono hij), h⟩
  else ⟨fun _ => e0, fun _ _ _ => Nat.le_refl _, rfl⟩

theorem S1map_val {m n : Nat} (θ : SimplexHom m n) (x : S1obj n) (i : Fin (m + 1)) :
    (S1map θ x).1 i = if (x.1 (θ.toFun (f0 m))).val = 0 then x.1 (θ.toFun i) else e0 := by
  unfold S1map
  split <;> rfl

def S1 : SSet where
  obj := S1obj
  map := S1map
  map_id := fun n x => by
    apply Subtype.ext
    funext i
    have hc : (x.1 ((simplexId n).toFun (f0 n))).val = 0 := x.2.2
    rw [S1map_val, if_pos hc]
    rfl
  map_comp := fun {k m n} θ φ x => by
    apply Subtype.ext
    funext i
    rw [S1map_val, S1map_val, S1map_val, S1map_val]
    have hm := x.2.1 (θ.toFun (f0 m)) (θ.toFun (φ.toFun (f0 k))) (θ.mono (Nat.zero_le _))
    have hlt := (x.1 (θ.toFun (φ.toFun (f0 k)))).isLt
    show (if (x.1 (θ.toFun (φ.toFun (f0 k)))).val = 0 then x.1 (θ.toFun (φ.toFun i)) else e0) = _
    split_ifs <;> first | rfl | (exfalso; omega) | simp_all

def XS : sPSh unitCat := ⟨fun _ => S1, fun _ => ssetId S1, fun _ => rfl, fun _ _ => rfl⟩
def YP : sPSh unitCat := ⟨fun _ => discSSet Unit, fun _ => ssetId _, fun _ => rfl, fun _ _ => rfl⟩
def fS : sPShMap XS YP := ⟨fun _ => ⟨fun _ _ => (), fun _ _ => rfl⟩, fun _ => rfl⟩

def sig : S1obj 1 := ⟨fun i => i, fun _ _ h => h, rfl⟩

def Inv (k : sPShMap XS XS) : Fin 2 := ((k.app ()).app 1 sig).1 e1

def dd0 : SimplexHom 1 2 := ⟨fun i => ⟨i.val + 1, by omega⟩, fun h => by simp; omega⟩
def dd1 : SimplexHom 1 2 := ⟨fun i => ⟨2 * i.val, by omega⟩, fun h => by simp; omega⟩
def dd2 : SimplexHom 1 2 := ⟨fun i => ⟨i.val, by omega⟩, fun h => h⟩

def yS : S1obj 2 := ⟨fun i => if i.val = 0 then e0 else e1, by decide, rfl⟩
def zS : S1obj 2 := ⟨fun i => if i.val = 2 then e1 else e0, by decide, rfl⟩
def tY : SimplexHom 2 1 := ⟨fun i => if i.val = 2 then e1 else e0, by decide⟩
def tZ : SimplexHom 2 1 := ⟨fun i => if i.val = 0 then e0 else e1, by decide⟩
def base1 : S1obj 1 := ⟨fun _ => e0, fun _ _ _ => Nat.le_refl _, rfl⟩

theorem xor_fact (w : S1obj 2) :
    ((S1map dd1 w).1 e1).val = (((S1map dd0 w).1 e1).val + ((S1map dd2 w).1 e1).val) % 2 := by
  rw [S1map_val, S1map_val, S1map_val]
  obtain ⟨x, hm, h0⟩ := w
  have m12 := hm ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)
  have l1 := (x ⟨1, by omega⟩).isLt
  have l2 := (x ⟨2, by omega⟩).isLt
  have h0' : (x ⟨0, by omega⟩).val = 0 := h0
  show (if (x ⟨0, by omega⟩).val = 0 then x ⟨2, by omega⟩ else e0).val =
    ((if (x ⟨1, by omega⟩).val = 0 then x ⟨2, by omega⟩ else e0).val +
      (if (x ⟨0, by omega⟩).val = 0 then x ⟨1, by omega⟩ else e0).val) % 2
  rw [if_pos h0', if_pos h0']
  split_ifs with h1
  · rw [h1]; omega
  · show (x ⟨2, by omega⟩).val = (0 + (x ⟨1, by omega⟩).val) % 2
    omega

theorem inv_step {a b : sPShMap XS XS} (h : GlobalHomotopic a b) : Inv a = Inv b := by
  obtain ⟨H, h0, h1⟩ := h
  subst h0; subst h1
  let K := H.app ()
  show (K.app 1 (sig, cst 1 e0)).1 e1 = (K.app 1 (sig, cst 1 e1)).1 e1
  have ny0 : K.app 1 (S1map dd0 yS, simplexComp tY dd0) = S1map dd0 (K.app 2 (yS, tY)) :=
    K.naturality dd0 (yS, tY)
  have ny1 : K.app 1 (S1map dd1 yS, simplexComp tY dd1) = S1map dd1 (K.app 2 (yS, tY)) :=
    K.naturality dd1 (yS, tY)
  have ny2 : K.app 1 (S1map dd2 yS, simplexComp tY dd2) = S1map dd2 (K.app 2 (yS, tY)) :=
    K.naturality dd2 (yS, tY)
  have nz0 : K.app 1 (S1map dd0 zS, simplexComp tZ dd0) = S1map dd0 (K.app 2 (zS, tZ)) :=
    K.naturality dd0 (zS, tZ)
  have nz1 : K.app 1 (S1map dd1 zS, simplexComp tZ dd1) = S1map dd1 (K.app 2 (zS, tZ)) :=
    K.naturality dd1 (zS, tZ)
  have nz2 : K.app 1 (S1map dd2 zS, simplexComp tZ dd2) = S1map dd2 (K.app 2 (zS, tZ)) :=
    K.naturality dd2 (zS, tZ)
  have ey0 : S1map dd0 yS = base1 := by decide
  have ey1 : S1map dd1 yS = sig := by decide
  have ey2 : S1map dd2 yS = sig := by decide
  have ez0 : S1map dd0 zS = sig := by decide
  have ez1 : S1map dd1 zS = sig := by decide
  have ez2 : S1map dd2 zS = base1 := by decide
  have ty0 : simplexComp tY dd0 = simplexId 1 := simplexHom_ext (by decide)
  have ty1 : simplexComp tY dd1 = simplexId 1 := simplexHom_ext (by decide)
  have ty2 : simplexComp tY dd2 = cst 1 e0 := simplexHom_ext (by decide)
  have tz0 : simplexComp tZ dd0 = cst 1 e1 := simplexHom_ext (by decide)
  have tz1 : simplexComp tZ dd1 = simplexId 1 := simplexHom_ext (by decide)
  have tz2 : simplexComp tZ dd2 = simplexId 1 := simplexHom_ext (by decide)
  rw [ey0, ty0] at ny0
  rw [ey1, ty1] at ny1
  rw [ey2, ty2] at ny2
  rw [ez0, tz0] at nz0
  rw [ez1, tz1] at nz1
  rw [ez2, tz2] at nz2
  have x1 := xor_fact (K.app 2 (yS, tY))
  have x2 := xor_fact (K.app 2 (zS, tZ))
  rw [← ny0, ← ny1, ← ny2] at x1
  rw [← nz0, ← nz1, ← nz2] at x2
  apply Fin.ext
  have la := ((K.app 1 (sig, cst 1 e0)).1 e1).isLt
  have lb := ((K.app 1 (sig, cst 1 e1)).1 e1).isLt
  have lc := ((K.app 1 (base1, simplexId 1)).1 e1).isLt
  omega

theorem inv_rel {a b : sPShMap XS XS} (h : GlobalHomotopyRel a b) : Inv a = Inv b := by
  induction h with
  | refl => rfl
  | step hs => exact inv_step hs
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem S1_toZ (v : S1obj 0) : (S1map (toZ 1) v).1 e1 = e0 := by
  rw [S1map_val]
  have : (v.1 ((toZ 1).toFun (f0 1))).val = 0 := v.2.2
  rw [if_pos this]
  apply Fin.ext
  exact v.2.2

theorem pi0S1_sub (p q : Pi0 S1) : p = q := by
  have key : ∀ x : S1obj 0, x = ⟨fun _ => e0, fun _ _ _ => Nat.le_refl _, rfl⟩ := by
    intro x
    apply Subtype.ext
    funext i
    have hi : i = f0 0 := Fin.ext (by have := i.isLt; show i.val = 0; omega)
    subst hi
    exact Fin.ext x.2.2
  induction p using Quot.ind with
  | _ x =>
  induction q using Quot.ind with
  | _ y =>
  have hx := key x
  have hy := key y
  show Quot.mk _ x = Quot.mk _ y
  rw [hx, hy]

theorem pi0Unit_sub (p q : Pi0 (discSSet Unit)) : p = q := by
  induction p using Quot.ind with
  | _ x =>
  induction q using Quot.ind with
  | _ y => rfl

theorem part4b : ∃ (site : Site) (X Y : sPSh site.C) (f : sPShMap X Y),
        IsLocallyBijective site (pi0PShMap f) ∧
        ¬ IsCechLocalEquiv site f := by
  refine ⟨siteB, XS, YP, fS, ⟨?_, ?_⟩, ?_⟩
  · intro c x y _
    exact pi0S1_sub _ _
  · intro c z
    exact ⟨Quot.mk _ ⟨fun _ => e0, fun _ _ _ => Nat.le_refl _, rfl⟩, pi0Unit_sub _ _⟩
  · intro h
    have hE := h XS (siteB_local XS)
    obtain ⟨q, hq⟩ := (he_pi0_bij hE).2 (Quot.mk _ (sPShComp (sPShId XS) (prS XS)))
    induction q using Quot.ind with
    | _ ψ =>
    have h1 : GlobalHomotopyRel (sPShComp (sPShComp ψ (ioS YP)) fS) (sPShId XS) := quot_to_global hq
    have h2 := inv_rel h1
    have h3 : Inv (sPShComp (sPShComp ψ (ioS YP)) fS) = e0 := by
      show (((sPShComp ψ (ioS YP)).app ()).app 1 ()).1 e1 = e0
      have hn := ((sPShComp ψ (ioS YP)).app ()).naturality (toZ 1) ()
      have hn' : ((sPShComp ψ (ioS YP)).app ()).app 1 () =
          S1map (toZ 1) (((sPShComp ψ (ioS YP)).app ()).app 0 ()) := hn
      exact (congrArg (fun v : S1obj 1 => v.1 e1) hn').trans (S1_toZ _)
    have h4 : Inv (sPShId XS) = e1 := rfl
    have h5 : e0 = e1 := h3.symm.trans (h2.trans h4)
    exact absurd h5 (by decide)

end OMA.P_mo_152341

theorem OMA.solution : type_of% @OMA.S_mo_152341.main :=
  ⟨OMA.P_mo_152341.part1, OMA.P_mo_152341.part2, OMA.P_mo_152341.part3,
    ⟨OMA.P_mo_152341.part4a, OMA.P_mo_152341.part4b⟩, OMA.P_mo_152341.part5⟩
