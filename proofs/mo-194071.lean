import OMAStatements.S_mo_194071
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

open OMA.S_mo_194071

namespace OMA.P_mo_194071

universe v w

theorem toRight_inj {C : Cat.{v}} {D : Cat.{w}} {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) {x : C.Obj} {y : D.Obj} {f g : D.Hom (L.obj x) y}
    (h : adj.toRight f = adj.toRight g) : f = g := by
  rw [← adj.left_inv f, h, adj.left_inv]

theorem toLeft_eq {C : Cat.{v}} {D : Cat.{w}} {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) {x : C.Obj} {y : D.Obj} (g : C.Hom x (R.obj y)) :
    adj.toLeft g = D.comp (adj.toLeft (C.id (R.obj y))) (L.map g) := by
  apply toRight_inj adj
  rw [adj.right_inv, adj.nat_left, adj.right_inv, C.id_comp]

theorem toLeft_natR {C : Cat.{v}} {D : Cat.{w}} {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) {x : C.Obj} {y₁ y₂ : D.Obj} (g : C.Hom x (R.obj y₁))
    (v : D.Hom y₁ y₂) : adj.toLeft (C.comp (R.map v) g) = D.comp v (adj.toLeft g) := by
  apply toRight_inj adj
  rw [adj.right_inv, adj.nat_right, adj.right_inv]

theorem toLeft_natL {C : Cat.{v}} {D : Cat.{w}} {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) {x₁ x₂ : C.Obj} {y : D.Obj} (g : C.Hom x₂ (R.obj y))
    (u : C.Hom x₁ x₂) : adj.toLeft (C.comp g u) = D.comp (adj.toLeft g) (L.map u) := by
  apply toRight_inj adj
  rw [adj.right_inv, adj.nat_left, adj.right_inv]

theorem eps_nat {C : Cat.{v}} {D : Cat.{w}} {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) {y y' : D.Obj} (f : D.Hom y y') :
    D.comp (adj.toLeft (C.id (R.obj y'))) (L.map (R.map f)) =
      D.comp f (adj.toLeft (C.id (R.obj y))) := by
  rw [← toLeft_eq, ← toLeft_natR, C.comp_id]

theorem eps_toRight {C : Cat.{v}} {D : Cat.{w}} {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) {x : C.Obj} {y : D.Obj} (f : D.Hom (L.obj x) y) :
    D.comp (adj.toLeft (C.id (R.obj y))) (L.map (adj.toRight f)) = f := by
  rw [← toLeft_eq, adj.left_inv]

theorem cof_pres {C : Cat.{v}} {D : Cat.{w}} {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) (MC : ModelClass C) (MD : ModelClass D)
    (hQ : IsQuillenAdjunction adj MC MD) (X : C.Obj) (hX : IsCofibrant MC X) :
    IsCofibrant MD (L.obj X) := by
  intro a b p hp f
  obtain ⟨g, hg⟩ := hX (R.map p) (hQ.2 p hp) (adj.toRight f)
  refine ⟨adj.toLeft g, ?_⟩
  rw [← toLeft_natR, hg, adj.left_inv]

theorem tail {C : Cat.{v}} {x y y' z : C.Obj} {a : C.Hom y z} {b : C.Hom x y}
    {c : C.Hom y' z} {d : C.Hom x y'} (h : C.comp a b = C.comp c d) :
    ∀ {u : C.Obj} (k : C.Hom u x), C.comp a (C.comp b k) = C.comp c (C.comp d k) := by
  intro u k
  rw [← C.assoc, h, C.assoc]

theorem tmerge (C : MonCat) {x₁ y₁ z₁ x₂ y₂ z₂ u : C.cat.Obj}
    (g₁ : C.cat.Hom y₁ z₁) (f₁ : C.cat.Hom x₁ y₁) (g₂ : C.cat.Hom y₂ z₂) (f₂ : C.cat.Hom x₂ y₂)
    (k : C.cat.Hom u (C.tensorObj x₁ x₂)) :
    C.cat.comp (C.tensorHom g₁ g₂) (C.cat.comp (C.tensorHom f₁ f₂) k) =
      C.cat.comp (C.tensorHom (C.cat.comp g₁ f₁) (C.cat.comp g₂ f₂)) k := by
  rw [← C.cat.assoc, ← C.tensor_comp]

theorem tidL (C : MonCat) {x y z w : C.cat.Obj} (g : C.cat.Hom y z) (f : C.cat.Hom x y) :
    C.tensorHom (C.cat.id w) (C.cat.comp g f) =
      C.cat.comp (C.tensorHom (C.cat.id w) g) (C.tensorHom (C.cat.id w) f) := by
  rw [← C.tensor_comp, C.cat.id_comp]

theorem tidR (C : MonCat) {x y z w : C.cat.Obj} (g : C.cat.Hom y z) (f : C.cat.Hom x y) :
    C.tensorHom (C.cat.comp g f) (C.cat.id w) =
      C.cat.comp (C.tensorHom g (C.cat.id w)) (C.tensorHom f (C.cat.id w)) := by
  rw [← C.tensor_comp, C.cat.id_comp]

theorem actHom_ext {C : MonCat} {G : MonoidObj C} {X Y : ActObj G} {f g : ActHom X Y}
    (h : f.toHom = g.toHom) : f = g := by
  cases f; cases g; cases h; rfl

theorem zgHom_ext {G : FinGroup} {X Y : ZGModule G} {f g : ZGModHom X Y}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl



def freeMod (G : FinGroup) : ZGModule G where
  Carrier := Fin G.order → Int
  zero := fun _ => 0
  add := fun φ ψ i => φ i + ψ i
  neg := fun φ i => -φ i
  smul := fun g φ h => φ (G.mul h g)
  add_assoc := fun _ _ _ => funext fun _ => Int.add_assoc _ _ _
  zero_add := fun _ => funext fun _ => Int.zero_add _
  add_neg := fun _ => funext fun _ => Int.add_right_neg _
  add_comm := fun _ _ => funext fun _ => Int.add_comm _ _
  smul_one := fun φ => funext fun h => by
    show φ (G.mul h G.one) = φ h
    rw [G.mul_one]
  smul_mul := fun g h φ => funext fun k => by
    show φ (G.mul k (G.mul g h)) = φ (G.mul (G.mul k g) h)
    rw [G.mul_assoc]
  smul_add := fun _ _ _ => rfl

theorem mulRight_bij (G : FinGroup) (g : Fin G.order) :
    Function.Bijective (fun i => G.mul i g) := by
  apply Finite.injective_iff_bijective.mp
  intro i j hij
  have h2 : G.mul (G.mul i g) (G.inv g) = G.mul (G.mul j g) (G.inv g) := by
    simp only at hij; rw [hij]
  rwa [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h2

def augHom (G : FinGroup) : ZGModHom (freeMod G) (zTrivMod G) where
  toFun := fun (φ : Fin G.order → Int) => (∑ i, φ i : Int)
  map_add φ ψ := (Finset.sum_add_distrib : (∑ i, (φ i + ψ i) : Int) = _)
  map_smul g φ := by
    show ∑ i, φ (G.mul i g) = ∑ i, φ i
    exact Fintype.sum_bijective _ (mulRight_bij G g) _ _ (fun _ => rfl)

theorem aug_surj (G : FinGroup) :
    ∀ b : Int, ∃ a : Fin G.order → Int, (augHom G).toFun a = b := by
  intro b
  refine ⟨fun i => if i = G.one then b else 0, ?_⟩
  show (∑ i, if i = G.one then b else 0) = b
  simp

def idZ (G : FinGroup) : ZGModHom (zTrivMod G) (zTrivMod G) :=
  { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }

theorem noSection (G : FinGroup) (hG : 2 ≤ G.order) (s : ZGModHom (zTrivMod G) (freeMod G))
    (hs : ∀ x, (augHom G).toFun (s.toFun x) = x) : False := by
  let c : Fin G.order → Int := s.toFun (1 : Int)
  have hconst : ∀ g, c g = c G.one := by
    intro g
    have h := congrFun (s.map_smul g (1 : Int)) G.one
    change c G.one = c (G.mul G.one g) at h
    rw [G.one_mul] at h
    exact h.symm
  have h1 := hs (1 : Int)
  change (∑ i, c i) = (1 : Int) at h1
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Int.nsmul_eq_mul] at h1
  have h2 : (2 : Int) ≤ (G.order : Int) := by exact_mod_cast hG
  rcases le_or_gt (c G.one) 0 with h3 | h3
  · nlinarith
  · nlinarith

theorem notProj (G : FinGroup) (hG : 2 ≤ G.order) : ¬ IsProjectiveZGMod G (zTrivMod G) := by
  intro h
  obtain ⟨s, hs⟩ := h (augHom G) (aug_surj G) (idZ G)
  exact noSection G hG s hs

theorem notCof (G : FinGroup) (hG : 2 ≤ G.order) : ¬ IsCofibrant (zgModProjClass G) (zTrivMod G) := by
  intro h
  obtain ⟨s, hs⟩ := h (a := freeMod G) (b := zTrivMod G) (augHom G) ⟨aug_surj G, aug_surj G⟩ (idZ G)
  exact noSection G hG s (fun x => congrFun (congrArg ZGModHom.toFun hs) x)

instance zgZ {G : FinGroup} (A : ZGModule G) : Zero A.Carrier := ⟨A.zero⟩
instance zgA {G : FinGroup} (A : ZGModule G) : Add A.Carrier := ⟨A.add⟩
instance zgN {G : FinGroup} (A : ZGModule G) : Neg A.Carrier := ⟨A.neg⟩

def zgACG {G : FinGroup} (A : ZGModule G) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := fun x => (A.add_comm x A.zero).trans (A.zero_add x)
  neg_add_cancel := fun x => (A.add_comm (A.neg x) x).trans (A.add_neg x)
  add_comm := A.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl

theorem trivProj : IsProjectiveZGMod trivialGroup (zTrivMod trivialGroup) := by
  intro A B p hp f
  obtain ⟨a, ha⟩ := hp (f.toFun (1 : Int))
  letI : AddCommGroup A.Carrier := zgACG A
  letI : AddCommGroup B.Carrier := zgACG B
  let pH : A.Carrier →+ B.Carrier := AddMonoidHom.mk' p.toFun p.map_add
  let fH : Int →+ B.Carrier := AddMonoidHom.mk' (fun (n : Int) => f.toFun n) f.map_add
  refine ⟨⟨fun (n : Int) => n • a, ?_, ?_⟩, ?_⟩
  · intro (n : Int) (m : Int)
    show ((n + m : Int)) • a = (n : Int) • a + (m : Int) • a
    exact add_zsmul a n m
  · intro g (n : Int)
    have hg : g = trivialGroup.one := by
      apply Fin.ext
      have h1 := g.isLt
      change g.val < 1 at h1
      change g.val = 0
      omega
    subst hg
    show (n : Int) • a = A.smul trivialGroup.one ((n : Int) • a)
    rw [A.smul_one]
  · intro (n : Int)
    show pH ((n : Int) • a) = fH n
    have e : (n : Int) • (1 : Int) = n := Int.mul_one n
    rw [map_zsmul, show pH a = fH 1 from ha, ← map_zsmul, e]

theorem trivCof : IsCofibrant (zgModProjClass trivialGroup) (zTrivMod trivialGroup) := by
  intro a b p hp f
  obtain ⟨s, hs⟩ := trivProj p hp.1 f
  exact ⟨s, zgHom_ext (funext hs)⟩


theorem tail3 {C : Cat.{v}} {x y z w y' z' : C.Obj} {a : C.Hom z w} {b : C.Hom y z}
    {c : C.Hom x y} {d : C.Hom z' w} {e : C.Hom y' z'} {f : C.Hom x y'}
    (h : C.comp a (C.comp b c) = C.comp d (C.comp e f)) {u : C.Obj} (k : C.Hom u x) :
    C.comp a (C.comp b (C.comp c k)) = C.comp d (C.comp e (C.comp f k)) := by
  rw [← C.assoc b c k, ← C.assoc a, h]
  simp only [C.assoc]

theorem tail_id {C : Cat.{v}} {x y z w : C.Obj} {a : C.Hom w x} {b : C.Hom z w}
    {c : C.Hom y z} {d : C.Hom x y} (h : C.comp a (C.comp b (C.comp c d)) = C.id x)
    {u : C.Obj} (k : C.Hom u x) : C.comp a (C.comp b (C.comp c (C.comp d k))) = k := by
  rw [← C.assoc c d k, ← C.assoc b, ← C.assoc a, h, C.id_comp]

section Mon
variable {T S : MonCat} (M : MonoidalAdjunction T S)

theorem μI_nat {x₁ y₁ x₂ y₂ : T.cat.Obj} (f : T.cat.Hom x₁ y₁) (g : T.cat.Hom x₂ y₂) :
    S.cat.comp (M.μInv y₁ y₂) (M.L.map (T.tensorHom f g)) =
      S.cat.comp (S.tensorHom (M.L.map f) (M.L.map g)) (M.μInv x₁ x₂) := by
  have h := M.μ_nat f g
  calc S.cat.comp (M.μInv y₁ y₂) (M.L.map (T.tensorHom f g))
      = S.cat.comp (M.μInv y₁ y₂) (S.cat.comp (S.cat.comp (M.L.map (T.tensorHom f g))
          (M.μHom x₁ x₂)) (M.μInv x₁ x₂)) := by
        rw [S.cat.assoc, M.μ_right_inv, S.cat.comp_id]
    _ = _ := by
        rw [h, S.cat.assoc, ← S.cat.assoc (M.μInv y₁ y₂), M.μ_left_inv, S.cat.id_comp]

theorem μI_assoc (x y z : T.cat.Obj) :
    S.cat.comp (S.tensorHom (S.cat.id (M.L.obj x)) (M.μInv y z))
      (S.cat.comp (M.μInv x (T.tensorObj y z)) (M.L.map (T.assocHom x y z))) =
    S.cat.comp (S.assocHom (M.L.obj x) (M.L.obj y) (M.L.obj z))
      (S.cat.comp (S.tensorHom (M.μInv x y) (S.cat.id (M.L.obj z)))
        (M.μInv (T.tensorObj x y) z)) := by
  have hQ : S.cat.comp (M.μHom (T.tensorObj x y) z)
      (S.cat.comp (S.tensorHom (M.μHom x y) (S.cat.id (M.L.obj z)))
        (S.cat.comp (S.tensorHom (M.μInv x y) (S.cat.id (M.L.obj z)))
          (M.μInv (T.tensorObj x y) z))) = S.cat.id _ := by
    rw [← S.cat.assoc (S.tensorHom (M.μHom x y) _), ← S.tensor_comp, M.μ_right_inv,
      S.cat.id_comp, S.tensor_id, S.cat.id_comp, M.μ_right_inv]
  have hP : S.cat.comp (S.tensorHom (S.cat.id (M.L.obj x)) (M.μInv y z))
      (S.cat.comp (M.μInv x (T.tensorObj y z))
        (S.cat.comp (M.μHom x (T.tensorObj y z))
          (S.tensorHom (S.cat.id (M.L.obj x)) (M.μHom y z)))) = S.cat.id _ := by
    rw [← S.cat.assoc (M.μInv x _), M.μ_left_inv, S.cat.id_comp, ← S.tensor_comp,
      M.μ_left_inv, S.cat.id_comp, S.tensor_id]
  have hA := M.μ_assoc x y z
  calc _ = S.cat.comp (S.tensorHom (S.cat.id (M.L.obj x)) (M.μInv y z))
        (S.cat.comp (M.μInv x (T.tensorObj y z)) (S.cat.comp (M.L.map (T.assocHom x y z))
          (S.cat.comp (M.μHom (T.tensorObj x y) z)
            (S.cat.comp (S.tensorHom (M.μHom x y) (S.cat.id (M.L.obj z)))
              (S.cat.comp (S.tensorHom (M.μInv x y) (S.cat.id (M.L.obj z)))
                (M.μInv (T.tensorObj x y) z)))))) := by rw [hQ, S.cat.comp_id]
    _ = S.cat.comp (S.tensorHom (S.cat.id (M.L.obj x)) (M.μInv y z))
        (S.cat.comp (M.μInv x (T.tensorObj y z)) (S.cat.comp (M.μHom x (T.tensorObj y z))
          (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj x)) (M.μHom y z))
            (S.cat.comp (S.assocHom (M.L.obj x) (M.L.obj y) (M.L.obj z))
              (S.cat.comp (S.tensorHom (M.μInv x y) (S.cat.id (M.L.obj z)))
                (M.μInv (T.tensorObj x y) z)))))) := by rw [tail3 hA]
    _ = _ := tail_id hP _

theorem Llam (x : T.cat.Obj) :
    M.L.map (T.leftUnitor x) = S.cat.comp (S.leftUnitor (M.L.obj x))
      (S.cat.comp (S.tensorHom M.εInv (S.cat.id (M.L.obj x))) (M.μInv T.unit x)) := by
  rw [← M.μ_leftUnit x]
  simp only [S.cat.assoc]
  rw [← S.cat.assoc (S.tensorHom M.εHom _), ← S.tensor_comp, M.ε_right_inv, S.cat.id_comp,
    S.tensor_id, S.cat.id_comp, M.μ_right_inv, S.cat.comp_id]

variable (G : MonoidObj T)

def actL (Y : ActObj (liftMonoid M G)) :
    S.cat.Hom (S.tensorObj (M.L.obj G.carrier) Y.carrier) Y.carrier := Y.act

def kY (Y : ActObj (liftMonoid M G)) :
    S.cat.Hom (M.L.obj (T.tensorObj G.carrier (M.R.obj Y.carrier))) Y.carrier :=
  S.cat.comp (actL M G Y) (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier))
    (M.adj.toLeft (T.cat.id (M.R.obj Y.carrier)))) (M.μInv G.carrier (M.R.obj Y.carrier)))

theorem kY_assoc (Y : ActObj (liftMonoid M G)) :
    S.cat.comp (kY M G Y) (M.L.map (T.tensorHom G.mul (T.cat.id (M.R.obj Y.carrier)))) =
      S.cat.comp (kY M G Y) (S.cat.comp (M.L.map (T.tensorHom (T.cat.id G.carrier)
        (M.adj.toRight (kY M G Y)))) (M.L.map (T.assocHom G.carrier G.carrier
          (M.R.obj Y.carrier)))) := by
  have hYA : S.cat.comp (actL M G Y) (S.tensorHom (S.cat.comp (M.L.map G.mul)
      (M.μHom G.carrier G.carrier)) (S.cat.id Y.carrier)) =
      S.cat.comp (actL M G Y) (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (actL M G Y))
        (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) Y.carrier)) := Y.act_assoc
  have hsplit : S.tensorHom (M.L.map G.mul) (M.adj.toLeft (T.cat.id (M.R.obj Y.carrier))) =
      S.cat.comp (S.tensorHom (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier))
        (S.cat.id Y.carrier)) (S.tensorHom (M.μInv G.carrier G.carrier)
          (M.adj.toLeft (T.cat.id (M.R.obj Y.carrier)))) := by
    rw [← S.tensor_comp, S.cat.assoc, M.μ_right_inv, S.cat.comp_id, S.cat.id_comp]
  trans S.cat.comp (actL M G Y) (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (actL M G Y))
    (S.cat.comp (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) Y.carrier)
      (S.cat.comp (S.tensorHom (M.μInv G.carrier G.carrier)
        (M.adj.toLeft (T.cat.id (M.R.obj Y.carrier))))
        (M.μInv (T.tensorObj G.carrier G.carrier) (M.R.obj Y.carrier)))))
  · unfold kY
    simp only [S.cat.assoc]
    rw [μI_nat, tmerge, S.cat.id_comp,
      M.L.map_id, S.cat.comp_id, hsplit]
    simp only [S.cat.assoc]
    rw [tail hYA]
    simp only [S.cat.assoc]
  · symm
    unfold kY
    simp only [S.cat.assoc]
    rw [tail (μI_nat M _ _), tmerge,
      S.cat.id_comp, M.L.map_id, eps_toRight, tidL, tidL]
    simp only [S.cat.assoc]
    rw [μI_assoc, ← tail (S.assoc_nat _ _ _),
      tmerge, S.tensor_id,
      S.cat.id_comp, S.cat.comp_id]

theorem RG_assoc (Y : ActObj (liftMonoid M G)) :
    T.cat.comp (M.adj.toRight (kY M G Y)) (T.tensorHom G.mul (T.cat.id (M.R.obj Y.carrier))) =
      T.cat.comp (M.adj.toRight (kY M G Y)) (T.cat.comp (T.tensorHom (T.cat.id G.carrier)
        (M.adj.toRight (kY M G Y))) (T.assocHom G.carrier G.carrier (M.R.obj Y.carrier))) := by
  rw [← M.adj.nat_left, ← T.cat.assoc, ← M.adj.nat_left, ← M.adj.nat_left, S.cat.assoc,
    kY_assoc]

theorem kY_one (Y : ActObj (liftMonoid M G)) :
    S.cat.comp (kY M G Y) (M.L.map (T.tensorHom G.one (T.cat.id (M.R.obj Y.carrier)))) =
      S.cat.comp (M.adj.toLeft (T.cat.id (M.R.obj Y.carrier)))
        (M.L.map (T.leftUnitor (M.R.obj Y.carrier))) := by
  have hY1 : S.cat.comp (actL M G Y) (S.tensorHom (S.cat.comp (M.L.map G.one) M.εHom)
      (S.cat.id Y.carrier)) = S.leftUnitor Y.carrier := Y.act_one
  have hsplit1 : S.tensorHom (M.L.map G.one) (M.adj.toLeft (T.cat.id (M.R.obj Y.carrier))) =
      S.cat.comp (S.tensorHom (S.cat.comp (M.L.map G.one) M.εHom) (S.cat.id Y.carrier))
        (S.tensorHom M.εInv (M.adj.toLeft (T.cat.id (M.R.obj Y.carrier)))) := by
    rw [← S.tensor_comp, S.cat.assoc, M.ε_right_inv, S.cat.comp_id, S.cat.id_comp]
  have hsplit2 : S.tensorHom M.εInv (M.adj.toLeft (T.cat.id (M.R.obj Y.carrier))) =
      S.cat.comp (S.tensorHom (S.cat.id S.unit) (M.adj.toLeft (T.cat.id (M.R.obj Y.carrier))))
        (S.tensorHom M.εInv (S.cat.id (M.L.obj (M.R.obj Y.carrier)))) := by
    rw [← S.tensor_comp, S.cat.id_comp, S.cat.comp_id]
  unfold kY
  simp only [S.cat.assoc]
  rw [μI_nat, tmerge, S.cat.id_comp,
    M.L.map_id, S.cat.comp_id, hsplit1]
  simp only [S.cat.assoc]
  rw [← S.cat.assoc (actL M G Y), hY1, hsplit2]
  simp only [S.cat.assoc]
  rw [tail (S.leftUnitor_nat _), ← Llam]

theorem RG_one (Y : ActObj (liftMonoid M G)) :
    T.cat.comp (M.adj.toRight (kY M G Y)) (T.tensorHom G.one (T.cat.id (M.R.obj Y.carrier))) =
      T.leftUnitor (M.R.obj Y.carrier) := by
  rw [← M.adj.nat_left, kY_one, ← toLeft_eq, M.adj.right_inv]

def RGo (Y : ActObj (liftMonoid M G)) : ActObj G where
  carrier := M.R.obj Y.carrier
  act := M.adj.toRight (kY M G Y)
  act_assoc := RG_assoc M G Y
  act_one := RG_one M G Y

theorem RG_map_eq {Y Y' : ActObj (liftMonoid M G)} (f : ActHom Y Y') :
    T.cat.comp (M.R.map f.toHom) (M.adj.toRight (kY M G Y)) =
      T.cat.comp (M.adj.toRight (kY M G Y')) (T.tensorHom (T.cat.id G.carrier)
        (M.R.map f.toHom)) := by
  have hf : S.cat.comp f.toHom (actL M G Y) =
      S.cat.comp (actL M G Y') (S.tensorHom (S.cat.id (M.L.obj G.carrier)) f.toHom) := f.equivar
  rw [← M.adj.nat_right, ← M.adj.nat_left]
  congr 1
  unfold kY
  simp only [S.cat.assoc]
  rw [μI_nat, tmerge, S.cat.id_comp,
    M.L.map_id, eps_nat, ← S.cat.assoc f.toHom, hf, S.cat.assoc,
    tmerge, S.cat.id_comp]

def RGf : CatFunctor (actCat (liftMonoid M G)) (actCat G) where
  obj := RGo M G
  map := fun f => ⟨M.R.map f.toHom, RG_map_eq M G f⟩
  map_id := fun Y => actHom_ext (M.R.map_id Y.carrier)
  map_comp := fun g f => actHom_ext (M.R.map_comp g.toHom f.toHom)

theorem LG_assoc (X : ActObj G) :
    S.cat.comp (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier))
      (S.tensorHom (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier))
        (S.cat.id (M.L.obj X.carrier))) =
    S.cat.comp (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier))
      (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier))
        (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier)))
        (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) (M.L.obj X.carrier))) := by
  have hXA := X.act_assoc
  rw [tidR]
  simp only [S.cat.assoc]
  rw [show S.tensorHom (M.L.map G.mul) (S.cat.id (M.L.obj X.carrier)) =
      S.tensorHom (M.L.map G.mul) (M.L.map (T.cat.id X.carrier)) by rw [M.L.map_id],
    ← tail (M.μ_nat _ _), ← S.cat.assoc (M.L.map X.act), ← M.L.map_comp, hXA, M.L.map_comp,
    M.L.map_comp]
  simp only [S.cat.assoc]
  rw [M.μ_assoc, tail (M.μ_nat _ _), M.L.map_id, tidL]
  simp only [S.cat.assoc]

theorem LG_one (X : ActObj G) :
    S.cat.comp (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier))
      (S.tensorHom (S.cat.comp (M.L.map G.one) M.εHom) (S.cat.id (M.L.obj X.carrier))) =
    S.leftUnitor (M.L.obj X.carrier) := by
  have hX1 := X.act_one
  rw [tidR]
  simp only [S.cat.assoc]
  rw [show S.tensorHom (M.L.map G.one) (S.cat.id (M.L.obj X.carrier)) =
      S.tensorHom (M.L.map G.one) (M.L.map (T.cat.id X.carrier)) by rw [M.L.map_id],
    ← tail (M.μ_nat G.one (T.cat.id X.carrier)), ← S.cat.assoc (M.L.map X.act), ← M.L.map_comp, hX1, M.μ_leftUnit]

def LGo (X : ActObj G) : ActObj (liftMonoid M G) where
  carrier := M.L.obj X.carrier
  act := S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier)
  act_assoc := LG_assoc M G X
  act_one := LG_one M G X

theorem LG_map_eq {X X' : ActObj G} (f : ActHom X X') :
    S.cat.comp (M.L.map f.toHom) (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier)) =
      S.cat.comp (S.cat.comp (M.L.map X'.act) (M.μHom G.carrier X'.carrier))
        (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.L.map f.toHom)) := by
  rw [← S.cat.assoc, ← M.L.map_comp, f.equivar, M.L.map_comp, S.cat.assoc, M.μ_nat,
    M.L.map_id, S.cat.assoc]

def LGf : CatFunctor (actCat G) (actCat (liftMonoid M G)) where
  obj := LGo M G
  map := fun f => ⟨M.L.map f.toHom, LG_map_eq M G f⟩
  map_id := fun X => actHom_ext (M.L.map_id X.carrier)
  map_comp := fun g f => actHom_ext (M.L.map_comp g.toHom f.toHom)

theorem tR_eq {X : ActObj G} {Y : ActObj (liftMonoid M G)}
    (f : S.cat.Hom (M.L.obj X.carrier) Y.carrier)
    (hf : S.cat.comp f (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier)) =
      S.cat.comp (actL M G Y) (S.tensorHom (S.cat.id (M.L.obj G.carrier)) f)) :
    T.cat.comp (M.adj.toRight f) X.act =
      T.cat.comp (M.adj.toRight (kY M G Y)) (T.tensorHom (T.cat.id G.carrier)
        (M.adj.toRight f)) := by
  rw [← M.adj.nat_left, ← M.adj.nat_left]
  congr 1
  unfold kY
  simp only [S.cat.assoc]
  rw [μI_nat, tmerge, S.cat.id_comp,
    M.L.map_id, eps_toRight, ← S.cat.assoc (actL M G Y), ← hf]
  simp only [S.cat.assoc]
  rw [M.μ_right_inv, S.cat.comp_id]

theorem tL_eq {X : ActObj G} {Y : ActObj (liftMonoid M G)}
    (g : T.cat.Hom X.carrier (M.R.obj Y.carrier))
    (hg : T.cat.comp g X.act = T.cat.comp (M.adj.toRight (kY M G Y))
      (T.tensorHom (T.cat.id G.carrier) g)) :
    S.cat.comp (M.adj.toLeft g) (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier)) =
      S.cat.comp (actL M G Y) (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.adj.toLeft g)) := by
  rw [← S.cat.assoc, ← toLeft_natL, hg, toLeft_natL, M.adj.left_inv]
  unfold kY
  simp only [S.cat.assoc]
  rw [tail (μI_nat M _ _), M.μ_left_inv, S.cat.comp_id, ← S.tensor_comp, S.cat.id_comp,
    M.L.map_id, ← toLeft_eq]

def adjGf : Adjunction (LGf M G) (RGf M G) where
  toRight := fun f => ⟨M.adj.toRight f.toHom, tR_eq M G f.toHom f.equivar⟩
  toLeft := fun g => ⟨M.adj.toLeft g.toHom, tL_eq M G g.toHom g.equivar⟩
  left_inv := fun f => actHom_ext (M.adj.left_inv f.toHom)
  right_inv := fun g => actHom_ext (M.adj.right_inv g.toHom)
  nat_left := fun u f => actHom_ext (M.adj.nat_left u.toHom f.toHom)
  nat_right := fun f v => actHom_ext (M.adj.nat_right f.toHom v.toHom)

end Mon

section Free
variable {T : MonCat}

theorem ρI_nat {x y : T.cat.Obj} (f : T.cat.Hom x y) :
    T.cat.comp (T.rightUnitorInv y) f =
      T.cat.comp (T.tensorHom f (T.cat.id T.unit)) (T.rightUnitorInv x) := by
  calc T.cat.comp (T.rightUnitorInv y) f
      = T.cat.comp (T.rightUnitorInv y) (T.cat.comp f (T.cat.comp (T.rightUnitor x)
          (T.rightUnitorInv x))) := by rw [T.rightUnitor_right_inv, T.cat.comp_id]
    _ = T.cat.comp (T.rightUnitorInv y) (T.cat.comp (T.rightUnitor y)
          (T.cat.comp (T.tensorHom f (T.cat.id T.unit)) (T.rightUnitorInv x))) := by
        rw [← T.cat.assoc f, ← T.rightUnitor_nat, T.cat.assoc]
    _ = _ := by rw [← T.cat.assoc (T.rightUnitorInv y), T.rightUnitor_left_inv, T.cat.id_comp]

theorem αρI (x y : T.cat.Obj) :
    T.cat.comp (T.assocHom x y T.unit) (T.rightUnitorInv (T.tensorObj x y)) =
      T.tensorHom (T.cat.id x) (T.rightUnitorInv y) := by
  calc _ = T.cat.comp (T.cat.comp (T.tensorHom (T.cat.id x) (T.rightUnitorInv y))
        (T.tensorHom (T.cat.id x) (T.rightUnitor y)))
        (T.cat.comp (T.assocHom x y T.unit) (T.rightUnitorInv (T.tensorObj x y))) := by
        rw [← T.tensor_comp, T.cat.id_comp, T.rightUnitor_left_inv, T.tensor_id, T.cat.id_comp]
    _ = T.cat.comp (T.tensorHom (T.cat.id x) (T.rightUnitorInv y))
        (T.cat.comp (T.rightUnitor (T.tensorObj x y)) (T.rightUnitorInv (T.tensorObj x y))) := by
        rw [T.cat.assoc, ← T.cat.assoc (T.tensorHom (T.cat.id x) (T.rightUnitor y)),
          T.rightUnitor_tensor]
    _ = _ := by rw [T.rightUnitor_right_inv, T.cat.comp_id]

theorem freeLift (G : MonoidObj T) {a b : ActObj G} (pH : T.cat.Hom a.carrier b.carrier)
    (hpe : T.cat.comp pH a.act = T.cat.comp b.act (T.tensorHom (T.cat.id G.carrier) pH))
    (fH : T.cat.Hom G.carrier b.carrier)
    (hf : T.cat.comp fH G.mul = T.cat.comp b.act (T.tensorHom (T.cat.id G.carrier) fH))
    (h : T.cat.Hom T.unit a.carrier) (hh : T.cat.comp pH h = T.cat.comp fH G.one) :
    T.cat.comp pH (T.cat.comp a.act (T.cat.comp (T.tensorHom (T.cat.id G.carrier) h)
      (T.rightUnitorInv G.carrier))) = fH := by
  rw [← T.cat.assoc, hpe, T.cat.assoc, ← T.cat.assoc (T.tensorHom _ pH),
    ← T.tensor_comp, T.cat.id_comp, hh, tidL]
  simp only [T.cat.assoc]
  rw [← T.cat.assoc b.act, ← hf, T.cat.assoc, ← T.cat.assoc G.mul, G.mul_one,
    T.rightUnitor_right_inv, T.cat.comp_id]

theorem freeCof (G : MonoidObj T) (MT : ModelClass T.cat) (hU : IsCofibrant MT T.unit) :
    IsCofibrant (projModelClass MT G) (freeMonoidAct G) := by
  intro (a : ActObj G) (b : ActObj G) (p : ActHom a b) hp (f : ActHom (freeMonoidAct G) b)
  obtain ⟨h, hh⟩ := hU p.toHom hp (@Cat.comp T.cat T.unit G.carrier b.carrier f.toHom G.one)
  have hf : T.cat.comp f.toHom G.mul =
      T.cat.comp b.act (T.tensorHom (T.cat.id G.carrier) f.toHom) := f.equivar
  have hA := a.act_assoc
  refine ⟨⟨T.cat.comp a.act (T.cat.comp (T.tensorHom (T.cat.id G.carrier) h)
    (T.rightUnitorInv G.carrier)), ?_⟩, ?_⟩
  · show T.cat.comp (T.cat.comp a.act (T.cat.comp (T.tensorHom (T.cat.id G.carrier) h)
        (T.rightUnitorInv G.carrier))) G.mul = T.cat.comp a.act (T.tensorHom
        (T.cat.id G.carrier) (T.cat.comp a.act (T.cat.comp (T.tensorHom (T.cat.id G.carrier) h)
        (T.rightUnitorInv G.carrier))))
    simp only [T.cat.assoc]
    rw [ρI_nat, ← T.cat.assoc (T.tensorHom (T.cat.id _) h), ← T.tensor_comp, T.cat.id_comp,
      T.cat.comp_id]
    rw [show T.tensorHom G.mul h = T.cat.comp (T.tensorHom G.mul (T.cat.id a.carrier))
      (T.tensorHom (T.cat.id (T.tensorObj G.carrier G.carrier)) h) by
        rw [← T.tensor_comp, T.cat.comp_id, T.cat.id_comp]]
    simp only [T.cat.assoc]
    rw [tail hA]
    simp only [T.cat.assoc]
    rw [← T.tensor_id G.carrier G.carrier, tail (T.assoc_nat _ _ _), αρI, tidL, tidL]
  · exact actHom_ext (freeLift G p.toHom p.equivar f.toHom hf h hh)

end Free

end OMA.P_mo_194071

theorem OMA.solution : type_of% @OMA.S_mo_194071.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro T S M G MT MS hQ
    have hQG : IsQuillenAdjunction (OMA.P_mo_194071.adjGf M G) (projModelClass MT G)
        (projModelClass MS (liftMonoid M G)) :=
      ⟨fun p hp => hQ.1 p.toHom hp, fun p hp => hQ.2 p.toHom hp⟩
    refine ⟨OMA.P_mo_194071.LGf M G, OMA.P_mo_194071.RGf M G, OMA.P_mo_194071.adjGf M G, rfl,
      hQG, fun X hX => OMA.P_mo_194071.cof_pres _ _ _ hQG X hX, fun hU => ?_⟩
    have h1 : IsCofibrant (projModelClass MT G) (freeMonoidAct G) :=
      OMA.P_mo_194071.freeCof G MT hU
    exact ⟨h1, OMA.P_mo_194071.cof_pres _ _ _ hQG _ h1⟩
  · intro G hG
    exact ⟨OMA.P_mo_194071.notProj G hG, OMA.P_mo_194071.notCof G hG⟩
  · exact OMA.P_mo_194071.notProj z2Group (Nat.le_refl 2)
  · intro G hG C D MC MD LG RG adjG H pt hQ hH hpt hcof
    have h : IsCofibrant (zgModProjClass G) (H.obj (LG.obj pt)) :=
      hH _ (OMA.P_mo_194071.cof_pres adjG MC MD hQ pt hcof)
    rw [hpt] at h
    exact OMA.P_mo_194071.notCof G hG h
  · exact ⟨OMA.P_mo_194071.trivProj, OMA.P_mo_194071.trivCof⟩
  · intro T S M G MT MS aug aug_one aug_mul hQ hU
    exact OMA.P_mo_194071.cof_pres M.adj MT MS hQ T.unit hU
