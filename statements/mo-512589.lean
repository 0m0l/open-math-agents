import Mathlib.Init

/-!
# MO-512589: $E_\infty$-algebras as associative algebras with coherent braiding

Question: Let $\mathsf{Comm}$ be the commutative $\infty$-operad, $\mathsf{Ass}$ the associative
$\infty$-operad with its canonical $C_2$-action reversing the order of operations, and
$\mathsf{Triv}$ the trivial $\infty$-operad. Is the pushout
$\mathsf{Triv} \coprod_{\mathsf{Triv}_{hC_2}} \mathsf{Ass}_{hC_2}$ equivalent to $\mathsf{Comm}$?
Equivalently, for every symmetric monoidal $\infty$-category $V$, is the canonical functor
$$\mathrm{Alg}_{\mathsf{Comm}}(V) \longrightarrow \mathrm{Alg}_{\mathsf{Ass}}(V)^{hC_2} \times_{V^{hC_2}} V$$
an equivalence? (Does an associative algebra in $V$ equipped with a coherent monoidal involution
lifting the identity involution refine to an $\mathbb{E}_\infty$-algebra?)

Answer: **No.** While the canonical map is an equivalence on $0$-truncated symmetric monoidal
categories such as $V = \mathsf{Set}$ (where an anti-involution lifting $\mathrm{id}$ forces
$xy = yx$), it **fails to be essentially surjective** already on the $1$-truncated symmetric
monoidal $\infty$-category $V = \mathsf{Grpd}$ of groupoids:
1. ($0$-truncated positive baseline, $V = \mathsf{Set}$): A monoid $M$ admits an anti-involution
   lifting $\mathrm{id}_M$ if and only if $M$ is commutative.
2. (Canonical functor $\Phi : \mathrm{SymMonGrpd} \to \mathrm{MonGrpd}^{hC_2} \times_{\mathrm{Grpd}^{hC_2}} \mathrm{Grpd}$):
   Every symmetric monoidal groupoid $S$ canonically defines a coherent $C_2$-homotopy fixed
   monoidal groupoid `symToC2Fixed S` lifting the identity involution on the underlying groupoid.
3. (Main counterexample on $V = \mathsf{Grpd}$): The skeletal Picard monoidal groupoid
   $M = \mathcal{G}(\mathbb{Z}/4, \mathbb{Z}/2)$ equipped with the anti-monoidal involution
   $\tau_\mu = (\mathrm{id}_M, \mu) : M \xrightarrow{\sim} M^{\mathrm{op}}$ given by the symmetric
   $2$-cocycle $\mu(x, y) = \lfloor (x + y)/4 \rfloor \bmod 2$ is a coherent $C_2$-homotopy fixed
   point lifting $\mathrm{id}$ (`counterexampleC2`), yet for **every** symmetric monoidal groupoid
   $S$ (not assumed strict or skeletal), there is **no** equivalence `C2FixedEquiv (symToC2Fixed S) counterexampleC2`.
4. (Cohomological obstruction): On any skeletal Picard groupoid $\mathcal{G}(A, B)$, strict-associator
   symmetric braidings are alternating bicharacters while coherent $C_2$-fixed structures lifting
   $\mathrm{id}$ are alternating $2$-cocycles; every alternating bicharacter is an alternating
   $2$-cocycle, whereas `muZ4Z2` on $(\mathbb{Z}/4, \mathbb{Z}/2)$ is not cohomologous to any
   alternating bicharacter.
-/

namespace OMA.S_mo_512589

/-! ### Part 1: 0-Truncated Baseline (Monoids in `Set`) -/

structure MonoidData where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

/-- A general monoid anti-involution `τ : M → M^op` with `τ ∘ τ = id` lifting `id` on the
    underlying set (i.e. `∀ x, τ x = x`). -/
structure MonoidIdAntiInv (M : MonoidData) where
  toFun : M.carrier → M.carrier
  map_one : toFun M.one = M.one
  map_mul_op : ∀ x y, toFun (M.mul x y) = M.mul (toFun y) (toFun x)
  invol : ∀ x, toFun (toFun x) = x
  lifts_id : ∀ x, toFun x = x

/-! ### Part 2: Groupoids, Monoidal Groupoids, and Opposite Monoidal Groupoids -/

structure Grpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  inv : ∀ {X Y}, Hom X Y → Hom Y X
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  inv_comp : ∀ {X Y} (f : Hom X Y), comp (inv f) f = id X
  comp_inv : ∀ {X Y} (f : Hom X Y), comp f (inv f) = id Y

structure GrpdFunctor (G H : Grpd) where
  obj : G.Obj → H.Obj
  map : ∀ {X Y}, G.Hom X Y → H.Hom (obj X) (obj Y)
  map_id : ∀ X, map (G.id X) = H.id (obj X)
  map_comp : ∀ {X Y Z} (g : G.Hom Y Z) (f : G.Hom X Y),
    map (G.comp g f) = H.comp (map g) (map f)

def idGrpdFunctor (G : Grpd) : GrpdFunctor G G where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def compGrpdFunctor {G H K : Grpd} (F2 : GrpdFunctor H K) (F1 : GrpdFunctor G H) :
    GrpdFunctor G K where
  obj := fun X => F2.obj (F1.obj X)
  map := fun f => F2.map (F1.map f)
  map_id := fun X => by rw [F1.map_id, F2.map_id]
  map_comp := fun g f => by rw [F1.map_comp, F2.map_comp]

structure MonGrpd where
  grpd : Grpd
  tensorObj : grpd.Obj → grpd.Obj → grpd.Obj
  tensorHom : ∀ {X1 X2 Y1 Y2}, grpd.Hom X1 X2 → grpd.Hom Y1 Y2 →
    grpd.Hom (tensorObj X1 Y1) (tensorObj X2 Y2)
  tensor_id : ∀ X Y, tensorHom (grpd.id X) (grpd.id Y) = grpd.id (tensorObj X Y)
  tensor_comp : ∀ {X1 X2 X3 Y1 Y2 Y3}
    (f2 : grpd.Hom X2 X3) (f1 : grpd.Hom X1 X2)
    (g2 : grpd.Hom Y2 Y3) (g1 : grpd.Hom Y1 Y2),
    tensorHom (grpd.comp f2 f1) (grpd.comp g2 g1) =
    grpd.comp (tensorHom f2 g2) (tensorHom f1 g1)
  unit : grpd.Obj
  assoc : ∀ X Y Z, grpd.Hom (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assoc_nat : ∀ {X1 X2 Y1 Y2 Z1 Z2}
    (f : grpd.Hom X1 X2) (g : grpd.Hom Y1 Y2) (h : grpd.Hom Z1 Z2),
    grpd.comp (assoc X2 Y2 Z2) (tensorHom (tensorHom f g) h) =
    grpd.comp (tensorHom f (tensorHom g h)) (assoc X1 Y1 Z1)
  leftUnitor : ∀ X, grpd.Hom (tensorObj unit X) X
  leftUnitor_nat : ∀ {X Y} (f : grpd.Hom X Y),
    grpd.comp (leftUnitor Y) (tensorHom (grpd.id unit) f) = grpd.comp f (leftUnitor X)
  rightUnitor : ∀ X, grpd.Hom (tensorObj X unit) X
  rightUnitor_nat : ∀ {X Y} (f : grpd.Hom X Y),
    grpd.comp (rightUnitor Y) (tensorHom f (grpd.id unit)) = grpd.comp f (rightUnitor X)
  pentagon : ∀ W X Y Z,
    grpd.comp (tensorHom (grpd.id W) (assoc X Y Z))
      (grpd.comp (assoc W (tensorObj X Y) Z) (tensorHom (assoc W X Y) (grpd.id Z))) =
    grpd.comp (assoc W X (tensorObj Y Z)) (assoc (tensorObj W X) Y Z)
  triangle : ∀ X Y,
    grpd.comp (tensorHom (grpd.id X) (leftUnitor Y)) (assoc X unit Y) =
    tensorHom (rightUnitor X) (grpd.id Y)

/-- Canonical $C_2$-action on `MonGrpd` reversing the order of tensor product (`M^op`). -/
def MonGrpd.op (M : MonGrpd) : MonGrpd where
  grpd := M.grpd
  tensorObj := fun X Y => M.tensorObj Y X
  tensorHom := fun f g => M.tensorHom g f
  tensor_id := fun X Y => M.tensor_id Y X
  tensor_comp := fun f2 f1 g2 g1 => M.tensor_comp g2 g1 f2 f1
  unit := M.unit
  assoc := fun X Y Z => M.grpd.inv (M.assoc Z Y X)
  assoc_nat := fun {X1 X2 Y1 Y2 Z1 Z2} f g h => by
    have hnat := M.assoc_nat h g f
    have h1 := congrArg (fun u => M.grpd.comp (M.grpd.inv (M.assoc Z2 Y2 X2)) (M.grpd.comp u (M.grpd.inv (M.assoc Z1 Y1 X1)))) hnat
    rw [← M.grpd.comp_assoc, ← M.grpd.comp_assoc, M.grpd.inv_comp, M.grpd.id_comp] at h1
    rw [M.grpd.comp_assoc (M.tensorHom h (M.tensorHom g f)), M.grpd.comp_inv, M.grpd.comp_id] at h1
    exact h1.symm
  leftUnitor := fun X => M.rightUnitor X
  leftUnitor_nat := fun f => M.rightUnitor_nat f
  rightUnitor := fun X => M.leftUnitor X
  rightUnitor_nat := fun f => M.leftUnitor_nat f
  pentagon := fun W X Y Z => by
    have hp := M.pentagon Z Y X W
    -- Invert both sides of M.pentagon Z Y X W
    have hinv_comp : ∀ {A B C} (u : M.grpd.Hom B C) (v : M.grpd.Hom A B),
        M.grpd.inv (M.grpd.comp u v) = M.grpd.comp (M.grpd.inv v) (M.grpd.inv u) := by
      intro A B C u v
      have hmul : M.grpd.comp (M.grpd.comp (M.grpd.inv v) (M.grpd.inv u)) (M.grpd.comp u v) = M.grpd.id A := by
        rw [M.grpd.comp_assoc, ← M.grpd.comp_assoc (M.grpd.inv u) u v, M.grpd.inv_comp, M.grpd.id_comp, M.grpd.inv_comp]
      have h2 := congrArg (fun k => M.grpd.comp k (M.grpd.inv (M.grpd.comp u v))) hmul
      rw [M.grpd.id_comp, M.grpd.comp_assoc, M.grpd.comp_inv, M.grpd.comp_id] at h2
      exact h2.symm
    have hinv_tensor : ∀ {A1 A2 B1 B2} (u : M.grpd.Hom A1 A2) (v : M.grpd.Hom B1 B2),
        M.grpd.inv (M.tensorHom u v) = M.tensorHom (M.grpd.inv u) (M.grpd.inv v) := by
      intro A1 A2 B1 B2 u v
      have hmul : M.grpd.comp (M.tensorHom (M.grpd.inv u) (M.grpd.inv v)) (M.tensorHom u v) =
          M.grpd.id (M.tensorObj A1 B1) := by
        rw [← M.tensor_comp, M.grpd.inv_comp, M.grpd.inv_comp, M.tensor_id]
      have h2 := congrArg (fun k => M.grpd.comp k (M.grpd.inv (M.tensorHom u v))) hmul
      rw [M.grpd.id_comp, M.grpd.comp_assoc, M.grpd.comp_inv, M.grpd.comp_id] at h2
      exact h2.symm
    have hinv_id : ∀ A, M.grpd.inv (M.grpd.id A) = M.grpd.id A := by
      intro A
      have h := M.grpd.comp_inv (M.grpd.id A)
      rw [M.grpd.id_comp] at h
      exact h
    have h1 := congrArg M.grpd.inv hp
    rw [hinv_comp, hinv_comp, hinv_comp, hinv_tensor, hinv_tensor, hinv_id, hinv_id, M.grpd.comp_assoc] at h1
    exact h1
  triangle := fun X Y => by
    have ht := M.triangle Y X
    have h1 := congrArg (fun k => M.grpd.comp k (M.grpd.inv (M.assoc Y M.unit X))) ht
    rw [M.grpd.comp_assoc, M.grpd.comp_inv, M.grpd.comp_id] at h1
    exact h1.symm

structure MonFunctor (M N : MonGrpd) where
  toGrpd : GrpdFunctor M.grpd N.grpd
  mul_iso : ∀ X Y, N.grpd.Hom (N.tensorObj (toGrpd.obj X) (toGrpd.obj Y)) (toGrpd.obj (M.tensorObj X Y))
  mul_nat : ∀ {X1 X2 Y1 Y2} (f : M.grpd.Hom X1 X2) (g : M.grpd.Hom Y1 Y2),
    N.grpd.comp (mul_iso X2 Y2) (N.tensorHom (toGrpd.map f) (toGrpd.map g)) =
    N.grpd.comp (toGrpd.map (M.tensorHom f g)) (mul_iso X1 Y1)
  unit_iso : N.grpd.Hom N.unit (toGrpd.obj M.unit)
  assoc_compat : ∀ X Y Z,
    N.grpd.comp (toGrpd.map (M.assoc X Y Z))
      (N.grpd.comp (mul_iso (M.tensorObj X Y) Z) (N.tensorHom (mul_iso X Y) (N.grpd.id (toGrpd.obj Z)))) =
    N.grpd.comp (mul_iso X (M.tensorObj Y Z))
      (N.grpd.comp (N.tensorHom (N.grpd.id (toGrpd.obj X)) (mul_iso Y Z))
        (N.assoc (toGrpd.obj X) (toGrpd.obj Y) (toGrpd.obj Z)))
  left_unit_compat : ∀ X,
    N.grpd.comp (toGrpd.map (M.leftUnitor X))
      (N.grpd.comp (mul_iso M.unit X) (N.tensorHom unit_iso (N.grpd.id (toGrpd.obj X)))) =
    N.leftUnitor (toGrpd.obj X)
  right_unit_compat : ∀ X,
    N.grpd.comp (toGrpd.map (M.rightUnitor X))
      (N.grpd.comp (mul_iso X M.unit) (N.tensorHom (N.grpd.id (toGrpd.obj X)) unit_iso)) =
    N.rightUnitor (toGrpd.obj X)

def idMonFunctor (M : MonGrpd) : MonFunctor M M where
  toGrpd := idGrpdFunctor M.grpd
  mul_iso := fun X Y => M.grpd.id (M.tensorObj X Y)
  mul_nat := fun f g => by dsimp only [idGrpdFunctor]; rw [M.grpd.id_comp, M.grpd.comp_id]
  unit_iso := M.grpd.id M.unit
  assoc_compat := fun X Y Z => by
    dsimp only [idGrpdFunctor]
    rw [M.tensor_id, M.tensor_id, M.grpd.comp_id, M.grpd.id_comp, M.grpd.comp_id, M.grpd.id_comp]
  left_unit_compat := fun X => by
    dsimp only [idGrpdFunctor]
    rw [M.tensor_id, M.grpd.comp_id, M.grpd.comp_id]
  right_unit_compat := fun X => by
    dsimp only [idGrpdFunctor]
    rw [M.tensor_id, M.grpd.comp_id, M.grpd.comp_id]

def compMonFunctor {M N P : MonGrpd} (G : MonFunctor N P) (F : MonFunctor M N) :
    MonFunctor M P where
  toGrpd := compGrpdFunctor G.toGrpd F.toGrpd
  mul_iso := fun X Y => P.grpd.comp (G.toGrpd.map (F.mul_iso X Y)) (G.mul_iso (F.toGrpd.obj X) (F.toGrpd.obj Y))
  mul_nat := fun f g => by
    dsimp only [compGrpdFunctor]
    rw [P.grpd.comp_assoc, G.mul_nat, ← P.grpd.comp_assoc, ← G.toGrpd.map_comp, F.mul_nat,
        G.toGrpd.map_comp, P.grpd.comp_assoc]
  unit_iso := P.grpd.comp (G.toGrpd.map F.unit_iso) G.unit_iso
  assoc_compat := fun X Y Z => by
    dsimp only [compGrpdFunctor]
    have hF := congrArg G.toGrpd.map (F.assoc_compat X Y Z)
    rw [G.toGrpd.map_comp, G.toGrpd.map_comp, G.toGrpd.map_comp, G.toGrpd.map_comp] at hF
    have hG := G.assoc_compat (F.toGrpd.obj X) (F.toGrpd.obj Y) (F.toGrpd.obj Z)
    -- Left-hand side rewriting
    have hL1 : P.tensorHom (P.grpd.comp (G.toGrpd.map (F.mul_iso X Y)) (G.mul_iso (F.toGrpd.obj X) (F.toGrpd.obj Y)))
        (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj Z))) =
        P.grpd.comp (P.tensorHom (G.toGrpd.map (F.mul_iso X Y)) (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj Z))))
          (P.tensorHom (G.mul_iso (F.toGrpd.obj X) (F.toGrpd.obj Y)) (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj Z)))) := by
      rw [← P.tensor_comp, P.grpd.id_comp]
    have hR1 : P.tensorHom (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X)))
        (P.grpd.comp (G.toGrpd.map (F.mul_iso Y Z)) (G.mul_iso (F.toGrpd.obj Y) (F.toGrpd.obj Z))) =
        P.grpd.comp (P.tensorHom (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))) (G.toGrpd.map (F.mul_iso Y Z)))
          (P.tensorHom (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))) (G.mul_iso (F.toGrpd.obj Y) (F.toGrpd.obj Z))) := by
      rw [← P.tensor_comp, P.grpd.id_comp]
    rw [hL1, hR1]
    have hnatL := G.mul_nat (F.mul_iso X Y) (N.grpd.id (F.toGrpd.obj Z))
    rw [G.toGrpd.map_id] at hnatL
    have hnatR := G.mul_nat (N.grpd.id (F.toGrpd.obj X)) (F.mul_iso Y Z)
    rw [G.toGrpd.map_id] at hnatR
    -- Simplify LHS using hnatL, hF, and hG
    calc
      P.grpd.comp (G.toGrpd.map (F.toGrpd.map (M.assoc X Y Z)))
          (P.grpd.comp (P.grpd.comp (G.toGrpd.map (F.mul_iso (M.tensorObj X Y) Z)) (G.mul_iso (F.toGrpd.obj (M.tensorObj X Y)) (F.toGrpd.obj Z)))
            (P.grpd.comp (P.tensorHom (G.toGrpd.map (F.mul_iso X Y)) (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj Z))))
              (P.tensorHom (G.mul_iso (F.toGrpd.obj X) (F.toGrpd.obj Y)) (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj Z))))))
        = P.grpd.comp (G.toGrpd.map (F.toGrpd.map (M.assoc X Y Z)))
            (P.grpd.comp (G.toGrpd.map (F.mul_iso (M.tensorObj X Y) Z))
              (P.grpd.comp (P.grpd.comp (G.mul_iso (F.toGrpd.obj (M.tensorObj X Y)) (F.toGrpd.obj Z))
                (P.tensorHom (G.toGrpd.map (F.mul_iso X Y)) (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj Z)))))
                (P.tensorHom (G.mul_iso (F.toGrpd.obj X) (F.toGrpd.obj Y)) (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj Z)))))) := by
          simp only [P.grpd.comp_assoc]
      _ = P.grpd.comp (G.toGrpd.map (F.toGrpd.map (M.assoc X Y Z)))
            (P.grpd.comp (G.toGrpd.map (F.mul_iso (M.tensorObj X Y) Z))
              (P.grpd.comp (G.toGrpd.map (N.tensorHom (F.mul_iso X Y) (N.grpd.id (F.toGrpd.obj Z))))
                (P.grpd.comp (G.mul_iso (N.tensorObj (F.toGrpd.obj X) (F.toGrpd.obj Y)) (F.toGrpd.obj Z))
                  (P.tensorHom (G.mul_iso (F.toGrpd.obj X) (F.toGrpd.obj Y)) (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj Z))))))) := by
          rw [hnatL]; simp only [P.grpd.comp_assoc]
      _ = P.grpd.comp (P.grpd.comp (G.toGrpd.map (F.toGrpd.map (M.assoc X Y Z)))
            (P.grpd.comp (G.toGrpd.map (F.mul_iso (M.tensorObj X Y) Z))
              (G.toGrpd.map (N.tensorHom (F.mul_iso X Y) (N.grpd.id (F.toGrpd.obj Z))))))
            (P.grpd.comp (G.mul_iso (N.tensorObj (F.toGrpd.obj X) (F.toGrpd.obj Y)) (F.toGrpd.obj Z))
              (P.tensorHom (G.mul_iso (F.toGrpd.obj X) (F.toGrpd.obj Y)) (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj Z))))) := by
          simp only [P.grpd.comp_assoc]
      _ = P.grpd.comp (G.toGrpd.map (F.mul_iso X (M.tensorObj Y Z)))
            (P.grpd.comp (G.toGrpd.map (N.tensorHom (N.grpd.id (F.toGrpd.obj X)) (F.mul_iso Y Z)))
              (P.grpd.comp (G.toGrpd.map (N.assoc (F.toGrpd.obj X) (F.toGrpd.obj Y) (F.toGrpd.obj Z)))
                (P.grpd.comp (G.mul_iso (N.tensorObj (F.toGrpd.obj X) (F.toGrpd.obj Y)) (F.toGrpd.obj Z))
                  (P.tensorHom (G.mul_iso (F.toGrpd.obj X) (F.toGrpd.obj Y)) (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj Z))))))) := by
          rw [hF]; simp only [P.grpd.comp_assoc]
      _ = P.grpd.comp (G.toGrpd.map (F.mul_iso X (M.tensorObj Y Z)))
            (P.grpd.comp (G.toGrpd.map (N.tensorHom (N.grpd.id (F.toGrpd.obj X)) (F.mul_iso Y Z)))
              (P.grpd.comp (G.mul_iso (F.toGrpd.obj X) (N.tensorObj (F.toGrpd.obj Y) (F.toGrpd.obj Z)))
                (P.grpd.comp (P.tensorHom (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))) (G.mul_iso (F.toGrpd.obj Y) (F.toGrpd.obj Z)))
                  (P.assoc (G.toGrpd.obj (F.toGrpd.obj X)) (G.toGrpd.obj (F.toGrpd.obj Y)) (G.toGrpd.obj (F.toGrpd.obj Z)))))) := by
          rw [hG]
      _ = P.grpd.comp (P.grpd.comp (G.toGrpd.map (F.mul_iso X (M.tensorObj Y Z)))
            (G.mul_iso (F.toGrpd.obj X) (F.toGrpd.obj (M.tensorObj Y Z))))
            (P.grpd.comp (P.grpd.comp (P.tensorHom (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))) (G.toGrpd.map (F.mul_iso Y Z)))
              (P.tensorHom (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))) (G.mul_iso (F.toGrpd.obj Y) (F.toGrpd.obj Z))))
              (P.assoc (G.toGrpd.obj (F.toGrpd.obj X)) (G.toGrpd.obj (F.toGrpd.obj Y)) (G.toGrpd.obj (F.toGrpd.obj Z)))) := by
          simp only [P.grpd.comp_assoc]
          rw [← P.grpd.comp_assoc (G.toGrpd.map (N.tensorHom (N.grpd.id (F.toGrpd.obj X)) (F.mul_iso Y Z))),
              ← hnatR]
          simp only [P.grpd.comp_assoc]
  left_unit_compat := fun X => by
    dsimp only [compGrpdFunctor]
    have hF := congrArg G.toGrpd.map (F.left_unit_compat X)
    rw [G.toGrpd.map_comp, G.toGrpd.map_comp] at hF
    have hnat := G.mul_nat F.unit_iso (N.grpd.id (F.toGrpd.obj X))
    rw [G.toGrpd.map_id] at hnat
    have ht : P.tensorHom (P.grpd.comp (G.toGrpd.map F.unit_iso) G.unit_iso) (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))) =
        P.grpd.comp (P.tensorHom (G.toGrpd.map F.unit_iso) (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))))
          (P.tensorHom G.unit_iso (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X)))) := by
      rw [← P.tensor_comp, P.grpd.id_comp]
    rw [ht]
    calc
      P.grpd.comp (G.toGrpd.map (F.toGrpd.map (M.leftUnitor X)))
          (P.grpd.comp (P.grpd.comp (G.toGrpd.map (F.mul_iso M.unit X)) (G.mul_iso (F.toGrpd.obj M.unit) (F.toGrpd.obj X)))
            (P.grpd.comp (P.tensorHom (G.toGrpd.map F.unit_iso) (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))))
              (P.tensorHom G.unit_iso (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))))))
        = P.grpd.comp (G.toGrpd.map (F.toGrpd.map (M.leftUnitor X)))
            (P.grpd.comp (G.toGrpd.map (F.mul_iso M.unit X))
              (P.grpd.comp (P.grpd.comp (G.mul_iso (F.toGrpd.obj M.unit) (F.toGrpd.obj X))
                (P.tensorHom (G.toGrpd.map F.unit_iso) (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X)))))
                (P.tensorHom G.unit_iso (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X)))))) := by
          simp only [P.grpd.comp_assoc]
      _ = P.grpd.comp (P.grpd.comp (G.toGrpd.map (F.toGrpd.map (M.leftUnitor X)))
            (P.grpd.comp (G.toGrpd.map (F.mul_iso M.unit X))
              (G.toGrpd.map (N.tensorHom F.unit_iso (N.grpd.id (F.toGrpd.obj X))))))
            (P.grpd.comp (G.mul_iso N.unit (F.toGrpd.obj X))
              (P.tensorHom G.unit_iso (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))))) := by
          rw [hnat]; simp only [P.grpd.comp_assoc]
      _ = P.grpd.comp (G.toGrpd.map (N.leftUnitor (F.toGrpd.obj X)))
            (P.grpd.comp (G.mul_iso N.unit (F.toGrpd.obj X))
              (P.tensorHom G.unit_iso (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))))) := by
          rw [hF]
      _ = P.leftUnitor (G.toGrpd.obj (F.toGrpd.obj X)) := G.left_unit_compat (F.toGrpd.obj X)
  right_unit_compat := fun X => by
    dsimp only [compGrpdFunctor]
    have hF := congrArg G.toGrpd.map (F.right_unit_compat X)
    rw [G.toGrpd.map_comp, G.toGrpd.map_comp] at hF
    have hnat := G.mul_nat (N.grpd.id (F.toGrpd.obj X)) F.unit_iso
    rw [G.toGrpd.map_id] at hnat
    have ht : P.tensorHom (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))) (P.grpd.comp (G.toGrpd.map F.unit_iso) G.unit_iso) =
        P.grpd.comp (P.tensorHom (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))) (G.toGrpd.map F.unit_iso))
          (P.tensorHom (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))) G.unit_iso) := by
      rw [← P.tensor_comp, P.grpd.id_comp]
    rw [ht]
    calc
      P.grpd.comp (G.toGrpd.map (F.toGrpd.map (M.rightUnitor X)))
          (P.grpd.comp (P.grpd.comp (G.toGrpd.map (F.mul_iso X M.unit)) (G.mul_iso (F.toGrpd.obj X) (F.toGrpd.obj M.unit)))
            (P.grpd.comp (P.tensorHom (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))) (G.toGrpd.map F.unit_iso))
              (P.tensorHom (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))) G.unit_iso)))
        = P.grpd.comp (G.toGrpd.map (F.toGrpd.map (M.rightUnitor X)))
            (P.grpd.comp (G.toGrpd.map (F.mul_iso X M.unit))
              (P.grpd.comp (P.grpd.comp (G.mul_iso (F.toGrpd.obj X) (F.toGrpd.obj M.unit))
                (P.tensorHom (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))) (G.toGrpd.map F.unit_iso)))
                (P.tensorHom (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))) G.unit_iso))) := by
          simp only [P.grpd.comp_assoc]
      _ = P.grpd.comp (P.grpd.comp (G.toGrpd.map (F.toGrpd.map (M.rightUnitor X)))
            (P.grpd.comp (G.toGrpd.map (F.mul_iso X M.unit))
              (G.toGrpd.map (N.tensorHom (N.grpd.id (F.toGrpd.obj X)) F.unit_iso))))
            (P.grpd.comp (G.mul_iso (F.toGrpd.obj X) N.unit)
              (P.tensorHom (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))) G.unit_iso)) := by
          rw [hnat]; simp only [P.grpd.comp_assoc]
      _ = P.grpd.comp (G.toGrpd.map (N.rightUnitor (F.toGrpd.obj X)))
            (P.grpd.comp (G.mul_iso (F.toGrpd.obj X) N.unit)
              (P.tensorHom (P.grpd.id (G.toGrpd.obj (F.toGrpd.obj X))) G.unit_iso)) := by
          rw [hF]
      _ = P.rightUnitor (G.toGrpd.obj (F.toGrpd.obj X)) := G.right_unit_compat (F.toGrpd.obj X)

/-- Induced functor `F.op : M^op → N^op` under the $C_2$-action on `MonGrpd`. -/
def MonFunctor.op {M N : MonGrpd} (F : MonFunctor M N) : MonFunctor M.op N.op where
  toGrpd := F.toGrpd
  mul_iso := fun X Y => F.mul_iso Y X
  mul_nat := fun f g => F.mul_nat g f
  unit_iso := F.unit_iso
  assoc_compat := fun X Y Z => by
    dsimp only [MonGrpd.op]
    have hF := F.assoc_compat Z Y X
    have h1 := congrArg (fun k => N.grpd.comp (F.toGrpd.map (M.grpd.inv (M.assoc Z Y X)))
      (N.grpd.comp k (N.grpd.inv (N.assoc (F.toGrpd.obj Z) (F.toGrpd.obj Y) (F.toGrpd.obj X))))) hF
    have hmap_inv : ∀ {A B} (u : M.grpd.Hom A B),
        N.grpd.comp (F.toGrpd.map (M.grpd.inv u)) (F.toGrpd.map u) = N.grpd.id (F.toGrpd.obj A) := by
      intro A B u
      rw [← F.toGrpd.map_comp, M.grpd.inv_comp, F.toGrpd.map_id]
    rw [← N.grpd.comp_assoc, ← N.grpd.comp_assoc, hmap_inv, N.grpd.id_comp] at h1
    simp only [N.grpd.comp_assoc, N.grpd.comp_inv, N.grpd.comp_id] at h1
    exact h1.symm
  left_unit_compat := fun X => F.right_unit_compat X
  right_unit_compat := fun X => F.left_unit_compat X

structure MonNatIso {M N : MonGrpd} (F G : MonFunctor M N) where
  comp : ∀ X, N.grpd.Hom (F.toGrpd.obj X) (G.toGrpd.obj X)
  nat : ∀ {X Y} (f : M.grpd.Hom X Y),
    N.grpd.comp (comp Y) (F.toGrpd.map f) = N.grpd.comp (G.toGrpd.map f) (comp X)
  mul_compat : ∀ X Y,
    N.grpd.comp (comp (M.tensorObj X Y)) (F.mul_iso X Y) =
    N.grpd.comp (G.mul_iso X Y) (N.tensorHom (comp X) (comp Y))
  unit_compat : N.grpd.comp (comp M.unit) F.unit_iso = G.unit_iso

structure MonEquiv (M N : MonGrpd) where
  toFun : MonFunctor M N
  invFun : MonFunctor N M
  left_iso : MonNatIso (compMonFunctor invFun toFun) (idMonFunctor M)
  right_iso : MonNatIso (compMonFunctor toFun invFun) (idMonFunctor N)

/-! ### Part 3: Symmetric Monoidal Groupoids and Coherent $C_2$-Fixed Monoidal Groupoids -/

structure SymMonGrpd where
  mon : MonGrpd
  braid : ∀ X Y, mon.grpd.Hom (mon.tensorObj X Y) (mon.tensorObj Y X)
  braid_nat : ∀ {X1 X2 Y1 Y2} (f : mon.grpd.Hom X1 X2) (g : mon.grpd.Hom Y1 Y2),
    mon.grpd.comp (braid X2 Y2) (mon.tensorHom f g) =
    mon.grpd.comp (mon.tensorHom g f) (braid X1 Y1)
  hexagon1 : ∀ X Y Z,
    mon.grpd.comp (mon.assoc Y Z X) (mon.grpd.comp (braid X (mon.tensorObj Y Z)) (mon.assoc X Y Z)) =
    mon.grpd.comp (mon.tensorHom (mon.grpd.id Y) (braid X Z))
      (mon.grpd.comp (mon.assoc Y X Z) (mon.tensorHom (braid X Y) (mon.grpd.id Z)))
  symm : ∀ X Y, mon.grpd.comp (braid Y X) (braid X Y) = mon.grpd.id (mon.tensorObj X Y)

/-- An object of `MonGrpd^{hC_2} ×_{Grpd^{hC_2}} Grpd`: a monoidal groupoid `mon` equipped with a
    coherent anti-monoidal involution `τ : mon → mon.op` lifting `id` on the underlying groupoid,
    whose square `τ.op ∘ τ` is strictly `id` (with identity coherence `η = id`). -/
structure C2FixedStr (M : MonGrpd) where
  tau : MonFunctor M M.op
  tau_lifts_obj : ∀ X, tau.toGrpd.obj X = X
  tau_lifts_map : ∀ {X Y} (f : M.grpd.Hom X Y),
    tau.toGrpd.map f = cast (by dsimp only [MonGrpd.op]; rw [tau_lifts_obj X, tau_lifts_obj Y]) f
  tau_invol_mul : ∀ X Y,
    M.grpd.comp (tau.toGrpd.map (tau.mul_iso X Y))
      (cast (by dsimp only [MonGrpd.op]; rw [tau_lifts_obj X, tau_lifts_obj Y]) (tau.mul_iso Y X)) =
    cast (by dsimp only [MonGrpd.op]; rw [tau_lifts_obj, tau_lifts_obj]) (M.grpd.id (M.tensorObj X Y))
  tau_invol_unit :
    M.grpd.comp (tau.toGrpd.map tau.unit_iso) tau.unit_iso =
    cast (by dsimp only [MonGrpd.op]; rw [tau_lifts_obj, tau_lifts_obj]) (M.grpd.id M.unit)

/-- An equivalence in `MonGrpd^{hC_2} ×_{Grpd^{hC_2}} Grpd` between `(M, X)` and `(N, Y)`. -/
structure C2FixedEquiv {M N : MonGrpd} (X : C2FixedStr M) (Y : C2FixedStr N) where
  equiv : MonEquiv M N
  compat : MonNatIso (compMonFunctor Y.tau equiv.toFun) (compMonFunctor equiv.toFun.op X.tau)

/-! ### Part 4: Concrete Counterexample $\mathcal{G}(\mathbb{Z}/4, \mathbb{Z}/2)$ and Cohomological Obstruction -/

/-- Abelian group structure for skeletal Picard groupoids $\mathcal{G}(A, B)$. -/
structure AbData where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

def ZMod4 : AbData where
  carrier := Fin 4
  zero := ⟨0, by omega⟩
  add := fun a b => ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by omega)⟩
  neg := fun a => ⟨(4 - a.val) % 4, Nat.mod_lt _ (by omega)⟩
  add_assoc := fun a b c => Fin.ext (by dsimp only; omega)
  zero_add := fun a => Fin.ext (by dsimp only; omega)
  add_left_neg := fun a => Fin.ext (by dsimp only; omega)
  add_comm := fun a b => Fin.ext (by dsimp only; omega)

def ZMod2 : AbData where
  carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl

/-- Alternating bicharacter `γ : A × A → B` (strict-associator symmetric monoidal braiding on
    the skeletal Picard groupoid `G(A, B)`). -/
def IsAltBichar (A B : AbData) (γ : A.carrier → A.carrier → B.carrier) : Prop :=
  (∀ x y z, γ (A.add x y) z = B.add (γ x z) (γ y z)) ∧
  (∀ x y z, γ x (A.add y z) = B.add (γ x y) (γ x z)) ∧
  (∀ x y, B.add (γ x y) (γ y x) = B.zero)

/-- Normalized alternating 2-cocycle `μ : A × A → B` (coherent $C_2$-fixed anti-monoidal
    involution lifting `id` on `G(A, B)`). -/
def IsAlt2Cocycle (A B : AbData) (μ : A.carrier → A.carrier → B.carrier) : Prop :=
  (∀ x y z, B.add (μ x (A.add y z)) (μ y z) = B.add (μ (A.add x y) z) (μ x y)) ∧
  (∀ x, μ A.zero x = B.zero) ∧
  (∀ x, μ x A.zero = B.zero) ∧
  (∀ x y, B.add (μ x y) (μ y x) = B.zero)

/-- The nontrivial symmetric 2-cocycle `μ(x, y) = ⌊(x + y) / 4⌋ mod 2` on `ZMod4 × ZMod4 → ZMod2`. -/
def muZ4Z2 (x y : Fin 4) : Bool :=
  decide (4 ≤ x.val + y.val)

/-- Skeletal Picard groupoid `G(A, B)` with objects `A`, `Hom(x, y) = PLift (x = y) × B`. -/
def picardGrpd (A B : AbData) : Grpd where
  Obj := A.carrier
  Hom := fun x y => PLift (x = y) × B.carrier
  id := fun _ => (⟨rfl⟩, B.zero)
  comp := fun g f => (⟨f.1.down.trans g.1.down⟩, B.add g.2 f.2)
  inv := fun f => (⟨f.1.down.symm⟩, B.neg f.2)
  id_comp := fun f => Prod.ext rfl (B.zero_add f.2)
  comp_id := fun f => Prod.ext rfl (by rw [B.add_comm, B.zero_add])
  comp_assoc := fun h g f => Prod.ext rfl (B.add_assoc h.2 g.2 f.2)
  inv_comp := fun f => Prod.ext rfl (B.add_left_neg f.2)
  comp_inv := fun f => Prod.ext rfl (by rw [B.add_comm, B.add_left_neg])

/-- Strict skeletal Picard monoidal groupoid `(G(A, B), +, 0)`. -/
def picardMonGrpd (A B : AbData) : MonGrpd where
  grpd := picardGrpd A B
  tensorObj := A.add
  tensorHom := fun f g => (⟨by rw [f.1.down, g.1.down]⟩, B.add f.2 g.2)
  tensor_id := fun _ _ => Prod.ext rfl (B.zero_add B.zero)
  tensor_comp := fun f2 f1 g2 g1 => Prod.ext rfl (by
    dsimp only [picardGrpd]
    rw [B.add_assoc, ← B.add_assoc f1.2 g2.2 g1.2, B.add_comm f1.2 g2.2,
        B.add_assoc g2.2 f1.2 g1.2, ← B.add_assoc])
  unit := A.zero
  assoc := fun X Y Z => (⟨A.add_assoc X Y Z⟩, B.zero)
  assoc_nat := fun f g h => Prod.ext rfl (by
    dsimp only [picardGrpd]
    rw [B.zero_add, B.add_comm _ B.zero, B.zero_add, B.add_assoc])
  leftUnitor := fun X => (⟨A.zero_add X⟩, B.zero)
  leftUnitor_nat := fun f => Prod.ext rfl (by
    dsimp only [picardGrpd]
    rw [B.zero_add, B.zero_add, B.add_comm _ B.zero, B.zero_add])
  rightUnitor := fun X => (⟨by let X' : A.carrier := X; change A.add X' A.zero = X'; rw [A.add_comm, A.zero_add]⟩, B.zero)
  rightUnitor_nat := fun f => Prod.ext rfl (by
    dsimp only [picardGrpd]
    rw [B.zero_add, B.add_comm f.2 B.zero, B.zero_add])
  pentagon := fun _ _ _ _ => Prod.ext rfl (by
    dsimp only [picardGrpd]
    simp only [B.zero_add])
  triangle := fun _ _ => Prod.ext rfl (by
    dsimp only [picardGrpd]
    simp only [B.zero_add])

/-- Concrete counterexample object in `MonGrpd^{hC_2} ×_{Grpd^{hC_2}} Grpd`:
    `G(Z/4, Z/2)` equipped with the anti-monoidal involution `τ_μ = (id, muZ4Z2)`. -/
def counterexampleC2 : C2FixedStr (picardMonGrpd ZMod4 ZMod2) where
  tau :=
    { toGrpd := idGrpdFunctor (picardGrpd ZMod4 ZMod2)
      mul_iso := fun X Y => (⟨ZMod4.add_comm Y X⟩, muZ4Z2 X Y)
      mul_nat := fun {X1 _ Y1 _} f g => Prod.ext rfl (by
        rcases f with ⟨⟨hf⟩, fb⟩; rcases g with ⟨⟨hg⟩, gb⟩
        subst hf; subst hg
        dsimp only [picardMonGrpd, picardGrpd, MonGrpd.op, idGrpdFunctor, ZMod2]
        cases muZ4Z2 X1 Y1 <;> cases fb <;> cases gb <;> rfl)
      unit_iso := (⟨rfl⟩, false)
      assoc_compat := fun X Y Z => Prod.ext rfl (by
        dsimp only [picardMonGrpd, picardGrpd, MonGrpd.op, idGrpdFunctor, ZMod4, ZMod2, muZ4Z2]
        rcases X with ⟨x, hx⟩; rcases Y with ⟨y, hy⟩; rcases Z with ⟨z, hz⟩
        revert x y z
        decide)
      left_unit_compat := fun X => Prod.ext rfl (by
        dsimp only [picardMonGrpd, picardGrpd, MonGrpd.op, idGrpdFunctor, ZMod4, ZMod2, muZ4Z2]
        rcases X with ⟨x, hx⟩
        revert x
        decide)
      right_unit_compat := fun X => Prod.ext rfl (by
        dsimp only [picardMonGrpd, picardGrpd, MonGrpd.op, idGrpdFunctor, ZMod4, ZMod2, muZ4Z2]
        rcases X with ⟨x, hx⟩
        revert x
        decide) }
  tau_lifts_obj := fun _ => rfl
  tau_lifts_map := fun _ => rfl
  tau_invol_mul := fun X Y => Prod.ext rfl (by
    simp only
    dsimp only [picardMonGrpd, picardGrpd, idGrpdFunctor, ZMod2, muZ4Z2]
    rcases X with ⟨x, hx⟩; rcases Y with ⟨y, hy⟩
    revert x y
    decide)
  tau_invol_unit := rfl

/-! ### Main Theorem -/

theorem main :
    -- (1) 0-truncated positive baseline (V = Set): a monoid has an anti-involution lifting `id`
    --     if and only if it is commutative.
    (∀ M : MonoidData, Nonempty (MonoidIdAntiInv M) ↔ ∀ x y : M.carrier, M.mul x y = M.mul y x) ∧
    -- (2) Canonical functor Φ : SymMonGrpd → MonGrpd^{hC_2} ×_{Grpd^{hC_2}} Grpd,
    --     and (3) Main negative answer on V = Grpd: Φ is NOT essentially surjective —
    --     no symmetric monoidal groupoid S (strict or non-strict) refines `counterexampleC2`.
    (∃ Φ : ∀ S : SymMonGrpd, C2FixedStr S.mon,
      (∀ (S : SymMonGrpd) (X Y : S.mon.grpd.Obj),
        (Φ S).tau.mul_iso X Y =
        cast (by dsimp only [MonGrpd.op]; rw [(Φ S).tau_lifts_obj X, (Φ S).tau_lifts_obj Y, (Φ S).tau_lifts_obj]) (S.braid Y X)) ∧
      (∀ S : SymMonGrpd, ¬ Nonempty (C2FixedEquiv (Φ S) counterexampleC2))) ∧
    -- (4) Exact cohomological obstruction on Picard groupoids:
    --     every alternating bicharacter is an alternating 2-cocycle, whereas `muZ4Z2` is an
    --     alternating 2-cocycle on (Z/4, Z/2) not cohomologous to any alternating bicharacter.
    (∀ (A B : AbData) (γ : A.carrier → A.carrier → B.carrier),
      IsAltBichar A B γ → IsAlt2Cocycle A B γ) ∧
    IsAlt2Cocycle ZMod4 ZMod2 muZ4Z2 ∧
    (∀ (γ : Fin 4 → Fin 4 → Bool) (f : Fin 4 → Bool),
      IsAltBichar ZMod4 ZMod2 γ →
      ∃ x y : Fin 4, muZ4Z2 x y ≠ xor (γ x y) (xor (f x) (xor (f y) (f (ZMod4.add x y))))) := by
  sorry

end OMA.S_mo_512589
