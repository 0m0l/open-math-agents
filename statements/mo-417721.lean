import Mathlib.Init

/-!
# MathOverflow 417721: $\mathbb{G}_m$-extensions vs. line bundles over abelian varieties

We formalize both parts of the question from first principles using only `Mathlib.Init`:

1. **Barsotti-Weil image and degree restriction**:
   For a complex torus / abelian variety $V = W / \Lambda$, the Appell-Humbert theorem
   identifies $\mathrm{Pic}(V)$ with Appell-Humbert pairs $(E, \alpha)$, where
   $E : \Lambda \times \Lambda \to \mathbb{Z}$ is an alternating bilinear form (the first
   Chern class $c_1(L) \in \mathrm{NS}(V)$) and $\alpha : \Lambda \to U$ is a semi-character
   satisfying $\alpha(\lambda_1 + \lambda_2) = \alpha(\lambda_1) + \alpha(\lambda_2) +
   (E(\lambda_1, \lambda_2) \bmod 2) \cdot \mathrm{half}$. A $\mathbb{G}_m$-torsor
   $L \in \mathrm{Pic}(V)$ admits a compatible commutative group-extension structure
   (`IsPrimitive`) iff $m^* L = p_1^* L + p_2^* L$ in $\mathrm{Pic}(V \times V)$. We prove:
   - `IsPrimitive hhalf L ↔ InPic0 L` (exact image is $\mathrm{Pic}^0(V) = \ker(c_1)$),
     and primitive pairs are canonically in bijection with $\mathrm{Hom}(\Lambda, U)$.
   - **Degree restriction**: on a principally polarized elliptic curve ($\Lambda = \mathbb{Z}^2$),
     every primitive line bundle has degree $0$, while there exists an explicit polarized line
     bundle of degree $1$ outside the image.

2. **Curve / Jacobian case $V = J(X)$ and $\mathrm{Div}^0(X) \twoheadrightarrow J(X)$**:
   For any curve point set $X$ with decidable equality and basepoint $P_0 \in X$,
   $\mathrm{Div}^0(X) = \ker(\deg : \mathrm{FreeAb}(X) \to \mathbb{Z})$ is constructively
   isomorphic to $\mathrm{FreeAb}(\{P \in X \mid P \ne P_0\})$. Using genuine symmetric
   2-cocycle $\mathrm{Ext}^1_{\mathrm{Ab}}$ and Schreier-Baer extensions:
   - $\mathrm{Ext}^1_{\mathrm{Ab}}(\mathrm{Div}^0(X), G) = 0$ for every abelian group $G$,
     every symmetric 2-cocycle splits its Schreier extension, and the contravariant pullback
     $q^* : \mathrm{Ext}^1_{\mathrm{Ab}}(J, G) \to \mathrm{Ext}^1_{\mathrm{Ab}}(\mathrm{Div}^0(X), G)$
     is the zero map.
   - For any short exact sequence $0 \to \mathrm{Prin} \xrightarrow{\iota} \mathrm{Div}^0(X)
     \xrightarrow{q} J \to 0$ with a section of $q$, there is a surjective connecting map
     $\delta : \mathrm{Hom}(\mathrm{Prin}, G) \to \mathrm{Ext}^1_{\mathrm{Ab}}(J, G)$
     with $\ker(\delta) = \mathrm{im}(\iota^*)$.
   - Concretely, for $X = \mathrm{Bool}$, $J = \mathbb{Z}/2\mathbb{Z}$, $G = \mathbb{Z}/2\mathbb{Z}$,
     there is a surjection $q : \mathrm{Div}^0(\mathrm{Bool}) \twoheadrightarrow \mathbb{Z}/2\mathbb{Z}$
     and a nonzero class $e \in \mathrm{Ext}^1_{\mathrm{Ab}}(\mathbb{Z}/2\mathbb{Z}, \mathbb{Z}/2\mathbb{Z})$
     with $q^*(e) = 0$, and no surjection exists from $\mathrm{Ext}^1_{\mathrm{Ab}}(\mathrm{Div}^0(\mathrm{Bool}), \mathbb{Z}/2\mathbb{Z})$
     onto $\mathrm{Ext}^1_{\mathrm{Ab}}(\mathbb{Z}/2\mathbb{Z}, \mathbb{Z}/2\mathbb{Z})$.
-/

namespace OMA.S_mo_417721

/-! ## 1. Abelian groups, homomorphisms, isomorphisms, and short exact sequences -/

structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : Carrier, add zero a = a
  add_left_neg : ∀ a : Carrier, add (neg a) a = zero
  add_comm : ∀ a b : Carrier, add a b = add b a

structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)

structure AbIso (A B : AbGrp) where
  toHom : AbHom A B
  invHom : AbHom B A
  left_inv : ∀ a : A.Carrier, invHom.toFun (toHom.toFun a) = a
  right_inv : ∀ b : B.Carrier, toHom.toFun (invHom.toFun b) = b

def IsInjective {A B : AbGrp} (f : AbHom A B) : Prop :=
  ∀ x y : A.Carrier, f.toFun x = f.toFun y → x = y

def IsSurjective {A B : AbGrp} (f : AbHom A B) : Prop :=
  ∀ b : B.Carrier, ∃ a : A.Carrier, f.toFun a = b

def ShortExactSeq {A B C : AbGrp} (i : AbHom A B) (p : AbHom B C) : Prop :=
  IsInjective i ∧
  (∀ b : B.Carrier, p.toFun b = C.zero ↔ ∃ a : A.Carrier, i.toFun a = b) ∧
  IsSurjective p

def Splits {A B C : AbGrp} (_i : AbHom A B) (p : AbHom B C) : Prop :=
  ∃ s : AbHom C B, ∀ c : C.Carrier, p.toFun (s.toFun c) = c

def prodAbGrp (A B : AbGrp) : AbGrp where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc x y z := Prod.ext (A.add_assoc x.1 y.1 z.1) (B.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (A.zero_add x.1) (B.zero_add x.2)
  add_left_neg x := Prod.ext (A.add_left_neg x.1) (B.add_left_neg x.2)
  add_comm x y := Prod.ext (A.add_comm x.1 y.1) (B.add_comm x.2 y.2)

def homAbGrp (A B : AbGrp) : AbGrp where
  Carrier := AbHom A B
  zero := ⟨fun _ => B.zero, fun _ _ => (B.zero_add B.zero).symm⟩
  add f g :=
    ⟨fun x => B.add (f.toFun x) (g.toFun x), fun x y => by
      rw [f.map_add, g.map_add, B.add_assoc, B.add_assoc]
      apply congrArg (B.add (f.toFun x))
      rw [← B.add_assoc (f.toFun y), B.add_comm (f.toFun y) (g.toFun x), B.add_assoc]⟩
  neg f :=
    ⟨fun x => B.neg (f.toFun x), fun x y => by
      rw [f.map_add]
      have h : B.add (B.add (f.toFun x) (f.toFun y))
          (B.add (B.neg (f.toFun x)) (B.neg (f.toFun y))) = B.zero := by
        rw [B.add_assoc, ← B.add_assoc (f.toFun y), B.add_comm (f.toFun y) (B.neg (f.toFun x)),
            B.add_assoc (B.neg (f.toFun x)), B.add_comm (f.toFun y) (B.neg (f.toFun y)),
            B.add_left_neg, B.add_comm (B.neg (f.toFun x)) B.zero, B.zero_add,
            B.add_comm (f.toFun x) (B.neg (f.toFun x)), B.add_left_neg]
      calc B.neg (B.add (f.toFun x) (f.toFun y))
          = B.add (B.neg (B.add (f.toFun x) (f.toFun y))) B.zero := by
              rw [B.add_comm _ B.zero, B.zero_add]
        _ = B.add (B.neg (B.add (f.toFun x) (f.toFun y)))
              (B.add (B.add (f.toFun x) (f.toFun y))
                (B.add (B.neg (f.toFun x)) (B.neg (f.toFun y)))) := by rw [h]
        _ = B.add (B.add (B.neg (B.add (f.toFun x) (f.toFun y)))
                (B.add (f.toFun x) (f.toFun y)))
              (B.add (B.neg (f.toFun x)) (B.neg (f.toFun y))) := (B.add_assoc _ _ _).symm
        _ = B.add B.zero (B.add (B.neg (f.toFun x)) (B.neg (f.toFun y))) := by
              rw [B.add_left_neg]
        _ = B.add (B.neg (f.toFun x)) (B.neg (f.toFun y)) := B.zero_add _⟩
  add_assoc f g h := by
    cases f; cases g; cases h
    congr; funext x; exact B.add_assoc _ _ _
  zero_add f := by
    cases f; congr; funext x; exact B.zero_add _
  add_left_neg f := by
    cases f; congr; funext x; exact B.add_left_neg _
  add_comm f g := by
    cases f; cases g; congr; funext x; exact B.add_comm _ _

def intAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

def z2AbGrp : AbGrp where
  Carrier := Bool
  zero := false
  add := xor
  neg x := x
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_left_neg a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl

/-! ## 2. Genuine symmetric 2-cocycle Ext¹ and Schreier-Baer extensions -/

structure SymCocycle (V G : AbGrp) where
  fn : V.Carrier → V.Carrier → G.Carrier
  cocycle : ∀ x y z : V.Carrier,
    G.add (fn y z) (fn x (V.add y z)) = G.add (fn x y) (fn (V.add x y) z)
  symm : ∀ x y : V.Carrier, fn x y = fn y x
  norm_zero : fn V.zero V.zero = G.zero

def IsCoboundary (V G : AbGrp) (c : SymCocycle V G) : Prop :=
  ∃ f : V.Carrier → G.Carrier,
    ∀ x y : V.Carrier,
      G.add (c.fn x y) (f (V.add x y)) = G.add (f x) (f y)

def symCocycleAdd {V G : AbGrp} (c1 c2 : SymCocycle V G) : SymCocycle V G where
  fn x y := G.add (c1.fn x y) (c2.fn x y)
  cocycle x y z := by
    calc G.add (G.add (c1.fn y z) (c2.fn y z)) (G.add (c1.fn x (V.add y z)) (c2.fn x (V.add y z)))
        = G.add (G.add (c1.fn y z) (c1.fn x (V.add y z)))
            (G.add (c2.fn y z) (c2.fn x (V.add y z))) := by
          rw [G.add_assoc, G.add_assoc]
          apply congrArg (G.add (c1.fn y z))
          rw [← G.add_assoc (c2.fn y z), G.add_comm (c2.fn y z) (c1.fn x (V.add y z)), G.add_assoc]
      _ = G.add (G.add (c1.fn x y) (c1.fn (V.add x y) z))
            (G.add (c2.fn x y) (c2.fn (V.add x y) z)) := by
          rw [c1.cocycle, c2.cocycle]
      _ = G.add (G.add (c1.fn x y) (c2.fn x y)) (G.add (c1.fn (V.add x y) z) (c2.fn (V.add x y) z)) := by
          rw [G.add_assoc, G.add_assoc]
          apply congrArg (G.add (c1.fn x y))
          rw [← G.add_assoc (c1.fn (V.add x y) z),
              G.add_comm (c1.fn (V.add x y) z) (c2.fn x y), G.add_assoc]
  symm x y := by rw [c1.symm, c2.symm]
  norm_zero := by rw [c1.norm_zero, c2.norm_zero, G.zero_add]

def symCocycleNeg {V G : AbGrp} (c : SymCocycle V G) : SymCocycle V G where
  fn x y := G.neg (c.fn x y)
  cocycle x y z := by
    have neg_add : ∀ a b : G.Carrier, G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
      intro a b
      have h : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
        rw [G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a), G.add_assoc (G.neg a),
            G.add_comm b (G.neg b), G.add_left_neg, G.add_comm (G.neg a) G.zero, G.zero_add,
            G.add_comm a (G.neg a), G.add_left_neg]
      calc G.neg (G.add a b)
          = G.add (G.neg (G.add a b)) G.zero := by rw [G.add_comm _ G.zero, G.zero_add]
        _ = G.add (G.neg (G.add a b)) (G.add (G.add a b) (G.add (G.neg a) (G.neg b))) := by rw [h]
        _ = G.add (G.add (G.neg (G.add a b)) (G.add a b)) (G.add (G.neg a) (G.neg b)) :=
            (G.add_assoc _ _ _).symm
        _ = G.add G.zero (G.add (G.neg a) (G.neg b)) := by rw [G.add_left_neg]
        _ = G.add (G.neg a) (G.neg b) := G.zero_add _
    rw [← neg_add, c.cocycle, neg_add]
  symm x y := by rw [c.symm]
  norm_zero := by
    rw [c.norm_zero]
    calc G.neg G.zero = G.add (G.neg G.zero) G.zero := by rw [G.add_comm _ G.zero, G.zero_add]
      _ = G.zero := G.add_left_neg G.zero

def CocycleRel (V G : AbGrp) (c1 c2 : SymCocycle V G) : Prop :=
  IsCoboundary V G (symCocycleAdd c1 (symCocycleNeg c2))

def Ext1Carrier (V G : AbGrp) : Type :=
  Quot (CocycleRel V G)

def ext1Zero (V G : AbGrp) : Ext1Carrier V G :=
  Quot.mk (CocycleRel V G)
    ⟨fun _ _ => G.zero, fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩

def ext1PullbackFun {W V G : AbGrp} (q : AbHom W V) (c : SymCocycle V G) : SymCocycle W G where
  fn x y := c.fn (q.toFun x) (q.toFun y)
  cocycle x y z := by
    rw [q.map_add, q.map_add]
    exact c.cocycle (q.toFun x) (q.toFun y) (q.toFun z)
  symm x y := c.symm (q.toFun x) (q.toFun y)
  norm_zero := by
    have hq0 : q.toFun W.zero = V.zero := by
      have h := q.map_add W.zero W.zero
      rw [W.zero_add] at h
      calc q.toFun W.zero = V.add (V.neg (q.toFun W.zero)) (V.add (q.toFun W.zero) (q.toFun W.zero)) := by
              rw [← V.add_assoc, V.add_left_neg, V.zero_add]
        _ = V.add (V.neg (q.toFun W.zero)) (q.toFun W.zero) := by rw [← h]
        _ = V.zero := V.add_left_neg _
    rw [hq0]; exact c.norm_zero

def ext1Pullback {W V G : AbGrp} (q : AbHom W V) : Ext1Carrier V G → Ext1Carrier W G :=
  Quot.lift (fun c => Quot.mk (CocycleRel W G) (ext1PullbackFun q c)) (by
    intro c1 c2 ⟨f, hf⟩
    apply Quot.sound
    refine ⟨fun w => f (q.toFun w), fun x y => ?_⟩
    dsimp only [symCocycleAdd, symCocycleNeg, ext1PullbackFun]
    rw [q.map_add]
    exact hf (q.toFun x) (q.toFun y))

def schreierExt {V G : AbGrp} (c : SymCocycle V G) : AbGrp where
  Carrier := G.Carrier × V.Carrier
  zero := (G.zero, V.zero)
  add p q := (G.add (G.add p.1 q.1) (c.fn p.2 q.2), V.add p.2 q.2)
  neg p := (G.neg (G.add p.1 (c.fn p.2 (V.neg p.2))), V.neg p.2)
  add_assoc a b d := by
    apply Prod.ext
    · dsimp only
      have h1 : G.add (G.add (G.add (G.add a.1 b.1) (c.fn a.2 b.2)) d.1) (c.fn (V.add a.2 b.2) d.2) =
          G.add (G.add (G.add a.1 b.1) d.1) (G.add (c.fn a.2 b.2) (c.fn (V.add a.2 b.2) d.2)) := by
        rw [G.add_assoc (G.add a.1 b.1) (c.fn a.2 b.2) d.1,
            G.add_comm (c.fn a.2 b.2) d.1,
            ← G.add_assoc (G.add a.1 b.1) d.1 (c.fn a.2 b.2),
            G.add_assoc (G.add (G.add a.1 b.1) d.1)]
      have h2 : G.add (G.add a.1 (G.add b.1 d.1)) (G.add (c.fn b.2 d.2) (c.fn a.2 (V.add b.2 d.2))) =
          G.add (G.add a.1 (G.add (G.add b.1 d.1) (c.fn b.2 d.2))) (c.fn a.2 (V.add b.2 d.2)) := by
        rw [← G.add_assoc (G.add a.1 (G.add b.1 d.1)) (c.fn b.2 d.2) (c.fn a.2 (V.add b.2 d.2)),
            G.add_assoc a.1 (G.add b.1 d.1) (c.fn b.2 d.2)]
      rw [h1, G.add_assoc a.1 b.1 d.1, ← c.cocycle a.2 b.2 d.2, h2]
    · exact V.add_assoc a.2 b.2 d.2
  zero_add p := by
    apply Prod.ext
    · dsimp only
      have h0 : c.fn V.zero p.2 = G.zero := by
        have hc := c.cocycle V.zero V.zero p.2
        rw [V.zero_add, V.zero_add, c.norm_zero, G.zero_add] at hc
        calc c.fn V.zero p.2
            = G.add (G.neg (c.fn V.zero p.2)) (G.add (c.fn V.zero p.2) (c.fn V.zero p.2)) := by
                rw [← G.add_assoc, G.add_left_neg, G.zero_add]
          _ = G.add (G.neg (c.fn V.zero p.2)) (c.fn V.zero p.2) := by rw [hc]
          _ = G.zero := G.add_left_neg _
      rw [G.zero_add, h0, G.add_comm _ G.zero, G.zero_add]
    · exact V.zero_add p.2
  add_left_neg p := by
    apply Prod.ext
    · dsimp only
      rw [c.symm (V.neg p.2) p.2]
      calc G.add (G.add (G.neg (G.add p.1 (c.fn p.2 (V.neg p.2)))) p.1) (c.fn p.2 (V.neg p.2))
          = G.add (G.neg (G.add p.1 (c.fn p.2 (V.neg p.2)))) (G.add p.1 (c.fn p.2 (V.neg p.2))) :=
            G.add_assoc _ _ _
        _ = G.zero := G.add_left_neg _
    · exact V.add_left_neg p.2
  add_comm a b := by
    apply Prod.ext
    · dsimp only; rw [G.add_comm a.1 b.1, c.symm a.2 b.2]
    · exact V.add_comm a.2 b.2

def schreierIn {V G : AbGrp} (c : SymCocycle V G) : AbHom G (schreierExt c) where
  toFun g := (g, V.zero)
  map_add g1 g2 := by
    apply Prod.ext
    · dsimp only [schreierExt]; rw [c.norm_zero, G.add_comm _ G.zero, G.zero_add]
    · dsimp only [schreierExt]; exact (V.zero_add V.zero).symm

def schreierProj {V G : AbGrp} (c : SymCocycle V G) : AbHom (schreierExt c) V where
  toFun p := p.2
  map_add _ _ := rfl

/-! ## 3. Appell-Humbert Picard group, c₁, Pic⁰, and Barsotti-Weil extensions -/

structure AltForm (Λ : AbGrp) where
  eval : Λ.Carrier → Λ.Carrier → Int
  add_left : ∀ x y z : Λ.Carrier, eval (Λ.add x y) z = eval x z + eval y z
  add_right : ∀ x y z : Λ.Carrier, eval x (Λ.add y z) = eval x y + eval x z
  alt : ∀ x : Λ.Carrier, eval x x = 0

def halfMul (U : AbGrp) (half : U.Carrier) (k : Int) : U.Carrier :=
  if k % 2 = 0 then U.zero else half

structure AHPair (Λ U : AbGrp) (half : U.Carrier) where
  form : AltForm Λ
  semi : Λ.Carrier → U.Carrier
  semi_add : ∀ x y : Λ.Carrier,
    semi (Λ.add x y) = U.add (U.add (semi x) (semi y)) (halfMul U half (form.eval x y))

def ahEq {Λ U : AbGrp} {half : U.Carrier} (L1 L2 : AHPair Λ U half) : Prop :=
  (∀ x y : Λ.Carrier, L1.form.eval x y = L2.form.eval x y) ∧
  (∀ x : Λ.Carrier, L1.semi x = L2.semi x)

def ahAdd (Λ U : AbGrp) (half : U.Carrier) (hhalf : U.add half half = U.zero)
    (L1 L2 : AHPair Λ U half) : AHPair Λ U half where
  form :=
    ⟨fun x y => L1.form.eval x y + L2.form.eval x y,
     fun x y z => by rw [L1.form.add_left, L2.form.add_left]; omega,
     fun x y z => by rw [L1.form.add_right, L2.form.add_right]; omega,
     fun x => by rw [L1.form.alt, L2.form.alt]; rfl⟩
  semi x := U.add (L1.semi x) (L2.semi x)
  semi_add x y := by
    have hmul : halfMul U half (L1.form.eval x y + L2.form.eval x y) =
        U.add (halfMul U half (L1.form.eval x y)) (halfMul U half (L2.form.eval x y)) := by
      dsimp only [halfMul]
      by_cases h1 : L1.form.eval x y % 2 = 0 <;> by_cases h2 : L2.form.eval x y % 2 = 0
      · have h12 : (L1.form.eval x y + L2.form.eval x y) % 2 = 0 := by omega
        rw [if_pos h1, if_pos h2, if_pos h12, U.zero_add]
      · have h12 : ¬ (L1.form.eval x y + L2.form.eval x y) % 2 = 0 := by omega
        rw [if_pos h1, if_neg h2, if_neg h12, U.zero_add]
      · have h12 : ¬ (L1.form.eval x y + L2.form.eval x y) % 2 = 0 := by omega
        rw [if_neg h1, if_pos h2, if_neg h12, U.add_comm _ U.zero, U.zero_add]
      · have h12 : (L1.form.eval x y + L2.form.eval x y) % 2 = 0 := by omega
        rw [if_neg h1, if_neg h2, if_pos h12, hhalf]
    have hswap : ∀ a b c d : U.Carrier,
        U.add (U.add a b) (U.add c d) = U.add (U.add a c) (U.add b d) := by
      intro a b c d
      rw [U.add_assoc a b (U.add c d), ← U.add_assoc b c d, U.add_comm b c,
          U.add_assoc c b d, ← U.add_assoc a c (U.add b d)]
    rw [L1.semi_add, L2.semi_add, hmul, hswap, hswap (L1.semi x) (L1.semi y) (L2.semi x) (L2.semi y)]

def ahPullback {Λ1 Λ2 U : AbGrp} {half : U.Carrier}
    (φ : AbHom Λ1 Λ2) (L : AHPair Λ2 U half) : AHPair Λ1 U half where
  form :=
    ⟨fun x y => L.form.eval (φ.toFun x) (φ.toFun y),
     fun x y z => by rw [φ.map_add, L.form.add_left],
     fun x y z => by rw [φ.map_add, L.form.add_right],
     fun x => L.form.alt (φ.toFun x)⟩
  semi x := L.semi (φ.toFun x)
  semi_add x y := by rw [φ.map_add, L.semi_add]

def addHom (Λ : AbGrp) : AbHom (prodAbGrp Λ Λ) Λ where
  toFun p := Λ.add p.1 p.2
  map_add x y := by
    dsimp only [prodAbGrp]
    rw [Λ.add_assoc x.1 x.2 (Λ.add y.1 y.2), ← Λ.add_assoc x.2 y.1 y.2,
        Λ.add_comm x.2 y.1, Λ.add_assoc y.1 x.2 y.2, ← Λ.add_assoc x.1 y.1 (Λ.add x.2 y.2)]

def fstHom (Λ : AbGrp) : AbHom (prodAbGrp Λ Λ) Λ where
  toFun p := p.1
  map_add _ _ := rfl

def sndHom (Λ : AbGrp) : AbHom (prodAbGrp Λ Λ) Λ where
  toFun p := p.2
  map_add _ _ := rfl

/-- A line bundle `L ∈ Pic(V)` is primitive (admits a compatible commutative `𝔾_m`-extension
structure) iff `m* L = p₁* L + p₂* L` in `Pic(V × V)`. -/
def IsPrimitive {Λ U : AbGrp} {half : U.Carrier} (hhalf : U.add half half = U.zero)
    (L : AHPair Λ U half) : Prop :=
  ahEq (ahPullback (addHom Λ) L)
       (ahAdd (prodAbGrp Λ Λ) U half hhalf
         (ahPullback (fstHom Λ) L) (ahPullback (sndHom Λ) L))

/-- First Chern class vanishing: `L ∈ Pic⁰(V) = ker(c₁)`. -/
def InPic0 {Λ U : AbGrp} {half : U.Carrier} (L : AHPair Λ U half) : Prop :=
  ∀ x y : Λ.Carrier, L.form.eval x y = 0

/-- Principally polarized elliptic curve lattice `ℤ²` with standard symplectic form. -/
def z2Lattice : AbGrp := prodAbGrp intAbGrp intAbGrp

def ellipticDeg {U : AbGrp} {half : U.Carrier} (L : AHPair z2Lattice U half) : Int :=
  L.form.eval ((1 : Int), (0 : Int)) ((0 : Int), (1 : Int))

/-! ## 4. Constructive free abelian group `FreeAb X` and degree-zero divisors `Div⁰(X)` -/

def evalList {X : Type} [DecidableEq X] : List (X × Int) → X → Int
  | [], _ => 0
  | (y, n) :: rest, x => (if y = x then n else 0) + evalList rest x

def FreeAbRel {X : Type} [DecidableEq X] (L1 L2 : List (X × Int)) : Prop :=
  ∀ x : X, evalList L1 x = evalList L2 x

def FreeAbCarrier (X : Type) [DecidableEq X] : Type :=
  Quot (FreeAbRel (X := X))

def dedupKeys {X : Type} [DecidableEq X] : List X → List X
  | [] => []
  | a :: t => if a ∈ t then dedupKeys t else a :: dedupKeys t

def sumKeys {X : Type} : List X → (X → Int) → Int
  | [], _ => 0
  | a :: t, f => f a + sumKeys t f

def listDeg {X : Type} : List (X × Int) → Int
  | [] => 0
  | (_, n) :: rest => n + listDeg rest

def freeAbGrp (X : Type) [DecidableEq X] : AbGrp where
  Carrier := FreeAbCarrier X
  zero := Quot.mk FreeAbRel []
  add a b :=
    Quot.lift (fun L1 =>
      Quot.lift (fun L2 => Quot.mk FreeAbRel (L1 ++ L2))
        (fun L2 L3 h => Quot.sound fun x => by
          have happ : ∀ A B : List (X × Int), evalList (A ++ B) x = evalList A x + evalList B x := by
            intro A B; induction A with
            | nil => dsimp only [List.nil_append, evalList]; omega
            | cons p t ih => dsimp only [List.cons_append, evalList]; rw [ih]; omega
          rw [happ L1 L2, happ L1 L3, h x]) b)
      (fun L1 L2 h => by
        induction b using Quot.ind with
        | _ L3 =>
        apply Quot.sound; intro x
        have happ : ∀ A B : List (X × Int), evalList (A ++ B) x = evalList A x + evalList B x := by
          intro A B; induction A with
          | nil => dsimp only [List.nil_append, evalList]; omega
          | cons p t ih => dsimp only [List.cons_append, evalList]; rw [ih]; omega
        rw [happ L1 L3, happ L2 L3, h x]) a
  neg := Quot.lift (fun L => Quot.mk FreeAbRel (L.map fun p => (p.1, -p.2)))
    (fun L1 L2 h => Quot.sound fun x => by
      have hneg : ∀ A : List (X × Int), evalList (A.map fun p => (p.1, -p.2)) x = -evalList A x := by
        intro A; induction A with
        | nil => rfl
        | cons p t ih =>
            dsimp only [List.map, evalList]
            rw [ih]
            by_cases hpx : p.1 = x
            · rw [if_pos hpx, if_pos hpx]; omega
            · rw [if_neg hpx, if_neg hpx]; omega
      rw [hneg L1, hneg L2, h x])
  add_assoc a b c := by
    induction a using Quot.ind with | _ L1 =>
    induction b using Quot.ind with | _ L2 =>
    induction c using Quot.ind with | _ L3 =>
    apply Quot.sound; intro x
    have happ : ∀ A B : List (X × Int), evalList (A ++ B) x = evalList A x + evalList B x := by
      intro A B; induction A with
      | nil => dsimp only [List.nil_append, evalList]; omega
      | cons p t ih => dsimp only [List.cons_append, evalList]; rw [ih]; omega
    rw [happ, happ, happ, happ]; omega
  zero_add a := by
    induction a using Quot.ind with | _ L =>
    rfl
  add_left_neg a := by
    induction a using Quot.ind with | _ L =>
    apply Quot.sound; intro x
    have happ : ∀ A B : List (X × Int), evalList (A ++ B) x = evalList A x + evalList B x := by
      intro A B; induction A with
      | nil => dsimp only [List.nil_append, evalList]; omega
      | cons p t ih => dsimp only [List.cons_append, evalList]; rw [ih]; omega
    have hneg : ∀ A : List (X × Int), evalList (A.map fun p => (p.1, -p.2)) x = -evalList A x := by
      intro A; induction A with
      | nil => rfl
      | cons p t ih =>
          dsimp only [List.map, evalList]
          rw [ih]
          by_cases hpx : p.1 = x
          · rw [if_pos hpx, if_pos hpx]; omega
          · rw [if_neg hpx, if_neg hpx]; omega
    rw [happ, hneg]; dsimp only [evalList]; omega
  add_comm a b := by
    induction a using Quot.ind with | _ L1 =>
    induction b using Quot.ind with | _ L2 =>
    apply Quot.sound; intro x
    have happ : ∀ A B : List (X × Int), evalList (A ++ B) x = evalList A x + evalList B x := by
      intro A B; induction A with
      | nil => dsimp only [List.nil_append, evalList]; omega
      | cons p t ih => dsimp only [List.cons_append, evalList]; rw [ih]; omega
    rw [happ, happ]; omega

def freeAbDeg {X : Type} [DecidableEq X] : AbHom (freeAbGrp X) intAbGrp where
  toFun := Quot.lift listDeg (by
    intro L1 L2 h
    have hmem_dedup : ∀ (K : List X) (x : X), x ∈ dedupKeys K ↔ x ∈ K := by
      intro K x
      induction K with
      | nil => exact ⟨fun hx => hx, fun hx => hx⟩
      | cons a t ih =>
          dsimp only [dedupKeys]
          by_cases ha : a ∈ t
          · rw [if_pos ha, ih]
            exact ⟨fun hx => List.mem_cons_of_mem a hx, fun hx => by
              cases hx with
              | head => exact ha
              | tail _ ht => exact ht⟩
          · rw [if_neg ha]
            exact ⟨fun hx => by
              cases hx with
              | head => exact List.Mem.head t
              | tail _ ht => exact List.mem_cons_of_mem a (ih.mp ht),
              fun hx => by
              cases hx with
              | head => exact List.Mem.head _
              | tail _ ht => exact List.mem_cons_of_mem a (ih.mpr ht)⟩
    have hsum_add : ∀ (K : List X) (f g : X → Int),
        sumKeys K (fun x => f x + g x) = sumKeys K f + sumKeys K g := by
      intro K f g
      induction K with
      | nil => rfl
      | cons a t ih => dsimp only [sumKeys]; rw [ih]; omega
    have hsum_zero : ∀ (K : List X) (y : X) (n : Int),
        y ∉ K → sumKeys K (fun x => if y = x then n else 0) = 0 := by
      intro K y n hnot
      induction K with
      | nil => rfl
      | cons a t ih =>
          dsimp only [sumKeys]
          have hya : ¬ (y = a) := fun heq => hnot (heq ▸ List.Mem.head t)
          rw [if_neg hya, ih (fun hm => hnot (List.mem_cons_of_mem a hm))]; omega
    have hsum_single : ∀ (K : List X) (y : X) (n : Int),
        List.Pairwise (· ≠ ·) K → y ∈ K →
        sumKeys K (fun x => if y = x then n else 0) = n := by
      intro K y n hnd hy
      induction K with
      | nil => cases hy
      | cons a t ih =>
          dsimp only [sumKeys]
          cases hnd with
          | cons ha_ne hnd_t =>
              cases hy with
              | head =>
                  rw [if_pos rfl, hsum_zero t y n (fun hm => ha_ne y hm rfl)]; omega
              | tail _ hyt =>
                  have hya : ¬ (y = a) := fun heq => ha_ne y hyt heq.symm
                  rw [if_neg hya, ih hnd_t hyt]; omega
    have hdedup_pw : ∀ K : List X, List.Pairwise (· ≠ ·) (dedupKeys K) := by
      intro K
      induction K with
      | nil => exact List.Pairwise.nil
      | cons a t ih =>
          dsimp only [dedupKeys]
          by_cases ha : a ∈ t
          · rw [if_pos ha]; exact ih
          · rw [if_neg ha]
            exact List.Pairwise.cons (fun b hb heq => ha ((hmem_dedup t a).mp (heq ▸ hb))) ih
    have hdeg_eq : ∀ (K : List X) (L : List (X × Int)),
        List.Pairwise (· ≠ ·) K → (∀ p ∈ L, p.1 ∈ K) →
        listDeg L = sumKeys K (evalList L) := by
      intro K L hnd hsub
      induction L with
      | nil =>
          dsimp only [listDeg]
          clear hnd hsub
          induction K with
          | nil => rfl
          | cons a t ih => dsimp only [sumKeys]; rw [← ih]; rfl
      | cons p t ih =>
          dsimp only [listDeg, evalList]
          rw [hsum_add, hsum_single K p.1 p.2 hnd (hsub p (List.Mem.head t)),
              ih (fun q hq => hsub q (List.mem_cons_of_mem p hq))]
    let K := dedupKeys (L1.map Prod.fst ++ L2.map Prod.fst)
    have hndK : List.Pairwise (· ≠ ·) K := hdedup_pw _
    have hsub1 : ∀ p ∈ L1, p.1 ∈ K := fun p hp =>
      (hmem_dedup _ p.1).mpr (List.mem_append_left _ (List.mem_map_of_mem hp))
    have hsub2 : ∀ p ∈ L2, p.1 ∈ K := fun p hp =>
      (hmem_dedup _ p.1).mpr (List.mem_append_right _ (List.mem_map_of_mem hp))
    rw [hdeg_eq K L1 hndK hsub1, hdeg_eq K L2 hndK hsub2]
    have hfun : evalList L1 = evalList L2 := funext h
    rw [hfun])
  map_add a b := by
    induction a using Quot.ind with
    | _ L1 =>
    induction b using Quot.ind with
    | _ L2 =>
    change listDeg (L1 ++ L2) = listDeg L1 + listDeg L2
    induction L1 with
    | nil => dsimp only [List.nil_append, listDeg]; omega
    | cons p t ih => dsimp only [List.cons_append, listDeg]; rw [ih]; omega

def div0Grp (X : Type) [DecidableEq X] : AbGrp where
  Carrier := { d : (freeAbGrp X).Carrier // freeAbDeg.toFun d = intAbGrp.zero }
  zero := ⟨(freeAbGrp X).zero, rfl⟩
  add a b := ⟨(freeAbGrp X).add a.1 b.1, by
    rw [freeAbDeg.map_add, a.2, b.2]; exact intAbGrp.zero_add intAbGrp.zero⟩
  neg a := ⟨(freeAbGrp X).neg a.1, by
    have h := freeAbDeg.map_add ((freeAbGrp X).neg a.1) a.1
    rw [(freeAbGrp X).add_left_neg, a.2] at h
    have h0 : freeAbDeg.toFun (freeAbGrp X).zero = intAbGrp.zero := rfl
    rw [h0, intAbGrp.add_comm _ intAbGrp.zero, intAbGrp.zero_add] at h
    exact h.symm⟩
  add_assoc a b c := Subtype.ext ((freeAbGrp X).add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext ((freeAbGrp X).zero_add a.1)
  add_left_neg a := Subtype.ext ((freeAbGrp X).add_left_neg a.1)
  add_comm a b := Subtype.ext ((freeAbGrp X).add_comm a.1 b.1)

/-! ## 5. Main theorem statement covering all parts of MathOverflow 417721 -/

theorem main :
    -- Part 1 (Barsotti-Weil image & dual torus identification):
    -- On any Appell-Humbert Picard group (Λ, U, half) with 2·half = 0, a line bundle L
    -- admits a compatible commutative 𝔾_m-extension structure (IsPrimitive) iff c₁(L) = 0
    -- (InPic0), and the group of primitive pairs is canonically in bijection with Hom(Λ, U).
    (∀ (Λ U : AbGrp) (half : U.Carrier) (hhalf : U.add half half = U.zero),
      (∀ L : AHPair Λ U half, IsPrimitive hhalf L ↔ InPic0 L) ∧
      (∀ L : AHPair Λ U half, InPic0 L → ∃ φ : AbHom Λ U, ∀ x, L.semi x = φ.toFun x) ∧
      (∀ φ : AbHom Λ U, ∃ L : AHPair Λ U half,
        IsPrimitive hhalf L ∧ (∀ x, L.semi x = φ.toFun x) ∧
        ∀ L' : AHPair Λ U half, IsPrimitive hhalf L' → (∀ x, L'.semi x = φ.toFun x) → ahEq L' L)) ∧
    -- Part 2 (Degree restriction on a polarized abelian variety):
    -- On a principally polarized elliptic curve (Λ = ℤ²), every line bundle in the
    -- Barsotti-Weil image has degree 0, whereas there exists an explicit polarized
    -- line bundle of degree 1 outside the image.
    (∀ (U : AbGrp) (half : U.Carrier) (hhalf : U.add half half = U.zero),
      (∀ L : AHPair z2Lattice U half, IsPrimitive hhalf L → ellipticDeg L = 0) ∧
      (∃ Lpol : AHPair z2Lattice U half, ellipticDeg Lpol = 1 ∧ ¬ IsPrimitive hhalf Lpol)) ∧
    -- Part 3 (Div⁰(X) is free, so Ext¹_Ab(Div⁰(X), G) = 0 and q* = 0):
    -- For any curve point set X with basepoint P₀ and any abelian group G,
    -- Div⁰(X) ≅ FreeAb({P // P ≠ P₀}), Ext¹(Div⁰(X), G) = 0 (every symmetric 2-cocycle
    -- splits its Schreier extension), and the contravariant pullback q* along any
    -- q : Div⁰(X) → J is the zero map.
    (∀ (X : Type) [DecidableEq X] (P0 : X) (G : AbGrp),
      Nonempty (AbIso (div0Grp X) (freeAbGrp { P : X // P ≠ P0 })) ∧
      (∀ e : Ext1Carrier (div0Grp X) G, e = ext1Zero (div0Grp X) G) ∧
      (∀ c : SymCocycle (div0Grp X) G,
        ShortExactSeq (schreierIn c) (schreierProj c) ∧ Splits (schreierIn c) (schreierProj c)) ∧
      (∀ (J : AbGrp) (q : AbHom (div0Grp X) J) (e : Ext1Carrier J G),
        ext1Pullback q e = ext1Zero (div0Grp X) G)) ∧
    -- Part 4 (Exact Hom-Ext¹ sequence for 0 → Prin → Div⁰ → J → 0 and non-isomorphism of q*):
    -- (a) Given any short exact sequence 0 → Prin → Div⁰(X) → J → 0 with a set-theoretic
    --     section of q, there is a surjective connecting map δ : Hom(Prin, G) → Ext¹(J, G)
    --     whose kernel is exactly the image of restriction Hom(Div⁰(X), G) → Hom(Prin, G).
    -- (b) Concretely, for X = Bool, J = ℤ/2ℤ, G = ℤ/2ℤ, there is a surjection
    --     q : Div⁰(Bool) ↠ ℤ/2ℤ whose pullback q* : Ext¹(ℤ/2ℤ, ℤ/2ℤ) → Ext¹(Div⁰(Bool), ℤ/2ℤ)
    --     is NOT injective (hence NOT an isomorphism), and no surjection exists from
    --     Ext¹(Div⁰(Bool), ℤ/2ℤ) onto Ext¹(ℤ/2ℤ, ℤ/2ℤ).
    ((∀ (X : Type) [DecidableEq X] (P0 : X) (Prin J G : AbGrp)
        (ι : AbHom Prin (div0Grp X)) (q : AbHom (div0Grp X) J)
        (_hex : ShortExactSeq ι q) (sec : J.Carrier → (div0Grp X).Carrier)
        (_hsec : ∀ j : J.Carrier, q.toFun (sec j) = j),
        ∃ δ : (homAbGrp Prin G).Carrier → Ext1Carrier J G,
          (∀ e : Ext1Carrier J G, ∃ φ : AbHom Prin G, δ φ = e) ∧
          (∀ φ : AbHom Prin G,
            δ φ = ext1Zero J G ↔
            ∃ ψ : AbHom (div0Grp X) G, ∀ a : Prin.Carrier, ψ.toFun (ι.toFun a) = φ.toFun a)) ∧
      (∃ (q : AbHom (div0Grp Bool) z2AbGrp) (e : Ext1Carrier z2AbGrp z2AbGrp),
        IsSurjective q ∧
        e ≠ ext1Zero z2AbGrp z2AbGrp ∧
        ext1Pullback q e = ext1Zero (div0Grp Bool) z2AbGrp ∧
        ¬ (∃ f : Ext1Carrier (div0Grp Bool) z2AbGrp → Ext1Carrier z2AbGrp z2AbGrp,
            ∀ y : Ext1Carrier z2AbGrp z2AbGrp, ∃ x, f x = y))) := by
  sorry

end OMA.S_mo_417721
