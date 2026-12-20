import Mathlib.Init

/-!
# Extension class of the generalized Jacobian of a nodal curve (MO 432305)

Let $X$ be a smooth projective curve with basepoint $p_0 \in X$, Jacobian
$JX = \operatorname{Pic}^0(X)$, Abel–Jacobi map $\iota : X \to JX$, and
Poincaré bundle $\mathcal{P}$ on $X \times JX$. Let $C$ be the nodal curve
obtained by identifying two points $p_1, p_2 \in X$.

By descent along the normalization $\nu : X \to C$, a degree-$0$ line bundle on
$C$ is a pair $(L, \alpha)$ consisting of $L \in JX$ and a fiber isomorphism
$\alpha : L|_{p_2} \xrightarrow{\sim} L|_{p_1}$ (on which global automorphisms
$\operatorname{Aut}(L) = \mathbb{G}_m$ act trivially by conjugation), yielding
the generalized Jacobian extension
$$0 \to \mathbb{G}_m \to JC \to JX \to 0.$$

We formalize:
1. The Weil–Barsotti equivalence $\operatorname{Pic}^0_{\mathrm{mult}}(A) \cong \operatorname{Ext}(A, \mathbb{G}_m)$
   between multiplicative $\mathbb{G}_m$-torsors on an abelian group $A$ and
   abelian group extensions of $A$ by $\mathbb{G}_m$, preserving tensor product
   vs. Baer sum and triviality vs. splitting.
2. The construction of the generalized Jacobian extension $0 \to \mathbb{G}_m \to JC \to JX \to 0$
   from gluing data along $p_1, p_2 \in X$, and the triviality of global
   $\mathbb{G}_m$-conjugation on gluing isomorphisms.
3. The identification of the extension class of $JC$ in $\operatorname{Pic}^0(JX)$
   as $\mathcal{P}_{p_1} \otimes \mathcal{P}_{p_2}^\vee$, and under Abel–Jacobi
   autoduality $\iota^* : \operatorname{Pic}^0(JX) \xrightarrow{\sim} JX$ as
   precisely $[p_1] - [p_2] \in JX$, together with basepoint independence, the
   splitting criterion, and concrete non-split and split witnesses.
-/

namespace OMA.S_mo_432305

/-- An abelian group written additively (used both for Jacobians and for `G_m`). -/
structure AbGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Group homomorphism between abelian groups. -/
structure AbHom (G H : AbGroup) where
  toFun : G.carrier → H.carrier
  map_add : ∀ x y, toFun (G.add x y) = H.add (toFun x) (toFun y)

/-- A `G`-torsor (modeling the punctured fiber of a line bundle over a point). -/
structure GmTorsor (G : AbGroup) where
  carrier : Type
  act : G.carrier → carrier → carrier
  diff : carrier → carrier → G.carrier
  base : carrier
  act_zero : ∀ x, act G.zero x = x
  act_add : ∀ g h x, act (G.add g h) x = act g (act h x)
  act_diff : ∀ x y, act (diff x y) y = x
  diff_act : ∀ g x, diff (act g x) x = g

/-- A `G`-equivariant map (necessarily an isomorphism) between `G`-torsors. -/
structure TorsorHom {G : AbGroup} (T₁ T₂ : GmTorsor G) where
  toFun : T₁.carrier → T₂.carrier
  map_act : ∀ g x, toFun (T₁.act g x) = T₂.act g (toFun x)

/-- Equivalence relation defining the contracted product `T₁ ⊗_G T₂`. -/
inductive TensorRel {G : AbGroup} (T₁ T₂ : GmTorsor G) :
    T₁.carrier × T₂.carrier → T₁.carrier × T₂.carrier → Prop
  | step (g : G.carrier) (x : T₁.carrier) (y : T₂.carrier) :
      TensorRel T₁ T₂ (T₁.act g x, y) (x, T₂.act g y)

/-- Contracted tensor product `T₁ ⊗_G T₂` of two `G`-torsors. -/
def TensorTorsor {G : AbGroup} (T₁ T₂ : GmTorsor G) : GmTorsor G where
  carrier := Quot (TensorRel T₁ T₂)
  act := fun g =>
    Quot.lift (fun p => Quot.mk (TensorRel T₁ T₂) (T₁.act g p.1, p.2))
      (fun a b hab => by
        cases hab with
        | step h x y =>
          dsimp only
          have h1 : T₁.act g (T₁.act h x) = T₁.act h (T₁.act g x) := by
            rw [← T₁.act_add, G.add_comm g h, T₁.act_add]
          rw [h1]
          exact Quot.sound (TensorRel.step h (T₁.act g x) y))
  diff :=
    Quot.lift
      (fun p =>
        Quot.lift (fun q => G.add (T₁.diff p.1 q.1) (T₂.diff p.2 q.2))
          (fun q₁ q₂ hq => by
            cases hq with
            | step h x y =>
              dsimp only
              have hdiffR : ∀ (T : GmTorsor G) (u v : T.carrier),
                  T.diff u (T.act h v) = G.add (G.neg h) (T.diff u v) := by
                intro T u v
                have hu : u = T.act (G.add (G.neg h) (T.diff u v)) (T.act h v) := by
                  rw [← T.act_add, G.add_comm (G.neg h), G.add_assoc, G.add_left_neg,
                    G.add_comm _ G.zero, G.zero_add, T.act_diff]
                conv => lhs; rw [hu]
                exact T.diff_act (G.add (G.neg h) (T.diff u v)) (T.act h v)
              rw [hdiffR T₁ p.1 x, hdiffR T₂ p.2 y]
              rw [G.add_comm (G.neg h) (T₁.diff p.1 x), G.add_assoc,
                G.add_comm (G.neg h) (T₂.diff p.2 y)]))
      (fun p₁ p₂ hp => by
        funext q
        induction q using Quot.ind with
        | _ q =>
          cases hp with
          | step h x y =>
            dsimp only
            have hdiffL : ∀ (T : GmTorsor G) (u v : T.carrier),
                T.diff (T.act h u) v = G.add h (T.diff u v) := by
              intro T u v
              have hu : T.act h u = T.act (G.add h (T.diff u v)) v := by
                rw [T.act_add, T.act_diff]
              rw [hu, T.diff_act]
            rw [hdiffL T₁ x q.1, hdiffL T₂ y q.2]
            rw [G.add_comm h (T₁.diff x q.1), G.add_assoc, G.add_comm h (T₂.diff y q.2)])
  base := Quot.mk (TensorRel T₁ T₂) (T₁.base, T₂.base)
  act_zero := fun q => by
    induction q using Quot.ind with
    | _ p =>
      dsimp only
      rw [T₁.act_zero]
  act_add := fun g h q => by
    induction q using Quot.ind with
    | _ p =>
      dsimp only
      rw [T₁.act_add]
  act_diff := fun q₁ q₂ => by
    induction q₁ using Quot.ind with
    | _ p₁ =>
      induction q₂ using Quot.ind with
      | _ p₂ =>
        dsimp only
        rw [G.add_comm (T₁.diff p₁.1 p₂.1), T₁.act_add, T₁.act_diff]
        have h1 := Quot.sound (TensorRel.step (T₂.diff p₁.2 p₂.2) p₁.1 p₂.2)
        rw [T₂.act_diff] at h1
        exact h1
  diff_act := fun g q => by
    induction q using Quot.ind with
    | _ p =>
      dsimp only
      have hself : T₂.diff p.2 p.2 = G.zero := by
        have h := T₂.diff_act G.zero p.2
        rw [T₂.act_zero] at h
        exact h
      rw [T₁.diff_act, hself, G.add_comm, G.zero_add]

/-- Dual `G`-torsor `T^\vee` (with negated `G`-action). -/
def DualTorsor {G : AbGroup} (T : GmTorsor G) : GmTorsor G where
  carrier := T.carrier
  act := fun g x => T.act (G.neg g) x
  diff := fun x y => G.neg (T.diff x y)
  base := T.base
  act_zero := fun x => by
    have hneg0 : G.neg G.zero = G.zero := by
      have h := G.add_left_neg G.zero
      rw [G.add_comm, G.zero_add] at h
      exact h
    rw [hneg0, T.act_zero]
  act_add := fun g h x => by
    have haz : ∀ a, G.add a G.zero = a := fun a => by rw [G.add_comm, G.zero_add]
    have hrn : ∀ a, G.add a (G.neg a) = G.zero := fun a => by rw [G.add_comm, G.add_left_neg]
    have hnegadd : G.neg (G.add g h) = G.add (G.neg g) (G.neg h) := by
      have h1 : G.add (G.add (G.neg (G.add g h)) (G.add g h)) (G.add (G.neg g) (G.neg h)) =
          G.add G.zero (G.add (G.neg g) (G.neg h)) := by
        rw [G.add_left_neg]
      rw [G.zero_add] at h1
      have h2 : G.add (G.add g h) (G.add (G.neg g) (G.neg h)) = G.zero := by
        rw [G.add_assoc, ← G.add_assoc h (G.neg g), G.add_comm h (G.neg g),
          G.add_assoc (G.neg g) h (G.neg h), hrn, haz, hrn]
      rw [G.add_assoc, h2, haz] at h1
      exact h1
    rw [hnegadd, T.act_add]
  act_diff := fun x y => by
    have hnn : G.neg (G.neg (T.diff x y)) = T.diff x y := by
      have h1 : G.add (G.add (G.neg (G.neg (T.diff x y))) (G.neg (T.diff x y))) (T.diff x y) =
          G.add G.zero (T.diff x y) := by
        rw [G.add_left_neg]
      rw [G.zero_add, G.add_assoc, G.add_left_neg, G.add_comm _ G.zero, G.zero_add] at h1
      exact h1
    rw [hnn, T.act_diff]
  diff_act := fun g x => by
    rw [T.diff_act]
    have h1 : G.add (G.add (G.neg (G.neg g)) (G.neg g)) g = G.add G.zero g := by
      rw [G.add_left_neg]
    rw [G.zero_add, G.add_assoc, G.add_left_neg, G.add_comm _ G.zero, G.zero_add] at h1
    exact h1

/-- A multiplicative `G`-torsor (line bundle in `Pic^0(A)`) over an abelian group `A`,
    equipped with a symmetric associative rigidified theorem-of-the-square structure. -/
structure MultLineBundle (G A : AbGroup) where
  fiber : A.carrier → GmTorsor G
  mul : ∀ a b, (fiber a).carrier → (fiber b).carrier → (fiber (A.add a b)).carrier
  unit : (fiber A.zero).carrier
  mul_act_left : ∀ a b g x y,
    mul a b ((fiber a).act g x) y = (fiber (A.add a b)).act g (mul a b x y)
  mul_act_right : ∀ a b g x y,
    mul a b x ((fiber b).act g y) = (fiber (A.add a b)).act g (mul a b x y)
  mul_assoc : ∀ a b c x y z,
    A.add_assoc a b c ▸ mul (A.add a b) c (mul a b x y) z =
      mul a (A.add b c) x (mul b c y z)
  mul_comm : ∀ a b x y,
    A.add_comm a b ▸ mul a b x y = mul b a y x
  mul_unit_left : ∀ a x,
    A.zero_add a ▸ mul A.zero a unit x = x

/-- Isomorphism of multiplicative line bundles in `Pic^0(A)`. -/
structure MultLineBundleIso {G A : AbGroup} (L₁ L₂ : MultLineBundle G A) where
  fiberIso : ∀ a, TorsorHom (L₁.fiber a) (L₂.fiber a)
  map_mul : ∀ a b x y,
    (fiberIso (A.add a b)).toFun (L₁.mul a b x y) =
      L₂.mul a b ((fiberIso a).toFun x) ((fiberIso b).toFun y)
  map_unit : (fiberIso A.zero).toFun L₁.unit = L₂.unit

/-- The trivial multiplicative line bundle `O_A` in `Pic^0(A)`. -/
def TrivialMultLineBundle (G A : AbGroup) : MultLineBundle G A where
  fiber := fun _ =>
    { carrier := G.carrier
      act := G.add
      diff := fun x y => G.add x (G.neg y)
      base := G.zero
      act_zero := G.zero_add
      act_add := G.add_assoc
      act_diff := fun x y => by
        rw [G.add_assoc, G.add_left_neg, G.add_comm _ G.zero, G.zero_add]
      diff_act := fun g x => by
        rw [G.add_assoc, G.add_comm x (G.neg x), G.add_left_neg, G.add_comm _ G.zero, G.zero_add] }
  mul := fun _ _ x y => G.add x y
  unit := G.zero
  mul_act_left := fun _ _ g x y => G.add_assoc g x y
  mul_act_right := fun _ _ g x y => by
    dsimp only
    rw [← G.add_assoc, G.add_comm x g, G.add_assoc]
  mul_assoc := fun a b c x y z => by
    have hc : ∀ {u v : A.carrier} (h : u = v) (w : G.carrier),
        @Eq.rec A.carrier u (fun _ _ => G.carrier) w v h = w := by
      intro u v h w; cases h; rfl
    exact (hc (A.add_assoc a b c) _).trans (G.add_assoc x y z)
  mul_comm := fun a b x y => by
    have hc : ∀ {u v : A.carrier} (h : u = v) (w : G.carrier),
        @Eq.rec A.carrier u (fun _ _ => G.carrier) w v h = w := by
      intro u v h w; cases h; rfl
    exact (hc (A.add_comm a b) _).trans (G.add_comm x y)
  mul_unit_left := fun a x => by
    have hc : ∀ {u v : A.carrier} (h : u = v) (w : G.carrier),
        @Eq.rec A.carrier u (fun _ _ => G.carrier) w v h = w := by
      intro u v h w; cases h; rfl
    exact (hc (A.zero_add a) _).trans (G.zero_add x)

/-- Tensor product of two multiplicative line bundles in `Pic^0(A)`. -/
def TensorMult {G A : AbGroup} (L₁ L₂ : MultLineBundle G A) : MultLineBundle G A where
  fiber := fun a => TensorTorsor (L₁.fiber a) (L₂.fiber a)
  mul := fun a b =>
    Quot.lift
      (fun p =>
        Quot.lift
          (fun q => Quot.mk (TensorRel (L₁.fiber (A.add a b)) (L₂.fiber (A.add a b)))
            (L₁.mul a b p.1 q.1, L₂.mul a b p.2 q.2))
          (fun q₁ q₂ hq => by
            cases hq with
            | step g x y =>
              dsimp only
              rw [L₁.mul_act_right, L₂.mul_act_right]
              exact Quot.sound (TensorRel.step g (L₁.mul a b p.1 x) (L₂.mul a b p.2 y))))
      (fun p₁ p₂ hp => by
        funext q
        induction q using Quot.ind with
        | _ q =>
          cases hp with
          | step g x y =>
            dsimp only
            rw [L₁.mul_act_left, L₂.mul_act_left]
            exact Quot.sound (TensorRel.step g (L₁.mul a b x q.1) (L₂.mul a b y q.2)))
  unit := Quot.mk (TensorRel (L₁.fiber A.zero) (L₂.fiber A.zero)) (L₁.unit, L₂.unit)
  mul_act_left := fun a b g q₁ q₂ => by
    induction q₁ using Quot.ind with
    | _ p₁ =>
      induction q₂ using Quot.ind with
      | _ p₂ =>
        dsimp only [TensorTorsor]
        rw [L₁.mul_act_left]
  mul_act_right := fun a b g q₁ q₂ => by
    induction q₁ using Quot.ind with
    | _ p₁ =>
      induction q₂ using Quot.ind with
      | _ p₂ =>
        dsimp only [TensorTorsor]
        rw [L₁.mul_act_right]
  mul_assoc := fun a b c q₁ q₂ q₃ => by
    induction q₁ using Quot.ind with
    | _ p₁ =>
      induction q₂ using Quot.ind with
      | _ p₂ =>
        induction q₃ using Quot.ind with
        | _ p₃ =>
          dsimp only
          have htr : ∀ (a₁ a₂ : A.carrier) (h : a₁ = a₂)
              (x : (L₁.fiber a₁).carrier) (y : (L₂.fiber a₁).carrier),
              (h ▸ Quot.mk (TensorRel (L₁.fiber a₁) (L₂.fiber a₁)) (x, y) :
                (TensorTorsor (L₁.fiber a₂) (L₂.fiber a₂)).carrier) =
              Quot.mk (TensorRel (L₁.fiber a₂) (L₂.fiber a₂)) (h ▸ x, h ▸ y) := by
            intro a₁ a₂ h x y; cases h; rfl
          rw [htr _ _ (A.add_assoc a b c), L₁.mul_assoc, L₂.mul_assoc]
  mul_comm := fun a b q₁ q₂ => by
    induction q₁ using Quot.ind with
    | _ p₁ =>
      induction q₂ using Quot.ind with
      | _ p₂ =>
        dsimp only
        have htr : ∀ (a₁ a₂ : A.carrier) (h : a₁ = a₂)
            (x : (L₁.fiber a₁).carrier) (y : (L₂.fiber a₁).carrier),
            (h ▸ Quot.mk (TensorRel (L₁.fiber a₁) (L₂.fiber a₁)) (x, y) :
              (TensorTorsor (L₁.fiber a₂) (L₂.fiber a₂)).carrier) =
            Quot.mk (TensorRel (L₁.fiber a₂) (L₂.fiber a₂)) (h ▸ x, h ▸ y) := by
          intro a₁ a₂ h x y; cases h; rfl
        rw [htr _ _ (A.add_comm a b), L₁.mul_comm, L₂.mul_comm]
  mul_unit_left := fun a q => by
    induction q using Quot.ind with
    | _ p =>
      dsimp only
      have htr : ∀ (a₁ a₂ : A.carrier) (h : a₁ = a₂)
          (x : (L₁.fiber a₁).carrier) (y : (L₂.fiber a₁).carrier),
          (h ▸ Quot.mk (TensorRel (L₁.fiber a₁) (L₂.fiber a₁)) (x, y) :
            (TensorTorsor (L₁.fiber a₂) (L₂.fiber a₂)).carrier) =
          Quot.mk (TensorRel (L₁.fiber a₂) (L₂.fiber a₂)) (h ▸ x, h ▸ y) := by
        intro a₁ a₂ h x y; cases h; rfl
      rw [htr _ _ (A.zero_add a), L₁.mul_unit_left, L₂.mul_unit_left]

/-- Dual multiplicative line bundle `L^\vee` in `Pic^0(A)`. -/
def DualMult {G A : AbGroup} (L : MultLineBundle G A) : MultLineBundle G A where
  fiber := fun a => DualTorsor (L.fiber a)
  mul := L.mul
  unit := L.unit
  mul_act_left := fun a b g x y => L.mul_act_left a b (G.neg g) x y
  mul_act_right := fun a b g x y => L.mul_act_right a b (G.neg g) x y
  mul_assoc := L.mul_assoc
  mul_comm := L.mul_comm
  mul_unit_left := L.mul_unit_left

/-- A short exact sequence of abelian groups `0 → G → E → A → 0` (element of `Ext(A, G)`). -/
structure AbExtension (G A : AbGroup) where
  E : AbGroup
  incl : AbHom G E
  proj : AbHom E A
  incl_inj : ∀ g₁ g₂, incl.toFun g₁ = incl.toFun g₂ → g₁ = g₂
  sec : A.carrier → E.carrier
  proj_sec : ∀ a, proj.toFun (sec a) = a
  proj_incl : ∀ g, proj.toFun (incl.toFun g) = A.zero
  kerLift : ∀ e, proj.toFun e = A.zero → { g : G.carrier // incl.toFun g = e }

/-- Congruence (equivalence) of two extensions of `A` by `G`. -/
structure ExtCongruent {G A : AbGroup} (E₁ E₂ : AbExtension G A) where
  toHom : AbHom E₁.E E₂.E
  invHom : AbHom E₂.E E₁.E
  left_inv : ∀ e, invHom.toFun (toHom.toFun e) = e
  right_inv : ∀ e, toHom.toFun (invHom.toFun e) = e
  comm_incl : ∀ g, toHom.toFun (E₁.incl.toFun g) = E₂.incl.toFun g
  comm_proj : ∀ e, E₂.proj.toFun (toHom.toFun e) = E₁.proj.toFun e

/-- An extension splits iff `proj` admits a homomorphic section. -/
def ExtSplits {G A : AbGroup} (E : AbExtension G A) : Prop :=
  ∃ s : AbHom A E.E, ∀ a, E.proj.toFun (s.toFun a) = a

/-- Weil–Barsotti forward map: from an extension `0 → G → E → A → 0` to its
    underlying multiplicative `G`-torsor in `Pic^0(A)`. -/
def extToPic {G A : AbGroup} (Ext : AbExtension G A) : MultLineBundle G A where
  fiber := fun a =>
    { carrier := { e : Ext.E.carrier // Ext.proj.toFun e = a }
      act := fun g x =>
        ⟨Ext.E.add (Ext.incl.toFun g) x.1, by
          rw [Ext.proj.map_add, Ext.proj_incl, A.zero_add, x.2]⟩
      diff := fun x y =>
        (Ext.kerLift (Ext.E.add x.1 (Ext.E.neg y.1)) (by
          have h0 : Ext.proj.toFun Ext.E.zero = A.zero := by
            have h1 : A.add (A.neg (Ext.proj.toFun Ext.E.zero)) (Ext.proj.toFun Ext.E.zero) =
                A.add (A.neg (Ext.proj.toFun Ext.E.zero))
                  (A.add (Ext.proj.toFun Ext.E.zero) (Ext.proj.toFun Ext.E.zero)) := by
              have hm := Ext.proj.map_add Ext.E.zero Ext.E.zero
              rw [Ext.E.zero_add] at hm
              rw [← hm]
            rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
            exact h1.symm
          have hneg : Ext.proj.toFun (Ext.E.neg y.1) = A.neg (Ext.proj.toFun y.1) := by
            have h1 : A.add (Ext.proj.toFun (Ext.E.neg y.1)) (Ext.proj.toFun y.1) = A.zero := by
              rw [← Ext.proj.map_add, Ext.E.add_left_neg, h0]
            have h2 := congrArg (fun w => A.add w (A.neg (Ext.proj.toFun y.1))) h1
            rw [A.zero_add, A.add_assoc, A.add_comm (Ext.proj.toFun y.1), A.add_left_neg,
              A.add_comm _ A.zero, A.zero_add] at h2
            exact h2
          rw [Ext.proj.map_add, hneg, x.2, y.2, A.add_comm, A.add_left_neg])).1
      base := ⟨Ext.sec a, Ext.proj_sec a⟩
      act_zero := fun x => Subtype.ext (by
        dsimp only
        have h0 : Ext.incl.toFun G.zero = Ext.E.zero := by
          have h1 : Ext.E.add (Ext.E.neg (Ext.incl.toFun G.zero)) (Ext.incl.toFun G.zero) =
              Ext.E.add (Ext.E.neg (Ext.incl.toFun G.zero))
                (Ext.E.add (Ext.incl.toFun G.zero) (Ext.incl.toFun G.zero)) := by
            have hm := Ext.incl.map_add G.zero G.zero
            rw [G.zero_add] at hm
            rw [← hm]
          rw [Ext.E.add_left_neg, ← Ext.E.add_assoc, Ext.E.add_left_neg, Ext.E.zero_add] at h1
          exact h1.symm
        rw [h0, Ext.E.zero_add])
      act_add := fun g h x => Subtype.ext (by
        dsimp only
        rw [Ext.incl.map_add, Ext.E.add_assoc])
      act_diff := fun x y => Subtype.ext (by
        dsimp only
        rw [(Ext.kerLift (Ext.E.add x.1 (Ext.E.neg y.1)) _).2,
          Ext.E.add_assoc, Ext.E.add_left_neg, Ext.E.add_comm _ Ext.E.zero, Ext.E.zero_add])
      diff_act := fun g x => by
        dsimp only
        apply Ext.incl_inj
        rw [(Ext.kerLift (Ext.E.add (Ext.E.add (Ext.incl.toFun g) x.1) (Ext.E.neg x.1)) _).2,
          Ext.E.add_assoc, Ext.E.add_comm x.1 (Ext.E.neg x.1), Ext.E.add_left_neg,
          Ext.E.add_comm _ Ext.E.zero, Ext.E.zero_add] }
  mul := fun _ _ x y =>
    ⟨Ext.E.add x.1 y.1, by rw [Ext.proj.map_add, x.2, y.2]⟩
  unit := ⟨Ext.E.zero, by
    have h1 : A.add (A.neg (Ext.proj.toFun Ext.E.zero)) (Ext.proj.toFun Ext.E.zero) =
        A.add (A.neg (Ext.proj.toFun Ext.E.zero))
          (A.add (Ext.proj.toFun Ext.E.zero) (Ext.proj.toFun Ext.E.zero)) := by
      have hm := Ext.proj.map_add Ext.E.zero Ext.E.zero
      rw [Ext.E.zero_add] at hm
      rw [← hm]
    rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
    exact h1.symm⟩
  mul_act_left := fun _ _ g x y => Subtype.ext (Ext.E.add_assoc (Ext.incl.toFun g) x.1 y.1)
  mul_act_right := fun _ _ g x y => Subtype.ext (by
    dsimp only
    rw [← Ext.E.add_assoc, Ext.E.add_comm x.1 (Ext.incl.toFun g), Ext.E.add_assoc])
  mul_assoc := fun a b c x y z => by
    have htr : ∀ (a₁ a₂ : A.carrier) (h : a₁ = a₂)
        (w : { e : Ext.E.carrier // Ext.proj.toFun e = a₁ }),
        (h ▸ w : { e : Ext.E.carrier // Ext.proj.toFun e = a₂ }).1 = w.1 := by
      intro a₁ a₂ h w; cases h; rfl
    apply Subtype.ext
    rw [htr _ _ (A.add_assoc a b c)]
    exact Ext.E.add_assoc x.1 y.1 z.1
  mul_comm := fun a b x y => by
    have htr : ∀ (a₁ a₂ : A.carrier) (h : a₁ = a₂)
        (w : { e : Ext.E.carrier // Ext.proj.toFun e = a₁ }),
        (h ▸ w : { e : Ext.E.carrier // Ext.proj.toFun e = a₂ }).1 = w.1 := by
      intro a₁ a₂ h w; cases h; rfl
    apply Subtype.ext
    rw [htr _ _ (A.add_comm a b)]
    exact Ext.E.add_comm x.1 y.1
  mul_unit_left := fun a x => by
    have htr : ∀ (a₁ a₂ : A.carrier) (h : a₁ = a₂)
        (w : { e : Ext.E.carrier // Ext.proj.toFun e = a₁ }),
        (h ▸ w : { e : Ext.E.carrier // Ext.proj.toFun e = a₂ }).1 = w.1 := by
      intro a₁ a₂ h w; cases h; rfl
    apply Subtype.ext
    rw [htr _ _ (A.zero_add a)]
    exact Ext.E.zero_add x.1

/-- Weil–Barsotti inverse map: from a multiplicative `G`-torsor `L ∈ Pic^0(A)` to
    the abelian group extension `0 → G → E(L) → A → 0`. -/
def picToExt {G A : AbGroup} (L : MultLineBundle G A) : AbExtension G A where
  E :=
    { carrier := Σ a : A.carrier, (L.fiber a).carrier
      zero := ⟨A.zero, L.unit⟩
      add := fun x y => ⟨A.add x.1 y.1, L.mul x.1 y.1 x.2 y.2⟩
      neg := fun x =>
        let b := (L.fiber (A.neg x.1)).base
        let prod0 : (L.fiber A.zero).carrier := A.add_left_neg x.1 ▸ L.mul (A.neg x.1) x.1 b x.2
        let g := (L.fiber A.zero).diff L.unit prod0
        ⟨A.neg x.1, (L.fiber (A.neg x.1)).act g b⟩
      add_assoc := fun x y z => by
        cases x with | mk a₁ x₁ =>
        cases y with | mk a₂ x₂ =>
        cases z with | mk a₃ x₃ =>
        have hsig : ∀ {u v : A.carrier} {p : (L.fiber u).carrier} {q : (L.fiber v).carrier}
            (h : u = v), h ▸ p = q → (⟨u, p⟩ : Σ a, (L.fiber a).carrier) = ⟨v, q⟩ := by
          intro u v p q h hpq; cases h; cases hpq; rfl
        exact hsig (A.add_assoc a₁ a₂ a₃) (L.mul_assoc a₁ a₂ a₃ x₁ x₂ x₃)
      zero_add := fun x => by
        cases x with | mk a₁ x₁ =>
        have hsig : ∀ {u v : A.carrier} {p : (L.fiber u).carrier} {q : (L.fiber v).carrier}
            (h : u = v), h ▸ p = q → (⟨u, p⟩ : Σ a, (L.fiber a).carrier) = ⟨v, q⟩ := by
          intro u v p q h hpq; cases h; cases hpq; rfl
        exact hsig (A.zero_add a₁) (L.mul_unit_left a₁ x₁)
      add_comm := fun x y => by
        cases x with | mk a₁ x₁ =>
        cases y with | mk a₂ x₂ =>
        have hsig : ∀ {u v : A.carrier} {p : (L.fiber u).carrier} {q : (L.fiber v).carrier}
            (h : u = v), h ▸ p = q → (⟨u, p⟩ : Σ a, (L.fiber a).carrier) = ⟨v, q⟩ := by
          intro u v p q h hpq; cases h; cases hpq; rfl
        exact hsig (A.add_comm a₁ a₂) (L.mul_comm a₁ a₂ x₁ x₂)
      add_left_neg := fun x => by
        cases x with | mk a₁ x₁ =>
        dsimp only
        have hsig : ∀ {u v : A.carrier} {p : (L.fiber u).carrier} {q : (L.fiber v).carrier}
            (h : u = v), h ▸ p = q → (⟨u, p⟩ : Σ a, (L.fiber a).carrier) = ⟨v, q⟩ := by
          intro u v p q h hpq; cases h; cases hpq; rfl
        have hact : ∀ (a b : A.carrier) (h : a = b) (g : G.carrier) (w : (L.fiber a).carrier),
            h ▸ ((L.fiber a).act g w) = (L.fiber b).act g (h ▸ w) := by
          intro a b h g w; cases h; rfl
        apply hsig (A.add_left_neg a₁)
        rw [L.mul_act_left, hact, (L.fiber A.zero).act_diff] }
  incl :=
    { toFun := fun g => ⟨A.zero, (L.fiber A.zero).act g L.unit⟩
      map_add := fun g h => by
        dsimp only
        have hsig : ∀ {u v : A.carrier} {p : (L.fiber u).carrier} {q : (L.fiber v).carrier}
            (heq : u = v), heq ▸ p = q → (⟨u, p⟩ : Σ a, (L.fiber a).carrier) = ⟨v, q⟩ := by
          intro u v p q heq hpq; cases heq; cases hpq; rfl
        have hact : ∀ (a b : A.carrier) (heq : a = b) (k : G.carrier) (w : (L.fiber a).carrier),
            heq ▸ ((L.fiber a).act k w) = (L.fiber b).act k (heq ▸ w) := by
          intro a b heq k w; cases heq; rfl
        exact (hsig (A.zero_add A.zero) (by
          rw [L.mul_act_left, L.mul_act_right, hact, hact, L.mul_unit_left,
            ← (L.fiber A.zero).act_add])).symm }
  proj :=
    { toFun := fun x => x.1
      map_add := fun _ _ => rfl }
  incl_inj := fun g₁ g₂ h => by
    have hx : (L.fiber A.zero).act g₁ L.unit = (L.fiber A.zero).act g₂ L.unit := by
      injection h with _ h2
    have h1 := congrArg (fun w => (L.fiber A.zero).diff w L.unit) hx
    rw [(L.fiber A.zero).diff_act, (L.fiber A.zero).diff_act] at h1
    exact h1
  sec := fun a => ⟨a, (L.fiber a).base⟩
  proj_sec := fun _ => rfl
  proj_incl := fun _ => rfl
  kerLift := fun x hx =>
    ⟨(L.fiber A.zero).diff (hx ▸ x.2) L.unit, by
      cases x with | mk a₁ x₁ =>
      dsimp only at hx ⊢
      cases hx
      dsimp only
      rw [(L.fiber A.zero).act_diff]⟩

/-- Pullback of `E₁` and `E₂` over `A`, used to form their Baer sum. -/
abbrev BaerPullback {G A : AbGroup} (E₁ E₂ : AbExtension G A) : Type :=
  { p : E₁.E.carrier × E₂.E.carrier // E₁.proj.toFun p.1 = E₂.proj.toFun p.2 }

/-- Anti-diagonal relation quotiented out in the Baer sum of two extensions. -/
inductive BaerRel {G A : AbGroup} (E₁ E₂ : AbExtension G A) :
    BaerPullback E₁ E₂ → BaerPullback E₁ E₂ → Prop
  | step (g : G.carrier) (p : BaerPullback E₁ E₂) :
      BaerRel E₁ E₂
        ⟨(E₁.E.add (E₁.incl.toFun g) p.1.1, p.1.2), by
          rw [E₁.proj.map_add, E₁.proj_incl, A.zero_add, p.2]⟩
        ⟨(p.1.1, E₂.E.add (E₂.incl.toFun g) p.1.2), by
          rw [E₂.proj.map_add, E₂.proj_incl, A.zero_add, p.2]⟩

/-- Baer sum of two abelian group extensions `E₁, E₂ ∈ Ext(A, G)`. -/
def BaerSum {G A : AbGroup} (E₁ E₂ : AbExtension G A) : AbExtension G A where
  E :=
    { carrier := Quot (BaerRel E₁ E₂)
      zero := Quot.mk (BaerRel E₁ E₂) ⟨(E₁.E.zero, E₂.E.zero), by
        have hz : ∀ (E : AbExtension G A), E.proj.toFun E.E.zero = A.zero := fun E => by
          have h1 : A.add (A.neg (E.proj.toFun E.E.zero)) (E.proj.toFun E.E.zero) =
              A.add (A.neg (E.proj.toFun E.E.zero))
                (A.add (E.proj.toFun E.E.zero) (E.proj.toFun E.E.zero)) := by
            have hm := E.proj.map_add E.E.zero E.E.zero
            rw [E.E.zero_add] at hm
            rw [← hm]
          rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
          exact h1.symm
        rw [hz E₁, hz E₂]⟩
      add :=
        Quot.lift
          (fun p =>
            Quot.lift
              (fun q => Quot.mk (BaerRel E₁ E₂)
                ⟨(E₁.E.add p.1.1 q.1.1, E₂.E.add p.1.2 q.1.2), by
                  rw [E₁.proj.map_add, E₂.proj.map_add, p.2, q.2]⟩)
              (fun q₁ q₂ hq => by
                cases hq with
                | step g r =>
                  dsimp only
                  have h1 : E₁.E.add p.1.1 (E₁.E.add (E₁.incl.toFun g) r.1.1) =
                      E₁.E.add (E₁.incl.toFun g) (E₁.E.add p.1.1 r.1.1) := by
                    rw [← E₁.E.add_assoc, E₁.E.add_comm p.1.1, E₁.E.add_assoc]
                  have h2 : E₂.E.add p.1.2 (E₂.E.add (E₂.incl.toFun g) r.1.2) =
                      E₂.E.add (E₂.incl.toFun g) (E₂.E.add p.1.2 r.1.2) := by
                    rw [← E₂.E.add_assoc, E₂.E.add_comm p.1.2, E₂.E.add_assoc]
                  have hs := Quot.sound (BaerRel.step g
                    ⟨(E₁.E.add p.1.1 r.1.1, E₂.E.add p.1.2 r.1.2), by
                      rw [E₁.proj.map_add, E₂.proj.map_add, p.2, r.2]⟩)
                  have hmk : ∀ (u₁ v₁ : E₁.E.carrier) (u₂ v₂ : E₂.E.carrier)
                      (hu : E₁.proj.toFun u₁ = E₂.proj.toFun u₂)
                      (hv : E₁.proj.toFun v₁ = E₂.proj.toFun v₂),
                      u₁ = v₁ → u₂ = v₂ →
                      (⟨(u₁, u₂), hu⟩ : BaerPullback E₁ E₂) = ⟨(v₁, v₂), hv⟩ := by
                    intro u₁ v₁ u₂ v₂ hu hv h1' h2'; subst h1'; subst h2'; rfl
                  refine Eq.trans ?_ (Eq.trans hs ?_)
                  · exact congrArg (Quot.mk (BaerRel E₁ E₂)) (hmk _ _ _ _ _ _ h1 rfl)
                  · exact congrArg (Quot.mk (BaerRel E₁ E₂)) (hmk _ _ _ _ _ _ rfl h2.symm)))
          (fun p₁ p₂ hp => by
            funext q
            induction q using Quot.ind with
            | _ q =>
              cases hp with
              | step g r =>
                dsimp only
                have h1 : E₁.E.add (E₁.E.add (E₁.incl.toFun g) r.1.1) q.1.1 =
                    E₁.E.add (E₁.incl.toFun g) (E₁.E.add r.1.1 q.1.1) :=
                  E₁.E.add_assoc _ _ _
                have h2 : E₂.E.add (E₂.E.add (E₂.incl.toFun g) r.1.2) q.1.2 =
                    E₂.E.add (E₂.incl.toFun g) (E₂.E.add r.1.2 q.1.2) :=
                  E₂.E.add_assoc _ _ _
                have hs := Quot.sound (BaerRel.step g
                  ⟨(E₁.E.add r.1.1 q.1.1, E₂.E.add r.1.2 q.1.2), by
                    rw [E₁.proj.map_add, E₂.proj.map_add, r.2, q.2]⟩)
                have hmk : ∀ (u₁ v₁ : E₁.E.carrier) (u₂ v₂ : E₂.E.carrier)
                    (hu : E₁.proj.toFun u₁ = E₂.proj.toFun u₂)
                    (hv : E₁.proj.toFun v₁ = E₂.proj.toFun v₂),
                    u₁ = v₁ → u₂ = v₂ →
                    (⟨(u₁, u₂), hu⟩ : BaerPullback E₁ E₂) = ⟨(v₁, v₂), hv⟩ := by
                  intro u₁ v₁ u₂ v₂ hu hv h1' h2'; subst h1'; subst h2'; rfl
                refine Eq.trans ?_ (Eq.trans hs ?_)
                · exact congrArg (Quot.mk (BaerRel E₁ E₂)) (hmk _ _ _ _ _ _ h1 rfl)
                · exact congrArg (Quot.mk (BaerRel E₁ E₂)) (hmk _ _ _ _ _ _ rfl h2.symm))
      neg :=
        Quot.lift
          (fun p => Quot.mk (BaerRel E₁ E₂)
            ⟨(E₁.E.neg p.1.1, E₂.E.neg p.1.2), by
              have hneg : ∀ (E : AbExtension G A) (e : E.E.carrier),
                  E.proj.toFun (E.E.neg e) = A.neg (E.proj.toFun e) := fun E e => by
                have hz : E.proj.toFun E.E.zero = A.zero := by
                  have h1 : A.add (A.neg (E.proj.toFun E.E.zero)) (E.proj.toFun E.E.zero) =
                      A.add (A.neg (E.proj.toFun E.E.zero))
                        (A.add (E.proj.toFun E.E.zero) (E.proj.toFun E.E.zero)) := by
                    have hm := E.proj.map_add E.E.zero E.E.zero
                    rw [E.E.zero_add] at hm
                    rw [← hm]
                  rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
                  exact h1.symm
                have h1 : A.add (E.proj.toFun (E.E.neg e)) (E.proj.toFun e) = A.zero := by
                  rw [← E.proj.map_add, E.E.add_left_neg, hz]
                have h2 := congrArg (fun w => A.add w (A.neg (E.proj.toFun e))) h1
                rw [A.zero_add, A.add_assoc, A.add_comm (E.proj.toFun e), A.add_left_neg,
                  A.add_comm _ A.zero, A.zero_add] at h2
                exact h2
              rw [hneg E₁, hneg E₂, p.2]⟩)
          (fun p₁ p₂ hp => by
            cases hp with
            | step g r =>
              dsimp only
              have hnegAdd : ∀ (E : AbExtension G A) (x : E.E.carrier),
                  E.E.neg (E.E.add (E.incl.toFun g) x) =
                    E.E.add (E.incl.toFun (G.neg g)) (E.E.neg x) := fun E x => by
                have hi0 : E.incl.toFun G.zero = E.E.zero := by
                  have h1 : E.E.add (E.E.neg (E.incl.toFun G.zero)) (E.incl.toFun G.zero) =
                      E.E.add (E.E.neg (E.incl.toFun G.zero))
                        (E.E.add (E.incl.toFun G.zero) (E.incl.toFun G.zero)) := by
                    have hm := E.incl.map_add G.zero G.zero
                    rw [G.zero_add] at hm
                    rw [← hm]
                  rw [E.E.add_left_neg, ← E.E.add_assoc, E.E.add_left_neg, E.E.zero_add] at h1
                  exact h1.symm
                have hin : E.incl.toFun (G.neg g) = E.E.neg (E.incl.toFun g) := by
                  have h1 : E.E.add (E.incl.toFun (G.neg g)) (E.incl.toFun g) = E.E.zero := by
                    rw [← E.incl.map_add, G.add_left_neg, hi0]
                  have h2 := congrArg (fun w => E.E.add w (E.E.neg (E.incl.toFun g))) h1
                  rw [E.E.zero_add, E.E.add_assoc, E.E.add_comm (E.incl.toFun g), E.E.add_left_neg,
                    E.E.add_comm _ E.E.zero, E.E.zero_add] at h2
                  exact h2
                rw [hin]
                have haz : ∀ a, E.E.add a E.E.zero = a := fun a => by rw [E.E.add_comm, E.E.zero_add]
                have hrn : ∀ a, E.E.add a (E.E.neg a) = E.E.zero := fun a => by rw [E.E.add_comm, E.E.add_left_neg]
                have h1 : E.E.add (E.E.add (E.E.neg (E.E.add (E.incl.toFun g) x))
                    (E.E.add (E.incl.toFun g) x))
                    (E.E.add (E.E.neg (E.incl.toFun g)) (E.E.neg x)) =
                    E.E.add E.E.zero (E.E.add (E.E.neg (E.incl.toFun g)) (E.E.neg x)) := by
                  rw [E.E.add_left_neg]
                rw [E.E.zero_add] at h1
                have h2 : E.E.add (E.E.add (E.incl.toFun g) x)
                    (E.E.add (E.E.neg (E.incl.toFun g)) (E.E.neg x)) = E.E.zero := by
                  rw [E.E.add_assoc, ← E.E.add_assoc x, E.E.add_comm x,
                    E.E.add_assoc, hrn, haz, hrn]
                rw [E.E.add_assoc, h2, haz] at h1
                exact h1
              have hnegP : ∀ (E : AbExtension G A) (e : E.E.carrier),
                  E.proj.toFun (E.E.neg e) = A.neg (E.proj.toFun e) := fun E e => by
                have hz : E.proj.toFun E.E.zero = A.zero := by
                  have h1 : A.add (A.neg (E.proj.toFun E.E.zero)) (E.proj.toFun E.E.zero) =
                      A.add (A.neg (E.proj.toFun E.E.zero))
                        (A.add (E.proj.toFun E.E.zero) (E.proj.toFun E.E.zero)) := by
                    have hm := E.proj.map_add E.E.zero E.E.zero
                    rw [E.E.zero_add] at hm
                    rw [← hm]
                  rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
                  exact h1.symm
                have h1 : A.add (E.proj.toFun (E.E.neg e)) (E.proj.toFun e) = A.zero := by
                  rw [← E.proj.map_add, E.E.add_left_neg, hz]
                have h2 := congrArg (fun w => A.add w (A.neg (E.proj.toFun e))) h1
                rw [A.zero_add, A.add_assoc, A.add_comm (E.proj.toFun e), A.add_left_neg,
                  A.add_comm _ A.zero, A.zero_add] at h2
                exact h2
              have hs := Quot.sound (BaerRel.step (G.neg g)
                ⟨(E₁.E.neg r.1.1, E₂.E.neg r.1.2), by rw [hnegP E₁, hnegP E₂, r.2]⟩)
              have hmk : ∀ (u₁ v₁ : E₁.E.carrier) (u₂ v₂ : E₂.E.carrier)
                  (hu : E₁.proj.toFun u₁ = E₂.proj.toFun u₂)
                  (hv : E₁.proj.toFun v₁ = E₂.proj.toFun v₂),
                  u₁ = v₁ → u₂ = v₂ →
                  (⟨(u₁, u₂), hu⟩ : BaerPullback E₁ E₂) = ⟨(v₁, v₂), hv⟩ := by
                intro u₁ v₁ u₂ v₂ hu hv h1' h2'; subst h1'; subst h2'; rfl
              refine Eq.trans ?_ (Eq.trans hs ?_)
              · exact congrArg (Quot.mk (BaerRel E₁ E₂)) (hmk _ _ _ _ _ _ (hnegAdd E₁ r.1.1) rfl)
              · exact congrArg (Quot.mk (BaerRel E₁ E₂)) (hmk _ _ _ _ _ _ rfl (hnegAdd E₂ r.1.2).symm))
      add_assoc := fun x y z => by
        induction x using Quot.ind with
        | _ p =>
          induction y using Quot.ind with
          | _ q =>
            induction z using Quot.ind with
            | _ r =>
              dsimp only
              apply congrArg (Quot.mk (BaerRel E₁ E₂))
              exact Subtype.ext (Prod.ext (E₁.E.add_assoc _ _ _) (E₂.E.add_assoc _ _ _))
      zero_add := fun x => by
        induction x using Quot.ind with
        | _ p =>
          dsimp only
          apply congrArg (Quot.mk (BaerRel E₁ E₂))
          exact Subtype.ext (Prod.ext (E₁.E.zero_add _) (E₂.E.zero_add _))
      add_comm := fun x y => by
        induction x using Quot.ind with
        | _ p =>
          induction y using Quot.ind with
          | _ q =>
            dsimp only
            apply congrArg (Quot.mk (BaerRel E₁ E₂))
            exact Subtype.ext (Prod.ext (E₁.E.add_comm _ _) (E₂.E.add_comm _ _))
      add_left_neg := fun x => by
        induction x using Quot.ind with
        | _ p =>
          dsimp only
          apply congrArg (Quot.mk (BaerRel E₁ E₂))
          exact Subtype.ext (Prod.ext (E₁.E.add_left_neg _) (E₂.E.add_left_neg _)) }
  incl :=
    { toFun := fun g =>
        Quot.mk (BaerRel E₁ E₂) ⟨(E₁.incl.toFun g, E₂.E.zero), by
          have hz : E₂.proj.toFun E₂.E.zero = A.zero := by
            have h1 : A.add (A.neg (E₂.proj.toFun E₂.E.zero)) (E₂.proj.toFun E₂.E.zero) =
                A.add (A.neg (E₂.proj.toFun E₂.E.zero))
                  (A.add (E₂.proj.toFun E₂.E.zero) (E₂.proj.toFun E₂.E.zero)) := by
              have hm := E₂.proj.map_add E₂.E.zero E₂.E.zero
              rw [E₂.E.zero_add] at hm
              rw [← hm]
            rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
            exact h1.symm
          rw [E₁.proj_incl, hz]⟩
      map_add := fun g h => by
        dsimp only
        apply congrArg (Quot.mk (BaerRel E₁ E₂))
        exact Subtype.ext (Prod.ext (E₁.incl.map_add g h) (E₂.E.zero_add E₂.E.zero).symm) }
  proj :=
    { toFun :=
        Quot.lift (fun p => E₁.proj.toFun p.1.1)
          (fun p₁ p₂ hp => by
            cases hp with
            | step g r =>
              dsimp only
              rw [E₁.proj.map_add, E₁.proj_incl, A.zero_add])
      map_add := fun x y => by
        induction x using Quot.ind with
        | _ p =>
          induction y using Quot.ind with
          | _ q =>
            exact E₁.proj.map_add p.1.1 q.1.1 }
  incl_inj := fun g₁ g₂ h => by
    have hnegP : ∀ (E : AbExtension G A) (e : E.E.carrier),
        E.proj.toFun (E.E.neg e) = A.neg (E.proj.toFun e) := fun E e => by
      have hz : E.proj.toFun E.E.zero = A.zero := by
        have h1 : A.add (A.neg (E.proj.toFun E.E.zero)) (E.proj.toFun E.E.zero) =
            A.add (A.neg (E.proj.toFun E.E.zero))
              (A.add (E.proj.toFun E.E.zero) (E.proj.toFun E.E.zero)) := by
          have hm := E.proj.map_add E.E.zero E.E.zero
          rw [E.E.zero_add] at hm
          rw [← hm]
        rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
        exact h1.symm
      have h1 : A.add (E.proj.toFun (E.E.neg e)) (E.proj.toFun e) = A.zero := by
        rw [← E.proj.map_add, E.E.add_left_neg, hz]
      have h2 := congrArg (fun w => A.add w (A.neg (E.proj.toFun e))) h1
      rw [A.zero_add, A.add_assoc, A.add_comm (E.proj.toFun e), A.add_left_neg,
        A.add_comm _ A.zero, A.zero_add] at h2
      exact h2
    let liftE : ∀ (E : AbExtension G A), E.E.carrier → G.carrier := fun E e =>
      (E.kerLift (E.E.add e (E.E.neg (E.sec (E.proj.toFun e)))) (by
        rw [E.proj.map_add, hnegP E, E.proj_sec, A.add_comm, A.add_left_neg])).1
    have hlift_incl : ∀ (E : AbExtension G A) (g : G.carrier) (e : E.E.carrier),
        liftE E (E.E.add (E.incl.toFun g) e) = G.add g (liftE E e) := fun E g e => by
      apply E.incl_inj
      rw [E.incl.map_add]
      dsimp only [liftE]
      rw [(E.kerLift (E.E.add (E.E.add (E.incl.toFun g) e)
          (E.E.neg (E.sec (E.proj.toFun (E.E.add (E.incl.toFun g) e))))) _).2,
        (E.kerLift (E.E.add e (E.E.neg (E.sec (E.proj.toFun e)))) _).2,
        E.proj.map_add, E.proj_incl, A.zero_add, E.E.add_assoc]
    let invSum : Quot (BaerRel E₁ E₂) → G.carrier :=
      Quot.lift (fun p => G.add (liftE E₁ p.1.1) (liftE E₂ p.1.2))
        (fun p₁ p₂ hp => by
          cases hp with
          | step g r =>
            dsimp only
            rw [hlift_incl E₁ g r.1.1, hlift_incl E₂ g r.1.2]
            rw [G.add_comm g (liftE E₁ r.1.1), G.add_assoc, G.add_comm g (liftE E₂ r.1.2)])
    have heq := congrArg invSum h
    dsimp only [invSum] at heq
    have hval : ∀ g : G.carrier,
        liftE E₁ (E₁.incl.toFun g) = G.add g (liftE E₁ E₁.E.zero) := fun g => by
      have h' := hlift_incl E₁ g E₁.E.zero
      rw [E₁.E.add_comm (E₁.incl.toFun g) E₁.E.zero, E₁.E.zero_add] at h'
      exact h'
    rw [hval g₁, hval g₂, G.add_assoc, G.add_assoc] at heq
    let c := G.add (liftE E₁ E₁.E.zero) (liftE E₂ E₂.E.zero)
    have hcancel : G.add (G.add g₁ c) (G.neg c) = G.add (G.add g₂ c) (G.neg c) :=
      congrArg (fun w => G.add w (G.neg c)) heq
    rw [G.add_assoc g₁ c (G.neg c), G.add_assoc g₂ c (G.neg c),
      G.add_comm c (G.neg c), G.add_left_neg,
      G.add_comm g₁ G.zero, G.zero_add, G.add_comm g₂ G.zero, G.zero_add] at hcancel
    exact hcancel
  sec := fun a =>
    Quot.mk (BaerRel E₁ E₂) ⟨(E₁.sec a, E₂.sec a), by rw [E₁.proj_sec, E₂.proj_sec]⟩
  proj_sec := fun a => E₁.proj_sec a
  proj_incl := fun g => E₁.proj_incl g
  kerLift := fun x hx =>
    let hnegP : ∀ (E : AbExtension G A) (e : E.E.carrier),
        E.proj.toFun (E.E.neg e) = A.neg (E.proj.toFun e) := fun E e => by
      have hz : E.proj.toFun E.E.zero = A.zero := by
        have h1 : A.add (A.neg (E.proj.toFun E.E.zero)) (E.proj.toFun E.E.zero) =
            A.add (A.neg (E.proj.toFun E.E.zero))
              (A.add (E.proj.toFun E.E.zero) (E.proj.toFun E.E.zero)) := by
          have hm := E.proj.map_add E.E.zero E.E.zero
          rw [E.E.zero_add] at hm
          rw [← hm]
        rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
        exact h1.symm
      have h1 : A.add (E.proj.toFun (E.E.neg e)) (E.proj.toFun e) = A.zero := by
        rw [← E.proj.map_add, E.E.add_left_neg, hz]
      have h2 := congrArg (fun w => A.add w (A.neg (E.proj.toFun e))) h1
      rw [A.zero_add, A.add_assoc, A.add_comm (E.proj.toFun e), A.add_left_neg,
        A.add_comm _ A.zero, A.zero_add] at h2
      exact h2
    let liftE : ∀ (E : AbExtension G A), E.E.carrier → G.carrier := fun E e =>
      (E.kerLift (E.E.add e (E.E.neg (E.sec (E.proj.toFun e)))) (by
        rw [E.proj.map_add, hnegP E, E.proj_sec, A.add_comm, A.add_left_neg])).1
    let liftVal : Quot (BaerRel E₁ E₂) → G.carrier :=
      Quot.lift
        (fun p =>
          G.add (liftE E₁ p.1.1)
            (G.add (liftE E₂ p.1.2)
              (G.add (E₁.kerLift (E₁.sec A.zero) (E₁.proj_sec A.zero)).1
                (E₂.kerLift (E₂.sec A.zero) (E₂.proj_sec A.zero)).1)))
        (fun p₁ p₂ hp => by
          cases hp with
          | step g r =>
            dsimp only
            have hlift_incl : ∀ (E : AbExtension G A) (e : E.E.carrier),
                liftE E (E.E.add (E.incl.toFun g) e) = G.add g (liftE E e) := fun E e => by
              apply E.incl_inj
              rw [E.incl.map_add]
              dsimp only [liftE]
              rw [(E.kerLift (E.E.add (E.E.add (E.incl.toFun g) e)
                  (E.E.neg (E.sec (E.proj.toFun (E.E.add (E.incl.toFun g) e))))) _).2,
                (E.kerLift (E.E.add e (E.E.neg (E.sec (E.proj.toFun e)))) _).2,
                E.proj.map_add, E.proj_incl, A.zero_add, E.E.add_assoc]
            rw [hlift_incl E₁ r.1.1, hlift_incl E₂ r.1.2]
            let a1 := liftE E₁ r.1.1
            let a2 := liftE E₂ r.1.2
            let c := G.add (E₁.kerLift (E₁.sec A.zero) (E₁.proj_sec A.zero)).1
              (E₂.kerLift (E₂.sec A.zero) (E₂.proj_sec A.zero)).1
            show G.add (G.add g a1) (G.add a2 c) = G.add a1 (G.add (G.add g a2) c)
            rw [G.add_comm g a1, G.add_assoc a1 g (G.add a2 c), ← G.add_assoc g a2 c])
    ⟨liftVal x, by
      induction x using Quot.ind with
      | _ p =>
        dsimp only [liftVal] at hx ⊢
        have hp1 : E₁.proj.toFun p.1.1 = A.zero := hx
        have hp2 : E₂.proj.toFun p.1.2 = A.zero := by rw [← p.2, hx]
        let g1 := (E₁.kerLift p.1.1 hp1).1
        let g2 := (E₂.kerLift p.1.2 hp2).1
        have hg1 : E₁.incl.toFun g1 = p.1.1 := (E₁.kerLift p.1.1 hp1).2
        have hg2 : E₂.incl.toFun g2 = p.1.2 := (E₂.kerLift p.1.2 hp2).2
        have ha1 : G.add (liftE E₁ p.1.1) (E₁.kerLift (E₁.sec A.zero) (E₁.proj_sec A.zero)).1 = g1 := by
          apply E₁.incl_inj
          rw [E₁.incl.map_add, hg1]
          dsimp only [liftE]
          rw [(E₁.kerLift (E₁.E.add p.1.1 (E₁.E.neg (E₁.sec (E₁.proj.toFun p.1.1)))) _).2,
            (E₁.kerLift (E₁.sec A.zero) (E₁.proj_sec A.zero)).2,
            hp1, E₁.E.add_assoc, E₁.E.add_left_neg,
            E₁.E.add_comm _ E₁.E.zero, E₁.E.zero_add]
        have ha2 : G.add (liftE E₂ p.1.2) (E₂.kerLift (E₂.sec A.zero) (E₂.proj_sec A.zero)).1 = g2 := by
          apply E₂.incl_inj
          rw [E₂.incl.map_add, hg2]
          dsimp only [liftE]
          rw [(E₂.kerLift (E₂.E.add p.1.2 (E₂.E.neg (E₂.sec (E₂.proj.toFun p.1.2)))) _).2,
            (E₂.kerLift (E₂.sec A.zero) (E₂.proj_sec A.zero)).2,
            hp2, E₂.E.add_assoc, E₂.E.add_left_neg,
            E₂.E.add_comm _ E₂.E.zero, E₂.E.zero_add]
        have hlv :
            G.add (liftE E₁ p.1.1)
              (G.add (liftE E₂ p.1.2)
                (G.add (E₁.kerLift (E₁.sec A.zero) (E₁.proj_sec A.zero)).1
                  (E₂.kerLift (E₂.sec A.zero) (E₂.proj_sec A.zero)).1)) =
            G.add g1 g2 := by
          rw [← ha1, ← ha2]
          let u1 := liftE E₁ p.1.1
          let u2 := liftE E₂ p.1.2
          let v1 := (E₁.kerLift (E₁.sec A.zero) (E₁.proj_sec A.zero)).1
          let v2 := (E₂.kerLift (E₂.sec A.zero) (E₂.proj_sec A.zero)).1
          show G.add u1 (G.add u2 (G.add v1 v2)) = G.add (G.add u1 v1) (G.add u2 v2)
          rw [G.add_assoc u1 v1, G.add_comm v1 (G.add u2 v2), G.add_assoc u2 v2 v1,
            G.add_comm v2 v1]
        rw [hlv]
        have hz2 : E₂.proj.toFun E₂.E.zero = A.zero := by
          have h1 : A.add (A.neg (E₂.proj.toFun E₂.E.zero)) (E₂.proj.toFun E₂.E.zero) =
              A.add (A.neg (E₂.proj.toFun E₂.E.zero))
                (A.add (E₂.proj.toFun E₂.E.zero) (E₂.proj.toFun E₂.E.zero)) := by
            have hm := E₂.proj.map_add E₂.E.zero E₂.E.zero
            rw [E₂.E.zero_add] at hm
            rw [← hm]
          rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
          exact h1.symm
        have hstep := Quot.sound (BaerRel.step g2
          ⟨(E₁.incl.toFun g1, E₂.E.zero), by rw [E₁.proj_incl, hz2]⟩)
        have hl : E₁.E.add (E₁.incl.toFun g2) (E₁.incl.toFun g1) = E₁.incl.toFun (G.add g1 g2) := by
          rw [E₁.incl.map_add, E₁.E.add_comm]
        have hr : E₂.E.add (E₂.incl.toFun g2) E₂.E.zero = p.1.2 := by
          rw [E₂.E.add_comm _ E₂.E.zero, E₂.E.zero_add, hg2]
        have hmk : ∀ (u₁ v₁ : E₁.E.carrier) (u₂ v₂ : E₂.E.carrier)
            (hu : E₁.proj.toFun u₁ = E₂.proj.toFun u₂)
            (hv : E₁.proj.toFun v₁ = E₂.proj.toFun v₂),
            u₁ = v₁ → u₂ = v₂ →
            (⟨(u₁, u₂), hu⟩ : BaerPullback E₁ E₂) = ⟨(v₁, v₂), hv⟩ := by
          intro u₁ v₁ u₂ v₂ hu hv h1' h2'; subst h1'; subst h2'; rfl
        refine Eq.trans ?_ (Eq.trans hstep ?_)
        · exact congrArg (Quot.mk (BaerRel E₁ E₂)) (hmk _ _ _ _ _ _ hl.symm rfl)
        · exact congrArg (Quot.mk (BaerRel E₁ E₂)) (hmk _ _ _ _ _ _ hg1 hr)⟩

/-- Smooth projective curve `X` with basepoint `p0`, Jacobian `JX = Pic^0(X)`,
    Abel–Jacobi map `aj : X → JX`, Poincaré bundle `P` on `X × JX`, and
    Abel–Jacobi pullback `pullbackAJ : Pic^0(JX) → Pic^0(X)`. -/
structure SmoothCurveJacobianData where
  Gm : AbGroup
  X : Type
  p0 : X
  JX : AbGroup
  aj : X → JX.carrier
  aj_p0 : aj p0 = JX.zero
  P : X → MultLineBundle Gm JX
  P_p0_triv : MultLineBundleIso (P p0) (TrivialMultLineBundle Gm JX)
  LineBundleOnX : Type
  IsoX : LineBundleOnX → LineBundleOnX → Prop
  classX : LineBundleOnX → JX.carrier
  classX_iso : ∀ {B₁ B₂}, IsoX B₁ B₂ → classX B₁ = classX B₂
  pullbackAJ : MultLineBundle Gm JX → LineBundleOnX
  pullbackAJ_iso : ∀ {L₁ L₂}, MultLineBundleIso L₁ L₂ → IsoX (pullbackAJ L₁) (pullbackAJ L₂)
  pullbackAJ_tensor : ∀ L₁ L₂,
    classX (pullbackAJ (TensorMult L₁ L₂)) =
      JX.add (classX (pullbackAJ L₁)) (classX (pullbackAJ L₂))
  pullbackAJ_dual : ∀ L,
    classX (pullbackAJ (DualMult L)) = JX.neg (classX (pullbackAJ L))
  pullbackAJ_triv : classX (pullbackAJ (TrivialMultLineBundle Gm JX)) = JX.zero
  pullbackAJ_inj : ∀ {L₁ L₂},
    classX (pullbackAJ L₁) = classX (pullbackAJ L₂) → Nonempty (MultLineBundleIso L₁ L₂)
  poincareSlice : JX.carrier → LineBundleOnX
  poincareSlice_class : ∀ a, classX (poincareSlice a) = a
  poincare_symmetry : ∀ q, IsoX (pullbackAJ (P q)) (poincareSlice (aj q))

/-- The Abel–Jacobi autoduality map `ι* : Pic^0(JX) → JX`. -/
def ajDualMap (D : SmoothCurveJacobianData) (L : MultLineBundle D.Gm D.JX) : D.JX.carrier :=
  D.classX (D.pullbackAJ L)

/-- Global automorphism conjugation action of `u ∈ G_m = Aut(L_a)` on a gluing
    isomorphism `α : L_a|_{p2} → L_a|_{p1}`. -/
def conjGluing (D : SmoothCurveJacobianData) (p1 p2 : D.X) (a : D.JX.carrier)
    (u : D.Gm.carrier)
    (α : TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a)) :
    TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a) where
  toFun := fun y =>
    ((D.P p1).fiber a).act u (α.toFun (((D.P p2).fiber a).act (D.Gm.neg u) y))
  map_act := fun g y => by
    rw [← ((D.P p2).fiber a).act_add, D.Gm.add_comm (D.Gm.neg u) g,
      ((D.P p2).fiber a).act_add, α.map_act, ← ((D.P p1).fiber a).act_add,
      D.Gm.add_comm u g, ((D.P p1).fiber a).act_add]

/-- Tensor product of two gluing isomorphisms `α : L_a|_{p2} → L_a|_{p1}` and
    `β : L_b|_{p2} → L_b|_{p1}` along the multiplicative structure of `P`. -/
def mulGluing (D : SmoothCurveJacobianData) (p1 p2 : D.X) (a b : D.JX.carrier)
    (α : TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a))
    (β : TorsorHom ((D.P p2).fiber b) ((D.P p1).fiber b)) :
    TorsorHom ((D.P p2).fiber (D.JX.add a b)) ((D.P p1).fiber (D.JX.add a b)) where
  toFun := fun z =>
    let x₂ := ((D.P p2).fiber a).base
    let y₂ := ((D.P p2).fiber b).base
    let g := ((D.P p2).fiber (D.JX.add a b)).diff z ((D.P p2).mul a b x₂ y₂)
    ((D.P p1).fiber (D.JX.add a b)).act g
      ((D.P p1).mul a b (α.toFun x₂) (β.toFun y₂))
  map_act := fun h z => by
    dsimp only
    have hdiffL : ∀ (T : GmTorsor D.Gm) (u v : T.carrier),
        T.diff (T.act h u) v = D.Gm.add h (T.diff u v) := by
      intro T u v
      have hu : T.act h u = T.act (D.Gm.add h (T.diff u v)) v := by
        rw [T.act_add, T.act_diff]
      rw [hu, T.diff_act]
    rw [hdiffL, ((D.P p1).fiber (D.JX.add a b)).act_add]

/-- Canonical identity gluing isomorphism `O_X|_{p2} → O_X|_{p1}` scaled by `u ∈ G_m`. -/
def unitGluing (D : SmoothCurveJacobianData) (p1 p2 : D.X) (u : D.Gm.carrier) :
    TorsorHom ((D.P p2).fiber D.JX.zero) ((D.P p1).fiber D.JX.zero) where
  toFun := fun y =>
    let g := ((D.P p2).fiber D.JX.zero).diff y (D.P p2).unit
    ((D.P p1).fiber D.JX.zero).act (D.Gm.add u g) (D.P p1).unit
  map_act := fun h y => by
    dsimp only
    have hdiffL : ∀ (T : GmTorsor D.Gm) (v w : T.carrier),
        T.diff (T.act h v) w = D.Gm.add h (T.diff v w) := by
      intro T v w
      have hv : T.act h v = T.act (D.Gm.add h (T.diff v w)) w := by
        rw [T.act_add, T.act_diff]
      rw [hv, T.diff_act]
    rw [hdiffL, ← D.Gm.add_assoc, D.Gm.add_comm u h, D.Gm.add_assoc,
      ((D.P p1).fiber D.JX.zero).act_add]

/-- Generalized Jacobian `JC = Pic^0(C)` of the nodal curve `C = X / (p1 ~ p2)`,
    constructed as descent pairs `(a, α)` with `a ∈ JX` and `α : L_a|_{p2} → L_a|_{p1}`. -/
def NodalJacGroup (D : SmoothCurveJacobianData) (p1 p2 : D.X) : AbGroup where
  carrier := Σ a : D.JX.carrier, TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a)
  zero := ⟨D.JX.zero, unitGluing D p1 p2 D.Gm.zero⟩
  add := fun x y => ⟨D.JX.add x.1 y.1, mulGluing D p1 p2 x.1 y.1 x.2 y.2⟩
  neg := fun x =>
    let b₂ := ((D.P p2).fiber (D.JX.neg x.1)).base
    let b₁ := ((D.P p1).fiber (D.JX.neg x.1)).base
    let α₀ : TorsorHom ((D.P p2).fiber (D.JX.neg x.1)) ((D.P p1).fiber (D.JX.neg x.1)) :=
      { toFun := fun y =>
          ((D.P p1).fiber (D.JX.neg x.1)).act (((D.P p2).fiber (D.JX.neg x.1)).diff y b₂) b₁
        map_act := fun g y => by
          have hdiffL : ∀ (T : GmTorsor D.Gm) (v w : T.carrier),
              T.diff (T.act g v) w = D.Gm.add g (T.diff v w) := by
            intro T v w
            have hv : T.act g v = T.act (D.Gm.add g (T.diff v w)) w := by
              rw [T.act_add, T.act_diff]
            rw [hv, T.diff_act]
          rw [hdiffL, ((D.P p1).fiber (D.JX.neg x.1)).act_add] }
    let prodVal := D.JX.add_left_neg x.1 ▸
      (mulGluing D p1 p2 (D.JX.neg x.1) x.1 α₀ x.2).toFun
        ((D.P p2).mul (D.JX.neg x.1) x.1 b₂ ((D.P p2).fiber x.1).base)
    let prodArg := D.JX.add_left_neg x.1 ▸
      (D.P p2).mul (D.JX.neg x.1) x.1 b₂ ((D.P p2).fiber x.1).base
    let target := (unitGluing D p1 p2 D.Gm.zero).toFun prodArg
    let g := ((D.P p1).fiber D.JX.zero).diff target prodVal
    ⟨D.JX.neg x.1,
      { toFun := fun y => ((D.P p1).fiber (D.JX.neg x.1)).act g (α₀.toFun y)
        map_act := fun h y => by
          rw [α₀.map_act, ← ((D.P p1).fiber (D.JX.neg x.1)).act_add,
            D.Gm.add_comm g h, ((D.P p1).fiber (D.JX.neg x.1)).act_add] }⟩
  add_assoc := fun x y z => by
    cases x with | mk a α =>
    cases y with | mk b β =>
    cases z with | mk c γ =>
    have hsig : ∀ {u v : D.JX.carrier}
        {f : TorsorHom ((D.P p2).fiber u) ((D.P p1).fiber u)}
        {g : TorsorHom ((D.P p2).fiber v) ((D.P p1).fiber v)}
        (h : u = v), h ▸ f = g →
          (⟨u, f⟩ : Σ a, TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a)) = ⟨v, g⟩ := by
      intro u v f g h hfg; cases h; cases hfg; rfl
    have hext : ∀ {T₁ T₂ : GmTorsor D.Gm} (f₁ f₂ : TorsorHom T₁ T₂) (w₀ : T₁.carrier),
        f₁.toFun w₀ = f₂.toFun w₀ → f₁ = f₂ := by
      intro T₁ T₂ f₁ f₂ w₀ hw
      cases f₁ with | mk f₁ hf₁ =>
      cases f₂ with | mk f₂ hf₂ =>
      dsimp only at hw
      have hfun : f₁ = f₂ := by
        funext w
        have h' : w = T₁.act (T₁.diff w w₀) w₀ := (T₁.act_diff w w₀).symm
        rw [h', hf₁, hf₂, hw]
      subst hfun; rfl
    have happ : ∀ (u v : D.JX.carrier)
        (f : TorsorHom ((D.P p2).fiber u) ((D.P p1).fiber u))
        (g : TorsorHom ((D.P p2).fiber v) ((D.P p1).fiber v))
        (wu : ((D.P p2).fiber u).carrier) (wv : ((D.P p2).fiber v).carrier),
        (mulGluing D p1 p2 u v f g).toFun ((D.P p2).mul u v wu wv) =
          (D.P p1).mul u v (f.toFun wu) (g.toFun wv) := by
      intro u v f g wu wv
      dsimp only [mulGluing]
      let x₂ := ((D.P p2).fiber u).base
      let y₂ := ((D.P p2).fiber v).base
      have h1 : wu = ((D.P p2).fiber u).act (((D.P p2).fiber u).diff wu x₂) x₂ :=
        (((D.P p2).fiber u).act_diff wu x₂).symm
      have h2 : wv = ((D.P p2).fiber v).act (((D.P p2).fiber v).diff wv y₂) y₂ :=
        (((D.P p2).fiber v).act_diff wv y₂).symm
      rw [h1, h2, (D.P p2).mul_act_left, (D.P p2).mul_act_right,
        ← ((D.P p2).fiber (D.JX.add u v)).act_add,
        ((D.P p2).fiber (D.JX.add u v)).diff_act,
        f.map_act, g.map_act, (D.P p1).mul_act_left, (D.P p1).mul_act_right,
        ← ((D.P p1).fiber (D.JX.add u v)).act_add]
    have htr : ∀ (u v : D.JX.carrier) (h : u = v)
        (f : TorsorHom ((D.P p2).fiber u) ((D.P p1).fiber u))
        (w : ((D.P p2).fiber u).carrier),
        (h ▸ f : TorsorHom ((D.P p2).fiber v) ((D.P p1).fiber v)).toFun (h ▸ w) =
          h ▸ f.toFun w := by
      intro u v h f w; cases h; rfl
    apply hsig (D.JX.add_assoc a b c)
    let xa := ((D.P p2).fiber a).base
    let xb := ((D.P p2).fiber b).base
    let xc := ((D.P p2).fiber c).base
    apply hext _ _ ((D.P p2).mul a (D.JX.add b c) xa ((D.P p2).mul b c xb xc))
    have hL : (D.JX.add_assoc a b c ▸
        mulGluing D p1 p2 (D.JX.add a b) c (mulGluing D p1 p2 a b α β) γ).toFun
        ((D.P p2).mul a (D.JX.add b c) xa ((D.P p2).mul b c xb xc)) =
        (D.P p1).mul a (D.JX.add b c) (α.toFun xa) ((D.P p1).mul b c (β.toFun xb) (γ.toFun xc)) := by
      rw [← (D.P p2).mul_assoc a b c xa xb xc, htr, happ, happ, (D.P p1).mul_assoc]
    rw [hL, happ, happ]
  zero_add := fun x => by
    cases x with | mk a α =>
    have hsig : ∀ {u v : D.JX.carrier}
        {f : TorsorHom ((D.P p2).fiber u) ((D.P p1).fiber u)}
        {g : TorsorHom ((D.P p2).fiber v) ((D.P p1).fiber v)}
        (h : u = v), h ▸ f = g →
          (⟨u, f⟩ : Σ a, TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a)) = ⟨v, g⟩ := by
      intro u v f g h hfg; cases h; cases hfg; rfl
    have hext : ∀ {T₁ T₂ : GmTorsor D.Gm} (f₁ f₂ : TorsorHom T₁ T₂) (w₀ : T₁.carrier),
        f₁.toFun w₀ = f₂.toFun w₀ → f₁ = f₂ := by
      intro T₁ T₂ f₁ f₂ w₀ hw
      cases f₁ with | mk f₁ hf₁ =>
      cases f₂ with | mk f₂ hf₂ =>
      dsimp only at hw
      have hfun : f₁ = f₂ := by
        funext w
        have h' : w = T₁.act (T₁.diff w w₀) w₀ := (T₁.act_diff w w₀).symm
        rw [h', hf₁, hf₂, hw]
      subst hfun; rfl
    have happ : ∀ (u v : D.JX.carrier)
        (f : TorsorHom ((D.P p2).fiber u) ((D.P p1).fiber u))
        (g : TorsorHom ((D.P p2).fiber v) ((D.P p1).fiber v))
        (wu : ((D.P p2).fiber u).carrier) (wv : ((D.P p2).fiber v).carrier),
        (mulGluing D p1 p2 u v f g).toFun ((D.P p2).mul u v wu wv) =
          (D.P p1).mul u v (f.toFun wu) (g.toFun wv) := by
      intro u v f g wu wv
      dsimp only [mulGluing]
      let x₂ := ((D.P p2).fiber u).base
      let y₂ := ((D.P p2).fiber v).base
      have h1 : wu = ((D.P p2).fiber u).act (((D.P p2).fiber u).diff wu x₂) x₂ :=
        (((D.P p2).fiber u).act_diff wu x₂).symm
      have h2 : wv = ((D.P p2).fiber v).act (((D.P p2).fiber v).diff wv y₂) y₂ :=
        (((D.P p2).fiber v).act_diff wv y₂).symm
      rw [h1, h2, (D.P p2).mul_act_left, (D.P p2).mul_act_right,
        ← ((D.P p2).fiber (D.JX.add u v)).act_add,
        ((D.P p2).fiber (D.JX.add u v)).diff_act,
        f.map_act, g.map_act, (D.P p1).mul_act_left, (D.P p1).mul_act_right,
        ← ((D.P p1).fiber (D.JX.add u v)).act_add]
    have htr : ∀ (u v : D.JX.carrier) (h : u = v)
        (f : TorsorHom ((D.P p2).fiber u) ((D.P p1).fiber u))
        (w : ((D.P p2).fiber u).carrier),
        (h ▸ f : TorsorHom ((D.P p2).fiber v) ((D.P p1).fiber v)).toFun (h ▸ w) =
          h ▸ f.toFun w := by
      intro u v h f w; cases h; rfl
    apply hsig (D.JX.zero_add a)
    let xa := ((D.P p2).fiber a).base
    apply hext _ _ xa
    have hL : (D.JX.zero_add a ▸
        mulGluing D p1 p2 D.JX.zero a (unitGluing D p1 p2 D.Gm.zero) α).toFun xa =
        α.toFun xa := by
      rw [← (D.P p2).mul_unit_left a xa, htr, happ]
      have hu : (unitGluing D p1 p2 D.Gm.zero).toFun (D.P p2).unit = (D.P p1).unit := by
        dsimp only [unitGluing]
        have hself : ((D.P p2).fiber D.JX.zero).diff (D.P p2).unit (D.P p2).unit = D.Gm.zero := by
          have h := ((D.P p2).fiber D.JX.zero).diff_act D.Gm.zero (D.P p2).unit
          rw [((D.P p2).fiber D.JX.zero).act_zero] at h
          exact h
        rw [hself, D.Gm.zero_add, ((D.P p1).fiber D.JX.zero).act_zero]
      rw [hu, (D.P p1).mul_unit_left, (D.P p2).mul_unit_left]
    exact hL
  add_comm := fun x y => by
    cases x with | mk a α =>
    cases y with | mk b β =>
    have hsig : ∀ {u v : D.JX.carrier}
        {f : TorsorHom ((D.P p2).fiber u) ((D.P p1).fiber u)}
        {g : TorsorHom ((D.P p2).fiber v) ((D.P p1).fiber v)}
        (h : u = v), h ▸ f = g →
          (⟨u, f⟩ : Σ a, TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a)) = ⟨v, g⟩ := by
      intro u v f g h hfg; cases h; cases hfg; rfl
    have hext : ∀ {T₁ T₂ : GmTorsor D.Gm} (f₁ f₂ : TorsorHom T₁ T₂) (w₀ : T₁.carrier),
        f₁.toFun w₀ = f₂.toFun w₀ → f₁ = f₂ := by
      intro T₁ T₂ f₁ f₂ w₀ hw
      cases f₁ with | mk f₁ hf₁ =>
      cases f₂ with | mk f₂ hf₂ =>
      dsimp only at hw
      have hfun : f₁ = f₂ := by
        funext w
        have h' : w = T₁.act (T₁.diff w w₀) w₀ := (T₁.act_diff w w₀).symm
        rw [h', hf₁, hf₂, hw]
      subst hfun; rfl
    have happ : ∀ (u v : D.JX.carrier)
        (f : TorsorHom ((D.P p2).fiber u) ((D.P p1).fiber u))
        (g : TorsorHom ((D.P p2).fiber v) ((D.P p1).fiber v))
        (wu : ((D.P p2).fiber u).carrier) (wv : ((D.P p2).fiber v).carrier),
        (mulGluing D p1 p2 u v f g).toFun ((D.P p2).mul u v wu wv) =
          (D.P p1).mul u v (f.toFun wu) (g.toFun wv) := by
      intro u v f g wu wv
      dsimp only [mulGluing]
      let x₂ := ((D.P p2).fiber u).base
      let y₂ := ((D.P p2).fiber v).base
      have h1 : wu = ((D.P p2).fiber u).act (((D.P p2).fiber u).diff wu x₂) x₂ :=
        (((D.P p2).fiber u).act_diff wu x₂).symm
      have h2 : wv = ((D.P p2).fiber v).act (((D.P p2).fiber v).diff wv y₂) y₂ :=
        (((D.P p2).fiber v).act_diff wv y₂).symm
      rw [h1, h2, (D.P p2).mul_act_left, (D.P p2).mul_act_right,
        ← ((D.P p2).fiber (D.JX.add u v)).act_add,
        ((D.P p2).fiber (D.JX.add u v)).diff_act,
        f.map_act, g.map_act, (D.P p1).mul_act_left, (D.P p1).mul_act_right,
        ← ((D.P p1).fiber (D.JX.add u v)).act_add]
    have htr : ∀ (u v : D.JX.carrier) (h : u = v)
        (f : TorsorHom ((D.P p2).fiber u) ((D.P p1).fiber u))
        (w : ((D.P p2).fiber u).carrier),
        (h ▸ f : TorsorHom ((D.P p2).fiber v) ((D.P p1).fiber v)).toFun (h ▸ w) =
          h ▸ f.toFun w := by
      intro u v h f w; cases h; rfl
    apply hsig (D.JX.add_comm a b)
    let xa := ((D.P p2).fiber a).base
    let xb := ((D.P p2).fiber b).base
    apply hext _ _ ((D.P p2).mul b a xb xa)
    have hL : (D.JX.add_comm a b ▸ mulGluing D p1 p2 a b α β).toFun ((D.P p2).mul b a xb xa) =
        (D.P p1).mul b a (β.toFun xb) (α.toFun xa) := by
      rw [← (D.P p2).mul_comm a b xa xb, htr, happ, (D.P p1).mul_comm]
    rw [hL, happ]
  add_left_neg := fun x => by
    cases x with | mk a α =>
    dsimp only
    have hsig : ∀ {u v : D.JX.carrier}
        {f : TorsorHom ((D.P p2).fiber u) ((D.P p1).fiber u)}
        {g : TorsorHom ((D.P p2).fiber v) ((D.P p1).fiber v)}
        (h : u = v), h ▸ f = g →
          (⟨u, f⟩ : Σ a, TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a)) = ⟨v, g⟩ := by
      intro u v f g h hfg; cases h; cases hfg; rfl
    have hext : ∀ {T₁ T₂ : GmTorsor D.Gm} (f₁ f₂ : TorsorHom T₁ T₂) (w₀ : T₁.carrier),
        f₁.toFun w₀ = f₂.toFun w₀ → f₁ = f₂ := by
      intro T₁ T₂ f₁ f₂ w₀ hw
      cases f₁ with | mk f₁ hf₁ =>
      cases f₂ with | mk f₂ hf₂ =>
      dsimp only at hw
      have hfun : f₁ = f₂ := by
        funext w
        have h' : w = T₁.act (T₁.diff w w₀) w₀ := (T₁.act_diff w w₀).symm
        rw [h', hf₁, hf₂, hw]
      subst hfun; rfl
    have happ : ∀ (u v : D.JX.carrier)
        (f : TorsorHom ((D.P p2).fiber u) ((D.P p1).fiber u))
        (g : TorsorHom ((D.P p2).fiber v) ((D.P p1).fiber v))
        (wu : ((D.P p2).fiber u).carrier) (wv : ((D.P p2).fiber v).carrier),
        (mulGluing D p1 p2 u v f g).toFun ((D.P p2).mul u v wu wv) =
          (D.P p1).mul u v (f.toFun wu) (g.toFun wv) := by
      intro u v f g wu wv
      dsimp only [mulGluing]
      let x₂ := ((D.P p2).fiber u).base
      let y₂ := ((D.P p2).fiber v).base
      have h1 : wu = ((D.P p2).fiber u).act (((D.P p2).fiber u).diff wu x₂) x₂ :=
        (((D.P p2).fiber u).act_diff wu x₂).symm
      have h2 : wv = ((D.P p2).fiber v).act (((D.P p2).fiber v).diff wv y₂) y₂ :=
        (((D.P p2).fiber v).act_diff wv y₂).symm
      rw [h1, h2, (D.P p2).mul_act_left, (D.P p2).mul_act_right,
        ← ((D.P p2).fiber (D.JX.add u v)).act_add,
        ((D.P p2).fiber (D.JX.add u v)).diff_act,
        f.map_act, g.map_act, (D.P p1).mul_act_left, (D.P p1).mul_act_right,
        ← ((D.P p1).fiber (D.JX.add u v)).act_add]
    have htr : ∀ (u v : D.JX.carrier) (h : u = v)
        (f : TorsorHom ((D.P p2).fiber u) ((D.P p1).fiber u))
        (w : ((D.P p2).fiber u).carrier),
        (h ▸ f : TorsorHom ((D.P p2).fiber v) ((D.P p1).fiber v)).toFun (h ▸ w) =
          h ▸ f.toFun w := by
      intro u v h f w; cases h; rfl
    have hact : ∀ (u v : D.JX.carrier) (h : u = v) (g : D.Gm.carrier)
        (w : ((D.P p1).fiber u).carrier),
        h ▸ (((D.P p1).fiber u).act g w) = ((D.P p1).fiber v).act g (h ▸ w) := by
      intro u v h g w; cases h; rfl
    apply hsig (D.JX.add_left_neg a)
    let b₂ := ((D.P p2).fiber (D.JX.neg a)).base
    let ba := ((D.P p2).fiber a).base
    apply hext _ _ (D.JX.add_left_neg a ▸ (D.P p2).mul (D.JX.neg a) a b₂ ba)
    rw [htr, happ, happ]
    dsimp only
    rw [(D.P p1).mul_act_left, hact, ((D.P p1).fiber D.JX.zero).act_diff]

/-- The short exact sequence `0 → G_m → JC → JX → 0` for the nodal curve `C = X / (p1 ~ p2)`. -/
def NodalJacExt (D : SmoothCurveJacobianData) (p1 p2 : D.X) : AbExtension D.Gm D.JX where
  E := NodalJacGroup D p1 p2
  incl :=
    { toFun := fun u => ⟨D.JX.zero, unitGluing D p1 p2 u⟩
      map_add := fun u v => by
        dsimp only [NodalJacGroup]
        have hsig : ∀ {a b : D.JX.carrier}
            {f : TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a)}
            {g : TorsorHom ((D.P p2).fiber b) ((D.P p1).fiber b)}
            (h : a = b), h ▸ f = g →
              (⟨a, f⟩ : Σ c, TorsorHom ((D.P p2).fiber c) ((D.P p1).fiber c)) = ⟨b, g⟩ := by
          intro a b f g h hfg; cases h; cases hfg; rfl
        have hext : ∀ {T₁ T₂ : GmTorsor D.Gm} (f₁ f₂ : TorsorHom T₁ T₂) (w₀ : T₁.carrier),
            f₁.toFun w₀ = f₂.toFun w₀ → f₁ = f₂ := by
          intro T₁ T₂ f₁ f₂ w₀ hw
          cases f₁ with | mk f₁ hf₁ =>
          cases f₂ with | mk f₂ hf₂ =>
          dsimp only at hw
          have hfun : f₁ = f₂ := by
            funext w
            have h' : w = T₁.act (T₁.diff w w₀) w₀ := (T₁.act_diff w w₀).symm
            rw [h', hf₁, hf₂, hw]
          subst hfun; rfl
        have happ : ∀ (a b : D.JX.carrier)
            (f : TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a))
            (g : TorsorHom ((D.P p2).fiber b) ((D.P p1).fiber b))
            (wa : ((D.P p2).fiber a).carrier) (wb : ((D.P p2).fiber b).carrier),
            (mulGluing D p1 p2 a b f g).toFun ((D.P p2).mul a b wa wb) =
              (D.P p1).mul a b (f.toFun wa) (g.toFun wb) := by
          intro a b f g wa wb
          dsimp only [mulGluing]
          let x₂ := ((D.P p2).fiber a).base
          let y₂ := ((D.P p2).fiber b).base
          have h1 : wa = ((D.P p2).fiber a).act (((D.P p2).fiber a).diff wa x₂) x₂ :=
            (((D.P p2).fiber a).act_diff wa x₂).symm
          have h2 : wb = ((D.P p2).fiber b).act (((D.P p2).fiber b).diff wb y₂) y₂ :=
            (((D.P p2).fiber b).act_diff wb y₂).symm
          rw [h1, h2, (D.P p2).mul_act_left, (D.P p2).mul_act_right,
            ← ((D.P p2).fiber (D.JX.add a b)).act_add,
            ((D.P p2).fiber (D.JX.add a b)).diff_act,
            f.map_act, g.map_act, (D.P p1).mul_act_left, (D.P p1).mul_act_right,
            ← ((D.P p1).fiber (D.JX.add a b)).act_add]
        have htr : ∀ (a b : D.JX.carrier) (h : a = b)
            (f : TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a))
            (w : ((D.P p2).fiber a).carrier),
            (h ▸ f : TorsorHom ((D.P p2).fiber b) ((D.P p1).fiber b)).toFun (h ▸ w) =
              h ▸ f.toFun w := by
          intro a b h f w; cases h; rfl
        have hact : ∀ (a b : D.JX.carrier) (h : a = b) (g : D.Gm.carrier)
            (w : ((D.P p1).fiber a).carrier),
            h ▸ (((D.P p1).fiber a).act g w) = ((D.P p1).fiber b).act g (h ▸ w) := by
          intro a b h g w; cases h; rfl
        exact (hsig (D.JX.zero_add D.JX.zero) (by
          apply hext _ _ (D.P p2).unit
          have hL : (D.JX.zero_add D.JX.zero ▸
              mulGluing D p1 p2 D.JX.zero D.JX.zero
                (unitGluing D p1 p2 u) (unitGluing D p1 p2 v)).toFun (D.P p2).unit =
              ((D.P p1).fiber D.JX.zero).act (D.Gm.add u v) (D.P p1).unit := by
            rw [← (D.P p2).mul_unit_left D.JX.zero (D.P p2).unit, htr, happ]
            dsimp only [unitGluing]
            have hself : ((D.P p2).fiber D.JX.zero).diff (D.P p2).unit (D.P p2).unit = D.Gm.zero := by
              have h := ((D.P p2).fiber D.JX.zero).diff_act D.Gm.zero (D.P p2).unit
              rw [((D.P p2).fiber D.JX.zero).act_zero] at h
              exact h
            rw [hself, D.Gm.add_comm u D.Gm.zero, D.Gm.zero_add,
              D.Gm.add_comm v D.Gm.zero, D.Gm.zero_add,
              (D.P p1).mul_act_left, (D.P p1).mul_act_right, hact, hact,
              (D.P p1).mul_unit_left, ← ((D.P p1).fiber D.JX.zero).act_add]
          rw [hL]
          dsimp only [unitGluing]
          have hself : ((D.P p2).fiber D.JX.zero).diff (D.P p2).unit (D.P p2).unit = D.Gm.zero := by
            have h := ((D.P p2).fiber D.JX.zero).diff_act D.Gm.zero (D.P p2).unit
            rw [((D.P p2).fiber D.JX.zero).act_zero] at h
            exact h
          rw [hself, D.Gm.add_comm _ D.Gm.zero, D.Gm.zero_add])).symm }
  proj :=
    { toFun := fun x => x.1
      map_add := fun _ _ => rfl }
  incl_inj := fun u v h => by
    have hf : unitGluing D p1 p2 u = unitGluing D p1 p2 v := by
      injection h with _ h2
    have hval := congrArg (fun f =>
      ((D.P p1).fiber D.JX.zero).diff (f.toFun (D.P p2).unit) (D.P p1).unit) hf
    dsimp only [unitGluing] at hval
    have hself : ((D.P p2).fiber D.JX.zero).diff (D.P p2).unit (D.P p2).unit = D.Gm.zero := by
      have h' := ((D.P p2).fiber D.JX.zero).diff_act D.Gm.zero (D.P p2).unit
      rw [((D.P p2).fiber D.JX.zero).act_zero] at h'
      exact h'
    rw [hself, D.Gm.add_comm u D.Gm.zero, D.Gm.zero_add,
      D.Gm.add_comm v D.Gm.zero, D.Gm.zero_add,
      ((D.P p1).fiber D.JX.zero).diff_act, ((D.P p1).fiber D.JX.zero).diff_act] at hval
    exact hval
  sec := fun a =>
    ⟨a,
      { toFun := fun y =>
          ((D.P p1).fiber a).act (((D.P p2).fiber a).diff y ((D.P p2).fiber a).base)
            ((D.P p1).fiber a).base
        map_act := fun g y => by
          have hdiffL : ∀ (T : GmTorsor D.Gm) (v w : T.carrier),
              T.diff (T.act g v) w = D.Gm.add g (T.diff v w) := by
            intro T v w
            have hv : T.act g v = T.act (D.Gm.add g (T.diff v w)) w := by
              rw [T.act_add, T.act_diff]
            rw [hv, T.diff_act]
          rw [hdiffL, ((D.P p1).fiber a).act_add] }⟩
  proj_sec := fun _ => rfl
  proj_incl := fun _ => rfl
  kerLift := fun x hx =>
    let hx' : x.1 = D.JX.zero := hx
    ⟨((D.P p1).fiber D.JX.zero).diff ((hx' ▸ x.2).toFun (D.P p2).unit) (D.P p1).unit, by
      cases x with | mk a α =>
      dsimp only at hx' ⊢
      cases hx'
      dsimp only
      apply congrArg (Sigma.mk D.JX.zero)
      have hext : ∀ {T₁ T₂ : GmTorsor D.Gm} (f₁ f₂ : TorsorHom T₁ T₂) (w₀ : T₁.carrier),
          f₁.toFun w₀ = f₂.toFun w₀ → f₁ = f₂ := by
        intro T₁ T₂ f₁ f₂ w₀ hw
        cases f₁ with | mk f₁ hf₁ =>
        cases f₂ with | mk f₂ hf₂ =>
        dsimp only at hw
        have hfun : f₁ = f₂ := by
          funext w
          have h' : w = T₁.act (T₁.diff w w₀) w₀ := (T₁.act_diff w w₀).symm
          rw [h', hf₁, hf₂, hw]
        subst hfun; rfl
      apply hext _ _ (D.P p2).unit
      dsimp only [unitGluing]
      have hself : ((D.P p2).fiber D.JX.zero).diff (D.P p2).unit (D.P p2).unit = D.Gm.zero := by
        have h' := ((D.P p2).fiber D.JX.zero).diff_act D.Gm.zero (D.P p2).unit
        rw [((D.P p2).fiber D.JX.zero).act_zero] at h'
        exact h'
      rw [hself, D.Gm.add_comm _ D.Gm.zero, D.Gm.zero_add, ((D.P p1).fiber D.JX.zero).act_diff]⟩

/-- Main theorem (MO 432305):
    1. Weil–Barsotti equivalence: `extToPic` and `picToExt` are mutually inverse
       equivalences between `Ext(A, G)` and `Pic^0_mult(A)` sending Baer sum to
       tensor product and split extensions to trivial bundles.
    2. Global `G_m`-conjugation acts trivially on gluing data along `p1, p2 ∈ X`.
    3. For the nodal curve `C = X / (p1 ~ p2)`, the extension
       `0 → G_m → JC → JX → 0` corresponds in `Pic^0(JX)` to `P_{p1} ⊗ P_{p2}^\vee`,
       and under Abel–Jacobi autoduality `ι* : Pic^0(JX) ≅ JX` to precisely
       `[p1] - [p2] ∈ JX`, independently of the basepoint `p0 ∈ X`.
    4. Splitting criterion: `0 → G_m → JC → JX → 0` splits iff `[p1] = [p2]` in `JX`.
    5. Concrete witnesses: there exists a curve-Jacobian datum with a non-split
       nodal extension (`[p1] - [p2] ≠ 0`) and a split diagonal extension (`p1 = p2`). -/
theorem main :
    (∀ (G A : AbGroup) (E : AbExtension G A),
      Nonempty (ExtCongruent (picToExt (extToPic E)) E)) ∧
    (∀ (G A : AbGroup) (L : MultLineBundle G A),
      Nonempty (MultLineBundleIso (extToPic (picToExt L)) L)) ∧
    (∀ (G A : AbGroup) (E₁ E₂ : AbExtension G A),
      Nonempty (MultLineBundleIso (extToPic (BaerSum E₁ E₂))
        (TensorMult (extToPic E₁) (extToPic E₂)))) ∧
    (∀ (G A : AbGroup) (E : AbExtension G A),
      ExtSplits E ↔ Nonempty (MultLineBundleIso (extToPic E) (TrivialMultLineBundle G A))) ∧
    (∀ (D : SmoothCurveJacobianData) (p1 p2 : D.X) (a : D.JX.carrier)
        (u : D.Gm.carrier) (α : TorsorHom ((D.P p2).fiber a) ((D.P p1).fiber a)),
      conjGluing D p1 p2 a u α = α) ∧
    (∀ (D : SmoothCurveJacobianData) (p1 p2 : D.X),
      Nonempty (MultLineBundleIso (extToPic (NodalJacExt D p1 p2))
        (TensorMult (D.P p1) (DualMult (D.P p2))))) ∧
    (∀ (D : SmoothCurveJacobianData) (p1 p2 : D.X),
      ajDualMap D (extToPic (NodalJacExt D p1 p2)) =
        D.JX.add (D.aj p1) (D.JX.neg (D.aj p2))) ∧
    (∀ (D : SmoothCurveJacobianData) (p1 p2 p0' : D.X),
      D.JX.add (D.JX.add (D.aj p1) (D.JX.neg (D.aj p0')))
        (D.JX.neg (D.JX.add (D.aj p2) (D.JX.neg (D.aj p0')))) =
        D.JX.add (D.aj p1) (D.JX.neg (D.aj p2))) ∧
    (∀ (D : SmoothCurveJacobianData) (p1 p2 : D.X),
      ExtSplits (NodalJacExt D p1 p2) ↔ D.aj p1 = D.aj p2) ∧
    (∃ (D : SmoothCurveJacobianData) (p1 p2 : D.X),
      D.aj p1 ≠ D.aj p2 ∧
      ¬ ExtSplits (NodalJacExt D p1 p2) ∧
      ExtSplits (NodalJacExt D p1 p1)) := by
  sorry

end OMA.S_mo_432305
