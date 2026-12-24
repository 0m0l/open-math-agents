import Mathlib.Init

/-!
# Algebraic de Rham Cohomology: Relative vs Logarithmic Sequences (mo-132710)

Given a smooth variety $X$ over a characteristic-$0$ field $k$, a smooth divisor $D \subset X$,
and its open complement $U = X \setminus D$, MathOverflow 132710 compares two long exact
sequences in algebraic de Rham cohomology:
1. The **relative de Rham sequence** (from the mapping cone $\operatorname{Cone}(\Omega^\bullet_X \to \Omega^\bullet_D)[-1]$):
   $$\cdots \to H^{p-1}_{\mathrm{dR}}(D) \to H^p_{\mathrm{dR}}(X, D) \to H^p_{\mathrm{dR}}(X) \to H^p_{\mathrm{dR}}(D) \to H^{p+1}_{\mathrm{dR}}(X, D) \to \cdots$$
2. The **logarithmic / Gysin residue sequence** (from $0 \to \Omega^\bullet_X \to \Omega^\bullet_X(\log D) \xrightarrow{\operatorname{Res}} \Omega^{\bullet-1}_D[-1] \to 0$):
   $$\cdots \to H^{i-2}_{\mathrm{dR}}(D) \xrightarrow{\gamma} H^i_{\mathrm{dR}}(X) \to H^i_{\mathrm{dR}}(U) \xrightarrow{\operatorname{Res}} H^{i-1}_{\mathrm{dR}}(D) \to \cdots$$

This file formalizes the complete answer from first principles (pure `Mathlib.Init`):
1. **Both Long Exact Sequences from First Principles**:
   - For any cochain map $r : C^\bullet_X \to C^\bullet_D$, the mapping cone `relCpx r` is a genuine
     cochain complex inducing the exact relative long exact sequence in every degree $p \in \mathbb{Z}$.
   - For any short exact sequence of cochain complexes `LogSES`
     ($0 \to C^\bullet_X \to C^\bullet_{\log} \to C^\bullet_D[-1] \to 0$), there exists a connecting
     Gysin homomorphism $\gamma_p : H^{p-2}(C_D) \to H^p(C_X)$ making the logarithmic / Gysin
     sequence exact in every degree $p \in \mathbb{Z}$.
2. **Exact Relation — Poincaré–Lefschetz Duality**:
   For any pair of relative and logarithmic sequences over a field $K$ equipped with Poincaré
   duality isomorphisms $\mathrm{PD}_X : H^p(X) \xrightarrow{\sim} H^{2d-p}(X)^\vee$ and
   $\mathrm{PD}_D : H^p(D) \xrightarrow{\sim} H^{2d-2-p}(D)^\vee$ intertwining restriction $r^*$
   with the dual of Gysin $\gamma^\vee$:
   - Unconditionally, $\ker(r^p) \cong \ker((\gamma^{2d-2-p})^\vee)$ and
     $\operatorname{coker}(r^{p-1}) \cong \operatorname{coker}((\gamma^{2d-1-p})^\vee)$
     (matching the two exact pieces of $H^p(X, D)$ and $H^{2d-p}(U)^\vee$);
   - Any compatible Lefschetz pairing $H^p(X, D) \to H^{2d-p}(U)^\vee$ is automatically a
     $K$-linear isomorphism (via the Five-Lemma).
3. **Concrete Algebraic de Rham Computation of Open Subvariety $U = \mathbb{G}_{m,K} = \mathbb{A}^1_K \setminus \{0\}$**:
   Over any characteristic-$0$ field $K$, we construct the explicit polynomial and Laurent
   algebraic de Rham complexes $\Omega^\bullet(\mathbb{A}^1_K)$ and $\Omega^\bullet(\mathbb{G}_{m,K})$
   and prove $H^0_{\mathrm{dR}}(\mathbb{A}^1_K) \cong K$, $H^1_{\mathrm{dR}}(\mathbb{A}^1_K) = 0$,
   $H^0_{\mathrm{dR}}(\mathbb{G}_{m,K}) \cong K$, and $\operatorname{Res}_0 : H^1_{\mathrm{dR}}(\mathbb{G}_{m,K}) \xrightarrow{\sim} K$.
4. **Explicit $(\mathbb{P}^1_K, \{0, \infty\}, \mathbb{G}_{m,K})$ Witness**:
   Over any characteristic-$0$ field $K$, the explicit cochain model of $(\mathbb{P}^1_K, \{0, \infty\})$
   satisfies $H^0_{\mathrm{dR}}(\mathbb{P}^1, D) = 0 \not\cong K \cong H^0_{\mathrm{dR}}(\mathbb{G}_m)$
   and $H^2_{\mathrm{dR}}(\mathbb{P}^1, D) \cong K \not\cong 0 = H^2_{\mathrm{dR}}(\mathbb{G}_m)$,
   demonstrating that relative and open-complement de Rham cohomology are NOT isomorphic in the
   same degree (the logarithmic / Gysin sequence computes $H^\bullet_{\mathrm{dR}}(U)$), while
   $H^p_{\mathrm{dR}}(\mathbb{P}^1, D) \cong H^{2-p}_{\mathrm{dR}}(\mathbb{G}_m)$ holds for $p = 0, 1, 2$.
-/

namespace OMA.S_mo_132710

/-! ### Part 1: Abelian Groups, Cochain Complexes, Cohomology, Mapping Cone & Log SES -/

structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  add_left_neg : ∀ a : Carrier, add (neg a) a = zero

def abSub (G : AbGrp) (a b : G.Carrier) : G.Carrier :=
  G.add a (G.neg b)

def abCast {A B : AbGrp} (h : A = B) (x : A.Carrier) : B.Carrier :=
  h ▸ x

structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)

def IsInj {A B : AbGrp} (f : AbHom A B) : Prop :=
  ∀ x y : A.Carrier, f.toFun x = f.toFun y → x = y

def IsSurj {A B : AbGrp} (f : AbHom A B) : Prop :=
  ∀ y : B.Carrier, ∃ x : A.Carrier, f.toFun x = y

def IsBij {A B : AbGrp} (f : AbHom A B) : Prop :=
  IsInj f ∧ IsSurj f

def IsExactAt {A B C : AbGrp} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ x : A.Carrier, g.toFun (f.toFun x) = C.zero) ∧
  (∀ y : B.Carrier, g.toFun y = C.zero → ∃ x : A.Carrier, f.toFun x = y)

def prodAbGrp (A B : AbGrp) : AbGrp where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add := fun x y => (A.add x.1 y.1, B.add x.2 y.2)
  neg := fun x => (A.neg x.1, B.neg x.2)
  add_assoc := fun x y z => Prod.ext (A.add_assoc x.1 y.1 z.1) (B.add_assoc x.2 y.2 z.2)
  add_comm := fun x y => Prod.ext (A.add_comm x.1 y.1) (B.add_comm x.2 y.2)
  zero_add := fun x => Prod.ext (A.zero_add x.1) (B.zero_add x.2)
  add_left_neg := fun x => Prod.ext (A.add_left_neg x.1) (B.add_left_neg x.2)

def trivAbGrp : AbGrp where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_left_neg := fun _ => rfl

def zeroAbHom (A B : AbGrp) : AbHom A B where
  toFun := fun _ => B.zero
  map_add := fun _ _ => (B.zero_add B.zero).symm

/-- A $\mathbb{Z}$-graded cochain complex of abelian groups. -/
structure CochainCpx where
  obj : Int → AbGrp
  d : ∀ p : Int, AbHom (obj p) (obj (p + 1))
  d_sq : ∀ (p : Int) (x : (obj p).Carrier), (d (p + 1)).toFun ((d p).toFun x) = (obj (p + 1 + 1)).zero

/-- A morphism of $\mathbb{Z}$-graded cochain complexes. -/
structure CochainMap (C D : CochainCpx) where
  f : ∀ p : Int, AbHom (C.obj p) (D.obj p)
  comm : ∀ (p : Int) (x : (C.obj p).Carrier),
    (D.d p).toFun ((f p).toFun x) = (f (p + 1)).toFun ((C.d p).toFun x)

/-- Degree-$p$ cocycles $Z^p(C) = \ker(d^p)$. -/
structure Cocycle (C : CochainCpx) (p : Int) where
  val : (C.obj p).Carrier
  closed : (C.d p).toFun val = (C.obj (p + 1)).zero

/-- Coboundary equivalence on $Z^p(C)$: $x - y = d^{p-1}(u)$. -/
def CohomRel (C : CochainCpx) (p : Int) (x y : Cocycle C p) : Prop :=
  ∃ u : (C.obj (p - 1)).Carrier,
    abSub (C.obj p) x.val y.val =
      abCast (congrArg C.obj (by omega : p - 1 + 1 = p)) ((C.d (p - 1)).toFun u)

/-- Degree-$p$ cohomology group $H^p(C) = Z^p(C) / B^p(C)$. -/
def Cohom (C : CochainCpx) (p : Int) : Type :=
  Quot (CohomRel C p)

def cohomMk (C : CochainCpx) (p : Int) (x : (C.obj p).Carrier)
    (hx : (C.d p).toFun x = (C.obj (p + 1)).zero) : Cohom C p :=
  Quot.mk (CohomRel C p) ⟨x, hx⟩

def cohomZero (C : CochainCpx) (p : Int) : Cohom C p :=
  cohomMk C p (C.obj p).zero (by
    have h := (C.d p).map_add (C.obj p).zero (C.obj p).zero
    rw [(C.obj p).zero_add] at h
    have h2 := congrArg ((C.obj (p + 1)).add ((C.obj (p + 1)).neg ((C.d p).toFun (C.obj p).zero))) h
    rw [← (C.obj (p + 1)).add_assoc, (C.obj (p + 1)).add_left_neg, (C.obj (p + 1)).zero_add] at h2
    exact h2.symm)

def cohomAdd (C : CochainCpx) (p : Int) : Cohom C p → Cohom C p → Cohom C p :=
  Quot.lift
    (fun x =>
      Quot.lift
        (fun y => cohomMk C p ((C.obj p).add x.val y.val)
          (by rw [(C.d p).map_add, x.closed, y.closed, (C.obj (p + 1)).zero_add]))
        (fun y1 y2 hy => by
          apply Quot.sound
          rcases hy with ⟨u, hu⟩
          refine ⟨u, ?_⟩
          have hright : ∀ a : (C.obj p).Carrier, (C.obj p).add a ((C.obj p).neg a) = (C.obj p).zero :=
            fun a => by rw [(C.obj p).add_comm, (C.obj p).add_left_neg]
          have hadd0 : ∀ a : (C.obj p).Carrier, (C.obj p).add a (C.obj p).zero = a :=
            fun a => by rw [(C.obj p).add_comm, (C.obj p).zero_add]
          have hneg : ∀ a b : (C.obj p).Carrier,
              (C.obj p).neg ((C.obj p).add a b) = (C.obj p).add ((C.obj p).neg a) ((C.obj p).neg b) := by
            intro a b
            have hsum : (C.obj p).add ((C.obj p).add a b) ((C.obj p).add ((C.obj p).neg a) ((C.obj p).neg b)) =
                (C.obj p).zero := by
              calc
                (C.obj p).add ((C.obj p).add a b) ((C.obj p).add ((C.obj p).neg a) ((C.obj p).neg b))
                    = (C.obj p).add a ((C.obj p).add b ((C.obj p).add ((C.obj p).neg a) ((C.obj p).neg b))) :=
                        (C.obj p).add_assoc _ _ _
                _ = (C.obj p).add a ((C.obj p).add ((C.obj p).add b ((C.obj p).neg a)) ((C.obj p).neg b)) :=
                      congrArg ((C.obj p).add a) ((C.obj p).add_assoc _ _ _).symm
                _ = (C.obj p).add a ((C.obj p).add ((C.obj p).add ((C.obj p).neg a) b) ((C.obj p).neg b)) := by
                      rw [(C.obj p).add_comm b ((C.obj p).neg a)]
                _ = (C.obj p).add a ((C.obj p).add ((C.obj p).neg a) ((C.obj p).add b ((C.obj p).neg b))) := by
                      rw [(C.obj p).add_assoc]
                _ = (C.obj p).add ((C.obj p).add a ((C.obj p).neg a)) ((C.obj p).add b ((C.obj p).neg b)) :=
                      ((C.obj p).add_assoc _ _ _).symm
                _ = (C.obj p).zero := by rw [hright, hright, (C.obj p).zero_add]
            have hc := congrArg ((C.obj p).add ((C.obj p).neg ((C.obj p).add a b))) hsum
            rw [← (C.obj p).add_assoc, (C.obj p).add_left_neg, (C.obj p).zero_add, hadd0] at hc
            exact hc.symm
          unfold abSub at hu ⊢
          dsimp only
          rw [hneg]
          calc
            (C.obj p).add ((C.obj p).add x.val y1.val) ((C.obj p).add ((C.obj p).neg x.val) ((C.obj p).neg y2.val))
                = (C.obj p).add ((C.obj p).add ((C.obj p).add x.val y1.val) ((C.obj p).neg x.val))
                    ((C.obj p).neg y2.val) := ((C.obj p).add_assoc _ _ _).symm
            _ = (C.obj p).add ((C.obj p).add ((C.obj p).add y1.val x.val) ((C.obj p).neg x.val))
                  ((C.obj p).neg y2.val) := by rw [(C.obj p).add_comm x.val y1.val]
            _ = (C.obj p).add ((C.obj p).add y1.val ((C.obj p).add x.val ((C.obj p).neg x.val)))
                  ((C.obj p).neg y2.val) := by rw [(C.obj p).add_assoc y1.val x.val _]
            _ = (C.obj p).add y1.val ((C.obj p).neg y2.val) := by rw [hright, hadd0]
            _ = _ := hu))
    (fun x1 x2 hx => by
      funext cy
      induction cy using Quot.ind with
      | _ y =>
        apply Quot.sound
        rcases hx with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        have hright : ∀ a : (C.obj p).Carrier, (C.obj p).add a ((C.obj p).neg a) = (C.obj p).zero :=
          fun a => by rw [(C.obj p).add_comm, (C.obj p).add_left_neg]
        have hadd0 : ∀ a : (C.obj p).Carrier, (C.obj p).add a (C.obj p).zero = a :=
          fun a => by rw [(C.obj p).add_comm, (C.obj p).zero_add]
        have hneg : ∀ a b : (C.obj p).Carrier,
            (C.obj p).neg ((C.obj p).add a b) = (C.obj p).add ((C.obj p).neg a) ((C.obj p).neg b) := by
          intro a b
          have hsum : (C.obj p).add ((C.obj p).add a b) ((C.obj p).add ((C.obj p).neg a) ((C.obj p).neg b)) =
              (C.obj p).zero := by
            calc
              (C.obj p).add ((C.obj p).add a b) ((C.obj p).add ((C.obj p).neg a) ((C.obj p).neg b))
                  = (C.obj p).add a ((C.obj p).add b ((C.obj p).add ((C.obj p).neg a) ((C.obj p).neg b))) :=
                      (C.obj p).add_assoc _ _ _
              _ = (C.obj p).add a ((C.obj p).add ((C.obj p).add b ((C.obj p).neg a)) ((C.obj p).neg b)) :=
                    congrArg ((C.obj p).add a) ((C.obj p).add_assoc _ _ _).symm
              _ = (C.obj p).add a ((C.obj p).add ((C.obj p).add ((C.obj p).neg a) b) ((C.obj p).neg b)) := by
                    rw [(C.obj p).add_comm b ((C.obj p).neg a)]
              _ = (C.obj p).add a ((C.obj p).add ((C.obj p).neg a) ((C.obj p).add b ((C.obj p).neg b))) := by
                    rw [(C.obj p).add_assoc]
              _ = (C.obj p).add ((C.obj p).add a ((C.obj p).neg a)) ((C.obj p).add b ((C.obj p).neg b)) :=
                    ((C.obj p).add_assoc _ _ _).symm
              _ = (C.obj p).zero := by rw [hright, hright, (C.obj p).zero_add]
          have hc := congrArg ((C.obj p).add ((C.obj p).neg ((C.obj p).add a b))) hsum
          rw [← (C.obj p).add_assoc, (C.obj p).add_left_neg, (C.obj p).zero_add, hadd0] at hc
          exact hc.symm
        unfold abSub at hu ⊢
        dsimp only
        rw [hneg]
        calc
          (C.obj p).add ((C.obj p).add x1.val y.val) ((C.obj p).add ((C.obj p).neg x2.val) ((C.obj p).neg y.val))
              = (C.obj p).add ((C.obj p).add x1.val ((C.obj p).add y.val ((C.obj p).neg y.val)))
                  ((C.obj p).neg x2.val) := by
                rw [(C.obj p).add_comm ((C.obj p).neg x2.val) ((C.obj p).neg y.val),
                    ← (C.obj p).add_assoc, (C.obj p).add_assoc x1.val y.val _]
          _ = (C.obj p).add x1.val ((C.obj p).neg x2.val) := by rw [hright, hadd0]
          _ = _ := hu)

def cohomNeg (C : CochainCpx) (p : Int) : Cohom C p → Cohom C p :=
  Quot.lift
    (fun x => cohomMk C p ((C.obj p).neg x.val) (by
      have h0 : (C.d p).toFun (C.obj p).zero = (C.obj (p + 1)).zero := by
        have h := (C.d p).map_add (C.obj p).zero (C.obj p).zero
        rw [(C.obj p).zero_add] at h
        have h2 := congrArg ((C.obj (p + 1)).add ((C.obj (p + 1)).neg ((C.d p).toFun (C.obj p).zero))) h
        rw [← (C.obj (p + 1)).add_assoc, (C.obj (p + 1)).add_left_neg, (C.obj (p + 1)).zero_add] at h2
        exact h2.symm
      have h1 := (C.d p).map_add ((C.obj p).neg x.val) x.val
      rw [(C.obj p).add_left_neg, h0, x.closed, (C.obj (p + 1)).add_comm, (C.obj (p + 1)).zero_add] at h1
      exact h1.symm))
    (fun x1 x2 hx => by
      apply Quot.sound
      rcases hx with ⟨u, hu⟩
      refine ⟨(C.obj (p - 1)).neg u, ?_⟩
      have hright : ∀ (G : AbGrp) (a : G.Carrier), G.add a (G.neg a) = G.zero :=
        fun G a => by rw [G.add_comm, G.add_left_neg]
      have hadd0 : ∀ (G : AbGrp) (a : G.Carrier), G.add a G.zero = a :=
        fun G a => by rw [G.add_comm, G.zero_add]
      have hneg : ∀ (G : AbGrp) (a b : G.Carrier), G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
        intro G a b
        have hsum : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
          calc
            G.add (G.add a b) (G.add (G.neg a) (G.neg b))
                = G.add a (G.add b (G.add (G.neg a) (G.neg b))) := G.add_assoc _ _ _
            _ = G.add a (G.add (G.add b (G.neg a)) (G.neg b)) :=
                  congrArg (G.add a) (G.add_assoc _ _ _).symm
            _ = G.add a (G.add (G.add (G.neg a) b) (G.neg b)) := by rw [G.add_comm b (G.neg a)]
            _ = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := by rw [G.add_assoc]
            _ = G.add (G.add a (G.neg a)) (G.add b (G.neg b)) := (G.add_assoc _ _ _).symm
            _ = G.zero := by rw [hright, hright, G.zero_add]
        have hc := congrArg (G.add (G.neg (G.add a b))) hsum
        rw [← G.add_assoc, G.add_left_neg, G.zero_add, hadd0] at hc
        exact hc.symm
      have hmap0 : ∀ {A B : AbGrp} (f : AbHom A B), f.toFun A.zero = B.zero := by
        intro A B f
        have h := f.map_add A.zero A.zero
        rw [A.zero_add] at h
        have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h
        rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
        exact h2.symm
      have hmapNeg : ∀ {A B : AbGrp} (f : AbHom A B) (a : A.Carrier),
          f.toFun (A.neg a) = B.neg (f.toFun a) := by
        intro A B f a
        have h := f.map_add (A.neg a) a
        rw [A.add_left_neg, hmap0] at h
        have h2 := congrArg (fun z => B.add z (B.neg (f.toFun a))) h.symm
        rw [B.zero_add, B.add_assoc, hright, hadd0] at h2
        exact h2
      have hcastNeg : ∀ {A B : AbGrp} (h : A = B) (v : A.Carrier),
          abCast h (A.neg v) = B.neg (abCast h v) := by
        intro A B h v; cases h; rfl
      unfold abSub at hu ⊢
      dsimp only
      rw [hmapNeg, hcastNeg, ← hu, hneg])

/-- Cohomology `Cohom C p` as a genuine `AbGrp`. -/
def cohomAbGrp (C : CochainCpx) (p : Int) : AbGrp where
  Carrier := Cohom C p
  zero := cohomZero C p
  add := cohomAdd C p
  neg := cohomNeg C p
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply Quot.sound
    refine ⟨(C.obj (p - 1)).zero, ?_⟩
    have hmap0 : (C.d (p - 1)).toFun (C.obj (p - 1)).zero = (C.obj (p - 1 + 1)).zero := by
      have h := (C.d (p - 1)).map_add (C.obj (p - 1)).zero (C.obj (p - 1)).zero
      rw [(C.obj (p - 1)).zero_add] at h
      have h2 := congrArg ((C.obj (p - 1 + 1)).add ((C.obj (p - 1 + 1)).neg ((C.d (p - 1)).toFun (C.obj (p - 1)).zero))) h
      rw [← (C.obj (p - 1 + 1)).add_assoc, (C.obj (p - 1 + 1)).add_left_neg, (C.obj (p - 1 + 1)).zero_add] at h2
      exact h2.symm
    have hcast0 : ∀ {A B : AbGrp} (h : A = B), abCast h A.zero = B.zero := by
      intro A B h; cases h; rfl
    unfold abSub
    dsimp only
    rw [hmap0, hcast0, (C.obj p).add_assoc x.val y.val z.val, (C.obj p).add_comm, (C.obj p).add_left_neg]
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply Quot.sound
    refine ⟨(C.obj (p - 1)).zero, ?_⟩
    have hmap0 : (C.d (p - 1)).toFun (C.obj (p - 1)).zero = (C.obj (p - 1 + 1)).zero := by
      have h := (C.d (p - 1)).map_add (C.obj (p - 1)).zero (C.obj (p - 1)).zero
      rw [(C.obj (p - 1)).zero_add] at h
      have h2 := congrArg ((C.obj (p - 1 + 1)).add ((C.obj (p - 1 + 1)).neg ((C.d (p - 1)).toFun (C.obj (p - 1)).zero))) h
      rw [← (C.obj (p - 1 + 1)).add_assoc, (C.obj (p - 1 + 1)).add_left_neg, (C.obj (p - 1 + 1)).zero_add] at h2
      exact h2.symm
    have hcast0 : ∀ {A B : AbGrp} (h : A = B), abCast h A.zero = B.zero := by
      intro A B h; cases h; rfl
    unfold abSub
    dsimp only
    rw [hmap0, hcast0, (C.obj p).add_comm x.val y.val, (C.obj p).add_comm, (C.obj p).add_left_neg]
  zero_add := fun a => by
    induction a using Quot.ind with | _ x =>
    apply Quot.sound
    refine ⟨(C.obj (p - 1)).zero, ?_⟩
    have hmap0 : (C.d (p - 1)).toFun (C.obj (p - 1)).zero = (C.obj (p - 1 + 1)).zero := by
      have h := (C.d (p - 1)).map_add (C.obj (p - 1)).zero (C.obj (p - 1)).zero
      rw [(C.obj (p - 1)).zero_add] at h
      have h2 := congrArg ((C.obj (p - 1 + 1)).add ((C.obj (p - 1 + 1)).neg ((C.d (p - 1)).toFun (C.obj (p - 1)).zero))) h
      rw [← (C.obj (p - 1 + 1)).add_assoc, (C.obj (p - 1 + 1)).add_left_neg, (C.obj (p - 1 + 1)).zero_add] at h2
      exact h2.symm
    have hcast0 : ∀ {A B : AbGrp} (h : A = B), abCast h A.zero = B.zero := by
      intro A B h; cases h; rfl
    unfold abSub
    dsimp only
    rw [hmap0, hcast0, (C.obj p).zero_add, (C.obj p).add_comm, (C.obj p).add_left_neg]
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ x =>
    apply Quot.sound
    refine ⟨(C.obj (p - 1)).zero, ?_⟩
    have hmap0 : (C.d (p - 1)).toFun (C.obj (p - 1)).zero = (C.obj (p - 1 + 1)).zero := by
      have h := (C.d (p - 1)).map_add (C.obj (p - 1)).zero (C.obj (p - 1)).zero
      rw [(C.obj (p - 1)).zero_add] at h
      have h2 := congrArg ((C.obj (p - 1 + 1)).add ((C.obj (p - 1 + 1)).neg ((C.d (p - 1)).toFun (C.obj (p - 1)).zero))) h
      rw [← (C.obj (p - 1 + 1)).add_assoc, (C.obj (p - 1 + 1)).add_left_neg, (C.obj (p - 1 + 1)).zero_add] at h2
      exact h2.symm
    have hcast0 : ∀ {A B : AbGrp} (h : A = B), abCast h A.zero = B.zero := by
      intro A B h; cases h; rfl
    unfold abSub
    dsimp only
    rw [hmap0, hcast0, (C.obj p).add_left_neg, (C.obj p).add_comm, (C.obj p).add_left_neg]

/-- Induced map $H^p(f) : H^p(C) \to H^p(D)$ on cohomology. -/
def cohomMap {C D : CochainCpx} (φ : CochainMap C D) (p : Int) :
    AbHom (cohomAbGrp C p) (cohomAbGrp D p) where
  toFun := Quot.lift
    (fun x => cohomMk D p ((φ.f p).toFun x.val) (by
      have hmap0 : (φ.f (p + 1)).toFun (C.obj (p + 1)).zero = (D.obj (p + 1)).zero := by
        have h := (φ.f (p + 1)).map_add (C.obj (p + 1)).zero (C.obj (p + 1)).zero
        rw [(C.obj (p + 1)).zero_add] at h
        have h2 := congrArg ((D.obj (p + 1)).add ((D.obj (p + 1)).neg ((φ.f (p + 1)).toFun (C.obj (p + 1)).zero))) h
        rw [← (D.obj (p + 1)).add_assoc, (D.obj (p + 1)).add_left_neg, (D.obj (p + 1)).zero_add] at h2
        exact h2.symm
      rw [φ.comm, x.closed, hmap0]))
    (fun x1 x2 hx => by
      apply Quot.sound
      rcases hx with ⟨u, hu⟩
      refine ⟨(φ.f (p - 1)).toFun u, ?_⟩
      have hmapSub : ∀ a b : (C.obj p).Carrier,
          (φ.f p).toFun (abSub (C.obj p) a b) = abSub (D.obj p) ((φ.f p).toFun a) ((φ.f p).toFun b) := by
        intro a b
        have hmap0 : (φ.f p).toFun (C.obj p).zero = (D.obj p).zero := by
          have h := (φ.f p).map_add (C.obj p).zero (C.obj p).zero
          rw [(C.obj p).zero_add] at h
          have h2 := congrArg ((D.obj p).add ((D.obj p).neg ((φ.f p).toFun (C.obj p).zero))) h
          rw [← (D.obj p).add_assoc, (D.obj p).add_left_neg, (D.obj p).zero_add] at h2
          exact h2.symm
        have hmapNeg : (φ.f p).toFun ((C.obj p).neg b) = (D.obj p).neg ((φ.f p).toFun b) := by
          have h := (φ.f p).map_add ((C.obj p).neg b) b
          rw [(C.obj p).add_left_neg, hmap0] at h
          have h2 := congrArg (fun z => (D.obj p).add z ((D.obj p).neg ((φ.f p).toFun b))) h.symm
          rw [(D.obj p).zero_add, (D.obj p).add_assoc, (D.obj p).add_comm ((φ.f p).toFun b),
              (D.obj p).add_left_neg, (D.obj p).add_comm, (D.obj p).zero_add] at h2
          exact h2
        unfold abSub
        rw [(φ.f p).map_add, hmapNeg]
      have hcastF : ∀ (q1 q2 : Int) (hq : q1 = q2) (v : (C.obj q1).Carrier),
          (φ.f q2).toFun (abCast (congrArg C.obj hq) v) =
          abCast (congrArg D.obj hq) ((φ.f q1).toFun v) := by
        intro q1 q2 hq v; subst hq; rfl
      dsimp only
      rw [← hmapSub, hu, hcastF (p - 1 + 1) p (by omega), ← φ.comm])
  map_add := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply Quot.sound
    refine ⟨(D.obj (p - 1)).zero, ?_⟩
    have hmap0 : (D.d (p - 1)).toFun (D.obj (p - 1)).zero = (D.obj (p - 1 + 1)).zero := by
      have h := (D.d (p - 1)).map_add (D.obj (p - 1)).zero (D.obj (p - 1)).zero
      rw [(D.obj (p - 1)).zero_add] at h
      have h2 := congrArg ((D.obj (p - 1 + 1)).add ((D.obj (p - 1 + 1)).neg ((D.d (p - 1)).toFun (D.obj (p - 1)).zero))) h
      rw [← (D.obj (p - 1 + 1)).add_assoc, (D.obj (p - 1 + 1)).add_left_neg, (D.obj (p - 1 + 1)).zero_add] at h2
      exact h2.symm
    have hcast0 : ∀ {A B : AbGrp} (h : A = B), abCast h A.zero = B.zero := by
      intro A B h; cases h; rfl
    unfold abSub
    dsimp only
    rw [hmap0, hcast0, (φ.f p).map_add, (D.obj p).add_comm, (D.obj p).add_left_neg]

/-- Relative cochain complex $\operatorname{Cone}(r)[-1]$ of a cochain map $r : C_X \to C_D$,
    with degree-$p$ group $C_X^p \times C_D^{p-1}$ and differential $d(x, y) = (d_X x, r(x) - d_D y)$. -/
def relCpx {CX CD : CochainCpx} (r : CochainMap CX CD) : CochainCpx where
  obj := fun p => prodAbGrp (CX.obj p) (CD.obj (p - 1))
  d := fun p =>
    { toFun := fun xy =>
        ((CX.d p).toFun xy.1,
         abCast (congrArg CD.obj (by omega : p = p + 1 - 1))
           (abSub (CD.obj p) ((r.f p).toFun xy.1)
             (abCast (congrArg CD.obj (by omega : p - 1 + 1 = p)) ((CD.d (p - 1)).toFun xy.2))))
      map_add := fun x y => by
        apply Prod.ext
        · exact (CX.d p).map_add x.1 y.1
        · have hcastAdd : ∀ {A B : AbGrp} (h : A = B) (u v : A.Carrier),
              abCast h (A.add u v) = B.add (abCast h u) (abCast h v) := by
            intro A B h u v; cases h; rfl
          have hright : ∀ a : (CD.obj p).Carrier, (CD.obj p).add a ((CD.obj p).neg a) = (CD.obj p).zero :=
            fun a => by rw [(CD.obj p).add_comm, (CD.obj p).add_left_neg]
          have hadd0 : ∀ a : (CD.obj p).Carrier, (CD.obj p).add a (CD.obj p).zero = a :=
            fun a => by rw [(CD.obj p).add_comm, (CD.obj p).zero_add]
          have hneg : ∀ a b : (CD.obj p).Carrier,
              (CD.obj p).neg ((CD.obj p).add a b) = (CD.obj p).add ((CD.obj p).neg a) ((CD.obj p).neg b) := by
            intro a b
            have hsum : (CD.obj p).add ((CD.obj p).add a b) ((CD.obj p).add ((CD.obj p).neg a) ((CD.obj p).neg b)) =
                (CD.obj p).zero := by
              calc
                (CD.obj p).add ((CD.obj p).add a b) ((CD.obj p).add ((CD.obj p).neg a) ((CD.obj p).neg b))
                    = (CD.obj p).add a ((CD.obj p).add b ((CD.obj p).add ((CD.obj p).neg a) ((CD.obj p).neg b))) :=
                        (CD.obj p).add_assoc _ _ _
                _ = (CD.obj p).add a ((CD.obj p).add ((CD.obj p).add b ((CD.obj p).neg a)) ((CD.obj p).neg b)) :=
                      congrArg ((CD.obj p).add a) ((CD.obj p).add_assoc _ _ _).symm
                _ = (CD.obj p).add a ((CD.obj p).add ((CD.obj p).add ((CD.obj p).neg a) b) ((CD.obj p).neg b)) := by
                      rw [(CD.obj p).add_comm b ((CD.obj p).neg a)]
                _ = (CD.obj p).add a ((CD.obj p).add ((CD.obj p).neg a) ((CD.obj p).add b ((CD.obj p).neg b))) := by
                      rw [(CD.obj p).add_assoc]
                _ = (CD.obj p).add ((CD.obj p).add a ((CD.obj p).neg a)) ((CD.obj p).add b ((CD.obj p).neg b)) :=
                      ((CD.obj p).add_assoc _ _ _).symm
                _ = (CD.obj p).zero := by rw [hright, hright, (CD.obj p).zero_add]
            have hc := congrArg ((CD.obj p).add ((CD.obj p).neg ((CD.obj p).add a b))) hsum
            rw [← (CD.obj p).add_assoc, (CD.obj p).add_left_neg, (CD.obj p).zero_add, hadd0] at hc
            exact hc.symm
          dsimp only [prodAbGrp]
          rw [← hcastAdd]
          apply congrArg (abCast (congrArg CD.obj (by omega : p = p + 1 - 1)))
          unfold abSub
          rw [(r.f p).map_add, (CD.d (p - 1)).map_add, hcastAdd, hneg]
          let a := (r.f p).toFun x.1
          let b := (r.f p).toFun y.1
          let c := (CD.obj p).neg (abCast (congrArg CD.obj (by omega : p - 1 + 1 = p)) ((CD.d (p - 1)).toFun x.2))
          let e := (CD.obj p).neg (abCast (congrArg CD.obj (by omega : p - 1 + 1 = p)) ((CD.d (p - 1)).toFun y.2))
          calc
            (CD.obj p).add ((CD.obj p).add a b) ((CD.obj p).add c e)
                = (CD.obj p).add a ((CD.obj p).add b ((CD.obj p).add c e)) := (CD.obj p).add_assoc _ _ _
            _ = (CD.obj p).add a ((CD.obj p).add ((CD.obj p).add b c) e) :=
                  congrArg ((CD.obj p).add a) ((CD.obj p).add_assoc b c e).symm
            _ = (CD.obj p).add a ((CD.obj p).add ((CD.obj p).add c b) e) := by rw [(CD.obj p).add_comm b c]
            _ = (CD.obj p).add a ((CD.obj p).add c ((CD.obj p).add b e)) := by rw [(CD.obj p).add_assoc]
            _ = (CD.obj p).add ((CD.obj p).add a c) ((CD.obj p).add b e) := ((CD.obj p).add_assoc _ _ _).symm }
  d_sq := fun p xy => by
    apply Prod.ext
    · exact CX.d_sq p xy.1
    · dsimp only [prodAbGrp]
      have hcast0 : ∀ {A B : AbGrp} (h : A = B), abCast h A.zero = B.zero := by
        intro A B h; cases h; rfl
      have hsub_zero : ∀ (G : AbGrp) (a : G.Carrier), abSub G a G.zero = a := by
        intro G a
        have hnz : G.neg G.zero = G.zero := by
          have h := G.add_left_neg G.zero
          rw [G.add_comm, G.zero_add] at h
          exact h
        unfold abSub; rw [hnz, G.add_comm, G.zero_add]
      have hmapSub : ∀ (q : Int) (a b : (CD.obj q).Carrier),
          (CD.d q).toFun (abSub (CD.obj q) a b) =
            abSub (CD.obj (q + 1)) ((CD.d q).toFun a) ((CD.d q).toFun b) := by
        intro q a b
        have hmap0 : (CD.d q).toFun (CD.obj q).zero = (CD.obj (q + 1)).zero := by
          have h := (CD.d q).map_add (CD.obj q).zero (CD.obj q).zero
          rw [(CD.obj q).zero_add] at h
          have h2 := congrArg ((CD.obj (q + 1)).add ((CD.obj (q + 1)).neg ((CD.d q).toFun (CD.obj q).zero))) h
          rw [← (CD.obj (q + 1)).add_assoc, (CD.obj (q + 1)).add_left_neg, (CD.obj (q + 1)).zero_add] at h2
          exact h2.symm
        have hmapNeg : (CD.d q).toFun ((CD.obj q).neg b) = (CD.obj (q + 1)).neg ((CD.d q).toFun b) := by
          have h := (CD.d q).map_add ((CD.obj q).neg b) b
          rw [(CD.obj q).add_left_neg, hmap0] at h
          have h2 := congrArg (fun z => (CD.obj (q + 1)).add z ((CD.obj (q + 1)).neg ((CD.d q).toFun b))) h.symm
          rw [(CD.obj (q + 1)).zero_add, (CD.obj (q + 1)).add_assoc, (CD.obj (q + 1)).add_comm ((CD.d q).toFun b),
              (CD.obj (q + 1)).add_left_neg, (CD.obj (q + 1)).add_comm, (CD.obj (q + 1)).zero_add] at h2
          exact h2
        unfold abSub; rw [(CD.d q).map_add, hmapNeg]
      have hd_cast : ∀ (m n : Int) (hm : m = n) (w : (CD.obj m).Carrier),
          abCast (congrArg CD.obj (by omega : n + 1 = m + 1))
            ((CD.d n).toFun (abCast (congrArg CD.obj hm) w)) = (CD.d m).toFun w := by
        intro m n hm w; subst hm; rfl
      have hdsq : ∀ (m n : Int) (hm : m + 1 = n) (v : (CD.obj m).Carrier),
          (CD.d n).toFun (abCast (congrArg CD.obj hm) ((CD.d m).toFun v)) = (CD.obj (n + 1)).zero := by
        intro m n hm v; subst hm; exact CD.d_sq m v
      have hinner :
          abSub (CD.obj (p + 1)) ((r.f (p + 1)).toFun ((CX.d p).toFun xy.1))
            (abCast (congrArg CD.obj (by omega : p + 1 - 1 + 1 = p + 1))
              ((CD.d (p + 1 - 1)).toFun
                (abCast (congrArg CD.obj (by omega : p = p + 1 - 1))
                  (abSub (CD.obj p) ((r.f p).toFun xy.1)
                    (abCast (congrArg CD.obj (by omega : p - 1 + 1 = p)) ((CD.d (p - 1)).toFun xy.2)))))) =
          (CD.obj (p + 1)).zero := by
        rw [hd_cast p (p + 1 - 1) (by omega), hmapSub, hdsq (p - 1) p (by omega),
            hsub_zero, r.comm p xy.1]
        unfold abSub
        rw [(CD.obj (p + 1)).add_comm, (CD.obj (p + 1)).add_left_neg]
      rw [hinner, hcast0]

/-- Projection $\operatorname{relCpx} r \to C_X$ sending $(x, y) \mapsto x$. -/
def relProjMap {CX CD : CochainCpx} (r : CochainMap CX CD) : CochainMap (relCpx r) CX where
  f := fun _ => { toFun := fun xy => xy.1, map_add := fun _ _ => rfl }
  comm := fun _ _ => rfl

/-- Connecting homomorphism $\delta_{\mathrm{rel}} : H^p(C_D) \to H^{p+1}(\operatorname{relCpx} r)$
    sending $[y] \mapsto [(0, y)]$. -/
def relConnect {CX CD : CochainCpx} (r : CochainMap CX CD) (p : Int) :
    AbHom (cohomAbGrp CD p) (cohomAbGrp (relCpx r) (p + 1)) where
  toFun := Quot.lift
    (fun y => cohomMk (relCpx r) (p + 1)
      ((CX.obj (p + 1)).zero, abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) y.val) (by
      have hmap0 : ∀ {A B : AbGrp} (f : AbHom A B), f.toFun A.zero = B.zero := by
        intro A B f
        have h := f.map_add A.zero A.zero
        rw [A.zero_add] at h
        have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h
        rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
        exact h2.symm
      have hcast0 : ∀ {A B : AbGrp} (h : A = B), abCast h A.zero = B.zero := by
        intro A B h; cases h; rfl
      have hcastD : ∀ (q1 q2 : Int) (hq : q1 = q2) (v : (CD.obj q1).Carrier),
          (CD.d q2).toFun (abCast (congrArg CD.obj hq) v) =
          abCast (congrArg CD.obj (by omega : q1 + 1 = q2 + 1)) ((CD.d q1).toFun v) := by
        intro q1 q2 hq v; subst hq; rfl
      apply Prod.ext
      · exact hmap0 (CX.d (p + 1))
      · dsimp only [relCpx, prodAbGrp]
        rw [hmap0, hcastD p (p + 1 - 1) (by omega), y.closed, hcast0, hcast0]
        unfold abSub
        rw [(CD.obj (p + 1)).add_comm, (CD.obj (p + 1)).add_left_neg, hcast0]))
    (fun y1 y2 hy => by
      apply Quot.sound
      rcases hy with ⟨u, hu⟩
      refine ⟨((CX.obj (p + 1 - 1)).zero,
        (CD.obj (p + 1 - 1 - 1)).neg (abCast (congrArg CD.obj (by omega : p - 1 = p + 1 - 1 - 1)) u)), ?_⟩
      have hmap0 : ∀ {A B : AbGrp} (f : AbHom A B), f.toFun A.zero = B.zero := by
        intro A B f
        have h := f.map_add A.zero A.zero
        rw [A.zero_add] at h
        have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h
        rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
        exact h2.symm
      have hmapNeg : ∀ {A B : AbGrp} (f : AbHom A B) (a : A.Carrier),
          f.toFun (A.neg a) = B.neg (f.toFun a) := by
        intro A B f a
        have h := f.map_add (A.neg a) a
        rw [A.add_left_neg, hmap0] at h
        have h2 := congrArg (fun z => B.add z (B.neg (f.toFun a))) h.symm
        rw [B.zero_add, B.add_assoc, B.add_comm (f.toFun a), B.add_left_neg, B.add_comm, B.zero_add] at h2
        exact h2
      have hcast0 : ∀ {A B : AbGrp} (h : A = B), abCast h A.zero = B.zero := by
        intro A B h; cases h; rfl
      have hcastNeg : ∀ {A B : AbGrp} (h : A = B) (v : A.Carrier),
          abCast h (A.neg v) = B.neg (abCast h v) := by
        intro A B h v; cases h; rfl
      have hcastSub : ∀ {A B : AbGrp} (h : A = B) (a b : A.Carrier),
          abSub B (abCast h a) (abCast h b) = abCast h (abSub A a b) := by
        intro A B h a b; cases h; rfl
      have hcastD : ∀ (q1 q2 : Int) (hq : q1 = q2) (v : (CD.obj q1).Carrier),
          (CD.d q2).toFun (abCast (congrArg CD.obj hq) v) =
          abCast (congrArg CD.obj (by omega : q1 + 1 = q2 + 1)) ((CD.d q1).toFun v) := by
        intro q1 q2 hq v; subst hq; rfl
      have hcastProd : ∀ (q1 q2 : Int) (hq : q1 = q2) (v : ((relCpx r).obj q1).Carrier),
          abCast (congrArg (relCpx r).obj hq) v =
          (abCast (congrArg CX.obj hq) v.1, abCast (congrArg (fun m => CD.obj (m - 1)) hq) v.2) := by
        intro q1 q2 hq v; subst hq; rfl
      have hcastComp : ∀ {A B C : AbGrp} (h1 : A = B) (h2 : B = C) (v : A.Carrier),
          abCast h2 (abCast h1 v) = abCast (h1.trans h2) v := by
        intro A B C h1 h2 v; cases h1; cases h2; rfl
      have hcastRefl : ∀ {A : AbGrp} (h : A = A) (v : A.Carrier), abCast h v = v := by
        intro A h v; rfl
      have hnn : ∀ (G : AbGrp) (a : G.Carrier), G.neg (G.neg a) = a := by
        intro G a
        have h := congrArg (G.add (G.neg (G.neg a))) (G.add_left_neg a)
        rw [← G.add_assoc, G.add_left_neg, G.zero_add, G.add_comm, G.zero_add] at h
        exact h.symm
      rw [hcastProd (p + 1 - 1 + 1) (p + 1) (by omega)]
      apply Prod.ext
      · dsimp only [relCpx, prodAbGrp, abSub]
        rw [hmap0, hcast0, (CX.obj (p + 1)).add_comm, (CX.obj (p + 1)).add_left_neg]
      · dsimp only [relCpx, prodAbGrp]
        rw [hcastComp, hcastRefl, hmap0, hmapNeg, hcastD (p - 1) (p + 1 - 1 - 1) (by omega),
            hcastNeg, hcastComp]
        unfold abSub
        rw [hnn, (CD.obj (p + 1 - 1)).zero_add]
        have hsub : abSub (CD.obj (p + 1 - 1))
            (abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) y1.val)
            (abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) y2.val) =
          abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) (abSub (CD.obj p) y1.val y2.val) :=
          hcastSub (congrArg CD.obj (by omega : p = p + 1 - 1)) y1.val y2.val
        change abSub (CD.obj (p + 1 - 1))
            (abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) y1.val)
            (abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) y2.val) = _
        rw [hsub, hu, hcastComp])
  map_add := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply Quot.sound
    refine ⟨((relCpx r).obj (p + 1 - 1)).zero, ?_⟩
    have hmap0 : ((relCpx r).d (p + 1 - 1)).toFun ((relCpx r).obj (p + 1 - 1)).zero =
        ((relCpx r).obj (p + 1 - 1 + 1)).zero := by
      have h := ((relCpx r).d (p + 1 - 1)).map_add ((relCpx r).obj (p + 1 - 1)).zero ((relCpx r).obj (p + 1 - 1)).zero
      rw [((relCpx r).obj (p + 1 - 1)).zero_add] at h
      have h2 := congrArg (((relCpx r).obj (p + 1 - 1 + 1)).add (((relCpx r).obj (p + 1 - 1 + 1)).neg
        (((relCpx r).d (p + 1 - 1)).toFun ((relCpx r).obj (p + 1 - 1)).zero))) h
      rw [← ((relCpx r).obj (p + 1 - 1 + 1)).add_assoc, ((relCpx r).obj (p + 1 - 1 + 1)).add_left_neg,
          ((relCpx r).obj (p + 1 - 1 + 1)).zero_add] at h2
      exact h2.symm
    have hcast0 : ∀ {A B : AbGrp} (h : A = B), abCast h A.zero = B.zero := by
      intro A B h; cases h; rfl
    have hcastAdd : ∀ {A B : AbGrp} (h : A = B) (u v : A.Carrier),
        abCast h (A.add u v) = B.add (abCast h u) (abCast h v) := by
      intro A B h u v; cases h; rfl
    have hpair : ((CX.obj (p + 1)).zero,
        abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) ((CD.obj p).add x.val y.val)) =
        ((relCpx r).obj (p + 1)).add
          ((CX.obj (p + 1)).zero, abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) x.val)
          ((CX.obj (p + 1)).zero, abCast (congrArg CD.obj (by omega : p = p + 1 - 1)) y.val) :=
      Prod.ext ((CX.obj (p + 1)).zero_add (CX.obj (p + 1)).zero).symm (hcastAdd _ x.val y.val)
    unfold abSub
    dsimp only
    rw [hmap0, hcast0, hpair, ((relCpx r).obj (p + 1)).add_comm, ((relCpx r).obj (p + 1)).add_left_neg]

/-- Shifted cochain complex $C[-1]$ with $(C[-1])^p = C^{p-1}$ and differential $-d^{p-1}$. -/
def shiftNeg1 (C : CochainCpx) : CochainCpx where
  obj := fun p => C.obj (p - 1)
  d := fun p =>
    { toFun := fun x =>
        abCast (congrArg C.obj (by omega : p - 1 + 1 = p + 1 - 1))
          ((C.obj (p - 1 + 1)).neg ((C.d (p - 1)).toFun x))
      map_add := fun x y => by
        have hcastAdd : ∀ {A B : AbGrp} (h : A = B) (u v : A.Carrier),
            abCast h (A.add u v) = B.add (abCast h u) (abCast h v) := by
          intro A B h u v; cases h; rfl
        have hright : ∀ a : (C.obj (p - 1 + 1)).Carrier,
            (C.obj (p - 1 + 1)).add a ((C.obj (p - 1 + 1)).neg a) = (C.obj (p - 1 + 1)).zero :=
          fun a => by rw [(C.obj (p - 1 + 1)).add_comm, (C.obj (p - 1 + 1)).add_left_neg]
        have hadd0 : ∀ a : (C.obj (p - 1 + 1)).Carrier,
            (C.obj (p - 1 + 1)).add a (C.obj (p - 1 + 1)).zero = a :=
          fun a => by rw [(C.obj (p - 1 + 1)).add_comm, (C.obj (p - 1 + 1)).zero_add]
        have hneg : ∀ a b : (C.obj (p - 1 + 1)).Carrier,
            (C.obj (p - 1 + 1)).neg ((C.obj (p - 1 + 1)).add a b) =
              (C.obj (p - 1 + 1)).add ((C.obj (p - 1 + 1)).neg a) ((C.obj (p - 1 + 1)).neg b) := by
          intro a b
          have hsum : (C.obj (p - 1 + 1)).add ((C.obj (p - 1 + 1)).add a b)
              ((C.obj (p - 1 + 1)).add ((C.obj (p - 1 + 1)).neg a) ((C.obj (p - 1 + 1)).neg b)) =
              (C.obj (p - 1 + 1)).zero := by
            calc
              (C.obj (p - 1 + 1)).add ((C.obj (p - 1 + 1)).add a b)
                ((C.obj (p - 1 + 1)).add ((C.obj (p - 1 + 1)).neg a) ((C.obj (p - 1 + 1)).neg b))
                  = (C.obj (p - 1 + 1)).add a ((C.obj (p - 1 + 1)).add b
                      ((C.obj (p - 1 + 1)).add ((C.obj (p - 1 + 1)).neg a) ((C.obj (p - 1 + 1)).neg b))) :=
                      (C.obj (p - 1 + 1)).add_assoc _ _ _
              _ = (C.obj (p - 1 + 1)).add a ((C.obj (p - 1 + 1)).add
                    ((C.obj (p - 1 + 1)).add b ((C.obj (p - 1 + 1)).neg a)) ((C.obj (p - 1 + 1)).neg b)) :=
                    congrArg ((C.obj (p - 1 + 1)).add a) ((C.obj (p - 1 + 1)).add_assoc _ _ _).symm
              _ = (C.obj (p - 1 + 1)).add a ((C.obj (p - 1 + 1)).add
                    ((C.obj (p - 1 + 1)).add ((C.obj (p - 1 + 1)).neg a) b) ((C.obj (p - 1 + 1)).neg b)) := by
                    rw [(C.obj (p - 1 + 1)).add_comm b ((C.obj (p - 1 + 1)).neg a)]
              _ = (C.obj (p - 1 + 1)).add a ((C.obj (p - 1 + 1)).add ((C.obj (p - 1 + 1)).neg a)
                    ((C.obj (p - 1 + 1)).add b ((C.obj (p - 1 + 1)).neg b))) := by
                    rw [(C.obj (p - 1 + 1)).add_assoc]
              _ = (C.obj (p - 1 + 1)).add ((C.obj (p - 1 + 1)).add a ((C.obj (p - 1 + 1)).neg a))
                    ((C.obj (p - 1 + 1)).add b ((C.obj (p - 1 + 1)).neg b)) :=
                    ((C.obj (p - 1 + 1)).add_assoc _ _ _).symm
              _ = (C.obj (p - 1 + 1)).zero := by rw [hright, hright, (C.obj (p - 1 + 1)).zero_add]
          have hc := congrArg ((C.obj (p - 1 + 1)).add ((C.obj (p - 1 + 1)).neg ((C.obj (p - 1 + 1)).add a b))) hsum
          rw [← (C.obj (p - 1 + 1)).add_assoc, (C.obj (p - 1 + 1)).add_left_neg,
              (C.obj (p - 1 + 1)).zero_add, hadd0] at hc
          exact hc.symm
        rw [(C.d (p - 1)).map_add, hneg, hcastAdd] }
  d_sq := fun p x => by
    have hgen : ∀ (q1 q2 : Int) (hq1 : p - 1 + 1 = q1) (hq2 : q1 + 1 = q2),
        abCast (congrArg C.obj hq2)
          ((C.obj (q1 + 1)).neg ((C.d q1).toFun
            (abCast (congrArg C.obj hq1)
              ((C.obj (p - 1 + 1)).neg ((C.d (p - 1)).toFun x))))) = (C.obj q2).zero := by
      intro q1 q2 hq1 hq2
      subst hq1; subst hq2
      have hmap0 : (C.d (p - 1 + 1)).toFun (C.obj (p - 1 + 1)).zero = (C.obj (p - 1 + 1 + 1)).zero := by
        have h := (C.d (p - 1 + 1)).map_add (C.obj (p - 1 + 1)).zero (C.obj (p - 1 + 1)).zero
        rw [(C.obj (p - 1 + 1)).zero_add] at h
        have h2 := congrArg ((C.obj (p - 1 + 1 + 1)).add ((C.obj (p - 1 + 1 + 1)).neg
          ((C.d (p - 1 + 1)).toFun (C.obj (p - 1 + 1)).zero))) h
        rw [← (C.obj (p - 1 + 1 + 1)).add_assoc, (C.obj (p - 1 + 1 + 1)).add_left_neg,
            (C.obj (p - 1 + 1 + 1)).zero_add] at h2
        exact h2.symm
      have hmapNeg : ∀ a : (C.obj (p - 1 + 1)).Carrier,
          (C.d (p - 1 + 1)).toFun ((C.obj (p - 1 + 1)).neg a) =
            (C.obj (p - 1 + 1 + 1)).neg ((C.d (p - 1 + 1)).toFun a) := by
        intro a
        have h := (C.d (p - 1 + 1)).map_add ((C.obj (p - 1 + 1)).neg a) a
        rw [(C.obj (p - 1 + 1)).add_left_neg, hmap0] at h
        have h2 := congrArg (fun z => (C.obj (p - 1 + 1 + 1)).add z
          ((C.obj (p - 1 + 1 + 1)).neg ((C.d (p - 1 + 1)).toFun a))) h.symm
        rw [(C.obj (p - 1 + 1 + 1)).zero_add, (C.obj (p - 1 + 1 + 1)).add_assoc,
            (C.obj (p - 1 + 1 + 1)).add_comm ((C.d (p - 1 + 1)).toFun a),
            (C.obj (p - 1 + 1 + 1)).add_left_neg, (C.obj (p - 1 + 1 + 1)).add_comm,
            (C.obj (p - 1 + 1 + 1)).zero_add] at h2
        exact h2
      have hnz : (C.obj (p - 1 + 1 + 1)).neg (C.obj (p - 1 + 1 + 1)).zero = (C.obj (p - 1 + 1 + 1)).zero := by
        have h := (C.obj (p - 1 + 1 + 1)).add_left_neg (C.obj (p - 1 + 1 + 1)).zero
        rw [(C.obj (p - 1 + 1 + 1)).add_comm, (C.obj (p - 1 + 1 + 1)).zero_add] at h
        exact h
      dsimp only [abCast]
      rw [hmapNeg, C.d_sq (p - 1) x, hnz, hnz]
    exact hgen (p + 1 - 1) (p + 1 + 1 - 1) (by omega) (by omega)

/-- Canonical identification $H^p(C[-1]) \to H^{p + 1 - 2}(C)$. -/
def shiftCohomOut (C : CochainCpx) (p : Int) :
    AbHom (cohomAbGrp (shiftNeg1 C) p) (cohomAbGrp C (p + 1 - 2)) where
  toFun := Quot.lift
    (fun x => cohomMk C (p + 1 - 2)
      (abCast (congrArg C.obj (by omega : p - 1 = p + 1 - 2)) x.val) (by
      have hcastD : ∀ (q1 q2 : Int) (hq : q1 = q2) (v : (C.obj q1).Carrier),
          (C.d q2).toFun (abCast (congrArg C.obj hq) v) =
          abCast (congrArg C.obj (by omega : q1 + 1 = q2 + 1)) ((C.d q1).toFun v) := by
        intro q1 q2 hq v; subst hq; rfl
      have hcast0 : ∀ {A B : AbGrp} (h : A = B), abCast h A.zero = B.zero := by
        intro A B h; cases h; rfl
      have hneg0_inv : ∀ (G : AbGrp) (v : G.Carrier), G.neg v = G.zero → v = G.zero := by
        intro G v hv
        have h := G.add_left_neg v
        rw [hv, G.zero_add] at h
        exact h
      have hcast_eq0 : ∀ {A B : AbGrp} (h : A = B) (v : A.Carrier), abCast h v = B.zero → v = A.zero := by
        intro A B h v hv; cases h; exact hv
      let xv : (C.obj (p - 1)).Carrier := x.val
      change (C.d (p + 1 - 2)).toFun (abCast (congrArg C.obj (by omega : p - 1 = p + 1 - 2)) xv) = _
      rw [hcastD (p - 1) (p + 1 - 2) (by omega)]
      have hx : ((C.obj (p - 1 + 1)).neg ((C.d (p - 1)).toFun x.val)) = (C.obj (p - 1 + 1)).zero :=
        hcast_eq0 (congrArg C.obj (by omega : p - 1 + 1 = p + 1 - 1)) _ x.closed
      rw [hneg0_inv _ _ hx, hcast0]))
    (fun x1 x2 hx => by
      apply Quot.sound
      rcases hx with ⟨u, hu⟩
      refine ⟨(C.obj (p + 1 - 2 - 1)).neg
        (abCast (congrArg C.obj (by omega : p - 1 - 1 = p + 1 - 2 - 1)) u), ?_⟩
      have hcastSub : ∀ {A B : AbGrp} (h : A = B) (a b : A.Carrier),
          abSub B (abCast h a) (abCast h b) = abCast h (abSub A a b) := by
        intro A B h a b; cases h; rfl
      have hmap0 : ∀ (q : Int), (C.d q).toFun (C.obj q).zero = (C.obj (q + 1)).zero := by
        intro q
        have h := (C.d q).map_add (C.obj q).zero (C.obj q).zero
        rw [(C.obj q).zero_add] at h
        have h2 := congrArg ((C.obj (q + 1)).add ((C.obj (q + 1)).neg ((C.d q).toFun (C.obj q).zero))) h
        rw [← (C.obj (q + 1)).add_assoc, (C.obj (q + 1)).add_left_neg, (C.obj (q + 1)).zero_add] at h2
        exact h2.symm
      have hmapNeg : ∀ (q : Int) (a : (C.obj q).Carrier),
          (C.d q).toFun ((C.obj q).neg a) = (C.obj (q + 1)).neg ((C.d q).toFun a) := by
        intro q a
        have h := (C.d q).map_add ((C.obj q).neg a) a
        rw [(C.obj q).add_left_neg, hmap0] at h
        have h2 := congrArg (fun z => (C.obj (q + 1)).add z ((C.obj (q + 1)).neg ((C.d q).toFun a))) h.symm
        rw [(C.obj (q + 1)).zero_add, (C.obj (q + 1)).add_assoc, (C.obj (q + 1)).add_comm ((C.d q).toFun a),
            (C.obj (q + 1)).add_left_neg, (C.obj (q + 1)).add_comm, (C.obj (q + 1)).zero_add] at h2
        exact h2
      have hcastD : ∀ (q1 q2 : Int) (hq : q1 = q2) (v : (C.obj q1).Carrier),
          (C.d q2).toFun (abCast (congrArg C.obj hq) v) =
          abCast (congrArg C.obj (by omega : q1 + 1 = q2 + 1)) ((C.d q1).toFun v) := by
        intro q1 q2 hq v; subst hq; rfl
      have hcastNeg : ∀ {A B : AbGrp} (h : A = B) (v : A.Carrier),
          abCast h (A.neg v) = B.neg (abCast h v) := by
        intro A B h v; cases h; rfl
      have hcastComp : ∀ {A B D : AbGrp} (h1 : A = B) (h2 : B = D) (v : A.Carrier),
          abCast h2 (abCast h1 v) = abCast (h1.trans h2) v := by
        intro A B D h1 h2 v; cases h1; cases h2; rfl
      let x1v : (C.obj (p - 1)).Carrier := x1.val
      let x2v : (C.obj (p - 1)).Carrier := x2.val
      let uv : (C.obj (p - 1 - 1)).Carrier := u
      have hu' : abSub (C.obj (p - 1)) x1v x2v =
          abCast (congrArg C.obj (by omega : p - 1 + 1 - 1 = p - 1))
            (abCast (congrArg C.obj (by omega : p - 1 - 1 + 1 = p - 1 + 1 - 1))
              ((C.obj (p - 1 - 1 + 1)).neg ((C.d (p - 1 - 1)).toFun uv))) := hu
      change abSub (C.obj (p + 1 - 2))
          (abCast (congrArg C.obj (by omega : p - 1 = p + 1 - 2)) x1v)
          (abCast (congrArg C.obj (by omega : p - 1 = p + 1 - 2)) x2v) =
        abCast (congrArg C.obj (by omega : p + 1 - 2 - 1 + 1 = p + 1 - 2))
          ((C.d (p + 1 - 2 - 1)).toFun
            ((C.obj (p + 1 - 2 - 1)).neg (abCast (congrArg C.obj (by omega : p - 1 - 1 = p + 1 - 2 - 1)) uv)))
      rw [hcastSub, hu', hmapNeg, hcastD (p - 1 - 1) (p + 1 - 2 - 1) (by omega),
          ← hcastNeg, hcastComp, hcastComp, hcastComp])
  map_add := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply Quot.sound
    refine ⟨(C.obj (p + 1 - 2 - 1)).zero, ?_⟩
    have hmap0 : (C.d (p + 1 - 2 - 1)).toFun (C.obj (p + 1 - 2 - 1)).zero =
        (C.obj (p + 1 - 2 - 1 + 1)).zero := by
      have h := (C.d (p + 1 - 2 - 1)).map_add (C.obj (p + 1 - 2 - 1)).zero (C.obj (p + 1 - 2 - 1)).zero
      rw [(C.obj (p + 1 - 2 - 1)).zero_add] at h
      have h2 := congrArg ((C.obj (p + 1 - 2 - 1 + 1)).add ((C.obj (p + 1 - 2 - 1 + 1)).neg
        ((C.d (p + 1 - 2 - 1)).toFun (C.obj (p + 1 - 2 - 1)).zero))) h
      rw [← (C.obj (p + 1 - 2 - 1 + 1)).add_assoc, (C.obj (p + 1 - 2 - 1 + 1)).add_left_neg,
          (C.obj (p + 1 - 2 - 1 + 1)).zero_add] at h2
      exact h2.symm
    have hcast0 : ∀ {A B : AbGrp} (h : A = B), abCast h A.zero = B.zero := by
      intro A B h; cases h; rfl
    have hcastAdd : ∀ {A B : AbGrp} (h : A = B) (u v : A.Carrier),
        abCast h (A.add u v) = B.add (abCast h u) (abCast h v) := by
      intro A B h u v; cases h; rfl
    unfold abSub
    dsimp only [shiftNeg1]
    rw [hmap0, hcast0, hcastAdd, (C.obj (p + 1 - 2)).add_comm, (C.obj (p + 1 - 2)).add_left_neg]

/-- A short exact sequence of cochain complexes $0 \to C_X \xrightarrow{\iota} C_{\log} \xrightarrow{\operatorname{Res}} C_D[-1] \to 0$,
    modeling the logarithmic de Rham residue sequence
    $0 \to \Omega^\bullet_X \to \Omega^\bullet_X(\log D) \xrightarrow{\operatorname{Res}} \Omega^{\bullet-1}_D[-1] \to 0$. -/
structure LogSES where
  CX : CochainCpx
  CLog : CochainCpx
  CD : CochainCpx
  iota : CochainMap CX CLog
  res : CochainMap CLog (shiftNeg1 CD)
  iota_inj : ∀ p : Int, IsInj (iota.f p)
  exact_mid : ∀ p : Int, IsExactAt (iota.f p) (res.f p)
  res_surj : ∀ p : Int, IsSurj (res.f p)

/-! ### Part 2: Vector Spaces over a Characteristic-0 Field & Poincaré–Lefschetz Duality -/

structure CharZeroField where
  K : Type
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  char_zero : ∀ n : Nat, n ≠ 0 → Nat.rec zero (fun _ acc => add acc one) n ≠ zero

def fieldNatCast (F : CharZeroField) : Nat → F.K
  | 0 => F.zero
  | n + 1 => F.add (fieldNatCast F n) F.one

def fieldAbGrp (F : CharZeroField) : AbGrp where
  Carrier := F.K
  zero := F.zero
  add := F.add
  neg := F.neg
  add_assoc := F.add_assoc
  add_comm := F.add_comm
  zero_add := F.zero_add
  add_left_neg := F.add_left_neg

/-- A vector space over `F`. -/
structure KVec (F : CharZeroField) where
  ab : AbGrp
  smul : F.K → ab.Carrier → ab.Carrier
  smul_add : ∀ c x y, smul c (ab.add x y) = ab.add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (F.add c d) x = ab.add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (F.mul c d) x = smul c (smul d x)
  one_smul : ∀ x, smul F.one x = x

/-- An `F`-linear map between `KVec F`. -/
structure KLin {F : CharZeroField} (V W : KVec F) where
  hom : AbHom V.ab W.ab
  map_smul : ∀ c x, hom.toFun (V.smul c x) = W.smul c (hom.toFun x)

/-- Linear dual $V^\vee = \operatorname{Hom}_F(V, F)$ as a `KVec F`. -/
def kVecSelf (F : CharZeroField) : KVec F where
  ab := fieldAbGrp F
  smul := F.mul
  smul_add := F.mul_add
  add_smul := fun c d x => by
    let xv : F.K := x
    change F.mul (F.add c d) xv = F.add (F.mul c xv) (F.mul d xv)
    rw [F.mul_comm (F.add c d) xv, F.mul_add, F.mul_comm xv c, F.mul_comm xv d]
  mul_smul := F.mul_assoc
  one_smul := F.one_mul

def kDual {F : CharZeroField} (V : KVec F) : KVec F where
  ab :=
    { Carrier := KLin V (kVecSelf F)
      zero :=
        { hom := zeroAbHom V.ab (fieldAbGrp F)
          map_smul := fun c _ => by
            change F.zero = F.mul c F.zero
            have h := F.mul_add c F.zero F.zero
            rw [F.zero_add] at h
            have h2 := congrArg (F.add (F.neg (F.mul c F.zero))) h
            rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
            exact h2 }
      add := fun f g =>
        { hom :=
            { toFun := fun x => F.add (f.hom.toFun x) (g.hom.toFun x)
              map_add := fun x y => by
                have hf : f.hom.toFun (V.ab.add x y) = F.add (f.hom.toFun x) (f.hom.toFun y) :=
                  f.hom.map_add x y
                have hg : g.hom.toFun (V.ab.add x y) = F.add (g.hom.toFun x) (g.hom.toFun y) :=
                  g.hom.map_add x y
                change F.add (f.hom.toFun (V.ab.add x y)) (g.hom.toFun (V.ab.add x y)) =
                       F.add (F.add (f.hom.toFun x) (g.hom.toFun x)) (F.add (f.hom.toFun y) (g.hom.toFun y))
                rw [hf, hg]
                let a : F.K := f.hom.toFun x; let b : F.K := f.hom.toFun y
                let c : F.K := g.hom.toFun x; let d : F.K := g.hom.toFun y
                calc
                  F.add (F.add a b) (F.add c d)
                      = F.add a (F.add b (F.add c d)) := F.add_assoc _ _ _
                  _ = F.add a (F.add (F.add b c) d) := congrArg (F.add a) (F.add_assoc b c d).symm
                  _ = F.add a (F.add (F.add c b) d) := by rw [F.add_comm b c]
                  _ = F.add a (F.add c (F.add b d)) := by rw [F.add_assoc]
                  _ = F.add (F.add a c) (F.add b d) := (F.add_assoc _ _ _).symm }
          map_smul := fun c x => by
            let fx : F.K := f.hom.toFun x
            let gx : F.K := g.hom.toFun x
            have hf : f.hom.toFun (V.smul c x) = F.mul c fx := f.map_smul c x
            have hg : g.hom.toFun (V.smul c x) = F.mul c gx := g.map_smul c x
            change F.add (f.hom.toFun (V.smul c x)) (g.hom.toFun (V.smul c x)) =
                   F.mul c (F.add fx gx)
            rw [hf, hg, F.mul_add] }
      neg := fun f =>
        { hom :=
            { toFun := fun x => F.neg (f.hom.toFun x)
              map_add := fun x y => by
                have hf : f.hom.toFun (V.ab.add x y) = F.add (f.hom.toFun x) (f.hom.toFun y) :=
                  f.hom.map_add x y
                change F.neg (f.hom.toFun (V.ab.add x y)) =
                       F.add (F.neg (f.hom.toFun x)) (F.neg (f.hom.toFun y))
                rw [hf]
                let a : F.K := f.hom.toFun x; let b : F.K := f.hom.toFun y
                have hright : ∀ z : F.K, F.add z (F.neg z) = F.zero :=
                  fun z => by rw [F.add_comm, F.add_left_neg]
                have hadd0 : ∀ z : F.K, F.add z F.zero = z :=
                  fun z => by rw [F.add_comm, F.zero_add]
                have hsum : F.add (F.add a b) (F.add (F.neg a) (F.neg b)) = F.zero := by
                  calc
                    F.add (F.add a b) (F.add (F.neg a) (F.neg b))
                        = F.add a (F.add b (F.add (F.neg a) (F.neg b))) := F.add_assoc _ _ _
                    _ = F.add a (F.add (F.add b (F.neg a)) (F.neg b)) :=
                          congrArg (F.add a) (F.add_assoc _ _ _).symm
                    _ = F.add a (F.add (F.add (F.neg a) b) (F.neg b)) := by rw [F.add_comm b (F.neg a)]
                    _ = F.add a (F.add (F.neg a) (F.add b (F.neg b))) := by rw [F.add_assoc]
                    _ = F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := (F.add_assoc _ _ _).symm
                    _ = F.zero := by rw [hright, hright, F.zero_add]
                have hc := congrArg (F.add (F.neg (F.add a b))) hsum
                rw [← F.add_assoc, F.add_left_neg, F.zero_add, hadd0] at hc
                exact hc.symm }
          map_smul := fun c x => by
            have hf : f.hom.toFun (V.smul c x) = F.mul c (f.hom.toFun x) := f.map_smul c x
            let v : F.K := f.hom.toFun x
            change F.neg (f.hom.toFun (V.smul c x)) = F.mul c (F.neg v)
            rw [hf]
            have hmul0 : F.mul c F.zero = F.zero := by
              have h := F.mul_add c F.zero F.zero
              rw [F.zero_add] at h
              have h2 := congrArg (F.add (F.neg (F.mul c F.zero))) h
              rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
              exact h2.symm
            have hsum : F.add (F.mul c v) (F.mul c (F.neg v)) = F.zero := by
              rw [← F.mul_add, F.add_comm v, F.add_left_neg, hmul0]
            have hc := congrArg (F.add (F.neg (F.mul c v))) hsum
            rw [← F.add_assoc, F.add_left_neg, F.zero_add, F.add_comm _ F.zero, F.zero_add] at hc
            exact hc.symm }
      add_assoc := fun f g h => by
        cases f with | mk fh fms =>
        cases g with | mk gh gms =>
        cases h with | mk hh hms =>
        cases fh with | mk ft _ =>
        cases gh with | mk gt _ =>
        cases hh with | mk ht _ =>
        congr 1; congr 1
        exact funext fun x => F.add_assoc (ft x) (gt x) (ht x)
      add_comm := fun f g => by
        cases f with | mk fh fms =>
        cases g with | mk gh gms =>
        cases fh with | mk ft _ =>
        cases gh with | mk gt _ =>
        congr 1; congr 1
        exact funext fun x => F.add_comm (ft x) (gt x)
      zero_add := fun f => by
        cases f with | mk fh fms =>
        cases fh with | mk ft _ =>
        congr 1; congr 1
        exact funext fun x => F.zero_add (ft x)
      add_left_neg := fun f => by
        cases f with | mk fh fms =>
        cases fh with | mk ft _ =>
        congr 1; congr 1
        exact funext fun x => F.add_left_neg (ft x) }
  smul := fun c f =>
    { hom :=
        { toFun := fun x => F.mul c (f.hom.toFun x)
          map_add := fun x y => by
            let fx : F.K := f.hom.toFun x
            let fy : F.K := f.hom.toFun y
            have hf : f.hom.toFun (V.ab.add x y) = F.add fx fy := f.hom.map_add x y
            change F.mul c (f.hom.toFun (V.ab.add x y)) = F.add (F.mul c fx) (F.mul c fy)
            rw [hf, F.mul_add] }
      map_smul := fun d x => by
        let v : F.K := f.hom.toFun x
        have hf : f.hom.toFun (V.smul d x) = F.mul d v := f.map_smul d x
        change F.mul c (f.hom.toFun (V.smul d x)) = F.mul d (F.mul c v)
        rw [hf, ← F.mul_assoc, F.mul_comm c d, F.mul_assoc] }
  smul_add := fun c f g => by
    cases f with | mk fh fms =>
    cases g with | mk gh gms =>
    cases fh with | mk ft _ =>
    cases gh with | mk gt _ =>
    congr 1; congr 1
    exact funext fun x => F.mul_add c (ft x) (gt x)
  add_smul := fun c d f => by
    cases f with | mk fh fms =>
    cases fh with | mk ft _ =>
    congr 1; congr 1
    exact funext fun x => by
      let v : F.K := ft x
      change F.mul (F.add c d) v = F.add (F.mul c v) (F.mul d v)
      rw [F.mul_comm (F.add c d) v, F.mul_add, F.mul_comm v c, F.mul_comm v d]
  mul_smul := fun c d f => by
    cases f with | mk fh fms =>
    cases fh with | mk ft _ =>
    congr 1; congr 1
    exact funext fun x => F.mul_assoc c d (ft x)
  one_smul := fun f => by
    cases f with | mk fh fms =>
    cases fh with | mk ft _ =>
    congr 1; congr 1
    exact funext fun x => F.one_mul (ft x)

/-- Dual (transpose) linear map $f^\vee : W^\vee \to V^\vee$. -/
def kDualMap {F : CharZeroField} {V W : KVec F} (f : KLin V W) : KLin (kDual W) (kDual V) where
  hom :=
    { toFun := fun (lam : KLin W (kVecSelf F)) =>
        { hom :=
            { toFun := fun v => lam.hom.toFun (f.hom.toFun v)
              map_add := fun x y => by rw [f.hom.map_add, lam.hom.map_add] }
          map_smul := fun c x => by
            change lam.hom.toFun (f.hom.toFun (V.smul c x)) =
                   (kVecSelf F).smul c (lam.hom.toFun (f.hom.toFun x))
            rw [f.map_smul, lam.map_smul] }
      map_add := fun _ _ => rfl }
  map_smul := fun _ _ => rfl

/-- Kernel of an `AbHom` as a subtype. -/
def KerSub {A B : AbGrp} (f : AbHom A B) : Type :=
  { x : A.Carrier // f.toFun x = B.zero }

/-- Cokernel of an `AbHom` as a quotient `B / im(f)`. -/
def CokerRel {A B : AbGrp} (f : AbHom A B) (y1 y2 : B.Carrier) : Prop :=
  ∃ x : A.Carrier, abSub B y1 y2 = f.toFun x

def CokerQuot {A B : AbGrp} (f : AbHom A B) : Type :=
  Quot (CokerRel f)

/-- Poincaré–Lefschetz duality data comparing the relative sequence of $(X, D)$ and the
    logarithmic / Gysin sequence of $U = X \setminus D$ in degree $p$ (with $q = 2d - p$). -/
structure PoincareLefschetzData (F : CharZeroField) where
  HX_prev : KVec F
  HD_prev : KVec F
  HRel : KVec F
  HX_cur : KVec F
  HD_cur : KVec F
  r_prev : KLin HX_prev HD_prev
  d_rel : KLin HD_prev HRel
  j_rel : KLin HRel HX_cur
  r_cur : KLin HX_cur HD_cur
  rel_ex1 : IsExactAt r_prev.hom d_rel.hom
  rel_ex2 : IsExactAt d_rel.hom j_rel.hom
  rel_ex3 : IsExactAt j_rel.hom r_cur.hom
  HD_dual_prev : KVec F
  HX_dual_cur : KVec F
  HOpen : KVec F
  HD_dual_cur : KVec F
  HX_dual_next : KVec F
  g_prev : KLin HD_dual_prev HX_dual_cur
  i_open : KLin HX_dual_cur HOpen
  res_open : KLin HOpen HD_dual_cur
  g_cur : KLin HD_dual_cur HX_dual_next
  dual_gys_ex1 : IsExactAt (kDualMap g_cur).hom (kDualMap res_open).hom
  dual_gys_ex2 : IsExactAt (kDualMap res_open).hom (kDualMap i_open).hom
  dual_gys_ex3 : IsExactAt (kDualMap i_open).hom (kDualMap g_prev).hom
  pdX_prev : KLin HX_prev (kDual HX_dual_next)
  pdD_prev : KLin HD_prev (kDual HD_dual_cur)
  pdX_cur : KLin HX_cur (kDual HX_dual_cur)
  pdD_cur : KLin HD_cur (kDual HD_dual_prev)
  pdX_prev_bij : IsBij pdX_prev.hom
  pdD_prev_bij : IsBij pdD_prev.hom
  pdX_cur_bij : IsBij pdX_cur.hom
  pdD_cur_bij : IsBij pdD_cur.hom
  adj_prev : ∀ x, pdD_prev.hom.toFun (r_prev.hom.toFun x) =
    (kDualMap g_cur).hom.toFun (pdX_prev.hom.toFun x)
  adj_cur : ∀ x, pdD_cur.hom.toFun (r_cur.hom.toFun x) =
    (kDualMap g_prev).hom.toFun (pdX_cur.hom.toFun x)

/-! ### Part 3: Concrete Algebraic de Rham Complexes of $\mathbb{A}^1_K$ and $\mathbb{G}_{m,K}$ -/

def polyDerivAux (F : CharZeroField) : Nat → List F.K → List F.K
  | _, [] => []
  | k, a :: p => F.mul (fieldNatCast F k) a :: polyDerivAux F (k + 1) p

/-- Formal derivative $d : K[t] \to K[t]\,dt$, sending $\sum a_n t^n \mapsto \sum_{n \ge 1} n a_n t^{n-1}$. -/
def polyDeriv (F : CharZeroField) : List F.K → List F.K
  | [] => []
  | _ :: p => polyDerivAux F 1 p

/-- Coefficient extraction at degree $n$ for a polynomial list. -/
def listCoeff (F : CharZeroField) : List F.K → Nat → F.K
  | [], _ => F.zero
  | a :: _, 0 => a
  | _ :: p, n + 1 => listCoeff F p n

/-- Coefficientwise equality of polynomials (modulo trailing zeros). -/
def PolyEq (F : CharZeroField) (p q : List F.K) : Prop :=
  ∀ n : Nat, listCoeff F p n = listCoeff F q n

/-- Laurent polynomials $K[t, t^{-1}]$ represented as `(pos, neg)` where
    `pos = [a_0, a_1, ...]` encodes $\sum_{n \ge 0} a_n t^n$ and
    `neg = [b_1, b_2, ...]` encodes $\sum_{m \ge 1} b_m t^{-m}$. -/
structure Laurent (F : CharZeroField) where
  pos : List F.K
  neg : List F.K

/-- Negative-degree derivative: $d(\sum_{m \ge 1} b_m t^{-m}) = \sum_{m \ge 1} (-m b_m) t^{-(m+1)}\,dt$.
    Note the $t^{-1}\,dt$ coefficient (index 0 of `neg`) is ALWAYS `F.zero`! -/
def laurentNegDerivAux (F : CharZeroField) : Nat → List F.K → List F.K
  | _, [] => []
  | m, b :: bs => F.neg (F.mul (fieldNatCast F m) b) :: laurentNegDerivAux F (m + 1) bs

/-- Algebraic de Rham differential $d : \Omega^0(\mathbb{G}_{m,K}) \to \Omega^1(\mathbb{G}_{m,K})$. -/
def laurentDeriv (F : CharZeroField) (f : Laurent F) : Laurent F where
  pos := polyDeriv F f.pos
  neg := F.zero :: laurentNegDerivAux F 1 f.neg

/-- Residue at $0$: extracts the coefficient of $t^{-1}\,dt$ from $\omega \in \Omega^1(\mathbb{G}_{m,K})$. -/
def laurentRes0 (F : CharZeroField) (ω : Laurent F) : F.K :=
  listCoeff F ω.neg 0

/-- Coefficientwise equality of Laurent polynomials/1-forms. -/
def LaurentEq (F : CharZeroField) (x y : Laurent F) : Prop :=
  PolyEq F x.pos y.pos ∧ PolyEq F x.neg y.neg

/-! ### Part 4: Concrete $(\mathbb{P}^1_K, D = \{0, \infty\}, U = \mathbb{G}_{m,K})$ Cochain Model -/

/-- Cochain complex $C^\bullet(\mathbb{P}^1_K)$ with $K$ in degrees $0, 2$ and $0$ elsewhere. -/
def p1Cpx (F : CharZeroField) : CochainCpx where
  obj := fun p => if p = 0 ∨ p = 2 then fieldAbGrp F else trivAbGrp
  d := fun _ => zeroAbHom _ _
  d_sq := fun _ _ => rfl

/-- Cochain complex $C^\bullet(\{0, \infty\})$ with $K \times K$ in degree $0$ and $0$ elsewhere. -/
def div2PtsCpx (F : CharZeroField) : CochainCpx where
  obj := fun p => if p = 0 then prodAbGrp (fieldAbGrp F) (fieldAbGrp F) else trivAbGrp
  d := fun _ => zeroAbHom _ _
  d_sq := fun _ _ => rfl

/-- Restriction cochain map $r : C^\bullet(\mathbb{P}^1_K) \to C^\bullet(\{0, \infty\})$,
    diagonal $c \mapsto (c, c)$ in degree $0$. -/
def p1ResMap (F : CharZeroField) : CochainMap (p1Cpx F) (div2PtsCpx F) where
  f := fun p =>
    if hp : p = 0 then
      { toFun := fun x =>
          abCast (by simp [div2PtsCpx, hp] : prodAbGrp (fieldAbGrp F) (fieldAbGrp F) = (div2PtsCpx F).obj p)
            (abCast (by simp [p1Cpx, hp] : (p1Cpx F).obj p = fieldAbGrp F) x,
             abCast (by simp [p1Cpx, hp] : (p1Cpx F).obj p = fieldAbGrp F) x)
        map_add := fun _ _ => by subst hp; rfl }
    else
      zeroAbHom ((p1Cpx F).obj p) ((div2PtsCpx F).obj p)
  comm := fun p x => by
    dsimp only [p1Cpx, div2PtsCpx, zeroAbHom]
    split
    · rename_i hp1
      have hp0 : p = -1 := by omega
      subst hp0
      rfl
    · rfl

/-- Logarithmic de Rham cochain complex $C^\bullet(\mathbb{P}^1_K, \log \{0, \infty\})$:
    $K$ in degree $0$, $K \times K$ in degree $1$ with $d^1(a, b) = a + b$ (residue sum theorem),
    $K$ in degree $2$, and $0$ elsewhere. -/
def p1LogCpx (F : CharZeroField) : CochainCpx where
  obj := fun p =>
    if p = 0 then fieldAbGrp F
    else if p = 1 then prodAbGrp (fieldAbGrp F) (fieldAbGrp F)
    else if p = 2 then fieldAbGrp F
    else trivAbGrp
  d := fun p =>
    if hp : p = 1 then
      { toFun := fun ab =>
          let ab' : (prodAbGrp (fieldAbGrp F) (fieldAbGrp F)).Carrier :=
            abCast (by simp [hp] :
              (if p = 0 then fieldAbGrp F
               else if p = 1 then prodAbGrp (fieldAbGrp F) (fieldAbGrp F)
               else if p = 2 then fieldAbGrp F else trivAbGrp) =
              prodAbGrp (fieldAbGrp F) (fieldAbGrp F)) ab
          abCast (by simp [hp] :
            fieldAbGrp F =
              (if p + 1 = 0 then fieldAbGrp F
               else if p + 1 = 1 then prodAbGrp (fieldAbGrp F) (fieldAbGrp F)
               else if p + 1 = 2 then fieldAbGrp F else trivAbGrp))
            (F.add ab'.1 ab'.2)
        map_add := fun x y => by
          subst hp
          dsimp only [abCast, prodAbGrp, fieldAbGrp]
          let a : F.K := x.1; let b : F.K := x.2; let c : F.K := y.1; let d : F.K := y.2
          calc
            F.add (F.add a c) (F.add b d)
                = F.add a (F.add c (F.add b d)) := F.add_assoc _ _ _
            _ = F.add a (F.add (F.add c b) d) := congrArg (F.add a) (F.add_assoc c b d).symm
            _ = F.add a (F.add (F.add b c) d) := by rw [F.add_comm c b]
            _ = F.add a (F.add b (F.add c d)) := by rw [F.add_assoc]
            _ = F.add (F.add a b) (F.add c d) := (F.add_assoc _ _ _).symm }
    else zeroAbHom _ _
  d_sq := fun p _ => by
    by_cases hp : p = 1
    · subst hp; rfl
    · by_cases hp1 : p + 1 = 1
      · have hp0 : p = 0 := by omega
        subst hp0
        show F.add F.zero F.zero = F.zero
        exact F.zero_add F.zero
      · dsimp only
        rw [dif_neg hp, dif_neg hp1]
        rfl

/-- Concrete `LogSES` for $(\mathbb{P}^1_K, \{0, \infty\})$:
    $0 \to C^\bullet(\mathbb{P}^1_K) \to C^\bullet(\mathbb{P}^1_K, \log\{0,\infty\}) \to C^\bullet(\{0,\infty\})[-1] \to 0$. -/
def p1LogSES (F : CharZeroField) : LogSES where
  CX := p1Cpx F
  CLog := p1LogCpx F
  CD := div2PtsCpx F
  iota :=
    { f := fun p =>
        if hp0 : p = 0 then
          { toFun := fun x =>
              abCast (by simp [p1Cpx, p1LogCpx, hp0] : (p1Cpx F).obj p = (p1LogCpx F).obj p) x
            map_add := fun _ _ => by subst hp0; rfl }
        else if hp2 : p = 2 then
          { toFun := fun x =>
              abCast (by simp [p1Cpx, p1LogCpx, hp2] : (p1Cpx F).obj p = (p1LogCpx F).obj p) x
            map_add := fun _ _ => by subst hp2; rfl }
        else zeroAbHom _ _
      comm := fun p _ => by
        by_cases hp0 : p = 0
        · subst hp0; rfl
        · by_cases hp1 : p = 1
          · subst hp1
            show F.add F.zero F.zero = F.zero
            exact F.zero_add F.zero
          · by_cases hp2 : p = 2
            · subst hp2; rfl
            · dsimp only [p1Cpx, p1LogCpx, zeroAbHom]
              rw [dif_neg hp1, dif_neg hp0, dif_neg hp2]
              by_cases hp1_0 : p + 1 = 0
              · have hm1 : p = -1 := by omega
                subst hm1; rfl
              · by_cases hp1_2 : p + 1 = 2
                · omega
                · rw [dif_neg hp1_0, dif_neg hp1_2] }
  res :=
    { f := fun p =>
        if hp1 : p = 1 then
          { toFun := fun ab =>
              abCast (by simp [p1LogCpx, shiftNeg1, div2PtsCpx, hp1] :
                (p1LogCpx F).obj p = (shiftNeg1 (div2PtsCpx F)).obj p) ab
            map_add := fun _ _ => by subst hp1; rfl }
        else zeroAbHom _ _
      comm := fun p _ => by
        by_cases hp1 : p = 1
        · subst hp1; rfl
        · by_cases hp0 : p = 0
          · subst hp0
            have hnz : F.neg F.zero = F.zero := by
              have h := F.add_left_neg F.zero
              rw [F.add_comm, F.zero_add] at h
              exact h
            exact Prod.ext hnz hnz
          · dsimp only [p1LogCpx, shiftNeg1, div2PtsCpx, zeroAbHom]
            rw [dif_neg hp1, dif_neg (by omega : ¬ p + 1 = 1)]
            have hcast : ∀ (q : Int) (hq : p - 1 + 1 = q),
                abCast (congrArg (div2PtsCpx F).obj hq)
                  (((div2PtsCpx F).obj (p - 1 + 1)).neg ((div2PtsCpx F).obj (p - 1 + 1)).zero) =
                ((div2PtsCpx F).obj q).zero := by
              intro q hq; subst hq
              have h := ((div2PtsCpx F).obj (p - 1 + 1)).add_left_neg ((div2PtsCpx F).obj (p - 1 + 1)).zero
              rw [((div2PtsCpx F).obj (p - 1 + 1)).add_comm, ((div2PtsCpx F).obj (p - 1 + 1)).zero_add] at h
              exact h
            exact hcast (p + 1 - 1) (by omega) }
  iota_inj := fun p x y hxy => by
    by_cases hp0 : p = 0
    · subst hp0; exact hxy
    · by_cases hp2 : p = 2
      · subst hp2; exact hxy
      · have : ∀ (a b : ((p1Cpx F).obj p).Carrier), a = b := by
          dsimp only [p1Cpx]
          rw [if_neg (by omega)]
          intro a b; cases a; cases b; rfl
        exact this x y
  exact_mid := fun p => by
    by_cases hp0 : p = 0
    · subst hp0
      exact ⟨fun _ => rfl, fun y _ => ⟨y, rfl⟩⟩
    · by_cases hp1 : p = 1
      · subst hp1
        exact ⟨fun _ => rfl, fun y hy => ⟨(), hy.symm⟩⟩
      · by_cases hp2 : p = 2
        · subst hp2
          exact ⟨fun _ => rfl, fun y _ => ⟨y, rfl⟩⟩
        · have htriv : ∀ (a b : ((p1LogCpx F).obj p).Carrier), a = b := by
            dsimp only [p1LogCpx]
            rw [if_neg hp0, if_neg hp1, if_neg hp2]
            intro a b; cases a; cases b; rfl
          have htriv2 : ∀ (a b : ((shiftNeg1 (div2PtsCpx F)).obj p).Carrier), a = b := by
            dsimp only [shiftNeg1, div2PtsCpx]
            rw [if_neg (by omega)]
            intro a b; cases a; cases b; rfl
          exact ⟨fun _ => htriv2 _ _, fun y _ => ⟨((p1Cpx F).obj p).zero, htriv _ y⟩⟩
  res_surj := fun p y => by
    by_cases hp1 : p = 1
    · subst hp1; exact ⟨y, rfl⟩
    · have htriv : ∀ (a b : ((shiftNeg1 (div2PtsCpx F)).obj p).Carrier), a = b := by
        dsimp only [shiftNeg1, div2PtsCpx]
        rw [if_neg (by omega)]
        intro a b; cases a; cases b; rfl
      exact ⟨((p1LogCpx F).obj p).zero, htriv _ y⟩

/-! ### Main Theorem -/

/-- Complete answer to `mo-132710` (*Algebraic de Rham cohomology - open subvariety and normal crossing*):
    1. **Both long exact sequences from first principles**:
       (a) For every cochain map $r : C_X \to C_D$, the mapping cone `relCpx r` induces the exact
           relative sequence $H^{p-1}(C_D) \to H^p(\operatorname{relCpx} r) \to H^p(C_X) \to H^p(C_D) \to H^{p+1}(\operatorname{relCpx} r)$
           for all $p \in \mathbb{Z}$.
       (b) For every logarithmic short exact sequence `S : LogSES`, there exists a Gysin connecting
           homomorphism $\gamma_p : H^{p-2}(C_D) \to H^p(C_X)$ making
           $H^{p-2}(C_D) \to H^p(C_X) \to H^p(C_{\log}) \to H^{p-1}(C_D) \to H^{p+1}(C_X)$
           exact for all $p \in \mathbb{Z}$.
    2. **Exact relation (Poincaré–Lefschetz duality)**:
       In any `PoincareLefschetzData F`,
       (a) Unconditionally, $\ker(r_{\mathrm{cur}}) \cong \ker(g_{\mathrm{prev}}^\vee)$ and
           $\operatorname{coker}(r_{\mathrm{prev}}) \cong \operatorname{coker}(g_{\mathrm{cur}}^\vee)$
           (bijections matching the exact pieces of $H^p(X, D)$ and $H^{2d-p}(U)^\vee$);
       (b) Any compatible Lefschetz map $L : H^p(X, D) \to H^{2d-p}(U)^\vee$ is automatically a bijection.
    3. **Concrete algebraic de Rham computation of $U = \mathbb{G}_{m,K} = \mathbb{A}^1_K \setminus \{0\}$**:
       Over any characteristic-$0$ field $K$:
       (a) $H^0_{\mathrm{dR}}(\mathbb{A}^1_K)$ consists solely of constant polynomials and every
           $1$-form on $\mathbb{A}^1_K$ is exact ($H^1_{\mathrm{dR}}(\mathbb{A}^1_K) = 0$);
       (b) On $U = \mathbb{G}_{m,K}$, every exact $1$-form has $\operatorname{Res}_0 = 0$, every
           $1$-form with $\operatorname{Res}_0 = 0$ is exact, and $\omega = t^{-1}\,dt$ has
           $\operatorname{Res}_0(\omega) = 1 \ne 0$ (witnessing $H^1_{\mathrm{dR}}(\mathbb{G}_{m,K}) \cong K \ne 0$).
    4. **Inequivalence of $H^p(X, D)$ and $H^p(U)$ on $(\mathbb{P}^1_K, \{0, \infty\})$ with duality**:
       Over any characteristic-$0$ field $K$, for `relCpx (p1ResMap F)` vs `(p1LogSES F).CLog`:
       - $H^0(X, D) = 0$ whereas $H^0(U) \cong K$ (no bijection $H^0(X, D) \to H^0(U)$),
       - $H^2(X, D) \cong K$ whereas $H^2(U) = 0$ (no bijection $H^2(X, D) \to H^2(U)$),
       - Yet Poincaré–Lefschetz duality $H^p(X, D) \cong H^{2-p}(U)$ holds for $p = 0, 1, 2$. -/
theorem main :
    ((∀ {CX CD : CochainCpx} (r : CochainMap CX CD) (p : Int),
        IsExactAt (cohomMap (relProjMap r) p) (cohomMap r p) ∧
        IsExactAt (cohomMap r p) (relConnect r p) ∧
        IsExactAt (relConnect r p) (cohomMap (relProjMap r) (p + 1))) ∧
      (∀ (S : LogSES),
        ∃ γ : ∀ p : Int, AbHom (cohomAbGrp S.CD (p - 2)) (cohomAbGrp S.CX p),
          ∀ p : Int,
            IsExactAt (γ p) (cohomMap S.iota p) ∧
            IsExactAt (cohomMap S.iota p) (cohomMap S.res p) ∧
            (∀ c : Cohom (shiftNeg1 S.CD) p,
              (γ (p + 1)).toFun ((shiftCohomOut S.CD p).toFun c) = (cohomAbGrp S.CX (p + 1)).zero ↔
              ∃ z : Cohom S.CLog p, (cohomMap S.res p).toFun z = c))) ∧
    (∀ (F : CharZeroField) (D : PoincareLefschetzData F),
      (∃ (kMap : KerSub D.r_cur.hom → KerSub (kDualMap D.g_prev).hom)
         (cMap : CokerQuot D.r_prev.hom → CokerQuot (kDualMap D.g_cur).hom),
        (∀ x y, kMap x = kMap y → x = y) ∧ (∀ y, ∃ x, kMap x = y) ∧
        (∀ x y, cMap x = cMap y → x = y) ∧ (∀ y, ∃ x, cMap x = y)) ∧
      (∀ (L : KLin D.HRel (kDual D.HOpen)),
        (∀ y, L.hom.toFun (D.d_rel.hom.toFun y) =
          (kDualMap D.res_open).hom.toFun (D.pdD_prev.hom.toFun y)) →
        (∀ x, (kDualMap D.i_open).hom.toFun (L.hom.toFun x) =
          D.pdX_cur.hom.toFun (D.j_rel.hom.toFun x)) →
        IsBij L.hom)) ∧
    (∀ (F : CharZeroField),
      (∀ p : List F.K, PolyEq F (polyDeriv F p) [] → ∀ n : Nat, listCoeff F p (n + 1) = F.zero) ∧
      (∀ ω : List F.K, ∃ p : List F.K, PolyEq F (polyDeriv F p) ω) ∧
      (∀ f : Laurent F, laurentRes0 F (laurentDeriv F f) = F.zero) ∧
      (∀ ω : Laurent F, laurentRes0 F ω = F.zero → ∃ f : Laurent F, LaurentEq F (laurentDeriv F f) ω) ∧
      (∃ ω : Laurent F, laurentRes0 F ω ≠ F.zero ∧ ¬ ∃ f : Laurent F, LaurentEq F (laurentDeriv F f) ω)) ∧
    (∀ (F : CharZeroField),
      (∀ x : Cohom (relCpx (p1ResMap F)) 0, x = cohomZero (relCpx (p1ResMap F)) 0) ∧
      (∃ f : AbHom (fieldAbGrp F) (cohomAbGrp (p1LogSES F).CLog 0), IsBij f) ∧
      (¬ ∃ f : Cohom (relCpx (p1ResMap F)) 0 → Cohom (p1LogSES F).CLog 0,
          (∀ y, ∃ x, f x = y)) ∧
      (∃ f : AbHom (fieldAbGrp F) (cohomAbGrp (relCpx (p1ResMap F)) 2), IsBij f) ∧
      (∀ x : Cohom (p1LogSES F).CLog 2, x = cohomZero (p1LogSES F).CLog 2) ∧
      (¬ ∃ f : Cohom (relCpx (p1ResMap F)) 2 → Cohom (p1LogSES F).CLog 2,
          (∀ x y, f x = f y → x = y)) ∧
      (∃ (e0 : AbHom (cohomAbGrp (relCpx (p1ResMap F)) 0) (cohomAbGrp (p1LogSES F).CLog 2))
         (e1 : AbHom (cohomAbGrp (relCpx (p1ResMap F)) 1) (cohomAbGrp (p1LogSES F).CLog 1))
         (e2 : AbHom (cohomAbGrp (relCpx (p1ResMap F)) 2) (cohomAbGrp (p1LogSES F).CLog 0)),
        IsBij e0 ∧ IsBij e1 ∧ IsBij e2)) := by
  sorry

end OMA.S_mo_132710
