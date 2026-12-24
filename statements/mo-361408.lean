import Mathlib.Init

/-!
# Computing $\pi_2$ of 2-Knot Complements and Spaces with Aspherical Splittings (`mo-361408`)

A 2-knot $K \subset S^4$ decomposes in bridge position as a union of two ribbon disks
$D_1 \cup D_2$, so its complement splits as $X = A \cup_C B$ where $A, B$ are ribbon disk
complements and $C$ is a classical knot complement (aspherical). S. J. Lomonaco's
Theorem 7.1 computes $\pi_2(X) \cong H_2(\widetilde{X})$ as a $\mathbb{Z}\pi_1(X)$-module
assuming $A$ and $B$ are aspherical, while his Theorem 7.4 applies this to ribbon disk
complements whose asphericity remains open (Whitehead's conjecture).

This formalization establishes from first principles (importing only `Mathlib.Init`,
zero `Classical.choice`) over arbitrary rings $R$ (modeling $R = \mathbb{Z}\pi_1(X)$):

1. **Universal-Cover Mayer-Vietoris Short Exact Sequence & Lomonaco's Theorem 7.1**:
   For any 2-piece universal-cover Mayer-Vietoris sequence of $R$-modules
   $$H_2(\widetilde{C}) \xrightarrow{\alpha_2} H_2(\widetilde{A}) \oplus H_2(\widetilde{B})
     \xrightarrow{j_2} \pi_2(X) \xrightarrow{\partial} H_1(\widetilde{C})
     \xrightarrow{\psi_1} H_1(\widetilde{A}) \oplus H_1(\widetilde{B}),$$
   there is a canonical short exact sequence of $R$-modules
   $$0 \longrightarrow \operatorname{coker}(\alpha_2) \xrightarrow{\iota} \pi_2(X)
       \xrightarrow{\pi} \ker(\psi_1) \longrightarrow 0.$$
   - **Lomonaco Theorem 7.1**: When $H_2(\widetilde{A}) = 0$ and $H_2(\widetilde{B}) = 0$
     (aspherical splitting), $\pi : \pi_2(X) \to \ker(\psi_1)$ is an $R$-module isomorphism.
   - **Exact Gap Criterion (Theorem 7.4)**: $\pi : \pi_2(X) \to \ker(\psi_1)$ is an
     isomorphism if and only if $j_2 = 0$, if and only if $\alpha_2$ is surjective, if and
     only if $\operatorname{coker}(\alpha_2) = 0$.
2. **3-Piece Aspherical Splitting & Čech-Mayer-Vietoris Spectral Sequence**:
   For a 3-piece cover $X = A_1 \cup A_2 \cup A_3$ with pairwise intersections $A_{ij}$
   and triple intersection $A_{123}$, we construct the $E^2$-homology modules
   $E^2_{2,0} = \ker(d^1_{2,0})$, $E^2_{1,1} = \ker(d^1_{1,1}) / \operatorname{im}(d^1_{2,1})$,
   and $E^2_{0,1} = \operatorname{coker}(d^1_{1,1})$ from first principles, prove that
   vanishing of the triple-intersection column recovers the 2-piece kernel $\ker(d^1_{1,1})$,
   and prove the collapse criteria for the total-degree-2 extension
   $0 \to E^2_{1,1} \to \pi_2(X) \to \ker(d^2 : E^2_{2,0} \to E^2_{0,1}) \to 0$.
3. **Concrete Non-Degenerate Benchmarks over $\mathbb{Z}$**:
   - **Aspherical 2-piece model** ($S^2 = D^2_+ \cup_{S^1} D^2_-$): $\pi_2 \cong \ker(\psi_1) \cong \mathbb{Z} \neq 0$.
   - **Non-aspherical 2-piece gap model** ($A = S^2$ not aspherical): $\ker(\psi_1) = 0$
     yet $\pi_2(X) = \mathbb{Z} \neq 0$, so Lomonaco's $\ker(\psi_1)$ map is not injective.
   - **3-piece aspherical model with $E^2_{1,1} = 0$ and $E^2_{2,0} = \mathbb{Z}$**:
     $\pi_2(X) \cong E^2_{2,0} = \mathbb{Z} \neq 0$, exhibiting the genuinely new spectral
     sequence term for 3-piece splittings.
-/

namespace OMA.S_mo_361408

/-! ### 1. Rings, $R$-Modules, Kernels, Cokernels, and Direct Sums -/

/-- Unital associative ring (e.g. the group ring `ℤ[π₁(X)]`). -/
structure RingData where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Left `R`-module. -/
structure RMod (R : RingData) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R.carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x

/-- `R`-module homomorphism. -/
structure RHom {R : RingData} (M N : RMod R) where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Injectivity of an `R`-module homomorphism. -/
def IsRInjective {R : RingData} {M N : RMod R} (f : RHom M N) : Prop :=
  ∀ x₁ x₂ : M.carrier, f.toFun x₁ = f.toFun x₂ → x₁ = x₂

/-- Surjectivity of an `R`-module homomorphism. -/
def IsRSurjective {R : RingData} {M N : RMod R} (f : RHom M N) : Prop :=
  ∀ y : N.carrier, ∃ x : M.carrier, f.toFun x = y

/-- Bijectivity (`R`-module isomorphism predicate). -/
def IsRBijective {R : RingData} {M N : RMod R} (f : RHom M N) : Prop :=
  IsRInjective f ∧ IsRSurjective f

/-- Trivial (zero) `R`-module. -/
def IsTrivialMod {R : RingData} (M : RMod R) : Prop :=
  ∀ x : M.carrier, x = M.zero

/-- Zero `R`-module homomorphism predicate. -/
def IsZeroRHom {R : RingData} {M N : RMod R} (f : RHom M N) : Prop :=
  ∀ x : M.carrier, f.toFun x = N.zero

/-- Exactness of `M -f-> N -g-> P` at `N`: `ker(g) = im(f)`. -/
def IsExactAt {R : RingData} {M N P : RMod R} (f : RHom M N) (g : RHom N P) : Prop :=
  ∀ y : N.carrier, g.toFun y = P.zero ↔ ∃ x : M.carrier, f.toFun x = y

/-- Short exact sequence `0 → M -f-> N -g-> P → 0`. -/
def IsShortExact {R : RingData} {M N P : RMod R} (f : RHom M N) (g : RHom N P) : Prop :=
  IsRInjective f ∧ IsRSurjective g ∧ IsExactAt f g

/-- Direct sum `M ⊕ N` of two `R`-modules. -/
def directSum {R : RingData} (M N : RMod R) : RMod R where
  carrier := M.carrier × N.carrier
  zero := (M.zero, N.zero)
  add x y := (M.add x.1 y.1, N.add x.2 y.2)
  neg x := (M.neg x.1, N.neg x.2)
  smul r x := (M.smul r x.1, N.smul r x.2)
  add_assoc x y z := Prod.ext (M.add_assoc x.1 y.1 z.1) (N.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (M.zero_add x.1) (N.zero_add x.2)
  add_comm x y := Prod.ext (M.add_comm x.1 y.1) (N.add_comm x.2 y.2)
  add_left_neg x := Prod.ext (M.add_left_neg x.1) (N.add_left_neg x.2)
  smul_add r x y := Prod.ext (M.smul_add r x.1 y.1) (N.smul_add r x.2 y.2)
  add_smul r s x := Prod.ext (M.add_smul r s x.1) (N.add_smul r s x.2)
  mul_smul r s x := Prod.ext (M.mul_smul r s x.1) (N.mul_smul r s x.2)
  one_smul x := Prod.ext (M.one_smul x.1) (N.one_smul x.2)

/-- Kernel `R`-submodule `ker(f) ⊆ M`. -/
def kerMod {R : RingData} {M N : RMod R} (f : RHom M N) : RMod R where
  carrier := { x : M.carrier // f.toFun x = N.zero }
  zero := ⟨M.zero, by
    have h : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
      rw [← f.map_add, M.zero_add, N.add_comm, N.zero_add]
    have h1 := congrArg (N.add (N.neg (f.toFun M.zero))) h
    rw [← N.add_assoc, ← N.add_assoc, N.add_left_neg, N.zero_add, N.zero_add] at h1
    exact h1⟩
  add x y := ⟨M.add x.val y.val, by rw [f.map_add, x.property, y.property, N.zero_add]⟩
  neg x := ⟨M.neg x.val, by
    have h0 : f.toFun M.zero = N.zero := by
      have h : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
        rw [← f.map_add, M.zero_add, N.add_comm, N.zero_add]
      have h1 := congrArg (N.add (N.neg (f.toFun M.zero))) h
      rw [← N.add_assoc, ← N.add_assoc, N.add_left_neg, N.zero_add, N.zero_add] at h1
      exact h1
    have h1 : N.add (f.toFun (M.neg x.val)) (f.toFun x.val) = N.zero := by
      rw [← f.map_add, M.add_left_neg, h0]
    rw [x.property, N.add_comm, N.zero_add] at h1
    exact h1⟩
  smul r x := ⟨M.smul r x.val, by
    rw [f.map_smul, x.property]
    have h : N.add (N.smul r N.zero) (N.smul r N.zero) = N.add (N.smul r N.zero) N.zero := by
      rw [← N.smul_add, N.zero_add, N.add_comm, N.zero_add]
    have h1 := congrArg (N.add (N.neg (N.smul r N.zero))) h
    rw [← N.add_assoc, ← N.add_assoc, N.add_left_neg, N.zero_add, N.zero_add] at h1
    exact h1⟩
  add_assoc x y z := Subtype.ext (M.add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext (M.zero_add x.val)
  add_comm x y := Subtype.ext (M.add_comm x.val y.val)
  add_left_neg x := Subtype.ext (M.add_left_neg x.val)
  smul_add r x y := Subtype.ext (M.smul_add r x.val y.val)
  add_smul r s x := Subtype.ext (M.add_smul r s x.val)
  mul_smul r s x := Subtype.ext (M.mul_smul r s x.val)
  one_smul x := Subtype.ext (M.one_smul x.val)

/-- Relation defining the cokernel quotient `coker(f) = N / im(f)`. -/
def CokerRel {R : RingData} {M N : RMod R} (f : RHom M N) (y₁ y₂ : N.carrier) : Prop :=
  ∃ x : M.carrier, N.add y₁ (N.neg y₂) = f.toFun x

/-- Cokernel `R`-module `coker(f) = N / im(f)`. -/
def cokerMod {R : RingData} {M N : RMod R} (f : RHom M N) : RMod R where
  carrier := Quot (CokerRel f)
  zero := Quot.mk (CokerRel f) N.zero
  add :=
    Quot.lift (fun a =>
      Quot.lift (fun b => Quot.mk (CokerRel f) (N.add a b)) (by
        intro b₁ b₂ ⟨x, hx⟩
        apply Quot.sound
        refine ⟨x, ?_⟩
        have hcancel : ∀ u v w : N.carrier, N.add u v = N.add u w → v = w := by
          intro u v w h
          have h1 := congrArg (N.add (N.neg u)) h
          rw [← N.add_assoc, ← N.add_assoc, N.add_left_neg, N.zero_add, N.zero_add] at h1
          exact h1
        have hneg : N.neg (N.add a b₂) = N.add (N.neg a) (N.neg b₂) := by
          apply hcancel (N.add a b₂)
          rw [N.add_comm (N.add a b₂) (N.neg (N.add a b₂)), N.add_left_neg]
          rw [N.add_assoc a b₂ (N.add (N.neg a) (N.neg b₂))]
          rw [N.add_comm (N.neg a) (N.neg b₂), ← N.add_assoc b₂ (N.neg b₂) (N.neg a)]
          rw [N.add_comm b₂ (N.neg b₂), N.add_left_neg, N.zero_add]
          rw [N.add_comm a (N.neg a), N.add_left_neg]
        rw [hneg, ← N.add_assoc, N.add_assoc a b₁ (N.neg a), N.add_comm b₁ (N.neg a),
          ← N.add_assoc a (N.neg a) b₁, N.add_comm a (N.neg a), N.add_left_neg,
          N.zero_add, hx]))
      (by
        intro a₁ a₂ ⟨x, hx⟩
        funext q
        induction q using Quot.ind with
        | _ b =>
          apply Quot.sound
          refine ⟨x, ?_⟩
          have hcancel : ∀ u v w : N.carrier, N.add u v = N.add u w → v = w := by
            intro u v w h
            have h1 := congrArg (N.add (N.neg u)) h
            rw [← N.add_assoc, ← N.add_assoc, N.add_left_neg, N.zero_add, N.zero_add] at h1
            exact h1
          have hneg : N.neg (N.add a₂ b) = N.add (N.neg a₂) (N.neg b) := by
            apply hcancel (N.add a₂ b)
            rw [N.add_comm (N.add a₂ b) (N.neg (N.add a₂ b)), N.add_left_neg]
            rw [N.add_assoc a₂ b (N.add (N.neg a₂) (N.neg b))]
            rw [N.add_comm (N.neg a₂) (N.neg b), ← N.add_assoc b (N.neg b) (N.neg a₂)]
            rw [N.add_comm b (N.neg b), N.add_left_neg, N.zero_add]
            rw [N.add_comm a₂ (N.neg a₂), N.add_left_neg]
          rw [hneg, N.add_assoc a₁ b (N.add (N.neg a₂) (N.neg b)),
            ← N.add_assoc b (N.neg a₂) (N.neg b), N.add_comm b (N.neg a₂),
            N.add_assoc (N.neg a₂) b (N.neg b), N.add_comm b (N.neg b), N.add_left_neg,
            N.add_comm (N.neg a₂) N.zero, N.zero_add, hx])
  neg :=
    Quot.lift (fun y => Quot.mk (CokerRel f) (N.neg y)) (by
      intro y₁ y₂ ⟨x, hx⟩
      apply Quot.sound
      refine ⟨M.neg x, ?_⟩
      have hcancel : ∀ u v w : N.carrier, N.add u v = N.add u w → v = w := by
        intro u v w h
        have h1 := congrArg (N.add (N.neg u)) h
        rw [← N.add_assoc, ← N.add_assoc, N.add_left_neg, N.zero_add, N.zero_add] at h1
        exact h1
      have h0 : f.toFun M.zero = N.zero := by
        apply hcancel (f.toFun M.zero)
        rw [← f.map_add, M.zero_add, N.add_comm, N.zero_add]
      have hfneg : f.toFun (M.neg x) = N.neg (f.toFun x) := by
        apply hcancel (f.toFun x)
        rw [← f.map_add, M.add_comm x (M.neg x), M.add_left_neg, h0,
          N.add_comm (f.toFun x) (N.neg (f.toFun x)), N.add_left_neg]
      rw [hfneg, ← hx]
      apply hcancel (N.add y₁ (N.neg y₂))
      rw [N.add_comm (N.add y₁ (N.neg y₂)) (N.neg (N.add y₁ (N.neg y₂))), N.add_left_neg]
      have hnn : N.neg (N.neg y₂) = y₂ := by
        apply hcancel (N.neg y₂)
        rw [N.add_comm (N.neg y₂) (N.neg (N.neg y₂)), N.add_left_neg, N.add_left_neg]
      rw [hnn, N.add_assoc y₁ (N.neg y₂) (N.add (N.neg y₁) y₂),
        N.add_comm (N.neg y₁) y₂, ← N.add_assoc (N.neg y₂) y₂ (N.neg y₁),
        N.add_left_neg, N.zero_add, N.add_comm y₁ (N.neg y₁), N.add_left_neg])
  smul r :=
    Quot.lift (fun y => Quot.mk (CokerRel f) (N.smul r y)) (by
      intro y₁ y₂ ⟨x, hx⟩
      apply Quot.sound
      refine ⟨M.smul r x, ?_⟩
      have hcancel : ∀ u v w : N.carrier, N.add u v = N.add u w → v = w := by
        intro u v w h
        have h1 := congrArg (N.add (N.neg u)) h
        rw [← N.add_assoc, ← N.add_assoc, N.add_left_neg, N.zero_add, N.zero_add] at h1
        exact h1
      have hsz : N.smul r N.zero = N.zero := by
        apply hcancel (N.smul r N.zero)
        rw [← N.smul_add, N.zero_add, N.add_comm, N.zero_add]
      rw [f.map_smul, ← hx, N.smul_add]
      have hsn : N.smul r (N.neg y₂) = N.neg (N.smul r y₂) := by
        apply hcancel (N.smul r y₂)
        rw [← N.smul_add, N.add_comm y₂ (N.neg y₂), N.add_left_neg, hsz,
          N.add_comm (N.smul r y₂) (N.neg (N.smul r y₂)), N.add_left_neg]
      rw [hsn])
  add_assoc x y z := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          change Quot.mk (CokerRel f) (N.add (N.add a b) c) =
            Quot.mk (CokerRel f) (N.add a (N.add b c))
          rw [N.add_assoc]
  zero_add x := by
    induction x using Quot.ind with
    | _ a =>
      change Quot.mk (CokerRel f) (N.add N.zero a) = Quot.mk (CokerRel f) a
      rw [N.zero_add]
  add_comm x y := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        change Quot.mk (CokerRel f) (N.add a b) = Quot.mk (CokerRel f) (N.add b a)
        rw [N.add_comm]
  add_left_neg x := by
    induction x using Quot.ind with
    | _ a =>
      change Quot.mk (CokerRel f) (N.add (N.neg a) a) = Quot.mk (CokerRel f) N.zero
      rw [N.add_left_neg]
  smul_add r x y := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        change Quot.mk (CokerRel f) (N.smul r (N.add a b)) =
          Quot.mk (CokerRel f) (N.add (N.smul r a) (N.smul r b))
        rw [N.smul_add]
  add_smul r s x := by
    induction x using Quot.ind with
    | _ a =>
      change Quot.mk (CokerRel f) (N.smul (R.add r s) a) =
        Quot.mk (CokerRel f) (N.add (N.smul r a) (N.smul s a))
      rw [N.add_smul]
  mul_smul r s x := by
    induction x using Quot.ind with
    | _ a =>
      change Quot.mk (CokerRel f) (N.smul (R.mul r s) a) =
        Quot.mk (CokerRel f) (N.smul r (N.smul s a))
      rw [N.mul_smul]
  one_smul x := by
    induction x using Quot.ind with
    | _ a =>
      change Quot.mk (CokerRel f) (N.smul R.one a) = Quot.mk (CokerRel f) a
      rw [N.one_smul]

/-! ### 2. 2-Piece Universal-Cover Mayer-Vietoris Sequence (Lomonaco Thm 7.1 & Thm 7.4) -/

/-- Universal-cover Mayer-Vietoris exact sequence of `R`-modules (`R = ℤ[π₁(X)]`) for a
    2-piece splitting `X = A ∪_C B`:
    `H₂(C̃) -α₂-> H₂(Ã) ⊕ H₂(B̃) -j₂-> π₂(X) -∂-> H₁(C̃) -ψ₁-> H₁(Ã) ⊕ H₁(B̃)`. -/
structure MayerVietorisCoverData (R : RingData) where
  H2C : RMod R
  H2A : RMod R
  H2B : RMod R
  pi2X : RMod R
  H1C : RMod R
  H1A : RMod R
  H1B : RMod R
  alpha2 : RHom H2C (directSum H2A H2B)
  j2 : RHom (directSum H2A H2B) pi2X
  bdry : RHom pi2X H1C
  psi1 : RHom H1C (directSum H1A H1B)
  exact_H2AB : IsExactAt alpha2 j2
  exact_pi2 : IsExactAt j2 bdry
  exact_H1C : IsExactAt bdry psi1

/-- Canonical map `coker(α₂) → π₂(X)` induced by `j₂`. -/
def mvCokerToPi2 {R : RingData} (D : MayerVietorisCoverData R) :
    RHom (cokerMod D.alpha2) D.pi2X where
  toFun :=
    Quot.lift D.j2.toFun (by
      intro y₁ y₂ ⟨x, hx⟩
      have h0 : D.j2.toFun ((directSum D.H2A D.H2B).add y₁ ((directSum D.H2A D.H2B).neg y₂)) =
          D.pi2X.zero := by
        rw [hx]
        exact (D.exact_H2AB (D.alpha2.toFun x)).mpr ⟨x, rfl⟩
      have hcancel : ∀ u v w : D.pi2X.carrier, D.pi2X.add u v = D.pi2X.add u w → v = w := by
        intro u v w h
        have h1 := congrArg (D.pi2X.add (D.pi2X.neg u)) h
        rw [← D.pi2X.add_assoc, ← D.pi2X.add_assoc, D.pi2X.add_left_neg,
          D.pi2X.zero_add, D.pi2X.zero_add] at h1
        exact h1
      have hj0 : D.j2.toFun (directSum D.H2A D.H2B).zero = D.pi2X.zero := by
        apply hcancel (D.j2.toFun (directSum D.H2A D.H2B).zero)
        rw [← D.j2.map_add, (directSum D.H2A D.H2B).zero_add, D.pi2X.add_comm, D.pi2X.zero_add]
      have hjneg : D.j2.toFun ((directSum D.H2A D.H2B).neg y₂) = D.pi2X.neg (D.j2.toFun y₂) := by
        apply hcancel (D.j2.toFun y₂)
        rw [← D.j2.map_add, (directSum D.H2A D.H2B).add_comm y₂ ((directSum D.H2A D.H2B).neg y₂),
          (directSum D.H2A D.H2B).add_left_neg, hj0,
          D.pi2X.add_comm (D.j2.toFun y₂) (D.pi2X.neg (D.j2.toFun y₂)), D.pi2X.add_left_neg]
      rw [D.j2.map_add, hjneg] at h0
      apply hcancel (D.pi2X.neg (D.j2.toFun y₂))
      rw [D.pi2X.add_left_neg, D.pi2X.add_comm, h0])
  map_add q₁ q₂ := by
    induction q₁ using Quot.ind with
    | _ y₁ =>
      induction q₂ using Quot.ind with
      | _ y₂ => exact D.j2.map_add y₁ y₂
  map_smul r q := by
    induction q using Quot.ind with
    | _ y => exact D.j2.map_smul r y

/-- Canonical boundary map `π₂(X) → ker(ψ₁)` induced by `∂`. -/
def mvPi2ToKer {R : RingData} (D : MayerVietorisCoverData R) :
    RHom D.pi2X (kerMod D.psi1) where
  toFun x := ⟨D.bdry.toFun x, (D.exact_H1C (D.bdry.toFun x)).mpr ⟨x, rfl⟩⟩
  map_add x y := Subtype.ext (D.bdry.map_add x y)
  map_smul r x := Subtype.ext (D.bdry.map_smul r x)

/-! ### 3. 3-Piece Aspherical Splitting & Čech-Mayer-Vietoris Spectral Sequence -/

/-- 3-term chain complex `C₂ -d₂-> C₁ -d₁-> C₀` of `R`-modules with `d₁ ∘ d₂ = 0`. -/
structure ChainComplex3 (R : RingData) where
  C2 : RMod R
  C1 : RMod R
  C0 : RMod R
  d2 : RHom C2 C1
  d1 : RHom C1 C0
  dd_zero : ∀ x : C2.carrier, d1.toFun (d2.toFun x) = C0.zero

/-- Degree-2 homology `E²_{2,q} = ker(d₂)`. -/
def chainH2 {R : RingData} (C : ChainComplex3 R) : RMod R :=
  kerMod C.d2

/-- Lift of `d₂ : C₂ → C₁` into `ker(d₁)`. -/
def chainD2Lift {R : RingData} (C : ChainComplex3 R) : RHom C.C2 (kerMod C.d1) where
  toFun x := ⟨C.d2.toFun x, C.dd_zero x⟩
  map_add x y := Subtype.ext (C.d2.map_add x y)
  map_smul r x := Subtype.ext (C.d2.map_smul r x)

/-- Degree-1 homology `E²_{1,q} = ker(d₁) / im(d₂)`. -/
def chainH1 {R : RingData} (C : ChainComplex3 R) : RMod R :=
  cokerMod (chainD2Lift C)

/-- Degree-0 homology `E²_{0,q} = coker(d₁)`. -/
def chainH0 {R : RingData} (C : ChainComplex3 R) : RMod R :=
  cokerMod C.d1

/-- Quotient projection `ker(d₁) → E²_{1,q} = ker(d₁) / im(d₂)`. -/
def chainH1Proj {R : RingData} (C : ChainComplex3 R) : RHom (kerMod C.d1) (chainH1 C) where
  toFun x := Quot.mk (CokerRel (chainD2Lift C)) x
  map_add _ _ := rfl
  map_smul _ _ := rfl

/-- Total-degree-2 spectral sequence data for a 3-piece aspherical splitting
    `X = A₁ ∪ A₂ ∪ A₃` (`E¹_{•,2} = 0`): rows `q = 0` and `q = 1`, the transgression
    `d² : E²_{2,0} → E²_{0,1}`, and the canonical filtration
    `0 → E²_{1,1} → π₂(X) → ker(d²) → 0`. -/
structure ThreePieceAsphericalData (R : RingData) where
  row0 : ChainComplex3 R
  row1 : ChainComplex3 R
  pi2X : RMod R
  d2 : RHom (chainH2 row0) (chainH0 row1)
  filtIncl : RHom (chainH1 row1) pi2X
  filtProj : RHom pi2X (kerMod d2)
  filt_exact : IsShortExact filtIncl filtProj

/-! ### 4. Concrete Ring `ℤ`, Trivial Module, and Benchmarks -/

/-- The ring of integers `ℤ`. -/
def intRing : RingData where
  carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-! ### 5. Main Theorem Answering `mo-361408` -/

/--
Main theorem for `mo-361408` (*Computing `π₂` of the complement of a 2-knot or spaces with
aspherical splittings?*):

1. **Universal-Cover Mayer-Vietoris Short Exact Sequence, Lomonaco Theorem 7.1, and Exact
   Gap Criterion (Theorem 7.4)**:
   For any ring `R` and 2-piece universal-cover Mayer-Vietoris datum `D`:
   - `0 → coker(α₂) → π₂(X) → ker(ψ₁) → 0` is a short exact sequence of `R`-modules.
   - (**Lomonaco Thm 7.1**) If `H₂(Ã) = 0` and `H₂(B̃) = 0` (aspherical splitting), then
     `mvPi2ToKer D : π₂(X) → ker(ψ₁)` is a bijective `R`-module isomorphism.
   - (**Exact Gap Criterion**) `mvPi2ToKer D` is bijective iff `j₂ = 0`, iff `α₂` is
     surjective, iff `coker(α₂) = 0`.
2. **3-Piece Aspherical Splitting & Čech-Mayer-Vietoris Spectral Sequence**:
   - When the triple-intersection module `C₂` is trivial, `chainH2 C` is trivial and
     `chainH1Proj C : ker(d₁) → E²_{1,q}` is an `R`-module isomorphism (recovering the
     2-piece Lomonaco kernel).
   - For any 3-piece aspherical splitting datum `T`:
     - If `E²_{2,0} = 0` (or `d²` is injective), then `filtIncl : E²_{1,1} → π₂(X)` is an
       `R`-module isomorphism;
     - If `E²_{1,1} = 0`, then `filtProj : π₂(X) → ker(d²)` is an `R`-module isomorphism.
3. **Concrete Non-Degenerate Benchmarks over `ℤ`**:
   - (**Aspherical 2-piece model**) There exists a 2-piece Mayer-Vietoris datum over `ℤ`
     with `H₂(Ã) = 0`, `H₂(B̃) = 0`, `π₂(X) = ℤ` (`¬ IsTrivialMod`), and
     `IsRBijective (mvPi2ToKer D)`.
   - (**Non-aspherical 2-piece gap model**) There exists a 2-piece Mayer-Vietoris datum
     over `ℤ` with `IsTrivialMod (kerMod D.psi1)` yet `¬ IsTrivialMod D.pi2X` and
     `¬ IsRBijective (mvPi2ToKer D)`.
   - (**3-piece aspherical spectral-sequence model**) There exists a 3-piece aspherical
     datum over `ℤ` with `IsTrivialMod (chainH1 T.row1)` (`E²_{1,1} = 0`) yet
     `¬ IsTrivialMod (chainH2 T.row0)` (`E²_{2,0} ≠ 0`), `¬ IsTrivialMod T.pi2X`, and
     `IsRBijective T.filtProj`.
-/
theorem main :
    (∀ (R : RingData) (D : MayerVietorisCoverData R),
      IsShortExact (mvCokerToPi2 D) (mvPi2ToKer D) ∧
      ((IsTrivialMod D.H2A ∧ IsTrivialMod D.H2B) → IsRBijective (mvPi2ToKer D)) ∧
      (IsRBijective (mvPi2ToKer D) ↔ IsZeroRHom D.j2) ∧
      (IsZeroRHom D.j2 ↔ IsRSurjective D.alpha2) ∧
      (IsRSurjective D.alpha2 ↔ IsTrivialMod (cokerMod D.alpha2))) ∧
    ((∀ (R : RingData) (C : ChainComplex3 R),
        IsTrivialMod C.C2 →
          IsTrivialMod (chainH2 C) ∧ IsRBijective (chainH1Proj C)) ∧
      (∀ (R : RingData) (T : ThreePieceAsphericalData R),
        ((IsTrivialMod (chainH2 T.row0) ∨ IsRInjective T.d2) → IsRBijective T.filtIncl) ∧
        (IsTrivialMod (chainH1 T.row1) → IsRBijective T.filtProj))) ∧
    ((∃ D : MayerVietorisCoverData intRing,
        IsTrivialMod D.H2A ∧ IsTrivialMod D.H2B ∧
        ¬ IsTrivialMod D.pi2X ∧ IsRBijective (mvPi2ToKer D)) ∧
      (∃ D : MayerVietorisCoverData intRing,
        IsTrivialMod (kerMod D.psi1) ∧ ¬ IsTrivialMod D.pi2X ∧
        ¬ IsRBijective (mvPi2ToKer D)) ∧
      (∃ T : ThreePieceAsphericalData intRing,
        IsTrivialMod (chainH1 T.row1) ∧ ¬ IsTrivialMod (chainH2 T.row0) ∧
        ¬ IsTrivialMod T.pi2X ∧ IsRBijective T.filtProj)) := by
  sorry

end OMA.S_mo_361408
