import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# MathOverflow 386859: Surjectivity of $L^2_{\mathrm{cont}}$ onto the Direct Integral Representation $\mathscr{L}$

In Gelbart--Jacquet's Corvallis article *Forms of $\operatorname{GL}(2)$ from the analytic point
of view*, the continuous intertwining operator
$$\Phi : V_{\mathrm{cusp}}^\perp \to \mathscr{L}$$
maps the orthogonal complement of cusp forms into the direct-integral Hilbert space representation
$\mathscr{L}$ of sections $a : i\mathbb{R} \to \bigcup_y \mathbf{H}(iy)$ satisfying the functional
equation $M(iy)[a(iy)] = a(-iy)$ and finite $L^2$-norm. Its kernel is the residual space
$V_{\mathrm{sp}}$, its restriction to $V_{\mathrm{cont}} = V_{\mathrm{sp}}^\perp$ is a unitary
embedding, and on pseudo-Eisenstein series $F_f$ it acts by symmetrizing the Mellin transform:
$$\Phi(F_f)(iy) = \frac{1}{2}\bigl(\hat{f}(iy) + M(-iy)\hat{f}(-iy)\bigr).$$

This formalization establishes from first principles why $\Phi$ is surjective onto $\mathscr{L}$
(and hence $\Phi|_{V_{\mathrm{cont}}} : V_{\mathrm{cont}} \xrightarrow{\sim} \mathscr{L}$ is a
$G$-equivariant unitary isomorphism of Hilbert space representations):
1. The symmetrization operator $P(h) = \frac{1}{2}(h + J h)$ induced by the unitary intertwining
   involution $(J h)(iy) = M(-iy)[h(-iy)]$ is a $G$-equivariant, self-adjoint, idempotent,
   contractive orthogonal projection from the ambient direct integral $\widetilde{\mathscr{L}}$
   onto $\mathscr{L} = \{a \in \widetilde{\mathscr{L}} \mid \forall y,\, M(iy)[a(iy)] = a(-iy)\}$.
2. Because the Mellin transforms of compactly supported functions are dense in
   $\widetilde{\mathscr{L}}$ and $P$ is a contractive surjection onto $\mathscr{L}$, the image
   $\operatorname{im}(\Phi)$ is dense in $\mathscr{L}$ (equivalently,
   $\operatorname{im}(\Phi)^\perp \cap \mathscr{L} = \{0\}$).
3. By Hilbert-space orthogonal decomposition $V_{\mathrm{cusp}}^\perp = V_{\mathrm{sp}} \oplus
   V_{\mathrm{cont}}$ and completeness of $V_{\mathrm{cont}}$, the isometric image
   $\operatorname{im}(\Phi) = \operatorname{im}(\Phi|_{V_{\mathrm{cont}}})$ is closed in
   $\mathscr{L}$; combining closedness and density yields surjectivity of $\Phi$ and a unitary
   $G$-equivariant isomorphism $V_{\mathrm{cont}} \xrightarrow{\sim} \mathscr{L}$.
4. A concrete non-degenerate instantiation demonstrates that all hypotheses are jointly satisfiable
   with nontrivial spectral involution, intertwining operator, residual space $V_{\mathrm{sp}}$,
   continuous space $V_{\mathrm{cont}}$, and invariant/anti-invariant direct-integral subspaces.
-/

namespace OMA.S_mo_386859

/-- Complex numbers constructed from pairs of real numbers. -/
structure Cpx where
  re : ℝ
  im : ℝ

/-- Additive identity in `Cpx`. -/
def Cpx.zero : Cpx := ⟨0, 0⟩

/-- Multiplicative identity in `Cpx`. -/
def Cpx.one : Cpx := ⟨1, 0⟩

/-- Real scalar `1 / 2` in `Cpx`. -/
noncomputable def Cpx.half : Cpx := ⟨1 / 2, 0⟩

/-- Complex addition. -/
def Cpx.add (z w : Cpx) : Cpx := ⟨z.re + w.re, z.im + w.im⟩

/-- Complex negation. -/
def Cpx.neg (z : Cpx) : Cpx := ⟨-z.re, -z.im⟩

/-- Complex multiplication. -/
def Cpx.mul (z w : Cpx) : Cpx := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Complex conjugation. -/
def Cpx.conj (z : Cpx) : Cpx := ⟨z.re, -z.im⟩

/-- A complex Hilbert space: a complex vector space with a positive-definite Hermitian inner
product that is complete with respect to the induced squared-norm metric. -/
structure ComplexHilbert where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Cpx → Carrier → Carrier
  inner : Carrier → Carrier → Cpx
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul Cpx.one x = x
  mul_smul : ∀ a b x, smul (Cpx.mul a b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (Cpx.add a b) x = add (smul a x) (smul b x)
  inner_add_left : ∀ x y z, inner (add x y) z = Cpx.add (inner x z) (inner y z)
  inner_smul_left : ∀ a x y, inner (smul a x) y = Cpx.mul a (inner x y)
  inner_conj_symm : ∀ x y, inner y x = Cpx.conj (inner x y)
  inner_self_re_nonneg : ∀ x, 0 ≤ (inner x x).re
  inner_self_im_zero : ∀ x, (inner x x).im = 0
  inner_self_eq_zero_iff : ∀ x, (inner x x).re = 0 ↔ x = zero
  complete : ∀ u : Nat → Carrier,
    (∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      (inner (add (u m) (neg (u n))) (add (u m) (neg (u n)))).re < ε) →
    ∃ x : Carrier, ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      (inner (add (u n) (neg x)) (add (u n) (neg x))).re < ε

/-- Subtraction in a complex Hilbert space. -/
def ComplexHilbert.sub (H : ComplexHilbert) (x y : H.Carrier) : H.Carrier :=
  H.add x (H.neg y)

/-- Squared norm `‖x‖² = Re ⟨x, x⟩` in a complex Hilbert space. -/
def ComplexHilbert.normSq (H : ComplexHilbert) (x : H.Carrier) : ℝ :=
  (H.inner x x).re

/-- Convergence of a sequence `u` to `x` in squared norm. -/
def ConvergesTo (H : ComplexHilbert) (u : Nat → H.Carrier) (x : H.Carrier) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → H.normSq (H.sub (u n) x) < ε

/-- Density of a subset `S` in `H`. -/
def IsDense (H : ComplexHilbert) (S : H.Carrier → Prop) : Prop :=
  ∀ x : H.Carrier, ∀ ε : ℝ, 0 < ε → ∃ s : H.Carrier, S s ∧ H.normSq (H.sub x s) < ε

/-- Sequential closedness of a subset `S` in `H`. -/
def IsClosed (H : ComplexHilbert) (S : H.Carrier → Prop) : Prop :=
  ∀ (u : Nat → H.Carrier) (x : H.Carrier), (∀ n, S (u n)) → ConvergesTo H u x → S x

/-- Orthogonal complement `S⊥` of a subset `S` in `H`. -/
def OrthComplement (H : ComplexHilbert) (S : H.Carrier → Prop) (x : H.Carrier) : Prop :=
  ∀ s : H.Carrier, S s → H.inner x s = Cpx.zero

/-- A unitary linear action of a type `G` on a complex Hilbert space `H`
(each `act g` is a surjective linear isometry). -/
structure UnitaryRep (G : Type) (H : ComplexHilbert) where
  act : G → H.Carrier → H.Carrier
  act_add : ∀ g x y, act g (H.add x y) = H.add (act g x) (act g y)
  act_smul : ∀ g a x, act g (H.smul a x) = H.smul a (act g x)
  act_inner : ∀ g x y, H.inner (act g x) (act g y) = H.inner x y
  act_surj : ∀ g y, ∃ x, act g x = y

/-- Ambient direct-integral Hilbert space representation `Ltilde` with fiberwise evaluation on
spectral parameter space `I`, spectral involution `negI`, fiberwise intertwining operators
`M(y) : Fiber → Fiber` satisfying `M(-y) ∘ M(y) = id`, and the induced global unitary
intertwining operator `(J h)(y) = M(-y)[h(-y)]`. -/
structure DirectIntegralSystem (G : Type) where
  Ltilde : ComplexHilbert
  rep : UnitaryRep G Ltilde
  I : Type
  negI : I → I
  negI_negI : ∀ y, negI (negI y) = y
  Fiber : Type
  eval : Ltilde.Carrier → I → Fiber
  eval_inj : ∀ a b, (∀ y, eval a y = eval b y) → a = b
  M : I → Fiber → Fiber
  M_involution : ∀ y v, M (negI y) (M y v) = v
  J : Ltilde.Carrier → Ltilde.Carrier
  eval_J : ∀ h y, eval (J h) y = M (negI y) (eval h (negI y))
  J_add : ∀ h₁ h₂, J (Ltilde.add h₁ h₂) = Ltilde.add (J h₁) (J h₂)
  J_smul : ∀ c h, J (Ltilde.smul c h) = Ltilde.smul c (J h)
  J_inner : ∀ h₁ h₂, Ltilde.inner (J h₁) (J h₂) = Ltilde.inner h₁ h₂
  J_equivariant : ∀ g h, J (rep.act g h) = rep.act g (J h)

/-- Membership in the invariant direct-integral subrepresentation `mathscr L`:
`a ∈ mathscr L` iff `M(iy)[a(iy)] = a(-iy)` for every spectral parameter `y`. -/
def InL {G : Type} (S : DirectIntegralSystem G) (a : S.Ltilde.Carrier) : Prop :=
  ∀ y : S.I, S.M y (S.eval a y) = S.eval a (S.negI y)

/-- The Gelbart--Jacquet symmetrization operator `P(h) = (1/2)(h + J h)`, whose value at `y`
is `(1/2)(h(y) + M(-y) h(-y))`. -/
noncomputable def symmetrize {G : Type} (S : DirectIntegralSystem G) (h : S.Ltilde.Carrier) :
    S.Ltilde.Carrier :=
  S.Ltilde.smul Cpx.half (S.Ltilde.add h (S.J h))

/-- Full Gelbart--Jacquet setup for the continuous intertwining operator
`Phi : V_cusp^⊥ → mathscr L`:
- `Phi` is a bounded `G`-equivariant linear operator into `mathscr L`;
- `Phi` is an isometry on `V_cont = (ker Phi)^⊥`;
- the Mellin transforms `MellinImages` are dense in `Ltilde`;
- for every Mellin transform `h`, there is a pseudo-Eisenstein series `F ∈ V_cusp^⊥` with
  `Phi(F) = symmetrize h = (1/2)(h + J h)`. -/
structure GelbartJacquetSetup (G : Type) extends DirectIntegralSystem G where
  Vperp : ComplexHilbert
  repV : UnitaryRep G Vperp
  Phi : Vperp.Carrier → Ltilde.Carrier
  Phi_add : ∀ u v, Phi (Vperp.add u v) = Ltilde.add (Phi u) (Phi v)
  Phi_smul : ∀ c v, Phi (Vperp.smul c v) = Ltilde.smul c (Phi v)
  Phi_equivariant : ∀ g v, Phi (repV.act g v) = rep.act g (Phi v)
  Phi_mem_L : ∀ v, InL toDirectIntegralSystem (Phi v)
  Phi_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, Ltilde.normSq (Phi v) ≤ C * Vperp.normSq v
  Phi_isometry_on_Vcont : ∀ v,
    OrthComplement Vperp (fun w => Phi w = Ltilde.zero) v →
    Ltilde.normSq (Phi v) = Vperp.normSq v
  MellinImages : Ltilde.Carrier → Prop
  mellin_dense : IsDense Ltilde MellinImages
  pseudo_eisenstein_formula : ∀ h, MellinImages h →
    ∃ F : Vperp.Carrier, Phi F = symmetrize toDirectIntegralSystem h

/-- The residual/special kernel `V_sp = ker Phi`. -/
def Vsp {G : Type} (S : GelbartJacquetSetup G) (v : S.Vperp.Carrier) : Prop :=
  S.Phi v = S.Ltilde.zero

/-- The continuous spectrum subspace `V_cont = V_sp^⊥`. -/
def Vcont {G : Type} (S : GelbartJacquetSetup G) (v : S.Vperp.Carrier) : Prop :=
  OrthComplement S.Vperp (Vsp S) v

/-- The image `im(Phi)` in `Ltilde`. -/
def InRangePhi {G : Type} (S : GelbartJacquetSetup G) (a : S.Ltilde.Carrier) : Prop :=
  ∃ v : S.Vperp.Carrier, S.Phi v = a

/-- Main theorem answering MathOverflow 386859:
1. For every `DirectIntegralSystem G`, `symmetrize` is a `G`-equivariant, self-adjoint,
   idempotent, contractive orthogonal projection from `Ltilde` onto the closed subspace
   `InL S = {a | ∀ y, M(y)(a(y)) = a(-y)}`.
2. For every `GelbartJacquetSetup G`, the image `im(Phi)` is dense in `InL S` (and has trivial
   orthogonal complement inside `InL S`).
3. For every `GelbartJacquetSetup G`, `Vperp = Vsp ⊕ Vcont`, `im(Phi)` is closed in `Ltilde`,
   `Phi` is surjective onto `InL S`, and `Phi|_{Vcont} : Vcont → InL S` is a `G`-equivariant
   unitary isomorphism (bijective, inner-product-preserving, `G`-equivariant).
4. There exists a concrete non-degenerate `GelbartJacquetSetup` with nontrivial spectral
   involution, nontrivial intertwining operator `M`, nontrivial residual kernel `Vsp`,
   nontrivial continuous subspace `Vcont`, nontrivial `InL`, and nontrivial complement of `InL`. -/
theorem main :
    (∀ (G : Type) (S : DirectIntegralSystem G),
      (∀ h, InL S (symmetrize S h)) ∧
      (∀ a, InL S a → symmetrize S a = a) ∧
      (∀ h, symmetrize S (symmetrize S h) = symmetrize S h) ∧
      (∀ h₁ h₂, S.Ltilde.inner (symmetrize S h₁) h₂ = S.Ltilde.inner h₁ (symmetrize S h₂)) ∧
      (∀ h, S.Ltilde.normSq (symmetrize S h) ≤ S.Ltilde.normSq h) ∧
      (∀ g h, symmetrize S (S.rep.act g h) = S.rep.act g (symmetrize S h)) ∧
      IsClosed S.Ltilde (InL S)) ∧
    (∀ (G : Type) (S : GelbartJacquetSetup G),
      (∀ a, InL S.toDirectIntegralSystem a → ∀ ε : ℝ, 0 < ε →
        ∃ F : S.Vperp.Carrier, S.Ltilde.normSq (S.Ltilde.sub a (S.Phi F)) < ε) ∧
      (∀ a, InL S.toDirectIntegralSystem a → OrthComplement S.Ltilde (InRangePhi S) a →
        a = S.Ltilde.zero)) ∧
    (∀ (G : Type) (S : GelbartJacquetSetup G),
      (∀ v : S.Vperp.Carrier, ∃ w c : S.Vperp.Carrier,
        Vsp S w ∧ Vcont S c ∧ v = S.Vperp.add w c) ∧
      IsClosed S.Ltilde (InRangePhi S) ∧
      (∀ a, InL S.toDirectIntegralSystem a → ∃ v : S.Vperp.Carrier, S.Phi v = a) ∧
      (∀ a, InL S.toDirectIntegralSystem a →
        ∃ v : S.Vperp.Carrier, Vcont S v ∧ S.Phi v = a ∧
          ∀ v', Vcont S v' → S.Phi v' = a → v' = v) ∧
      (∀ v₁ v₂, Vcont S v₁ → Vcont S v₂ →
        S.Ltilde.inner (S.Phi v₁) (S.Phi v₂) = S.Vperp.inner v₁ v₂) ∧
      (∀ g v, Vcont S v → Vcont S (S.repV.act g v) ∧
        S.Phi (S.repV.act g v) = S.rep.act g (S.Phi v))) ∧
    (∃ (G : Type) (S : GelbartJacquetSetup G),
      (∃ y : S.I, S.negI y ≠ y) ∧
      (∃ (y : S.I) (f : S.Fiber), S.M y f ≠ f) ∧
      (∃ v : S.Vperp.Carrier, Vsp S v ∧ v ≠ S.Vperp.zero) ∧
      (∃ v : S.Vperp.Carrier, Vcont S v ∧ v ≠ S.Vperp.zero) ∧
      (∃ a : S.Ltilde.Carrier, InL S.toDirectIntegralSystem a ∧ a ≠ S.Ltilde.zero) ∧
      (∃ h : S.Ltilde.Carrier, ¬ InL S.toDirectIntegralSystem h)) := by
  sorry

end OMA.S_mo_386859
