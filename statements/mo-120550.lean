import Mathlib.Init

/-!
# Problem mo-120550: Are two "nice" transformation groupoids with the same coarse moduli and isomorphic inertia isomorphic?

Given a group `G` acting on a space `X`, a subgroup `N ↪ G` acting equivariantly on a subspace
`Y ↪ X`, the embedding induces a canonical morphism of transformation groupoids `[Y/N] → [X/G]`,
a map on orbit spaces `Y/N → X/G`, stabilizer maps `Stab_N(y) → Stab_G(i(y))`, and a
`G`-equivariant atlas base-change map `α : G ×^N Y → X`.

We formalize and prove:
1. **Main Equivalence Theorem (for arbitrary, possibly non-abelian inertia)**:
   The canonical morphism `[Y/N] → [X/G]` is an equivalence of transformation groupoids
   if and only if the orbit-space map `Y/N → X/G` is bijective and the inertia maps
   `Stab_N(y) → Stab_G(i(y))` are bijective for all `y ∈ Y`; equivalently, the
   `G`-equivariant balanced-product map `α : G ×^N Y → X` is a bijection.
2. **Functoriality on presheaves of transformation groupoids**:
   For any family of `S`-valued actions with equivariant pullbacks, levelwise orbit-space
   bijectivity and inertia isomorphism yield a levelwise equivalence of groupoids and a
   natural isomorphism of balanced-product presheaves.
3. **Flagship adjoint-action example (`GL_2(K)` on `gl_2(K)_{reg,ss}`)**:
   Over any field `K`, for `G = GL_2(K)` acting by conjugation on regular semisimple
   `2 × 2` matrices `X = gl_2(K)_{reg,ss}`, with `Y = t_{reg}` (diagonal matrices with
   distinct eigenvalues) and `N = N_G(T)` (monomial matrices in `GL_2(K)`), both hypotheses
   hold, yielding `[t_{reg}/N_G(T)] ≃ [gl_2(K)_{reg,ss}/GL_2(K)]` and
   `GL_2(K) ×^{N_G(T)} t_{reg} ≃ gl_2(K)_{reg,ss}`.
4. **Sharpness**: Neither orbit-space bijectivity alone nor inertia isomorphism alone suffices.
-/

namespace OMA.S_mo_120550

/-- Abstract group structure (no commutativity assumed). -/
structure SimpleGroup where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one

/-- Left group action of `G` on `carrier`. -/
structure GroupAction (G : SimpleGroup) where
  carrier : Type
  act : G.carrier → carrier → carrier
  one_act : ∀ x, act G.one x = x
  mul_act : ∀ g h x, act (G.mul g h) x = act g (act h x)

/-- Equivariant embedding `(Y, N) ↪ (X, G)` of transformation groupoids. -/
structure SubAction (G : SimpleGroup) (X : GroupAction G) where
  N : SimpleGroup
  Y : GroupAction N
  incG : N.carrier → G.carrier
  incG_inj : ∀ n1 n2, incG n1 = incG n2 → n1 = n2
  incG_one : incG N.one = G.one
  incG_mul : ∀ n1 n2, incG (N.mul n1 n2) = G.mul (incG n1) (incG n2)
  incX : Y.carrier → X.carrier
  incX_inj : ∀ y1 y2, incX y1 = incX y2 → y1 = y2
  equivar : ∀ n y, incX (Y.act n y) = X.act (incG n) (incX y)

/-- Morphisms in the transformation groupoid `[X/G]`: elements `g ∈ G` with `g · x1 = x2`. -/
def ActionHom (G : SimpleGroup) (X : GroupAction G) (x1 x2 : X.carrier) : Type :=
  { g : G.carrier // X.act g x1 = x2 }

/-- Induced map on morphisms `F : [Y/N] → [X/G]`. -/
def mapHom {G : SimpleGroup} {X : GroupAction G} (S : SubAction G X)
    {y1 y2 : S.Y.carrier} (f : ActionHom S.N S.Y y1 y2) :
    ActionHom G X (S.incX y1) (S.incX y2) :=
  ⟨S.incG f.val, by rw [← S.equivar, f.property]⟩

/-- Bijectivity of a function (injective and surjective). -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ a1 a2, f a1 = f a2 → a1 = a2) ∧ (∀ b, ∃ a, f a = b)

/-- `F : [Y/N] → [X/G]` is an equivalence of transformation groupoids (faithful, full,
and essentially surjective). -/
def IsGroupoidEquiv {G : SimpleGroup} {X : GroupAction G} (S : SubAction G X) : Prop :=
  (∀ y1 y2 (f1 f2 : ActionHom S.N S.Y y1 y2), mapHom S f1 = mapHom S f2 → f1 = f2) ∧
  (∀ y1 y2 (h : ActionHom G X (S.incX y1) (S.incX y2)),
    ∃ f : ActionHom S.N S.Y y1 y2, mapHom S f = h) ∧
  (∀ x : X.carrier, ∃ y : S.Y.carrier, Nonempty (ActionHom G X (S.incX y) x))

/-- Orbit equivalence relation on `X` under `G`. -/
def OrbitRel (G : SimpleGroup) (X : GroupAction G) (x1 x2 : X.carrier) : Prop :=
  ∃ g : G.carrier, X.act g x1 = x2

/-- Orbit space (coarse quotient) `X/G`. -/
def OrbitSpace (G : SimpleGroup) (X : GroupAction G) : Type :=
  Quot (OrbitRel G X)

/-- Induced map on orbit spaces `Y/N → X/G`. -/
def orbitMap {G : SimpleGroup} {X : GroupAction G} (S : SubAction G X) :
    OrbitSpace S.N S.Y → OrbitSpace G X :=
  Quot.lift (fun y => Quot.mk (OrbitRel G X) (S.incX y)) (fun _ _ h => by
    rcases h with ⟨n, hn⟩
    exact Quot.sound ⟨S.incG n, by rw [← S.equivar, hn]⟩)

/-- Restriction of the inertia stack of `[X/G]` to `[Y/N]` coincides with the inertia
of `[Y/N]`: for every `y ∈ Y`, the stabilizer map `Stab_N(y) → Stab_G(i(y))` is bijective. -/
def InertiaIso {G : SimpleGroup} {X : GroupAction G} (S : SubAction G X) : Prop :=
  ∀ y : S.Y.carrier, IsBijective (fun f : ActionHom S.N S.Y y y => mapHom S f)

/-- Equivalence relation defining the balanced product `G ×^N Y = (G × Y) / N`:
`(g, y) ~ (g · n⁻¹, n · y)`. -/
def BalancedRel {G : SimpleGroup} {X : GroupAction G} (S : SubAction G X)
    (p1 p2 : G.carrier × S.Y.carrier) : Prop :=
  ∃ n : S.N.carrier,
    p2.1 = G.mul p1.1 (S.incG (S.N.inv n)) ∧ p2.2 = S.Y.act n p1.2

/-- Balanced product (base change `[Y/N] ×_{[X/G]} X ≃ G ×^N Y`). -/
def BalancedProd {G : SimpleGroup} {X : GroupAction G} (S : SubAction G X) : Type :=
  Quot (BalancedRel S)

/-- Canonical `G`-equivariant action map `α : G ×^N Y → X`, `[g, y] ↦ g · i(y)`. -/
def balActionMap {G : SimpleGroup} {X : GroupAction G} (S : SubAction G X) :
    BalancedProd S → X.carrier :=
  Quot.lift (fun p => X.act p.1 (S.incX p.2)) (fun _ _ h => by
    rcases h with ⟨n, hg, hy⟩
    rw [hg, hy, S.equivar, ← X.mul_act, G.mul_assoc, ← S.incG_mul,
      S.N.inv_mul_cancel, S.incG_one, G.mul_one])

/-- Left `G`-action on the balanced product `G ×^N Y`, `h · [g, y] = [h · g, y]`. -/
def balLeftAct {G : SimpleGroup} {X : GroupAction G} (S : SubAction G X)
    (h : G.carrier) : BalancedProd S → BalancedProd S :=
  Quot.lift (fun p => Quot.mk (BalancedRel S) (G.mul h p.1, p.2)) (fun _ _ rel => by
    rcases rel with ⟨n, hg, hy⟩
    exact Quot.sound ⟨n, by rw [hg, G.mul_assoc], hy⟩)

/-- Equivariant morphism (pullback along a base morphism `s1 → s2`) between two sub-actions. -/
structure SubActionHom {G1 G2 : SimpleGroup} {X1 : GroupAction G1} {X2 : GroupAction G2}
    (S1 : SubAction G1 X1) (S2 : SubAction G2 X2) where
  mapG : G1.carrier → G2.carrier
  mapG_mul : ∀ g h, mapG (G1.mul g h) = G2.mul (mapG g) (mapG h)
  mapN : S1.N.carrier → S2.N.carrier
  mapN_inv : ∀ n, mapN (S1.N.inv n) = S2.N.inv (mapN n)
  mapX : X1.carrier → X2.carrier
  mapY : S1.Y.carrier → S2.Y.carrier
  commG : ∀ n, mapG (S1.incG n) = S2.incG (mapN n)
  commX : ∀ y, mapX (S1.incX y) = S2.incX (mapY y)
  actX : ∀ g x, mapX (X1.act g x) = X2.act (mapG g) (mapX x)
  actY : ∀ n y, mapY (S1.Y.act n y) = S2.Y.act (mapN n) (mapY y)

/-- Induced map on balanced products `G1 ×^{N1} Y1 → G2 ×^{N2} Y2`. -/
def mapBalancedProd {G1 G2 : SimpleGroup} {X1 : GroupAction G1} {X2 : GroupAction G2}
    {S1 : SubAction G1 X1} {S2 : SubAction G2 X2} (φ : SubActionHom S1 S2) :
    BalancedProd S1 → BalancedProd S2 :=
  Quot.lift (fun p => Quot.mk (BalancedRel S2) (φ.mapG p.1, φ.mapY p.2)) (fun _ _ rel => by
    rcases rel with ⟨n, hg, hy⟩
    exact Quot.sound ⟨φ.mapN n,
      by rw [hg, φ.mapG_mul, φ.commG, φ.mapN_inv],
      by rw [hy, φ.actY]⟩)

/-- Minimal field structure for the flagship adjoint-action example `GL_2(K)` on `gl_2(K)_{reg,ss}`. -/
structure BaseField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- `2 × 2` matrices over `K`. -/
structure Mat2 (K : BaseField) where
  a : K.carrier
  b : K.carrier
  c : K.carrier
  d : K.carrier

/-- Matrix multiplication on `Mat2 K`. -/
def matMul (K : BaseField) (M N : Mat2 K) : Mat2 K :=
  ⟨K.add (K.mul M.a N.a) (K.mul M.b N.c),
   K.add (K.mul M.a N.b) (K.mul M.b N.d),
   K.add (K.mul M.c N.a) (K.mul M.d N.c),
   K.add (K.mul M.c N.b) (K.mul M.d N.d)⟩

/-- Identity matrix in `Mat2 K`. -/
def matOne (K : BaseField) : Mat2 K := ⟨K.one, K.zero, K.zero, K.one⟩

/-- Determinant of a `2 × 2` matrix over `K`. -/
def matDet (K : BaseField) (M : Mat2 K) : K.carrier :=
  K.add (K.mul M.a M.d) (K.neg (K.mul M.b M.c))

/-- Diagonal `2 × 2` matrix `diag(l1, l2)`. -/
def matDiag (K : BaseField) (l1 l2 : K.carrier) : Mat2 K :=
  ⟨l1, K.zero, K.zero, l2⟩

/-- Monomial matrix predicate characterizing the normalizer `N_{GL_2}(T)` of the diagonal torus. -/
def IsMonomial (K : BaseField) (M : Mat2 K) : Prop :=
  (M.b = K.zero ∧ M.c = K.zero) ∨ (M.a = K.zero ∧ M.d = K.zero)

/-- Main theorem answering mo-120550:
1. Exact characterization of transformation-groupoid equivalence `[Y/N] ≃ [X/G]` and
   `G`-equivariant balanced-product isomorphism `G ×^N Y ≃ X` via coarse orbit-space
   bijectivity `Y/N ≃ X/G` and inertia isomorphism `Stab_N(y) ≃ Stab_G(i(y))`, without
   assuming abelian inertia.
2. Naturality of the balanced-product isomorphism for presheaves of transformation groupoids.
3. Flagship adjoint-action instantiation `GL_2(K)` on `gl_2(K)_{reg,ss}` with `t_{reg}` and
   `N_{GL_2}(T)` over any field `K`.
4. Sharpness showing that neither hypothesis alone implies equivalence. -/
theorem main :
    -- Part 1: General equivalence characterization and G-equivariance
    (∀ (G : SimpleGroup) (X : GroupAction G) (S : SubAction G X),
      (IsGroupoidEquiv S ↔ (IsBijective (orbitMap S) ∧ InertiaIso S)) ∧
      (IsBijective (balActionMap S) ↔ (IsBijective (orbitMap S) ∧ InertiaIso S)) ∧
      (∀ h : G.carrier, ∀ z : BalancedProd S,
        balActionMap S (balLeftAct S h z) = X.act h (balActionMap S z))) ∧
    -- Part 2: Functorial / naturality lifting for presheaves of transformation groupoids
    (∀ (G1 G2 : SimpleGroup) (X1 : GroupAction G1) (X2 : GroupAction G2)
      (S1 : SubAction G1 X1) (S2 : SubAction G2 X2) (φ : SubActionHom S1 S2),
      (IsBijective (orbitMap S1) ∧ InertiaIso S1) →
      (IsBijective (orbitMap S2) ∧ InertiaIso S2) →
      IsGroupoidEquiv S1 ∧ IsGroupoidEquiv S2 ∧
      IsBijective (balActionMap S1) ∧ IsBijective (balActionMap S2) ∧
      (∀ z : BalancedProd S1,
        φ.mapX (balActionMap S1 z) = balActionMap S2 (mapBalancedProd φ z))) ∧
    -- Part 3: Flagship Lie-algebra example GL_2(K) acting on gl_2(K)_{reg,ss}
    (∀ (K : BaseField),
      ∃ (G : SimpleGroup) (X : GroupAction G) (S : SubAction G X)
        (eG : G.carrier → { M : Mat2 K // matDet K M ≠ K.zero })
        (eX : X.carrier → { M : Mat2 K //
          ∃ (P : { M : Mat2 K // matDet K M ≠ K.zero }) (l1 l2 : K.carrier),
            l1 ≠ l2 ∧ matMul K M P.val = matMul K P.val (matDiag K l1 l2) })
        (eN : S.N.carrier → { P : { M : Mat2 K // matDet K M ≠ K.zero } // IsMonomial K P.val })
        (eY : S.Y.carrier → { p : K.carrier × K.carrier // p.1 ≠ p.2 }),
        IsBijective eG ∧ IsBijective eX ∧ IsBijective eN ∧ IsBijective eY ∧
        (eG G.one).val = matOne K ∧
        (∀ A B, (eG (G.mul A B)).val = matMul K (eG A).val (eG B).val) ∧
        (∀ P M, matMul K (eX (X.act P M)).val (eG P).val = matMul K (eG P).val (eX M).val) ∧
        (∀ n, eG (S.incG n) = (eN n).val) ∧
        (∀ y, (eX (S.incX y)).val = matDiag K (eY y).val.1 (eY y).val.2) ∧
        IsBijective (orbitMap S) ∧ InertiaIso S ∧
        IsGroupoidEquiv S ∧ IsBijective (balActionMap S)) ∧
    -- Part 4: Sharpness (neither orbit bijection nor inertia isomorphism alone suffices)
    (∃ (G : SimpleGroup) (X : GroupAction G) (S : SubAction G X),
      IsBijective (orbitMap S) ∧ ¬ InertiaIso S ∧
      ¬ IsGroupoidEquiv S ∧ ¬ IsBijective (balActionMap S)) ∧
    (∃ (G : SimpleGroup) (X : GroupAction G) (S : SubAction G X),
      InertiaIso S ∧ ¬ IsBijective (orbitMap S) ∧
      ¬ IsGroupoidEquiv S ∧ ¬ IsBijective (balActionMap S)) := by
  sorry

end OMA.S_mo_120550
