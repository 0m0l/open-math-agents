import Mathlib.LinearAlgebra.Prod

/-!
# Problem mo-511026: Relative Hochschild Homology of Proper dg Categories and Shift Duality

In Brav and Dyckerhoff's *Relative Calabi–Yau structures* (arXiv:1606.00619, Section 4.1),
for a dg functor `F : A → B` between proper dg categories, the relative Hochschild complex is
defined as the cofiber `CC(B, A) := cofib(CC(A) → CC(B))`. Starting from a morphism
`CC(B, A) → k[-n]`, adjunction gives `k[n] → CC(B, A)*`, and composing with
`CC(B, A)* → CC(B)* ≃ RHom_{B^e}(B, B*)` yields a morphism `B[n] → B*` rather than `B[n - 1] → B*`,
whereas Brav–Dyckerhoff extract `B[n - 1] → B*` (and in the smooth/left case `k[n] → NC(B, A)`
genuinely yields the `(n - 1)` shift).

We formalize `ℤ`-graded cochain complexes of modules over an arbitrary commutative ring `k`
(and over arbitrary `k`-algebras `R`, modeling `B^e`), with Koszul-signed shifts `X[m]`,
`k`-linear duals `X* = Hom_k(X, k)`, mapping cones `cofib(f)`, homotopy fibers `fib(f)`,
chain homotopies, and internal Hom complexes `Hom_R(M, N)`, and prove from first principles:
1. **Exact Cofiber–Fiber Duality (Zero Shift)**: `cofib(f)* ≅ fib(f*)` strictly, intertwining
   `j* : cofib(f)* → B*` with the canonical projection `fib(f*) → B*`; meanwhile
   `fib(f) ≅ cofib(f)[-1]` and `(X[m])* ≅ X*[-m]`.
2. **Exact Shift of `cofib(f) → k[-n]` (Confirming the OP's Calculation)**:
   `Hom(cofib(f), k[-n]) ≃ Hom(k[n], cofib(f)*)` is in canonical bijection with pairs
   `(ξ : k[n] → B*, h : f* ∘ ξ ≃ 0)` — shift `n`, not `n - 1`.
3. **Origin of the `n - 1` Shift (`fib(f) → k[-n]` ⇔ `cofib(f) → k[1 - n]`)**:
   Both `Hom(fib(f), k[-n])` and `Hom(cofib(f), k[1 - n])` are in canonical bijection with pairs
   `(ξ : k[n - 1] → B*, h : f* ∘ ξ ≃ 0)` — shift `n - 1`.
4. **Zero-Functor Boundary Test (`f : A → 0`)**:
   `cofib(A → 0) ≅ A[1]` shifts `Hom(cofib(A → 0), k[-n]) ≃ Hom(A, k[-(n + 1)])`, whereas
   `fib(A → 0) ≅ A` recovers `Hom(fib(A → 0), k[-n]) ≃ Hom(A, k[-n])`.
5. **Contrast with the Smooth / Left Case (`k[n] → cofib(f)`)**:
   Without dualizing, `Hom(k[n], cofib(f))` IS in canonical bijection with pairs
   `(η : k[n - 1] → A, h : f ∘ η ≃ 0)`, and `cofib(0 → B) ≅ B`.
6. **Bimodule Hom-Complex Adjunction and Explicit Non-Nullhomotopic Separation**:
   For any `k`-algebra `R` and `R`-module complexes `M, N`,
   `Hom_{Ch(k)}(k[m], Hom_R(M, N)) ≃ Hom_{Ch(R)}(M[m], N)`. Moreover, for any nontrivial `k`,
   explicit proper complexes witness that `cofib(f) → k[-n]` yields a non-nullhomotopic map
   `k[n] → B*` while every map `k[n - 1] → B*` is zero (and `cofib(A → 0) → k[-n]` is zero
   while `fib(A → 0) → k[-n]` is non-nullhomotopic).
-/

namespace OMA.S_mo_511026

/-- The Koszul sign `(-1)^n ∈ {1, -1}` for an integer degree `n`. -/
def koszulSign (n : ℤ) : ℤ :=
  if n % 2 = 0 then 1 else -1

/-- A `ℤ`-graded cochain complex of `R`-modules with degree-`+1` differential `d` satisfying
`d ∘ d = 0`. -/
structure CochainComplex (R : Type) [Ring R] where
  obj : ℤ → Type
  [addCommGroup : ∀ i, AddCommGroup (obj i)]
  [module : ∀ i, Module R (obj i)]
  d : ∀ (i j : ℤ), i + 1 = j → obj i →ₗ[R] obj j
  d_comp_d : ∀ (i j l : ℤ) (hij : i + 1 = j) (hjl : j + 1 = l) (x : obj i),
    d j l hjl (d i j hij x) = 0

instance instAddCommGroupObj {R : Type} [Ring R] (X : CochainComplex R) (i : ℤ) :
    AddCommGroup (X.obj i) :=
  X.addCommGroup i

instance instModuleObj {R : Type} [Ring R] (X : CochainComplex R) (i : ℤ) :
    Module R (X.obj i) :=
  X.module i

/-- Transport along a degree equality `i = j` in a cochain complex. -/
def castObj {R : Type} [Ring R] (X : CochainComplex R) {i j : ℤ} (h : i = j) :
    X.obj i →ₗ[R] X.obj j :=
  h ▸ LinearMap.id

/-- A degree-`0` cochain map between cochain complexes of `R`-modules. -/
structure ChainMap {R : Type} [Ring R] (X Y : CochainComplex R) where
  f : ∀ i, X.obj i →ₗ[R] Y.obj i
  comm : ∀ (i j : ℤ) (h : i + 1 = j) (x : X.obj i),
    Y.d i j h (f i x) = f j (X.d i j h x)

/-- Composition of cochain maps. -/
def compChainMap {R : Type} [Ring R] {X Y Z : CochainComplex R}
    (g : ChainMap Y Z) (f : ChainMap X Y) : ChainMap X Z where
  f i := (g.f i).comp (f.f i)
  comm i j h x := by
    change Z.d i j h (g.f i (f.f i x)) = g.f j (f.f j (X.d i j h x))
    rw [g.comm, f.comm]

/-- The zero cochain map between any two cochain complexes. -/
def zeroChainMap {R : Type} [Ring R] (X Y : CochainComplex R) : ChainMap X Y where
  f _ := 0
  comm i j h x := by simp

/-- A strict isomorphism of cochain complexes. -/
structure ChainIso {R : Type} [Ring R] (X Y : CochainComplex R) where
  toFun : ChainMap X Y
  invFun : ChainMap Y X
  left_inv : ∀ i x, invFun.f i (toFun.f i x) = x
  right_inv : ∀ i y, toFun.f i (invFun.f i y) = y

/-- A chain homotopy `f ≃ g` between cochain maps `X → Y`: a family of degree-`-1` maps
`h_i : X^i → Y^{i-1}` satisfying `f - g = d_Y ∘ h + h ∘ d_X`. -/
structure ChainHomotopy {R : Type} [Ring R] {X Y : CochainComplex R}
    (f g : ChainMap X Y) where
  h : ∀ (i j : ℤ), j + 1 = i → X.obj i →ₗ[R] Y.obj j
  homotopy : ∀ (i j l : ℤ) (hji : j + 1 = i) (hil : i + 1 = l) (x : X.obj i),
    f.f i x - g.f i x = Y.d j i hji (h i j hji x) + h l i hil (X.d i l hil x)

/-- The zero cochain complex over `R`. -/
def zeroComplex (R : Type) [Ring R] : CochainComplex R where
  obj _ := PEmpty → R
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d _ _ _ := 0
  d_comp_d _ _ _ _ _ _ := rfl

/-- The shifted ground complex `k[m]`, concentrated in cohomological degree `-m` with value `k`. -/
def sphereComplex (k : Type) [CommRing k] (m : ℤ) : CochainComplex k where
  obj i := PLift (i + m = 0) → k
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d _ _ _ := 0
  d_comp_d _ _ _ _ _ _ := rfl

/-- The Koszul-signed shift `X[m]` of a cochain complex: `(X[m])^i = X^{i + m}` and
`d_{X[m]}^i = (-1)^m d_X^{i + m}`. -/
def shiftComplex {R : Type} [Ring R] (X : CochainComplex R) (m : ℤ) : CochainComplex R where
  obj i := X.obj (i + m)
  addCommGroup i := X.addCommGroup (i + m)
  module i := X.module (i + m)
  d i j h := koszulSign m • X.d (i + m) (j + m) (by omega)
  d_comp_d i j l hij hjl x := by
    simp only [LinearMap.smul_apply, map_zsmul, X.d_comp_d, smul_zero]

/-- The `k`-linear dual cochain complex `X* = Hom_k(X, k)`: `(X*)^i = Hom_k(X^{-i}, k)` with
differential `(d_{X*}^i φ)(x) = -(-1)^i φ(d_X^{-i-1}(x))`. -/
def dualComplex {k : Type} [CommRing k] (X : CochainComplex k) : CochainComplex k where
  obj i := X.obj (-i) →ₗ[k] k
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d i j h :=
    { toFun := fun φ => (-koszulSign i) • φ.comp (X.d (-j) (-i) (by omega))
      map_add' := fun φ ψ => by
        apply LinearMap.ext
        intro x
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_add]
      map_smul' := fun c φ => by
        apply LinearMap.ext
        intro x
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, RingHom.id_apply]
        exact smul_comm (-koszulSign i) c (φ (X.d (-j) (-i) (by omega) x)) }
  d_comp_d i j l hij hjl φ := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LinearMap.comp_apply,
      X.d_comp_d, map_zero, smul_zero, LinearMap.zero_apply]

/-- Contravariant action of `(-)* = Hom_k(-, k)` on cochain maps: `(f*)^i φ = φ ∘ f^{-i}`. -/
def dualMap {k : Type} [CommRing k] {A B : CochainComplex k}
    (f : ChainMap A B) : ChainMap (dualComplex B) (dualComplex A) where
  f i :=
    { toFun := fun φ => φ.comp (f.f (-i))
      map_add' := fun φ ψ => by apply LinearMap.ext; intro x; rfl
      map_smul' := fun c φ => by apply LinearMap.ext; intro x; rfl }
  comm i j h φ := by
    let φ' : B.obj (-i) →ₗ[k] k := φ
    apply LinearMap.ext
    intro a
    change (-koszulSign i) • φ' (f.f (-i) (A.d (-j) (-i) (by omega) a)) =
      (-koszulSign i) • φ' (B.d (-j) (-i) (by omega) (f.f (-j) a))
    rw [f.comm]

/-- The mapping cone (cofiber) `cofib(f)` of a cochain map `f : A → B`:
`cofib(f)^i = B^i × A^{i + 1}`, `d(b, a) = (d_B b + f(a), -d_A a)`. -/
def cofib {R : Type} [Ring R] {A B : CochainComplex R} (f : ChainMap A B) :
    CochainComplex R where
  obj i := B.obj i × A.obj (i + 1)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d i j h :=
    match j, h with
    | _, rfl =>
      { toFun := fun p => (B.d i (i + 1) rfl p.1 + f.f (i + 1) p.2,
          -A.d (i + 1) (i + 1 + 1) rfl p.2)
        map_add' := fun p q => by
          apply Prod.ext
          · simp only [Prod.fst_add, Prod.snd_add, map_add, add_add_add_comm]
          · simp only [Prod.snd_add, map_add, neg_add]
        map_smul' := fun c p => by
          apply Prod.ext
          · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]
          · simp only [Prod.smul_snd, map_smul, RingHom.id_apply, smul_neg] }
  d_comp_d i j l hij hjl p := by
    subst hij
    subst hjl
    apply Prod.ext
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_neg, B.d_comp_d, zero_add,
        Prod.fst_zero]
      rw [f.comm (i + 1) (i + 1 + 1) rfl p.2, add_neg_cancel]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, map_neg, A.d_comp_d, neg_zero, Prod.snd_zero]

/-- The canonical inclusion `j : B → cofib(f)`, `b ↦ (b, 0)`. -/
def cofibInl {R : Type} [Ring R] {A B : CochainComplex R} (f : ChainMap A B) :
    ChainMap B (cofib f) where
  f i := LinearMap.inl R (B.obj i) (A.obj (i + 1))
  comm i j h b := by
    subst h
    apply Prod.ext
    · change B.d i (i + 1) rfl b + f.f (i + 1) 0 = B.d i (i + 1) rfl b
      simp
    · change -A.d (i + 1) (i + 1 + 1) rfl 0 = 0
      simp

/-- The homotopy fiber `fib(f)` of a cochain map `f : A → B`:
`fib(f)^i = B^{i - 1} × A^i`, `d(b, a) = (-d_B b - f(a), d_A a)`. -/
def fib {R : Type} [Ring R] {A B : CochainComplex R} (f : ChainMap A B) :
    CochainComplex R where
  obj i := B.obj (i - 1) × A.obj i
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d i j h :=
    { toFun := fun p =>
        (-B.d (i - 1) (j - 1) (by omega) p.1 - castObj B (by omega) (f.f i p.2),
          A.d i j h p.2)
      map_add' := fun p q => by
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, sub_eq_add_neg,
            add_add_add_comm]
        · simp only [Prod.snd_add, map_add]
      map_smul' := fun c p => by
        apply Prod.ext
        · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub,
            smul_neg]
        · simp only [Prod.smul_snd, map_smul, RingHom.id_apply] }
  d_comp_d i j l hij hjl p := by
    apply Prod.ext
    · change -B.d (j - 1) (l - 1) (by omega)
          (-B.d (i - 1) (j - 1) (by omega) p.1 - castObj B (by omega) (f.f i p.2)) -
          castObj B (by omega) (f.f j (A.d i j hij p.2)) = 0
      have h1 : B.d (j - 1) (l - 1) (by omega) (B.d (i - 1) (j - 1) (by omega) p.1) = 0 :=
        B.d_comp_d (i - 1) (j - 1) (l - 1) (by omega) (by omega) p.1
      have hcast : ∀ (r₁ r₂ : ℤ) (hr1 : i = r₁) (hr2 : j = r₂)
          (hd : r₁ + 1 = r₂) (x : B.obj i),
          B.d r₁ r₂ hd (castObj B hr1 x) = castObj B hr2 (B.d i j hij x) := by
        intro r₁ r₂ hr1 hr2
        subst hr1
        subst hr2
        intros
        rfl
      have h2 := hcast (j - 1) (l - 1) (by omega) (by omega) (by omega) (f.f i p.2)
      rw [map_sub, map_neg, h1, neg_zero, zero_sub, neg_neg, h2, f.comm, sub_self]
    · exact A.d_comp_d i j l hij hjl p.2

/-- The canonical projection `p : fib(f) → A`, `(b, a) ↦ a`. -/
def fibProj {R : Type} [Ring R] {A B : CochainComplex R} (f : ChainMap A B) :
    ChainMap (fib f) A where
  f i := LinearMap.snd R (B.obj (i - 1)) (A.obj i)
  comm _ _ _ _ := rfl

/-- The `k`-module structure on degree-`i` maps `M → N` of `R`-module cochain complexes over a
`k`-algebra `R`. -/
instance homDegreeModule (k : Type) [CommRing k] {R : Type} [Ring R] [Algebra k R]
    (M N : CochainComplex R) (i : ℤ) :
    Module k (∀ (p q : ℤ), PLift (p + i = q) → M.obj p →ₗ[R] N.obj q) where
  smul c φ p q h :=
    { toFun := fun x => algebraMap k R c • φ p q h x
      map_add' := fun x y => by simp [smul_add]
      map_smul' := fun r x => by
        simp only [map_smul, RingHom.id_apply, smul_smul, Algebra.commutes] }
  one_smul φ := by
    funext p q h
    apply LinearMap.ext
    intro x
    change algebraMap k R 1 • φ p q h x = φ p q h x
    simp
  mul_smul c₁ c₂ φ := by
    funext p q h
    apply LinearMap.ext
    intro x
    change algebraMap k R (c₁ * c₂) • φ p q h x =
      algebraMap k R c₁ • (algebraMap k R c₂ • φ p q h x)
    simp [map_mul, mul_smul]
  smul_zero c := by
    funext p q h
    apply LinearMap.ext
    intro x
    change algebraMap k R c • (0 : N.obj q) = 0
    simp
  smul_add c φ ψ := by
    funext p q h
    apply LinearMap.ext
    intro x
    change algebraMap k R c • (φ p q h x + ψ p q h x) =
      algebraMap k R c • φ p q h x + algebraMap k R c • ψ p q h x
    simp [smul_add]
  add_smul c₁ c₂ φ := by
    funext p q h
    apply LinearMap.ext
    intro x
    change algebraMap k R (c₁ + c₂) • φ p q h x =
      algebraMap k R c₁ • φ p q h x + algebraMap k R c₂ • φ p q h x
    simp [map_add, add_smul]
  zero_smul φ := by
    funext p q h
    apply LinearMap.ext
    intro x
    change algebraMap k R 0 • φ p q h x = 0
    simp

/-- The internal Hom cochain complex `Hom_R(M, N)` of `R`-module cochain complexes over a
`k`-algebra `R` (e.g. `R = B^e` for `B`-bimodules): degree `i` consists of degree-`i` families
of `R`-linear maps `M^p → N^q` (`p + i = q`) with Koszul differential
`(d^i φ)^p = d_N ∘ φ^p - (-1)^i φ^{p + 1} ∘ d_M`. -/
def homComplex (k : Type) [CommRing k] {R : Type} [Ring R] [Algebra k R]
    (M N : CochainComplex R) : CochainComplex k where
  obj i := ∀ (p q : ℤ), PLift (p + i = q) → M.obj p →ₗ[R] N.obj q
  addCommGroup _ := inferInstance
  module i := homDegreeModule k M N i
  d i j h :=
    { toFun := fun φ p q hpq =>
        { toFun := fun x =>
            N.d (p + i) q (by have := hpq.down; omega) (φ p (p + i) ⟨rfl⟩ x) -
              koszulSign i • φ (p + 1) q ⟨by have := hpq.down; omega⟩ (M.d p (p + 1) rfl x)
          map_add' := fun x y => by
            simp only [map_add, smul_add, sub_eq_add_neg, neg_add, add_add_add_comm]
          map_smul' := fun r x => by
            simp only [map_smul, RingHom.id_apply, smul_sub, smul_comm r (koszulSign i)] }
      map_add' := fun φ ψ => by
        funext p q hpq
        apply LinearMap.ext
        intro x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, LinearMap.add_apply, map_add,
          smul_add, sub_eq_add_neg, neg_add, add_add_add_comm]
      map_smul' := fun c φ => by
        funext p q hpq
        apply LinearMap.ext
        intro x
        change N.d (p + i) q (by have := hpq.down; omega)
            (algebraMap k R c • φ p (p + i) ⟨rfl⟩ x) -
          koszulSign i • (algebraMap k R c •
            φ (p + 1) q ⟨by have := hpq.down; omega⟩ (M.d p (p + 1) rfl x)) =
          algebraMap k R c •
            (N.d (p + i) q (by have := hpq.down; omega) (φ p (p + i) ⟨rfl⟩ x) -
              koszulSign i • φ (p + 1) q ⟨by have := hpq.down; omega⟩ (M.d p (p + 1) rfl x))
        rw [map_smul, smul_sub, smul_comm (koszulSign i) (algebraMap k R c)] }
  d_comp_d i j l hij hjl φ := by
    funext p q hpq
    apply LinearMap.ext
    intro x
    change N.d (p + j) q (by have := hpq.down; omega)
        (N.d (p + i) (p + j) (by omega) (φ p (p + i) ⟨rfl⟩ x) -
          koszulSign i • φ (p + 1) (p + j) ⟨by omega⟩ (M.d p (p + 1) rfl x)) -
      koszulSign j •
        (N.d (p + 1 + i) q (by have := hpq.down; omega)
            (φ (p + 1) (p + 1 + i) ⟨rfl⟩ (M.d p (p + 1) rfl x)) -
          koszulSign i • φ (p + 1 + 1) q ⟨by have := hpq.down; omega⟩
            (M.d (p + 1) (p + 1 + 1) rfl (M.d p (p + 1) rfl x))) = 0
    simp only [map_sub, map_zsmul, N.d_comp_d, M.d_comp_d, map_zero, smul_zero, sub_zero, zero_sub]
    have hsign : koszulSign j = -koszulSign i := by
      unfold koszulSign
      split_ifs with h1 h2 h2 <;> omega
    have hmidGen : ∀ (r₁ r₂ : ℤ) (hr : r₁ = r₂) (h1 : r₁ + 1 = q) (h2 : r₂ + 1 = q)
        (e1 : p + 1 + i = r₁) (e2 : p + 1 + i = r₂),
        N.d r₁ q h1 (φ (p + 1) r₁ ⟨e1⟩ (M.d p (p + 1) rfl x)) =
        N.d r₂ q h2 (φ (p + 1) r₂ ⟨e2⟩ (M.d p (p + 1) rfl x)) := by
      intro r₁ r₂ hr; subst hr; intros; rfl
    have hmid := hmidGen (p + 1 + i) (p + j) (by omega) (by have := hpq.down; omega)
      (by have := hpq.down; omega) rfl (by omega)
    rw [hsign, hmid, neg_zsmul, sub_neg_eq_add, neg_add_cancel]

/-- Complete first-principles resolution of MO-511026 (Brav–Dyckerhoff, Section 4.1, relative
Hochschild homology of proper dg categories):
1. Strict cofiber–fiber duality `cofib(f)* ≅ fib(f*)` intertwining `j*` with `p`, together with
   `fib(f) ≅ cofib(f)[-1]` and `(X[m])* ≅ X*[-m]`.
2. Exact adjunction `Hom(X, k[-n]) ≃ Hom(k[n], X*)`, and exact bijection between
   `Hom(cofib(f), k[-n])` and pairs `(ξ : k[n] → B*, f* ∘ ξ ≃ 0)` (confirming shift `n`, not
   `n - 1`).
3. Exact bijection between `Hom(fib(f), k[-n])` (and equivalently `Hom(cofib(f), k[1 - n])`)
   and pairs `(ξ : k[n - 1] → B*, f* ∘ ξ ≃ 0)` (explaining the `n - 1` shift).
4. Zero-functor boundary test `f : A → 0`: `cofib(A → 0) ≅ A[1]` shifts to `k[-(n + 1)]`,
   while `fib(A → 0) ≅ A` recovers `Hom(A, k[-n])`.
5. Contrast with the smooth/left case: `Hom(k[n], cofib(f))` IS in bijection with pairs
   `(η : k[n - 1] → A, f ∘ η ≃ 0)`, and `cofib(0 → B) ≅ B`.
6. Bimodule Hom-complex adjunction `Hom_{Ch(k)}(k[m], Hom_R(M, N)) ≃ Hom_{Ch(R)}(M[m], N)`,
   plus explicit non-nullhomotopic separation witnesses for every nontrivial commutative ring `k`
   and every integer `n`. -/
theorem main :
  (∀ (k : Type) [CommRing k] (A B : CochainComplex k) (f : ChainMap A B),
    (∃ e : ChainIso (dualComplex (cofib f)) (fib (dualMap f)),
      ∀ i φ, (fibProj (dualMap f)).f i (e.toFun.f i φ) = (dualMap (cofibInl f)).f i φ) ∧
    Nonempty (ChainIso (fib f) (shiftComplex (cofib f) (-1))) ∧
    (∀ m : ℤ, Nonempty (ChainIso (dualComplex (shiftComplex A m))
      (shiftComplex (dualComplex A) (-m))))) ∧
  (∀ (k : Type) [CommRing k] (n : ℤ) (A B : CochainComplex k) (f : ChainMap A B),
    Nonempty (ChainMap A (sphereComplex k (-n)) ≃ ChainMap (sphereComplex k n) (dualComplex A)) ∧
    Nonempty (ChainMap (cofib f) (sphereComplex k (-n)) ≃
      Σ ξ : ChainMap (sphereComplex k n) (dualComplex B),
        ChainHomotopy (compChainMap (dualMap f) ξ)
          (zeroChainMap (sphereComplex k n) (dualComplex A)))) ∧
  (∀ (k : Type) [CommRing k] (n : ℤ) (A B : CochainComplex k) (f : ChainMap A B),
    Nonempty (ChainMap (fib f) (sphereComplex k (-n)) ≃
      Σ ξ : ChainMap (sphereComplex k (n - 1)) (dualComplex B),
        ChainHomotopy (compChainMap (dualMap f) ξ)
          (zeroChainMap (sphereComplex k (n - 1)) (dualComplex A))) ∧
    Nonempty (ChainMap (cofib f) (sphereComplex k (1 - n)) ≃
      Σ ξ : ChainMap (sphereComplex k (n - 1)) (dualComplex B),
        ChainHomotopy (compChainMap (dualMap f) ξ)
          (zeroChainMap (sphereComplex k (n - 1)) (dualComplex A)))) ∧
  (∀ (k : Type) [CommRing k] (n : ℤ) (A : CochainComplex k)
      (f₀ : ChainMap A (zeroComplex k)),
    Nonempty (ChainIso (cofib f₀) (shiftComplex A 1)) ∧
    Nonempty (ChainMap (cofib f₀) (sphereComplex k (-n)) ≃
      ChainMap A (sphereComplex k (-(n + 1)))) ∧
    Nonempty (ChainIso (fib f₀) A) ∧
    Nonempty (ChainMap (fib f₀) (sphereComplex k (-n)) ≃
      ChainMap A (sphereComplex k (-n)))) ∧
  (∀ (k : Type) [CommRing k] (n : ℤ) (A B : CochainComplex k) (f : ChainMap A B)
      (g₀ : ChainMap (zeroComplex k) B),
    Nonempty (ChainMap (sphereComplex k n) (cofib f) ≃
      Σ η : ChainMap (sphereComplex k (n - 1)) A,
        ChainHomotopy (compChainMap f η) (zeroChainMap (sphereComplex k (n - 1)) B)) ∧
    Nonempty (ChainIso (cofib g₀) B)) ∧
  (∀ (k R : Type) [CommRing k] [Ring R] [Algebra k R]
      (M N : CochainComplex R) (m : ℤ),
    Nonempty (ChainMap (sphereComplex k m) (homComplex k M N) ≃
      ChainMap (shiftComplex M m) N)) ∧
  (∀ (k : Type) [CommRing k] [Nontrivial k] (n : ℤ),
    (∃ ω : ChainMap (cofib (zeroChainMap (zeroComplex k) (sphereComplex k (-n))))
        (sphereComplex k (-n)),
      IsEmpty (ChainHomotopy ω (zeroChainMap _ _)) ∧
      IsEmpty (ChainHomotopy (compChainMap ω (cofibInl _)) (zeroChainMap _ _))) ∧
    (∀ ξ : ChainMap (sphereComplex k (n - 1)) (dualComplex (sphereComplex k (-n))),
      ξ = zeroChainMap _ _) ∧
    (∀ ω : ChainMap (cofib (zeroChainMap (sphereComplex k (-n)) (zeroComplex k)))
        (sphereComplex k (-n)),
      ω = zeroChainMap _ _) ∧
    (∃ ω : ChainMap (fib (zeroChainMap (sphereComplex k (-n)) (zeroComplex k)))
        (sphereComplex k (-n)),
      IsEmpty (ChainHomotopy ω (zeroChainMap _ _)))) := by
  sorry

end OMA.S_mo_511026
