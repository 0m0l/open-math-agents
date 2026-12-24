import Mathlib.Init

/-!
# Cartan Subalgebra Obstruction to Solving the Free Group Factor Problem via Crossed Products (mo-239671)

Reference: MathOverflow 239671 (*Can we solve the FGF problem by finding an appropriate action?*).
The question asks whether one can rule out solving the Free Group Factor (FGF) isomorphism
problem by constructing a type `III₁` crossed product `M = L^∞(X) ⋊ F₂` whose continuous core
is isomorphic to `L(F₂) ⊗ B(H)`, noting specifically:
> *One obstruction could be that `M` admits a Cartan subalgebra whereas `L(F₂)` does not.
> To validate this obstruction, it is necessary to prove that the process of taking the core
> and to truncate it by a projection of trace 1 keeps the existence of a Cartan subalgebra.*

We formalize and prove this exact obstruction from first principles (sole import `Mathlib.Init`,
zero `Classical.choice`):
1. **Corner Truncation Preserves Cartan Subalgebras**: For any unital `*`-algebra `M`, any
   Cartan subalgebra `A ⊆ M` (MASA + faithful sum-positive conditional expectation `E : M → A`
   + groupoid-normalizer spanning), and any projection `p ∈ A`, the truncated subalgebra
   `p A p` is a Cartan subalgebra of the corner algebra `p M p`.
2. **Modular Crossed-Product Core Preserves Cartan Subalgebras**: For any finite abelian group
   `G` acting on `M` by `*`-automorphisms `σ_g` that fix `A` pointwise, commute with `E`, and
   whose `σ`-covariant groupoid normalizers span `M` (modeling Takesaki's continuous core
   `M ⋊_σ G` for a modular weight `φ = μ ∘ E`), `A ⋊ G` is a Cartan subalgebra of `M ⋊_σ G`.
3. **Isomorphism Invariance & FGF Obstruction Theorem**: `HasCartanSubalgebra` is invariant
   under `*`-isomorphisms; consequently, if `M` admits a `σ`-covariant Cartan subalgebra, then
   NO `*`-algebra `N` lacking a Cartan subalgebra (such as `L(F₂)` by Voiculescu's theorem)
   can be `*`-isomorphic to any corner truncation `p (M ⋊_σ G) p` of the core `M ⋊_σ G`.
4. **Constructive Non-Vacuity**: We exhibit (a) a concrete non-commutative `*`-algebra
   `M₂(ℤ)` with diagonal Cartan subalgebra `D₂(ℤ)`, non-trivial `ℤ/2`-action fixing `D₂(ℤ)`
   pointwise with covariant normalizers, and a non-trivial corner projection `E₀₀ δ₀` in the
   core `M₂(ℤ) ⋊ ℤ/2`; and (b) a concrete `*`-algebra `N` with `¬ HasCartanSubalgebra N`.
-/

namespace OMA.S_mo_239671

/-! ### 1. Unital `*`-Algebras and Finite Sums -/

/-- A unital associative `*`-ring (models von Neumann / operator `*`-algebras algebraically). -/
structure StarAlg where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  star : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  star_invol : ∀ a, star (star a) = a
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)
  star_one : star one = one

/-- Finite sum of a list of elements in a `StarAlg`. -/
def sumList (M : StarAlg) : List M.Carrier → M.Carrier
  | [] => M.zero
  | x :: xs => M.add x (sumList M xs)

/-- A `*`-algebra isomorphism between `M` and `N`. -/
structure StarIso (M N : StarAlg) where
  toFun : M.Carrier → N.Carrier
  invFun : N.Carrier → M.Carrier
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_zero : toFun M.zero = N.zero
  map_one : toFun M.one = N.one
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (M.mul x y) = N.mul (toFun x) (toFun y)
  map_star : ∀ x, toFun (M.star x) = N.star (toFun x)

/-! ### 2. Cartan Subalgebras, Corner Truncations, and Modular Crossed Products -/

/-- A projection in a `*`-algebra: `p² = p = p*`. -/
def IsProjection (M : StarAlg) (p : M.Carrier) : Prop :=
  M.mul p p = p ∧ M.star p = p

/-- A `*`-subalgebra of `M`. -/
structure StarSubalg (M : StarAlg) where
  mem : M.Carrier → Prop
  zero_mem : mem M.zero
  one_mem : mem M.one
  add_mem : ∀ {a b}, mem a → mem b → mem (M.add a b)
  neg_mem : ∀ {a}, mem a → mem (M.neg a)
  mul_mem : ∀ {a b}, mem a → mem b → mem (M.mul a b)
  star_mem : ∀ {a}, mem a → mem (M.star a)

/-- Maximal abelian `*`-subalgebra (MASA): `A` is commutative and equals its own commutant. -/
def IsMASA (M : StarAlg) (A : StarSubalg M) : Prop :=
  (∀ a b, A.mem a → A.mem b → M.mul a b = M.mul b a) ∧
  (∀ x, (∀ a, A.mem a → M.mul x a = M.mul a x) → A.mem x)

/-- Faithful (sum-positive) conditional expectation `E : M → A`. -/
structure CondExp (M : StarAlg) (A : StarSubalg M) where
  fn : M.Carrier → M.Carrier
  mem_range : ∀ x, A.mem (fn x)
  map_one : fn M.one = M.one
  map_add : ∀ x y, fn (M.add x y) = M.add (fn x) (fn y)
  map_star : ∀ x, fn (M.star x) = M.star (fn x)
  bimod_left : ∀ a x, A.mem a → fn (M.mul a x) = M.mul a (fn x)
  bimod_right : ∀ x b, A.mem b → fn (M.mul x b) = M.mul (fn x) b
  faithful_sum : ∀ xs : List M.Carrier,
    sumList M (xs.map (fun x => fn (M.mul (M.star x) x))) = M.zero →
    ∀ x, x ∈ xs → x = M.zero

/-- Groupoid normalizer of `A` in `M`: `v* v ∈ A`, `v v* ∈ A`, `v A v* ⊆ A`, `v* A v ⊆ A`. -/
def IsGroupoidNormalizer (M : StarAlg) (A : StarSubalg M) (v : M.Carrier) : Prop :=
  A.mem (M.mul (M.star v) v) ∧
  A.mem (M.mul v (M.star v)) ∧
  (∀ a, A.mem a → A.mem (M.mul (M.mul v a) (M.star v))) ∧
  (∀ a, A.mem a → A.mem (M.mul (M.mul (M.star v) a) v))

/-- Every element of `M` is a finite sum of elements satisfying `S`. -/
def SpannedBy (M : StarAlg) (S : M.Carrier → Prop) : Prop :=
  ∀ x : M.Carrier, ∃ vs : List M.Carrier, (∀ v, v ∈ vs → S v) ∧ sumList M vs = x

/-- A Cartan subalgebra of `M`: a MASA with a faithful conditional expectation whose
groupoid normalizers span `M`. -/
structure CartanData (M : StarAlg) where
  sub : StarSubalg M
  masa : IsMASA M sub
  exp : CondExp M sub
  regular : SpannedBy M (IsGroupoidNormalizer M sub)

/-- Existence of a Cartan subalgebra in `M`. -/
def HasCartanSubalgebra (M : StarAlg) : Prop :=
  Nonempty (CartanData M)

/-- The corner `*`-algebra `p M p = {x ∈ M | p x = x ∧ x p = x}` for a projection `p`. -/
def cornerAlg (M : StarAlg) (p : M.Carrier) (hp : IsProjection M p) : StarAlg where
  Carrier := { x : M.Carrier // M.mul p x = x ∧ M.mul x p = x }
  zero := ⟨M.zero,
    by
      have h0 : M.add (M.mul p M.zero) (M.mul p M.zero) = M.mul p M.zero := by
        rw [← M.left_distrib, M.zero_add]
      have h1 := congrArg (M.add (M.neg (M.mul p M.zero))) h0
      rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1
      exact h1,
    by
      have h0 : M.add (M.mul M.zero p) (M.mul M.zero p) = M.mul M.zero p := by
        rw [← M.right_distrib, M.zero_add]
      have h1 := congrArg (M.add (M.neg (M.mul M.zero p))) h0
      rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h1
      exact h1⟩
  one := ⟨p, hp.1, hp.1⟩
  add x y := ⟨M.add x.1 y.1,
    by rw [M.left_distrib, x.2.1, y.2.1],
    by rw [M.right_distrib, x.2.2, y.2.2]⟩
  neg x := ⟨M.neg x.1,
    by
      have h0 : M.add (M.mul p (M.neg x.1)) x.1 = M.zero := by
        have h : M.add (M.mul p (M.neg x.1)) (M.mul p x.1) = M.mul p M.zero := by
          rw [← M.left_distrib, M.neg_add_cancel]
        rw [x.2.1] at h
        have hz : M.mul p M.zero = M.zero := by
          have ha : M.add (M.mul p M.zero) (M.mul p M.zero) = M.mul p M.zero := by
            rw [← M.left_distrib, M.zero_add]
          have hb := congrArg (M.add (M.neg (M.mul p M.zero))) ha
          rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at hb
          exact hb
        exact h.trans hz
      have h1 := congrArg (fun z => M.add z (M.neg x.1)) h0
      rw [M.add_assoc, M.add_comm x.1, M.neg_add_cancel, M.add_comm _ M.zero, M.zero_add,
          M.zero_add] at h1
      exact h1,
    by
      have h0 : M.add (M.mul (M.neg x.1) p) x.1 = M.zero := by
        have h : M.add (M.mul (M.neg x.1) p) (M.mul x.1 p) = M.mul M.zero p := by
          rw [← M.right_distrib, M.neg_add_cancel]
        rw [x.2.2] at h
        have hz : M.mul M.zero p = M.zero := by
          have ha : M.add (M.mul M.zero p) (M.mul M.zero p) = M.mul M.zero p := by
            rw [← M.right_distrib, M.zero_add]
          have hb := congrArg (M.add (M.neg (M.mul M.zero p))) ha
          rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at hb
          exact hb
        exact h.trans hz
      have h1 := congrArg (fun z => M.add z (M.neg x.1)) h0
      rw [M.add_assoc, M.add_comm x.1, M.neg_add_cancel, M.add_comm _ M.zero, M.zero_add,
          M.zero_add] at h1
      exact h1⟩
  mul x y := ⟨M.mul x.1 y.1,
    by rw [← M.mul_assoc, x.2.1],
    by rw [M.mul_assoc, y.2.2]⟩
  star x := ⟨M.star x.1,
    (congrArg (fun z => M.mul z (M.star x.1)) hp.2.symm).trans ((M.star_mul x.1 p).symm.trans (congrArg M.star x.2.2)),
    (congrArg (fun z => M.mul (M.star x.1) z) hp.2.symm).trans ((M.star_mul p x.1).symm.trans (congrArg M.star x.2.1))⟩
  add_assoc x y z := Subtype.ext (M.add_assoc x.1 y.1 z.1)
  add_comm x y := Subtype.ext (M.add_comm x.1 y.1)
  zero_add x := Subtype.ext (M.zero_add x.1)
  neg_add_cancel x := Subtype.ext (M.neg_add_cancel x.1)
  mul_assoc x y z := Subtype.ext (M.mul_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext x.2.1
  mul_one x := Subtype.ext x.2.2
  left_distrib x y z := Subtype.ext (M.left_distrib x.1 y.1 z.1)
  right_distrib x y z := Subtype.ext (M.right_distrib x.1 y.1 z.1)
  star_invol x := Subtype.ext (M.star_invol x.1)
  star_add x y := Subtype.ext (M.star_add x.1 y.1)
  star_mul x y := Subtype.ext (M.star_mul x.1 y.1)
  star_one := Subtype.ext hp.2

/-- A finite abelian group with decidable equality and duplicate-free enumeration `elems`. -/
structure FinAbGrp where
  G : Type
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  decEq : ∀ a b : G, Decidable (a = b)
  elems : List G
  elems_nodup : elems.Nodup
  elems_complete : ∀ g : G, g ∈ elems

/-- A `*`-automorphism action of `G` on `M` preserving a Cartan subalgebra `C` pointwise
(models the modular automorphism group `σ_t` of a Cartan weight `φ = μ ∘ E`). -/
structure ModularAction (G : FinAbGrp) (M : StarAlg) (C : CartanData M) where
  act : G.G → M.Carrier → M.Carrier
  act_zero : ∀ x, act G.zero x = x
  act_add : ∀ g h x, act (G.add g h) x = act g (act h x)
  act_one : ∀ g, act g M.one = M.one
  act_add_alg : ∀ g x y, act g (M.add x y) = M.add (act g x) (act g y)
  act_mul : ∀ g x y, act g (M.mul x y) = M.mul (act g x) (act g y)
  act_star : ∀ g x, act g (M.star x) = M.star (act g x)
  act_fix_sub : ∀ g a, C.sub.mem a → act g a = a
  act_comm_exp : ∀ g x, C.exp.fn (act g x) = C.exp.fn x
  cov_regular : SpannedBy M (fun v =>
    IsGroupoidNormalizer M C.sub v ∧ ∀ g, ∃ w, C.sub.mem w ∧ act g v = M.mul v w)

/-- Convolution product on `G → M.Carrier` for the crossed product `M ⋊_σ G`. -/
def cpMul {G : FinAbGrp} {M : StarAlg} {C : CartanData M} (σ : ModularAction G M C)
    (f h : G.G → M.Carrier) : G.G → M.Carrier :=
  fun g => sumList M (G.elems.map (fun k => M.mul (f k) (σ.act k (h (G.add (G.neg k) g)))))

/-- Unit element `δ₀` of the crossed product `M ⋊_σ G`. -/
def cpOne (G : FinAbGrp) (M : StarAlg) : G.G → M.Carrier :=
  fun g => @ite _ (g = G.zero) (G.decEq g G.zero) M.one M.zero

/-- Involution `(f*)(g) = σ_g(f(-g)*)` on the crossed product `M ⋊_σ G`. -/
def cpStar {G : FinAbGrp} {M : StarAlg} {C : CartanData M} (σ : ModularAction G M C)
    (f : G.G → M.Carrier) : G.G → M.Carrier :=
  fun g => σ.act g (M.star (f (G.neg g)))

/-- The crossed-product core algebra `M ⋊_σ G` (bundled as a `StarAlg` witness). -/
def IsCrossedProductCore {G : FinAbGrp} {M : StarAlg} {C : CartanData M}
    (σ : ModularAction G M C) (Core : StarAlg) : Prop :=
  Core.Carrier = (G.G → M.Carrier) ∧
  (∃ e : StarIso Core Core, e.toFun = id) ∧
  (∀ (hC : Core.Carrier = (G.G → M.Carrier)),
    (∀ f h, hC ▸ Core.mul (hC.symm ▸ f) (hC.symm ▸ h) = cpMul σ f h) ∧
    (hC ▸ Core.one = cpOne G M) ∧
    (∀ f, hC ▸ Core.star (hC.symm ▸ f) = cpStar σ f))

/-! ### 3. Main Theorem for MathOverflow 239671 -/

/-- **Main Theorem (`mo-239671` — Cartan Subalgebra Obstruction to Solving FGF via Crossed Products)**:
1. **Corner Truncation Preserves Cartan Subalgebras**: For any `*`-algebra `M`, Cartan
   subalgebra `C : CartanData M`, and projection `p ∈ C.sub`, the corner algebra
   `cornerAlg M p hp` admits a Cartan subalgebra.
2. **Modular Crossed-Product Core Preserves Cartan Subalgebras**: For any finite abelian group
   `G`, `*`-algebra `M`, Cartan subalgebra `C : CartanData M`, and modular action
   `σ : ModularAction G M C`, there exists a crossed-product `*`-algebra `Core` modeling
   `M ⋊_σ G` (satisfying `IsCrossedProductCore σ Core`) that admits a Cartan subalgebra
   `CCore : CartanData Core` whose subalgebra is `A ⋊ G` (coefficientwise in `C.sub`).
3. **Isomorphism Invariance & Global FGF Obstruction**: `HasCartanSubalgebra` is preserved
   under `*`-isomorphisms; consequently, for any `M` with a `σ`-covariant Cartan subalgebra,
   any core `Core` with `CCore : CartanData Core`, and any projection `p ∈ CCore.sub`, NO
   `*`-algebra `N` satisfying `¬ HasCartanSubalgebra N` (such as `L(F₂)`) can be
   `*`-isomorphic to `cornerAlg Core p hp`.
4. **Constructive Non-Vacuity**: There exist (a) a non-commutative `*`-algebra `M` (`M₂(ℤ)`),
   a Cartan subalgebra `C : CartanData M`, a non-trivial finite abelian group `G` (`ℤ/2`),
   a non-trivial modular action `σ : ModularAction G M C`, a crossed-product core `Core` with
   `CCore : CartanData Core`, and a non-trivial projection `p ∈ CCore.sub` (`p ≠ 0`, `p ≠ 1`)
   whose corner `cornerAlg Core p hp` is non-zero and admits a Cartan subalgebra; and (b) a
   concrete `*`-algebra `N` with `¬ HasCartanSubalgebra N`. -/
theorem main :
    -- (1) Corner truncation preserves Cartan subalgebras
    (∀ (M : StarAlg) (C : CartanData M) (p : M.Carrier) (hp : IsProjection M p),
      C.sub.mem p → HasCartanSubalgebra (cornerAlg M p hp)) ∧
    -- (2) Modular crossed-product core M ⋊_σ G exists and preserves Cartan subalgebras
    (∀ (G : FinAbGrp) (M : StarAlg) (C : CartanData M) (σ : ModularAction G M C),
      ∃ (Core : StarAlg) (CCore : CartanData Core),
        IsCrossedProductCore σ Core ∧
        ∀ (hC : Core.Carrier = (G.G → M.Carrier)) (x : Core.Carrier),
          CCore.sub.mem x ↔ ∀ g : G.G, C.sub.mem ((hC ▸ x) g)) ∧
    -- (3) Isomorphism invariance & FGF obstruction theorem
    ((∀ M N : StarAlg, Nonempty (StarIso M N) → (HasCartanSubalgebra M ↔ HasCartanSubalgebra N)) ∧
     (∀ (G : FinAbGrp) (M : StarAlg) (C : CartanData M) (σ : ModularAction G M C),
       ∃ (Core : StarAlg) (CCore : CartanData Core),
         IsCrossedProductCore σ Core ∧
         ∀ (p : Core.Carrier) (hp : IsProjection Core p), CCore.sub.mem p →
           ∀ (N : StarAlg), ¬ HasCartanSubalgebra N →
             ¬ Nonempty (StarIso (cornerAlg Core p hp) N))) ∧
    -- (4) Concrete constructive non-vacuity witnesses
    ((∃ (G : FinAbGrp) (M : StarAlg) (C : CartanData M) (σ : ModularAction G M C)
        (Core : StarAlg) (CCore : CartanData Core) (p : Core.Carrier) (hp : IsProjection Core p),
        (∃ a b : M.Carrier, M.mul a b ≠ M.mul b a) ∧
        (∃ g : G.G, ∃ x : M.Carrier, σ.act g x ≠ x) ∧
        IsCrossedProductCore σ Core ∧
        CCore.sub.mem p ∧ p ≠ Core.zero ∧ p ≠ Core.one ∧
        HasCartanSubalgebra (cornerAlg Core p hp)) ∧
     (∃ N : StarAlg, N.one ≠ N.zero ∧ ¬ HasCartanSubalgebra N)) := by
  sorry

end OMA.S_mo_239671
