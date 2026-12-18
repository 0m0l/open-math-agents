import Mathlib.Logic.Basic

/-!
# MathOverflow 396289: Generators of the Automorphism Group of an Integral Quadratic Form

Formalization of the Wall–Eichler theory of elementary generators for the orthogonal group
$O(L \oplus H)$ of an integral quadratic form stabilized by a hyperbolic plane $H$
(C. T. C. Wall, *On the orthogonal groups of unimodular quadratic forms II*, Crelle 1963/64;
M. Eichler, *Quadratische Formen und orthogonale Gruppen*, 1952), working for **arbitrary**
integral quadratic forms $(L, q)$ (not necessarily unimodular or non-degenerate).

We formalize from first principles (single leaf import `Mathlib.Logic.Basic`, zero `Classical.choice`):
1. **Integral quadratic forms and orthogonal groups** (`IntQuadForm`, `bilin`, `OrthIso`, `OrthEq`,
   `orthId`, `orthComp`, `orthInv`, `zeroQuadForm`, `addHyp`):
   - `addHyp Q` constructs the orthogonal direct sum $L \oplus H$ with quadratic form
     $Q_{L \oplus H}(v, a, b) = q(v) + a b$ on $L \times \mathbb{Z} \times \mathbb{Z}$.
2. **Explicit Wall–Eichler elementary generators on $O(L \oplus H)$**
   (`embedOrth`, `eichlerE`, `eichlerF`, `hypSwap`, `hypNeg`, `WallGen`):
   - `eichlerE Q x` and `eichlerF Q x` are explicit Eichler transvections preserving $Q_{L \oplus H}$;
   - `x ↦ eichlerE Q x` is a group homomorphism $(L, +) \to O(L \oplus H)$;
   - `eichlerF Q x` is conjugate to `eichlerE Q x` by the hyperbolic swap `hypSwap Q`;
   - `embedOrth Q σ` conjugates `eichlerE Q x` to `eichlerE Q (σ x)`.
3. **Exact parabolic stabilizer decomposition ($G_e \cong L \rtimes O(L)$)**:
   - Every $\Phi \in O(L \oplus H)$ fixing the primitive isotropic vector $e = (0, 1, 0)$
     decomposes **uniquely** as $\Phi = E_e(x) \circ \iota(\sigma)$ with $x \in L$ and $\sigma \in O(L)$.
4. **Wall's transitivity-to-generation criterion**:
   - For any $\Phi \in O(L \oplus H)$, $\Phi \in \mathrm{WallGen}(Q)$ if and only if
     $\Phi(e)$ lies in the $\mathrm{WallGen}(Q)$-orbit of $e$.
5. **Exact 4-element classification of $O(H)$**:
   - On the rank-2 hyperbolic plane $H = \mathrm{addHyp}(\mathrm{zeroQuadForm})$,
     every $\Phi \in O(H)$ lies in $\mathrm{WallGen}$ and equals one of the four pairwise distinct
     automorphisms $\mathrm{id}, J, S, J \circ S$ ($O(H) \cong \mathbb{Z}/2 \times \mathbb{Z}/2$).
-/

namespace OMA.S_mo_396289

/-- An integral quadratic form `(L, q)` on a `ℤ`-module `L` (not necessarily unimodular or
    non-degenerate), with `q(k · x) = k² · q(x)` and associated `ℤ`-bilinear form
    `B(x, y) = q(x + y) - q(x) - q(y)`. -/
structure IntQuadForm (L : Type) where
  add : L → L → L
  zero : L
  neg : L → L
  smul : Int → L → L
  add_assoc : ∀ a b c : L, add (add a b) c = add a (add b c)
  zero_add : ∀ a : L, add zero a = a
  add_comm : ∀ a b : L, add a b = add b a
  neg_add_cancel : ∀ a : L, add (neg a) a = zero
  zero_smul : ∀ a : L, smul 0 a = zero
  one_smul : ∀ a : L, smul 1 a = a
  add_smul : ∀ (m n : Int) (a : L), smul (m + n) a = add (smul m a) (smul n a)
  smul_add : ∀ (m : Int) (a b : L), smul m (add a b) = add (smul m a) (smul m b)
  mul_smul : ∀ (m n : Int) (a : L), smul (m * n) a = smul m (smul n a)
  q : L → Int
  q_smul : ∀ (k : Int) (x : L), q (smul k x) = k * k * q x
  bilin_add_left : ∀ x y z : L,
    (q (add (add x y) z) - q (add x y) - q z) =
    (q (add x z) - q x - q z) + (q (add y z) - q y - q z)
  bilin_smul_left : ∀ (k : Int) (x y : L),
    (q (add (smul k x) y) - q (smul k x) - q y) =
    k * (q (add x y) - q x - q y)

/-- Associated symmetric bilinear form `B(x, y) = q(x + y) - q(x) - q(y)`. -/
def bilin {L : Type} (Q : IntQuadForm L) (x y : L) : Int :=
  Q.q (Q.add x y) - Q.q x - Q.q y

/-- An automorphism (isometry) in the orthogonal group `O_q(ℤ)` of an integral quadratic form. -/
structure OrthIso {L : Type} (Q : IntQuadForm L) where
  toFun : L → L
  invFun : L → L
  left_inv : ∀ x : L, invFun (toFun x) = x
  right_inv : ∀ x : L, toFun (invFun x) = x
  map_add : ∀ x y : L, toFun (Q.add x y) = Q.add (toFun x) (toFun y)
  map_smul : ∀ (k : Int) (x : L), toFun (Q.smul k x) = Q.smul k (toFun x)
  map_q : ∀ x : L, Q.q (toFun x) = Q.q x

/-- Pointwise equality of orthogonal automorphisms. -/
def OrthEq {L : Type} {Q : IntQuadForm L} (f g : OrthIso Q) : Prop :=
  ∀ x : L, f.toFun x = g.toFun x

/-- Identity automorphism in `O_q(ℤ)`. -/
def orthId {L : Type} (Q : IntQuadForm L) : OrthIso Q where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_q := fun _ => rfl

/-- Composition of automorphisms in `O_q(ℤ)`. -/
def orthComp {L : Type} {Q : IntQuadForm L} (f g : OrthIso Q) : OrthIso Q where
  toFun := fun x => f.toFun (g.toFun x)
  invFun := fun x => g.invFun (f.invFun x)
  left_inv := fun x => by rw [f.left_inv, g.left_inv]
  right_inv := fun x => by rw [g.right_inv, f.right_inv]
  map_add := fun x y => by rw [g.map_add, f.map_add]
  map_smul := fun k x => by rw [g.map_smul, f.map_smul]
  map_q := fun x => by rw [f.map_q, g.map_q]

/-- Inverse of an automorphism in `O_q(ℤ)`. -/
def orthInv {L : Type} {Q : IntQuadForm L} (f : OrthIso Q) : OrthIso Q where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv
  map_add := fun x y => by
    have h := congrArg f.invFun (f.map_add (f.invFun x) (f.invFun y))
    rw [f.right_inv, f.right_inv, f.left_inv] at h
    exact h.symm
  map_smul := fun k x => by
    have h := congrArg f.invFun (f.map_smul k (f.invFun x))
    rw [f.right_inv, f.left_inv] at h
    exact h.symm
  map_q := fun x => by
    have h := f.map_q (f.invFun x)
    rw [f.right_inv] at h
    exact h.symm

/-- The zero integral quadratic form on `Unit` (so `addHyp zeroQuadForm` is the hyperbolic plane `H`). -/
def zeroQuadForm : IntQuadForm Unit where
  add := fun _ _ => ()
  zero := ()
  neg := fun _ => ()
  smul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  neg_add_cancel := fun _ => rfl
  zero_smul := fun _ => rfl
  one_smul := fun _ => rfl
  add_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  mul_smul := fun _ _ _ => rfl
  q := fun _ => 0
  q_smul := fun k _ => by simp
  bilin_add_left := fun _ _ _ => rfl
  bilin_smul_left := fun k _ _ => by simp

/-- Orthogonal direct sum `L ⊕ H` of `(L, q)` with the hyperbolic plane `H` (`q_H(a, b) = a * b`). -/
def addHyp {L : Type} (Q : IntQuadForm L) : IntQuadForm (L × Int × Int) where
  add := fun x y => (Q.add x.1 y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
  zero := (Q.zero, 0, 0)
  neg := fun x => (Q.neg x.1, -x.2.1, -x.2.2)
  smul := fun k x => (Q.smul k x.1, k * x.2.1, k * x.2.2)
  add_assoc := fun a b c => by
    refine Prod.ext (Q.add_assoc a.1 b.1 c.1) (Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _))
  zero_add := fun a => by
    refine Prod.ext (Q.zero_add a.1) (Prod.ext (Int.zero_add _) (Int.zero_add _))
  add_comm := fun a b => by
    refine Prod.ext (Q.add_comm a.1 b.1) (Prod.ext (Int.add_comm _ _) (Int.add_comm _ _))
  neg_add_cancel := fun a => by
    refine Prod.ext (Q.neg_add_cancel a.1) (Prod.ext (Int.add_left_neg _) (Int.add_left_neg _))
  zero_smul := fun a => by
    refine Prod.ext (Q.zero_smul a.1) (Prod.ext (Int.zero_mul _) (Int.zero_mul _))
  one_smul := fun a => by
    refine Prod.ext (Q.one_smul a.1) (Prod.ext (Int.one_mul _) (Int.one_mul _))
  add_smul := fun m n a => by
    refine Prod.ext (Q.add_smul m n a.1) (Prod.ext (Int.add_mul _ _ _) (Int.add_mul _ _ _))
  smul_add := fun m a b => by
    refine Prod.ext (Q.smul_add m a.1 b.1) (Prod.ext (Int.mul_add _ _ _) (Int.mul_add _ _ _))
  mul_smul := fun m n a => by
    refine Prod.ext (Q.mul_smul m n a.1) (Prod.ext (Int.mul_assoc _ _ _) (Int.mul_assoc _ _ _))
  q := fun x => Q.q x.1 + x.2.1 * x.2.2
  q_smul := fun k x => by
    change Q.q (Q.smul k x.1) + (k * x.2.1) * (k * x.2.2) = k * k * (Q.q x.1 + x.2.1 * x.2.2)
    rw [Q.q_smul, Int.mul_add]
    have hmul : (k * x.2.1) * (k * x.2.2) = k * k * (x.2.1 * x.2.2) := by
      calc
        (k * x.2.1) * (k * x.2.2) = k * (x.2.1 * (k * x.2.2)) := Int.mul_assoc _ _ _
        _ = k * ((x.2.1 * k) * x.2.2) := by rw [← Int.mul_assoc x.2.1 k x.2.2]
        _ = k * ((k * x.2.1) * x.2.2) := by rw [Int.mul_comm x.2.1 k]
        _ = k * (k * (x.2.1 * x.2.2)) := by rw [Int.mul_assoc k x.2.1 x.2.2]
        _ = (k * k) * (x.2.1 * x.2.2) := (Int.mul_assoc _ _ _).symm
    rw [hmul]
  bilin_add_left := fun x y z => by
    change (Q.q (Q.add (Q.add x.1 y.1) z.1) + ((x.2.1 + y.2.1) + z.2.1) * ((x.2.2 + y.2.2) + z.2.2))
        - (Q.q (Q.add x.1 y.1) + (x.2.1 + y.2.1) * (x.2.2 + y.2.2))
        - (Q.q z.1 + z.2.1 * z.2.2) =
      ((Q.q (Q.add x.1 z.1) + (x.2.1 + z.2.1) * (x.2.2 + z.2.2))
        - (Q.q x.1 + x.2.1 * x.2.2) - (Q.q z.1 + z.2.1 * z.2.2)) +
      ((Q.q (Q.add y.1 z.1) + (y.2.1 + z.2.1) * (y.2.2 + z.2.2))
        - (Q.q y.1 + y.2.1 * y.2.2) - (Q.q z.1 + z.2.1 * z.2.2))
    have hq := Q.bilin_add_left x.1 y.1 z.1
    have h1 : ((x.2.1 + y.2.1) + z.2.1) * ((x.2.2 + y.2.2) + z.2.2) -
        (x.2.1 + y.2.1) * (x.2.2 + y.2.2) - z.2.1 * z.2.2 =
        ((x.2.1 + z.2.1) * (x.2.2 + z.2.2) - x.2.1 * x.2.2 - z.2.1 * z.2.2) +
        ((y.2.1 + z.2.1) * (y.2.2 + z.2.2) - y.2.1 * y.2.2 - z.2.1 * z.2.2) := by
      have ea : ∀ u v w t : Int, (u + w) * (v + t) - u * v - w * t = u * t + w * v := by
        intro u v w t
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        omega
      rw [ea (x.2.1 + y.2.1) (x.2.2 + y.2.2) z.2.1 z.2.2,
          ea x.2.1 x.2.2 z.2.1 z.2.2, ea y.2.1 y.2.2 z.2.1 z.2.2,
          Int.add_mul, Int.mul_add]
      omega
    omega
  bilin_smul_left := fun k x y => by
    change (Q.q (Q.add (Q.smul k x.1) y.1) + (k * x.2.1 + y.2.1) * (k * x.2.2 + y.2.2))
        - (Q.q (Q.smul k x.1) + (k * x.2.1) * (k * x.2.2))
        - (Q.q y.1 + y.2.1 * y.2.2) =
      k * ((Q.q (Q.add x.1 y.1) + (x.2.1 + y.2.1) * (x.2.2 + y.2.2))
        - (Q.q x.1 + x.2.1 * x.2.2) - (Q.q y.1 + y.2.1 * y.2.2))
    have hq := Q.bilin_smul_left k x.1 y.1
    have h1 : (k * x.2.1 + y.2.1) * (k * x.2.2 + y.2.2) - (k * x.2.1) * (k * x.2.2) - y.2.1 * y.2.2 =
        k * ((x.2.1 + y.2.1) * (x.2.2 + y.2.2) - x.2.1 * x.2.2 - y.2.1 * y.2.2) := by
      have ea : ∀ u v w t : Int, (u + w) * (v + t) - u * v - w * t = u * t + w * v := by
        intro u v w t
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        omega
      rw [ea (k * x.2.1) (k * x.2.2) y.2.1 y.2.2, ea x.2.1 x.2.2 y.2.1 y.2.2,
          Int.mul_add, Int.mul_assoc, Int.mul_comm y.2.1 (k * x.2.2),
          Int.mul_assoc, Int.mul_comm x.2.2 y.2.1, Int.mul_comm y.2.1 x.2.2]
    have h2 : k * ((Q.q (Q.add x.1 y.1) - Q.q x.1 - Q.q y.1) +
        ((x.2.1 + y.2.1) * (x.2.2 + y.2.2) - x.2.1 * x.2.2 - y.2.1 * y.2.2)) =
        k * (Q.q (Q.add x.1 y.1) - Q.q x.1 - Q.q y.1) +
        k * ((x.2.1 + y.2.1) * (x.2.2 + y.2.2) - x.2.1 * x.2.2 - y.2.1 * y.2.2) := Int.mul_add _ _ _
    have h3 : (Q.q (Q.add x.1 y.1) + (x.2.1 + y.2.1) * (x.2.2 + y.2.2)) -
        (Q.q x.1 + x.2.1 * x.2.2) - (Q.q y.1 + y.2.1 * y.2.2) =
        (Q.q (Q.add x.1 y.1) - Q.q x.1 - Q.q y.1) +
        ((x.2.1 + y.2.1) * (x.2.2 + y.2.2) - x.2.1 * x.2.2 - y.2.1 * y.2.2) := by omega
    rw [h3, h2]
    omega

/-- The standard primitive isotropic vector `e = (0, 1, 0)` in `L ⊕ H`. -/
def hypE {L : Type} (Q : IntQuadForm L) : L × Int × Int :=
  (Q.zero, 1, 0)

/-- Embedding `ι : O(L) → O(L ⊕ H)` acting as `σ` on `L` and identity on `H`. -/
def embedOrth {L : Type} (Q : IntQuadForm L) (σ : OrthIso Q) : OrthIso (addHyp Q) where
  toFun := fun p => (σ.toFun p.1, p.2.1, p.2.2)
  invFun := fun p => (σ.invFun p.1, p.2.1, p.2.2)
  left_inv := fun p => Prod.ext (σ.left_inv p.1) rfl
  right_inv := fun p => Prod.ext (σ.right_inv p.1) rfl
  map_add := fun p r => Prod.ext (σ.map_add p.1 r.1) rfl
  map_smul := fun k p => Prod.ext (σ.map_smul k p.1) rfl
  map_q := fun p => by
    change Q.q (σ.toFun p.1) + p.2.1 * p.2.2 = Q.q p.1 + p.2.1 * p.2.2
    rw [σ.map_q]

/-- Hyperbolic swap `S(v, a, b) = (v, b, a)` in `O(L ⊕ H)`. -/
def hypSwap {L : Type} (Q : IntQuadForm L) : OrthIso (addHyp Q) where
  toFun := fun p => (p.1, p.2.2, p.2.1)
  invFun := fun p => (p.1, p.2.2, p.2.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_q := fun p => by
    change Q.q p.1 + p.2.2 * p.2.1 = Q.q p.1 + p.2.1 * p.2.2
    rw [Int.mul_comm]

/-- Hyperbolic sign flip `J(v, a, b) = (v, -a, -b)` in `O(L ⊕ H)`. -/
def hypNeg {L : Type} (Q : IntQuadForm L) : OrthIso (addHyp Q) where
  toFun := fun p => (p.1, -p.2.1, -p.2.2)
  invFun := fun p => (p.1, -p.2.1, -p.2.2)
  left_inv := fun p => Prod.ext rfl (Prod.ext (Int.neg_neg _) (Int.neg_neg _))
  right_inv := fun p => Prod.ext rfl (Prod.ext (Int.neg_neg _) (Int.neg_neg _))
  map_add := fun p r => Prod.ext rfl (Prod.ext Int.neg_add Int.neg_add)
  map_smul := fun k p => Prod.ext rfl (Prod.ext (Int.mul_neg k p.2.1).symm (Int.mul_neg k p.2.2).symm)
  map_q := fun p => by
    change Q.q p.1 + (-p.2.1) * (-p.2.2) = Q.q p.1 + p.2.1 * p.2.2
    rw [Int.neg_mul_neg]

/-- Formula for the lower Eichler transvection `E_e(x)(v, a, b) = (v + b·x, a - B(v, x) - b·q(x), b)`. -/
def eichlerEFun {L : Type} (Q : IntQuadForm L) (x : L) (p : L × Int × Int) : L × Int × Int :=
  (Q.add p.1 (Q.smul p.2.2 x), p.2.1 - bilin Q p.1 x - p.2.2 * Q.q x, p.2.2)

/-- Formula for the upper Eichler transvection `E_f(x)(v, a, b) = (v + a·x, a, b - B(v, x) - a·q(x))`. -/
def eichlerFFun {L : Type} (Q : IntQuadForm L) (x : L) (p : L × Int × Int) : L × Int × Int :=
  (Q.add p.1 (Q.smul p.2.1 x), p.2.1, p.2.2 - bilin Q p.1 x - p.2.1 * Q.q x)

/-- Subgroup of `O(L ⊕ H)` generated by `O(L)`, the hyperbolic automorphisms `S, J`, and
    all Eichler transvections `E_e(x)` (specified by `toFun = eichlerEFun Q x`). -/
inductive WallGen {L : Type} (Q : IntQuadForm L) : OrthIso (addHyp Q) → Prop where
  | of_embed (σ : OrthIso Q) : WallGen Q (embedOrth Q σ)
  | of_eichlerE (x : L) (e : OrthIso (addHyp Q)) (he : ∀ p, e.toFun p = eichlerEFun Q x p) :
      WallGen Q e
  | of_swap : WallGen Q (hypSwap Q)
  | of_neg : WallGen Q (hypNeg Q)
  | of_comp {f g : OrthIso (addHyp Q)} : WallGen Q f → WallGen Q g → WallGen Q (orthComp f g)
  | of_eq {f g : OrthIso (addHyp Q)} : WallGen Q f → OrthEq f g → WallGen Q g

/--
Main theorem for MathOverflow 396289 (Wall–Eichler generators of `O(L ⊕ H)`):
1. **Existence and algebraic relations of Eichler transvections on `O(L ⊕ H)`**:
   For any integral quadratic form `(L, q)` (not necessarily unimodular or non-degenerate),
   every `x : L` determines orthogonal automorphisms `E_e(x), E_f(x) ∈ O(L ⊕ H)` realizing
   `eichlerEFun Q x` and `eichlerFFun Q x`, such that:
   - `x ↦ E_e(x)` is a group homomorphism `(L, +) → O(L ⊕ H)`;
   - `E_f(x) = S ∘ E_e(x) ∘ S` (so `E_f(x) ∈ WallGen Q`);
   - `ι(σ) ∘ E_e(x) ∘ ι(σ)⁻¹ = E_e(σ x)` for all `σ ∈ O(L)`.
2. **Exact parabolic stabilizer decomposition (`G_e ≅ L ⋊ O(L)`)**:
   Every `Φ ∈ O(L ⊕ H)` fixing `e = (0, 1, 0)` decomposes **uniquely** as
   `Φ = E_e(x) ∘ ι(σ)` with `x ∈ L` and `σ ∈ O(L)`, and in particular lies in `WallGen Q`.
3. **Wall's transitivity-to-generation criterion**:
   For any `Φ ∈ O(L ⊕ H)`, `Φ ∈ WallGen Q` if and only if there exists `g ∈ WallGen Q`
   such that `g(Φ(e)) = e`.
4. **Exact 4-element classification of `O(H)`**:
   For the rank-2 hyperbolic plane `H = addHyp zeroQuadForm`, every `Φ ∈ O(H)` belongs to
   `WallGen zeroQuadForm` and is pointwise equal to one of the four pairwise distinct
   automorphisms `id`, `J`, `S`, or `J ∘ S`.
-/
theorem main :
    (∀ {L : Type} (Q : IntQuadForm L),
      (∃ (eE eF : L → OrthIso (addHyp Q)),
        (∀ x p, (eE x).toFun p = eichlerEFun Q x p) ∧
        (∀ x p, (eF x).toFun p = eichlerFFun Q x p) ∧
        OrthEq (eE Q.zero) (orthId (addHyp Q)) ∧
        (∀ x y : L, OrthEq (orthComp (eE x) (eE y)) (eE (Q.add x y))) ∧
        (∀ x : L, OrthEq (eF x) (orthComp (hypSwap Q) (orthComp (eE x) (hypSwap Q)))) ∧
        (∀ x : L, WallGen Q (eF x)) ∧
        (∀ (σ : OrthIso Q) (x : L),
          OrthEq (orthComp (embedOrth Q σ) (orthComp (eE x) (orthInv (embedOrth Q σ))))
                 (eE (σ.toFun x))) ∧
        (∀ Φ : OrthIso (addHyp Q), Φ.toFun (hypE Q) = hypE Q →
          ∃ (x : L) (σ : OrthIso Q),
            OrthEq Φ (orthComp (eE x) (embedOrth Q σ)) ∧
            WallGen Q Φ ∧
            (∀ (x' : L) (σ' : OrthIso Q),
              OrthEq Φ (orthComp (eE x') (embedOrth Q σ')) →
              x' = x ∧ OrthEq σ' σ))) ∧
      (∀ Φ : OrthIso (addHyp Q),
        WallGen Q Φ ↔ ∃ g : OrthIso (addHyp Q), WallGen Q g ∧ g.toFun (Φ.toFun (hypE Q)) = hypE Q)) ∧
    (∀ Φ : OrthIso (addHyp zeroQuadForm),
      WallGen zeroQuadForm Φ ∧
      (OrthEq Φ (orthId (addHyp zeroQuadForm)) ∨
       OrthEq Φ (hypNeg zeroQuadForm) ∨
       OrthEq Φ (hypSwap zeroQuadForm) ∨
       OrthEq Φ (orthComp (hypNeg zeroQuadForm) (hypSwap zeroQuadForm)))) ∧
    (¬ OrthEq (orthId (addHyp zeroQuadForm)) (hypNeg zeroQuadForm) ∧
     ¬ OrthEq (orthId (addHyp zeroQuadForm)) (hypSwap zeroQuadForm) ∧
     ¬ OrthEq (orthId (addHyp zeroQuadForm))
              (orthComp (hypNeg zeroQuadForm) (hypSwap zeroQuadForm)) ∧
     ¬ OrthEq (hypNeg zeroQuadForm) (hypSwap zeroQuadForm) ∧
     ¬ OrthEq (hypNeg zeroQuadForm)
              (orthComp (hypNeg zeroQuadForm) (hypSwap zeroQuadForm)) ∧
     ¬ OrthEq (hypSwap zeroQuadForm)
              (orthComp (hypNeg zeroQuadForm) (hypSwap zeroQuadForm))) := by
  sorry

end OMA.S_mo_396289
