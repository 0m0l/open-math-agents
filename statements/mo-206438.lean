import Mathlib.Logic.Basic

/-!
# Ext and Representations with Fixed Central Characters (MathOverflow 206438)

Explains the remark of Adler–Prasad (arXiv:1108.3668v2) and its relation to Vignéras's work
on the subcategory $R_\chi(G)$ of smooth representations of $G$ with fixed central character $\chi$
versus the full category $R(G)$:

1. **Central Character Vanishing**: If $z \in Z(G)$ acts on a resolution $P_\bullet \to \pi_1$
   by scalar $\lambda_1$ and on $\pi_2$ by scalar $\lambda_2 \ne \lambda_1$, then every
   $G$-equivariant map $P_i \to \pi_2$ is identically zero, so $\mathrm{Hom}_G(\pi_1, \pi_2) = 0$
   and $\mathrm{Ext}^i_G(\pi_1, \pi_2) = 0$ for all $i \ge 0$.
2. **Character Twisting Equivalence**: Twisting by any character $\eta : G \to K^\times$ gives an
   exact bijection $\mathrm{Hom}_G(M_1, M_2) \cong \mathrm{Hom}_G(M_1 \otimes \eta, M_2 \otimes \eta)$
   shifting central characters by $\chi \mapsto \chi \cdot \eta|_{Z(G)}$, allowing reduction to a
   unitary (or trivial) central character.
3. **Explicit Self-Extensions Outside $R_\chi(G)$**: Every additive homomorphism
   $\varphi : G \to (K, +)$ defines a Yoneda 1-extension $0 \to M \to E_\varphi \to M \to 0$
   with Jordan-block action $g \cdot (v_1, v_2) = (g \cdot v_1 + \varphi(g)(g \cdot v_2), g \cdot v_2)$.
   For nonzero $M \in R_\chi(G)$, $E_\varphi$ lies in $R_\chi(G)$ iff $\varphi|_{Z(G)} = 0$, and
   if $\varphi(z) \ne 0$ for some $z \in Z(G)$ with $\chi(z) \ne 0$, then $E_\varphi$ is non-split.
   For $G = \mathbb{Z}^n$, the $n$ coordinate homomorphisms $\varphi_j : \mathbb{Z}^n \to K$ are
   linearly independent and yield non-split self-extensions outside $R_\chi(\mathbb{Z}^n)$.
4. **Künneth Dimension & Euler–Poincaré Vanishing**: For $G = H \times \mathbb{Z}^n$,
   $\dim \mathrm{Ext}^m_G(\pi_1, \pi_2) = \sum_{q=0}^m \binom{n}{q} \dim \mathrm{Ext}^{m-q}_{R_\chi}(\pi_1, \pi_2)$.
   Hence $\dim \mathrm{Ext}^1_G = \dim \mathrm{Ext}^1_{R_\chi} + n \cdot \dim \mathrm{Hom}_{R_\chi}$
   (equal when $\pi_1 \not\cong \pi_2$ are irreducible, strictly larger by $n$ when $\pi_1 = \pi_2$),
   total Betti sum scales by $2^n$, and the full-category Euler–Poincaré characteristic vanishes
   identically for all $n \ge 1$ even when the fixed-central-character Euler characteristic is nonzero.
-/

namespace OMA.S_mo_206438

/-! ### Part 1: Groups, Fields, $G$-Modules, and Central Character Vanishing -/

/-- A group structure on a type `G`. -/
structure GroupData (G : Type) where
  one : G
  mul : G → G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a

/-- A field structure on a type `K`. -/
structure FieldData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  one_ne_zero : one ≠ zero
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- A `K`-vector space equipped with a `K`-linear left action of a group `G`. -/
structure GModule {G K : Type} (GG : GroupData G) (KF : FieldData K) (V : Type) where
  vzero : V
  vadd : V → V → V
  vneg : V → V
  smul : K → V → V
  act : G → V → V
  vadd_assoc : ∀ u v w, vadd (vadd u v) w = vadd u (vadd v w)
  vzero_add : ∀ v, vadd vzero v = v
  vadd_zero : ∀ v, vadd v vzero = v
  vadd_left_neg : ∀ v, vadd (vneg v) v = vzero
  vadd_comm : ∀ u v, vadd u v = vadd v u
  smul_one : ∀ v, smul KF.one v = v
  smul_zero_scalar : ∀ v, smul KF.zero v = vzero
  smul_zero_vec : ∀ c, smul c vzero = vzero
  smul_add : ∀ c u v, smul c (vadd u v) = vadd (smul c u) (smul c v)
  add_smul : ∀ c d v, smul (KF.add c d) v = vadd (smul c v) (smul d v)
  smul_assoc : ∀ c d v, smul (KF.mul c d) v = smul c (smul d v)
  act_one : ∀ v, act GG.one v = v
  act_mul : ∀ g h v, act (GG.mul g h) v = act g (act h v)
  act_add : ∀ g u v, act g (vadd u v) = vadd (act g u) (act g v)
  act_smul : ∀ g c v, act g (smul c v) = smul c (act g v)

/-- A `G`-equivariant `K`-linear map between two `G`-modules. -/
structure GHom {G K V₁ V₂ : Type} {GG : GroupData G} {KF : FieldData K}
    (M₁ : GModule GG KF V₁) (M₂ : GModule GG KF V₂) where
  toFun : V₁ → V₂
  map_add : ∀ u v, toFun (M₁.vadd u v) = M₂.vadd (toFun u) (toFun v)
  map_smul : ∀ c v, toFun (M₁.smul c v) = M₂.smul c (toFun v)
  map_act : ∀ g v, toFun (M₁.act g v) = M₂.act g (toFun v)

/-- Predicate that a `G`-module `M` has central character `χ` on a specified subset of elements
(in particular, the center $Z(G)$). -/
def HasCentralCharOn {G K V : Type} {GG : GroupData G} {KF : FieldData K}
    (M : GModule GG KF V) (Z : G → Prop) (χ : G → K) : Prop :=
  ∀ z, Z z → ∀ v : V, M.act z v = M.smul (χ z) v

/-- A `G`-module cochain resolution `P_•` (indexed by degree `i : Nat`) on which `z : G` acts
by scalar `λ₁` in every degree. -/
structure ResolutionData {G K : Type} (GG : GroupData G) (KF : FieldData K) where
  obj : Nat → Type
  mod : ∀ i, GModule GG KF (obj i)

/-- The `i`-th Ext cochain space $\mathrm{Hom}_G(P_i, M_2)$ is zero when every map vanishes. -/
def ExtCochainZero {G K V₂ : Type} {GG : GroupData G} {KF : FieldData K}
    (P : ResolutionData GG KF) (M₂ : GModule GG KF V₂) (i : Nat) : Prop :=
  ∀ f : GHom (P.mod i) M₂, ∀ x : P.obj i, f.toFun x = M₂.vzero

/-! ### Part 2: Character Twisting Autoequivalence $M \mapsto M \otimes \eta$ -/

/-- A 1-dimensional character $\eta : G \to K^\times$. -/
structure GroupChar {G K : Type} (GG : GroupData G) (KF : FieldData K) where
  toFun : G → K
  map_one : toFun GG.one = KF.one
  map_mul : ∀ g h, toFun (GG.mul g h) = KF.mul (toFun g) (toFun h)
  map_ne_zero : ∀ g, toFun g ≠ KF.zero

/-- The twisted `G`-module $M \otimes \eta$, with action $g \cdot_\eta v = \eta(g) \cdot (g \cdot v)$. -/
def twistMod {G K V : Type} {GG : GroupData G} {KF : FieldData K}
    (M : GModule GG KF V) (η : GroupChar GG KF) : GModule GG KF V where
  vzero := M.vzero
  vadd := M.vadd
  vneg := M.vneg
  smul := M.smul
  act := fun g v => M.smul (η.toFun g) (M.act g v)
  vadd_assoc := M.vadd_assoc
  vzero_add := M.vzero_add
  vadd_zero := M.vadd_zero
  vadd_left_neg := M.vadd_left_neg
  vadd_comm := M.vadd_comm
  smul_one := M.smul_one
  smul_zero_scalar := M.smul_zero_scalar
  smul_zero_vec := M.smul_zero_vec
  smul_add := M.smul_add
  add_smul := M.add_smul
  smul_assoc := M.smul_assoc
  act_one := fun v => by rw [η.map_one, M.act_one, M.smul_one]
  act_mul := fun g h v => by
    rw [η.map_mul, M.act_mul, M.act_smul, M.smul_assoc]
  act_add := fun g u v => by
    rw [M.act_add, M.smul_add]
  act_smul := fun g c v => by
    rw [M.act_smul, ← M.smul_assoc, KF.mul_comm, M.smul_assoc]

/-- Forward map of the character-twisting bijection $\mathrm{Hom}_G(M_1, M_2) \to \mathrm{Hom}_G(M_1 \otimes \eta, M_2 \otimes \eta)$. -/
def twistHom {G K V₁ V₂ : Type} {GG : GroupData G} {KF : FieldData K}
    {M₁ : GModule GG KF V₁} {M₂ : GModule GG KF V₂}
    (η : GroupChar GG KF) (f : GHom M₁ M₂) :
    GHom (twistMod M₁ η) (twistMod M₂ η) where
  toFun := f.toFun
  map_add := f.map_add
  map_smul := f.map_smul
  map_act := fun g v => by
    change f.toFun (M₁.smul (η.toFun g) (M₁.act g v)) =
      M₂.smul (η.toFun g) (M₂.act g (f.toFun v))
    rw [f.map_smul, f.map_act]

/-- Inverse map of the character-twisting bijection $\mathrm{Hom}_G(M_1 \otimes \eta, M_2 \otimes \eta) \to \mathrm{Hom}_G(M_1, M_2)$. -/
def untwistHom {G K V₁ V₂ : Type} {GG : GroupData G} {KF : FieldData K}
    {M₁ : GModule GG KF V₁} {M₂ : GModule GG KF V₂}
    (η : GroupChar GG KF) (f : GHom (twistMod M₁ η) (twistMod M₂ η)) :
    GHom M₁ M₂ where
  toFun := f.toFun
  map_add := f.map_add
  map_smul := f.map_smul
  map_act := fun g v => by
    have h1 := f.map_act g v
    change f.toFun (M₁.smul (η.toFun g) (M₁.act g v)) =
      M₂.smul (η.toFun g) (M₂.act g (f.toFun v)) at h1
    have hm : f.toFun (M₁.smul (η.toFun g) (M₁.act g v)) =
        M₂.smul (η.toFun g) (f.toFun (M₁.act g v)) := f.map_smul (η.toFun g) (M₁.act g v)
    rw [hm] at h1
    have h2 := congrArg (M₂.smul (KF.inv (η.toFun g))) h1
    rw [← M₂.smul_assoc, ← M₂.smul_assoc, KF.mul_comm (KF.inv (η.toFun g)),
        KF.mul_inv_cancel _ (η.map_ne_zero g), M₂.smul_one, M₂.smul_one] at h2
    exact h2

/-! ### Part 3: Explicit Yoneda Self-Extensions $E_\varphi \in R(G) \setminus R_\chi(G)$ -/

/-- An additive group homomorphism $\varphi : G \to (K, +)$, representing a class in $H^1(G, K)$. -/
structure AdditiveChar {G K : Type} (GG : GroupData G) (KF : FieldData K) where
  toFun : G → K
  map_one : toFun GG.one = KF.zero
  map_mul : ∀ g h, toFun (GG.mul g h) = KF.add (toFun g) (toFun h)

/-- The Yoneda 1-extension $E_\varphi$ of a `G`-module `M` by itself on $V \times V$,
with Jordan-block action $g \cdot (v_1, v_2) = (g \cdot v_1 + \varphi(g)(g \cdot v_2), g \cdot v_2)$. -/
def jordanExt {G K V : Type} {GG : GroupData G} {KF : FieldData K}
    (M : GModule GG KF V) (φ : AdditiveChar GG KF) : GModule GG KF (V × V) where
  vzero := (M.vzero, M.vzero)
  vadd := fun a b => (M.vadd a.1 b.1, M.vadd a.2 b.2)
  vneg := fun a => (M.vneg a.1, M.vneg a.2)
  smul := fun c a => (M.smul c a.1, M.smul c a.2)
  act := fun g a => (M.vadd (M.act g a.1) (M.smul (φ.toFun g) (M.act g a.2)), M.act g a.2)
  vadd_assoc := fun a b c => Prod.ext (M.vadd_assoc _ _ _) (M.vadd_assoc _ _ _)
  vzero_add := fun a => Prod.ext (M.vzero_add _) (M.vzero_add _)
  vadd_zero := fun a => Prod.ext (M.vadd_zero _) (M.vadd_zero _)
  vadd_left_neg := fun a => Prod.ext (M.vadd_left_neg _) (M.vadd_left_neg _)
  vadd_comm := fun a b => Prod.ext (M.vadd_comm _ _) (M.vadd_comm _ _)
  smul_one := fun a => Prod.ext (M.smul_one _) (M.smul_one _)
  smul_zero_scalar := fun a => Prod.ext (M.smul_zero_scalar _) (M.smul_zero_scalar _)
  smul_zero_vec := fun c => Prod.ext (M.smul_zero_vec _) (M.smul_zero_vec _)
  smul_add := fun c a b => Prod.ext (M.smul_add _ _ _) (M.smul_add _ _ _)
  add_smul := fun c d a => Prod.ext (M.add_smul _ _ _) (M.add_smul _ _ _)
  smul_assoc := fun c d a => Prod.ext (M.smul_assoc _ _ _) (M.smul_assoc _ _ _)
  act_one := fun a => by
    apply Prod.ext
    · rw [M.act_one, φ.map_one, M.smul_zero_scalar, M.vadd_zero]
    · exact M.act_one _
  act_mul := fun g h a => by
    apply Prod.ext
    · dsimp only
      rw [M.act_mul, M.act_mul, M.act_add, M.act_smul, φ.map_mul, M.add_smul, M.vadd_assoc,
          M.vadd_comm (M.smul (φ.toFun g) _) (M.smul (φ.toFun h) _)]
    · exact M.act_mul g h a.2
  act_add := fun g a b => by
    apply Prod.ext
    · rw [M.act_add, M.act_add, M.smul_add]
      rw [M.vadd_assoc, ← M.vadd_assoc (M.act g b.1), M.vadd_comm (M.act g b.1),
          M.vadd_assoc, ← M.vadd_assoc]
    · exact M.act_add g a.2 b.2
  act_smul := fun g c a => by
    apply Prod.ext
    · rw [M.act_smul, M.act_smul, M.smul_add, ← M.smul_assoc, ← M.smul_assoc, KF.mul_comm]
    · exact M.act_smul g c a.2

/-- Canonical inclusion $\iota : M \hookrightarrow E_\varphi$, $v \mapsto (v, 0)$. -/
def jordanIn {G K V : Type} {GG : GroupData G} {KF : FieldData K}
    (M : GModule GG KF V) (φ : AdditiveChar GG KF) : GHom M (jordanExt M φ) where
  toFun := fun v => (v, M.vzero)
  map_add := fun u v => Prod.ext rfl (M.vadd_zero M.vzero).symm
  map_smul := fun c v => Prod.ext rfl (M.smul_zero_vec c).symm
  map_act := fun g v => by
    have h0 : M.act g M.vzero = M.vzero := by
      have h1 : M.act g (M.smul KF.zero M.vzero) = M.smul KF.zero (M.act g M.vzero) :=
        M.act_smul g KF.zero M.vzero
      rw [M.smul_zero_scalar, M.smul_zero_scalar] at h1
      exact h1
    change (M.act g v, M.vzero) =
      (M.vadd (M.act g v) (M.smul (φ.toFun g) (M.act g M.vzero)), M.act g M.vzero)
    rw [h0, M.smul_zero_vec, M.vadd_zero]

/-- Canonical projection $\pi : E_\varphi \twoheadrightarrow M$, $(v_1, v_2) \mapsto v_2$. -/
def jordanProj {G K V : Type} {GG : GroupData G} {KF : FieldData K}
    (M : GModule GG KF V) (φ : AdditiveChar GG KF) : GHom (jordanExt M φ) M where
  toFun := fun a => a.2
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_act := fun _ _ => rfl

/-- The free abelian group $\mathbb{Z}^n$ modeled on `Fin n → Int`. -/
def znGroup (n : Nat) : GroupData (Fin n → Int) where
  one := fun _ => 0
  mul := fun a b i => a i + b i
  mul_assoc := fun a b c => funext (fun i => Int.add_assoc (a i) (b i) (c i))
  one_mul := fun a => funext (fun i => Int.zero_add (a i))

/-- Canonical ring homomorphism $\mathbb{N} \to K$. -/
def natCastK {K : Type} (KF : FieldData K) : Nat → K
  | 0 => KF.zero
  | n + 1 => KF.add (natCastK KF n) KF.one

/-- Canonical ring homomorphism $\mathbb{Z} \to K$. -/
def intCastK {K : Type} (KF : FieldData K) : Int → K
  | Int.ofNat n => natCastK KF n
  | Int.negSucc n => KF.neg (natCastK KF (n + 1))

/-- The $j$-th standard basis vector $e_j \in \mathbb{Z}^n$. -/
def znBasis {n : Nat} (j : Fin n) : Fin n → Int :=
  fun i => if i.val = j.val then 1 else 0

/-- The $j$-th coordinate additive character $\varphi_j : \mathbb{Z}^n \to (K, +)$. -/
def znCoordChar {K : Type} (KF : FieldData K) {n : Nat} (j : Fin n) :
    (Fin n → Int) → K :=
  fun a => intCastK KF (a j)

/-- Finite sum over `Fin n` in a `FieldData K`. -/
def kFinSum {K : Type} (KF : FieldData K) : {n : Nat} → (Fin n → K) → K
  | 0, _ => KF.zero
  | n + 1, f => KF.add (kFinSum KF (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

/-! ### Part 4: Künneth Dimension & Euler–Poincaré Formula for $H \times \mathbb{Z}^n$ -/

/-- Binomial coefficient $\binom{n}{q} = \dim_K H^q(\mathbb{Z}^n, K)$. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, q + 1 => binom n q + binom n (q + 1)

/-- Finite sum of `Nat` values `f 0 + f 1 + ... + f k` (inclusive of `k`). -/
def natSumIncl (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k + 1 => natSumIncl f k + f (k + 1)

/-- Alternating signed sum $\sum_{m=0}^k (-1)^m f(m)$ in `Int`. -/
def altSign (m : Nat) : Int :=
  if m % 2 = 0 then 1 else -1

/-- Alternating sum $\sum_{m=0}^k (-1)^m \cdot (f(m) : \mathbb{Z})$. -/
def intAltSum (f : Nat → Nat) : Nat → Int
  | 0 => (f 0 : Int)
  | k + 1 => intAltSum f k + altSign (k + 1) * (f (k + 1) : Int)

/-- Künneth dimension of $\mathrm{Ext}^m_{H \times \mathbb{Z}^n}(\pi_1, \pi_2)$ given
$d_H(p) = \dim \mathrm{Ext}^p_{R_\chi}(\pi_1, \pi_2)$:
$$\sum_{q=0}^{m} \binom{n}{q} \cdot d_H(m - q).$$ -/
def kunnethDim (dH : Nat → Nat) (n m : Nat) : Nat :=
  natSumIncl (fun q => binom n q * dH (m - q)) m

/-- Main theorem answering MathOverflow 206438 (Ext and representations with fixed central characters):
1. **Central Character Vanishing**: If a central element $z$ acts by distinct scalars
   $\lambda_1 \ne \lambda_2$ on a resolution $P_\bullet$ and on $M_2$, then every $G$-equivariant
   map $P_i \to M_2$ is zero, so $\mathrm{Hom}_G$ and all $\mathrm{Ext}^i_G$ cochain spaces vanish.
2. **Character Twisting Autoequivalence**: Twisting by any character $\eta : G \to K^\times$
   shifts central characters by $\chi \mapsto \chi \cdot \eta|_{Z(G)}$ and gives a two-sided
   bijection $\mathrm{Hom}_G(M_1, M_2) \cong \mathrm{Hom}_G(M_1 \otimes \eta, M_2 \otimes \eta)$.
3. **Yoneda Self-Extensions Outside $R_\chi(G)$**: For $M \in R_\chi(G)$ and $\varphi \in H^1(G, K)$,
   $0 \to M \xrightarrow{\iota} E_\varphi \xrightarrow{\pi} M \to 0$ is exact ($\pi \circ \iota = 0$);
   for nonzero $M$, $E_\varphi \in R_\chi(G)$ iff $\varphi|_{Z(G)} = 0$; if $\varphi(z) \ne 0$ and
   $\chi(z) \ne 0$ for some $z \in Z(G)$, then $E_\varphi$ does not split as a $G$-module extension;
   and for $G = \mathbb{Z}^n$, the $n$ coordinate characters $\varphi_j : \mathbb{Z}^n \to K$ are
   additive homomorphisms that are $K$-linearly independent (spanning $H^1(\mathbb{Z}^n, K) \cong K^n$).
4. **Künneth Dimension & Euler–Poincaré Formula**: For $G = H \times \mathbb{Z}^n$:
   - Degree 0: $\mathrm{kunnethDim}(d_H, n, 0) = d_H(0)$.
   - Degree 1: $\mathrm{kunnethDim}(d_H, n, 1) = d_H(1) + n \cdot d_H(0)$ (so $\mathrm{Ext}^1_G = \mathrm{Ext}^1_{R_\chi}$ when $\mathrm{Hom} = 0$, and strictly larger by $n$ when $\mathrm{Hom} = 1, n \ge 1$).
   - Total Betti sum: $\sum_{m=0}^{D+n} \mathrm{kunnethDim}(d_H, n, m) = 2^n \cdot \sum_{p=0}^D d_H(p)$ when $d_H(p) = 0$ for $p > D$.
   - Euler–Poincaré vanishing: for all $n \ge 1$ and $d_H$ supported in degrees $\le D$,
     $\sum_{m=0}^{D+n} (-1)^m \mathrm{kunnethDim}(d_H, n, m) = 0$. -/
theorem main :
    -- (1) Central character vanishing in Hom_G and all Ext^i_G cochain degrees
    ((∀ {G K V₁ V₂ : Type} {GG : GroupData G} {KF : FieldData K}
        (M₁ : GModule GG KF V₁) (M₂ : GModule GG KF V₂)
        (Z : G → Prop) (χ₁ χ₂ : G → K),
        HasCentralCharOn M₁ Z χ₁ → HasCentralCharOn M₂ Z χ₂ →
        (∃ z, Z z ∧ χ₁ z ≠ χ₂ z) →
        ∀ (f : GHom M₁ M₂) (v : V₁), f.toFun v = M₂.vzero) ∧
      (∀ {G K V₂ : Type} {GG : GroupData G} {KF : FieldData K}
        (P : ResolutionData GG KF) (M₂ : GModule GG KF V₂)
        (Z : G → Prop) (χ₁ χ₂ : G → K),
        (∀ i, HasCentralCharOn (P.mod i) Z χ₁) → HasCentralCharOn M₂ Z χ₂ →
        (∃ z, Z z ∧ χ₁ z ≠ χ₂ z) →
        ∀ i : Nat, ExtCochainZero P M₂ i)) ∧
    -- (2) Character twisting autoequivalence
    ((∀ {G K V : Type} {GG : GroupData G} {KF : FieldData K}
        (M : GModule GG KF V) (η : GroupChar GG KF) (Z : G → Prop) (χ : G → K),
        HasCentralCharOn M Z χ →
        HasCentralCharOn (twistMod M η) Z (fun z => KF.mul (η.toFun z) (χ z))) ∧
      (∀ {G K V₁ V₂ : Type} {GG : GroupData G} {KF : FieldData K}
        (M₁ : GModule GG KF V₁) (M₂ : GModule GG KF V₂) (η : GroupChar GG KF),
        (∀ f : GHom M₁ M₂, untwistHom η (twistHom η f) = f) ∧
        (∀ g : GHom (twistMod M₁ η) (twistMod M₂ η), twistHom η (untwistHom η g) = g))) ∧
    -- (3) Explicit Yoneda self-extensions outside R_chi(G) and H^1(Z^n, K) = K^n
    ((∀ {G K V : Type} {GG : GroupData G} {KF : FieldData K}
        (M : GModule GG KF V) (φ : AdditiveChar GG KF),
        (∀ v, (jordanProj M φ).toFun ((jordanIn M φ).toFun v) = M.vzero) ∧
        (∀ u v, (jordanIn M φ).toFun u = (jordanIn M φ).toFun v → u = v) ∧
        (∀ v, ∃ a, (jordanProj M φ).toFun a = v)) ∧
      (∀ {G K V : Type} {GG : GroupData G} {KF : FieldData K}
        (M : GModule GG KF V) (φ : AdditiveChar GG KF) (Z : G → Prop) (χ : G → K),
        HasCentralCharOn M Z χ → (∀ z, Z z → χ z ≠ KF.zero) → (∃ v : V, v ≠ M.vzero) →
        (HasCentralCharOn (jordanExt M φ) Z χ ↔ ∀ z, Z z → φ.toFun z = KF.zero)) ∧
      (∀ {G K V : Type} {GG : GroupData G} {KF : FieldData K}
        (M : GModule GG KF V) (φ : AdditiveChar GG KF) (Z : G → Prop) (χ : G → K),
        HasCentralCharOn M Z χ → (∃ v : V, v ≠ M.vzero) →
        (∃ z, Z z ∧ χ z ≠ KF.zero ∧ φ.toFun z ≠ KF.zero) →
        ¬ ∃ s : GHom M (jordanExt M φ), ∀ v, (jordanProj M φ).toFun (s.toFun v) = v) ∧
      (∀ {K : Type} (KF : FieldData K) (n : Nat),
        (∀ j : Fin n,
          znCoordChar KF j (znGroup n).one = KF.zero ∧
          (∀ a b, znCoordChar KF j ((znGroup n).mul a b) =
            KF.add (znCoordChar KF j a) (znCoordChar KF j b)) ∧
          (∀ k : Fin n, znCoordChar KF j (znBasis k) = if j.val = k.val then KF.one else KF.zero)) ∧
        (∀ c : Fin n → K,
          (∀ a : Fin n → Int,
            kFinSum KF (fun j : Fin n => KF.mul (c j) (znCoordChar KF j a)) = KF.zero) →
          ∀ j : Fin n, c j = KF.zero))) ∧
    -- (4) Künneth dimension & Euler-Poincaré vanishing for H x Z^n
    ((∀ (dH : Nat → Nat) (n : Nat), kunnethDim dH n 0 = dH 0) ∧
      (∀ (dH : Nat → Nat) (n : Nat), kunnethDim dH n 1 = dH 1 + n * dH 0) ∧
      (∀ (dH : Nat → Nat) (n D : Nat),
        (∀ p, D < p → dH p = 0) →
        natSumIncl (fun m => kunnethDim dH n m) (D + n) =
          (2 ^ n) * natSumIncl dH D) ∧
      (∀ (dH : Nat → Nat) (n D : Nat),
        0 < n → (∀ p, D < p → dH p = 0) →
        intAltSum (fun m => kunnethDim dH n m) (D + n) = 0)) := by
  sorry

end OMA.S_mo_206438
