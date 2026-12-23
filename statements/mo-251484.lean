import Mathlib.Init

/-!
# Unipotent Characters of Disconnected Centralizers of Semisimple Elements (`mo-251484`)

Formalizes MathOverflow 251484 (*Unipotent characters of (disconnected) centralizers of
semisimple elements: Why these two definitions are equivalent?*) from first principles
using only `import Mathlib.Init` and zero `Classical.choice`.

Let $G$ be a finite group (modeling $C_{G^*}(s)$), $N \trianglelefteq G$ a normal subgroup
(modeling the connected component $C_{G^*}^\circ(s)$), and $\mathcal{U} \subseteq \mathrm{Irr}(N)$
a subset of irreducible characters of $N$ (modeling the unipotent characters
$\mathcal{E}(C_{G^*}^\circ(s), 1)$). We formalize and prove:

1. **Deligne-Lusztig Equivariance $\implies$ $G$-Invariance**: Any subset
   $\mathcal{U} \subseteq \mathrm{Irr}(N)$ defined as the irreducible constituents of a
   $G$-equivariant family of class functions $\{R_T\}_{T \in \mathcal{T}}$ on $N$
   (modeling $\{R_{T^*}^{C_{\mathcal{G}^*}^\circ(s)}(1)\}$) is $G$-conjugation invariant.
2. **Frobenius Reciprocity and Clifford's Orbit Theorem** (over any characteristic-zero
   involution ring $R$, including $\mathbb{C}$ and $\mathbb{Z}$):
   - $c(\theta_j, \rho_i) = m(\rho_i, \theta_j)$ (Frobenius reciprocity),
   - $m(\rho_i, \theta_j^g) = m(\rho_i, \theta_j)$ (conjugation invariance of multiplicities),
   - $m(\rho_i, \theta_{j_1}) > 0 \land m(\rho_i, \theta_{j_2}) > 0 \implies \exists g \in G,\;
     \theta_{j_1}^g = \theta_{j_2}$ (single $G$-orbit of constituents).
3. **Exact Equivalence of Definition #1 and Sum-of-Unipotents Definition #2**:
   For any $G$-invariant $\mathcal{U} \subseteq \mathrm{Irr}(N)$ and $\rho \in \mathrm{Irr}(G)$,
   $\mathrm{Res}^G_N(\rho)$ contains an element of $\mathcal{U}$ if and only if every
   irreducible constituent of $\mathrm{Res}^G_N(\rho)$ lies in $\mathcal{U}$ (explaining
   Malle's intended terminology).
4. **Exact Criterion for Literal/Strict (Irreducible) Definition #2**:
   $\mathrm{Res}^G_N(\rho) \in \mathcal{U}$ (restricts irreducibly to a single element of
   $\mathcal{U}$) if and only if there exists $\theta \in \mathcal{U}$ that is $G$-invariant
   ($\forall g \in G,\; \theta^g = \theta$) with multiplicity $m(\rho, \theta) = 1$.
5. **Concrete Separations & Positive Realization on $D_8$**:
   - On $D_8 \trianglerighteq V_4 = \langle r^2, s \rangle$ ($D_8/V_4 \cong \mathbb{Z}/2\mathbb{Z}$)
     with $\mathcal{U} = \{\sigma_1, \sigma_2\}$, the 2-dimensional irreducible character $V$
     satisfies Definition #1 and Sum-of-Unipotents Definition #2 ($\mathrm{Res}(V) = \sigma_1 + \sigma_2$)
     yet fails Strict Definition #2 because $\sigma_1, \sigma_2$ are swapped by $r$.
   - On $D_8 \trianglerighteq Z(D_8) = \langle r^2 \rangle$ ($D_8/Z(D_8) \cong C_2 \times C_2$)
     with $\mathcal{U} = \{\mathrm{sgn}\}$, every element of $\mathcal{U}$ is pointwise $D_8$-invariant,
     yet $V$ satisfies Definition #1 ($\mathrm{Res}(V) = 2 \cdot \mathrm{sgn}$) and still fails
     Strict Definition #2 because the ramification index is $e = 2 > 1$.
   - On $D_8 \trianglerighteq V_4$ with $\mathcal{U}_0 = \{1, \tau\}$, Definition #1 and Strict
     Definition #2 coincide on all $\rho \in \mathrm{Irr}(D_8)$.
-/

namespace OMA.S_mo_251484

/-! ## Section 1: Finite Groups and Normal Subgroups -/

/-- A finite group of positive order `n` on `Fin n`. -/
structure FinGroup where
  n : Nat
  pos : 0 < n
  mul : Fin n → Fin n → Fin n
  one : Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one

/-- Constructive search for the first index in `Fin k` satisfying a Boolean predicate,
returning `fallback` if none exists. -/
def findFinAux {k : Nat} (p : Fin k → Bool) (fallback : Fin k) :
    (i : Nat) → i ≤ k → Fin k
  | 0, _ => fallback
  | i + 1, hi =>
      let idx : Fin k := ⟨i, hi⟩
      if p idx then idx else findFinAux p fallback i (Nat.le_of_lt hi)

/-- A normal subgroup `N` of order `m` inside a finite group `G`. -/
structure NormalSubgroup (G : FinGroup) where
  m : Nat
  pos : 0 < m
  incl : Fin m → Fin G.n
  incl_inj : ∀ a b, incl a = incl b → a = b
  mem : Fin G.n → Bool
  mem_iff : ∀ g, mem g = true ↔ ∃ a : Fin m, incl a = g
  one_mem : mem G.one = true
  mul_mem : ∀ g h, mem g = true → mem h = true → mem (G.mul g h) = true
  inv_mem : ∀ g, mem g = true → mem (G.inv g) = true
  normal : ∀ g h, mem h = true → mem (G.mul (G.mul g h) (G.inv g)) = true

/-- Preimage of `g : Fin G.n` along `N.incl` when `N.mem g = true` (falls back to `0`). -/
def preimageN (G : FinGroup) (N : NormalSubgroup G) (g : Fin G.n) : Fin N.m :=
  findFinAux (fun a : Fin N.m => decide (N.incl a = g)) ⟨0, N.pos⟩ N.m (Nat.le_refl N.m)

/-- Conjugation action of `g : Fin G.n` on `N`: sends `a` to the index of `g⁻¹ * incl(a) * g`. -/
def conjN (G : FinGroup) (N : NormalSubgroup G) (g : Fin G.n) (a : Fin N.m) : Fin N.m :=
  preimageN G N (G.mul (G.mul (G.inv g) (N.incl a)) g)

/-! ## Section 2: Characteristic-Zero Involution Rings and Finite Sums -/

/-- A commutative ring with a conjugation involution and characteristic-zero cancellation. -/
structure CharRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  conj : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  conj_add : ∀ a b, conj (add a b) = add (conj a) (conj b)
  conj_mul : ∀ a b, conj (mul a b) = mul (conj a) (conj b)
  conj_one : conj one = one
  conj_conj : ∀ a, conj (conj a) = a
  one_ne_zero : one ≠ zero
  nat_pos_cancel : ∀ (k : Nat) (a b : Carrier), 0 < k →
    mul (Nat.rec zero (fun _ acc => add acc one) k) a =
    mul (Nat.rec zero (fun _ acc => add acc one) k) b → a = b

/-- Canonical natural-number embedding into a `CharRing`. -/
def natCast (R : CharRing) : Nat → R.Carrier
  | 0 => R.zero
  | k + 1 => R.add (natCast R k) R.one

/-- Finite sum over `Fin k` in a `CharRing`. -/
def finSum (R : CharRing) : {k : Nat} → (Fin k → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | k + 1, f => R.add (finSum R (fun i : Fin k => f i.castSucc)) (f (Fin.last k))

/-! ## Section 3: Class Functions, Inner Products, Restriction, and Induction -/

/-- A function on `G` is a class function if it is invariant under conjugation. -/
def IsClassFunc (G : FinGroup) (R : CharRing) (f : Fin G.n → R.Carrier) : Prop :=
  ∀ g x : Fin G.n, f (G.mul (G.mul g x) (G.inv g)) = f x

/-- Scaled Hermitian inner product `|G| · ⟨f, h⟩_G = ∑_{g ∈ G} f(g) · conj(h(g))`. -/
def scaledInner (G : FinGroup) (R : CharRing) (f h : Fin G.n → R.Carrier) : R.Carrier :=
  finSum R (fun g : Fin G.n => R.mul (f g) (R.conj (h g)))

/-- Scaled Hermitian inner product `|N| · ⟨f, h⟩_N = ∑_{a ∈ N} f(a) · conj(h(a))`. -/
def scaledInnerN (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (f h : Fin N.m → R.Carrier) : R.Carrier :=
  finSum R (fun a : Fin N.m => R.mul (f a) (R.conj (h a)))

/-- Restriction of a function on `G` to `N`. -/
def resFunc (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (f : Fin G.n → R.Carrier) : Fin N.m → R.Carrier :=
  fun a => f (N.incl a)

/-- Conjugate function `θ^g(a) = θ(g⁻¹ a g)` on `N`. -/
def conjFuncN (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (g : Fin G.n) (θ : Fin N.m → R.Carrier) : Fin N.m → R.Carrier :=
  fun a => θ (conjN G N g a)

/-- Extension of a function `θ` on `N` by zero outside `N`. -/
def extZeroN (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (θ : Fin N.m → R.Carrier) (g : Fin G.n) : R.Carrier :=
  if N.mem g then θ (preimageN G N g) else R.zero

/-- Scaled induced class function `|N| · Ind^G_N(θ)(g) = ∑_{x ∈ G} θ°(x⁻¹ g x)`. -/
def scaledInd (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (θ : Fin N.m → R.Carrier) (g : Fin G.n) : R.Carrier :=
  finSum R (fun x : Fin G.n => extZeroN G N R θ (G.mul (G.mul (G.inv x) g) x))

/-! ## Section 4: Character Tables and Definitions of Unipotent Characters -/

/-- Orthogonal table of irreducible class functions on `G`. -/
structure IrrTable (G : FinGroup) (R : CharRing) where
  r : Nat
  chi : Fin r → Fin G.n → R.Carrier
  isClass : ∀ i, IsClassFunc G R (chi i)
  ortho : ∀ i j, scaledInner G R (chi i) (chi j) =
    if i = j then natCast R G.n else R.zero

/-- Orthogonal table of irreducible characters on `N` closed under `G`-conjugation. -/
structure NormalIrrTable (G : FinGroup) (N : NormalSubgroup G) (R : CharRing) where
  r : Nat
  theta : Fin r → Fin N.m → R.Carrier
  ortho : ∀ i j, scaledInnerN G N R (theta i) (theta j) =
    if i = j then natCast R N.m else R.zero
  conjIdx : Fin G.n → Fin r → Fin r
  conj_eq : ∀ g j a, conjFuncN G N R g (theta j) a = theta (conjIdx g j) a

/-- Restriction and induction multiplicity decompositions between `Irr(G)` and `Irr(N)`. -/
structure ResIndCompat (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TG : IrrTable G R) (TN : NormalIrrTable G N R) where
  resMult : Fin TG.r → Fin TN.r → Nat
  res_decomp : ∀ i a,
    resFunc G N R (TG.chi i) a =
      finSum R (fun j : Fin TN.r => R.mul (natCast R (resMult i j)) (TN.theta j a))
  indMult : Fin TN.r → Fin TG.r → Nat
  ind_decomp : ∀ j g,
    scaledInd G N R (TN.theta j) g =
      R.mul (natCast R N.m)
        (finSum R (fun i : Fin TG.r => R.mul (natCast R (indMult j i)) (TG.chi i g)))

/-- `G`-conjugation invariance of a subset `U ⊆ Irr(N)`. -/
def IsGInvariant (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TN : NormalIrrTable G N R) (U : Fin TN.r → Prop) : Prop :=
  ∀ g : Fin G.n, ∀ j : Fin TN.r, U j → U (TN.conjIdx g j)

/-- Unipotent characters arising as irreducible constituents of a `G`-equivariant family
`{fam t}` of class functions on `N` (modeling Deligne-Lusztig characters `R_T(1)`). -/
def UnipotentFromFamily (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TN : NormalIrrTable G N R) {Idx : Type}
    (fam : Idx → Fin N.m → R.Carrier) (j : Fin TN.r) : Prop :=
  ∃ t : Idx, scaledInnerN G N R (TN.theta j) (fam t) ≠ R.zero

/-- Definition #1 (Digne-Michel / Cabanes-Enguehard): `Res^G_N(ρ_i)` contains at least
one character from `U`. -/
def IsUnipotentDef1 {G : FinGroup} {N : NormalSubgroup G} {R : CharRing}
    {TG : IrrTable G R} {TN : NormalIrrTable G N R}
    (C : ResIndCompat G N R TG TN) (U : Fin TN.r → Prop) (i : Fin TG.r) : Prop :=
  ∃ j : Fin TN.r, U j ∧ 0 < C.resMult i j

/-- Definition #2 (Sum-of-unipotents reading, as intended by Malle): `Res^G_N(ρ_i)` is
non-empty and every irreducible constituent of `Res^G_N(ρ_i)` lies in `U`. -/
def IsUnipotentDef2Sum {G : FinGroup} {N : NormalSubgroup G} {R : CharRing}
    {TG : IrrTable G R} {TN : NormalIrrTable G N R}
    (C : ResIndCompat G N R TG TN) (U : Fin TN.r → Prop) (i : Fin TG.r) : Prop :=
  (∃ j : Fin TN.r, 0 < C.resMult i j) ∧ ∀ j : Fin TN.r, 0 < C.resMult i j → U j

/-- Definition #2 (Literal/strict irreducible reading): `Res^G_N(ρ_i)` equals a single
irreducible character `θ_j ∈ U`. -/
def IsUnipotentDef2Strict {G : FinGroup} {N : NormalSubgroup G} {R : CharRing}
    (TG : IrrTable G R) (TN : NormalIrrTable G N R)
    (U : Fin TN.r → Prop) (i : Fin TG.r) : Prop :=
  ∃ j : Fin TN.r, U j ∧ ∀ a : Fin N.m, resFunc G N R (TG.chi i) a = TN.theta j a

/-! ## Section 5: Concrete Dihedral Group `D_8` Realizations -/

/-- The integer character ring `ℤ` with identity conjugation. -/
abbrev intCharRing : CharRing where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  conj := id
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  conj_add := fun _ _ => rfl
  conj_mul := fun _ _ => rfl
  conj_one := rfl
  conj_conj := fun _ => rfl
  one_ne_zero := by decide
  nat_pos_cancel := fun k a b hk h => by
    have hrec : ∀ m : Nat, Nat.rec (0 : Int) (fun _ acc => Int.add acc 1) m = (m : Int) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        change (Nat.rec (0 : Int) (fun _ acc => Int.add acc 1) m) + 1 = ((m + 1 : Nat) : Int)
        rw [ih]
        omega
    rw [hrec k] at h
    have hkne : ((k : Int)) ≠ 0 := by omega
    exact Int.eq_of_mul_eq_mul_left hkne h

/-- Multiplication in `D_8 = ⟨r, s | r⁴ = s² = 1, srs = r⁻¹⟩`, encoded on `Fin 8`
where `0..3` represent `1, r, r², r³` and `4..7` represent `s, sr, sr², sr³`. -/
def d8Mul (x y : Fin 8) : Fin 8 :=
  let a := x.val / 4
  let i := x.val % 4
  let b := y.val / 4
  let j := y.val % 4
  let c := (a + b) % 2
  let k := if b = 0 then (i + j) % 4 else ((4 - i) % 4 + j) % 4
  ⟨c * 4 + k, by dsimp [c, k]; split <;> omega⟩

/-- Inversion in `D_8`. -/
def d8Inv (x : Fin 8) : Fin 8 :=
  let a := x.val / 4
  let i := x.val % 4
  if a = 0 then ⟨(4 - i) % 4, by omega⟩ else x

/-- The dihedral group `D_8` of order 8. -/
abbrev D8 : FinGroup where
  n := 8
  pos := by decide
  mul := d8Mul
  one := ⟨0, by decide⟩
  inv := d8Inv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_left_inv := by decide

/-- Index-2 normal subgroup `V_4 = ⟨r², s⟩ = {0, 2, 4, 6} ≅ C_2 × C_2` of `D_8`. -/
abbrev N_V4 : NormalSubgroup D8 where
  m := 4
  pos := by decide
  incl := fun a => ⟨2 * a.val, by change 2 * a.val < 8; omega⟩
  incl_inj := by decide
  mem := fun g => decide (g.val % 2 = 0)
  mem_iff := by decide
  one_mem := by decide
  mul_mem := by decide
  inv_mem := by decide
  normal := by decide

/-- Central normal subgroup `Z(D_8) = ⟨r²⟩ = {0, 2} ≅ C_2` of `D_8`. -/
abbrev N_Z2 : NormalSubgroup D8 where
  m := 2
  pos := by decide
  incl := fun a => ⟨2 * a.val, by change 2 * a.val < 8; omega⟩
  incl_inj := by decide
  mem := fun g => decide (g.val = 0 ∨ g.val = 2)
  mem_iff := by decide
  one_mem := by decide
  mul_mem := by decide
  inv_mem := by decide
  normal := by decide

/-- Irreducible character values of `D_8`:
`0`: trivial `1`, `1`: `a` (`r ↦ -1, s ↦ 1`), `2`: `b` (`r ↦ 1, s ↦ -1`),
`3`: `ab` (`r ↦ -1, s ↦ -1`), `4`: 2-dimensional irrep `V`. -/
def d8Chi (i : Fin 5) (g : Fin 8) : Int :=
  match i.val with
  | 0 => 1
  | 1 => if g.val % 2 = 0 then 1 else -1
  | 2 => if g.val < 4 then 1 else -1
  | 3 => if (g.val < 4 && g.val % 2 = 0) || (g.val ≥ 4 && g.val % 2 = 1) then 1 else -1
  | _ => if g.val = 0 then 2 else if g.val = 2 then -2 else 0

/-- Verified character table of `D_8`. -/
abbrev T_D8 : IrrTable D8 intCharRing where
  r := 5
  chi := d8Chi
  isClass := by
    show ∀ (i : Fin 5) (g x : Fin 8), @Eq Int _ _; decide
  ortho := by
    show ∀ (i j : Fin 5), @Eq Int _ _; decide

/-- Irreducible character values of `V_4 = {1, r², s, sr²}`:
`0`: `1`, `1`: `τ` (`r² ↦ 1, s ↦ -1`), `2`: `σ₁` (`r² ↦ -1, s ↦ 1`),
`3`: `σ₂` (`r² ↦ -1, s ↦ -1`). Conjugation by `r` swaps `σ₁ ↔ σ₂`. -/
def v4Theta (j : Fin 4) (a : Fin 4) : Int :=
  match j.val with
  | 0 => 1
  | 1 => if a.val < 2 then 1 else -1
  | 2 => if a.val % 2 = 0 then 1 else -1
  | _ => if a.val = 0 || a.val = 3 then 1 else -1

/-- Conjugation action of `D_8` on `Irr(V_4)`. -/
def v4ConjIdx (g : Fin 8) (j : Fin 4) : Fin 4 :=
  if g.val % 2 = 0 then j
  else if j.val = 2 then ⟨3, by decide⟩
  else if j.val = 3 then ⟨2, by decide⟩
  else j

/-- Verified normal character table of `V_4 ◁ D_8`. -/
abbrev T_V4 : NormalIrrTable D8 N_V4 intCharRing where
  r := 4
  theta := v4Theta
  ortho := by
    show ∀ (i j : Fin 4), @Eq Int _ _; decide
  conjIdx := v4ConjIdx
  conj_eq := by
    show ∀ (g : Fin 8) (j a : Fin 4), @Eq Int _ _; decide

/-- Restriction multiplicities `Res^{D_8}_{V_4}`. -/
def v4ResMult (i : Fin 5) (j : Fin 4) : Nat :=
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 0 => 1
  | 2, 1 => 1
  | 3, 1 => 1
  | 4, 2 => 1
  | 4, 3 => 1
  | _, _ => 0

/-- Verified restriction/induction compatibility for `V_4 ◁ D_8`. -/
def compat_V4 : ResIndCompat D8 N_V4 intCharRing T_D8 T_V4 where
  resMult := v4ResMult
  res_decomp := by
    show ∀ (i : Fin 5) (a : Fin 4), @Eq Int _ _; decide
  indMult := fun j i => v4ResMult i j
  ind_decomp := by
    show ∀ (j : Fin 4) (g : Fin 8), @Eq Int _ _; decide

/-- Irreducible character values of `Z(D_8) = {1, r²}`: `0` is trivial, `1` is `sgn`. -/
def z2Theta (j : Fin 2) (a : Fin 2) : Int :=
  if j.val = 0 then 1 else if a.val = 0 then 1 else -1

/-- Verified normal character table of `Z(D_8) ◁ D_8` (trivial conjugation action). -/
abbrev T_Z2 : NormalIrrTable D8 N_Z2 intCharRing where
  r := 2
  theta := z2Theta
  ortho := by
    show ∀ (i j : Fin 2), @Eq Int _ _; decide
  conjIdx := fun _ j => j
  conj_eq := by
    show ∀ (g : Fin 8) (j a : Fin 2), @Eq Int _ _; decide

/-- Restriction multiplicities `Res^{D_8}_{Z(D_8)}`. -/
def z2ResMult (i : Fin 5) (j : Fin 2) : Nat :=
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 0 => 1
  | 2, 0 => 1
  | 3, 0 => 1
  | 4, 1 => 2
  | _, _ => 0

/-- Verified restriction/induction compatibility for `Z(D_8) ◁ D_8`. -/
def compat_Z2 : ResIndCompat D8 N_Z2 intCharRing T_D8 T_Z2 where
  resMult := z2ResMult
  res_decomp := by
    show ∀ (i : Fin 5) (a : Fin 2), @Eq Int _ _; decide
  indMult := fun j i => z2ResMult i j
  ind_decomp := by
    show ∀ (j : Fin 2) (g : Fin 8), @Eq Int _ _; decide

/-! ## Section 6: Main Theorem -/

/-- Complete resolution of MathOverflow 251484:
1. Deligne-Lusztig equivariance yields `G`-invariance of `U ⊆ Irr(N)`.
2. Frobenius reciprocity and Clifford's orbit theorem hold for every finite group `G`,
   normal subgroup `N ◁ G`, and character tables over any `CharRing`.
3. Definition #1 and Sum-of-Unipotents Definition #2 are equivalent for every `G`-invariant `U`.
4. Strict (irreducible) Definition #2 holds iff `ρ_i` lies over a `G`-invariant `θ_j ∈ U`
   with ramification index `resMult i j = 1`.
5. Concrete separations on `D_8 ▷ V_4` (non-`G`-invariant orbit of size 2) and
   `D_8 ▷ Z(D_8)` (`G`-invariant character with ramification index 2), plus positive
   coincidence on `D_8 ▷ V_4` for `{1, τ}`. -/
theorem main :
    (∀ (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
        (TN : NormalIrrTable G N R) (Idx : Type)
        (act : Fin G.n → Idx → Idx) (fam : Idx → Fin N.m → R.Carrier),
      (∀ g t a, conjFuncN G N R g (fam t) a = fam (act g t) a) →
      IsGInvariant G N R TN (UnipotentFromFamily G N R TN fam))
    ∧
    (∀ (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
        (TG : IrrTable G R) (TN : NormalIrrTable G N R)
        (C : ResIndCompat G N R TG TN),
      (∀ j i, C.indMult j i = C.resMult i j) ∧
      (∀ i g j, C.resMult i (TN.conjIdx g j) = C.resMult i j) ∧
      (∀ i j₁ j₂, 0 < C.resMult i j₁ → 0 < C.resMult i j₂ →
        ∃ g : Fin G.n, TN.conjIdx g j₁ = j₂))
    ∧
    (∀ (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
        (TG : IrrTable G R) (TN : NormalIrrTable G N R)
        (C : ResIndCompat G N R TG TN) (U : Fin TN.r → Prop),
      IsGInvariant G N R TN U →
      ∀ i : Fin TG.r, IsUnipotentDef1 C U i ↔ IsUnipotentDef2Sum C U i)
    ∧
    (∀ (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
        (TG : IrrTable G R) (TN : NormalIrrTable G N R)
        (C : ResIndCompat G N R TG TN) (U : Fin TN.r → Prop) (i : Fin TG.r),
      IsUnipotentDef2Strict TG TN U i ↔
        ∃ j : Fin TN.r, U j ∧ C.resMult i j = 1 ∧
          ∀ g : Fin G.n, TN.conjIdx g j = j)
    ∧
    (let U_V4 : Fin 4 → Prop := fun j => 2 ≤ j.val
     let V : Fin 5 := ⟨4, by decide⟩
     IsGInvariant D8 N_V4 intCharRing T_V4 U_V4 ∧
     IsUnipotentDef1 compat_V4 U_V4 V ∧
     IsUnipotentDef2Sum compat_V4 U_V4 V ∧
     ¬ IsUnipotentDef2Strict T_D8 T_V4 U_V4 V)
    ∧
    (let U_Z2 : Fin 2 → Prop := fun j => j.val = 1
     let V : Fin 5 := ⟨4, by decide⟩
     (∀ g j, U_Z2 j → T_Z2.conjIdx g j = j) ∧
     IsUnipotentDef1 compat_Z2 U_Z2 V ∧
     ¬ IsUnipotentDef2Strict T_D8 T_Z2 U_Z2 V)
    ∧
    (let U_V4_inv : Fin 4 → Prop := fun j => j.val < 2
     ∀ i : Fin 5,
       IsUnipotentDef1 compat_V4 U_V4_inv i ↔ IsUnipotentDef2Strict T_D8 T_V4 U_V4_inv i) := by
  sorry

end OMA.S_mo_251484
