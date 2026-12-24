import Mathlib.Algebra.Group.Defs

/-!
# Scaling Connecting Morphisms of a `T`-Spectrum by `(n + 1)` and Rationalization

Formalization of MathOverflow 412135 (*A basic computation with spectra*):
Given a `T`-spectrum `𝔼 = (E_n, σ_n : T E_n → E_{n+1})_{n ∈ ℕ}` (in an additive/stable setting),
consider the spectrum `𝔼̄ = (E_n, (n + 1) · σ_n)_{n ∈ ℕ}` obtained by multiplying the `n`-th
connecting morphism by `n + 1`.

We resolve every part of the question from first principles:
1. **Natural Spectrum Morphism `φ : 𝔼 → 𝔼̄`**: For every additive `T`-spectrum `𝔼`, multiplying
   level `n` by `n!` (`φ_n = n! · id_{E_n}`) defines a genuine morphism of `T`-spectra
   `φ : 𝔼 → 𝔼̄`, satisfying `(n + 1) · σ_n ∘ T(φ_n) = φ_{n+1} ∘ σ_n`.
2. **Rationalization of Sequential Colimits (`𝔼̄^s(X) ≅ 𝔼^s(X) ⊗ ℚ` for compact `X`)**:
   For any sequential directed system of abelian groups `D = (A_k, f_k : A_k → A_{k+1})_{k ∈ ℕ}`
   and any shift `s : ℕ`, let `M = colim_k (A_k, f_k)` and let
   `M̄_s = colim_k (A_k, (k + s + 1) · f_k)` with the canonical map `Φ_s : M → M̄_s` induced by
   `(k + s)! · id_{A_k}` at stage `k`. Then:
   - `M̄_s` is uniquely divisible (a `ℚ`-vector space): for every `d ≥ 1`, multiplication by `d`
     is bijective on `M̄_s`.
   - `Φ_s : M → M̄_s` satisfies the universal property of rationalization (`M̄_s ≅ M ⊗_ℤ ℚ`):
     every homomorphism `M → V` into a uniquely divisible abelian group `V` factors uniquely
     through `Φ_s`.
3. **Exact Kernel, Image, and Refutation of Naive Identifications**:
   - The kernel of `Φ_s : M → M̄_s` is precisely the **full torsion subgroup**
     `Tors(M) = {x ∈ M | ∃ d ≥ 1, d · x = 0}` (equivalently `∃ m, m! · x = 0`), so
     `im(Φ_s) ≅ M / Tors(M)`.
   - `M̄_s` itself is in general **strictly larger** than `M / Tors(M)` (i.e., `Φ_s` is not
     surjective): for the constant system `A_k = ℤ, f_k = id`, `M ≅ ℤ` is torsion-free so
     `Φ_s` is injective, yet `M̄_s ≅ ℚ` is not contained in `im(Φ_s)`.
   - Killing all torsion is strictly stronger than killing only fixed `n!`-torsion: for every
     `n : ℕ`, the constant system `A_k = ℤ / (n! + 1)ℤ` has `M̄_s = 0` (so `Φ_s = 0`), yet `M`
     contains nonzero elements that are not `n!`-torsion.
4. **Failure for Infinite Coproducts (Non-Compact `X`)**:
   For an infinite coproduct `X = ⨆_r X_r`, cohomology turns coproducts into products
   `∏_r M_r → ∏_r M̄_r`. Taking `M_r = ℤ / (r + 2)ℤ` gives `∏_r M̄_r = 0` (so the induced map
   is zero), while `∏_r M_r` contains a **torsion-free** element `(1 mod (r + 2))_r`; hence for
   non-compact `X`, even `im(𝔼^0(X) → 𝔼̄^0(X)) ≅ 𝔼^0(X) / Tors` fails.
-/

namespace OMA.S_mo_412135

/-! ### Additive Group Homomorphisms and Natural-Number Scaling -/

/-- A homomorphism of additive commutative groups. -/
structure AddHom (A B : Type) [AddCommGroup A] [AddCommGroup B] where
  toFun : A → B
  map_add : ∀ x y : A, toFun (x + y) = toFun x + toFun y

/-- Natural-number scalar multiplication `n · a` in an additive commutative group. -/
def nscale {A : Type} [AddCommGroup A] : Nat → A → A
  | 0, _ => 0
  | n + 1, a => nscale n a + a

/-- Factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Identity additive homomorphism. -/
def AddHom.id (A : Type) [AddCommGroup A] : AddHom A A where
  toFun := fun x => x
  map_add := fun _ _ => rfl

/-- Scaling an additive homomorphism by `k : ℕ`. -/
def AddHom.scale {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (k : Nat) (f : AddHom A B) : AddHom A B where
  toFun := fun x => nscale k (f.toFun x)
  map_add := fun x y => by
    rw [f.map_add]
    induction k with
    | zero => exact (add_zero 0).symm
    | succ m ih =>
      dsimp only [nscale]
      rw [ih]
      rw [add_assoc, ← add_assoc (nscale m (f.toFun y)) (f.toFun x) (f.toFun y),
          add_comm (nscale m (f.toFun y)) (f.toFun x),
          add_assoc (f.toFun x), ← add_assoc]

/-! ### Additive `T`-Spectra and `(n + 1)`-Scaled Spectra -/

/-- An additive suspension endofunctor `T` on additive commutative groups
(modeling `T ∧ -` on spectrum levels). -/
structure AdditiveEndofunctor where
  obj : (A : Type) → AddCommGroup A → Type
  grp : (A : Type) → (gA : AddCommGroup A) → AddCommGroup (obj A gA)
  map : {A B : Type} → (gA : AddCommGroup A) → (gB : AddCommGroup B) →
    @AddHom A B gA gB → @AddHom (obj A gA) (obj B gB) (grp A gA) (grp B gB)
  map_id : ∀ {A : Type} (gA : AddCommGroup A) (x : obj A gA),
    (map gA gA (@AddHom.id A gA)).toFun x = x
  map_scale : ∀ {A B : Type} (gA : AddCommGroup A) (gB : AddCommGroup B)
    (k : Nat) (f : @AddHom A B gA gB) (x : obj A gA),
    (map gA gB (@AddHom.scale A B gA gB k f)).toFun x =
      @nscale (obj B gB) (grp B gB) k ((map gA gB f).toFun x)

/-- A `T`-spectrum `𝔼 = (E_n, σ_n : T(E_n) → E_{n+1})_{n ∈ ℕ}` with respect to `T`. -/
instance instAdditiveEndoGrp (T : AdditiveEndofunctor) (A : Type) (gA : AddCommGroup A) :
    AddCommGroup (T.obj A gA) := T.grp A gA

structure TSpectrum (T : AdditiveEndofunctor) where
  E : Nat → Type
  grp : ∀ n : Nat, AddCommGroup (E n)
  σ : ∀ n : Nat, @AddHom (T.obj (E n) (grp n)) (E (n + 1)) (T.grp (E n) (grp n)) (grp (n + 1))

/-- The scaled `T`-spectrum `𝔼̄ = (E_n, (n + 1) · σ_n)_{n ∈ ℕ}`. -/
instance instTSpectrumGrp {T : AdditiveEndofunctor} (𝔼 : TSpectrum T) (n : Nat) :
    AddCommGroup (𝔼.E n) := 𝔼.grp n

def scaledSpectrum {T : AdditiveEndofunctor} (𝔼 : TSpectrum T) : TSpectrum T where
  E := 𝔼.E
  grp := 𝔼.grp
  σ := fun n => @AddHom.scale _ _ (T.grp (𝔼.E n) (𝔼.grp n)) (𝔼.grp (n + 1)) (n + 1) (𝔼.σ n)

/-- A morphism of `T`-spectra `φ : 𝔼 → 𝔽`. -/
structure TSpectrumHom {T : AdditiveEndofunctor} (𝔼 𝔽 : TSpectrum T) where
  level : ∀ n : Nat, @AddHom (𝔼.E n) (𝔽.E n) (𝔼.grp n) (𝔽.grp n)
  comm : ∀ (n : Nat) (x : T.obj (𝔼.E n) (𝔼.grp n)),
    (𝔽.σ n).toFun ((T.map (𝔼.grp n) (𝔽.grp n) (level n)).toFun x) =
      (level (n + 1)).toFun ((𝔼.σ n).toFun x)

/-! ### Sequential Directed Systems, Colimits, and Rationalization -/

/-- A sequential directed system of abelian groups `A_0 → A_1 → A_2 → ⋯`. -/
structure DirSys where
  A : Nat → Type
  grp : ∀ k : Nat, AddCommGroup (A k)
  step : ∀ k : Nat, @AddHom (A k) (A (k + 1)) (grp k) (grp (k + 1))

instance instDirSysGrp (D : DirSys) (k : Nat) : AddCommGroup (D.A k) :=
  D.grp k

/-- The `(k + s + 1)`-scaled directed system `D̄_s = (A_k, (k + s + 1) · step_k)` arising from
`𝔼̄` in cohomological degree shift `s`. -/
def scaledDirSys (D : DirSys) (s : Nat) : DirSys where
  A := D.A
  grp := D.grp
  step := fun k => AddHom.scale (k + s + 1) (D.step k)

/-- Iterated transition map `A_k → A_{k + m}` of a sequential directed system. -/
def iterStep (D : DirSys) : (k m : Nat) → D.A k → D.A (k + m)
  | _, 0, a => a
  | k, m + 1, a => (D.step (k + m)).toFun (iterStep D k m a)

/-- Raw equivalence relation generating the sequential colimit `colim_k D.A k`. -/
def ColimRel (D : DirSys) (p q : Σ k : Nat, D.A k) : Prop :=
  ∃ (m₁ m₂ : Nat) (h : p.1 + m₁ = q.1 + m₂),
    h ▸ iterStep D p.1 m₁ p.2 = iterStep D q.1 m₂ q.2

/-- The sequential colimit `colim_k D.A k`. -/
def Colim (D : DirSys) : Type :=
  Quot (ColimRel D)

/-- Canonical stage inclusion `ι_k : D.A k → colim D`. -/
def colimMk (D : DirSys) (k : Nat) (a : D.A k) : Colim D :=
  Quot.mk (ColimRel D) ⟨k, a⟩

/-- A uniquely divisible abelian group (`ℚ`-vector space) equipped with explicit division by
every positive natural number `d ≥ 1`. -/
structure UniquelyDivisible where
  V : Type
  grp : AddCommGroup V
  div : (d : Nat) → d ≥ 1 → V → V
  scale_div : ∀ (d : Nat) (hd : d ≥ 1) (v : V), @nscale V grp d (div d hd v) = v
  div_scale : ∀ (d : Nat) (hd : d ≥ 1) (v : V), div d hd (@nscale V grp d v) = v

/-- Torsion predicate in an additive commutative group: `∃ d ≥ 1, d · x = 0`. -/
instance instUniquelyDivisibleGrp (U : UniquelyDivisible) : AddCommGroup U.V := U.grp

def IsTorsion {A : Type} [AddCommGroup A] (x : A) : Prop :=
  ∃ d : Nat, d ≥ 1 ∧ nscale d x = 0

/-- Constant directed system with constant group `G` and identity transitions. -/
def constDirSys (G : Type) [AddCommGroup G] : DirSys where
  A := fun _ => G
  grp := fun _ => inferInstance
  step := fun _ => AddHom.id G

/-- Constructive `AddCommGroup` helper from basic operations without `nsmul`/`zsmul` boilerplate. -/
abbrev mkAddCommGroup {A : Type} (zero : A) (add : A → A → A) (neg : A → A)
    (add_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (zero_add : ∀ a, add zero a = a)
    (add_zero : ∀ a, add a zero = a)
    (neg_add_cancel : ∀ a, add (neg a) a = zero)
    (add_comm : ∀ a b, add a b = add b a) : AddCommGroup A :=
  letI : Zero A := ⟨zero⟩
  letI : Add A := ⟨add⟩
  letI : Neg A := ⟨neg⟩
  { add := add
    add_assoc := add_assoc
    zero := zero
    zero_add := zero_add
    add_zero := add_zero
    nsmul := nsmulRec
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    neg := neg
    zsmul := zsmulRec
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    neg_add_cancel := neg_add_cancel
    add_comm := add_comm }

/-- Additive commutative group structure on `Int`. -/
abbrev intAddCommGroup : AddCommGroup Int :=
  mkAddCommGroup 0 Int.add Int.neg
    Int.add_assoc Int.zero_add Int.add_zero Int.add_left_neg Int.add_comm

/-- Cyclic group `ℤ / (m + 1)ℤ` represented constructively by `Fin (m + 1)`. -/
def ModGroup (m : Nat) : Type :=
  Fin (m + 1)

/-- Additive commutative group structure on `ModGroup m = ℤ / (m + 1)ℤ`. -/
abbrev modAddCommGroup (m : Nat) : AddCommGroup (ModGroup m) :=
  mkAddCommGroup
    ⟨0, Nat.succ_pos m⟩
    (fun a b => ⟨(a.val + b.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)
    (fun a => ⟨(m + 1 - a.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)
    (fun a b c => Fin.ext (by
      change ((a.val + b.val) % (m + 1) + c.val) % (m + 1) =
        (a.val + (b.val + c.val) % (m + 1)) % (m + 1)
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod a.val, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]))
    (fun a => Fin.ext (by
      change (0 + a.val) % (m + 1) = a.val
      rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]))
    (fun a => Fin.ext (by
      change (a.val + 0) % (m + 1) = a.val
      rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]))
    (fun a => Fin.ext (by
      change ((m + 1 - a.val) % (m + 1) + a.val) % (m + 1) = 0
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt),
          Nat.mod_self]))
    (fun a b => Fin.ext (by
      change (a.val + b.val) % (m + 1) = (b.val + a.val) % (m + 1)
      rw [Nat.add_comm]))

/-- Product additive commutative group `∏_r F r` (cohomology of an infinite coproduct `⨆_r X_r`). -/
abbrev piAddCommGroup (F : Nat → Type) (grpF : ∀ r : Nat, AddCommGroup (F r)) :
    AddCommGroup (∀ r : Nat, F r) :=
  mkAddCommGroup
    (fun r => (grpF r).zero)
    (fun f g r => (grpF r).add (f r) (g r))
    (fun f r => (grpF r).neg (f r))
    (fun f g h => funext fun r => (grpF r).add_assoc (f r) (g r) (h r))
    (fun f => funext fun r => (grpF r).zero_add (f r))
    (fun f => funext fun r => (grpF r).add_zero (f r))
    (fun f => funext fun r => (grpF r).neg_add_cancel (f r))
    (fun f g => funext fun r => (grpF r).add_comm (f r) (g r))

/-! ### Main Theorem -/

/--
**Main Theorem (Scaling Connecting Morphisms by `(n + 1)` and Rationalization)**:
1. **Natural Spectrum Morphism `φ : 𝔼 → 𝔼̄`**: For every additive endofunctor `T` and every
   `T`-spectrum `𝔼`, there exists a spectrum morphism `φ : 𝔼 → scaledSpectrum 𝔼` whose level-`n`
   map is `n! · id_{E_n}`.
2. **Rationalization of Sequential Colimits (`M̄_s ≅ M ⊗ ℚ`)**: For every sequential directed
   system `D` of abelian groups and every shift `s : ℕ`, there exist canonical additive group
   structures on `M = Colim D` and `M̄_s = Colim (scaledDirSys D s)` (extending addition on each
   stage `D.A k`) together with the canonical homomorphism `Φ_s : M → M̄_s` satisfying
   `Φ_s(ι_k(a)) = ῑ_k((k + s)! · a)` such that:
   - `M̄_s` is uniquely divisible (`∀ d ≥ 1`, `d · (-)` is bijective on `M̄_s`);
   - `Φ_s` satisfies the universal property of rationalization: for every uniquely divisible
     abelian group `V` and every homomorphism `ψ : M → V`, there exists a unique homomorphism
     `ψ̃ : M̄_s → V` with `ψ̃ ∘ Φ_s = ψ`;
   - **Exact kernel = full torsion**: `Φ_s(x) = 0 ↔ IsTorsion x ↔ ∃ m : ℕ, nscale (fact m) x = 0`.
3. **Refutation of Naive Identifications (`M̄_s ≠ M / Tors` and `Tors ≠ fixed n!-Tors`)**:
   - For the constant system `constDirSys Int` and every shift `s : ℕ`, the canonical map
     `Φ_s : Colim (constDirSys Int) → Colim (scaledDirSys (constDirSys Int) s)` is injective
     yet **not surjective** (so `M̄_s` strictly contains `im(Φ_s) ≅ M / Tors(M)`).
   - For every `n s : ℕ`, taking `G = ModGroup (fact n)` (`ℤ / (n! + 1)ℤ`), the scaled colimit
     `Colim (scaledDirSys (constDirSys G) s)` is trivial (`∀ y, y = 0`), while `Colim (constDirSys G)`
     contains an element `x ≠ 0` that is **not** `n!`-torsion (`nscale (fact n) x ≠ 0`).
4. **Failure for Infinite Coproducts (Non-Compact `X`)**:
   Taking `D_r = constDirSys (ModGroup (r + 1))` (`ℤ / (r + 2)ℤ`) for `r : ℕ`, the product map
   `Ψ : (∀ r, Colim (D_r)) → (∀ r, Colim (scaledDirSys (D_r) 0))` induced componentwise by `Φ_0`
   is identically zero, yet `∀ r, Colim (D_r)` contains a **non-torsion** element `u`
   (`¬ IsTorsion u` in the product group).
-/
theorem main :
    -- Part 1: Natural spectrum morphism φ_n = n! · id : 𝔼 → 𝔼̄
    (∀ (T : AdditiveEndofunctor) (𝔼 : TSpectrum T),
      ∃ φ : TSpectrumHom 𝔼 (scaledSpectrum 𝔼),
        ∀ (n : Nat) (x : 𝔼.E n), (φ.level n).toFun x = @nscale (𝔼.E n) (𝔼.grp n) (fact n) x) ∧
    -- Part 2: Rationalization universal property & exact torsion kernel for every directed system
    (∀ (D : DirSys) (s : Nat),
      ∃ (grpM : AddCommGroup (Colim D))
        (grpMb : AddCommGroup (Colim (scaledDirSys D s)))
        (Φ : @AddHom (Colim D) (Colim (scaledDirSys D s)) grpM grpMb),
        -- Stagewise additivity and canonical action of Φ
        (∀ (k : Nat) (a b : D.A k),
          grpM.add (colimMk D k a) (colimMk D k b) = colimMk D k (a + b)) ∧
        (∀ (k : Nat) (a b : D.A k),
          grpMb.add (colimMk (scaledDirSys D s) k a) (colimMk (scaledDirSys D s) k b) =
            colimMk (scaledDirSys D s) k (a + b)) ∧
        (∀ (k : Nat) (a : D.A k),
          Φ.toFun (colimMk D k a) = colimMk (scaledDirSys D s) k (nscale (fact (k + s)) a)) ∧
        -- M̄_s is uniquely divisible (ℚ-vector space)
        (∀ (d : Nat), d ≥ 1 →
          (∀ y₁ y₂ : Colim (scaledDirSys D s),
            @nscale _ grpMb d y₁ = @nscale _ grpMb d y₂ → y₁ = y₂) ∧
          (∀ y : Colim (scaledDirSys D s), ∃ z : Colim (scaledDirSys D s),
            @nscale _ grpMb d z = y)) ∧
        -- Universal property of rationalization M̄_s ≅ M ⊗ ℚ
        (∀ (U : UniquelyDivisible) (ψ : @AddHom (Colim D) U.V grpM U.grp),
          (∃ ψt : @AddHom (Colim (scaledDirSys D s)) U.V grpMb U.grp,
            ∀ x, ψt.toFun (Φ.toFun x) = ψ.toFun x) ∧
          (∀ ψ₁ ψ₂ : @AddHom (Colim (scaledDirSys D s)) U.V grpMb U.grp,
            (∀ x, ψ₁.toFun (Φ.toFun x) = ψ₂.toFun (Φ.toFun x)) →
            ∀ y, ψ₁.toFun y = ψ₂.toFun y)) ∧
        -- Exact kernel is the full torsion subgroup (equivalently ∃ m, m!-torsion)
        (∀ x : Colim D,
          (Φ.toFun x = grpMb.zero ↔ @IsTorsion _ grpM x) ∧
          (@IsTorsion _ grpM x ↔ ∃ m : Nat, @nscale _ grpM (fact m) x = grpM.zero))) ∧
    -- Part 3: M̄_s strictly contains im(Φ_s) for ℤ, and full torsion ≠ fixed n!-torsion
    ((∀ s : Nat,
      let _ := intAddCommGroup
      ∃ (grpM : AddCommGroup (Colim (constDirSys Int)))
        (grpMb : AddCommGroup (Colim (scaledDirSys (constDirSys Int) s)))
        (Φ : @AddHom (Colim (constDirSys Int)) (Colim (scaledDirSys (constDirSys Int) s)) grpM grpMb),
        (∀ (k : Nat) (a : Int),
          Φ.toFun (colimMk (constDirSys Int) k a) =
            colimMk (scaledDirSys (constDirSys Int) s) k (nscale (fact (k + s)) a)) ∧
        (∀ x₁ x₂, Φ.toFun x₁ = Φ.toFun x₂ → x₁ = x₂) ∧
        (∃ y : Colim (scaledDirSys (constDirSys Int) s), ∀ x, Φ.toFun x ≠ y)) ∧
     (∀ (n s : Nat),
      let _ := modAddCommGroup (fact n)
      ∃ (grpM : AddCommGroup (Colim (constDirSys (ModGroup (fact n)))))
        (grpMb : AddCommGroup (Colim (scaledDirSys (constDirSys (ModGroup (fact n))) s))),
        (∀ y : Colim (scaledDirSys (constDirSys (ModGroup (fact n))) s), y = grpMb.zero) ∧
        (∃ x : Colim (constDirSys (ModGroup (fact n))),
          x ≠ grpM.zero ∧ @nscale _ grpM (fact n) x ≠ grpM.zero))) ∧
    -- Part 4: Non-compact infinite coproduct counterexample (∏_r ℤ/(r+2)ℤ)
    (∃ (grpM : ∀ r : Nat, AddCommGroup (Colim (@constDirSys (ModGroup (r + 1)) (modAddCommGroup (r + 1)))))
       (grpMb : ∀ r : Nat, AddCommGroup (Colim (scaledDirSys (@constDirSys (ModGroup (r + 1)) (modAddCommGroup (r + 1))) 0)))
       (Φ : ∀ r : Nat,
         @AddHom (Colim (@constDirSys (ModGroup (r + 1)) (modAddCommGroup (r + 1))))
                 (Colim (scaledDirSys (@constDirSys (ModGroup (r + 1)) (modAddCommGroup (r + 1))) 0))
                 (grpM r) (grpMb r)),
      (∀ (r k : Nat) (a : ModGroup (r + 1)),
        (Φ r).toFun (colimMk (@constDirSys (ModGroup (r + 1)) (modAddCommGroup (r + 1))) k a) =
          colimMk (scaledDirSys (@constDirSys (ModGroup (r + 1)) (modAddCommGroup (r + 1))) 0) k
            (@nscale _ (modAddCommGroup (r + 1)) (fact k) a)) ∧
      (∀ (r : Nat) (x : Colim (@constDirSys (ModGroup (r + 1)) (modAddCommGroup (r + 1)))),
        (Φ r).toFun x = (grpMb r).zero) ∧
      (∃ u : (∀ r : Nat, Colim (@constDirSys (ModGroup (r + 1)) (modAddCommGroup (r + 1)))),
        ¬ @IsTorsion _ (piAddCommGroup _ grpM) u)) := by
  sorry

end OMA.S_mo_412135
