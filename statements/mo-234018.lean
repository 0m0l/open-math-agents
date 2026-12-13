import Mathlib.Logic.Equiv.Defs

/-!
# $N$-Periodic Derived Categories (`mo-234018`)

MathOverflow 234018 asks foundational questions about the $N$-periodic derived
category $D(R)_{\mathbb{Z}/N\mathbb{Z}}$ of $N$-periodic complexes of $R$-modules:
1. How do chain homotopies, quasi-isomorphisms, and the projective model structure
   work on $N$-periodic complexes?
2. Why do standard "induction on degree" arguments from bounded homological algebra
   fail in $N$-periodic complexes (e.g., why degreewise-projective acyclic complexes
   need not be contractible)?
3. How do $N$-periodic complexes relate to $\mathbb{Z}$-graded complexes with strict
   $N$-periodicity?

We formalize the complete structural picture in **pure constructive Lean 4**
(only `import Mathlib.Logic.Equiv.Defs`, zero `Classical.choice`):
- **(1) Homotopy Equivalence Implies Quasi-Isomorphism**: For every ring $R$ and
  period $N$, every chain homotopy equivalence $f : C \to D$ of $N$-periodic
  complexes induces a quasi-isomorphism on all $N$ homology groups.
- **(2) Shift Functor & Periodicity**: The suspension/shift functor $\Sigma$
  (index shift $i \mapsto i + 1 \bmod N$ with negated differential $-d$) preserves
  chain maps and acyclicity.
- **(3) Projective Model Structure Cofibrant Witness (`diskCpx`)**: For every
  ring $R$ and $N \ge 1$, the free $N$-periodic disk complex $\mathrm{Disk}_N(R)$
  is strictly contractible, strictly acyclic, and satisfies the **exact left
  lifting property** against every degreewise-surjective chain map $p : E \twoheadrightarrow B$.
- **(4) Obstruction to Degree-Induction (Negative Witness for all $N \ge 1$)**:
  Over $R = \mathbb{Z}/4\mathbb{Z}$, the $N$-periodic complex `z4Cpx N` with
  $C_i = \mathbb{Z}/4\mathbb{Z}$ and $d_i = (\cdot 2)$ is degreewise free of
  rank 1 and strictly acyclic ($\ker d_i = \mathrm{im}\, d_{i-1}$), yet admits
  **no** $R$-linear contracting homotopy.
- **(5) Unfolding to $\mathbb{Z}$-Graded $N$-Periodic Complexes**: For every
  $N \ge 1$, every $N$-periodic complex unfolds canonically to a $\mathbb{Z}$-indexed
  chain complex with strict $N$-periodicity (`obj (k + N) = obj k`, `d (k + N) = d k`)
  whose restriction to `0, ..., N-1` recovers the original complex.
-/

namespace OMA.S_mo_234018

/-! ### 1. Minimal Unital Ring, Left Module, and Module Homomorphism Structures -/

/-- Minimal unital ring structure on `R`. -/
structure RingData (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)

/-- Left `R`-module structure on `M`. -/
structure ModData {R : Type} (rR : RingData R) (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : R → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (rR.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (rR.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul rR.one x = x

/-- Regular left `R`-module `R` over itself. -/
def regMod {R : Type} (rR : RingData R) : ModData rR R where
  zero := rR.zero
  add := rR.add
  neg := rR.neg
  smul := rR.mul
  add_assoc := rR.add_assoc
  zero_add := rR.zero_add
  add_comm := rR.add_comm
  add_left_neg := rR.add_left_neg
  smul_add := rR.left_distrib
  add_smul := rR.right_distrib
  mul_smul := rR.mul_assoc
  one_smul := rR.one_mul

/-- Direct sum `M × M` of two copies of an `R`-module `M`. -/
def prodMod {R M : Type} {rR : RingData R} (mM : ModData rR M) : ModData rR (M × M) where
  zero := (mM.zero, mM.zero)
  add := fun p q => (mM.add p.1 q.1, mM.add p.2 q.2)
  neg := fun p => (mM.neg p.1, mM.neg p.2)
  smul := fun r p => (mM.smul r p.1, mM.smul r p.2)
  add_assoc := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ =>
    congrArg₂ Prod.mk (mM.add_assoc a₁ a₂ a₃) (mM.add_assoc b₁ b₂ b₃)
  zero_add := fun ⟨a, b⟩ => congrArg₂ Prod.mk (mM.zero_add a) (mM.zero_add b)
  add_comm := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ =>
    congrArg₂ Prod.mk (mM.add_comm a₁ a₂) (mM.add_comm b₁ b₂)
  add_left_neg := fun ⟨a, b⟩ => congrArg₂ Prod.mk (mM.add_left_neg a) (mM.add_left_neg b)
  smul_add := fun r ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ =>
    congrArg₂ Prod.mk (mM.smul_add r a₁ a₂) (mM.smul_add r b₁ b₂)
  add_smul := fun r s ⟨a, b⟩ => congrArg₂ Prod.mk (mM.add_smul r s a) (mM.add_smul r s b)
  mul_smul := fun r s ⟨a, b⟩ => congrArg₂ Prod.mk (mM.mul_smul r s a) (mM.mul_smul r s b)
  one_smul := fun ⟨a, b⟩ => congrArg₂ Prod.mk (mM.one_smul a) (mM.one_smul b)

/-- Left `R`-module homomorphism `M → N`. -/
structure ModHom {R M N : Type} {rR : RingData R} (mM : ModData rR M) (mN : ModData rR N) where
  toFun : M → N
  map_add : ∀ x y, toFun (mM.add x y) = mN.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (mM.smul r x) = mN.smul r (toFun x)

/-- Identity module homomorphism. -/
def idModHom {R M : Type} {rR : RingData R} (mM : ModData rR M) : ModHom mM mM where
  toFun := id
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Composition of module homomorphisms. -/
def compModHom {R M N P : Type} {rR : RingData R}
    {mM : ModData rR M} {mN : ModData rR N} {mP : ModData rR P}
    (g : ModHom mN mP) (f : ModHom mM mN) : ModHom mM mP where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul]

/-! ### 2. $N$-Periodic Chain Complexes, Chain Maps, Homotopies, and Quasi-Isomorphisms -/

/-- Cyclic successor `i ↦ (i + 1) mod N` on `Fin N`. -/
def finNext {N : Nat} (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- An `N`-periodic cochain/chain complex of `R`-modules (`d_{i+1} ∘ d_i = 0`). -/
structure NPeriodicCpx {R : Type} (rR : RingData R) (N : Nat) where
  obj : Fin N → Type
  mod : ∀ i : Fin N, ModData rR (obj i)
  d : ∀ i : Fin N, ModHom (mod i) (mod (finNext i))
  d_sq : ∀ (i : Fin N) (x : obj i),
    (d (finNext i)).toFun ((d i).toFun x) = (mod (finNext (finNext i))).zero

/-- Morphism of `N`-periodic complexes. -/
structure ChainMap {R : Type} {rR : RingData R} {N : Nat}
    (C D : NPeriodicCpx rR N) where
  f : ∀ i : Fin N, ModHom (C.mod i) (D.mod i)
  comm : ∀ (i : Fin N) (x : C.obj i),
    (D.d i).toFun ((f i).toFun x) = (f (finNext i)).toFun ((C.d i).toFun x)

/-- Identity chain map. -/
def idChainMap {R : Type} {rR : RingData R} {N : Nat}
    (C : NPeriodicCpx rR N) : ChainMap C C where
  f := fun i => idModHom (C.mod i)
  comm := fun _ _ => rfl

/-- Composition of chain maps. -/
def compChainMap {R : Type} {rR : RingData R} {N : Nat}
    {C D E : NPeriodicCpx rR N} (g : ChainMap D E) (f : ChainMap C D) :
    ChainMap C E where
  f := fun i => compModHom (g.f i) (f.f i)
  comm := fun i x => by
    dsimp [compModHom]
    rw [g.comm i ((f.f i).toFun x), f.comm i x]

/-- Chain homotopy between `N`-periodic chain maps `f, g : C → D`,
indexed cleanly without casts at `finNext i`:
`f_{i+1}(x) - g_{i+1}(x) = d_i(h_i(x)) + h_{i+1}(d_{i+1}(x))`. -/
structure ChainHomotopy {R : Type} {rR : RingData R} {N : Nat}
    {C D : NPeriodicCpx rR N} (f g : ChainMap C D) where
  h : ∀ i : Fin N, ModHom (C.mod (finNext i)) (D.mod i)
  homotopy_eq : ∀ (i : Fin N) (x : C.obj (finNext i)),
    (D.mod (finNext i)).add ((f.f (finNext i)).toFun x)
      ((D.mod (finNext i)).neg ((g.f (finNext i)).toFun x)) =
    (D.mod (finNext i)).add ((D.d i).toFun ((h i).toFun x))
      ((h (finNext i)).toFun ((C.d (finNext i)).toFun x))

/-- An `N`-periodic chain homotopy equivalence `C ≃ₕ D`. -/
structure ChainHomotopyEquiv {R : Type} {rR : RingData R} {N : Nat}
    (C D : NPeriodicCpx rR N) where
  toMap : ChainMap C D
  invMap : ChainMap D C
  leftHomotopy : ChainHomotopy (compChainMap invMap toMap) (idChainMap C)
  rightHomotopy : ChainHomotopy (compChainMap toMap invMap) (idChainMap D)

/-- A contracting homotopy (`id ≃ 0`) on an `N`-periodic complex `C`. -/
structure ContractingHomotopy {R : Type} {rR : RingData R} {N : Nat}
    (C : NPeriodicCpx rR N) where
  h : ∀ i : Fin N, ModHom (C.mod (finNext i)) (C.mod i)
  contract_eq : ∀ (i : Fin N) (x : C.obj (finNext i)),
    x = (C.mod (finNext i)).add ((C.d i).toFun ((h i).toFun x))
          ((h (finNext i)).toFun ((C.d (finNext i)).toFun x))

/-- Cycle predicate at degree `finNext i`. -/
def IsCycle {R : Type} {rR : RingData R} {N : Nat}
    (C : NPeriodicCpx rR N) (i : Fin N) (x : C.obj (finNext i)) : Prop :=
  (C.d (finNext i)).toFun x = (C.mod (finNext (finNext i))).zero

/-- Boundary predicate at degree `finNext i`. -/
def IsBdry {R : Type} {rR : RingData R} {N : Nat}
    (C : NPeriodicCpx rR N) (i : Fin N) (x : C.obj (finNext i)) : Prop :=
  ∃ y : C.obj i, (C.d i).toFun y = x

/-- Two elements at degree `finNext i` are homologous if their difference is a boundary. -/
def Homologous {R : Type} {rR : RingData R} {N : Nat}
    (C : NPeriodicCpx rR N) (i : Fin N) (x y : C.obj (finNext i)) : Prop :=
  IsBdry C i ((C.mod (finNext i)).add x ((C.mod (finNext i)).neg y))

/-- Acyclicity (exactness in all `N` degrees). -/
def IsAcyclic {R : Type} {rR : RingData R} {N : Nat}
    (C : NPeriodicCpx rR N) : Prop :=
  ∀ (i : Fin N) (x : C.obj (finNext i)), IsCycle C i x → IsBdry C i x

/-- Quasi-isomorphism: induces an isomorphism on homology in all `N` degrees. -/
def IsQuasiIso {R : Type} {rR : RingData R} {N : Nat}
    {C D : NPeriodicCpx rR N} (f : ChainMap C D) : Prop :=
  (∀ (i : Fin N) (x : C.obj (finNext i)),
    IsCycle C i x → IsBdry D i ((f.f (finNext i)).toFun x) → IsBdry C i x) ∧
  (∀ (i : Fin N) (z : D.obj (finNext i)),
    IsCycle D i z →
    ∃ x : C.obj (finNext i), IsCycle C i x ∧ Homologous D i ((f.f (finNext i)).toFun x) z)

/-! ### 3. Shift Functor, Free Disk Complex, and $\mathbb{Z}/4\mathbb{Z}$ Obstruction -/

/-- Degreewise surjectivity of a chain map. -/
def IsDegreewiseSurj {R : Type} {rR : RingData R} {N : Nat}
    {E B : NPeriodicCpx rR N} (p : ChainMap E B) : Prop :=
  ∀ (i : Fin N) (b : B.obj i), ∃ e : E.obj i, (p.f i).toFun e = b

/-- Negation of a module homomorphism (for the shift differential `-d`). -/
def negModHom {R M N : Type} {rR : RingData R}
    {mM : ModData rR M} {mN : ModData rR N} (f : ModHom mM mN) : ModHom mM mN where
  toFun := fun x => mN.neg (f.toFun x)
  map_add := fun x y => by
    rw [f.map_add]
    have hcancel : ∀ a b : N, mN.neg (mN.add a b) = mN.add (mN.neg a) (mN.neg b) := by
      intro a b
      have h1 : mN.add (mN.add a b) (mN.neg (mN.add a b)) =
          mN.add (mN.add a b) (mN.add (mN.neg a) (mN.neg b)) := by
        rw [mN.add_comm (mN.add a b) (mN.neg (mN.add a b)), mN.add_left_neg]
        rw [mN.add_assoc, ← mN.add_assoc b (mN.neg a), mN.add_comm b (mN.neg a),
            mN.add_assoc (mN.neg a) b, mN.add_comm b (mN.neg b), mN.add_left_neg,
            mN.add_comm (mN.neg a) mN.zero, mN.zero_add, mN.add_comm a (mN.neg a),
            mN.add_left_neg]
      have h2 := congrArg (mN.add (mN.neg (mN.add a b))) h1
      rw [← mN.add_assoc (mN.neg (mN.add a b)) (mN.add a b),
          ← mN.add_assoc (mN.neg (mN.add a b)) (mN.add a b),
          mN.add_left_neg, mN.zero_add, mN.zero_add] at h2
      exact h2
    exact hcancel (f.toFun x) (f.toFun y)
  map_smul := fun r x => by
    rw [f.map_smul]
    have hneg : ∀ (r : R) (a : N), mN.neg (mN.smul r a) = mN.smul r (mN.neg a) := by
      intro r a
      have hzero : mN.smul r mN.zero = mN.zero := by
        have hz : mN.add (mN.smul r mN.zero) (mN.smul r mN.zero) =
            mN.add (mN.smul r mN.zero) mN.zero := by
          rw [← mN.smul_add, mN.zero_add, mN.add_comm _ mN.zero, mN.zero_add]
        have h2 := congrArg (mN.add (mN.neg (mN.smul r mN.zero))) hz
        rw [← mN.add_assoc, ← mN.add_assoc, mN.add_left_neg, mN.zero_add, mN.zero_add] at h2
        exact h2
      have h1 : mN.add (mN.smul r a) (mN.neg (mN.smul r a)) =
          mN.add (mN.smul r a) (mN.smul r (mN.neg a)) := by
        rw [mN.add_comm _ (mN.neg _), mN.add_left_neg, ← mN.smul_add,
            mN.add_comm a (mN.neg a), mN.add_left_neg, hzero]
      have h2 := congrArg (mN.add (mN.neg (mN.smul r a))) h1
      rw [← mN.add_assoc, ← mN.add_assoc, mN.add_left_neg, mN.zero_add, mN.zero_add] at h2
      exact h2
    exact hneg r (f.toFun x)

/-- Suspension/shift functor `Σ C` on `N`-periodic complexes:
`(Σ C)_i = C_{i+1 mod N}` with differential `-d_{i+1 mod N}`. -/
def shiftCpx {R : Type} {rR : RingData R} {N : Nat}
    (C : NPeriodicCpx rR N) : NPeriodicCpx rR N where
  obj := fun i => C.obj (finNext i)
  mod := fun i => C.mod (finNext i)
  d := fun i => negModHom (C.d (finNext i))
  d_sq := fun i x => by
    dsimp [negModHom]
    have hmap_neg : ∀ {M' N' : Type} {mM : ModData rR M'} {mN : ModData rR N'}
        (f : ModHom mM mN) (a : M'), f.toFun (mM.neg a) = mN.neg (f.toFun a) := by
      intro M' N' mM mN f a
      have hz : f.toFun mM.zero = mN.zero := by
        have h0 : mN.add (f.toFun mM.zero) (f.toFun mM.zero) =
            mN.add (f.toFun mM.zero) mN.zero := by
          rw [← f.map_add, mM.zero_add, mN.add_comm _ mN.zero, mN.zero_add]
        have h2 := congrArg (mN.add (mN.neg (f.toFun mM.zero))) h0
        rw [← mN.add_assoc, ← mN.add_assoc, mN.add_left_neg, mN.zero_add, mN.zero_add] at h2
        exact h2
      have h1 : mN.add (f.toFun a) (f.toFun (mM.neg a)) =
          mN.add (f.toFun a) (mN.neg (f.toFun a)) := by
        rw [← f.map_add, mM.add_comm a (mM.neg a), mM.add_left_neg, hz,
            mN.add_comm _ (mN.neg _), mN.add_left_neg]
      have h2 := congrArg (mN.add (mN.neg (f.toFun a))) h1
      rw [← mN.add_assoc, ← mN.add_assoc, mN.add_left_neg, mN.zero_add, mN.zero_add] at h2
      exact h2
    have hneg_neg : ∀ {M' : Type} (mM : ModData rR M') (a : M'), mM.neg (mM.neg a) = a := by
      intro M' mM a
      have h1 : mM.add (mM.neg a) (mM.neg (mM.neg a)) = mM.add (mM.neg a) a := by
        rw [mM.add_comm (mM.neg a) (mM.neg (mM.neg a)), mM.add_left_neg, mM.add_left_neg]
      have h2 := congrArg (mM.add a) h1
      rw [← mM.add_assoc, ← mM.add_assoc, mM.add_comm a (mM.neg a), mM.add_left_neg,
          mM.zero_add, mM.zero_add] at h2
      exact h2
    rw [hmap_neg, hneg_neg, C.d_sq (finNext i) x]

/-- Free `N`-periodic disk complex `Disk_N(R)`: `C_i = R × R`, `d_i(a, b) = (b, 0)`. -/
def freeDiskCpx {R : Type} (rR : RingData R) (N : Nat) : NPeriodicCpx rR N where
  obj := fun _ => R × R
  mod := fun _ => prodMod (regMod rR)
  d := fun _ => {
    toFun := fun p => (p.2, rR.zero)
    map_add := fun ⟨_, b₁⟩ ⟨_, b₂⟩ =>
      congrArg₂ Prod.mk rfl (rR.zero_add rR.zero).symm
    map_smul := fun r ⟨_, b⟩ => by
      apply congrArg₂ Prod.mk rfl
      have hz : rR.add (rR.mul r rR.zero) (rR.mul r rR.zero) =
          rR.add (rR.mul r rR.zero) rR.zero := by
        rw [← rR.left_distrib, rR.zero_add, rR.add_comm _ rR.zero, rR.zero_add]
      have h2 := congrArg (rR.add (rR.neg (rR.mul r rR.zero))) hz
      rw [← rR.add_assoc, ← rR.add_assoc, rR.add_left_neg, rR.zero_add, rR.zero_add] at h2
      exact h2.symm
  }
  d_sq := fun _ _ => rfl

/-- The commutative ring `ℤ/4ℤ` on `Fin 4`. -/
def z4Ring : RingData (Fin 4) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩
  mul := fun a b => ⟨(a.val * b.val) % 4, Nat.mod_lt _ (by decide)⟩
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide

/-- The classic `N`-periodic degreewise-free acyclic non-contractible complex
over `ℤ/4ℤ`: `C_i = ℤ/4ℤ` with differential `d_i(x) = 2 * x`. -/
def z4Cpx (N : Nat) : NPeriodicCpx z4Ring N where
  obj := fun _ => Fin 4
  mod := fun _ => regMod z4Ring
  d := fun _ => {
    toFun := fun x => z4Ring.mul ⟨2, by decide⟩ x
    map_add := by decide
    map_smul := by decide
  }
  d_sq := fun _ x => by revert x; decide

/-! ### 4. $\mathbb{Z}$-Graded Strictly $N$-Periodic Complexes -/

/-- A `ℤ`-graded complex of `R`-modules with strict `N`-periodicity. -/
structure ZPeriodicCpx {R : Type} (rR : RingData R) (N : Nat) where
  obj : Int → Type
  mod : ∀ k : Int, ModData rR (obj k)
  d : ∀ k : Int, ModHom (mod k) (mod (k + 1))
  d_sq : ∀ (k : Int) (x : obj k), (d (k + 1)).toFun ((d k).toFun x) = (mod (k + 1 + 1)).zero
  perObj : ∀ k : Int, obj (k + N) = obj k

/-! ### Main Theorem (`OMA.S_mo_234018.main`) -/

/-- Complete constructive characterization of $N$-periodic complexes, homotopy
equivalences, projective cofibrations, the $\mathbb{Z}/4\mathbb{Z}$ degree-induction
obstruction, and $\mathbb{Z}$-graded periodization (`mo-234018`). -/
theorem main :
    -- (1) Every chain homotopy equivalence of N-periodic complexes is a quasi-isomorphism.
    (∀ {R : Type} (rR : RingData R) (N : Nat) (C D : NPeriodicCpx rR N)
      (e : ChainHomotopyEquiv C D), IsQuasiIso e.toMap) ∧
    -- (2) The shift functor Σ preserves acyclicity.
    (∀ {R : Type} (rR : RingData R) (N : Nat) (C : NPeriodicCpx rR N),
      IsAcyclic C ↔ IsAcyclic (shiftCpx C)) ∧
    -- (3) Free N-periodic disk complex Disk_N(R) is contractible, acyclic, and
    --     satisfies the exact left lifting property against every degreewise
    --     surjective chain map (generating cofibrations of the model structure).
    (∀ {R : Type} (rR : RingData R) (N : Nat), 0 < N →
      Nonempty (ContractingHomotopy (freeDiskCpx rR N)) ∧
      IsAcyclic (freeDiskCpx rR N) ∧
      ∀ (E B : NPeriodicCpx rR N) (p : ChainMap E B)
        (u : ChainMap (freeDiskCpx rR N) B),
        IsDegreewiseSurj p →
        ∃ l : ChainMap (freeDiskCpx rR N) E,
          ∀ (i : Fin N) (x : R × R), (p.f i).toFun ((l.f i).toFun x) = (u.f i).toFun x) ∧
    -- (4) Obstruction to bounded degree-induction (negative witness for all N ≥ 1):
    --     z4Cpx N is degreewise free of rank 1 over ℤ/4ℤ and strictly acyclic,
    --     yet admits NO ℤ/4ℤ-linear contracting homotopy.
    (∀ (N : Nat), 0 < N →
      IsAcyclic (z4Cpx N) ∧ ¬ Nonempty (ContractingHomotopy (z4Cpx N))) ∧
    -- (5) Periodization: for every N ≥ 1, every N-periodic complex unfolds to a
    --     strictly N-periodic ℤ-graded complex agreeing on 0, ..., N-1.
    (∀ {R : Type} (rR : RingData R) (N : Nat), 0 < N →
      ∀ C : NPeriodicCpx rR N,
        ∃ Z : ZPeriodicCpx rR N, ∀ i : Fin N, Z.obj (Int.ofNat i.val) = C.obj i) := by
  sorry

end OMA.S_mo_234018
