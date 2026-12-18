import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_279667

/-- The symmetric group `Σ_n` of permutations of `Fin n`. -/
abbrev Perm (n : Nat) : Type := Fin n ≃ Fin n

/-- Identity permutation in `Σ_n`. -/
def permId (n : Nat) : Perm n := Equiv.refl (Fin n)

/-- Multiplication in `Σ_n` (functional composition order: `(σ * τ) i = σ (τ i)`). -/
def permMul {n : Nat} (σ τ : Perm n) : Perm n := τ.trans σ

/-- Inverse permutation in `Σ_n`. -/
def permInv {n : Nat} (σ : Perm n) : Perm n := σ.symm

/-- Block-swap (symmetry braiding) permutation `β_{n,n} ∈ Σ_{n+n}` exchanging the first
    `n` indices with the last `n` indices. -/
def blockSwap (n : Nat) : Perm (n + n) where
  toFun := fun i =>
    if h : i.val < n then ⟨i.val + n, by omega⟩
    else ⟨i.val - n, by omega⟩
  invFun := fun j =>
    if h : j.val < n then ⟨j.val + n, by omega⟩
    else ⟨j.val - n, by omega⟩
  left_inv := fun i => by
    apply Fin.ext
    dsimp only
    split <;> dsimp only <;> split <;> dsimp only <;> omega
  right_inv := fun j => by
    apply Fin.ext
    dsimp only
    split <;> dsimp only <;> split <;> dsimp only <;> omega

/-- A prop (symmetric strict monoidal category on objects `Nat`) in `Type`:
    `Hom m n` is the type of operations with `m` inputs and `n` outputs, equipped with
    commuting left `Σ_m`-action, right `Σ_n`-action, vertical composition, and horizontal
    (parallel) tensor product satisfying the symmetric braiding law on self-tensors. -/
structure PropStruct where
  Hom : Nat → Nat → Type
  actL : ∀ {m n}, Perm m → Hom m n → Hom m n
  actR : ∀ {m n}, Hom m n → Perm n → Hom m n
  actL_id : ∀ {m n} (f : Hom m n), actL (permId m) f = f
  actL_mul : ∀ {m n} (σ τ : Perm m) (f : Hom m n),
    actL (permMul σ τ) f = actL σ (actL τ f)
  actR_id : ∀ {m n} (f : Hom m n), actR f (permId n) = f
  actR_mul : ∀ {m n} (f : Hom m n) (σ τ : Perm n),
    actR f (permMul σ τ) = actR (actR f σ) τ
  actL_actR : ∀ {m n} (σ : Perm m) (f : Hom m n) (τ : Perm n),
    actL σ (actR f τ) = actR (actL σ f) τ
  idP : ∀ n, Hom n n
  vert : ∀ {m k n}, Hom m k → Hom k n → Hom m n
  horiz : ∀ {m1 n1 m2 n2}, Hom m1 n1 → Hom m2 n2 → Hom (m1 + m2) (n1 + n2)
  braid_self : ∀ {m n} (f : Hom m n),
    actL (blockSwap m) (horiz f f) = actR (horiz f f) (blockSwap n)

/-- Combined `Σ_m × Σ_n`-action on `P.Hom m n`: `(σ, τ) · f = σ · f · τ⁻¹`. -/
def biAct (P : PropStruct) {m n : Nat} (σ : Perm m) (τ : Perm n) (f : P.Hom m n) : P.Hom m n :=
  P.actL σ (P.actR f (permInv τ))

/-- Left `Σ_m`-action on `P.Hom m n` is free. -/
def LeftSigmaFreeAt (P : PropStruct) (m n : Nat) : Prop :=
  ∀ (f : P.Hom m n) (σ : Perm m), P.actL σ f = f → σ = permId m

/-- Right `Σ_n`-action on `P.Hom m n` is free. -/
def RightSigmaFreeAt (P : PropStruct) (m n : Nat) : Prop :=
  ∀ (f : P.Hom m n) (τ : Perm n), P.actR f τ = f → τ = permId n

/-- Combined `Σ_m × Σ_n`-action on `P.Hom m n` is free. -/
def BiSigmaFreeAt (P : PropStruct) (m n : Nat) : Prop :=
  ∀ (f : P.Hom m n) (σ : Perm m) (τ : Perm n),
    biAct P σ τ f = f → σ = permId m ∧ τ = permId n

/-- A prop ideal `I` in `P`: a `Σ_m × Σ_n`-invariant family of predicates closed under
    vertical and horizontal composition with arbitrary operations of `P`. -/
structure PropIdeal (P : PropStruct) where
  mem : ∀ {m n}, P.Hom m n → Prop
  actL_mem : ∀ {m n} (σ : Perm m) {f : P.Hom m n}, mem f → mem (P.actL σ f)
  actR_mem : ∀ {m n} {f : P.Hom m n} (τ : Perm n), mem f → mem (P.actR f τ)
  vert_left : ∀ {m k n} {f : P.Hom m k} (g : P.Hom k n), mem f → mem (P.vert f g)
  vert_right : ∀ {m k n} (f : P.Hom m k) {g : P.Hom k n}, mem g → mem (P.vert f g)
  horiz_left : ∀ {m1 n1 m2 n2} {f : P.Hom m1 n1} (g : P.Hom m2 n2), mem f → mem (P.horiz f g)
  horiz_right : ∀ {m1 n1 m2 n2} (f : P.Hom m1 n1) {g : P.Hom m2 n2}, mem g → mem (P.horiz f g)

/-- An ideal contains all positive-arity `(n, 0)` and `(0, n)` operations. -/
def ContainsZeroArity {P : PropStruct} (I : PropIdeal P) : Prop :=
  (∀ {n}, 0 < n → ∀ (f : P.Hom n 0), I.mem f) ∧
  (∀ {n}, 0 < n → ∀ (g : P.Hom 0 n), I.mem g)

/-- Bi-`Σ`-freeness on the complement `P(m,n) \ I(m,n)` for `m, n > 0` (the guess in MO 279667). -/
def BiSigmaFreeMod (P : PropStruct) (I : PropIdeal P) : Prop :=
  ∀ {m n}, 0 < m → 0 < n → ∀ (f : P.Hom m n), ¬ I.mem f →
    ∀ (σ : Perm m) (τ : Perm n), biAct P σ τ f = f → σ = permId m ∧ τ = permId n

/-- Separate one-sided (left `Σ_m` and right `Σ_n`) freeness on the complement
    `P(m,n) \ I(m,n)` for `m, n > 0`. -/
def OneSidedSigmaFreeMod (P : PropStruct) (I : PropIdeal P) : Prop :=
  ∀ {m n}, 0 < m → 0 < n → ∀ (f : P.Hom m n), ¬ I.mem f →
    (∀ (σ : Perm m), P.actL σ f = f → σ = permId m) ∧
    (∀ (τ : Perm n), P.actR f τ = f → τ = permId n)

/-- Morphisms in the discard prop `DiscardProp`: injective functions `Fin n ↪ Fin m`
    (representing `m` inputs of which `m - n` are discarded via `! : 1 → 0` and `n` are
    permuted to the `n` outputs). -/
abbrev DiscardHom (m n : Nat) : Type :=
  { f : Fin n → Fin m // ∀ i j : Fin n, f i = f j → i = j }

/-- Horizontal tensor product of injections `Fin (n1 + n2) ↪ Fin (m1 + m2)`. -/
def discardHoriz {m1 n1 m2 n2 : Nat} (f : DiscardHom m1 n1) (g : DiscardHom m2 n2) :
    DiscardHom (m1 + m2) (n1 + n2) where
  val := fun i =>
    if h : i.val < n1 then ⟨(f.val ⟨i.val, h⟩).val, by omega⟩
    else ⟨m1 + (g.val ⟨i.val - n1, by omega⟩).val, by omega⟩
  property := by
    intro i j hij
    dsimp only at hij
    split at hij <;> split at hij
    · have hval : (f.val ⟨i.val, ‹_›⟩).val = (f.val ⟨j.val, ‹_›⟩).val :=
        congrArg (fun x : Fin (m1 + m2) => x.val) hij
      have heq := f.property ⟨i.val, ‹_›⟩ ⟨j.val, ‹_›⟩ (Fin.ext hval)
      have hnat : i.val = j.val := congrArg (fun x : Fin n1 => x.val) heq
      exact Fin.ext hnat
    · have hval : (f.val ⟨i.val, ‹_›⟩).val = m1 + (g.val ⟨j.val - n1, by omega⟩).val :=
        congrArg (fun x : Fin (m1 + m2) => x.val) hij
      have hlt := (f.val ⟨i.val, ‹_›⟩).isLt
      omega
    · have hval : m1 + (g.val ⟨i.val - n1, by omega⟩).val = (f.val ⟨j.val, ‹_›⟩).val :=
        congrArg (fun x : Fin (m1 + m2) => x.val) hij
      have hlt := (f.val ⟨j.val, ‹_›⟩).isLt
      omega
    · have hval : m1 + (g.val ⟨i.val - n1, by omega⟩).val =
          m1 + (g.val ⟨j.val - n1, by omega⟩).val :=
        congrArg (fun x : Fin (m1 + m2) => x.val) hij
      have heq := g.property ⟨i.val - n1, by omega⟩ ⟨j.val - n1, by omega⟩ (Fin.ext (by omega))
      have hsub : i.val - n1 = j.val - n1 := congrArg (fun x : Fin n2 => x.val) heq
      exact Fin.ext (by omega)

/-- The concrete prop `DiscardProp` generated by bijections and a discard operation `! : 1 → 0`.
    It has `DiscardProp.Hom 0 0 ≃ Unit` and nontrivial `DiscardProp.Hom n 0 ≃ Unit` for all `n`. -/
def DiscardProp : PropStruct where
  Hom := DiscardHom
  actL := fun σ f =>
    ⟨fun i => σ (f.val i), fun i j h => f.property i j (σ.injective h)⟩
  actR := fun f τ =>
    ⟨fun i => f.val (τ i), fun i j h => τ.injective (f.property (τ i) (τ j) h)⟩
  actL_id := fun _ => rfl
  actL_mul := fun _ _ _ => rfl
  actR_id := fun _ => rfl
  actR_mul := fun _ _ _ => rfl
  actL_actR := fun _ _ _ => rfl
  idP := fun _ => ⟨fun i => i, fun _ _ h => h⟩
  vert := fun f g =>
    ⟨fun i => f.val (g.val i), fun i j h => g.property i j (f.property (g.val i) (g.val j) h)⟩
  horiz := discardHoriz
  braid_self := fun {m n} f => by
    apply Subtype.ext
    funext i
    apply Fin.ext
    dsimp only [discardHoriz, blockSwap, Equiv.coe_fn_mk]
    rcases Nat.lt_or_ge i.val n with hi | hi
    · have hnot : ¬ (i.val + n < n) := by omega
      have hlt : (f.val ⟨i.val, hi⟩).val < m := (f.val ⟨i.val, hi⟩).isLt
      simp only [hi, hnot, hlt, dite_true, dite_false]
      have hidx : (⟨i.val + n - n, by omega⟩ : Fin n) = ⟨i.val, hi⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]
      omega
    · have hnot1 : ¬ (i.val < n) := by omega
      have hlt1 : i.val - n < n := by omega
      have hnot2 : ¬ (m + (f.val ⟨i.val - n, hlt1⟩).val < m) := by omega
      simp only [hnot1, hlt1, hnot2, dite_true, dite_false]
      omega

/-- The zero-arity ideal of `DiscardProp`: injections `Fin n ↪ Fin m` that miss at least
    one input (equivalently, factor through a discard operation in `DiscardHom k 0`, `k > 0`). -/
def DiscardZeroIdeal : PropIdeal DiscardProp where
  mem := fun f => ∃ y, ∀ x, f.val x ≠ y
  actL_mem := fun {_ _} σ {_} ⟨y, hy⟩ =>
    ⟨σ y, fun x hx => hy x (σ.injective hx)⟩
  actR_mem := fun {_ _ _} τ ⟨y, hy⟩ =>
    ⟨y, fun x hx => hy (τ x) hx⟩
  vert_left := fun {_ _ _ _} g ⟨y, hy⟩ =>
    ⟨y, fun x hx => hy (g.val x) hx⟩
  vert_right := fun {_ _ _} f {_} ⟨z, hz⟩ =>
    ⟨f.val z, fun x hx => hz x (f.property _ _ hx)⟩
  horiz_left := fun {m1 n1 m2 n2} {f} g ⟨y, hy⟩ =>
    ⟨⟨y.val, by omega⟩, fun x hx => by
      dsimp only [DiscardProp, discardHoriz] at hx
      split at hx
      · exact hy ⟨x.val, ‹_›⟩ (Fin.ext (congrArg (fun z : Fin (m1 + m2) => z.val) hx))
      · have hval := congrArg (fun z : Fin (m1 + m2) => z.val) hx
        dsimp only at hval
        have hlt := y.isLt
        omega⟩
  horiz_right := fun {m1 n1 m2 n2} f {g} ⟨z, hz⟩ =>
    ⟨⟨m1 + z.val, by omega⟩, fun x hx => by
      dsimp only [DiscardProp, discardHoriz] at hx
      split at hx
      · have hval := congrArg (fun z : Fin (m1 + m2) => z.val) hx
        dsimp only at hval
        have hlt := (f.val ⟨x.val, ‹_›⟩).isLt
        omega
      · have hval := congrArg (fun z : Fin (m1 + m2) => z.val) hx
        dsimp only at hval
        exact hz ⟨x.val - n1, by omega⟩ (Fin.ext (by omega))⟩

/-- **Generalization of `Σ`-freeness to props: universal obstructions and one-sided
    resolution modulo the zero-arity ideal (MO 279667).**

    1. *Universal Observation 3 Obstruction (zero-arity self-tensor)*:
       - (1a) In ANY prop `P`, if `P.Hom n 0` is inhabited for some `n > 0`, then the
         non-identity swap `β_{n,n} ∈ Σ_{n+n}` fixes `x ⊗ x`, so `LeftSigmaFreeAt P (n+n) 0`
         fails.
       - (1b) Dually, if `P.Hom 0 n` is inhabited for some `n > 0`, then `β_{n,n}` fixes
         `y ⊗ y`, so `RightSigmaFreeAt P 0 (n+n)` fails.
    2. *Universal Diagonal Obstruction (refutation of bi-`Σ`-freeness even for `m, n > 0`)*:
       - (2a) In ANY prop `P`, for ANY `m, n > 0` and ANY `x ∈ P.Hom m n`, the non-identity
         pair `(β_{m,m}, β_{n,n}) ∈ Σ_{m+m} × Σ_{n+n}` fixes `x ⊗ x` under `biAct`.
         Hence `BiSigmaFreeAt P (m+m) (n+n)` fails whenever `P.Hom m n` is inhabited.
       - (2b) Consequently, the guess `BiSigmaFreeMod P I` fails for EVERY prop `P` and
         ideal `I` whenever some `x ∈ P.Hom m n` (`m, n > 0`) satisfies `x ⊗ x ∉ I(m+m, n+n)`.
    3. *Resolution via One-Sided `Σ`-Freeness Modulo the Zero-Arity Ideal (`DiscardProp`)*:
       - (3a) `DiscardProp` has `DiscardProp.Hom 0 0 ≃ Unit` and nontrivial `(n, 0)` parts
         (`Nonempty (DiscardProp.Hom n 0)` for every `n`), and `DiscardZeroIdeal` contains
         all positive-arity `(n, 0)` and `(0, n)` operations.
       - (3b) *Positive witness*: `DiscardProp` satisfies `OneSidedSigmaFreeMod DiscardProp DiscardZeroIdeal`
         (both left `Σ_m` and right `Σ_n` actions are free on `DiscardProp \ DiscardZeroIdeal`
         for all `m, n > 0`).
       - (3c) *Negative witness 1 (necessity of modding out `I_0`)*: even at positive bidegree
         `(3, 1)`, left `Σ_3`-freeness fails on `DiscardProp` without modding out `DiscardZeroIdeal`.
       - (3d) *Negative witness 2 (failure of bi-`Σ`-freeness even after modding out `I_0`)*:
         `¬ BiSigmaFreeMod DiscardProp DiscardZeroIdeal` (witnessed by `idP 1 ⊗ idP 1` at `(2, 2)`). -/
theorem main :
    -- (1a) Universal Observation 3 obstruction on (n, 0)
    (∀ (P : PropStruct) (n : Nat), 0 < n → Nonempty (P.Hom n 0) →
      ¬ LeftSigmaFreeAt P (n + n) 0) ∧
    -- (1b) Universal Observation 3 obstruction on (0, n)
    (∀ (P : PropStruct) (n : Nat), 0 < n → Nonempty (P.Hom 0 n) →
      ¬ RightSigmaFreeAt P 0 (n + n)) ∧
    -- (2a) Universal diagonal obstruction to bi-Σ-freeness on (m+m, n+n)
    (∀ (P : PropStruct) (m n : Nat), 0 < m → 0 < n → Nonempty (P.Hom m n) →
      ¬ BiSigmaFreeAt P (m + m) (n + n)) ∧
    -- (2b) Refutation of BiSigmaFreeMod whenever some x ⊗ x avoids the ideal I
    (∀ (P : PropStruct) (I : PropIdeal P) (m n : Nat), 0 < m → 0 < n →
      (∃ x : P.Hom m n, ¬ I.mem (P.horiz x x)) →
      ¬ BiSigmaFreeMod P I) ∧
    -- (3a) DiscardProp has Hom 0 0 ≃ Unit, inhabited (n, 0) for all n, and zero-arity ideal
    (Nonempty (DiscardProp.Hom 0 0 ≃ Unit) ∧
      (∀ n : Nat, Nonempty (DiscardProp.Hom n 0)) ∧
      ContainsZeroArity DiscardZeroIdeal) ∧
    -- (3b) Positive witness: DiscardProp is one-sided Σ-free modulo DiscardZeroIdeal
    OneSidedSigmaFreeMod DiscardProp DiscardZeroIdeal ∧
    -- (3c) Negative witness 1: without modding out DiscardZeroIdeal, left Σ_3-freeness fails at (3, 1)
    (¬ LeftSigmaFreeAt DiscardProp 3 1) ∧
    -- (3d) Negative witness 2: even modulo DiscardZeroIdeal, bi-Σ-freeness fails
    (¬ BiSigmaFreeMod DiscardProp DiscardZeroIdeal) := by
  sorry

end OMA.S_mo_279667
