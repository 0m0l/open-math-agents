import Mathlib.Data.Int.GCD

/-!
# Generators of Rep(G) (`mo-130570`)

First-principles combinatorial characterization of generating families of rational
representations of a connected reductive algebraic group `G` over `ℂ` as a tensor
category (with duals), together with concrete tensor-ring realizations and classical
single-generator classifications:

1. **General Root-Datum Criterion (Part 1)**:
   For any root datum `(X, Δ, Δ^∨)` of a connected reductive group, a family `S` of
   weights generates the full character lattice `X` under tensor products, duals,
   and root extraction (`TensorWeightClosure`) if and only if:
   (i) every connected component (simple factor) of the Dynkin diagram is activated
   by some `μ ∈ S` (`⟨μ, α_j^∨⟩ ≠ 0`), and
   (ii) `S` together with the root lattice `Q` generates `X` (i.e. `S` generates
   the character group `X / Q` of the center `Z(G)`).

2. **Concrete Representation Rings (Part 2)**:
   - **(2a) Algebraic Torus `𝔾_m^r`**: tensor-and-dual generation in `Rep(𝔾_m^r)`
     holds iff the weights generate `ℤ^r` as a `ℤ`-module.
   - **(2b) `SL_2` Clebsch–Gordan Character Ring**: explicit symmetric Laurent
     characters `χ_n`, proof of the Clebsch–Gordan product identity
     `χ_m · χ_n = ∑_{k=0}^{min m n} χ_{m+n-2k}`, and exact characterization:
     a family `{V_n}_{n ∈ S}` generates `Rep(SL_2)` iff `S` contains an odd `n`.

3. **Classical Type `A_{n-1}` (`SL_n`, `n ≥ 2`) (Part 3)**:
   Exact characterization of the root lattice `Q(A_{n-1})` via `n ∣ ∑_{k=1}^{n-1} k v_k`,
   necessary and sufficient condition for any family `S` (and for a single weight `w`:
   `Nat.Coprime (slWeightSum n w).natAbs n`) to generate `Rep(SL_n)`, plus the concrete
   instances that the standard representation `ω_1` generates `Rep(SL_n)` while the
   adjoint representation does not.

4. **Classical Type `D_m` (`Spin_{2m}`, `m ≥ 3`) Parity Dichotomy (Part 4)**:
   - For odd `m`, `X / Q ≅ ℤ/4ℤ` is cyclic and the single half-spin representation `S^+`
     generates `Rep(Spin_{2m})`.
   - For even `m`, `X / Q ≅ ℤ/2ℤ × ℤ/2ℤ` is non-cyclic, so **no** single irreducible
     representation generates `Rep(Spin_{2m})`, whereas the pair `{S^+, S^-}` does.
-/

namespace OMA.S_mo_130570

/-! ## 1. Character Lattices, `ℤ`-Spans, and Root Data -/

/-- Vectors in the rank-`r` character lattice `ℤ^r`. -/
abbrev ZVec (r : ℕ) := Fin r → ℤ

/-- Recursive sum of an integer-valued function on `Fin n`. -/
def intSum : ∀ (n : ℕ), (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => intSum n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Zero vector in `ℤ^r`. -/
def zZero (r : ℕ) : ZVec r := fun _ => 0

/-- Componentwise addition in `ℤ^r`. -/
def zAdd {r : ℕ} (u v : ZVec r) : ZVec r := fun i => u i + v i

/-- Componentwise negation in `ℤ^r`. -/
def zNeg {r : ℕ} (u : ZVec r) : ZVec r := fun i => -u i

/-- Standard basis vector `e_k` in `ℤ^r`. -/
def zBasis {r : ℕ} (k : Fin r) : ZVec r := fun i => if i = k then 1 else 0

/-- Canonical pairing `⟨u, v⟩ = ∑_i u_i v_i` between character and cocharacter lattices. -/
def zDot {r : ℕ} (u v : ZVec r) : ℤ := intSum r (fun i => u i * v i)

/-- The `ℤ`-linear span (generated subgroup) of a subset `S ⊆ ℤ^r`. -/
inductive InZSpan {r : ℕ} (S : ZVec r → Prop) : ZVec r → Prop
  | zero : InZSpan S (zZero r)
  | of {v : ZVec r} : S v → InZSpan S v
  | add {u v : ZVec r} : InZSpan S u → InZSpan S v → InZSpan S (zAdd u v)
  | neg {u : ZVec r} : InZSpan S u → InZSpan S (zNeg u)

/-- A subset `S ⊆ ℤ^r` generates the full lattice `ℤ^r` as a `ℤ`-module. -/
def GeneratesLattice {r : ℕ} (S : ZVec r → Prop) : Prop :=
  ∀ v : ZVec r, InZSpan S v

/-- A 1-dimensional `ℤ`-span predicate on `ℤ`. -/
inductive InZSpan1 (S : ℤ → Prop) : ℤ → Prop
  | zero : InZSpan1 S 0
  | of {x : ℤ} : S x → InZSpan1 S x
  | add {x y : ℤ} : InZSpan1 S x → InZSpan1 S y → InZSpan1 S (x + y)
  | neg {x : ℤ} : InZSpan1 S x → InZSpan1 S (-x)

/-- Root datum of a connected reductive algebraic group of rank `r` with `s` simple roots
in the character lattice `X = ℤ^r` and cocharacter lattice `X^∨ = ℤ^r`. -/
structure RootDatum (r s : ℕ) where
  simpleRoot : Fin s → ZVec r
  simpleCoroot : Fin s → ZVec r
  cartan_diag : ∀ i : Fin s, zDot (simpleRoot i) (simpleCoroot i) = 2
  cartan_off_diag : ∀ i j : Fin s, i ≠ j → zDot (simpleRoot i) (simpleCoroot j) ≤ 0
  cartan_zero_symm : ∀ i j : Fin s,
    zDot (simpleRoot i) (simpleCoroot j) = 0 ↔ zDot (simpleRoot j) (simpleCoroot i) = 0

/-- Constructs a `RootDatum r r` in the fundamental weight basis (`simpleCoroot := zBasis`)
from the Cartan matrix rows `simpleRoot`. -/
def mkFundamentalRootDatum {r : ℕ} (roots : Fin r → ZVec r)
    (hdiag : ∀ i : Fin r, roots i i = 2)
    (hoff : ∀ i j : Fin r, i ≠ j → roots i j ≤ 0)
    (hsymm : ∀ i j : Fin r, roots i j = 0 ↔ roots j i = 0) : RootDatum r r :=
  have hdot : ∀ (m : ℕ) (u : ZVec m) (k : Fin m), zDot u (zBasis k) = u k := by
    intro m u k
    unfold zDot
    induction m with
    | zero => exact Fin.elim0 k
    | succ m ih =>
      unfold intSum
      dsimp only
      by_cases hk : k.1 = m
      · have hzero : intSum m (fun j =>
            u ⟨j.1, Nat.lt_succ_of_lt j.2⟩ * zBasis k ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = 0 := by
          have hgen : ∀ (t : ℕ) (f : Fin t → ℤ), (∀ a, f a = 0) → intSum t f = 0 := by
            intro t f hf
            induction t with
            | zero => rfl
            | succ t iht =>
              unfold intSum
              rw [iht (fun a => f ⟨a.1, Nat.lt_succ_of_lt a.2⟩) (fun a => hf _), hf]
              omega
          apply hgen
          intro j
          have hne : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (m + 1)) ≠ k := by
            intro heq
            have := congrArg Fin.val heq
            dsimp only at this
            omega
          unfold zBasis
          rw [if_neg hne]
          omega
        have hkeq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = k := Fin.ext hk.symm
        rw [hzero, hkeq]
        unfold zBasis
        rw [if_pos rfl]
        omega
      · have hlt : k.1 < m := by omega
        have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k :=
          fun heq => hk (congrArg Fin.val heq).symm
        have hlast : zBasis k ⟨m, Nat.lt_succ_self m⟩ = 0 := by
          unfold zBasis
          rw [if_neg hne]
        rw [hlast]
        have heq : (fun j : Fin m =>
            u ⟨j.1, Nat.lt_succ_of_lt j.2⟩ * zBasis k ⟨j.1, Nat.lt_succ_of_lt j.2⟩) =
            (fun j : Fin m =>
            u ⟨j.1, Nat.lt_succ_of_lt j.2⟩ * zBasis ⟨k.1, hlt⟩ j) := by
          funext j
          unfold zBasis
          by_cases hj : j.1 = k.1
          · have h1 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (m + 1)) = k := Fin.ext hj
            have h2 : j = ⟨k.1, hlt⟩ := Fin.ext hj
            rw [if_pos h1, if_pos h2]
          · have h1 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (m + 1)) ≠ k :=
              fun h => hj (congrArg Fin.val h)
            have h2 : j ≠ ⟨k.1, hlt⟩ := fun h => hj (congrArg Fin.val h)
            rw [if_neg h1, if_neg h2]
        rw [heq, ih (fun j => u ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨k.1, hlt⟩]
        have hkeq : (⟨k.1, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 1)) = k := Fin.ext rfl
        rw [hkeq]
        omega
  { simpleRoot := roots
    simpleCoroot := zBasis
    cartan_diag := fun i => by rw [hdot]; exact hdiag i
    cartan_off_diag := fun i j hij => by rw [hdot]; exact hoff i j hij
    cartan_zero_symm := fun i j => by rw [hdot, hdot]; exact hsymm i j }

/-- The root lattice `Q ⊆ ℤ^r` generated by the simple roots of `R`. -/
def InRootLattice {r s : ℕ} (R : RootDatum r s) (v : ZVec r) : Prop :=
  InZSpan (fun w => ∃ i : Fin s, w = R.simpleRoot i) v

/-- Connectedness of two simple roots in the Dynkin diagram of `R`. -/
inductive DynkinConnected {r s : ℕ} (R : RootDatum r s) : Fin s → Fin s → Prop
  | refl (i : Fin s) : DynkinConnected R i i
  | step {i j k : Fin s} :
      zDot (R.simpleRoot i) (R.simpleCoroot j) ≠ 0 →
      DynkinConnected R j k →
      DynkinConnected R i k

/-- The tensor-and-dual weight closure of a generating family `S ⊆ ℤ^r` for a connected
reductive group with root datum `R`: closed under `0` (trivial rep), addition (tensor
product), negation (dual rep), and root extraction (whenever `⟨u, α_i^∨⟩ ≠ 0`, `V(u) ⊗ V(u)^*`
contains the root weight `α_i`). -/
inductive TensorWeightClosure {r s : ℕ} (R : RootDatum r s) (S : ZVec r → Prop) :
    ZVec r → Prop
  | zero : TensorWeightClosure R S (zZero r)
  | of {v : ZVec r} : S v → TensorWeightClosure R S v
  | add {u v : ZVec r} :
      TensorWeightClosure R S u → TensorWeightClosure R S v →
      TensorWeightClosure R S (zAdd u v)
  | neg {u : ZVec r} : TensorWeightClosure R S u → TensorWeightClosure R S (zNeg u)
  | root_of_nonorth {u : ZVec r} {i : Fin s} :
      TensorWeightClosure R S u → zDot u (R.simpleCoroot i) ≠ 0 →
      TensorWeightClosure R S (R.simpleRoot i)

/-! ## 2. Concrete Representation Rings: Torus `𝔾_m^r` and `SL_2` -/

/-- Tensor-and-dual closure of a family of characters `S ⊆ ℤ^r` in `Rep(𝔾_m^r)`. -/
inductive TorusRepGen {r : ℕ} (S : ZVec r → Prop) : ZVec r → Prop
  | trivial : TorusRepGen S (zZero r)
  | of {μ : ZVec r} : S μ → TorusRepGen S μ
  | tensor {μ ν : ZVec r} : TorusRepGen S μ → TorusRepGen S ν → TorusRepGen S (zAdd μ ν)
  | dual {μ : ZVec r} : TorusRepGen S μ → TorusRepGen S (zNeg μ)

/-- Integer-valued character function `ℤ → ℤ` (weight multiplicities) for `SL_2`. -/
abbrev SL2Char := ℤ → ℤ

/-- Character of the `(n + 1)`-dimensional irreducible representation `V_n` of `SL_2`:
`χ_n(t) = t^n + t^{n-2} + ⋯ + t^{-n}`. -/
def sl2IrrepChar (n : ℕ) (w : ℤ) : ℤ :=
  if (- (n : ℤ) ≤ w ∧ w ≤ (n : ℤ)) ∧ (w + (n : ℤ)) % 2 = 0 then 1 else 0

/-- Explicit finite convolution (tensor product) of two `SL_2` characters, summing over
weights `k ∈ [-B, B]` via `j ∈ [0, 2B]` with `k = j - B`. -/
def sl2CharMul (χ ψ : SL2Char) (B : ℕ) (w : ℤ) : ℤ :=
  intSum (2 * B + 1) (fun j => χ ((j.1 : ℤ) - (B : ℤ)) * ψ (w - ((j.1 : ℤ) - (B : ℤ))))

/-- Sum of Clebsch–Gordan irreducible summands `∑_{k=0}^{min m n} χ_{m + n - 2k}`. -/
def sl2CGSum (m n : ℕ) (w : ℤ) : ℤ :=
  intSum (min m n + 1) (fun k => sl2IrrepChar (m + n - 2 * k.1) w)

/-- Irreducible representations `V_m` of `SL_2` generated from a family `{V_n}_{n ∈ S}`
under tensor products and taking Clebsch–Gordan irreducible direct summands. -/
inductive SL2TensorGen (S : ℕ → Prop) : ℕ → Prop
  | trivial : SL2TensorGen S 0
  | of {n : ℕ} : S n → SL2TensorGen S n
  | cg_summand {m n k : ℕ} :
      SL2TensorGen S m → SL2TensorGen S n → k ≤ min m n →
      SL2TensorGen S (m + n - 2 * k)

/-! ## 3. Classical Type `A_{n-1}` (`SL_n`, `n ≥ 2`) -/

/-- Simple root `α_i` of type `A_{n-1}` in the fundamental weight basis `ω_1, …, ω_{n-1}`. -/
def slSimpleRoot (n : ℕ) (i : Fin (n - 1)) : ZVec (n - 1) :=
  fun j =>
    if j.1 = i.1 then 2
    else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then -1
    else 0

/-- The `A_{n-1}` root datum of `SL_n` (`n ≥ 2`) in the fundamental weight basis. -/
def slRootDatum (n : ℕ) : RootDatum (n - 1) (n - 1) :=
  mkFundamentalRootDatum (slSimpleRoot n)
    (fun i => by unfold slSimpleRoot; rw [if_pos rfl])
    (fun i j hij => by
      have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
      unfold slSimpleRoot; rw [if_neg hne]; split <;> omega)
    (fun i j => by
      unfold slSimpleRoot
      by_cases h1 : j.1 = i.1
      · have h2 : i.1 = j.1 := h1.symm; rw [if_pos h1, if_pos h2]
      · have h2 : i.1 ≠ j.1 := fun h => h1 h.symm; rw [if_neg h1, if_neg h2]
        by_cases h3 : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1
        · have h4 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := h3.symm; rw [if_pos h3, if_pos h4]
        · have h4 : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := fun h => h3 h.symm; rw [if_neg h3, if_neg h4])

/-- The central-character invariant `∑_{k=1}^{n-1} k v_k` for weights of `SL_n`. -/
def slWeightSum (n : ℕ) (v : ZVec (n - 1)) : ℤ :=
  intSum (n - 1) (fun i => ((i.1 + 1 : ℕ) : ℤ) * v i)

/-- The standard representation highest weight `ω_1` of `SL_n` (`n ≥ 2`). -/
def slStdWeight (n : ℕ) (hn : 2 ≤ n) : ZVec (n - 1) :=
  zBasis ⟨0, by omega⟩

/-- The adjoint representation highest weight `ω_1 + ω_{n-1}` of `SL_n` (`n ≥ 2`,
equal to `2 ω_1` when `n = 2`). -/
def slAdjWeight (n : ℕ) (hn : 2 ≤ n) : ZVec (n - 1) :=
  zAdd (zBasis ⟨0, by omega⟩) (zBasis ⟨n - 2, by omega⟩)

/-! ## 4. Classical Type `D_m` (`Spin_{2m}`, `m ≥ 3`) -/

/-- Dynkin adjacency for type `D_m` (`m ≥ 3`): chain `0 - 1 - ⋯ - (m-3)` with
fork `(m-3) - (m-2)` and `(m-3) - (m-1)`. -/
def spinAdj (m : ℕ) (i j : ℕ) : Prop :=
  (i + 1 = j ∧ j ≤ m - 3) ∨
  (j + 1 = i ∧ i ≤ m - 3) ∨
  (i = m - 3 ∧ (j = m - 2 ∨ j = m - 1)) ∨
  (j = m - 3 ∧ (i = m - 2 ∨ i = m - 1))

/-- Decidability of `spinAdj`. -/
instance spinAdjDec (m i j : ℕ) : Decidable (spinAdj m i j) := by
  unfold spinAdj
  infer_instance

/-- Simple root `α_i` of type `D_m` (`m ≥ 3`) in the fundamental weight basis. -/
def spinSimpleRoot (m : ℕ) (i : Fin m) : ZVec m :=
  fun j => if j.1 = i.1 then 2 else if spinAdj m i.1 j.1 then -1 else 0

/-- The `D_m` root datum of `Spin_{2m}` (`m ≥ 3`) in the fundamental weight basis. -/
def spinRootDatum (m : ℕ) : RootDatum m m :=
  mkFundamentalRootDatum (spinSimpleRoot m)
    (fun i => by unfold spinSimpleRoot; rw [if_pos rfl])
    (fun i j hij => by
      have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
      unfold spinSimpleRoot; rw [if_neg hne]; split <;> omega)
    (fun i j => by
      unfold spinSimpleRoot
      have hsymm : spinAdj m i.1 j.1 ↔ spinAdj m j.1 i.1 := by
        unfold spinAdj
        constructor
        · rintro (h | h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))
        · rintro (h | h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))
      by_cases h1 : j.1 = i.1
      · have h2 : i.1 = j.1 := h1.symm; rw [if_pos h1, if_pos h2]
      · have h2 : i.1 ≠ j.1 := fun h => h1 h.symm; rw [if_neg h1, if_neg h2]
        by_cases h3 : spinAdj m i.1 j.1
        · rw [if_pos h3, if_pos (hsymm.mp h3)]
        · rw [if_neg h3, if_neg (fun h => h3 (hsymm.mpr h))])

/-- The two half-spin fundamental weights `S^+ = ω_{m-1}` and `S^- = ω_m` of `Spin_{2m}` (`m ≥ 3`). -/
def spinHalfPlus (m : ℕ) (hm : 3 ≤ m) : ZVec m := zBasis ⟨m - 2, by omega⟩
def spinHalfMinus (m : ℕ) (hm : 3 ≤ m) : ZVec m := zBasis ⟨m - 1, by omega⟩

/-! ## 5. Main Theorem (`OMA.S_mo_130570.main`) -/

theorem main :
    -- Part 1: Exact combinatorial criterion for any connected reductive root datum `R`
    (∀ (r s : ℕ) (R : RootDatum r s) (S : ZVec r → Prop),
      (∀ v : ZVec r, TensorWeightClosure R S v) ↔
        (∀ i : Fin s, ∃ j : Fin s, DynkinConnected R i j ∧
          ∃ μ : ZVec r, S μ ∧ zDot μ (R.simpleCoroot j) ≠ 0) ∧
        GeneratesLattice (fun v => S v ∨ InRootLattice R v)) ∧
    -- Part 2a: Algebraic torus `𝔾_m^r` tensor-and-dual generation
    (∀ (r : ℕ) (S : ZVec r → Prop),
      (∀ μ : ZVec r, TorusRepGen S μ) ↔ GeneratesLattice S) ∧
    -- Part 2b: Concrete `SL_2` Clebsch–Gordan character multiplication & generation criterion
    ((∀ (m n B : ℕ) (w : ℤ), m ≤ B →
        sl2CharMul (sl2IrrepChar m) (sl2IrrepChar n) B w = sl2CGSum m n w) ∧
     (∀ (S : ℕ → Prop),
        (∀ m : ℕ, SL2TensorGen S m) ↔ ∃ n : ℕ, S n ∧ n % 2 = 1)) ∧
    -- Part 3: Classical `SL_n` (`A_{n-1}`, `n ≥ 2`) root lattice, family & single-generator criteria
    (∀ (n : ℕ) (hn : 2 ≤ n),
      (∀ v : ZVec (n - 1), InRootLattice (slRootDatum n) v ↔ (n : ℤ) ∣ slWeightSum n v) ∧
      (∀ (S : ZVec (n - 1) → Prop),
        (∀ v : ZVec (n - 1), TensorWeightClosure (slRootDatum n) S v) ↔
          InZSpan1 (fun x : ℤ => (∃ μ, S μ ∧ x = slWeightSum n μ) ∨ x = (n : ℤ)) 1) ∧
      (∀ (w : ZVec (n - 1)),
        (∀ v : ZVec (n - 1), TensorWeightClosure (slRootDatum n) (fun u => u = w) v) ↔
          Nat.Coprime (slWeightSum n w).natAbs n) ∧
      (∀ v : ZVec (n - 1),
        TensorWeightClosure (slRootDatum n) (fun u => u = slStdWeight n hn) v) ∧
      (¬ ∀ v : ZVec (n - 1),
        TensorWeightClosure (slRootDatum n) (fun u => u = slAdjWeight n hn) v)) ∧
    -- Part 4: Classical `Spin_{2m}` (`D_m`, `m ≥ 3`) odd/even rank dichotomy
    (∀ (m : ℕ) (hm : 3 ≤ m),
      (m % 2 = 1 →
        ∀ v : ZVec m, TensorWeightClosure (spinRootDatum m) (fun u => u = spinHalfPlus m hm) v) ∧
      (m % 2 = 0 →
        (∀ (w : ZVec m),
          ¬ ∀ v : ZVec m, TensorWeightClosure (spinRootDatum m) (fun u => u = w) v) ∧
        (∀ v : ZVec m,
          TensorWeightClosure (spinRootDatum m)
            (fun u => u = spinHalfPlus m hm ∨ u = spinHalfMinus m hm) v))) := by
  sorry

end OMA.S_mo_130570
