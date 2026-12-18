import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Restriction of a representation of a reductive group to the derived subgroup (`mo-294202`)

We formalize from first principles the structure of restricting an irreducible representation
(and parabolic inductions) of a group `G` to a normal subgroup `N` (in particular, the derived
subgroup `G' = [G, G]`):

1. **General Clifford / Gelbart–Knapp criterion (`N ◁ G`)**:
   - A nontrivial quadratic character `χ : G → Kˣ` trivial on `N` with a linear involution `T`
     intertwining `ρ` and `χ ⊗ ρ` splits `V = V₊ ⊕ V₋` into two nonzero `N`-subrepresentations
     swapped by `χ⁻¹(-1)`.
   - Conversely, any direct-sum decomposition `V = V₁ ⊕ V₂` into nonzero `N`-subrepresentations
     preserved by `ker χ` and swapped by `χ⁻¹(-1)` arises from a linear involution intertwining
     `ρ` with `χ ⊗ ρ`.
   - Twisting by any character `μ` trivial on `N` preserves `G`-irreducibility and leaves the
     restriction to `N` unchanged.

2. **Parabolic induction twisting & subquotients (Question 2)**:
   - For any subgroup `B ≤ G`, `χ ⊗ Ind_B^G(θ) ≅ Ind_B^G(χ|_B · θ)` via `(M_χ f)(x) = χ(x) f(x)`.
   - For `GL₂(F)` over any field `F`, twisting `Ind_{B₂}^{GL₂}(χ₁ ⊠ χ₂)` by `η ∘ det` (with `η² = 1`)
     gives `Ind_{B₂}^{GL₂}(ηχ₁ ⊠ ηχ₂)`, whose inducing datum equals the Weyl conjugate `(χ₂, χ₁)`
     iff `χ₂ = ηχ₁` (imposing no unitarity restriction on `χ₁`).
   - Twisting by `χ` maps every `G`-subquotient `(U, W)` of `Ind_B^G(θ)` to a `G`-subquotient of
     `Ind_B^G(χ|_B · θ)` with isomorphic restriction to any `N ⊆ ker χ`.

3. **Explicit non-unitary irreducible parabolic induction splitting on `G'` (Question 1)**:
   - For `GL₂(𝔽₃)`, the derived subgroup `[GL₂(𝔽₃), GL₂(𝔽₃)]` equals `SL₂(𝔽₃)` exactly.
   - Over any characteristic-0 field `K` containing `s` with `s² = -3`, the genuine parabolic
     induction `Ind_{B₂(𝔽₃) × ℤ}^{GL₂(𝔽₃) × ℤ}((1 ⊠ η) ⊠ 2^(·))` from strictly non-unitary data
     (`2^k ≠ ±1` for all `k > 0`) is `G`-irreducible, yet its restriction to the derived subgroup
     `G' = SL₂(𝔽₃) × {0}` decomposes as `V₊ ⊕ V₋` into two nonzero, `G'`-irreducible,
     pairwise non-isomorphic `G'`-subrepresentations.
-/

namespace OMA.S_mo_294202

/-- `smul` makes `(V, +)` a `K`-vector space. -/
def IsVectorSpace {K V : Type*} [Field K] [AddCommGroup V] (smul : K → V → V) : Prop :=
  (∀ a x y, smul a (x + y) = smul a x + smul a y) ∧
  (∀ a b x, smul (a + b) x = smul a x + smul b x) ∧
  (∀ a b x, smul (a * b) x = smul a (smul b x)) ∧
  (∀ x, smul 1 x = x)

/-- `T : V → W` is `K`-linear. -/
def IsLinear {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
    (smulV : K → V → V) (smulW : K → W → W) (T : V → W) : Prop :=
  (∀ x y, T (x + y) = T x + T y) ∧ (∀ a x, T (smulV a x) = smulW a (T x))

/-- `ρ : G → V → V` is a `K`-linear representation of the group `G`. -/
def IsGroupRep {G K V : Type*} [Group G] [Field K] [AddCommGroup V]
    (smul : K → V → V) (ρ : G → V → V) : Prop :=
  (∀ g, IsLinear smul smul (ρ g)) ∧
  (∀ v, ρ 1 v = v) ∧
  (∀ g h v, ρ (g * h) v = ρ g (ρ h v))

/-- `χ : G → K` is a `1`-dimensional multiplicative character of `G`. -/
def IsChar {G K : Type*} [Group G] [Field K] (χ : G → K) : Prop :=
  (∀ g, χ g ≠ 0) ∧ χ 1 = 1 ∧ ∀ g h, χ (g * h) = χ g * χ h

/-- `S : G → Prop` is a subgroup of `G`. -/
def IsSubgroupPred {G : Type*} [Group G] (S : G → Prop) : Prop :=
  S 1 ∧ (∀ g h, S g → S h → S (g * h)) ∧ (∀ g, S g → S g⁻¹)

/-- `N : G → Prop` is a normal subgroup of `G`. -/
def IsNormalSubgroup {G : Type*} [Group G] (N : G → Prop) : Prop :=
  IsSubgroupPred N ∧ ∀ g n, N n → N (g * n * g⁻¹)

/-- Twisting a representation `ρ` by a character `χ : G → K`. -/
def twistRep {G K V : Type*} (smul : K → V → V) (χ : G → K) (ρ : G → V → V) : G → V → V :=
  fun g v => smul (χ g) (ρ g v)

/-- `W : V → Prop` is a `K`-linear subspace of `V`. -/
def IsSubspace {K V : Type*} [Field K] [AddCommGroup V]
    (smul : K → V → V) (W : V → Prop) : Prop :=
  W 0 ∧ (∀ x y, W x → W y → W (x + y)) ∧ (∀ a x, W x → W (smul a x))

/-- `W` is an `S`-invariant subspace of `(V, ρ)`. -/
def IsSubrep {G K V : Type*} [Field K] [AddCommGroup V]
    (smul : K → V → V) (ρ : G → V → V) (S : G → Prop) (W : V → Prop) : Prop :=
  IsSubspace smul W ∧ ∀ g v, S g → W v → W (ρ g v)

/-- `U` is irreducible under the action of `S ⊆ G`. -/
def IsIrredOn {G K V : Type*} [Field K] [AddCommGroup V]
    (smul : K → V → V) (ρ : G → V → V) (S : G → Prop) (U : V → Prop) : Prop :=
  IsSubrep smul ρ S U ∧
  (∃ v, U v ∧ v ≠ 0) ∧
  ∀ W, IsSubrep smul ρ S W → (∀ v, W v → U v) →
    (∀ v, W v → v = 0) ∨ (∀ v, U v → W v)

/-- Right-regular action of `G` on functions `G → K`. -/
def rightReg {G K : Type*} [Group G] (g : G) (f : G → K) : G → K :=
  fun x => f (x * g)

/-- Parabolic induction space `Ind_B^G(θ) = {f : G → K | ∀ b ∈ B, f(b g) = θ(b) f(g)}`. -/
def IsParabolicInd {G K : Type*} [Group G] [Mul K]
    (B : G → Prop) (θ : G → K) (f : G → K) : Prop :=
  ∀ b g, B b → f (b * g) = θ b * f g

/-- `2 × 2` matrix multiplication over a ring `F`. -/
def mat2Mul {F : Type*} [Add F] [Mul F] (A B : F × F × F × F) : F × F × F × F :=
  (A.1 * B.1 + A.2.1 * B.2.2.1,
   A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1,
   A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

/-- `2 × 2` determinant over a ring `F`. -/
def mat2Det {F : Type*} [Sub F] [Mul F] (A : F × F × F × F) : F :=
  A.1 * A.2.2.2 - A.2.1 * A.2.2.1

/-- Invertibility predicate for `GL₂(F)`. -/
def IsGL2 {F : Type*} [Field F] (A : F × F × F × F) : Prop :=
  mat2Det A ≠ 0

/-- Parabolic induction `Ind_{B₂(F)}^{GL₂(F)}(χ₁ ⊠ χ₂)` on `GL₂(F)`. -/
def IsGL2Ind {F K : Type*} [Field F] [Field K]
    (χ₁ χ₂ : F → K) (f : (F × F × F × F) → K) : Prop :=
  ∀ a b d, a ≠ 0 → d ≠ 0 → ∀ g, IsGL2 g →
    f (mat2Mul (a, b, 0, d) g) = χ₁ a * χ₂ d * f g

/-- Right-regular action of `GL₂(F)` on functions `GL₂(F) → K`. -/
def gl2RightReg {F K : Type*} [Add F] [Mul F]
    (g : F × F × F × F) (f : (F × F × F × F) → K) : (F × F × F × F) → K :=
  fun x => f (mat2Mul x g)

/-- Addition in `𝔽₃ = Fin 3`. -/
def f3Add (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Subtraction in `𝔽₃ = Fin 3`. -/
def f3Sub (a b : Fin 3) : Fin 3 := ⟨(a.val + 3 - b.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Multiplication in `𝔽₃ = Fin 3`. -/
def f3Mul (a b : Fin 3) : Fin 3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- `2 × 2` matrix multiplication over `𝔽₃`. -/
def f3MatMul (A B : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  (f3Add (f3Mul A.1 B.1) (f3Mul A.2.1 B.2.2.1),
   f3Add (f3Mul A.1 B.2.1) (f3Mul A.2.1 B.2.2.2),
   f3Add (f3Mul A.2.2.1 B.1) (f3Mul A.2.2.2 B.2.2.1),
   f3Add (f3Mul A.2.2.1 B.2.1) (f3Mul A.2.2.2 B.2.2.2))

/-- `2 × 2` determinant over `𝔽₃`. -/
def f3MatDet (A : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Fin 3 :=
  f3Sub (f3Mul A.1 A.2.2.2) (f3Mul A.2.1 A.2.2.1)

/-- `2 × 2` inverse in `GL₂(𝔽₃)` (valid when `f3MatDet A ≠ 0`, since `d⁻¹ = d` in `𝔽₃ˣ`). -/
def f3MatInv (A : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  let d := f3MatDet A
  (f3Mul d A.2.2.2, f3Mul d (f3Sub 0 A.2.1), f3Mul d (f3Sub 0 A.2.2.1), f3Mul d A.1)

/-- Membership in `GL₂(𝔽₃)`. -/
def IsGL2F3 (A : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Prop :=
  f3MatDet A ≠ 0

/-- Membership in `SL₂(𝔽₃)`. -/
def IsSL2F3 (A : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Prop :=
  f3MatDet A = 1

/-- Commutator `x y x⁻¹ y⁻¹` in `GL₂(𝔽₃)`. -/
def f3Comm (x y : Fin 3 × Fin 3 × Fin 3 × Fin 3) : Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  f3MatMul (f3MatMul (f3MatMul x y) (f3MatInv x)) (f3MatInv y)

/-- Product of a list of `2 × 2` matrices over `𝔽₃`. -/
def f3MatProd : List (Fin 3 × Fin 3 × Fin 3 × Fin 3) → Fin 3 × Fin 3 × Fin 3 × Fin 3
  | [] => (1, 0, 0, 1)
  | A :: L => f3MatMul A (f3MatProd L)

/-- The unique nontrivial quadratic character `η : 𝔽₃ˣ → Kˣ` (extended by `0` at `0`). -/
def f3Eta {K : Type*} [Field K] (a : Fin 3) : K :=
  if a.val = 1 then 1 else if a.val = 2 then -1 else 0

/-- The non-unitary character `k ↦ 2^k` from `ℤ` to `Kˣ`. -/
def zpow2 {K : Type*} [Field K] : ℤ → K
  | Int.ofNat n => (2 : K) ^ n
  | Int.negSucc n => ((2 : K) ^ (n + 1))⁻¹

/-- Genuine parabolic induction `Ind_{B₂(𝔽₃) × ℤ}^{GL₂(𝔽₃) × ℤ}((1 ⊠ η) ⊠ 2^(·))`. -/
def IsWitnessInd (K : Type*) [Field K]
    (f : (Fin 3 × Fin 3 × Fin 3 × Fin 3) × ℤ → K) : Prop :=
  (∀ g, ¬ IsGL2F3 g.1 → f g = 0) ∧
  (∀ a b d k, a ≠ 0 → d ≠ 0 → ∀ g, IsGL2F3 g.1 →
    f (f3MatMul (a, b, 0, d) g.1, k + g.2) = f3Eta d * zpow2 k * f g)

/-- Right-regular action of `GL₂(𝔽₃) × ℤ` on `IsWitnessInd K`. -/
def witnessAct {K : Type*}
    (g : (Fin 3 × Fin 3 × Fin 3 × Fin 3) × ℤ)
    (f : (Fin 3 × Fin 3 × Fin 3 × Fin 3) × ℤ → K) :
    (Fin 3 × Fin 3 × Fin 3 × Fin 3) × ℤ → K :=
  fun x => f (f3MatMul x.1 g.1, x.2 + g.2)

/-- Main theorem for `mo-294202`:
1. General Clifford / Gelbart–Knapp self-twist criterion for restriction to a normal subgroup `N ◁ G`,
   plus invariance of restriction and irreducibility under twisting by characters trivial on `N`.
2. Exact parabolic induction twisting identity `χ ⊗ Ind_B^G(θ) ≅ Ind_B^G(χ|_B · θ)`, its `GL₂(F)`
   Weyl-conjugacy characterization `χ₂ = ηχ₁` (without any unitarity restriction on `χ₁`), and
   preservation of `N`-restrictions on all `G`-subquotients.
3. Explicit witness answering Question 1 affirmatively: `[GL₂(𝔽₃), GL₂(𝔽₃)] = SL₂(𝔽₃)`, and over
   any characteristic-0 field `K` containing `s` with `s² = -3`, the parabolic induction from
   strictly non-unitary data `((1 ⊠ η) ⊠ 2^(·))` on `GL₂(𝔽₃) × ℤ` is irreducible yet splits on
   the derived subgroup `SL₂(𝔽₃) × {0}` into two nonzero, irreducible, pairwise non-isomorphic
   subrepresentations. -/
theorem main :
    -- Part 1a: Self-twist by a nontrivial quadratic character trivial on N splits V = V₊ ⊕ V₋ on N
    (∀ {G K V : Type*} [Group G] [Field K] [AddCommGroup V]
      {smul : K → V → V} (_hvs : IsVectorSpace smul)
      {ρ : G → V → V} (_hrep : IsGroupRep smul ρ)
      {N : G → Prop} (_hN : IsNormalSubgroup N)
      {χ : G → K} (_hχ : IsChar χ)
      (_h2 : (2 : K) ≠ 0)
      (_hquad : ∀ g, χ g * χ g = 1)
      (_htriv : ∀ n, N n → χ n = 1)
      {g₀ : G} (_hg₀ : χ g₀ = -1)
      {T : V → V} (_hTlin : IsLinear smul smul T)
      (_hTinv : ∀ v, T (T v) = v)
      (_hTint : ∀ g v, T (ρ g v) = smul (χ g) (ρ g (T v)))
      (_hne : ∃ v : V, v ≠ 0),
      let Vp : V → Prop := fun v => T v = v
      let Vm : V → Prop := fun v => T v = -v
      IsSubrep smul ρ N Vp ∧
      IsSubrep smul ρ N Vm ∧
      (∃ v, Vp v ∧ v ≠ 0) ∧
      (∃ v, Vm v ∧ v ≠ 0) ∧
      (∀ v, Vp v → Vm (ρ g₀ v)) ∧
      (∀ v, Vm v → Vp (ρ g₀ v)) ∧
      (∀ v, ∃ vp vm, Vp vp ∧ Vm vm ∧ v = vp + vm ∧
        ∀ wp wm, Vp wp → Vm wm → v = wp + wm → wp = vp ∧ wm = vm)) ∧
    -- Part 1b: Converse — a χ-swapped decomposition V = V₁ ⊕ V₂ yields a self-twisting involution T
    (∀ {G K V : Type*} [Group G] [Field K] [AddCommGroup V]
      {smul : K → V → V} (_hvs : IsVectorSpace smul)
      {ρ : G → V → V} (_hrep : IsGroupRep smul ρ)
      {N : G → Prop} (_hN : IsNormalSubgroup N)
      {χ : G → K} (_hχ : IsChar χ)
      (_hquad : ∀ g, χ g = 1 ∨ χ g = -1)
      (_htriv : ∀ n, N n → χ n = 1)
      {V₁ V₂ : V → Prop}
      (_hV₁ : IsSubrep smul ρ N V₁)
      (_hV₂ : IsSubrep smul ρ N V₂)
      (_hswap : ∀ g, (χ g = 1 → (∀ v, V₁ v → V₁ (ρ g v)) ∧ (∀ v, V₂ v → V₂ (ρ g v))) ∧
        (χ g = -1 → (∀ v, V₁ v → V₂ (ρ g v)) ∧ (∀ v, V₂ v → V₁ (ρ g v))))
      (_hdecomp : ∀ v, ∃ v₁ v₂, V₁ v₁ ∧ V₂ v₂ ∧ v = v₁ + v₂ ∧
        ∀ w₁ w₂, V₁ w₁ → V₂ w₂ → v = w₁ + w₂ → w₁ = v₁ ∧ w₂ = v₂),
      ∃ T : V → V, IsLinear smul smul T ∧
        (∀ v, T (T v) = v) ∧
        (∀ v, V₁ v → T v = v) ∧
        (∀ v, V₂ v → T v = -v) ∧
        (∀ g v, T (ρ g v) = smul (χ g) (ρ g (T v)))) ∧
    -- Part 1c: Twisting by a character trivial on N preserves G-irreducibility and N-restriction
    (∀ {G K V : Type*} [Group G] [Field K] [AddCommGroup V]
      {smul : K → V → V} (_hvs : IsVectorSpace smul)
      {ρ : G → V → V} (_hrep : IsGroupRep smul ρ)
      {N : G → Prop} {μ : G → K} (_hμ : IsChar μ) (_htriv : ∀ n, N n → μ n = 1),
      IsGroupRep smul (twistRep smul μ ρ) ∧
      (∀ n v, N n → twistRep smul μ ρ n v = ρ n v) ∧
      (∀ U, IsIrredOn smul ρ (fun _ => True) U ↔
        IsIrredOn smul (twistRep smul μ ρ) (fun _ => True) U)) ∧
    -- Part 2a: Exact parabolic induction twisting identity χ ⊗ Ind_B^G(θ) ≅ Ind_B^G(χ|_B · θ)
    (∀ {G K : Type*} [Group G] [Field K]
      (B : G → Prop) (θ χ : G → K) (_hχ : IsChar χ),
      let M : (G → K) → (G → K) := fun f x => χ x * f x
      let Minv : (G → K) → (G → K) := fun f x => (χ x)⁻¹ * f x
      (∀ f, IsParabolicInd B θ f → IsParabolicInd B (fun b => χ b * θ b) (M f)) ∧
      (∀ f, IsParabolicInd B (fun b => χ b * θ b) f → IsParabolicInd B θ (Minv f)) ∧
      (∀ f, Minv (M f) = f) ∧
      (∀ f, M (Minv f) = f) ∧
      (∀ g f, M (twistRep (fun (c : K) h x => c * h x) χ rightReg g f) = rightReg g (M f))) ∧
    -- Part 2b: GL₂(F) twisting identity and Weyl-conjugacy criterion χ₂ = ηχ₁
    (∀ {F K : Type*} [Field F] [Field K]
      (χ₁ χ₂ η : F → K)
      (_hηmul : ∀ a b, a ≠ 0 → b ≠ 0 → η (a * b) = η a * η b)
      (_hηsq : ∀ a, a ≠ 0 → η a * η a = 1),
      let M : ((F × F × F × F) → K) → ((F × F × F × F) → K) := fun f x => η (mat2Det x) * f x
      (∀ f, IsGL2Ind χ₁ χ₂ f →
        IsGL2Ind (fun a => η a * χ₁ a) (fun d => η d * χ₂ d) (M f)) ∧
      (∀ g f x, IsGL2 x → IsGL2 g →
        M (fun y => η (mat2Det g) * gl2RightReg g f y) x = gl2RightReg g (M f) x) ∧
      ((∀ a, a ≠ 0 → η a * χ₁ a = χ₂ a ∧ η a * χ₂ a = χ₁ a) ↔
        (∀ a, a ≠ 0 → χ₂ a = η a * χ₁ a))) ∧
    -- Part 2c: Subquotients of Ind_B^G(θ) twist to subquotients of Ind_B^G(χ|_B · θ) with same N-action
    (∀ {G K : Type*} [Group G] [Field K]
      (B N : G → Prop) (θ χ : G → K) (_hχ : IsChar χ) (_htriv : ∀ n, N n → χ n = 1)
      (U W : (G → K) → Prop)
      (_hU : IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True) U)
      (_hW : IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True) W)
      (_hWU : ∀ f, W f → U f)
      (_hUind : ∀ f, U f → IsParabolicInd B θ f),
      let M : (G → K) → (G → K) := fun f x => χ x * f x
      let U' : (G → K) → Prop := fun h => ∃ f, U f ∧ M f = h
      let W' : (G → K) → Prop := fun h => ∃ f, W f ∧ M f = h
      IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True) U' ∧
      IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True) W' ∧
      (∀ h, W' h → U' h) ∧
      (∀ h, U' h → IsParabolicInd B (fun b => χ b * θ b) h) ∧
      (∀ n f, N n → M (rightReg n f) = rightReg n (M f))) ∧
    -- Part 3a: Derived subgroup [GL₂(𝔽₃), GL₂(𝔽₃)] equals SL₂(𝔽₃)
    ((∀ x y, IsGL2F3 x → IsGL2F3 y → IsSL2F3 (f3Comm x y)) ∧
     (∀ g, IsSL2F3 g → ∃ cs : List ((Fin 3 × Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3 × Fin 3)),
       (∀ p ∈ cs, IsGL2F3 p.1 ∧ IsGL2F3 p.2) ∧
       f3MatProd (cs.map (fun p => f3Comm p.1 p.2)) = g)) ∧
    -- Part 3b: Irreducible non-unitary parabolic induction on GL₂(𝔽₃) × ℤ splitting on SL₂(𝔽₃) × {0}
    (∀ {K : Type*} [Field K]
      (_hchar0 : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0)
      {s : K} (_hs : s * s = -3),
      -- Non-unitarity of the inducing character zpow2
      (zpow2 (K := K) 1 = 2 ∧ ∀ n : ℕ, n ≠ 0 → zpow2 (K := K) n ≠ 1 ∧ zpow2 (K := K) n ≠ -1) ∧
      -- Irreducibility of IsWitnessInd K under GL₂(𝔽₃) × ℤ
      IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsGL2F3 g.1) (IsWitnessInd K) ∧
      -- Direct-sum decomposition on G' = SL₂(𝔽₃) × {0} into two inequivalent irreducible subreps
      ∃ Vp Vm : ((Fin 3 × Fin 3 × Fin 3 × Fin 3) × ℤ → K) → Prop,
        IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) Vp ∧
        IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) Vm ∧
        (∀ f, Vp f → IsWitnessInd K f) ∧
        (∀ f, Vm f → IsWitnessInd K f) ∧
        (∀ f, IsWitnessInd K f → ∃ fp fm, Vp fp ∧ Vm fm ∧ f = fp + fm ∧
          ∀ gp gm, Vp gp → Vm gm → f = gp + gm → gp = fp ∧ gm = fm) ∧
        (¬ ∃ Φ : ((Fin 3 × Fin 3 × Fin 3 × Fin 3) × ℤ → K) →
              ((Fin 3 × Fin 3 × Fin 3 × Fin 3) × ℤ → K),
          (∀ f₁ f₂, Vp f₁ → Vp f₂ → Φ (f₁ + f₂) = Φ f₁ + Φ f₂) ∧
          (∀ c f, Vp f → Φ (fun x => c * f x) = fun x => c * Φ f x) ∧
          (∀ f, Vp f → Vm (Φ f)) ∧
          (∀ f, Vp f → Φ f = 0 → f = 0) ∧
          (∀ g f, IsSL2F3 g.1 → g.2 = 0 → Vp f →
            Φ (witnessAct g f) = witnessAct g (Φ f)))) := by
  sorry

end OMA.S_mo_294202
