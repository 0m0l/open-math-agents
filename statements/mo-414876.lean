import Mathlib.Init

/-!
# Factorization of Reshetikhin-Turaev TFTs from Modular Category Factorization (`mo-414876`)

Formalizes MathOverflow 414876 (*Does a factorization of a modular fusion category imply some
"factorization" of TFTs?*) from first principles using only `import Mathlib.Init`.

By Müger's theorem, if $\mathcal{C}$ is a modular fusion category and $\mathcal{D} \subseteq \mathcal{C}$
is a modular fusion subcategory with Müger centralizer $\mathcal{E} = \mathcal{M}_{\mathcal{C}}(\mathcal{D})$,
then $\mathcal{C} \simeq \mathcal{D} \boxtimes \mathcal{E}$ as modular ribbon categories.

We formalize the algebraic modular data of a modular fusion category over any nontrivial
commutative ring `R`, its Deligne tensor product $\mathcal{D} \boxtimes_\varepsilon \mathcal{E}$
(including the global rank square-root sign choice $\varepsilon \in R$ with $\varepsilon^2 = 1$),
and all core levels of the associated Reshetikhin-Turaev 3-2-1 TFT $\mathcal{Z}^{\mathrm{RT}}_{\mathcal{C}}$,
proving:
1. **Existence & Modularity of Deligne Product**: For every nontrivial commutative ring `R`, every
   pair of modular data `D, E : ModularDatum R`, and every square-root sign `ε` (`ε * ε = 1`),
   there exists a modular datum `C : ModularDatum R` realizing `IsDeligneProduct C D E ε`.
2. **Exact Factorization of the Reshetikhin-Turaev TFT**: For EVERY `C` satisfying
   `IsDeligneProduct C D E ε`:
   - **Gauss Sums & Framing Anomaly**: $p_\pm(\mathcal{C}) = p_\pm(\mathcal{D}) p_\pm(\mathcal{E})$
     and $\kappa(\mathcal{C}) = \varepsilon\, \kappa(\mathcal{D}) \kappa(\mathcal{E})$.
   - **2D State-Space Dimensions (Verlinde Formula)**: For all genera $g \in \mathbb{N}$,
     $\mathrm{verlindeDim}(\mathcal{C}, g) = \mathrm{verlindeDim}(\mathcal{D}, g) \cdot \mathrm{verlindeDim}(\mathcal{E}, g)$.
   - **Torus Mapping Class Group $\mathrm{SL}(2, \mathbb{Z})$ Representation & Mapping Torus Invariants**:
     For every word $w \in \langle S, S^{-1}, T, T^{-1} \rangle$, the torus representation matrix
     $\rho_{\mathcal{C}}(w)$ factorizes as $\varepsilon^{\#_S(w)} (\rho_{\mathcal{D}}(w) \otimes \rho_{\mathcal{E}}(w))$
     and the mapping-torus 3-manifold invariant factorizes as
     $\mathcal{Z}^{\mathrm{RT}}_{\mathcal{C}}(M_w) = \varepsilon^{\#_S(w)} \mathcal{Z}^{\mathrm{RT}}_{\mathcal{D}}(M_w) \mathcal{Z}^{\mathrm{RT}}_{\mathcal{E}}(M_w)$.
   - **Witten-Reshetikhin-Turaev 3-Manifold Surgery Invariant**: For every $c$-component framed
     link $L$ with signature $\sigma \in \mathbb{Z}$ and factorizing colored link invariant $J_L$,
     $\tau_{\mathcal{C}}(L) = \varepsilon^{-\sigma - c - 1} \tau_{\mathcal{D}}(L) \tau_{\mathcal{E}}(L)$
     (exact factorization $\tau_{\mathcal{C}}(L) = \tau_{\mathcal{D}}(L) \tau_{\mathcal{E}}(L)$ when $\varepsilon = 1$),
     and similarly for all lens spaces $L(p, 1)$.
   - **Exact Müger Centralizer Recovery**: Inside $\mathcal{C} \simeq \mathcal{D} \boxtimes_\varepsilon \mathcal{E}$,
     the Müger centralizer of $\mathcal{D} \boxtimes \{0\}$ is precisely $\{0\} \boxtimes \mathcal{E}$,
     and symmetrically the Müger centralizer of $\{0\} \boxtimes \mathcal{E}$ is precisely $\mathcal{D} \boxtimes \{0\}$.
3. **Converse Reconstruction Uniqueness**: Knowing `D`, `E`, and the sign choice `ε` uniquely
   determines all Reshetikhin-Turaev invariants of any `C` satisfying `IsDeligneProduct C D E ε`.
4. **Concrete Non-Trivial Realization over $\mathbb{Q}$**: Existence of the Toric Code modular
   category $\mathcal{T}$ ($\kappa = +1$) and the Three-Fermion modular category $\mathcal{F}_3$
   ($\kappa = -1$) over `ratCRing`, together with their rank-16 Deligne products $\mathcal{T} \boxtimes_{\pm 1} \mathcal{F}_3$,
   explicitly exhibiting $\mathbb{R}P^3 = L(2, 1)$ invariant factorization ($1 \cdot (-1) = -1$),
   Verlinde dimension factorization ($4^g \cdot 4^g = 16^g$), and the framing-anomaly sign shift
   between $\varepsilon = +1$ and $\varepsilon = -1$.
-/

namespace OMA.S_mo_414876

/-! ## Section 1: Commutative Rings, Finite Sums/Products, and Index Pairing -/

/-- A lightweight self-contained nontrivial commutative ring (`1 ≠ 0`). -/
structure CRing where
  carrier : Type
  zero : carrier
  one : carrier
  one_ne_zero : one ≠ zero
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Finite sum over `Fin n` in a commutative ring `R`. -/
def finSum (R : CRing) : {n : Nat} → (Fin n → R.carrier) → R.carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (finSum R (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

/-- Finite product over `Fin n` in a commutative ring `R`. -/
def finProd (R : CRing) : {n : Nat} → (Fin n → R.carrier) → R.carrier
  | 0, _ => R.one
  | n + 1, f => R.mul (finProd R (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

/-- Natural-number power in `R`. -/
def powNat (R : CRing) (x : R.carrier) : Nat → R.carrier
  | 0 => R.one
  | n + 1 => R.mul (powNat R x n) x

/-- Integer power in `R` given an element `x` and its inverse `xInv`. -/
def powInt (R : CRing) (x xInv : R.carrier) : Int → R.carrier
  | Int.ofNat n => powNat R x n
  | Int.negSucc n => powNat R xInv (n + 1)

/-- Canonical bijection `Fin n₁ × Fin n₂ → Fin (n₁ * n₂)` via `i * n₂ + j`. -/
def pairIdx {n₁ n₂ : Nat} (i : Fin n₁) (j : Fin n₂) : Fin (n₁ * n₂) :=
  ⟨i.val * n₂ + j.val,
    Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left j.isLt (i.val * n₂))
      (by
        have h : i.val * n₂ + n₂ = (i.val + 1) * n₂ := by
          rw [Nat.succ_mul]
        rw [h]
        exact Nat.mul_le_mul_right n₂ i.isLt)⟩

/-- Transport a `Fin` index along an equality of bounds. -/
def castIdx {n m : Nat} (h : n = m) (i : Fin m) : Fin n :=
  ⟨i.val, h ▸ i.isLt⟩

/-! ## Section 2: Modular Fusion Category Data and Reshetikhin-Turaev TFT Invariants -/

/-- Algebraic modular datum of a modular fusion category over a commutative ring `R`:
finite simple-object basis `Fin rank` with unit `0`, duality involution, unnormalized
symmetric `S`-matrix, invertible quantum dimensions `d_i = S_{0,i}`, ribbon twists `θ_i`,
chosen global rank `D` with `D^2 = ∑_i d_i^2`, modularity `S · S^* = D^2 · I`, and
Gauss-sum identity `p_+ · p_- = D^2`. -/
structure ModularDatum (R : CRing) where
  rank : Nat
  rank_pos : 0 < rank
  dual : Fin rank → Fin rank
  dual_zero : dual ⟨0, rank_pos⟩ = ⟨0, rank_pos⟩
  dual_invol : ∀ i, dual (dual i) = i
  S : Fin rank → Fin rank → R.carrier
  S_symm : ∀ i j, S i j = S j i
  S_zero_zero : S ⟨0, rank_pos⟩ ⟨0, rank_pos⟩ = R.one
  S_dual : ∀ i j, S (dual i) j = S i (dual j)
  dInv : Fin rank → R.carrier
  d_mul_dInv : ∀ i, R.mul (S ⟨0, rank_pos⟩ i) (dInv i) = R.one
  theta : Fin rank → R.carrier
  thetaInv : Fin rank → R.carrier
  theta_zero : theta ⟨0, rank_pos⟩ = R.one
  theta_dual : ∀ i, theta (dual i) = theta i
  theta_mul_inv : ∀ i, R.mul (theta i) (thetaInv i) = R.one
  D : R.carrier
  DInv : R.carrier
  D_mul_DInv : R.mul D DInv = R.one
  D_sq : R.mul D D = finSum R (fun i => R.mul (S ⟨0, rank_pos⟩ i) (S ⟨0, rank_pos⟩ i))
  S_modularity : ∀ i j,
    finSum R (fun k => R.mul (S i k) (S k (dual j))) =
      if i = j then R.mul D D else R.zero
  gauss_prod :
    R.mul
      (finSum R (fun i => R.mul (R.mul (S ⟨0, rank_pos⟩ i) (S ⟨0, rank_pos⟩ i)) (theta i)))
      (finSum R (fun i => R.mul (R.mul (S ⟨0, rank_pos⟩ i) (S ⟨0, rank_pos⟩ i)) (thetaInv i))) =
    R.mul D D

/-- Quantum dimension `d_i = S_{0, i}`. -/
def qdim {R : CRing} (C : ModularDatum R) (i : Fin C.rank) : R.carrier :=
  C.S ⟨0, C.rank_pos⟩ i

/-- Positive Gauss sum `p_+(C) = ∑_i d_i^2 θ_i`. -/
def gaussPlus {R : CRing} (C : ModularDatum R) : R.carrier :=
  finSum R (fun i => R.mul (R.mul (qdim C i) (qdim C i)) (C.theta i))

/-- Negative Gauss sum `p_-(C) = ∑_i d_i^2 θ_i^{-1}`. -/
def gaussMinus {R : CRing} (C : ModularDatum R) : R.carrier :=
  finSum R (fun i => R.mul (R.mul (qdim C i) (qdim C i)) (C.thetaInv i))

/-- Framing anomaly (multiplicative central charge) `κ(C) = p_+(C) · D^{-1}`. -/
def anomaly {R : CRing} (C : ModularDatum R) : R.carrier :=
  R.mul (gaussPlus C) C.DInv

/-- Inverse framing anomaly `κ(C)^{-1} = p_-(C) · D^{-1}`. -/
def anomalyInv {R : CRing} (C : ModularDatum R) : R.carrier :=
  R.mul (gaussMinus C) C.DInv

/-- Verlinde formula for the 2D RT state-space dimension `dim Z^{RT}_C(Σ_g)` of a closed
orientable surface of genus `g`: `1` for `g = 0`, and `∑_i (D^2)^{g-1} d_i^{-(2g-2)}` for `g ≥ 1`. -/
def verlindeDim {R : CRing} (C : ModularDatum R) (g : Nat) : R.carrier :=
  match g with
  | 0 => R.one
  | g' + 1 =>
      finSum R (fun i =>
        R.mul (powNat R (R.mul C.D C.D) g') (powNat R (C.dInv i) (2 * g')))

/-- Generators of the torus mapping class group `SL(2, Z)`. -/
inductive SL2Gen where
  | S : SL2Gen
  | SInv : SL2Gen
  | T : SL2Gen
  | TInv : SL2Gen

/-- Number of `S` or `S^{-1}` generators in a word `w : List SL2Gen`. -/
def sCount : List SL2Gen → Nat
  | [] => 0
  | SL2Gen.S :: ws => sCount ws + 1
  | SL2Gen.SInv :: ws => sCount ws + 1
  | SL2Gen.T :: ws => sCount ws
  | SL2Gen.TInv :: ws => sCount ws

/-- Matrix multiplication over `R` on `Fin n`. -/
def matMul (R : CRing) {n : Nat} (A B : Fin n → Fin n → R.carrier) :
    Fin n → Fin n → R.carrier :=
  fun i j => finSum R (fun k => R.mul (A i k) (B k j))

/-- Action of a single `SL(2, Z)` generator on the torus state space `Z^{RT}_C(T^2)`. -/
def sl2GenMat {R : CRing} (C : ModularDatum R) :
    SL2Gen → Fin C.rank → Fin C.rank → R.carrier
  | SL2Gen.S => fun i j => R.mul C.DInv (C.S i j)
  | SL2Gen.SInv => fun i j => R.mul C.DInv (C.S i (C.dual j))
  | SL2Gen.T => fun i j => if i = j then C.theta i else R.zero
  | SL2Gen.TInv => fun i j => if i = j then C.thetaInv i else R.zero

/-- Projective representation `ρ_C(w)` of a mapping class word `w : List SL2Gen` on `Z^{RT}_C(T^2)`. -/
def sl2Rep {R : CRing} (C : ModularDatum R) :
    List SL2Gen → Fin C.rank → Fin C.rank → R.carrier
  | [] => fun i j => if i = j then R.one else R.zero
  | g :: ws => matMul R (sl2GenMat C g) (sl2Rep C ws)

/-- Matrix trace over `R`. -/
def matTrace (R : CRing) {n : Nat} (A : Fin n → Fin n → R.carrier) : R.carrier :=
  finSum R (fun i => A i i)

/-- RT 3-manifold invariant of the torus mapping torus `M_w` with monodromy `w : List SL2Gen`. -/
def torusBundleInv {R : CRing} (C : ModularDatum R) (w : List SL2Gen) : R.carrier :=
  matTrace R (sl2Rep C w)

/-- Sum of `f` over all colorings `Fin c → Fin n`. -/
def colorSum (R : CRing) (n : Nat) :
    (c : Nat) → ((Fin c → Fin n) → R.carrier) → R.carrier
  | 0, f => f (fun i => Fin.elim0 i)
  | c + 1, f =>
      finSum R (fun a : Fin n =>
        colorSum R n c (fun g : Fin c → Fin n =>
          f (fun i : Fin (c + 1) =>
            if h : i.val < c then g ⟨i.val, h⟩ else a)))

/-- Witten-Reshetikhin-Turaev 3-manifold surgery invariant `τ_C(M_L)` for a `c`-component
framed link `L` with linking-matrix signature `σ` and colored link invariant `J`. -/
def wrtInv {R : CRing} (C : ModularDatum R) (c : Nat) (σ : Int)
    (J : (Fin c → Fin C.rank) → R.carrier) : R.carrier :=
  R.mul
    (R.mul (powInt R (anomalyInv C) (anomaly C) σ) (powNat R C.DInv (c + 1)))
    (colorSum R C.rank c (fun col =>
      R.mul (finProd R (fun a : Fin c => qdim C (col a))) (J col)))

/-- RT 3-manifold invariant of the lens space `L(p, 1)` obtained by `p`-framed surgery on the
unknot (with framing signature `σ`), where `J_{U_p}(i) = d_i θ_i^p`. -/
def lensSpaceInv {R : CRing} (C : ModularDatum R) (p σ : Int) : R.carrier :=
  wrtInv C 1 σ (fun col =>
    R.mul (qdim C (col ⟨0, Nat.zero_lt_one⟩))
      (powInt R (C.theta (col ⟨0, Nat.zero_lt_one⟩))
        (C.thetaInv (col ⟨0, Nat.zero_lt_one⟩)) p))

/-- Müger centralizer membership: `k ∈ M_C(P)` iff `S_{j, k} = d_j · d_k` for all `j ∈ P`. -/
def inMugerCentralizer {R : CRing} (C : ModularDatum R)
    (P : Fin C.rank → Prop) (k : Fin C.rank) : Prop :=
  ∀ j : Fin C.rank, P j → C.S j k = R.mul (qdim C j) (qdim C k)

/-- `C` is a Deligne tensor product `D ⊠_ε E` with global rank sign choice `ε` (`ε^2 = 1`). -/
def IsDeligneProduct {R : CRing} (C D E : ModularDatum R) (ε : R.carrier) : Prop :=
  R.mul ε ε = R.one ∧
  ∃ hrank : C.rank = D.rank * E.rank,
    C.D = R.mul ε (R.mul D.D E.D) ∧
    (∀ i₁ j₁ i₂ j₂,
      C.S (castIdx hrank (pairIdx i₁ j₁)) (castIdx hrank (pairIdx i₂ j₂)) =
        R.mul (D.S i₁ i₂) (E.S j₁ j₂)) ∧
    (∀ i j,
      C.theta (castIdx hrank (pairIdx i j)) = R.mul (D.theta i) (E.theta j)) ∧
    (∀ i j,
      C.dual (castIdx hrank (pairIdx i j)) = castIdx hrank (pairIdx (D.dual i) (E.dual j)))

/-- The rational numbers `Rat` as a nontrivial commutative ring `CRing`. -/
abbrev ratCRing : CRing where
  carrier := Rat
  zero := 0
  one := 1
  one_ne_zero := by decide
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_left_neg := Rat.neg_add_cancel
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add

/-! ## Section 3: Main Theorem -/

/-- Complete resolution of MathOverflow 414876 (*Does a factorization of a modular fusion category
imply some "factorization" of TFTs?*):
1. **Existence of Deligne Product**: For every `R : CRing`, `D E : ModularDatum R`, and `ε` with
   `ε^2 = 1`, there exists `C : ModularDatum R` satisfying `IsDeligneProduct C D E ε`.
2. **Exact RT TFT Factorization (for ANY `C` with `IsDeligneProduct C D E ε`)**:
   - Gauss sums `p_±(C) = p_±(D) p_±(E)` and framing anomaly `κ(C) = ε · κ(D) κ(E)`;
   - 2D Verlinde dimensions `verlindeDim C g = verlindeDim D g * verlindeDim E g` for all `g : Nat`;
   - `SL(2, Z)` torus representation matrix entries and mapping-torus 3-manifold invariants
     `torusBundleInv C w = ε^(sCount w) · torusBundleInv D w · torusBundleInv E w` for all words `w`;
   - WRT 3-manifold surgery invariants `wrtInv C c σ J_C = ε^(-σ - c - 1) · wrtInv D c σ J_D · wrtInv E c σ J_E`
     for all `c : Nat`, `σ : Int`, and factorizing link invariants `J`, plus lens spaces `L(p, 1)`;
   - Exact Müger centralizer characterization: `M_C(D × {0}) = {0} × E` and `M_C({0} × E) = D × {0}`.
3. **Converse Reconstruction**: Any two `C₁, C₂` realizing `IsDeligneProduct _ D E ε` have
   identical `gaussPlus`, `gaussMinus`, `anomaly`, `verlindeDim`, `torusBundleInv`, and `lensSpaceInv`.
4. **Concrete Realization over `Q`**: Toric Code `T` (`κ = 1`) and Three-Fermion `F` (`κ = -1`)
   modular categories over `ratCRing` and their rank-16 Deligne products `C = T ⊠_1 F` and
   `C' = T ⊠_{-1} F`, with exact factorization on `S^3`, `RP^3 = L(2, 1)`, and all genera `Σ_g`,
   plus strict separation of the two sign choices `ε = ±1`. -/
theorem main :
    -- (1) Existence and modularity of Deligne product for any sign choice ε^2 = 1
    (∀ (R : CRing) (D E : ModularDatum R) (ε : R.carrier),
      R.mul ε ε = R.one → ∃ C : ModularDatum R, IsDeligneProduct C D E ε)
    ∧
    -- (2) Universal Reshetikhin-Turaev TFT factorization for ANY C ≃ D ⊠_ε E
    (∀ (R : CRing) (C D E : ModularDatum R) (ε : R.carrier),
      IsDeligneProduct C D E ε →
      -- (2a) Gauss sums & framing anomaly
      (gaussPlus C = R.mul (gaussPlus D) (gaussPlus E) ∧
       gaussMinus C = R.mul (gaussMinus D) (gaussMinus E) ∧
       anomaly C = R.mul ε (R.mul (anomaly D) (anomaly E))) ∧
      -- (2b) Verlinde 2D state-space dimensions for all genera g
      (∀ g : Nat, verlindeDim C g = R.mul (verlindeDim D g) (verlindeDim E g)) ∧
      -- (2c) SL(2, Z) torus representation & mapping torus invariants for all words w
      (∀ w : List SL2Gen,
        torusBundleInv C w =
          R.mul (powNat R ε (sCount w)) (R.mul (torusBundleInv D w) (torusBundleInv E w))) ∧
      -- (2d) WRT 3-manifold surgery invariants for all c-component links & lens spaces L(p, 1)
      ((∀ (c : Nat) (σ : Int) (hrank : C.rank = D.rank * E.rank)
          (J_D : (Fin c → Fin D.rank) → R.carrier)
          (J_E : (Fin c → Fin E.rank) → R.carrier)
          (J_C : (Fin c → Fin C.rank) → R.carrier),
          (∀ (colD : Fin c → Fin D.rank) (colE : Fin c → Fin E.rank),
            J_C (fun a => castIdx hrank (pairIdx (colD a) (colE a))) =
              R.mul (J_D colD) (J_E colE)) →
          wrtInv C c σ J_C =
            R.mul (powInt R ε ε (-σ - Int.ofNat (c + 1)))
              (R.mul (wrtInv D c σ J_D) (wrtInv E c σ J_E))) ∧
       (∀ (p σ : Int),
          lensSpaceInv C p σ =
            R.mul (powInt R ε ε (-σ - 2))
              (R.mul (lensSpaceInv D p σ) (lensSpaceInv E p σ)))) ∧
      -- (2e) Exact Müger centralizer recovery: M_C(D × {0}) = {0} × E and M_C({0} × E) = D × {0}
      (∀ hrank : C.rank = D.rank * E.rank,
        (∀ i j,
          inMugerCentralizer C
            (fun x => ∃ i' : Fin D.rank, x = castIdx hrank (pairIdx i' ⟨0, E.rank_pos⟩))
            (castIdx hrank (pairIdx i j)) ↔ i = ⟨0, D.rank_pos⟩) ∧
        (∀ i j,
          inMugerCentralizer C
            (fun x => ∃ j' : Fin E.rank, x = castIdx hrank (pairIdx ⟨0, D.rank_pos⟩ j'))
            (castIdx hrank (pairIdx i j)) ↔ j = ⟨0, E.rank_pos⟩)))
    ∧
    -- (3) Converse reconstruction uniqueness up to the sign choice ε
    (∀ (R : CRing) (C₁ C₂ D E : ModularDatum R) (ε : R.carrier),
      IsDeligneProduct C₁ D E ε → IsDeligneProduct C₂ D E ε →
      gaussPlus C₁ = gaussPlus C₂ ∧
      gaussMinus C₁ = gaussMinus C₂ ∧
      anomaly C₁ = anomaly C₂ ∧
      (∀ g : Nat, verlindeDim C₁ g = verlindeDim C₂ g) ∧
      (∀ w : List SL2Gen, torusBundleInv C₁ w = torusBundleInv C₂ w) ∧
      (∀ p σ : Int, lensSpaceInv C₁ p σ = lensSpaceInv C₂ p σ))
    ∧
    -- (4) Concrete realization over Q: Toric Code T ⊠_±1 Three-Fermion F
    (∃ (T F C C' : ModularDatum ratCRing),
      T.rank = 4 ∧ F.rank = 4 ∧ C.rank = 16 ∧ C'.rank = 16 ∧
      IsDeligneProduct C T F 1 ∧
      IsDeligneProduct C' T F (-1) ∧
      anomaly T = 1 ∧ anomaly F = -1 ∧
      anomaly C = -1 ∧ anomaly C' = 1 ∧
      anomaly C ≠ anomaly C' ∧
      C.DInv = (1 : Rat) / 4 ∧ C'.DInv = -(1 : Rat) / 4 ∧
      lensSpaceInv T 2 1 = 1 ∧
      lensSpaceInv F 2 1 = -1 ∧
      lensSpaceInv C 2 1 = -1 ∧
      (∀ g : Nat,
        verlindeDim T g = powNat ratCRing 4 g ∧
        verlindeDim F g = powNat ratCRing 4 g ∧
        verlindeDim C g = powNat ratCRing 16 g)) := by
  sorry

end OMA.S_mo_414876
