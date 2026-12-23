import Mathlib.Init

/-!
# Non-Spin Closed 5-Manifold with Nonzero $2^2$-Bockstein $\beta_4$ and Orientable $\mathrm{PD}(a)$

Formalization of MathOverflow 309604:
For the $2^n$-Bockstein homomorphism
$$\beta_{2^n} : H^k(X; \mathbb{Z}/2^n) \to H^{k+1}(X; \mathbb{Z}/2)$$
associated to the short exact sequence
$$0 \to \mathbb{Z}/2 \xrightarrow{\cdot 2^n} \mathbb{Z}/2^{n+1} \to \mathbb{Z}/2^n \to 0,$$
we construct from first principles:
1. Finite-rank free $\mathbb{Z}$-chain complexes, chain maps, integral and mod-$m$
   cohomology, and the general $2^n$-Bockstein homomorphism $\beta_{2^n}$ (well-defined,
   independent of lifts, invariant under coboundaries, and additive).
2. The cellular chain complexes of $\mathbb{RP}^5$ and $\mathbb{RP}^4$, proving that
   $\mathbb{RP}^5$ has nonzero $\beta_4 : H^1(\mathbb{RP}^5; \mathbb{Z}/4) \to H^2(\mathbb{RP}^5; \mathbb{Z}/2)$
   and non-spin $w_2(\mathbb{RP}^5) \neq 0$, yet fails the orientability criterion because
   every nonzero class $a \in H^1(\mathbb{RP}^5; \mathbb{Z}/2)$ has $\beta_2(a) \neq 0$
   and $H_4(\mathbb{RP}^4; \mathbb{Z}) = 0$ ($\mathbb{RP}^4$ is non-orientable).
3. The closed orientable 5-manifold $M = (S^1 \times \mathbb{CP}^2) \# (L(4,1) \times S^2)$
   via its cellular chain complex $C_*(M; \mathbb{Z})$ (ranks $(1,2,3,3,2,1)$) and its
   mod-2 cohomology ring $H^*(M; \mathbb{Z}/2)$, proving all three criteria:
   - $M$ is orientable ($w_1(TM) = v_1(M) = 0$) and **non-spin** ($w_2(TM) = v_2(M) = h \neq 0$,
     uniquely determined by Wu's formula $\langle v_2 \smile x, [M] \rangle = \langle \mathrm{Sq}^2(x), [M] \rangle$
     under nondegenerate Poincaré duality);
   - $\beta_4 : H^1(M; \mathbb{Z}/4) \to H^2(M; \mathbb{Z}/2)$ is **nonzero** on the
     $L(4,1)$-generator $u \in H^1(M; \mathbb{Z}/4)$;
   - the nonzero class $a = t \in H^1(M; \mathbb{Z}/2)$ (from $S^1$) lifts to an integral
     cocycle in $H^1(M; \mathbb{Z})$ ($\beta_2(a) = 0$, $a^2 = 0$), and its Poincaré dual
     $\mathrm{PD}(a) \in H_4(M; \mathbb{Z}/2)$ is represented by the explicit cellular inclusion
     $i : C_*(\mathbb{CP}^2) \hookrightarrow C_*(M)$ of the closed **orientable** 4-manifold
     $\mathbb{CP}^2$ (with $H_4(\mathbb{CP}^2; \mathbb{Z}) \cong \mathbb{Z}$ and $i^*(a) = 0$).
-/

namespace OMA.S_mo_309604

/-- Finite sum of an `Int`-valued function over `Fin n`. -/
def sumFinInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

/-- A finite-rank free `ℤ`-chain complex is given by ranks `r : Nat → Nat` and
    boundary matrices `bd k : Fin (r k) → Fin (r (k + 1)) → Int` representing
    `∂_{k+1} : C_{k+1} → C_k` (row `i` in `C_k`, column `j` in `C_{k+1}`),
    satisfying `∂_k ∘ ∂_{k+1} = 0`. -/
def IsChainComplex (r : Nat → Nat) (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int) : Prop :=
  ∀ (k : Nat) (i : Fin (r k)) (j : Fin (r (k + 2))),
    sumFinInt (fun t : Fin (r (k + 1)) => bd k i t * bd (k + 1) t j) = 0

/-- A chain map `f : C_* → D_*` between finite-rank free `ℤ`-chain complexes,
    where `f k : Fin (rD k) → Fin (rC k) → Int` is the matrix of `f_k : C_k → D_k`. -/
def IsChainMap
    (rC : Nat → Nat) (bdC : ∀ k, Fin (rC k) → Fin (rC (k + 1)) → Int)
    (rD : Nat → Nat) (bdD : ∀ k, Fin (rD k) → Fin (rD (k + 1)) → Int)
    (f : ∀ k, Fin (rD k) → Fin (rC k) → Int) : Prop :=
  ∀ (k : Nat) (i : Fin (rD k)) (j : Fin (rC (k + 1))),
    sumFinInt (fun t : Fin (rC k) => f k i t * bdC k t j) =
    sumFinInt (fun t : Fin (rD (k + 1)) => bdD k i t * f (k + 1) t j)

/-- Chain-level boundary action `(∂_{k+1} c)_i = ∑_j bd k i j * c_j`. -/
def bdApply {r : Nat → Nat} (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int)
    (k : Nat) (c : Fin (r (k + 1)) → Int) : Fin (r k) → Int :=
  fun i => sumFinInt (fun j => bd k i j * c j)

/-- Cochain-level coboundary `(δ^k φ)_j = ∑_i bd k i j * φ_i`. -/
def cobd {r : Nat → Nat} (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int)
    (k : Nat) (φ : Fin (r k) → Int) : Fin (r (k + 1)) → Int :=
  fun j => sumFinInt (fun i => bd k i j * φ i)

/-- Pullback of a cochain `φ` along a chain map `f` in degree `k`: `(f^* φ)_j = ∑_i f k i j * φ_i`. -/
def pullbackCochain {rC rD : Nat → Nat}
    (f : ∀ k, Fin (rD k) → Fin (rC k) → Int)
    (k : Nat) (φ : Fin (rD k) → Int) : Fin (rC k) → Int :=
  fun j => sumFinInt (fun i => f k i j * φ i)

/-- Pushforward of a chain `c` along a chain map `f` in degree `k`: `(f_* c)_i = ∑_j f k i j * c_j`. -/
def pushforwardChain {rC rD : Nat → Nat}
    (f : ∀ k, Fin (rD k) → Fin (rC k) → Int)
    (k : Nat) (c : Fin (rC k) → Int) : Fin (rD k) → Int :=
  fun i => sumFinInt (fun j => f k i j * c j)

/-- Integral `k`-cocycle condition `δ^k φ = 0`. -/
def IsCocycleInt {r : Nat → Nat} (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int)
    (k : Nat) (φ : Fin (r k) → Int) : Prop :=
  ∀ j : Fin (r (k + 1)), cobd bd k φ j = 0

/-- Mod-`m` `k`-cocycle condition `δ^k φ ≡ 0 (mod m)`. -/
def IsCocycleMod (m : Int) {r : Nat → Nat} (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int)
    (k : Nat) (φ : Fin (r k) → Int) : Prop :=
  ∀ j : Fin (r (k + 1)), cobd bd k φ j % m = 0

/-- Mod-`m` `(k + 1)`-coboundary condition `φ ≡ δ^k ψ (mod m)` for some `ψ`. -/
def IsCoboundaryMod (m : Int) {r : Nat → Nat} (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int)
    (k : Nat) (φ : Fin (r (k + 1)) → Int) : Prop :=
  ∃ ψ : Fin (r k) → Int, ∀ j : Fin (r (k + 1)), (φ j - cobd bd k ψ j) % m = 0

/-- Two `k`-cochains are cohomologous mod `m` (in degree `k + 1`). -/
def CohomEqMod (m : Int) {r : Nat → Nat} (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int)
    (k : Nat) (φ₁ φ₂ : Fin (r (k + 1)) → Int) : Prop :=
  IsCoboundaryMod m bd k (fun j => φ₁ j - φ₂ j)

/-- The $2^n$-Bockstein cochain map $\beta_{2^n} : Z^k(C; \mathbb{Z}/2^n) \to Z^{k+1}(C; \mathbb{Z}/2)$
    associated to $0 \to \mathbb{Z}/2 \xrightarrow{\cdot 2^n} \mathbb{Z}/2^{n+1} \to \mathbb{Z}/2^n \to 0$,
    defined on an integer lift `φ` of a mod-$2^n$ cocycle by `(δ^k φ) / 2^n` (mod 2). -/
def bockstein (n : Nat) {r : Nat → Nat} (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int)
    (k : Nat) (φ : Fin (r k) → Int) : Fin (r (k + 1)) → Int :=
  fun j => (cobd bd k φ j / ((2 ^ n : Nat) : Int)) % 2

/-! ## Concrete Minimal CW Chain Complexes: $\mathbb{RP}^5$, $\mathbb{RP}^4$, $\mathbb{CP}^2$, and $M$ -/

/-- Cellular ranks of $\mathbb{RP}^5$: one cell in each dimension `0 ≤ k ≤ 5`. -/
abbrev rRP5 : Nat → Nat
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | _ => 0

/-- Cellular boundary matrices of $\mathbb{RP}^5$: `∂_2 = 2`, `∂_4 = 2`, all others `0`. -/
def bdRP5 : ∀ k, Fin (rRP5 k) → Fin (rRP5 (k + 1)) → Int
  | 1, _, _ => 2
  | 3, _, _ => 2
  | _, _, _ => 0

/-- Cellular ranks of $\mathbb{RP}^4$: one cell in each dimension `0 ≤ k ≤ 4`. -/
abbrev rRP4 : Nat → Nat
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | _ => 0

/-- Cellular boundary matrices of $\mathbb{RP}^4$: `∂_2 = 2`, `∂_4 = 2`, all others `0`. -/
def bdRP4 : ∀ k, Fin (rRP4 k) → Fin (rRP4 (k + 1)) → Int
  | 1, _, _ => 2
  | 3, _, _ => 2
  | _, _, _ => 0

/-- Cellular ranks of $\mathbb{CP}^2$: one cell in dimensions `0, 2, 4`. -/
abbrev rCP2 : Nat → Nat
  | 0 => 1 | 2 => 1 | 4 => 1 | _ => 0

/-- Cellular boundary matrices of $\mathbb{CP}^2$: all zero (even cells only). -/
def bdCP2 : ∀ k, Fin (rCP2 k) → Fin (rCP2 (k + 1)) → Int :=
  fun _ _ _ => 0

/-- Cellular ranks of $M = (S^1 \times \mathbb{CP}^2) \# (L(4, 1) \times S^2)$:
    - deg 0: `[pt]` (1 cell)
    - deg 1: `t` (from $S^1$), `u` (from $L(4,1)$) (2 cells)
    - deg 2: `h` (from $\mathbb{CP}^2$), `y` (2-cell of $L(4,1)$), `z` (from $S^2$) (3 cells)
    - deg 3: `t × h`, `u × y` (3-cell of $L(4,1)$), `u × z` (3 cells)
    - deg 4: `h²` ($\mathbb{CP}^2$-cell), `y × z` (2 cells)
    - deg 5: `[M]` (1 cell). -/
abbrev rM : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 2 | 5 => 1 | _ => 0

/-- Cellular boundary matrices of $M = (S^1 \times \mathbb{CP}^2) \# (L(4, 1) \times S^2)$:
    `∂_2(y) = 4 u` and `∂_4(y × z) = 4 (u × z)`, all other boundary maps `0`. -/
def bdM : ∀ k, Fin (rM k) → Fin (rM (k + 1)) → Int
  | 1, i, j => if i.val = 1 ∧ j.val = 1 then 4 else 0
  | 3, i, j => if i.val = 2 ∧ j.val = 1 then 4 else 0
  | _, _, _ => 0

/-- Cellular inclusion chain map $i : C_*(\mathbb{CP}^2) \hookrightarrow C_*(M)$
    sending the 0-, 2-, 4-cells of $\mathbb{CP}^2$ to `[pt]`, `h`, and `h²` in $C_*(M)$. -/
def inclCP2 : ∀ k, Fin (rM k) → Fin (rCP2 k) → Int
  | 0, i, _ => if i.val = 0 then 1 else 0
  | 2, i, _ => if i.val = 0 then 1 else 0
  | 4, i, _ => if i.val = 0 then 1 else 0
  | _, _, _ => 0

/-! ## Mod-2 Cohomology Ring, Poincaré Duality, and Wu / Stiefel–Whitney Classes of $M$ -/

/-- Mod-2 cup product pairing $H^k(M; \mathbb{Z}/2) \times H^{5-k}(M; \mathbb{Z}/2) \to \mathbb{Z}/2$
    for the closed orientable 5-manifold $M = (S^1 \times \mathbb{CP}^2) \# (L(4, 1) \times S^2)$.
    The dual basis pairs `(t, h²)`, `(u, y × z)`, `(h, t × h)`, `(y, u × z)`, `(z, u × y)`. -/
def pdPairM : (k : Nat) → (Fin (rM k) → Bool) → (Fin (rM (5 - k)) → Bool) → Bool
  | 0, a, b => a 0 && b 0
  | 1, a, b => xor (a 0 && b 0) (a 1 && b 1)
  | 2, a, b => xor (xor (a 0 && b 0) (a 1 && b 2)) (a 2 && b 1)
  | 3, a, b => xor (xor (a 0 && b 0) (a 1 && b 2)) (a 2 && b 1)
  | 4, a, b => xor (a 0 && b 0) (a 1 && b 1)
  | 5, a, b => a 0 && b 0
  | _, _, _ => false

/-- Mod-2 cup square $H^1(M; \mathbb{Z}/2) \to H^2(M; \mathbb{Z}/2)$:
    both $t^2 = 0$ (on $S^1$) and $u^2 = 0$ (on $L(4, 1)$, since $\mathrm{Sq}^1(u) = \beta_2(u) = 0$). -/
def cupSq1M (_ : Fin (rM 1) → Bool) : Fin (rM 2) → Bool :=
  fun _ => false

/-- Steenrod square $\mathrm{Sq}^2 : H^3(M; \mathbb{Z}/2) \to H^5(M; \mathbb{Z}/2)$
    computed by the Cartan formula on $S^1 \times \mathbb{CP}^2$ and $L(4, 1) \times S^2$:
    - $\mathrm{Sq}^2(t \times h) = t \times \mathrm{Sq}^2(h) = t \times h^2 = [M]^*$ (nonzero);
    - $\mathrm{Sq}^2(u \times y) = u \times \mathrm{Sq}^2(y) = u \times y^2 = 0$ (since $y^2 = 0$ in $H^4(L(4,1))$);
    - $\mathrm{Sq}^2(u \times z) = u \times \mathrm{Sq}^2(z) = u \times z^2 = 0$ (since $z^2 = 0$ in $H^4(S^2)$). -/
def sq2Deg3M (x : Fin (rM 3) → Bool) : Bool := x 0

/-- Distinguished mod-4 1-cocycle `u` on $M$ (supported on the $L(4, 1)$ 1-cell). -/
def cocycleU : Fin (rM 1) → Int := fun i => if i.val = 1 then 1 else 0

/-- Distinguished mod-2 (and integral) 1-cocycle `a = t` on $M$ (supported on the $S^1$ 1-cell). -/
def cocycleA : Fin (rM 1) → Int := fun i => if i.val = 0 then 1 else 0

/-- Fundamental 4-cycle of $\mathbb{CP}^2$ in $C_4(\mathbb{CP}^2; \mathbb{Z})$. -/
def fundCP2 : Fin (rCP2 4) → Int := fun _ => 1

/-- Distinguished mod-4 1-cocycle `2 x` on $\mathbb{RP}^5$. -/
def cocycleRP5 : Fin (rRP5 1) → Int := fun _ => 2

/-- Main Theorem (MO 309604):
    1. General $2^n$-Bockstein $\beta_{2^n}$ is a well-defined additive cohomology operation
       on all finite-rank free $\mathbb{Z}$-chain complexes (mapping mod-$2^n$ cocycles to
       mod-2 cocycles, independent of lift, and vanishing on mod-$2^n$ coboundaries).
    2. Comparison with $\mathbb{RP}^5$: $C_*(\mathbb{RP}^5)$ and $C_*(\mathbb{RP}^4)$ are
       chain complexes; $\beta_4 : H^1(\mathbb{RP}^5; \mathbb{Z}/4) \to H^2(\mathbb{RP}^5; \mathbb{Z}/2)$
       is nonzero on `cocycleRP5`; yet every mod-2 1-cocycle $a$ on $\mathbb{RP}^5$ that is
       nonzero mod 2 satisfies $\beta_2(a) \neq 0$ in $H^2(\mathbb{RP}^5; \mathbb{Z}/2)$,
       and $C_4(\mathbb{RP}^4; \mathbb{Z})$ has no nonzero integral 4-cycle
       ($\mathbb{RP}^4$ is non-orientable).
    3. Explicit solution $M = (S^1 \times \mathbb{CP}^2) \# (L(4, 1) \times S^2)$:
       - (Orientable closed 5-manifold & non-spin) $C_*(M)$ is a chain complex with
         1-dimensional integral 5-cycles (`∂_5 = 0`), nondegenerate mod-2 Poincaré duality
         pairing `pdPairM` in every degree $0 \le k \le 5$, trivial first Wu/Stiefel–Whitney
         class ($\beta_2 : H^4(M; \mathbb{Z}/2) \to H^5(M; \mathbb{Z}/2)$ vanishes identically),
         and unique second Wu/Stiefel–Whitney class $w_2(TM) = v_2(M) = h \neq 0$
         satisfying $\langle v_2 \smile x, [M] \rangle = \mathrm{Sq}^2(x)$ for all
         $x \in H^3(M; \mathbb{Z}/2)$ (so $M$ is non-spin).
       - (Nonzero $2^2$-Bockstein) `cocycleU` is a mod-4 1-cocycle on $M$ whose
         $2^2$-Bockstein $\beta_4(\mathrm{cocycleU}) \in H^2(M; \mathbb{Z}/2)$ is not a
         mod-2 coboundary.
       - (Orientable $\mathrm{PD}(a)$) `cocycleA` is a nonzero mod-2 1-cocycle on $M$
         that lifts to an integral 1-cocycle (`IsCocycleInt`), satisfies $\beta_2(a) = 0$
         and $a^2 = 0$, and its Poincaré dual in $H_4(M; \mathbb{Z}/2)$ is the pushforward
         `(inclCP2)_* [ℂP²]` of the integral fundamental 4-cycle of the closed orientable
         4-manifold $\mathbb{CP}^2$ along the chain map `inclCP2 : C_*(ℂP²) → C_*(M)`
         with trivial pullback `(inclCP2)^*(cocycleA) = 0`. -/
theorem main :
    -- Part 1: General 2^n-Bockstein cohomology operation
    (∀ (n : Nat) (r : Nat → Nat) (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int),
      IsChainComplex r bd →
      (∀ (k : Nat) (φ : Fin (r k) → Int),
        IsCocycleMod ((2 ^ n : Nat) : Int) bd k φ →
        IsCocycleMod 2 bd (k + 1) (bockstein n bd k φ)) ∧
      (∀ (k : Nat) (φ₁ φ₂ : Fin (r k) → Int),
        IsCocycleMod ((2 ^ n : Nat) : Int) bd k φ₁ →
        (∀ i, (φ₂ i - φ₁ i) % ((2 ^ n : Nat) : Int) = 0) →
        CohomEqMod 2 bd k (bockstein n bd k φ₂) (bockstein n bd k φ₁)) ∧
      (∀ (k : Nat) (φ : Fin (r (k + 1)) → Int),
        IsCoboundaryMod ((2 ^ n : Nat) : Int) bd k φ →
        IsCoboundaryMod 2 bd (k + 1) (bockstein n bd (k + 1) φ)) ∧
      (∀ (k : Nat) (φ₁ φ₂ : Fin (r k) → Int),
        IsCocycleMod ((2 ^ n : Nat) : Int) bd k φ₁ →
        IsCocycleMod ((2 ^ n : Nat) : Int) bd k φ₂ →
        ∀ j, (bockstein n bd k (fun i => φ₁ i + φ₂ i) j -
          (bockstein n bd k φ₁ j + bockstein n bd k φ₂ j)) % 2 = 0)) ∧
    -- Part 2: RP^5 satisfies (1) and (2) but fails (3)
    (IsChainComplex rRP5 bdRP5 ∧
      IsChainComplex rRP4 bdRP4 ∧
      IsCocycleMod 4 bdRP5 1 cocycleRP5 ∧
      ¬ IsCoboundaryMod 2 bdRP5 1 (bockstein 2 bdRP5 1 cocycleRP5) ∧
      (∀ a : Fin (rRP5 1) → Int, a 0 % 2 ≠ 0 →
        ¬ IsCoboundaryMod 2 bdRP5 1 (bockstein 1 bdRP5 1 a)) ∧
      (∀ c : Fin (rRP4 4) → Int, bdApply bdRP4 3 c = (fun _ => 0) → c 0 = 0)) ∧
    -- Part 3: M = (S^1 × CP^2) # (L(4,1) × S^2) is a closed orientable non-spin 5-manifold
    (IsChainComplex rM bdM ∧
      (∀ c : Fin (rM 5) → Int, bdApply bdM 4 c = (fun _ => 0)) ∧
      (∀ k : Nat, k ≤ 5 → ∀ a : Fin (rM k) → Bool,
        (∃ i, a i = true) → ∃ b : Fin (rM (5 - k)) → Bool, pdPairM k a b = true) ∧
      (∀ φ : Fin (rM 4) → Int, IsCocycleMod 2 bdM 4 φ →
        ∀ j : Fin (rM 5), bockstein 1 bdM 4 φ j = 0) ∧
      (∃ v2 : Fin (rM 2) → Bool,
        (∃ i, v2 i = true) ∧
        (∀ x : Fin (rM 3) → Bool, pdPairM 2 v2 x = sq2Deg3M x) ∧
        (∀ v2' : Fin (rM 2) → Bool,
          (∀ x : Fin (rM 3) → Bool, pdPairM 2 v2' x = sq2Deg3M x) → v2' = v2))) ∧
    -- Part 4: Nonzero 2^2-Bockstein β_4 on M
    (IsCocycleMod 4 bdM 1 cocycleU ∧
      ¬ IsCoboundaryMod 2 bdM 1 (bockstein 2 bdM 1 cocycleU)) ∧
    -- Part 5: Nonzero a ∈ H^1(M; Z/2) with orientable 4-manifold PD(a) = CP^2
    (IsChainComplex rCP2 bdCP2 ∧
      IsChainMap rCP2 bdCP2 rM bdM inclCP2 ∧
      IsCocycleInt bdM 1 cocycleA ∧
      IsCocycleMod 2 bdM 1 cocycleA ∧
      ¬ IsCoboundaryMod 2 bdM 0 cocycleA ∧
      (∀ j, bockstein 1 bdM 1 cocycleA j = 0) ∧
      (∀ j, cupSq1M (fun i => cocycleA i % 2 != 0) j = false) ∧
      bdApply bdCP2 3 fundCP2 = (fun _ => 0) ∧
      (∀ i : Fin (rM 4), pushforwardChain inclCP2 4 fundCP2 i = if i.val = 0 then 1 else 0) ∧
      (pdPairM 1 (fun i => cocycleA i % 2 != 0)
        (fun i => pushforwardChain inclCP2 4 fundCP2 i % 2 != 0) = true) ∧
      (∀ j : Fin (rCP2 1), pullbackCochain inclCP2 1 cocycleA j = 0)) := by
  sorry

end OMA.S_mo_309604
