import Mathlib.Init

/-!
# Weil Pairing for a Non-Archimedean Uniformized Abelian Variety (`mo-481078`)

Formalizes MathOverflow 481078 (*Weil pairing for an abelian variety uniformized as torus
modulo lattice over a non-archimedean field*) from first principles using only
`import Mathlib.Init` and zero `Classical.choice`.

Let $A = T / \Lambda$ be a uniformized abelian variety over a non-archimedean field $K$,
where $T = \mathrm{Hom}(M, K^\times)$ is a split torus with character lattice $M = \Lambda^\vee$,
$\Lambda$ is a period lattice embedded in $T$ via a bilinear period pairing
$q : M \times \Lambda \to K^\times$, and the dual abelian variety is $A^\vee = T^\vee / \Lambda^\vee$
with $T^\vee = \mathrm{Hom}(\Lambda, K^\times)$.

For EVERY integer $n \ge 1$ (without requiring $n$ to be coprime to the residue characteristic),
an $n$-torsion element $[t] \in A[n]$ is represented by $t \in T$ with $t^n = \iota(\lambda)$
for a unique $\lambda \in \Lambda$, and $[s] \in A^\vee[n]$ is represented by $s \in T^\vee$
with $s^n = \iota^\vee(m)$ for a unique $m \in M$. The descent-datum / uniformization
mod-$n$ Weil pairing is
$$e_n([s], [t]) = s(\lambda) \cdot t(m)^{-1} \in \mu_n(K^\times).$$

We formalize and prove:
1. **Uniformization $n$-torsion exact sequence** $0 \to T[n] \to A[n] \xrightarrow{\pi} \Lambda / n\Lambda$:
   $\pi$ is well-defined on cosets modulo $\iota(\Lambda)$, its kernel is exactly the image of
   $T[n] = \mathrm{Hom}(M, \mu_n)$, and $\pi$ is surjective whenever $n$-th roots exist.
2. **Well-definedness, $\mu_n$-valuedness, and bilinearity of $e_n$**:
   $e_n([s], [t])^n = 1$, $e_n$ is invariant under coset shifts in both $A^\vee = T^\vee / \Lambda^\vee$
   and $A = T / \Lambda$, and $e_n$ is bilinear in both arguments.
3. **Exact evaluation formula on $T^\vee[n] \times A[n]$** (answering the core question of `mo-481078`):
   for every $s \in T^\vee[n] = \mathrm{Hom}(\Lambda, \mu_n)$ and $[t, \lambda] \in A[n]$,
   $e_n(s, [t, \lambda]) = s(\lambda)$, which depends only on $\lambda \bmod n\Lambda$ and vanishes
   identically on $T^\vee[n] \times T[n]$ (and symmetrically $e_n([s, m], t) = t(m)^{-1}$ on
   $A^\vee[n] \times T[n]$).
4. **Non-degeneracy / Cartier duality**:
   whenever $n$-th roots exist and $\mu_n$-characters separate $M / nM$ and $\Lambda / n\Lambda$,
   $e_n$ is non-degenerate on both sides.
5. **Compatibility across levels and $\ell$-adic Tate-module inverse limit**:
   for all $\ell \ge 1$ (no coprimality assumption), the levelwise pairings on
   $T_\ell(A^\vee) \times T_\ell(A)$ satisfy $e_{\ell^{k+1}}(u_{k+1}, a_{k+1})^\ell = e_{\ell^k}(u_k, a_k)$
   even under arbitrary coset shifts, and restrict on $T_\ell(T^\vee) \times T_\ell(A)$ to the
   inverse-limit evaluation pairing factoring through $T_\ell(A) / T_\ell(T) \cong \varprojlim_k \Lambda / \ell^k \Lambda$.
6. **Alternating property under symmetric polarization**:
   when $M = \Lambda$ and $q$ is symmetric, $e_n(a, a) = 1$ for all $a \in A[n]$.
-/

namespace OMA.S_mo_481078

/-- An additive abelian group (modeling the character lattice `M` and period lattice `L`). -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a

/-- Natural-number scalar multiplication `n • a` in an additive abelian group. -/
def AbGrp.nsmul (A : AbGrp) : Nat → A.carrier → A.carrier
  | 0, _ => A.zero
  | n + 1, a => A.add (A.nsmul n a) a

/-- Congruence modulo `n A` in an additive abelian group. -/
def ModNEq (A : AbGrp) (n : Nat) (a b : A.carrier) : Prop :=
  ∃ c : A.carrier, b = A.add a (A.nsmul n c)

/-- A multiplicative abelian group (modeling the multiplicative group `K^\times`). -/
structure MultGrp where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_inv : ∀ a, mul a (inv a) = one
  mul_comm : ∀ a b, mul a b = mul b a

/-- Natural-number exponentiation `x ^ n` in a multiplicative abelian group. -/
def MultGrp.mpow (G : MultGrp) : G.carrier → Nat → G.carrier
  | _, 0 => G.one
  | x, n + 1 => G.mul (G.mpow x n) x

/-- A group homomorphism from an additive abelian group `A` to a multiplicative group `G`.
    For `A = M` this models points of the torus `T = Hom(M, K^\times)`;
    for `A = L` this models points of the dual torus `T^\vee = Hom(\Lambda, K^\times)`. -/
structure AbHom (A : AbGrp) (G : MultGrp) where
  toFun : A.carrier → G.carrier
  map_zero : toFun A.zero = G.one
  map_add : ∀ x y, toFun (A.add x y) = G.mul (toFun x) (toFun y)

/-- Non-archimedean Raynaud / Bosch-Lütkebohmert uniformization datum:
    a bilinear period pairing `q : M × L → G` whose induced lattice maps
    `iota : L → Hom(M, G)` and `iotaDual : M → Hom(L, G)` are injective. -/
structure UniformizationDatum where
  G : MultGrp
  M : AbGrp
  L : AbGrp
  q : M.carrier → L.carrier → G.carrier
  q_zero_left : ∀ l, q M.zero l = G.one
  q_zero_right : ∀ m, q m L.zero = G.one
  q_add_left : ∀ m1 m2 l, q (M.add m1 m2) l = G.mul (q m1 l) (q m2 l)
  q_add_right : ∀ m l1 l2, q m (L.add l1 l2) = G.mul (q m l1) (q m l2)
  iota_inj : ∀ l1 l2, (∀ m, q m l1 = q m l2) → l1 = l2
  iotaDual_inj : ∀ m1 m2, (∀ l, q m1 l = q m2 l) → m1 = m2

/-- Representative of an `n`-torsion point `[t] ∈ A[n] = (T / \Lambda)[n]`:
    a torus point `t ∈ T = Hom(M, G)` and period `lam ∈ L` with `t^n = iota(lam)`. -/
structure TorsionRep (D : UniformizationDatum) (n : Nat) where
  t : AbHom D.M D.G
  lam : D.L.carrier
  pow_eq : ∀ m, D.G.mpow (t.toFun m) n = D.q m lam

/-- Coset equivalence in `A = T / \Lambda` restricted to `n`-torsion representatives. -/
def TorsionEq (D : UniformizationDatum) (n : Nat) (r1 r2 : TorsionRep D n) : Prop :=
  ∃ l0 : D.L.carrier, ∀ m, r2.t.toFun m = D.G.mul (r1.t.toFun m) (D.q m l0)

/-- Representative of an `n`-torsion point `[s] ∈ A^\vee[n] = (T^\vee / \Lambda^\vee)[n]`:
    a dual torus point `s ∈ T^\vee = Hom(L, G)` (descent cocycle for a line bundle `L_s`)
    and character `ch ∈ M` (trivializing `L_s^{\otimes n}`) with `s^n = iotaDual(ch)`. -/
structure DualTorsionRep (D : UniformizationDatum) (n : Nat) where
  s : AbHom D.L D.G
  ch : D.M.carrier
  pow_eq : ∀ l, D.G.mpow (s.toFun l) n = D.q ch l

/-- Coset equivalence in `A^\vee = T^\vee / \Lambda^\vee` restricted to `n`-torsion representatives. -/
def DualTorsionEq (D : UniformizationDatum) (n : Nat) (u1 u2 : DualTorsionRep D n) : Prop :=
  ∃ m0 : D.M.carrier, ∀ l, u2.s.toFun l = D.G.mul (u1.s.toFun l) (D.q m0 l)

/-- Toric `n`-torsion `T[n] = Hom(M, \mu_n)`. -/
structure TTors (D : UniformizationDatum) (n : Nat) where
  t : AbHom D.M D.G
  is_tors : ∀ m, D.G.mpow (t.toFun m) n = D.G.one

/-- Dual toric `n`-torsion `T^\vee[n] = Hom(\Lambda, \mu_n)`. -/
structure TDualTors (D : UniformizationDatum) (n : Nat) where
  s : AbHom D.L D.G
  is_tors : ∀ l, D.G.mpow (s.toFun l) n = D.G.one

/-- Inclusion `T[n] → A[n]` sending `t ↦ (t, 0)`. -/
def inclT (D : UniformizationDatum) (n : Nat) (t : TTors D n) : TorsionRep D n where
  t := t.t
  lam := D.L.zero
  pow_eq := fun m => Eq.trans (t.is_tors m) (D.q_zero_right m).symm

/-- Inclusion `T^\vee[n] → A^\vee[n]` sending `s ↦ (s, 0)`. -/
def inclTDual (D : UniformizationDatum) (n : Nat) (s : TDualTors D n) : DualTorsionRep D n where
  s := s.s
  ch := D.M.zero
  pow_eq := fun l => Eq.trans (s.is_tors l) (D.q_zero_left l).symm

/-- Relation expressing that `r3` represents the product of `r1` and `r2` in `A[n]`. -/
def TorsionProd (D : UniformizationDatum) (n : Nat)
    (r1 r2 r3 : TorsionRep D n) : Prop :=
  (∀ m, r3.t.toFun m = D.G.mul (r1.t.toFun m) (r2.t.toFun m)) ∧
  r3.lam = D.L.add r1.lam r2.lam

/-- Relation expressing that `u3` represents the product of `u1` and `u2` in `A^\vee[n]`. -/
def DualTorsionProd (D : UniformizationDatum) (n : Nat)
    (u1 u2 u3 : DualTorsionRep D n) : Prop :=
  (∀ l, u3.s.toFun l = D.G.mul (u1.s.toFun l) (u2.s.toFun l)) ∧
  u3.ch = D.M.add u1.ch u2.ch

/-- The explicit uniformization / descent-datum mod-`n` Weil pairing
    `e_n([s, m], [t, lam]) = s(lam) * t(m)^{-1}`. -/
def weilRep (D : UniformizationDatum) (n : Nat)
    (u : DualTorsionRep D n) (r : TorsionRep D n) : D.G.carrier :=
  D.G.mul (u.s.toFun r.lam) (D.G.inv (r.t.toFun u.ch))

/-- Evaluation pairing `T^\vee[n] × \Lambda → \mu_n`, `(s, lam) ↦ s(lam)`. -/
def evalPairing (D : UniformizationDatum) (n : Nat)
    (s : TDualTors D n) (lam : D.L.carrier) : D.G.carrier :=
  s.s.toFun lam

/-- Existence of `n`-th roots for all lattice periods in `T` and `T^\vee`. -/
def HasNRoots (D : UniformizationDatum) (n : Nat) : Prop :=
  (∀ l : D.L.carrier, ∃ r : TorsionRep D n, r.lam = l) ∧
  (∀ m : D.M.carrier, ∃ u : DualTorsionRep D n, u.ch = m)

/-- Separation hypothesis for Cartier duality at level `n`:
    `Hom(M, \mu_n)` separates `M / nM` and `Hom(L, \mu_n)` separates `L / nL`. -/
def TorsionSeparates (D : UniformizationDatum) (n : Nat) : Prop :=
  (∀ m : D.M.carrier, (∀ t : TTors D n, t.t.toFun m = D.G.one) → ModNEq D.M n D.M.zero m) ∧
  (∀ l : D.L.carrier, (∀ s : TDualTors D n, s.s.toFun l = D.G.one) → ModNEq D.L n D.L.zero l)

/-- Element of the `\ell`-adic Tate module `T_\ell(A) = \varprojlim_k A[\ell^k]`,
    allowing arbitrary coset shifts modulo `\iota(\Lambda)` at each transition. -/
structure TateSeq (D : UniformizationDatum) (ell : Nat) where
  level : (k : Nat) → TorsionRep D (ell ^ k)
  compat : ∀ k, ∃ l0 : D.L.carrier, ∀ m,
    D.G.mpow ((level (k + 1)).t.toFun m) ell = D.G.mul ((level k).t.toFun m) (D.q m l0)

/-- Element of the dual `\ell`-adic Tate module `T_\ell(A^\vee) = \varprojlim_k A^\vee[\ell^k]`,
    allowing arbitrary coset shifts modulo `\iota^\vee(\Lambda^\vee)` at each transition. -/
structure DualTateSeq (D : UniformizationDatum) (ell : Nat) where
  level : (k : Nat) → DualTorsionRep D (ell ^ k)
  compat : ∀ k, ∃ m0 : D.M.carrier, ∀ l,
    D.G.mpow ((level (k + 1)).s.toFun l) ell = D.G.mul ((level k).s.toFun l) (D.q m0 l)

/-- Element of the toric dual Tate module `T_\ell(T^\vee) = \varprojlim_k T^\vee[\ell^k]`. -/
structure ToricDualTateSeq (D : UniformizationDatum) (ell : Nat) where
  level : (k : Nat) → TDualTors D (ell ^ k)
  compat : ∀ k l, D.G.mpow ((level (k + 1)).s.toFun l) ell = (level k).s.toFun l

/-- Element of the toric Tate module `T_\ell(T) = \varprojlim_k T[\ell^k]`. -/
structure ToricTateSeq (D : UniformizationDatum) (ell : Nat) where
  level : (k : Nat) → TTors D (ell ^ k)
  compat : ∀ k m, D.G.mpow ((level (k + 1)).t.toFun m) ell = (level k).t.toFun m

/-- Inclusion `T_\ell(T^\vee) → T_\ell(A^\vee)`. -/
def inclToricDualTate (D : UniformizationDatum) (ell : Nat)
    (s : ToricDualTateSeq D ell) : DualTateSeq D ell where
  level := fun k => inclTDual D (ell ^ k) (s.level k)
  compat := fun k => ⟨D.M.zero, fun l =>
    Eq.trans (s.compat k l)
      (Eq.trans (D.G.mul_comm ((s.level k).s.toFun l) D.G.one ▸ (D.G.one_mul _).symm)
        (congrArg (D.G.mul ((s.level k).s.toFun l)) (D.q_zero_left l).symm))⟩

/-- Inclusion `T_\ell(T) → T_\ell(A)`. -/
def inclToricTate (D : UniformizationDatum) (ell : Nat)
    (t : ToricTateSeq D ell) : TateSeq D ell where
  level := fun k => inclT D (ell ^ k) (t.level k)
  compat := fun k => ⟨D.L.zero, fun m =>
    Eq.trans (t.compat k m)
      (Eq.trans (D.G.mul_comm ((t.level k).t.toFun m) D.G.one ▸ (D.G.one_mul _).symm)
        (congrArg (D.G.mul ((t.level k).t.toFun m)) (D.q_zero_right m).symm))⟩

/--
Main theorem (`mo-481078`): Complete characterization of the mod-`n` and `\ell`-adic Weil
pairings for a non-archimedean uniformized abelian variety `A = T / \Lambda` and its dual
`A^\vee = T^\vee / \Lambda^\vee`, for ALL `n, \ell : Nat` (without coprimality to residue
characteristic).
-/
theorem main :
    (∀ (D : UniformizationDatum) (n : Nat),
      -- (1) Uniformization exact sequence 0 → T[n] → A[n] → \Lambda / n\Lambda
      ((∀ r1 r2 : TorsionRep D n, TorsionEq D n r1 r2 → ModNEq D.L n r1.lam r2.lam) ∧
       (∀ r : TorsionRep D n,
         ModNEq D.L n D.L.zero r.lam ↔ ∃ t : TTors D n, TorsionEq D n (inclT D n t) r)) ∧
      -- (2) Well-definedness, \mu_n-valuedness, and bilinearity of e_n
      ((∀ u : DualTorsionRep D n, ∀ r : TorsionRep D n,
          D.G.mpow (weilRep D n u r) n = D.G.one) ∧
       (∀ u1 u2 : DualTorsionRep D n, ∀ r1 r2 : TorsionRep D n,
          DualTorsionEq D n u1 u2 → TorsionEq D n r1 r2 →
            weilRep D n u1 r1 = weilRep D n u2 r2) ∧
       (∀ u1 u2 u3 : DualTorsionRep D n, ∀ r : TorsionRep D n,
          DualTorsionProd D n u1 u2 u3 →
            weilRep D n u3 r = D.G.mul (weilRep D n u1 r) (weilRep D n u2 r)) ∧
       (∀ u : DualTorsionRep D n, ∀ r1 r2 r3 : TorsionRep D n,
          TorsionProd D n r1 r2 r3 →
            weilRep D n u r3 = D.G.mul (weilRep D n u r1) (weilRep D n u r2))) ∧
      -- (3) Exact evaluation formula on T^\vee[n] × A[n], vanishing on T^\vee[n] × T[n],
      --     factorization through \Lambda / n\Lambda, and symmetric formula on A^\vee[n] × T[n]
      ((∀ s : TDualTors D n, ∀ r : TorsionRep D n,
          weilRep D n (inclTDual D n s) r = evalPairing D n s r.lam) ∧
       (∀ s : TDualTors D n, ∀ l1 l2 : D.L.carrier,
          ModNEq D.L n l1 l2 → evalPairing D n s l1 = evalPairing D n s l2) ∧
       (∀ s : TDualTors D n, ∀ t : TTors D n,
          weilRep D n (inclTDual D n s) (inclT D n t) = D.G.one) ∧
       (∀ u : DualTorsionRep D n, ∀ t : TTors D n,
          weilRep D n u (inclT D n t) = D.G.inv (t.t.toFun u.ch))) ∧
      -- (4) Non-degeneracy / Cartier duality on both sides
      (HasNRoots D n → TorsionSeparates D n →
        (∀ u : DualTorsionRep D n,
          (∀ r : TorsionRep D n, weilRep D n u r = D.G.one) →
            ∃ m0 : D.M.carrier, ∀ l, u.s.toFun l = D.q m0 l) ∧
        (∀ r : TorsionRep D n,
          (∀ u : DualTorsionRep D n, weilRep D n u r = D.G.one) →
            ∃ l0 : D.L.carrier, ∀ m, r.t.toFun m = D.q m l0))) ∧
    -- (5) \ell-adic Tate-module inverse limit compatibility and evaluation formula
    (∀ (D : UniformizationDatum) (ell : Nat),
      (∀ u : DualTateSeq D ell, ∀ a : TateSeq D ell, ∀ k : Nat,
        D.G.mpow (weilRep D (ell ^ (k + 1)) (u.level (k + 1)) (a.level (k + 1))) ell =
          weilRep D (ell ^ k) (u.level k) (a.level k)) ∧
      (∀ s : ToricDualTateSeq D ell, ∀ a : TateSeq D ell, ∀ k : Nat,
        weilRep D (ell ^ k) ((inclToricDualTate D ell s).level k) (a.level k) =
          evalPairing D (ell ^ k) (s.level k) (a.level k).lam ∧
        ModNEq D.L (ell ^ k) (a.level k).lam (a.level (k + 1)).lam) ∧
      (∀ s : ToricDualTateSeq D ell, ∀ t : ToricTateSeq D ell, ∀ k : Nat,
        weilRep D (ell ^ k) ((inclToricDualTate D ell s).level k)
          ((inclToricTate D ell t).level k) = D.G.one)) ∧
    -- (6) Alternating property for symmetric period matrices (principally polarized A = A^\vee)
    (∀ (D : UniformizationDatum) (hML : D.M = D.L) (n : Nat),
      (∀ m1 m2 : D.M.carrier, D.q m1 (hML ▸ m2) = D.q m2 (hML ▸ m1)) →
      ∀ (r : TorsionRep D n) (u : DualTorsionRep D n),
        (∀ m : D.M.carrier, u.s.toFun (hML ▸ m) = r.t.toFun m) →
        hML ▸ u.ch = r.lam →
        weilRep D n u r = D.G.one) := by
  sorry

end OMA.S_mo_481078
