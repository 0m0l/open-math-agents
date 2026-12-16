import Mathlib.Init

/-!
# The profinite topology on the Mordell-Weil group (`mo-356334`)

Formalization of the Tate-Serre theorem on the congruence topology vs. the profinite
topology on the Mordell-Weil group $A(k)$ of an abelian variety over a number field,
together with the resolution of the $G_k$ vs. $G_\ell$ Galois cohomology subtlety:

1. **Inflation-Restriction exactness**: for a normal subgroup $H \trianglelefteq G$
   acting trivially on a $G$-module $M$ with quotient $Q = G/H$, inflation
   $H^1(Q, M) \to H^1(G, M)$ is injective with image $\ker(\mathrm{res} : H^1(G, M) \to \mathrm{Hom}(H, M))$.
2. **Sah's Lemma**: if $z \in Z(G)$ acts on $M$ as multiplication by $\lambda \in \mathbb{Z}$,
   then $(\lambda - 1) \cdot H^1(G, M) = 0$; in particular, on an $\ell^N$-torsion module
   when $\lambda - 1 = \ell^c u$ with $\gcd(u, \ell) = 1$, $\ell^c \cdot H^1(G, M) = 0$.
3. **Why $H^1(G_k, V_\ell(A)) = 0$ forces $\mathrm{rank}\, A(k) = 0$**: if the $\ell$-adic
   completion $\widehat{M}_\ell = \varprojlim_N M/\ell^N M$ of a finitely generated abelian
   group $M \cong \mathbb{Z}^r \oplus T$ embeds into an $\ell$-power-torsion group (such as
   $H^1(G_k, T_\ell)$ under $H^1(G_k, V_\ell) = 0$), then $r = 0$.
4. **Tate-Serre $\ell$-primary congruence theorem**: for the monodromy quotient
   $G_\ell = G_k / H_\ell$, if $\varprojlim_N H^1(G_\ell, A[\ell^N])$ is $\ell$-power torsion
   (i.e. $H^1(G_\ell, V_\ell) = 0$) and a finite-index congruence subgroup $C_{\mathrm{tors}}$
   separates $M[\ell^\infty]$ from $0$, then the $\ell$-adic congruence defect kernel vanishes
   and every $\ell^m M$ contains $C_N \cap C_{\mathrm{tors}}$ for some $N \ge m$ (with explicit
   level $N = m + b + c$ whenever $\ell^c \cdot H^1(G_\ell, A[\ell^N]) = 0$ uniformly and
   $\ell^b d M \subseteq C_{\mathrm{tors}}$, $\gcd(d, \ell) = 1$).
5. **Global profinite vs. congruence topology**: if every prime-power subgroup $\ell^e M$
   contains a congruence subgroup from an intersection-closed family $\mathcal{C}$ of
   finite-index congruence subgroups, then every finite-index subgroup of $M$ contains
   some $C \in \mathcal{C}$ (and conversely every $C \in \mathcal{C}$ has finite index),
   so the two topologies coincide.
-/

namespace OMA.S_mo_356334

/-- An abstract group. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- An abstract additive abelian group. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add : ∀ a, add (neg a) a = zero

/-- Natural-number scalar multiplication in an additive abelian group. -/
def abNsmul (M : AbGrp) : Nat → M.Carrier → M.Carrier
  | 0, _ => M.zero
  | n + 1, x => M.add (abNsmul M n x) x

/-- Integer scalar multiplication in an additive abelian group. -/
def abZsmul (M : AbGrp) (k : Int) (x : M.Carrier) : M.Carrier :=
  match k with
  | Int.ofNat n => abNsmul M n x
  | Int.negSucc n => M.neg (abNsmul M (n + 1) x)

/-- A left `G`-module structure on an additive abelian group `M`. -/
structure GMod (G : Grp) where
  ab : AbGrp
  act : G.Carrier → ab.Carrier → ab.Carrier
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)
  act_add : ∀ g x y, act g (ab.add x y) = ab.add (act g x) (act g y)

/-- A `G`-equivariant homomorphism of `G`-modules. -/
structure GModHom {G : Grp} (M N : GMod G) where
  toFun : M.ab.Carrier → N.ab.Carrier
  map_add : ∀ x y, toFun (M.ab.add x y) = N.ab.add (toFun x) (toFun y)
  map_act : ∀ g x, toFun (M.act g x) = N.act g (toFun x)

/-- A `1`-cocycle `c : G → M` satisfies `c(gh) = c(g) + g · c(h)`. -/
def IsCocycle {G : Grp} (M : GMod G) (c : G.Carrier → M.ab.Carrier) : Prop :=
  ∀ g h, c (G.mul g h) = M.ab.add (c g) (M.act g (c h))

/-- A `1`-coboundary `c : G → M` has the form `c(g) = g · m - m` for some `m ∈ M`. -/
def IsCoboundary {G : Grp} (M : GMod G) (c : G.Carrier → M.ab.Carrier) : Prop :=
  ∃ m : M.ab.Carrier, ∀ g, c g = M.ab.add (M.act g m) (M.ab.neg m)

/-- Pointwise addition of maps into a `G`-module. -/
def mapAdd {G : Grp} (M : GMod G) (c₁ c₂ : G.Carrier → M.ab.Carrier) :
    G.Carrier → M.ab.Carrier :=
  fun g => M.ab.add (c₁ g) (c₂ g)

/-- Pointwise negation of maps into a `G`-module. -/
def mapNeg {G : Grp} (M : GMod G) (c : G.Carrier → M.ab.Carrier) :
    G.Carrier → M.ab.Carrier :=
  fun g => M.ab.neg (c g)

/-- Pointwise `Nat`-scaling of maps into a `G`-module. -/
def mapNsmul {G : Grp} (M : GMod G) (k : Nat) (c : G.Carrier → M.ab.Carrier) :
    G.Carrier → M.ab.Carrier :=
  fun g => abNsmul M.ab k (c g)

/-- Pointwise `Int`-scaling of maps into a `G`-module. -/
def mapZsmul {G : Grp} (M : GMod G) (k : Int) (c : G.Carrier → M.ab.Carrier) :
    G.Carrier → M.ab.Carrier :=
  fun g => abZsmul M.ab k (c g)

/-- Cohomologous `1`-cocycles: `c₁ - c₂ ∈ B¹(G, M)`. -/
def CohomEq {G : Grp} (M : GMod G) (c₁ c₂ : G.Carrier → M.ab.Carrier) : Prop :=
  IsCoboundary M (mapAdd M c₁ (mapNeg M c₂))

/-- A surjective group homomorphism `π : G → Q` representing the quotient `Q = G / H`
    with kernel `H = ker π`. -/
structure GrpQuot (G Q : Grp) where
  toFun : G.Carrier → Q.Carrier
  map_mul : ∀ g₁ g₂, toFun (G.mul g₁ g₂) = Q.mul (toFun g₁) (toFun g₂)
  surj : ∀ q, ∃ g, toFun g = q

/-- A `Q`-module `MQ` inflated along `π : G → Q` to a `G`-module. -/
def inflateMod {G Q : Grp} (π : GrpQuot G Q) (MQ : GMod Q) : GMod G where
  ab := MQ.ab
  act := fun g x => MQ.act (π.toFun g) x
  act_one := by
    intro x
    have h1 : π.toFun G.one = Q.one := by
      have hm := π.map_mul G.one G.one
      rw [G.one_mul] at hm
      have hmul := congrArg (Q.mul (Q.inv (π.toFun G.one))) hm
      rw [Q.inv_mul, ← Q.mul_assoc, Q.inv_mul, Q.one_mul] at hmul
      exact hmul.symm
    rw [h1, MQ.act_one]
  act_mul := fun g h x => by rw [π.map_mul, MQ.act_mul]
  act_add := fun g x y => MQ.act_add (π.toFun g) x y

/-- Inflation of a `Q`-cocycle along `π : G → Q`. -/
def inflateCocycle {G Q : Grp} (π : GrpQuot G Q) (MQ : GMod Q)
    (c : Q.Carrier → MQ.ab.Carrier) : G.Carrier → MQ.ab.Carrier :=
  fun g => c (π.toFun g)

/-- A `G`-cocycle vanishes on `ker π` if `c(h) = 0` for all `h ∈ ker π`. -/
def VanishesOnKer {G Q : Grp} (π : GrpQuot G Q) (MQ : GMod Q)
    (c : G.Carrier → MQ.ab.Carrier) : Prop :=
  ∀ h, π.toFun h = Q.one → c h = MQ.ab.zero

/-- Concrete finitely generated abelian group `ℤ^r ⊕ ⨁_j ℤ / d_j ℤ` (with `d_j > 0`). -/
abbrev FGAb (r : Nat) (ds : List Nat) : Type :=
  (Fin r → Int) × ((j : Fin ds.length) → Fin (ds.get j))

/-- Addition on `FGAb r ds` (assuming all moduli `d_j > 0`). -/
def fgAdd {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (x y : FGAb r ds) : FGAb r ds :=
  (fun i => x.1 i + y.1 i,
   fun j => ⟨((x.2 j).val + (y.2 j).val) % ds.get j, Nat.mod_lt _ (hpos j)⟩)

/-- Zero element of `FGAb r ds`. -/
def fgZero {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) :
    FGAb r ds :=
  (fun _ => 0, fun j => ⟨0, hpos j⟩)

/-- Negation on `FGAb r ds`. -/
def fgNeg {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (x : FGAb r ds) : FGAb r ds :=
  (fun i => -x.1 i,
   fun j => ⟨(ds.get j - (x.2 j).val) % ds.get j, Nat.mod_lt _ (hpos j)⟩)

/-- Natural-number scalar multiplication on `FGAb r ds`. -/
def fgNsmul {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (k : Nat) (x : FGAb r ds) : FGAb r ds :=
  (fun i => (k : Int) * x.1 i,
   fun j => ⟨(k * (x.2 j).val) % ds.get j, Nat.mod_lt _ (hpos j)⟩)

/-- Subgroup predicate on `FGAb r ds`. -/
structure FGSubgroup (r : Nat) {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j) where
  mem : FGAb r ds → Prop
  zero_mem : mem (fgZero hpos)
  add_mem : ∀ {x y}, mem x → mem y → mem (fgAdd hpos x y)
  neg_mem : ∀ {x}, mem x → mem (fgNeg hpos x)

/-- The subgroup `m · M` of `M = FGAb r ds`. -/
def fgMulSub {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (m : Nat) (x : FGAb r ds) : Prop :=
  ∃ y : FGAb r ds, x = fgNsmul hpos m y

/-- `x` is `ℓ`-power torsion in `FGAb r ds`: `∃ k, ℓ^k · x = 0`. -/
def IsEllTors {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (ell : Nat) (x : FGAb r ds) : Prop :=
  ∃ k : Nat, fgNsmul hpos (ell ^ k) x = fgZero hpos

/-- Finite-index subgroup of `FGAb r ds`: contains `m · M` for some `m ≥ 1`. -/
def IsFiniteIndex {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (U : FGSubgroup r hpos) : Prop :=
  ∃ m : Nat, 1 ≤ m ∧ ∀ x, fgMulSub hpos m x → U.mem x

/-- An `ℓ`-adic completion element of `FGAb r ds` is a compatible family `(x_N)_{N ≥ 1}`
    of representatives in `FGAb r ds` modulo `ℓ^N · FGAb r ds`. -/
def IsEllAdicElem {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (ell : Nat) (seq : Nat → FGAb r ds) : Prop :=
  ∀ N : Nat, fgMulSub hpos (ell ^ N) (fgAdd hpos (seq (N + 1)) (fgNeg hpos (seq N)))

/-- Two `ℓ`-adic elements are equal if they agree modulo `ℓ^N` for every `N`. -/
def EllAdicEq {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (ell : Nat) (s₁ s₂ : Nat → FGAb r ds) : Prop :=
  ∀ N : Nat, fgMulSub hpos (ell ^ N) (fgAdd hpos (s₁ N) (fgNeg hpos (s₂ N)))

/-- A compatible `ℓ`-adic Kummer system for `M = FGAb r ds`, a prime `ℓ ≥ 2`,
    and a Galois quotient `π : G_k → G_ℓ` acting on the torsion tower `A[ℓ^N]`. -/
structure KummerSystem (r : Nat) {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (ell : Nat) (Gk Gl : Grp) (π : GrpQuot Gk Gl) where
  torsMod : Nat → GMod Gl
  proj : ∀ N, GModHom (torsMod (N + 1)) (torsMod N)
  kummer : ∀ N, FGAb r ds → Gk.Carrier → (torsMod N).ab.Carrier
  kummer_cocycle : ∀ N x, IsCocycle (inflateMod π (torsMod N)) (kummer N x)
  kummer_add : ∀ N x y, CohomEq (inflateMod π (torsMod N))
    (kummer N (fgAdd hpos x y))
    (mapAdd (inflateMod π (torsMod N)) (kummer N x) (kummer N y))
  kummer_zero : ∀ N, CohomEq (inflateMod π (torsMod N))
    (kummer N (fgZero hpos)) (fun _ => (torsMod N).ab.zero)
  kummer_ker : ∀ N x,
    CohomEq (inflateMod π (torsMod N)) (kummer N x) (fun _ => (torsMod N).ab.zero) ↔
      fgMulSub hpos (ell ^ N) x
  kummer_compat : ∀ N x,
    CohomEq (inflateMod π (torsMod N))
      (fun g => (proj N).toFun (kummer (N + 1) x g))
      (kummer N x)

/-- Level-`N` `ℓ`-congruence condition: the Kummer cocycle `κ_N(x)` is cohomologous
    in `H¹(G_k, A[ℓ^N])` to a cocycle vanishing on `H_ℓ = ker(G_k → G_ℓ)`. -/
def InCongLevel {r : Nat} {ds : List Nat} {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl}
    (K : KummerSystem r hpos ell Gk Gl π) (N : Nat) (x : FGAb r ds) : Prop :=
  ∃ c : Gk.Carrier → (K.torsMod N).ab.Carrier,
    IsCocycle (inflateMod π (K.torsMod N)) c ∧
    VanishesOnKer π (K.torsMod N) c ∧
    CohomEq (inflateMod π (K.torsMod N)) (K.kummer N x) c

/-- The inverse limit `H¹(G_ℓ, T_ℓ) = lim_N H¹(G_ℓ, A[ℓ^N])` is `ℓ`-power torsion
    (i.e. `H¹(G_ℓ, V_ℓ) = 0`): every compatible family of `G_ℓ`-cocycles is killed
    by some power `ℓ^e` in cohomology. -/
def H1MonodromyTorsion {r : Nat} {ds : List Nat} {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl}
    (K : KummerSystem r hpos ell Gk Gl π) : Prop :=
  ∀ f : ∀ N, Gl.Carrier → (K.torsMod N).ab.Carrier,
    (∀ N, IsCocycle (K.torsMod N) (f N)) →
    (∀ N, CohomEq (K.torsMod N) (fun q => (K.proj N).toFun (f (N + 1) q)) (f N)) →
    ∃ e : Nat, ∀ N, IsCoboundary (K.torsMod N) (mapNsmul (K.torsMod N) (ell ^ e) (f N))

/-- Elementary primality predicate for natural numbers. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p = a * b → a = 1 ∨ b = 1

/-- Main theorem for `mo-356334`: Tate-Serre's theorem on the profinite vs. congruence
    topology on a finitely generated Mordell-Weil group, together with inflation-restriction,
    Sah's lemma, and the resolution of the `G_k` vs. `G_ℓ` cohomology hypothesis. -/
theorem main :
    -- (1) Inflation-Restriction exactness at H¹:
    (∀ (G Q : Grp) (π : GrpQuot G Q) (MQ : GMod Q),
      (∀ c₁ c₂, IsCocycle MQ c₁ → IsCocycle MQ c₂ →
        CohomEq (inflateMod π MQ) (inflateCocycle π MQ c₁) (inflateCocycle π MQ c₂) →
        CohomEq MQ c₁ c₂) ∧
      (∀ c, IsCocycle (inflateMod π MQ) c →
        (VanishesOnKer π MQ c ↔
          ∃ cQ, IsCocycle MQ cQ ∧ c = inflateCocycle π MQ cQ))) ∧
    -- (2) Sah's Lemma (central homothety annihilates H¹):
    (∀ (G : Grp) (M : GMod G) (z : G.Carrier) (lam : Int),
      (∀ g, G.mul z g = G.mul g z) →
      (∀ x, M.act z x = abZsmul M.ab lam x) →
      ∀ c, IsCocycle M c →
        IsCoboundary M (mapZsmul M (lam - 1) c)) ∧
    -- (3) Resolution of the G_k vs. G_ℓ confusion:
    --     if H¹(G_k, V_ℓ) = 0 (all compatible Kummer images are ℓ-power torsion), then rank r = 0:
    (∀ (r : Nat) (ds : List Nat) (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
      (ell : Nat), 2 ≤ ell →
      ∀ (Gk Gl : Grp) (π : GrpQuot Gk Gl) (K : KummerSystem r hpos ell Gk Gl π),
      (∀ seq, IsEllAdicElem hpos ell seq →
        ∃ e : Nat, ∀ N, IsCoboundary (inflateMod π (K.torsMod N))
          (mapNsmul (inflateMod π (K.torsMod N)) (ell ^ e) (K.kummer N (seq N)))) →
      r = 0) ∧
    -- (4) Tate-Serre ℓ-primary congruence theorem (general inverse-limit & effective Sah bound):
    (∀ (r : Nat) (ds : List Nat) (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
      (ell : Nat), 2 ≤ ell →
      ∀ (Gk Gl : Grp) (π : GrpQuot Gk Gl) (K : KummerSystem r hpos ell Gk Gl π)
      (Ctors : FGSubgroup r hpos),
      IsFiniteIndex hpos Ctors →
      (∀ x, IsEllTors hpos ell x → Ctors.mem x → x = fgZero hpos) →
      (H1MonodromyTorsion K →
        -- (4a) Congruence defect kernel vanishes:
        (∀ seq, IsEllAdicElem hpos ell seq →
          (∀ N, InCongLevel K N (seq N) ∧ Ctors.mem (seq N)) →
          EllAdicEq hpos ell seq (fun _ => fgZero hpos)) ∧
        -- (4b) Every ℓ^m M contains C_N ∩ C_tors for some N ≥ m:
        (∀ m : Nat, ∃ N : Nat, m ≤ N ∧
          ∀ x, InCongLevel K N x → Ctors.mem x → fgMulSub hpos (ell ^ m) x)) ∧
      -- (4c) Effective bound when ℓ^c kills H¹(G_ℓ, A[ℓ^N]) uniformly:
      (∀ (c b d : Nat), Nat.gcd d ell = 1 →
        (∀ x, fgMulSub hpos (ell ^ b * d) x → Ctors.mem x) →
        (∀ N f, IsCocycle (K.torsMod N) f →
          IsCoboundary (K.torsMod N) (mapNsmul (K.torsMod N) (ell ^ c) f)) →
        ∀ m x, InCongLevel K (m + b + c) x → Ctors.mem x → fgMulSub hpos (ell ^ m) x)) ∧
    -- (5) Global profinite = congruence topology via prime-power decomposition:
    (∀ (r : Nat) (ds : List Nat) (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
      (Cong : FGSubgroup r hpos → Prop),
      (∀ C, Cong C → IsFiniteIndex hpos C) →
      (∀ C₁ C₂, Cong C₁ → Cong C₂ →
        ∃ C₃, Cong C₃ ∧ ∀ x, C₃.mem x → C₁.mem x ∧ C₂.mem x) →
      (∀ (ell e : Nat), IsPrime ell → ∃ C, Cong C ∧ ∀ x, C.mem x → fgMulSub hpos (ell ^ e) x) →
      ∀ U : FGSubgroup r hpos,
        IsFiniteIndex hpos U ↔ ∃ C, Cong C ∧ ∀ x, C.mem x → U.mem x) := by
  sorry

end OMA.S_mo_356334
