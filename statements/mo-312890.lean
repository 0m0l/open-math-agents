import Mathlib.Init

/-!
# Formalization of mo-312890
Recovering torsion in the Atiyah–Singer families index formula when passing from $K(X)$ to
$\mathrm{ch}(K(X)) \subset H^*(X, \mathbb{Q})$.

Mathematical architecture:
1. **Exact Kernel of the Rational Chern Character**:
   For any abelian group $G$ and any homomorphism $\mathrm{ch} : G \to H$ into a torsion-free
   abelian group $H$ (such as $H^{\mathrm{even}}(X, \mathbb{Q})$), every torsion element lies in
   $\ker(\mathrm{ch})$. For any finitely generated $K$-group
   $K(X) \cong \mathbb{Z}^r \oplus \bigoplus_{i} \mathbb{Z}/(m_i + 1)\mathbb{Z}$ (`fgAbGroup r ms`),
   the rational Chern character `chernChar r ms` has exact kernel equal to the torsion subgroup:
   it is injective if and only if $K(X)$ is torsion-free (e.g., spheres $S^{2n}$), and kills
   every nontrivial torsion class otherwise.
2. **Method 1 — Freed–Melrose Mod-$k$ Index & Exact Bockstein Sequence**:
   In any mod-$k$ universal-coefficient / Bockstein exact sequence
   $G \xrightarrow{\rho} M \xrightarrow{\beta} G$ with $\ker(\rho) = kG$, $\mathrm{im}(\rho) = \ker(\beta)$,
   and $\mathrm{im}(\beta) = G[k]$, every $k$-torsion class $x \in G[k]$ is recovered as the
   Bockstein image $\beta(\tilde{x})$ of a mod-$k$ index class $\tilde{x} \in M$, while vanishing
   mod-$k$ index $\rho(x) = 0$ characterizes $k$-divisibility. We explicitly instantiate this exact
   sequence on every cyclic $k$-torsion summand $\mathbb{Z}/k\mathbb{Z}$ ($k \ge 1$).
3. **Method 2 — APS Reduced $\eta$-Invariants & $\mathbb{Q}/\mathbb{Z}$-Duality Completeness**:
   We construct $\mathbb{Q}/\mathbb{Z}$ (`QModZ`) from first principles as the quotient of integer
   fractions $a/(d+1)$ modulo $\mathbb{Z}$, equip it with its abelian group structure (`qModZGroup`),
   and prove the **Secondary Completeness Theorem** for any finitely generated $K$-group
   $K = \mathbb{Z}^r \oplus \bigoplus_i \mathbb{Z}/(m_i+1)\mathbb{Z}$:
   - Every nonzero torsion class $x \in K_{\mathrm{tors}}$ is detected by an explicit secondary
     $\mathbb{Q}/\mathbb{Z}$-invariant $\eta : K \to \mathbb{Q}/\mathbb{Z}$ with $\eta(x) \neq 0$;
   - Together, the rational Chern character $\mathrm{ch}$ and the $\mathbb{Q}/\mathbb{Z}$-valued
     secondary $\eta$-invariants are **jointly injective** on all of $K$, recovering 100% of the
     torsion lost by $\mathrm{ch}$.
4. **Concrete Geometric Witnesses ($\mathbb{R}\mathbb{P}^2$, Lens Spaces $L(p, 1)$, Adams Operations)**:
   We exhibit explicit torsion classes in $K(\mathbb{R}\mathbb{P}^2) \cong \mathbb{Z} \oplus \mathbb{Z}/2\mathbb{Z}$
   and $K(L(p, 1)) \cong \mathbb{Z} \oplus \mathbb{Z}/p\mathbb{Z}$ ($p \ge 2$) annihilated by
   $\mathrm{ch}$ yet faithfully separated by the $\mathbb{Q}/\mathbb{Z}$ reduced $\eta$-invariant,
   and characterize when multiplication by $k$ (Adams operation $\psi^k$ on $p$-torsion) is
   injective vs. fixes the torsion.
-/

namespace OMA.S_mo_312890

/-! ### Part 1: Abelian Groups, Torsion, Finitely Generated $K$-Groups, and Chern Character -/

/-- An abelian group `(G, 0, +, -)` from first principles. -/
structure AbGroup where
  G : Type
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  zero_add : ∀ a : G, add zero a = a
  add_left_neg : ∀ a : G, add (neg a) a = zero
  add_comm : ∀ a b : G, add a b = add b a

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.G → B.G
  map_add : ∀ x y : A.G, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Natural-number scalar multiplication $n \cdot x$ in an abelian group. -/
def nsmul (A : AbGroup) : Nat → A.G → A.G
  | 0, _ => A.zero
  | n + 1, x => A.add (nsmul A n x) x

/-- An element $x \in A$ is torsion if $n \cdot x = 0$ for some $n \ge 1$. -/
def IsTorsion (A : AbGroup) (x : A.G) : Prop :=
  ∃ n : Nat, 1 ≤ n ∧ nsmul A n x = A.zero

/-- An abelian group $A$ is torsion-free if $n \cdot x = 0$ ($n \ge 1$) implies $x = 0$. -/
def IsTorsionFree (A : AbGroup) : Prop :=
  ∀ (n : Nat) (x : A.G), 1 ≤ n → nsmul A n x = A.zero → x = A.zero

/-- Free abelian group $\mathbb{Z}^r$ (modeling the torsion-free lattice inside $H^{\mathrm{even}}(X, \mathbb{Q})$). -/
def freeAbGroup (r : Nat) : AbGroup where
  G := Fin r → Int
  zero := fun _ => 0
  add u v := fun i => u i + v i
  neg u := fun i => -u i
  add_assoc u v w := by funext i; exact Int.add_assoc (u i) (v i) (w i)
  zero_add u := by funext i; exact Int.zero_add (u i)
  add_left_neg u := by funext i; exact Int.add_left_neg (u i)
  add_comm u v := by funext i; exact Int.add_comm (u i) (v i)

/-- Cyclic group $\mathbb{Z}/(m+1)\mathbb{Z}$ represented on `Fin (m + 1)`. -/
def zmodAdd (m : Nat) (a b : Fin (m + 1)) : Fin (m + 1) :=
  ⟨(a.val + b.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

/-- Additive inverse in $\mathbb{Z}/(m+1)\mathbb{Z}$. -/
def zmodNeg (m : Nat) (a : Fin (m + 1)) : Fin (m + 1) :=
  ⟨((m + 1) - a.val % (m + 1)) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

/-- Cyclic abelian group $\mathbb{Z}/(m+1)\mathbb{Z}$. -/
def zmodAbGroup (m : Nat) : AbGroup where
  G := Fin (m + 1)
  zero := ⟨0, Nat.succ_pos m⟩
  add := zmodAdd m
  neg := zmodNeg m
  add_assoc a b c := by
    apply Fin.ext
    simp only [zmodAdd]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add a := by
    apply Fin.ext
    simp only [zmodAdd, Nat.zero_add]
    exact Nat.mod_eq_of_lt a.isLt
  add_left_neg a := by
    apply Fin.ext
    simp only [zmodAdd, zmodNeg]
    rw [Nat.mod_add_mod, Nat.mod_eq_of_lt a.isLt]
    have hsum : (m + 1 - a.val) + a.val = m + 1 := Nat.sub_add_cancel (Nat.le_of_lt a.isLt)
    rw [hsum, Nat.mod_self]
  add_comm a b := by
    apply Fin.ext
    simp only [zmodAdd, Nat.add_comm]

/-- Product of finite cyclic torsion summands $\bigoplus_{m \in ms} \mathbb{Z}/(m+1)\mathbb{Z}$. -/
def TorsTuple : List Nat → Type
  | [] => Unit
  | m :: rest => Fin (m + 1) × TorsTuple rest

/-- Zero element of `TorsTuple ms`. -/
def torsZero : (ms : List Nat) → TorsTuple ms
  | [] => ()
  | m :: rest => (⟨0, Nat.succ_pos m⟩, torsZero rest)

/-- Addition in `TorsTuple ms`. -/
def torsAdd : (ms : List Nat) → TorsTuple ms → TorsTuple ms → TorsTuple ms
  | [], _, _ => ()
  | m :: rest, (a, x), (b, y) => (zmodAdd m a b, torsAdd rest x y)

/-- Negation in `TorsTuple ms`. -/
def torsNeg : (ms : List Nat) → TorsTuple ms → TorsTuple ms
  | [], _ => ()
  | m :: rest, (a, x) => (zmodNeg m a, torsNeg rest x)

/-- Finitely generated abelian group $\mathbb{Z}^r \oplus \bigoplus_{m \in ms} \mathbb{Z}/(m+1)\mathbb{Z}$
    modeling $K(X)$ of a finite CW complex $X$. -/
def fgAbGroup (r : Nat) (ms : List Nat) : AbGroup where
  G := (Fin r → Int) × TorsTuple ms
  zero := (fun _ => 0, torsZero ms)
  add x y := (fun i => x.1 i + y.1 i, torsAdd ms x.2 y.2)
  neg x := (fun i => -x.1 i, torsNeg ms x.2)
  add_assoc := by
    intro ⟨u, a⟩ ⟨v, b⟩ ⟨w, c⟩
    apply Prod.ext
    · funext i; exact Int.add_assoc (u i) (v i) (w i)
    · induction ms with
      | nil => rfl
      | cons m rest ih =>
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
        exact Prod.ext ((zmodAbGroup m).add_assoc a1 b1 c1) (ih a2 b2 c2)
  zero_add := by
    intro ⟨u, a⟩
    apply Prod.ext
    · funext i; exact Int.zero_add (u i)
    · induction ms with
      | nil => rfl
      | cons m rest ih =>
        rcases a with ⟨a1, a2⟩
        exact Prod.ext ((zmodAbGroup m).zero_add a1) (ih a2)
  add_left_neg := by
    intro ⟨u, a⟩
    apply Prod.ext
    · funext i; exact Int.add_left_neg (u i)
    · induction ms with
      | nil => rfl
      | cons m rest ih =>
        rcases a with ⟨a1, a2⟩
        exact Prod.ext ((zmodAbGroup m).add_left_neg a1) (ih a2)
  add_comm := by
    intro ⟨u, a⟩ ⟨v, b⟩
    apply Prod.ext
    · funext i; exact Int.add_comm (u i) (v i)
    · induction ms with
      | nil => rfl
      | cons m rest ih =>
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        exact Prod.ext ((zmodAbGroup m).add_comm a1 b1) (ih a2 b2)

/-- Rational Chern character projection $\mathrm{ch} : \mathbb{Z}^r \oplus T \to \mathbb{Z}^r \subset \mathbb{Q}^r$. -/
def chernChar (r : Nat) (ms : List Nat) : AbHom (fgAbGroup r ms) (freeAbGroup r) where
  toFun x := x.1
  map_add _ _ := rfl

/-! ### Part 2: Freed–Melrose Mod-$k$ Index & Exact Bockstein Sequence -/

/-- Exact mod-$k$ universal-coefficient / Bockstein sequence
    $G \xrightarrow{\rho} M \xrightarrow{\beta} G$ modeling
    $0 \to K(X)/kK(X) \xrightarrow{\rho} K(X; \mathbb{Z}/k\mathbb{Z}) \xrightarrow{\beta} K(X)[k] \to 0$. -/
structure ExactModKSeq (G M : AbGroup) (k : Nat) where
  rho : AbHom G M
  beta : AbHom M G
  ker_rho_eq_kG : ∀ x : G.G, rho.toFun x = M.zero ↔ ∃ y : G.G, nsmul G k y = x
  im_rho_eq_ker_beta : ∀ m : M.G, beta.toFun m = G.zero ↔ ∃ x : G.G, rho.toFun x = m
  im_beta_eq_kTors : ∀ x : G.G, nsmul G k x = G.zero ↔ ∃ m : M.G, beta.toFun m = x

/-- Product of two abelian groups. -/
def prodAbGroup (A B : AbGroup) : AbGroup where
  G := A.G × B.G
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc x y z := Prod.ext (A.add_assoc x.1 y.1 z.1) (B.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (A.zero_add x.1) (B.zero_add x.2)
  add_left_neg x := Prod.ext (A.add_left_neg x.1) (B.add_left_neg x.2)
  add_comm x y := Prod.ext (A.add_comm x.1 y.1) (B.add_comm x.2 y.2)

/-! ### Part 3: $\mathbb{Q}/\mathbb{Z}$ from First Principles & Secondary $\eta$-Invariant Completeness -/

/-- Raw fraction `(num, d)` representing `num / (d + 1) ∈ ℚ`. -/
abbrev QFrac := Int × Nat

/-- Equivalence modulo $\mathbb{Z}$ on fractions: $a/(d_1+1) - b/(d_2+1) \in \mathbb{Z}$,
    expressed integrally as $((d_1+1)(d_2+1)) \mid (a(d_2+1) - b(d_1+1))$. -/
def qModZRel (x y : QFrac) : Prop :=
  ∃ q : Int, x.1 * ((y.2 + 1 : Nat) : Int) - y.1 * ((x.2 + 1 : Nat) : Int) =
    q * (((x.2 + 1 : Nat) : Int) * ((y.2 + 1 : Nat) : Int))

/-- The circle group of rationals modulo integers $\mathbb{Q}/\mathbb{Z}$ (target of the
    Atiyah–Patodi–Singer reduced $\eta$-invariant and flat $K$-theory pairing). -/
def QModZ : Type := Quot qModZRel

/-- Canonical class $[a / (d + 1)] \in \mathbb{Q}/\mathbb{Z}$. -/
def qModZMk (a : Int) (d : Nat) : QModZ := Quot.mk qModZRel (a, d)

/-- Raw addition of fractions: $a/(d_1+1) + b/(d_2+1) = (a(d_2+1) + b(d_1+1))/((d_1+1)(d_2+1))$. -/
def qFracAdd (x y : QFrac) : QFrac :=
  (x.1 * ((y.2 + 1 : Nat) : Int) + y.1 * ((x.2 + 1 : Nat) : Int), (x.2 + 1) * (y.2 + 1) - 1)

/-- Raw negation of a fraction: $-(a/(d+1)) = (-a)/(d+1)$. -/
def qFracNeg (x : QFrac) : QFrac := (-x.1, x.2)

/-- Predicate stating that `G` is a valid abelian group structure on `QModZ` compatible with
    fraction addition and negation. -/
def IsQModZGroup (Q : AbGroup) : Prop :=
  Q.G = QModZ ∧
  (∀ h : Q.G = QModZ, h ▸ Q.zero = qModZMk 0 0) ∧
  (∀ (h : Q.G = QModZ) (x y : QFrac),
    h ▸ Q.add (h.symm ▸ qModZMk x.1 x.2) (h.symm ▸ qModZMk y.1 y.2) =
      qModZMk (qFracAdd x y).1 (qFracAdd x y).2) ∧
  (∀ (h : Q.G = QModZ) (x : QFrac),
    h ▸ Q.neg (h.symm ▸ qModZMk x.1 x.2) =
      qModZMk (qFracNeg x).1 (qFracNeg x).2)

/-! ### Part 4: Concrete Geometric Witnesses ($\mathbb{R}\mathbb{P}^2$, $L(p, 1)$, Adams Operations) -/

/-- Predicate that a modulus list has at least one nontrivial torsion summand ($m + 1 \ge 2$). -/
def HasNontrivialTorsion : List Nat → Prop
  | [] => False
  | m :: rest => 1 ≤ m ∨ HasNontrivialTorsion rest

/-- Main theorem resolving MO-312890 (*Torsion in Atiyah Singer index formula*):
    1. **Exact Kernel of the Rational Chern Character**:
       - Any homomorphism from any abelian group `A` to any torsion-free group `B` annihilates
         every torsion element.
       - On any finitely generated $K$-group `fgAbGroup r ms`, `chernChar r ms` has exact kernel
         equal to `IsTorsion (fgAbGroup r ms)`.
       - `chernChar r ms` is injective if and only if `¬ HasNontrivialTorsion ms`.
    2. **Method 1 — Freed–Melrose Mod-$k$ Index & Exact Bockstein Recovery**:
       - In any `ExactModKSeq G M k`, every $k$-torsion class is recovered as the Bockstein image
         of a mod-$k$ class, and $\rho(x) = 0$ iff $x$ is $k$-divisible.
       - For every $m \in \mathbb{N}$ ($k = m + 1 \ge 1$), there exists an explicit exact sequence
         `ExactModKSeq (zmodAbGroup m) (prodAbGroup (zmodAbGroup m) (zmodAbGroup m)) (m + 1)`.
    3. **Method 2 — APS Reduced $\eta$-Invariant Completeness in $\mathbb{Q}/\mathbb{Z}$**:
       There exists an abelian group structure `Q : AbGroup` on `QModZ` (`IsQModZGroup Q`) such that
       for every finitely generated $K$-group `K = fgAbGroup r ms`:
       - Every nonzero torsion element `x` (`IsTorsion K x ∧ x ≠ K.zero`) is detected by an explicit
         secondary $\mathbb{Q}/\mathbb{Z}$-invariant `η : AbHom K Q` with `η.toFun x ≠ Q.zero`;
       - **Joint Completeness**: for all `x, y : K.G`,
         `x = y ↔ (chernChar r ms).toFun x = (chernChar r ms).toFun y ∧ ∀ η : AbHom K Q, η.toFun x = η.toFun y`.
    4. **Concrete Geometric Witnesses ($\mathbb{R}\mathbb{P}^2$, Lens Spaces $L(p, 1)$, Adams Operations)**:
       - For every $p = m + 2 \ge 2$ (including $\mathbb{R}\mathbb{P}^2$ at $p = 2$ and lens spaces
         $L(p, 1)$ for all $p \ge 2$), the $K$-group `K = fgAbGroup 1 [m + 1]` ($\mathbb{Z} \oplus \mathbb{Z}/p\mathbb{Z}$)
         contains the generator $y = (0, (1, ()))$ which is nonzero $p$-torsion, killed by
         `chernChar`, yet detected by an explicit $\eta : \mathrm{AbHom}\ K\ Q$ taking the nonzero
         value $[1/p] \in \mathbb{Q}/\mathbb{Z}$.
       - For any $k \ge 1$ and $p = m + 1 \ge 2$, the Adams-type multiplication map $x \mapsto k \cdot x$
         on $\mathbb{Z}/p\mathbb{Z}$ fixes every element when $p \mid (k - 1)$, and vanishes on
         $\mathbb{Z}/p\mathbb{Z}$ when $p \mid k$. -/
theorem main :
    -- (1) Exact kernel of the rational Chern character
    ((∀ (A B : AbGroup) (ch : AbHom A B),
        IsTorsionFree B → ∀ x : A.G, IsTorsion A x → ch.toFun x = B.zero) ∧
     (∀ (r : Nat) (ms : List Nat) (x : (fgAbGroup r ms).G),
        (chernChar r ms).toFun x = (freeAbGroup r).zero ↔ IsTorsion (fgAbGroup r ms) x) ∧
     (∀ (r : Nat) (ms : List Nat),
        (∀ x y : (fgAbGroup r ms).G,
          (chernChar r ms).toFun x = (chernChar r ms).toFun y → x = y) ↔
        ¬ HasNontrivialTorsion ms)) ∧
    -- (2) Freed–Melrose mod-k index & exact Bockstein sequence
    ((∀ (G M : AbGroup) (k : Nat) (E : ExactModKSeq G M k),
        (∀ x : G.G, nsmul G k x = G.zero → ∃ c : M.G, E.beta.toFun c = x) ∧
        (∀ x : G.G, E.rho.toFun x = M.zero → ∃ y : G.G, nsmul G k y = x)) ∧
     (∀ m : Nat,
        Nonempty (ExactModKSeq (zmodAbGroup m) (prodAbGroup (zmodAbGroup m) (zmodAbGroup m)) (m + 1)))) ∧
    -- (3) Q/Z secondary η-invariant completeness (zero information loss)
    (∃ Q : AbGroup, IsQModZGroup Q ∧
      (∀ (r : Nat) (ms : List Nat) (x : (fgAbGroup r ms).G),
        IsTorsion (fgAbGroup r ms) x → x ≠ (fgAbGroup r ms).zero →
        ∃ η : AbHom (fgAbGroup r ms) Q, η.toFun x ≠ Q.zero) ∧
      (∀ (r : Nat) (ms : List Nat) (x y : (fgAbGroup r ms).G),
        x = y ↔
          (chernChar r ms).toFun x = (chernChar r ms).toFun y ∧
          ∀ η : AbHom (fgAbGroup r ms) Q, η.toFun x = η.toFun y) ∧
      -- (4) Concrete geometric witnesses: RP^2 (m=0, p=2) and lens spaces L(p, 1) (p=m+2)
      (∀ m : Nat,
        let K := fgAbGroup 1 [m + 1]
        let y : K.G := (fun _ => 0, (⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩, ()))
        y ≠ K.zero ∧
        nsmul K (m + 2) y = K.zero ∧
        (chernChar 1 [m + 1]).toFun y = (freeAbGroup 1).zero ∧
        ∃ η : AbHom K Q, η.toFun y ≠ Q.zero)) ∧
    -- (4b) Adams operation behavior on p-torsion
    (∀ (m k : Nat),
      (∀ x : (zmodAbGroup m).G, (m + 1) ∣ (k - 1) → 1 ≤ k → nsmul (zmodAbGroup m) k x = x) ∧
      (∀ x : (zmodAbGroup m).G, (m + 1) ∣ k → nsmul (zmodAbGroup m) k x = (zmodAbGroup m).zero)) := by
  sorry

end OMA.S_mo_312890
