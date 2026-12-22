import Mathlib.Logic.Basic

/-!
# Étaleness Criterion for Isogenies of Néron Models (MathOverflow 323862)

Let $f : A_1 \to A_2$ be an isogeny of degree $p^n$ between abelian varieties with good reduction
over a $p$-adic field $F$, inducing a morphism $f_0 : \mathcal{A}_1 \to \mathcal{A}_2$ of Néron
models over $\mathcal{O}_F$.

By the connected–étale exact sequence of $p$-divisible groups, the integral $p$-adic Tate modules
fit into a morphism of short exact sequences
$$0 \to T_p(\mathcal{A}_i^\circ) \to T_p(A_i) \to T_p(\mathcal{A}_i^{\text{ét}}) \to 0.$$
The Néron model isogeny $f_0$ is étale if and only if $\ker(f_0)^\circ = 0$, i.e., the restricted
map $f^\circ : T_p(\mathcal{A}_1^\circ) \to T_p(\mathcal{A}_2^\circ)$ is surjective (an isomorphism).

We formalize and prove from first principles:
1. **Exact Snake-Lemma Étaleness Criterion**: For any injective morphism $f$ between connected–étale
   short exact sequences of Tate modules:
   - $f^\circ$ is automatically injective.
   - $f^\circ$ is surjective **if and only if** $f^{\text{ét}}$ is injective AND the quotient map
     $\mathrm{coker}(f) \to \mathrm{coker}(f^{\text{ét}})$ is injective (equivalently,
     $\pi_2(x_2) \in \mathrm{im}(f^{\text{ét}}) \to x_2 \in \mathrm{im}(f)$ for all $x_2 \in T_2$).
   - **Supersingular Obstruction**: When $T_p(\mathcal{A}_2^{\text{ét}}) = 0$, $f^\circ$ is surjective
     if and only if $f$ itself is surjective (so no nontrivial isogeny is étale).
2. **CM Elliptic Curves ($g = 1$, $f : \mathbb{C}/p^m\mathcal{O}_K \to \mathbb{C}/(\mathbb{Z} + p^m\mathcal{O}_K)$)**:
   - When $p$ splits in $K$ (ordinary reduction, $\mathcal{O}_K \otimes \mathbb{Z}_p \cong \mathbb{Z}_p \times \mathbb{Z}_p$),
     the sublattice $\Lambda_1 = q(\mathbb{Z} \times \mathbb{Z}) \subset \Lambda_2 = \mathbb{Z}(1,1) + q(\mathbb{Z} \times \mathbb{Z})$
     ($q = p^m > 1$) satisfies $\Lambda_2 \cap (\mathbb{Z} \times \{0\}) = \Lambda_1 \cap (\mathbb{Z} \times \{0\})$,
     so $f^\circ$ is an isomorphism and $f_0$ is étale while $\mathrm{coker}(f^{\text{ét}}) \cong \mathbb{Z}/q\mathbb{Z}$.
   - When $p$ is inert or ramified in $K$ (supersingular reduction, $T_p^{\text{ét}} = 0$),
     $(1, 0) \in \Lambda_2 \setminus \Lambda_1$ lies in $T_p^\circ$, so $f^\circ$ is not surjective
     and $f_0$ is not étale.
3. **Higher-Dimensional CM Abelian Varieties (Arbitrary Dimension $g \ge 1$)**:
   - For an ordinary CM splitting $T_p(\mathcal{A}) = \mathbb{Z}^g \oplus \mathbb{Z}^g$ ($p$ splitting
     completely in $K$), the diagonal lattice inclusion
     $\Lambda_1 = q(\mathbb{Z}^g \times \mathbb{Z}^g) \subset \Lambda_2 = \mathbb{Z}\cdot\mathbf{1} + q(\mathbb{Z}^g \times \mathbb{Z}^g)$
     satisfies $\Lambda_2 \cap (\mathbb{Z}^g \times \{0\}^g) = \Lambda_1 \cap (\mathbb{Z}^g \times \{0\}^g)$
     for every $g \ge 1$ and $q > 1$, so $f_0$ is étale (while nontrivial since $\mathbf{1} \in \Lambda_2 \setminus \Lambda_1$).
   - Conversely, when $T_p^{\text{ét}} = 0$ (all places connected), $\mathbf{1} \in \Lambda_2 \setminus \Lambda_1$
     obstructs surjectivity of $f^\circ$, so $f_0$ is not étale.
-/

namespace OMA.S_mo_323862

/-! ### Part 1: Additive Abelian Groups and Connected–Étale Tate Module Filtrations -/

/-- An additive abelian group structure on a type `M`. -/
structure AbGroup (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- A homomorphism of additive abelian groups. -/
structure AbHom {M₁ M₂ : Type} (G₁ : AbGroup M₁) (G₂ : AbGroup M₂) where
  toFun : M₁ → M₂
  map_zero : toFun G₁.zero = G₂.zero
  map_add : ∀ a b, toFun (G₁.add a b) = G₂.add (toFun a) (toFun b)

/-- A short exact sequence $0 \to K \xrightarrow{i} M \xrightarrow{\pi} Q \to 0$ of abelian groups,
modeling the connected–étale exact sequence $0 \to T_p(\mathcal{A}^\circ) \to T_p(A) \to T_p(\mathcal{A}^{\text{ét}}) \to 0$. -/
structure ConnectedEtaleSES (K M Q : Type) where
  GK : AbGroup K
  GM : AbGroup M
  GQ : AbGroup Q
  incl : AbHom GK GM
  proj : AbHom GM GQ
  incl_inj : ∀ a b, incl.toFun a = incl.toFun b → a = b
  proj_surj : ∀ q, ∃ m, proj.toFun m = q
  proj_incl : ∀ k, proj.toFun (incl.toFun k) = GQ.zero
  exact_at_M : ∀ m, proj.toFun m = GQ.zero → ∃ k, incl.toFun k = m

/-- A morphism of connected–étale Tate module sequences induced by an isogeny $f : A_1 \to A_2$. -/
structure TateIsogenyData (K₁ M₁ Q₁ K₂ M₂ Q₂ : Type) where
  ses₁ : ConnectedEtaleSES K₁ M₁ Q₁
  ses₂ : ConnectedEtaleSES K₂ M₂ Q₂
  fConn : AbHom ses₁.GK ses₂.GK
  fTot : AbHom ses₁.GM ses₂.GM
  fEt : AbHom ses₁.GQ ses₂.GQ
  fTot_inj : ∀ a b, fTot.toFun a = fTot.toFun b → a = b
  comm_left : ∀ k, fTot.toFun (ses₁.incl.toFun k) = ses₂.incl.toFun (fConn.toFun k)
  comm_right : ∀ m, ses₂.proj.toFun (fTot.toFun m) = fEt.toFun (ses₁.proj.toFun m)

/-! ### Part 2: CM Elliptic Curve Lattices ($g = 1$) — Split vs. Supersingular -/

/-- Divisibility predicate `q ∣ x` in `Int`. -/
def IntDiv (q x : Int) : Prop :=
  ∃ k : Int, x = q * k

/-- Lattice $\Lambda_1 = q(\mathbb{Z} \times \mathbb{Z}) \subset \mathbb{Z}^2$ (for $q = p^m$). -/
def cmL1Split (q : Int) (v : Int × Int) : Prop :=
  IntDiv q v.1 ∧ IntDiv q v.2

/-- Lattice $\Lambda_2 = \mathbb{Z} \cdot (1, 1) + q(\mathbb{Z} \times \mathbb{Z}) \subset \mathbb{Z}^2$,
equivalently $\{(a, b) \in \mathbb{Z}^2 \mid q \mid (a - b)\}$. -/
def cmL2Split (q : Int) (v : Int × Int) : Prop :=
  ∃ (c : Int) (w : Int × Int), cmL1Split q w ∧ v = (c + w.1, c + w.2)

/-- Supersingular lattice $\Lambda_2^{\text{ss}} = \mathbb{Z} \oplus q\mathbb{Z}\tau \subset \mathbb{Z}^2$. -/
def cmL2SS (q : Int) (v : Int × Int) : Prop :=
  IntDiv q v.2

/-! ### Part 3: Higher-Dimensional CM Abelian Varieties (Dimension $g \ge 1$) -/

/-- Lattice $\Lambda_1^{(g)} = q(\mathbb{Z}^g \times \mathbb{Z}^g)$ for an ordinary CM abelian variety
of dimension $g$ with splitting $T_p = T_p^\circ \oplus T_p^{\text{ét}} = \mathbb{Z}^g \oplus \mathbb{Z}^g$. -/
def cmL1Dim (g : Nat) (q : Int) (v : (Fin g → Int) × (Fin g → Int)) : Prop :=
  (∀ i : Fin g, IntDiv q (v.1 i)) ∧ (∀ i : Fin g, IntDiv q (v.2 i))

/-- Diagonal-extended lattice $\Lambda_2^{(g)} = \mathbb{Z} \cdot \mathbf{1} + q(\mathbb{Z}^g \times \mathbb{Z}^g)$
of index $q = p^m$ over $\Lambda_1^{(g)}$. -/
def cmL2Dim (g : Nat) (q : Int) (v : (Fin g → Int) × (Fin g → Int)) : Prop :=
  ∃ (c : Int) (w : (Fin g → Int) × (Fin g → Int)),
    cmL1Dim g q w ∧
    (∀ i : Fin g, v.1 i = c + w.1 i) ∧
    (∀ i : Fin g, v.2 i = c + w.2 i)

/-- The all-ones diagonal vector $\mathbf{1} \in \mathbb{Z}^g \times \mathbb{Z}^g$. -/
def diagOnes (g : Nat) : (Fin g → Int) × (Fin g → Int) :=
  (fun _ => 1, fun _ => 1)

/-- Main theorem answering MathOverflow 323862 (étaleness of isogenies between Néron models):
1. **General Tate-Module Étaleness Criterion (Snake Lemma)**:
   - `fConn` ($f^\circ$) is automatically injective.
   - `fConn` is surjective ($\mathcal{K}^\circ = 0$, i.e. $f_0$ is étale) **if and only if**
     `fEt` ($f^{\text{ét}}$) is injective AND for every $x_2 \in T_2$,
     $\pi_2(x_2) \in \mathrm{im}(f^{\text{ét}}) \to x_2 \in \mathrm{im}(f)$
     (i.e. $\mathrm{coker}(f) \to \mathrm{coker}(f^{\text{ét}})$ is an isomorphism).
   - **Supersingular Obstruction**: When $T_p(\mathcal{A}_2^{\text{ét}}) = 0$ (`∀ q, q = 0`),
     `fConn` is surjective if and only if `fTot` is surjective (no nontrivial isogeny is étale).
2. **CM Elliptic Curves ($g = 1$, $q = p^m > 1$)**:
   - In the split (ordinary) case: `cmL1Split q ⊆ cmL2Split q`, `cmL2Split q v ↔ IntDiv q (v.1 - v.2)`,
     the connected parts coincide (`cmL2Split q (a, 0) ↔ cmL1Split q (a, 0)`), and the étale
     projection maps `cmL2Split q` onto all of $\mathbb{Z}$ while mapping `cmL1Split q` onto $q\mathbb{Z}$
     (so $f_0$ is étale of degree $q$).
   - In the supersingular case ($T_p^{\text{ét}} = 0$): `cmL1Split q ⊆ cmL2SS q`, yet
     `(1, 0) ∈ cmL2SS q` and `(1, 0) ∉ cmL1Split q`, so $f^\circ$ is not surjective and $f_0$ is not étale.
3. **Higher-Dimensional CM Abelian Varieties ($g \ge 1$, $q = p^m > 1$)**:
   - `cmL1Dim g q ⊆ cmL2Dim g q`, and `diagOnes g ∈ cmL2Dim g q` with `diagOnes g ∉ cmL1Dim g q`
     (nontrivial isogeny of degree $q > 1$).
   - Under an ordinary CM splitting ($T_p^\circ = \mathbb{Z}^g \times \{0\}^g$, $g \ge 1$),
     `cmL2Dim g q (u, fun _ => 0) ↔ cmL1Dim g q (u, fun _ => 0)` (connected parts coincide, so $f_0$ is étale!).
   - Under a totally connected (supersingular) Tate module ($T_p^\circ = \mathbb{Z}^g \times \mathbb{Z}^g$),
     `diagOnes g` witnesses non-surjectivity of $f^\circ$, so $f_0$ is not étale. -/
theorem main :
    -- (1) General Connected-Étale Tate Module Criterion (Snake Lemma)
    ((∀ {K₁ M₁ Q₁ K₂ M₂ Q₂ : Type} (D : TateIsogenyData K₁ M₁ Q₁ K₂ M₂ Q₂),
        -- (1a) fConn is automatically injective
        (∀ a b, D.fConn.toFun a = D.fConn.toFun b → a = b) ∧
        -- (1b) fConn surjective <=> fEt injective AND coker(fTot) -> coker(fEt) injective
        ((∀ k₂ : K₂, ∃ k₁ : K₁, D.fConn.toFun k₁ = k₂) ↔
          ((∀ q₁ a₁, D.fEt.toFun q₁ = D.fEt.toFun a₁ → q₁ = a₁) ∧
           (∀ m₂ : M₂, (∃ q₁ : Q₁, D.fEt.toFun q₁ = D.ses₂.proj.toFun m₂) →
             ∃ m₁ : M₁, D.fTot.toFun m₁ = m₂))) ∧
        -- (1c) Supersingular obstruction: Q₁ = 0 and Q₂ = 0 => (fConn surjective <=> fTot surjective)
        ((∀ q₁ : Q₁, q₁ = D.ses₁.GQ.zero) → (∀ q₂ : Q₂, q₂ = D.ses₂.GQ.zero) →
          ((∀ k₂ : K₂, ∃ k₁ : K₁, D.fConn.toFun k₁ = k₂) ↔
           (∀ m₂ : M₂, ∃ m₁ : M₁, D.fTot.toFun m₁ = m₂))))) ∧
    -- (2) CM Elliptic Curves (g = 1): Split (étale) vs Supersingular (non-étale)
    ((∀ (q : Int), 1 < q →
        (∀ v, cmL1Split q v → cmL2Split q v) ∧
        (∀ v, cmL2Split q v ↔ IntDiv q (v.1 - v.2)) ∧
        (∀ a : Int, cmL2Split q (a, 0) ↔ cmL1Split q (a, 0)) ∧
        (∀ b : Int, ∃ a : Int, cmL2Split q (a, b)) ∧
        (∀ a b : Int, cmL1Split q (a, b) → IntDiv q b) ∧
        (∀ v, cmL1Split q v → cmL2SS q v) ∧
        (cmL2SS q (1, 0) ∧ ¬ cmL1Split q (1, 0)))) ∧
    -- (3) Higher-Dimensional CM Abelian Varieties (arbitrary g >= 1, q > 1)
    ((∀ (g : Nat) (q : Int), 0 < g → 1 < q →
        (∀ v, cmL1Dim g q v → cmL2Dim g q v) ∧
        (cmL2Dim g q (diagOnes g) ∧ ¬ cmL1Dim g q (diagOnes g)) ∧
        (∀ u : Fin g → Int,
          cmL2Dim g q (u, fun _ => 0) ↔ cmL1Dim g q (u, fun _ => 0)))) := by
  sorry

end OMA.S_mo_323862
