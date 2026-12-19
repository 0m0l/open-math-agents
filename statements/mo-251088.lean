import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_251088

/-!
# Formalization of MO 251088: Smash Product of Frobenius Algebras

We formalize the diagrammatic theory of **smash products (twisted tensor products /
distributive laws) of Frobenius algebras** in a strict monoidal category, together with
the exact Frobenius–Beck compatibility characterization, Frobenius mate uniqueness, and
explicit finite-dimensional positive and negative witnesses over $\mathbb{F}_3$:

1. **Monoid & Comonoid Smash Products (Beck Distributive Laws)**:
   In any strict diagrammatic monoidal category $\mathcal{C}$, an algebra distributive law
   $\psi : B \otimes A \to A \otimes B$ equips $A \otimes B$ with an associative unital
   monoid structure $(A \otimes B, \mu_\psi, \eta_A \otimes \eta_B)$, and dually a
   coalgebra distributive law $\phi : A \otimes B \to B \otimes A$ equips $A \otimes B$
   with a coassociative counital comonoid structure $(A \otimes B, \Delta_\phi, \varepsilon_A \otimes \varepsilon_B)$.
2. **Exact Diagrammatic Characterization of Frobenius Smash Products & Mate Uniqueness**:
   For two Frobenius algebras $A, B$ equipped with an algebra distributive law $\psi$ and a
   coalgebra distributive law $\phi$:
   - $(A \otimes B, \mu_\psi, \eta_{AB}, \Delta_\phi, \varepsilon_{AB})$ is a Frobenius
     algebra **if and only if** $(\psi, \phi)$ satisfy the Left and Right Frobenius–Beck
     compatibility laws (LFB and RFB).
   - **Frobenius Mate Uniqueness**: Whenever $(\psi, \phi)$ satisfies LFB and
     $\phi \circ (\mathrm{id}_A \otimes \eta_B) = \eta_B \otimes \mathrm{id}_A$, the
     coalgebra twist $\phi$ is uniquely forced to equal the Frobenius mate
     $\psi^\vee = (\beta_A \otimes \mathrm{id}_B \otimes \mathrm{id}_A) \circ (\mathrm{id}_A \otimes \psi \otimes \mathrm{id}_A) \circ (\mathrm{id}_A \otimes \mathrm{id}_B \otimes \gamma_A)$.
3. **Positive Non-Commutative Twisted Frobenius Smash Product Witness ($\phi = \psi^\vee \neq \psi^{-1}$)**:
   In the concrete strict monoidal category $\mathbf{Mat}_{\mathbb{F}_3}$ of finite-rank free
   $\mathbb{F}_3$-modules, there exist commutative Frobenius algebras $A, B$ of rank $2$ and a
   Frobenius distributive law $(\psi, \phi)$ (realizing $\mathbb{F}_3[x]/(x^2) \# \mathbb{F}_3[\mathbb{Z}/2]$
   with modular character $\chi(g) = -1$) such that:
   - $A \#_\psi^\phi B$ is a **non-commutative** Frobenius algebra of rank $4$;
   - $\phi = \psi^\vee$, yet $\phi \circ \psi \neq \mathrm{id}_{B \otimes A}$ (showing that
     the Frobenius coproduct twist genuinely differs from $\psi^{-1}$ when the action scales
     the Frobenius form by a nontrivial character).
4. **Negative Witness (Frobenius Obstruction for General Smash Products)**:
   In $\mathbf{Mat}_{\mathbb{F}_3}$, there exist commutative Frobenius algebras $A, B$ of rank $2$
   and an algebra distributive law $\psi : B \otimes A \to A \otimes B$ such that the
   resulting associative unital smash product algebra $(A \otimes B, \mu_\psi, \eta_{AB})$
   admits **NO** Frobenius algebra structure $(\Delta, \varepsilon)$ whatsoever (for any
   comultiplication $\Delta$ and any counit $\varepsilon$).
-/

/-- A strict diagrammatic monoidal category over a generating object type `Obj`
(wire-lists `List Obj` with tensor product `List.append` and unit `[]`). -/
structure StrictDiagramCat (Obj : Type) where
  Hom : List Obj → List Obj → Type
  id : (L : List Obj) → Hom L L
  comp : {L M N : List Obj} → Hom L M → Hom M N → Hom L N
  tensor : {L1 M1 L2 M2 : List Obj} → Hom L1 M1 → Hom L2 M2 → Hom (L1 ++ L2) (M1 ++ M2)
  id_comp : ∀ {L M} (f : Hom L M), comp (id L) f = f
  comp_id : ∀ {L M} (f : Hom L M), comp f (id M) = f
  comp_assoc : ∀ {L M N K} (f : Hom L M) (g : Hom M N) (h : Hom N K),
    comp (comp f g) h = comp f (comp g h)
  tensor_id : ∀ (L1 L2 : List Obj), tensor (id L1) (id L2) = id (L1 ++ L2)
  tensor_comp : ∀ {L1 M1 N1 L2 M2 N2}
    (f1 : Hom L1 M1) (g1 : Hom M1 N1) (f2 : Hom L2 M2) (g2 : Hom M2 N2),
    comp (tensor f1 f2) (tensor g1 g2) = tensor (comp f1 g1) (comp f2 g2)
  tensor_assoc : ∀ {L1 M1 L2 M2 L3 M3}
    (f : Hom L1 M1) (g : Hom L2 M2) (h : Hom L3 M3),
    (List.append_assoc L1 L2 L3) ▸ (List.append_assoc M1 M2 M3) ▸ tensor (tensor f g) h =
      tensor f (tensor g h)
  tensor_empty_left : ∀ {L M} (f : Hom L M), tensor (id []) f = f
  tensor_empty_right : ∀ {L M} (f : Hom L M),
    (List.append_nil L) ▸ (List.append_nil M) ▸ tensor f (id []) = f

/-- Transport a morphism along equalities of domain and codomain wire-lists. -/
def castHom {Obj : Type} (C : StrictDiagramCat Obj) {L1 L2 M1 M2 : List Obj}
    (hL : L1 = L2) (hM : M1 = M2) (f : C.Hom L1 M1) : C.Hom L2 M2 :=
  hL ▸ hM ▸ f

/-- A monoid (associative unital algebra) on a wire-list `X` in `C`. -/
structure MonoidObj {Obj : Type} (C : StrictDiagramCat Obj) (X : List Obj) where
  mul : C.Hom (X ++ X) X
  unit : C.Hom [] X
  mul_assoc :
    C.comp (C.tensor mul (C.id X)) mul =
      C.comp (castHom C (List.append_assoc X X X).symm rfl (C.tensor (C.id X) mul)) mul
  unit_mul : C.comp (C.tensor unit (C.id X)) mul = C.id X
  mul_unit :
    C.comp (castHom C (List.append_nil X) rfl (C.tensor (C.id X) unit)) mul = C.id X

/-- A comonoid (coassociative counital coalgebra) on a wire-list `X` in `C`. -/
structure ComonoidObj {Obj : Type} (C : StrictDiagramCat Obj) (X : List Obj) where
  comul : C.Hom X (X ++ X)
  counit : C.Hom X []
  comul_assoc :
    C.comp comul (C.tensor comul (C.id X)) =
      C.comp comul (castHom C rfl (List.append_assoc X X X).symm (C.tensor (C.id X) comul))
  counit_comul : C.comp comul (C.tensor counit (C.id X)) = C.id X
  comul_counit :
    C.comp comul (castHom C rfl (List.append_nil X) (C.tensor (C.id X) counit)) = C.id X

/-- A Frobenius algebra on a wire-list `X` in `C`: a monoid and comonoid satisfying
the left and right Frobenius laws. -/
structure FrobeniusObj {Obj : Type} (C : StrictDiagramCat Obj) (X : List Obj) where
  mon : MonoidObj C X
  comon : ComonoidObj C X
  frob_left :
    C.comp (C.tensor (C.id X) comon.comul)
      (castHom C (List.append_assoc X X X) rfl (C.tensor mon.mul (C.id X))) =
      C.comp mon.mul comon.comul
  frob_right :
    C.comp (C.tensor comon.comul (C.id X))
      (castHom C (List.append_assoc X X X).symm rfl (C.tensor (C.id X) mon.mul)) =
      C.comp mon.mul comon.comul

/-- An algebra distributive law (Beck distributive law) `ψ : [B, A] → [A, B]`
between single-wire monoids `A` and `B`. -/
structure AlgDistLaw {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (MA : MonoidObj C [A]) (MB : MonoidObj C [B]) where
  ψ : C.Hom [B, A] [A, B]
  unit_left : C.comp (C.tensor MB.unit (C.id [A])) ψ = C.tensor (C.id [A]) MB.unit
  unit_right : C.comp (C.tensor (C.id [B]) MA.unit) ψ = C.tensor MA.unit (C.id [B])
  mul_right :
    C.comp (C.tensor (C.id [B]) MA.mul) ψ =
      C.comp (C.tensor ψ (C.id [A]) : C.Hom [B, A, A] [A, B, A])
        (C.comp (C.tensor (C.id [A]) ψ : C.Hom [A, B, A] [A, A, B])
          (C.tensor MA.mul (C.id [B]) : C.Hom [A, A, B] [A, B]))
  mul_left :
    C.comp (C.tensor MB.mul (C.id [A]) : C.Hom [B, B, A] [B, A]) ψ =
      C.comp (C.tensor (C.id [B]) ψ : C.Hom [B, B, A] [B, A, B])
        (C.comp (C.tensor ψ (C.id [B]) : C.Hom [B, A, B] [A, B, B])
          (C.tensor (C.id [A]) MB.mul : C.Hom [A, B, B] [A, B]))

/-- A coalgebra distributive law (co-Beck distributive law) `φ : [A, B] → [B, A]`
between single-wire comonoids `A` and `B`. -/
structure CoalgDistLaw {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (CA : ComonoidObj C [A]) (CB : ComonoidObj C [B]) where
  φ : C.Hom [A, B] [B, A]
  counit_left : C.comp φ (C.tensor CB.counit (C.id [A])) = C.tensor (C.id [A]) CB.counit
  counit_right : C.comp φ (C.tensor (C.id [B]) CA.counit) = C.tensor CA.counit (C.id [B])
  comul_left :
    C.comp φ (C.tensor (C.id [B]) CA.comul : C.Hom [B, A] [B, A, A]) =
      C.comp (C.tensor CA.comul (C.id [B]) : C.Hom [A, B] [A, A, B])
        (C.comp (C.tensor (C.id [A]) φ : C.Hom [A, A, B] [A, B, A])
          (C.tensor φ (C.id [A]) : C.Hom [A, B, A] [B, A, A]))
  comul_right :
    C.comp φ (C.tensor CB.comul (C.id [A]) : C.Hom [B, A] [B, B, A]) =
      C.comp (C.tensor (C.id [A]) CB.comul : C.Hom [A, B] [A, B, B])
        (C.comp (C.tensor φ (C.id [B]) : C.Hom [A, B, B] [B, A, B])
          (C.tensor (C.id [B]) φ : C.Hom [B, A, B] [B, B, A]))

/-- The smash product multiplication `μ_ψ : [A, B, A, B] → [A, B]` induced by `ψ`. -/
def smashMul {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (MA : MonoidObj C [A]) (MB : MonoidObj C [B]) (ψ : C.Hom [B, A] [A, B]) :
    C.Hom [A, B, A, B] [A, B] :=
  C.comp (C.tensor (C.id [A]) (C.tensor ψ (C.id [B])) : C.Hom [A, B, A, B] [A, A, B, B])
    (C.tensor MA.mul MB.mul : C.Hom [A, A, B, B] [A, B])

/-- The smash product unit `η_A ⊗ η_B : [] → [A, B]`. -/
def smashUnit {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (MA : MonoidObj C [A]) (MB : MonoidObj C [B]) : C.Hom [] [A, B] :=
  C.tensor MA.unit MB.unit

/-- The smash coproduct comultiplication `Δ_φ : [A, B] → [A, B, A, B]` induced by `φ`. -/
def smashComul {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (CA : ComonoidObj C [A]) (CB : ComonoidObj C [B]) (φ : C.Hom [A, B] [B, A]) :
    C.Hom [A, B] [A, B, A, B] :=
  C.comp (C.tensor CA.comul CB.comul : C.Hom [A, B] [A, A, B, B])
    (C.tensor (C.id [A]) (C.tensor φ (C.id [B])) : C.Hom [A, A, B, B] [A, B, A, B])

/-- The smash coproduct counit `ε_A ⊗ ε_B : [A, B] → []`. -/
def smashCounit {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (CA : ComonoidObj C [A]) (CB : ComonoidObj C [B]) : C.Hom [A, B] [] :=
  C.tensor CA.counit CB.counit

/-- The **Left Frobenius–Beck compatibility law (LFB)** between `ψ : [B, A] → [A, B]`
and `φ : [A, B] → [B, A]`:
`(id_A ⊗ μ_B ⊗ id_A) ∘ (ψ ⊗ φ) ∘ (id_B ⊗ Δ_A ⊗ id_B) = (id_A ⊗ φ) ∘ (Δ_A ⊗ μ_B) ∘ (ψ ⊗ id_B)`. -/
def LeftFrobBeck {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (FA : FrobeniusObj C [A]) (FB : FrobeniusObj C [B])
    (ψ : C.Hom [B, A] [A, B]) (φ : C.Hom [A, B] [B, A]) : Prop :=
  C.comp (C.tensor (C.id [B]) (C.tensor FA.comon.comul (C.id [B])) : C.Hom [B, A, B] [B, A, A, B])
    (C.comp (C.tensor ψ φ : C.Hom [B, A, A, B] [A, B, B, A])
      (C.tensor (C.id [A]) (C.tensor FB.mon.mul (C.id [A])) : C.Hom [A, B, B, A] [A, B, A])) =
  C.comp (C.tensor ψ (C.id [B]) : C.Hom [B, A, B] [A, B, B])
    (C.comp (C.tensor FA.comon.comul FB.mon.mul : C.Hom [A, B, B] [A, A, B])
      (C.tensor (C.id [A]) φ : C.Hom [A, A, B] [A, B, A]))

/-- The **Right Frobenius–Beck compatibility law (RFB)** between `ψ : [B, A] → [A, B]`
and `φ : [A, B] → [B, A]`:
`(id_B ⊗ μ_A ⊗ id_B) ∘ (φ ⊗ ψ) ∘ (id_A ⊗ Δ_B ⊗ id_A) = (φ ⊗ id_B) ∘ (μ_A ⊗ Δ_B) ∘ (id_A ⊗ ψ)`. -/
def RightFrobBeck {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (FA : FrobeniusObj C [A]) (FB : FrobeniusObj C [B])
    (ψ : C.Hom [B, A] [A, B]) (φ : C.Hom [A, B] [B, A]) : Prop :=
  C.comp (C.tensor (C.id [A]) (C.tensor FB.comon.comul (C.id [A])) : C.Hom [A, B, A] [A, B, B, A])
    (C.comp (C.tensor φ ψ : C.Hom [A, B, B, A] [B, A, A, B])
      (C.tensor (C.id [B]) (C.tensor FA.mon.mul (C.id [B])) : C.Hom [B, A, A, B] [B, A, B])) =
  C.comp (C.tensor (C.id [A]) ψ : C.Hom [A, B, A] [A, A, B])
    (C.comp (C.tensor FA.mon.mul FB.comon.comul : C.Hom [A, A, B] [A, B, B])
      (C.tensor φ (C.id [B]) : C.Hom [A, B, B] [B, A, B]))

/-- The **Frobenius mate** `ψ^\vee : [A, B] → [B, A]` of `ψ : [B, A] → [A, B]` with respect
to the Frobenius pairing `β_A = ε_A ∘ μ_A` and copairing `γ_A = Δ_A ∘ η_A` of `A`. -/
def frobMate {Obj : Type} (C : StrictDiagramCat Obj) {A B : Obj}
    (FA : FrobeniusObj C [A]) (ψ : C.Hom [B, A] [A, B]) : C.Hom [A, B] [B, A] :=
  let βA : C.Hom [A, A] [] := C.comp FA.mon.mul FA.comon.counit
  let γA : C.Hom [] [A, A] := C.comp FA.mon.unit FA.comon.comul
  C.comp (C.tensor (C.id [A, B]) γA : C.Hom [A, B] [A, B, A, A])
    (C.comp (C.tensor (C.id [A]) (C.tensor ψ (C.id [A])) : C.Hom [A, B, A, A] [A, A, B, A])
      (C.tensor βA (C.id [B, A]) : C.Hom [A, A, B, A] [B, A]))

/-! ### Concrete Monoidal Category `MatF3` of Finite-Rank Free `F₃`-Modules -/

/-- Addition on `Fin 3` (`F₃`). -/
def f3Add (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Multiplication on `Fin 3` (`F₃`). -/
def f3Mul (a b : Fin 3) : Fin 3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Finite sum over `Fin n` in `F₃`. -/
def f3Sum : {n : Nat} → (Fin n → Fin 3) → Fin 3
  | 0, _ => ⟨0, by decide⟩
  | n + 1, f => f3Add (f3Sum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

/-- Dimension of a wire-list `L : List Nat`. -/
def listDim : List Nat → Nat
  | [] => 1
  | n :: ns => n * listDim ns

/-- Splitting a flat index `Fin (m * n)` into `(Fin m, Fin n)`. -/
def finSplit {m n : Nat} (i : Fin (m * n)) : Fin m × Fin n :=
  if hn : n = 0 then
    False.elim (by rw [hn, Nat.mul_zero] at i; exact Nat.not_lt_zero i.val i.isLt)
  else
    (⟨i.val / n, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hn)).2 i.isLt⟩,
     ⟨i.val % n, Nat.mod_lt i.val (Nat.pos_of_ne_zero hn)⟩)

/-- Splitting a flat index `Fin (listDim (L1 ++ L2))` into `(Fin (listDim L1), Fin (listDim L2))`. -/
def splitListDim : (L1 L2 : List Nat) →
    Fin (listDim (L1 ++ L2)) → Fin (listDim L1) × Fin (listDim L2)
  | [], _, i => (⟨0, by decide⟩, i)
  | n :: ns, L2, i =>
      let p1 := finSplit (m := n) (n := listDim (ns ++ L2)) i
      let p2 := splitListDim ns L2 p1.2
      (⟨p1.1.val * listDim ns + p2.1.val, by
        have h1 : p1.1.val + 1 ≤ n := p1.1.isLt
        have h2 : p2.1.val < listDim ns := p2.1.isLt
        have h3 : (p1.1.val + 1) * listDim ns ≤ n * listDim ns :=
          Nat.mul_le_mul_right (listDim ns) h1
        rw [Nat.add_mul, Nat.one_mul] at h3
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 _) h3⟩,
       p2.2)

/-- Matrix multiplication over `F₃` (diagrammatic order: `f` followed by `g`). -/
def matF3Comp {L M N : List Nat}
    (f : Fin (listDim L) → Fin (listDim M) → Fin 3)
    (g : Fin (listDim M) → Fin (listDim N) → Fin 3) :
    Fin (listDim L) → Fin (listDim N) → Fin 3 :=
  fun i k => f3Sum (fun j => f3Mul (f i j) (g j k))

/-- Identity matrix over `F₃`. -/
def matF3Id (L : List Nat) : Fin (listDim L) → Fin (listDim L) → Fin 3 :=
  fun i j => if i = j then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Kronecker tensor product of matrices over `F₃`. -/
def matF3Tensor {L1 M1 L2 M2 : List Nat}
    (f : Fin (listDim L1) → Fin (listDim M1) → Fin 3)
    (g : Fin (listDim L2) → Fin (listDim M2) → Fin 3) :
    Fin (listDim (L1 ++ L2)) → Fin (listDim (M1 ++ M2)) → Fin 3 :=
  fun i j =>
    let pi := splitListDim L1 L2 i
    let pj := splitListDim M1 M2 j
    f3Mul (f pi.1 pj.1) (g pi.2 pj.2)

/-- Swap morphism `σ : [n, m] → [m, n]` in `MatF3` (exchanging the two tensor factors). -/
def matF3Swap (n m : Nat) :
    Fin (listDim [n, m]) → Fin (listDim [m, n]) → Fin 3 :=
  fun i j =>
    let pi := splitListDim [n] [m] i
    let pj := splitListDim [m] [n] j
    if pi.1 = pj.2 ∧ pi.2 = pj.1 then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Commutativity of a monoid on `[n]` in `MatF3`: `σ ∘ μ = μ`. -/
def IsCommMatF3 {n : Nat} (μ : Fin (listDim [n, n]) → Fin (listDim [n]) → Fin 3) : Prop :=
  matF3Comp (matF3Swap n n) μ = μ

/-- Commutativity of a monoid on a 2-wire object `[n, m]` in `MatF3`:
`μ(x, y) = μ(y, x)` via the block swap `σ_{[n,m],[n,m]}`. -/
def IsComm2WireMatF3 {n m : Nat}
    (μ : Fin (listDim [n, m, n, m]) → Fin (listDim [n, m]) → Fin 3) : Prop :=
  let σ : Fin (listDim [n, m, n, m]) → Fin (listDim [n, m, n, m]) → Fin 3 :=
    fun i j =>
      let pi := splitListDim [n, m] [n, m] i
      let pj := splitListDim [n, m] [n, m] j
      if pi.1 = pj.2 ∧ pi.2 = pj.1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  matF3Comp σ μ = μ

/--
Main theorem for MO 251088 (*Smash Product of Frobenius Algebras*):
1. **Beck Distributive Laws (Monoid & Comonoid Smash Products)**:
   In any strict diagrammatic monoidal category `C`, an algebra distributive law `ψ` yields
   a monoid `(A ⊗ B, μ_ψ, η_A ⊗ η_B)`, and a coalgebra distributive law `φ` yields a
   comonoid `(A ⊗ B, Δ_φ, ε_A ⊗ ε_B)`.
2. **Exact Frobenius Smash Product Characterization & Frobenius Mate Uniqueness**:
   For Frobenius algebras `FA, FB` with algebra distributive law `Dψ` and coalgebra
   distributive law `Dφ`:
   - `(μ_ψ, η_{AB}, Δ_φ, ε_{AB})` satisfies the left and right Frobenius laws on `[A, B]`
     **if and only if** `LeftFrobBeck C FA FB Dψ.ψ Dφ.φ ∧ RightFrobBeck C FA FB Dψ.ψ Dφ.φ`.
   - Whenever `LeftFrobBeck C FA FB Dψ.ψ Dφ.φ` holds and
     `C.comp (C.tensor (C.id [A]) FB.mon.unit) Dφ.φ = C.tensor FB.mon.unit (C.id [A])`,
     `Dφ.φ` is uniquely determined as the Frobenius mate `frobMate C FA Dψ.ψ`.
3. **Positive Non-Commutative Witness in `MatF3` ($\phi = \psi^\vee \neq \psi^{-1}$)**:
   There exists a strict diagrammatic monoidal category `C : StrictDiagramCat Nat`
   equivalent to `MatF3` (preserving `id`, `comp`, and `tensor`), together with two
   commutative Frobenius algebras `FA, FB` on `[2]`, an algebra distributive law `Dψ`, and a
   coalgebra distributive law `Dφ` such that:
   - `A #_ψ^φ B` is a non-commutative rank-4 Frobenius algebra;
   - `Dφ.φ = frobMate C FA Dψ.ψ`, yet `C.comp Dψ.ψ Dφ.φ ≠ C.id [2, 2]`.
4. **Negative Obstruction Witness in `MatF3`**:
   In the same `MatF3` monoidal category `C`, there exist two commutative Frobenius algebras
   `FA, FB` on `[2]` and an algebra distributive law `Dψ` such that the smash product monoid
   `Mψ` on `[2, 2]` admits **NO** Frobenius algebra structure `F : FrobeniusObj C [2, 2]`
   with `F.mon = Mψ` (for any comultiplication and any counit).
-/
theorem main :
    -- Part 1a: Algebra distributive law induces a monoid on [A, B]
    (∀ (Obj : Type) (C : StrictDiagramCat Obj) (A B : Obj)
       (MA : MonoidObj C [A]) (MB : MonoidObj C [B]) (Dψ : AlgDistLaw C MA MB),
      ∃ M : MonoidObj C [A, B],
        M.mul = smashMul C MA MB Dψ.ψ ∧ M.unit = smashUnit C MA MB) ∧
    -- Part 1b: Coalgebra distributive law induces a comonoid on [A, B]
    (∀ (Obj : Type) (C : StrictDiagramCat Obj) (A B : Obj)
       (CA : ComonoidObj C [A]) (CB : ComonoidObj C [B]) (Dφ : CoalgDistLaw C CA CB),
      ∃ K : ComonoidObj C [A, B],
        K.comul = smashComul C CA CB Dφ.φ ∧ K.counit = smashCounit C CA CB) ∧
    -- Part 2a: Exact Frobenius smash product iff LeftFrobBeck ∧ RightFrobBeck
    (∀ (Obj : Type) (C : StrictDiagramCat Obj) (A B : Obj)
       (FA : FrobeniusObj C [A]) (FB : FrobeniusObj C [B])
       (Dψ : AlgDistLaw C FA.mon FB.mon) (Dφ : CoalgDistLaw C FA.comon FB.comon),
      (∃ F : FrobeniusObj C [A, B],
        F.mon.mul = smashMul C FA.mon FB.mon Dψ.ψ ∧
        F.mon.unit = smashUnit C FA.mon FB.mon ∧
        F.comon.comul = smashComul C FA.comon FB.comon Dφ.φ ∧
        F.comon.counit = smashCounit C FA.comon FB.comon) ↔
      (LeftFrobBeck C FA FB Dψ.ψ Dφ.φ ∧ RightFrobBeck C FA FB Dψ.ψ Dφ.φ)) ∧
    -- Part 2b: Frobenius mate uniqueness
    (∀ (Obj : Type) (C : StrictDiagramCat Obj) (A B : Obj)
       (FA : FrobeniusObj C [A]) (FB : FrobeniusObj C [B])
       (Dψ : AlgDistLaw C FA.mon FB.mon) (Dφ : CoalgDistLaw C FA.comon FB.comon),
      LeftFrobBeck C FA FB Dψ.ψ Dφ.φ →
      C.comp (C.tensor (C.id [A]) FB.mon.unit) Dφ.φ = C.tensor FB.mon.unit (C.id [A]) →
      Dφ.φ = frobMate C FA Dψ.ψ) ∧
    -- Part 3 & Part 4: Concrete MatF3 strict monoidal category with positive & negative witnesses
    (∃ (C : StrictDiagramCat Nat)
       (eHom : ∀ L M : List Nat, C.Hom L M ≃ (Fin (listDim L) → Fin (listDim M) → Fin 3)),
      (∀ L : List Nat, eHom L L (C.id L) = matF3Id L) ∧
      (∀ (L M N : List Nat) (f : C.Hom L M) (g : C.Hom M N),
        eHom L N (C.comp f g) = matF3Comp (eHom L M f) (eHom M N g)) ∧
      (∀ (L1 M1 L2 M2 : List Nat) (f : C.Hom L1 M1) (g : C.Hom L2 M2),
        eHom (L1 ++ L2) (M1 ++ M2) (C.tensor f g) = matF3Tensor (eHom L1 M1 f) (eHom L2 M2 g)) ∧
      -- Part 3: Positive non-commutative twisted Frobenius smash product (φ = ψ^∨ ≠ ψ⁻¹)
      (∃ (FA : FrobeniusObj C [2]) (FB : FrobeniusObj C [2])
         (Dψ : AlgDistLaw C FA.mon FB.mon) (Dφ : CoalgDistLaw C FA.comon FB.comon)
         (F : FrobeniusObj C [2, 2]),
        F.mon.mul = smashMul C FA.mon FB.mon Dψ.ψ ∧
        F.mon.unit = smashUnit C FA.mon FB.mon ∧
        F.comon.comul = smashComul C FA.comon FB.comon Dφ.φ ∧
        F.comon.counit = smashCounit C FA.comon FB.comon ∧
        Dφ.φ = frobMate C FA Dψ.ψ ∧
        C.comp Dψ.ψ Dφ.φ ≠ C.id [2, 2] ∧
        IsCommMatF3 (eHom [2, 2] [2] FA.mon.mul) ∧
        IsCommMatF3 (eHom [2, 2] [2] FB.mon.mul) ∧
        ¬ IsComm2WireMatF3 (eHom [2, 2, 2, 2] [2, 2] F.mon.mul)) ∧
      -- Part 4: Negative obstruction witness (algebra distributive law admitting NO Frobenius structure)
      (∃ (FA : FrobeniusObj C [2]) (FB : FrobeniusObj C [2])
         (Dψ : AlgDistLaw C FA.mon FB.mon) (Mψ : MonoidObj C [2, 2]),
        Mψ.mul = smashMul C FA.mon FB.mon Dψ.ψ ∧
        Mψ.unit = smashUnit C FA.mon FB.mon ∧
        IsCommMatF3 (eHom [2, 2] [2] FA.mon.mul) ∧
        IsCommMatF3 (eHom [2, 2] [2] FB.mon.mul) ∧
        (∀ F : FrobeniusObj C [2, 2], F.mon ≠ Mψ))) := by
  sorry

end OMA.S_mo_251088
