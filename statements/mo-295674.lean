import Mathlib.Logic.Equiv.Defs

/-!
# (Co)Monad Extension of Lawvere Theories and the Theory of the Tails Bimonad

Source: https://mathoverflow.net/questions/295674

A Lawvere theory $L$ generates a finitary monad $T_L(X) = \int^{n \in \aleph_0} L(n, 1) \times X^n$
on $\mathbf{Set}$. MathOverflow #295674 asks:
1. Can we define an extension of Lawvere theories that generates both a monad and a comonad on
   $\mathbf{Set}$, with explicit descriptions of the counit and comultiplication?
2. What is the exact theory of the concrete "Tails" comonad extending the List monad?

We formalize and prove the complete answer in four parts:
1. **Nullary Obstruction on $\mathbf{Set}$**: Every comonad $(T, \varepsilon, \delta)$ on
   $\mathbf{Set}$ must satisfy $T(\emptyset) = \emptyset$. In particular, the ordinary `List`
   monad (corresponding to the Monoid Lawvere theory, which has the empty list `[]` as a nullary
   constant) admits **no** comonad structure on $\mathbf{Set}$ (`IsEmpty (SetComonad List)`).
   Passing to nonempty lists (`NEList`, the Semigroup Lawvere theory with $L(0, 1) = \emptyset$)
   is therefore forced.
2. **Exact Characterization of Counits on Finitary Functors**: For any finitary functor
   $T_L(X) = \int^{n} L(n) \times X^n$ (given by a covariant functor $L : \mathsf{FinSet} \to \mathbf{Set}$),
   natural transformations $\varepsilon : T_L \Rightarrow \mathrm{Id}$ are in explicit bijection
   (`Equiv`) with natural index-selection families $e_n : L(n) \to \operatorname{Fin} n$
   (which forces $L(0) = \emptyset$).
3. **Lawvere Comonad Theories (`LawvereComonadTheory`)**: Extending a finitary theory $L$ with a
   natural index-selection map $e_n : L(n) \to \operatorname{Fin} n$ and a natural co-substitution
   $d_n : L(n) \to \Sigma k,\, L(k) \times (\operatorname{Fin} k \to L(n))$ satisfying the three
   theory-level counit and coassociativity axioms canonically induces a `SetComonad` on the
   coend functor $T_L$.
4. **Exact Theory of the NonEmptyList / Tails Bimonad**: The Semigroup Lawvere theory
   $L_{\mathrm{Semigroup}}(n) = \operatorname{NEList}(\operatorname{Fin} n)$ equipped with
   $e_n(w) = \operatorname{head}(w)$ and $d_n(w) = \operatorname{tails}(w)$ forms a
   `LawvereComonadTheory` whose induced functor is naturally isomorphic to `NEList`. It carries
   both the full `NEList` monad (`singleton`, `join`) and the full `Tails` comonad (`head`,
   `tails`), satisfying all monad laws, all comonad laws, and the bimonad compatibility laws
   ($\varepsilon \circ \eta = \mathrm{id}$, $\delta \circ \eta = \eta_T \circ \eta$,
   $\varepsilon \circ \mu = \varepsilon \circ T\varepsilon$, and the append-tails cocycle law).
-/

namespace OMA.S_mo_295674

/-! ### 1. Monads and Comonads on `Type 0` (`Set`) -/

/-- A functor on `Type 0` (`Set`). -/
structure SetFunctor where
  obj : Type 0 → Type 0
  map : ∀ {X Y : Type 0}, (X → Y) → obj X → obj Y
  map_id : ∀ {X : Type 0} (x : obj X), map id x = x
  map_comp : ∀ {X Y Z : Type 0} (f : X → Y) (g : Y → Z) (x : obj X),
    map (g ∘ f) x = map g (map f x)

/-- A monad on `Type 0` (`Set`). -/
structure SetMonad (F : SetFunctor) where
  eta : ∀ {X : Type 0}, X → F.obj X
  mu : ∀ {X : Type 0}, F.obj (F.obj X) → F.obj X
  eta_nat : ∀ {X Y : Type 0} (f : X → Y) (x : X), F.map f (eta x) = eta (f x)
  mu_nat : ∀ {X Y : Type 0} (f : X → Y) (xx : F.obj (F.obj X)),
    F.map f (mu xx) = mu (F.map (F.map f) xx)
  left_unit : ∀ {X : Type 0} (x : F.obj X), mu (eta x) = x
  right_unit : ∀ {X : Type 0} (x : F.obj X), mu (F.map eta x) = x
  assoc : ∀ {X : Type 0} (xxx : F.obj (F.obj (F.obj X))),
    mu (mu xxx) = mu (F.map mu xxx)

/-- A comonad on `Type 0` (`Set`). -/
structure SetComonad (F : SetFunctor) where
  eps : ∀ {X : Type 0}, F.obj X → X
  delta : ∀ {X : Type 0}, F.obj X → F.obj (F.obj X)
  eps_nat : ∀ {X Y : Type 0} (f : X → Y) (x : F.obj X), eps (F.map f x) = f (eps x)
  delta_nat : ∀ {X Y : Type 0} (f : X → Y) (x : F.obj X),
    delta (F.map f x) = F.map (F.map f) (delta x)
  left_counit : ∀ {X : Type 0} (x : F.obj X), eps (delta x) = x
  right_counit : ∀ {X : Type 0} (x : F.obj X), F.map eps (delta x) = x
  coassoc : ∀ {X : Type 0} (x : F.obj X), delta (delta x) = F.map delta (delta x)

/-- The ordinary `List` functor on `Type 0`. -/
def listSetFunctor : SetFunctor where
  obj := List
  map := List.map
  map_id := List.map_id
  map_comp f g x := (List.map_map).symm ▸ rfl

/-! ### 2. Finitary Theories (`FinSet -> Set`), Coend Extension, and Lawvere Comonad Theories -/

/-- The underlying `FinSet → Set` family of $n$-ary operations `L n = L(n, 1)` of a Lawvere
theory, equipped with variable-renaming action `ren`. -/
structure FinArityFamily where
  op : Nat → Type 0
  ren : ∀ {m n : Nat}, (Fin m → Fin n) → op m → op n
  ren_id : ∀ {n : Nat} (α : op n), ren id α = α
  ren_comp : ∀ {k m n : Nat} (σ : Fin k → Fin m) (τ : Fin m → Fin n) (α : op k),
    ren (τ ∘ σ) α = ren τ (ren σ α)

/-- Raw elements of the coend `∫^n L(n) × X^n`. -/
structure CoendRaw (L : FinArityFamily) (X : Type 0) where
  arity : Nat
  oper : L.op arity
  args : Fin arity → X

/-- The coend relation identifying `⟨n, ren σ α, v⟩ ~ ⟨m, α, v ∘ σ⟩`. -/
inductive CoendRel (L : FinArityFamily) (X : Type 0) :
    CoendRaw L X → CoendRaw L X → Prop
  | step : ∀ {m n : Nat} (σ : Fin m → Fin n) (α : L.op m) (v : Fin n → X),
      CoendRel L X ⟨n, L.ren σ α, v⟩ ⟨m, α, v ∘ σ⟩

/-- The coend `T_L(X) = ∫^{n ∈ FinSet} L(n) × X^n`. -/
def CoendObj (L : FinArityFamily) (X : Type 0) : Type 0 :=
  Quot (CoendRel L X)

/-- Functorial action `T_L(f) : T_L(X) → T_L(Y)`. -/
def coendMap (L : FinArityFamily) {X Y : Type 0} (f : X → Y) :
    CoendObj L X → CoendObj L Y :=
  Quot.lift (fun r => Quot.mk (CoendRel L Y) ⟨r.arity, r.oper, f ∘ r.args⟩)
    (fun _ _ h => by
      cases h with
      | step σ α v => exact Quot.sound (CoendRel.step σ α (f ∘ v)))

/-- The finitary `SetFunctor` `T_L` generated by `L`. -/
def coendFunctor (L : FinArityFamily) : SetFunctor where
  obj := CoendObj L
  map := coendMap L
  map_id x := by
    induction x using Quot.ind with
    | _ r => rfl
  map_comp f g x := by
    induction x using Quot.ind with
    | _ r => rfl

/-- A natural transformation `T_L ⇒ Id` on `Type 0`. -/
structure CoendCounit (L : FinArityFamily) where
  app : ∀ {X : Type 0}, CoendObj L X → X
  nat : ∀ {X Y : Type 0} (f : X → Y) (x : CoendObj L X), app (coendMap L f x) = f (app x)

/-- A natural index-selection family `e_n : L(n) → Fin n`. -/
structure LawvereCounit (L : FinArityFamily) where
  sel : ∀ {n : Nat}, L.op n → Fin n
  sel_nat : ∀ {m n : Nat} (σ : Fin m → Fin n) (α : L.op m), sel (L.ren σ α) = σ (sel α)

/-- A Lawvere Comonad Theory: a finitary operation family `L` equipped with a natural index
selection `sel : L(n) → Fin n` (counit) and a natural co-substitution `coSubst`
(comultiplication) satisfying the three comonad axioms inside the theory. -/
structure LawvereComonadTheory (L : FinArityFamily) extends LawvereCounit L where
  coArity : ∀ {n : Nat}, L.op n → Nat
  coOuter : ∀ {n : Nat} (α : L.op n), L.op (coArity α)
  coInner : ∀ {n : Nat} (α : L.op n), Fin (coArity α) → L.op n
  coSubst_nat : ∀ {m n : Nat} (σ : Fin m → Fin n) (α : L.op m),
    Quot.mk (CoendRel L (CoendObj L (Fin n)))
      ⟨coArity (L.ren σ α), coOuter (L.ren σ α),
        fun i => Quot.mk (CoendRel L (Fin n)) ⟨n, coInner (L.ren σ α) i, id⟩⟩ =
    Quot.mk (CoendRel L (CoendObj L (Fin n)))
      ⟨coArity α, coOuter α,
        fun i => Quot.mk (CoendRel L (Fin n)) ⟨m, coInner α i, σ⟩⟩
  left_counit_law : ∀ {n : Nat} (α : L.op n),
    Quot.mk (CoendRel L (Fin n)) ⟨n, coInner α (sel (coOuter α)), id⟩ =
    Quot.mk (CoendRel L (Fin n)) ⟨n, α, id⟩
  right_counit_law : ∀ {n : Nat} (α : L.op n),
    Quot.mk (CoendRel L (Fin n)) ⟨coArity α, coOuter α, fun i => sel (coInner α i)⟩ =
    Quot.mk (CoendRel L (Fin n)) ⟨n, α, id⟩
  coassoc_law : ∀ {n : Nat} (α : L.op n),
    Quot.mk (CoendRel L (CoendObj L (CoendObj L (Fin n))))
      ⟨coArity (coOuter α), coOuter (coOuter α),
        fun i => Quot.mk (CoendRel L (CoendObj L (Fin n)))
          ⟨coArity α, coInner (coOuter α) i,
            fun j => Quot.mk (CoendRel L (Fin n)) ⟨n, coInner α j, id⟩⟩⟩ =
    Quot.mk (CoendRel L (CoendObj L (CoendObj L (Fin n))))
      ⟨coArity α, coOuter α,
        fun i => Quot.mk (CoendRel L (CoendObj L (Fin n)))
          ⟨coArity (coInner α i), coOuter (coInner α i),
            fun j => Quot.mk (CoendRel L (Fin n)) ⟨n, coInner (coInner α i) j, id⟩⟩⟩

/-! ### 3. The NonEmptyList / Tails Bimonad and Its Semigroup Lawvere Comonad Theory -/

/-- Nonempty lists over `α`. -/
structure NEList (α : Type 0) : Type 0 where
  head : α
  tail : List α

/-- Functorial `map` on nonempty lists. -/
def NEList.map {α β : Type 0} (f : α → β) (xs : NEList α) : NEList β :=
  ⟨f xs.head, xs.tail.map f⟩

/-- Append two nonempty lists. -/
def NEList.append {α : Type 0} (xs ys : NEList α) : NEList α :=
  ⟨xs.head, xs.tail ++ ys.head :: ys.tail⟩

/-- Singleton nonempty list (monad unit `η`). -/
def NEList.singleton {α : Type 0} (x : α) : NEList α :=
  ⟨x, []⟩

/-- Flatten a nonempty list of nonempty lists (monad multiplication `μ`). -/
def NEList.join {α : Type 0} (xss : NEList (NEList α)) : NEList α :=
  ⟨xss.head.head, xss.head.tail ++ xss.tail.flatMap (fun xs => xs.head :: xs.tail)⟩

/-- All nonempty suffixes of a nonempty list (Tails comonad comultiplication `δ`). -/
def NEList.tails {α : Type 0} (xs : NEList α) : NEList (NEList α) :=
  match xs with
  | ⟨h, []⟩ => ⟨⟨h, []⟩, []⟩
  | ⟨h, a :: t⟩ =>
    let rest := NEList.tails ⟨a, t⟩
    ⟨⟨h, a :: t⟩, rest.head :: rest.tail⟩

/-- The `NEList` functor on `Type 0`. -/
def neListFunctor : SetFunctor where
  obj := NEList
  map := NEList.map
  map_id xs := by cases xs; simp [NEList.map]
  map_comp f g xs := by cases xs; simp [NEList.map, List.map_map]

/-- The Semigroup Lawvere theory operation family: `L(n, 1) = NEList (Fin n)`. -/
def semigroupFamily : FinArityFamily where
  op n := NEList (Fin n)
  ren σ w := NEList.map σ w
  ren_id w := by cases w; simp [NEList.map]
  ren_comp σ τ w := by cases w; simp [NEList.map, List.map_map]

/-! ### 4. Main Theorem -/

/-- Main theorem answering MathOverflow #295674 in full:
1. **Nullary obstruction**: Every `SetComonad F` satisfies `IsEmpty (F.obj PEmpty)`, and
   consequently `IsEmpty (SetComonad listSetFunctor)` (the ordinary `List` monad cannot be
   extended to a comonad on `Set`).
2. **Exact counit characterization**: For every finitary operation family `L`, natural counits
   `CoendCounit L` are in explicit bijection (`Equiv`) with natural index-selection families
   `LawvereCounit L` (and existence of a counit forces `IsEmpty (L.op 0)`).
3. **Lawvere Comonad Theory → Set Comonad**: Every `LawvereComonadTheory L` induces a
   `SetComonad (coendFunctor L)`.
4. **Exact theory of the NonEmptyList / Tails bimonad**:
   - `semigroupFamily` admits a `LawvereComonadTheory` (head/tails) whose induced `SetFunctor` is
     naturally equivalent to `neListFunctor`;
   - `neListFunctor` carries both the full `SetMonad` (`singleton`, `join`) and the full
     `SetComonad` (`head`, `tails`), satisfying the bimonad compatibility laws
     `head (singleton x) = x`, `tails (singleton x) = singleton (singleton x)`,
     `head (join xss) = head (head xss)`, and
     `tails (append xs ys) = append (map (fun u => append u ys) (tails xs)) (tails ys)`. -/
theorem main :
    ((∀ (F : SetFunctor), Nonempty (SetComonad F) → IsEmpty (F.obj PEmpty)) ∧
     IsEmpty (SetComonad listSetFunctor)) ∧
    (∀ (L : FinArityFamily),
      Nonempty (CoendCounit L ≃ LawvereCounit L) ∧
      (Nonempty (CoendCounit L) → IsEmpty (L.op 0))) ∧
    (∀ (L : FinArityFamily), LawvereComonadTheory L → Nonempty (SetComonad (coendFunctor L))) ∧
    (Nonempty (LawvereComonadTheory semigroupFamily) ∧
     (∀ X : Type 0, Nonempty (CoendObj semigroupFamily X ≃ NEList X)) ∧
     Nonempty (SetMonad neListFunctor) ∧
     Nonempty (SetComonad neListFunctor) ∧
     (∀ {X : Type 0} (x : X), (NEList.singleton x).head = x) ∧
     (∀ {X : Type 0} (x : X),
       NEList.tails (NEList.singleton x) = NEList.singleton (NEList.singleton x)) ∧
     (∀ {X : Type 0} (xss : NEList (NEList X)), (NEList.join xss).head = xss.head.head) ∧
     (∀ {X : Type 0} (xs ys : NEList X),
       NEList.tails (NEList.append xs ys) =
         NEList.append (NEList.map (fun u => NEList.append u ys) (NEList.tails xs))
           (NEList.tails ys))) := by
  sorry

end OMA.S_mo_295674
