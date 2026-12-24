import Mathlib.Init

/-!
# ZF + "Every Suslin Set of Reals Is $\mathbf{\Sigma}^1_2$" (mo-302977)

We formalize the descriptive set theory of $\kappa$-Suslin sets of reals
(elements of the Baire space $\omega^\omega$), the projective classes
$\mathbf{\Sigma}^1_1$, $\mathbf{\Pi}^1_1$, and $\mathbf{\Sigma}^1_2$,
Shoenfield's tree representation theorem via countable Brouwer ordinals,
and the structural and metamathematical consequences of the theory
$(\ast) := \text{``every Suslin set of reals is } \mathbf{\Sigma}^1_2\text{''}$.

Main results assembled in `OMA.S_mo_302977.main` (all constructively,
without `Classical.choice`):
1. **$\kappa$-Suslin Sets & Closed-Projection Equivalence**:
   - Equivalence between projections of trees on $\omega \times \kappa$ and
     projections of closed subsets of $\omega^\omega \times \kappa^\omega$;
   - Monotonicity along injections $\kappa \hookrightarrow \lambda$, closure
     under finite intersections ($\kappa_1 \times \kappa_2$) and finite unions
     ($\kappa_1 \oplus \kappa_2$);
   - Every $\kappa$-indexed well-ordered set of reals is $\kappa$-Suslin;
     in particular, if $\omega^\omega$ admits a surjection from $\kappa$,
     every set of reals is $\kappa$-Suslin.
2. **Projective Hierarchy, Universal $\mathbf{\Sigma}^1_2$ Set, and
   Inconsistency of $(\ast)$ with $\mathrm{WO}(\mathbb{R})$ / AC**:
   - Explicit inclusions $\mathbf{\Sigma}^1_1 \subseteq \mathbf{\Sigma}^1_2$
     and $\mathbf{\Pi}^1_1 \subseteq \mathbf{\Sigma}^1_2$;
   - Explicit universal $\mathbf{\Sigma}^1_2$ relation `univSigma12` coding
     every $\mathbf{\Sigma}^1_2$ set by a single real $c \in \omega^\omega$;
   - Diagonal non-$\mathbf{\Sigma}^1_2$ set `diagPi12 x := ¬ univSigma12 x x`;
   - For any $\kappa$, `TheoryStar κ` (every $\kappa$-Suslin set is
     $\mathbf{\Sigma}^1_2$) refutes any surjection $\kappa \twoheadrightarrow \omega^\omega$
     (hence $(\ast)$ is inconsistent with AC / well-orderability of $\mathbb{R}$)
     and refutes any $\kappa$-indexing of any non-$\mathbf{\Sigma}^1_2$ set.
3. **Shoenfield Tree Representation via Countable Brouwer Ordinals `WOrd`**:
   - Well-foundedness of the transitive subterm order `WOrdLt` on `WOrd`;
   - For every decidable tree `T` on $\omega^3$, the explicit Shoenfield tree
     `shoenfieldTree T : Tree (Nat × WOrd)` represents the well-founded
     projection `{x | ∃ y, WellFounded (treeStep T x y)}` as a
     $(\omega \times \mathrm{WOrd})$-Suslin set, and every branch yields
     $\mathbf{\Sigma}^1_2$ membership `∃ y, ¬ ∃ z, IsDecBranch3 T x y z`.
4. **Sharpness of $(\ast)$ Across Cardinals**:
   - Every decidable $1$-Suslin (`Unit`) and $\omega$-Suslin (`Nat`) set is
     $\mathbf{\Sigma}^1_2$ unconditionally;
   - Yet `¬ TheoryStar Real`, showing the exact threshold where $(\ast)$ fails
     once $\kappa$ surjects onto $\omega^\omega$.
-/

namespace OMA.S_mo_302977

/-! ### 1. Baire Space, Trees, Closed Subsets, and $\kappa$-Suslin Sets -/

/-- A real number in the Baire space $\omega^\omega$. -/
abbrev Real : Type := Nat → Nat

/-- A tree on $\omega \times \kappa$: a prefix-closed family of finite sequences
    of pairs in `Nat × κ`. -/
structure Tree (κ : Type) where
  mem : ∀ n : Nat, (Fin n → Nat × κ) → Prop
  prefix_closed : ∀ n (s : Fin (n + 1) → Nat × κ),
    mem (n + 1) s → mem n (fun i => s (Fin.castSucc i))

/-- An infinite branch `(x, f)` through a tree `T : Tree κ`. -/
def IsBranch {κ : Type} (T : Tree κ) (x : Real) (f : Nat → κ) : Prop :=
  ∀ n : Nat, T.mem n (fun i => (x i.val, f i.val))

/-- Projection of the body `[T]` onto the Baire space $\omega^\omega$. -/
def treeProj {κ : Type} (T : Tree κ) (x : Real) : Prop :=
  ∃ f : Nat → κ, IsBranch T x f

/-- A set of reals is $\kappa$-Suslin iff it is the projection of a tree on
    $\omega \times \kappa$. -/
def IsKappaSuslin (κ : Type) (A : Real → Prop) : Prop :=
  ∃ T : Tree κ, ∀ x : Real, A x ↔ treeProj T x

/-- Closedness of a subset `F ⊆ ω^ω × κ^ω` in the product topology (where
    $\omega$ and $\kappa$ carry the discrete topology). -/
def IsClosedProd (κ : Type) (F : Real → (Nat → κ) → Prop) : Prop :=
  ∀ (x : Real) (f : Nat → κ),
    (∀ n : Nat, ∃ (y : Real) (g : Nat → κ),
      (∀ i : Fin n, y i.val = x i.val ∧ g i.val = f i.val) ∧ F y g) →
    F x f

/-- A set of reals `A` is indexed by `κ` (well-ordered when `κ` is a
    well-ordered ordinal). -/
def IsWellOrderedIndexed (κ : Type) (A : Real → Prop) : Prop :=
  ∃ enum : κ → Real, ∀ x : Real, A x ↔ ∃ α : κ, enum α = x

/-! ### 2. Decidable Trees on $\omega^2$ and $\omega^3$, and Projective Classes -/

/-- A decidable (`Bool`-valued) tree on $\omega^2$. -/
structure DecTree2 where
  mem : ∀ n : Nat, (Fin n → Nat × Nat) → Bool
  prefix_closed : ∀ n (s : Fin (n + 1) → Nat × Nat),
    mem (n + 1) s = true → mem n (fun i => s (Fin.castSucc i)) = true

/-- An infinite branch `(x, y)` through a decidable tree on $\omega^2$. -/
def IsDecBranch2 (T : DecTree2) (x y : Real) : Prop :=
  ∀ n : Nat, T.mem n (fun i => (x i.val, y i.val)) = true

/-- A decidable (`Bool`-valued) tree on $\omega^3$. -/
structure DecTree3 where
  mem : ∀ n : Nat, (Fin n → Nat × Nat × Nat) → Bool
  prefix_closed : ∀ n (s : Fin (n + 1) → Nat × Nat × Nat),
    mem (n + 1) s = true → mem n (fun i => s (Fin.castSucc i)) = true

/-- An infinite branch `(x, y, z)` through a decidable tree on $\omega^3$. -/
def IsDecBranch3 (T : DecTree3) (x y z : Real) : Prop :=
  ∀ n : Nat, T.mem n (fun i => (x i.val, y i.val, z i.val)) = true

/-- Boldface $\mathbf{\Sigma}^1_1$ (analytic) sets of reals: projections of
    closed subsets of $\omega^\omega \times \omega^\omega$. -/
def IsSigma11 (A : Real → Prop) : Prop :=
  ∃ T : DecTree2, ∀ x : Real, A x ↔ ∃ y : Real, IsDecBranch2 T x y

/-- Boldface $\mathbf{\Pi}^1_1$ (coanalytic) sets of reals. -/
def IsPi11 (A : Real → Prop) : Prop :=
  ∃ B : Real → Prop, IsSigma11 B ∧ ∀ x : Real, A x ↔ ¬ B x

/-- Boldface $\mathbf{\Sigma}^1_2$ sets of reals: projections of
    $\mathbf{\Pi}^1_1$ subsets of $\omega^\omega \times \omega^\omega$. -/
def IsSigma12 (A : Real → Prop) : Prop :=
  ∃ T : DecTree3, ∀ x : Real, A x ↔ ∃ y : Real, ¬ ∃ z : Real, IsDecBranch3 T x y z

/-- The theory $(\ast)$ at cardinal $\kappa$: every $\kappa$-Suslin set of
    reals is $\mathbf{\Sigma}^1_2$. -/
def TheoryStar (κ : Type) : Prop :=
  ∀ A : Real → Prop, IsKappaSuslin κ A → IsSigma12 A

/-! ### 3. Explicit Pairing, Sequence Coding, and Universal $\mathbf{\Sigma}^1_2$ Set -/

/-- Cantor pairing function `Nat × Nat → Nat`. -/
def pair (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

/-- Inverse of `pair` defined by primitive recursion. -/
def unpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
      match unpair n with
      | (0, b) => (b + 1, 0)
      | (a + 1, b) => (a, b + 1)

/-- Prefix-free coding of finite sequences of natural numbers into `Nat`. -/
def codeSeq : List Nat → Nat
  | [] => 0
  | x :: xs => pair x (codeSeq xs) + 1

/-- Encoding a finite sequence of triples `(Fin n → Nat × Nat × Nat)` into `Nat`. -/
def codePrefix3 (n : Nat) (s : Fin n → Nat × Nat × Nat) : Nat :=
  codeSeq ((List.finRange n).map (fun i => pair (s i).1 (pair (s i).2.1 (s i).2.2)))

/-- Decoding any real `c : Real` into a prefix-closed `DecTree3`. -/
def decTree3OfReal (c : Real) : DecTree3 where
  mem n s :=
    (List.finRange (n + 1)).all (fun k =>
      decide (c (codePrefix3 k.val (fun i => s ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ k.isLt)⟩)) = 0))
  prefix_closed n s hs := by
    rw [List.all_eq_true] at hs ⊢
    intro k hk
    have hmem : Fin.castSucc k ∈ List.finRange (n + 2) := List.mem_finRange (Fin.castSucc k)
    exact hs (Fin.castSucc k) hmem

/-- Explicit universal $\mathbf{\Sigma}^1_2$ relation on $\omega^\omega \times \omega^\omega$. -/
def univSigma12 (c x : Real) : Prop :=
  ∃ y : Real, ¬ ∃ z : Real, IsDecBranch3 (decTree3OfReal c) x y z

/-- Diagonal $\mathbf{\Pi}^1_2$ set witnessing non-$\mathbf{\Sigma}^1_2$ membership. -/
def diagPi12 (x : Real) : Prop :=
  ¬ univSigma12 x x

/-! ### 4. Countable Brouwer Ordinals & Shoenfield Tree Representation -/

/-- Countable Brouwer ordinals (inductive well-founded $\omega$-branching trees),
    modeling $\omega_1$ constructively. -/
inductive WOrd : Type where
  | zero : WOrd
  | succ : WOrd → WOrd
  | lim : (Nat → WOrd) → WOrd

/-- Strict order on `WOrd`: transitive closure of the immediate subterm relation. -/
inductive WOrdLt : WOrd → WOrd → Prop where
  | step_succ (a : WOrd) : WOrdLt a (WOrd.succ a)
  | step_lim (f : Nat → WOrd) (n : Nat) : WOrdLt (f n) (WOrd.lim f)
  | trans {a b c : WOrd} : WOrdLt a b → WOrdLt b c → WOrdLt a c

/-- One-step extension relation in the section tree $T_{x, y}$ of `T : DecTree3`:
    `treeStep T x y v u` holds iff `v = u ++ [a]` and `T` accepts `(x, y, v)`. -/
def treeStep (T : DecTree3) (x y : Real) (v u : List Nat) : Prop :=
  ∃ a : Nat, v = u ++ [a] ∧
    T.mem (u.length + 1) (fun i =>
      (x i.val, y i.val, (u ++ [a]).get ⟨i.val, by rw [List.length_append, List.length_singleton]; exact i.isLt⟩)) = true

/-- Helper for `uncodeSeq`: decreasing bound on `unpair`. -/
def uncodeSeqAux : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n + 1 =>
      let p := unpair n
      p.1 :: uncodeSeqAux fuel p.2

/-- Decoding `Nat → List Nat`, inverse to `codeSeq`. -/
def uncodeSeq (n : Nat) : List Nat :=
  uncodeSeqAux n n

/-- Explicit Shoenfield tree on $\omega \times (\omega \times \mathrm{WOrd})$
    associated to a decidable tree `T : DecTree3`. A finite sequence of length
    `n` encodes `(x|n, y|n, r|n)` where `r(j) < r(i)` whenever `uncodeSeq j`
    is a one-step `T`-valid extension of `uncodeSeq i`. -/
def shoenfieldTree (T : DecTree3) : Tree (Nat × WOrd) where
  mem n s :=
    ∀ (i j : Fin n) (a : Nat),
      uncodeSeq j.val = uncodeSeq i.val ++ [a] →
      (hlt : (uncodeSeq j.val).length ≤ n) →
      T.mem (uncodeSeq j.val).length (fun k =>
        ((s ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlt⟩).1,
         (s ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlt⟩).2.1,
         (uncodeSeq j.val).get k)) = true →
      WOrdLt (s j).2.2 (s i).2.2
  prefix_closed _ _ hs i j a heq hlt hmem :=
    hs (Fin.castSucc i) (Fin.castSucc j) a heq (Nat.le_succ_of_le hlt) hmem

/-! ### 5. Main Theorem -/

/-- **Main Theorem (`mo-302977`)**:
    1. **$\kappa$-Suslin Sets & Closed-Projection Structure**:
       - `IsKappaSuslin κ A` is equivalent to being the projection of a closed
         subset of $\omega^\omega \times \kappa^\omega$;
       - $\kappa$-Suslin sets are preserved by injections $\kappa \hookrightarrow \lambda$,
         closed under finite intersections ($\kappa_1 \times \kappa_2$) and finite
         unions ($\kappa_1 \oplus \kappa_2$);
       - Every $\kappa$-indexed set of reals is $\kappa$-Suslin, and any
         surjection $\kappa \twoheadrightarrow \omega^\omega$ makes every set of
         reals $\kappa$-Suslin.
    2. **Projective Hierarchy & Inconsistency of $(\ast)$ with AC**:
       - $\mathbf{\Sigma}^1_1 \subseteq \mathbf{\Sigma}^1_2$ and
         $\mathbf{\Pi}^1_1 \subseteq \mathbf{\Sigma}^1_2$;
       - `univSigma12` is universal for $\mathbf{\Sigma}^1_2$, and the diagonal
         set `diagPi12` is not $\mathbf{\Sigma}^1_2$;
       - For every $\kappa$, `TheoryStar κ` refutes any surjection
         $\kappa \twoheadrightarrow \omega^\omega$ and refutes any
         $\kappa$-indexing of any non-$\mathbf{\Sigma}^1_2$ set (in particular,
         `diagPi12`).
    3. **Shoenfield Tree Representation Theorem**:
       - `WOrdLt` is well-founded on `WOrd`;
       - For every `T : DecTree3` and `x : Real`,
         `treeProj (shoenfieldTree T) x ↔ ∃ y, WellFounded (treeStep T x y)`,
         and `treeProj (shoenfieldTree T) x → ∃ y, ¬ ∃ z, IsDecBranch3 T x y z`.
    4. **Sharpness Across Cardinals**:
       - Every decidable `Unit`-Suslin set (and every `DecTree2` / $\omega$-Suslin
         set) is $\mathbf{\Sigma}^1_2$;
       - Yet `¬ TheoryStar Real`. -/
theorem main :
    -- Part 1: κ-Suslin sets, closed-projection equivalence, closure, well-ordered sets
    ((∀ (κ : Type) (A : Real → Prop),
        IsKappaSuslin κ A ↔ ∃ F : Real → (Nat → κ) → Prop,
          IsClosedProd κ F ∧ ∀ x, A x ↔ ∃ f, F x f) ∧
     (∀ (κ μ : Type) (ι : κ → μ) (ρ : μ → κ), (∀ a, ρ (ι a) = a) →
        ∀ A : Real → Prop, IsKappaSuslin κ A → IsKappaSuslin μ A) ∧
     (∀ (κ1 κ2 : Type) (A B : Real → Prop),
        IsKappaSuslin κ1 A → IsKappaSuslin κ2 B →
        IsKappaSuslin (κ1 × κ2) (fun x => A x ∧ B x) ∧
        IsKappaSuslin (Sum κ1 κ2) (fun x => A x ∨ B x)) ∧
     (∀ (κ : Type) (A : Real → Prop),
        IsWellOrderedIndexed κ A → IsKappaSuslin κ A) ∧
     (∀ (κ : Type), (∃ enum : κ → Real, ∀ x : Real, ∃ α : κ, enum α = x) →
        ∀ A : Real → Prop, IsKappaSuslin κ A)) ∧
    -- Part 2: Projective hierarchy, universal Σ^1_2 set, inconsistency of (*) with WO(R)
    ((∀ A : Real → Prop, IsSigma11 A → IsSigma12 A) ∧
     (∀ A : Real → Prop, IsPi11 A → IsSigma12 A) ∧
     (∀ A : Real → Prop, IsSigma12 A → ∃ c : Real, ∀ x : Real, A x ↔ univSigma12 c x) ∧
     (¬ IsSigma12 diagPi12) ∧
     (∀ (κ : Type), TheoryStar κ → ¬ ∃ enum : κ → Real, ∀ x : Real, ∃ α : κ, enum α = x) ∧
     (∀ (κ : Type), TheoryStar κ → ∀ A : Real → Prop, ¬ IsSigma12 A → ¬ IsWellOrderedIndexed κ A)) ∧
    -- Part 3: Shoenfield tree representation via countable Brouwer ordinals WOrd
    (WellFounded WOrdLt ∧
     ∀ (T : DecTree3) (x : Real),
       (treeProj (shoenfieldTree T) x ↔ ∃ y : Real, WellFounded (treeStep T x y)) ∧
       (treeProj (shoenfieldTree T) x → ∃ y : Real, ¬ ∃ z : Real, IsDecBranch3 T x y z)) ∧
    -- Part 4: Sharpness across cardinals (decidable 1-Suslin & ω-Suslin vs Real-Suslin)
    ((∀ (T : DecTree2), IsSigma12 (fun x => ∃ y : Real, IsDecBranch2 T x y)) ∧
     (¬ TheoryStar Real)) := by
  sorry

end OMA.S_mo_302977
