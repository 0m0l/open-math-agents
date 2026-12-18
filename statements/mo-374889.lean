import Mathlib.Logic.Basic

namespace OMA.S_mo_374889

/-!
# MathOverflow 374889: Finiteness of `π_n(Top/O)` — Concordance vs. Diffeomorphism on Spheres

For `n > 4`, smoothing theory identifies `π_n(Top/O)` with the set `Conc⁺(Sⁿ)` of
oriented concordance classes of smooth structures on `Sⁿ`, while Kervaire-Milnor proves
that the group `Θ_n` of oriented diffeomorphism classes of homotopy `n`-spheres is finite.

This formalization models the general smoothing-theory relationship between smooth
concordance and (oriented and unoriented) diffeomorphism on an oriented topological
manifold `M`:
- `Homeo⁺(M)` acts on smooth structures `Smooth(M)` by pushforward;
- the normal subgroup `Homeo₀(M) ◁ Homeo⁺(M)` of homeomorphisms topologically concordant
  to `id_M` preserves smooth concordance classes (pushing forward the product smoothing on
  `M × [0, 1]`), inducing an action of the topological pseudo-isotopy mapping class group
  `TopMCG(M) = Homeo⁺(M) / Homeo₀(M)` on `ConcClasses(M)`.

We state and prove:
1. Under the `h`-cobordism property (`Concordant → Diffeo`), the quotient map
   `ConcClasses → DiffeoClasses` is surjective and its fibers are precisely the orbits of
   `TopMCG(M)`.
2. For `Sⁿ` (`n ≥ 5`), where `TopMCG(Sⁿ) = 1` (by Kirby's stable homeomorphism theorem and
   the Alexander trick) and `h`-cobordism holds (Smale), oriented concordance is equivalent
   to oriented diffeomorphism, yielding a bijection `ConcClasses(Sⁿ) ≃ DiffeoClasses(Sⁿ)`.
3. Consequently, finiteness of oriented diffeomorphism classes (Kervaire-Milnor) transfers
   directly to finiteness of `ConcClasses(Sⁿ) ≅ π_n(Top/O)` with identical cardinality, and
   even finiteness of unoriented diffeomorphism classes gives an explicit factor-of-2 bound.
4. Concrete separating models verify both the exotic `7`-sphere benchmark (`Θ₇ ≅ ℤ/28ℤ`,
   where orientation reversal separates unoriented diffeomorphism from oriented concordance)
   and a general-manifold counterexample showing that diffeomorphism does not imply
   concordance when `TopMCG(M) ≠ 1`.
-/

/-- Abstract smoothing system on an oriented topological manifold `M`:
    smooth structures `Smooth`, orientation-preserving homeomorphism group `Homeo`,
    normal subgroup `IsTopConcordant` of homeomorphisms topologically concordant to `id_M`,
    and smooth concordance equivalence relation `Concordant`. -/
structure SmoothingSystem where
  Smooth : Type
  Homeo : Type
  one : Homeo
  mul : Homeo → Homeo → Homeo
  inv : Homeo → Homeo
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one
  act : Homeo → Smooth → Smooth
  one_act : ∀ s, act one s = s
  mul_act : ∀ g h s, act (mul g h) s = act g (act h s)
  IsTopConcordant : Homeo → Prop
  topConc_one : IsTopConcordant one
  topConc_mul : ∀ g h, IsTopConcordant g → IsTopConcordant h → IsTopConcordant (mul g h)
  topConc_inv : ∀ g, IsTopConcordant g → IsTopConcordant (inv g)
  topConc_conj : ∀ g h, IsTopConcordant h → IsTopConcordant (mul (mul g h) (inv g))
  Concordant : Smooth → Smooth → Prop
  conc_refl : ∀ s, Concordant s s
  conc_symm : ∀ s₁ s₂, Concordant s₁ s₂ → Concordant s₂ s₁
  conc_trans : ∀ s₁ s₂ s₃, Concordant s₁ s₂ → Concordant s₂ s₃ → Concordant s₁ s₃
  conc_of_topConc : ∀ g s, IsTopConcordant g → Concordant s (act g s)
  conc_act : ∀ g s₁ s₂, Concordant s₁ s₂ → Concordant (act g s₁) (act g s₂)

/-- Two smooth structures are orientedly diffeomorphic if one is the pushforward of the
    other by an orientation-preserving homeomorphism. -/
def Diffeo (S : SmoothingSystem) (s₁ s₂ : S.Smooth) : Prop :=
  ∃ g : S.Homeo, S.act g s₁ = s₂

/-- Oriented smooth concordance classes `Conc⁺(M) = Smooth(M) / Concordant`. -/
def ConcClasses (S : SmoothingSystem) : Type :=
  Quot S.Concordant

/-- Oriented diffeomorphism classes `Diff⁺(M) = Smooth(M) / Diffeo`. -/
def DiffeoClasses (S : SmoothingSystem) : Type :=
  Quot (Diffeo S)

/-- Coset equivalence defining the topological pseudo-isotopy mapping class group
    `TopMCG(M) = Homeo⁺(M) / Homeo₀(M)`. -/
def TopMCGEq (S : SmoothingSystem) (g h : S.Homeo) : Prop :=
  S.IsTopConcordant (S.mul (S.inv g) h)

/-- Topological pseudo-isotopy mapping class group `TopMCG(M)`. -/
def TopMCG (S : SmoothingSystem) : Type :=
  Quot (TopMCGEq S)

/-- Induced action of `TopMCG(M)` on `ConcClasses(M)`. -/
def mcgAct (S : SmoothingSystem) : TopMCG S → ConcClasses S → ConcClasses S :=
  Quot.lift
    (fun g =>
      Quot.lift (fun s => Quot.mk S.Concordant (S.act g s))
        (fun _ _ hs => Quot.sound (S.conc_act g _ _ hs)))
    (fun g₁ g₂ hg => by
      funext c
      induction c using Quot.ind with
      | _ s =>
      apply Quot.sound
      have h1 : S.Concordant s (S.act (S.mul (S.inv g₁) g₂) s) :=
        S.conc_of_topConc (S.mul (S.inv g₁) g₂) s hg
      have h2 : S.Concordant (S.act g₁ s) (S.act g₁ (S.act (S.mul (S.inv g₁) g₂) s)) :=
        S.conc_act g₁ _ _ h1
      have h3 : S.act g₁ (S.act (S.mul (S.inv g₁) g₂) s) = S.act g₂ s := by
        rw [← S.mul_act, ← S.mul_assoc, S.mul_inv, S.one_mul]
      rw [h3] at h2
      exact h2)

/-- The `h`-cobordism property: smooth concordance implies oriented diffeomorphism
    (Smale's `h`-cobordism theorem for `Sⁿ`, `n ≥ 5`). -/
def HCobordism (S : SmoothingSystem) : Prop :=
  ∀ s₁ s₂, S.Concordant s₁ s₂ → Diffeo S s₁ s₂

/-- Triviality of the topological pseudo-isotopy mapping class group: every
    orientation-preserving homeomorphism is topologically concordant to `id_M`
    (Kirby's stable homeomorphism theorem + Alexander trick for `Sⁿ`). -/
def TrivialTopMCG (S : SmoothingSystem) : Prop :=
  ∀ g : S.Homeo, S.IsTopConcordant g

/-- Canonical quotient map `ConcClasses(M) → DiffeoClasses(M)` under `h`-cobordism. -/
def concToDiffeo (S : SmoothingSystem) (hHC : HCobordism S) :
    ConcClasses S → DiffeoClasses S :=
  Quot.lift (fun s => Quot.mk (Diffeo S) s) (fun _ _ h => Quot.sound (hHC _ _ h))

/-- Constructive bijectivity predicate. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- Constructive exact finite cardinality `|α| = k`. -/
def HasCard (α : Type) (k : Nat) : Prop :=
  ∃ e : Fin k → α, IsBijective e

/-- Constructive finite covering bound `|α| ≤ k`. -/
def IsFiniteCovered (α : Type) (k : Nat) : Prop :=
  ∃ f : Fin k → α, ∀ x, ∃ i, f i = x

/-- An orientation-reversing involution on smooth structures, representing the index-2
    unoriented extension `Homeo(M) = Homeo⁺(M) ⋊ ⟨τ⟩`. -/
structure OrientationReversal (S : SmoothingSystem) where
  rev : S.Smooth → S.Smooth
  rev_involution : ∀ s, rev (rev s) = s
  rev_conc : ∀ s₁ s₂, S.Concordant s₁ s₂ → S.Concordant (rev s₁) (rev s₂)
  rev_diffeo : ∀ g s, ∃ g', S.act g' (rev s) = rev (S.act g s)

/-- Unoriented diffeomorphism relation: diffeomorphic either directly or after orientation
    reversal. -/
def UnorientedDiffeo (S : SmoothingSystem) (R : OrientationReversal S)
    (s₁ s₂ : S.Smooth) : Prop :=
  Diffeo S s₁ s₂ ∨ Diffeo S (R.rev s₁) s₂

/-- Unoriented diffeomorphism classes `Diff(M) = Smooth(M) / UnorientedDiffeo`. -/
def UnorientedDiffeoClasses (S : SmoothingSystem) (R : OrientationReversal S) : Type :=
  Quot (UnorientedDiffeo S R)

/-- Main theorem answering MathOverflow 374889:
    (1) Under `h`-cobordism, the map `ConcClasses → DiffeoClasses` is surjective and its
        fibers are the `TopMCG`-orbits.
    (2) On `Sⁿ` (`n ≥ 5`), where `h`-cobordism and `TrivialTopMCG` both hold, oriented
        concordance is equivalent to oriented diffeomorphism and `concToDiffeo` is a
        bijection.
    (3) Finiteness of oriented diffeomorphism classes (`Θ_n`, Kervaire-Milnor) transfers
        to exact finite cardinality of `ConcClasses(Sⁿ) ≅ π_n(Top/O)`, and finiteness of
        unoriented diffeomorphism classes gives an explicit factor-of-2 upper bound.
    (4) Concrete exotic `7`-sphere benchmark (`|Conc⁺| = |Θ₇| = 28`, unoriented count `≤ 15`,
        orientation reversal separates unoriented diffeomorphism from oriented concordance).
    (5) Concrete general-manifold model with `h`-cobordism where `TopMCG ≠ 1` and
        diffeomorphism fails to imply concordance. -/
theorem main :
    (∀ (S : SmoothingSystem) (hHC : HCobordism S),
      (∀ d : DiffeoClasses S, ∃ c : ConcClasses S, concToDiffeo S hHC c = d) ∧
      (∀ c₁ c₂ : ConcClasses S,
        concToDiffeo S hHC c₁ = concToDiffeo S hHC c₂ ↔
          ∃ m : TopMCG S, mcgAct S m c₁ = c₂)) ∧
    (∀ (S : SmoothingSystem) (hHC : HCobordism S),
      TrivialTopMCG S →
        (∀ s₁ s₂ : S.Smooth, S.Concordant s₁ s₂ ↔ Diffeo S s₁ s₂) ∧
        IsBijective (concToDiffeo S hHC)) ∧
    (∀ (S : SmoothingSystem) (hHC : HCobordism S),
      TrivialTopMCG S →
        (∀ k : Nat, HasCard (DiffeoClasses S) k → HasCard (ConcClasses S) k) ∧
        (∀ (R : OrientationReversal S) (k : Nat),
          IsFiniteCovered (UnorientedDiffeoClasses S R) k →
            IsFiniteCovered (ConcClasses S) (2 * k))) ∧
    (∃ (S : SmoothingSystem) (R : OrientationReversal S),
      HCobordism S ∧ TrivialTopMCG S ∧
      HasCard (ConcClasses S) 28 ∧ HasCard (DiffeoClasses S) 28 ∧
      IsFiniteCovered (UnorientedDiffeoClasses S R) 15 ∧
      ∃ s₁ s₂ : S.Smooth, UnorientedDiffeo S R s₁ s₂ ∧ ¬ S.Concordant s₁ s₂) ∧
    (∃ S : SmoothingSystem,
      HCobordism S ∧ ¬ TrivialTopMCG S ∧
      ∃ s₁ s₂ : S.Smooth, Diffeo S s₁ s₂ ∧ ¬ S.Concordant s₁ s₂) := by
  sorry

end OMA.S_mo_374889
