import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_455752

/-!
# Sequential colimit of iterated quotients of Cauchy sequences (mo-455752)

In constructive mathematics without countable choice, starting from $\mathbb{Q}$ and
iterating the Cauchy-sequence quotient endofunctor $\mathrm{QuotCauchy}$ produces a
sequential diagram
$$\mathbb{Q} \hookrightarrow \mathrm{QuotCauchy}(\mathbb{Q}) \hookrightarrow
  \mathrm{QuotCauchy}^2(\mathbb{Q}) \hookrightarrow \cdots$$
whose sequential colimit $\mathrm{QuotCauchy}^\infty(\mathbb{Q})$ fails in general to be
Cauchy complete (and fails to be the initial $\mathrm{QuotCauchy}$-algebra).

As explained in the MathOverflow answer (citing Mike Shulman and David Warn):
1. Iterating an endofunctor $F$ on the empty set $\emptyset$ to form the sequential colimit
   $F^\infty(\emptyset) = \mathrm{colim}_n F^n(\emptyset)$ yields the **initial $F$-algebra**
   (with a bijective structure map $F(F^\infty(\emptyset)) \cong F^\infty(\emptyset)$)
   **when $F$ constructively preserves sequential colimits** (for example $F(X) = X + 1$,
   i.e. `Option`, which constructs $\mathbb{N}$).
2. However, `QuotCauchy` does **not** preserve sequential colimits: on the ascending chain
   of discrete dyadic metric sets $X_n = 2^{-n}\mathbb{Z} \hookrightarrow X_{n+1}$ (whose
   colimit is $\mathbb{Z}[1/2]$), every Cauchy sequence in $X_n$ is eventually constant,
   whereas the diagonal Cauchy sequence $x_m = \sum_{j=0}^m 4^{-j} \in X_{2m}$ in
   $\mathrm{colim}_n X_n$ converges to $4/3 \notin \mathbb{Z}[1/2]$ and cannot lie in the
   image of the canonical comparison map
   $\mathrm{colim}_n \mathrm{QuotCauchy}(X_n) \to \mathrm{QuotCauchy}(\mathrm{colim}_n X_n)$.
-/

/-- One-step identification relation for the sequential colimit of `A 0 → A 1 → A 2 → ⋯`. -/
inductive SeqColimRel (A : Nat → Type) (f : ∀ n, A n → A (n + 1)) :
    (Σ n : Nat, A n) → (Σ n : Nat, A n) → Prop
  | step (n : Nat) (e : A n) : SeqColimRel A f ⟨n, e⟩ ⟨n + 1, f n e⟩

/-- The sequential colimit `colim_n A_n` of a sequence of types and maps. -/
def SeqColimit (A : Nat → Type) (f : ∀ n, A n → A (n + 1)) : Type :=
  Quot (SeqColimRel A f)

/-- Canonical cocone inclusion `i_n : A_n → colim_n A_n`. -/
def seqInj {A : Nat → Type} {f : ∀ n, A n → A (n + 1)} (n : Nat) (e : A n) :
    SeqColimit A f :=
  Quot.mk (SeqColimRel A f) ⟨n, e⟩

/-- An endofunctor on `Type`. -/
structure TypeFunctor where
  obj : Type → Type
  map : ∀ {X Y : Type}, (X → Y) → obj X → obj Y
  map_id : ∀ {X : Type} (x : obj X), map id x = x
  map_comp : ∀ {X Y Z : Type} (g : Y → Z) (f : X → Y) (x : obj X),
    map (g ∘ f) x = map g (map f x)

/-- An `F`-algebra: a carrier type `B` with a structure map `alg : F B → B`. -/
structure FAlgebra (F : TypeFunctor) where
  carrier : Type
  alg : F.obj carrier → carrier

/-- Canonical comparison map `colim_n F(A_n) → F(colim_n A_n)` for an endofunctor `F`. -/
def seqColimComparison (F : TypeFunctor) (A : Nat → Type) (f : ∀ n, A n → A (n + 1)) :
    SeqColimit (fun n => F.obj (A n)) (fun n => F.map (f n)) →
      F.obj (SeqColimit A f) :=
  Quot.lift
    (fun p => F.map (seqInj p.1) p.2)
    (fun _ _ h => by
      cases h with
      | step n e =>
        change F.map (seqInj n) e = F.map (seqInj (n + 1)) (F.map (f n) e)
        rw [← F.map_comp]
        have hfun : (seqInj (A := A) (f := f) (n + 1) ∘ f n) = seqInj n := by
          funext x
          exact (Quot.sound (SeqColimRel.step n x)).symm
        rw [hfun])

/-- Constructive preservation of sequential colimits: an explicit two-sided inverse to
`seqColimComparison F A f` for every sequential diagram `(A, f)`. -/
structure SeqColimPreservation (F : TypeFunctor) where
  inv : ∀ (A : Nat → Type) (f : ∀ n, A n → A (n + 1)),
    F.obj (SeqColimit A f) →
      SeqColimit (fun n => F.obj (A n)) (fun n => F.map (f n))
  left_inv : ∀ (A : Nat → Type) (f : ∀ n, A n → A (n + 1)) (x),
    inv A f (seqColimComparison F A f x) = x
  right_inv : ∀ (A : Nat → Type) (f : ∀ n, A n → A (n + 1)) (y),
    seqColimComparison F A f (inv A f y) = y

/-- Iterated object `F^n(∅)` starting from the empty type `Empty`. -/
def iterEmptyObj (F : TypeFunctor) : Nat → Type
  | 0 => Empty
  | n + 1 => F.obj (iterEmptyObj F n)

/-- Iterated transition map `F^n(∅) → F^{n+1}(∅)` starting from `Empty.elim`. -/
def iterEmptyMap (F : TypeFunctor) :
    (n : Nat) → iterEmptyObj F n → iterEmptyObj F (n + 1)
  | 0 => Empty.elim
  | n + 1 => F.map (iterEmptyMap F n)

/-- The sequential colimit `F^∞(∅) = colim_n F^n(∅)`. -/
def InitialIterColimit (F : TypeFunctor) : Type :=
  SeqColimit (iterEmptyObj F) (iterEmptyMap F)

/-- The concrete `Option` (`X + 1`) endofunctor. -/
def optionFunctor : TypeFunctor where
  obj := Option
  map := Option.map
  map_id := fun x => by cases x <;> rfl
  map_comp := fun _ _ x => by cases x <;> rfl

/-- A constructive uniform/metric space with a `Nat`-indexed closeness predicate
(representing `d(x, y) ≤ 2^{-k}`). -/
structure MetricSet where
  carrier : Type
  close : Nat → carrier → carrier → Prop

/-- An isometric map between `MetricSet`s. -/
structure MetricIsoMap (X Y : MetricSet) where
  toFun : X.carrier → Y.carrier
  map_close : ∀ k x y, X.close k x y → Y.close k (toFun x) (toFun y)

/-- A modulated Cauchy sequence in a `MetricSet`. -/
def ModCauchySeq (X : MetricSet) : Type :=
  { s : Nat → X.carrier // ∀ k m n, k ≤ m → k ≤ n → X.close k (s m) (s n) }

/-- Equivalence of modulated Cauchy sequences. -/
def CauchyEquiv {X : MetricSet} (s t : ModCauchySeq X) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → X.close k (s.val n) (t.val n)

/-- Quotient set of equivalent Cauchy sequences `QuotCauchy(X)`. -/
def QuotCauchy (X : MetricSet) : Type :=
  Quot (@CauchyEquiv X)

/-- Action of `QuotCauchy` on an isometric map `f : X → Y`. -/
def quotCauchyMap {X Y : MetricSet} (f : MetricIsoMap X Y) :
    QuotCauchy X → QuotCauchy Y :=
  Quot.lift
    (fun s => Quot.mk (@CauchyEquiv Y)
      ⟨fun n => f.toFun (s.val n), fun k m n hm hn => f.map_close k _ _ (s.property k m n hm hn)⟩)
    (fun _ _ h => Quot.sound (fun k =>
      let ⟨N, hN⟩ := h k
      ⟨N, fun n hn => f.map_close k _ _ (hN n hn)⟩))

/-- The dyadic chain `X_n = 2^{-n} ℤ` with closeness `|a - b| · 2^k ≤ 2^n`. -/
def dyadicLevel (n : Nat) : MetricSet where
  carrier := Int
  close := fun k a b => (a - b).natAbs * 2 ^ k ≤ 2 ^ n

/-- Isometric inclusion `X_n ↪ X_{n+1}` given by `a ↦ 2 * a`. -/
def dyadicStep (n : Nat) : MetricIsoMap (dyadicLevel n) (dyadicLevel (n + 1)) where
  toFun := fun (a : Int) => 2 * a
  map_close := fun k (a b : Int) h => by
    change (2 * a - 2 * b).natAbs * 2 ^ k ≤ 2 ^ (n + 1)
    have hmul : (2 * a - 2 * b).natAbs = 2 * (a - b).natAbs := by
      have h1 : 2 * a - 2 * b = 2 * (a - b) := (Int.mul_sub 2 a b).symm
      rw [h1, Int.natAbs_mul]
      rfl
    rw [hmul, Nat.mul_assoc]
    calc
      2 * ((a - b).natAbs * 2 ^ k) ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 h
      _ = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- The colimit type `ℤ[1/2] = colim_n (2^{-n} ℤ)`. -/
def DyadicColimitType : Type :=
  SeqColimit (fun n => (dyadicLevel n).carrier) (fun n => (dyadicStep n).toFun)

/-- Closeness on `ℤ[1/2]`: two elements are `2^{-k}`-close if they have representatives at
some common level `n` that are `2^{-k}`-close in `X_n`. -/
def dyadicColimitMetric : MetricSet where
  carrier := DyadicColimitType
  close := fun k u v =>
    ∃ (n : Nat) (a b : Int),
      u = seqInj (A := fun m => (dyadicLevel m).carrier) (f := fun m => (dyadicStep m).toFun) n a ∧
      v = seqInj (A := fun m => (dyadicLevel m).carrier) (f := fun m => (dyadicStep m).toFun) n b ∧
      (dyadicLevel n).close k a b

/-- Isometric inclusion `X_n → colim_m X_m`. -/
def dyadicColimInj (n : Nat) : MetricIsoMap (dyadicLevel n) dyadicColimitMetric where
  toFun := seqInj (A := fun m => (dyadicLevel m).carrier) (f := fun m => (dyadicStep m).toFun) n
  map_close := fun _ a b h => ⟨n, a, b, rfl, rfl, h⟩

/-- Canonical comparison map `colim_n QuotCauchy(X_n) → QuotCauchy(colim_n X_n)`
for the dyadic chain. -/
def dyadicQuotCauchyComparison :
    SeqColimit (fun n => QuotCauchy (dyadicLevel n))
      (fun n => quotCauchyMap (dyadicStep n)) →
      QuotCauchy dyadicColimitMetric :=
  Quot.lift
    (fun p => quotCauchyMap (dyadicColimInj p.1) p.2)
    (fun _ _ h => by
      cases h with
      | step n q =>
        induction q using Quot.ind with
        | _ s =>
          apply Quot.sound
          intro k
          refine ⟨0, fun m _ => ?_⟩
          let v : Int := s.val m
          refine ⟨n + 1, 2 * v, 2 * v, ?_, rfl, ?_⟩
          · exact Quot.sound (SeqColimRel.step
              (A := fun m => (dyadicLevel m).carrier)
              (f := fun m => (dyadicStep m).toFun) n v)
          · change (2 * v - 2 * v).natAbs * 2 ^ k ≤ 2 ^ (n + 1)
            rw [Int.sub_self, Int.natAbs_zero, Nat.zero_mul]
            exact Nat.zero_le _)

/-- Main theorem for mo-455752:
1. Universal property of `SeqColimit` (existence and uniqueness of the cocone mediator).
2. Adámek–Shulman initial algebra theorem: if an endofunctor `F` constructively preserves
   sequential colimits (`SeqColimPreservation`), then `F^∞(∅) = InitialIterColimit F`
   carries a bijective `F`-algebra structure `σ : F(F^∞(∅)) → F^∞(∅)` and is the initial
   `F`-algebra (unique `F`-algebra homomorphism into every `FAlgebra F`).
3. Positive witness: `optionFunctor` (`F(X) = X + 1`) constructively preserves sequential
   colimits (`Nonempty (SeqColimPreservation optionFunctor)`).
4. Negative witness (failure of `QuotCauchy` to preserve sequential colimits):
   for the ascending dyadic chain `X_n = 2^{-n} ℤ ↪ X_{n+1}`, the canonical comparison map
   `colim_n QuotCauchy(X_n) → QuotCauchy(colim_n X_n)` is NOT surjective (there exists a
   modulated Cauchy sequence in `ℤ[1/2]` whose equivalence class is not in its image). -/
theorem main :
    (∀ (A : Nat → Type) (f : ∀ n, A n → A (n + 1)) (B : Type) (j : ∀ n, A n → B),
        (∀ n e, j (n + 1) (f n e) = j n e) →
        ∃ u : SeqColimit A f → B,
          (∀ n e, u (seqInj n e) = j n e) ∧
          (∀ u' : SeqColimit A f → B, (∀ n e, u' (seqInj n e) = j n e) → u' = u)) ∧
    (∀ (F : TypeFunctor),
        SeqColimPreservation F →
        ∃ (alg : FAlgebra F),
          alg.carrier = InitialIterColimit F ∧
          Function.Bijective alg.alg ∧
          ∀ (B : FAlgebra F),
            ∃ h : alg.carrier → B.carrier,
              (∀ y : F.obj alg.carrier, h (alg.alg y) = B.alg (F.map h y)) ∧
              (∀ h' : alg.carrier → B.carrier,
                (∀ y : F.obj alg.carrier, h' (alg.alg y) = B.alg (F.map h' y)) →
                h' = h)) ∧
    Nonempty (SeqColimPreservation optionFunctor) ∧
    ¬ Function.Surjective dyadicQuotCauchyComparison := by
  sorry

end OMA.S_mo_455752
