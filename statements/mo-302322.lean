import Mathlib.Init

/-!
# Deduction of the Bernstein-Zelevinsky Classification from the Langlands Classification

This file formalizes the exact relationship between the second description of the
Langlands classification `(P, τ, a)` and the Bernstein-Zelevinsky multisegment
classification for `GL_n(F)` (MathOverflow question `mo-302322`).

Specifically, we model from first principles:
1. Ordered half-integral / rational exponent modules `ExpSpec E` and supercuspidal
   spectra `CuspSpec C` with positive degrees.
2. Segments in both endpoint form `[ν^x ρ, ν^y ρ]` (`y - x = ℓ - 1`) and centered-shift
   form `ν^e Δ_0`, with an explicit constructive bijection between the two.
3. Constructive finite multisets `MSet α` via `Quot Perm`, modeling both Bernstein-Zelevinsky
   multisegments and tempered representations `τ` (as multisets of unitary discrete series
   / centered segments, carrying the inner second partition).
4. Langlands data `(P, τ, a)` consisting of a positive composition `P = (n_1, ..., n_r)` of `n`,
   a tempered representation `τ_i` of degree `n_i` on each Levi block, and a strictly
   decreasing dominant exponent tuple `a_1 > a_2 > ... > a_r`.
5. The exact two-sided bijection `LanglandsDatum ≃ BZMultisegment`, conservation of
   central character and refined block partitions, parabolic coarsening of weakly dominant
   exponents by `a`, and an explicit separation theorem for every `n ≥ 2` proving that
   `(P, a)` alone cannot determine the second partition (which is carried by `τ`).
-/

namespace OMA.S_mo_302322

/-- Constructive permutation relation on lists, used to form finite multisets without choice. -/
inductive Perm {α : Type} : List α → List α → Prop where
  | nil : Perm [] []
  | cons (x : α) {l₁ l₂ : List α} : Perm l₁ l₂ → Perm (x :: l₁) (x :: l₂)
  | swap (x y : α) (l : List α) : Perm (y :: x :: l) (x :: y :: l)
  | trans {l₁ l₂ l₃ : List α} : Perm l₁ l₂ → Perm l₂ l₃ → Perm l₁ l₃

/-- Finite multisets as lists modulo permutation. -/
def MSet (α : Type) : Type := Quot (@Perm α)

/-- Construct a finite multiset from a list. -/
def MSet.ofList {α : Type} (l : List α) : MSet α := Quot.mk (@Perm α) l

/-- Sum of a `Nat`-valued weight function over a list. -/
def listSumNat {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + listSumNat f xs

/-- Sum of a `Nat`-valued weight function over a finite multiset. -/
def MSet.sumNat {α : Type} (f : α → Nat) : MSet α → Nat :=
  Quot.lift (listSumNat f) fun _ _ h => by
    induction h with
    | nil => rfl
    | cons x _ ih => simp [listSumNat, ih]
    | swap x y l => simp only [listSumNat]; omega
    | trans _ _ ih₁ ih₂ => exact Eq.trans ih₁ ih₂

/-- Cardinality of a finite multiset. -/
def MSet.card {α : Type} : MSet α → Nat :=
  Quot.lift List.length fun _ _ h => by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap _ _ _ => rfl
    | trans _ _ ih₁ ih₂ => exact Eq.trans ih₁ ih₂

/-- Functorial map on finite multisets. -/
def MSet.map {α β : Type} (f : α → β) : MSet α → MSet β :=
  Quot.lift (fun l => MSet.ofList (l.map f)) fun _ _ h => Quot.sound (by
    induction h with
    | nil => exact Perm.nil
    | cons x _ ih => exact Perm.cons (f x) ih
    | swap x y l => exact Perm.swap (f x) (f y) (l.map f)
    | trans _ _ ih₁ ih₂ => exact Perm.trans ih₁ ih₂)

/-- Disjoint union (sum) of two finite multisets. -/
def MSet.append {α : Type} : MSet α → MSet α → MSet α :=
  Quot.lift
    (fun l₁ => Quot.lift (fun l₂ => MSet.ofList (l₁ ++ l₂)) fun _ _ h₂ => Quot.sound (by
      induction l₁ with
      | nil => exact h₂
      | cons x _ ih => exact Perm.cons x ih))
    (fun _ _ h₁ => funext fun m₂ => by
      induction m₂ using Quot.ind with
      | _ l₂ =>
        exact Quot.sound (by
          induction h₁ with
          | nil =>
              induction l₂ with
              | nil => exact Perm.nil
              | cons x _ ih => exact Perm.cons x ih
          | cons x _ ih => exact Perm.cons x ih
          | swap x y l => exact Perm.swap x y (l ++ l₂)
          | trans _ _ ih₁ ih₂ => exact Perm.trans ih₁ ih₂))

/-- Concatenation of a list of finite multisets. -/
def MSet.concat {α : Type} : List (MSet α) → MSet α
  | [] => MSet.ofList []
  | m :: ms => MSet.append m (MSet.concat ms)

/-- Ordered additive group with a half-integer step map `half : Int → E`, modeling real
    or rational exponents in the Langlands and Bernstein-Zelevinsky classifications. -/
structure ExpSpec (E : Type) where
  zero : E
  add : E → E → E
  neg : E → E
  half : Int → E
  lt : E → E → Prop
  decEq : DecidableEq E
  decLt : ∀ a b : E, Decidable (lt a b)
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  half_zero : half 0 = zero
  half_add : ∀ m n : Int, half (m + n) = add (half m) (half n)
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_total : ∀ a b, lt a b ∨ a = b ∨ lt b a

/-- Natural-number scalar multiplication in an exponent module `ExpSpec E`. -/
def ExpSpec.scaleNat {E : Type} (S : ExpSpec E) : Nat → E → E
  | 0, _ => S.zero
  | n + 1, x => S.add x (S.scaleNat n x)

/-- Sum of an `E`-valued function over a list. -/
def listSumExp {α E : Type} (S : ExpSpec E) (f : α → E) : List α → E
  | [] => S.zero
  | x :: xs => S.add (f x) (listSumExp S f xs)

/-- Sum of an `E`-valued function over a finite multiset. -/
def MSet.sumExp {α E : Type} (S : ExpSpec E) (f : α → E) : MSet α → E :=
  Quot.lift (listSumExp S f) fun _ _ h => by
    induction h with
    | nil => rfl
    | cons x _ ih => simp [listSumExp, ih]
    | swap x y l =>
        simp only [listSumExp]
        rw [← S.add_assoc, S.add_comm (f y) (f x), S.add_assoc]
    | trans _ _ ih₁ ih₂ => exact Eq.trans ih₁ ih₂

/-- Canonical half-integer exponent module `ℤ[1/2]` represented by `twice : Int` (`k ↦ k/2`). -/
def halfIntExpSpec : ExpSpec Int where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  half := id
  lt := (· < ·)
  decEq := inferInstance
  decLt := fun a b => inferInstanceAs (Decidable (a < b))
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_neg := Int.add_right_neg
  half_zero := rfl
  half_add := fun _ _ => rfl
  lt_irrefl := Int.lt_irrefl
  lt_trans := fun _ _ _ => Int.lt_trans
  lt_total := fun a b => by
    rcases Int.lt_trichotomy a b with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- Unitary supercuspidal spectrum `C` with positive `GL_d(F)` degrees. -/
structure CuspSpec (C : Type) where
  deg : C → Nat
  deg_pos : ∀ ρ : C, 0 < deg ρ

/-- Trivial single-cuspidal spectrum (`GL_1(F)` trivial character, degree `1`). -/
def unitCuspSpec : CuspSpec Unit where
  deg := fun _ => 1
  deg_pos := fun _ => Nat.zero_lt_one

/-- Endpoint representation of a Bernstein-Zelevinsky segment `[ν^x ρ, ν^y ρ]` of length
    `steps + 1`, where `y = x + steps`. -/
structure EndpointSeg (C E : Type) (S : ExpSpec E) where
  cusp : C
  startExp : E
  endExp : E
  steps : Nat
  span_eq : endExp = S.add startExp (S.half (2 * (steps : Int)))

/-- Centered (unitary discrete series) segment `Δ_0 = [ν^{-steps/2} ρ, ν^{steps/2} ρ]`
    representing the generalized Steinberg representation `St(Δ_0)` of `GL_{d(steps+1)}(F)`. -/
structure CenteredSeg (C : Type) where
  cusp : C
  steps : Nat

/-- Degree `d(ρ) · (steps + 1)` of a centered segment. -/
def CenteredSeg.segDeg {C : Type} (CS : CuspSpec C) (c : CenteredSeg C) : Nat :=
  CS.deg c.cusp * (c.steps + 1)

/-- Bernstein-Zelevinsky segment in centered-shift form `Δ = ν^e Δ_0`, factoring
    `St(Δ) ≅ St(Δ_0) ⊗ |det|^e`. -/
structure Segment (C E : Type) where
  core : CenteredSeg C
  center : E

/-- Degree of a Bernstein-Zelevinsky segment. -/
def Segment.segDeg {C E : Type} (CS : CuspSpec C) (s : Segment C E) : Nat :=
  s.core.segDeg CS

/-- Convert an endpoint segment `[ν^x ρ, ν^y ρ]` to centered-shift form `ν^e Δ_0`
    with `e = x + steps/2`. -/
def endpointToSegment {C E : Type} (S : ExpSpec E) (s : EndpointSeg C E S) : Segment C E :=
  { core := { cusp := s.cusp, steps := s.steps }
    center := S.add s.startExp (S.half (s.steps : Int)) }

/-- Convert a centered-shift segment `ν^e Δ_0` to endpoint form
    `[ν^{e - steps/2} ρ, ν^{e + steps/2} ρ]`. -/
def segmentToEndpoint {C E : Type} (S : ExpSpec E) (s : Segment C E) : EndpointSeg C E S :=
  { cusp := s.core.cusp
    startExp := S.add s.center (S.neg (S.half (s.core.steps : Int)))
    endExp := S.add s.center (S.half (s.core.steps : Int))
    steps := s.core.steps
    span_eq := by
      have h2 : (2 * (s.core.steps : Int)) = (s.core.steps : Int) + (s.core.steps : Int) := by
        omega
      rw [h2, S.half_add, S.add_assoc, ← S.add_assoc (S.neg _), S.add_comm (S.neg _),
          S.add_neg, S.zero_add] }

/-- A tempered representation of `GL_m(F)` modeled as a finite multiset of unitary
    discrete series (centered segments), uniquely determining the inner partition of `m`. -/
abbrev TemperedDatum (C : Type) := MSet (CenteredSeg C)

/-- Total degree of a tempered datum. -/
def temperedDeg {C : Type} (CS : CuspSpec C) (τ : TemperedDatum C) : Nat :=
  MSet.sumNat (CenteredSeg.segDeg CS) τ

/-- The second (inner) partition carried by a tempered datum: the multiset of discrete-series
    block degrees `d(ρ_j)(steps_j + 1)` summing to `temperedDeg CS τ`. -/
def innerPartition {C : Type} (CS : CuspSpec C) (τ : TemperedDatum C) : MSet Nat :=
  MSet.map (CenteredSeg.segDeg CS) τ

/-- Strict descending order on a list of exponents `a_1 > a_2 > ... > a_r`
    (the open positive Weyl chamber condition `a ∈ a_P^{*+}`). -/
def StrictlyDesc {E : Type} (S : ExpSpec E) : List E → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => S.lt b a ∧ StrictlyDesc S (b :: rest)

/-- Weak descending order on a list of exponents `a_1 ≥ a_2 ≥ ... ≥ a_k`. -/
def WeaklyDesc {E : Type} (S : ExpSpec E) : List E → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => (S.lt b a ∨ b = a) ∧ WeaklyDesc S (b :: rest)

/-- One Levi factor `(n_i, τ_i, a_i)` of a Langlands triple `(P, τ, a)`. -/
structure LanglandsBlock (C E : Type) where
  blockDeg : Nat
  tempered : TemperedDatum C
  exp : E

/-- Validity of a Langlands datum `(P, τ, a)` of total degree `n`. -/
structure ValidLanglands {C E : Type} (CS : CuspSpec C) (S : ExpSpec E) (n : Nat)
    (blocks : List (LanglandsBlock C E)) : Prop where
  pos_deg : ∀ b ∈ blocks, 0 < b.blockDeg
  deg_match : ∀ b ∈ blocks, temperedDeg CS b.tempered = b.blockDeg
  total_deg : listSumNat LanglandsBlock.blockDeg blocks = n
  strict_exp : StrictlyDesc S (blocks.map LanglandsBlock.exp)

/-- Valid Langlands data `(P, τ, a)` for `GL_n(F)`. -/
abbrev LanglandsDatum {C E : Type} (CS : CuspSpec C) (S : ExpSpec E) (n : Nat) :=
  { blocks : List (LanglandsBlock C E) // ValidLanglands CS S n blocks }

/-- Total degree of a Bernstein-Zelevinsky multisegment. -/
def bzDeg {C E : Type} (CS : CuspSpec C) (m : MSet (Segment C E)) : Nat :=
  MSet.sumNat (Segment.segDeg CS) m

/-- Valid Bernstein-Zelevinsky multisegments of total degree `n`. -/
abbrev BZMultisegment {C : Type} (CS : CuspSpec C) (E : Type) (n : Nat) :=
  { m : MSet (Segment C E) // bzDeg CS m = n }

/-- Outer Langlands parabolic composition `(n_1, ..., n_r)` extracted from a Langlands datum. -/
def langlandsParabolic {C E : Type} {CS : CuspSpec C} {S : ExpSpec E} {n : Nat}
    (L : LanglandsDatum CS S n) : List Nat :=
  L.1.map LanglandsBlock.blockDeg

/-- Strictly dominant exponent tuple `(a_1, ..., a_r)` extracted from a Langlands datum. -/
def langlandsExps {C E : Type} {CS : CuspSpec C} {S : ExpSpec E} {n : Nat}
    (L : LanglandsDatum CS S n) : List E :=
  L.1.map LanglandsBlock.exp

/-- Weighted central character exponent `∑ n_i · a_i` of a Langlands datum. -/
def langlandsCentralExp {C E : Type} {CS : CuspSpec C} {S : ExpSpec E} {n : Nat}
    (L : LanglandsDatum CS S n) : E :=
  listSumExp S (fun b => S.scaleNat b.blockDeg b.exp) L.1

/-- Weighted central character exponent `∑ deg(Δ) · e(Δ)` of a BZ multisegment. -/
def bzCentralExp {C E : Type} (CS : CuspSpec C) (S : ExpSpec E)
    (m : MSet (Segment C E)) : E :=
  MSet.sumExp S (fun s => S.scaleNat (s.segDeg CS) s.center) m

/-- Union of all inner tempered partitions across the Levi blocks of a Langlands datum. -/
def langlandsRefinedPartition {C E : Type} {CS : CuspSpec C} {S : ExpSpec E} {n : Nat}
    (L : LanglandsDatum CS S n) : MSet Nat :=
  MSet.concat (L.1.map (fun b => innerPartition CS b.tempered))

/-- Multiset of segment degrees of a BZ multisegment. -/
def bzSegmentDegrees {C E : Type} (CS : CuspSpec C) (m : MSet (Segment C E)) : MSet Nat :=
  MSet.map (Segment.segDeg CS) m

/-- Forward map (Langlands → Bernstein-Zelevinsky): twist every centered segment in block
    `τ_i` by `a_i` and concatenate across all Levi blocks of `P`. -/
def langlandsToBZRaw {C E : Type} (blocks : List (LanglandsBlock C E)) : MSet (Segment C E) :=
  MSet.concat (blocks.map (fun b => MSet.map (fun c => ({ core := c, center := b.exp } : Segment C E)) b.tempered))

/-- Insert an exponent into a strictly decreasing deduplicated list. -/
def insertDescUnique {E : Type} (S : ExpSpec E) (x : E) : List E → List E
  | [] => [x]
  | y :: ys =>
      letI := S.decEq
      letI := S.decLt
      if x = y then y :: ys
      else if S.lt y x then x :: y :: ys
      else y :: insertDescUnique S x ys

/-- Strictly decreasing list of distinct central exponents appearing in a list of segments. -/
def distinctExpsDesc {C E : Type} (S : ExpSpec E) : List (Segment C E) → List E
  | [] => []
  | s :: ss => insertDescUnique S s.center (distinctExpsDesc S ss)

/-- Filter a list of segments to those with central exponent `a` and un-twist them to
    centered segments. -/
def levelSetTemperedList {C E : Type} (S : ExpSpec E) (a : E) (xs : List (Segment C E)) :
    List (CenteredSeg C) :=
  letI := S.decEq
  (xs.filter (fun s => decide (s.center = a))).map Segment.core

/-- Construct the list of Langlands blocks from a list of segments by grouping along the
    level sets of the central exponent in strictly decreasing order. -/
def bzListToLanglandsBlocks {C E : Type} (CS : CuspSpec C) (S : ExpSpec E)
    (xs : List (Segment C E)) : List (LanglandsBlock C E) :=
  (distinctExpsDesc S xs).map fun a =>
    let cs := levelSetTemperedList S a xs
    { blockDeg := listSumNat (CenteredSeg.segDeg CS) cs
      tempered := MSet.ofList cs
      exp := a }

/-- Coarsen a weakly decreasing list of `(degree, exponent)` blocks by merging adjacent
    blocks with equal exponent into a strictly decreasing Langlands parabolic. -/
def coarsenByExp {E : Type} (S : ExpSpec E) : List (Nat × E) → List (Nat × E)
  | [] => []
  | (m, a) :: rest =>
      letI := S.decEq
      match coarsenByExp S rest with
      | [] => [(m, a)]
      | (n, b) :: tail =>
          if a = b then (m + n, b) :: tail
          else (m, a) :: (n, b) :: tail

/-- Explicit Steinberg BZ multisegment of degree `n ≥ 1`: a single centered segment of length `n`. -/
def steinbergBZRaw (n : Nat) : MSet (Segment Unit Int) :=
  MSet.ofList [{ core := { cusp := (), steps := n - 1 }, center := 0 }]

/-- Explicit unitary principal series BZ multisegment of degree `n`: `n` centered segments of length `1`. -/
def principalBZRaw (n : Nat) : MSet (Segment Unit Int) :=
  MSet.ofList (List.replicate n { core := { cusp := (), steps := 0 }, center := 0 })

/-- Main theorem establishing the full deduction of the Bernstein-Zelevinsky classification
    from the second description of the Langlands classification, including:
    (1) Exact endpoint ↔ centered-shift bijection with midpoint `2e = x + y`;
    (2) Exact two-sided bijection `LanglandsDatum CS S n ≃ BZMultisegment CS E n`
        for every supercuspidal spectrum `CS`, ordered exponent module `S`, and degree `n`;
    (3) Conservation of weighted central character `∑ n_i a_i = ∑ deg(Δ) e(Δ)` and exact
        refinement equality between the union of inner tempered partitions and segment degrees;
    (4) Parabolic coarsening of weakly dominant `(m_j, a_j)` blocks by equal-exponent level sets
        into strictly dominant Langlands parabolics preserving total degree and block count bound;
    (5) Explicit separation theorem for every `n ≥ 2`: `steinbergBZ` and `principalBZ` share
        the exact same Langlands parabolic `P = [n]` and homomorphism `a = [0]`, yet have
        distinct inner partitions (`card = 1` vs `card = n`) and distinct Langlands data,
        proving the second partition comes from the tempered datum `τ`, not from `a` alone. -/
theorem main :
    (∀ (C E : Type) (S : ExpSpec E) (s : EndpointSeg C E S),
      segmentToEndpoint S (endpointToSegment S s) = s ∧
      S.add (endpointToSegment S s).center (endpointToSegment S s).center =
        S.add s.startExp s.endExp) ∧
    (∀ (C E : Type) (S : ExpSpec E) (s : Segment C E),
      endpointToSegment S (segmentToEndpoint S s) = s) ∧
    (∀ (C E : Type) (CS : CuspSpec C) (S : ExpSpec E) (n : Nat),
      ∃ (toBZ : LanglandsDatum CS S n → BZMultisegment CS E n)
        (toL : BZMultisegment CS E n → LanglandsDatum CS S n),
        (∀ L, (toBZ L).1 = langlandsToBZRaw L.1) ∧
        (∀ xs (h : bzDeg CS (MSet.ofList xs) = n),
          (toL ⟨MSet.ofList xs, h⟩).1 = bzListToLanglandsBlocks CS S xs) ∧
        (∀ L, toL (toBZ L) = L) ∧
        (∀ M, toBZ (toL M) = M) ∧
        (∀ L, langlandsCentralExp L = bzCentralExp CS S (toBZ L).1) ∧
        (∀ L, langlandsRefinedPartition L = bzSegmentDegrees CS (toBZ L).1)) ∧
    (∀ (E : Type) (S : ExpSpec E) (xs : List (Nat × E)),
      (∀ p ∈ xs, 0 < p.1) →
      WeaklyDesc S (xs.map Prod.snd) →
      (∀ p ∈ coarsenByExp S xs, 0 < p.1) ∧
      listSumNat Prod.fst (coarsenByExp S xs) = listSumNat Prod.fst xs ∧
      StrictlyDesc S ((coarsenByExp S xs).map Prod.snd) ∧
      (coarsenByExp S xs).length ≤ xs.length) ∧
    (∀ (n : Nat), 2 ≤ n →
      ∃ (L_st L_ps : LanglandsDatum unitCuspSpec halfIntExpSpec n),
        langlandsToBZRaw L_st.1 = steinbergBZRaw n ∧
        langlandsToBZRaw L_ps.1 = principalBZRaw n ∧
        langlandsParabolic L_st = [n] ∧
        langlandsParabolic L_ps = [n] ∧
        langlandsExps L_st = [0] ∧
        langlandsExps L_ps = [0] ∧
        MSet.card (langlandsRefinedPartition L_st) = 1 ∧
        MSet.card (langlandsRefinedPartition L_ps) = n ∧
        L_st ≠ L_ps) := by
  sorry

end OMA.S_mo_302322
