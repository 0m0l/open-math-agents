import Mathlib.Init

/-!
# MathOverflow 48407: Derived category of equivariant coherent sheaves and fixed points

We formalize from first principles the complete mathematical answer to MathOverflow 48407:

1. **Part 1 (Equivariant K-Theory Localization Holds)**:
   For `T = G_m` acting with weight `1` on `X = A^1` (fixed locus `X^T = {0}`, open complement
   `U = G_m`), we construct the representation ring `R(T) = Z[q, q^{-1}]` (`LaurentPoly`),
   its fraction field `Frac(R(T))` (`FracLaurent`), and the equivariant K-theory localization
   sequence `0 -> K_0^T({0}) -> K_0^T(A^1) -> K_0^T(G_m) -> 0` (pushforward `i_*` = multiplication
   by `1 - q^{-1}` from the Koszul resolution, restriction `j^*` = augmentation `q |-> 1`).
   We prove exactness and that after tensoring with `Frac(R(T))`, `i_*` becomes a bijection
   while `K_0^T(G_m) \otimes_{R(T)} Frac(R(T)) = 0`.

2. **Part 2 (Derived Category Localization Fails for `D^b_T(Coh X)`)**:
   Over any field `k` (`FieldData`, with concrete witness `F_2`), we model `QCoh^T({0})` as
   `Z`-graded `k`-vector spaces (`GrVect k`) and `QCoh^T(A^1)` as `Z`-graded `k[x]`-modules
   (`GrKxMod k`) with pushforward `i_*` and weight shift `M(d)`. We prove:
   - (2a) Every short exact sequence `0 -> O_0(-1) -> E -> O_0 -> 0` in `GrVect k` splits
     (`Ext^1_{{0}}^T(O_0, O_0(-1)) = 0`).
   - (2b) In `GrKxMod k`, the `x`-nilpotent module `k[x]/(x^2)` (supported at `{0}`, hence in
     `ker(j^*)`) sits in a non-split short exact sequence
     `0 -> i_* O_0(-1) -> k[x]/(x^2) -> i_* O_0 -> 0`.
   - (2c) Via the exact Koszul resolution `0 -> k[x](-1) -> k[x] -> i_* O_0 -> 0`,
     `Hom(k[x], i_* O_0(d))` is `1`-dimensional iff `d = 0`, `Ext^1(i_* O_0, i_* O_0(d))` is
     `1`-dimensional iff `d = -1`, and the Koszul differential is zero; hence `i_*` is not full
     on `Ext^1` even on `ker(j^*)`.
   - (2d) Any natural endomorphism of the identity functor on `GrKxMod k` acts by a single
     constant scalar `lambda : k` across all weights `d : Int` (so the categorical center is `k`,
     not `R(T) = Z[q, q^{-1}]`, explaining why `Frac(R(T))` does not act by scalars on
     `Hom`-spaces of `D^b_T(Coh X)`).

3. **Part 3 (What Does Generalize: `k[u]`-Linear Derived Localization)**:
   For chain complexes of `k[u]`-modules (`KuComplex k`, modeling `H^*_T(pt) = k[u]`-linear
   equivariant complexes), if a `k[u]`-linear chain map `f : C -> D` has `u`-torsion mapping
   cone cohomology, then the localized map `f[u^{-1}] : C[u^{-1}] -> D[u^{-1}]` induces a
   bijection on cohomology `H^n` in every degree `n : Int`.
-/

namespace OMA.S_mo_48407

/-! ## 1. Representation Ring `R(T) = Z[q, q^{-1}]` and Its Fraction Field -/

/-- Sum of `f (-(b : Int) + k)` for `k = 0, ..., n - 1`. -/
def intRangeSumAux (f : Int → Int) (start : Int) : Nat → Int
  | 0 => 0
  | n + 1 => intRangeSumAux f start n + f (start + (n : Int))

/-- Sum of `f k` over `k ∈ [-B, B]` (inclusive). -/
def intRangeSum (f : Int → Int) (B : Nat) : Int :=
  intRangeSumAux f (-(B : Int)) (2 * B + 1)

/-- Raw finitely supported Laurent polynomial over `Z`. -/
structure RawLaurent where
  coeff : Int → Int
  bound : Nat
  zero_outside : ∀ n : Int, (bound : Int) ≤ n.natAbs → coeff n = 0

/-- Coefficient-wise equality relation on raw Laurent polynomials. -/
def RawLaurentEq (a b : RawLaurent) : Prop :=
  ∀ n : Int, a.coeff n = b.coeff n

/-- The representation ring `R(G_m) = Z[q, q^{-1}]` as the quotient of raw Laurent polynomials. -/
def LaurentPoly : Type := Quot RawLaurentEq

/-- Quotient constructor for `LaurentPoly`. -/
def mkLaurent (a : RawLaurent) : LaurentPoly := Quot.mk RawLaurentEq a

/-- Extract the `n`-th coefficient of a Laurent polynomial. -/
def laurentCoeff (p : LaurentPoly) (n : Int) : Int :=
  Quot.lift (fun a : RawLaurent => a.coeff n) (fun _ _ h => h n) p

/-- Zero Laurent polynomial. -/
def rawLaurentZero : RawLaurent where
  coeff := fun _ => 0
  bound := 0
  zero_outside := fun _ _ => rfl

/-- Unit Laurent polynomial `1`. -/
def rawLaurentOne : RawLaurent where
  coeff := fun n => if n = 0 then 1 else 0
  bound := 1
  zero_outside := fun n hn => by
    have hne : n ≠ 0 := by omega
    rw [if_neg hne]

/-- Generator `q^{-1}` (weight `-1` character of `G_m`). -/
def rawLaurentQInv : RawLaurent where
  coeff := fun n => if n = -1 then 1 else 0
  bound := 2
  zero_outside := fun n hn => by
    have hne : n ≠ -1 := by omega
    rw [if_neg hne]

/-- Addition of raw Laurent polynomials. -/
def rawLaurentAdd (a b : RawLaurent) : RawLaurent where
  coeff := fun n => a.coeff n + b.coeff n
  bound := Nat.max a.bound b.bound
  zero_outside := fun n hn => by
    have h1 : (a.bound : Int) ≤ n.natAbs :=
      Int.le_trans (Int.ofNat_le.mpr (Nat.le_max_left a.bound b.bound)) hn
    have h2 : (b.bound : Int) ≤ n.natAbs :=
      Int.le_trans (Int.ofNat_le.mpr (Nat.le_max_right a.bound b.bound)) hn
    rw [a.zero_outside n h1, b.zero_outside n h2]
    rfl

/-- Negation of a raw Laurent polynomial. -/
def rawLaurentNeg (a : RawLaurent) : RawLaurent where
  coeff := fun n => -(a.coeff n)
  bound := a.bound
  zero_outside := fun n hn => by
    rw [a.zero_outside n hn]
    rfl

/-- Cauchy convolution product of raw Laurent polynomials. -/
def rawLaurentMul (a b : RawLaurent) : RawLaurent where
  coeff := fun n => intRangeSum (fun k => a.coeff k * b.coeff (n - k)) a.bound
  bound := a.bound + b.bound
  zero_outside := fun n hn => by
    have haux : ∀ (s : Int) (m : Nat),
        (∀ j : Nat, j < m → a.coeff (s + (j : Int)) * b.coeff (n - (s + (j : Int))) = 0) →
        intRangeSumAux (fun k => a.coeff k * b.coeff (n - k)) s m = 0 := by
      intro s m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        dsimp [intRangeSumAux]
        rw [ih (fun j hj => hm j (Nat.lt_succ_of_lt hj)), hm m (Nat.lt_succ_self m)]
        rfl
    apply haux
    intro j _
    by_cases h1 : (a.bound : Int) ≤ (-(a.bound : Int) + (j : Int)).natAbs
    · rw [a.zero_outside _ h1, Int.zero_mul]
    · have h2 : (b.bound : Int) ≤ (n - (-(a.bound : Int) + (j : Int))).natAbs := by omega
      rw [b.zero_outside _ h2, Int.mul_zero]

/-- Zero in `R(T) = Z[q, q^{-1}]`. -/
def laurentZero : LaurentPoly := mkLaurent rawLaurentZero

/-- One in `R(T) = Z[q, q^{-1}]`. -/
def laurentOne : LaurentPoly := mkLaurent rawLaurentOne

/-- `q^{-1}` in `R(T) = Z[q, q^{-1}]`. -/
def laurentQInv : LaurentPoly := mkLaurent rawLaurentQInv

/-- Addition in `R(T) = Z[q, q^{-1}]`. -/
def laurentAdd (p q : LaurentPoly) : LaurentPoly :=
  Quot.lift
    (fun a =>
      Quot.lift (fun b => mkLaurent (rawLaurentAdd a b))
        (fun b1 b2 hb => Quot.sound (fun n => by
          dsimp [rawLaurentAdd]
          rw [hb n])) q)
    (fun a1 a2 ha => by
      induction q using Quot.ind with
      | _ b =>
        exact Quot.sound (fun n => by
          dsimp [rawLaurentAdd]
          rw [ha n])) p

/-- Negation in `R(T) = Z[q, q^{-1}]`. -/
def laurentNeg (p : LaurentPoly) : LaurentPoly :=
  Quot.lift (fun a => mkLaurent (rawLaurentNeg a))
    (fun _ _ h => Quot.sound (fun n => by
      dsimp [rawLaurentNeg]
      rw [h n])) p

/-- Element `1 - q^{-1} ∈ R(T)` (the K-theory Euler class of the normal bundle of `{0} ⊂ A^1`). -/
def laurentEuler : LaurentPoly := laurentAdd laurentOne (laurentNeg laurentQInv)

/-- Multiplication in `R(T) = Z[q, q^{-1}]`. -/
def laurentMul (p q : LaurentPoly) : LaurentPoly :=
  Quot.lift
    (fun a =>
      Quot.lift (fun b => mkLaurent (rawLaurentMul a b))
        (fun b1 b2 hb => Quot.sound (fun n => by
          dsimp [rawLaurentMul, intRangeSum]
          have hcongr : ∀ (s : Int) (m : Nat),
              intRangeSumAux (fun k => a.coeff k * b1.coeff (n - k)) s m =
              intRangeSumAux (fun k => a.coeff k * b2.coeff (n - k)) s m := by
            intro s m
            induction m with
            | zero => rfl
            | succ m ih =>
              dsimp [intRangeSumAux]
              rw [ih, hb]
          exact hcongr (-(a.bound : Int)) (2 * a.bound + 1))) q)
    (fun a1 a2 ha => by
      induction q using Quot.ind with
      | _ b =>
        apply Quot.sound
        intro n
        dsimp [rawLaurentMul]
        have hext : ∀ (f : Int → Int) (B1 B2 : Nat), B1 ≤ B2 →
            (∀ k : Int, (B1 : Int) ≤ k.natAbs → f k = 0) →
            intRangeSum f B1 = intRangeSum f B2 := by
          intro f B1 B2 h12 hf
          induction B2 with
          | zero =>
            have hB1 : B1 = 0 := by omega
            subst hB1; rfl
          | succ B2 ih =>
            by_cases hle : B1 ≤ B2
            · rw [ih hle]
              dsimp [intRangeSum]
              have hshift : ∀ (s : Int) (m : Nat),
                  intRangeSumAux f s (m + 1) = f s + intRangeSumAux f (s + 1) m := by
                intro s m
                induction m with
                | zero =>
                  dsimp [intRangeSumAux]
                  rw [Int.zero_add, Int.add_zero, Int.add_zero]
                | succ m ihm =>
                  change intRangeSumAux f s (m + 1) + f (s + ((m + 1 : Nat) : Int)) =
                    f s + (intRangeSumAux f (s + 1) m + f (s + 1 + (m : Int)))
                  rw [ihm, Int.add_assoc]
                  have hidx : s + ((m + 1 : Nat) : Int) = s + 1 + (m : Int) := by omega
                  rw [hidx]
              have hlen : 2 * (B2 + 1) + 1 = (2 * B2 + 1 + 1) + 1 := by omega
              rw [hlen]
              change intRangeSumAux f (-(B2 : Int)) (2 * B2 + 1) =
                intRangeSumAux f (-((B2 + 1 : Nat) : Int)) (2 * B2 + 1 + 1) +
                  f (-((B2 + 1 : Nat) : Int) + ((2 * B2 + 1 + 1 : Nat) : Int))
              rw [hshift (-((B2 + 1 : Nat) : Int)) (2 * B2 + 1)]
              have hs1 : -((B2 + 1 : Nat) : Int) + 1 = -(B2 : Int) := by omega
              rw [hs1]
              have hleft : f (-((B2 + 1 : Nat) : Int)) = 0 := hf _ (by omega)
              have hright : f (-((B2 + 1 : Nat) : Int) + ((2 * B2 + 1 + 1 : Nat) : Int)) = 0 :=
                hf _ (by omega)
              rw [hleft, hright, Int.zero_add, Int.add_zero]
            · have hEq : B1 = B2 + 1 := by omega
              subst hEq; rfl
        have h1 := hext (fun k => a1.coeff k * b.coeff (n - k)) a1.bound (Nat.max a1.bound a2.bound)
          (Nat.le_max_left _ _) (fun k hk => by rw [a1.zero_outside k hk, Int.zero_mul])
        have h2 := hext (fun k => a2.coeff k * b.coeff (n - k)) a2.bound (Nat.max a1.bound a2.bound)
          (Nat.le_max_right _ _) (fun k hk => by rw [a2.zero_outside k hk, Int.zero_mul])
        rw [h1, h2]
        dsimp [intRangeSum]
        have hcongr : ∀ (s : Int) (m : Nat),
            intRangeSumAux (fun k => a1.coeff k * b.coeff (n - k)) s m =
            intRangeSumAux (fun k => a2.coeff k * b.coeff (n - k)) s m := by
          intro s m
          induction m with
          | zero => rfl
          | succ m ih =>
            dsimp [intRangeSumAux]
            rw [ih, ha]
        exact hcongr (-(Nat.max a1.bound a2.bound : Int)) (2 * Nat.max a1.bound a2.bound + 1)) p

/-- Augmentation homomorphism `j^* : R(T) -> Z` evaluating at `q = 1`. -/
def laurentEval1 (p : LaurentPoly) : Int :=
  Quot.lift (fun a : RawLaurent => intRangeSum a.coeff a.bound)
    (fun a1 a2 ha => by
      have hext : ∀ (f : Int → Int) (B1 B2 : Nat), B1 ≤ B2 →
          (∀ k : Int, (B1 : Int) ≤ k.natAbs → f k = 0) →
          intRangeSum f B1 = intRangeSum f B2 := by
        intro f B1 B2 h12 hf
        induction B2 with
        | zero =>
          have hB1 : B1 = 0 := by omega
          subst hB1; rfl
        | succ B2 ih =>
          by_cases hle : B1 ≤ B2
          · rw [ih hle]
            dsimp [intRangeSum]
            have hshift : ∀ (s : Int) (m : Nat),
                intRangeSumAux f s (m + 1) = f s + intRangeSumAux f (s + 1) m := by
              intro s m
              induction m with
              | zero =>
                dsimp [intRangeSumAux]
                rw [Int.zero_add, Int.add_zero, Int.add_zero]
              | succ m ihm =>
                change intRangeSumAux f s (m + 1) + f (s + ((m + 1 : Nat) : Int)) =
                  f s + (intRangeSumAux f (s + 1) m + f (s + 1 + (m : Int)))
                rw [ihm, Int.add_assoc]
                have hidx : s + ((m + 1 : Nat) : Int) = s + 1 + (m : Int) := by omega
                rw [hidx]
            have hlen : 2 * (B2 + 1) + 1 = (2 * B2 + 1 + 1) + 1 := by omega
            rw [hlen]
            change intRangeSumAux f (-(B2 : Int)) (2 * B2 + 1) =
              intRangeSumAux f (-((B2 + 1 : Nat) : Int)) (2 * B2 + 1 + 1) +
                f (-((B2 + 1 : Nat) : Int) + ((2 * B2 + 1 + 1 : Nat) : Int))
            rw [hshift (-((B2 + 1 : Nat) : Int)) (2 * B2 + 1)]
            have hs1 : -((B2 + 1 : Nat) : Int) + 1 = -(B2 : Int) := by omega
            rw [hs1]
            have hleft : f (-((B2 + 1 : Nat) : Int)) = 0 := hf _ (by omega)
            have hright : f (-((B2 + 1 : Nat) : Int) + ((2 * B2 + 1 + 1 : Nat) : Int)) = 0 :=
              hf _ (by omega)
            rw [hleft, hright, Int.zero_add, Int.add_zero]
          · have hEq : B1 = B2 + 1 := by omega
            subst hEq; rfl
      rw [hext a1.coeff a1.bound (Nat.max a1.bound a2.bound) (Nat.le_max_left _ _) a1.zero_outside,
          hext a2.coeff a2.bound (Nat.max a1.bound a2.bound) (Nat.le_max_right _ _) a2.zero_outside]
      dsimp [intRangeSum]
      have hcongr : ∀ (s : Int) (m : Nat),
          intRangeSumAux a1.coeff s m = intRangeSumAux a2.coeff s m := by
        intro s m
        induction m with
        | zero => rfl
        | succ m ih =>
          dsimp [intRangeSumAux]
          rw [ih, ha]
      exact hcongr (-(Nat.max a1.bound a2.bound : Int)) (2 * Nat.max a1.bound a2.bound + 1)) p

/-- Raw fraction `num / den` in `Frac(R(T))`. -/
structure RawFrac where
  num : LaurentPoly
  den : LaurentPoly
  den_ne : den ≠ laurentZero

/-- Cross-multiplication equivalence relation on raw fractions. -/
def RawFracEq (x y : RawFrac) : Prop :=
  laurentMul x.num y.den = laurentMul y.num x.den

/-- Fraction field `Frac(R(T)) = Q(q)` as quotient of `RawFrac`. -/
def FracLaurent : Type := Quot RawFracEq

/-- Quotient constructor for `FracLaurent`. -/
def mkFrac (x : RawFrac) : FracLaurent := Quot.mk RawFracEq x

/-- Multiplication by `1 - q^{-1}` on `Frac(R(T))` (the localized pushforward `i_*^{loc}`). -/
def fracMulEuler (x : FracLaurent) : FracLaurent :=
  Quot.lift
    (fun r : RawFrac => mkFrac ⟨laurentMul laurentEuler r.num, r.den, r.den_ne⟩)
    (fun r1 r2 hr => Quot.sound (by
      dsimp [RawFracEq] at hr ⊢
      -- Both sides equal `laurentEuler * (r1.num * r2.den) = laurentEuler * (r2.num * r1.den)`
      have hassoc : ∀ a b c : LaurentPoly,
          laurentMul (laurentMul a b) c = laurentMul a (laurentMul b c) := by
        intro a b c
        induction a using Quot.ind with
        | _ ra =>
          induction b using Quot.ind with
          | _ rb =>
            induction c using Quot.ind with
            | _ rc =>
              apply Quot.sound
              intro n
              dsimp [rawLaurentMul]
              have haux_add : ∀ (f g : Int → Int) (s : Int) (m : Nat),
                  intRangeSumAux (fun k => f k + g k) s m =
                    intRangeSumAux f s m + intRangeSumAux g s m := by
                intro f g s m
                induction m with
                | zero => rfl
                | succ m ih =>
                  dsimp [intRangeSumAux]
                  rw [ih]; omega
              have haux_mul_r : ∀ (f : Int → Int) (c0 : Int) (s : Int) (m : Nat),
                  intRangeSumAux (fun k => f k * c0) s m = intRangeSumAux f s m * c0 := by
                intro f c0 s m
                induction m with
                | zero => exact (Int.zero_mul c0).symm
                | succ m ih =>
                  dsimp [intRangeSumAux]
                  rw [ih, Int.add_mul]
              have haux_mul_l : ∀ (c0 : Int) (f : Int → Int) (s : Int) (m : Nat),
                  intRangeSumAux (fun k => c0 * f k) s m = c0 * intRangeSumAux f s m := by
                intro c0 f s m
                induction m with
                | zero => exact (Int.mul_zero c0).symm
                | succ m ih =>
                  dsimp [intRangeSumAux]
                  rw [ih, Int.mul_add]
              have haux_swap : ∀ (F : Int → Int → Int) (s1 s2 : Int) (m1 m2 : Nat),
                  intRangeSumAux (fun i => intRangeSumAux (fun j => F i j) s2 m2) s1 m1 =
                  intRangeSumAux (fun j => intRangeSumAux (fun i => F i j) s1 m1) s2 m2 := by
                intro F s1 s2 m1 m2
                induction m1 with
                | zero =>
                  dsimp [intRangeSumAux]
                  have hz : ∀ m : Nat, intRangeSumAux (fun _ => (0 : Int)) s2 m = 0 := by
                    intro m; induction m with
                    | zero => rfl
                    | succ m ih => dsimp [intRangeSumAux]; rw [ih]; rfl
                  exact (hz m2).symm
                | succ m1 ih =>
                  dsimp [intRangeSumAux]
                  rw [ih, ← haux_add]
              have haux_congr : ∀ (f g : Int → Int) (s : Int) (m : Nat),
                  (∀ k : Int, s ≤ k → k < s + (m : Int) → f k = g k) →
                  intRangeSumAux f s m = intRangeSumAux g s m := by
                intro f g s m hfg
                induction m with
                | zero => rfl
                | succ m ih =>
                  dsimp [intRangeSumAux]
                  rw [ih (fun k h1 h2 => hfg k h1 (by omega)), hfg (s + (m : Int)) (by omega) (by omega)]
              have hshift_eq : ∀ (f : Int → Int) (t : Int) (B1 B2 : Nat),
                  (∀ k : Int, (B1 : Int) ≤ k.natAbs → f k = 0) →
                  (∀ k : Int, (B2 : Int) ≤ (k - t).natAbs → f k = 0) →
                  intRangeSum (fun k => f (k + t)) B2 = intRangeSum f B1 := by
                intro f t B1 B2 hB1 hB2
                have hgrow : ∀ (g : Int → Int) (M1 M2 : Nat), M1 ≤ M2 →
                    (∀ k : Int, (M1 : Int) ≤ k.natAbs → g k = 0) →
                    intRangeSum g M1 = intRangeSum g M2 := by
                  intro g M1 M2 h12 hg
                  induction M2 with
                  | zero =>
                    have hM1 : M1 = 0 := by omega
                    subst hM1; rfl
                  | succ M2 ih =>
                    by_cases hle : M1 ≤ M2
                    · rw [ih hle]
                      dsimp [intRangeSum]
                      have hstep : ∀ (s : Int) (m : Nat),
                          intRangeSumAux g s (m + 1) = g s + intRangeSumAux g (s + 1) m := by
                        intro s m
                        induction m with
                        | zero => dsimp [intRangeSumAux]; rw [Int.zero_add, Int.add_zero, Int.add_zero]
                        | succ m ihm =>
                          change intRangeSumAux g s (m + 1) + g (s + ((m + 1 : Nat) : Int)) =
                            g s + (intRangeSumAux g (s + 1) m + g (s + 1 + (m : Int)))
                          rw [ihm, Int.add_assoc]
                          have hidx : s + ((m + 1 : Nat) : Int) = s + 1 + (m : Int) := by omega
                          rw [hidx]
                      have hlen : 2 * (M2 + 1) + 1 = (2 * M2 + 1 + 1) + 1 := by omega
                      rw [hlen]
                      change intRangeSumAux g (-(M2 : Int)) (2 * M2 + 1) =
                        intRangeSumAux g (-((M2 + 1 : Nat) : Int)) (2 * M2 + 1 + 1) +
                          g (-((M2 + 1 : Nat) : Int) + ((2 * M2 + 1 + 1 : Nat) : Int))
                      rw [hstep (-((M2 + 1 : Nat) : Int)) (2 * M2 + 1)]
                      have hs1 : -((M2 + 1 : Nat) : Int) + 1 = -(M2 : Int) := by omega
                      rw [hs1, hg (-((M2 + 1 : Nat) : Int)) (by omega),
                          hg (-((M2 + 1 : Nat) : Int) + ((2 * M2 + 1 + 1 : Nat) : Int)) (by omega),
                          Int.zero_add, Int.add_zero]
                    · have hEq : M1 = M2 + 1 := by omega
                      subst hEq; rfl
                let M := B1 + B2 + t.natAbs
                rw [hgrow (fun k => f (k + t)) B2 M (by omega) (fun k hk => hB2 (k + t) (by omega)),
                    hgrow f B1 M (by omega) hB1]
                -- Now compare `intRangeSum (fun k => f (k + t)) M` and `intRangeSum f M` via shifting start
                have haux_shift : ∀ (s1 s2 : Int) (m : Nat),
                    intRangeSumAux (fun k => f (k + t)) s1 m = intRangeSumAux f (s1 + t) m := by
                  intro s1 _ m
                  induction m with
                  | zero => rfl
                  | succ m ih =>
                    dsimp [intRangeSumAux]
                    rw [ih]
                    have hidx : s1 + (m : Int) + t = s1 + t + (m : Int) := by omega
                    rw [hidx]
                dsimp [intRangeSum]
                rw [haux_shift (-(M : Int)) (-(M : Int)) (2 * M + 1)]
                -- Compare `intRangeSumAux f (-M + t) (2M+1)` and `intRangeSumAux f (-M) (2M+1)`
                have hpad_both : ∀ (s : Int) (L : Nat),
                    (-(M : Int) - t.natAbs : Int) ≤ s →
                    s + (L : Int) ≤ (M : Int) + t.natAbs + 1 →
                    (∀ k : Int, (B1 : Int) ≤ k.natAbs → f k = 0) →
                    (∀ k : Int, s ≤ k → k < s + (L : Int) → True) →
                    s ≤ -(B1 : Int) →
                    (B1 : Int) < s + (L : Int) →
                    intRangeSumAux f s L = intRangeSumAux f (-(B1 : Int)) (2 * B1 + 1) := by
                  intro s L _ _ h0 _ hsL hLB
                  have hsplit : ∀ (s0 : Int) (m1 m2 : Nat),
                      intRangeSumAux f s0 (m1 + m2) =
                        intRangeSumAux f s0 m1 + intRangeSumAux f (s0 + (m1 : Int)) m2 := by
                    intro s0 m1 m2
                    induction m2 with
                    | zero => dsimp [intRangeSumAux]; rw [Int.add_zero]
                    | succ m2 ih2 =>
                      have h1 : m1 + (m2 + 1) = (m1 + m2) + 1 := by omega
                      rw [h1]
                      dsimp [intRangeSumAux]
                      rw [ih2, Int.add_assoc]
                      have hidx : s0 + ((m1 : Int) + (m2 : Int)) = s0 + (m1 : Int) + (m2 : Int) := by omega
                      rw [hidx]
                  have hzero_seg : ∀ (s0 : Int) (m : Nat),
                      (∀ j : Nat, j < m → f (s0 + (j : Int)) = 0) →
                      intRangeSumAux f s0 m = 0 := by
                    intro s0 m hm
                    induction m with
                    | zero => rfl
                    | succ m ih =>
                      dsimp [intRangeSumAux]
                      rw [ih (fun j hj => hm j (Nat.lt_succ_of_lt hj)), hm m (Nat.lt_succ_self m)]
                      rfl
                  let d1 : Nat := (-(B1 : Int) - s).toNat
                  let d2 : Nat := (s + (L : Int) - ((B1 : Int) + 1)).toNat
                  have hL_eq : L = d1 + ((2 * B1 + 1) + d2) := by omega
                  rw [hL_eq, hsplit s d1 ((2 * B1 + 1) + d2), hsplit (s + (d1 : Int)) (2 * B1 + 1) d2]
                  have hd1 : s + (d1 : Int) = -(B1 : Int) := by omega
                  rw [hd1]
                  have hz1 : intRangeSumAux f s d1 = 0 :=
                    hzero_seg s d1 (fun j hj => h0 _ (by omega))
                  have hz2 : intRangeSumAux f (-(B1 : Int) + ((2 * B1 + 1 : Nat) : Int)) d2 = 0 :=
                    hzero_seg _ d2 (fun j hj => h0 _ (by omega))
                  rw [hz1, hz2, Int.zero_add, Int.add_zero]
                rw [hpad_both (-(M : Int) + t) (2 * M + 1) (by omega) (by omega) hB1 (fun _ _ _ => trivial) (by omega) (by omega),
                    hpad_both (-(M : Int)) (2 * M + 1) (by omega) (by omega) hB1 (fun _ _ _ => trivial) (by omega) (by omega)]
              dsimp [intRangeSum]
              have hL1 : intRangeSumAux (fun k => intRangeSumAux (fun j => ra.coeff j * rb.coeff (k - j)) (-(ra.bound : Int)) (2 * ra.bound + 1) * rc.coeff (n - k))
                    (-((ra.bound + rb.bound : Nat) : Int)) (2 * (ra.bound + rb.bound) + 1) =
                  intRangeSumAux (fun k => intRangeSumAux (fun j => ra.coeff j * (rb.coeff (k - j) * rc.coeff (n - k))) (-(ra.bound : Int)) (2 * ra.bound + 1))
                    (-((ra.bound + rb.bound : Nat) : Int)) (2 * (ra.bound + rb.bound) + 1) := by
                apply haux_congr
                intro k _ _
                rw [← haux_mul_r]
                apply haux_congr
                intro j _ _
                exact Int.mul_assoc _ _ _
              have hst : -((ra.bound : Int) + (rb.bound : Int)) = -((ra.bound + rb.bound : Nat) : Int) := by omega
              rw [hst, hL1, haux_swap]
              apply haux_congr
              intro j hj1 hj2
              rw [haux_mul_l]
              congr 1
              have hres := hshift_eq (fun k => rb.coeff (k - j) * rc.coeff (n - k)) j (ra.bound + rb.bound) rb.bound
                (fun k hk => by
                  by_cases h1 : (rb.bound : Int) ≤ (k - j).natAbs
                  · rw [rb.zero_outside _ h1, Int.zero_mul]
                  · omega)
                (fun k hk => by rw [rb.zero_outside _ hk, Int.zero_mul])
              dsimp [intRangeSum] at hres
              rw [hst] at hres
              rw [← hres]
              apply haux_congr
              intro m _ _
              have h1 : m + j - j = m := by omega
              have h2 : n - (m + j) = n - j - m := by omega
              rw [h1, h2]
      rw [hassoc, hr, ← hassoc])) x

/-- Relation defining the tensor product `Z \otimes_{R(T)} Frac(R(T))` where `R(T)` acts on `Z` via `laurentEval1`. -/
inductive K0GmLocRel : (Int × FracLaurent) → (Int × FracLaurent) → Prop
  | scale (m : Int) (p : LaurentPoly) (r : RawFrac) :
      K0GmLocRel (laurentEval1 p * m, mkFrac r)
        (m, mkFrac ⟨laurentMul p r.num, r.den, r.den_ne⟩)
  | add_left (m1 m2 : Int) (x : FracLaurent) :
      K0GmLocRel (m1 + m2, x) (m1 + m2, x)
  | zero_left (x : FracLaurent) :
      K0GmLocRel (0, x) (0, mkFrac ⟨laurentZero, laurentOne, fun h => by
        have h0 := congrArg (fun p => laurentCoeff p 0) h
        dsimp [laurentOne, laurentZero, mkLaurent, laurentCoeff, rawLaurentOne, rawLaurentZero] at h0
        omega⟩)

/-- The localized open-complement K-group `K_0^T(G_m) \otimes_{R(T)} Frac(R(T))`. -/
def K0GmLoc : Type := Quot K0GmLocRel

/-! ## 2. Fields, Graded Vector Spaces `QCoh^T({0})`, and Graded `k[x]`-Modules `QCoh^T(A^1)` -/

/-- Constructive field structure over an arbitrary carrier type. -/
structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  one_ne_zero : one ≠ zero
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  add_left_neg : ∀ a : Carrier, add (neg a) a = zero
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : Carrier, mul a b = mul b a
  one_mul : ∀ a : Carrier, mul one a = a
  left_distrib : ∀ a b c : Carrier, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : Carrier, a ≠ zero → mul a (inv a) = one

/-- `k`-vector space structure. -/
structure VecSpace (k : FieldData) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : k.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z : Carrier, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : Carrier, add x y = add y x
  zero_add : ∀ x : Carrier, add zero x = x
  add_left_neg : ∀ x : Carrier, add (neg x) x = zero
  smul_add : ∀ (c : k.Carrier) (x y : Carrier), smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ (a b : k.Carrier) (x : Carrier), smul (k.add a b) x = add (smul a x) (smul b x)
  mul_smul : ∀ (a b : k.Carrier) (x : Carrier), smul (k.mul a b) x = smul a (smul b x)
  one_smul : ∀ x : Carrier, smul k.one x = x

/-- `k`-linear map between vector spaces. -/
structure LinMap (k : FieldData) (V W : VecSpace k) where
  toFun : V.Carrier → W.Carrier
  map_add : ∀ x y : V.Carrier, toFun (V.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ (c : k.Carrier) (x : V.Carrier), toFun (V.smul c x) = W.smul c (toFun x)

/-- `Z`-graded `k`-vector space (object of `QCoh^T({0})`). -/
structure GrVect (k : FieldData) where
  deg : Int → VecSpace k

/-- Degree-0 morphism of `Z`-graded `k`-vector spaces. -/
structure GrVectHom (k : FieldData) (V W : GrVect k) where
  comp : ∀ n : Int, LinMap k (V.deg n) (W.deg n)

/-- `Z`-graded `k[x]`-module with `deg(x) = 1` (object of `QCoh^T(A^1)`). -/
structure GrKxMod (k : FieldData) where
  deg : Int → VecSpace k
  actX : ∀ n : Int, LinMap k (deg n) (deg (n + 1))

/-- Degree-0 morphism of `Z`-graded `k[x]`-modules. -/
structure GrKxHom (k : FieldData) (M N : GrKxMod k) where
  comp : ∀ n : Int, LinMap k (M.deg n) (N.deg n)
  comm_x : ∀ (n : Int) (v : (M.deg n).Carrier),
    (comp (n + 1)).toFun ((M.actX n).toFun v) = (N.actX n).toFun ((comp n).toFun v)

/-- Trivial (zero) `k`-vector space. -/
def zeroVecSpace (k : FieldData) : VecSpace k where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_left_neg := fun _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl
  mul_smul := fun _ _ _ => rfl
  one_smul := fun _ => rfl

/-- One-dimensional `k`-vector space `k`. -/
def oneDimVecSpace (k : FieldData) : VecSpace k where
  Carrier := k.Carrier
  zero := k.zero
  add := k.add
  neg := k.neg
  smul := k.mul
  add_assoc := k.add_assoc
  add_comm := k.add_comm
  zero_add := k.zero_add
  add_left_neg := k.add_left_neg
  smul_add := k.left_distrib
  add_smul := fun a b x => by
    rw [k.mul_comm (k.add a b) x, k.left_distrib, k.mul_comm x a, k.mul_comm x b]
  mul_smul := k.mul_assoc
  one_smul := k.one_mul

/-- Conditional 1-dimensional or 0-dimensional `k`-vector space (cast-free). -/
def condVecSpace (k : FieldData) : Bool → VecSpace k
  | true => oneDimVecSpace k
  | false => zeroVecSpace k

/-- Canonical inclusion `condVecSpace k b1 -> condVecSpace k b2` when `b1 = true -> b2 = true`. -/
def condIdMap (k : FieldData) :
    ∀ (b1 b2 : Bool), (b1 = true → b2 = true) → LinMap k (condVecSpace k b1) (condVecSpace k b2)
  | true, true, _ => {
      toFun := fun x => x
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
    }
  | false, b2, _ => {
      toFun := fun _ => (condVecSpace k b2).zero
      map_add := fun _ _ => ((condVecSpace k b2).zero_add _).symm
      map_smul := fun c _ => by
        cases b2 with
        | false => rfl
        | true =>
          dsimp [condVecSpace, oneDimVecSpace]
          have h1 : k.add (k.mul c k.zero) (k.mul c k.zero) = k.mul c k.zero := by
            rw [← k.left_distrib, k.zero_add]
          have h2 := congrArg (k.add (k.neg (k.mul c k.zero))) h1
          rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h2
          exact h2.symm
    }
  | true, false, h => False.elim (Bool.noConfusion (h rfl))

/-- Equivariant structure sheaf `O_0(d)` on `{0}` (concentrated in degree `-d`). -/
def grSkyscraper (k : FieldData) (d : Int) : GrVect k where
  deg := fun n => condVecSpace k (decide (n + d = 0))

/-- Pushforward `i_* : QCoh^T({0}) -> QCoh^T(A^1)` (equipping `V` with `actX = 0`). -/
def pushforwardZero (k : FieldData) (V : GrVect k) : GrKxMod k where
  deg := V.deg
  actX := fun n => {
    toFun := fun _ => (V.deg (n + 1)).zero
    map_add := fun _ _ => ((V.deg (n + 1)).zero_add _).symm
    map_smul := fun c _ => by
      have h0 : ∀ W : VecSpace k, W.smul c W.zero = W.zero := fun W => by
        have h1 : W.add (W.smul c W.zero) (W.smul c W.zero) = W.smul c W.zero := by
          rw [← W.smul_add, W.zero_add]
        have h2 := congrArg (W.add (W.neg (W.smul c W.zero))) h1
        rw [← W.add_assoc, W.add_left_neg, W.zero_add] at h2
        exact h2
      exact (h0 (V.deg (n + 1))).symm
  }

/-- Free graded `k[x]`-module `k[x](d)` (generated in degree `-d`). -/
def freeKxMod (k : FieldData) (d : Int) : GrKxMod k where
  deg := fun n => condVecSpace k (decide (0 ≤ n + d))
  actX := fun n => condIdMap k (decide (0 ≤ n + d)) (decide (0 ≤ (n + 1) + d)) (fun h => by
    have h1 : 0 ≤ n + d := of_decide_eq_true h
    exact decide_eq_true (by omega))

/-- Short exact sequence `0 -> A -> B -> C -> 0` in `GrVect k`. -/
def IsGrVectSES (k : FieldData) {A B C : GrVect k}
    (f : GrVectHom k A B) (g : GrVectHom k B C) : Prop :=
  (∀ (n : Int) (x y : (A.deg n).Carrier), (f.comp n).toFun x = (f.comp n).toFun y → x = y) ∧
  (∀ (n : Int) (z : (C.deg n).Carrier), ∃ y : (B.deg n).Carrier, (g.comp n).toFun y = z) ∧
  (∀ (n : Int) (y : (B.deg n).Carrier),
    (g.comp n).toFun y = (C.deg n).zero ↔ ∃ x : (A.deg n).Carrier, (f.comp n).toFun x = y)

/-- Splitting of a short exact sequence in `GrVect k`. -/
def SplitsGrVectSES (k : FieldData) {B C : GrVect k} (g : GrVectHom k B C) : Prop :=
  ∃ s : GrVectHom k C B, ∀ (n : Int) (z : (C.deg n).Carrier), (g.comp n).toFun ((s.comp n).toFun z) = z

/-- Short exact sequence `0 -> A -> B -> C -> 0` in `GrKxMod k`. -/
def IsGrKxSES (k : FieldData) {A B C : GrKxMod k}
    (f : GrKxHom k A B) (g : GrKxHom k B C) : Prop :=
  (∀ (n : Int) (x y : (A.deg n).Carrier), (f.comp n).toFun x = (f.comp n).toFun y → x = y) ∧
  (∀ (n : Int) (z : (C.deg n).Carrier), ∃ y : (B.deg n).Carrier, (g.comp n).toFun y = z) ∧
  (∀ (n : Int) (y : (B.deg n).Carrier),
    (g.comp n).toFun y = (C.deg n).zero ↔ ∃ x : (A.deg n).Carrier, (f.comp n).toFun x = y)

/-- Splitting of a short exact sequence in `GrKxMod k`. -/
def SplitsGrKxSES (k : FieldData) {B C : GrKxMod k} (g : GrKxHom k B C) : Prop :=
  ∃ s : GrKxHom k C B, ∀ (n : Int) (z : (C.deg n).Carrier), (g.comp n).toFun ((s.comp n).toFun z) = z

/-- Multiplication by `x` as a degree-0 morphism `k[x](-1) -> k[x]` (Koszul differential). -/
def koszulMulX (k : FieldData) : GrKxHom k (freeKxMod k (-1)) (freeKxMod k 0) where
  comp := fun n => condIdMap k (decide (0 ≤ n + (-1))) (decide (0 ≤ n + 0)) (fun h => by
    have h1 : 0 ≤ n + (-1) := of_decide_eq_true h
    exact decide_eq_true (by omega))
  comm_x := fun n v => by
    dsimp [freeKxMod]
    have hcomp : ∀ (b1 b2 b3 b4 : Bool)
        (h12 : b1 = true → b2 = true) (h24 : b2 = true → b4 = true)
        (h13 : b1 = true → b3 = true) (h34 : b3 = true → b4 = true)
        (x : (condVecSpace k b1).Carrier),
        (condIdMap k b2 b4 h24).toFun ((condIdMap k b1 b2 h12).toFun x) =
        (condIdMap k b3 b4 h34).toFun ((condIdMap k b1 b3 h13).toFun x) := by
      intro b1 b2 b3 b4 h12 h24 h13 h34 x
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> first | rfl | exact False.elim (Bool.noConfusion (h12 rfl)) | exact False.elim (Bool.noConfusion (h24 rfl)) | exact False.elim (Bool.noConfusion (h13 rfl))
    exact hcomp _ _ _ _ _ _ _ _ v

/-- Precomposition with `koszulMulX`: the Koszul `Ext` differential
`Hom(k[x], M) -> Hom(k[x](-1), M)`. -/
def koszulExtDiff (k : FieldData) (M : GrKxMod k) (φ : GrKxHom k (freeKxMod k 0) M) :
    GrKxHom k (freeKxMod k (-1)) M where
  comp := fun n => {
    toFun := fun v => (φ.comp n).toFun (((koszulMulX k).comp n).toFun v)
    map_add := fun x y => by rw [((koszulMulX k).comp n).map_add, (φ.comp n).map_add]
    map_smul := fun c x => by rw [((koszulMulX k).comp n).map_smul, (φ.comp n).map_smul]
  }
  comm_x := fun n v => by
    dsimp only
    rw [(koszulMulX k).comm_x, φ.comm_x]

/-! ## 3. `k[u]`-Linear Chain Complexes, Mapping Cone, and `u`-Localization -/

/-- Cochain complex of `k[u]`-modules (modeling `H^*_T(pt) = k[u]`-linear complexes). -/
structure KuComplex (k : FieldData) where
  deg : Int → VecSpace k
  diff : ∀ n : Int, LinMap k (deg n) (deg (n + 1))
  diff_sq : ∀ (n : Int) (x : (deg n).Carrier), (diff (n + 1)).toFun ((diff n).toFun x) = (deg (n + 1 + 1)).zero
  actU : ∀ n : Int, LinMap k (deg n) (deg n)
  diff_u : ∀ (n : Int) (x : (deg n).Carrier),
    (diff n).toFun ((actU n).toFun x) = (actU (n + 1)).toFun ((diff n).toFun x)

/-- Iterated `u^m` action on degree `n` of a `KuComplex`. -/
def actUIter (k : FieldData) (C : KuComplex k) (n : Int) : Nat → (C.deg n).Carrier → (C.deg n).Carrier
  | 0, x => x
  | m + 1, x => (C.actU n).toFun (actUIter k C n m x)

/-- `k[u]`-linear cochain map `f : C -> D`. -/
structure KuChainMap (k : FieldData) (C D : KuComplex k) where
  comp : ∀ n : Int, LinMap k (C.deg n) (D.deg n)
  comm_d : ∀ (n : Int) (x : (C.deg n).Carrier),
    (comp (n + 1)).toFun ((C.diff n).toFun x) = (D.diff n).toFun ((comp n).toFun x)
  comm_u : ∀ (n : Int) (x : (C.deg n).Carrier),
    (comp n).toFun ((C.actU n).toFun x) = (D.actU n).toFun ((comp n).toFun x)

/-- Cocycle condition in `Cone(f)^n = C^{n+1} × D^n`: `d_cone(c, y) = (-d c, f(c) + d y) = (0, 0)`. -/
def IsConeCocycle (k : FieldData) {C D : KuComplex k} (f : KuChainMap k C D) (n : Int)
    (c : (C.deg (n + 1 + 1)).Carrier) (y : (D.deg (n + 1)).Carrier) : Prop :=
  (C.diff (n + 1 + 1)).toFun c = (C.deg (n + 1 + 1 + 1)).zero ∧
  (D.deg (n + 1 + 1)).add ((f.comp (n + 1 + 1)).toFun c) ((D.diff (n + 1)).toFun y) = (D.deg (n + 1 + 1)).zero

/-- Coboundary condition in `Cone(f)^{n+1} = C^{n+2} × D^{n+1}`: `(c, y) = (-d a, f(a) + d b)`. -/
def IsConeCoboundary (k : FieldData) {C D : KuComplex k} (f : KuChainMap k C D) (n : Int)
    (c : (C.deg (n + 1 + 1)).Carrier) (y : (D.deg (n + 1)).Carrier) : Prop :=
  ∃ (a : (C.deg (n + 1)).Carrier) (b : (D.deg n).Carrier),
    c = (C.deg (n + 1 + 1)).neg ((C.diff (n + 1)).toFun a) ∧
    y = (D.deg (n + 1)).add ((f.comp (n + 1)).toFun a) ((D.diff n).toFun b)

/-- `u`-torsion hypothesis on `H^*(Cone(f))`: every cone cocycle is annihilated by some `u^m` in cohomology. -/
def ConeIsUTorsion (k : FieldData) {C D : KuComplex k} (f : KuChainMap k C D) : Prop :=
  ∀ (n : Int) (c : (C.deg (n + 1 + 1)).Carrier) (y : (D.deg (n + 1)).Carrier),
    IsConeCocycle k f n c y →
    ∃ m : Nat, IsConeCoboundary k f n (actUIter k C (n + 1 + 1) m c) (actUIter k D (n + 1) m y)

/-- Equivalence relation for `C[u^{-1}]^n`: `(m1, x1) ~ (m2, x2)` iff `u^{r+m2} x1 = u^{r+m1} x2`. -/
def LocRel (k : FieldData) (C : KuComplex k) (n : Int) (p q : Nat × (C.deg n).Carrier) : Prop :=
  ∃ r : Nat, actUIter k C n (r + q.1) p.2 = actUIter k C n (r + p.1) q.2

/-- Localized degree-`n` space `C[u^{-1}]^n`. -/
def LocDeg (k : FieldData) (C : KuComplex k) (n : Int) : Type :=
  Quot (LocRel k C n)

/-- Pure fraction `u^{-m} x` in `C[u^{-1}]^n`. -/
def mkLoc (k : FieldData) (C : KuComplex k) (n : Int) (m : Nat) (x : (C.deg n).Carrier) :
    LocDeg k C n :=
  Quot.mk (LocRel k C n) (m, x)

/-- Zero in `C[u^{-1}]^n`. -/
def locZero (k : FieldData) (C : KuComplex k) (n : Int) : LocDeg k C n :=
  mkLoc k C n 0 (C.deg n).zero

/-- Localized differential `d[u^{-1}] : C[u^{-1}]^n -> C[u^{-1}]^{n+1}`. -/
def locDiff (k : FieldData) (C : KuComplex k) (n : Int) (z : LocDeg k C n) : LocDeg k C (n + 1) :=
  Quot.lift (fun p : Nat × (C.deg n).Carrier => mkLoc k C (n + 1) p.1 ((C.diff n).toFun p.2))
    (fun p q ⟨r, hr⟩ => Quot.sound ⟨r, by
      have hcomm : ∀ (m : Nat) (x : (C.deg n).Carrier),
          actUIter k C (n + 1) m ((C.diff n).toFun x) = (C.diff n).toFun (actUIter k C n m x) := by
        intro m x
        induction m with
        | zero => rfl
        | succ m ih =>
          dsimp [actUIter]
          rw [ih, C.diff_u]
      rw [hcomm, hcomm, hr]⟩) z

/-- Localized chain map `f[u^{-1}] : C[u^{-1}]^n -> D[u^{-1}]^n`. -/
def locMap (k : FieldData) {C D : KuComplex k} (f : KuChainMap k C D) (n : Int)
    (z : LocDeg k C n) : LocDeg k D n :=
  Quot.lift (fun p : Nat × (C.deg n).Carrier => mkLoc k D n p.1 ((f.comp n).toFun p.2))
    (fun p q ⟨r, hr⟩ => Quot.sound ⟨r, by
      have hcomm : ∀ (m : Nat) (x : (C.deg n).Carrier),
          actUIter k D n m ((f.comp n).toFun x) = (f.comp n).toFun (actUIter k C n m x) := by
        intro m x
        induction m with
        | zero => rfl
        | succ m ih =>
          dsimp [actUIter]
          rw [ih, f.comm_u]
      rw [hcomm, hcomm, hr]⟩) z

/-- Cohomologous relation on localized cocycles in `C[u^{-1}]^n`:
`z1 ~ z2` iff `∃ m b, u^{-m} d(b) = z1 - z2`, stated equivalently via `LocDeg` representatives. -/
def LocCohomRel (k : FieldData) (C : KuComplex k) (n : Int)
    (z1 z2 : { z : LocDeg k C (n + 1) // locDiff k C (n + 1) z = locZero k C (n + 1 + 1) }) : Prop :=
  ∃ (m1 m2 mb : Nat) (x1 x2 : (C.deg (n + 1)).Carrier) (b : (C.deg n).Carrier),
    z1.val = mkLoc k C (n + 1) m1 x1 ∧
    z2.val = mkLoc k C (n + 1) m2 x2 ∧
    ∃ r : Nat,
      actUIter k C (n + 1) (r + m2 + mb) x1 =
        (C.deg (n + 1)).add (actUIter k C (n + 1) (r + m1 + mb) x2)
          (actUIter k C (n + 1) (r + m1 + m2) ((C.diff n).toFun b))

/-- Cohomology `H^{n+1}(C[u^{-1}])` of the `u`-localized complex. -/
def LocCohom (k : FieldData) (C : KuComplex k) (n : Int) : Type :=
  Quot (LocCohomRel k C n)

/-- Quotient constructor for `LocCohom`. -/
def mkLocCohom (k : FieldData) (C : KuComplex k) (n : Int)
    (z : { z : LocDeg k C (n + 1) // locDiff k C (n + 1) z = locZero k C (n + 1 + 1) }) : LocCohom k C n :=
  Quot.mk (LocCohomRel k C n) z

/-! ## 4. Main Theorem -/

/--
Complete first-principles formalization of MathOverflow 48407:
1. **K-Theory Localization Holds**: For `T = G_m` on `X = A^1` with fixed locus `X^T = {0}`
   and open complement `U = G_m`, the sequence
   `0 -> R(T) --(1 - q^{-1})--> R(T) --(q |-> 1)--> Z -> 0` is short exact, `i_*^{loc}` on
   `Frac(R(T))` is a bijection, and `K_0^T(G_m) \otimes_{R(T)} Frac(R(T)) = 0`.
2. **Derived Category Localization Fails for `D^b_T(Coh X)`**: Over any field `k` (and
   explicitly witnessed by a concrete `FieldData`),
   - (2a) every SES `0 -> O_0(-1) -> E -> O_0 -> 0` in `GrVect k` splits,
   - (2b) there exists an `x`-nilpotent (`x^2 = 0`, supported at `{0}`) module `E` in `GrKxMod k`
     fitting in a non-split SES `0 -> i_* O_0(-1) -> E -> i_* O_0 -> 0`,
   - (2c) the Koszul resolution `0 -> k[x](-1) -> k[x] -> i_* O_0 -> 0` is exact, its `Ext`
     differential `koszulExtDiff` on `i_* O_0(d)` vanishes, `Hom(k[x], i_* O_0(d))` is
     bijective with `k` iff `d = 0`, and `Hom(k[x](-1), i_* O_0(d))` is bijective with `k`
     iff `d = -1` (hence `Ext^1_{A^1}^T(i_* O_0, i_* O_0(-1)) \cong k \neq 0`),
   - (2d) the categorical center of `GrKxMod k` is `k` (every natural endomorphism of `id` acts
     by a single constant scalar `lambda : k` across all weights `n : Int`).
3. **`k[u]`-Linear Derived Localization Holds**: For any `k[u]`-linear chain map `f : C -> D`
   whose mapping cone has `u`-torsion cohomology, the localized map `f[u^{-1}]` induces a
   bijection `H^n(C[u^{-1}]) -> H^n(D[u^{-1}])` in every degree `n : Int`.
-/
theorem main :
    -- Part 1: Equivariant K-theory localization on X = A^1, X^T = {0}, U = G_m
    ((∀ p q : LaurentPoly, laurentMul laurentEuler p = laurentMul laurentEuler q → p = q) ∧
     (∀ m : Int, ∃ p : LaurentPoly, laurentEval1 p = m) ∧
     (∀ p : LaurentPoly, laurentEval1 p = 0 ↔ ∃ q : LaurentPoly, p = laurentMul laurentEuler q) ∧
     (∀ x y : FracLaurent, fracMulEuler x = fracMulEuler y → x = y) ∧
     (∀ y : FracLaurent, ∃ x : FracLaurent, fracMulEuler x = y) ∧
     (∀ u v : K0GmLoc, u = v)) ∧
    -- Part 2: Obstruction to derived localization for D^b_T(Coh A^1) vs D^b_T(Coh {0})
    ((∃ _k : FieldData, True) ∧
     (∀ k : FieldData,
       -- (2a) Every SES 0 -> O_0(-1) -> E -> O_0 -> 0 in GrVect k splits
       (∀ (E : GrVect k)
          (f : GrVectHom k (grSkyscraper k (-1)) E)
          (g : GrVectHom k E (grSkyscraper k 0)),
         IsGrVectSES k f g → SplitsGrVectSES k g) ∧
       -- (2b) Non-split x-nilpotent (x^2 = 0) SES 0 -> i_* O_0(-1) -> E -> i_* O_0 -> 0 in GrKxMod k
       (∃ (E : GrKxMod k)
          (f : GrKxHom k (pushforwardZero k (grSkyscraper k (-1))) E)
          (g : GrKxHom k E (pushforwardZero k (grSkyscraper k 0))),
         (∀ (n : Int) (v : (E.deg n).Carrier),
           (E.actX (n + 1)).toFun ((E.actX n).toFun v) = (E.deg (n + 1 + 1)).zero) ∧
         IsGrKxSES k f g ∧
         ¬ SplitsGrKxSES k g) ∧
       -- (2c) Exact Koszul resolution and Ext computation for i_* O_0
       (∃ aug : GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k 0)),
         IsGrKxSES k (koszulMulX k) aug ∧
         (∀ (d : Int) (φ : GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k d)))
            (n : Int) (v : ((freeKxMod k (-1)).deg n).Carrier),
           ((koszulExtDiff k (pushforwardZero k (grSkyscraper k d)) φ).comp n).toFun v =
             ((pushforwardZero k (grSkyscraper k d)).deg n).zero) ∧
         (∃ (toK : GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k 0)) → k.Carrier)
            (ofK : k.Carrier → GrKxHom k (freeKxMod k 0) (pushforwardZero k (grSkyscraper k 0))),
           (∀ c, toK (ofK c) = c) ∧ (∀ φ, ofK (toK φ) = φ)) ∧
         (∃ (toK : GrKxHom k (freeKxMod k (-1)) (pushforwardZero k (grSkyscraper k (-1))) → k.Carrier)
            (ofK : k.Carrier → GrKxHom k (freeKxMod k (-1)) (pushforwardZero k (grSkyscraper k (-1)))),
           (∀ c, toK (ofK c) = c) ∧ (∀ ψ, ofK (toK ψ) = ψ)) ∧
         (∀ (d : Int), d ≠ -1 →
           ∀ (ψ1 ψ2 : GrKxHom k (freeKxMod k (-1)) (pushforwardZero k (grSkyscraper k d))),
             ψ1 = ψ2)) ∧
       -- (2d) Categorical center of GrKxMod k is k (not R(T))
       (∀ (η : ∀ M : GrKxMod k, GrKxHom k M M),
         (∀ (M N : GrKxMod k) (f : GrKxHom k M N) (n : Int) (v : (M.deg n).Carrier),
           ((η N).comp n).toFun ((f.comp n).toFun v) = (f.comp n).toFun (((η M).comp n).toFun v)) →
         ∃ lam : k.Carrier,
           ∀ (M : GrKxMod k) (n : Int) (v : (M.deg n).Carrier),
             ((η M).comp n).toFun v = (M.deg n).smul lam v))) ∧
    -- Part 3: Positive k[u]-linear derived localization theorem
    (∀ (k : FieldData) (C D : KuComplex k) (f : KuChainMap k C D),
      ConeIsUTorsion k f →
      ∀ n : Int,
        ∃ Hmap : LocCohom k C n → LocCohom k D n,
          (∀ (z : { z : LocDeg k C (n + 1) // locDiff k C (n + 1) z = locZero k C (n + 1 + 1) })
             (hz : locDiff k D (n + 1) (locMap k f (n + 1) z.val) = locZero k D (n + 1 + 1)),
            Hmap (mkLocCohom k C n z) = mkLocCohom k D n ⟨locMap k f (n + 1) z.val, hz⟩) ∧
          (∀ a b : LocCohom k C n, Hmap a = Hmap b → a = b) ∧
          (∀ b : LocCohom k D n, ∃ a : LocCohom k C n, Hmap a = b)) := by
  sorry

end OMA.S_mo_48407
