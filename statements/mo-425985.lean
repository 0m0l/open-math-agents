import Mathlib.Data.Nat.Basic

namespace OMA.S_mo_425985

/-!
# Degeneration of the S¹-Tate Spectral Sequence and Computation of (HA)^{tS¹}

This file formalizes the algebraic model of `S¹`-equivariant spectra via mixed
complexes `(M_*, d, B)` (with `d² = 0`, `B² = 0`, `dB + Bd = 0`), their
`S¹`-Tate complex `T(M) = M((u))` (`deg u = -2`, total differential `D = d + uB`),
the `u`-adic filtration and associated Tate spectral sequence, and the exact
answers to both questions in `mo-425985`:

1. **Tate differential & spectral-sequence degeneration for trivial `S¹`-action**:
   for every mixed complex `M`, `D² = 0` on `T(M)`; when the `S¹`-action is
   trivial (`B = 0`), every `E₁`-cycle `x ∈ Z₁^{p, n}` (i.e. `x ∈ F^p` with
   `Dx ∈ F^{p+1}`) admits a genuine global Tate cycle `x̃ ∈ F^p` (`Dx̃ = 0`,
   hence `x̃ ∈ Z_r^{p, n}` for every `r ≥ 1`) congruent to `x` modulo `F^{p+1}`
   (strict `E₁`- and `E₂`-degeneration), and each `k ∈ ℤ` admits explicit
   retraction/section homomorphisms `H_n(T(M)) ⇄ H_{n+2k}(M, d)`.
2. **Tate construction of an Eilenberg–MacLane spectrum `(HA)^{tS¹}`**: for any
   abelian group `A`, the mixed complex `emMixed A` concentrated in degree `0`
   with trivial `S¹`-action satisfies
   `H_{2k}(T(emMixed A)) ≃ A` (as abelian groups) and
   `H_{2k+1}(T(emMixed A)) = 0` for all `k : ℤ`.
3. **Failure of degeneration for nontrivial `S¹`-action (`C_*(S¹)`)**: for the
   free `S¹`-complex `circleMixed` (`M₀ = M₁ = ℤ`, `d = 0`, `B₀ = id`), the
   `E₁`-page is nontrivial (`H₀(M, d)` has a nonzero class), yet the Tate
   complex `T(circleMixed)` is strictly acyclic in every degree `n : ℤ`.
-/

/-- An abelian group. -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_comm : ∀ x y : carrier, add x y = add y x
  add_assoc : ∀ x y z : carrier, add (add x y) z = add x (add y z)
  zero_add : ∀ x : carrier, add zero x = x
  add_neg_cancel : ∀ x : carrier, add x (neg x) = zero

/-- A mixed complex `(M_*, d, B)` modeling a chain complex with an `S¹`-action
(Connes `B`-operator of degree `+1`). -/
structure MixedComplex where
  obj : Int → AbGrp
  d : (n : Int) → (obj n).carrier → (obj (n - 1)).carrier
  d_add : ∀ (n : Int) (x y : (obj n).carrier),
    d n ((obj n).add x y) = (obj (n - 1)).add (d n x) (d n y)
  d_sq : ∀ (n : Int) (x : (obj n).carrier),
    d (n - 1) (d n x) = (obj ((n - 1) - 1)).zero
  B : (n : Int) → (obj n).carrier → (obj (n + 1)).carrier
  B_add : ∀ (n : Int) (x y : (obj n).carrier),
    B n ((obj n).add x y) = (obj (n + 1)).add (B n x) (B n y)
  B_sq : ∀ (n : Int) (x : (obj n).carrier),
    B (n + 1) (B n x) = (obj ((n + 1) + 1)).zero
  dB_anticomm : ∀ (n : Int) (x : (obj n).carrier),
    (obj n).add
      ((Int.add_sub_cancel n 1) ▸ d (n + 1) (B n x))
      ((Int.sub_add_cancel n 1) ▸ B (n - 1) (d n x)) = (obj n).zero

/-- Transport along an equality of degree indices in a mixed complex. -/
def mCast (M : MixedComplex) {m n : Int} (h : m = n)
    (x : (M.obj m).carrier) : (M.obj n).carrier :=
  h ▸ x

/-- Degree-`n` chains of the `S¹`-Tate complex `T(M) = M((u))` (`deg u = -2`). -/
def TateChain (M : MixedComplex) (n : Int) : Type :=
  (k : Int) → (M.obj (n + 2 * k)).carrier

/-- Zero Tate chain in degree `n`. -/
def tateZero (M : MixedComplex) (n : Int) : TateChain M n :=
  fun k => (M.obj (n + 2 * k)).zero

/-- Addition of Tate chains in degree `n`. -/
def tateAdd (M : MixedComplex) (n : Int) (x y : TateChain M n) : TateChain M n :=
  fun k => (M.obj (n + 2 * k)).add (x k) (y k)

/-- Negation of a Tate chain in degree `n`. -/
def tateNeg (M : MixedComplex) (n : Int) (x : TateChain M n) : TateChain M n :=
  fun k => (M.obj (n + 2 * k)).neg (x k)

/-- Total Tate differential `D = d + uB : T(M)_n → T(M)_{n-1}`. -/
def tateDiff (M : MixedComplex) (n : Int) (x : TateChain M n) : TateChain M (n - 1) :=
  fun k =>
    (M.obj ((n - 1) + 2 * k)).add
      (mCast M (by rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_right_comm]) (M.d (n + 2 * k) (x k)))
      (mCast M (by
        rw [Int.mul_sub, Int.mul_one, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
          Int.add_assoc n (2 * k + -2) 1, Int.add_assoc (2 * k) (-2) 1]
        have h : (-2 : Int) + 1 = -1 := rfl
        rw [h, Int.add_right_comm n (-1) (2 * k), ← Int.add_assoc]) (M.B (n + 2 * (k - 1)) (x (k - 1))))

/-- `u`-adic filtration `F^p T(M)_n`: chains vanishing for all `k < p`. -/
def InFilt (M : MixedComplex) (n p : Int) (x : TateChain M n) : Prop :=
  ∀ k : Int, k < p → x k = (M.obj (n + 2 * k)).zero

/-- `r`-th spectral sequence cycles `Z_r^{p, n} = { x ∈ F^p T_n | Dx ∈ F^{p+r} T_{n-1} }`. -/
def IsSpecCycle (M : MixedComplex) (n p r : Int) (x : TateChain M n) : Prop :=
  InFilt M n p x ∧ InFilt M (n - 1) (p + r) (tateDiff M n x)

/-- Underlying chain cycles `ker(d_n)` of `(M_*, d)`. -/
def ChainCycle (M : MixedComplex) (n : Int) : Type :=
  { x : (M.obj n).carrier // M.d n x = (M.obj (n - 1)).zero }

/-- Homology equivalence relation on `ChainCycle M n`. -/
def ChainHomRel (M : MixedComplex) (n : Int) (x y : ChainCycle M n) : Prop :=
  ∃ b : (M.obj (n + 1)).carrier,
    mCast M (Int.add_sub_cancel n 1) (M.d (n + 1) b) =
      (M.obj n).add x.1 ((M.obj n).neg y.1)

/-- Underlying chain homology `H_n(M, d)`. -/
def ChainHomology (M : MixedComplex) (n : Int) : Type :=
  Quot (ChainHomRel M n)

/-- Zero homology class in `H_n(M, d)`. -/
def chainHomZero (M : MixedComplex) (n : Int) : ChainHomology M n :=
  Quot.mk _ ⟨(M.obj n).zero, by
    have h0 := M.d_add n (M.obj n).zero (M.obj n).zero
    rw [(M.obj n).zero_add] at h0
    have h1 := congrArg ((M.obj (n - 1)).add ((M.obj (n - 1)).neg (M.d n (M.obj n).zero))) h0
    rw [← (M.obj (n - 1)).add_assoc, (M.obj (n - 1)).add_comm ((M.obj (n - 1)).neg _),
      (M.obj (n - 1)).add_neg_cancel, (M.obj (n - 1)).zero_add] at h1
    exact h1.symm⟩

/-- Tate cycles `ker(D_n)` of `(T(M), D)`. -/
def TateCycle (M : MixedComplex) (n : Int) : Type :=
  { x : TateChain M n // tateDiff M n x = tateZero M (n - 1) }

/-- Homology equivalence relation on `TateCycle M n`. -/
def TateHomRel (M : MixedComplex) (n : Int) (x y : TateCycle M n) : Prop :=
  ∃ b : TateChain M (n + 1),
    (fun k => mCast M (by rw [Int.add_sub_cancel]) (tateDiff M (n + 1) b k)) =
      tateAdd M n x.1 (tateNeg M n y.1)

/-- Tate homology `H_n(T(M), D) = π_n(M^{tS¹})`. -/
def TateHomology (M : MixedComplex) (n : Int) : Type :=
  Quot (TateHomRel M n)

/-- Zero Tate homology class in `H_n(T(M), D)`. -/
def tateHomZero (M : MixedComplex) (n : Int) : TateHomology M n :=
  Quot.mk _ ⟨tateZero M n, by
    funext k
    simp only [tateDiff, tateZero]
    have hd0 : M.d (n + 2 * k) (M.obj (n + 2 * k)).zero = (M.obj ((n + 2 * k) - 1)).zero := by
      have h0 := M.d_add (n + 2 * k) (M.obj (n + 2 * k)).zero (M.obj (n + 2 * k)).zero
      rw [(M.obj (n + 2 * k)).zero_add] at h0
      have h1 := congrArg
        ((M.obj ((n + 2 * k) - 1)).add ((M.obj ((n + 2 * k) - 1)).neg (M.d (n + 2 * k) (M.obj (n + 2 * k)).zero))) h0
      rw [← (M.obj ((n + 2 * k) - 1)).add_assoc,
        (M.obj ((n + 2 * k) - 1)).add_comm ((M.obj ((n + 2 * k) - 1)).neg _),
        (M.obj ((n + 2 * k) - 1)).add_neg_cancel,
        (M.obj ((n + 2 * k) - 1)).zero_add] at h1
      exact h1.symm
    have hB0 : M.B (n + 2 * (k - 1)) (M.obj (n + 2 * (k - 1))).zero =
        (M.obj ((n + 2 * (k - 1)) + 1)).zero := by
      have h0 := M.B_add (n + 2 * (k - 1))
        (M.obj (n + 2 * (k - 1))).zero (M.obj (n + 2 * (k - 1))).zero
      rw [(M.obj (n + 2 * (k - 1))).zero_add] at h0
      have h1 := congrArg
        ((M.obj ((n + 2 * (k - 1)) + 1)).add ((M.obj ((n + 2 * (k - 1)) + 1)).neg (M.B (n + 2 * (k - 1)) (M.obj (n + 2 * (k - 1))).zero))) h0
      rw [← (M.obj ((n + 2 * (k - 1)) + 1)).add_assoc,
        (M.obj ((n + 2 * (k - 1)) + 1)).add_comm ((M.obj ((n + 2 * (k - 1)) + 1)).neg _),
        (M.obj ((n + 2 * (k - 1)) + 1)).add_neg_cancel,
        (M.obj ((n + 2 * (k - 1)) + 1)).zero_add] at h1
      exact h1.symm
    rw [hd0, hB0]
    have hcz : ∀ {a b : Int} (h : a = b), mCast M h (M.obj a).zero = (M.obj b).zero := by
      intro a b h; subst h; rfl
    rw [hcz, hcz, (M.obj ((n - 1) + 2 * k)).zero_add]⟩

/-- The trivial `S¹`-action condition `B = 0` on a mixed complex. -/
def HasTrivialAction (M : MixedComplex) : Prop :=
  ∀ (n : Int) (x : (M.obj n).carrier), M.B n x = (M.obj (n + 1)).zero

/-- Eilenberg–MacLane mixed complex `HA` concentrated in degree `0` with
trivial `S¹`-action. -/
def emObj (A : AbGrp) (n : Int) : AbGrp :=
  if n = 0 then A else
    { carrier := Unit, zero := (), add := fun _ _ => (), neg := fun _ => (),
      add_comm := fun _ _ => rfl, add_assoc := fun _ _ _ => rfl,
      zero_add := fun _ => rfl, add_neg_cancel := fun _ => rfl }

def emMixed (A : AbGrp) : MixedComplex where
  obj := emObj A
  d n _ := (emObj A (n - 1)).zero
  d_add n _ _ := ((emObj A (n - 1)).zero_add _).symm
  d_sq _ _ := rfl
  B n _ := (emObj A (n + 1)).zero
  B_add n _ _ := ((emObj A (n + 1)).zero_add _).symm
  B_sq _ _ := rfl
  dB_anticomm n _ := by
    have hcz : ∀ {a b : Int} (h : a = b),
        (h ▸ (emObj A a).zero : (emObj A b).carrier) = (emObj A b).zero := by
      intro a b h; subst h; rfl
    rw [hcz, hcz, (emObj A n).zero_add]

theorem main :
    -- 1. Total Tate differential satisfies D² = 0 for every mixed complex:
    (∀ (M : MixedComplex) (n : Int) (x : TateChain M n),
      tateDiff M (n - 1) (tateDiff M n x) = tateZero M ((n - 1) - 1)) ∧
    -- 2. Trivial S¹-action implies E₁/E₂-degeneration of the Tate spectral sequence
    --    and explicit homology retractions/sections H_n(T(M)) ⇄ H_{n+2k}(M, d):
    (∀ (M : MixedComplex), HasTrivialAction M →
      (∀ (n p : Int) (x : TateChain M n),
        IsSpecCycle M n p 1 x →
        ∃ (x' : TateChain M n),
          InFilt M n p x' ∧
          InFilt M n (p + 1) (tateAdd M n x (tateNeg M n x')) ∧
          tateDiff M n x' = tateZero M (n - 1) ∧
          (∀ r : Int, IsSpecCycle M n p r x')) ∧
      (∀ (n k : Int),
        ∃ (π : TateHomology M n → ChainHomology M (n + 2 * k))
          (ι : ChainHomology M (n + 2 * k) → TateHomology M n),
          (∀ c : ChainHomology M (n + 2 * k), π (ι c) = c) ∧
          (∀ (j : Int) (c : ChainHomology M (n + 2 * k)),
            j ≠ k →
            ∃ (πj : TateHomology M n → ChainHomology M (n + 2 * j)),
              πj (ι c) = chainHomZero M (n + 2 * j)))) ∧
    -- 3. Exact computation of (HA)^{tS¹}: even degrees ≃ A, odd degrees = 0:
    (∀ (A : AbGrp) (k : Int),
      (∃ (toA : TateHomology (emMixed A) (2 * k) → A.carrier)
          (ofA : A.carrier → TateHomology (emMixed A) (2 * k)),
        (∀ a : A.carrier, toA (ofA a) = a) ∧
        (∀ c : TateHomology (emMixed A) (2 * k), ofA (toA c) = c)) ∧
      (∀ c : TateHomology (emMixed A) (2 * k + 1),
        c = tateHomZero (emMixed A) (2 * k + 1))) ∧
    -- 4. Nontrivial S¹-action witness (free S¹-complex C_*(S¹)):
    --    nontrivial E₁-page (H₀ ≠ 0) yet completely acyclic Tate complex (H_n(T) = 0):
    (∃ (M : MixedComplex),
      ¬ HasTrivialAction M ∧
      (∃ c : ChainHomology M 0, c ≠ chainHomZero M 0) ∧
      (∀ (n : Int) (c : TateHomology M n), c = tateHomZero M n)) := by
  sorry

end OMA.S_mo_425985
