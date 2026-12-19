import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_444190

/-- Lightweight commutative ring structure. -/
structure CommRingData where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Associative algebra over a commutative ring `K`. -/
structure AlgData (K : CommRingData) where
  A : Type
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  smul : K.R → A → A
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  smul_zero : ∀ r, smul r zero = zero
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  smul_mul_left : ∀ r a b, mul (smul r a) b = smul r (mul a b)
  smul_mul_right : ∀ r a b, mul a (smul r b) = smul r (mul a b)

/-- Finite sum over `Fin n` with explicit zero and addition. -/
def finSum {M : Type} (zero : M) (add : M → M → M) : ∀ {n : Nat}, (Fin n → M) → M
  | 0, _ => zero
  | _ + 1, f => add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum zero add (fun k => f k.succ))

/-- Prepend an index `r` to a word `I : Fin i → Fin n`. -/
def finCons {n i : Nat} (r : Fin n) (I : Fin i → Fin n) : Fin (i + 1) → Fin n
  | ⟨0, _⟩ => r
  | ⟨m + 1, h⟩ => I ⟨m, Nat.lt_of_succ_lt_succ h⟩

/-- Append an index `r` to a word `J : Fin i → Fin n`. -/
def finSnoc {n i : Nat} (J : Fin i → Fin n) (r : Fin n) : Fin (i + 1) → Fin n :=
  fun k => if h : k.val < i then J ⟨k.val, h⟩ else r

/-- Reverse a word `I : Fin i → Fin n`. -/
def finRev {n i : Nat} (I : Fin i → Fin n) : Fin i → Fin n :=
  fun k => I ⟨i - 1 - k.val, by omega⟩

/-- Splice two adjacent indices `a, b` at position `j` between prefix `p` and suffix `s`. -/
def splice2 {n i : Nat} (j : Nat) (hj : j + 2 ≤ i)
    (p : Fin j → Fin n) (a b : Fin n) (s : Fin (i - j - 2) → Fin n) : Fin i → Fin n :=
  fun k =>
    if h1 : k.val < j then p ⟨k.val, h1⟩
    else if h2 : k.val = j then a
    else if h3 : k.val = j + 1 then b
    else s ⟨k.val - j - 2, by omega⟩

/-- Elements of `A ⊗_K V^{⊗ i}` (represented on the standard tensor basis of `V = K^n`). -/
abbrev TensorTerm {K : CommRingData} (A : AlgData K) (n i : Nat) : Type :=
  (Fin i → Fin n) → A.A

/-- Elements of `Hom_K((V^*)^{⊗ i}, A)` (represented by values on dual tensor basis words). -/
abbrev HomTerm {K : CommRingData} (A : AlgData K) (n i : Nat) : Type :=
  (Fin i → Fin n) → A.A

/-- Left `A`-action on `TensorTerm` / `HomTerm`. -/
def leftAct {K : CommRingData} (A : AlgData K) {n i : Nat} (a : A.A)
    (T : (Fin i → Fin n) → A.A) : (Fin i → Fin n) → A.A :=
  fun I => A.mul a (T I)

/-- Description 1 ([BGS96] 2.6) of the Koszul differential:
`a ⊗ x₁ ⊗ x₂ ⊗ ... ⊗ x_{i+1} ↦ (a · x₁) ⊗ x₂ ⊗ ... ⊗ x_{i+1}`. -/
def diff1 {K : CommRingData} (A : AlgData K) {n i : Nat} (x : Fin n → A.A)
    (T : TensorTerm A n (i + 1)) : TensorTerm A n i :=
  fun I => finSum A.zero A.add (fun r => A.mul (T (finCons r I)) (x r))

/-- Description 2 ([BGS96] 2.8) of the Koszul differential via coevaluation:
`(d₂ f)(w) = ∑_r f(w · e_r^*) · x_r`. -/
def diff2 {K : CommRingData} (A : AlgData K) {n i : Nat} (x : Fin n → A.A)
    (f : HomTerm A n (i + 1)) : HomTerm A n i :=
  fun J => finSum A.zero A.add (fun r => A.mul (f (finSnoc J r)) (x r))

/-- Contragredient pairing isomorphism `Φᵢ : A ⊗_K *( (V^*)^{⊗ i} ) ≃ Hom_K((V^*)^{⊗ i}, A)`
using reversed tensor indices `I ↦ rev(I)`. -/
def phiMap {K : CommRingData} (A : AlgData K) (n i : Nat) :
    TensorTerm A n i → HomTerm A n i :=
  fun T J => T (finRev J)

/-- Naive unreversed map `Ψᵢ(T)(J) = T(J)` (used in the separating counter-witness). -/
def naiveMap {K : CommRingData} (A : AlgData K) (n i : Nat) :
    TensorTerm A n i → HomTerm A n i :=
  fun T J => T J

/-- Description 1 Koszul submodule `A ⊗_K (⋂_{j=0}^{i-2} V^{⊗ j} ⊗ R ⊗ V^{⊗ (i-j-2)})`,
characterized by annihilation against the quadratic dual relations `Q_perp ⊆ (V^*)^{⊗ 2}`
under the contragredient pairing. -/
def InKoszul1 {K : CommRingData} (A : AlgData K) {n : Nat}
    (Q_perp : (Fin n → Fin n → K.R) → Prop) (i : Nat) (T : TensorTerm A n i) : Prop :=
  ∀ (j : Nat) (hj : j + 2 ≤ i) (p : Fin j → Fin n) (s : Fin (i - j - 2) → Fin n)
    (w : Fin n → Fin n → K.R), Q_perp w →
    finSum A.zero A.add (fun a =>
      finSum A.zero A.add (fun b =>
        A.smul (w b a) (T (splice2 j hj p a b s)))) = A.zero

/-- Description 2 Koszul submodule `Hom_K(A^!_i, A) ⊆ Hom_K((V^*)^{⊗ i}, A)`,
characterized by vanishing on the two-sided quadratic dual ideal `⟨Q_perp⟩_i`. -/
def InKoszul2 {K : CommRingData} (A : AlgData K) {n : Nat}
    (Q_perp : (Fin n → Fin n → K.R) → Prop) (i : Nat) (f : HomTerm A n i) : Prop :=
  ∀ (j : Nat) (hj : j + 2 ≤ i) (u : Fin j → Fin n) (v : Fin (i - j - 2) → Fin n)
    (w : Fin n → Fin n → K.R), Q_perp w →
    finSum A.zero A.add (fun a =>
      finSum A.zero A.add (fun b =>
        A.smul (w a b) (f (splice2 j hj u a b v)))) = A.zero

/-- Quadratic relation vanishing condition in `A`: any `A`-valued 2-tensor annihilated by
`Q_perp` under the contragredient pairing maps to `0` under multiplication by `x_a · x_b`. -/
def VanishesOnRel {K : CommRingData} (A : AlgData K) {n : Nat}
    (x : Fin n → A.A) (Q_perp : (Fin n → Fin n → K.R) → Prop) : Prop :=
  ∀ M : Fin n → Fin n → A.A,
    (∀ w, Q_perp w →
      finSum A.zero A.add (fun a =>
        finSum A.zero A.add (fun b => A.smul (w b a) (M a b))) = A.zero) →
    finSum A.zero A.add (fun a =>
      finSum A.zero A.add (fun b => A.mul (M a b) (A.mul (x a) (x b)))) = A.zero

/-- Main theorem for `mo-444190` (*Equivalence of two descriptions of differentials of Koszul complex*,
Beilinson–Ginzburg–Soergel [BGS96] §§2.6, 2.8):
1. The contragredient pairing yields a left `A`-linear equivalence `Φᵢ : TensorTerm A n i ≃ HomTerm A n i`
   that strictly intertwines the two descriptions of the Koszul differential:
   `Φᵢ (diff1 A x T) = diff2 A x (Φ_{i+1} T)`.
2. Under `Φᵢ`, the Description-1 intersection submodule `InKoszul1` coincides with the
   Description-2 Hom-from-`A^!` submodule `InKoszul2`, and both differentials preserve these
   submodules and are left `A`-linear.
3. Whenever the quadratic relations vanish in `A` (`VanishesOnRel`), both `diff1 ∘ diff1 = 0`
   on `InKoszul1` and `diff2 ∘ diff2 = 0` on `InKoszul2`.
4. Non-degenerate positive witness: for `n = 2` over `ℤ` with commutative relations
   `Q_perp = {w | w 0 1 = w 1 0}`, there is `T ∈ InKoszul1` with `diff1 T ≠ 0`,
   `Φ₁ (diff1 T) = diff2 (Φ₂ T) ≠ 0`, and `diff1 (diff1 T) = 0`.
5. Separating counter-witness: the naive unreversed identification `Ψᵢ(T)(J) = T(J)` fails to
   intertwine the two differentials (`Ψ₁ (diff1 T) ≠ diff2 (Ψ₂ T)`), demonstrating why the
   contragredient reversal in [BGS96] is essential. -/
theorem main :
    -- (1) Contragredient equivalence & exact intertwining of `diff1` and `diff2`
    (∀ (K : CommRingData) (A : AlgData K) (n : Nat) (x : Fin n → A.A),
      (∀ i : Nat, ∃ e : TensorTerm A n i ≃ HomTerm A n i,
        (∀ T, e T = phiMap A n i T) ∧
        (∀ a T, e (leftAct A a T) = leftAct A a (e T))) ∧
      (∀ (i : Nat) (T : TensorTerm A n (i + 1)),
        phiMap A n i (diff1 A x T) = diff2 A x (phiMap A n (i + 1) T)) ∧
      (∀ (i : Nat) (a : A.A) (T : TensorTerm A n (i + 1)),
        diff1 A x (leftAct A a T) = leftAct A a (diff1 A x T)) ∧
      (∀ (i : Nat) (a : A.A) (f : HomTerm A n (i + 1)),
        diff2 A x (leftAct A a f) = leftAct A a (diff2 A x f))) ∧
    -- (2) Exact correspondence of Koszul submodules & closure under both differentials
    (∀ (K : CommRingData) (A : AlgData K) (n : Nat) (x : Fin n → A.A)
      (Q_perp : (Fin n → Fin n → K.R) → Prop),
      (∀ (i : Nat) (T : TensorTerm A n i),
        InKoszul1 A Q_perp i T ↔ InKoszul2 A Q_perp i (phiMap A n i T)) ∧
      (∀ (i : Nat) (T : TensorTerm A n (i + 1)),
        InKoszul1 A Q_perp (i + 1) T → InKoszul1 A Q_perp i (diff1 A x T)) ∧
      (∀ (i : Nat) (f : HomTerm A n (i + 1)),
        InKoszul2 A Q_perp (i + 1) f → InKoszul2 A Q_perp i (diff2 A x f))) ∧
    -- (3) Chain complex property `d² = 0` for both descriptions
    (∀ (K : CommRingData) (A : AlgData K) (n : Nat) (x : Fin n → A.A)
      (Q_perp : (Fin n → Fin n → K.R) → Prop),
      VanishesOnRel A x Q_perp →
      (∀ (i : Nat) (T : TensorTerm A n (i + 2)),
        InKoszul1 A Q_perp (i + 2) T →
        diff1 A x (diff1 A x T) = fun _ => A.zero) ∧
      (∀ (i : Nat) (f : HomTerm A n (i + 2)),
        InKoszul2 A Q_perp (i + 2) f →
        diff2 A x (diff2 A x f) = fun _ => A.zero)) ∧
    -- (4) & (5) Non-degenerate positive witness + separating counter-witness for naive pairing
    (∃ (K : CommRingData) (A : AlgData K) (n : Nat) (x : Fin n → A.A)
      (Q_perp : (Fin n → Fin n → K.R) → Prop) (T : TensorTerm A n 2),
      VanishesOnRel A x Q_perp ∧
      InKoszul1 A Q_perp 2 T ∧
      diff1 A x T ≠ (fun _ => A.zero) ∧
      diff1 A x (diff1 A x T) = (fun _ => A.zero) ∧
      phiMap A n 1 (diff1 A x T) = diff2 A x (phiMap A n 2 T) ∧
      naiveMap A n 1 (diff1 A x T) ≠ diff2 A x (naiveMap A n 2 T)) := by
  sorry

end OMA.S_mo_444190
