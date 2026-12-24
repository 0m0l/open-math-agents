import Mathlib.Init

/-!
# MathOverflow 219270: Intertwiners and Clebsch-Gordan Coefficients

This file formalizes the representation-theoretic contrast asked in MathOverflow 219270:
1. **Finite Direct-Sum / Compact Clebsch-Gordan Theorem**:
   Over any field `K` and any group `G`:
   - *Schur's Lemma*: every nonzero intertwiner between irreducible `G`-representations is a
     bijective `G`-equivariant isomorphism.
   - *Selection Rule*: if `W` decomposes as a finite direct sum `⨁_{k : Fin m} V_k` of
     irreducible representations, then a nonzero intertwiner `T : W → V_*` into an irreducible
     `V_*` exists only if `V_*` is isomorphic to some summand `V_k`.
   - *Multiplicity-Free Clebsch-Gordan Uniqueness*: if `V_*` is Schur-irreducible and occurs
     with multiplicity `1` at index `k₀` (via `ψ : V_{k₀} ≅ V_*`), then every intertwiner
     `T : W → V_*` is a unique scalar multiple `c • (ψ ∘ π_{k₀})`.
2. **Non-Compact Unitary Phenomenon (`G = (ℤ, +)` on `c₀₀(ℤ × ℤ)`)**:
   On the non-compact group `G = (ℤ, +)` acting unitarily by diagonal translation on the
   tensor-product dense subspace `c₀₀(ℤ × ℤ)` over `ℚ` (equipped with the exact `ℓ²`-norm
   squared `normSq`), for **every** nonzero rational character `λ ∈ ℚ×` (both unitary
   `λ = ±1` and non-unitary analytically-continued characters such as `λ = 2`):
   - the 1-dimensional character representation `V_λ` is irreducible and Schur-irreducible;
   - there exists a **nonzero** `G`-equivariant intertwiner `T : c₀₀(ℤ × ℤ) → V_λ` defined on
     the dense subspace of finitely supported vectors;
   - **no nonzero `ℓ²`-bounded intertwiner** `S : c₀₀(ℤ × ℤ) → V_λ` exists.
3. **Concrete Compact / Finite-Group Contrast (`G = ℤ/2ℤ`)**:
   For `G = ℤ/2ℤ` over `ℚ`, the regular representation decomposes explicitly as `V_+ ⊕ V_-`
   into two non-isomorphic Schur-irreducible representations, instantiating Part 1 non-vacuously.
-/

namespace OMA.S_mo_219270

/-! ## 1. Finite Sums, Groups, Fields, and Representations -/

/-- Finite sum of `f : Fin n → α` with respect to `zero` and `add`. -/
def finSum {α : Type} (zero : α) (add : α → α → α) : ∀ {n : Nat}, (Fin n → α) → α
  | 0, _ => zero
  | n + 1, f =>
      add (finSum zero add (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
          (f ⟨n, Nat.lt_succ_self n⟩)

/-- Bijectivity of a function. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y : α, f x = f y → x = y) ∧ (∀ y : β, ∃ x : α, f x = y)

/-- A group. -/
structure Grp where
  Car : Type
  one : Car
  mul : Car → Car → Car
  inv : Car → Car
  mul_assoc : ∀ a b c : Car, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Car, mul one a = a
  mul_one : ∀ a : Car, mul a one = a
  inv_mul : ∀ a : Car, mul (inv a) a = one
  mul_inv : ∀ a : Car, mul a (inv a) = one

/-- A field. -/
structure KField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_comm : ∀ a b : K, add a b = add b a
  add_neg : ∀ a : K, add a (neg a) = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  mul_comm : ∀ a b : K, mul a b = mul b a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a : K, a ≠ zero → mul a (inv a) = one

/-- A `K`-linear representation of a group `G` on a vector space `M`. -/
structure GRep {K : Type} (F : KField K) (G : Grp) (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : K → M → M
  act : G.Car → M → M
  add_assoc : ∀ a b c : M, add (add a b) c = add a (add b c)
  zero_add : ∀ a : M, add zero a = a
  add_comm : ∀ a b : M, add a b = add b a
  add_neg : ∀ a : M, add a (neg a) = zero
  smul_add : ∀ (c : K) (x y : M), smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ (c d : K) (x : M), smul (F.add c d) x = add (smul c x) (smul d x)
  mul_smul : ∀ (c d : K) (x : M), smul (F.mul c d) x = smul c (smul d x)
  one_smul : ∀ x : M, smul F.one x = x
  act_one : ∀ x : M, act G.one x = x
  act_mul : ∀ (g h : G.Car) (x : M), act (G.mul g h) x = act g (act h x)
  act_add : ∀ (g : G.Car) (x y : M), act g (add x y) = add (act g x) (act g y)
  act_smul : ∀ (g : G.Car) (c : K) (x : M), act g (smul c x) = smul c (act g x)

/-- A `G`-equivariant `K`-linear map (intertwiner) between representations. -/
structure Intertwiner {K : Type} {F : KField K} {G : Grp} {M N : Type}
    (R₁ : GRep F G M) (R₂ : GRep F G N) where
  fn : M → N
  map_add : ∀ x y : M, fn (R₁.add x y) = R₂.add (fn x) (fn y)
  map_smul : ∀ (c : K) (x : M), fn (R₁.smul c x) = R₂.smul c (fn x)
  map_act : ∀ (g : G.Car) (x : M), fn (R₁.act g x) = R₂.act g (fn x)

/-- A `G`-equivariant isomorphism between representations. -/
structure RepIso {K : Type} {F : KField K} {G : Grp} {M N : Type}
    (R₁ : GRep F G M) (R₂ : GRep F G N) where
  toInter : Intertwiner R₁ R₂
  invInter : Intertwiner R₂ R₁
  left_inv : ∀ x : M, invInter.fn (toInter.fn x) = x
  right_inv : ∀ y : N, toInter.fn (invInter.fn y) = y

/-- A `G`-invariant `K`-subspace (subrepresentation). -/
structure Subrep {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) where
  mem : M → Prop
  zero_mem : mem R.zero
  add_mem : ∀ {x y : M}, mem x → mem y → mem (R.add x y)
  smul_mem : ∀ (c : K) {x : M}, mem x → mem (R.smul c x)
  act_mem : ∀ (g : G.Car) {x : M}, mem x → mem (R.act g x)

/-- Irreducibility: nonzero and every subrepresentation is either `{0}` or the whole space. -/
def IsIrreducible {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) : Prop :=
  (∃ v : M, v ≠ R.zero) ∧
  ∀ S : Subrep R, (∀ x : M, S.mem x → x = R.zero) ∨ (∀ x : M, S.mem x)

/-- Schur property: every `G`-equivariant endomorphism is multiplication by a scalar. -/
def HasSchur {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) : Prop :=
  ∀ T : Intertwiner R R, ∃ c : K, ∀ x : M, T.fn x = R.smul c x

/-- Finite direct-sum decomposition `W ≅ ⨁_{k : Fin m} V_k` of `G`-representations. -/
structure DirectSumDecomp {K : Type} {F : KField K} {G : Grp} {W : Type} (RW : GRep F G W)
    (m : Nat) (V : Fin m → Type) (RV : ∀ k : Fin m, GRep F G (V k)) where
  incl : ∀ k : Fin m, Intertwiner (RV k) RW
  proj : ∀ k : Fin m, Intertwiner RW (RV k)
  proj_incl_self : ∀ (k : Fin m) (v : V k), (proj k).fn ((incl k).fn v) = v
  proj_incl_ne : ∀ {j k : Fin m}, j ≠ k → ∀ v : V k, (proj j).fn ((incl k).fn v) = (RV j).zero
  sum_incl_proj : ∀ w : W, finSum RW.zero RW.add (fun k => (incl k).fn ((proj k).fn w)) = w

/-! ## 2. Exact Rational Field `RatQ` -/

/-- A fraction `num / (denPred + 1)` representing a rational number. -/
structure QPair where
  num : Int
  denPred : Nat

/-- Positive integer denominator `denPred + 1` of a `QPair`. -/
def qDen (p : QPair) : Int := Int.ofNat (p.denPred + 1)

/-- Equivalence of fractions `a / b = c / d` iff `a * d = c * b`. -/
def qEquiv (p q : QPair) : Prop :=
  p.num * qDen q = q.num * qDen p

/-- Exact rational numbers `ℚ` constructed as a quotient of `QPair`. -/
def RatQ : Type := Quot qEquiv

/-- Zero in `RatQ`. -/
def qZero : RatQ := Quot.mk qEquiv ⟨0, 0⟩

/-- One in `RatQ`. -/
def qOne : RatQ := Quot.mk qEquiv ⟨1, 0⟩

/-- Addition of `QPair`s. -/
def qPairAdd (p q : QPair) : QPair :=
  ⟨p.num * qDen q + q.num * qDen p, (p.denPred + 1) * (q.denPred + 1) - 1⟩

/-- Negation of a `QPair`. -/
def qPairNeg (p : QPair) : QPair :=
  ⟨-p.num, p.denPred⟩

/-- Multiplication of `QPair`s. -/
def qPairMul (p q : QPair) : QPair :=
  ⟨p.num * q.num, (p.denPred + 1) * (q.denPred + 1) - 1⟩

/-- Inversion of a `QPair` (sending `0` to `0`). -/
def qPairInv (p : QPair) : QPair :=
  if p.num = 0 then ⟨0, 0⟩
  else if 0 < p.num then ⟨qDen p, p.num.natAbs - 1⟩
  else ⟨-(qDen p), p.num.natAbs - 1⟩

/-- Addition on `RatQ`. -/
def qAdd (x y : RatQ) : RatQ :=
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk qEquiv (qPairAdd p q))
      (fun q₁ q₂ hq => Quot.sound (by
        unfold qEquiv qDen at hq
        unfold qEquiv qPairAdd qDen
        have hd1 : Int.ofNat ((p.denPred + 1) * (q₁.denPred + 1) - 1 + 1) =
            Int.ofNat (p.denPred + 1) * Int.ofNat (q₁.denPred + 1) := by
          have hpos : 0 < (p.denPred + 1) * (q₁.denPred + 1) :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          rw [Nat.sub_add_cancel hpos]; rfl
        have hd2 : Int.ofNat ((p.denPred + 1) * (q₂.denPred + 1) - 1 + 1) =
            Int.ofNat (p.denPred + 1) * Int.ofNat (q₂.denPred + 1) := by
          have hpos : 0 < (p.denPred + 1) * (q₂.denPred + 1) :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          rw [Nat.sub_add_cancel hpos]; rfl
        rw [hd1, hd2, Int.add_mul, Int.add_mul]
        have t1 : p.num * Int.ofNat (q₁.denPred + 1) * (Int.ofNat (p.denPred + 1) * Int.ofNat (q₂.denPred + 1)) =
            p.num * Int.ofNat (q₂.denPred + 1) * (Int.ofNat (p.denPred + 1) * Int.ofNat (q₁.denPred + 1)) := by
          ac_rfl
        have t2 : q₁.num * Int.ofNat (p.denPred + 1) * (Int.ofNat (p.denPred + 1) * Int.ofNat (q₂.denPred + 1)) =
            q₂.num * Int.ofNat (p.denPred + 1) * (Int.ofNat (p.denPred + 1) * Int.ofNat (q₁.denPred + 1)) := by
          calc q₁.num * Int.ofNat (p.denPred + 1) * (Int.ofNat (p.denPred + 1) * Int.ofNat (q₂.denPred + 1))
            _ = (q₁.num * Int.ofNat (q₂.denPred + 1)) * (Int.ofNat (p.denPred + 1) * Int.ofNat (p.denPred + 1)) := by ac_rfl
            _ = (q₂.num * Int.ofNat (q₁.denPred + 1)) * (Int.ofNat (p.denPred + 1) * Int.ofNat (p.denPred + 1)) := by rw [hq]
            _ = q₂.num * Int.ofNat (p.denPred + 1) * (Int.ofNat (p.denPred + 1) * Int.ofNat (q₁.denPred + 1)) := by ac_rfl
        rw [t1, t2])) y)
    (fun p₁ p₂ hp => by
      induction y using Quot.ind with
      | _ q =>
        apply Quot.sound
        unfold qEquiv qDen at hp
        unfold qEquiv qPairAdd qDen
        have hd1 : Int.ofNat ((p₁.denPred + 1) * (q.denPred + 1) - 1 + 1) =
            Int.ofNat (p₁.denPred + 1) * Int.ofNat (q.denPred + 1) := by
          have hpos : 0 < (p₁.denPred + 1) * (q.denPred + 1) :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          rw [Nat.sub_add_cancel hpos]; rfl
        have hd2 : Int.ofNat ((p₂.denPred + 1) * (q.denPred + 1) - 1 + 1) =
            Int.ofNat (p₂.denPred + 1) * Int.ofNat (q.denPred + 1) := by
          have hpos : 0 < (p₂.denPred + 1) * (q.denPred + 1) :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          rw [Nat.sub_add_cancel hpos]; rfl
        rw [hd1, hd2, Int.add_mul, Int.add_mul]
        have t1 : p₁.num * Int.ofNat (q.denPred + 1) * (Int.ofNat (p₂.denPred + 1) * Int.ofNat (q.denPred + 1)) =
            p₂.num * Int.ofNat (q.denPred + 1) * (Int.ofNat (p₁.denPred + 1) * Int.ofNat (q.denPred + 1)) := by
          calc p₁.num * Int.ofNat (q.denPred + 1) * (Int.ofNat (p₂.denPred + 1) * Int.ofNat (q.denPred + 1))
            _ = (p₁.num * Int.ofNat (p₂.denPred + 1)) * (Int.ofNat (q.denPred + 1) * Int.ofNat (q.denPred + 1)) := by ac_rfl
            _ = (p₂.num * Int.ofNat (p₁.denPred + 1)) * (Int.ofNat (q.denPred + 1) * Int.ofNat (q.denPred + 1)) := by rw [hp]
            _ = p₂.num * Int.ofNat (q.denPred + 1) * (Int.ofNat (p₁.denPred + 1) * Int.ofNat (q.denPred + 1)) := by ac_rfl
        have t2 : q.num * Int.ofNat (p₁.denPred + 1) * (Int.ofNat (p₂.denPred + 1) * Int.ofNat (q.denPred + 1)) =
            q.num * Int.ofNat (p₂.denPred + 1) * (Int.ofNat (p₁.denPred + 1) * Int.ofNat (q.denPred + 1)) := by
          ac_rfl
        rw [t1, t2]) x

/-- Negation on `RatQ`. -/
def qNeg (x : RatQ) : RatQ :=
  Quot.lift (fun p => Quot.mk qEquiv (qPairNeg p))
    (fun p₁ p₂ hp => Quot.sound (by
      unfold qEquiv qDen at hp
      unfold qEquiv qPairNeg qDen
      rw [Int.neg_mul, Int.neg_mul, hp])) x

/-- Multiplication on `RatQ`. -/
def qMul (x y : RatQ) : RatQ :=
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk qEquiv (qPairMul p q))
      (fun q₁ q₂ hq => Quot.sound (by
        unfold qEquiv qDen at hq
        unfold qEquiv qPairMul qDen
        have hd1 : Int.ofNat ((p.denPred + 1) * (q₁.denPred + 1) - 1 + 1) =
            Int.ofNat (p.denPred + 1) * Int.ofNat (q₁.denPred + 1) := by
          have hpos : 0 < (p.denPred + 1) * (q₁.denPred + 1) :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          rw [Nat.sub_add_cancel hpos]; rfl
        have hd2 : Int.ofNat ((p.denPred + 1) * (q₂.denPred + 1) - 1 + 1) =
            Int.ofNat (p.denPred + 1) * Int.ofNat (q₂.denPred + 1) := by
          have hpos : 0 < (p.denPred + 1) * (q₂.denPred + 1) :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          rw [Nat.sub_add_cancel hpos]; rfl
        rw [hd1, hd2]
        calc p.num * q₁.num * (Int.ofNat (p.denPred + 1) * Int.ofNat (q₂.denPred + 1))
          _ = (q₁.num * Int.ofNat (q₂.denPred + 1)) * (p.num * Int.ofNat (p.denPred + 1)) := by ac_rfl
          _ = (q₂.num * Int.ofNat (q₁.denPred + 1)) * (p.num * Int.ofNat (p.denPred + 1)) := by rw [hq]
          _ = p.num * q₂.num * (Int.ofNat (p.denPred + 1) * Int.ofNat (q₁.denPred + 1)) := by ac_rfl)) y)
    (fun p₁ p₂ hp => by
      induction y using Quot.ind with
      | _ q =>
        apply Quot.sound
        unfold qEquiv qDen at hp
        unfold qEquiv qPairMul qDen
        have hd1 : Int.ofNat ((p₁.denPred + 1) * (q.denPred + 1) - 1 + 1) =
            Int.ofNat (p₁.denPred + 1) * Int.ofNat (q.denPred + 1) := by
          have hpos : 0 < (p₁.denPred + 1) * (q.denPred + 1) :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          rw [Nat.sub_add_cancel hpos]; rfl
        have hd2 : Int.ofNat ((p₂.denPred + 1) * (q.denPred + 1) - 1 + 1) =
            Int.ofNat (p₂.denPred + 1) * Int.ofNat (q.denPred + 1) := by
          have hpos : 0 < (p₂.denPred + 1) * (q.denPred + 1) :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          rw [Nat.sub_add_cancel hpos]; rfl
        rw [hd1, hd2]
        calc p₁.num * q.num * (Int.ofNat (p₂.denPred + 1) * Int.ofNat (q.denPred + 1))
          _ = (p₁.num * Int.ofNat (p₂.denPred + 1)) * (q.num * Int.ofNat (q.denPred + 1)) := by ac_rfl
          _ = (p₂.num * Int.ofNat (p₁.denPred + 1)) * (q.num * Int.ofNat (q.denPred + 1)) := by rw [hp]
          _ = p₂.num * q.num * (Int.ofNat (p₁.denPred + 1) * Int.ofNat (q.denPred + 1)) := by ac_rfl) x

/-- Inversion on `RatQ`. -/
def qInv (x : RatQ) : RatQ :=
  Quot.lift (fun p => Quot.mk qEquiv (qPairInv p))
    (fun p₁ p₂ hp => Quot.sound (by
      unfold qEquiv qDen at hp
      unfold qEquiv qPairInv qDen
      have hd1 : (0 : Int) < Int.ofNat (p₁.denPred + 1) := Int.ofNat_lt.mpr (Nat.succ_pos _)
      have hd2 : (0 : Int) < Int.ofNat (p₂.denPred + 1) := Int.ofNat_lt.mpr (Nat.succ_pos _)
      by_cases h1 : p₁.num = 0
      · have h2 : p₂.num = 0 := by
          rw [h1, Int.zero_mul] at hp
          rcases Int.mul_eq_zero.mp hp.symm with h | h
          · exact h
          · omega
        simp [h1, h2]
      · have h2 : p₂.num ≠ 0 := by
          intro hz
          rw [hz, Int.zero_mul] at hp
          rcases Int.mul_eq_zero.mp hp with h | h
          · exact h1 h
          · omega
        have hpos1 : 0 < p₁.num.natAbs := Int.natAbs_pos.mpr h1
        have hpos2 : 0 < p₂.num.natAbs := Int.natAbs_pos.mpr h2
        have habs1 : Int.ofNat (p₁.num.natAbs - 1 + 1) = Int.ofNat p₁.num.natAbs := by
          rw [Nat.sub_add_cancel hpos1]
        have habs2 : Int.ofNat (p₂.num.natAbs - 1 + 1) = Int.ofNat p₂.num.natAbs := by
          rw [Nat.sub_add_cancel hpos2]
        by_cases hp1 : 0 < p₁.num
        · have hp2 : 0 < p₂.num := by
            have hmul : 0 < p₁.num * Int.ofNat (p₂.denPred + 1) := Int.mul_pos hp1 hd2
            rw [hp] at hmul
            by_cases hle : p₂.num ≤ 0
            · have : p₂.num * Int.ofNat (p₁.denPred + 1) ≤ 0 :=
                Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hd1)
              omega
            · omega
          simp only [h1, h2, hp1, hp2, ↓reduceIte]
          rw [habs1, habs2]
          have ha1 : Int.ofNat p₁.num.natAbs = p₁.num := Int.natAbs_of_nonneg (Int.le_of_lt hp1)
          have ha2 : Int.ofNat p₂.num.natAbs = p₂.num := Int.natAbs_of_nonneg (Int.le_of_lt hp2)
          rw [ha1, ha2, Int.mul_comm (Int.ofNat (p₁.denPred + 1)),
              Int.mul_comm (Int.ofNat (p₂.denPred + 1)), hp]
        · have hn1 : p₁.num < 0 := by omega
          have hn2 : p₂.num < 0 := by
            have hmul : p₁.num * Int.ofNat (p₂.denPred + 1) < 0 :=
              Int.mul_neg_of_neg_of_pos hn1 hd2
            rw [hp] at hmul
            by_cases hge : 0 ≤ p₂.num
            · have : 0 ≤ p₂.num * Int.ofNat (p₁.denPred + 1) :=
                Int.mul_nonneg hge (Int.le_of_lt hd1)
              omega
            · omega
          have hnp2 : ¬ (0 < p₂.num) := by omega
          simp only [h1, h2, hp1, hnp2, ↓reduceIte]
          rw [habs1, habs2]
          have ha1 : Int.ofNat p₁.num.natAbs = -p₁.num := by
            have := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hn1)
            exact this
          have ha2 : Int.ofNat p₂.num.natAbs = -p₂.num := by
            have := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hn2)
            exact this
          rw [ha1, ha2, Int.neg_mul, Int.mul_neg, Int.neg_neg,
              Int.neg_mul, Int.mul_neg, Int.neg_neg,
              Int.mul_comm (Int.ofNat (p₁.denPred + 1)),
              Int.mul_comm (Int.ofNat (p₂.denPred + 1)), hp])) x

/-- Order relation `≤` on `RatQ`. -/
def qLe (x y : RatQ) : Prop :=
  Quot.lift
    (fun p => Quot.lift (fun q => p.num * qDen q ≤ q.num * qDen p)
      (fun q₁ q₂ hq => propext (by
        unfold qEquiv qDen at hq
        unfold qDen
        have hd1 : (0 : Int) < Int.ofNat (q₁.denPred + 1) := Int.ofNat_lt.mpr (Nat.succ_pos _)
        have hd2 : (0 : Int) < Int.ofNat (q₂.denPred + 1) := Int.ofNat_lt.mpr (Nat.succ_pos _)
        constructor
        · intro h
          have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd2)
          have h2 : p.num * Int.ofNat (q₂.denPred + 1) * Int.ofNat (q₁.denPred + 1) ≤
              q₂.num * Int.ofNat (p.denPred + 1) * Int.ofNat (q₁.denPred + 1) := by
            calc p.num * Int.ofNat (q₂.denPred + 1) * Int.ofNat (q₁.denPred + 1)
              _ = p.num * Int.ofNat (q₁.denPred + 1) * Int.ofNat (q₂.denPred + 1) := by ac_rfl
              _ ≤ q₁.num * Int.ofNat (p.denPred + 1) * Int.ofNat (q₂.denPred + 1) := h1
              _ = (q₁.num * Int.ofNat (q₂.denPred + 1)) * Int.ofNat (p.denPred + 1) := by ac_rfl
              _ = (q₂.num * Int.ofNat (q₁.denPred + 1)) * Int.ofNat (p.denPred + 1) := by rw [hq]
              _ = q₂.num * Int.ofNat (p.denPred + 1) * Int.ofNat (q₁.denPred + 1) := by ac_rfl
          exact Int.le_of_mul_le_mul_right h2 hd1
        · intro h
          have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd1)
          have h2 : p.num * Int.ofNat (q₁.denPred + 1) * Int.ofNat (q₂.denPred + 1) ≤
              q₁.num * Int.ofNat (p.denPred + 1) * Int.ofNat (q₂.denPred + 1) := by
            calc p.num * Int.ofNat (q₁.denPred + 1) * Int.ofNat (q₂.denPred + 1)
              _ = p.num * Int.ofNat (q₂.denPred + 1) * Int.ofNat (q₁.denPred + 1) := by ac_rfl
              _ ≤ q₂.num * Int.ofNat (p.denPred + 1) * Int.ofNat (q₁.denPred + 1) := h1
              _ = (q₂.num * Int.ofNat (q₁.denPred + 1)) * Int.ofNat (p.denPred + 1) := by ac_rfl
              _ = (q₁.num * Int.ofNat (q₂.denPred + 1)) * Int.ofNat (p.denPred + 1) := by rw [← hq]
              _ = q₁.num * Int.ofNat (p.denPred + 1) * Int.ofNat (q₂.denPred + 1) := by ac_rfl
          exact Int.le_of_mul_le_mul_right h2 hd2)) y)
    (fun p₁ p₂ hp => by
      induction y using Quot.ind with
      | _ q =>
        apply propext
        unfold qEquiv qDen at hp
        unfold qDen
        have hd1 : (0 : Int) < Int.ofNat (p₁.denPred + 1) := Int.ofNat_lt.mpr (Nat.succ_pos _)
        have hd2 : (0 : Int) < Int.ofNat (p₂.denPred + 1) := Int.ofNat_lt.mpr (Nat.succ_pos _)
        constructor
        · intro h
          have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd2)
          have h2 : p₂.num * Int.ofNat (q.denPred + 1) * Int.ofNat (p₁.denPred + 1) ≤
              q.num * Int.ofNat (p₂.denPred + 1) * Int.ofNat (p₁.denPred + 1) := by
            calc p₂.num * Int.ofNat (q.denPred + 1) * Int.ofNat (p₁.denPred + 1)
              _ = (p₂.num * Int.ofNat (p₁.denPred + 1)) * Int.ofNat (q.denPred + 1) := by ac_rfl
              _ = (p₁.num * Int.ofNat (p₂.denPred + 1)) * Int.ofNat (q.denPred + 1) := by rw [← hp]
              _ = p₁.num * Int.ofNat (q.denPred + 1) * Int.ofNat (p₂.denPred + 1) := by ac_rfl
              _ ≤ q.num * Int.ofNat (p₁.denPred + 1) * Int.ofNat (p₂.denPred + 1) := h1
              _ = q.num * Int.ofNat (p₂.denPred + 1) * Int.ofNat (p₁.denPred + 1) := by ac_rfl
          exact Int.le_of_mul_le_mul_right h2 hd1
        · intro h
          have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd1)
          have h2 : p₁.num * Int.ofNat (q.denPred + 1) * Int.ofNat (p₂.denPred + 1) ≤
              q.num * Int.ofNat (p₁.denPred + 1) * Int.ofNat (p₂.denPred + 1) := by
            calc p₁.num * Int.ofNat (q.denPred + 1) * Int.ofNat (p₂.denPred + 1)
              _ = (p₁.num * Int.ofNat (p₂.denPred + 1)) * Int.ofNat (q.denPred + 1) := by ac_rfl
              _ = (p₂.num * Int.ofNat (p₁.denPred + 1)) * Int.ofNat (q.denPred + 1) := by rw [hp]
              _ = p₂.num * Int.ofNat (q.denPred + 1) * Int.ofNat (p₁.denPred + 1) := by ac_rfl
              _ ≤ q.num * Int.ofNat (p₂.denPred + 1) * Int.ofNat (p₁.denPred + 1) := h1
              _ = q.num * Int.ofNat (p₁.denPred + 1) * Int.ofNat (p₂.denPred + 1) := by ac_rfl
          exact Int.le_of_mul_le_mul_right h2 hd2) x

/-- Natural power of a `RatQ`. -/
def qNatPow (x : RatQ) : Nat → RatQ
  | 0 => qOne
  | n + 1 => qMul (qNatPow x n) x

/-- Integer power of a `RatQ`. -/
def qPow (x : RatQ) : Int → RatQ
  | Int.ofNat n => qNatPow x n
  | Int.negSucc n => qNatPow (qInv x) (n + 1)

/-- Field instance on `RatQ`. -/
def ratKField : KField RatQ where
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  add_assoc := fun x y z => by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          apply Quot.sound
          unfold qEquiv qPairAdd qDen
          have h1 : Int.ofNat ((a.denPred + 1) * (b.denPred + 1) - 1 + 1) =
              Int.ofNat (a.denPred + 1) * Int.ofNat (b.denPred + 1) := by
            rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]; rfl
          have h2 : Int.ofNat ((b.denPred + 1) * (c.denPred + 1) - 1 + 1) =
              Int.ofNat (b.denPred + 1) * Int.ofNat (c.denPred + 1) := by
            rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]; rfl
          have h3 : Int.ofNat ((((a.denPred + 1) * (b.denPred + 1) - 1 + 1) * (c.denPred + 1) - 1) + 1) =
              Int.ofNat (a.denPred + 1) * Int.ofNat (b.denPred + 1) * Int.ofNat (c.denPred + 1) := by
            have hp : 0 < (a.denPred + 1) * (b.denPred + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            rw [Nat.sub_add_cancel hp, Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos _))]; rfl
          have h4 : Int.ofNat (((a.denPred + 1) * ((b.denPred + 1) * (c.denPred + 1) - 1 + 1) - 1) + 1) =
              Int.ofNat (a.denPred + 1) * (Int.ofNat (b.denPred + 1) * Int.ofNat (c.denPred + 1)) := by
            have hp : 0 < (b.denPred + 1) * (c.denPred + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            rw [Nat.sub_add_cancel hp, Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hp)]; rfl
          rw [h1, h2, h3, h4]
          simp only [Int.add_mul]
          rw [Int.add_assoc]
          have e1 : a.num * Int.ofNat (b.denPred + 1) * Int.ofNat (c.denPred + 1) *
              (Int.ofNat (a.denPred + 1) * (Int.ofNat (b.denPred + 1) * Int.ofNat (c.denPred + 1))) =
              a.num * (Int.ofNat (b.denPred + 1) * Int.ofNat (c.denPred + 1)) *
              (Int.ofNat (a.denPred + 1) * Int.ofNat (b.denPred + 1) * Int.ofNat (c.denPred + 1)) := by ac_rfl
          have e2 : b.num * Int.ofNat (a.denPred + 1) * Int.ofNat (c.denPred + 1) *
              (Int.ofNat (a.denPred + 1) * (Int.ofNat (b.denPred + 1) * Int.ofNat (c.denPred + 1))) =
              b.num * Int.ofNat (c.denPred + 1) * Int.ofNat (a.denPred + 1) *
              (Int.ofNat (a.denPred + 1) * Int.ofNat (b.denPred + 1) * Int.ofNat (c.denPred + 1)) := by ac_rfl
          have e3 : c.num * (Int.ofNat (a.denPred + 1) * Int.ofNat (b.denPred + 1)) *
              (Int.ofNat (a.denPred + 1) * (Int.ofNat (b.denPred + 1) * Int.ofNat (c.denPred + 1))) =
              c.num * Int.ofNat (b.denPred + 1) * Int.ofNat (a.denPred + 1) *
              (Int.ofNat (a.denPred + 1) * Int.ofNat (b.denPred + 1) * Int.ofNat (c.denPred + 1)) := by ac_rfl
          rw [e1, e2, e3]
  zero_add := fun x => by
    induction x using Quot.ind with
    | _ a =>
      apply Quot.sound
      unfold qEquiv qPairAdd qDen
      have h : Int.ofNat (1 * (a.denPred + 1) - 1 + 1) = Int.ofNat (a.denPred + 1) := by
        rw [Nat.one_mul, Nat.sub_add_cancel (Nat.succ_pos _)]
      change (0 * Int.ofNat (a.denPred + 1) + a.num * 1) * Int.ofNat (a.denPred + 1) = a.num * Int.ofNat (1 * (a.denPred + 1) - 1 + 1)
      rw [h, Int.zero_mul, Int.zero_add, Int.mul_one]
  add_comm := fun x y => by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        apply Quot.sound
        unfold qEquiv qPairAdd qDen
        have h1 : Int.ofNat ((a.denPred + 1) * (b.denPred + 1) - 1 + 1) =
            Int.ofNat (a.denPred + 1) * Int.ofNat (b.denPred + 1) := by
          rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]; rfl
        have h2 : Int.ofNat ((b.denPred + 1) * (a.denPred + 1) - 1 + 1) =
            Int.ofNat (b.denPred + 1) * Int.ofNat (a.denPred + 1) := by
          rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]; rfl
        rw [h1, h2, Int.add_comm (a.num * _), Int.mul_comm (Int.ofNat (b.denPred + 1))]
  add_neg := fun x => by
    induction x using Quot.ind with
    | _ a =>
      apply Quot.sound
      unfold qEquiv qPairAdd qPairNeg qDen
      rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := fun x y z => by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          apply Quot.sound
          unfold qEquiv qPairMul qDen
          have h3 : Int.ofNat ((((a.denPred + 1) * (b.denPred + 1) - 1 + 1) * (c.denPred + 1) - 1) + 1) =
              Int.ofNat (a.denPred + 1) * Int.ofNat (b.denPred + 1) * Int.ofNat (c.denPred + 1) := by
            have hp : 0 < (a.denPred + 1) * (b.denPred + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            rw [Nat.sub_add_cancel hp, Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos _))]; rfl
          have h4 : Int.ofNat (((a.denPred + 1) * ((b.denPred + 1) * (c.denPred + 1) - 1 + 1) - 1) + 1) =
              Int.ofNat (a.denPred + 1) * (Int.ofNat (b.denPred + 1) * Int.ofNat (c.denPred + 1)) := by
            have hp : 0 < (b.denPred + 1) * (c.denPred + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            rw [Nat.sub_add_cancel hp, Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hp)]; rfl
          dsimp only [qPairMul, qDen]; rw [h3, h4]; ac_rfl
  one_mul := fun x => by
    induction x using Quot.ind with
    | _ a =>
      apply Quot.sound
      unfold qEquiv qPairMul qDen
      have h : Int.ofNat (1 * (a.denPred + 1) - 1 + 1) = Int.ofNat (a.denPred + 1) := by
        rw [Nat.one_mul, Nat.sub_add_cancel (Nat.succ_pos _)]
      rw [h, Int.one_mul]
  mul_comm := fun x y => by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        apply Quot.sound
        unfold qEquiv qPairMul qDen
        have h1 : Int.ofNat ((a.denPred + 1) * (b.denPred + 1) - 1 + 1) =
            Int.ofNat (a.denPred + 1) * Int.ofNat (b.denPred + 1) := by
          rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]; rfl
        have h2 : Int.ofNat ((b.denPred + 1) * (a.denPred + 1) - 1 + 1) =
            Int.ofNat (b.denPred + 1) * Int.ofNat (a.denPred + 1) := by
          rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]; rfl
        rw [h1, h2]; ac_rfl
  left_distrib := fun x y z => by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          apply Quot.sound
          unfold qEquiv qPairAdd qPairMul qDen
          have hbc : 0 < (b.denPred + 1) * (c.denPred + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          have hab : 0 < (a.denPred + 1) * (b.denPred + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          have hac : 0 < (a.denPred + 1) * (c.denPred + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          have h1 : Int.ofNat (((a.denPred + 1) * ((b.denPred + 1) * (c.denPred + 1) - 1 + 1) - 1) + 1) =
              Int.ofNat (a.denPred + 1) * (Int.ofNat (b.denPred + 1) * Int.ofNat (c.denPred + 1)) := by
            rw [Nat.sub_add_cancel hbc, Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hbc)]; rfl
          have h2 : Int.ofNat ((a.denPred + 1) * (b.denPred + 1) - 1 + 1) =
              Int.ofNat (a.denPred + 1) * Int.ofNat (b.denPred + 1) := by
            rw [Nat.sub_add_cancel hab]; rfl
          have h3 : Int.ofNat ((a.denPred + 1) * (c.denPred + 1) - 1 + 1) =
              Int.ofNat (a.denPred + 1) * Int.ofNat (c.denPred + 1) := by
            rw [Nat.sub_add_cancel hac]; rfl
          have h4 : Int.ofNat ((((a.denPred + 1) * (b.denPred + 1) - 1 + 1) *
              ((a.denPred + 1) * (c.denPred + 1) - 1 + 1) - 1) + 1) =
              (Int.ofNat (a.denPred + 1) * Int.ofNat (b.denPred + 1)) *
              (Int.ofNat (a.denPred + 1) * Int.ofNat (c.denPred + 1)) := by
            rw [Nat.sub_add_cancel hab, Nat.sub_add_cancel hac,
                Nat.sub_add_cancel (Nat.mul_pos hab hac)]; rfl
          rw [h1, h2, h3, h4]
          simp only [Int.mul_add, Int.add_mul]
          have e1 : a.num * (b.num * Int.ofNat (c.denPred + 1)) *
              (Int.ofNat (a.denPred + 1) * Int.ofNat (b.denPred + 1) *
                (Int.ofNat (a.denPred + 1) * Int.ofNat (c.denPred + 1))) =
              a.num * b.num * (Int.ofNat (a.denPred + 1) * Int.ofNat (c.denPred + 1)) *
              (Int.ofNat (a.denPred + 1) * (Int.ofNat (b.denPred + 1) * Int.ofNat (c.denPred + 1))) := by ac_rfl
          have e2 : a.num * (c.num * Int.ofNat (b.denPred + 1)) *
              (Int.ofNat (a.denPred + 1) * Int.ofNat (b.denPred + 1) *
                (Int.ofNat (a.denPred + 1) * Int.ofNat (c.denPred + 1))) =
              a.num * c.num * (Int.ofNat (a.denPred + 1) * Int.ofNat (b.denPred + 1)) *
              (Int.ofNat (a.denPred + 1) * (Int.ofNat (b.denPred + 1) * Int.ofNat (c.denPred + 1))) := by ac_rfl
          rw [e1, e2]
  zero_ne_one := by
    intro h
    have hle : qLe qOne qZero := by rw [← h]; exact Int.le_refl _
    exact (by decide : ¬ ((1 : Int) * 1 ≤ 0 * 1)) hle
  mul_inv := fun x hx => by
    induction x using Quot.ind with
    | _ a =>
      have ha : a.num ≠ 0 := by
        intro hz
        apply hx
        apply Quot.sound
        unfold qEquiv qDen
        rw [hz, Int.zero_mul, Int.zero_mul]
      apply Quot.sound
      unfold qEquiv qPairMul qPairInv qDen
      have hpos : 0 < a.num.natAbs := Int.natAbs_pos.mpr ha
      by_cases hgt : 0 < a.num
      · simp only [ha, hgt, ↓reduceIte]
        have hden : Int.ofNat ((a.denPred + 1) * (a.num.natAbs - 1 + 1) - 1 + 1) =
            Int.ofNat (a.denPred + 1) * a.num := by
          rw [Nat.sub_add_cancel hpos,
              Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hpos)]
          change Int.ofNat (a.denPred + 1) * (a.num.natAbs : Int) = _
          rw [Int.natAbs_of_nonneg (Int.le_of_lt hgt)]
        change a.num * Int.ofNat (a.denPred + 1) * 1 = 1 * Int.ofNat ((a.denPred + 1) * (a.num.natAbs - 1 + 1) - 1 + 1)
        rw [hden, Int.mul_one, Int.one_mul, Int.mul_comm]
      · have hlt : a.num < 0 := by omega
        simp only [ha, hgt, ↓reduceIte]
        have hden : Int.ofNat ((a.denPred + 1) * (a.num.natAbs - 1 + 1) - 1 + 1) =
            Int.ofNat (a.denPred + 1) * (-a.num) := by
          rw [Nat.sub_add_cancel hpos,
              Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hpos)]
          change Int.ofNat (a.denPred + 1) * (a.num.natAbs : Int) = _
          rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hlt)]
        change a.num * -Int.ofNat (a.denPred + 1) * 1 = 1 * Int.ofNat ((a.denPred + 1) * (a.num.natAbs - 1 + 1) - 1 + 1)
        rw [hden, Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]

/-! ## 3. Non-Compact Group `G = (ℤ, +)` and Tensor-Product Dense Subspace `c₀₀(ℤ × ℤ)` -/

/-- The additive group of integers `(ℤ, +)`. -/
def intGrp : Grp where
  Car := Int
  one := 0
  mul := Int.add
  inv := Int.neg
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  inv_mul := Int.add_left_neg
  mul_inv := Int.add_right_neg

/-- Pointwise evaluation of a formal linear combination of lattice points in `ℤ × ℤ`. -/
def evalRaw : List ((Int × Int) × RatQ) → (Int × Int) → RatQ
  | [], _ => qZero
  | (p, v) :: t, q => if p = q then qAdd v (evalRaw t q) else evalRaw t q

/-- Equivalence of formal linear combinations having the same pointwise evaluation. -/
def finSuppEq (l₁ l₂ : List ((Int × Int) × RatQ)) : Prop :=
  ∀ p : Int × Int, evalRaw l₁ p = evalRaw l₂ p

/-- The dense subspace `c₀₀(ℤ × ℤ) ≅ c₀₀(ℤ) ⊗ c₀₀(ℤ)` of finitely supported functions `ℤ × ℤ → ℚ`. -/
def FinSupp2 : Type := Quot finSuppEq

/-- Pointwise evaluation on `FinSupp2`. -/
def fsEval (f : FinSupp2) (p : Int × Int) : RatQ :=
  Quot.lift (fun l => evalRaw l p) (fun _ _ h => h p) f

/-- Addition on `FinSupp2`. -/
def fsAdd (f g : FinSupp2) : FinSupp2 :=
  have hevalApp : ∀ (l₁ l₂ : List ((Int × Int) × RatQ)) (p : Int × Int),
      evalRaw (l₁ ++ l₂) p = qAdd (evalRaw l₁ p) (evalRaw l₂ p) := by
    intro l₁ l₂ p
    induction l₁ with
    | nil => exact (ratKField.zero_add _).symm
    | cons hd tl ih =>
      rcases hd with ⟨q, v⟩
      dsimp only [List.cons_append, evalRaw]
      by_cases h : q = p
      · simp only [h, ↓reduceIte, ih]
        exact (ratKField.add_assoc v (evalRaw tl p) (evalRaw l₂ p)).symm
      · simp only [h, ↓reduceIte, ih]
  Quot.lift
    (fun l₁ => Quot.lift (fun l₂ => Quot.mk finSuppEq (l₁ ++ l₂))
      (fun _ _ h₂ => Quot.sound (fun p => by
        rw [hevalApp, hevalApp, h₂ p])) g)
    (fun _ _ h₁ => by
      induction g using Quot.ind with
      | _ l₂ =>
        exact Quot.sound (fun p => by
          rw [hevalApp, hevalApp, h₁ p])) f

/-- Scalar multiplication on `FinSupp2`. -/
def fsSmul (c : RatQ) (f : FinSupp2) : FinSupp2 :=
  have hevalSmul : ∀ (l : List ((Int × Int) × RatQ)) (p : Int × Int),
      evalRaw (l.map (fun kv => (kv.1, qMul c kv.2))) p = qMul c (evalRaw l p) := by
    intro l p
    induction l with
    | nil =>
      dsimp only [List.map, evalRaw]
      have h0 : qMul c qZero = qZero := by
        induction c using Quot.ind with
        | _ a =>
          apply Quot.sound
          unfold qEquiv qPairMul qDen
          rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]
      exact h0.symm
    | cons hd tl ih =>
      rcases hd with ⟨q, v⟩
      dsimp only [List.map, evalRaw]
      by_cases h : q = p
      · simp only [h, ↓reduceIte, ih]
        exact (ratKField.left_distrib c v (evalRaw tl p)).symm
      · simp only [h, ↓reduceIte, ih]
  Quot.lift (fun l => Quot.mk finSuppEq (l.map (fun kv => (kv.1, qMul c kv.2))))
    (fun _ _ h => Quot.sound (fun p => by
      rw [hevalSmul, hevalSmul, h p])) f

/-- Negation on `FinSupp2`. -/
def fsNeg (f : FinSupp2) : FinSupp2 := fsSmul (qNeg qOne) f

/-- Diagonal translation action of `ℤ` on `FinSupp2`: `(k · f)(x, y) = f(x - k, y - k)`. -/
def fsAct (k : Int) (f : FinSupp2) : FinSupp2 :=
  have hevalAct : ∀ (l : List ((Int × Int) × RatQ)) (p : Int × Int),
      evalRaw (l.map (fun kv => ((kv.1.1 + k, kv.1.2 + k), kv.2))) p =
      evalRaw l (p.1 - k, p.2 - k) := by
    intro l p
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨⟨x, y⟩, v⟩
      dsimp only [List.map, evalRaw]
      have hiff : (x + k, y + k) = p ↔ (x, y) = (p.1 - k, p.2 - k) := by
        rcases p with ⟨px, py⟩
        constructor
        · intro h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          dsimp only at h1 h2
          exact Prod.ext (by omega) (by omega)
        · intro h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          dsimp only at h1 h2
          exact Prod.ext (by omega) (by omega)
      by_cases h : (x + k, y + k) = p
      · have h' : (x, y) = (p.1 - k, p.2 - k) := hiff.mp h
        simp only [h, h', ↓reduceIte, ih]
      · have h' : (x, y) ≠ (p.1 - k, p.2 - k) := fun h2 => h (hiff.mpr h2)
        simp only [h, h', ↓reduceIte, ih]
  Quot.lift (fun l => Quot.mk finSuppEq (l.map (fun kv => ((kv.1.1 + k, kv.1.2 + k), kv.2))))
    (fun _ _ h => Quot.sound (fun p => by
      rw [hevalAct, hevalAct, h])) f

/-- The diagonal-translation unitary representation of `(ℤ, +)` on `c₀₀(ℤ × ℤ)`. -/
def finSupp2Rep : GRep ratKField intGrp FinSupp2 :=
  have hevalApp : ∀ (l₁ l₂ : List ((Int × Int) × RatQ)) (p : Int × Int),
      evalRaw (l₁ ++ l₂) p = qAdd (evalRaw l₁ p) (evalRaw l₂ p) := by
    intro l₁ l₂ p
    induction l₁ with
    | nil => exact (ratKField.zero_add _).symm
    | cons hd tl ih =>
      rcases hd with ⟨q, v⟩
      dsimp only [List.cons_append, evalRaw]
      by_cases h : q = p
      · simp only [h, ↓reduceIte, ih]
        exact (ratKField.add_assoc v (evalRaw tl p) (evalRaw l₂ p)).symm
      · simp only [h, ↓reduceIte, ih]
  have hevalSmul : ∀ (c : RatQ) (l : List ((Int × Int) × RatQ)) (p : Int × Int),
      evalRaw (l.map (fun kv => (kv.1, qMul c kv.2))) p = qMul c (evalRaw l p) := by
    intro c l p
    induction l with
    | nil =>
      dsimp only [List.map, evalRaw]
      have h0 : qMul c qZero = qZero := by
        induction c using Quot.ind with
        | _ a =>
          apply Quot.sound
          unfold qEquiv qPairMul qDen
          rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]
      exact h0.symm
    | cons hd tl ih =>
      rcases hd with ⟨q, v⟩
      dsimp only [List.map, evalRaw]
      by_cases h : q = p
      · simp only [h, ↓reduceIte, ih]
        exact (ratKField.left_distrib c v (evalRaw tl p)).symm
      · simp only [h, ↓reduceIte, ih]
  have hevalAct : ∀ (k : Int) (l : List ((Int × Int) × RatQ)) (p : Int × Int),
      evalRaw (l.map (fun kv => ((kv.1.1 + k, kv.1.2 + k), kv.2))) p =
      evalRaw l (p.1 - k, p.2 - k) := by
    intro k l p
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨⟨x, y⟩, v⟩
      dsimp only [List.map, evalRaw]
      have hiff : (x + k, y + k) = p ↔ (x, y) = (p.1 - k, p.2 - k) := by
        rcases p with ⟨px, py⟩
        constructor
        · intro h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          dsimp only at h1 h2
          exact Prod.ext (by omega) (by omega)
        · intro h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          dsimp only at h1 h2
          exact Prod.ext (by omega) (by omega)
      by_cases h : (x + k, y + k) = p
      · have h' : (x, y) = (p.1 - k, p.2 - k) := hiff.mp h
        simp only [h, h', ↓reduceIte, ih]
      · have h' : (x, y) ≠ (p.1 - k, p.2 - k) := fun h2 => h (hiff.mpr h2)
        simp only [h, h', ↓reduceIte, ih]
  { zero := Quot.mk finSuppEq []
    add := fsAdd
    neg := fsNeg
    smul := fsSmul
    act := fsAct
    add_assoc := fun a b c => by
      induction a using Quot.ind with
      | _ l₁ =>
        induction b using Quot.ind with
        | _ l₂ =>
          induction c using Quot.ind with
          | _ l₃ =>
            exact Quot.sound (fun p => by
              rw [hevalApp, hevalApp, hevalApp, hevalApp]
              exact ratKField.add_assoc _ _ _)
    zero_add := fun a => by
      induction a using Quot.ind with
      | _ l =>
        exact Quot.sound (fun p => by
          rw [hevalApp]; exact ratKField.zero_add _)
    add_comm := fun a b => by
      induction a using Quot.ind with
      | _ l₁ =>
        induction b using Quot.ind with
        | _ l₂ =>
          exact Quot.sound (fun p => by
            rw [hevalApp, hevalApp]; exact ratKField.add_comm _ _)
    add_neg := fun a => by
      induction a using Quot.ind with
      | _ l =>
        exact Quot.sound (fun p => by
          rw [hevalApp, hevalSmul]
          have hneg : ∀ x : RatQ, qMul (qNeg qOne) x = qNeg x := fun x => by
            induction x using Quot.ind with
            | _ r =>
              apply Quot.sound
              unfold qEquiv qPairMul qPairNeg qDen
              have h1 : Int.ofNat (1 * (r.denPred + 1) - 1 + 1) = Int.ofNat (r.denPred + 1) := by
                rw [Nat.one_mul, Nat.sub_add_cancel (Nat.succ_pos _)]
              rw [h1, Int.neg_mul, Int.one_mul]
          rw [hneg]
          exact ratKField.add_neg _)
    smul_add := fun c a b => by
      induction a using Quot.ind with
      | _ l₁ =>
        induction b using Quot.ind with
        | _ l₂ =>
          exact Quot.sound (fun p => by
            rw [hevalSmul, hevalApp, hevalApp, hevalSmul, hevalSmul]
            exact ratKField.left_distrib _ _ _)
    add_smul := fun c d a => by
      induction a using Quot.ind with
      | _ l =>
        exact Quot.sound (fun p => by
          rw [hevalSmul, hevalApp, hevalSmul, hevalSmul]
          have hrd : ∀ x y z : RatQ, qMul (qAdd x y) z = qAdd (qMul x z) (qMul y z) := fun x y z => by
            have h1 : qMul (qAdd x y) z = qMul z (qAdd x y) := ratKField.mul_comm _ _
            have h2 : qMul z (qAdd x y) = qAdd (qMul z x) (qMul z y) := ratKField.left_distrib _ _ _
            have h3 : qMul z x = qMul x z := ratKField.mul_comm _ _
            have h4 : qMul z y = qMul y z := ratKField.mul_comm _ _
            rw [h1, h2, h3, h4]
          exact hrd c d (evalRaw l p))
    mul_smul := fun c d a => by
      induction a using Quot.ind with
      | _ l =>
        exact Quot.sound (fun p => by
          rw [hevalSmul, hevalSmul, hevalSmul]
          exact ratKField.mul_assoc _ _ _)
    one_smul := fun a => by
      induction a using Quot.ind with
      | _ l =>
        exact Quot.sound (fun p => by
          rw [hevalSmul]; exact ratKField.one_mul _)
    act_one := fun a => by
      induction a using Quot.ind with
      | _ l =>
        exact Quot.sound (fun p => by
          change evalRaw (l.map (fun kv => ((kv.1.1 + (0 : Int), kv.1.2 + (0 : Int)), kv.2))) p = evalRaw l p
          rw [hevalAct]
          rcases p with ⟨px, py⟩
          dsimp only
          rw [Int.sub_zero, Int.sub_zero])
    act_mul := fun (g h : Int) a => by
      induction a using Quot.ind with
      | _ l =>
        exact Quot.sound (fun p => by
          change evalRaw (l.map (fun kv => ((kv.1.1 + (g + h), kv.1.2 + (g + h)), kv.2))) p =
            evalRaw ((l.map (fun kv => ((kv.1.1 + h, kv.1.2 + h), kv.2))).map
              (fun kv => ((kv.1.1 + g, kv.1.2 + g), kv.2))) p
          rw [hevalAct, hevalAct, hevalAct]
          rcases p with ⟨px, py⟩
          dsimp only
          have e1 : px - (g + h) = px - g - h := by omega
          have e2 : py - (g + h) = py - g - h := by omega
          rw [e1, e2])
    act_add := fun (g : Int) a b => by
      induction a using Quot.ind with
      | _ l₁ =>
        induction b using Quot.ind with
        | _ l₂ =>
          exact Quot.sound (fun p => by
            rw [hevalAct, hevalApp, hevalApp, hevalAct, hevalAct])
    act_smul := fun (g : Int) c a => by
      induction a using Quot.ind with
      | _ l =>
        exact Quot.sound (fun p => by
          rw [hevalAct, hevalSmul, hevalSmul, hevalAct]) }

/-- Exact `ℓ²`-norm squared `∑_{p ∈ ℤ²} f(p)²` of `f : FinSupp2`, defined via a bounding box. -/
def boxSum (g : Int × Int → RatQ) (B : Nat) : RatQ :=
  finSum qZero qAdd (fun i : Fin (2 * B + 1) =>
    finSum qZero qAdd (fun j : Fin (2 * B + 1) =>
      g (Int.ofNat i.1 - Int.ofNat B, Int.ofNat j.1 - Int.ofNat B)))

/-- Predicate asserting `g` vanishes outside `[-B, B]²`. -/
def VanishesOutside (g : Int × Int → RatQ) (B : Nat) : Prop :=
  ∀ p : Int × Int, B < p.1.natAbs ∨ B < p.2.natAbs → g p = qZero

/-- Exact `ℓ²`-norm squared predicate: `IsNormSq f s` means `s = ∑_p f(p)²`. -/
def IsNormSq (f : FinSupp2) (s : RatQ) : Prop :=
  ∃ B : Nat,
    VanishesOutside (fun p => qMul (fsEval f p) (fsEval f p)) B ∧
    s = boxSum (fun p => qMul (fsEval f p) (fsEval f p)) B

/-- The 1-dimensional character representation `V_λ` of `(ℤ, +)` where `k` acts by `λ^k`. -/
def charRep (lam : RatQ) (hlam : lam ≠ qZero) : GRep ratKField intGrp RatQ :=
  have hmul_assoc : ∀ a b c : RatQ, qMul (qMul a b) c = qMul a (qMul b c) := ratKField.mul_assoc
  have hmul_comm : ∀ a b : RatQ, qMul a b = qMul b a := ratKField.mul_comm
  have hone_mul : ∀ a : RatQ, qMul qOne a = a := ratKField.one_mul
  have hmul_one : ∀ a : RatQ, qMul a qOne = a := fun a => (hmul_comm a qOne).trans (hone_mul a)
  have hmul_inv : qMul lam (qInv lam) = qOne := ratKField.mul_inv lam hlam
  have hld : ∀ a b c : RatQ, qMul a (qAdd b c) = qAdd (qMul a b) (qMul a c) := ratKField.left_distrib
  { zero := qZero
    add := qAdd
    neg := qNeg
    smul := qMul
    act := fun k x => qMul (qPow lam k) x
    add_assoc := ratKField.add_assoc
    zero_add := ratKField.zero_add
    add_comm := ratKField.add_comm
    add_neg := ratKField.add_neg
    smul_add := ratKField.left_distrib
    add_smul := fun c d x => by
      change qMul (qAdd c d) x = qAdd (qMul c x) (qMul d x)
      rw [hmul_comm (qAdd c d), hld, hmul_comm x c, hmul_comm x d]
    mul_smul := ratKField.mul_assoc
    one_smul := ratKField.one_mul
    act_one := ratKField.one_mul
    act_mul := fun (g h : Int) x => by
      have hpow_nat : ∀ (a b : Nat) (u : RatQ), qNatPow u (a + b) = qMul (qNatPow u a) (qNatPow u b) := by
        intro a b u
        induction b with
        | zero => rw [Nat.add_zero]; exact (hmul_one _).symm
        | succ b ih =>
          rw [Nat.add_succ, qNatPow, ih, qNatPow, hmul_assoc]
      have hinv_cancel : ∀ n : Nat, qMul (qNatPow lam n) (qNatPow (qInv lam) n) = qOne := by
        intro n
        induction n with
        | zero => exact hone_mul qOne
        | succ n ih =>
          rw [qNatPow, qNatPow]
          calc qMul (qMul (qNatPow lam n) lam) (qMul (qNatPow (qInv lam) n) (qInv lam))
            _ = qMul (qMul (qNatPow lam n) (qNatPow (qInv lam) n)) (qMul lam (qInv lam)) := by
                  rw [hmul_assoc, ← hmul_assoc lam, hmul_comm lam (qNatPow (qInv lam) n),
                      hmul_assoc, ← hmul_assoc (qNatPow lam n)]
            _ = qMul qOne qOne := by rw [ih, hmul_inv]
            _ = qOne := hone_mul qOne
      have hpow_add : qPow lam (g + h) = qMul (qPow lam g) (qPow lam h) := by
        cases g with
        | ofNat m =>
          cases h with
          | ofNat n => exact hpow_nat m n lam
          | negSucc n =>
            by_cases hle : n + 1 ≤ m
            · have hsub : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
                simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
              have hm : m = (m - (n + 1)) + (n + 1) := by omega
              rw [hsub]
              dsimp only [qPow]
              calc qNatPow lam (m - (n + 1))
                _ = qMul (qNatPow lam (m - (n + 1))) qOne := (hmul_one _).symm
                _ = qMul (qNatPow lam (m - (n + 1))) (qMul (qNatPow lam (n + 1)) (qNatPow (qInv lam) (n + 1))) := by
                      rw [hinv_cancel (n + 1)]
                _ = qMul (qMul (qNatPow lam (m - (n + 1))) (qNatPow lam (n + 1))) (qNatPow (qInv lam) (n + 1)) := by
                      rw [hmul_assoc]
                _ = qMul (qNatPow lam m) (qNatPow (qInv lam) (n + 1)) := by
                      rw [← hpow_nat, ← hm]
            · have hsub : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
                simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
              have hn : n + 1 = m + (n - m + 1) := by omega
              rw [hsub]
              dsimp only [qPow]
              calc qNatPow (qInv lam) (n - m + 1)
                _ = qMul qOne (qNatPow (qInv lam) (n - m + 1)) := (hone_mul _).symm
                _ = qMul (qMul (qNatPow lam m) (qNatPow (qInv lam) m)) (qNatPow (qInv lam) (n - m + 1)) := by
                      rw [hinv_cancel m]
                _ = qMul (qNatPow lam m) (qMul (qNatPow (qInv lam) m) (qNatPow (qInv lam) (n - m + 1))) := by
                      rw [hmul_assoc]
                _ = qMul (qNatPow lam m) (qNatPow (qInv lam) (n + 1)) := by
                      rw [← hpow_nat, ← hn]
        | negSucc m =>
          cases h with
          | ofNat n =>
            by_cases hle : m + 1 ≤ n
            · have hsub : Int.negSucc m + Int.ofNat n = Int.ofNat (n - (m + 1)) := by
                simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
              have hn : n = (m + 1) + (n - (m + 1)) := by omega
              rw [hsub]
              dsimp only [qPow]
              calc qNatPow lam (n - (m + 1))
                _ = qMul qOne (qNatPow lam (n - (m + 1))) := (hone_mul _).symm
                _ = qMul (qMul (qNatPow (qInv lam) (m + 1)) (qNatPow lam (m + 1))) (qNatPow lam (n - (m + 1))) := by
                      rw [hmul_comm (qNatPow (qInv lam) (m + 1)), hinv_cancel (m + 1)]
                _ = qMul (qNatPow (qInv lam) (m + 1)) (qMul (qNatPow lam (m + 1)) (qNatPow lam (n - (m + 1)))) := by
                      rw [hmul_assoc]
                _ = qMul (qNatPow (qInv lam) (m + 1)) (qNatPow lam n) := by
                      rw [← hpow_nat, ← hn]
            · have hsub : Int.negSucc m + Int.ofNat n = Int.negSucc (m - n) := by
                simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
              have hm : m + 1 = (m - n + 1) + n := by omega
              rw [hsub]
              dsimp only [qPow]
              calc qNatPow (qInv lam) (m - n + 1)
                _ = qMul (qNatPow (qInv lam) (m - n + 1)) qOne := (hmul_one _).symm
                _ = qMul (qNatPow (qInv lam) (m - n + 1)) (qMul (qNatPow (qInv lam) n) (qNatPow lam n)) := by
                      rw [hmul_comm (qNatPow (qInv lam) n), hinv_cancel n]
                _ = qMul (qMul (qNatPow (qInv lam) (m - n + 1)) (qNatPow (qInv lam) n)) (qNatPow lam n) := by
                      rw [hmul_assoc]
                _ = qMul (qNatPow (qInv lam) (m + 1)) (qNatPow lam n) := by
                      rw [← hpow_nat, ← hm]
          | negSucc n =>
            have hsub : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
              simp only [Int.negSucc_eq]; omega
            have hidx : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
            rw [hsub]
            dsimp only [qPow]
            rw [hidx]
            exact hpow_nat (m + 1) (n + 1) (qInv lam)
      change qMul (qPow lam (g + h)) x = qMul (qPow lam g) (qMul (qPow lam h) x)
      rw [hpow_add, hmul_assoc]
    act_add := fun _ x y => ratKField.left_distrib _ x y
    act_smul := fun g c x => by
      rw [← hmul_assoc, hmul_comm (qPow lam g) c, hmul_assoc] }

/-- `ℓ²`-boundedness of an intertwiner `S : c₀₀(ℤ × ℤ) → V_λ`:
    there exists `C ∈ ℚ` such that `(S f)² ≤ C · ‖f‖₂²` for all `f ∈ c₀₀(ℤ × ℤ)`. -/
def IsL2Bounded {lam : RatQ} {hlam : lam ≠ qZero}
    (S : Intertwiner finSupp2Rep (charRep lam hlam)) : Prop :=
  ∃ C : RatQ, ∀ (f : FinSupp2) (s : RatQ), IsNormSq f s →
    qLe (qMul (S.fn f) (S.fn f)) (qMul C s)

/-! ## 4. Compact / Finite-Group Contrast: `G = ℤ/2ℤ` -/

/-- The finite (compact) cyclic group `ℤ/2ℤ`. -/
def z2Grp : Grp where
  Car := Bool
  one := false
  mul := xor
  inv := fun b => b
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl

/-- The 2-dimensional regular representation of `ℤ/2ℤ` over `ℚ`. -/
def z2RegRep : GRep ratKField z2Grp (RatQ × RatQ) where
  zero := (qZero, qZero)
  add := fun x y => (qAdd x.1 y.1, qAdd x.2 y.2)
  neg := fun x => (qNeg x.1, qNeg x.2)
  smul := fun c x => (qMul c x.1, qMul c x.2)
  act := fun (b : Bool) x => if b then (x.2, x.1) else x
  add_assoc := fun a b c => Prod.ext (ratKField.add_assoc _ _ _) (ratKField.add_assoc _ _ _)
  zero_add := fun a => Prod.ext (ratKField.zero_add _) (ratKField.zero_add _)
  add_comm := fun a b => Prod.ext (ratKField.add_comm _ _) (ratKField.add_comm _ _)
  add_neg := fun a => Prod.ext (ratKField.add_neg _) (ratKField.add_neg _)
  smul_add := fun c x y => Prod.ext (ratKField.left_distrib _ _ _) (ratKField.left_distrib _ _ _)
  add_smul := fun c d x =>
    have hrd : ∀ u v w : RatQ, qMul (qAdd u v) w = qAdd (qMul u w) (qMul v w) := fun u v w => by
      have h1 : qMul (qAdd u v) w = qMul w (qAdd u v) := ratKField.mul_comm _ _
      have h2 : qMul w (qAdd u v) = qAdd (qMul w u) (qMul w v) := ratKField.left_distrib _ _ _
      have h3 : qMul w u = qMul u w := ratKField.mul_comm _ _
      have h4 : qMul w v = qMul v w := ratKField.mul_comm _ _
      rw [h1, h2, h3, h4]
    Prod.ext (hrd c d x.1) (hrd c d x.2)
  mul_smul := fun c d x => Prod.ext (ratKField.mul_assoc _ _ _) (ratKField.mul_assoc _ _ _)
  one_smul := fun x => Prod.ext (ratKField.one_mul _) (ratKField.one_mul _)
  act_one := fun _ => rfl
  act_mul := fun (g h : Bool) x => by cases g <;> cases h <;> rfl
  act_add := fun (g : Bool) x y => by cases g <;> rfl
  act_smul := fun (g : Bool) c x => by cases g <;> rfl

/-- The 1-dimensional trivial representation `V_+` of `ℤ/2ℤ` over `ℚ`. -/
def z2TrivRep : GRep ratKField z2Grp RatQ where
  zero := qZero
  add := qAdd
  neg := qNeg
  smul := qMul
  act := fun _ x => x
  add_assoc := ratKField.add_assoc
  zero_add := ratKField.zero_add
  add_comm := ratKField.add_comm
  add_neg := ratKField.add_neg
  smul_add := ratKField.left_distrib
  add_smul := fun c d x => by
    have h1 : qMul (qAdd c d) x = qMul x (qAdd c d) := ratKField.mul_comm _ _
    have h2 : qMul x (qAdd c d) = qAdd (qMul x c) (qMul x d) := ratKField.left_distrib _ _ _
    have h3 : qMul x c = qMul c x := ratKField.mul_comm _ _
    have h4 : qMul x d = qMul d x := ratKField.mul_comm _ _
    exact h1.trans (h2.trans (by rw [h3, h4]))
  mul_smul := ratKField.mul_assoc
  one_smul := ratKField.one_mul
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  act_add := fun _ _ _ => rfl
  act_smul := fun _ _ _ => rfl

/-- The 1-dimensional sign representation `V_-` of `ℤ/2ℤ` over `ℚ`. -/
def z2SignRep : GRep ratKField z2Grp RatQ where
  zero := qZero
  add := qAdd
  neg := qNeg
  smul := qMul
  act := fun (b : Bool) x => if b then qNeg x else x
  add_assoc := ratKField.add_assoc
  zero_add := ratKField.zero_add
  add_comm := ratKField.add_comm
  add_neg := ratKField.add_neg
  smul_add := ratKField.left_distrib
  add_smul := fun c d x => by
    have h1 : qMul (qAdd c d) x = qMul x (qAdd c d) := ratKField.mul_comm _ _
    have h2 : qMul x (qAdd c d) = qAdd (qMul x c) (qMul x d) := ratKField.left_distrib _ _ _
    have h3 : qMul x c = qMul c x := ratKField.mul_comm _ _
    have h4 : qMul x d = qMul d x := ratKField.mul_comm _ _
    exact h1.trans (h2.trans (by rw [h3, h4]))
  mul_smul := ratKField.mul_assoc
  one_smul := ratKField.one_mul
  act_one := fun _ => rfl
  act_mul := fun (g h : Bool) x => by
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · induction x using Quot.ind with
      | _ a =>
        apply Quot.sound
        unfold qEquiv qPairNeg
        rw [Int.neg_neg]
  act_add := fun (g : Bool) x y => by
    cases g
    · rfl
    ·
      induction x using Quot.ind with
      | _ a =>
        induction y using Quot.ind with
        | _ b =>
          apply Quot.sound
          unfold qEquiv qPairAdd qPairNeg qDen
          rw [Int.neg_add, Int.neg_mul, Int.neg_mul]
  act_smul := fun (g : Bool) c x => by
    cases g
    · rfl
    ·
      induction c using Quot.ind with
      | _ a =>
        induction x using Quot.ind with
        | _ b =>
          apply Quot.sound
          unfold qEquiv qPairMul qPairNeg qDen
          rw [Int.mul_neg, Int.neg_mul]

/-- The 2-component family `k ↦ V_k` for `ℤ/2ℤ` (`0 ↦ V_+`, `1 ↦ V_-`). -/
def z2Summands : (k : Fin 2) → GRep ratKField z2Grp RatQ
  | ⟨0, _⟩ => z2TrivRep
  | ⟨1, _⟩ => z2SignRep

/-! ## 5. Main Theorem (MathOverflow 219270) -/

/-- Complete formalization of MathOverflow 219270:
1. **Compact / Finite Direct-Sum Clebsch-Gordan Theorem**:
   - (a) *Schur's Lemma*: every nonzero intertwiner between irreducible representations is bijective.
   - (b) *Selection Rule*: if `W ≅ ⨁_{k : Fin m} V_k` with each `V_k` irreducible, then any nonzero
     intertwiner `T : W → V_*` into an irreducible `V_*` implies `V_k ≅ V_*` for some `k`.
   - (c) *Multiplicity-Free Uniqueness*: if `V_*` is Schur-irreducible and occurs uniquely at `k₀`
     via `ψ : V_{k₀} ≅ V_*`, then every intertwiner `T : W → V_*` equals `c • (ψ ∘ π_{k₀})` for
     a unique scalar `c`.
2. **Non-Compact Unitary Phenomenon (`G = (ℤ, +)` on `c₀₀(ℤ × ℤ)`)**:
   - The diagonal translation action on `c₀₀(ℤ × ℤ)` preserves the `ℓ²`-norm squared (unitary).
   - For every nonzero rational character `λ ∈ ℚ×` (including both unitary `λ = ±1` and non-unitary
     analytically-continued characters such as `λ = 2`):
     (i) `V_λ` is irreducible and Schur-irreducible;
     (ii) there exists a **nonzero** densely-defined intertwiner `T : c₀₀(ℤ × ℤ) → V_λ`;
     (iii) **every `ℓ²`-bounded intertwiner** `S : c₀₀(ℤ × ℤ) → V_λ` is identically zero.
3. **Concrete Compact / Finite-Group Contrast (`G = ℤ/2ℤ`)**:
   - `z2TrivRep` and `z2SignRep` are non-isomorphic Schur-irreducible representations of `ℤ/2ℤ`,
     and `z2RegRep` admits an explicit direct-sum decomposition `z2RegRep ≅ V_+ ⊕ V_-`. -/
theorem main :
    -- (1a) Schur's Lemma
    (∀ {K : Type} (F : KField K) (G : Grp) {M N : Type}
      (R₁ : GRep F G M) (R₂ : GRep F G N),
      IsIrreducible R₁ → IsIrreducible R₂ →
      ∀ Φ : Intertwiner R₁ R₂, (∃ v : M, Φ.fn v ≠ R₂.zero) → IsBijective Φ.fn) ∧
    -- (1b) Selection rule for finite direct sums of irreducibles
    (∀ {K : Type} (F : KField K) (G : Grp) {W : Type} (RW : GRep F G W)
      (m : Nat) (V : Fin m → Type) (RV : ∀ k : Fin m, GRep F G (V k)),
      DirectSumDecomp RW m V RV →
      (∀ k : Fin m, IsIrreducible (RV k)) →
      ∀ {M : Type} (RM : GRep F G M), IsIrreducible RM →
      ∀ T : Intertwiner RW RM, (∃ w : W, T.fn w ≠ RM.zero) →
      ∃ (k : Fin m) (Φ : Intertwiner (RV k) RM), IsBijective Φ.fn) ∧
    -- (1c) Multiplicity-free Clebsch-Gordan uniqueness
    (∀ {K : Type} (F : KField K) (G : Grp) {W : Type} (RW : GRep F G W)
      (m : Nat) (V : Fin m → Type) (RV : ∀ k : Fin m, GRep F G (V k))
      (D : DirectSumDecomp RW m V RV),
      (∀ k : Fin m, IsIrreducible (RV k)) →
      ∀ {M : Type} (RM : GRep F G M), IsIrreducible RM → HasSchur RM →
      ∀ (k₀ : Fin m) (ψ : RepIso (RV k₀) RM),
      (∀ k : Fin m, k ≠ k₀ → ¬ ∃ Φ : Intertwiner (RV k) RM, IsBijective Φ.fn) →
      ∀ T : Intertwiner RW RM,
        ∃ c : K,
          (∀ w : W, T.fn w = RM.smul c (ψ.toInter.fn ((D.proj k₀).fn w))) ∧
          (∀ c' : K, (∀ w : W, T.fn w = RM.smul c' (ψ.toInter.fn ((D.proj k₀).fn w))) → c' = c)) ∧
    -- (2) Non-compact unitary representation of (ℤ, +) on c₀₀(ℤ × ℤ):
    --     nonzero densely-defined intertwiners vs. no nonzero ℓ²-bounded intertwiners
    ((∀ (k : Int) (f : FinSupp2) (s : RatQ),
        IsNormSq f s → IsNormSq (finSupp2Rep.act k f) s) ∧
     (∀ (f : FinSupp2), ∃ s : RatQ, IsNormSq f s) ∧
     (∀ (lam : RatQ) (hlam : lam ≠ qZero),
       IsIrreducible (charRep lam hlam) ∧
       HasSchur (charRep lam hlam) ∧
       (∃ T : Intertwiner finSupp2Rep (charRep lam hlam), ∃ f : FinSupp2, T.fn f ≠ qZero) ∧
       (∀ S : Intertwiner finSupp2Rep (charRep lam hlam),
         IsL2Bounded S → ∀ f : FinSupp2, S.fn f = qZero))) ∧
    -- (3) Concrete finite/compact contrast: G = ℤ/2ℤ regular rep ≅ V_+ ⊕ V_-
    (IsIrreducible z2TrivRep ∧ HasSchur z2TrivRep ∧
     IsIrreducible z2SignRep ∧ HasSchur z2SignRep ∧
     (¬ ∃ Φ : Intertwiner z2TrivRep z2SignRep, IsBijective Φ.fn) ∧
     Nonempty (DirectSumDecomp z2RegRep 2 (fun _ => RatQ) z2Summands)) := by
  sorry

end OMA.S_mo_219270
