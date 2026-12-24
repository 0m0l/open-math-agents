import OMAStatements.S_mo_475352
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Proof of MathOverflow 475352: A concrete example with `Tor₁^R(D, M) ≠ 0`

We construct an explicit example of a noncommutative ring `R`, a division ring `D`,
an injective ring homomorphism `f : R →+* D`, and a 2-generated left `R`-submodule
`M = R · 1 + R · u ⊆ D` such that `Tor₁^R(D, M)` is nontrivial:

1. Let `K = FractionRing (MvPolynomial ℤ ℚ)` with shift automorphism `σ(X_n) = X_{n+2}`,
   and let `D = SkewLaurent K σ` be the skew Laurent series division ring `K((t; σ))`
   with commutation rule `t · c = σ(c) · t`.
2. Let `a = t`, `b = X_0 t`, `u = X_1 t` in `D`. Any word in `{a, b, u}` of length `d`
   evaluates to a distinct square-free monomial in `{X_0, ..., X_{2d-1}}` times `t^d`,
   so `a, b, u` generate a free `ℚ`-subalgebra `ℚ⟨a, b, u⟩ ⊆ D`.
3. Let `R = ℚ[FreeMonoid (Fin 4)]` map into `D` by sending the 4 generators to
   `a, b, a * u, b * u`. Under the expansion `0 ↦ [0]`, `1 ↦ [1]`, `2 ↦ [0, 2]`,
   `3 ↦ [1, 2]`, words in `Fin 4` map injectively to words in `Fin 3` not starting
   with `2` and containing no adjacent `2, 2`, so `f : R →+* D` is injective.
4. For the 2-generated left `R`-submodule `M = R · 1 + R · u ⊆ D`, the conductor
   `I_u = {r ∈ R | f r * u ∈ range f}` equals the free rank-2 left ideal `R e₀ ⊕ R e₁`.
   The explicit element `z = a⁻¹ ⊗ k₀ - b⁻¹ ⊗ k₁ ∈ D ⊗_R K_M` lies in
   `Tor₁^R(D, M) = ker(id_D ⊗ ι)`, and an explicit `R`-balanced bilinear map
   `Φ : D × K_M → D` sends `z` to `a⁻¹ ≠ 0`, proving `Nontrivial (TorOne f M)`.
-/

namespace OMA.P_mo_475352

open OMA.S_mo_475352

/-! ## Section 1: Skew Laurent series division ring `K((t; σ))` -/

section SkewLaurentSection

variable {K : Type} [Field K] (σ : K ≃+* K)

/-- Positive iteration `σ^n` of a ring automorphism `σ : K ≃+* K`. -/
private def iterPos (e : K ≃+* K) : ℕ → K ≃+* K
  | 0 => RingEquiv.refl K
  | n + 1 => (iterPos e n).trans e

private lemma iterPos_zero (e : K ≃+* K) (a : K) : iterPos e 0 a = a := rfl

private lemma iterPos_succ (e : K ≃+* K) (n : ℕ) (a : K) :
    iterPos e (n + 1) a = e (iterPos e n a) := rfl

private lemma iterPos_succ' (e : K ≃+* K) (n : ℕ) (a : K) :
    iterPos e (n + 1) a = iterPos e n (e a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterPos_succ, ih, iterPos_succ]

private lemma iterPos_add (e : K ≃+* K) (m n : ℕ) (a : K) :
    iterPos e (m + n) a = iterPos e m (iterPos e n a) := by
  induction m with
  | zero => simp [iterPos_zero]
  | succ m ih =>
    rw [Nat.succ_add, iterPos_succ, ih, iterPos_succ]

private lemma iterPos_symm_cancel (e : K ≃+* K) (n : ℕ) (a : K) :
    iterPos e n (iterPos e.symm n a) = a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [iterPos_succ, iterPos_succ', ih, RingEquiv.apply_symm_apply]

private lemma iterPos_cancel_symm (e : K ≃+* K) (n : ℕ) (a : K) :
    iterPos e.symm n (iterPos e n a) = a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [iterPos_succ, iterPos_succ', ih, RingEquiv.symm_apply_apply]

/-- Integer power `σ^n : K ≃+* K` of a ring automorphism `σ`. -/
private def σPow : ℤ → K ≃+* K
  | Int.ofNat n => iterPos σ n
  | Int.negSucc n => iterPos σ.symm (n + 1)

private lemma σPow_zero (a : K) : σPow σ 0 a = a := rfl

private lemma σPow_one (a : K) : σPow σ 1 a = σ a := rfl

private lemma σPow_neg_one (a : K) : σPow σ (-1) a = σ.symm a := rfl

private lemma σPow_add_one (n : ℤ) (a : K) :
    σPow σ (n + 1) a = σ (σPow σ n a) := by
  cases n with
  | ofNat k =>
    change iterPos σ (k + 1) a = σ (iterPos σ k a)
    exact iterPos_succ σ k a
  | negSucc k =>
    cases k with
    | zero =>
      change σPow σ 0 a = σ (iterPos σ.symm 1 a)
      simp [σPow_zero, iterPos_succ, iterPos_zero]
    | succ m =>
      change iterPos σ.symm (m + 1) a = σ (iterPos σ.symm (m + 2) a)
      conv_rhs => rw [iterPos_succ]
      rw [RingEquiv.apply_symm_apply]

private lemma σPow_sub_one (n : ℤ) (a : K) :
    σPow σ (n - 1) a = σ.symm (σPow σ n a) := by
  have h := σPow_add_one σ (n - 1) a
  rw [sub_add_cancel] at h
  rw [h, RingEquiv.symm_apply_apply]

private lemma σPow_add (m n : ℤ) (a : K) :
    σPow σ (m + n) a = σPow σ m (σPow σ n a) := by
  induction m using Int.induction_on with
  | zero => simp [σPow_zero]
  | succ k ih =>
    rw [show (k : ℤ) + 1 + n = ((k : ℤ) + n) + 1 by ring, σPow_add_one, ih, ← σPow_add_one]
  | pred k ih =>
    rw [show -(k : ℤ) - 1 + n = (-(k : ℤ) + n) - 1 by ring, σPow_sub_one, ih, ← σPow_sub_one]

/-- Skew Laurent series `K((t; σ))`: functions `ℤ → K` with support bounded below. -/
private structure SkewLaurent (K : Type) [Field K] (σ : K ≃+* K) where
  coeff : ℤ → K
  bdd_below : ∃ n₀ : ℤ, ∀ n < n₀, coeff n = 0

private lemma SkewLaurent.ext {x y : SkewLaurent K σ} (h : ∀ n, x.coeff n = y.coeff n) :
    x = y := by
  cases x with | mk c₁ b₁ =>
  cases y with | mk c₂ b₂ =>
  have hc : c₁ = c₂ := funext h
  subst hc
  rfl

private def SkewLaurent.zero : SkewLaurent K σ where
  coeff := fun _ => 0
  bdd_below := ⟨0, fun _ _ => rfl⟩

private def SkewLaurent.one : SkewLaurent K σ where
  coeff := fun n => if n = 0 then 1 else 0
  bdd_below := ⟨0, fun n hn => if_neg (ne_of_lt hn)⟩

private def SkewLaurent.add (x y : SkewLaurent K σ) : SkewLaurent K σ where
  coeff := fun n => x.coeff n + y.coeff n
  bdd_below := by
    rcases x.bdd_below with ⟨nx, hnx⟩
    rcases y.bdd_below with ⟨ny, hny⟩
    exact ⟨min nx ny, fun n hn => by
      rw [hnx n (lt_of_lt_of_le hn (min_le_left _ _)),
          hny n (lt_of_lt_of_le hn (min_le_right _ _)), add_zero]⟩

private def SkewLaurent.neg (x : SkewLaurent K σ) : SkewLaurent K σ where
  coeff := fun n => -x.coeff n
  bdd_below := by
    rcases x.bdd_below with ⟨nx, hnx⟩
    exact ⟨nx, fun n hn => by rw [hnx n hn, neg_zero]⟩

private instance : Zero (SkewLaurent K σ) := ⟨SkewLaurent.zero σ⟩
private instance : One (SkewLaurent K σ) := ⟨SkewLaurent.one σ⟩
private instance : Add (SkewLaurent K σ) := ⟨SkewLaurent.add σ⟩
private instance : Neg (SkewLaurent K σ) := ⟨SkewLaurent.neg σ⟩

@[simp] private lemma SkewLaurent.zero_coeff (n : ℤ) : (0 : SkewLaurent K σ).coeff n = 0 := rfl
@[simp] private lemma SkewLaurent.one_coeff (n : ℤ) :
    (1 : SkewLaurent K σ).coeff n = if n = 0 then 1 else 0 := rfl
@[simp] private lemma SkewLaurent.add_coeff (x y : SkewLaurent K σ) (n : ℤ) :
    (x + y).coeff n = x.coeff n + y.coeff n := rfl
@[simp] private lemma SkewLaurent.neg_coeff (x : SkewLaurent K σ) (n : ℤ) :
    (-x).coeff n = -x.coeff n := rfl

private instance : AddCommGroup (SkewLaurent K σ) where
  add := (· + ·)
  add_assoc a b c := by apply SkewLaurent.ext; intro n; simp [add_assoc]
  zero := 0
  zero_add a := by apply SkewLaurent.ext; intro n; simp
  add_zero a := by apply SkewLaurent.ext; intro n; simp
  nsmul := nsmulRec
  neg := (- ·)
  zsmul := zsmulRec
  neg_add_cancel a := by apply SkewLaurent.ext; intro n; simp
  add_comm a b := by apply SkewLaurent.ext; intro n; simp [add_comm]

@[simp] private lemma SkewLaurent.sub_coeff (x y : SkewLaurent K σ) (n : ℤ) :
    (x - y).coeff n = x.coeff n - y.coeff n := by
  rw [sub_eq_add_neg]; simp [sub_eq_add_neg]

/-- Skew multiplication on `K((t; σ))`: `(x * y)_n = ∑_i x_i · σ^i(y_{n-i})`. -/
private noncomputable def SkewLaurent.mul (x y : SkewLaurent K σ) : SkewLaurent K σ where
  coeff n :=
    ∑ i ∈ Finset.Icc (Classical.choose x.bdd_below) (n - Classical.choose y.bdd_below),
      x.coeff i * σPow σ i (y.coeff (n - i))
  bdd_below := by
    refine ⟨Classical.choose x.bdd_below + Classical.choose y.bdd_below, fun n hn => ?_⟩
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_Icc] at hi
    omega

private noncomputable instance : Mul (SkewLaurent K σ) := ⟨SkewLaurent.mul σ⟩

/-- The coefficient formula for `x * y` holds over any valid lower bounds `a, b`. -/
private lemma SkewLaurent.mul_coeff_eq (x y : SkewLaurent K σ) (a b n : ℤ)
    (ha : ∀ i < a, x.coeff i = 0) (hb : ∀ j < b, y.coeff j = 0) :
    (x * y).coeff n = ∑ i ∈ Finset.Icc a (n - b), x.coeff i * σPow σ i (y.coeff (n - i)) := by
  let ax := Classical.choose x.bdd_below
  let by_ := Classical.choose y.bdd_below
  have hax : ∀ i < ax, x.coeff i = 0 := Classical.choose_spec x.bdd_below
  have hby : ∀ j < by_, y.coeff j = 0 := Classical.choose_spec y.bdd_below
  let L := min ax a
  let U := max (n - by_) (n - b)
  have h1 : ∑ i ∈ Finset.Icc ax (n - by_), x.coeff i * σPow σ i (y.coeff (n - i)) =
      ∑ i ∈ Finset.Icc L U, x.coeff i * σPow σ i (y.coeff (n - i)) := by
    apply Finset.sum_subset
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i _ hnot
      rw [Finset.mem_Icc] at hnot
      by_cases hlt : i < ax
      · rw [hax i hlt, zero_mul]
      · have hgt : n - i < by_ := by omega
        rw [hby (n - i) hgt, map_zero, mul_zero]
  have h2 : ∑ i ∈ Finset.Icc a (n - b), x.coeff i * σPow σ i (y.coeff (n - i)) =
      ∑ i ∈ Finset.Icc L U, x.coeff i * σPow σ i (y.coeff (n - i)) := by
    apply Finset.sum_subset
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i _ hnot
      rw [Finset.mem_Icc] at hnot
      by_cases hlt : i < a
      · rw [ha i hlt, zero_mul]
      · have hgt : n - i < b := by omega
        rw [hb (n - i) hgt, map_zero, mul_zero]
  exact h1.trans h2.symm

private lemma SkewLaurent.mul_assoc_aux (x y z : SkewLaurent K σ) :
    x * y * z = x * (y * z) := by
  apply SkewLaurent.ext; intro n
  rcases x.bdd_below with ⟨ax, hax⟩
  rcases y.bdd_below with ⟨ay, hay⟩
  rcases z.bdd_below with ⟨az, haz⟩
  have hxy : ∀ i < ax + ay, (x * y).coeff i = 0 := by
    intro i hi
    rw [SkewLaurent.mul_coeff_eq σ x y ax ay i hax hay]
    apply Finset.sum_eq_zero
    intro j hj; rw [Finset.mem_Icc] at hj; omega
  have hyz : ∀ i < ay + az, (y * z).coeff i = 0 := by
    intro i hi
    rw [SkewLaurent.mul_coeff_eq σ y z ay az i hay haz]
    apply Finset.sum_eq_zero
    intro j hj; rw [Finset.mem_Icc] at hj; omega
  rw [SkewLaurent.mul_coeff_eq σ (x * y) z (ax + ay) az n hxy haz,
      SkewLaurent.mul_coeff_eq σ x (y * z) ax (ay + az) n hax hyz]
  -- Expand LHS
  have hlhs : ∑ k ∈ Finset.Icc (ax + ay) (n - az),
      (x * y).coeff k * σPow σ k (z.coeff (n - k)) =
      ∑ i ∈ Finset.Icc ax (n - ay - az),
        ∑ j ∈ Finset.Icc ay (n - az - i),
          x.coeff i * σPow σ i (y.coeff j) * σPow σ (i + j) (z.coeff (n - (i + j))) := by
    trans ∑ k ∈ Finset.Icc (ax + ay) (n - az),
        ∑ i ∈ Finset.Icc ax (k - ay),
          x.coeff i * σPow σ i (y.coeff (k - i)) * σPow σ k (z.coeff (n - k))
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [SkewLaurent.mul_coeff_eq σ x y ax ay k hax hay, Finset.sum_mul]
    · -- Reindex (k, i) ↦ (i, k - i) over the triangle
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Sigma.mk.inj_iff] at heq
        rcases heq with ⟨h2, h1⟩
        cases p₁ with | mk a₁ b₁ =>
        cases p₂ with | mk a₂ b₂ =>
        simp only at h2 h1
        subst h2
        rw [heq_eq_eq] at h1
        have ha : a₁ = a₂ := by omega
        subst ha
        rfl
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
        refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_Icc]; omega
        · simp
      · intro p _
        simp [add_sub_cancel]
  rw [hlhs]
  refine Finset.sum_congr (by congr 1; omega) fun i hi => ?_
  rw [SkewLaurent.mul_coeff_eq σ y z ay az (n - i) hay haz, map_sum, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun j _ => ?_
  · congr 1; omega
  · rw [map_mul, ← σPow_add, mul_assoc]
    congr 2; congr 1; congr 1; omega

private noncomputable instance : Ring (SkewLaurent K σ) where
  mul := (· * ·)
  mul_assoc := SkewLaurent.mul_assoc_aux σ
  one := 1
  one_mul x := by
    apply SkewLaurent.ext; intro n
    rcases x.bdd_below with ⟨ax, hax⟩
    rw [SkewLaurent.mul_coeff_eq σ 1 x 0 ax n (fun i hi => if_neg (ne_of_lt hi)) hax]
    by_cases h0 : 0 ≤ n - ax
    · rw [Finset.sum_eq_single 0]
      · simp [σPow_zero]
      · intro i _ hi; simp [hi]
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_Icc]; omega
    · rw [hax n (by omega)]
      apply Finset.sum_eq_zero
      intro i hi; rw [Finset.mem_Icc] at hi; omega
  mul_one x := by
    apply SkewLaurent.ext; intro n
    rcases x.bdd_below with ⟨ax, hax⟩
    rw [SkewLaurent.mul_coeff_eq σ x 1 ax 0 n hax (fun i hi => if_neg (ne_of_lt hi))]
    by_cases h0 : ax ≤ n
    · rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hi
        have hne : n - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
        simp [hne]
      · intro hnot; exfalso; apply hnot; rw [Finset.mem_Icc]; omega
    · rw [hax n (by omega)]
      apply Finset.sum_eq_zero
      intro i hi; rw [Finset.mem_Icc] at hi; omega
  left_distrib x y z := by
    apply SkewLaurent.ext; intro n
    rcases x.bdd_below with ⟨ax, hax⟩
    rcases y.bdd_below with ⟨ay, hay⟩
    rcases z.bdd_below with ⟨az, haz⟩
    let b := min ay az
    have hay' : ∀ i < b, y.coeff i = 0 := fun i hi => hay i (lt_of_lt_of_le hi (min_le_left _ _))
    have haz' : ∀ i < b, z.coeff i = 0 := fun i hi => haz i (lt_of_lt_of_le hi (min_le_right _ _))
    have hyz : ∀ i < b, (y + z).coeff i = 0 := fun i hi => by
      simp [hay' i hi, haz' i hi]
    rw [SkewLaurent.mul_coeff_eq σ x (y + z) ax b n hax hyz,
        SkewLaurent.add_coeff,
        SkewLaurent.mul_coeff_eq σ x y ax b n hax hay',
        SkewLaurent.mul_coeff_eq σ x z ax b n hax haz',
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [map_add, mul_add]
  right_distrib x y z := by
    apply SkewLaurent.ext; intro n
    rcases x.bdd_below with ⟨ax, hax⟩
    rcases y.bdd_below with ⟨ay, hay⟩
    rcases z.bdd_below with ⟨az, haz⟩
    let a := min ax ay
    have hax' : ∀ i < a, x.coeff i = 0 := fun i hi => hax i (lt_of_lt_of_le hi (min_le_left _ _))
    have hay' : ∀ i < a, y.coeff i = 0 := fun i hi => hay i (lt_of_lt_of_le hi (min_le_right _ _))
    have hxy : ∀ i < a, (x + y).coeff i = 0 := fun i hi => by
      simp [hax' i hi, hay' i hi]
    rw [SkewLaurent.mul_coeff_eq σ (x + y) z a az n hxy haz,
        SkewLaurent.add_coeff,
        SkewLaurent.mul_coeff_eq σ x z a az n hax' haz,
        SkewLaurent.mul_coeff_eq σ y z a az n hay' haz,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [add_mul]
  zero_mul x := by
    apply SkewLaurent.ext; intro n
    rcases x.bdd_below with ⟨ax, hax⟩
    rw [SkewLaurent.mul_coeff_eq σ 0 x 0 ax n (fun _ _ => rfl) hax]
    simp
  mul_zero x := by
    apply SkewLaurent.ext; intro n
    rcases x.bdd_below with ⟨ax, hax⟩
    rw [SkewLaurent.mul_coeff_eq σ x 0 ax 0 n hax (fun _ _ => rfl)]
    simp

/-- Monomial `c · t^m` in `SkewLaurent K σ`. -/
private def SkewLaurent.monom (c : K) (m : ℤ) : SkewLaurent K σ where
  coeff n := if n = m then c else 0
  bdd_below := ⟨m, fun n hn => if_neg (ne_of_lt hn)⟩

@[simp]
private lemma SkewLaurent.monom_coeff (c : K) (m n : ℤ) :
    (SkewLaurent.monom σ c m).coeff n = if n = m then c else 0 := rfl

private lemma SkewLaurent.monom_mul_coeff (c : K) (m : ℤ) (x : SkewLaurent K σ) (n : ℤ) :
    (SkewLaurent.monom σ c m * x).coeff n = c * σPow σ m (x.coeff (n - m)) := by
  rcases x.bdd_below with ⟨ax, hax⟩
  rw [SkewLaurent.mul_coeff_eq σ (SkewLaurent.monom σ c m) x m ax n
    (fun i hi => if_neg (ne_of_lt hi)) hax]
  by_cases hm : m ≤ n - ax
  · rw [Finset.sum_eq_single m]
    · simp
    · intro i _ hi; simp [hi]
    · intro hnot; exfalso; apply hnot; rw [Finset.mem_Icc]; omega
  · have hlt : n - m < ax := by omega
    rw [hax (n - m) hlt, map_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro i hi; rw [Finset.mem_Icc] at hi; omega

private lemma SkewLaurent.monom_mul_monom (c₁ c₂ : K) (m₁ m₂ : ℤ) :
    SkewLaurent.monom σ c₁ m₁ * SkewLaurent.monom σ c₂ m₂ =
      SkewLaurent.monom σ (c₁ * σPow σ m₁ c₂) (m₁ + m₂) := by
  apply SkewLaurent.ext; intro n
  rw [SkewLaurent.monom_mul_coeff, SkewLaurent.monom_coeff, SkewLaurent.monom_coeff]
  by_cases h : n = m₁ + m₂
  · subst h; simp
  · have h' : n - m₁ ≠ m₂ := fun heq => h (by omega)
    simp [h, h']

/-- Recursive coefficients of the left inverse of a unit series `u` with `u_0 = 1`, `u_{<0} = 0`. -/
private noncomputable def invUnitCoeff (u : SkewLaurent K σ) : ℕ → K
  | 0 => 1
  | m + 1 =>
    - ∑ k : Fin (m + 1), invUnitCoeff u k.val * σPow σ (k.val : ℤ) (u.coeff ((m + 1 : ℤ) - k.val))

private noncomputable def invUnit (u : SkewLaurent K σ) : SkewLaurent K σ where
  coeff n := match n with
    | Int.ofNat m => invUnitCoeff σ u m
    | Int.negSucc _ => 0
  bdd_below := ⟨0, fun n hn => by
    cases n with
    | ofNat k => exact absurd hn (not_lt.mpr (Int.ofNat_nonneg k))
    | negSucc k => rfl⟩

private lemma invUnit_mul_self (u : SkewLaurent K σ)
    (hu0 : ∀ n < 0, u.coeff n = 0) (hu1 : u.coeff 0 = 1) :
    invUnit σ u * u = 1 := by
  apply SkewLaurent.ext; intro n
  rw [SkewLaurent.mul_coeff_eq σ (invUnit σ u) u 0 0 n
    (fun i hi => by cases i with | ofNat k => exact absurd hi (not_lt.mpr (Int.ofNat_nonneg k)) | negSucc k => rfl) hu0]
  cases n with
  | negSucc k =>
    simp only [SkewLaurent.one_coeff, show Int.negSucc k ≠ 0 by omega, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro i hi; rw [Finset.mem_Icc] at hi; omega
  | ofNat m =>
    cases m with
    | zero =>
      simp [invUnit, invUnitCoeff, σPow_zero, hu1]
    | succ m =>
      simp only [SkewLaurent.one_coeff, Int.ofNat_eq_coe, Nat.cast_add, Nat.cast_one,
        show ((m : ℤ) + 1) ≠ 0 by omega, ↓reduceIte]
      rw [show (m : ℤ) + 1 - 0 = (m : ℤ) + 1 by ring]
      -- Split off the top term `i = m + 1`
      have hsplit : Finset.Icc (0 : ℤ) ((m : ℤ) + 1) =
          insert ((m : ℤ) + 1) (Finset.Icc (0 : ℤ) (m : ℤ)) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have htop : (invUnit σ u).coeff ((m : ℤ) + 1) *
          σPow σ ((m : ℤ) + 1) (u.coeff ((m : ℤ) + 1 - ((m : ℤ) + 1))) =
          invUnitCoeff σ u (m + 1) := by
        rw [sub_self, hu1, map_one, mul_one]
        rfl
      rw [htop]
      have hrest : ∑ i ∈ Finset.Icc (0 : ℤ) (m : ℤ),
          (invUnit σ u).coeff i * σPow σ i (u.coeff ((m : ℤ) + 1 - i)) =
          ∑ k : Fin (m + 1),
            invUnitCoeff σ u k.val * σPow σ (k.val : ℤ) (u.coeff ((m + 1 : ℤ) - k.val)) := by
        refine Finset.sum_bij (fun i hi => ⟨i.toNat, by rw [Finset.mem_Icc] at hi; omega⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ hi₁ i₂ hi₂ heq
          rw [Finset.mem_Icc] at hi₁ hi₂
          simp only [Fin.mk.injEq] at heq
          omega
        · intro k _
          refine ⟨(k.val : ℤ), ?_, by ext; simp⟩
          rw [Finset.mem_Icc]; omega
        · intro i hi
          rw [Finset.mem_Icc] at hi
          have hi_eq : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg hi.1
          conv_lhs => rw [← hi_eq]
          rfl
      rw [hrest, invUnitCoeff, neg_add_cancel]

/-- Every nonzero skew Laurent series has a left inverse. -/
private lemma exists_left_inv (x : SkewLaurent K σ) (hx : x ≠ 0) :
    ∃ y : SkewLaurent K σ, y * x = 1 := by
  classical
  rcases x.bdd_below with ⟨n₀, hn₀⟩
  have hex : ∃ k : ℕ, x.coeff (n₀ + k) ≠ 0 := by
    by_contra hall
    apply hx
    apply SkewLaurent.ext; intro n
    by_cases hlt : n < n₀
    · exact hn₀ n hlt
    · push_neg at hall
      have := hall (n - n₀).toNat
      rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
  let k₀ : ℕ := Nat.find hex
  let m : ℤ := n₀ + k₀
  have hm_ne : x.coeff m ≠ 0 := Nat.find_spec hex
  have hm_min : ∀ n < m, x.coeff n = 0 := by
    intro n hn
    by_cases hlt : n < n₀
    · exact hn₀ n hlt
    · have hk : (n - n₀).toNat < k₀ := by omega
      have h0 := Nat.find_min hex hk
      push_neg at h0
      rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at h0
  let s : SkewLaurent K σ := SkewLaurent.monom σ (σPow σ (-m) (x.coeff m)⁻¹) (-m)
  let u : SkewLaurent K σ := s * x
  have hu0 : ∀ n < 0, u.coeff n = 0 := by
    intro n hn
    change (SkewLaurent.monom σ (σPow σ (-m) (x.coeff m)⁻¹) (-m) * x).coeff n = 0
    rw [SkewLaurent.monom_mul_coeff, hm_min (n - -m) (by omega), map_zero, mul_zero]
  have hu1 : u.coeff 0 = 1 := by
    change (SkewLaurent.monom σ (σPow σ (-m) (x.coeff m)⁻¹) (-m) * x).coeff 0 = 1
    rw [SkewLaurent.monom_mul_coeff, sub_neg_eq_add, zero_add, ← map_mul,
      inv_mul_cancel₀ hm_ne, map_one]
  refine ⟨invUnit σ u * s, ?_⟩
  rw [mul_assoc]
  exact invUnit_mul_self σ u hu0 hu1

open Classical in
private noncomputable instance : Inv (SkewLaurent K σ) where
  inv x :=
    if hx : x = 0 then 0 else Classical.choose (exists_left_inv σ x hx)

private lemma SkewLaurent.inv_zero_aux : (0 : SkewLaurent K σ)⁻¹ = 0 := by
  classical
  change (if h : (0 : SkewLaurent K σ) = 0 then 0 else Classical.choose (exists_left_inv σ 0 h)) = 0
  exact dif_pos rfl

private lemma SkewLaurent.mul_inv_left_aux (x : SkewLaurent K σ) (hx : x ≠ 0) :
    x⁻¹ * x = 1 := by
  classical
  change (if h : x = 0 then 0 else Classical.choose (exists_left_inv σ x h)) * x = 1
  rw [dif_neg hx]
  exact Classical.choose_spec (exists_left_inv σ x hx)

private lemma SkewLaurent.one_ne_zero_aux : (1 : SkewLaurent K σ) ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : SkewLaurent K σ => z.coeff 0) h
  simp at h0

private lemma SkewLaurent.mul_inv_right_aux (x : SkewLaurent K σ) (hx : x ≠ 0) :
    x * x⁻¹ = 1 := by
  have hy : x⁻¹ ≠ 0 := by
    intro h0
    have := SkewLaurent.mul_inv_left_aux σ x hx
    rw [h0, zero_mul] at this
    exact SkewLaurent.one_ne_zero_aux σ this.symm
  have h1 := SkewLaurent.mul_inv_left_aux σ x⁻¹ hy
  have h2 := SkewLaurent.mul_inv_left_aux σ x hx
  have hx_eq : x = x⁻¹⁻¹ := by
    calc x = 1 * x := (one_mul x).symm
      _ = (x⁻¹⁻¹ * x⁻¹) * x := by rw [h1]
      _ = x⁻¹⁻¹ * (x⁻¹ * x) := mul_assoc _ _ _
      _ = x⁻¹⁻¹ * 1 := by rw [h2]
      _ = x⁻¹⁻¹ := mul_one _
  calc x * x⁻¹ = x⁻¹⁻¹ * x⁻¹ := by rw [← hx_eq]
    _ = 1 := h1

private noncomputable instance : DivisionRing (SkewLaurent K σ) where
  inv := Inv.inv
  exists_pair_ne := ⟨0, 1, (SkewLaurent.one_ne_zero_aux σ).symm⟩
  mul_inv_cancel := SkewLaurent.mul_inv_right_aux σ
  inv_zero := SkewLaurent.inv_zero_aux σ
  nnqsmul := _
  qsmul := _

end SkewLaurentSection

/-! ## Section 2: Concrete field `K = Frac(ℚ[X_n : n ∈ ℤ])` and shift automorphism `σ` -/

private abbrev Poly := MvPolynomial ℤ ℚ
private abbrev KField := FractionRing Poly

private noncomputable def shiftPoly : Poly ≃+* Poly where
  toFun := MvPolynomial.rename (fun n : ℤ => n + 2)
  invFun := MvPolynomial.rename (fun n : ℤ => n - 2)
  left_inv p := by
    rw [MvPolynomial.rename_rename,
      show (fun n : ℤ => n - 2) ∘ (fun n : ℤ => n + 2) = id by funext n; simp,
      MvPolynomial.rename_id]
    rfl
  right_inv p := by
    rw [MvPolynomial.rename_rename,
      show (fun n : ℤ => n + 2) ∘ (fun n : ℤ => n - 2) = id by funext n; simp,
      MvPolynomial.rename_id]
    rfl
  map_mul' := map_mul _
  map_add' := map_add _

private noncomputable def shiftFieldFwd : KField →+* KField :=
  IsFractionRing.lift (A := Poly) (K := KField) (L := KField)
    (g := (algebraMap Poly KField).comp shiftPoly.toRingHom)
    ((IsFractionRing.injective Poly KField).comp shiftPoly.injective)

private noncomputable def shiftFieldBwd : KField →+* KField :=
  IsFractionRing.lift (A := Poly) (K := KField) (L := KField)
    (g := (algebraMap Poly KField).comp shiftPoly.symm.toRingHom)
    ((IsFractionRing.injective Poly KField).comp shiftPoly.symm.injective)

private noncomputable def shiftField : KField ≃+* KField where
  toFun := shiftFieldFwd
  invFun := shiftFieldBwd
  left_inv x := by
    have hcomp : shiftFieldBwd.comp shiftFieldFwd = RingHom.id KField :=
      IsFractionRing.ringHom_ext (A := Poly) (K := KField) (L := KField) fun p => by
        simp only [RingHom.comp_apply, RingHom.id_apply, shiftFieldFwd, shiftFieldBwd,
          IsFractionRing.lift]
        rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq, RingHom.comp_apply]
        simp
    exact RingHom.congr_fun hcomp x
  right_inv x := by
    have hcomp : shiftFieldFwd.comp shiftFieldBwd = RingHom.id KField :=
      IsFractionRing.ringHom_ext (A := Poly) (K := KField) (L := KField) fun p => by
        simp only [RingHom.comp_apply, RingHom.id_apply, shiftFieldFwd, shiftFieldBwd,
          IsFractionRing.lift]
        rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq, RingHom.comp_apply]
        simp
    exact RingHom.congr_fun hcomp x
  map_mul' := shiftFieldFwd.map_mul
  map_add' := shiftFieldFwd.map_add

private lemma shiftField_algebraMap (p : Poly) :
    shiftField (algebraMap Poly KField p) =
      algebraMap Poly KField (MvPolynomial.rename (fun n : ℤ => n + 2) p) := by
  change shiftFieldFwd (algebraMap Poly KField p) = _
  simp only [shiftFieldFwd, IsFractionRing.lift, IsLocalization.lift_eq, RingHom.comp_apply]
  rfl

private lemma σPow_shiftField_nat (d : ℕ) (p : Poly) :
    σPow shiftField (d : ℤ) (algebraMap Poly KField p) =
      algebraMap Poly KField (MvPolynomial.rename (fun n : ℤ => n + 2 * (d : ℤ)) p) := by
  induction d with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero, σPow_zero]
    change algebraMap Poly KField p = algebraMap Poly KField (MvPolynomial.rename id p)
    rw [MvPolynomial.rename_id]; rfl
  | succ d ih =>
    rw [Nat.cast_add, Nat.cast_one, σPow_add_one, ih, shiftField_algebraMap,
      MvPolynomial.rename_rename]
    congr 2
    congr 1
    funext n
    simp only [Function.comp_apply]
    ring

private lemma shiftField_rat (q : ℚ) :
    shiftField (algebraMap ℚ KField q) = algebraMap ℚ KField q := by
  have h : algebraMap ℚ KField q = algebraMap Poly KField (MvPolynomial.C q) := by
    rw [IsScalarTower.algebraMap_apply ℚ Poly KField]; rfl
  rw [h, shiftField_algebraMap, MvPolynomial.rename_C]

private lemma σPow_shiftField_rat (m : ℤ) (q : ℚ) :
    σPow shiftField m (algebraMap ℚ KField q) = algebraMap ℚ KField q := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [σPow_add_one, ih, shiftField_rat]
  | pred k ih =>
    rw [σPow_sub_one, ih]
    have h := shiftField_rat q
    conv_lhs => rw [← h]
    exact shiftField.symm_apply_apply _

private abbrev DDiv := SkewLaurent KField shiftField

/-! ## Section 3: The ring `R = ℚ[FreeMonoid (Fin 4)]` and injective embedding `f : R →+* DDiv` -/

private abbrev RBase := MonoidAlgebra ℚ (FreeMonoid (Fin 4))

private noncomputable def ratToDDiv : ℚ →+* DDiv where
  toFun q := SkewLaurent.monom shiftField (algebraMap ℚ KField q) 0
  map_one' := by apply SkewLaurent.ext; intro n; simp [SkewLaurent.monom_coeff]
  map_mul' q₁ q₂ := by
    rw [SkewLaurent.monom_mul_monom, add_zero, σPow_zero, map_mul]
  map_zero' := by apply SkewLaurent.ext; intro n; simp [SkewLaurent.monom_coeff]
  map_add' q₁ q₂ := by
    apply SkewLaurent.ext; intro n; by_cases h : n = 0 <;> simp [SkewLaurent.monom_coeff, h, map_add]

private lemma ratToDDiv_apply (q : ℚ) :
    ratToDDiv q = SkewLaurent.monom shiftField (algebraMap ℚ KField q) 0 := rfl

private lemma ratToDDiv_commute (q : ℚ) (x : DDiv) :
    Commute (ratToDDiv q) x := by
  change ratToDDiv q * x = x * ratToDDiv q
  apply SkewLaurent.ext; intro n
  rcases x.bdd_below with ⟨ax, hax⟩
  rw [ratToDDiv_apply, SkewLaurent.monom_mul_coeff, sub_zero, σPow_zero]
  rw [SkewLaurent.mul_coeff_eq shiftField x (SkewLaurent.monom shiftField (algebraMap ℚ KField q) 0) ax 0 n hax
    (fun i hi => by simp [SkewLaurent.monom_coeff, ne_of_lt hi])]
  by_cases haxn : ax ≤ n
  · rw [Finset.sum_eq_single n]
    · simp [SkewLaurent.monom_coeff, σPow_shiftField_rat, mul_comm]
    · intro i _ hi
      have hne : n - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
      simp [SkewLaurent.monom_coeff, hne]
    · intro hnot; exfalso; apply hnot; rw [Finset.mem_Icc]; omega
  · rw [hax n (by omega), mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro i hi; rw [Finset.mem_Icc] at hi; omega

private noncomputable def aD : DDiv := SkewLaurent.monom shiftField 1 1
private noncomputable def bD : DDiv :=
  SkewLaurent.monom shiftField (algebraMap Poly KField (MvPolynomial.X 0)) 1
private noncomputable def uD : DDiv :=
  SkewLaurent.monom shiftField (algebraMap Poly KField (MvPolynomial.X 1)) 1

private lemma aD_ne_zero : aD ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : DDiv => x.coeff 1) h
  simp [aD] at h1

private lemma bD_ne_zero : bD ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : DDiv => x.coeff 1) h
  simp only [bD, SkewLaurent.monom_coeff, ↓reduceIte, SkewLaurent.zero_coeff] at h1
  have h2 : (MvPolynomial.X (0 : ℤ) : Poly) = 0 :=
    IsFractionRing.injective Poly KField (by simpa using h1)
  exact MvPolynomial.X_ne_zero 0 h2

private noncomputable def genHom : FreeMonoid (Fin 4) →* DDiv :=
  FreeMonoid.lift fun i : Fin 4 =>
    match i with
    | ⟨0, _⟩ => aD
    | ⟨1, _⟩ => bD
    | ⟨2, _⟩ => aD * uD
    | ⟨3, _⟩ => bD * uD

private noncomputable def fEmb : RBase →+* DDiv :=
  MonoidAlgebra.liftNCRingHom ratToDDiv genHom fun q w => ratToDDiv_commute q (genHom w)

/-- Expand a word in `Fin 4` to a word in `Fin 3` via `0 ↦ [0]`, `1 ↦ [1]`,
`2 ↦ [0, 2]`, `3 ↦ [1, 2]`. -/
private def expand : List (Fin 4) → List (Fin 3)
  | [] => []
  | ⟨0, _⟩ :: ws => 0 :: expand ws
  | ⟨1, _⟩ :: ws => 1 :: expand ws
  | ⟨2, _⟩ :: ws => 0 :: 2 :: expand ws
  | ⟨3, _⟩ :: ws => 1 :: 2 :: expand ws

private lemma expand_append (w₁ w₂ : List (Fin 4)) :
    expand (w₁ ++ w₂) = expand w₁ ++ expand w₂ := by
  induction w₁ with
  | nil => rfl
  | cons a ws ih =>
    match a with
    | ⟨0, _⟩ => simp [expand, ih]
    | ⟨1, _⟩ => simp [expand, ih]
    | ⟨2, _⟩ => simp [expand, ih]
    | ⟨3, _⟩ => simp [expand, ih]

private lemma expand_head_ne_two (w : List (Fin 4)) (v : List (Fin 3)) :
    expand w ≠ 2 :: v := by
  cases w with
  | nil => simp [expand]
  | cons a ws =>
    match a with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [expand]

private lemma expand_injective : Function.Injective expand := by
  intro w₁ w₂ h
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons b ws₂ =>
      match b with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [expand] at h
  | cons a ws₁ ih =>
    cases w₂ with
    | nil =>
      match a with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [expand] at h
    | cons b ws₂ =>
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        simp only [expand, List.cons.injEq, true_and] at h
        rw [ih h]
      | ⟨0, _⟩, ⟨1, _⟩ => simp [expand] at h
      | ⟨0, _⟩, ⟨2, _⟩ =>
        simp only [expand, List.cons.injEq, true_and] at h
        exact absurd h (expand_head_ne_two ws₁ (expand ws₂))
      | ⟨0, _⟩, ⟨3, _⟩ => simp [expand] at h
      | ⟨1, _⟩, ⟨0, _⟩ => simp [expand] at h
      | ⟨1, _⟩, ⟨1, _⟩ =>
        simp only [expand, List.cons.injEq, true_and] at h
        rw [ih h]
      | ⟨1, _⟩, ⟨2, _⟩ => simp [expand] at h
      | ⟨1, _⟩, ⟨3, _⟩ =>
        simp only [expand, List.cons.injEq, true_and] at h
        exact absurd h (expand_head_ne_two ws₁ (expand ws₂))
      | ⟨2, _⟩, ⟨0, _⟩ =>
        simp only [expand, List.cons.injEq, true_and] at h
        exact absurd h.symm (expand_head_ne_two ws₂ (expand ws₁))
      | ⟨2, _⟩, ⟨1, _⟩ => simp [expand] at h
      | ⟨2, _⟩, ⟨2, _⟩ =>
        simp only [expand, List.cons.injEq, true_and] at h
        rw [ih h]
      | ⟨2, _⟩, ⟨3, _⟩ => simp [expand] at h
      | ⟨3, _⟩, ⟨0, _⟩ => simp [expand] at h
      | ⟨3, _⟩, ⟨1, _⟩ =>
        simp only [expand, List.cons.injEq, true_and] at h
        exact absurd h.symm (expand_head_ne_two ws₂ (expand ws₁))
      | ⟨3, _⟩, ⟨2, _⟩ => simp [expand] at h
      | ⟨3, _⟩, ⟨3, _⟩ =>
        simp only [expand, List.cons.injEq, true_and] at h
        rw [ih h]

/-- Key conductor characterization on words: `expand w ++ [2] = expand w'` iff
`w` ends in `0` (paired with `w'` ending in `2`) or `1` (paired with `w'` ending in `3`). -/
private lemma expand_append_two_eq (w w' : List (Fin 4))
    (h : expand w ++ [2] = expand w') :
    ∃ w₀ : List (Fin 4),
      (w = w₀ ++ [0] ∧ w' = w₀ ++ [2]) ∨ (w = w₀ ++ [1] ∧ w' = w₀ ++ [3]) := by
  induction w generalizing w' with
  | nil =>
    simp only [expand, List.nil_append] at h
    exact absurd h.symm (expand_head_ne_two w' [])
  | cons a ws ih =>
    cases w' with
    | nil =>
      match a with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [expand] at h
    | cons b ws' =>
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        simp only [expand, List.cons_append, List.cons.injEq, true_and] at h
        rcases ih ws' h with ⟨w₀, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨0 :: w₀, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨0 :: w₀, Or.inr ⟨rfl, rfl⟩⟩
      | ⟨0, _⟩, ⟨1, _⟩ => simp [expand] at h
      | ⟨0, _⟩, ⟨2, _⟩ =>
        simp only [expand, List.cons_append, List.cons.injEq, true_and] at h
        cases ws with
        | nil =>
          simp only [expand, List.nil_append, List.cons.injEq, true_and] at h
          have hws' : ws' = [] := expand_injective (by simpa [expand] using h.symm)
          subst hws'
          exact ⟨[], Or.inl ⟨rfl, rfl⟩⟩
        | cons c cs =>
          have hne : expand (c :: cs) ++ [2] ≠ 2 :: expand ws' := by
            match c with
            | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [expand]
          exact absurd h hne
      | ⟨0, _⟩, ⟨3, _⟩ => simp [expand] at h
      | ⟨1, _⟩, ⟨0, _⟩ => simp [expand] at h
      | ⟨1, _⟩, ⟨1, _⟩ =>
        simp only [expand, List.cons_append, List.cons.injEq, true_and] at h
        rcases ih ws' h with ⟨w₀, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨1 :: w₀, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨1 :: w₀, Or.inr ⟨rfl, rfl⟩⟩
      | ⟨1, _⟩, ⟨2, _⟩ => simp [expand] at h
      | ⟨1, _⟩, ⟨3, _⟩ =>
        simp only [expand, List.cons_append, List.cons.injEq, true_and] at h
        cases ws with
        | nil =>
          simp only [expand, List.nil_append, List.cons.injEq, true_and] at h
          have hws' : ws' = [] := expand_injective (by simpa [expand] using h.symm)
          subst hws'
          exact ⟨[], Or.inr ⟨rfl, rfl⟩⟩
        | cons c cs =>
          have hne : expand (c :: cs) ++ [2] ≠ 2 :: expand ws' := by
            match c with
            | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [expand]
          exact absurd h hne
      | ⟨2, _⟩, ⟨0, _⟩ =>
        simp only [expand, List.cons_append, List.cons.injEq, true_and] at h
        exact absurd h.symm (expand_head_ne_two ws' (expand ws ++ [2]))
      | ⟨2, _⟩, ⟨1, _⟩ => simp [expand] at h
      | ⟨2, _⟩, ⟨2, _⟩ =>
        simp only [expand, List.cons_append, List.cons.injEq, true_and] at h
        rcases ih ws' h with ⟨w₀, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨2 :: w₀, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨2 :: w₀, Or.inr ⟨rfl, rfl⟩⟩
      | ⟨2, _⟩, ⟨3, _⟩ => simp [expand] at h
      | ⟨3, _⟩, ⟨0, _⟩ => simp [expand] at h
      | ⟨3, _⟩, ⟨1, _⟩ =>
        simp only [expand, List.cons_append, List.cons.injEq, true_and] at h
        exact absurd h.symm (expand_head_ne_two ws' (expand ws ++ [2]))
      | ⟨3, _⟩, ⟨2, _⟩ => simp [expand] at h
      | ⟨3, _⟩, ⟨3, _⟩ =>
        simp only [expand, List.cons_append, List.cons.injEq, true_and] at h
        rcases ih ws' h with ⟨w₀, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨3 :: w₀, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨3 :: w₀, Or.inr ⟨rfl, rfl⟩⟩

/-- Exponent vector in `ℤ →₀ ℕ` assigned to a word in `Fin 3` starting at position `k`. -/
private noncomputable def wordMonomAt : ℕ → List (Fin 3) → (ℤ →₀ ℕ)
  | _, [] => 0
  | k, ⟨0, _⟩ :: vs => wordMonomAt (k + 1) vs
  | k, ⟨1, _⟩ :: vs => Finsupp.single (2 * (k : ℤ)) 1 + wordMonomAt (k + 1) vs
  | k, ⟨2, _⟩ :: vs => Finsupp.single (2 * (k : ℤ) + 1) 1 + wordMonomAt (k + 1) vs

private lemma wordMonomAt_apply_lt (k : ℕ) (v : List (Fin 3)) (m : ℤ) (hm : m < 2 * (k : ℤ)) :
    wordMonomAt k v m = 0 := by
  induction v generalizing k with
  | nil => simp [wordMonomAt]
  | cons a vs ih =>
    match a with
    | ⟨0, _⟩ =>
      exact ih (k + 1) (by omega)
    | ⟨1, _⟩ =>
      simp only [wordMonomAt, Finsupp.add_apply, Finsupp.single_apply,
        if_neg (show 2 * (k : ℤ) ≠ m by omega), zero_add]
      exact ih (k + 1) (by omega)
    | ⟨2, _⟩ =>
      simp only [wordMonomAt, Finsupp.add_apply, Finsupp.single_apply,
        if_neg (show 2 * (k : ℤ) + 1 ≠ m by omega), zero_add]
      exact ih (k + 1) (by omega)

private lemma wordMonomAt_injective (k : ℕ) (v₁ v₂ : List (Fin 3))
    (hlen : v₁.length = v₂.length) (h : wordMonomAt k v₁ = wordMonomAt k v₂) :
    v₁ = v₂ := by
  induction v₁ generalizing k v₂ with
  | nil =>
    cases v₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a vs₁ ih =>
    cases v₂ with
    | nil => simp at hlen
    | cons b vs₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hev0 := congrArg (fun e : ℤ →₀ ℕ => e (2 * (k : ℤ))) h
      have hev1 := congrArg (fun e : ℤ →₀ ℕ => e (2 * (k : ℤ) + 1)) h
      have h10 : wordMonomAt (k + 1) vs₁ (2 * (k : ℤ)) = 0 :=
        wordMonomAt_apply_lt (k + 1) vs₁ _ (by omega)
      have h20 : wordMonomAt (k + 1) vs₂ (2 * (k : ℤ)) = 0 :=
        wordMonomAt_apply_lt (k + 1) vs₂ _ (by omega)
      have h11 : wordMonomAt (k + 1) vs₁ (2 * (k : ℤ) + 1) = 0 :=
        wordMonomAt_apply_lt (k + 1) vs₁ _ (by omega)
      have h21 : wordMonomAt (k + 1) vs₂ (2 * (k : ℤ) + 1) = 0 :=
        wordMonomAt_apply_lt (k + 1) vs₂ _ (by omega)
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        simp only [wordMonomAt] at h
        rw [ih (k + 1) vs₂ hlen h]
      | ⟨1, _⟩, ⟨1, _⟩ =>
        simp only [wordMonomAt] at h
        rw [ih (k + 1) vs₂ hlen (add_left_cancel h)]
      | ⟨2, _⟩, ⟨2, _⟩ =>
        simp only [wordMonomAt] at h
        rw [ih (k + 1) vs₂ hlen (add_left_cancel h)]
      | ⟨0, _⟩, ⟨1, _⟩ =>
        simp [wordMonomAt, h10, h20] at hev0
      | ⟨0, _⟩, ⟨2, _⟩ =>
        simp [wordMonomAt, h11, h21] at hev1
      | ⟨1, _⟩, ⟨0, _⟩ =>
        simp [wordMonomAt, h10, h20] at hev0
      | ⟨1, _⟩, ⟨2, _⟩ =>
        simp [wordMonomAt, h10, h20, show 2 * (k : ℤ) + 1 ≠ 2 * (k : ℤ) by omega] at hev0
      | ⟨2, _⟩, ⟨0, _⟩ =>
        simp [wordMonomAt, h11, h21] at hev1
      | ⟨2, _⟩, ⟨1, _⟩ =>
        simp [wordMonomAt, h10, h20, show 2 * (k : ℤ) + 1 ≠ 2 * (k : ℤ) by omega] at hev0

private lemma wordMonomAt_mapDomain (d k : ℕ) (v : List (Fin 3)) :
    Finsupp.mapDomain (fun n : ℤ => n + 2 * (d : ℤ)) (wordMonomAt k v) =
      wordMonomAt (k + d) v := by
  induction v generalizing k with
  | nil => simp [wordMonomAt]
  | cons a vs ih =>
    match a with
    | ⟨0, _⟩ =>
      simpa [wordMonomAt, Nat.add_right_comm] using ih (k + 1)
    | ⟨1, _⟩ =>
      simp only [wordMonomAt, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      rw [ih (k + 1)]
      congr 1
      · congr 1; push_cast; ring
      · simp [Nat.add_right_comm]
    | ⟨2, _⟩ =>
      simp only [wordMonomAt, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      rw [ih (k + 1)]
      congr 1
      · congr 1; push_cast; ring
      · simp [Nat.add_right_comm]

/-- Evaluation of a word in `Fin 3` in `DDiv` via `0 ↦ aD`, `1 ↦ bD`, `2 ↦ uD`. -/
private noncomputable def eval3 : List (Fin 3) → DDiv
  | [] => 1
  | ⟨0, _⟩ :: vs => aD * eval3 vs
  | ⟨1, _⟩ :: vs => bD * eval3 vs
  | ⟨2, _⟩ :: vs => uD * eval3 vs

private lemma eval3_append (v₁ v₂ : List (Fin 3)) :
    eval3 (v₁ ++ v₂) = eval3 v₁ * eval3 v₂ := by
  induction v₁ with
  | nil => simp [eval3]
  | cons a vs ih =>
    match a with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [eval3, ih, mul_assoc]

private lemma eval3_eq_monom (v : List (Fin 3)) :
    eval3 v = SkewLaurent.monom shiftField
      (algebraMap Poly KField (MvPolynomial.monomial (wordMonomAt 0 v) 1))
      (v.length : ℤ) := by
  induction v with
  | nil =>
    apply SkewLaurent.ext; intro n
    simp [eval3, wordMonomAt, SkewLaurent.monom_coeff]
  | cons a vs ih =>
    have hshift : σPow shiftField 1
        (algebraMap Poly KField (MvPolynomial.monomial (wordMonomAt 0 vs) 1)) =
        algebraMap Poly KField (MvPolynomial.monomial (wordMonomAt 1 vs) 1) := by
      have h1 := σPow_shiftField_nat 1 (MvPolynomial.monomial (wordMonomAt 0 vs) 1)
      simp only [Nat.cast_one, mul_one] at h1
      rw [h1, MvPolynomial.rename_monomial]
      have h2 := wordMonomAt_mapDomain 1 0 vs
      simp only [Nat.cast_one, mul_one, zero_add] at h2
      rw [h2]
    match a with
    | ⟨0, _⟩ =>
      simp only [eval3, ih, aD, SkewLaurent.monom_mul_monom, one_mul, hshift, wordMonomAt,
        List.length_cons, Nat.cast_add, Nat.cast_one, add_comm (1 : ℤ)]
    | ⟨1, _⟩ =>
      simp only [eval3, ih, bD, SkewLaurent.monom_mul_monom, hshift, wordMonomAt,
        List.length_cons, Nat.cast_add, Nat.cast_one, add_comm (1 : ℤ)]
      rw [← map_mul, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      simp
    | ⟨2, _⟩ =>
      simp only [eval3, ih, uD, SkewLaurent.monom_mul_monom, hshift, wordMonomAt,
        List.length_cons, Nat.cast_add, Nat.cast_one, add_comm (1 : ℤ)]
      rw [← map_mul, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      simp

private lemma genHom_eq_eval3 (w : FreeMonoid (Fin 4)) :
    genHom w = eval3 (expand (FreeMonoid.toList w)) := by
  induction w using FreeMonoid.recOn with
  | one => simp [genHom, expand, eval3]
  | of_mul a ws ih =>
    rw [map_mul, ih]
    have hlist : FreeMonoid.toList (FreeMonoid.of a * ws) = a :: FreeMonoid.toList ws := rfl
    rw [hlist]
    match a with
    | ⟨0, _⟩ => simp [genHom, expand, eval3]
    | ⟨1, _⟩ => simp [genHom, expand, eval3]
    | ⟨2, _⟩ => simp [genHom, expand, eval3, mul_assoc]
    | ⟨3, _⟩ => simp [genHom, expand, eval3, mul_assoc]

private lemma fEmb_apply (r : RBase) :
    fEmb r = r.coeff.sum fun w q => ratToDDiv q * eval3 (expand (FreeMonoid.toList w)) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single r]
  rw [Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [fEmb, MonoidAlgebra.liftNCRingHom_single, genHom_eq_eval3]

private lemma ratToDDiv_mul_eval3 (q : ℚ) (v : List (Fin 3)) :
    ratToDDiv q * eval3 v = SkewLaurent.monom shiftField
      (algebraMap Poly KField (MvPolynomial.monomial (wordMonomAt 0 v) q))
      (v.length : ℤ) := by
  rw [eval3_eq_monom, ratToDDiv_apply, SkewLaurent.monom_mul_monom, zero_add, σPow_zero]
  have hq : algebraMap ℚ KField q = algebraMap Poly KField (MvPolynomial.C q) := by
    rw [IsScalarTower.algebraMap_apply ℚ Poly KField]; rfl
  rw [hq, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]

private lemma fEmb_coeff (r : RBase) (d : ℕ) :
    (fEmb r).coeff (d : ℤ) = algebraMap Poly KField
      (∑ w ∈ r.coeff.support,
        if (expand (FreeMonoid.toList w)).length = d
        then MvPolynomial.monomial (wordMonomAt 0 (expand (FreeMonoid.toList w))) (r.coeff w)
        else 0) := by
  rw [fEmb_apply]
  have hsum_coeff : ∀ (s : Finset (FreeMonoid (Fin 4))) (g : FreeMonoid (Fin 4) → DDiv),
      (∑ w ∈ s, g w).coeff (d : ℤ) = ∑ w ∈ s, (g w).coeff (d : ℤ) := by
    intro s g
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SkewLaurent.add_coeff, ih]
  rw [Finsupp.sum, hsum_coeff, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ratToDDiv_mul_eval3, SkewLaurent.monom_coeff]
  by_cases h : (expand (FreeMonoid.toList w)).length = d
  · simp [h]
  · have h' : (d : ℤ) ≠ ((expand (FreeMonoid.toList w)).length : ℤ) := by omega
    simp [h, h']

private lemma fEmb_mul_uD_coeff (r : RBase) (d : ℕ) :
    (fEmb r * uD).coeff (d : ℤ) = algebraMap Poly KField
      (∑ w ∈ r.coeff.support,
        if (expand (FreeMonoid.toList w) ++ [2]).length = d
        then MvPolynomial.monomial (wordMonomAt 0 (expand (FreeMonoid.toList w) ++ [2])) (r.coeff w)
        else 0) := by
  rw [fEmb_apply, Finsupp.sum, Finset.sum_mul]
  have hsum_coeff : ∀ (s : Finset (FreeMonoid (Fin 4))) (g : FreeMonoid (Fin 4) → DDiv),
      (∑ w ∈ s, g w).coeff (d : ℤ) = ∑ w ∈ s, (g w).coeff (d : ℤ) := by
    intro s g
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SkewLaurent.add_coeff, ih]
  rw [hsum_coeff, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hu : eval3 (expand (FreeMonoid.toList w)) * uD =
      eval3 (expand (FreeMonoid.toList w) ++ [2]) := by
    rw [eval3_append]; simp [eval3]
  rw [mul_assoc, hu, ratToDDiv_mul_eval3, SkewLaurent.monom_coeff]
  by_cases h : (expand (FreeMonoid.toList w) ++ [2]).length = d
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h, map_zero]

private lemma fEmb_injective : Function.Injective fEmb := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hne
  have hne_c : r.coeff ≠ 0 := fun h0 => hne (MonoidAlgebra.coeff_inj.mp h0)
  have hsupp : r.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne_c
  rcases hsupp with ⟨w₀, hw₀⟩
  let d : ℕ := (expand (FreeMonoid.toList w₀)).length
  have hcd : (fEmb r).coeff (d : ℤ) = 0 := by rw [hr]; rfl
  rw [fEmb_coeff] at hcd
  have hpoly : (∑ w ∈ r.coeff.support,
      if (expand (FreeMonoid.toList w)).length = d
      then MvPolynomial.monomial (wordMonomAt 0 (expand (FreeMonoid.toList w))) (r.coeff w)
      else 0) = 0 :=
    IsFractionRing.injective Poly KField (by simpa using hcd)
  have hcoeff := congrArg (MvPolynomial.coeff (wordMonomAt 0 (expand (FreeMonoid.toList w₀)))) hpoly
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single w₀] at hcoeff
  · simp only [d, ↓reduceIte, MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff
    exact (Finsupp.mem_support_iff.mp hw₀) hcoeff
  · intro w _ hww₀
    by_cases hlen : (expand (FreeMonoid.toList w)).length = d
    · simp only [hlen, ↓reduceIte, MvPolynomial.coeff_monomial]
      rw [if_neg]
      intro heq
      have hv := wordMonomAt_injective 0 _ _ hlen heq
      have hlist := expand_injective hv
      exact hww₀ (FreeMonoid.toList.injective hlist)
    · simp [hlen]
  · intro hnot; exact absurd hw₀ hnot

/-! ## Section 4: Conductor `I_u = R e₀ ⊕ R e₁` and `Nontrivial (TorOne fEmb M)` -/

private noncomputable def e₀ : RBase := MonoidAlgebra.single (FreeMonoid.of (0 : Fin 4)) 1
private noncomputable def e₁ : RBase := MonoidAlgebra.single (FreeMonoid.of (1 : Fin 4)) 1
private noncomputable def e₂ : RBase := MonoidAlgebra.single (FreeMonoid.of (2 : Fin 4)) 1
private noncomputable def e₃ : RBase := MonoidAlgebra.single (FreeMonoid.of (3 : Fin 4)) 1

private lemma fEmb_e₀ : fEmb e₀ = aD := by
  simp [fEmb, e₀, MonoidAlgebra.liftNCRingHom_single, genHom]

private lemma fEmb_e₁ : fEmb e₁ = bD := by
  simp [fEmb, e₁, MonoidAlgebra.liftNCRingHom_single, genHom]

private lemma fEmb_e₂ : fEmb e₂ = aD * uD := by
  simp [fEmb, e₂, MonoidAlgebra.liftNCRingHom_single, genHom]

private lemma fEmb_e₃ : fEmb e₃ = bD * uD := by
  simp [fEmb, e₃, MonoidAlgebra.liftNCRingHom_single, genHom]

/-- Uniqueness of decomposition `p * e₀ + q * e₁` in `RBase`. -/
private lemma right_indep_e0_e1 (p q : RBase) (h : p * e₀ + q * e₁ = 0) :
    p = 0 ∧ q = 0 := by
  classical
  have hmul : ∀ (s : RBase) (c : Fin 4) (w : FreeMonoid (Fin 4)),
      (s * MonoidAlgebra.single (FreeMonoid.of c) (1 : ℚ)).coeff (w * FreeMonoid.of c) = s.coeff w := by
    intro s c w
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single s, Finsupp.sum, Finset.sum_mul]
    rw [MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, Finset.sum_eq_single w]
    · simp [MonoidAlgebra.single_mul_single]
    · intro u _ huw
      rw [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, if_neg]
      intro heq
      have hlist := congrArg FreeMonoid.toList heq
      simp only [FreeMonoid.toList_mul] at hlist
      exact huw (FreeMonoid.toList.injective (List.append_cancel_right hlist))
    · intro hnot
      rw [Finsupp.notMem_support_iff.mp hnot]
      simp
  have hdisj : ∀ (s : RBase) (c₁ c₂ : Fin 4) (hc : c₁ ≠ c₂) (w : FreeMonoid (Fin 4)),
      (s * MonoidAlgebra.single (FreeMonoid.of c₁) (1 : ℚ)).coeff (w * FreeMonoid.of c₂) = 0 := by
    intro s c₁ c₂ hc w
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single s, Finsupp.sum, Finset.sum_mul]
    rw [MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro u _
    rw [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, if_neg]
    intro heq
    have hlist := congrArg FreeMonoid.toList heq
    simp only [FreeMonoid.toList_mul] at hlist
    have hlast := congrArg List.getLast? hlist
    simp [FreeMonoid.toList_of] at hlast
    exact hc hlast
  constructor
  · apply MonoidAlgebra.coeff_inj.mp
    ext w
    have hw := congrArg (fun x : RBase => x.coeff (w * FreeMonoid.of (0 : Fin 4))) h
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, e₀, e₁] at hw
    rw [hmul p 0 w, hdisj q 1 0 (by decide) w, add_zero] at hw
    exact hw
  · apply MonoidAlgebra.coeff_inj.mp
    ext w
    have hw := congrArg (fun x : RBase => x.coeff (w * FreeMonoid.of (1 : Fin 4))) h
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, e₀, e₁] at hw
    rw [hdisj p 0 1 (by decide) w, hmul q 1 w, zero_add] at hw
    exact hw

/-- If `fEmb r₁ + fEmb r₂ * uD = 0` in `DDiv`, then `r₂ ∈ R e₀ + R e₁`. -/
private lemma exists_decomp_of_rel (r₁ r₂ : RBase) (h : fEmb r₁ + fEmb r₂ * uD = 0) :
    ∃ p q : RBase, r₂ = p * e₀ + q * e₁ := by
  have heq : fEmb r₂ * uD = fEmb (-r₁) := by
    rw [map_neg]; exact eq_neg_of_add_eq_zero_right h
  have hword : ∀ w ∈ r₂.coeff.support,
      ∃ w₀ : List (Fin 4),
        FreeMonoid.toList w = w₀ ++ [0] ∨ FreeMonoid.toList w = w₀ ++ [1] := by
    intro w hw
    let d : ℕ := (expand (FreeMonoid.toList w) ++ [2]).length
    have hcd := congrArg (fun x : DDiv => x.coeff (d : ℤ)) heq
    rw [fEmb_mul_uD_coeff, fEmb_coeff] at hcd
    have hpoly := IsFractionRing.injective Poly KField hcd
    have hcoeff := congrArg
      (MvPolynomial.coeff (wordMonomAt 0 (expand (FreeMonoid.toList w) ++ [2]))) hpoly
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at hcoeff
    have hlhs : (∑ u ∈ r₂.coeff.support,
        MvPolynomial.coeff (wordMonomAt 0 (expand (FreeMonoid.toList w) ++ [2]))
          (if (expand (FreeMonoid.toList u) ++ [2]).length = d
           then MvPolynomial.monomial (wordMonomAt 0 (expand (FreeMonoid.toList u) ++ [2])) (r₂.coeff u)
           else 0)) = r₂.coeff w := by
      rw [Finset.sum_eq_single w]
      · simp [d]
      · intro u _ huw
        by_cases hlen : (expand (FreeMonoid.toList u) ++ [2]).length = d
        · simp only [hlen, ↓reduceIte, MvPolynomial.coeff_monomial]
          rw [if_neg]
          intro hmon
          have hv := wordMonomAt_injective 0 _ _ hlen hmon
          have hlist := expand_injective (List.append_cancel_right hv)
          exact huw (FreeMonoid.toList.injective hlist)
        · rw [if_neg hlen, MvPolynomial.coeff_zero]
      · intro hnot; exact absurd hw hnot
    rw [hlhs] at hcoeff
    have hne0 : r₂.coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
    have hex_w' : ∃ w' ∈ (-r₁).coeff.support,
        (expand (FreeMonoid.toList w')).length = d ∧
        wordMonomAt 0 (expand (FreeMonoid.toList w')) =
          wordMonomAt 0 (expand (FreeMonoid.toList w) ++ [2]) := by
      by_contra hall
      push_neg at hall
      apply hne0
      rw [hcoeff]
      apply Finset.sum_eq_zero
      intro w' hw'
      by_cases hlen : (expand (FreeMonoid.toList w')).length = d
      · simp only [hlen, ↓reduceIte, MvPolynomial.coeff_monomial]
        exact if_neg (hall w' hw' hlen)
      · simp [hlen]
    rcases hex_w' with ⟨w', _, hlen', hmon'⟩
    have hv := wordMonomAt_injective 0 _ _ hlen'.symm hmon'.symm
    rcases expand_append_two_eq (FreeMonoid.toList w) (FreeMonoid.toList w') hv with
      ⟨w₀, ⟨h0, _⟩ | ⟨h1, _⟩⟩
    · exact ⟨w₀, Or.inl h0⟩
    · exact ⟨w₀, Or.inr h1⟩
  classical
  let p : RBase := r₂.coeff.sum fun w q =>
    if h : ∃ w₀ : List (Fin 4), FreeMonoid.toList w = w₀ ++ [0]
    then MonoidAlgebra.single (FreeMonoid.ofList (Classical.choose h)) q
    else 0
  let q : RBase := r₂.coeff.sum fun w a =>
    if h : ∃ w₀ : List (Fin 4), FreeMonoid.toList w = w₀ ++ [1]
    then MonoidAlgebra.single (FreeMonoid.ofList (Classical.choose h)) a
    else 0
  refine ⟨p, q, ?_⟩
  have hr₂ : r₂ = r₂.coeff.sum fun w a => MonoidAlgebra.single w a :=
    (MonoidAlgebra.sum_coeff_single r₂).symm
  conv_lhs => rw [hr₂]
  simp only [p, q, Finsupp.sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw => ?_
  rcases hword w hw with ⟨w₀, h0 | h1⟩
  · have hex0 : ∃ u : List (Fin 4), FreeMonoid.toList w = u ++ [0] := ⟨w₀, h0⟩
    have hnot1 : ¬ ∃ u : List (Fin 4), FreeMonoid.toList w = u ++ [1] := by
      rintro ⟨u, hu⟩
      have hlast := congrArg List.getLast? (h0.symm.trans hu)
      simp at hlast
    rw [dif_pos hex0, dif_neg hnot1, zero_mul, add_zero]
    rw [e₀, MonoidAlgebra.single_mul_single, mul_one]
    congr 1
    apply FreeMonoid.toList.injective
    simpa [FreeMonoid.toList_mul, FreeMonoid.toList_of] using (Classical.choose_spec hex0)
  · have hex1 : ∃ u : List (Fin 4), FreeMonoid.toList w = u ++ [1] := ⟨w₀, h1⟩
    have hnot0 : ¬ ∃ u : List (Fin 4), FreeMonoid.toList w = u ++ [0] := by
      rintro ⟨u, hu⟩
      have hlast := congrArg List.getLast? (h1.symm.trans hu)
      simp at hlast
    rw [dif_neg hnot0, dif_pos hex1, zero_mul, zero_add]
    rw [e₁, MonoidAlgebra.single_mul_single, mul_one]
    congr 1
    apply FreeMonoid.toList.injective
    simpa [FreeMonoid.toList_mul, FreeMonoid.toList_of] using (Classical.choose_spec hex1)

private lemma finsuppMapAdd_single {α A : Type} [AddCommGroup A] (h : α → A) (p : α) :
    finsuppMapAdd h (Finsupp.single p 1) = h p := by
  simp [finsuppMapAdd, Finsupp.sum_single_index]

/-- Helper: pure tensor additivity and `R`-balancing identities in `BalancedTensor`. -/
private lemma pureTensor_add_right {R D M : Type} [Ring R] [DivisionRing D] (f : R →+* D)
    [AddCommGroup M] [Module R M] (d : D) (m₁ m₂ : M) :
    pureTensor f d (m₁ + m₂) = pureTensor f d m₁ + pureTensor f d m₂ := by
  rw [← sub_eq_zero, ← sub_sub]
  change QuotientAddGroup.mk (Finsupp.single (d, m₁ + m₂) 1) -
    QuotientAddGroup.mk (Finsupp.single (d, m₁) 1) -
    QuotientAddGroup.mk (Finsupp.single (d, m₂) 1) = 0
  rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inl (Or.inr ⟨d, m₁, m₂, rfl⟩))

private lemma pureTensor_smul {R D M : Type} [Ring R] [DivisionRing D] (f : R →+* D)
    [AddCommGroup M] [Module R M] (d : D) (r : R) (m : M) :
    pureTensor f (d * f r) m = pureTensor f d (r • m) := by
  rw [← sub_eq_zero]
  change QuotientAddGroup.mk (Finsupp.single (d * f r, m) 1) -
    QuotientAddGroup.mk (Finsupp.single (d, r • m) 1) = 0
  rw [← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inr ⟨d, r, m, rfl⟩)

private lemma mapBalancedTensor_pureTensor {R D M₁ M₂ : Type} [Ring R] [DivisionRing D]
    (f : R →+* D) [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (g : M₁ →ₗ[R] M₂) (d : D) (m : M₁) :
    mapBalancedTensor f g (pureTensor f d m) = pureTensor f d (g m) := by
  simp [mapBalancedTensor, pureTensor, finsuppMapAdd_single]

/-- Lift an `R`-linear map `ψ : M →ₗ[R] R` to an additive map `D ⊗_R M →+ D`
sending `d ⊗ m ↦ d * f (ψ m)`. -/
private noncomputable def evalBalancedTensor {R D M : Type} [Ring R] [DivisionRing D]
    (f : R →+* D) [AddCommGroup M] [Module R M] (ψ : M →ₗ[R] R) :
    BalancedTensor f M →+ D :=
  QuotientAddGroup.lift (tensorRelSubgroup f M)
    (finsuppMapAdd fun p : D × M => p.1 * f (ψ p.2))
    (by
      intro x hx
      rw [AddMonoidHom.mem_ker]
      refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
      · rintro y ((⟨d₁, d₂, m, rfl⟩ | ⟨d, m₁, m₂, rfl⟩) | ⟨d, r, m, rfl⟩)
        · simp [finsuppMapAdd_single, add_mul]
        · simp [finsuppMapAdd_single, map_add, mul_add]
        · simp [finsuppMapAdd_single, map_smul, smul_eq_mul, map_mul, mul_assoc]
      · exact map_zero _
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro a _ ha; rw [map_neg, ha, neg_zero])

private lemma evalBalancedTensor_pureTensor {R D M : Type} [Ring R] [DivisionRing D]
    (f : R →+* D) [AddCommGroup M] [Module R M] (ψ : M →ₗ[R] R) (d : D) (m : M) :
    evalBalancedTensor f ψ (pureTensor f d m) = d * f (ψ m) := by
  simp [evalBalancedTensor, pureTensor, finsuppMapAdd_single]

/-- Main construction proving `OMA.S_mo_475352.main`. -/
private lemma main_proof :
    ∃ (R D : Type) (_ : Ring R) (_ : DivisionRing D) (f : R →+* D),
      Function.Injective f ∧
      letI : Module R D := Module.compHom D f
      ∃ (M : Submodule R D), M.FG ∧ Nontrivial (TorOne f M) := by
  classical
  refine ⟨RBase, DDiv, inferInstance, inferInstance, fEmb, fEmb_injective, ?_⟩
  letI : Module RBase DDiv := Module.compHom DDiv fEmb
  let M : Submodule RBase DDiv := Submodule.span RBase {1, uD}
  have hM_fg : M.FG := ⟨{1, uD}, by simp [M]⟩
  refine ⟨M, hM_fg, ?_⟩
  have h1_mem : (1 : DDiv) ∈ M := Submodule.subset_span (by simp)
  have hu_mem : uD ∈ M := Submodule.subset_span (by simp)
  let m₁ : M := ⟨1, h1_mem⟩
  let m₂ : M := ⟨uD, hu_mem⟩
  have hm_ne : m₁ ≠ m₂ := by
    intro h
    have h0 := congrArg (fun x : M => (x : DDiv).coeff 0) h
    simp [m₁, m₂, uD] at h0
  -- Choose coordinates `α, β : M → RBase` with `(m : DDiv) = fEmb (α m) + fEmb (β m) * uD`,
  -- normalized on the two generators `m₁, m₂`.
  have hmem_span : ∀ m : M, ∃ r₁ r₂ : RBase, (m : DDiv) = fEmb r₁ + fEmb r₂ * uD := by
    intro m
    have hm : (m : DDiv) ∈ Submodule.span RBase ({1, uD} : Set DDiv) := m.2
    rw [Submodule.mem_span_pair] at hm
    rcases hm with ⟨r₁, r₂, h⟩
    refine ⟨r₁, r₂, ?_⟩
    change fEmb r₁ * 1 + fEmb r₂ * uD = (m : DDiv) at h
    simpa [mul_one] using h.symm
  let α : M → RBase := fun m =>
    if m = m₁ then 1 else if m = m₂ then 0 else Classical.choose (hmem_span m)
  let β : M → RBase := fun m =>
    if m = m₁ then 0 else if m = m₂ then 1 else Classical.choose (Classical.choose_spec (hmem_span m))
  have hαβ : ∀ m : M, (m : DDiv) = fEmb (α m) + fEmb (β m) * uD := by
    intro m
    by_cases h1 : m = m₁
    · subst h1; simp [α, β, m₁]
    · by_cases h2 : m = m₂
      · subst h2; simp [α, β, h1, m₂]
      · simp only [α, β, if_neg h1, if_neg h2]
        exact Classical.choose_spec (Classical.choose_spec (hmem_span m))
  have hα1 : α m₁ = 1 := if_pos rfl
  have hβ1 : β m₁ = 0 := if_pos rfl
  have hα2 : α m₂ = 0 := by simp [α, hm_ne.symm]
  have hβ2 : β m₂ = 1 := by simp [β, hm_ne.symm]
  let ρ₁ : (M →₀ RBase) →ₗ[RBase] RBase := Finsupp.linearCombination RBase α
  let ρ₂ : (M →₀ RBase) →ₗ[RBase] RBase := Finsupp.linearCombination RBase β
  have hρ_compat : ∀ s : M →₀ RBase,
      (canonicalSurj (R := RBase) M s : DDiv) = fEmb (ρ₁ s) + fEmb (ρ₂ s) * uD := by
    intro s
    induction s using Finsupp.induction_linear with
    | zero => simp [canonicalSurj, ρ₁, ρ₂]
    | add s₁ s₂ ih₁ ih₂ =>
      simp only [map_add, Submodule.coe_add, ih₁, ih₂, add_mul]
      abel
    | single m r =>
      simp only [canonicalSurj, ρ₁, ρ₂, Finsupp.linearCombination_single, id_eq,
        Submodule.coe_smul_of_tower, smul_eq_mul, map_mul]
      change fEmb r * (m : DDiv) = fEmb r * fEmb (α m) + fEmb r * fEmb (β m) * uD
      rw [hαβ m, mul_add, mul_assoc]
  -- Every element `k ∈ canonicalKer M` satisfies `ρ₂ k = p * e₀ + q * e₁` for unique `p, q`.
  have hker_decomp : ∀ k : canonicalKer (R := RBase) M,
      ∃ p q : RBase, ρ₂ k.val = p * e₀ + q * e₁ := by
    intro k
    have hk0 : (canonicalSurj (R := RBase) M k.val : DDiv) = 0 := by
      have := LinearMap.mem_ker.mp k.2
      rw [this]; rfl
    rw [hρ_compat k.val] at hk0
    exact exists_decomp_of_rel (ρ₁ k.val) (ρ₂ k.val) hk0
  -- Define the `RBase`-linear first-coordinate projection `ψ : canonicalKer M →ₗ[RBase] RBase`.
  let ψFun : canonicalKer (R := RBase) M → RBase := fun k => Classical.choose (hker_decomp k)
  let ψQ : canonicalKer (R := RBase) M → RBase := fun k =>
    Classical.choose (Classical.choose_spec (hker_decomp k))
  have hψ_spec : ∀ k : canonicalKer (R := RBase) M, ρ₂ k.val = ψFun k * e₀ + ψQ k * e₁ :=
    fun k => Classical.choose_spec (Classical.choose_spec (hker_decomp k))
  have hψ_unique : ∀ (k : canonicalKer (R := RBase) M) (p q : RBase),
      ρ₂ k.val = p * e₀ + q * e₁ → ψFun k = p := by
    intro k p q hpq
    have hdiff : (ψFun k - p) * e₀ + (ψQ k - q) * e₁ = 0 := by
      have h1 := hψ_spec k
      rw [hpq] at h1
      calc (ψFun k - p) * e₀ + (ψQ k - q) * e₁
          = (ψFun k * e₀ + ψQ k * e₁) - (p * e₀ + q * e₁) := by
            simp only [sub_mul]; abel
        _ = 0 := sub_eq_zero.mpr h1.symm
    exact sub_eq_zero.mp (right_indep_e0_e1 _ _ hdiff).1
  let ψ : canonicalKer (R := RBase) M →ₗ[RBase] RBase :=
    { toFun := ψFun
      map_add' := fun k₁ k₂ => by
        apply hψ_unique (k₁ + k₂) (ψFun k₁ + ψFun k₂) (ψQ k₁ + ψQ k₂)
        change ρ₂ (k₁.val + k₂.val) = _
        rw [map_add, hψ_spec k₁, hψ_spec k₂]
        simp only [add_mul]; abel
      map_smul' := fun r k => by
        simp only [RingHom.id_apply, smul_eq_mul]
        apply hψ_unique (r • k) (r * ψFun k) (r * ψQ k)
        change ρ₂ (r • k.val) = _
        rw [map_smul, smul_eq_mul, hψ_spec k, mul_add, mul_assoc, mul_assoc] }
  -- Construct the two syzygies `k₀, k₁ ∈ canonicalKer M`.
  let k₀Val : M →₀ RBase := Finsupp.single m₁ (-e₂) + Finsupp.single m₂ e₀
  have hk₀_mem : k₀Val ∈ canonicalKer (R := RBase) M := by
    rw [canonicalKer, LinearMap.mem_ker]
    apply Subtype.ext
    rw [hρ_compat k₀Val]
    simp only [k₀Val, ρ₁, ρ₂, map_add, Finsupp.linearCombination_single, smul_eq_mul,
      hα1, hβ1, hα2, hβ2, mul_one, mul_zero, add_zero, zero_add, map_neg, fEmb_e₂, fEmb_e₀,
      neg_add_cancel]
    rfl
  let k₁Val : M →₀ RBase := Finsupp.single m₁ (-e₃) + Finsupp.single m₂ e₁
  have hk₁_mem : k₁Val ∈ canonicalKer (R := RBase) M := by
    rw [canonicalKer, LinearMap.mem_ker]
    apply Subtype.ext
    rw [hρ_compat k₁Val]
    simp only [k₁Val, ρ₁, ρ₂, map_add, Finsupp.linearCombination_single, smul_eq_mul,
      hα1, hβ1, hα2, hβ2, mul_one, mul_zero, add_zero, zero_add, map_neg, fEmb_e₃, fEmb_e₁,
      neg_add_cancel]
    rfl
  let k₀ : canonicalKer (R := RBase) M := ⟨k₀Val, hk₀_mem⟩
  let k₁ : canonicalKer (R := RBase) M := ⟨k₁Val, hk₁_mem⟩
  have hψ_k₀ : ψ k₀ = 1 := by
    apply hψ_unique k₀ 1 0
    simp [k₀, k₀Val, ρ₂, hβ1, hβ2]
  have hψ_k₁ : ψ k₁ = 0 := by
    apply hψ_unique k₁ 0 1
    simp [k₁, k₁Val, ρ₂, hβ1, hβ2]
  -- Define `z = aD⁻¹ ⊗ k₀ - bD⁻¹ ⊗ k₁ ∈ TorOne fEmb M`.
  let z : BalancedTensor fEmb (canonicalKer (R := RBase) M) :=
    pureTensor fEmb aD⁻¹ k₀ - pureTensor fEmb bD⁻¹ k₁
  have hz_mem : z ∈ TorOne fEmb M := by
    rw [TorOne, AddMonoidHom.mem_ker, map_sub, mapBalancedTensor_pureTensor,
      mapBalancedTensor_pureTensor]
    change pureTensor fEmb aD⁻¹ (Finsupp.single m₁ (-e₂) + Finsupp.single m₂ e₀) -
      pureTensor fEmb bD⁻¹ (Finsupp.single m₁ (-e₃) + Finsupp.single m₂ e₁) = 0
    rw [pureTensor_add_right, pureTensor_add_right]
    have hs1 : Finsupp.single m₁ (-e₂) = (-e₂) • Finsupp.single m₁ (1 : RBase) := by
      simp [Finsupp.smul_single]
    have hs2 : Finsupp.single m₂ e₀ = e₀ • Finsupp.single m₂ (1 : RBase) := by
      simp [Finsupp.smul_single]
    have hs3 : Finsupp.single m₁ (-e₃) = (-e₃) • Finsupp.single m₁ (1 : RBase) := by
      simp [Finsupp.smul_single]
    have hs4 : Finsupp.single m₂ e₁ = e₁ • Finsupp.single m₂ (1 : RBase) := by
      simp [Finsupp.smul_single]
    rw [hs1, hs2, hs3, hs4, ← pureTensor_smul, ← pureTensor_smul, ← pureTensor_smul,
      ← pureTensor_smul]
    simp only [map_neg, fEmb_e₂, fEmb_e₀, fEmb_e₃, fEmb_e₁, mul_neg, ← mul_assoc,
      inv_mul_cancel₀ aD_ne_zero, inv_mul_cancel₀ bD_ne_zero, one_mul, sub_self]
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hΦ := congrArg (evalBalancedTensor fEmb ψ) hz0
    rw [map_zero, map_sub, evalBalancedTensor_pureTensor, evalBalancedTensor_pureTensor,
      hψ_k₀, hψ_k₁, map_one, map_zero, mul_one, mul_zero, sub_zero] at hΦ
    exact inv_ne_zero aD_ne_zero hΦ
  exact ⟨⟨⟨z, hz_mem⟩, 0, fun h => hz_ne (congrArg Subtype.val h)⟩⟩

end OMA.P_mo_475352

theorem OMA.solution : type_of% @OMA.S_mo_475352.main :=
  OMA.P_mo_475352.main_proof
