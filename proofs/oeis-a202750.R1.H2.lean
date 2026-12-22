import OMAReductions.R_oeis_a202750_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from the three merged child proofs.

-- Reduction oeis-a202750.R1.H2.R1 of step oeis-a202750.R1.H2 (rows x = -64, 4, 36 of A202750)
-- Credit: @MK-Henry
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step is the conjunction of the local statements of three rows at the primes not dividing x. The rows need
-- different certificates (different pole curves on G = 0 for each x), so they are proved independently:
-- H1 is the row x = -64, H2 the row x = 4, H3 the row x = 36, each stated exactly as in the step.

namespace OMA.R_oeis_a202750_R1_H2_R1

open OMA.S_oeis_a202750

/-- Row x = -64 at the primes not dividing x. -/
def H1 : Prop :=
  ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ -64 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((8 * k + 7 : ℕ) : ℤ) * row (-64) k

/-- Row x = 4 at the primes not dividing x. -/
def H2 : Prop :=
  ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 4 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((24 * k + 17 : ℕ) : ℤ) * row 4 k

/-- Row x = 36 at the primes not dividing x. -/
def H3 : Prop :=
  ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 36 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((8 * k + 7 : ℕ) : ℤ) * row 36 k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a202750_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a202750_R1.H2
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a202750_R1_H2_R1


-- Step oeis-a202750.R1.H2.R1.H1. Credit: @MK-Henry

/-! Rows x = xm64 of step R1.H2.R1.H1 at the primes not dividing x.

Method (localised Laurent certificate, no power series, no number field), for each row (x, A, B):
* L = (1+a)(1+b)(1+c)(1 + x/(abc)), G = L - 1, H = (B - A) G - A. Then S_k(x) = CT(L^k), and
  T(n) = Σ_k (A k + B) S_k = Σ_J C(n, J) (J A (c_(J-1) + c_(J-2)) + CT(G^(J-2) H)), c_j = CT(G^j), so
  p^r | n follows from p^s | CT(G^(J-2) H) for all J with p^s | J (term_dvd).
* A pole factor h (product of Galois orbits of curves on G = 0) and Laurent polynomials R_1, R_2, R_3 satisfy
  D H h^2 = Σ_i (G h θ_i R_i - R_i θ_i (G h)), θ_i = x_i d/dx_i. The identity is checked by the kernel through a
  Kronecker substitution (one integer identity, plus support and coefficient bounds that make it injective).
* Over ZMod (p^s), p not dividing D and the corner coefficient c of h, the truncated inverse of h at the corner
  gives CT(G^m H) = (m + 2) X; error terms have negative weight. Every prime of D c divides x.
-/

-- ===== ACore =====
/-! Laurent polynomials in three variables over a commutative ring, Euler operators, support bounds,
the l1 norm, list data and the Kronecker evaluation. -/

namespace A202750
open AddMonoidAlgebra

abbrev V := ℤ × ℤ × ℤ
abbrev L (R : Type*) [CommRing R] := AddMonoidAlgebra R V

section Basic
variable {R : Type*} [CommRing R]

lemma ext' {f g : L R} (h : ∀ m, f.coeff m = g.coeff m) : f = g :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

lemma coeff_sgl (m n : V) (r : R) : (single m r : L R).coeff n = if m = n then r else 0 := by
  rw [coeff_single, Finsupp.single_apply]

/-- The Euler operator `θ_φ`: multiply the coefficient of `m` by `φ m`. -/
noncomputable def th (φ : V →+ ℤ) : L R →+ L R where
  toFun f := ofCoeff (Finsupp.ofSupportFinite (fun m => (φ m : R) * f.coeff m)
    (f.coeff.finite_support.subset (fun m hm => by
      simp only [Function.mem_support] at hm ⊢
      exact right_ne_zero_of_mul hm)))
  map_zero' := by
    apply ext'; intro m
    simp [Finsupp.ofSupportFinite_coe]
  map_add' f g := by
    apply ext'; intro m
    simp [Finsupp.ofSupportFinite_coe, coeff_add, mul_add]

lemma th_coeff (φ : V →+ ℤ) (f : L R) (m : V) : (th φ f).coeff m = (φ m : R) * f.coeff m := by
  simp [th, Finsupp.ofSupportFinite_coe]

lemma th_single (φ : V →+ ℤ) (m : V) (r : R) : th φ (single m r : L R) = single m ((φ m : R) * r) := by
  apply ext'; intro n
  rw [th_coeff, coeff_sgl, coeff_sgl]
  split_ifs with h
  · rw [h]
  · simp

lemma th_mul (φ : V →+ ℤ) (f g : L R) : th φ (f * g) = th φ f * g + f * th φ g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f1 f2 h1 h2 => rw [add_mul, map_add, h1, h2, map_add]; ring
  | single a r =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g1 g2 h1 h2 => rw [mul_add, map_add, h1, h2, map_add]; ring
    | single b s =>
      rw [single_mul_single, th_single, th_single, th_single, single_mul_single, single_mul_single,
        ← single_add, map_add]
      congr 1
      push_cast
      ring

lemma th_pow (φ : V →+ ℤ) (f : L R) (k : ℕ) : th φ (f ^ (k+1)) = ((k+1 : ℕ) : L R) * f ^ k * th φ f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, th_mul, ih]
    push_cast
    ring

lemma th_ct (φ : V →+ ℤ) (f : L R) : (th φ f).coeff 0 = 0 := by
  rw [th_coeff, map_zero]; simp

lemma th_smul_int (φ : V →+ ℤ) (c : R) (f : L R) : th φ (single 0 c * f) = single 0 c * th φ f := by
  rw [th_mul, th_single, map_zero]; simp

end Basic

/-! Support bounds for linear forms -/

section WtB
variable {R : Type*} [CommRing R]

/-- Every monomial `m` of `f` has `φ m ≤ A`. -/
def WtB (φ : V →+ ℤ) (A : ℤ) (f : L R) : Prop := ∀ m ∈ f.coeff.support, φ m ≤ A

variable {φ : V →+ ℤ}

lemma WtB.mono {A B : ℤ} {f : L R} (h : WtB φ A f) (hAB : A ≤ B) : WtB φ B f :=
  fun m hm => (h m hm).trans hAB

lemma WtB.add {A : ℤ} {f g : L R} (hf : WtB φ A f) (hg : WtB φ A g) : WtB φ A (f + g) := by
  intro m hm
  rw [coeff_add] at hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
  · exact hf m h
  · exact hg m h

lemma WtB.neg {A : ℤ} {f : L R} (hf : WtB φ A f) : WtB φ A (-f) := by
  intro m hm
  rw [coeff_neg, Finsupp.support_neg] at hm
  exact hf m hm

lemma WtB.sub {A : ℤ} {f g : L R} (hf : WtB φ A f) (hg : WtB φ A g) : WtB φ A (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma WtB.zero (A : ℤ) : WtB φ A (0 : L R) := by
  intro m hm; simp at hm

lemma WtB.mul {A B : ℤ} {f g : L R} (hf : WtB φ A f) (hg : WtB φ B g) : WtB φ (A + B) (f * g) := by
  classical
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hm)
  rw [map_add]
  exact add_le_add (hf a ha) (hg b hb)

lemma WtB.single {A : ℤ} (m : V) (r : R) (h : φ m ≤ A) : WtB φ A (single m r : L R) := by
  intro n hn
  rw [coeff_single] at hn
  have := Finsupp.support_single_subset hn
  rw [Finset.mem_singleton] at this
  rw [this]; exact h

lemma WtB.one : WtB φ 0 (1 : L R) := by
  rw [one_def]; exact WtB.single _ _ (by simp)

lemma WtB.pow {A : ℤ} {f : L R} (hf : WtB φ A f) (k : ℕ) : WtB φ (k * A) (f ^ k) := by
  induction k with
  | zero => simpa using (WtB.one (φ := φ) (R := R))
  | succ k ih =>
    rw [pow_succ]
    have := ih.mul hf
    convert this using 1
    push_cast; ring

lemma WtB.th {A : ℤ} {f : L R} (hf : WtB φ A f) (ψ : V →+ ℤ) : WtB φ A (th ψ f) := by
  intro m hm
  apply hf m
  rw [Finsupp.mem_support_iff] at hm ⊢
  rw [th_coeff] at hm
  exact right_ne_zero_of_mul hm

lemma WtB.sum {A : ℤ} (s : Finset ℕ) (f : ℕ → L R) (h : ∀ i ∈ s, WtB φ A (f i)) :
    WtB φ A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WtB.zero (φ := φ) (R := R) A
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma WtB.map {S : Type*} [CommRing S] (F : R →+* S) {A : ℤ} {f : L R} (hf : WtB φ A f) :
    WtB φ A (mapRingHom V F f) := by
  intro m hm
  apply hf m
  rw [Finsupp.mem_support_iff] at hm ⊢
  rw [coeff_mapRingHom] at hm
  intro h0; apply hm; rw [h0, map_zero]

lemma ct_eq_zero {A : ℤ} {f : L R} (hf : WtB φ A f) (hA : A < 0) : f.coeff 0 = 0 := by
  by_contra h
  have := hf 0 (Finsupp.mem_support_iff.mpr h)
  rw [map_zero] at this
  omega

end WtB

/-! List data -/

section Lists
variable {R : Type*} [CommRing R]

/-- A Laurent polynomial from a list of (exponent, coefficient). -/
noncomputable def toL (l : List (V × ℤ)) : L R := (l.map (fun t => single t.1 (t.2 : R))).sum

lemma toL_nil : (toL [] : L R) = 0 := rfl

lemma toL_cons (t : V × ℤ) (l : List (V × ℤ)) :
    (toL (t :: l) : L R) = single t.1 (t.2 : R) + toL l := by
  simp [toL]

lemma map_toL {S : Type*} [CommRing S] (F : R →+* S) (l : List (V × ℤ)) :
    mapRingHom V F (toL l) = toL l := by
  induction l with
  | nil => simp [toL_nil]
  | cons t l ih => rw [toL_cons, toL_cons, map_add, ih, mapRingHom_single, map_intCast]

lemma toL_append (l1 l2 : List (V × ℤ)) : (toL (l1 ++ l2) : L R) = toL l1 + toL l2 := by
  simp [toL]

/-- Product of lists (no merging of equal exponents; computable). -/
def lmul (l1 l2 : List (V × ℤ)) : List (V × ℤ) :=
  l1.flatMap (fun a => l2.map (fun b => (a.1 + b.1, a.2 * b.2)))

lemma toL_map_single (a : V × ℤ) (l2 : List (V × ℤ)) :
    (toL (l2.map (fun b => (a.1 + b.1, a.2 * b.2))) : L R) = single a.1 (a.2 : R) * toL l2 := by
  induction l2 with
  | nil => simp [toL_nil]
  | cons b l ih =>
    rw [List.map_cons, toL_cons, ih, toL_cons, mul_add, single_mul_single]
    simp

lemma toL_lmul (l1 l2 : List (V × ℤ)) : (toL (lmul l1 l2) : L R) = toL l1 * toL l2 := by
  induction l1 with
  | nil => simp [lmul, toL_nil]
  | cons a l ih =>
    rw [lmul, List.flatMap_cons, toL_append, toL_map_single, ← lmul, ih, toL_cons, add_mul]

/-- Euler operator on lists (computable). -/
def thl (f : V → ℤ) (l : List (V × ℤ)) : List (V × ℤ) := l.map (fun t => (t.1, f t.1 * t.2))

lemma th_toL (φ : V →+ ℤ) (l : List (V × ℤ)) : th φ (toL l : L R) = toL (thl φ l) := by
  induction l with
  | nil => simp [toL_nil, thl]
  | cons t l ih =>
    rw [toL_cons, map_add, ih, th_single]
    simp [thl, toL_cons]

/-- Componentwise box check of the exponents of a list. -/
def inBox (a : V) (b : V) (l : List (V × ℤ)) : Bool :=
  l.all (fun t => decide (a.1 ≤ t.1.1 ∧ t.1.1 ≤ b.1 ∧ a.2.1 ≤ t.1.2.1 ∧ t.1.2.1 ≤ b.2.1 ∧
    a.2.2 ≤ t.1.2.2 ∧ t.1.2.2 ≤ b.2.2))

/-- Every monomial lies in the box `[a, b]`. -/
def Box (a b : V) (f : L R) : Prop := ∀ m ∈ f.coeff.support,
  a.1 ≤ m.1 ∧ m.1 ≤ b.1 ∧ a.2.1 ≤ m.2.1 ∧ m.2.1 ≤ b.2.1 ∧ a.2.2 ≤ m.2.2 ∧ m.2.2 ≤ b.2.2

lemma Box.mono {a b a' b' : V} {f : L R} (h : Box a b f) (h1 : a'.1 ≤ a.1) (h2 : b.1 ≤ b'.1)
    (h3 : a'.2.1 ≤ a.2.1) (h4 : b.2.1 ≤ b'.2.1) (h5 : a'.2.2 ≤ a.2.2) (h6 : b.2.2 ≤ b'.2.2) :
    Box a' b' f := by
  intro m hm
  have := h m hm
  omega

lemma Box.add {a b : V} {f g : L R} (hf : Box a b f) (hg : Box a b g) : Box a b (f + g) := by
  intro m hm
  rw [coeff_add] at hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
  · exact hf m h
  · exact hg m h

lemma Box.neg {a b : V} {f : L R} (hf : Box a b f) : Box a b (-f) := by
  intro m hm
  rw [coeff_neg, Finsupp.support_neg] at hm
  exact hf m hm

lemma Box.sub {a b : V} {f g : L R} (hf : Box a b f) (hg : Box a b g) : Box a b (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Box.mul {a b a' b' : V} {f g : L R} (hf : Box a b f) (hg : Box a' b' g) :
    Box (a + a') (b + b') (f * g) := by
  classical
  intro m hm
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hm)
  have h1 := hf u hu
  have h2 := hg v hv
  simp only [Prod.fst_add, Prod.snd_add]
  omega

lemma Box.single {a b : V} (m : V) (r : R) (h : a.1 ≤ m.1 ∧ m.1 ≤ b.1 ∧ a.2.1 ≤ m.2.1 ∧ m.2.1 ≤ b.2.1 ∧
    a.2.2 ≤ m.2.2 ∧ m.2.2 ≤ b.2.2) : Box a b (single m r : L R) := by
  intro n hn
  rw [coeff_single] at hn
  have := Finsupp.support_single_subset hn
  rw [Finset.mem_singleton] at this
  rw [this]; exact h

lemma Box.toL {a b : V} (l : List (V × ℤ)) (h : inBox a b l = true) : Box a b (toL l : L R) := by
  induction l with
  | nil => intro m hm; simp [toL_nil] at hm
  | cons t l ih =>
    simp only [inBox, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toL_cons]
    apply Box.add _ (ih h.2)
    intro m hm
    rw [coeff_single] at hm
    have := Finsupp.support_single_subset hm
    rw [Finset.mem_singleton] at this
    rw [this]; exact h.1

end Lists

/-! The l1 norm over ℤ -/

section Norm

noncomputable def l1 (f : L ℤ) : ℤ := f.coeff.sum (fun _ a => |a|)

lemma l1_nonneg (f : L ℤ) : 0 ≤ l1 f := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma abs_coeff_le (f : L ℤ) (m : V) : |f.coeff m| ≤ l1 f := by
  by_cases h : m ∈ f.coeff.support
  · exact Finset.single_le_sum (f := fun m => |f.coeff m|) (fun _ _ => abs_nonneg _) h
  · rw [Finsupp.notMem_support_iff.mp h, abs_zero]; exact l1_nonneg f

lemma l1_add (f g : L ℤ) : l1 (f + g) ≤ l1 f + l1 g := by
  classical
  unfold l1
  rw [coeff_add, Finsupp.sum_of_support_subset (f.coeff + g.coeff) Finsupp.support_add _ (by simp),
    Finsupp.sum_of_support_subset f.coeff Finset.subset_union_left _ (by simp),
    Finsupp.sum_of_support_subset g.coeff Finset.subset_union_right _ (by simp),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun m _ => by simpa using abs_add_le (f.coeff m) (g.coeff m))

lemma l1_neg (f : L ℤ) : l1 (-f) = l1 f := by
  unfold l1
  rw [coeff_neg, Finsupp.sum, Finsupp.support_neg]
  simp [Finsupp.sum]

lemma l1_sub (f g : L ℤ) : l1 (f - g) ≤ l1 f + l1 g := by
  rw [sub_eq_add_neg]; exact (l1_add f (-g)).trans (by rw [l1_neg])

lemma l1_single (m : V) (c : ℤ) : l1 (single m c) = |c| := by
  unfold l1
  rw [coeff_single, Finsupp.sum_single_index (by simp)]

lemma l1_zero : l1 (0 : L ℤ) = 0 := by simp [l1]

lemma l1_fsum {ι : Type*} (s : Finset ι) (f : ι → L ℤ) : l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_add _ _).trans (add_le_add le_rfl ih)

lemma l1_mul (f g : L ℤ) : l1 (f * g) ≤ l1 f * l1 g := by
  calc l1 (f * g) = l1 (∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support,
        single (a + b) (f.coeff a * g.coeff b)) := by rw [mul_def]; rfl
    _ ≤ ∑ a ∈ f.coeff.support, l1 (∑ b ∈ g.coeff.support, single (a + b) (f.coeff a * g.coeff b)) :=
        l1_fsum _ _
    _ ≤ ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support, l1 (single (a + b) (f.coeff a * g.coeff b)) :=
        Finset.sum_le_sum (fun a _ => l1_fsum _ _)
    _ = ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support, |f.coeff a| * |g.coeff b| := by
        simp only [l1_single, abs_mul]
    _ = l1 f * l1 g := by rw [l1, l1, Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum]

/-- Sum of absolute values of a list. -/
def labs (l : List (V × ℤ)) : ℤ := l.foldr (fun t acc => |t.2| + acc) 0

lemma l1_toL (l : List (V × ℤ)) : l1 (toL l) ≤ labs l := by
  induction l with
  | nil => simp [toL_nil, l1_zero, labs]
  | cons t l ih =>
    rw [toL_cons]
    refine (l1_add _ _).trans ?_
    rw [l1_single]
    simp only [labs, List.foldr_cons] at ih ⊢
    simp only [Int.cast_id]
    linarith

end Norm

/-! Kronecker evaluation -/

section Kron

/-- Exponent of `T` for the monomial `m` (computable). -/
def kexp (d1 d2 : ℤ) (m : V) : ℤ := m.1 + d1 * m.2.1 + d1 * d2 * m.2.2

def kexpHom (d1 d2 : ℤ) : V →+ ℤ where
  toFun := kexp d1 d2
  map_zero' := by simp [kexp]
  map_add' a b := by simp only [kexp, Prod.fst_add, Prod.snd_add]; ring

/-- The monoid hom `m ↦ T^(kexp m)` into `ℚ`. -/
noncomputable def kmon (T : ℚ) (hT : T ≠ 0) (d1 d2 : ℤ) : Multiplicative V →* ℚ where
  toFun m := T ^ (kexp d1 d2 (Multiplicative.toAdd m))
  map_one' := by
    show T ^ kexp d1 d2 (Multiplicative.toAdd 1) = 1
    simp [kexp]
  map_mul' a b := by
    show T ^ kexp d1 d2 (Multiplicative.toAdd (a * b)) =
      T ^ kexp d1 d2 (Multiplicative.toAdd a) * T ^ kexp d1 d2 (Multiplicative.toAdd b)
    rw [toAdd_mul, ← zpow_add₀ hT]
    congr 1
    exact (kexpHom d1 d2).map_add _ _

noncomputable def ev (T : ℚ) (hT : T ≠ 0) (d1 d2 : ℤ) : L ℤ →+* ℚ :=
  (AddMonoidAlgebra.lift ℤ ℚ V (kmon T hT d1 d2)).toRingHom

lemma ev_single (T : ℚ) (hT : T ≠ 0) (d1 d2 : ℤ) (m : V) (c : ℤ) :
    ev T hT d1 d2 (single m c) = c * T ^ (kexp d1 d2 m) := by
  simp [ev, kmon]

/-- Integer value of a list: `Σ c · T^(kexp m + S)` (all exponents nonnegative). -/
def kv (T : ℕ) (d1 d2 S : ℤ) (l : List (V × ℤ)) : ℤ :=
  l.foldr (fun t acc => t.2 * ((T ^ (kexp d1 d2 t.1 + S).toNat : ℕ) : ℤ) + acc) 0

def kpos (d1 d2 S : ℤ) (l : List (V × ℤ)) : Bool := l.all (fun t => decide (0 ≤ kexp d1 d2 t.1 + S))

lemma ev_toL (T : ℕ) (hT : (T : ℚ) ≠ 0) (d1 d2 S : ℤ) (l : List (V × ℤ)) (h : kpos d1 d2 S l = true) :
    ev T hT d1 d2 (toL l) * (T : ℚ) ^ S = kv T d1 d2 S l := by
  induction l with
  | nil => simp [toL_nil, kv]
  | cons t l ih =>
    simp only [kpos, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toL_cons, map_add, add_mul, ih h.2, ev_single]
    simp only [kv, List.foldr_cons]
    push_cast
    rw [mul_assoc, ← zpow_add₀ hT, ← zpow_natCast, Int.toNat_of_nonneg h.1]

/-- A Laurent polynomial over `ℤ` with small coefficients and `kexp` injective on its support
vanishes if its Kronecker value does. -/
theorem eq_zero_of_ev (T : ℕ) (hT : (T : ℚ) ≠ 0) (d1 d2 : ℤ) (P : L ℤ)
    (hinj : ∀ a ∈ P.coeff.support, ∀ b ∈ P.coeff.support, kexp d1 d2 a = kexp d1 d2 b → a = b)
    (hbd : ∀ m, |P.coeff m| < T) (h : ev T hT d1 d2 P = 0) : P = 0 := by
  classical
  by_contra hP
  have hne : P.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0; exact hP (AddMonoidAlgebra.ext h0)
  obtain ⟨m0, hm0, hmin⟩ := P.coeff.support.exists_min_image (kexp d1 d2) hne
  set e0 := kexp d1 d2 m0
  -- integer version of `T^(-e0) · ev P`
  set N : ℤ := ∑ m ∈ P.coeff.support, P.coeff m * ((T ^ (kexp d1 d2 m - e0).toNat : ℕ) : ℤ) with hN
  have hev : ev T hT d1 d2 P = ∑ m ∈ P.coeff.support, (P.coeff m : ℚ) * (T : ℚ) ^ (kexp d1 d2 m) := by
    rw [show ev T hT d1 d2 P = (AddMonoidAlgebra.lift ℤ ℚ V (kmon T hT d1 d2)) P from rfl,
      AddMonoidAlgebra.lift_apply]
    unfold Finsupp.sum
    apply Finset.sum_congr rfl
    intro m _
    dsimp only
    rw [zsmul_eq_mul]
    rfl
  have hNq : (N : ℚ) * (T : ℚ) ^ e0 = 0 := by
    rw [← h, hev, hN]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by linarith [hmin m hm]), ← zpow_add₀ hT]
    congr 2; ring
  have hN0 : N = 0 := by
    have := (mul_eq_zero.mp hNq).resolve_right (zpow_ne_zero _ hT)
    exact_mod_cast this
  -- the lowest digit
  have hsplit : N = P.coeff m0 + ∑ m ∈ P.coeff.support.erase m0,
      P.coeff m * ((T ^ (kexp d1 d2 m - e0).toNat : ℕ) : ℤ) := by
    rw [hN, ← Finset.add_sum_erase _ _ hm0]
    simp [e0]
  have hdvd : (T : ℤ) ∣ ∑ m ∈ P.coeff.support.erase m0,
      P.coeff m * ((T ^ (kexp d1 d2 m - e0).toNat : ℕ) : ℤ) := by
    apply Finset.dvd_sum
    intro m hm
    have hm' := Finset.mem_of_mem_erase hm
    have hne' : m ≠ m0 := Finset.ne_of_mem_erase hm
    have hlt : e0 < kexp d1 d2 m := by
      rcases (hmin m hm').lt_or_eq with h1 | h1
      · exact h1
      · exact absurd (hinj m hm' m0 hm0 h1.symm) hne'
    have hpos : 0 < (kexp d1 d2 m - e0).toNat := by omega
    apply Dvd.dvd.mul_left
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hpos
    rw [hk, pow_succ]
    push_cast
    exact Dvd.intro_left _ rfl
  have hd0 : (T : ℤ) ∣ P.coeff m0 := by
    have : P.coeff m0 = N - ∑ m ∈ P.coeff.support.erase m0,
        P.coeff m * ((T ^ (kexp d1 d2 m - e0).toNat : ℕ) : ℤ) := by rw [hsplit]; ring
    rw [this, hN0, zero_sub]
    exact (dvd_neg).mpr hdvd
  have hz : P.coeff m0 = 0 := Int.eq_zero_of_abs_lt_dvd hd0 (hbd m0)
  exact (Finsupp.mem_support_iff.mp hm0) hz

end Kron

end A202750

-- ===== ACert =====
/-! The localised certificate argument over an arbitrary commutative ring, without power series:
the inverse of the pole factor `h` is truncated at a corner, the error has very negative weight.
General weight `wt w` (a linear form), corner monomial `v`, weight bounds `K` for `G`, `H` and `KR` for the
`R_i`. -/

namespace A202750
open AddMonoidAlgebra

def px : V →+ ℤ where
  toFun m := m.1
  map_zero' := rfl
  map_add' _ _ := rfl

def py : V →+ ℤ where
  toFun m := m.2.1
  map_zero' := rfl
  map_add' _ _ := rfl

def pz : V →+ ℤ where
  toFun m := m.2.2
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Computable linear form `m ↦ w.1 m.1 + w.2.1 m.2.1 + w.2.2 m.2.2`. -/
def wtf (w : V) (m : V) : ℤ := w.1 * m.1 + w.2.1 * m.2.1 + w.2.2 * m.2.2

/-- The weight `w · m`. -/
def wt (w : V) : V →+ ℤ where
  toFun := wtf w
  map_zero' := by simp [wtf]
  map_add' a b := by simp only [wtf, Prod.fst_add, Prod.snd_add]; ring

lemma wt_apply (w m : V) : wt w m = wtf w m := rfl

section
variable {R : Type*} [CommRing R]

lemma WtB.of_all (w : V) (l : List (V × ℤ)) (A : ℤ) (h : l.all (fun t => decide (wtf w t.1 ≤ A)) = true) :
    WtB (wt w) A (toL l : L R) := by
  induction l with
  | nil => intro m hm; simp [toL_nil] at hm
  | cons t l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toL_cons]
    exact (WtB.single t.1 _ h.1).add (ih h.2)

noncomputable def ct : L R →+ R where
  toFun f := f.coeff 0
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ct_apply (f : L R) : ct f = f.coeff 0 := rfl

lemma ct_natCast_mul (k : ℕ) (f : L R) : ct ((k : L R) * f) = (k : R) * ct f := by
  rw [ct_apply, ct_apply, natCast_def, coeff_single_mul_apply]
  simp

/-- One summand of the certificate, rewritten: `θ` is any Euler operator. -/
lemma piece (δ : V →+ ℤ) (G h g R0 E : L R) (n : ℕ) (hE : th δ (h * g) = - th δ E) :
    G ^ n * (G * h * th δ R0 - R0 * th δ (G * h)) * g ^ 2 =
      (h * g) * th δ (G ^ (n+1) * R0 * g) - ((n+2 : ℕ) : L R) * ((h * g) * (G ^ n * th δ G * R0 * g))
        + G ^ (n+1) * R0 * g * th δ E := by
  have e1 : th δ (G ^ (n+1) * R0 * g) =
      ((n+1 : ℕ) : L R) * G ^ n * th δ G * R0 * g + G ^ (n+1) * th δ R0 * g + G ^ (n+1) * R0 * th δ g := by
    rw [th_mul, th_mul, th_pow]; ring
  have e2 : th δ (G * h) = th δ G * h + G * th δ h := th_mul _ _ _
  have e3 : th δ h * g + h * th δ g = - th δ E := by rw [← hE, th_mul]
  rw [e1, e2]
  push_cast
  linear_combination (-(G ^ (n+1) * R0 * g)) * e3

lemma ct_th (δ : V →+ ℤ) (f : L R) : ct (th δ f) = 0 := th_ct δ f

theorem cert_main (φ : V →+ ℤ) (G H h r R1 R2 R3 : L R) (c ci : R) (v : V) (K KR : ℤ)
    (hid : H * h ^ 2 = (G * h * th px R1 - R1 * th px (G * h)) + (G * h * th py R2 - R2 * th py (G * h))
      + (G * h * th pz R3 - R3 * th pz (G * h)))
    (hh : h = single v 1 * (single 0 c + r)) (hv : 0 ≤ φ v) (hc : c * ci = 1)
    (hr : WtB φ (-1) r) (hG : WtB φ K G) (hH : WtB φ K H)
    (hR1 : WtB φ KR R1) (hR2 : WtB φ KR R2) (hR3 : WtB φ KR R3) (hK : 0 ≤ K) (hKR : 0 ≤ KR) (n : ℕ) :
    ∃ X : R, ct (G ^ n * H) = ((n+2 : ℕ) : R) * X := by
  set e : L R := -(single 0 ci * r) with he
  set M : ℕ := ((n : ℤ) * K + K + KR).toNat + 1 with hM
  have hnK : 0 ≤ (n : ℤ) * K := mul_nonneg (Int.natCast_nonneg n) hK
  have hMz : (M : ℤ) = (n : ℤ) * K + K + KR + 1 := by
    have h0 : 0 ≤ (n : ℤ) * K + K + KR := by linarith
    rw [hM]; push_cast; rw [Int.toNat_of_nonneg h0]
  have hn1 : ((n + 1 : ℕ) : ℤ) * K = (n : ℤ) * K + K := by push_cast; ring
  set E : L R := e ^ M with hEdef
  set S : L R := ∑ k ∈ Finset.range M, e ^ k with hS
  set g : L R := single (-v) ci * S with hg
  -- the truncated inverse
  have hhg : h * g = 1 - E := by
    have h1 : single v (1 : R) * single (-v) ci = single 0 ci := by
      rw [single_mul_single, one_mul, add_neg_cancel]
    have h2 : (single 0 c + r) * single 0 ci = 1 - e := by
      rw [he, add_mul, single_mul_single, add_zero, hc, ← one_def]; ring
    have h3 : (1 - e) * S = 1 - E := mul_neg_geom_sum e M
    rw [hh, hg]
    linear_combination ((single 0 c + r) * S) * h1 + S * h2 + h3
  -- weights
  have he_w : WtB φ (-1) e := by
    have := (WtB.single (φ := φ) (A := 0) (0 : V) ci (by simp)).mul hr
    rw [he]
    simpa using this.neg
  have hpow : ∀ k : ℕ, WtB φ 0 (e ^ k) := fun k => (he_w.pow k).mono (by
    have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    linarith)
  have hg_w : WtB φ 0 g := by
    have h1 := WtB.single (φ := φ) (R := R) (-v) ci (le_refl _)
    have h2 := WtB.sum (φ := φ) (A := 0) (Finset.range M) (fun k => e ^ k) (fun k _ => hpow k)
    refine (h1.mul h2).mono ?_
    rw [map_neg]; linarith
  have hE_w : WtB φ (-(M : ℤ)) E := (he_w.pow M).mono (by linarith)
  have hGn : ∀ k : ℕ, WtB φ (k * K) (G ^ k) := fun k => hG.pow k
  -- the identity, summed
  have hthE : ∀ δ : V →+ ℤ, th δ (h * g) = - th δ E := by
    intro δ
    rw [hhg, map_sub]
    have : th δ (1 : L R) = 0 := by rw [one_def, th_single]; simp
    rw [this, zero_sub]
  have key : G ^ n * H * (1 - E) ^ 2 =
      ((1 - E) * th px (G ^ (n+1) * R1 * g) - ((n+2 : ℕ) : L R) * ((1 - E) * (G ^ n * th px G * R1 * g))
        + G ^ (n+1) * R1 * g * th px E)
      + ((1 - E) * th py (G ^ (n+1) * R2 * g) - ((n+2 : ℕ) : L R) * ((1 - E) * (G ^ n * th py G * R2 * g))
        + G ^ (n+1) * R2 * g * th py E)
      + ((1 - E) * th pz (G ^ (n+1) * R3 * g) - ((n+2 : ℕ) : L R) * ((1 - E) * (G ^ n * th pz G * R3 * g))
        + G ^ (n+1) * R3 * g * th pz E) := by
    have p1 := piece px G h g R1 E n (hthE px)
    have p2 := piece py G h g R2 E n (hthE py)
    have p3 := piece pz G h g R3 E n (hthE pz)
    rw [hhg] at p1 p2 p3
    linear_combination p1 + p2 + p3 + G ^ n * g ^ 2 * hid - G ^ n * H * (h * g + 1 - E) * hhg
  -- constant terms
  have v1 : ct (G ^ n * H * E) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (φ := φ) (A := (n : ℤ) * K + K + -(M : ℤ))
    · exact ((hGn n).mul hH).mul hE_w
    · rw [hMz]; linarith
  have v2 : ct (G ^ n * H * (E * (1 - E))) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (φ := φ) (A := (n : ℤ) * K + K + (-(M : ℤ) + 0))
    · exact ((hGn n).mul hH).mul (hE_w.mul ((WtB.one (φ := φ)).sub (hE_w.mono (by linarith))))
    · rw [hMz]; linarith
  have vW : ∀ (δ : V →+ ℤ) (R0 : L R), WtB φ KR R0 →
      ct ((1 - E) * th δ (G ^ (n+1) * R0 * g)) = 0 := by
    intro δ R0 hR0
    rw [sub_mul, one_mul, map_sub, ct_th, zero_sub, neg_eq_zero, ct_apply]
    apply ct_eq_zero (φ := φ) (A := -(M : ℤ) + (((n+1 : ℕ) : ℤ) * K + KR + 0))
    · exact hE_w.mul ((((hGn (n+1)).mul hR0).mul hg_w).th δ)
    · rw [hMz]; linarith
  have vE : ∀ (δ : V →+ ℤ) (R0 : L R), WtB φ KR R0 → ct (G ^ (n+1) * R0 * g * th δ E) = 0 := by
    intro δ R0 hR0
    rw [ct_apply]
    apply ct_eq_zero (φ := φ) (A := ((n+1 : ℕ) : ℤ) * K + KR + 0 + -(M : ℤ))
    · exact (((hGn (n+1)).mul hR0).mul hg_w).mul (hE_w.th δ)
    · rw [hMz]; linarith
  refine ⟨-(ct ((1 - E) * (G ^ n * th px G * R1 * g)) + ct ((1 - E) * (G ^ n * th py G * R2 * g))
    + ct ((1 - E) * (G ^ n * th pz G * R3 * g))), ?_⟩
  have hsq : G ^ n * H * (1 - E) ^ 2 = G ^ n * H - G ^ n * H * E - G ^ n * H * (E * (1 - E)) := by ring
  have hct := congrArg ct key
  rw [hsq] at hct
  simp only [map_add, map_sub, ct_natCast_mul, v1, v2, vW px R1 hR1, vW py R2 hR2, vW pz R3 hR3,
    vE px R1 hR1, vE py R2 hR2, vE pz R3 hR3] at hct
  linear_combination hct

end

end A202750

-- ===== AIdent =====
/-! From an integer identity of Kronecker values (checked by the kernel) to the certificate identity
in the Laurent ring. All lists lie in one box `[lo, hi]`; the difference of the two sides then lies in
`[3 lo, 3 hi]`, where `m ↦ m.1 + d1 m.2.1 + d1 d2 m.2.2` is injective as soon as `3 (hi - lo) < d`. -/

namespace A202750
open AddMonoidAlgebra

lemma l1_mul3 (a b c : L ℤ) {A B C : ℤ} (ha : l1 a ≤ A) (hb : l1 b ≤ B) (hc : l1 c ≤ C) :
    l1 (a * b * c) ≤ A * B * C := by
  have h0a := l1_nonneg a
  have h0b := l1_nonneg b
  have h0c := l1_nonneg c
  calc l1 (a * b * c) ≤ l1 a * l1 b * l1 c :=
        (l1_mul _ _).trans (mul_le_mul_of_nonneg_right (l1_mul _ _) h0c)
    _ ≤ A * B * C := by
        apply mul_le_mul (mul_le_mul ha hb h0b (h0a.trans ha)) hc h0c
        exact mul_nonneg (h0a.trans ha) (h0b.trans hb)

/-- One summand `G h θR - R (θG h + G θh)` of the certificate. -/
noncomputable def term (G h R tR tG th' : L ℤ) : L ℤ := G * h * tR - R * (tG * h + G * th')

lemma l1_term (G h R tR tG th' : L ℤ) {g hh r tr tg t : ℤ} (h1 : l1 G ≤ g) (h2 : l1 h ≤ hh)
    (h3 : l1 R ≤ r) (h4 : l1 tR ≤ tr) (h5 : l1 tG ≤ tg) (h6 : l1 th' ≤ t) :
    l1 (term G h R tR tG th') ≤ g * hh * tr + (r * tg * hh + r * g * t) := by
  unfold term
  refine (l1_sub _ _).trans (add_le_add (l1_mul3 _ _ _ h1 h2 h4) ?_)
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  exact (l1_add _ _).trans (add_le_add (l1_mul3 _ _ _ h3 h5 h2) (l1_mul3 _ _ _ h3 h1 h6))

/-- Injectivity of the Kronecker exponent on a box. -/
lemma kexp_inj (d1 d2 : ℤ) (lo hi a b : V)
    (hd1 : hi.1 - lo.1 < d1) (hd2 : hi.2.1 - lo.2.1 < d2)
    (ha : lo.1 ≤ a.1 ∧ a.1 ≤ hi.1 ∧ lo.2.1 ≤ a.2.1 ∧ a.2.1 ≤ hi.2.1 ∧ lo.2.2 ≤ a.2.2 ∧ a.2.2 ≤ hi.2.2)
    (hb : lo.1 ≤ b.1 ∧ b.1 ≤ hi.1 ∧ lo.2.1 ≤ b.2.1 ∧ b.2.1 ≤ hi.2.1 ∧ lo.2.2 ≤ b.2.2 ∧ b.2.2 ≤ hi.2.2)
    (h : kexp d1 d2 a = kexp d1 d2 b) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [kexp] at h
  dsimp only at ha hb
  have hd1p : 0 < d1 := by omega
  have hd2p : 0 < d2 := by omega
  have e0 : (a1 - b1) + d1 * ((a2 - b2) + d2 * (a3 - b3)) = 0 := by linear_combination h
  have h1 : a1 - b1 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (m := d1)
    · exact ⟨-((a2 - b2) + d2 * (a3 - b3)), by linear_combination e0⟩
    · rw [abs_lt]; constructor <;> omega
  have e1 : d1 * ((a2 - b2) + d2 * (a3 - b3)) = 0 := by linear_combination e0 - h1
  have e2 : (a2 - b2) + d2 * (a3 - b3) = 0 := (mul_eq_zero.mp e1).resolve_left hd1p.ne'
  have h2 : a2 - b2 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (m := d2)
    · exact ⟨-(a3 - b3), by linear_combination e2⟩
    · rw [abs_lt]; constructor <;> omega
  have e3 : d2 * (a3 - b3) = 0 := by linear_combination e2 - h2
  have h3 : a3 - b3 = 0 := (mul_eq_zero.mp e3).resolve_left hd2p.ne'
  have : a1 = b1 := by linarith
  have : a2 = b2 := by linarith
  have : a3 = b3 := by linarith
  subst_vars; rfl

set_option maxHeartbeats 2000000 in
theorem ident_of_kron (D : ℤ) (H h G R1 R2 R3 : List (V × ℤ)) (lo hi : V) (d1 d2 : ℤ)
    (T : ℕ) (hT : (T : ℚ) ≠ 0) (S : ℤ)
    (hd1 : 3 * hi.1 - 3 * lo.1 < d1) (hd2 : 3 * hi.2.1 - 3 * lo.2.1 < d2)
    (hbox : (inBox lo hi H && inBox lo hi h && inBox lo hi G &&
      inBox lo hi (thl px G) && inBox lo hi (thl py G) && inBox lo hi (thl pz G) &&
      inBox lo hi (thl px h) && inBox lo hi (thl py h) && inBox lo hi (thl pz h) &&
      inBox lo hi R1 && inBox lo hi R2 && inBox lo hi R3 &&
      inBox lo hi (thl px R1) && inBox lo hi (thl py R2) && inBox lo hi (thl pz R3)) = true)
    (hpos : (kpos d1 d2 S H && kpos d1 d2 S h && kpos d1 d2 S G &&
      kpos d1 d2 S (thl px G) && kpos d1 d2 S (thl py G) && kpos d1 d2 S (thl pz G) &&
      kpos d1 d2 S (thl px h) && kpos d1 d2 S (thl py h) && kpos d1 d2 S (thl pz h) &&
      kpos d1 d2 S R1 && kpos d1 d2 S R2 && kpos d1 d2 S R3 &&
      kpos d1 d2 S (thl px R1) && kpos d1 d2 S (thl py R2) && kpos d1 d2 S (thl pz R3)) = true)
    (hbd : |D| * labs H * labs h * labs h +
      ((labs G * labs h * labs (thl px R1) + (labs R1 * labs (thl px G) * labs h + labs R1 * labs G * labs (thl px h))) +
       (labs G * labs h * labs (thl py R2) + (labs R2 * labs (thl py G) * labs h + labs R2 * labs G * labs (thl py h))) +
       (labs G * labs h * labs (thl pz R3) + (labs R3 * labs (thl pz G) * labs h + labs R3 * labs G * labs (thl pz h))))
      < T)
    (hk : D * kv T d1 d2 S H * kv T d1 d2 S h * kv T d1 d2 S h -
      ((kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl px R1) - kv T d1 d2 S R1 *
          (kv T d1 d2 S (thl px G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl px h))) +
       (kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl py R2) - kv T d1 d2 S R2 *
          (kv T d1 d2 S (thl py G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl py h))) +
       (kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl pz R3) - kv T d1 d2 S R3 *
          (kv T d1 d2 S (thl pz G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl pz h)))) = 0) :
    single 0 D * toL H * toL h ^ 2 =
      (toL G * toL h * th px (toL R1) - toL R1 * th px (toL G * toL h)) +
      (toL G * toL h * th py (toL R2) - toL R2 * th py (toL G * toL h)) +
      (toL G * toL h * th pz (toL R3) - toL R3 * th pz (toL G * toL h)) := by
  simp only [Bool.and_eq_true] at hbox hpos
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bH, bh⟩, bG⟩, bGx⟩, bGy⟩, bGz⟩, bhx⟩, bhy⟩, bhz⟩, b1⟩, b2⟩, b3⟩, bt1⟩, bt2⟩, bt3⟩ := hbox
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨pH, ph⟩, pG⟩, pGx⟩, pGy⟩, pGz⟩, phx⟩, phy⟩, phz⟩, p1⟩, p2⟩, p3⟩, pt1⟩, pt2⟩, pt3⟩ := hpos
  rw [th_mul, th_mul, th_mul, th_toL, th_toL, th_toL, th_toL, th_toL, th_toL, th_toL, th_toL, th_toL]
  rw [← sub_eq_zero]
  set P : L ℤ := single 0 D * toL H * toL h ^ 2 -
      (term (toL G) (toL h) (toL R1) (toL (thl px R1)) (toL (thl px G)) (toL (thl px h)) +
       term (toL G) (toL h) (toL R2) (toL (thl py R2)) (toL (thl py G)) (toL (thl py h)) +
       term (toL G) (toL h) (toL R3) (toL (thl pz R3)) (toL (thl pz G)) (toL (thl pz h))) with hP
  have hPeq : single 0 D * toL H * toL h ^ 2 -
      ((toL G * toL h * toL (thl px R1) - toL R1 * (toL (thl px G) * toL h + toL G * toL (thl px h))) +
       (toL G * toL h * toL (thl py R2) - toL R2 * (toL (thl py G) * toL h + toL G * toL (thl py h))) +
       (toL G * toL h * toL (thl pz R3) - toL R3 * (toL (thl pz G) * toL h + toL G * toL (thl pz h)))) = P := by
    rw [hP]; simp only [term]
  rw [hPeq]
  -- box of P
  have BT : ∀ (lR : List (V × ℤ)) (lt lg lh' : List (V × ℤ)), inBox lo hi lR = true →
      inBox lo hi lt = true → inBox lo hi lg = true → inBox lo hi lh' = true →
      Box (lo + lo + lo) (hi + hi + hi) (term (toL G) (toL h) (toL lR) (toL lt) (toL lg) (toL lh')) := by
    intro lR lt lg lh' hR ht hg hh'
    unfold term
    have a1 := ((Box.toL (R := ℤ) G bG).mul (Box.toL h bh)).mul (Box.toL lt ht)
    have a2 := (Box.toL (R := ℤ) lR hR).mul ((Box.toL lg hg).mul (Box.toL h bh))
    have a3 := (Box.toL (R := ℤ) lR hR).mul ((Box.toL G bG).mul (Box.toL lh' hh'))
    rw [← add_assoc, ← add_assoc] at a2 a3
    apply Box.sub a1
    rw [mul_add]
    exact Box.add a2 a3
  have BP : Box (lo + lo + lo) (hi + hi + hi) P := by
    have bD : Box (0 : V) 0 (single (0 : V) D : L ℤ) := Box.single _ _ (by simp)
    have a0 := (bD.mul (Box.toL H bH)).mul ((Box.toL (R := ℤ) h bh).mul (Box.toL h bh))
    rw [zero_add, zero_add, ← add_assoc, ← add_assoc] at a0
    rw [hP, sq]
    exact Box.sub a0 (((BT R1 _ _ _ b1 bt1 bGx bhx).add (BT R2 _ _ _ b2 bt2 bGy bhy)).add
      (BT R3 _ _ _ b3 bt3 bGz bhz))
  -- coefficient bound
  have hl1 : l1 P ≤ |D| * labs H * labs h * labs h +
      ((labs G * labs h * labs (thl px R1) + (labs R1 * labs (thl px G) * labs h + labs R1 * labs G * labs (thl px h))) +
       (labs G * labs h * labs (thl py R2) + (labs R2 * labs (thl py G) * labs h + labs R2 * labs G * labs (thl py h))) +
       (labs G * labs h * labs (thl pz R3) + (labs R3 * labs (thl pz G) * labs h + labs R3 * labs G * labs (thl pz h)))) := by
    rw [hP]
    refine (l1_sub _ _).trans (add_le_add ?_ ?_)
    · rw [sq, ← mul_assoc]
      refine (l1_mul _ _).trans ?_
      have hh0 := l1_nonneg (toL (R := ℤ) h)
      have e1 := l1_mul3 (single 0 D) (toL H) (toL h) (le_of_eq (l1_single 0 D)) (l1_toL H) (l1_toL h)
      have e0 : 0 ≤ |D| * labs H * labs h := le_trans (l1_nonneg _) e1
      exact mul_le_mul e1 (l1_toL h) hh0 e0
    · refine (l1_add _ _).trans (add_le_add ((l1_add _ _).trans (add_le_add ?_ ?_)) ?_) <;>
        exact l1_term _ _ _ _ _ _ (l1_toL _) (l1_toL _) (l1_toL _) (l1_toL _) (l1_toL _) (l1_toL _)
  apply eq_zero_of_ev T hT d1 d2 P
  · intro a ha b hb hab
    have h1 := BP a ha
    have h2 := BP b hb
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    exact kexp_inj d1 d2 (lo + lo + lo) (hi + hi + hi) a b
      (by simp only [Prod.fst_add]; linarith) (by simp only [Prod.fst_add, Prod.snd_add]; linarith)
      (by simp only [Prod.fst_add, Prod.snd_add]; exact h1)
      (by simp only [Prod.fst_add, Prod.snd_add]; exact h2) hab
  · intro m
    exact lt_of_le_of_lt ((abs_coeff_le P m).trans hl1) hbd
  · -- the Kronecker value
    have e := fun (l : List (V × ℤ)) (hl : kpos d1 d2 S l = true) => ev_toL T hT d1 d2 S l hl
    have eD : ev T hT d1 d2 (single 0 D) = D := by rw [ev_single]; simp [kexp]
    have hTS : ((T : ℚ) ^ S) ≠ 0 := zpow_ne_zero _ hT
    have hmain : ev T hT d1 d2 P * ((T : ℚ) ^ S * (T : ℚ) ^ S * (T : ℚ) ^ S) =
        ((D * kv T d1 d2 S H * kv T d1 d2 S h * kv T d1 d2 S h -
      ((kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl px R1) - kv T d1 d2 S R1 *
          (kv T d1 d2 S (thl px G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl px h))) +
       (kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl py R2) - kv T d1 d2 S R2 *
          (kv T d1 d2 S (thl py G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl py h))) +
       (kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl pz R3) - kv T d1 d2 S R3 *
          (kv T d1 d2 S (thl pz G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl pz h)))) : ℤ) : ℚ) := by
      rw [hP]
      simp only [term, map_sub, map_add, map_mul, map_pow, eD]
      push_cast
      rw [← e H pH, ← e h ph, ← e G pG, ← e R1 p1, ← e R2 p2, ← e R3 p3, ← e _ pGx, ← e _ pGy, ← e _ pGz,
        ← e _ phx, ← e _ phy, ← e _ phz, ← e _ pt1, ← e _ pt2, ← e _ pt3]
      ring
    rw [hk, Int.cast_zero] at hmain
    exact (mul_eq_zero.mp hmain).resolve_right (mul_ne_zero (mul_ne_zero hTS hTS) hTS)

end A202750

-- ===== AFinal =====
/-! The certificate over `ZMod (p^s)` for every prime `p` not dividing `D·c` (`c` the corner coefficient). -/

namespace A202750
open AddMonoidAlgebra

lemma map_th {R : Type*} [CommRing R] (φ : V →+ ℤ) (f : L ℤ) :
    mapRingHom V (Int.castRingHom R) (th φ f) = th φ (mapRingHom V (Int.castRingHom R) f) := by
  apply ext'; intro m
  simp [th_coeff]

/-- The certificate argument for given data, over any ring where `c` and `D` are units. -/
theorem cert_R {R : Type*} [CommRing R] (lG lH : List (V × ℤ)) (cD c : ℤ) (v w : V) (K KR : ℤ)
    (lh lr lR1 lR2 lR3 : List (V × ℤ))
    (hid : single 0 cD * toL lH * toL lh ^ 2 =
      (toL lG * toL lh * th px (toL lR1) - toL lR1 * th px (toL lG * toL lh)) +
      (toL lG * toL lh * th py (toL lR2) - toL lR2 * th py (toL lG * toL lh)) +
      (toL lG * toL lh * th pz (toL lR3) - toL lR3 * th pz (toL lG * toL lh)))
    (hlh : lh = lmul [(v, 1)] (((0,0,0), c) :: lr)) (hv : 0 ≤ wtf w v)
    (hrw : lr.all (fun t => decide (wtf w t.1 ≤ -1)) = true)
    (hGw : lG.all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hHw : lH.all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hRw : (lR1.all (fun t => decide (wtf w t.1 ≤ KR)) && lR2.all (fun t => decide (wtf w t.1 ≤ KR)) &&
      lR3.all (fun t => decide (wtf w t.1 ≤ KR))) = true) (hK : 0 ≤ K) (hKR : 0 ≤ KR)
    (ci Di : R) (hc : (c : R) * ci = 1) (hD : (cD : R) * Di = 1) (n : ℕ) :
    ∃ X : R, ct ((toL lG : L R) ^ n * toL lH) = ((n+2 : ℕ) : R) * X := by
  simp only [Bool.and_eq_true] at hRw
  obtain ⟨⟨r1, r2⟩, r3⟩ := hRw
  have hm := congrArg (mapRingHom V (Int.castRingHom R)) hid
  simp only [map_add, map_sub, map_mul, map_pow, map_th, map_toL, mapRingHom_single, eq_intCast] at hm
  have hDi : single (0 : V) Di * single 0 (cD : R) = 1 := by
    rw [single_mul_single, add_zero, mul_comm, hD, one_def]
  have ths : ∀ (φ : V →+ ℤ) (f : L R), th φ (single 0 Di * f) = single 0 Di * th φ f :=
    fun φ f => th_smul_int φ Di f
  have sR : ∀ l : List (V × ℤ), l.all (fun t => decide (wtf w t.1 ≤ KR)) = true →
      WtB (wt w) KR (single 0 Di * toL l : L R) :=
    fun l hl => ((WtB.single (φ := wt w) (A := 0) 0 Di (by simp)).mul (WtB.of_all w l KR hl)).mono
      (by simp)
  apply cert_main (wt w) (toL lG) (toL lH) (toL lh) (toL lr) (single 0 Di * toL lR1) (single 0 Di * toL lR2)
    (single 0 Di * toL lR3) (c : R) ci v K KR
  · rw [ths, ths, ths]
    linear_combination (single (0 : V) Di) * hm - (toL lH * toL lh ^ 2) * hDi
  · rw [hlh, toL_lmul, toL_cons, toL_cons, toL_nil, add_zero]
    simp
    rfl
  · rw [wt_apply]; exact hv
  · exact hc
  · exact WtB.of_all w lr (-1) hrw
  · exact WtB.of_all w lG K hGw
  · exact WtB.of_all w lH K hHw
  · exact sR lR1 r1
  · exact sR lR2 r2
  · exact sR lR3 r3
  · exact hK
  · exact hKR

/-- An integer prime to `n` is a unit in `ZMod n`. -/
lemma int_unit (c : ℤ) (n : ℕ) (h : Nat.Coprime c.natAbs n) : ∃ ci : ZMod n, (c : ZMod n) * ci = 1 := by
  have hu := ZMod.coe_mul_inv_eq_one _ h
  rcases Int.natAbs_eq c with hc | hc
  · refine ⟨((c.natAbs : ℕ) : ZMod n)⁻¹, ?_⟩
    have e : (c : ZMod n) = ((c.natAbs : ℕ) : ZMod n) := by
      conv_lhs => rw [hc]
      exact Int.cast_natCast _
    rw [e]; exact hu
  · refine ⟨-((c.natAbs : ℕ) : ZMod n)⁻¹, ?_⟩
    have e : (c : ZMod n) = -((c.natAbs : ℕ) : ZMod n) := by
      conv_lhs => rw [hc]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, neg_mul_neg]; exact hu

/-- The certificate gives `p^s ∣ CT(G^n H)` whenever `p^s ∣ n + 2`, for every prime `p ∤ D c`. -/
theorem ctdiv_of (lG lH : List (V × ℤ)) (cD c : ℤ) (v w : V) (K KR : ℤ)
    (lh lr lR1 lR2 lR3 : List (V × ℤ))
    (hid : single 0 cD * toL lH * toL lh ^ 2 =
      (toL lG * toL lh * th px (toL lR1) - toL lR1 * th px (toL lG * toL lh)) +
      (toL lG * toL lh * th py (toL lR2) - toL lR2 * th py (toL lG * toL lh)) +
      (toL lG * toL lh * th pz (toL lR3) - toL lR3 * th pz (toL lG * toL lh)))
    (hlh : lh = lmul [(v, 1)] (((0,0,0), c) :: lr)) (hv : 0 ≤ wtf w v)
    (hrw : lr.all (fun t => decide (wtf w t.1 ≤ -1)) = true)
    (hGw : lG.all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hHw : lH.all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hRw : (lR1.all (fun t => decide (wtf w t.1 ≤ KR)) && lR2.all (fun t => decide (wtf w t.1 ≤ KR)) &&
      lR3.all (fun t => decide (wtf w t.1 ≤ KR))) = true) (hK : 0 ≤ K) (hKR : 0 ≤ KR)
    (p s n : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ cD.natAbs * c.natAbs) (hdvd : p ^ s ∣ n + 2) :
    (p : ℤ) ^ s ∣ ct (toL lG ^ n * toL lH : L ℤ) := by
  have hcop : ∀ a : ℤ, ¬ p ∣ a.natAbs → Nat.Coprime a.natAbs (p ^ s) := fun a ha =>
    Nat.Coprime.pow_right s ((Nat.Prime.coprime_iff_not_dvd hp).2 ha).symm
  have hpD : ¬ p ∣ cD.natAbs := fun h => hpc (Dvd.dvd.mul_right h _)
  have hpc' : ¬ p ∣ c.natAbs := fun h => hpc (Dvd.dvd.mul_left h _)
  obtain ⟨ci, hci⟩ := int_unit c (p ^ s) (hcop c hpc')
  obtain ⟨Di, hDi⟩ := int_unit cD (p ^ s) (hcop cD hpD)
  obtain ⟨X, hX⟩ := cert_R lG lH cD c v w K KR lh lr lR1 lR2 lR3 hid hlh hv hrw hGw hHw hRw hK hKR
    ci Di hci hDi n
  have hz : ((n + 2 : ℕ) : ZMod (p ^ s)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hct : ct ((toL lG : L (ZMod (p ^ s))) ^ n * toL lH) =
      ((ct (toL lG ^ n * toL lH : L ℤ) : ℤ) : ZMod (p ^ s)) := by
    rw [← map_toL (Int.castRingHom (ZMod (p ^ s))) lG, ← map_toL (Int.castRingHom (ZMod (p ^ s))) lH,
      ← map_pow, ← map_mul, ct_apply, ct_apply, coeff_mapRingHom]
    rfl
  rw [hct, hz, zero_mul] at hX
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ s)).mp hX
  exact_mod_cast this

end A202750

-- ===== ACt =====
/-! From the sum `T(n) = Σ_{k<n} (A k + B) S_k(x)` to constant terms:
`L = (1+a)(1+b)(1+c)(1 + x/(abc))`, `G = L - 1`, `H = (B - A) G - A`;
`S_k(x) = CT(L^k)`, `T(n) = Σ_J C(n, J) (J A α_J + β_J)` with `β_J = CT(G^(J-2) H)`. -/

namespace A202750
open AddMonoidAlgebra Polynomial Finset

/-- `L` as a list. -/
def lL (x : ℤ) : List (V × ℤ) :=
  lmul (lmul (lmul [((0,0,0),1),((1,0,0),1)] [((0,0,0),1),((0,1,0),1)]) [((0,0,0),1),((0,0,1),1)])
    [((0,0,0),1),((-1,-1,-1),x)]

/-- `G = L - 1`. -/
def lG (x : ℤ) : List (V × ℤ) := lL x ++ [((0,0,0),-1)]

/-- `H = (B - A) G - A`. -/
def lH (x A B : ℤ) : List (V × ℤ) := lmul [((0,0,0), B - A)] (lG x) ++ [((0,0,0), -A)]

/-- The coefficient at `m` as an additive map. -/
noncomputable def cfm (m : V) : L ℤ →+ ℤ where
  toFun f := f.coeff m
  map_zero' := rfl
  map_add' _ _ := rfl

lemma cfm_single (m m' : V) (r : ℤ) : cfm m (single m' r) = if m' = m then r else 0 := coeff_sgl m' m r

lemma toL_two (e : V) (a : ℤ) : (toL [((0,0,0),1),(e,a)] : L ℤ) = single e a + 1 := by
  rw [toL_cons, toL_cons, toL_nil, one_def]
  simp only [Int.cast_id, Prod.mk_zero_zero, add_zero]
  rw [add_comm]

lemma pow_binom (e : V) (a : ℤ) (k : ℕ) :
    (single e a + 1 : L ℤ) ^ k = ∑ u ∈ range (k + 1), single (u • e) (a ^ u * (k.choose u : ℤ)) := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro u _
  rw [one_pow, mul_one, single_pow, natCast_def, single_mul_single, add_zero]

lemma L_eq (x : ℤ) : (toL (lL x) : L ℤ) = (single (1,0,0) 1 + 1) * (single (0,1,0) 1 + 1) *
    (single (0,0,1) 1 + 1) * (single (-1,-1,-1) x + 1) := by
  rw [lL, toL_lmul, toL_lmul, toL_lmul, toL_two, toL_two, toL_two, toL_two]

lemma nsmul_e1 (u : ℕ) : u • ((1,0,0) : V) = ((u : ℤ), 0, 0) := by simp [Prod.smul_mk]
lemma nsmul_e2 (u : ℕ) : u • ((0,1,0) : V) = (0, (u : ℤ), 0) := by simp [Prod.smul_mk]
lemma nsmul_e3 (u : ℕ) : u • ((0,0,1) : V) = (0, 0, (u : ℤ)) := by simp [Prod.smul_mk]
lemma nsmul_m (u : ℕ) : u • ((-1,-1,-1) : V) = (-(u : ℤ), -(u : ℤ), -(u : ℤ)) := by simp [Prod.smul_mk]

/-- `CT(L^k) = S_k(x)`. -/
theorem ct_L_pow (x : ℤ) (k : ℕ) : ct ((toL (lL x) : L ℤ) ^ k) = OMA.S_oeis_a202750.row x k := by
  rw [L_eq, mul_pow, mul_pow, mul_pow, pow_binom, pow_binom, pow_binom, pow_binom, Finset.mul_sum, map_sum]
  unfold OMA.S_oeis_a202750.row
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [ct_apply, coeff_mul_single_apply, nsmul_m, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, single_mul_single, nsmul_e1, nsmul_e2, nsmul_e3]
  have hc : ∀ f : L ℤ, f.coeff ((0 : V) + -(-(j : ℤ), -(j : ℤ), -(j : ℤ))) = cfm ((j : ℤ), (j : ℤ), (j : ℤ)) f := by
    intro f; simp only [zero_add, Prod.neg_mk, neg_neg]; rfl
  rw [hc, map_sum]
  simp only [map_sum, cfm_single]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp only [Prod.mk_add_mk, add_zero, zero_add, if_true]
        ring
      · intro w _ hw
        rw [if_neg]
        intro h
        apply hw
        simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq, Nat.cast_inj] at h
        tauto
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')) h
    · intro v _ hv
      apply Finset.sum_eq_zero
      intro w _
      rw [if_neg]
      intro h
      apply hv
      simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq, Nat.cast_inj] at h
      tauto
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')) h
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro v _
    apply Finset.sum_eq_zero
    intro w _
    rw [if_neg]
    intro h
    apply hu
    simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq, Nat.cast_inj] at h
    tauto
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')) h

lemma G_eq (x : ℤ) : (toL (lG x) : L ℤ) + 1 = toL (lL x) := by
  rw [lG, toL_append, toL_cons, toL_nil, add_zero, one_def]
  simp only [Int.cast_id, Prod.mk_zero_zero]
  rw [add_assoc, ← single_add]
  simp

lemma H_eq (x A B : ℤ) : (toL (lH x A B) : L ℤ) = ((B - A : ℤ) : L ℤ) * toL (lG x) + ((-A : ℤ) : L ℤ) := by
  rw [lH, toL_append, toL_lmul, toL_cons, toL_cons, toL_nil, intCast_def, intCast_def]
  simp only [Prod.mk_zero_zero, add_zero, Int.cast_id]

/-! The binomial reduction -/

noncomputable def Sp (n : ℕ) : ℤ[X] := ∑ k ∈ range n, (X + 1) ^ k

noncomputable def Qp (n : ℕ) : ℤ[X] := ∑ i ∈ range n, C (n.choose (i+1) : ℤ) * X ^ i

noncomputable def Fp (A B : ℕ) (n : ℕ) : ℤ[X] := ∑ k ∈ range n, C (((A * k + B : ℕ) : ℤ)) * (X + 1) ^ k

lemma Sp_eq_Qp (n : ℕ) : Sp n = Qp n := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
  have h1 : X * Sp n = (X + 1) ^ n - 1 := by
    have := geom_sum_mul (X + 1 : ℤ[X]) n
    rw [add_sub_cancel_right] at this
    rw [Sp, mul_comm X, this]
  have h2 : X * Qp n = (X + 1) ^ n - 1 := by
    rw [add_pow, Finset.sum_range_succ', Qp, Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, one_pow,
      add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_natCast]
    ring
  rw [h1, h2]

lemma Fp_eq (A B n : ℕ) : Fp A B n = C (A : ℤ) * (X + 1) * derivative (Sp n) + C (B : ℤ) * Sp n := by
  rw [Fp, Sp, derivative_sum]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hd : derivative ((X + 1 : ℤ[X]) ^ k) = C (k : ℤ) * (X + 1) ^ (k - 1) := by
    have := derivative_X_add_C_pow (R := ℤ) 1 k
    rw [map_one] at this
    rw [this]
  rw [hd]
  have hk : (X + 1) * (C (k : ℤ) * (X + 1) ^ (k - 1)) = C (k : ℤ) * (X + 1 : ℤ[X]) ^ k := by
    rcases k with _ | k
    · simp
    · rw [show k + 1 - 1 = k by omega, pow_succ]; ring
  have hc : C (((A * k + B : ℕ) : ℤ)) = C (A : ℤ) * C (k : ℤ) + C (B : ℤ) := by
    push_cast; simp only [map_add, map_mul]
  rw [hc]
  linear_combination (-C (A : ℤ)) * hk

lemma Fp_formula (A B n : ℕ) : Fp A B n = ∑ i ∈ range n, C (n.choose (i+1) : ℤ) *
    (C ((A : ℤ) * i + B) * X ^ i + C ((A : ℤ) * i) * X ^ (i - 1)) := by
  rw [Fp_eq, Sp_eq_Qp, Qp, derivative_sum]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul, derivative_X_pow]
  have hk : X * (C (i : ℤ) * X ^ (i - 1)) = C (i : ℤ) * (X : ℤ[X]) ^ i := by
    rcases i with _ | i
    · simp
    · rw [show i + 1 - 1 = i by omega, pow_succ]; ring
  have e1 : C ((A : ℤ) * i + B) = C (A : ℤ) * C (i : ℤ) + C (B : ℤ) := by simp only [map_add, map_mul]
  have e2 : C ((A : ℤ) * i) = C (A : ℤ) * C (i : ℤ) := by simp only [map_mul]
  rw [e1, e2]
  linear_combination (C (A : ℤ) * C (n.choose (i+1) : ℤ)) * hk

/-- `ψ(f) = CT(f(G))`. -/
noncomputable def ψ (x : ℤ) (f : ℤ[X]) : ℤ := ct (aeval (toL (lG x) : L ℤ) f)

lemma ct_intCast_mul (a : ℤ) (f : L ℤ) : ct ((a : L ℤ) * f) = a * ct f := by
  rw [ct_apply, ct_apply, intCast_def, coeff_single_mul_apply]
  simp

lemma ψ_C_mul (x a : ℤ) (f : ℤ[X]) : ψ x (C a * f) = a * ψ x f := by
  rw [ψ, ψ, map_mul, aeval_C, eq_intCast, ct_intCast_mul]

lemma ψ_sum (x : ℤ) (s : Finset ℕ) (f : ℕ → ℤ[X]) : ψ x (∑ i ∈ s, f i) = ∑ i ∈ s, ψ x (f i) := by
  rw [ψ, map_sum, map_sum]; rfl

lemma ψ_add (x : ℤ) (f g : ℤ[X]) : ψ x (f + g) = ψ x f + ψ x g := by
  rw [ψ, ψ, ψ, map_add, map_add]

lemma ψ_L (x : ℤ) (k : ℕ) : ψ x ((X + 1) ^ k) = OMA.S_oeis_a202750.row x k := by
  rw [ψ, map_pow, map_add, aeval_X, map_one, G_eq, ct_L_pow]

/-- Divisibility of one term `C(n, j) (j a - b)`, `j = i + 1`. -/
lemma term_dvd (p r n i : ℕ) (hp : p.Prime) (hn : p ^ r ∣ n) (hi : i < n) (a b : ℤ)
    (hB : ∀ s : ℕ, p ^ s ∣ i + 1 → (p : ℤ) ^ s ∣ b) :
    (p : ℤ) ^ r ∣ (n.choose (i+1) : ℤ) * ((i + 1 : ℕ) * a - b) := by
  obtain ⟨e, t, hpt, hjt⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := i + 1) (by omega) p hp.ne_one
  have hjn : (i + 1) * n.choose (i+1) = n * (n - 1).choose i := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega, Nat.add_one_mul_choose_eq m i]
    ring
  have h1 : p ^ r ∣ (i + 1) * n.choose (i+1) := by rw [hjn]; exact Dvd.dvd.mul_right hn _
  have h2 : p ^ r ∣ p ^ e * n.choose (i+1) := by
    have hc : Nat.Coprime (p ^ r) t := Nat.Coprime.pow_left r ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpt)
    have h3 : p ^ r ∣ (p ^ e * n.choose (i+1)) * t := by
      have : (p ^ e * n.choose (i+1)) * t = (p ^ e * t) * n.choose (i+1) := by ring
      rw [this, ← hjt]; exact h1
    exact (Nat.Coprime.dvd_mul_right hc).mp h3
  have hBe := hB e (by rw [hjt]; exact Dvd.intro _ rfl)
  have h1' : (p : ℤ) ^ r ∣ (n.choose (i+1) : ℤ) * (i + 1 : ℕ) := by
    have := Int.natCast_dvd_natCast.mpr h1
    push_cast at this ⊢
    rw [mul_comm]; exact this
  have h2' : (p : ℤ) ^ r ∣ (n.choose (i+1) : ℤ) * b := by
    have := Int.natCast_dvd_natCast.mpr h2
    push_cast at this
    obtain ⟨q, hq⟩ := hBe
    rw [hq, show (n.choose (i+1) : ℤ) * ((p : ℤ) ^ e * q) = ((p : ℤ) ^ e * (n.choose (i+1) : ℤ)) * q by ring]
    exact Dvd.dvd.mul_right this q
  rw [mul_sub, show (n.choose (i+1) : ℤ) * ((i + 1 : ℕ) * a) = (n.choose (i+1) : ℤ) * (i + 1 : ℕ) * a by ring]
  exact dvd_sub (Dvd.dvd.mul_right h1' a) h2'

/-- The local statement at a prime `p` from the divisibility of the constant terms `β_J`. -/
theorem local_of_ctdiv (x : ℤ) (A B p : ℕ) (hp : p.Prime)
    (hct : ∀ s m : ℕ, p ^ s ∣ m + 2 → (p : ℤ) ^ s ∣ ct (toL (lG x) ^ m * toL (lH x A B) : L ℤ)) :
    ∀ n r : ℕ, p ^ r ∣ n → (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n,
      ((A * k + B : ℕ) : ℤ) * OMA.S_oeis_a202750.row x k := by
  intro n r hn
  have hsum : ∑ k ∈ Finset.range n, ((A * k + B : ℕ) : ℤ) * OMA.S_oeis_a202750.row x k = ψ x (Fp A B n) := by
    rw [Fp, ψ_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [ψ_C_mul, ψ_L]
  rw [hsum, Fp_formula, ψ_sum]
  apply Finset.dvd_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [ψ_C_mul, ψ_add, ψ_C_mul, ψ_C_mul]
  have hcm : ∀ m, ψ x (X ^ m) = ct ((toL (lG x) : L ℤ) ^ m) := fun m => by rw [ψ, map_pow, aeval_X]
  rcases i with _ | i
  · -- J = 1: the term is n B CT(1)
    have h0 : (p : ℤ) ^ r ∣ (n : ℤ) := by exact_mod_cast hn
    rw [Nat.zero_add, Nat.choose_one_right]
    exact Dvd.dvd.mul_right h0 _
  · -- J = i + 2
    have hB : ∀ s : ℕ, p ^ s ∣ (i + 1) + 1 →
        (p : ℤ) ^ s ∣ -(((B : ℤ) - A) * ψ x (X ^ (i+1)) + (-(A : ℤ)) * ψ x (X ^ i)) := by
      intro s hs
      have h := hct s i hs
      have e : (toL (lG x) : L ℤ) ^ i * toL (lH x A B) =
          (((B : ℤ) - A : ℤ) : L ℤ) * toL (lG x) ^ (i+1) + ((-(A : ℤ) : ℤ) : L ℤ) * toL (lG x) ^ i := by
        rw [H_eq]; ring
      rw [e, map_add, ct_intCast_mul, ct_intCast_mul] at h
      rw [hcm, hcm, dvd_neg]; exact h
    have := term_dvd p r n (i+1) hp hn hi' ((A : ℤ) * (ψ x (X ^ (i+1)) + ψ x (X ^ i)))
      (-(((B : ℤ) - A) * ψ x (X ^ (i+1)) + (-(A : ℤ)) * ψ x (X ^ i))) hB
    rw [show i + 1 - 1 = i by omega]
    obtain ⟨q, hq⟩ := this
    exact ⟨q, by rw [← hq]; push_cast; ring⟩

/-- A prime not dividing `x` does not divide a number all of whose primes divide `x`. -/
lemma not_dvd_bad (x : ℤ) (p N E : ℕ) (hp : p.Prime) (hpx : ¬ (p : ℤ) ∣ x) (hN : N ∣ x.natAbs ^ E) :
    ¬ p ∣ N := fun h => hpx (Int.natCast_dvd.2 (hp.dvd_of_dvd_pow (h.trans hN)))

/-- One data entry: bits 0..14 exponent (x+10) + 32 (y+10) + 1024 (z+10), then the zigzag coefficient. -/
def decE (e : ℕ) : V × ℤ :=
  ((((e % 32 : ℕ) : ℤ) - 10, (((e / 32) % 32 : ℕ) : ℤ) - 10, (((e / 1024) % 32 : ℕ) : ℤ) - 10),
    if (e / 32768) % 2 = 0 then (((e / 32768) / 2 : ℕ) : ℤ) else -((((e / 32768) / 2 : ℕ) : ℤ) + 1))

/-- `k` entries of `w` bits each, lowest first. -/
def dec (w : ℕ) : ℕ → ℕ → List (V × ℤ)
  | 0, _ => []
  | k+1, N => decE (N % 2 ^ w) :: dec w k (N / 2 ^ w)

end A202750

-- ===== AData_xm64 =====
/-! Row x = -64 (A = 8, B = 7): certificate data generated by gen/gen_row.py from cert_xm64.json.
`D = 65536` ({2: 16}), corner (8, 0, 0) with weight (1, -1, 0) and coefficient 262144; lists encoded as natural
numbers (`dec`, 1321 bits per entry). -/

namespace A202750
open AddMonoidAlgebra

def cD_xm64 : ℤ := 65536

def lr_xm64 : List (V × ℤ) := dec 1321 77 0x3c12a4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081351515000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000168be0a828000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001daeec53d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a16a729ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000115ea014d5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000816700a6280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023000052d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122a2a49000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000378321514800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5ef28a824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037c6da053d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000302f00029c90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000119252014d4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000694e00a62400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001593fff52d2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffffa9490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141c15240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ed728a8a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bcb12454100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d075f8029e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d3018014e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0a65800a6a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044cd138053100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c726000296800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e6000014a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fbd8a91c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004047a0544e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035cb4002a0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012633cc014f380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c6c2c00a71c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fa21be00534e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f587800029870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dd7b00014b3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066a00000a51c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000964e548c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002437402a26000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c672015030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbb42800a7980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020dbd5d00538c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025705200029a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015c76b00014c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065f068000a598000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bef00000528c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036002a45000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f1da01512800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001628600a8140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a2ffe0053ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d23e00029c500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000176e2600014d2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fcf438000a6140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053185800052ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa8000002945000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008001522000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000418000a8900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120ec7f54080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d25e00029e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049cbb00014e20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ede58000a69000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000632bd000053080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024640000029640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005150000014a2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000a88c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064ffff54060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144600029e300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a6100014e18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ac0b0000a68c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027c000000530600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000106c0000029630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800000014a1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000a808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008fffff53c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000258000029c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa0000014d10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca800000a6080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000052c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000002942

def lh_xm64 : List (V × ℤ) := lmul [((8,0,0), 1)] (((0,0,0), 262144) :: lr_xm64)

def lR1_xm64 : List (V × ℤ) := dec 1321 308 0x1b646ead8b9bc5c1648705d90db97348d61762abd2d74a33b03e6af2f4520f5268d1a48fc59628f538219dd730ff05c9a122fe74b286263c7832f00be4dd35c8467d8bbe50fc0d6e4889a8b721e26626e9207351b52046f23e0dbaecadfbb5697b2a79165058f8ab8efa7e0cf47d94b95007e5a5d048e4963b75260d6406e44e7098ad40e314997ad7e65cae623cb47dd143000ed7d33c8bcfed36c00001739800000000000ddf6ca3a58ecb0351b2db94ab3c69d862014dc5048578a846d6f03e91de577252c7708dc425fa916e42f8ad6833442ac133c0476e459c21c0bc2ea2e5225984e74309fcd56c4e6b30c88b24a7e7e4c1706ea99ab5fe6b9d0947e3972228293234124ff00cdfbf97e20ea3191d3ee3c656e9a4b53f2f3ae989fa4907a5ccdbf33549847d85c89cc5a2cafb626f8005d1562b5dcb49f4965f4a1d7b1c6000a9cc000000000ad670287f06a054e2c2b5f55e0f3571bcea00796cfb30540e4af0f6c4f592b6fb2ddd309ce1c4105ccad0845c08bb93e0827ba2c5e014f8e2ca25b4277fd317fed04a65bd9da360824fd66a21da4e8e02db64e6e3ce4d299342039e79cb86d26c2ce5a4c2918d6b9dfc39e060528b74f2db2bd2e6667885de3bca59d9ca72904f15db871bf7d0bafb8500bcbfdcb76eab144a82a6e0a4fd3005522cdb80005ca600000000078188323418e2be91ae187052943f5a9f607f5555fadec31f716b586f906c6331becc1769a81e860c12b0578fede7858eba227569ae240ce794e27ac2f45c8695d5bb1af8ceb01ce6d775c05fee6add924a12ab8666ae077206d354c9ca87ea330502ec365bdca5dd14d0a7cc9aca8c9f032f3563f04cfb491fceea4f314e2976b935fbf046464200c135fb416c3a3f542fdd4ac0e459f7d1e10bb891b8002a530000000010eafc98fe832bad0401a6053000c48204567c0b04b8f0d0d4c0c9f56587f5f85a3feac37c9aefa13145a17d3c253223356bec8a1b8d39359687c27e37eceaecea63d9ae57b8db89e90be7420729fed950ac6a3eb1cf00fc8b49cbde50451da304b302dd4d363e238050912feff0ac153a8d9571768cb9e29c1d874b4bc9b0437c848a8afea787274853a1017c4cc7318fe1caa60bd2f56a72e55ab5f190001719800000000bf216319f76035237abf0985936cd108c3ad9c7fbf99705d1c50141f62d42c3a3fd3d165a1c9088938ba10e254e108d4a9d277fe241c46e8ca8ac1a74b66f99dc5e413a3252f44c51a37b775d208a47e112b4836e2dd5f40430185771448cbe44ba366cf7023a459b72b565d99762359f79215dc85a94d990d83ed2e923a6bc80436aec52b678b743d449433b79dd69410b704ea2b5da2b4ffb0b2f5ed4000a8cc00000000c45537bd7539f8dd4320247ba536f61cb5bc30f020cbf9911d7a231b0bb586b1f745c9ec0c1db3c50397655da28756229a02321fec24012aed5b23f2ba53961561fd348aebea75a66d7434759bbb5efbe49e35b1b97e78c74c8d875b3cbb5f3502f5e8a542a818a1df9cbde20f99cb5c73608c3459071b6f47c08ed5d5d416db6cba64dd0040b7a9ed7291aa6c30c9023874fcee0c3b5a2c0cc73c8315c0005c260000000092a0c20788d9e024f7da7a751ce7a4e4614e3c79fe9d5c5c1040cac126d6f96badc86474fafbee74fbd5285fb8efda5ff375a6a52880daa0f495aac0f6049d4036448da4e30397597d565545a50cb4709c91a65416aa713cd78c249c21227403bf911abacc37cfaccb680b9b0394e24ec8ddd54ed9c88337c3a89ef2374666851482a7714fe8e4a1de4c27900a0bca4aed18eedbe42df810e8d17c87c090002a13000000005a16142bca99d65111330f420bb3a7dcf873593b12f2e570f26f42635d5bb4c8969e6c3d951669dc79656701bab3837e298caf9417419ef19452cbb2eff826d82d0a5aa5f93b9ae5d84d49d0dbce1a81ae2930e91905fbbdff762e5c14c2648d9ada1dc2b6a5e01aadd40eaec30cbb69ef689df7ad047a1b81cea6e4cc9cf8ce4f03301f6b38559d8de189a0678872e133916b5f2b86217827a2955be1300016f9800000004c382ba18dbbe7b8afbd4f63de29198cbc5acb2acb44740cd81709ecbbc06404032d8375ebb4eaca9e647ad61bdd614c2aa3b0445172fd84cafda44548415b6585e037a4d74786b5803a9e53f08024c7dbff7175bfb327bc7650456b6972c22fc4d1f16a9c187e99fdfe8991057cf7ac5ba4ee79d6384ea35ee53a85eec990cdd7d4e7c14a19bf3e60337fcf79ed3fd65f3ae6ab524771f6e1ee1456d2e6000a7cc00000001c8190a98c7784548131eeddd7d63c171ec198d14ea7628c09b710297b892552a79720e2a4f6a08a2ac645f129ceddf00f89991180c02aa03d592a6f9b33d55defa1c23a6ae118cdac12a14c83340a2157a3694d299cc9b3404241e45d0f7195871a1523f770692113dff37c51dc4e9fb59ae877e9e3c4210dffca05780c323673fe7ddb606a8b951b2edac95940735b207b668faf14909192159485f3dc0005ba600000001d5a61756648505197e51a236d12690778434163a8f420e1d52594152faa0ef869ea5b1eb170768b2c154bf62547c6c260083e431be2420ff3f0faf934fae92809150ff53860756b75b30ce763f2e19e89321a88ebb0e7257993ef5e9f1aeebb6f6bf76297adf4c0b025636b0d9f581314c5f912ac36ceb216a027a5f2d16ab340b956c58e6143a686585b420c13cc18afa4fb312a24efef9109531f1f7b80029d3000000005f003737fe849346f74d71137e79bde51f56bd13c20ef8d0fc66575645a19f240ffc185afc969091863f4000acd6ad9649741b14ed71cbe56138262343169e56311c871d9409c8003997a6b3c31223ea0d27d4d22963374212a144843ec51020612bc45d98e4c0397bf320327be808d3658dc5df12373aee5c87d536ed5205c541ad3f505d119b10ecd99e9dca6070a65876fe8ddad02e59215b2e7bae800016d9800000007ee0e64c397014d46926c9bb33500ee571aafb8a2c89de99b3c9dca4e24e6096615197a30f4a30e5f055ea6206cd5bda909b0e37336fe3a3db38b68c84398741414d588fcc9f50e298a5b687c374589b17882f24e1761cf8ad8d82b99b4962bf2d9396d2a87761a204363a7c7188b9b5eea1979b132f8d85de1772bc40f963f318d78133cadf5af3c269a6003a66e3150f674e3b1fd0c9856a273198e7c0000a6cc00000000b485a0a830c040d7a7857b8f36021f644da19501aa9d45b796038059195f14aaed8f5dd37dc5b94d388d968e8b44b5e9b773f32341c476667cc88fa08b2dd06b7332fc677fdd030e8cf17933c2ccad95cb8b6cd48e61ae68b7924bc8fd6ea1a7c3fc63c45c32c42dbffeaa756ce53e338e859b9711b31e8a1a4149abca3b03d7364e8bf16993afc520fe4530d7fdf70fc736766ba6886c38fbbb51d08600005b26000000015bb9dca66cd0a7eaaf2dc61eed0f419a0f01fceb466c7ae18b1f673da6f1e209e9d089a0c845bb2a18492396c44ace70a52ab87f5aa3444c36615d55b1662e8f3c97c0d2d40b5a673ff1aadfd988a61a6bb9c0c3281ce9589400897c9a5c50c44d8058ac85607f44b5506b7601cd2f02ac2d29ac08c130dabbbab2b0d3fa99a7c054b3749a41a925026e98e918b53fac14f837d5c9d02700e8ce4562e30000299300000000089d33a9e5f8f8e4fc5b98acfc4914536dbddb19844c8e26ef87de94cdacc1aea2575ecd81ed862f3314230ef45729ae18e1f285fbbc96949493951b58097f40a666107cafb81891dccb477a148eace503c0e8998af1485a8ccb6649a33db2705a69ee8b794aadbbedb00e5bf26d524593e7fd3f76931a011d44c9109920a9ac787ba3cbd9605b39434b468d350c88c114fb5fdb5f7a4152b54389bf00000016b980000000211543046722f2190b53faebb3548d70fa516e69bbc0875480515281376139319ba491973806f7437bc6dc08e57d5f397461a1bd720a4e7f64132bc1bcbfff6eea102c359d6f77f5620003029602553971853532b0c0968d0cbf52220528cefbb4ba0d9b9ea388d14016a1d4d821daeafbcb08324d45141271948e97a73d5be0bba13d026ee797838379a3d1c6f6d6fcf963f947af1a935c1865ad828000000a5cc0000000001498b708aabffb84cb725fd668ba3a9b2b217d9ffc86da403d47e588d17406bf813a60b11681341780c74e150dc3348b2ef4259f2a9aa8010c94dc611309abaa047cfe195090de5835cf96e9b76dbf36487f1d4f467d61f3643dd78ad980f14ddd66b8b3ab0b53ff193e1a8f20e553a926bff04d47abea09bc8340afbde4ce307a80cc5baf4e01944c54b62df71501ccf6b845d80a9657272528c5fffffff5aa6000000001502e633d1b4bbac795c84082f8b2498b47becf9051c214394c3c065061f4275051aecde140a66993b095e4a7f8dc40acbc80607cba0fdc8129d5f9ee670d47dfda6be6e17f571e5cd8b3b1d47d58e391b23229be6cfc97f43a4a51b5b765444c51e492e62064d98fccd725fbd50acb52752b9a21f86f3f48582ce58baf0572557eb98b5b9390d69921353bc8e453786c80b4dbb7143a931b59482500000002953000000000009fef8e7968f09b6929eb11a0bb7cdaeb55a150a0e7d03da168221ddd1ee761b7dfe0d157f54373452ef5d3644f9f745f7306204643e5f80639ad8a13e5b0be25feab7a3e6d7d98bdb80afa1cbd953ba961acf3e553174ba76a502a9fb5c5e967dfa5682772077a5d4b11641a17a36c9d15576622f9ebaa43df48e66f378313fb8928dacd6febe33899fef3d924cdcb41b54d636f7044f628109a924000017390000000000050ffbc60a59c90d150a0af7ccf05e5dee162737e543497315b8c1fe0f0965127e352a9f168bcb6fe8c0b27d370e943af4f46ef0c6b124d8b444abdb718d0d0deb1a0320e8b88e2a367278f837141b382359ee6874fe642c66ffe93ee4b8fa635a3a4b9f574753da0175db8484feb10e0e2af03bf2697e45bd307ec76f99b98de9a39a279cb0f303fdfca717048f3bedf07a25d71657b4cf28fb463742000a9c8000000004a4816c45f0af7d65482cb0500278bc8b00c49d0b4b7b7223468ff685eb8c917c4bf371a4be4b6dfe206da7758d8be27aa6e4ddf2480ec61fe1a7355adf967e170b648f169acfec757527209896dc4574193f7405c80d24892b30f5a337978985e0848dc5e7ec3987087951d2694daa8968b79958d5627c12b798253090af6dfb67be08b5181d69568d640243bc29a2efe6b698a666dbaa47fcffb5fac80005ca4000000003669aaccfca54896a820657634236703f6cea0e45ecfd5e10906679edaebb02bd8343ff57caf92f17ec652636a5c331f2dfc0fe77ff26a129e676cb2212fae52267b3c39e74e731b271f151a7ac580377201ca9dd1089f4e585b5351d5c152b3f076d086cfeb10be6fd725f279d5dbf540fb2e5ff9da6b2734ac1f155331d23da04f1f6d996f00d2b84a0b42dbdf9d1c93d587c97ac3f5041e89175bc8e0002a520000000003004544d25969123ef50baa8a7e075c11a5ae714f0e3e5a103aecb68de49ee9564ea6307e4336ba5c3e7b9661d390092912f211c792d29f5128e3e89966a883f23a18f8b11bc4798a991751d50a9ca01d195e962c7d4e6292c2ca88ade8a24ca86d01f53812d6c4f3b9e6da1a1be2921f8b89f0bccdb3b147baf794f73a203aa6e4428c85467722559976a063ccaa15a268532901ea2cc30223ea6d12000013290000000091e814d57fe7f4880271f1aa6f3b94a38c847ad3a001745ea0e666245cb8cfa68c6aca79297abf7914b30367f976b1bbecd22c1a26c8c5fe3543c8a19026e84eebe38ee5bfbf707557669b6c617ba097e37e2219afea06e0db07c4ae45984d9e148ffe60b16c8ff7db34f926bd9e8abdcf15bc348ef20303f3f74e181a592ad842830b30d0bc224784682b5bae35f730246bd4fa9b7da7c9ec129a1cf908000b8c800000006f33a67b5642aeb39d5221a064653e90a67d91b3cfb77ff1dcd5ea39205f9b307cefa63214f255668a17f2ab576e0e967a80f4e32c9a6b41f066af0979915e8e4cd81cfb8c770b328fe99d475efaa04e15f3a91fcf10cb5c715a33436f1f8061f99717be2976b6ba032a6845bbaf49f398b556c14077254e6c45f99b935e213bf1cf919de65575d6a174dcd2adafcc30a7f4a267b40f1f9e6caed9e136ea00054640000000088ec2bec106a099717000956e85922a3e4196b8ed4adf6964547a45b641c0f35b196aa523cd491449410cb50cdb1bd00b40cc052cef6bb4d9398b36c15e9b695e25c1b29e2ec145ef7648d69bd72153bbe65245cc86ef3f46ac3750603db682f60d8bbc564b626a44d0cc9fd49e3e0f27c5e95404120443bdf47bb163987504303e6d1e4d1936d7a56c7bc2e535e11eb43645eb6dc4cdb05f34a54b9200000263200000004a3d17b7879589de6ebd97d8019f7185960daacbf5eb5da931f10020a7232068cd03f33d2308f876bebb3b43f7e1538d3617c0121ae7da591f0f24fe591fc13f25885e7d35d1de2881f3ebfae82f5966d4a1fb9ea23e09e3c932450d2d7e9921a9a84eb4e12c70ad390f26ead8cd69daaa04352487e98a65727af80a315b736cbc7a7cdeefc5174ef5a38f9ffdac55d3c13bb6167c55591f36a12dac835b0001709000000036592da7a96df9fe9e2ba594ccea77e4e6549bfe274390f294f3eff4ac26845be7f9f26854bdaddbc8c75031753d1546553abe715fdc935bb695eb02298f1745e4431847fb376c09513ef771f81ef371872c73101c60c12cf198a0d475a869b1e716f26cd513b9a558d2d61acbe9c61730a8e8cc0cf15105e42b3edebc5c4eb0b12477b3b860f3ce39ddbbcaa36f3db49b66a9fc7136f5a83bbc9ea629d48000a848000000043920c67e114fd72f363d8568b2a7818c512ad45d5379f0782b4c282528b1a1511d25220e3e22431c12eef6a5e6f39c356d6605c8bce0bb355c018947349a765baaa8ba23bb99869a6ca06599b4af7317662df443565e919fbc8714c3ff68f87577a6e3b000f32c250ea147277bf257a22146efe2b398f5f96232bf07a5680217575ce3461024def382f113690af04f9a499d6f92471ba5d7242ee3acb000004c2400000010b8d20a1e00b6f380fa5d90577bf1ec47df7df48c781b5386156a9a2b187f1d68c2626043a3176a03960c8c7e90c64a8f58f521807dd20f92f956028a96e0b23fda2f444b7b9b63b253d339b9c7cb5685558eb53497a361212a3334b23723e44c74d728fe128750fbcca0ef363ad3c9f5a4432379e168274a47c9a5ce5a639e5dc4e4f46484c35e799365cb5327ab9ec8b7e5b636533c53cb28fcf7847460002df20000000a6000ecf4cd1bba13e4391da3558548863198caa69be5076d48102745352a981f312891d623618e2494061dcbfac3f25d183794a23083c0779c7f8683382eff05d9860204eed76d95667980f6fa3193ca3bbe53945d7af01dabad60f58ea56deae8c35c916db6927cc7b3a6426f2620c5127309d581b57e0d10a00869466310ef04c731188f6da19a43ba16d95d965665bd2e3ac37f5080fe1b6ee0438dd40014f900000000ab757b4b45df15b2cc68dbd5add2adb4831b27d600507074d0370bc2b0fbad5dd40a0285585d92f0fe99113bfe8064fd0a001d2d805b5f5d84c74c74aac8b44dc745ca47ce130214425b85b8315504b731a5184e8c5f2a51ff2e65579670a59b7257830d94580a45554a74e373599a5f2af1454074b4275dfc069ed3fb5870213296cca749049611a07b7a5ba738bf1d6bf6b19b8d52bb0020495665ec0000097c80000001d090114a806b6c3d904bd54860697da21a22885546d4ea2b4b52fa49b17ed54c6a0ebe81fffd90699bd00bd88d2e59a1dbd8218a706f8895458a4c3c46376e2356b24b9029d20bf0e0a9d3122234d8d3403d382fd3c052828458c933f9d5f3c35c40e47a81fb9b7de6886e729a93af7b61cf7e6312609409982df77e3514ae19aefc8ea58a8ae02b5aa652815d016894f4d402c6bb5312192efca6509f1c0005ba4000000068aec8c5809072faa3499e35bf3888a7c12a9ed8955e1f3555a224788e639985fb5996d0fcde90dc34600442ef4b0e3aa1f6d8ec23f002faca671df5c7a081d2ce8c68614b9f01b325faa548703c8af85bdd136107357db9a9db006fe9a5ec7e04ef1ccb45388df635abaf9122147a423f95479b801f6e957b38d3c83d7a93dba02c906c1a2fc34ac994a38486d06ebdcd19356699fcd2684d721eeb345000029d200000000fdd6ef1412870593d3c305474b2d62bf954a37be49aa2014fdfe0bb737003a2d728d00b363588aeefc88841bc8855e4f35637f21d23e3091f4dd73d8597b7cf1beda35f8baec54a73375212d4fe8f897299191ed1a5178737cdaf49d701ddeaf0419de1e368a68b6adb80a102706e6a1c6b4d8690d340e2e9bbf2aab49b57f26c613e1b810a81e27af53e906a26a60452ace2fb7e290cc745cca1b184dffffd2e9000000013a1e2fa817d3382864629440a5c92eb32eaff3982f21cd4b91aa4ae937c9b0dc2ecc62a146986dd38db8c01fac16168d3db2a9661879788e78d7d5e04016230728b445bf54ef3a8d0b579c7e364dec5734179b9a5e99ff0cea72c2ec773797711ccbfac7c325d78f1c75cd36de168300ac01a622c80588d21d1213cf7d3d537344814e7946900c8b9b9b6ee286f6f307505c54345eb4c3c4ab0eb41758c0000b6c8000000296722eb22999ca65e66a8fb018b3ab339a58997d976cdd7f1e2b8d96ce08ea86924d63e4b37c76f3a07e321b0f20209a84a31751d8dd49f3051eb1899b33260728d7fe011e310e5f7b3f95e1a2574e4ade04d79e38d7317a976bdd198061c2761787716d8b6d8e4c663363f9d3ed56d105c914dc8e4a252f9212c006b77a2dc50da511bbe1f7c1de56656684741be5482687bc274eeaf91f040a0e1c54dffff53640000000bab621ff2228905c74d33b07d89fbaa6c88478d7f3679477f16da4d43d354521bde47e4cae4a82d669157c37a2cbbdab8f440305e70a62b82340a57ca1de160b75893e39b431a388da7e6433a61d801c012eb65f9b59681069c1fc1633ddb42af173663f4a56ee11d8e54244e46a2889cc8e7c170064908a50178e88a9436726bd7b220d30c0dab1873110dbe4f2d957c6579a1e3021a0afc460b6dcf6fffffa5b20000000045b9db20aa1b159e5d9b1b68ad6badf322e9ae4b5340fffcb99e289dbf8fe7d26ac61684ac43dc0adecfa49f8762ef2c814d09f3cfb710188a59279d583e91b368e4a47e1f64cca0d8036a1b05413cd32cfe0b4d6f581bc8dfd122b80e361ff5fe63d9d6e7264594062749ebccb5d7c078029f10b7daa48a9a44bd6a457cbb5e1a6d5d110050466bd766e0c44e5b2368a8796205b1bf99d2714b5620db7fffd6c9000000080cefc876ca507599ed111b3a92deee6d0a40f2ccfaf3b985594bcbe1e29a6ef253e606ed0b7bc81e5dbfea42c831fe8aae28b9c3eb44589b054c2852ac0a344086a0716bc59c003e683e5fe6d12b5c7c0e9f9e8428fac45766a881b57432b37001bd11e1e0fc53d99dd4fa76a1c0c99f1dd11cefd6e4cebd4a8b7b1265246ef3f0ec2a782fc6f74456f2b36eec5d47be70d602cb6b9964ea8fc14393ee7fffea64800000026a33a1e4d4878a86af10b97d905ad7de855e0cc05ec30e20b24d1963a34e67842414604f7d9b86bff8cd839d5f3729b8fbee2db7ad9bc110e1cd5698468e059b57477408ceec3d6e02cdff792ded45bd92a91a38fb3088df67f23fc9b17d67fadbdfca922b938096e15fd0f98b16d738f2a598758bc4121f18ebf74b880be067e24e1167524b22d7057e04a140ebf8482352b91f99072662c7044d1fc7fffff4b24000000007983add44d6ad806fa5a7485268e9603c8864b0822793bd03770aa31e3674cd223dfe93c5d6001ba9ab8217db1cc1f90dc9e4504146121f63c13fed81d31e3aef203cd8eb986cc7c5ddb4f490ac76f4dda1f318defff13b7cb477296ec9281799e2d70881b34186ce102c6bf2d5601222fd648cce0e1469cd20b8caa5801642ef963d92f4c5b3cd8677dd830ccf10321e33cda223002336c47bced547fffffad720000000b44b607f791373162ba8b69a1b64931a779226f9bbc0e67823e655243a5d2ceca3e1d72557904d8fac9a8de575bb3d71d3d24af858e788d78fa91f3dfd2429425bbcc81f8fa49f0fc60a7ad60e76f45ad582f48efcc7e2e6ce088687da2511c3b593c7bf09bde23230e97f600d6ea62ab6c69963739bd729c218a0a0719235f9ef6ded9f0213fbd73970eb2c64b25ce69dcceeb45f9362e1ce1a202fe9fffffd4b9000000046f748d50924cae84b45738abe197897539a277f6c719c8bbf58b3e1b4944796da375e573f4c8454ff9d03935c5eade86b02caca5ce22aab468ccccd66ad2bdee656a19c7b4ffe479c4edb5b13d16920a39d1ebc22cd992f436fca897950335979a5a5c2b2d2af6f343bc0a3b86fe8493abe845097afe4139254b5ceb3c3c2871737a0a9934bff1b05062cbc36a82adc502c4ab553c1f67dc4be8d91fefffffe95c800000000134f2b982013fbcc7ebb39d9022e96f1786f65c5fcbe6c9c39736730445cc6538926baa6051920d608bad933bce701427c04e34537f0fd80fbcb8e9b01d910ef64352e37bb87d072b2729d7b1bf6e342e3f72b7a52158bd42df9fa122be8e238ff904d28705a9ebf27aa38e62ed6fe6e9453f14873312b6920bb0ca4c206814d72d8bf95f459217b078f6acb17a3b1b0274cc17a89ecf1b4b2d639a00000005aa400000008b46c9de05107b1eb09fe5dbff0e5e856987b368a34cdfcdf3cfc172e9c3e13f5b067ad12c700204056f82d22221d0ba50ffadf0912c6434a48339350a7fd4369ea02545f341c4710ad36ac79d35f57a3cf996e5a4f92d499037d9aba2eec616cd3973b475afba86cdce82edc26dbda5bbedf1132de337448b58b62b54c90d8d460e007b4991f3006f858f4b447dccad35ba8d2d42e496372d4f8ef7fffffffa9520000000476c18698b69a6ae6f8cb1679adff246e436fd4796afade26b872a1d33910a01ea1a3e3ef0dd02202918837b8afc1152578002060e9e24bd0610ce0d28096f2ee832fee878e35a3fb642fc70d352c295708bc704a8610fdc8d61b4f8f4cbd2607d2936f7f57458fc06df52b18d52adbf2e17fa0b309ea0c290650fc20ac82291b4b7c37db5582dbb9bfc3e6704277a653f17af693581faf7cd99007bfffffffd2a900000000634ff9b7c3960ad7a562cf159554105c1b2b110abf278f6ab5c183204160ab71be35a9f0d5eb6d8ade222e5cc27f9f885f5b44e5abb69a845cff12fde16e51685de7296e2e981e5af45da48cdf4f4e8d5d928b314321daf496512d019be987b1a49689d4e1f87772c5ba7353e63ac2bfbb51d2fe84b0b5c5ecdab1c73da44f6f6b4976906853c3f9933abe5c088b9df618f54e920183ea858923d4ffffffffea4c800000003cb95a1388a9e2fee45581dcb2c540e0c2470a9db35308d0ec4958ccef42ede3146e8504b342f36846ceb14076ce2854ab0f42f9c3d78c1c472ca577c26b55f832b7ca7a59b7fc5607ed9ea324376ba592ec31efb4e1c3c87a2401baceba2dc005284dac8c73089afb10da24a272dfafe8aebfd7bb5476ee6075926ea1ad01db0c98301dec5500147831b6ba6f6362a96d8771aca6a7036401a7087ffffffff4a6400000000003540a66a8ecf21d0be2bc9c53385a1960e7e4fdf9e59f27c0fb4376891da22b70d70aacec72e608a68a93ea40303c2ba2116030ef480ccbb37ba22b77d31a4d3bbeb25509f700045486c51626c6de118a1a6c725d677060fcf58a0bd12091b155212d6394c6ae6e518d2dcad2a2859aba82c1f59987311e64270dd5b2a26b4848362e3107587e1627ed448f4fa848871ccf6771f40e1b7b42aaabab000002e7100000000001af8367fac141154b456b78894d1d17ff7cd63d7ca41479a41425ac6e491addd62fe2156bbba3fe550f635a07fc8a06cf533646bf713505d0e55109ba59c59fc501b6f854c984844aa28e68ba82f6fee11c90453fe941add4f60ef656a07596964082985e337a4e302426a7e46c63fdf0588d0eb6951e546d0a22d2482fe35da9c89eda85eb937b3a1823839d67fe0b012686b6b92e78c7dfa4ec1d998001538800000001ca57a79f6163cf3879a77f0ee93adc785d11b949cdc1a2f9ebdcff4e0fa3f953acd7df1d2c0a9c4566b3495245b27f01d0a0e4799b5caf16c0f45e89442d70df49522047c2f70919ce97a79f5688d9c5da31a3a3b83172fbc37a01bcbd61b49d1d377862bb8e11273626cc292f5bb395a5c951b6d1ad8fe850dd5ac062281440221dda9d1f08811af0e6d130a69226e91141c9bce4a5ffaef90725b7af8000b9440000000161e40367ce05fed653ae63377ace318e45c78b2c5b0839da7ece1936227af24330694717e75e5e380ffedbd0a47aff3931629285e56cd0fa4bc340b0955f58164921965cee22aa208e3eaec06e2094efe7e53b6a86e1a6db41c26369725d6c4574f701bede87fc7f06e4557a86e20de330e4cf95d2ee1cda7e398a7cca4230ddd5988d9317ddd5850937c7f79ff8f2f273f60a3d7f26298d165f98d7bea00054a200000000230b6af21c772e0edf2d7ff906e8fb1a5a75f50a1f4b7d44ff975053c34468f75b3352995f52f2b1c18f509a02bf47a4c6dd3c4b7d99bc8ebbfe866a9c3b2bb235e03c60563bfe938c46080e2b6324fb224106347b229b97db1434d0b4ffa94d9e4340274478e4b9d3c52cea9c3d5e052e4ceff2ef518d2ef30b6c265fbf88de7392c70e144fa0ba3a2958bc4b55f3b24fb9fca50e19e9ab6350d2860c00002651000000053d75047a94c9896d87d5e1cf55547bf01a980da2a094d512b8b62de4b0e6ad6817723760b221038a3df2287bdbadcc6e0b3cfcab994eeced3a311a4aa51d22b052e4a62fd31461eacc110c5822de60537d73aec0ebddc33752770436221592555518b60406e91e1917f23d20c333c3088407190dc90a2d509e9dd9f1b4333c10501f7798c28589f352fe1057a1380ce29136bb20b241133872822c826070001718800000045fc46c52a81ac5dbe5d87d5b6e821e4f52c2e65e631f1d44db9e8cca497357da767c9af68be1bdeb8179e13f81d4f8c53883f0508599de6d1bb357b7a0442ee4a1eefa72b6dfa968654b7348ec92dad48d18a2638b113828f122f69b0ac743655b28120e6353040eff5b259049a1f52c729ddc499fcec9cc12d9261112f89caa610205c8db5464691523bf4113dfb720582d6fbc322d6541a4cf5a27552c000a8c40000000a4bed16e9f077372a718ee91a92904a7cf210d1e7399fd5ff10ff6a2b1343a8e4c6dc6089b2956191a8a12230690daf5d22dfeed5e4bcf725945c83d93b1d292bc93a5b2b836da9da56dc7ba3efcebe5ed1d2cd55e61e7d5a43be2e6b8cfd06a472a229d71ea64b44cd59545482becb25be8e41e1cacc90ba0b2822aa298dea91e422b95ec6e25dec568cb666f28af172f40fd3cbd23ad7c8253b5b09c000004c6200000041a039668308be7cf6e53f12f91f44e0835befacc8b9f8e96171a637a6e6dc66b26c218f8dd8001a7ef7d0bfbb7ccdb54341b875eca5b1c9d780a618ee0cbdba64a105b70fe5fb96e45043a9f54087f3f3c4b356d711ff87a2a1949357b7f42998246d656d51f2dafb10c49f66f969db9de04f58b26cb4d126f5bd6669284ec7772683c37ff447ef7255934d754abb18cd613f8007680ffa479cfd87998100002e110000003528239e0460e5201b67ab306520450b3f0b857b98be12cf04214446da05354fb926cef6bce31ccf91319cea73e35164a1eac710a870d6122656b85c8f3b382c533ac6b2315414854fe10867094531ad612f93284546ed491b6ee8377cc098474079dce38a5283e82a30378536ce5b8630acfdf2ce9ef5e34aaa95586ee35d182f45470899e103b0fe441d269dcf7bdca39573ef3b2147d48ebfd79b966b480015088000000a990216d9bb18a5497bd35a31df4dc712a6655c477223448185fb255443bbe5853569d20a5fca39b54ab2ef4707968672768988e6a4590c093d7cd9a58c78c5b3dd9acd6ea3fb611a224b60764810e866b94f1b96551c650897b14fc1a85e3858c96fafe7d6ebd5060840f85843655066c928c253a37272a2bd1c1932619bea7288e479cf8794c038e538a505ae1d1cef9ec88e596b40d4a8218246eab80000098440000014d669b6076ef84776e488a03f98bb6e2d029325dd0f87e77c0d17326f8d2006aac2c4873f922e3884bfe215a2d497c0df7fce11c7b0ad975a319224346f4380923b06992fa798fa6e0bc0842e5ab6677c1ca23887061b76522386f2642e41d64b499290df13c2306d932928af9878b5b3910901631a3b05f8925af79c8672b6f78608e96ea57d88f0af8dcaa6331c1803c661353cb62f87cefcd4a32f43800005be2000000d717f93ac6affa4a7098555f603e3692d8f7395734fa1111f7f1880d027754e35c8e6dac1fd81e76dd1bbb42b3747a8b47ba651d1c0aad5f1a41707100eb3fc368b43a43b92f2b40ff252b9d462249943690af9735afddf85686df95dde439679c59bef95319f8a7c9aaaffc5ca8fbb14011b2184b6847af830c9e13fae3c662a05e72dd1665dc0398c1bf6cea5fe9d787b12734481b6f86c7cc5bd83ba8000029f10000003bc29053c87637c24f30a46f140b21e640592781cbb5b2b5e63ea320d60eee4d00a121c425a857518da6d583e1279de6cd14ad8f1df654f05897057ff15b55384993d228dbf00d8d6fa69ab8720b401651a929444686e9104ccb6ae5425104f8fbdc7b08e66362ee6c2b60874f6950462ca66ddedd26d8f4c11010f56e6231b7098808b41be1b33e7943bf0aec6a485cb16e897ae3a7a6bdec54aa261a90000012f88000003476fe355e16fe148ba9068cfd083512387085cfc8fae79de2a1e0bcab4ed376be247ccd02b675bc9bab1d2db830d1c658b0a44b643b0aa99cfe670fc446fed4622790446811a7a4bfefaa70128f770b9e2649e0d7f3d06c71823d18aa35376c8846e63c06465e57e10bec36a1197281af553486fd8b0f64ba10e802fd6c0617391769c9d18474a5e81d0265d4c04ecd2d22503954f6fb40602f8ded694780000b7440000007a47245cb849f889fdba33f357fa15a2702b77bfcc590eec50e6dbfc268b4302a0aa5934fd29a5a11523f3ab8ec8982667dcb97a505015bc006cafd499498e1539535b6eca6df0b2de9ca97ce7a57e73eb7382861d756edf7c46aad56972e83091fa74ea74feb5e71c0ffe6d3263632678bd3864bb430211ba95f7e8fe0a663164e9d99e7b1df576582616cdd327ec9e17a3b6164642c16c2f280ce60bc8000053a20000007b3720b88fc25e5d56d698e59963418b83089ba18ee0f996ca7119d44a14a755dced204f126841ce5703ea7b504307feafc68082334f92f232634ec63caffee799f7e062126f558548f373b4b61e87b7c5b303a1a1341a025bf907984a8cce481c0c2290697ae94c78b233dbe5a06c22aa99b0e7be964b2e3022cf6404344912e530de7af71354320f670893052c58c52dae24979ba14fa60ac409f676a4000025d100000044b73120314b76b58282c2dac20c91c449df395ef17105ddaaf26a736e8e71e633c20bf7a95ab8f83f411123df3b7660efdc22330ede20b3574626c86e31730a6a1dc01bf1f77e72022d4e93b1f59e528cb61da6b02076201114d9aaec27a0c5980f13d346ecc0b5968ba33fe71ed34f2f133d41980e1a0b56e9e6fff5eed3118d79777536b7f6b6fa831ca4394c4d038df825b21f6d5318b8c956cebe57800016d880000052f713419019bbddae950dfe0bf13155bab0443d7acd6a91bb691116fc4653f0f50151840dfdb4c9fb5a6f6e7daff85470df87ac582506c4a12d405a34891e4e72466bdb01917842ffd1c5c74ce1a98e1c07463c675f6b6860630cc1aaae154ada816ab9e51e72fd80a9a907bd0bf3579bf6a684acf61a41c6106f045b312b456f9a8998fcbc03896f0fc83436e11ab412411c73e48e09b00ef3fd4cd40bbfffea6c4000000020ce9611b3ac392b798923d0f9c665a8bc16077f25ff098af2160fbc0abbe84ab96739893d695bc959d51f27a3672eca06f2ac22bc6e4f755fd1e9bb09e9d02fce9a1ae2b3090049fb73cec0f640de67fe254b11d5fc0a99382a16b99a1ae94ec9e293db3caacb34a9efa313a69f838216e721c2a3128d0b5a1d404042a8ff9fc404518797951f2d7a624b0343220fb6c27401a665440ed44d7078cbbdfffff4b620000002b74edc4864f101327268e6a98fc5c61a4548558c8cfc3686ef01bf8ceaf1f23365c910dea8288a58fb62afeabc9c09dba6191de0b6f1b15521da8c95e99e8016bec0120cebd98ce6478a91017ebf7e157bd2c8320387cb6fe7bbb786096bde2b885c08a83a7621e83b8f2f8190619798572015496bbde144afb4cc5a484d1b886c8ee3f3cfd57c02868bcb4476e53eb1df546f7d29e5d8b1f27c234d34900002d91000000d940819594db31508b3e162661c0af923da2ad09eb47dde1b1f70402aded82456ad3ec90d20803d725e99bd857cd63aaad07cd2aa74fbe7ac1cbb2baa78bcd05b9c71f7ee911c267aadbc0c663a3aaa471b74de519af2b8950a1fea6f70e4ec3d9e4d40587a02d2c23e7cd0383da218b15a51f1ec42ec0a02d92e06ea8a8c84e130f3374c524ff8bf0d58398e39c26cb0a7fa9b1cf31908f755aec4a28ae7fffd4c88000000c968cf405877ed4c2c94f46aced5aaeeb9191f6ed6ffee527d4ba53815e68a15a09b930b7b8c5a6dfac2c77b747f156388c7081ef122e093bff5d34bc0975e08ed8baa2a780277d62ccc7ddb8150f3fa1f81bdb0badea52c0f8016cdc67579bb154d3c13af8443642d735ab3f9d52f2b108626c1fe5ece874d2e9af03cff41e5f2543df14c879dd253f968dc93fd10e5c2433c29724b746200f7e7ed2afffffe9644000000090e4f8d1e8e38bf74c3ff18d0ae10e934c9666718a454be5cad5cfe7696ba0aac1deedc3ba3ad96dad221b0104f59435939b38b2804dd3bd3bee9aeb460903974dcf8a5d7c30ae55392ffb7302432afef4ca5ac3d1a68873fee4cbf482c5183b94410e520dbec9c0f7064f614a5c9043a6799d7d6095ad146eeec915e2bae973d80ba6a943ef2362885a1c9e76ba9d69e47da0ab9a13831251f6c225e0000005ae2000000a027acc41dadb26aa3ce53e21e69dad9bd810ef8177f00f15eb50e7ab147cb1cbf0c5e90d69460046805b9729e1e5b42229712ef485fc6c44f108fa4e404894902ca3599e95dfcb8c0861a36f8be64cb0f3a42ecda0c2613b12ff5748c07e6bf750c19f18fe31bc67f90205fc9f532fb0a097ded2a2626309b3d4f7b659838081e20374f4aa1968bcfe8b4b0421cab881440f155bbaf10ff083da01e6ebfffffa97100000016be70ae6027a1e7b67d6e01eb7a966fa74091628148d3e0ad1be49bed0b178105e1aaa0a96accc18cfb74e95ae0320244fa5066fc041a95cbe3e5a57999a79eaf39b5eef1a090015b361c17aeb32c7a8d4e77cc4534ed13055cf22f939bbb669e71335c9a50508949617210a960f7b338a5b3a3b1d198b6571996b2fc9b87756f1515c5f3edf9e9c18ccaff2dbfd8d09f054c21bd54fc8e353c055a5060000012b8800000000fee1d90b4107c88b55a761fd5000954035be729bd504ccdaf659b87d1ffbd381df326c8f767ee4a2d9a266448a4faa3a650d5191af39df0cfbb227314b97ac57f78ac8794500bf8399e8eb8c3dee1e3fc1250ab5084f9c23f87d4b56439baa2393d72daf64ac2f74d86088ab3715eb4d3f873dbc56ef70387cd8407ecdef7797ebf9e0ee9965538b30984e78d1a3f6486d286051830476846bd8923ffffffeb5440000003c6c581c629500f7e7214d7895eec968939eefce99c3750da0c0b2b95a6e9fc670c7d3b70937fc36f103ba3d1de146d69f350011fac09a7e13ce53dd2095233d858bd0a08e4f3f58bef51d532e510425c7b0b4329e6e70a844430763c9556616db141a46161ba1c08e4a488efbe3384ca2d9440e55e70057b3fd22003a89ea81bbf8ab9f86ebe327d91872d212a4e3b4ba78ac733f7f72c5fe2044632000000052a2000000523465698df8f2c03f50e163d2210525e926b7c37f6ffa5c47398be4e221f4e11a3a8560d6b80305353b8bde61953413f6713c0d3fbafbff7c0696eec0024465808fc225e6040725ccead7fcc7a6c283766ba6ed9038aa0f6e9f4e01f57085060b73a81eb0ad4f17ce9694c577f1d91f3b0723d499119a11d900718b1fe96263d8c08ea5a8e9eb308018db75feba2ea1e1bd5e9b990cfd5a8f1f5afaa000000025510000000ba35f4388eb954545619444877fd9eacb2f0bff4266a2ce814cad5dc7a95417544a49ea391196d64608016edecaf4b1fb2cb212ea1f661b82e5e439c06aed8a3b0116dae975d38ea8a2f948822b4b3490f72c4fc5ddf7a8a99d834630455de6d149a426f27b1dff732bd983d4fae2d277f396b9d38cb54d31c1a0d55939414f0e929be4ec39d0f73f40e24ec9005c82d6ecbf351c2d757ba61232f6000000001498800000071db88e4a03e899dec20537dcf31d9a56c4533e7b03bb087bb098680409d7e09c64f3968d01d886384c38c58dec28b9ec0bc9d944f3426b50573b6408c8941315f189ba56838f9214edd8971e3e7e9d6737adda173274f17e503833e439d15c809ab91a38757b02296bf9904b0976369d447a7b47f3e5efef4dc728f6f24637ab79d5a381b1f6026615d369d90da58fdad5df523b879265b83192ff00000000094c40000000000bc39d849f254e1c9ab72858d8ddb8d4114a317199ecd38e1fa53213ade7efeba89ab36b43bffb29d8bb1fc001789446807760e07c7433aaf7fbd628effbdf617dd72aa88d7c5d7184ee112c7c2e026e4bf65a488f60bbe7b811c483ee731e55d11fef53192214d19a9dad209e71f8702f6a59d804e5e5f77efabe95f35fe576a1dae073558949bd6817f3f0e2d065ca3f30cfd99f099cb54905eada000005ce000000000005f5391f059c958a0ee20cc56af05d2c925097de29425878d1a2fc4e26d2181e97ae13d7ca133528cc0c876b4e2411baafba3f0a2a4e20d8fc1f4513e4c961f789a575037c30efc37ef2e5a5b1d558ed8c61bd88e51eb4a0630b8d705da978fc1cbd601dc753bd2e1fb1b0e256133e026003dc0a24c02e0561358991ed70e9aee294cf44cadcd75fd563cfa41f7c737291c086d322aab2f5fe57089c250002a700000000070795ab11247d6ab099100608f0454f6217b4fe3a5240095ecf920d7f7fe6e33fb3292a5f50cb25e66f2c5c5fe77675b5f989f28116fc1234c49f301a56f61a4530eb9ad3619eef3f623cd2c0e073c5c4ea4b0944b28d185ca10a4c49c2dad889453d5621efe13f5cd8d026a8a3707bda4c5f3467db3c28b8e2e3a531a967e6f367a02e8dfac26acf08d81549455374dfba230ae5c2b0aea44ad09a095d0001728000000005ad2b50221e10700de648aa0660e064471ae1138fb8d72cb37c85bc2fc069db8de121a8a6084b2083e6786151aab44ac814b72c59cb87689ff4e86b7a066a0e63140c99e3da2334e66cbb273d29c9e7abdf2e9f8677c80e16a58f21490b5986af7fe7238e4c89aa53d29a7ec1f7910f611552e343824d4645f2e44613ecd2fdb5cdf5e72fe5644bf07abab26e5c219947a9b1fdea53febd1a51f4624c4f8000a94000000000bab243c7875bf0657e20fa844d53d1d62b778d66553c059eaa8e73968b2d9386659c1d6a78799c8df992b1d26da03ad571c3e61a2134ee6407d05b942989b32d6f80064a67fcf4cfb522c7395f9717f539274f5d933a9501d9712ae333b64a963f95a0f5b165e3972a453a1cabe33cd5339d9dce615f0e11b4af760a29e349642d6573258c5ecc76d969e37f140ecb00594d4853410a295c9521aef79000004ca000000015699fd704000b212eb831dbad49537ad4e8157a30975dad6231e1eb3987906e735f3f1a7a9891b9b4edad3aabe16ecc8a198bbfe5baad93e98ac6392e8a9e73826cf3390364a32c121f53a71f6fc3c824e84e45171a40c84b1997d1d155ef394d336420e80637d2b1a8608cb57916ce8c465f3c221b196c71725b2a59566899c598a5dbf20766122c619de6567d713a7922462c74dd0006e5f7c26b1dffe0002e3000000014638e8237807b50fcb683b951a4220857e9a0a20034a25c687b51d9201cc0a55e3d4011769dfa64ffcb5abd2fe1376d6d76de229ed7bda6f7adb941ac50931f4329ab578e1c7da31f25cafaf5b368fdba6a34b014043ff92b877bdf4e530495597a5317ccfaedacecc5ab7ba51e6c68c4bde28c0a786349cc2f1b5386b1aa283c39b57591b668bb942c27741f9c7919838de38556561b4d740c9e73f5fa5800151800000004b84f146f2ff3a4469bd9da02b6d195961e2c4dadb1ac1135af8e7a16b831674c556673a464098b1b1ed59ca6d0e5c20ce915db4e99a6c42959607653d6f7e5996f2257acc3bc788d948400e956f7dd9fcdaa7af3bd4ec428320c61298b1887e18e0116a53f15e37db12367a2025b82d7bef31e6065d25c74661d59d53d99b105d33409f3c9e4e4a2b10085cc9518bb769e1d61615cb9a59e1538cffc480000098c00000019286e967f4289dac2d399e5246e09a58a7c74c91648582f1fb479965dab520e2396037e9e67d5e960bcef372fb4b617f4d3b8e954d62ce6c04ff15c4abd47cf27cca75a442f06b18a42a4516b4e5f6138ee34743ed14adcf9e1a4938d2ae31f3e403552f3358f209c09c4d042359d040967db749c552f1c3e785d696f3493e794a4271635ae3c5b52ce57cf20d944e73f951ff9e19aba78fbd53cc0ac92100005c20000001774c65e03cadb4452e24159c17431059197c3137f042f1a0f98eef98c12c7404686094464f63c693de25076c4006b79a2c7308d7654807a52131732c1f0a2af8ebfe4076006a230678ffd4b4d1931e44bdf0e297041dd2f20727744266298b432333aaf069952b3236db3a9a58017ad5de6787731a4c282ee4543b2643bd7ac0f79fb03ac427fc794b923ceb1f346edefe4f1d2eaf113a54bba02bb2ed0200002a1000000079b4dc7d7462ea39dd4debb2375b369e541190950962fbf1fe7695015905a20e4d8e8a62409b6da9fb6f23e79ade5bd5c50bae7a985908c31c95d6ee9306d12292af2047e66343cf85ec204748eb58cdfb2f579761f91e613a2587e6801ac7b18c4205e10b942b32836ac9a788eaf8791aee59c3f32583bbda6d8ebfccd9d476dd4e0006d55ddabd609b7944bee27883387e9a4fdb1dfd73d2fb7195f43c00001308000000a59f16c8d6a55aec0096b734b95cf32d7d26b6ec9734f6a13e3c67a516e0a27b5403deb14ac45b6f7cf0b0e116810237984f46ae8beaa4febc6dc139d0e05223e63c3a3f4005e5a0674839c6f7666e4680ac856a779ec7d1db305ccbf35da7f044ec2d136e17863f32c3bf6b9b93a5c24e5d62f782399eaef34e32da064cd5246d78960a2b31464dcb2b296f2f0c842dd337495edb91673136ce98bd5ac000000b7c00000077a9fbc3e8969467da0aeb5f259f3bcf2fbd2ce05e1e3e5f809e42444348057dc69161a99942222249cdc8a513ef86287700501afd4061d292f5fcb5f15faef9c72287aedc4f7143cb56d01aaa20da0e804d0de08ab75caa9bea816c5e1b0471aa6700b521ad3097db57d3c7858748fa383f06b5b517019b5524b45f2049a0dcc6be0a6c5be9464ab0db5c732a4d0f9d06928224dd17068ff3d50450abf70000053e0000003b32abf67fd34f4b908eda1c0c3f7b57941c69a462a52838a856438e723709ffe00b8035059a4ada28b7f4c8a48f5a3698d8cf35cf382d107c13131ace684cd2cd3831ae7c7a366b266775b6c10a4c78ceaf735f4e885e0c41cc6c1e080503bc0221849263972b1861f2887815946e718758c7fe7d1a7b850e8ae20bfeb9f27cd4c528c86f64e268d1e7fc31f86a55ecdefb86a737a35dff8cbbe824040e0000025f000000210b63eb11b3818f2171dc5f136ddfbc8c08af8651a5df2ba8260175c269a739e8ca9219333d5fe9597427853ff51a5f80be1f66a25d5f8e14d77ef03076df9559b3219827dada744f1906a8e4a6ec2346ada3eac79be4be13d7053e21d1d457c73adf1503d8d031e441f68e23aeaa405689857560ca24cf505854132b063c57d38de0eeb0f7f29a599fb31f5ede78547b9d63d7f36d0e8dbb85e02e7a4f5000016e8000000588125934a11f2b598bbd0f6e507446487b95dac4e709ddb03aeb194e9b5c6c89a60d77af2672ce374dad6e2ed14473181f5cff268328858b8956b8295445f8d031523e4a3f6c04e9f66f3e5fdc707e90b337b746e991785b364d1c3d3189b7e28484a351fb52296093f24ff8c570ea81d840b7e76a05cd3521f2c26813daa0ab4e1afe2b1fb33cb53a0236f69243ce09d31821ccb5d8245784e7906d26b00000a74000000aa0441236e4cd80ef1605d94c60fd83b684e425e045b98665fdeaf006334e7c0664a6cc31c98df1ce699456bc65a26e6150a0173b06940e3762cbc0c5b8641a69402b33370431515379ee7e9909344b21a324f4a44ccac92d31fbb1039fa8032a92588ce7ad39b37d14cb6634a7e803b346fc3701a6084992bc016005fd364ad1df9d9629e1ca9482406589e35615c00d6442b5b1ed06dfcda58c12c54d8000004ba0000003828a3a8bb7f564fc3bc04c067e00df33a0e5c018e268b81e39fe4f739b7abdee84423243c4000737a70d5b05c355185ca3c435c03158a5366ab0a2200f4acc9ba6380a3f522057357edfc8f763fdddf6c7d9074c7209cd7939d1ef1dd9ecfea38a6d7ea4c2b2d6a2a83c1a6dac63161cc07507c502e75d09098b0eb98d4267301bce581fa43d8f4ac9276a09f1ef9a24c3e59a105e16774ac6f9bcdfe46900002db0000004155dbcd87815f337b7fb22aca497efbba6aebf82d7428ba38f7ca5d602067af6fb8ff27050dbde75b8ed0db3418b5092b676f1564359f88c7b5c809c58c25b1df541a86c8d68e9b4f9643e565906d6d1d091d76a21e0b543ac5a9a06fd40a5cdb287d8d8d7a0e8d0fe3e1732e72d727835c34c78e7cdb26b91c61dd9824e387ee53317e00d767f1341a766e40c4207946042f1b498f2ec7c21b2f184a7e47fffd4d800000015fdbfd4f40d437f5e5d62642adaa56ad6b5a6310bebee9dad9a0c929d798c46fed95cfb8264357acda93da94498e52907c73602f578bd63cad92c77016a8311f0759c628a5ca9981eebc04bf6520cbbfa7661baa26b0464c505e6bea10dfae909e5e01054b1aa748bec903dc72765028c1acd8247410e8f99ce1399bf3c221b255d751f0fa44ca782c1ded616bcd4b23b767fad6718c76958cb5ae64d200000096c000000304c8cade80469f4f6674c5121b0a48d8c7004cc1b19da74f8eb19f617b3718f767ee60f90dfecdfe9a605df02826917b3b0ab8af8c2b54350f17693ca8e726561aebef7bc40ce93bae2b961745bfe8c32d3b0d655d516b160946001e97d4226537aeb7c23c927ae73aacf4ddabde0ea2722b43a2c1bee647c24a99ba76f225bf36f9d7ff6e439bcf57e951e30cabd9b8270dbaefe2385a690b15413c5e8600005b2000000ec3d3e6c322e8f3333aedc768a467f72083b6267c9a523d9a1f77b32ef993bde7437419014639202901b0867eea2c6578ddc335bb31d97e7254f04312d5b8165b19e1f07f7d0c688efb9ef71a87152dc8a1d19e214ac11b0367617652e8d5fd8b890121b0d665bb31de68718891a28f903169e8ebf7f85b7b70dfc0f5b75d9987e1c166171e9f2fb7c6aaaaccf019d7cf35a552404a397fd3b579732fbbffffffa990000003a83bc85c9ced384a6eb928c692abd299c99c1891717b19912f9410ce35595dd5467650fc0e126729332e1d505402a62efabe933f29f23379e5e1873d31cd1589fff681fbd08e5b34d90b47df2a1397f86cd4a0124ab93b7ed09c2618a3d6f430e188cda782b7f01635c859914c4ba9537d8df5eb3c494028daa7eb63174b54eb8fd62136d15698ccdeeccffd4084f68f69f72f9d2aa6a8f2ae4a1290b15fffffd2c80000000ec5ffec98822b34ff707e9194ac03e048123cf311f4cdee4036bca747e8cd2452e0e16db109083c80c07fbbe2ad506b9f38b654dcf58dd0cfb0a763715ef2eac5983d7056dc18e471e645cdad6094d55f7fa0f1848fbc3b40a895ad93c6b2a5f4dbcdf4aa1a4adaae552d79c189e5b07144866dcd53e8da0ce9ed3c96ba1d1f196fecc795ae904f413559d83ebff632786544e61495916e9e7237af27c000000b5c00000162398e0a9387ea882c53b2f30dd23c0d35523b6dfe4ab23a3249da99be70c309aefc49c27520aa869869454df363bbf082446974a765266b4f24697b38c0e863436cdd7a5d9a09f74c995a4e77c613266ff044c7db0df7bac8867dbc92425e6b41a67eaa42e8921fcd4155ef3e28687eef5f2a2f1ab137d59ffecc5e3dffa39480271f15e10d10cd10bf39428fa123d52a9e171354d5f568f93b089049d7fffff52e00000087154703fae380e5fc093939bdd5e18560875860d11a3937e97487443516077e6d5acef8c8753555464639903a0ab53ac9d6e797e8d30b6d32169e136f2a5cb0e7f75a66bd67a89802262f2a729691262d146e6194a2c949dda8707f1eb73a9602ffb527a5cc28bcc487f711f29ff13729d19072eb0533a197f3bf086210c99e7365d52b3503628bb84e46a79f2d8eace4ac9a8b935fb30bf15640d879f3fffffa57000000002357080d9ef9e84f9a13fef0a331890ebdc136ccc20a61fab9259c9701625494167b6a67d9dd30a153b5f8b99fdd2fe7d050698d59d9dcc3ccd66b218fea57cb783376fcef7c9180da546fb083fb0e55e3e41b0a45b2a250ddbf1c14fdb27e08da22806a473b2fdf740fcf1215317bcbfbbcd5109939b95134b434bd8a92d6c8ae317ea4508a9835b3f859965e32cb56ee53add6f02a7509ea8235bb7ffffffd6a800000101befd7ed0112fb56f95cbedf009b415101657952dc8febce1fc4b1ac800b29307976e608383fc4b66ca37e360980c2c3b19c7902d779bacc1bb975c5b0ac8313e8c1e26ee81bdca42d1b2557a0b8ff10f3621439bee01ed0bfd263f2e73367f76d0ce79a85ca1035c49faa2d5357576b98cba6e0737a8bbd7811c83171b4cb3325ccef357835d4a0ac7383c2a0e3f039cedf7e35c0ee71038236e2827ffffffea54000000805443ff351942f6934cc1226bf97747419a7f98f9cd22c9396a1abbb5aab5e14a5bed781c7a2be04f68ee089043be3b7969c3e086be3b0b78a62bbd1ebe7a006d4f7a6f305bb0da3797f8feb47882a520b14ee9e1c3c7e3911d245174d9d181a39aac850841b4f656b2dd713212072bdce9dbde1d43560f4a5b06b5391cfedc7826ce290d07c5d87a5aa5ba86c6abb7faf2ff1f687526d28953515b57fffffff4aa0000000999fb648428c18c593d4d85562fe094e7a069e5c9fb131d9112756d5e5218933f23b02e08ae82d72cf9cdfb77cdd6ac6f3812e93459e7704bfda9160b8b6a5ed7141941670134ef4b200da89e96ead82acbeaf5033d85eb25885919e7d2d3de6ca98dd354d8c58c589dc6a65c822e54095c29261b541592e2a624b00335a2ae059f5a367616193260fbede765d37f858ae9b7589da580ec690236d7bffffffffa9300000005deeb7563766cb22493444e16489205bac85e46bf16471a32d81755d021b87fb439af5c3454b90854d87ba2fb7c6e662f89b9b9a5af16cbbbe190ff540be08fbee744d3542c89a55144391645c05ba841f455d3ecbcd3ada1cefb2acf7c7fec507fa5826e941f14fbc5e1170ab49b2041bee50c1b5c6a7f8bd35de8322179eded77b6a6e49937c1fa9ece6a8644dbc9e156d83d711ca593eb28e6125ffffffffd29800000000001f7e84beece8e6b0acd46a71d6f277230d64a9149f06879e8ac2b4058125e82491a3955a9cbd4db593ecc7088a12b280128c5f1d88078a61587bc3a05283f684c6971f477e75d799a519251e46e22dbd80d4e6e2a9bb18901b7997b92980719a0cfc3686402019d85cb8d3ac6186d45c27b619718841d3bc9cc925a1c299018cb33056b6f73b9264ec20422f6c55fec52b8b79ff7bec6ef617cfe51e00000b9bc0000000000ff33cbb960cbde8a2da4500d56d6903375739f4d7c9931ffa23763c15c7cd8c755e5436b53df2698e54e8968eebe468ffb7148a11a82012ed8e0a0830f3f497ea17a00db10530d687bb0501e970bcc7a9bc1a8f8e443a3f10df5968b204d5a894a8ef09c41466908cca73c78e38661982699574a66c6796a667ff676713e702710127b073cc6c1f88f6e9e70b77e9eb3b39094460be26658ce9f8717700054de000000014a100b69a501c6427eeeb3dca0674b3c267569d0a980dd7adfc1b531fbf163ae05ef9559740153a1be90614b4e81b00a5b8edc2353e1edb5c38318fc535de294a39884188d3de4e92d52535fffad03bd984eaeec6226c4194a66d34256606303e4634c1458a7f81760cd6e5e406260a9eaae99f48751c1e535b74fc98fd58948c2696c1d7ba3304711a5cbcbccecf86aac3c9b5b87c314b4bf5f4a1f13e0002e4f00000001143596d89c44edd555d0f1cf0ad9a77789df17d8a2eb2d143fe8ea782096f1888cd9e5dbcf531620a8665a3adb468f885ff7fa83cc3c7f87835cfd085df7be76de1dc432f91c881236b0014dd60dc87e1837e3522b58de4941683015aa98bd3681801355d1b383a99d6409ff703da987cb33d7ec4a1e772f35971c979776d0d4f73409bc4f1de58d408af29696848c8de43574af552a8cde45f67a78ea5c00152780000000293e52ff99ad10adc450f21c0501cff72966aff0f8aa71240ebc0c4073ad49d90f9aa37abda21c58856c47e303b07a7b3a56f3089708ac9cf0d20dca64250fa1fca82807fc00f00b44cb81bf30b079040f3e047376dd3e4d1679ce1a71762839bec03fef6f09d44a3fe100f6a2c07d2305f7f390cfe01165b905c152588c933b5cf262e57a2de5ec5e518e3b44a1dbf094886b25b66b19a3f30ee33b1e00000993c00000028862d002554e08e7c39fa8d89dfbc2399bf75b44f085865c25053c0ca93c414fc8a340eb171da8f5777135742f4b854432769657e168a94fd4c4b1fe9110eed3b692d2ea51245073286ecb63246244f76823c5772707378add2f10b1a91e29481f070f3979a274091ebe0f4ed5c9aa62b13adc1871219328bb2ac41e47a5829e0bf1133f4a35bb9cdd8321ac4351a9e6223480d5e3c745b106d4e969ca600005c5e000000323bb83adcd8287291e3c76f55a5f29d7039210cfbe250cad71d1debc646e3b79e5b55feb0225169484cc2045d2a54c4d52dbd857e663a4a4ae41653f2c785830e3ea58f3f6ef491090b4c005f27754ef4b22b36066c084b944601de11f2f496845d9413f54df0870be93d1b6e0429253b3b17353391a6b8691d0a82f40320690eb8a6453534d768e1fde01aaffe0402379a1b03c28c3c73a1a4fb7f948500002a2f000000120ab2acfaa9b56f115cc665de318eb57b7657c3d11127054dbc23be54f98c3340241008d17dcac8d9e06f1d6cf0e1ecdbd84cff2afe85c4e7bd0cf5132f6f479a4deb1e2a88d480f29e34a1b4722694549abf3916a44fc9f4992a3d450880704d62604082cb80546627cbae9edcb45ec6f52944f1f60da88e7f4a02fcbd34fc1b57918e778082aa8eacadd9d862d36cb9d9bb6d8af0fb75ddc9db03e93000001317800000519b997de4cc1757292e6c0c66b576d4a5b2ef0c55260d75d218bfe7235d56de78bdf9d6009fc82c08ad7427a2df240ac1736705905998cb1f135c10fff8507f1c5069ff04ef280aa9de7fdc9b245d67c1ca2791a404e1811f8c73b609432cb08feded9f598184c01f08b9332a1503f9c6029d010ac8910c4d6f826fb28aa898ab5ed8e161d469aa6d9454c33cb1ae2417735cae3cc0cc0b36d7bde8292a40000b83c000005d28ae237e22ac42664c2cdafe9a264fabe66353d51356a27b42796522e4a8312724e7c6348342fa90f4eda03eb1de361693d8ba0d354cb6d392cc8f453fdf4d6d1d8b3c825dba586f163c63d948462810841942497438ab11d965ffd0bf796a4932bf82d95f41caa476a34ce80495cb7f9bea237a745039be2b15a199368eac051b1d23dbb2d5770a0f78eb94c57a0d70b82826b69c2ddda42fe1e87142a0000541e0000027aae54de05325ab8c4de96eb84becdaad0cb24b9294cc65579271670fe2a1a81919482f13c1d8d8afa48e85a75e6460a04654e45d8dd63b79322953262f9dc4866647c893befa6147c3bb75ac46231b584291c4dfdab716d41c961780e946303f92f915090ca20b3e64b8073698a86bf67bf9769486b31cb72d4c52787740915943572c4004da02dae73711982281fcc20bf8b4907483b6d5c64568747300000260f000002b004cdc64c89bdcb9c3676a9135c6ea3c617adf60b4cfe75e9d7833ef3dadc788e82a56276d2124d988a3a71decac1e7b5998839c35bf638e3c5805fc6c25df84862bd7ecaf4859430d008df19d020afe083f857fe2da6ef37a0c14fc237552ec038835eec515fc3c49484abb897207824da905e1928774b26e38b8cac84b9359d1db724fe1d8f48fdf0f7d09cc42dde27160f4e2cbd9c5bd188557a22a1000016f7800001fff23de888050d4f617079b9e58af8a36e3c293c231e8930597b7dfc804ea070437f2b6e2d6cb67d67325f1f04c76c6cdf64c4042011541851532978f3b556a6df67470477ecc30a27a199e79c0add3c0cf3697d01c6e9cc136902cea5ff31e1093c6cfedaf3e437b54ffdcc5404fd8b9089055091f8282682b66a1e287137327532177e6239eafd6a90d807c9e72dea5a5e3569bc93610bf4c8096b152380000a7bc0000181c93737c63c3ea6fc67518a57f6d3df399780da36a58a63370335cb08e17c49105b14e270c8fb039c8a20b7da306a019db4a9af702477f62e6bfe6e200790afe457154a3f13771a52f01801c47f39c1674587d7b4cab271074fb2c8ca7e3a5dc3becb6c62c89151ee992bbdbf1099294a2ceb10f7711ca6cf8ad45e8637862ac7dd002eadc6561b8a254dcd48143ffcffbc175699a49bd49bbb2840a1ae000004bde00000a4327a34dfa8850b1fdb9e96e0817100049e0777dab401ce6ac34416eac4aab04342b8f4e8569f7c2c134a33193a264fd084c88e287b0dc02ead588c7a10f32004b29eb0371eb19a46d869253f6a4d054d827409bc07b2d078274ed5f0803c52dfe2c85fb1917cb991ebb9ec69f2c740c185f854fb440938bc57329486e64aa4743f5645dec78f09b0b529f85ea0456a5e78f086db0fc8a0125f93605c85000002dcf000001572debd82dad81a66a6ce2b63195d852ac24e2c9d76c92a301ddc7afdefb37878631695834162681c119cbc1b330b7f2656e9548c8cf8698efaafa22eba87e3d4186acd92f2b00075db5f1eaecd30abf727482ee8f96157c533ade1c781111d1a311d0bcce132bce8e676f533861f7b59db58061388984fa0737ac4c57a7117617055b30c04522ca76e491c7e4df3133cb81ad7129ac61d83b9b61159d7effffd4e78000045e598c3440f753d12893488f6d15de5a5596d01760243c1ae05bc0fe7b83047ce21f57eb3571126e32ca99a1dd2c61389a4f21810dcbb4cda4fa66cbe216411299a523c7b2b7691f2ea3c013654b093b1b869d34b920d9deebf994204e12c3a770faeace8ce55faa7c959014d68418054da55305fa96d60c4b88918d74397a269d89ff182acec61812eabab7c0085701f983696aacc77d198cc3c29e7c8000000973c0000141e67f6181405f14b451a8537e3912e023b4a854e9a1dd699d7c77854847f459c13414ca500c9b71dff8be42f6a2868f2be79e6c0a135c7249df30d32ad49662e98f7978622fc0517aa0f275a9b9c1aba4ee07a89c381d131df76802c77a3f7e33e8b614ff7e0079428d258fe1ce3dae0db2fd12a0479cb84ca0ca9087ce6526d5ac6094250b041426f41c79af14f38d9ca532709bc9c0dbde41fd541928000005b5e00002de3d11ba6ede4e24bdde7fd4dc03c03adf75252d9a0880bf5ea781bf8ebfc806ee67520cc21b1163c1a48724e8dea04b4ad8a8316c6a07396957ac2331e9f7ad8910a7867c07119ebd0c1f00d3d31dc3d9588e6bbea38e49b0e8324a24a0a9a7521621c58da374e57b17b4307eb14756a1a5cfad9c32509adc85e8c9757500cc809460a67a09ffb01ef966ddf49cd9259d95ea13ccd9e415e9540d6c7807fffffa9af000007b5f026f3da0e360c8f03d7c5f4091fdfae29b9104f9eccf7619c013670f72db4db5fb9515ba771c8d55b1ba1eb10ad4b11cb79bdc18a41724434a7988ac3b89e00f824e0b2925b05278accb9a29e08c3573627ed992ed4ee521a3533ff68cb889c2da3d56319403b156d11162c5f1ff13a7d504ace48372e965ff7d3127a3abb014c0494293d9e33940949266d4a5f6a85e3c17e4a258ee8f5f2cec8123fffffd2d780000134bc1db31dc088494ec943804ee452609c003b32b49d02cb9b9dba4510b434890ee4b5015c86584a687b795ac28db011b3d0ac4b787041baae9c35ff1e59371c05de6f84503dc5e2efdc78fab8a804d35f604beb3bf8cb873cedee87c32acbc529d247c813b9c01f7a5660a3a52b623c210b5629d58287560de1523708a0f4ba46e445856254b91b3764663342433c60db275ef014045b736877279d73c000000b63c0000b8496398d12f762e27ca3f553c59ed507618083168a03452b2b26cb8c074cf929de5ccb2cca69ce739a4eb0abf51ff50cb8b5f7f5d35947eed87c9eef45df65fe6fd660167cbd753d30f0cec5f623e2b30802d79c87679edcc17114bf6875fff28907197d3636e047acd9f9c0c32fab181d787496b454074e5867a9be387dd6552c59e14db340f5b3803cac8a3d962bffda4ba02feabe9534986b68d6bd17fffff531e00004e87882c3329c3473a6ae07e5331469595c9f924a294325c02605529b18cae9ae5dbffda888e18535259d4b2c5fab55e29a11371e041a38c7a758146cbd9a31f79cc5ae77301ad093bcca574e02d14bda9f56c91feb074aa1a47d06a08527f3ebf99af3e3a0aa81b248ac295dd86f2b37d9308215facc7bb3ee97038aaf62151c5734ffb552822c5a448ddd0abb17ec41185a01389406b7a8495d5974f263fffffa58f0000006360a6f0e1b6bcea75bd36b8de04ed4a32254e20e9c4de912b538dcc45714452b9427710b671b399fe992391c93a77fc6c98a11c1df5dd437e057e751ca0b1380ffbbaac21de0a401c318453cee72370f622068296bb4f30fd000857b260ef7e19fb0e1a41c6c2bc0f27f270cfad5307ac1839f9953a3b23068ebb3c2c62efb06048fdd897739aeb8927f83c29b57bf79dc91e63da01b83ce6d407592a00000016b7800016f2f456df1f6027f02a72ccc111bd449641f926f248784dd85a960124fc9db5b784643e363007143d252b319e1082916ffbbb91043c90383827885b6b5857aec8cc075bf900a3f6524271edc90d2362c3f80dd05e1bc02c8dcbfc0a36088f052f88af7ab1f16441e69e6ed07dd4fac759927eb0620e264bd7febffb3a746e71d4fd52217f2be53dbf93e32bbfa5d6a916c12c34ba50c699d785ada236760fffffea5bc0000c882a58fd93389dc4d9b2be3bc4541ffc94a2d37e6feb862ae73b51916e93e3d33fa1cdfb87ea3d607ab9a35fcf07ba8c39ee3759b732d8fe867709102a83a23e2536d80ae516342eff23e2693837e7a53b26687085e1b33ad77f2543347c8671d93fa31a043dbba2ea6093c6f53c158bc5613e48abb1664f9adfc58a4ad1c669f531162d242fb5324ecbcc27021f64d620f88e853ad5c28747a6f6ed87f7fffff4ade000000137d8333f3942bc26984fb30a49a39f555907120a4b69c0749fd48f4b8340b62b8097dff938bc38b3d9c99a36c45f878b52e8899de10d97afe27dd8adc43e6b1a2bf4773747d1666f8ebb08ea9d39a311e1a497c447425f0919b853724524457eec27448049b783c25a304a1f0e1026ad0eb212521126e37b6a333f64d71c41d5fec6161c2a390fe953b2964ff0fa0f43477e017b004c3f8cae9d55d7fffffffad4f0000181e4fd527f871ff684e00428bfce4e37ff396b2c167e5ebf1c8b8db3beb31587d97c66a898d2414bad6aa7f6176fac73716ae4c990fbebb9bc9f7971f1c545fdb504b504a5e4d0a4e16c6c37980ccc18d6115997434930b438f9f4383ee60b6c630d46ce459c39d32bdd5b456ac22a3ed1c3121cabb263f44bd4dc78ab7e956a1c88fd5a71b3eaab9223e32d9d036795a27d1dbfbb4cffe62a1b02ae32fffffffd4a780000e7ba869413dc966dfcda7fd72b335b72933c2ec35eec5a9729450eb5b190be6e0eae71841ca69e0fc0ddd4be49668d7b5f07763d611fca087861ac5306b8cea20fd1e9f0d992b6fd4b9182373e251df46f8f47c5d8d264efd832606ff665574a217f9954387692f98cbab4c59945a7d36d9a988fe95418367b3ae5bbaa3f819e45c2368edc4af36ea986500091be7e75535e89d3bea22ec8345afcd9eafffffffe953c0000154cdf2711cae6435050b93a390f0fa24133b49fb60f941a7b0b8907a305a3c55d33b27acf61867690b484c195172f4f57b3ab3ee25c2213f392152ac3a19125ca63dc3ac9ae5042b1f93592d6c51a7101d9b62a88cdfade055d590f20588e4271b4e97fd097325e75b8854c36990a54ef4504a8e6a5867c7b54c7b1239085a97d9ab995e8e037403f3bd163ed3531d9104a5ce200a33304b3f1d76707ffffffff525e00000d0620f9c087afd77b28f6e23db79e7234ab0c9ee2be071c0f2d9b33b430f2d57c19d4378a129404956fc4b43b7b275668d03df561a8f2e4f0a3eb5d378ad56843a0bb454dce1df6d3a34ece2d7c82ee7b0af895d1638be5b77248fef8e69e5ff71b2ce8c9ff8c107d6915496b777349d27fbad55d0595a2106037700a5d032de32b8411eaf81b0c63e76998ec73e8e126a5d4b96f9e42122afabb2ab3ffffffffa52f00000000003ae6d3d160dca0647f4e7e56e8bff8f1f296591e0f1c6c6d1d4a8bb3261a68d6a63867d573be02ba2ef592638dde5086312f64a79674df92719d591dd67fb26ec4ba7b4213ef5ebeb50d3c6b8ddf7bb9548f48f3f9789a276db1230ae2562c445d45b3c1f232ed8edef381f5cbff0d5eba3136d18d4f7d1c9e1ec06ce09835aebabd8310a34bcff46ba77059797fd639a231160d451117fc7cfd6e740000173700000000001dd49ff7880b67da11421cdc00ca94d078d57bec4ac56e0e12ffa16693bbda701e630826b78adf71070d3ea7e3f96d1a1216f4a662587224f30000b8145d9ff5ce95c3c735cfe67e19bb3751f7c40a02fb7836a807930367bc3b32ed6c5c739f594b01a24c6ea530a22d8f39d0d9fedca757890c31df2ea54bd70a9f3673904cfc1f998c1ced7ecadfd5bcc06f9790e7bf44606964e74b01036a619daa000a9b800000002db60e532b00538dae197d5ebfb25c0141154b75dc250dddd745627446d16c6c6c76792c39616a5c4f2930ceacf456f919270b282ddb3d1ac5c1ec3afbd7cf635001a8379594ee5cb3db61f8ad10562d1e95cfcb131997cf17d2459f5f9a8b331a2ae7a34425a3c6ff73211e2de8186eb8e91a2d872dbdab3d8f8e789a17a6fbd88466b5c4bc808c2ecf256bf571803b6d4800e3357ce69e2077f68336f40005c9c0000000278ea116f1bf9a430428610adfeb6c80bc73303e83a61e6205f9c53967410a3a843917387bfa1c4a455ebe8f5d91a2ddc572827e8cefaa4a4620a0cace59686a163ac32e75d20c70095a7e8324e7f963423ba572392a8c3a90c984e84005dbc8fbde0070a1508198530d42e32668301cebb8c718753fe5dbfa5f2a7192f97de0dc80b438162d6708d45565046de7c62a38c3740903e40f7d80a0fa7136900002a4e000000006e6a1f27358d1fe5a0f59fa27da2d42b67f98df1780b3f905eba8be9ef4d22d6f6fd33abb3f4937d28cae89340800786d734ea28623b734712719cb0e4c0b976f2e1e8cb6d3a5ac76328339d331b9b51bc10368575a259c71137795f6dc7bffd324e28dde75c699f7c5b3d3205db954b4534ca0778bf4fe54b5d68403d17f6bf6e0186dea35191b748d643e6f361bafc895c13962858598ed988c6498a00001327000000010b3d1f534d95af915e5e8c65d38699a8a1efec7ad2fa91d29cabe624ca6d1191a8777a7bf6233b1d1fd646dd3d175af593748a53bbd7fd28b39ead465e36b060b1fedd27934f32694ef0f9cd6af401cfd772ab4d029344fe9c479b04349e06e651324cf3d7a446cc60def7b6a81c324e931d8321c094efb342c5fff9b4cd0ed5f0b0a12e1fd23ffa81ef7adf93fab303facb48f80eeb3fcbbc91cda16ec0000b8b800000040fde3c9989e210c1793f88f960b544cedd02f2b13b030efb2289b849435e6da0386fd6addb0b7c562f2ca4a8021f4431aea8255b427ed386aa40279cbcf1f716a104ab652fc45fa8f4e7664fa47ab632bfe1288077aa749da464ce858cdae5c384bacf097373aa36a7153820b81170fd45b517123110b4fe297b12323d7d5ef54528dd10cd7862237265231f017af77c1db6939c2a20e069b5e10af5e160000545c00000029311cee699c114770b66b46ee85e9232b81aa4416c747a53aaa48c95453f88088aff03f775d16771db4e7ebc93f30b787eec29d97768d1cdf0679fd2d752310d5448b2af17f4b50d828b1c3f5d8e2a349b38f58a89692874842bae556c81dfe8c18284625c792cf7fbb30247a1d6328b7bd3af3cf0f20dbe86af189e79eb7db2e43ab1b30017cf6a8f21e2fbd4ea7b1eed93bcb8bba38177b3669cd80400000262e00000096ea74e0e44b43764e41f4d095be473dff3b51f2caacf9fcabb1ea3b11bdefd41e7a85351ba6303dd8ce8768985210fdf0209af4c4d877f2ca14062cebd7266e232c15f4cec0f333ece7bcc4d5e5451507fc78ce24ee5219306409a8892904878da7a856c406a08cc10b3bdcf8c286b7faef5ab2f4af6ee130c0ef44302e85915aa566e4bf694aaf1e49d59e9e05a78097023d3861805f22c436da841af680001707000000eaba600458fa4a56a77b20d894daf9224ba688f57cd9f7fc5bc23b33eee4767d10f47e41cb4686e0220f5d20592f946399f6598ee5f0fc2c7b035377c1cdefe5ee48e62a02a1dae1a8e1e1504a2f037fb90229dd4347be0b4f470f16e487aea767c6ffa9494015b7acab30546e0dba5d7b0224ee1e1dbee67c6c80f5b6c38b29ece38c81f0a4241e6f67d78a87e11f4ad0aed184dee45076ba88292f537f80000a838000006df364c15c55b74b773fb28bb6ed68a651bfcefc64344e3d87b6065da2e01dc3ab72875ba530e67028e8c9de53d4405e9b2963fd5722fa27a96a1ad6d78d9d0ead61fe3d0b2e1a6873e7ee52756ef4befd48a3f293c4bc4feaf4e536859d684b7aa0afe084493052e4f8d80c4253f90991563e417f3118959685c08f3eb1334c881c5750355a71ac3cdcb371b3b97a24b99808c56c32a03da7d53e820730000004c1c0000067cf1d5cb3ca3a47a65e6ebf779e7c32fc26c76347556a348858f9e2c91069da07770a23273e3adc990902e6914aee2b04abf73516c6b907436001954eac1b1e9155395d3b4fd8ffd5c1f9bff2bc88f8bdc75be6a0d635756f9af393912f7a1edbae74a41c0ddb38338b976861bcb172654d36720052001d6e9e5e92d0d48effb00b330740ad8e411aa8bfe00b1c993bcc8e030e106b2d679851ee6841ccc00002dee000004338a846626f0ab14a4e31dcc2052f542d5d46a44a472786f16362a91a67f80eb566c0f8f4f16f58c94a306a0bd7724f6a00ff183e8ca952940ea58d60f5465af4f94e76509b8685a0f687c6f785bfa772c084a2d90c716afd4a8480936880d72ceb16ece9935ae137e8a7b5bb3b00ed0796cdba112d47b25f81e03a9598a4daf8674d11f3981b3f151ac0f28d280dc6242526c702fcb1ce1547ec7aaa94d000014f700000535562e073b68398986c7de64cb08f4c5454fb75d1701cc9db22c05440e8f0e30995e0e5e1e2e8ba9007ff28b97ca9aa28968f2e8a6c515f539e1c5b170a5b8413ba830b94ff3fcd7cdfe8de1ebe8e99f32516edcf8afb4e23086750db57eae2a69b43514d3d69c808624c4963fe9f5a52da98f3a06f582c0c58345719b94ce41c26f6418717094cc6e5d2c5671d5db2ad192b2457323ece4d1e58dcbb5b00000097b800001c71fbe958f797672c7a20361d74918c989688cf7eecd9a30f14b43dff991c538c5c7adb5c21d72614a3995928a4f94b63001a9a2ad062f606d13b3487ba8611e95e030894ca680dab7e71d4435d6f7cf3cc510bc70d1919dab711c3ea806dede1c77c7161d2fddb3639ad3b39c73b3cb11f11974fc7f9607e035647f236801897a06f7d70c6ecce45426be1567cd000436d674911f47313119a177cdcd85400005b9c00001d7c41ddfcf86db7482132c2e9b7aa9ad9ee6e7b7800112b80d94a79cecb09efa0ce30267164c725ed555109cadbab5e8f415a529b5d4b996ac208b2a8ea73cad248d6b6abf5ec36553636377c354ac31d495135a3e7ee292ebdccbb63a957e605675b559be74417ce493f441279175d3b735cdefd3d1d0c35f8cd9d5dde0ccbae024a90d01bb48cf3d52218b04da27c55f8efb94d0f65f845416a5992bdffffffa9ce00000c03b7d01574d2f61aaae9ab06bd8b1a98bc031eaf82a6c6a610c13dc5a83b6decccf1df470c624fb8136192dcf801798d5d54df83019641d493cafafdfaacc8fb582c3346c28ddc5b06d60cfd7f7079903f76c60c7b692f7c9915a275db31a35a55613b74586c4e69109a27f13273e34e6a296e3aae85d35968f2921de0c18a25d5df32aa085c9f86b5ba4fd93ecc45f6cae07ecaa4128b30b91be7f00ec0000012e7000003c593d048d026e125d60f91704b8f46dd82565ab4a12b86e735af4272e85b09505d5c885eb67528dc92419f9485563b1730ef7bfe88b02516c7547578ff7f91f794f86f661ffd9281a5299c5637fb344df11995a9fc54ac9539343b74bb2c7c66e3a45318c754c90e937d3d415c10c874c41398860b657d48d74e0aa5fc0150d373abe6093719cf4e16dd43d2e5a8fd103a0f2b0d79ba119e0cbf23ab898000000b6b8000144d3b6c3b2690db5a713d4bd1c79214ec00a4a0dd3c0347d3d3afe762c97acdb0558f8c756f9868f8c6a7aac15af778617a42d22f040f3cb65869bdbce669df9f0567eeb17350f16c3b9830e978f011ff4a01d4356eaaefabe8c761fbc694b04d3870f9c972b66c60bd89ff4bff3e4565303cc7ea8e399bc262ffc516f2a0a48ae864efb3b42b244bb4c47e2dfd23eae45eee8ea4bedd3926f9babe4cadbffffff535c00005fbac10d353a80fa5ce2454c729c25c12dad85dc5d2573a08373ae3e1bf2509ab89ab8779e7d861be53731e6f3c109a4546d3fb2bde43c81cac58cc5599dcc2e7b9684a7b9ca5a749199fb443fda2f71734fd21c8d782c0da5d15e72f81c16d6475649569a887aba05e48e606aad6bcfef50642dcc1180ffd48c81afbe186883b917a78b4af40942d00f1141ff3f2170f3dcce7c87aaaf1cea17ff61943bffffffa5ae000003bcb826e7e0f3b09a47f415731f623d3ab19268a96317034dd5e69ff9e8aeb7b8b0e3e92b63a4387423b6b597e1873f1b2c2d41791af71551cf0cac50db29eb05c70edc76d259c7840744eb18ab9f2c2cf95309f7a013489b87805d88716350a38fa267dded3431a628d8526d2481cd9a3604aa2e61e73bd0b2b3de520fc2925d96c6bea90db9bb52ffb96b6fdb5851f5d2ae2adf61ed1998eb9470a198c0000016c70000518c7e3b51f88bf357be3e1d9bc3dc74c68445d31b268c20f4963d7827a46638ef141e047782633706b766605812100664520d8188e19bacf14065c1569bc420895103153484a333314329b81e7d43fb876fda56abddf47cb2de2cb9201121884984424da23f717e10df3f6afd7ca4cdb03744cc1e5733a378e7a8794d10926bbdf43e177649b68c803f228957ec0302db78b61b3c8eecdafddf17a495b1bfffffea638000298ce04f86144ad1569811ebf7eda3bc16cece4e49e7718e0e2422a0fa3ae66921d44c056ccb8fc2af76f3393eb67d9c69bc0da761aeecb81874e82f7ee6c27d448042e21c7ce12ccb92f6b9cc5d83ecbb409154485a275b4c68684f57ecf0625541f3db0de44e32d91a9a8fa7239b5ebe393d3e1bcd751425af72b0692a5e23cc6e4ed7f386551c415f0b5a5a9776c126c39930fc2ca48c4ef8d7359c0dfffffff4b1c0000011f3a08b387c51fb7a398c93194271af03c67888fb0f4920ae7a6ae8ab7af13f1bca05c100a458658c37609e7e5a127dd2a2193e470f4fc67c5b519eb5d9338382c2da3be76f780454ca431d0abf5b2761b4f7c7bd841662fd017b6dcad12f012e92448e209fc6c1ebc6cc89c837f1ec5433b6b237f29e31fa09bf2ebb14be9a54c5bdc48fb3407fa1f83174ab854dd311185ee1b7bd5869664a93525a18000002d6e0000af64a15ca013a574a5db3796680563cc2660d8b5b6ff48bfd7b1c034baa8fbbdbd92123d07892ea8533cb871a7dba9e8d06183d438faf222e12e7e73c5bc23bfa60ab1b1cae4cb0ab6cb28ec110ce594dd677496f7bdd972b74669bfdfaa19009dc618e6a3ccad142600def17fd506e975e529c7ba21862edd2ac3b8b5feef6cde92901a12a6e3ce6bb1d0ba58a640ba9cd7a91dda487f09539cdeadd5387fffffd4b7000069cb094f16cfcf70fdc207b4c5ad7dc26a5052184c83d576cdd7ab816eb9e567a7bc7ad272ea15c7e84207846fc6723e1453b1ca720b421269aa728b5a125d591d421bf2235b6edb2088a9fbdabe0c4032de8018e650fe04ad1b6c219e6db83ff555490ac7109f1969903094d773e885ca1260619bedd9cb62ddb39083200f998a13a10c0504366f745fca30ef0753dad83faa8e826a568f3ef4ba4e3c8fffffffe95b8000000559825a5249895607cf9f0072878ec4d97ddcdf13d90ea3fb6ab2903f5700d8b192a7a93ef66305b2c4c439dbe9199fbe9c0ddd8d52d76ef5c292157eafdd0452d66f07973b00a02d4a0114885293501b68741edd3104f6f5a34801e26a4bacd767742d3a871b3b1c106f69f8ed5070c93e8e6c328398f3b3649f47257473c5fb718014385264cd02ab68a9845306cdba7cf0b4130ff876fcd8cd1d73fffffff5a9c0000c7a8ee856272f861f3ad84075b1856f870c394151db02399f4786e7462ece24d3cb9f46fcd7fbe0806e25955cd19f2ccb79b9e2def1aed91fe7e56ca7a0916818f863dbc910628e8ce289608878195c05f976ff3c91a027aab0c5c6a5bad0f1c8c30a1d08bcea844eeb958eef8f0426f840afa2ff8c8a1d9d7b3e61f6fbd4d3a1497c473ab58889e6a7b4fc0932d50da66be6e004505aba33d0488e780ffffffffa94e00007d3a00b641beecd3932aa77b7172b0a4d74c2dfd1249bc6ad7e214afbb15371a4b7a88ce44e9d538d4f84ab97d1136ea738dc89fc92bfe75f2c4486d182453a0e0aa4fb027add53c376e30dc156bb02eec28f3ceb2222be2cb5c7f296fc0005f762b7517a89f18403e477a2de2d4bb0d56f93b0722270ad71d25a8f7b24706a2e6010c3ef1f9414cfb4a8952de08d2ad2471f262d87f70eaa3c448353e7fffffffd2a700000bbf4dc1c49a97785208180ec591d98f6516b01c0d6c65eed74fcbcaa8bbb7478c47c90204cdc10d15167b0be8e1a896d98783be4ab7b176f8200bf717d25491205b7fde9072ee573237b39ec9ca1982a8b97d86ebb8d92e3e67ca1ad8b93794fb3fee7db65aabe10b7375f44493a3593de045bd2b220700516c3e575942978565e8c88e44d728865d724ad452e2c3c74423c433353de2959ba0c509e7ffffffffea4b8000072eccaf9f825861b6723d446305651495faf739775e2a62f6730d08fdad22b38442b2abf654435aada022e7680d92b543dbe6241b32570ab84b3ff29277424343bfcd6b48eccb510d20136bbc20ae33adc90048229d54708eb2925460c3f5b95e9c2c7010fcfb5c9502964da557268586bdeba13ca095b16258e83a260fbee0311560710a1c6dea6bd7a1653d7cf9839a7cad6a3416715eac5209f963fffffffff4a5c00000000003fd950d4b7b1f34f2ac93e614a58a007cf549c78435bd8e96e0de4c6afc3cd67618ae379353f1b8a2aeda862cf71117c78ed238f583290004b95e6008d55ef1c1474d1953fd4b36b153b8adb9d0885ae9c1108892cb6db2dfbfef8b2bba1d179fedae02b7cae5a00d5ed4d3cd4ec3e285aa4ebdd99d664bb25a0e99cae8c33983378a748a92517f61c895e4a8d12b13a9463b25979551030d823100000002e6d0000000000205608aeba1b8e150e593de3fd6b84f79197f3579dda23a14715c45da1ca9604e1fb7f4af9f3d4700589b91efbf02bcf8b75b254fbb4a289d02a3f6b2d44140ea03e7e1b400dc45f5867070f618b9b3392308fdc3ab9744f66e1a3ac770ac3a75def8bb5873b59e405dc52e03ba4f88c83316215497cbd87fb8d739dae2707e00d63b4280b599a2c921910ae08f5218a2cbfa7beacea75ade4f6aa48000015368000000044e73e59b1bb09362e213dc5e31008d1bbca585e311d6c67d7ff8afb63a84494de740202b5c3d9e8498762e33694366e2df4933d4aa603080917c010e58c0480c2f7ef493fd6c9bf1443a4cd157faebe5e33bb97e87c658390cab7668e2f96a38f75677ee3c543a12d243ef0c4e351aa6246c5415dafc8f94240f5f64b8857d7b18a185e9f4ce87183f8b5c54ee521d062c379d776927b15b14c117dd300000b93400000003deec7c076e7ec90e657d84b2693244aedc0c8c784f02a4f1a7731c8a02fe4fad6373bbaedfff4fec6ea856ae9d8cac90e9238d278651e864392b53c27aa54c98aec3574df066e2329615be8386bba569732e88a41d11ba0056b36a7ebaaa712e3b509e80408e2ab5a295b37b5f1f0176a4abc969bbe6998c536d31b9c61365ae0628ea2c3d0f4777eacde8a4f7cdf40f4f9b65f946e4d5769bd7adba000000549a00000000ce805ef555906b3215595a274d4f1196ffd3db104d5ee1d5db53846c51f3b21a2061e290ec139d911d52bced3216469fe20f61252cb1aeae4ed5aefacc1b77b1c46c62a0f842b8f7ee8e4a79e8fc4ae0dcaf90b192bceabfc8dd7e63df59e47be5acab7baa3dda275457b8a55d849e5088748de4324db9847a14e82ce622ae775c2464aaca5afb2dbf32f69e9ef25a790318aaaa9a2127bcc19fe30e7c0000264d00000003f7c5d2344b8fa24f807320e1d0faab82082d3fb84b05c2d1e5f9fce6dfb5d5c380f4896624d8bcacefa53f27ad01c50a618d4d843990a6e3615f2ebbd115400a9bddd79ad37e0c7724fc84c4d7d58db9e6fb7d5c19637bc492a0c5bf3fe30284a638930db75141f78801960045ddc77fdcdabf801f51370fc09f2f94c802ffd46b16595c5f39c3785e3c1c2d29dd42e857b1a3a392897ded807864c2267fffd716800000027d8805a35180a6a96ac481bee0804d3f368ca1ebddaec7af27acbb76e2e5c94f954fef52eb20753f2efa3de18d712da649b7e929a9ee193c49a3a20078c7e3183a3ffdbb378c7b21914197161a1c475ddd7fa5dcf7c1209d8e6b55e60f0d6b11f9129c898b40b33c7541f7566eacb4511d9198ea654e3ff92bc658646671290364365c5e588684e32c8944e507537752019b9db1ab889c68b34b0774cc40000a8b40000003f3f747e0f6a851955e01c29a85191c2ae212407fdbe5874fd9c4d0d38dff383e795a16cc18e131cb0306f5493ebf932f51bcd4eec2a8d2f7b1ad2052ff7c19895ebba7454f9259f7f3b00590585bc7dd465455a7d036335204bb6f2d9738d666d68c8aec3d17a25c6ec77fb318bc1e2d498c4d3dcb2cd42141ee77ee01a06e8ce0980495ebceb2c89473d59ac1e06696a005677d4f1d66e8d142f18188000004c5a0000009f0e5bd3d240b21c4de7b3aea9af3ab1364efc8b3ecd6691a93478e87a5b45ff32d63c2730afda17fbe1540aba9c8c85dd3b20e428ff2f641efc9b914d2f7e8d7e6fb186d2bec035a228e2a69191d4cc89951b43384f745fcf7ca6fd9e90b8d1b71eef7158c5babd54a6813838a697cf69c15be3fc329e8dfdf11600bcd5276a8bc4897765e4d27fe30b2fa5018ef21e672a92287b6983aa88cccd85cb2700002e0d0000018e3547c400473fecf17a28a740bdfcf9b1c0b8a9603f05abe27c4d4a49ec7a5318f82d691d0c3ce0882fb19f6e023ff4693a75079f1a4f08c1a93ece524ecdc4e7b4618b421df95874b7889c937d2a30100de28d31eb6fd33842eff10548ecb2aba774d50347eef3298d923301c74c518d4577b380dcfc9b3fde460f78ce88ca7f351f18f24883a655aa87ee732c61cce4c784564275d289b6aec4440fbd80001506800000a697d80b8276704b2bd92200a7862bc4666a375340ef28cb778de1e9c8f9ed629c988982a6b6027c5fcfd79877ba4c945f9b8b774b9e0008db3b13b0799f5a3399484e6229cb38deb8fe34bf692195238c70b376eae55903299382d919c5e3bf06d553297ca59898dee37b601cd81e04237602eb36c866d3f7bbd6329a460faf01712bc28dc52ce13c022acc249edb5ab450dc6013cacef1cefeeb85acd0000009834000009350e77e59a9246a08351fc5e7d14911da32538b48f5444910c431c2abf2181d72137c0f7caaee3856bd6df92dbcda7ddf4487036e7494a53dd7d6dbdc254d6d45623325811d4c0c545a9c390b1ad2990564e2b21cf5ad355d2b58f1572ea74950252a3ffb8a6845d89d5332a48b1e4eb2b7e8747cd8fc3bd0c794e251a5e17e74656a89b903442f43005d57ec8d169bcb7325980a6cbad6de4d5b324314000005bda0000034667906a0f37dde2634b84c6eb317d5fb5e30208f863c59e5be1837e79031f64c152173ec612328f77d068479e3c08b4f3a606fed0698e457c4442cb67c05d27e0b8936c586593643e96bfbb294b00968ba965873c577fb80686f7347eb122a314bfc19b14e5e5797508b830d311e6f314a90c04ffeefdb8224ad543b9781dcdb5f02e22cf55930135fb59ba05019cfd6ae6471f605095f3e0c998e9dd40000029ed00000a889e416a8b8c77b3157863e50913df9f47cd272f5f96b9ecc0266b5614bd69a6bfdd9d538b346ce61d9b88dbd7af53690e2a1a42c8f346b8897f128e1c16903b6ed535c675fa66c00adbc162acf9080ecfe69697a0b8392783fffe162811e0fdb1614814943cd36cfdad59c58ebead8a7af31f8349b1e97439e2a657fbe2d3a3399ad912208e888c6e5e9edfc9cbf4d0b0f1d3d479232a4ef71a34baa9e0000012f6800002c6b46f5102de18c56b87cbf8cbfcfdd46c76b36a2e88d58287ae89cd4ce6780c36109e538d5aa173e945c1cdf7bd9695bb05627ebd7849266216fd2347fbdfaf09355d079bbaedce32640045535483f53cd143e84b859879aa14d8257ddd03bde7661267529e4dc0c357ecc20d9a10919acaf2ebe57edb273bf7335e2fb1d0f998b33ea1411c24ffc4fccac8a9960db778cf9f198f35a3e00ab56a94648000000b734000090eec31caf0ee8b9b1722328c8c2b2eadfedc3a4546cd688eb944359df260bf51e3f54b5706449d01e59af0117fad906a71ddddfb36bd82049317425d9ff07963ab86148a124aae6a21cb8d3c5dd28c6a069776301a54b754102e241fa96407b3ad60ab7d005363c16029ae08d11756cd83c5dce59d8b78daf4aac276f1aab1a122c92567cbabfa3e6f5014a7a577c8aa7686715c67a49f29a3ae46e8a09ffffff539a000009063507726aeead5d198240c01312bcdaecd58e2224b91ad3a5835bf2f68df03f8dc6467048a93b154abb0974bac111304da0286d5eb4a76cbf650b134e79e989049a12e07210414978c8eceb063efd328f762b193967e866dd39f44bb9028bac6d2dbc6ee9b7a863779d1f015b39723ea14a784557131596f4c4ee28cc2add19a57b328e1e805cb02ab1ec3b1c40a81c553746977b7d94b10800b1967300000025cd00000605d38aa9a376791c0a3b0a34b610f56767cc77ff3b29e0afb65f8c28231a8f0bc87bb3403197fb4f519ddc7695f279f91ad088c295469e33fc128148a3e834c36fd6658b54d3a77085d02efd31f9c414b3c724f7cda6c7be6a0f285929c0629c93aa35e6baa87b83aef631d5298a3ebc5703662b9d3df22ea13967b4f62f0e14e53a903e46726b4daaff9e1d2583e625fe6b34fe2697ad828220d02d5f00000016d68000516e8aafcbca41e3e01f9d40d064516e88d8b3b3b427e2c54a1e637820faf4f1d56e09785511dcea645bbca9de23c2ef55091d5e7c7dc0bed3d5b17788e979c66164a31089140c3dc67b321cb288dacff259e8635c3d3b1bfef370933f73330bd3bcd90f74857d1fe97ca5d376342f297c1784545322cccd9e81916f0e223d42bdbbd7ddec707c06191e3b2c13cfa0214d44d73dbd5f70ffa5e7df71b2f45fffffea6b40001ddd501a6b3beab2163744506cda74ea8faa0fa9871459a29c48adb9d33cd5bcac8e243beae4d3fff0d58382e5f381ba1c5145165dceb4c349526c7a1532b5346207b377f105a5b831e44d5a87ad12faf863171546b2f77222ed9233888802075aee4578b01c35d8ab53989eace60aaf182274368da3124a31e3aa9d45a38ddc1bdd90c944d45e390c2e9ffa3bbfa8e1364e1d9492ae503683785611788a8ffffff4b5a000005b3a7bd0f5cf6f1e6c085631287bf51e1bbfbebac057753c07f45f24fe737b8fb17af3af00c41098457a8c545ce1d1b164f23208da57b852938406fc1ab28ea052994ae0d03a81466035eae81b250103699b66cbd555270fa3a8141a94aaee2df4d1dd50e32eb04e6f81f34b3105fed6deb68fe5b948f7bf36554abe35aa9d9dc572ca2c18e000d5608138a1d7d1bfd4e1db7e205265211edef347dda368000002d8d0001488c4fb2c4003674383e41e3921cd6978e4fe887209b092a4c42b569fd4750bd8de1f4030251ab2e3da4c05bc924da7faf74e030bbfb27f1b832183fb6117dd36e0454b77a548f4e35f37e8bdcd8e71016ee99633d1f5838e790a7c422a472ab723d6cf6a5478cc81b864289d72d278a11291c4f7602e65fd9608bca48c9d2ed955903947518bd658df0e7fb9aacaef21b2e72bd73e89a61c256457eb7297fffffd4c68000b72cbd158009873ab9c800bd76788a8b97ff0ed8168ff26c495cd86b5b53df6389fed98c06f68b0a14fd781e601c6c1d70d1db4f53b9251ee8fc20a2a9306bd27f2b8f55dd26e37ecc230988ca251059d1efd53dee8a1334be049d32d5bd66f107e5d1902dcc5e0d45adf13c845a2a9c394da886de8c3eb8bf94e88885f475a1a6e7203d345e7e963e022bda80651a6fd7c22f5b57bfa00702dace6d743fffffffe963400000134abb5ac8907ad7bf0426b6f1ac2a29536371f35a97aa64fad22f01c470215a8fd17d023657d3596207c15c6d2e8c79b17b75bb717cd50ebdf21c04d5733bbe8a016e25449acef424a4b57ce9742256207ba87628992117f887fb4d80b2fa7b21a6331f2266d81dfd028ac3af4d722df95e4923e9748f8246bff2b7bdc0698b743a0249aa80016afd32b2c0e944aadad91bcac01723294909456a866d60000005ada0002d7e4abe9fd0f3f5e9b527174bb9fc19a7d51ea00e91c4fccebffb504d1dbeec707f59641f38df4d485a334edd6db058e431df9239a936d4591f84d8c0e7249f98a3693e090a927000f42dfe61a8c0c1802af86decd01f1c088ae1ca108c052dce28193dfb23a82996c24bd00979b3a9ee01478bf62d851d3ef399be3f3c79b72224f0b5afc61a1cfeaaaa711e8794b5f6e08398e61f4b855711783e0ab1fffffffa96d0001cfcaf3c72fca50eea48427951e72f6a5aed22a9f3a1c86f1de4ee811d1e5382277c96f626a170bd574f6138e29336c32f287f9408b07d68030b77adcfded56b01ed71f8222a44097ec1dcb6b70dc339dd7d6aa8711bd684a2780e1cf44531f309528c9acbdc83bfc7ff1da819fde3b0c56e5ff6492c6fea3bc0c6c3e498ca409883b03e57bb3a392082a9773f5a94fa7719727de2e597d3a2372c1068fafffffffd2b68000000d669c9693988915969e9a7af083aac1953ffa4c67bd7d606bdf1747d4c70da3f9848b89383470748ab9acbd92c451dfcebcb9ba5f283fef2ebf9aa2e8f2fac0ce8b9313587b41aa4482e0a0706857b8c18b3481e44cf40aebe87c8d4723f500395d258c65f98ed6a9dc7827bfd7353ebe4641c947f1ca75f5b725c657fd2e676ab46cf6673f30e70ce9ddc848129afbeb4644f160637114681d57535fffffffeb5340003561b0cd3b76948041891bf04e00a79ede87f1134c74e858127789da7b99ba5fdc357540828b9b0bb29f11cadc2e397389730efd650c31a9f45a397a4460bf54af93dca4b0af56c72889bc9a90932e4632d4734db0ea8dbcb0f448296c4fef307fab2224f53525e60cfd5b24cebebe0aebe4142be99a194bd2e0e5db811ecf88d358643f59c2e9aafec5cb2598450c041f6cb169260e4120dc048994f6cbfffffff529a0002267b3047989db5d2b769f489b0855714793ae8e49ba3a217f4ed8a87d4be70d7bcbfec2410a4c87376ec118fb3fc4177578d8efe55c8b5505d8534d37abf8db73eb93abffa0ba630f7d5f1fbecc6037c2c8a240e0577e07b90019af4052a59f67b0224344af1ddceb952e439473d61be70e8b72b2f4c1defe85b7a8c63a6e1aac1716a2e77cbabb03181f77b4b0da5dac470c1520b7e8dcfb5c46b47d6dfffffffa54d00003396ff7c91bde549dd8dc00afa3e572f98acf32e512490e432c2b219b576338f6a0ae873775ff83b6f3c498d779943e35b68ed5e3e9f2f6c5a3f10e19a26ca91f327a0e9987c4d64c788d5069dd0b6923767ac066b1b8a39a645d31d21f9e3d92bbba34172128e2cc2eec700c94cee4291529556eef5bbacfcf5eaf1bbe966b3a4ff7d732bf1e381999737fad70066e2631f0dfca08182c7b6297919abffffffffd49680001f8b58e6bdb22046e0a4db21a16daf9fc16bdf67c3b35648677e69fd151a088b421119615d0efb695f2846dbb8b73fbb5b8c418eb6d7ec6c80891544a222b9fc9a78b15266b32f38c0c653b447443a0f56be6a40c13a77301852cc56067b7edc0baddbb96e4591ac6203d5119fd3246ae52326f014f3f477fc63933d30445b42c61ede9ecb5077b6a21ff32800f4e4b47b41a7f0ebe22a26e74bc0ce5dffffffffe94b400000000001d3024f3872cc6ff9e87e2009703f162a7ec2a459b22ac4d74239bc88add2ab2eac32628c7e255bb8156b3605ed49a4787bcdd0e54345f1613ecc0ea4f3d3a1b7710d4d683946f46e522889ee8b3704fd250edf590c89eb5ef8a8051b4dc4280e988a0fdefdaaccd2e985dd2aa7aa01272948914d89c85d1e550dfd298efa28eb871ab8eee3cd7c0f71a39bbae346e46aa3c344628d66dcd2f9b000000005cd800000000000ec83e7bc2cac49be94d5e1f14c36ffc254cc7037b5c680f367059c467380a10dc55b688acc73c8afb37a5157a7c6bcc978642e50559e3e73a96f86b826843aeea2b3255999fe4bddf450a8ab03fd1ebb08b3a734e0ba2e2782ca297fbe7a9e61c503fddf4ad6aebe56c08a10552bac3e433d5110ba6bd0af6a710481519282be8dd1f283fb3eeb54a1a1640ee26eac2d2a0c1b6406b2e7b615ad18000002a6c000000003c46150f92497fbf6a39a46a30621c801337e6de840cdda919273717cc9d5e19a7d3a8b65b3cd405e5a2414af4672afb165cfdeb954a54314279a8e9854e7b5be3126fb3dcdfe969f578c36b068bb36167c82fa5f920297fc030367c04e7f895f0ab15a4601abefc58ad86ed5b031b0b96468e94ed734e56b7d99ad83d1fea3f4ccdacb41dda052602f555150284df01bfda13a7611bd2e1221224a8000000172600000000388e5ea09e5e355bf70c4ce198b5da54c021c7408e5a8b74d941c6d678a081cdf6fa3cdccaf8f5277a49b25d16db0570a4669380eebcd82fc1bbdb2bc84390aa0614458b03bd494b5494917671775657c7ae04eb6eb09656f60de4eaa3529f8384676823539bd300489a759e772c5bda4d39cefb9c549c91bc69c1b1673bb64fbea7624a11a01c0a6758f99a0160a4010ac347ba9d6c607230d4a58c4000000a93000000000dfd882deb8493c7570b004ef9c543133c2856823d211a25db3eea8cd702a09e9babeac5d43446ca45555d2d7821a84225819c6d862300c5240a8b296b7e23f7c1ec79bd6e6424d808ea2e607323e26a8d83da828aac50e9a1c8488c9faca539ad45f67ae4e7ac7a2eac6dba6a43a8e34589b4557c6b904808553974a6e2c055e2dba6a79698258527b0830dce0caff1c67eb79f7802ae0a4b82677b00000004c98000000066bfd43e5ab9211ca86f5356542056ac95a7372fd59a675251cb357dcd04c43b33ce47612299ccf18f070c24c61dce2fb6bce54c00932c0834c9bba09952e5ca1244fad589ce125e11976ec128da052c62dee585cd13511331f293b2f5a8ae05148fea8ac03cebec1d258a3dc72b24fd2d235b16fdda921e5600bf9980d4853a6a95d875659f5d5dff3af0e1072ff990e9610ff22fa905eb0be8fa79ef4ffffae2c00000001334561006589a8e552fa82a400cc74ad0fec8155d0b841e49c3c660b524edfc4084fdf84d4f117580432310e5c510e0ddb202a31503a4d53d97ac28b9da9521f7609765db014a896fa9dfaa63e484f245bb8150fd9460fddd50b44a1cd1d56719b2e54ba28b654fc115ad5b1f574d7e2dc0b6afd3ea3747d6583e2db9b31bbcb60f9692f9d1e3cc8a03c7f6364a32510f59e5f59b242ab180ae907f1e780001516000000049e374dac747c00d8fbc9fd848047548709950f49d2051237288f0f1c4226bdff7db307e82abe74853c1eca4774768985cbe2811e3c7a96481a00d6112b1f5eab186013b37fedd343d4eb617142b54315765cc2fc2322bd269cbda72e0a1943206e1cf35d160dc173dbaa4e8c8960be9c965b200deaf00cee7e4bbc78159dafcdcc98bc603bc62ca2ee022d083c60d4915f80bfb10da6250e32da6fce400000098b00000005749125ebc9dc2f8a4685393b7c9715af0f5de3e9c2d2acbd094cb4e34d8251a28fffa872dee81d81f3be238376d95afb02b8d1b800c73aabc3b4d0223c434960234a3372b899e3cc3ec0525dad2d751d8e13ee2113ca4b17d7cbf22f53ceb7e34c5daceed801a429cbd6b21ef36754d03151e61502d4818672a7feec45e9844d526ea1a57c7b577757ccfbb9ecb82db7d13cba78ae2e3ad33a3de18e6e600005c18000001c38eb67a76e16e411e742f945391f65efb837d39b68771f649bd9d1a0385b1e9bd355943b553d4b43af3a03437c6552396f0dd7d5fe8a2e0262f941cbec05783be32cd18d34b8b4bc00ce14a64afc76405479858483d756150188a12272cd67de368dec46419a1de04a999cf61214ca1350670a6c94959a53969de561fd5bfcbd2cb109902a6aae6f5c6946b3e1e443760f95170711a96d0d19fff92be0000002a0c0000007baf73cce7e2207c3d7820a37d626e3e61d57b4633a3d6f05c6873cf5d3c2a423d2cafe9daa121c9cb614bfb54821064e7643dc6fc5b2c37a0eb76cc6a072d366c3d19fd7ef5f877d9a67a806b6f92be44628dfb0551f110695b59063a1efbcc59071fca5b978f1d81997fb892ab4457f136348d0d67c42812d0082c6fbe073a3f3a9704955e4d5f6f5eb9632458181ca7f290d1a4bb033fdcbc879bc4200000130600000070b13ce1f581cd2f6dd2d4cb0716c8bd98dc94f9ff9ba7833f8562e29163b5309f58fb68f64792ba21eab5f4fedb7c546a9304e14d7936f8a293880a3addd802c0a9e7262aaabcb4bdf79ed2052c566673da4bfd334f4372f11c8d6a3b9fedd0e123928da1cde11edf98feb5157d7ed729d72ab281c8adba43d3702652d235996e34e2996e628370d190ff6ee25becd1345682ce285e6f2dac0863a935e000000b7b0000001ec80743da6a3a0dd659ba4bb1736ea53891980206f2b243cfc4d4e83d39216d3be418ed2aea9d7c0e755085c764ac3b45716f31b0b02bf5512a20188dac1f10f37bee67a6a73906e2ce10b10b2f5446421925f6cec27aac9f6f625abfb5f2e3b52d51e22fe2f55e2fc9ae20f94d746a4813f70fd90cb81476d0915b8b2a8bd0cb098a165038a2f67721a3c12261778b7aea154d7fc06d2e22599f585647fffff53d800000cf2b3d082319caf0dfed61c7660ab9bbd6bc60153f0c413dc1a5ec11e871e0417c7a1a0740307e99686eb487788c1f7c6b10477d463d439ff6b33134fd5194fccfd53fec85299a346621ca3218958f5b80a1fcb89b3ebc01b80fbd9dcc918d75c0bb66f4c5af8cf02b432b875226fb8e2c2e97bf5630ae862332d773333db1add72f1dded6a9eb2987b42f704742a8989151c2487bd4d342ce417a5d07340000025ec000002328b7a89c6e773f532fcd6ff400ed39520b00f7f3cba2116b3bc6dd66038af2f8edaf02ed5a9b9aa04371e8a4e1c89a775d147094c18e0a52f1e111d927e189e1648625badd1348b59d5e773cda0aadd661eaeda40a3b5dc695e22cdf23f63342afc131ded94e6aad778529416b9c372e84c0b5f08d86df83ba297d6102d6d510384ab325764bd6d48268db28747a8c3d1455e391c8fd4d1c1bf433b52c0000016e60000153a84caa575342d16d3e5c6d3ecac4b6244f79fedc9a5e2572c42fcd55c4f0e12a9ca27288d01976b94569472bf6c541623e68c6eb243b0b7b219543fd757dfa5848e9a1be60a44805c6a44162aedc0b76ccbab2af628a9ead8b4c1b6095bf1252fd51f516c6677faf0b454dac1520957c2d0d2d8d5c0e56c90508e2850c8860435f2354f5b2f16e90965c081aa80fc3f458a888b4d97702b1733b0dc7dbfffffea730000019aaaa2c5618455d5a7d1d2fafabbb1b405485c5fe7369af27f232901ddaec4dffe200ad88bd32eb5a8feba08eb243c185110eb11c4c0dfc2f90643acbf968f11280859021124eff7db1bd8eede0e8ebb7b682cf384a1426d08476212735a3371ea27fc4424b544798795f9ffbab092e62f2eef81223c9ac85577da468b577e8a0729c22533a2bce90172fb78a048e1f9ce7fe73aa66d6ab45c36ff80a2fffffff4b9800000466098067ec02f209c6452f7917d30a3a9c4076f77e7972f6e5c772260077b6fe93fc1ee2dc631525734b5dd70e9da42c2ec9712c39939ee958029652bb59c54f5d37a4b348ae4dd030b900331292c734c0ff9fefb6362bc3557fa9caacc7d3508999f0f3129b1f5fe8df782d250603b0776a5757bf1f589a702916de54cc58b43a5303ae81f72b0506318d5744e1b0251f7af12c1fb780726ba6330fd68000002dac0000bbef82dee5df7a2a28f54e769243feaa75eaabcfc10364a07a655d7d4036c61be49a5bb5751a186974d7bf696f9846b62dadf41d75c021383845a2ff9bf023c708be46c69b4bbec053d465021e79ae8e6eeeaf8f8ed0ad00db36354a09258f1828a1008e11cfdb664ed646d5c4f25f1813612d52007ff3284a01cf71c3610d2a8c3b4dbdd2d84b869ae248a82245f034889a7ad4bd9a734f5bc3e931e12b7fffffd4d600004ebbd3a46dd661928a4a3e6b6bd3820d24f20da242594c68141f7a662122566bc03de9dee10a4d0ff32c9d82b0058b83faa05b54c388e201a47fa0508e8253e499a9a1fd1948deef5ce5298997d712a41980a05d30d87868823c33f4bbbf4a82604e11254589b93d0a31a4f75ac97b9e31162c0befd9551e9526c6b328af5a341c0254cf9368352ab9fb0a2f04b4da06e6a9cda8d927662253d0c6e88f9fffffffe96b0000003104ad26be1251730d7dc487d6f65ead8a5dfd0768c1920224a839679ef0f3c0359949a64ac8a6975de17e8fe5b2b8d46c8a1a69a3919c027ca06831d6005dba5fe1966bdca0af393bd1acb3afd9b54b887adb4050b9677b0e4c107a3259012248da2e616704c60706c8280b04759125b3a0ab27a4042be36aa73a0c119d44eb07c3d6c6de729d3b6e103cd866c4f22c3947df0b87f186c88c489a9e7440000005b18000308e23761fbd2347c142eb872b622c6f7b8ee96306bbb61eb6f912ef4e23263a489c4ed457dab6905181b7828ef0553522d33ce9189fc874a7989b127e8fbb36318b5059df1b6a18be2d98a193852f779a983a89ce756207f75b2d01962667076c21757d1772e743ef950449b02c067202275c2efb702e54024af34da36e6ac6f01af72728386d70aac6ecc002a0431ed75e43cdc25c2d70f2764a76ae27fffffffa98c0001cec8ad0331d8d60f6fb52b9b2a08fda95f1f8a03664c37dba6605a6bffbdd6bedbda48ce0d1251fa6665b04a540daaf53e789c0ec260ec3d923de58554f9fe8b8442d69dcce7f112eb34bb679a149cffc1d314c732535745d4e037100eb476c9b6ae24b6d7cd9b73bada7d744e048259c359a9bceaa1a7a34e42b3f91a3291cdea6b4ff8ec5be53de69c7461a3d5a1131426815f4517fcb36a9328c8acffffffffd2c60000000c1ef06f9b115283e56647d6aa7b7fae3d2737edc5bd066e2b089e9c709e2d9954cb4f50443c567dea259103decaec8a79e2d839e5e618a20d54c92b5db18745a99635b02f15c75f72a3be70436677ecf364f46e0dfe3b19283fdb41597742800d9903648fa349283d1eae0281817a6485d7b14646bba8bfbb26ffe3a68b2effad0f64714b51a1bcc3266c3743892eeff04f99b8a8853d8a3671a41bdfffffffeb5b00006dfcfb364f680a1826699cc973e600fbe4e8842cbc57e77714760a060d400af2729f8f0ae48953295191ff543a1bf7b27cbe34f9c7413c71fb94043006d64c73d5be18b09c5a0988546c5cd788b503db50ffc86767a2d03b4a0446c5fbd2f8eac3fe273fbdc4706108fe13e32cb6ac13cc14d6c9f9f09006c719ecf4b226eabc2a03ac9330d7d03183010d9b74cca55b90e9eb486d8d40f2272d8bd17663fffffff52d800049416465745ee441e2f73870fafcd77282ecd3724dfd04ec4e2a427ae7d79399532bfd02e27c58cafeaef1a8d5f5f0e5cc454fed664f7b8aa50ec5779342c777a9227851ae152167eee949e1455497d08321446d27f51e6381b15a3649063cebe900160793bab044741a29a201a1008a5f45ca44c483fa84e50c8aad4cbc2826eb3849b1273328534baa326f6e9414ff203e1cfbae70e98b6260352315b1fffffffa56c00000013853c7896d433c0bb51461495017fcb4fc09dafc0b54e99221443eacb8296e53fd9f3e3d5f433fec66ce460b42b21ac69602427f9c0d379fe8c955d80ab0a520280f652bdfb4cba59ffde6741786358d2757927422e94f54ce11c67f863d4b26bf57acd47fb9c7ba54c7bebe68d586a3059a91f3e0d4eaf7a49e52e8f58f9eab21a51ae65054e3f2cd7c929504c48d4e1546531e108bc597997c4a7bfffffffd6a60000837cb71d9d98db69f3516915ef0c252a55c93922c06cdd1eaa010ca992f51ab231521dfb6bc66a4fb0dd25b83de44937b9d97c5cf58135c11b17c8c4a41c5cfd71d499a6cbe3075bfbd498e0c53a3702281610435454f2b98b537067330e0ac3b5ed660d30d17ab27c7770bca038d215a730e9363afef6ab89cdb630c0353771b8ef6e09d9bc91d198b0a46b94c4e6c78edfe5cf163008623ec776ce35efffffffea53000056d6e9db606ed96e377099923e390f718fc4e73edd26aa3fcdd32e51ec777883a4658b7e2951e7096252f2ba051a3449e8855b5bc073d518bd6f8ddbb3c0659f05b1126ac9c1326bda467873a0a1e674e899c63a85658afc44be5f26c68daf60312fdf50525456b383e48ed25f40c99ffec74cc4334d18a87f7cfb078bfed9c731777c436d99670ab5be9caf0e0f710ab66ad20d143263006d04d476a9f7fffffff4a980000813b71d340629edbdd1633b8f5f103c9dada6a8d1bfe5a7fbbc36fc15912eb1862a394c3845dfaeb544e3a94749852785515a4075d11fdd17d836b969df8adaeef316dc98061b2801b3c5abfd0161317b46351607a7b6e0b861a61b0b80242b3094c641b248c726f398c3f528cf736abbea0d9af726a72892dd6149664166fdddc7bf868a9c2006423b5d0f5829eadecdd3a35ddbe38c88d0414c08b9fffffffffa92c00004f04b156ab361181eedfc49c5020ee0c78ceb1b075f96cd8dd78f1adacd7f7ce1df650d7bdc47efd1123b6670299043b2d183c0742f7dc324c1df8d176ddec3e98ff695a75ff8a3b7311150e0a809df3d4cf9a7b0c4047e43ff01ac0364204c87eb6121328433092abf44ddcebe3bb53c7a8656399a44942f144fe2c3622410a2ac3899cf0281bbaa2e7b0e75a3233c2b8a6dfcbca5c144982a67aef8fffffffffd2960000000005a94dac133825866ed8ed16d99d72202fafad10bd805dbec7b0ea71df8a48b628e4d5f8eb431dafa5adb69904622d0f04a40694019356661047e3e72f376bac08dd729d4ad300ca3ba3ab91c68915a81e4ea0713ae4d00b35170e039757dcffdaaeff2695ad3513339aeb04ff43e71a4c7f7e272c2de73df30e1ef15052576afb5314cabec71b282d99482e5943459d23d24a881ac13e990d9482f00000000b92c0000000059062a581d6d77bd4d07c851a743d018827097b39ff6195ff4ced4e4bc3bc305b52befcefc95a4f636883e2a442159e97ffe532d897793a5a7a9b44f45119ed132efe2dfdf414c2f87ccbbefa639a15e77f843f31aa749a24af9c6bce17ffbd9238a8e94ba6dd28c9643c25b35afd778ad20d231c04dec6457baf088a9471bbd06e6c11e064ca9557bb1f62d391c5e746e45cff3eaee556a92fd92800000005496000000001995164556e3cc65317333c39cd66c05ea5863ac5285ac27f74e79b114220fc2f0c55587005f97633cf3dd94f8ed166a5336255a8ee0eb771d551bb97419db5ea46e9577a54967f16f6312f98215bb467f1cfd4679eaa29545167608746ee4fbc07fee9793f0c65bc30f698f6339e45dc0fbcd691e06842bf1faecb80c97511213daca5704be707e7475f6f4abf9f1451330dabd333819ac6cd13240000000264b00000000bd90a3e44cd5c99f114199720deb2f590aacf9b0318135bbbdaa35661e7ff78671e46fa0817c971d2ee631b4d6c79c79efc0c8c515105d0bf4404d9e4a4fa0750f60ce1364f75f98448755be3ffedd241f1fce58b195ca6e9c2154ee48c1ee188fc605c3f38c82102fdf30326f7a970c911716d88f4f2f51d4adb0c2358d0d7376b07322e3869816b5a1e3d9009d3b1b6bd39007f4fb040f71024af8ffffffd7158000000082ff2278de2da0b9805000ee5cfbc2e3648c5481582aab240d34cbba462e8c6836d2bee61b4ad7f45e6dd7ee70c99b70df5dec5483fe2fbed3b673370e7953a0fb9a9a728b1296f3381533f88ee1f47891fd770e92a15a06f7e8487c412d5c1062ff4b446b504d97f93790cb5bc8e0bcdc8e42040b69f8a07911e3acfc0d9ae342fcdf65a463d364d64247c01e0d6e67e0d7afc2bda0605219833b558000000a8ac0000000fe2244385179b343e1e16b39e2acf19164fcb3d30d03c4db81bba78e3e78c0aed752733cdc387788ebbe1dd83d22ca17afb96be8f977d1580ab7de0f7ce62657c4c667f44a745050f76282a7a0d23e8a6750c25f1c1393f873b963edf5537fbd5448326ec8bee8ce01cd336811bf72911bb9cf9c4746c6147b9acf5173bc6350c8e408c7d0b44cb655c8318f2b16ac896ed9bc4316afb634c09f8a0000000004c5600000004465ed0f99b7005e95b12ad2781760b6ffe81f9ca11a19a4dd5f402024a13cd2bc2fc523df3a8a51341d6dcfd3007422560dedb690cc64209a5a1d609be11fafd250bd68bc412a7d1d087dfe5e1956b48bbceb0185c996e0fb05da552e5a8fbc0a0f0997080c319951e2ce5a933e0d0c11bcd9aee9703dc60c30400c422a7c0153649644de270a1d1916f9fbfa10433607687bb54da28f3958fff58838000002e0b0000004ce966f29d8be7ce2118f03860ef0ea5c9b9d8ab3d38c2c926c66b69f5874da07b1b1f3dc55f8a42b347958806920cf65be1539912b6302546e44f14effecc4c9294f905d2d04bab74d5c37b81b8b5424206b6f7adfaf67141798e2ed6094028bc498cc49953ab1487d6883329edb5d878a04fc7d8d5a9d6a387dc132504254f697d91be029a71491ada62d36a67ab4536b61f91e6f12a4dc772d7d37160000015058000000512710af987cf38eee2bc3def951a2c40557ffa277e66692189f670f381b7014d660ea9cfca3d2f8b9ef2700b369d402444bb5f7451a096e7cd500749599ddd1cf72bc4956527d1171e59ddb4f9d5ac80f13f8a4e8012aa9945b20f060cabec6333eb17fe33dbb327cf68d799498dde7567c93500e7087f5816bd44a5bc33c05cedd38acd9d1593016bcc89fe1a996a379f21764758a8cea858666616d000000982c00000081fead749a7d6fc873719d7deb39cef84d5e962aefea01577fcef4e35b8daacf187ea5e835559a600629408e4892a12d8457cce5d8de8d19362d39120b0c1a77512c9bf9ea30981b5c87e769d2b46790a98ef4bdb364ad82a0a38503c4cd72a20cfbf05a66cfdcb6c4abbd9e4cb8a5a98b426e7a825d412a020578ca4c33a75f9e8278650902f5c5c593bba885202458ffc0178d53cf4b5b86840452280000005bd6000000ca760607316fe27c343d2344e0d3d8c340a023d5714e8af2e4934bf816bbe194c9aee5e2b12264bd112064f36173360b55d99727c3c596ce1f58a483f22de57b7b1652f5cac07168742055e36d16c2ac8911c5a52cfa64f8cfbc3dcc978cd2bbf14a78be51355956438577cc7de06391b73373eb7bdaaa41bdfcbea88c2ca2b0accba2025de587a6c15df23babf95de7c01aba26a23fb9b8c20ff3d1983fffffa9eb00000276d934cbc82acfe80ad58e982a2b79353ca6f61e1fa302aef634d3673bb24233fa75d3c3228390d55b0d95c1c1426f048331edf90df3c15250efaa5ffd1e6e54d89b25151eaa84d4f0d1e35fbd7ebb67d661c41212ec3a4d92ce7288f9a315aef8efdc2636eede77d7e4cbff200a29a3eef727d882b5daa38519554b590d174e71e1871e01c0e94d0fb6e0a31b36b453870368ed64bad106574a15ded620000012f58000002164337729e7b136b2960b0c20329455d83dfb227ed223d4dc6dce3a96156c2c11a4e0907389b75664bbdd93701310f26cfa985e988dc3ba0109574e6792d3a8ed41f9499f863052a5317cc70d6836ac49857fd6ef5ceb64dae6567fd62556e5bacf6cee1c2c0dc31c54a2ec417de3fb04d682fdde519b82c76172e518b0814bc549161c0f90fa86e047361babddbc31b15750173cd582b35bc2dda7246000000b72c0000674b454a44495a1e4c3a8c3727ae02af9cf9c8f49f19d7a0290fbe5e5b34b9ccddf608fdc6a566b2a2b98c767999e5be5cf3bd84e90656893da60c90683620383003050969abb9510c2179eba9ab57c97a2e7366c3bee5b524db19e9ce00c0bc9c398ff4062416ef5b05827702196941f08578c8384dc40cff959e51d3a368cf47f7723e563d17824b73fa61780370e180a96038a3a554326c0d4ec8efc9ffffff5396000010b026cdd18aeb657955ea1db4043ef1abd67110908a8d76ceb6388d7fd61c230be11d312ba3ac5feb719e6ef1137ce01faaa7681a388f4eeb3de14d7242e842661118d297b3dc976f8f7689707fd27de1eba8d6badcd73fe2262d34b9518a841988a0f0bfb41806725016aa1020ac03238a92dda733cf91dae19882a71d5af81a0c2462d706006414544929476c5b5919ca5b2fdee70a098ed5d267cfdfffffffa5cb0000001212969033def2de2c44c9546178c900909ba62b1052317b3841ea27a98ddb3c61015f4c6402e01ea6534ac2c02fe2ceb3901612880a5f838304f197ad9a189ae2cd5e6397ae9c13ad801576861a6bb3beb728c83e9c2f326800d9bee2b67bb0dfdc4d00cba84fd7f13a2cd034f722aa63c098ac29abaecd9c0281805b9d54cd3377bfa591cc4049999bffb5c149768882760b5d78049a5e6facab82e180000016d580003de120a49326fdb235f6385f128b1b503f3cdd4b49f100d30d98cde02352e144ede81b6d904e4476d536b597f9610e9e5f443470db0c8d2ecd1bfd04f3000235cd1032744108de387e4ebf7b01c2067f97cad41a584bbed3d304a236829aa98761a73e0ffb2c5949f5d778643d35ae865a7582602c240b739a706222813bc3db51bd9675df04722b8f50a84de7d4b7123327679de1b9b143f74334284687ffffffea6ac0001cf50f574b0bc16d92b76b95091f5931bc36e320359df3bbaa2c8aceca1e13900be74ee107ea80bb897c6e5d734b1eb2a100dfeb5f9b03767bd63d6558c3cc16d1f541bf4068cc6a96c7eddcd7bc1d9fb302d5d5cab008f34df26576563e3bcc8d345d2e8de3b858dbf369e258e266e46a78ab259292212e9cc88b3746545e9647ff6a690931de35fe981613bb10f9f7b831713fd7d834229b76b2c4ecebfffffff4b560000006cfd960e79832d7f63e9d8792b9d2c3e6dfcd191a106908805f1b4f63c0b73e80475da9896028f699ea325316ba8956bd40d02dcb4a7979752ee1e870de063286d9f462e7651f4208ae02f67bccb25b566eda054fcda28e9340aec09bb39fbdccd158020674f0b92570358e533daa2860bac1825072c143d32f8bb2247dc8711f2d4bfc4729d19e5b3e767a6417101dc29d0ece6d5bcea941b36c6c07fffffffad8b00010b982239dd05c66e118bdf9625c42047bf556cb66159cd40bec9ffea98abd0441528d505c0f7f2bad280a51c6281c9e25419f42d09b2fa28e12efe8d3b8df4803ee4c0b45cd5625c748e0e44f21f53622cc47a74d1b2107c8c405cfac4b9ed1dfa2e94c8a987f81d6456a3e26e59df2df32c60a15247029b153b76d7e189497eb36bc43336dffd0f4b317a59f8b61211e909d8df461e5aa21570cc0fa34fffffffd4c58000a95cfa384d1185368b4281100efdd09746e56416485ead9fd281e85830aa06da08a01335a3be961066a291bc1e179663bcd1b97512d69649d689770391c9cdadcc0cf28f22ba71751506ea9cd8b6ed5647afc01346a8ed4e4d7e2081c682df25463550dc535c3477f22e98fdf5fb5f1b0cd4418ac87009f3090cc4de6d68049e2eb37da22ccda20a8dd49c4f763dc5d745b4208baa77b882a1ea7ae966c7ffffffe962c000000acc173d516f319132c9483bf298e817c62d429507b573914d8e4ab435be530fdb3e45d997ed678a4f0951952d816a0c72f6ef122381aefb43f35e77037b2986183eb5821cd5f00420e9ce8ea5101222a62fee998c88054653928dccd4db0e5057574341460f81f1785b4bb1c3bc8c302bef7fdfdf6139110ee9eebb23577252ad8bbfba244d70bb1dc83f965ed320cac87d7c0c43c2c5f64bbcff709ffffffff5ad600026d7b05c2762430af2909a4d5cc48cdce842590192210c745bbe0f45676b3f6ff197889bc97e6d84b786d87b851db078fa93370ba109f850d6d4e537ca9fde88c0ae17c2eb6ada6dda976ddfdb8c97dcd245164ef42ef0b700beacf45c10afce58eff43f9778eda5949eed1f92a886d73a466cc95b27098a1b2b8c8dce6fdc12964508421cc12a475517d37d80a46f06e1cb6fbd5c29d6374741ef000787fffffffa96b0001afb6de9cec24c7e902e816682f573a2f4eed6b4b3484b8364bd8f132c496110a2967821d8b7f7233015caeec1753d2a0d50c251bedc47dc2fded047e7f911337f27ba85880df765db5aa00045e4d254642ac13d1ab03088c2b76faec7bdc5750984a93089ccc3cce8be14dd192d3af14415664aae6752f0dbb7a43474aef25dc672eed8420b6e017d71cffec322e766a4518bb1333b9c62d20b4d92c113fffffffd2b580000003dca251a003ff28e62571f833a2eafd1816478dff5948ec0b7d7b09a745c143e83af221343839c468255ea3f29499da18cdc70dd7fcff80325be9523391d02fe0d76fa4bf1b29b08a16ec4bd26493da2d97d57edd37825da2cb986a08c82d3e998342a1b0121fbfd4bba4fad62affafb743fd0e7d703be1d3589c20f39ae6a916f8265130dea04bce4fe2289e53f0566e428d1881fc305756f7a51fffffffffeb52c0002f361526728dfe2d890e70a0247220868655dc5f45751361a518b2350ee2bc9e94d0efbc7d7542e588615ff4615916a8b11865ad5ebee7c5c2b0cb94fc55c64566f8f7c8a1d77ede324bbc3d2a0921f7f4417b041536c42900d2e5f10bbc92585f866380c0749dbddf865529ac91f9a5cb8d77b8bc07fcf1e98283a70608149d1210b55afb5181e9a485b64ec83e2c81aa677a5424561a7ce073374ddbfffffffff52960001ff469b717cdb2c030554b1ea9ef2fa9176dcd7713805689ce1e6c448b093896c73696278a1e1231986885ef7ee6fc87af53f320e51a193b01ffd73114185e2a98db4f0a86e723e7957437d42bd3bdfbe1f120af3f6d02a3e8146e21d34c15dc2a19c540af0b56ff29b4392a02b6d5f7a0a9bf5b8dff506b2c369b1d8d62f60b984f645aac7ebec8c058fe1e897bb96444eb80463977893714bacfd2b1fffffffffa54b00002f0fd605e4df0a03508f62c1ea536600a59fd88367b56f264141437338fb1f3e5672ce17f05f2058de63929854eb1a494faff01615eef818d9519fafeee396f3c4ff9ad2067475e279eca00a019244e95d678195c81ffb12077b57a3d3321a1d5e4e9630b1550e1a9352eac6b209b8697b74364c3c40fd235acd625eba65ece47c873fff4e7031ce3494c654fccca94aaeb3becb9057d312678ccadf8fffffffffd49580001cc6957f61b301616993c519e577194e82104a37db0a491d80f881e49d21675aab9e9f68ca32a9f85a0dd25edc4c917c9f4fab6cfb9e1495267a582950517d2d2d88b8231aa3ffc384a1ca3caf198332e62f8d69e7673c16f0613011d61699ce0e71a94ed44e4303f1196c5f7c3b0fa00bf34f48eaf5769bd615b6f40cfd4bf11d67de4d2e0e0799b3350ee738e8c8b0e9b73f0e20b904cb5408773727ffffffffe94ac0000000005e4648e2b9e7398b988867a54cc277d60dfac899824f915e0af4dfc4cf00e1499d142adb89b62f31b0178cc914a8fcd87242775377b5dc77547f41ab9d6ae7230fa1fa4b3ab297076dafaa6673022b6560947f3953fa384df93b5de703e3bd37cc828b9f1d4c363e0b9bcc8192c029a5c4c120a5edb0b006ddd736b78994c60f257fe57bdbb0552e765fda9dadb622d87720b91fe8be89085792fa00000005c5400000000c6780647e7f4c5693ea1652048157674125d7d75d58fb34c7c18ae51eda8282bbfac4ed16e3251516d39cdbc78508143f153cf24f4a01aca174ffa77a7e1480060f4ffcca33b61e6a508dfaaf32e84fbee4cee0689a85cb6cd963d3d03f7eada2fd2c5cf62ee78590e5101ebf51c7e2544c33adffae0c66e67ea3b965cf8bcabed67c4219b2f8df9355688c2555f50b6546e4040823172e767d001900000002a2a00000000dc02d1b8273e5d7de2b980454ff807e9ccb337d4add716b8c66231291f826eb7c182dd19d451431c2b4689156984fc656b8596709932f2f6dfec1e7ca60aa52b2bc9780d995a4a4e7d4bf418544dbfddc4bf92255e9ac6391799d7708d90c125759f2b6a6a184eebffbaec87dc364ccc327c076e68e9d2bc0a4a598b8a7d66d69327ef13af68eb6888c8c87a5f5c7399c8af9a395cbc91acf5b338000000001315000000000fc17f54472360a46a53f722034586ebb1b98add8bc668fe8895c10067de90ceb32f711c38af5802e9d245a6d964ac6a2fd997d8eddbe7c1b00841b31978ef8398169f0cf770bf72c7ad1a8f2665a3d4cfba5de327af064104cc53a0078120dcb2dce85157df65a97f44b05cedc78a6239c26f88a5c340b10769d798c9aea3ca4eecf34324e8f1ee8fc12804de5000fb5cb40ec8c769256417a28ab3ffffffeb8280000002d28fef4d3dd279e1b8f84deefad310a60377d6ab0f4b1b10236197e74250cdb5c96187124aba7f4677861f63b9be6e63f6c13836a53e38a973e20b5d9345eb200509301f242f13c1dff46da4b2c23f7c97a43d4c1501d33a971bc8749d9582be91cf0dfea7081320bb24726d82580d70fb6f1811f05b0d4a1cf6287ae1af9f409a86965973ea110afb86d41ad9cc79f9619694a154f5c26b6b7d68ac0000000541400000009bf71e910b5d4ddbfe554a93ba6da9ca22995598fb2f938caf32f181bbfb7410b75af32ed98b1af6b62124e8def34b67661b96edab96c33f83131b2109d331c89e6af1de2ae244c71c5a8010b0fc13c398b7fe9244b3213fa6aaeeb026c3c671f4d266a754a58127c53a1b84ae556c023128f187c5494ff3a58daf7ec4fb2598bbb4e2a78e6f389615754386712091dfbff7ec12a48783f656011677fffffffa60a00000001fa2737224c5793c9b90a12fbbaaa5a5df13043141af923935345e4127fba45464146da2b2a3dda2346baef3f68eae3e2e66ee182fc85201f7484c39360fd26a5134f8427105f09da55a5d626be8a1a875756fc12ca98eb4b01f255439f75b111004320cc0e457b95cd4e6cc00e8bfb8ae69603964ba4baa00ba79c43002e6c63dbd5c06c69db446fe48ed37bd4f77552c7e1d3a8fa17558d5832111fffffffd6f50000000fe2b50f413efb15e2604a08fe9cb50d1f7904897642761dd3ba290e276f9c48c33f5afdf6bd542cc66e16cf099adfbb9457a84f5adc2451994373b6458c828e95538a45946d01420942681e6b97cf3e6d1b8924c38d1dc65aed1992a3603336bc9607e4335c015b713c70ad5111bbbc760653484803d79ada57656fbafd5122c8e71c02276634d9a84856de00064633a6c707606882b5f6006a822dc00000000a7a8000002626740d28daafd679e32232effba34eef6cd2e13e3d37f9eddbd5ca2cc075d87db9841b0f26897b1bcd8224d8ddad97cfb2bdbefe0da06e273863242c33c8ef45dfef07d0d1d2ecbaafc9f147403c0a044cb501e56d30dc7d3ea16358f69d9f7ee5be478e7c874b839b97f5cda712d90c477ff4f6ee0ed4fbf82db3dd55597ffa59ec2859de3872c8294faa52d6a65bace44ffd6d658e941d8f7241e400000004bd400000017bbb3e321aefbaf74e8c46d4f70d22227203614bfc6c4ab2972e434f66e9321e7c5d00c8aee092a1c60931214cbb69706c736baa2d76ed51ebaacc6060d4ef08f897af76af31554a40f176e47f90809ad43b84c04cd2e7bc6dbe738daf46ef4e79d5bc706bc67b818fdca06d93a180aba7906aeae8760d20d32e514dcacaa0dc290c4ff0d4ff69fd69e7f0b560faa6356d99ac52457e79fbd94f4991fffffffadca0000078066d56220ba3492f6ba2002da1ba1985a8ba5e422c42c10e4750d601f8bdfad9d7120bad028d3e861e08cd51b9a06a0be1b277e64650aab08921c83b2639547f3939f2059a1836951703a6b3f89084e5e98463a1288a609770ae4bdc462464c64d9de2529e4785752f687fe15f8b970d8a0c64ecb4b88f63547ef85e1968f8acefbc288c08b7bec918d453da2bf2c0ba913a9f6595505ad393ade39bfffffffd4e5000001d6549bf318b18e52ebdb825c885c6a56cad2fefe5d56ea4ec1803884a62a167e74b665ca894a1bf4011beb8d10fb27837da54b08db683f1d91b7aeb4dcfcb90ef7bfb582daf1381ce5be3e28b0bc07f1ce4dca0ec77ba66dae5ff51edf5b8b8f372a05884af4ee3ae21c20420271ab0091f7607f04cd19f222ad25cc7d8699d6069fe68115dbd1df1172743deadaa650fce22dd3c94401166a55e9c81fffffffe9728000000753da94df362c2a4b2a88297f56bfd934d8f84faafbf292ec78a5462fa0a4511e45991409611e01440be71ba89a4f23385f207caa67574baa6e286ee5a21a260032661761cfe23dc6fed5fd78bddc0736037f12d086514c8db442f43df6e3b6adfb16c7f8021985c4d5290963cf4dd7cc59896f3f8d7ed456aab27cba8897eacdb4a16b6016d5e8d0308d0dec642d34932a2b64b8034682afd90e6e4ffffffff5b54000055ff9e9aabe1fafd6425d1e7b628937d765e177a5cdf80840af09e0051363af1e7e749441c03eaf2938a508135c76741250ac4e1c8752b6c572773cbced661d69feeb8b42dc29626c769f18a75a6d92c674b689fa56ea39255a4081c5ddf9909ba7526ca5c455200fdf41a197f7f1a5068a6571b4ee47df1174bf22300bf3cb1a1effa97636b091abe7de71b377db7968a32963658054687a6cff1d67fdfffffffa9aa00002d0a8346e5afd3f4549bb02aff2ba505bc332a759975f5917d34e8954c4394daf161646c909f52e71880ed573d8e59492aaa660e9d17275c695202347c18ffd903ee5acd5c4b4ef99ae5268be42f47a38b72bb677ef9ca5b7404a63ffccfb0c03869bf63a41cb2ed8f06469ff1fe5a4eecf308a2080bfcbce53729ba8c6c726ebe2a4cccef87b13bf4417cc699dc164a95455511fa50f530052f4b1a396fffffffd2d50000000f8136971f1aec2251e6a46d0e95bc16c7b4ebe2737641f89b1b969a5872250e90c50dafb7a6cf88f7297e05197b87b3c1e5ff73305315392d1d198dcea33debefae768ca7ad7d2d57b35ecd2e3bc625d4f4e28fc1b82ba9b1cfc213dc09b100588de90a80ac43c6760b7018e9859804af8431cb376b55f9632a2a57d8e894239629cd8db2706519c1e0e86df17fcb01aadcf96f5001b8239a2572aedfffffffeb62800018e10b28e17f191934ae18eb2203758e295581ceacf85f914db6a8e1c3c7c71576390774864645c198f2aac2ef4bbd460298d53daa434123981ac7fab8331d1c6e30c18fbed489c911c099c508e40e84d21765e3c9269ee2d660f099e5049722327de5b0573f028c0b8c07d622fcf2b597c9ac252cca05fb9b8498321f2d78d8d2e1e651fc9a94763a0bd46facf1cd1d4478614ba1f8c5f28ccbb2ca3c77fffffff531400010bdb1b07c1906d1d5925bf111bc7aa9ca9d0612d0371f2f20dbc15cc016ce246426d7b5a8d39138c1dd095376eca2323386ace6ed24caa3ec2ae230d88ee548e6c8426ba925c72651aacdebbf730e7238add045b89b707be40f5e09badd45ec297bbf83149ccfefbc82244d775bd467dc52cbec07c92a1b19469d0a02a5992e2c84998523ac7c725f319b3a3841dbe47008a84f8aec55d30d4153dce51bfffffffa58a0000000d06f8ff24d822a4998d98d0a0678bb22a87681dd7dd7fca1795dce53ecf3ca68c303b8534073ae68129071560c546752c3c2c6efeafce897cef7cb93d24b2cd01bd9e0610199ef454c98eb95ed4afbc7ec82f63627a6bf081998f9d02431cd7e466671f6f0a3e2528a429d5032cf067b15e473f73d4826aecab034565acf77c70979a8f5986b8efd5752f5bdfa5e965bf1363e5d3a85c24d33f10ffffffffffd6b500003b9798f5faa76d0819b061f35816adda7b1b303144162bb10e0be67c853ad8ca2447685521161d3ba46c0e4ccf55d2fd4d389d86afa97592108346a0565bba51ecdd270e67667ec535f92473c107d84ae0c782b21ed95f2770e961ced4a7ac4350ac55c3397a78969441020c8d9095ef570e0e204e68e8ef7d986ec923fcdb57187f27e26627bac6df2f6f2b54820879677bff22df28da413ca3715927ffffffffea5a80002b2ed078080eafc6241263f31dd49e644e8f7d6e175849ac92db260e90671e68eb3a4e04d5573ad5ae2a4c8c3c17a5038760bba11d1ddb47d70d8bdbf92c4d992dff6d787174ad5b41137a070ddb6f4ec99cfad106e7710d0713c29c8df5b384de0324a077bfe2ec095ab95b709fefd6e568008e6f93e19fa45361508a6e6c20c0404bad35a055710725fa004fd3b605e38f642a48923c677344a9104bfffffffff4ad4000000029316e11557ff70996e4bfacd17475365642fb3ff90db4807a8fcb11a2e80d7f0274c1622d02682f018e9c2a1b8669165de84b3e553550021929b8c22613575408f9fc32a121bcb06b9f2dd36edb7e6c90fe3a9e8cfac3e6c87baf15b301e29bbacd71675616a7fe327c351e41caa7524d7fe09a8f57d4137906815f7bc99c60f50198b75e9c032898a96c5bee2a0399ed708bb0152cae4e4a518bfffffffffad4a000049b61682a65cb43416d685761f2e13ddb9b9881a52a1705913e35c951b36185fde49566564de3bf877fe949696496c5ba347a7b1360c6265d0a4b3571d62061fc0d2c59e100b0609cab3d6a3bd9f9dfdf4379002cb75efaac848a42c75094f7778091acb029a118612cfe8b51478d6ce26833a4e5bb4a65cfc3f72d5fa40767db3f7de406e850b7dd1876a3016489c62ca7764e8a937906085e8dad1dfffffffffd4a50000332cd8a251d512515ebbcd69108d8ad65dab17d37dd42a90855209fb8b328578c0131990732ff96ad85742a6000c62093a14137795ce76835665ae782248e7e061856e87534efac35b048c71222feb735b29ac9fb5afaa452205dd48feeb48917ba7b6c54b5f4cd3396fc2dd863903b1eae5fc066ba47ccac1fec9593af94661e7076534fa72ee49e8b53d4da1caae9c097be99363cb2e1d7962b930efffffffffe952800004a7bfb49d2b08821bc0a1b502fff0c4514604cc80f5dab9008512258310880954ea83f74a07092282699a2c591dfb7a6478473ac40c8f3e345bf4e3e6912bd0e466d5f12a2f216c437463b69a77b7aea062de864f259643770bce1c134ef25c53b70e75fa97a5996144bd67eecac120fcc7d5e3ee384885471a405556e3b3b93907718ec4e3ed2fb2e6c0ec50668b67892b7faed8122efe426dadfbfffffffffff525400002d8b038ea67f6a3f2b4021658613f0a891b547f6467e469cb1370299b372326a4f52e3c38672368e351b04f0591a9e3f804b723b52e1a91535617c19d1d0807a2609d7dbc349fd4085f236fa5b2990bc2e312573c7a952d65b9b014c1b0ba25003de3a41695646743c4ca39b79d627c3ee830fe1cc7f5932c8582dd2f941c16449722416713fc00f5a25490bd38a89ff122595417cfd428b013d465fffffffffffa52a000000003b2b1afbf2a6557bbe9473db0553d5615680280285501dc45793a8fd947403f1e7889d9f9a0c307d81fd75ab035c13ed8ca07fa27ea070ce47df1916a6d2371eec33ad741d33d21ae1127e2cee5dea1886b5df0015d67ced6aa3d83946d266b045670b0c78d337255f5e213ca9721bd49e289efb458a6d8c4897882d4f33334a38c3a314d28ca2917483dc1fdfc66d1e142deb255c74cfddf7af59ffffffffd504800000003ea71e64a34622239f798b03c4051e662601ed6b892d325fc36a39b1b39cd650103e05f185c0d1a168121516d849bd01d02770a1c202c296da758e2ee2681700807129e7fb8883bad873bf0ffe0342664168bdb49e64c83edc1e8aa4e37649925cf46cf20d221f544d44c9841e79cc455891f981838b3cbb0484abd2b1ccc3b77c2e404062001f7a1f02f5dc8481790c0cae1db65841366d7eeeb4ffffffffe98240000005cd7f4b9ceab6c5539722914738a8fa613cf372d1200ad4cad7e4d233a5cf1ccbd5bdfc663116243605a47b859f6d5d7573d87c6c831b0ff16c572acfcb362e5b9ce419455eb8580941fb96bab00413f01fb8afe25e7e36b495fbb6540da91862c2fa641bacaccb52383a23ffbf2b480a7fb5f83f88cd795c2d586fe606a44a7df23f64e8fed93612465287dd79c000e0185d692229eb72be26062280000000053d20000002a5af78b26229104faf632a5d90ff50ab9e7ec4775fd99b1b9452781c18963b99a2c595636f405cac5dfe69a221363572b6c6c2f2dfb5a22ea5619c89d213b39e0d367a2260e35aeb8ecb4b28768c2ff9379b2c94a1f2b62901ce7552974b11ecf4543241498d8da25dbd14b817b5b8e4f7b3a84fb25d3ac0d2b79ae10053eca77aae40da83007399b26eb33e3fd87f257496b948d44647a911deb240000000025e9000000b91663b1bdf06074a5dd5934d11600a39cd21f2a09063117a717dccd036999d3c00dbebb87bc45949896664c8bc2157795a1db387511b1cc2fd151dd9999912e24636ba63384aee5f6ee52eaac8f058dd6b5d1b4ee6dde1ec87dcd64c411b9a7f07a75f93957c6394763b664827f6fa054c323be2fe0423df2deb06be25227f43d6350a6b8ba2cf60cd0b1f09ac2655bb5f6c61523dd0004ecb347a7ffffffffd4e480000048ef456e6ba90fb73c6270b40db7c83602825f2a6b45c4a5d0f247baf8c03b839926de225e89993b32870a7c8781074cdda251f9785e6ab52873d916481a57ba2997c08a1eab9ed5f81c0a2457101eb5f2799e58b88f6da0b69de54dadce286e17218206f6496138065c29cf703ef0f7613e01d764d64071b54da5261acd68e7be9f1346c77596b811a4e99411e1856b9224c5841b32b11ee7b32f13ffffffffe97240000183720110b234e7b4caaf94e9d4765afe3203c939183b4e8f84e8def7e566ea32f2a8937af242bbc58ffffaa39490221767e292cb6495dafebb5f3cdf6978c82f18f68c620c0155aeab176e663095049fff7f48ae774aba65d71e251e74fd6633fbd0fbaae692dc93d787c0cfadf71138bd266571962f4e490231c3ec03f78b7737e3d8a305370046e58902f2e834bd5fb4423cec7072377ab0cc8f7efffffffff535200000e72e83f399681dd0da123d5e5d54611ed43f88f209b3e9e305f8ab16637328262bd7e0c352ad3f1e2965b1e46537373d3d859f462d7e72e42462aef18fbae2ea5a735850d07f684c10a1c74965fb0002cf03ef20b649b35cc504c40939a17423b25ccd2e1eb1aeb519d4de973c8381cf89cd698ae868c3982ea799df355ec8f19636482f7779fe2f6c2090c9fb44d65bedee8f86f3538fb694c320397ffffffffa5a900000f70eb3f0d55e596f0cc50a6588a54bb0377d606362f01638eab6e087458d7c15ed02b0a0e88f82ab32da628c652cc1564fbd56627f04bec6f8aaf5c0d3769150922c8ba452c0c241270f21058ab87aa4223add7f0f34c28af8f6a1c0321aa966826157433a29ce759339c76559460b7d48272ae7c8bf2a7d67f9c2b5122048b05c50888fa4d0a524b5d0c7557e6de7ed7dec5593cc9556868de41b8afffffffffd4c480000b15a04839a636db0d30e0e341268d701100cfe86b89da375621fbc542af73c20e6ca828448431db4498415b8b2121739d7a0e06739697f6026a08ee33a2e14cac3f33382ab57c24bb3423cb99799dd9fe149533b9f843afffcfd874a35d35117a7d91347222282d56b199e6205b21d50f6376d4879242070f755cf43d094d211165c44b9498ecb78ce1fffdc0ab72279fce7a6d604c8c01c2527719d7ffffffffe962400004cd95f80c5a75f72c54edae57150c8a05de6426f3b0182c49d050204b3137a24a9a49bd602b58a6522e60453cd8b25b0f8cd4af094e832e1d87e1d3f02e13ac7d8a4a865b14cb8b55519a5a02fd199b7af75a4f1b080e622605959c3b04d05befb11b4a171ddcaa06bbd6618df4d1ed7d6af7439719971a93300100f1b117faabe9c82b10e5e3c2bcebb58fc22e1acbf2666239120bdcfd104a4ecc23fffffffff52d200003a2486e78edbd9fabaa9135bbdd5384dc79205b8adcf69256833cf7d76c72cbc1dbd384b3a656890f98c8cb53adcc7588af4186255ddcd5b08109e669ec6ed2ba6f398ec0d0dace1d28a432af4547b3f8bac38e6b2fec1419b2bd30cd33679dc6f8a3a4734dfd072be68234fc93c5183a49f6c4486fa18481e082aaf102f34752332668dfbec6a99ca15d2274397cae98990f043f15236f37460238b9fffffffffa56900000c1d92257980038044489cb9fff4238894ffb2d4090707605e5595abdc6a1fd46079edc8955c173f1e483994bcc9b638c779dd3b07c22ec827aefc9daa1ee2a3748de9c95b41c2eab73547541b6e0223a8f56770a84d8e8a7cfe8a221c1586aac6827fc83634a78c102df319c77af099b02c6bfd31e1cd5987247d7e29f9eee497863a7d9b0371526e9a30a67e9d2a968fb372aac6a405f2a5bb6d5fffffffffffd4a4800008a3025ec91045cb1adeecd0e8310a1aadd5eab3237d80b07d380b2986cc02068c90d182b442f6965efbbd8c202d3f68024532aecfed71356078a82b5cb5b1bd1cd61639320da51d12a93e932fe83b12c85c34a5043985f4593de309c1341a4187ab93d97b62a41aecec96f1293474c74bb86490e2a6f8e2e60613c16e4b7f262d74f7fa2861bc87c46c7b6070e52037da22bae7b4c89af3b521578fffffffffffe952400000c69ff36f872c15af4ac59e2b2aa820b8365622157e4f1ed56b83064082c156e37c6b53e1abd6db15bc445cb984ff3f10beb689cb576d3508b9fe25fbc2dca2d0bbce52dc5d303cb5e8bb4919be9e9d1abb2516628643b5e92ca25a0337d30f63492d13a9c3f0eee58b74e6a7cc75857f76a3a5fd09616b8bd9b5638e7b489eded692ed20d0a787f326757cb811173bec31ea9d240307d50b1247a9fffffffffff5252000007972b4271153c5fdc8ab03b9658a81c1848e153b66a611a1d892b199de85dbc628dd0a096685e6d08d9d6280ed9c50a9561e85f387af18388e594aef84d6abf0656f94f4b36ff8ac0fdb3d46486ed74b25d863df69c38790f44803759d745b800a509b5918e61135f621b44944e5bf5fd15d7faf76a8eddcc0eb24dd435a03b61930603bd8aa0028f0636d74dec6c552db0ee3594d4e06c8034e10fffffffffffa529

def lR2_xm64 : List (V × ℤ) := dec 1321 308 0x28f8cccba29702260f9c065de6f645fb3d60c7593578129c446d1b3b9e3ae8740673f4f1219802d9df57bcd30f3550d4c3b01740bfbeccb0ce7e4a639b8f582fc804a6a9f8a85f86abf4d722d4e3c518c3b131a6febed9c5d7ebc9067c2b2bbde078a94d58dd466ad4fab261b22ab8e0ddd73aa58b119f5184e635c166ee25e5ffbc1fb3a407c3bfa85fca6107114e0fedd12f40b07aff204ba120d47ffd73980000000000674c96cd2f89bbeb9f00cbd4f187b43d8e4958242bde201a82f2a1fa023aeebf2352d2fde9b5ae3065475f951bc745312995a33a9145464c74cdd6df1353323b2f821eca0bbef804d10c83156bf4dd285cf1d67fe0d8dd19181ab9ca619cbaaf19b895a91fc4f171bafd58fc9ce44c1f8d8bd078c6bb6c8dac051c7fb72dedb69d2abe9962334fae0158d1b62a28511c72345fb9968fb3c17acd5a925ffea9cc0000000002cb5b106fca6133f780052d190ce8c1b94659b9979f5bc90f9a2ee5ccc89507fa47604f7212cb7c19eaf9ce3bbd24f0b458a595fd13cfafa3a1b1a3536027c7d6e440b07abdbdce2d428fbcb8ec36355fdcd9e0d95ba53936064c79f76b8ea71227f8a4bc221fa63cdd426029bd722c6edf3406252b94b66c337995e87ace810c9c672980782cbabda2fc15baf9555d4388b9f9044b5b3900413d3f445fff5ca600000000070b91fe9f8220a9cdbd4de6d670c78af0ae1536880e6e7ef82c3dd661b7746d99b940ec1b8f76a98ae84b934a5aade78df9262c3e91ab0f855a753e4b78a241aa64b480cbc8f3ac649cc3bf215ef33ea1c22392a411a1144cd877c8bf0f80f53fa63e037a668d880e156c875b923f6ae4d6d5801baed4c014e6c498cea57aac13591deb27939485e444efc95e15bbca3d0c0a2c7cf43c7a38496060f787ffaa530000000004889ae7d0efe9134676f88aa96aa2a6d8753ca9f515cc839648e8f3df38796cd191e5ad0d761bd2c27890cd98dadb50292f7bab74f57b06145fd62ff49753690b6d3e7cec423266887e4359962ccd50f7348889734a2eeb343c7154e5495d0185839fc0985bf13df2ea13e659be672393fb2383a2e76a185e63abe046f12db3bde82c4c554e421bba5bafd2c004b4e228e97d5a856260b43329554aa18fffd719800000000b6e2484726788218a6259a6b127ad875369b851fb8f6112414d75326add35cae989bcc3a0c031a5c3c98e93409c3b6c05f66e0877efb2e402e2f8776ac4d0a04ece83b3e2521efc51d4509cc312783a80d97b40878ede4db9afa1691ace7296756d355447929c21c88a81494cb4d3ffc7b7e95a2d87fb67c607e3806cc544215ae01e9d67a101ffcb83974430b6a4bc16a37558966ae580419d8f8a718bffea8cc0000000037e093df9de33acc34be706088e6b2aacb9284c3f3d35b4872087e2b73fcd17574cf98559037595a79004d43b925b6149b3366ae12ebb55e0eef21ee6409b9e5837a37daf984f6f80d61db44b4e485f9dbc106b7549545e07b3a2123e83f3949fa459b35b6cd0fea68e3d30123fa3adfc3350b0342a64451e4d9f95111c3f97f5356fa234cb7c608908572c27293238e197993f168ecb6461f33894a03bfff5c26000000008ce1029598e126096bb174f3dffaf9686af458108d4e6636eb89c2878522580b37a33d227e0c073febee15d5cc1cca5a11174df680c95199066ee3a5d647eab5a4e92551ad5ffed7dae22a971b6c71bb81a23a36ebd2edeb693f5fe39f8c77dfe0d3b189d0cbaddb688aec9ed396eb8b3dee669e03479adc690a6d783c745b52f18760e944a48db17fe3d9434717f3e48471d94825be044c1f8c19e53d4fffaa13000000001bebafdb563d9254ede7d277f18bb49507960fc5535f6d5bac28fb38b625073db06fee20a2b3c172719508c82cb16e3585164d4c2acbac323ea9e593f7d8cd4c32c8311db2c26870a18135f26a18da16867bd0bcee6500043c0dd1f98f61f2d5896ca3484ebbde0e472e33f88e3dd5024f01bceec5c620a15346a266ecfbbcce4953b5b550a23885749506212f9f1a34d7807f0365c9a06f878facde9b27ffd6f9800000004664e7176e19efaf8db6895ac9126028bd25f1f245a766877020a0c06292f3e33bfea6a145f7b3b292ba1e6c22474bc7e035bfe18ad8e7a0bccb286c6a8f41d66dce412a135733f2007af7ef82d4cd5d168a1220b01b50bff815014145d8bd65b17dd9c3ae97b2f07ce44a09b2843a3b67f1245aabe20f527a95ce33ce48c03204d6195b65a3914cc96bbef9d5b23ad87fc6cd7c15fc110267940ba078cdffea7cc00000000a5f9be00fb592705dbc19c2c7045505e68b0797169455db91da25e28f19dc1a9377cfd78b78913490602899ba1bae9a9c47f9c84f28f448cb55de47840e96f90d694aba5e0c05e733f1c2142723bac45cd65b635057c8d0edcf4081f6c5fe45459d0a0cd68c03454146cdc723b019e7a265f858cfbd023d9c798756f6b6ec12269404863e74cce560c43e23ad257d66c2ca5d52b3e2dd8c35deb1243c7dfff5ba600000001a2760e48e134c69e921ac409a8e47f6e00113729bb541ff94ec411c8b507186cc520bd1468834b2dac365164019bac3ea5f0e3d936dd36a26b526890de265876d36240cf0e2b3aee11d1f59154d32f4380fac5208af53dc9fa973286ae89db75cc26c9b1796754bc7fbde53d058309110a50f86d6f65d7f6256a5d09ead23d03b82a011b443861374054379686e5c784d262bda5672cd9407f1022d8f727ffa9d3000000002dc3febac5037b5b7f16967ee6326be7ab55e8875bf0fe472889417fd02088f1e21cfec515ec82a6e06aad5f6ed70229dca5e02ac5a9da046d7231d3ca58f0a3ca4254de86267ed0a6ab24b81b0d01008a459c01c6ac74c0345d2a8d388c7589b85208a1c4ad3dca5849829fb503bbb20d5fadadd2cc82201180697f5f607cf24eb8b5fdd1f1b271784b6e53f8d3ade37968a4c80221c309518c3d0777ffffd6d98000000073629ea7d2b819d0cba9a9dfb07c86bf7f268998afbc206e101ab56d6b8c6227d949af2ca2f07b3a164a2e0baa6664bf16db9b78a54c2a14095468560b9cf265c5eebaffd214ede946ad64ab0ee1835a8e0bcd59322e2ca4def86ccc330f5984495e03bdc2c539d8ed38a893824b874f88258bd7e3b614c689fc73cbba61677a61ab888ba99c60cf911f21ca433c516925dc2aa88f1eaf18eec7e936e9ffffea6cc000000008805ea5e0eae712c472b2ac807bf7df16daf3b838dccbfea85ffde30b2f45a227e0c30331d98e15fabec05ad94def8f4b5058f4321bd403accb527bf779be8739ba7f2e6679746985b03823dd80daeed4de076df67791bbea022c85b4e9c2d45d78f850c7d83e8a170dbcbea8927c60bf8336a8b2efa8573bf7526c69719fe84d1336f70c768d4353e96973d6d9fc2cf6bfe0cdff8628709de9459edf7ffff5b260000000156f1c3f726a9b6fd249ae6c4c4d2a03074aa8a19626b607dd7dd075590f5f7273715fb9364c85dc7dc9fc023a7ed26fe5ec08d0a2e4e86df17f55bc90db175081edf49f274592f2d2909b052a7fced5791237afbd32e454094784b56e199a051f05046c55f992c29c669b1118224145d5d65885ee2c20b5e438860cb8041a715fce4ef264710e01f33a7ebc54febf9b3ccbb29c0ba4b439bb9e83122c9ffffa993000000000eaa935d67c0d802f8007118d28ac52352f95a45c2b0b569c095dfa8a77540d40581aec9eda82983004c28f3e8ac866ca925319d2bdcf09045a77acb7b14ad494fdb4e0a3aa429a74879bdb15cfd16561e17785559db5c129b9c0f7c0fad6c1847d3d0fb74415b0136a91f9ed79e5805e784b805fae7ac604f8a14d7362906e80a8f87380bd4f5e31b8163e1bbab9f45e6d810ea22ef8ebcf9c6108bffffffd6b98000000024fa1e0185f62a3a3ca572410978c4a5e27bc0b76fde9027535e94055072dd520174c1cdb45bac5f1bfee8f0e9b5e1e44fe2736fcdb52b03207cd43dbcdc83fecf353cd60b217659a1f0c419c857a6cec807b79aba825fa915261205d8e2978988ceba3c01c83ab9180bd654909a2de577a9a82093dbbb3c91c15d0c6b20b0bad78f6f1d99298b12dd95cddd9404d781ca943682e63ea0c741892cf0ffffffea5cc000000000aea1a516afaaca8e82ff4e8cc4f74f09d0101b0f0243f90301047301d5d36329ee37c1f33d6723dc4afbf387d8658213c631ef7f103ad12101d6155f06ea4ada0a3341f6d20dd8271785d89f1da1c8787829515d7b51ad8442cb2389a8cf723ee02d70e7a3c8b2a93d729645904b89347155f45f04d26fa47195ce7996bed53612952c47fdff87961dd5048bb4a232e11000c966d58f91b844bf47fffffff5aa6000000001b848d6657c90d908c634f12a1d6e5b107cd361d593483174fe720c27767574ee350ef7b50a37a52af9feed70145ddafdc3173ac814555972a098c1621629dc3943f6ec302546fe3728f742b00413aa5ca70e7e4435b119b98ab3716363d76b9b334a26830f44383ca73f8cdd0d1fe6f3b48acbef102c6dfadf51b922c008385177c9a21ef01260221ec816368333b2b01eb523db14c5fd5c59baa5fffffffa95300000000000ec694b98e20774417ace9003fb1c7a0c53d97489d8fe99462a51995f6dc734569025257edbec20834b1f30971cdd65855bb70265141911ba5cb32c56b7e18a4d645dc76576d1d8fca6813dbaeda5a19835ca2fb5f37c467e544a216ea28e1489434e61bcaa36b395a0bac38d7fe6251ecb7c4d7e033e843a8a84e0e25d6c96b537a9f9df623b8691b798295ead06179831fcbaf626f99517a82cb6c7fffd739000000000025f7a7b92365fc702e31b6606cd72cb6839a3a8fb1c86a8753845a5ae19ca662e9fef68d23a9719890d6bb476a23406cfffdae8245508df4d27c855fbeb638aab1ff008daaa15e3d600baa3fe457b32b76283d85fd8346da809759cc1d953c3498d2998bd616e20d8155c1f9ce00f59928886e673170961cc68cb14452e7b8440e56b6d728e4fd393bf95a4288238cd164e7a27518e03b5ffec779ed4dffea9c8000000001cfc4f545429a91a474d9de697b4fe338389c2e4d65e7caf98f035f57d452a48fe75dff825276251b48e6b6b2af0e0409fb69fc522f2304aa59f745eaadad82c303cb123ad15c6bb8db1be3bd3fbad7297a2ed9189c78d78739da97b5dcdb1dd0acbbede9e0adb0c01af4d83bade4e3cd3f51d6507fc3158c6d6521fe23f8302a21a092b8ebe486254b184d8c5553735e205006751e971e118cc87d533ffff5ca40000000040af2fc1669942ff526d44240927720a92c1d000e9c6d64f7d8b27df08d84afc91a03918f057f75551b35e9dfcaa6f7a86e93112f48c928fe41b24627952181783a4431e520e856b52d8ec169cab0b645b2aabeb7f4bad3705272720e9c339db5b09084ea1cffdcc5c2f7c7e2390ddd040a77d3afead09283feb8a6e59feaae1d4a82578847803c24ecfee43c28c651765c716f65969052f96e7f31d06dfffaa520000000000ad3fa3a2ae0032cbf7c89d00faea9fcf8243dcf8b54c12ce547ac71ab050bbaf38c079756af371caa746704ff79acab02526833f6042598c547b12edba80e052b93c609d21d02515ce66e621d417096ac4afaa8746664911d9041d99ad5e48b9923d20060cc3da5e860fb2a815bfb01498c7422e2199d44cc4f9fdc9ec28dba69f95e4c80e5b1d30e826d29e7770fa3121538e378dddf48fc9a9519fffffd3290000000021972e2e8e95109a0081860bbe906638995158b255c074261c026bbf090a99c6a848a209af93e1012ae9119872f8d430b1be8859d2c01f08b7b9d57dd90774bf79bd638fcb96e693220def7ace136e8a65fd006f41e82afc731cb06d492e1e488c9276cbd369d4a17e81832fa2e476ccdb711306fdc129476838642aa2f79a6455cce9e6a6f9bdda593221d6cfdcaf9063f06338da3ef73c89565be5647fffeb8c80000000855ae123637ec901f378199b2e2092feb0c7664622cf7bbab1e26d38f780697e79de1def5bf4a8bb56e98794fda01b118ca92a7ac26728a034e877bcf1adff2f3c847ec1e6b0d5fc5bfa30846d4324493e840655beb8289f375bd5c5ffe64d756ac100e5dc742d4d245cd8bd7ff066eade232a3d2040c53d21576f0a732c71c375982092d7e2d5d09b89224d4858c6040d0697d79c33478b026a3eac2169fff5464000000005e86ea81fc7c5dc7acceaef43652b9637a5d6a0c9a24ed197ade160db91a8035bb8b98fab5c5fcfd584cd1cba19ce8866e13877b49e01289469c2ee88c04619eaf00bfcf8a415f96cd114df35c4cd3c8832f9686d71ee7bd2847369a1b4d50532f98b4a244c570e32fb9fbfe6b59af3bc1091b031afa729bb168a8367e981964a7759736b3b42a2f64dbe456131abd275281864e2ea16cba10cdbcdbbfffffa63200000000d19c5ffccdfe46d68fe3a96dbe53b90072d6026cd84f9f3b47b80cf4f2ec11eed51ec7ef41ed0ce7c3dd8bdea881808fad71c7937cbdfda3693e383949c6d6b7288ff13877f6a707efd0eced80c2bc552bdb45d64eb1b2aef595d3ada1499411706cb18a89cd640d0705d1402693ee11e775fdb3614c39c543ca501edec8b2371321aa31e5f6d56f6b59f680ca69f8232e9c9183e1c135c69c72740f0dffffd70900000004fe93faaf884f1e25fb0cdcb23a3a0c8130c5eeb38ceee8fee388aa84243fab2760bf6f75d8b796eaaf752038299f6cc65f713fef6f574fc9219b8f642f8c7db289f46022087f34ade1d8d5a1cec6287a74e7e4e2ee91f9ce64b42005ab4b9f075b95c37162bd0b1322eb2c310aef81aa66effe37ff2d9e618ad48f67d369066805f282b624d37f293e4c5a3174d3a19c838bb1c4c3d6598b71b00e9a1637ffea84800000004cae5d033c196f74fe19e53a947c34973dab12fee08e3e571ec9eeae8593d75fd751f4dc042b0e676e9ef8e3a6f2b36a27d7fba8c7d95abb84bb697b87021cc2b30b86ff4561f66a8fc50b16d5970f57e91314bbcff42f542658cd673055c448841c610b5a1d73acdd2abb030340eeb54b96f0c00e9460bbe53dd593f7d6f7f31840787167e3d2b4058b828d6c70a49b0dab37ce2826e639799b1f0bcffffff4c2400000001d43896ca043d2b3c10e6cd83bc982e831068b171bf991673827250aa6719c7e9669b81b3f1118b9b198168d68c30bc6fdb0cbbf7f10b65aaef42d359a2647807777a5653b0a713e4d9d93b479f3189e69b465de29cb10079deef1680659e17d05fcdc553529f3b8519d9df53f0cb4cfaaba499bfa940bf8459303ad0047bcb3fc8ee06e488ac2f97c204571f501692fdc2d4a8b4b632ba07a1bdff7417ffffadf2000000168a6f5e3ed672814d5e34e1a42cc1e02a0250eb0ead5ee44e4456af5be12ce882469b17e7b633f397ec9996ce6c129ebb34b47bff9069dbd56cb063d865bcd6d4c27970a2f6a6083dd07c9ab31ecdb24e1b38760609ffab7ec7656ca462e573daf4a3635d61fbb60bcdc86f885d8465eea5609d512cb3b944c606dc7cdb618f3ee12b8632bda72e6e98c7056e910f9e10deb409e58059ca285de5a437ee1bffd4f900000001d88d20811f8bb2c70b5ff2072157a83fe5f76b5753ceaafdbcabdeaa3a943b61937f03b28c2def0a31dabc13687c23033045121eeaba33f733f810d892ed3af8942f23bb24bf599d7f098cfd8bc6929c68de6013586596883d30f3baf0492362b63ccc9632143ad1d4028953749ed407e9c95c45aabc61aaea35398f03cbcd494a80ea907c207b74ad3e6df1874de15062c43a9ba8fffa8f3b8dae815fffffe97c800000001d6ad933ff96f239f7562613d649073f9452a22017a2bc6c1d3f7645216509482ce789f21a8ef09c45d4902fe97a646bb32530a93a6304afb5433c4054a9ac5a169a30983e38f7501938652afb6e0951b072d932c056fc0c282d4bcfbcd4e2c5324caa7e41b4d10c1561d44e79fcfa816769152cc5e230d52121ead57b2d863944455750aeb0dd9302c8d1180b925f642f9a57ae2add49f3d3d2f4b0b0a00005ba4000000378f297f595d49fbe0cdd321b436bf5c78f52dcc52aa651e46140006c8ef64b725079da2cebd42df7b37668710f8bc297ce54d636556cc16c2a7c7fc5f063f6f1d8ea1817947776bc36df8e7c63e47af6f60dc222db7d17c998e1ed414989479e194864b0ed3a99ba4c21ab6d9116eeb53ebe317913cb93ed8eee3dcc636ee4547a51694e0928ae8118bcb641599c3bce5e9b168bf23c368d62d368cfc40ffffa9d20000000760fd2a4a94705f21db7470e843f0f46ea6d13723516946f3410658c1a482a01a616a1d96696dcfcad64dc80764cff3585095d97308cd020cbc3fa7355b7e4437365907c8242a20171a39021a48165a95ba0bc902af7c444711294cb828937d035c0b8f7d0092f40137168fe2f012b26205ba71d47b3479f3885c45be91660ae328226978fb01099dfb5220c1e3ef6472dfa956682364dd18becb86471fffffd2e9000000011d38b3ef9376add5ff71894710f9f8fcda4cb2b8125284ab38ee7127589fd63d0d7478cde160accd7ac0d871d2b283ed334a24984254d311c45784f39c733726f372c48bf62783c6bd70c1f7caeb99dc758fc4b8c2678538f49dc4486d64a935b6602b3b2693873b4b0af6f9f49cc1ecc310a8f1c80f4c404c8110e2bb62792d11cfeb793a19f9928c430a38bb8ed1a1dd1cb3789f1cd5a9b9eb4e9b43c0000b6c800000052022ed52f315b185d5a78ad89af60a2431596bf57156f5cd3e23fcc9e9a34163dbba432c9cfde2e5b97f05bcb11cd1da64a4b2de7eda09427ba6d846213dc30d5662782f7ddd746496c09677a43fad68be67094adedccf7004b45993c943c89ff36f7c3b08e4963301d6238d296786cea3bc468e0a683dd73f5531f758a274f85e341272661367da3433a8ccb3ed285da01c2619a6f0141f4471c374599ffff536400000015ee96d9110f51d2a282b03518650f514899b726f9ce47c4106cffc82327554ff9a5f5837e3cd25b14ffdd01cbf0d340be162881595c7a4a5bc7946f8cc6f5a8653c303ed5f8c6992bdaa8e33524e2bc6037be0f53d813281151bf9d8133c3e62a8aafbbc996fb01428793323f5186ffb1814f703bffaaaf2ae4ad4bf6d3bd89b3c788bf1cdf9c504f6a984a7728b67ea0667f7a9c4cc32441c64513bebfffffa5b20000000256618ae672ba75e6cb5e7b59fe87f3b555496f7a7ad3797695ce02617bbf6278d24565e203ae2e224de849d381078d19f3ce773f2aa76fae2022ab67831f18291456ae30dc0b4ea284ad4b6a21d3cb6e6bbe782fec51bea058532b1fc37781e5dd35a596b004975ae9f117e2c1ddecc74265c8c19cec89c96c26bf4ca187a0aa778099378c8818735ab5362541c501fc003af8ced51937810b00e9f8de800016c900000005cdffb591b4524feeb42a83c58260600de1e642709d847fbe0a33af3a887bfe6ab5a05d03f0d139c91d9c0ba0d15975b643f01bfa5d086408ea9fd4465b480e60efbc0d7402bf91bc66d7da9f9ae414189f33dd5591e155b1d37daad8e56f47ca9ddaef2fc0cb379cd3fc5e2fac240261a8360a9a9d575d86486f23c966c5e89499a1d5900445cf4b8d7f218f634bb587ccec93386a49070e886663fbd23fffea64800000030613375c617a3a11b9fd9c31dd7fcb3b9646416514b99727bc2f7e42911d0fb2c96bf5a7541139c1dd224775cf4d1ddb354e3d3a65f61a7d956e5a3be1dd1f49a696e3e2076d2e168229a7a920814d09fe82e424dde89420cae4c4fc9d9602bcbbae24b9cc7b0e136b1940670323622dacbebfde3b282f075b0bfac83024d6bb853b7e8770e437a30a52e341a1a6cd356b8ba2eb07a5d2e324a84357fffffff4b240000000233a11b329523f3c16f60ad0c3806fce39881f7fbc0b014aa9f0709062800611a97a5b86a3c904e18f54647ccbb6267961a54248fea46c88525b94a28f5e3df9f50b8fee463754f92fae652933158bacbc90d372ab9654912de01f0dc1ab1604c1b18227deae4f427d438d887997aec9dc5cf84a65ce51bdddbee738610f42a77fde07d2a5675735cc54cd1caf3785bfc271dfd9f20cc51431f903b520000002d72000000076b6d82560a815518202dfd5ca55f2f01c6c73200c0bd8a9d798d6499b6f47395cad29b2e793695a90cc0563add9080a19219d635d663263b88514efc5cb507630599bd81fba6b82afc4418ba617b4db243dce0afb2657a92fe2d4ce8750f4122711f727468829038f18f864262b8fd6a45b162ffd670b2cddc3f9683f5db408c2836063c33336aa9afb392362d8d4807ce1a960d755654d7edc4d1a2bfffffd4b9000000047e5744f023e6bec484954d9deabbc237c455947c91f35aa32faa296b2e798d7a06d75ef06dcb6f53ee7419c0634b7b8dc6fd2753fd72397a2d576aab57a63c05d6202dfc6bab01f5d9e84d1529193a08495030e86dfaded7f88ee81a979c3831207a5afdd06dcdcbfedf5faf5e53b678c69aed00b04949a8e414f0b7e704c48efccb539929829be57731fe21fc199accf13a3630bca84591093731ebffffffe95c800000000cedc2cf42a6bc24788151a3fbb7f0b2b498a5391966b8df15ba00384ea42f7e6b131e3503ae0bbf9448f9d84679c04337d859be59af37cdcd91d2022278df6cc044df54f19f75fd284c113c9352b2ee502fef34f5dbe20f4d06ccfbf37fa1313d58ed101448f757a1386501aa9a84a0d1b4444701590e4cf2c651e05c81bbf3168f7e6abc627398c6561c7227b6c7a924dce94fd154d2f355bc567600000005aa400000007f9cf01239cfb72f43304b0f8c77d31aa39586f801d9f3e275129fa585856dea280c48689f679808f82a98c20200bd010af63ce051983ca3331087f5ae2d465600fddc392b23422848f35f5203236d39835d9f46ebb8ab046007c8dfecd6a09230da1c256a414ae941015287c432ec797bfda73ce8258da77faa822987f0007287033da9a4ad3c49a4fa7681b359835d582f486e6d1e5e26a4227a82fffffffa95200000003e042211357e9b1b75bbb0e01e25a26df9e27b51d5cf0b42aa5c6eb271ba55d4b31536eea04a5b58caa998e2d192c7e36a44a9853cd45aa90acb5b3898016114d228428cf575edd752acb13677132b101bc89acfb94cd6c275a43cad498383ca04ee303993166c8931da76d4027519780e328c5e4c7e7504d65c26a251df3551c1400b9166e7576f8ac6c56646fe15e55db6048e6cdb0a062f256efffffffffd2a90000000078ed9771fe12d44b0269bc0da2c8d39223ace6dfa7d9527be01741a3d7a7014c060eca5c9bcfe13799f32069769feff7f745130d6d689b57ab0455bbbc9edd6b0dafcbaace3fb502937caf2789e62516bbbd0000ddc33f97a7b81a57da3f3a2454e1c049ee2513ac88ec1818e8829a25f7cee0cc0ddf17bdee5e8d6f399b0fbba9b97a8a360c4db159694efd6236f9bc8301d325cbac4da5e81bf5ffffffffea4c800000002e26cbf4fe22aef6aaf6d6fa22578abd01670e609f1d0e55551b1ccc3cd21c2737e028e135cc2c2a43784225d18affeaba3f0121aa4aaea1850e679b3b89f4e5d1fa3d6eda63ab0b67331eab8249ccb2af778511a7aa4c78e66e50e036b53866b64617fb37e10f4854ba6456552d7829b7377a5215346ee5d51ae72b669a339624a6bb369feda64719e15169e17b993993223eecf7b4ddc911399ffffffffff4a64000000000050393cd1097db8021dd5feb70d360e5424a479e0992703fbb5c20d16b63dee74cf4f49276ae6f6949e2fdc5ee0e9399aa26d4b0e388bb9474fd5f314552f364c5ca9b33b55531b51b8f46289792a4a2b226f087badc7078eb91929c1dffe3e7943097807813230fb59093eec3a5fdeaa9da08317ff7a8d78b68efbabca7897b3b61818853559da5f9c6104ee3748beaf366c898005a7be8408b44559dfffae710000000000c62c9f3903ebbfc6bb8c578f3f568c6330bb5c08dfb4083fa2f3259fd2e96235fe4b7b0df34fd29360fe352753996f6996bed7a04ab19ca65b23698d396af95fb07330584dfbf87a3bdab76e31de383a353867ebdccab4ab4c833ae3f37ce6a7a1ca110302796c300151d41c5dd996196edff1a15d3ae3d1257d74ce265187474a0bb1694f08bf78bdda430016cc6a67535bc9b37c2559c5c15209b1a7ffd538800000000e06007ab330c483959e2abac1d7e66bd51129a9cc8ba31d75078144d5fb540c2787ba1eb0e0dda67012c5c87b03e24dc33722e79758cca08ff413206fdebaf639b8b89392882df0088f643caaa17ae2ec15ad32fbf081bcf8385b0df9faa6e1ec4312dd45634ee556e79b0abbe47b71ce27d36c16b70410954666d386bee28feee1865eda276031d0ec328eeb76f3626c9ee5b46ea38e3a7f05c5da21bfffeb94400000001d7e382ae201a7f5ed4e94a28c6747212682e13364bf2b54812204474573b41bf0fb24f035172a244eace9949d061f8345b992ccde8e0e2e9955370219f280326ce6eeabfd2f41505ed52b2cf7e76f004238be2de59d1e547eafdd2dda0a72f2b28d000c865cf02fecba6b5f30e4afb944272f3dd62210680fd22b357b4e804c7801592c7f3bdc0e884c2c4a217e4c06284ba09a079a5eca8d4a736f38e9fff54a2000000000769f0f0d3c8287e738398f3e4b10f5af19d25fd8c74a522bc058e0043f3799eb6377dafc98ed53ddacd66c1fa1b1639eaf72b405b420654484d51ae39564c445965896b3c552dccd741fb1cbccb59d21c224dff2d122f822b4db39f1b594b8cda0901e20475588c019f053aebd109791395659e19079c1c53c85b2f1335640336ad255ca381275773219d6a1a3d5e2721d77b7b87edbf506475a8918fffffa651000000018839b9171d93eb9ce82a161fb26c9b8de3eaf57403d92ff7bfc95fd8f25d2c0632feaa233eb6bd76efcfcb0c26e800ce7d137494dd0ee1d596ee9ad900afeb62eabc86075f8faf9d27ed8babd62282637d1429e15f1840fd9bf3769595dfba1553e86879ab344818e8392afb5bb74c6f6768bdd2edddf8ed355535c337720dd712437d76f0f79f1895957ea82cafeb846ac3b1bf1424fe87008c08ade92fffd718800000060121ab035a2d3a06e139772609958d751231268d3464453ba7b682fb39685ae2b2d73f93433dd4dbc3b3b7b3a5f6ed0fb34bea0c759fe0d38d410da5cdc044bfd6d5419055867eb0cf983c951db55e2c428e55a4c7cf7843a06c8a5b2e4f9364186ffe2e28d9a1e7d2c3f1ba4997bf14b258edec99b67f63c4e5cc34f958ede6ee0e0f7cf52d27a104a6e1edc2e23e009d9aa56f208d60bf2cf5963a83abffea8c40000000301d6193fdac3ec31d1d786ca2bdc968fea8e197b0a2ea7cac31c1598986f220ab219bf838f72da352fd96de226b0e4c39cd5b555821d947b9da061f75001cbeb3e32515231e70161065d410c16710dffe05990d179ad05f57733eaca3ee1c81fb15190ead4db27f519a5d6ccf8eb73a010f59e76bb429a16fa979550004ca4c910716c07b66ac1c95760c4bb569306693651836a83445cf9f3229b875fffff4c620000000ad70fad1a29059a9837497404fe08bfdca46a1189cf105c9813722ec1683ab205c10ae1c441bb113dd86096d8104b0b71d4e21bc1f4b0163a0cd8d9d8fb3f48dcb215267e0235d71a4049d69a3db050b72f7f7e16c9f0054cdd56a047bd24cb2130b438263450fb10bd815f4b8be4dc2ef71e7587fa81a77c588479028056b2e2922d8db4161766ef03544649052bc471b1344693f574e51fb0f96ec6573fffae1100000068f727f7404fa0e05cea0a41593ecb91a4ac5bcd66ed1b991b765d423ba424d90aa91e15cdda0301cfe71c3ac6fcaaff901a303357f33a9f7b85538e2424b255343506e8f406f55a186aeafd7d752d5108a7c75944217806d459a44d09860a65628af9e08529fbab7661fed1877d81e3e7634f6c2a799336418dfb21389d0e5efa7d9f5e889ba377595e9b58919e28f759c0d32dfa0670791b2d75b39498d7ffd508800000061b70699bee36068d60b9a7b5e0f36e8ef3dfe6adffa593dacd21ccacf96770842d850e872050bb346ea1c74e726714076c50fc61d145dc571d694cebec7ad3296e9061eaa70b13eb2d35a2f036d641f9beacb2c6b06f3f83540fd47efe821116e0cfb7a3da5daebce37bd40a72bd9bcdcca66a51df6e61d3f5321a08f9d94fe3280908cf3d5c3ab7192ac71233d278cbe155bba2199de3ac35780dcfa5ffffe984400000017021fdc870c9a3e8a5869c1cf21186c9aa9e82df71e986612d5b5b5458b457b5ec324d75f4748f00a5cb711e1ed118266667da593180367f735e8be262f355ec9e345f66061d68402679de93393e72023ad0592e0bda0d52eb1043a4ceeff006ca9aca4a84eabab2048f50fcd7b3cf5fa2ce86fdbda8194183dd8cb141ccf83394503c4f2a798a88f7cef8c6b8f21cf9044e4581cec594cd94e1d4afd07ffff5be2000003208f3ead13890f61a27cad0ce8c64ca9a0118363814f524c997b99c508aeb0b0bb2887e3654c04e00c3c6b179c966087f9268e79aed5baa7297780d8062d0b18ba32cbc62adf4ce2ab4d960df01bccc2e38d2f18f65960426697bd6dbb6e8af853028826fda9cd0efedac2f2ee63ea4e95e49fda1cb096a1144060ae7369bf513377fca3c14c03bd964f95ee4cffbe184c412ac2a7752f18c6bf835ab103ffffa9f1000000426f4b9e87d7664f2fe722c2c6f4f0cb0f12c8c0b95435f379bcc0bf5fc4c9fdef65e05b4aaa78f37b80f1eecf7609186ab6d702c41748e541b3a4b349cc767dc028868d48c5237ae5c3240c1c7467d167e35415d702723fe6edfa0c9ae86e4e96e5dd540e5395e3af428f49d9e881bb36d985a839ccb0e3a41e16f89f59bd32a258778f63af5d387ae509af2f55910df3b32d536eb54006640c2e8d97a3ffffd2f880000002fae6170b604a8363298f4f52ae184ba8ac6f21f51120f7fb326db7db2a385aa051372fc2a77ea99809fc061d68e5fe79d6a9423e3df2451fd94d2892439126953a0c2e5fd2d2c15bd1387846186624c6a3e9ec5008e83b46a914db1d8683620d4cfd737f6b2a4e2ad5393bdcb09ab9519b65bcbf7197f2fac52d47fcd16b7b28bc438c05b8eeccd550a4bff1e0169e7c43326390313ca757d6d9bdc47180000b74400000c8e5b24f84a878098cd04b16d1be9b089393ac7e9c8ddb24cc56e7a270595b823880b8dcf0500152f05d33f4ddf75b0363c7ccf57af375b9e5c7daef9c851cc3b533e63638d55b1096a96942af7ef06aeae067b57f586cb630f1aee554b391de7e9e33a32dffe54e26bcc37c90263828a5f2f694dc73a92af416101b93355124631d2be0d99f97b7fd0d647f79bd57badc07566fb1733661a42b4127b5cd3ffff53a200000160724a2f268aa7546d270f573a3b7c166f3afe3d628c0607980149a1dd97f0360b3a4ab53ac232151d9ce7a20703842a4082c18bad9fc485ad1181d79826c175beafa87c97eef03ac5d15b475c114efc7a57a8e5d6b60e4d08365af42eed16facdf3ed254fdf5f1a239cc618186f265231ea3f3e4ce58a8ae4084ca01bfa217f5d59694154f482bd4403ad2531eeaf21fd0d6d8e2f794b52662fed8173f7ffffa5d1000000145815fb25cacc6852f3c5952216a01e3a071fa529901ca61b7ee9fc4c07bf0c66fc2423a9bd0f08ac150ca3063fc19d339347f61c6ed5695639d16a228126745183748461e7921894a4431a615e737886f2946e884339dfcb359376e9c331ee976cf4bd54e4b54141ca52ac24154ea99c261b7ae02916dc0f6e30193fad5dfc52cefde96b495fe0e03b34ed04ee498f7d0cf7178cdab20437e943e71e03000016d8800001bf5ae0c60fc7f9f31ac82cc0cf12030b3fa57a84af05af1fc0f7b6b5cf064aa0c58a1e4e626ce5f555ae5755cdc46bff65878fb655a2049964a1ebb1bf4b6e6dd190bda1422e5e123192409c6d4826923657d793ae3c00c176605f458bf88bc899ead0bf6fcc5bd60edb8790e642c8cf27238b13adc59ee24c1936b309ce0b5c1bddea132a1676f16ec725c8b961cd9f619aa98a3e6ef49375e272f2486affffea6c400000408aabbe3ee6ec1e51b5bfb3278b19040491c3dc22ed99d9164dc4693aa4d482ebdfb735125b15f93c1bf6523f7b4f63f3c126a54ebecf63da29c0d1bdda2ee781177594d12de3f76d912a5161eb61ea83a108aefcbcf1a6e15b30aa66c8973698a48783985c10ec31c2459bbe74687c01dcffab2d0109aeb35135244b1ee77b502f9eb10a68a0670d2461d8335399b9ef11691d70c83318c2ae72662a34fffff4b6200000027dcc23f79bfde0e09e2e4448e5cd3cd522479b7c3b222ff673d6994594df93be4fb147d1c1f0c35acc29de4eeacca198e404d24e0840b67b37a1d950b2af9a1ddf60959f224165998cb71a5dc3a7db6582c149c05e909aa9ff8655217870615557a1f2cf07459a466ffb4ad8aad23a8f559335c769168b52b7c457be35498fd282fa906f28c6286c435d46d9c7e1e69a7047eb6c049bc77da721355b1ee00002d91000001fd5d8c587792d958689d895532feda174c7a5412632e9a559865c683ce723d7baec86319a14533016d017fe7110ecacc95e2b326596448e7d86288989508202f50eeeb417e602aadb06dbd6d31c6ae8b893e55b687fd3df6e2eaef7fe73f679b8c6b23e28c62a4b5dbecf4d2f3c4ffadf0ebdc6638f8a7d234578ea50e8267c0c9739a31db0830feed00d5cd37f8a4cb2505f99deaf09ef54b1803a6043f7fffd4c88000006a3eb1080cd8d7799788c7e93e6331592eaa38c2a05efddeccc9dba6dd42392d4df085a31b1af1ec0f325150cb5c81b736d1edd8bc2d74237cdcf26cc38308c75eca2d86701a216cbd6c9a224e42273158cd31ff06a7aafe2a234b599aaa64d01a02544d3cd04526e5ed66da6bbc441b3bbb959344e3529a7567084184deacb836b863f6a666984cc63057dfb9ea92c58906af31023a2b60b612454819afffffe9644000000230f1af2ef653133661ea65fbd0cd33f7e466e5fa719293c0838e363af79a810ebfd79524bfd5b0ef2e6c9fa2ac458f589c923f59958986d58cc7c01edcf2fb254689dcbf9ccc2d7ef87ac0a5f406178c313f453b0c8dac63a6f1bbe87c1ae1cdb5c9138457877165570f02295a11cd25d83f58fd317688e0a22dcf94a1417c11870a28857b473c597c0c77be20cdbd35c2b1dca918521010d0979e6710000005ae200000097fabeacfe613d89103c236c260308d61c51875cd3dd6874875a9f583cf196349bd040c457300f8fbd0ad275a3809fbe5b573ae6160d0bb3f8796d4c2b5501b6ae65c0ecc74df7b9f0a682ba45e4c3ef494f626725d1fe4bcf43aae5257b2e8af86a373c5f2b58ff6c90c4dccd4686e9a55b23c9e34675a46aa6a0dff18162c20ddfd70567f765e8ac9506f0c0b3976ceeaa0be0b4c28ee94b07b13b39bfffffa9710000005a278bed87aeea7b04fa7e3202bf842e6408069b703d055a83ce8a4945bd99df61ee546ee8f09693fe65e05f6be5ff3601062ba7704de8c5b7f2f588fd600ee15003f42d5b038853c5874b264a3d7ed3a70f5128454789243b7d94491c09a6fb5bdd0b8f996a17928631069b84ba080de228276b75b6ff2fb7b39994d016b65b3e8086fc5ff118f8e3f84409cd3d6aa546f45f216f0dd7a288e6d31b331fffffd2b880000000bb2cba5c9a9ce1cc7f360504fddaa594b8c013188ff38e7e0524838735230a5a76779bd49e219aacaa40a9347a9ba29562798dd382f774a08dc596628f84413bb89f4cca59c6b627224b468daa61784725dbd8127fce78e7e9447de38185f086d17cdcae8a5073d3c8576c3be9732119b9d07755be9ebfd6020931e48f2f35a9a222a46a3027f975770b05a42219ebdef6ad2c2c3eb311a342aae3f00000000b544000000e1645c1b461c75c283982496aefa7b529c60d1a5172a1cdc7efc76b0edf1ce299e82d0cedb8a5f3c5dcd6a3916a437ae0bbfad3332dbdb4aacb79d217279f7e77172ef5989679abbc687cf8b1742d59445c8b7d6d563ec47753d95c02d3c31771117d53e0ff4909b2f365a3efba82c717d7c78dc16cc1b3a01ff47bd04846b989fc3c6ebd2cedc5372e0e884db3b5509dcd4355f102bf68f4aa1e9c8a000000052a20000001ac3c6ff78bdb8a02bee540df11756d8e597937d57ac5804004f8f3eaa6eed877e72e9721cb364d6e8a9c851cf6f36abddc2743af3d8320a6e7107b2f2d4051df7b8d1ed9b876efc66d06ab42c1de409ad5af50cd1744e7aaef2292d0eafab6263702665813e768d4e7149a18e68eb0b4c45fa1dc90d9c8533871498f31a746967ac815e35df28586463e5f15b86802204d4b83a951cb19de09c2aeaffffffffa55100000014f56a5429ed352d2cddff1a17800b34b70cd47c3af7cbe67a6c6d3eafda30afba94b0b80a5b44f3a1f650d27b53ad2944db20817a585afea3be763b75760b9d8930b1aaab1f56cb97e04bb17bf3ac38e6ded8e2504b4a4753e3eee589f9b00d987157f683af7b3cae1b078a79556dbb359894095f752cf99d039e50fc11a622d33627680cb6e05c6884abeb75dfd0ae3bfd2f5784170a427e48ff5a00000000149880000000977dcc20be4197d94acf811123e2502b1f1cc80db53f0f4e5f5cca4ecf93ed2588e66c4aea95f9e727fe8a98ff5ac5618a1f44cbecf32a50ad715d207815e580c3b8ebdc18811c75f0462130fe883dfdb7e06d2aa020a516cebf59b17b277fce2e0283147e5e62da8cbc86d73938fa3ce3c4e5fcd58713011590c15a939976ddfe37e4c81689a845a226d1b259434769745e68096716a15300e91900000000094c40000000000e826cb5802b9e362c3a942b863ceb0d98a7df9633104472f1044116a208eaa36829267fe5c79c8ef226b532147a7851d133250c28edef9d0cdb4df151f8c440bb7d2d8198d6204a2bf1d7020d1e786c1fa9f9846fcecaaee2dc96852bd1c23bb03631c2eb1116b89563a7ba06e10b661eff86c6e0857b2aed6f6ee54c6351ba25d45e164ca7043e44a3138b62411603e905a4969433e881ad82dc3aa7fff5ce0000000000287cea453460134ea0c25e355f51412123d6f79953c193dc908d92917fb3389cc2c541bf00a11bf816dcbd587108c97b394a8b35144e132bd25cdf2a73ee3e74b1975df02b065a5d23219d57bef11094ace72310dff25820a3f9942bc264cd3dfad2b571e54fdb0cb7a585a3dbe27d6bc5045e63f07d267453ec87dfe69981520023e0a5e13776c188118e6a5da26f989390b51e1d4a5c5426b1441748fffaa70000000003b99fbc0f139dc0fe7638b7dff3a654bc963f09c112b4613837a7e527bb5cc3d650935e7ea7abb2236fe4dc41cd6411ac83aff1221fe05a7aa2fa8576ec5b18a1809fd70436f9a0db6a17ee805851e343ad1dbaeb132adb88d11a2a49554ddd1e7de3e1e27762aad78d49757c2c2a74ad3221c1d96cd2f978c2138052d502bc7f758f376c410af38051013a59dea34ad98fdae05384c26580bfa8d09417fffd72800000000774229391b0265c2e3362b6a225e91563c2abbe097513694a979167befce9c2721d7cf49ab1be3e16d4e61a42bf073b26ff44422a5ded8e89f68b9756f2102c3e046a786d2025437a605c4f9fe8b2d0310fd2f05352046f58ed8080fc6c977d08da2565f4666d228f72d53775f1053bbfb2bb5c5da4ceecb8f469c5851665ca3167c92ce91e63a9e102621907918e05f3128328520df276d6948c1af75c7ffea940000000001f0aa319ca9fa40d78cda2644e5edd30d8c0fa09ac5fec175fcf4c655ac215778e6108274e0b72b83e662d95a9fad33cccf376ff361bf0788f63012fa6f7a0c252b224eebdacc91c464eb9e06875a0c66e0e8150fbc5e22cfb6eecd53f9415c0e1b5b8ba31feb82c6da4ef931b0d663d2201313df809fcc520b5ba2c5de5e6f0782a6ab2bf7d371d610160bdb3be063c4691067defadc6d5e34510964fffff4ca0000000090550ae73cbaa9876e05000e761d34f2dda7db6f5d92d481c7f018c24dc86c516a0c5df6dd980367630d4b6f79925dcad68bc570ad4f4824f92ce59c8609f32ae627b3011722cff19d50e235bc0b4ca390b4e9128eb1da973c2a23e031fafa47470cab5f18da4d2c6e17139b0c238b3af21262c241e005447c80232597583282112efea6ef12ff39dd3db09fd9c6b2c7d5b000f9a8ccffdfde3e317b74b7fffae300000001f56215cbf582d227c2af3c32eca5fff9bedd4071d1a78f8c37ee7a7bebfadc4fe63d2b2dabd3a7d69e404c60e16eb23edeb1f833905cce54a1dc974629b31f9252a690d2d8b9bf3483abc234d18e84eacae5dd48363cfe90421bd9596505942aec859f60f3efec5d30dfd1cf8585656ac57f5b3cffe7e55e2f5bd70d858e307291550d01cf1087be07245f70da9c750cf203b16977e38c7c8c6e135d005c7ffd51800000000582acfd4a03a260ebfa3f55a5bd87817b0d16d8672b11f4963f07a86d96c90f822918659e1d2f887b4de2c8817455c410f7db82911068e31faa272234497795618c7f8aba4186fc6431b34974facfc498cac6417db783eea20fc5c12159cd3fa12861f84266d26b7f016de9e6e98693903454d0785b2cb966e42be6efad130d9042d98b45ad06ecddce40980a57cef9e735a986353e02c547ca4e5cbc9ffffe98c00000005d7daa77dea8996aa2db9d18ab7e9d9144a900f4ba1955274c0194661cd6fc55823190d70bf752205e1817d4984a46b53948f0da6cd3bb361d07a35bbfa5d809f84c73e628b59a0354a467c5fe3e5da74f37477e245191fdf811857271ed72cb14ecec7d5033cafced268d93f76f899df451eec5f535dcd788fdecceb2ec9ece59bc78743c7292c29da1dfd851f0a71d530689b993b4a8ee5fefe0f444537fff5c20000003569626775a1dcd18f551db38b19df8d4d30f7208cf38719a61fd89bcfa6d2f312fa8e6c95ffb67b48e1e4386ce5efd09caa41cea18508b1eec80d35d3cc603ac86fe87d36ff692311a0f8cee6ea341c801163bb2a9b019d893af62e5d7edc1a9c6998bef13e5050b201514c6e986b5e949a2808d13ce702309aef3028ee5239b8b0232e2461d1b695c96ab973445ad7e3ff309bfc9b13ddc229a300e6823ffffaa1000000015df663e2628f1aebf002bbe91057bfa0dd865e89b858b98ba00f63d03302cca1143f6703a2c48bdbd1c41ea1043f04427437a923ccdbd9742c07bed1ddc7ff2ecc6fde3a5212f54b9210597caea6975f1a394190003c61038b057ca2940cb70c914c880d3ee3719d11dfa15f0d4ef109345c61d5927436f7e3ab6320cac31f795bdf42789c40cfa9334731519fde2e633f1249c9182946173ec610a404bffffd308000000123a05627bb56812ead6174d4751b4f05837237aa2d99e5bc2c93fe9fd97b7e672ee6bd81badcb708284577566aa33e2aa998e0b384467d745057197a45a9866e76983dd14d4265c81ee4480425e6dc19bd147fc13e98f83d72ced42aa0ca683e26f8e63a4bece224845f0244a46bf809aaa0555659c6f5e42d65c14c3ce1092a9e6371ca4740a8d74051c06d0297d411d6613ef180752e8519acbdd09b87fffeb7c00000260304d3439d5b7a38d9281f8423f4b71947ad3f1f5c79b09e91b8e1333861739b0c633bd7f801e8d9f75776bfbbf07f5ea845b852d221df1e288aea60427d46b5eccbe72d2e192a5759f5bef5a6b98ee23cb9c99e70f2eb090dddc12608c4818ee6784220c238a142764934f5a63f2c749012aa6579b41c29534f43d0c71b8092867a18bbdd6a9bfab8dedd4d26b2562dbd66b406f15501f0d20eb071eb2fffff53e0000001510433b44a85ee00fe3c9a463122b1efdfea2670c9eaccaff7d38997fc8eac6d694b0bc5f55cc9f8c2ad71802e6614471f5325ad627ffeae5fd8556381d4be175ab5131ba35762000b99d581c3196000bb210c4f9304bce40559623070be20b8c3610c7d0f9fa5b1441758e56a95459e54c073132d638832cd60c935d99ba09ea15c45af8f48a59bf61358049625711b940b11c6e9862877853a99debb57ffffa5f00000000b96f88a2b97fee9def1774d649906f14cf08f27d7fc9528f46208e2ecdfd8839991a9e0c174cccb2a4852071e2d9126960a0b6cfec0541dae39266f6a06ae1265e36a24dcaca6da8c7dc9d2a435828d70abaa3c9c668dd15466a25dc389e15e3274535b3364a7a31ca85eb75564aea9889549145d99166a0417bf5351a6b883e4aa8897673f8c0578aec525a5ac7d030b6479a84e65087a6d253a8bae8e000016e800000ddb5694b43a1415f22a803c7063a5d13e255b55331981cf47aec9b982eb5960f692964501a50937c6e1b3b1ceb05cf8d002a18592cd26a64e366112c169e32406c5cded7d10965a0ff0e8ef1b811f273c742ffc02c9cba2392613157858044eed5fc82aa0b1c932adb72f3d723b34e47ba3ec4bbc3c918daadd151113e88867f18f5a57b2a91057b45961340a96931ca5604775763fc94051cedfbbc010557fffea7400000093d962839ff93ca69cc733b1cdde6b3cbb89d6e34b6c9291f36f5a624f9df4a873152248ba27f5a408d9ed9da7aa2e1fab921ce3ff6d0ca276fda8b9d39f64ef61c38b124b44e9a1f288998395eeade047655e80e9647aa416a731af89309fe8d68f5e887b021ec3163809f907235f89b96f1231e4033eb1bcb4a016559709e476ff4bf952d64f65b47cb767b4906866c293fbce6c2cad2352679f846647fffff4ba0000000b7cde926b6aeae3dc5ec404124d1dc3dc36f5a75255e2c909bd363673b7130e6088a83334d4715a2536e7ee4d34cbc4cdbf9c861b712e6b1116ed8e858a7321c5f125832a9615a3ea74b853bc37cc44cf78a7882fa1aed8d021ab7f7fff889d27a36798f6fb0f534ca7125f094cf4710897a9c13fd37f43506883c7c8b80960bf69a1e8aca9ec65007dcae5af4bafc4ce8e635b0b684a0b5eaafe20326a700002db000002e9011b4738a4a1da0e76ec859b35c0fae813a2dd417536b3f953468db14803c379389db8fc0a7635c7ed2eecd90b0f365124c75f853b545cd7e03a667acb927b2afe81c559f2006263b2d7d6fa56c974f67f1af7038b0b22c9ee4d077752b2dbf956a6a6794b21117fd0f68fa72fb62d86e1ba8164f7b2dd151415335cf80db1ce8b2cbf725427d811d229ae44e5dc8713628263f96e1e82748c4b1ebd0657fffd4d8000002452e1c55f2104da9fddef767cefdeeeb262a5a54fe6505888cd7a96c26c4406c9db857651ed41f65dd089b0903fac4421d59b397a67a978d630a7fd0e3b78bf3ef1a6324208cb0909635bda45616ac1dee2173ef71be22aec3b5952a938eaf80aca674ccf1f50b2218f42396e4a58eaf6ea00fec5c8f3367a022d87b087f349cf2ec9e3c772782cc0346151cf394d1b6bafecc36e2ceda624e4380c2d49fffffe96c00000019f9fb6e7f04c05a700316804696ab70fdb9aac75bd6fbe134d3110d5e08bcc2a5839798813c917c53c274924f1025bba138a4a41b6b69e046827759e04707588614d35e2502fc1f1d38e6cfff9c7b9c29b53d3358e5d4a18585a6e9fecd5ebc8671efd6765be7b8d96cb4d5b1380ce797b466e6d3c113a2bc7ddeee7eb252a509f5674bd9da93a20a5f70bfeef2459d40539c112b152b82e059c1f8aad6a00005b2000005e94414669b9ccd4b00662d18989a234107b8c9cb90a3a966a928402730456a8157c5ee24fb7a96698f8df890e1b49ff9067d80298ec76b303bdc25eeeb619cc47271cc3714c7311feb1654d9e395f5ae73cb87a414087850cd8bafe779ef39e5dd69f0b04dd6846ba3e2ae64fd4765894341943448caa9352ff5a97f95af11b15263b927e586a6d2018b2f2d876680450baa35a29cb0af87c0cf90b2004bfffffa99000000560fac7b6a8276eff31cacfec4b4188e492c3c87342af9e280533340c10ee3af0c455d1a852b67f8a25f7e7dcfc5bfba53852dce5a0cb3a78a759fcd053f606452b07d82f3db6ec4459339ea9de4406b6eb223b841d241d519197a5e5c1f79030c2ab5598fcc17b15b950083bc1d09b19f5b6e792aa9029ebcdf8604c01b7de4ed1bf7d160aca9576595709538643930abd7288d1371a94ab3fc775c1bdbfffffd2c8000000191be4a3d6c819851e11280435f443b405da1da2cc9f42c45057bbbe75d0a1236353e5f62e3ee67ffde10b7bd54bb91baafdb982b53cbe49dc90fa6ac062ed26e82626faa90dbaf61709820e2c91ae2c3dc42114937ccf154e0759c1992e79d97c21950de5df63e0014d74f628122fb663828b1edc30a81df986e61eeccee84886f2f7bf0e21d05892ddcddd776dabdbd72330997dca2b4f992914faaa2000000b5c00000735b755ff4e3ea7a0e83da25722d21e4e815276c65f05e078b43567a42136d91efa56b88eb21be84b4c369ab40fc122296b5db176abefb5ec402c2eb66105aa37701d469888e148d63df8a9921225d8c824d98cbe3bc5e2f3827afe8e47db9dc465c4baccb84ee25defc86b6b23a011255b01ff2ac8bec1e027de0cb4f506777f3cfb6b849c867f76cf66ede95bb0c8e21a13d5d34afd9877d70b3f955f7ffffff52e0000007afffc4364b1482ba459ea247d1510d5f93a37ecb4737b37287808f768bd9c1258a31e3bd1da101d835c6b2345e17c1940b57daa73f8ade4905ef3698830f337ca95bddafd0e40345065168dc4929ebe5371eb02a40e2aa6bc727606b87b290239d04e2796fda4af821e3bcacec7e8ea95de017a11ec4022f63aa893ab5147af2bb35d3d54be7336daa2dded52b4d1c8da6b85cdee5d9de84857e53cb5c7fffffa5700000000943ef0ab5b143ebaec3e226d53a361f52f669f87033f81667d0f704ec1048ba1d83976a5f5aa63d3387547b8615c39984f7715ffcc7f3793839f828a4a41b5152c2b621481c9b3e51475d3e7129ffa6b1fccd3339745eaf56398d6204ecb9bb783f2a90dfa749cb7f5bd45eca0f0edcb1c603a6ace0c8ca63d1dcda14ea7c17afdad28d400ffefa9efdbaadd48e9d4546d7e63e36930836e4f78c014800000016a8000004e307c6231f38efeb23b93e195c1fe14ea84ee45a42e63d2fac5d54ba324394537734fb79c0fd7dbda5a82e9bb7fac6ccb778f0d466ec5011eb7bd54ddd8faac1eb70c48124c0156ef6bcea0b39ee9a728b0ef5eaf3efd579735f1ad241845b8e3bac7b5b1dc82a52b6083f9a2919efc8dfe99c12091964c708e5c2011580e5692109a801f21e37f3cccb651516cb121c04d80a2030e0c9ccc80f3185b7ffffffea54000000622c92ddf356ee697e6c28c747e56a38fff1fbb01f3bdb4b366a410cd8e8452ad4b49ad0c3841ee4dff736f6cc674a9c362720665c345abd841abb86938e06cf1a1f8f214402ee1c13b9f16ec0fcecc92495ee277dddee50502166094b573f6eb21b37d547146b544310778a112888e668f69e0772b2cba7ac1524613aef79a22223a7da6e02d7c952af3469926a2d23e9fceacd15d6e2cbdc158cad23fffffff4aa0000002d81e9a3f256ec1f5457e5708661c5d1791860651f4848b1154b6a7884ffa5d2df2a7fd1caf04897fffca8781484958b19240dd2ace3ffc21e9b6f09cd441c41772d50f8e77c2f70ad16ce2e74961e55bc34143f84cff87c95238fee20534dc0c78126262d9fc708ba228590aace1a9328a336689cb8949b6c778c88880f9351cf6095169e1df0bad66da75e5e0d92b5d2f73e453fc1e5100c9279907ffffffffa930000000436b3be309d56cd9a5cbcbf6787c83fea5447ec4f9014bcf80514b84301e6ec8ad300b28127bd2a2eeb3515ee3ed4f636386a6b51bcf71d917b1d7fb4a07b375ab811ccb0927a120308912d89c08a01355d266fb11498f28aebbb3f32b26cceda0fdf7aadba27154a5e571e5c6e9b6ef7944ff14bfd007a89afa761fa5497e7641fca6ba80068b805e2cde4c226ad77be272e72bfc31db9fd84496afffffffffd29800000000000f8a81618d4e0c1488f8447fe338c44708bc27528cae53a3ce5c7c32041077c7556b5120d072de3c5a37c1d7914c352a50d9a58542207b86efc109cd63a5dc724911cd9a60c98ff6c5c65c97063e435981298cb59e3881546fd99d4e1abbb500e2fc7f7abedd3cd75c29ec83e21d28a6d073bba7cad0f536fd8e034ef30deff1d6446a23d93fe5730b797465e31b213aae0c6cd6c06929443168e65f03ffeb9bc0000000005e04b296f7c60d1b8d61f5b5f817ba02dbea0d7d9936a7dd56056a913a36ac751b926735d7b743e35ab7bf900546e8a9703af5e7937b8f67317f12550f7d36e581edd33abc8ebe031032b97641b3fd415df90cd8cc59b2daaec4960eeef9fefde8cb7092491e3878cdb07f198967ad8f55d6e5056793981d4c05beaef3181319794f97b14f08d090ee47ba3fd59501934c641a0444847b58fc925a3fa2fff54de00000000a73b2dc2cac1df51d529f130856a5995a10c98209538c8c506bfa193b3e08301facf3345b95db4c7b4febb52930701c59974f0403a2ebc74c7fdbf3d738954e2506a1bcebe04b9da54362687bba99f96287a8fec45c71770ea94f9abb6a886c47748ae803e4f5b4a4b972bed970b307ddb848471ff4591be606be87d7a2148eaca8b6280e8889783f97f4b4bc47290e79a42cbbedce20bd5bfcc808cba0fffae4f00000001415a63cfbc530d946c0fa4dfc8fd889c0ed501964a7e19758a8b632f9521552aae249f37b8c70a278ad12a22071ca7c570db0e921b52e32707cb0399f458d38120c593d44d79b2bfa0d1883294d35041d9e567a0d3b66fb0ecbf07c4bff3a6df22933240755aa83f65028dee360a14cc579bf3c9b6c36bb068bda660f655c78e7fc6fe1673c94818e553499485233fa30eb4cb6ccd2510c2e2947d331913ffd5278000000003ea521149fe98a5a4f324d9eaef7e515368a3ae7b89d4094d96d54cfac25c83a2951bff4ded6a671b2e4b3c6794ca5c1186badf3ad46721391cce1fc5a87781bbed3adbb657e22e92f32501c23384bcab14dee5bb2ae6b4525bd663e7d40da86383aaba557708708fd26c3fd85f70d876d355efe18744c04152b050261efd47d1c1dd1d4149b7320546f092627b38385b55ff80032b7af53304ef9325ffffe993c0000001c2dee586465ed9f93da9d199cb1f3e468cb771f2a19e0b445d9408b3aa2bc62dc05666d902bdbcac330866058fd7e12fd02617650c9655bf87e1a326d77dd45f69d9f7f90d7ec818a051a37c7d66c77a8d34e48c6e3718c49481c6c8b214ef4ef46071a02d13959e725fda9d89842459ee21562b67bd5acb5dd6033204c95140c547957a02680d2f849d846e6cefacb4e61335016eb402c291b67143b83ffff5c5e00000055f7d9f280de2ff4280653d6c2e7604e5b6ed2f33918b32540f6c5576ee407ba3eb42fa743d570b130ef46c036323c0542d8e365d44c7f19f5894af81b3a189c6e8338ae5c29573a37e4301764f64a85e8125dfb79210464df1a02781f1ff2532d11eea91d5a973436aa87e3aa76ac45034ad23620e4844211d27fa282733906aaa7ed6913d44731014b7c5ff6189c3b82b087e8a47b8700c3bb172e14d3ffffaa2f000000024d8b371f9d01a3030ab4025ef3eab6c40339b2c230ced71c446b2add5360749e0fd1bf4ada7c5481cd39e3ab1ab930e0dfc8f5cf60bfe48f6c1784be28fe768dd8ba1db8ddd30b46197de0b674355fd2e6a2ada58c50fc38e33fb97bc2be3f1f084fa2c3a9e8f3cc24f82017c6a43d3da876a3fdf9ccca16f6cc12602d8b1248acc79d61fcb00cdd92a984ccb9f06994a387c6a057b3f54e2e5cf7e0e4000013178000001b2ce61f39648eee51295b359af471bfd114aee1759dc1de9859b809250512f179389bf50490b6460014e7cc7520cccb5db3c123e67d1449680cc1d82248e86064d444a2649f9d6d38ae25b583bea543039b342a46b84e3749082b15ce5c71e32c4c6e02c85564c22e834c1336b412c72859b9e7b765a8d8613db2950f17da6e56b9e13e9c506102ff8d24a0d62c762de46bbb1764a8fcf5f352f7077750ffffeb83c00000d6462341ae30b263bdabeb52df3cfea181c1573ac32dd07e5dfe6623afccf8fd9f3ec8e7e3da3f9ce22ccb5ac400c153640374ade283961daa2e52bd9d5b99e17b5a2229b48efca9170da5627812b1c145f71c7f45b2f7fc0050d5c772f004c59e4f22b223b5f6e27d6cf75366db41ae1758b5c6fcb73d75087c402b11ec7ed49c34d04b1ea3a7a830df0a98e203731828257f98e5a3fb3bdbf2960407bd7ffff541e000000406da4a440202efc4b81b46db15ca611cbfab70c848bb47c4a0cc99e9445925dbacb82a38f25c84f8b111d0f1cc8931e9df2242a7e846c387d5bcbc32df6dbb34da82395d9331b8050f49e17ee1dc18e9f15bfbd351aa73a12866b4d05b73a3faa04f6bf78aa3744451cb41031a52e64ae15acc9aa21a7023163a938633375d39886161a35227a2138065f3204f5bae6013875aeb344a03eceef4d6d80c00000260f0000007b4ea77bfa5571038f829abfcb61e4cce7eb25c3b2e67c9cb5ee0458fb7c6682292dce557c6a455c30dc86c582d9c114fbb6be814f5966db0cf696dd2687ee54ea514ef9c46e4a2efec08571607202de53535bf0fe2dc117df59f6b1235301e878bff2bc2ffa637720859e1086e6ee8d7abecd3d7682c9f2a14309b2e38d65a2827c02c39d49f022d7996cb627dbdadd53d59df87d2dae5871800dc4c7ceffffd6f780000cf26392bb69c68e92b6206ec0a6c24246aaecc369454971b22d9928b4818342084d9e909de9e4a28425c702be732ff5e0f9a2ee1fb5f11a1b69b53659a91e01e86f1c209572edb0d46bb320e66a627c57f6843cf4bf686049279747b4e562b334e2d8e6883c14d714bcd8e2a4da92d302aa7e418f4d237945eeae79d801c805cfc6898d6365578eb4c432354d5d8080b70868a9be9a9c1be294c14802a0d9ffffea7bc0000065cd2f212c5dfa773d4c64f4fe6315a72f01457cc1c0381b48c3bc40900e63d2744cf44df364615c3067e20cb70d91d51949df5b86f4b644efdf8e67c633d29c266dc93d1c3af95c8d6d194b680dcc2ba64a55384aa91182fb8df6c4d32984bbfc1127e7647ea7772fc470d67f4a782e559da63208dd28fcc9b9405c0cbc92b57500ee0379e6e8f9d6bcb7d7d86265cc8ab7ac1074e8c2090947c090b7ec000004bde0000005bf21f55a7e5c9919bf2f00c95b2c161d1aa63cf8a9f06d98f6f6a9476c62b67fb7f7b054692b537de66a160b56b9bed657833fe9bc4c18cb0d4e77c0418923ad8018ac7832cfe8a9d3f51d54846ef744c9a74b27a59a42707859aea2452574c9b2bd815a9cf47e57628c93ecdf85a33f9e15f7902d8e0c07218da6286d7c3bdbe27087ef4b6a608a55420cdda3937f2e521b19033c0dd090491d3f4c7ddffffadcf000060fdd6d744fa5614aa475a66069e7a6ee7019b00b4c6833bd33766b5fc8122414cda360da734facbb62698c8116109b0430fbdf1aaf6d2fa0d7f2f0ddd5b461f81e008036c19f5ad7e0c98364ae074f2bcc2b7050f4932d4888e4f650c2c5f38e49aa813be5e8bdf2e0df56d706d49ebb62beb7f9e562016cc4e57687153b5cf888ec8e42eb2e63490e758097bd460fadf13b6a55567088ea31afb3230ff3cffffd4e7800003fc8071af5d6d4744efa9a4918d4ce98403cbc822a08171a226a95c3bdb50030734118c3d36c608ba87b4e0076916255c7180589fa32db0bf0a035d9558d22c95abf009fcf1a2505838d1e751f2e52e10401ac2250c495b825ce5c4cba5415ecd61587178e981f580bf7448af15b42d1d95a3909754fd65921469ce186d6bbd1e604977250a9f66ef7fc2ad4a85731efb12d08fdbed54dc1cc3c3a9d89c2000000973c0000032c9b3ee85a72e4b02904e30ea008ccba4e4e30f085859a3690c78d1423a405c8cf80b189f5296a03f2018c97c1238105b96bd62c33bab8d4413844c5e8ef7599d4df6bb4ef0a074291c4d7397bf94e053be4bcde49943100dba684071acbe0f6828bcbebab26ed6850ee09d826689d3a2b84e8b0728a7a56233da1ff34db9bf851fc33512cc8c24169b4848e4991b56cbdd95766ca77c598162a4e53fd0000005b5e00019695a91871c5349fd3547ae739a9211758322073c4d9e538212911994cf944f6a3f6c7a880614103a6c72c7e7bc85805cb5d08a017569c89d9d74286ac749e5e2cea3b6f77bbdfe43644b53a7129602a4d66264d440f98b3b1d495f78d7ff7365303b7836e543c9c6360f0947b731abaa9e74a03e62f3b96307289fca6822e8ff77a892b6648ca89395729354db8038ae7c64a57253d7e647fb7a9b99570ffffffa9af0000132ed35652d129f62cdf5dab913276e63c2f274899c4af4ae94e34eb3c1ab3e93707bbd5c44c010921698d43b93f5fdcc7ea1ee55f4a5981f391e77a2217b34ab0e4c747d32d006b14b47b152766316e3ad667494e256754639150957e3df06fa2e767ed8d08a385ec278710415069b40c99240f37da879775835a5014d5c306f732ec96f4ee1c4a3552f9addbf00eb935d014044b47e69705c48f08be5a80000012d7800000a3b1eaf8a33c4fdc989b55079dc90abe3cf9b042b4a4ee916539310cc3de50ca30863e0d04dd3db72fd377624e929a05e4c4d5c98092bef2db67bedc21022f15295141f77bacc3d2bf25bf1cb6f25996cd0f06aeb74f5886eb419723c7ed8b53ebd9e922fba87faf85e4c09748fc5a8c0689d1af50f955a4f8d5a2d01598c3c93a0c3fe3d8050f1fa08f946f006c537248ea9dfba767e690433a026eed8000000b63c0003f41dc8372988d68d6b36f7533cbc54e129931b5cc8c9ef6b8e2324aa2ab899649e3b480bf24e9ca5099e130178ea3408d5ea7fd2408e79464cce5fa6e38a4b04380ee4620aa5e7ffc786f62bfef6988b74d2598c7b646e98bd7503d93a5e4c86a3e0587f3a024ee1f6f7eba105daee77047ae32e6672c4337de0fbd8b292123c7a2a1aa2100693b251946df508bdeb091c4222cf53bc587887dfc90aae267fffff531e000032b4e7ccbfb62fdd7bcfd71d9f1ce76015f454920b009db29457d60af1f3a118eb39ca392d2b5e448cfb3e618020040cdd1febc7c8d038e6df79de94d10cef38e1858d0d744fa6c9efe94e57ab74ca403205c8631cc9ad3bf1bb3068f2aa76c04cd37f4ab45aeb72cac786b65265740289606926c0bcb8e56b71475d5512d19c39267f314269b551d35c148994b9ced2588f21d40f583b4821a5104194eb400000258f000000c69f521463f2cf6c2510cfed6464e89a5ceb808f5b4e231c5650cc6943e1b89fcb4d7400bb587dd2e7a3343f7a6d60ab66022c7b19c7d79899701dc2dea4c5ee40487706efd568d21122e47b6151923a51e4a965d23fd15b0a4f12832ba298cb0fc21419fb80b4084ea73026064689a59cc922500eff9958780904679daabca3108a44c7fee2f7e2a1995bfa649f85dbb15f81019f9677391cf5c9a75640000016b780005d51f6c6954e7ffb9bacc33430c07a93c5b3dffca9bae9141236e09c8646f0763700da1e2616b6821db2e3010354cf61961eb43047ae9c2cf9daa2c14dbec426896507a5a2aad984225b3554c45a66ee13c9ddaab280a9f232eac3ebe28e310cd3b0a0cf393985f578ba6d38b1183ce7284effa416fd460e83f82a869740252e3aa8d4f99ee1265782ebb2edf77bf10abebd44a22842a287f59e6b958b03afffffea5bc00004cd35c6d968af3294a84466b5dfda50b4e7b2bfc2d6ced8de8c6956ca1e7cbf85d1c6699192dbf35dd2817f37a807eeae9fcdb00ebb811749911689f44d66d5c7a17b747c7c301a47151c9d44823deedfbc5d0586e6193c9e57f42814eaee388f6fdc823a5c74988e0b979625ad56b398e075d23f65579399269d9581351c1e1330c4cf02018f0bc21736577b91d14800d549641fa466c5b0d656d2afa738000004ade000000595d066c8c0c8ad9155f9c2a5c97aee4835d5a72105283de38a5c31aa3984d347f235d0ff6f1eb667325d6f53e13697a6cefa94063e8c858a765553c4d66ed81d1a4117cc534312ec67ea7da6ca83e4a7638f2bedae9495e89522bb6cd00a5e78510cd75ca0dab4000b847f4e6062186e6c756dc2eeb38fc6179a5765b94a4d69ad1214067c04164dc2ce7a6d64f5c5328a588b6d2deeb7e43179898e00000002d4f00004ba13ee880cf0af5612364dffdb05405058cca7375dc7e3c52d71c793c9e8bb631801e558d41958d4ae6d1c1524b253aff23090f6fea136b3346523c66b63c97ded45ec2b0cc88eabff72b8a1b0baf0010e8a2ec3535b7792a690addbd08d3a6e3f67fb68060459cea9c2d55db6aa7ee6141d76857f86df58609231875876db9619ab3a2562e1165e6a129e9486cdd974c4ef9159c7729013287fc95b15fffffffd4a7800003fa9c8867b9494e992e6762bf83e41d57ba7c521cbc4e49ecc7e9576c883d5bf71213af3fc0477fda89f237b558dd66890e0b9560112a54be2bbaf22a8b186dbcec1ee2705273ee1677ade483fd2b9c74f149988793b0ed0a6757d0e61329b2d35211d7c980983c72357a314bbe35a1fce3a6154ee28fadfc1fa02d5072a85242bd49a85c0ea18961753097e3d58789ccf86c7f6ceb96cef797a2be7d380000000953c000034096be0a0ea153e7712b7e82437a743a169328b4479445038198ef7468f76b7997de0cfd2e5b9a84b4df8add1e720292ec8c1e5a20dbf99900f474b541c78ddbc3b72bd6af06433404c611985cb424cbb51789531ec5ca61672a5a8cecdba4aa73cb6197027c7590e0fd482672d128458becdf49a942f43d84abb1c13e28ef972ade77fdc568c27c5b34a2abaaea720883e52f1cb37b6a01868215b27ffffffff525e000002d7603d8f820b118f0bb2063f969b8ed6d82ce0f06c4172acb89c02b97dc96fb6826e175139c8c8cb427f1ef8855b4c58ed0db10a5c0f274bfef7462d02ec069407f73c253b446645387f7df790793e320fec8c1fcbca9df9dceb1a6f9e16aab93d518c64f273b7cf5be5bff8b1f4e0c733954e8862e01064ba74c2373b162943f0aa189c12f4cbf7cf21b86115f681d41269953ed4291300ea5db72c00000000252f00000000001623ba294acad29dc065286f13b57d2783d350bdb930f3f26489817188517c5f49ab7eeab0d967934c1ed29ac7cc65273aa19ed0578c19b0c24a7498fb007d4fcf18c3d8ca5b0e79c607c7985ac737195986eaf5eeb3c2d773b3d0adef4708f0262a0cde8e21f904bff30b03bb545b8fee97860d341fa1a040ba802097026187973fc453ee77cad7784cc31cd9f12dc1e82a21da6ec521fbfba3da5ee00017370000000000931233638582e04f836d1cac1ecfefff2df0cc62452d0430dae3feacc70edac11a6377a810c1556c41a5e472d7a86bef8e7d65e66c6535fc54f55da0a4c04d4c22c53368c34f4a76ce622eba71c92e2e86c27ee644a5e57ce84f2559ea7490c6d00e902e06824896c65958429101c4252635d76feab663d510162373ecd8f77bf66f930b73395f5fd97bed46809092caaf06b6dab09a455ea01b33becdffea9b80000000158a92b223d88d2e79143880af18bd12173d218b993e1f2a0db3bd5cf2da6806ba45cd7fd3609e6fd39584816e681b50fc2748392cb7209dc848068a78878d1984dfe0fec889a242b21c95ecad910e2c18cb8a7419f1edef4a20224aeeea543d81789b49d708e474a8e512a49038c00e79589b1ef7f5cb5e9efa4afaaddc107e4945059ede35795ab63da31e588dfb08da1ea8b1ba47138c382fa65d8047fff5c9c000000028eda1a0d8af99843bfd44a6b6022fbe3cb1f2204e035f89813e95c3c9c34556ee7d3c17d738361ff7835a2fc0bd5a69361b7b67531c5f6e2622e8f5d6b18ed09f6f81d76ad685e285a067beaee633b3000586c04915c32ff64bf1ec61ae85a67720a06cccf2e3b1c4317bb0575c0b4c47e9f353a1ea70a9a6aa0b90cf1f2196a815975813cde507a789389fc54a65532f0e44fbdfb233884d688a35eaeffffaa4e000000000602c4efa1a4488cd05ce3b9e9c250a61382075250aaeb9404867c3296aad2bdd867ace32fde25ef42921ed49f598bb8dda42aadbfd411733c1a39cd364491418eb49833708b0d64b04a3ef19f5654ab471d118701627d34ceaba5e4d7634df4e71ba5d4270796eb0bdd39caa01afb7cd24be20bb4810644898ca08cf339cea51fbb7acef62e636cbb7009b1bf5b51c0b3174a2668db5fd3ccc4789adbffffd32700000002ad9cfdd8e7918c8555414b86c2185a125d9e310de4fb1dadcf92d8a0d785ba5c9025f84e22edafc9269b788e52409830d26ed51aed556686771102b96f0d13bc6537f7e2a5c52692fb63b7c697467f7d1a150963659acf998c7f211ba13a247d43a548fe13d7da70b49e39ee142d0770466cb0ff44e334e1881c74da9f4681a3ef2c1dfd8b5aa9e9bb1db786a063b8919d1805735fc587312c04129e01bfffeb8b80000007bb9c1ca528abfa585f9746af49491af153b1f0fddc8fa7b122b8c196bb9f0e85794ad7d1271247b0e1dd290a6ef340b31ceaf4184016af2db9dd0626f7200e699453b9d40dd682c7cb419791e2457ab8a1abd1dbf0d096a5ae039171e2ce85b42ebb8bfa1c8da0c5177245360827ae7dff5e6e44eb4471a434cf731a9d57a5f756897f0b238614b45f4bb8fbaeff047d69b71cd0dee1d97cace773dcbadffff545c0000001231f5504f07f8b2870f4ffcd180de77d138bab0ad14292e0dfc626e75baafc1967af44b1e592089c83670bf3956c096cbbbaffb238d2c2bdde52fbeed384439199a7f3ede43528a0c0e61c81a459d036173f8fe4a5389f1bb31cbec338c27bd30d80a83a2f7fba5c106925f390b15c00c380170eb3b8311694c727cd125b707f9fe7554ef48666618a6d263d495d7a46ba3d1dc4c72adfd4c80f47bc5080000262e00000045a42065332f72177eeed8a9b4a49ced164cbc7d671e2faba1aba2580e6d8f885759fb8480c75a1ef021c81456d1154c7b6f0acc2d102802eb6cd87228412c5742f0c5f7b27a71c1458b8487eab2f3fdd7f4d0b91009c295acfe84048e35a78c890e5a945f295c7eedc279c03620e06669aa88f54035389150fa799267b330ef924ad60fd0082793a15b4fe41326ca210a054a39050521a650a231ad8aec7fffd707000001c9630eb162b472c8a61ad8da9c2464b22626c38de435b76041d2590676a57ab7b1901aa79b6af3431514bfcfbc406ebc420f7923b2e26f26e1a9d93d4500c1b4a20befd02640b7c6ab4af3f4a5ff4d83354bc8713f96df828f76d1cfa51eeb9ce306c46ac4abfafcc6a2b2869363da39fbc6547ff4a185d0521a196b37f6d4032c7237a7fc1cb0a32b6cd493ea59b9472809abf6cbb7c0dccebafcbe46c43fffea8380000020b434d782b697f999efa966bcdb75bfb29b7affcd46bbcc94bf929efb2f0179e16622c307900701ee79051756e483eced9c99dc54777288b24c54d5657c335659cfb558691815eef79fb9d5cac8aa03f666a92ebb61f6a5e09db0de72c3de9cc010a9409192dcb5587c0e84e0be46e702143dd107f8d285af30a301203297354db0e286e39f99d6677e8282480bf3efb3ea1f27ee9ba2eb504d30e31698000004c1c000001c79ba802685c3cde2480f4a4e4d45e92a72bdfe6d5f428cf30f6f6c2f8c5a1ef35f2d6190d7552e605c847ec81b4f730c8403a8ebbd312f197bfef36b8d32550c6b99728497fc16dd8f41815a7257547762460192d8da2343f0c9794a0ea2fdebb8017ae9180d1e0575f7e3a26d76bd034ab966f3cd34e8bb51494f4f1bcd4daf567c4a3e719cf0f121cc9f44caa112fbc8082863524b22ac789534c084bffffadee00002563a20e3257ebdc433dc8ab32511dc291f175144e920d8d9ea8edc84363b51845f43f44bc956c4401a6a06bf427ded69177eb51d9919645c01f70cec1752f9661b941f6c809d1d4476520e47dddbda845d73914275874cb08097d3de2398ffc71bb3b4da6a8cdc936716034f23fd9309a78d5c48d8012a14312e7f138a77dcfaa7cda54c309a3ac96502ad1fc950be2837c67fb4e6695dce5d12bd9bf0370ffffd4f70000046818d50efe191919348786840c0d4750a8d6c8e889d4c410da5ee86f4d3415524fe50d7e0c6dfe62ad5653be98f020cfb0e3d68f0405421cc9bb7ff52f621dad03880474130597bba4e521f91b80f7a25bca6cf25688b1675b2a0442ab05518dada562005a9949a1571f68f089d4bb7547e9f943aeea7bb04d697d021841551fc57777d4ebc750ec1184c6b177275370d905de6098032de3b47e462b07000000097b80000034df876aed7d07aa551849de23566221227bf3ee6eda445bacb79f990f9336435c263d1e73e882711a71982d71110002b321480599f6e471d20c938cab010de9fa1a4f8a9b2f044049e16d10e1dc60c4c656a39cf13a6898f33c95e02c524f999ff1d5adcc99f4b6b67aed308c770c79bf7ddd62de7988bb40e543822cdf091ba3f489398e5cb4d8ca3e32b4ee2afddc7295d8219a3c6d68969e8940a7973ffff5b9c00015946b9bf97def5b22e8c589261d7325d39e975c04be5d897e58b0c24ecefe5ad97158d0be3d85a2354a1eafae88d996b15cf1afe289ebd51e285cd6ab5c2c5fcef7db041a05d3e605a069e3d3d3a0ffea004a4d0bfe7513e52e27eee3320114c3c864bcc4296c77755fd1259ae3a2c52deaf775d41d271eac0cef171d01cae93f65d1fc3cc689a60dc979f7b5663efecb146dfb9c991d7a1fc9f9a6fda06ffffffa9ce000036fe8b24f10dee72c453c88742d82fbc8411d3aec0990bd291dfcb58f89ba10ae879b360bcad5df01638cbd9d96b9b56a3b97323a17e3a5e330a4acf22a2b323fe4c51fa32663f5a3ecd1d16d64f29e20a9d8245e4f5aa4f81b7e51bd0913dc1c825eff0813405be7accb4f1cce65d9ad18380c228d30e33a5a7e5f9e975207a541a8b530d17e57c5ae68d70835e2da16a342f2b11f287837d574c2abd5cc0000012e700000075b6382db3fbb5bb535f130c56eae75d9f6e9a03bf96dd8a2c7a1b02f34dbd02a7f766b6a043198db9e498a77a62eeb79559880c307e6835c8724479c076ef06bbd9da6eccca263a1b3ae40f83e11bdd27c233d489b81709fc5a31488a0a7a487276b1d2497ab7dd240a03c6474a261cb5c0da74ac9510dd463ab6943ec8ebd845e35e35b6ef0e464169852a073c312cb6be56d2fcc1d76ce7b2687a56a000000b6b80006a1958826823dd1df7f4a7da3f81aa6b1246b7e1d175d174e56e6db5c0902e433bb63607efad435323d7752300193989afdb3ba4017a68b11d94de9bacd4ec72b31d292bc69e316cdbd4588aeeea2ccad42da6967f58b7557a04c668c7b2133625ca17737a77718fdd05de456975b42816fdde3445df65b174a9d70b798c53ff780537d44bc20c10f6a971ab80f53f304cf74376cd8f3b983088b899e3936ffffff535c00013efdf5ea202a779a259dd20b8f467df674bd4a20a41b68c7ef4e41cfa99abfa0809592bc27fdc002ab56e7e8af48eb1cd1f819ca5eb8b4ae205a05df9a819bfae0d0cec9096aab490ed9ce7f931d6c2aed38a120d03f1626ec936fe5d3ec4ae4fdac2aba8eefd38772a2f9e15711edd6e855fbcc9e646dea3c2bfadcdcce4aa5471cb91b25e2d721edf9abe88c7d67ef6ad65ed9210833229df08fde8b4780000025ae000002795df1cdf7d7399e8cad607fc8347d792ca3dc2fef5e972d318e73abd8e54c93871d3ba06697210c77bcb9ebe32d58d87c7572e9c171798152a4a95adec51ad408868ab9538a8f196c07f297d11e6e084772593003d3511b950b56ca85e4f8105032f01831625e0e2cb0b7e8f001bd0dd68a7ba0bc3a2e28590de2b0ab6dc798ec31f882b64f8afe63d978c7efe2eb514cb3934cdbc11bf2d4e34fcda280000016c700012bdcc27f7c8ebbe9c1e39c2c33a3b87f73f5d66edd4139e8f4d1a209de7eb0a5b87ffd2fde342b2cf287e7da2dc3717be59cb23ba4897eb53e6c1e0ac9a52dea1e8d37e2cf0943e3c4e05d8ad3f66458226fe681aeabb28f814b116f95a0d2160b72816e3d40be9ddddb4fff4bcc6745845549d268b2114063133d55a31553e2d6d5804de1e56817143787edccfda3a1e49f14e94767cf16a4ed72d452777fffffea6380003ecafa748aaec2be5f8e942640acde4f4365ec12a313139dc00402fef7fcbf37a7b2b4b9254a44cd20cc666a0e15778160a9eac40dc2fe35bab44d7598dcb0dfb66adc47562e03522a152bda428f5e11c424b5f62bfa077db11115b6fe708670a7796eb80fc401499fd5c37b1451d610119c2c4b2595675f08d10a4947996cf79107a06eb6d37f40fbcc92a759eda87096ab76f674c0d0cd89450534f08200000004b1c000003ad4c06c5711b0f2c3d0711d45ce9b29c8b18e288d9b8aaeb32b1ca72c0201e44fc1ab6f0efcc1d5900d5db49baa523892a0438e621215baa2d61d1dc19a24498ae946a6b76ab6839795054beab431178b5f7932b84be4eb6bce9e45a2d7fab863a047ded0a7e914ee88259458f3de4cd7b6d0f103a4a9dce70de6b2eef1ee46c3ea49dad953bb0c343676b101458ee57fa3ac260adbd3c385c259c6e178000002d6e0001ea393b06038b186dd8e2f95eb83d5572959785dcf3b2b1ef273f8915e88033a8905ba5277c46e8b660cd7f7e233d107942b6f0e567bd9211eb96b4794cdf81fa289b0c415558eaae573c907a55e3c3354910fed33d9605d332034f9056085003735201f1c0206a23508c879c2144736dcfccc95353fef45e003b90daa0063e0dbfc8c563f4964b0d21429ba14f5da0b227875c5ae52b0e552639c49a61b57fffffd4b700006fe398d93cafda0bd7a52ab06885716ba4025bfc18163b4a87823e92d5afabdb068675ddaa42ab43595d07c7ff9c072f7a2d140f449bcd40b186ebd574289d985285df828e5f14eb34b5857eeda2677f45b720062ccf8e56cc83b86161425b2ffca62341252ad56688d08044698ef9c718bc4ab51ea9846d94a61df932935c0ffda619ef1f9f0bb217d3d7fea786461aaa0273aa9826a8ba9cefcd14e900000000095b8000001e40fc9caba32d699eded8c0c05459ab914d6855c5e458606f55d6aefc6aeeabd48021c9ff5d8cc7da03f546e13565c8dba1b0554d31af949024edfbd49cad7a7e435da53d615e867ebe2765c5fdc83721a4d933412ec63fda5be0ea564831259850457f19ed88af057880dd5ef7c88f55389aeef64a8ee54fb9fb8b286779dfde479f9f7734231a190b4c0eff5f7c66d07cc5f1f2826bced81c2ba01400000005a9c0001afd316b639bc61baeaf1d464ea32f72ab7510f7c93924705fe408311d278de718304466f6b0e2996b2393e3e4594893e8972e5169619660bc5fd62d42b047c35d01877bdbd6bd9e62f5420eb4678dad9eb8578e21d4f40265e96d319cec80dcad903f0564986a6098620dabbcb119d73ba50846dc4eb50a19321385cf236c33f7f38329e925a1fb20da9e86c4c60cee6b6f211dcfffe7c4d56be1c1da35fffffffa94e00006aa678825954d36447ed027b2e510884c4e63368c94ba860e46c9101c33480693e4ae4c9980bf6f4d50b66a77a7a6dee35ca8e70768e6c39cb9c19b4f81004443290dde0feaa10e1ee8bfb301ad6a4e507fc3d56a106a6ab45bc448f304fa5e1ef27c30052c0c30bb2d333a5be95afe15a6eeef0f9399aba9df2cfc88bc4cf4c2ea5fb21bca32f20af33689f4153f950033c114ff87239a0d73b9819bc7000000012a7000013dca502666e655e9ddfd70f99aa186be5d42018bceedba42dad30248c24c6214babd8825debf137851a50b2a3b44123b25d47ca16cc463908ac71a16e3b75cd48effec3d667bd37ebbfd0674adedc7c843d79c04a7ef78dc736ed3cae1e1e0884a8184a63fd8dd83867f9c9414dcedd7b4f6460a5627b17d056f9dd976b2b893c73bf4edbee27ae71b574f8d96f3dfe9084f7e09b20b6ed1f6f9148a1ffffffffea4b8000054d103f6fa817de36a40d3222f9ce30a9459ab5189bdb963f6d0202c15ed1a941e51ba0efbc4e508f670891e5c5f29c4f02d9b7b063bddc8e0412d846a1b2f911a99359ca8c283f75bff4a6a6214823857a02e26e6e84a033c844bea9a7a23d020a2dac66c8abce82bb26d309c9295068ad4711d38770aa91a95954b85b21f3dac38b5a07d27903ef6a6717c06cd7da1df54754b0b517d45e0b507de90000000004a5c000000000046684d1c79933762aca0e56c9db22f96b12b2078c4b45e57c6e03b88384206d4c8a70130becb3246684668e51babc2f9e0e8e5cf4d6701a82922691620d01770cca13edde33069a3d58bcfd5b8177d2eaddda5e138c8b4eeaca459579662c792b6d617d97cd772eea44bcf052a6608905d7bb3e0963feb4e34d4fc469ca074d39225e3240498cf324e08da82bdbdd15283413b4852fc8eeb3eaf7d0000002e6d0000000000820773be1059dfb9daded9334e59c8e73ebb4840aed526f7fde1807d0ae7b9cd38eaeeb3f974e3e72e0d8c0b1fc172b52a4a8087dcbe7f4c7d6d948bf7756e32c2fcdee146b504d3f9b7277b8d25f7a27eb702882a22413782a8beb94ed924cb7b7302a4578106b6ef9e659e18fe6d68537b8c42b0cfd3c6ca4527d6846ff1ca9ecff8db690dca801603fc063e5d6a28cfa320348f89222d5f04ee4fffffd53680000000205b4f420049368dcb58c0482c9295c528031bbb8053ac259a622076ce9d4c047585cbfa4ae7053ac66e7244497d42a1ca1fd6f62fe6a088743f7fcc534ac74dd4f221fd4f1e24ebef0733533be5df4495ee777106867c6258e7d804622ace67a728127f128604bcf412515081a290cab44cccbf26a1b119d17ad033b7f9fe8347c6e18311ec58ce26754844f2878c8ff3b2ac7aeb43b1e2f6510eb68effffeb93400000003e605ccd644a25f72b1f46d9148069b1a94028f89ae3e0e6929e57636071a366834771b5f97a990c57874b51ea9cf63ab6be32456545480ff47ce3827e67d9215a5a7c74908efd9a86388c0433ec9fbb5165aa527dc72cce342e455fe8c1d192db09319cbf101479547ad6406a39849e59e7cabaebefb903baed189d6d44793a7e06a9907b37154fa93e8d3763a6e98ee57198525d047e32b5231e61f37ffff549a000000001000042fe0a9535f3d6547fa224fb830a11a4101951ea9119f7fc7543d9ee388d6f8b6c05f92d2e9575e1cd46933d35f7c3e3c19246e50d59a10deb70ce024207dd45951111dfcc256e1792e0c0d64ead8199c762940bf984d995d1c42bffc10012ffd95784999b59bb80e34bbf35a9c0fe148583f786e56ed8844c225b0cd2878c2c7b650ac713ed2f12d2efa5d48af1c3955ad9ad85dd5fdcd37adf7ffffa64d00000000f1111ff20a3498c1c86b6fa1ffb71b994bf6c590d63a2796a1a913e58c3138595b74435211bd39712ed7a342ca6e996297fbdff3df8ccc68ad64102e589d0cb6319516d4b0de34294b41cb9ccfc1c592a6867c4ce93133a248753959f65332527178158307d283202b2751d9055dd853c1c7728116f89c7850aabc7224f877d16b0f472b27edbd84c8956142fea1ba2799d5a10a61b2cc7b68f900bad5ffffd71680000004cff63573e99fd8356e45c0803d89a057b54211ec8706eb82dc60b086a0faa7664e5ccf7591b0a3998d8ddea22277cf0ce1634c337cfbfc8157ad2ca1f413c0022818cebd2b5c72a589772a742247eaf0126755b1d71eb6e98acbd2629f9349c231fe9dad001ffa9efc5b7e0dace60250edef0e02293e175fb8e319085c50bc054f4da6c1f9fbb913067f24c31aba6480824fd1bf008db782be3223930effffea8b40000003ea79618e7cae9ed7cb70a76161b69054f4ef7121b1883968e621fe1533a67d5f68261e33b4536388328dcdbd5249740ece0a42eee9d05a9f64bab80a3523db5238cfa9c3ea0b8e1e03b5a53cf76336c18d26b3a11924365588e6db48677816487730cc74a21176a57ff50dc9a4a44b34ddf10ab9205e8e846ffa5bebd86efc7a5275cb8ea7f737c82e2a34adc3d3289e32eda3712fd6de91cbe19758c1000004c5a000000663c07263dec39615e91f185b695952041cf07899a7b860978823c8f556b2f4ea9b5dd6ea323d6cae6d20a3e6913037bb05fd2c1d55e3ea47070ef4d512cc50e28e88422656705f251c9a1dc27dda41361c428dbdbf0a8032c71e73803d4af23b4151d11ecde220ba029b15eea1ac62258a63309bddb3c8c2e66a428db35e58c6fd4fd23b830c0bb4a366a47cc3fe28be01602f06ce61113e7bd2cfc1d8fffffae0d000001f43467ba04ba6ecc75ddf48296b134bcf2ed8975ea272b1d8e7cc2a05665361c7ba1ca832566b6d877180304d577e56d411801a83413ab94a126280118336917a045ab312af93cfb415958fc1d9122867bf7a80f9f222860d80b3a25136ffa6e11e5fd5911093ad27c5ab38a7568fe46db1f406f040bed0c4dd213d9d632f51e73ae9e183a2ab3ed5150750aa3b9caff70eaf92eaf472fc913e3a43b94b37fffd5068000003a23e5b935f16ef745ef39c377f8fae298f86363c09b29ff567464d9a01a76edb6c314fdde9ff4e13c511de12d7d3e021b8049ddb22ea757d966171a4d81eb957d33d6b3275c545bd2f5f9b8d53b8beaf6b55c5e512f717daf7d644b4581ff9dfb568f86b620f8b0327ba5e59787d933376c74275121a38f3daa1fd2cd7c26c5615a1f3e933668f3e78cd4ada15b53ba0bb85099e80869cdbc2272a97bb0000009834000003aca7983d18daa7691b32a88710ab85b5144146deb6a8b65c21099966cfb639a79bb7eb043efe98bd523ba2914079b3960e4eb7711392fc2c6e6b3da3b0e6709dfda203bd5f078326e6068ec067ba02378729043ce326220a508c9363c31d2c975cfbd575540d47755eb7197b7291dbccb4f1e25ced10554c7e52a2ee09fbabe6b07aa0b21ede6ccc5a9cc911b57007a7fcca65af597dd1479997333dd03fffff5bda00003c6f7a56399c63495a24e4db4224ca616f85d59af67865873ccf72cc69dd1337903eba3880c477a57c2a85eefbf5b232c82d021bdeea508104ab0f9a7aa186364d87b44b7e324f5094559a67fe7a51606445a688b34c6f7542a4d5c3d9633e36c598fb2a69282bb2ef6e73c61a1c6077a3e4c64a314effe3be4eefed4eb4bb757e75ed696ad93c8ccda44d6b8322116efae14663452d3806ef39fd2aeec63fffffa9ed00000e856eb11685d11bf1db4821b1230f01b688a67a3aceb170543ab8d7576606d00c266c136d371f0f0a3fa41f2cfead464003d24ffc59142b7dc17f385c912a2bb6a647adcc22d9f54783d7a333b4b9d20aa1d16103d1dd120bb725dc50aad2e3feced5794a881692efa6b8eff67a1a2fe0986895bc248cab024ea1af993025f45f4b862ae6be0490fac326e00805031f8a2221f34897cee26feab9a2108ca0000012f680000092aafa7ed47ce67e6df9558d5af6d7f6d44ea6ccd496562b5065a457182a9e4cc3f0ca42c0691b0b81d1e34f2799030f1b31aac132da5e9644913227b115746ef083f32d556d5431405d8957f5636a8495f0318d6a291a6e3ab7c659ebbba38e0b125f768ac3dda8dc8b3d73fa084da096d12f504b3334e45d7745eaee507e3ab24daeb941363182ba5fc56ff4644c5bff2cf1f06efe75ec15434f78fbffffffeb7340002a4e154f3ff2498bacd7b74056ebdd185755eb951c2c0c45359f204b9b2b7b3f4059416fd6b267e63eaec95f4249a304913f5c6779b824cebcf1b2362928000112df187f20d9c796d37825396019b4e6ee6da31a34c70d289065f2ef04baadf12703ec4c4b146320bd3b40395aef514d6462afdd23c34042af45abbfd08f9cb4d191b9b3751113393e1d585bc306fc05cd4706bc037860b9b62433710de55ffffff539a0000ee57e996b05a20523b328fb7d83deb41fb60631b54129404eda1f067b78b28a7a0c77170c784a2e9ca82232a0bdc7edeea021a37f3820e16f5978a11f6288d0c070a0b69c9b4680f6a2aebba2eb585c7029c190446e67c9c64badb426fa37ab6f697010200ade4fd5b876e87fc16c8c3bf4930777da91870eb4502239b891f4c0b5ef74d9633fa3240a2a5b33c02c5966aed7266ea9d750e45e0bf0300f700000025cd000000dd33c47f399944fcf5eddec260adf8049b7efcc03b6ba9f4aec4ecde675ce51a71d444911bb5b283b51976a6bf32e937f4248b1b97c1c39f2256ee3527733e25b2287c6b8e4348a8a26db44d0f454121b4dafed52b10e31fb46b3a94101d28acfecf2ee5f57bee0f1048d6187b46c8c6de60eb1630daff5592f13402d086d40449d5006200329a957fe103f1002331c92dbe55eb442b7b01d18b419c72c0000016d68000ec5f05563129e210ca0c8d5126b0193dc7a384b6c36b09e519c9380a49e0f93c44479344dc517b74a00e97d7600748c201fcd3f74853ea2ffb47831f512b874787de8ae76d2e4884862059081eb889b1e0fef84fbbfb335eb8d6a5c149bee7b3fa2ecf2b61ab077d0550617d33aae50d2cf1646cd023f969bccf456a16325bf2e75025d2f3280ffd72983288b4f275ed8c3e518a9721f26f9695499cf380dfffffea6b4000660c623b797b71d70cab10cd2861ca4794f3e4d6dcc3335d3adfe7131710d91c73041e5883dd7f682b8e231190f8b5c3505ba810737525c89875acf946ed293057c0d88686e3741cfb088c8835f51ddda316143dcb58941fb1c2d386d67e3b6285e667e00a40d4cbbac7773aefdf1fc0e59ec4dfdc5aa9e98156f76a9066b695721a63535b311b08051b96d1567a8e56c375332894a2f54adf206a7bf61310000004b5a00000661d7233a591171bdd603b6f031d4752998edd3e3eedfd7dd67b70c2e0f3e5afa8100c61f88fbfded5e97fbc1d1be6a2862c9c2c240e2015404aea68a20729b71e6a50035ca23403c402fef4706899a5734bafe3f1a5c3a705208644aefba4758d9a4bc8932fcdc20529b73b463a73e57f2db438ea126af372609ab19ca317d7bb19422d7e50d4f86c2054614bc1965c90dac1404d6d312f36e76ee13b18000002d8d0002dea4ab97a37dd57b5e8f8c4767cd8d9871b1385d2441f5d3abac7ed9a8258e8ce4b5c7212a1278710d86790d386dafd781c43781401e26ce4f5a672870fc5e6b722dbacf8568f5016119c8fd4425e1b2f7de0774334904b86978bde0f14bbb1bfe6f887b9e9a97bde0db50e876364084d67010047fa262777c22157750f7354e7ddf49030fa0ae449d9bfe5f1fac80f1618ab6c8f1886a6ccdaa09e37f9c7fffffd4c680016bbeed8244b40e3ef9634e7df1ca6561c57dd781bca652e93629cc36218cb1e50b03f4ccd9787cfdc5d0844e093c202ef82fdd610696cce9227008e2516c47bc50c4dab688e7fcfdb26be32c8df918ad8e0b7de5e9ef80f3436aa81022941f9aa5557935220abcc3bf3eaa492573a3232ae7470239305d1dab3dcfe92aabf8f797d433c605f432d1669483c0df4eec9ccc229483585f0ebce2e51a967eb80000000963400000a7b773baf5c207ccc206d89d2f389b0f1b15256a3a1085924eaa65aaab9e6899483ec0ef9ed232953677b6bc80f75991a442b887bb209bfb0075c960f5cbf41bff11c4b3c5d892bb6400c0ba82cd5c775c2d58d97181f021ad1d923b54db145d2265ba46a76d80fdba2f6fe1a57f7d79a95ac13070e3d232b9afec5ffe0d8246cc59e68da8159a8ddc11d49eb0ff3e567c71e6081f936c171d4ef86e18a0000005ada00050ce6b4c87024ef304cf3214cad0768c57d53a8aeac74d122c002763eaa90669af320b6ba9f14c29ab95b50719d9d7a0fcbc8b9490f861614853ea188c2c5b5b23789b11256b0394712c32ea26fbe10c57a32325b7214aea6bfca931019bdbbf062f8635919ceec69b6af799de6fff4680ac9628e9f84f46d282349d97e2517003b54af57bd146a100e368bcdbefae69016904ffa119847fb2cb42b823dbfffffffa96d0002c9d04c51d0e46bead380c08cf9e4fb3133b868cbc34ded6107aae611a9ca7a03894d214018635de3974c9008649c5a195f7089742ef1942f811cf5b64f838896bdd38a9b87f088a1ddc6afbfc9f3b56022bcbe8dde361b1e95f1c945a99ad7a68906302355f7bf71c9ec5854ab980199ba54e5fb33e3e76593e84d9dee6d49e4feafdfa0bc146ae5b0ae16d401176629c1446938d43073fb2c8cd9d0c5a000000012b68000005bdfee810f2b42e1267afdee1961bfd2e4504812b5b272cf370dfe55ad94e2acfd8bb4b1dc20b4b2cfd5b81ac404a79150a1a8916d5d1bbe7852fe40d5e53c821130b60d05de46dbf2eddb7136c7f92e9da3e37b2abfff799a21aecdd7e03bcc8a9522a79bd87b310a355c3a0db591ae7e832741da86bc93251955398f67b63c81340249a8aeb93d08bb5eaa3de3e648346c80a78f1c90052cc22eb0000000000b5340004b6fe28d256f470c5440a8aa5bd3286d644bdba21f4b0d4b752c803443cdd0d71f76294fb34327c620b9d8b8eec122ece78362639ec765a26420935d8612e2cf3b1644a25a0cbe83b34e377393c34d2a7d270f268fdf5cbe1714e9d56deed4a5e22e2e305b818397e101fad93485bdc09c42dc857c56493facaafb7a64c48a6091fba433d49762a6614c85d3a9434916e8c0bd5a6e647ae7e1eaea211efbfffffff529a0002dd161950d953e3512f0da8660200f2accf3d123f08fbdd911731ece2c437480542bbb25a2a8b839925edc316e1f3a70183e77edbe90cd783dfa3593c54e6e5267beb3b38cf704599d72c8cb8d732e896a70f06d6955ff7d5626142665807c7d439e74f22537670e3abedb3e3f828624c19042773628362f403418c8700a7ffca44ccf78df4dbb1116eebd0f0a4a2516c819a0b97989259ea54b04d5be5a0000000254d00003a1eefac3f84ba859812a02a26e850118114beb80d022699b9593680be109c6dce204ac6756bed96ea7734e367d0d7c1405aee756e57baf2cfffe41328eeffcf38240026ec596f5413732c99a83f5eee0f5fa97bc82effaffcb38ccfeae6adea50f1ae2d4c8d36fc160e277551334c5786b6b1863b3d62bc01b8354b2ce9fc2f9069165c05d618ee659dde11e1efaac143b794cfd0d2a7f0e63e19d773ffffffffd496800026891736b5808cddbcadbf92e4c9302eacffc9c58c920bfd75ec662efd63ff2fcd38776f5f3b68be3f7bb3d2186ef8cec85ecac8c9f8f87c35c9636972d6ccf2dd9434efc0abd2d83a71bd5d74c48ab2bfd3ba72293d6c90e1f5e90be7cd469294242291c0b9bc658b3d9099b83330144e6d188e804abf23efb51be0f6e15d8231cf4cf3567502265a8fd0b11eeef621714a5382bf1b387c762fca390e00000000094b40000000000307e17f09d25538f72b4ecd1a134698c93faf45466ca30a9a6efa67fd6b03e3745a59f832bdab78d0f50eff717035f1844d799a25e77d8da5ca8e2c674b1ba0a79e6bb5758ee4607309d6145b8e36cb77e9b0111238c4adae65b306fa084245913259a9e4d407fecbe940fef435131c6ad1c1d422ce7775b25907f58b3ab6c68d43a8abed49cc747f4504bfc19daf70a2a02a1c77d29fc55a1707c0000005cd800000000002e6acf9348f96eefad0512a1f4cfe2d21e34752bd9d02cb6d016bc0b7004c902d5f6ed2d35f41c075569025a402391af7fbac3678355c23096b885e9d5c153b955a8911f289f6013352b70e59f10f25bacc68e8f61138679775012d04e6f35b3f693d3457d758a94250eff5125f3c8d08b921a7611f2bc311160a5017374323d2e278fd1bd0f8de7c3627faee48e52083ce704bfa694f7619d55207fffffaa6c000000001e876a4a36cc2c6c3979082f93fa24cd9d666dfd796965a16344bf7628deaad75719b99a86c6b01a1dd5848e51a908174037931605400193fa1d3fdb6b850505b65691b8a800b390d803f8ae6b4f0ce5f3e288c4ed4079eeef62a0e5026229f20c241fb83a6f20eaf68519283e50e34627e5718732ff3da27473702ac32bc9a0cea574c22d543e94f43440ff1182c3f69f0dcf85c8920282c5d03e62ffffffd726000000003b9997746af9e6735ebd87ed2e0c984c4048e5aeae6fbd14660eb3ed0cdec0d004fd0134931146e4d34a0947fb76a5c9c627adc62af52375300018b23a974230578d1fd8e298183d19c0d9eb9cd2119c9a062ffbbc4ad9ed635a569a87986d8131acb4a198aaf6644cfe9255bd28d4131948f818a71f6149373267b847a59c2c4de0edeb0a2178e6cb8069c230e36b4541c5f67eb655f5ad3d171105bfffffea930000000001ff83d905c00a7b38eac1cbc07139ff86cbe9b810175e99d5a84b0d2bd1bb1452229ee751254f22c83bea1c9c78008b17ce2c9d4385aade3f815e160ca2808864b86bc1db8db0c21cb6a74681aa3c02aeb7566f6600b95acfc91d242282ecbb323ca53234dcd83b37360e4a79ea036de3ea648c7013a946f522be206ef1be34c9c5246a1ecc5cf78528a90eea3ae440a4c2d52b083c426e849b938cfffffff4c980000000226243bbcf2621c778b621793890ecf282d14ed43464a56893c950b6e80ea2e552381df019e588500a4250305beca5ce6aa41f43bd3538a22909b175c3052f106841a6f0a9a2e32f9cac124b7acf2647ec8802a52e4fcd244900e1175d49d4c5fa87085851e5a375cc7c0179e1a61747b909ad8ab86ba0f41f2eb43d95a6c68b8287b0ae7e505f9c9c0e1ff0662feb63078aadc27be015254804218006500002e2c0000000005841e847ae281c76895d851ff85863d53de0a4f626ca1cd6138ad4d5ec6a88993f9ec524930e216848745c5314018e52cadd2b35a8d99386410dda49c4f944faf8a39798374f2a4e2382eba62fca164ca66f71e3203989a57cb32e4b7071a30f0bce97dca3159305afdddc8b4b728e81dbb05c7eec61962be31c99dc82645e4568430429193aea0993f453d80f1c19f92d625983ce1cbd4554e599b797fffd5160000000789e5557949b4de6a10063e852ff8bc29b27b18f403c943cbc184bdbf90c402c02a74327236533a4a81315fbd776de96b46da25c6af374bfe2ec4f4161a145b810c3f9dc7a1919b954986bae10e19be2776524ab5fd14183af2f6f432496e740a8cfb93c39b1c3dfd910cf73fd2957bf3bb7a16b58448c516117a2f9a5f81275e87039fb7ca84fe048fcf61d45c7a30710b4f005fe055b1d3c6454c42800000098b00000005537d3caced8cf132bd8b4d81d61d42f9a7ebb623bff37f36f8238e2f09995d4f42640c2f84e2d830581059a35e5a302d2ef9f1ebe98ff15ca2bcb6611522ae036cedae8027825f6ec0aaff317747fa54cea6129ef6ffbeb130928cc290e0f2ceb492e9d42f9a97eaa8d4206aaae59d7d42e5cc6989c043ac8694b344bde714a0f76fc6315bc19108216597b57fcafec9ac387fbc854e9c94f897685c535ffff5c18000000d5b4cb885e73d08833cc053ade394959bd03b62500697c753273c7ac96b1c731b233fda34c97873954c5adfc1f1b82125ad3ca240d5367bce42a5716a0f61471d7ba3f06683119bbbe39186faf4dc03b7e30a946539f48c679e5deadd20daae95da5ca24f2070682075894a74a29b9c2c4ac8bdf49a95ae70e2c90b175fabf22db183eac10065f6a68b54cfcce8c88958d6d40555906bdba8a944e2cd33fffffaa0c00000003729f96f23664ef9d293e5d0cf228128660dc0746323d824d24a93803e66f19f33b0c3a845f9cacd7d20dd3cb0f4bade8cc563946bda752a84cfca9869d10344c9c95a935c859e6f7aa16322d6156931c7cc2a56566b3901f46f31cb305d798a810568c40b08985c09121bb2e9b79a63e380cef544c5e8bc492004f6fb57ddb4f70647f8a7eec480a553b8616dfa708e9b36144d22599ca88aba2e9ec7fffffd3060000003e9619f27bb61055c728edb71f62408960ef3ccbda3c869123183769f314313e7dbdf570a9232705c8cc8c3b998fc875b71ce12b9efab1cc43d980552beb4a97235f0ebdeeb9db40635fe99cbfcecba1390ebd82c7183a6a55b514296e01fc0e30bbb362751248c502693d59b5d4672cf294cd3313443c3b2c52aa640bfeb100a6350ec06b0d21754b71e8a6762710648819c829fd47c7e735422bd1605fffffeb7b0000034c92b166f470f78fb03836820ad97d1babef18c2de9bf7a5d919a464d43214620078086b49d9dfdeeeaa8468720805fd32106da6bd0d4f20b47b2a46ae0c6193ddd37d0f4944005736e5f620b3c908661d33d0236ef12f37388c5ced402426e9e88ac4a85e6f156380d947ccb724b600da60f0ff8ef988fd10af3a856bee0dac914b4221f3174b642bdc1e671ea768bec9209e6ffdbfa0e3205bb9366deffffff53d8000016854ab7c4f85ce47e7e55cdda40c0f623beb96ce7f6cb4f37c4d2430481f8b793780f0fd1578f6e340757238ed9c80c30c8b67062e1611708d7c56a5cfb2c924b9c57d7eaf4f5b8703a4511b86bb11424857807f2f2c870374665374004f7eef03677bd59b443f4fb762cd36ff2790b179d058cc7228f2ee7e77116940f50e9b454dfdeb8a017875b81c259ca09fd6f706e10292f5edd42c094880919dd00000025ec0000008f050f298f112013f34f7750cba47052cf8ca804f923a012080febf7f70112c06f18271cdd7a8a8c74cecff5b7b811e6643696775882acf296df5cd20e898247cfcdc26674bec508529240f2ac51c94bbeacfa048da049aed0ab09708fd5aa9f4e92d2f81c0fc8cae23d6525ce2f9625620f5ae8ba82069570acbea4c440313c7890dd4d10c45fedc0d3365c585513d0e49c36f1abade0956ee3d93974ffffffd6e600002c72af09885127056c17222c687d22d8e422976c24e54f3c3f8f0a373333702baf7ee70b79cd6f760068b9263fe4032777654439afc9da05d5e7d30a4978a8a2a7a9c70159f3d56ab9699d8806830d1d3a57c4e20bb73ba2fd770100829a9fd3bc4016b47756f3999a372668b0f1a09be06057ee86790c26c03e782f17828f0b05b66175c88569e53c763ccb7fb1a63fee3ff55735f75f6522bfe8c2f7a8ffffffea730000207602353c01322e739d64f6b49861ec35fde042c312aac1a385564233009d996739a2fe6aed37e63559ad51ea8b89640ac31c0a6345a6d8c28a7813339e7dfa210fccaa69fe70aa4bb468d94215831f5abba0a5425c3ffb6b10d220c9680bb56078f64e5f22384736765ab5061e41fb77ee48ad6b0cf0cf3bdc55312112ae137d09e977e0938814477bf4250f8a45be57530d6d8e1ed212e815c7cb7bad00000004b98000001fd92aec31c0f6e5080cdf523fa295bcf0e8d86cb62100f4a8508f34327d115e9a685e27029e6ecac64b24c39b1a77d27f517bff32519fc313fa15f16a09860157cce3d282603c457f0e65e3e4d5d95cf05460f9176d0628a965070dc074ebc33bdb2f0b16c62ce00f258be5ceaa16d1d0e50ce955e83ccd2890c5cef6b6ccbb74bf4207ac3f8b3dfc8061bf54b8e3fe62430952f7b865b2e765afda87e8000002dac000113378eb8055464151372c37d6e67422589c1c0eb12731a3246d8e3b1d6cab060f5778bdd475917cd2d255911ad4ed146a249655b4a46ba085db3d6c335935ea396339eb75f274a1637e0b02e19c537de67188104e814be42d63036baa7a1d0d2889106a04a73438fc33929173c2248f795449c2b2aea2f942206ccf4da7364107440eb51cf052b6db55322d56a4389421414a9faa3593933dd072f84bbbe7fffffd4d60001066f569dbd40bd7499af19cf5df99a568c3ed0ad56093823b8516234f329b19c54ab41d6e4463ea1ec3aed5b4667ba559838ca2f59b1562b90f8a4bd726148c0078f402c732c5a64e0af862d40d85353c60bda310e833a01f2deb7995d372bfa5c6b7807be8f63c39421fbb0ec9f4a42da54e2532c5495ec78f1862f823fe8f4a622f770cc809f925eb83de7e25fa822481bc745fbcf2bc7497cd38d1060000000096b000000b14a03adb09e1e0e24bdc95b3949f648196ae5fde40773aec64160b6bff83b93fa24adbf3f3d24932101401ffae7b93da9327108150129c1d1053babec5e6a3e4e78431c42a666f5949257f67279a8fdf034fb64435606a5184a85f6d97287bc7e3ffb182f1bb47ccd1cbf253db0557b401026a3d1de807f9dfe4288966ab8c4e0162336c9d3f990dd7a15d243324250b2c29a29fd346a1b5ed8096719c0000005b18000396355202926f3a3c39516bdc66b372f010723c08ddc516f3a8e1595b00669e810dbf16e81d1d1e7ed06e71e7ce3efa48d3cbebb4146c6b67d63d69ca09e6d786f881c4cca2223f1e81db3eb80de29d3f529c37175cbb6972610987334bf595797d00c7078bb12a3e12f63fbc46ef1e3156745ce5e02d0d8d67cdc264850feffd60db804ae6f7506bf9065ade49a4e50daa91d6399ae41a99bd8ad9ddd89fffffffa98c00041658ca758c4f040c6400a760e3c702a27fda0391d66b68f80c27efc7a936df00b4cd2af6da26cef0e08a976f060b7d42aa46227ca1070006861e5cb02a14a855a2b42e68a179b5332931ff27a6ededd83273be9dc5d7f2151d70be09287552362c19e37d95d564aa750767fd3a6a5da595c4d2a3d46390514c0e93b620105f3815a747d544b8beb0a6431e92a055091960c8a92f397e31284f4a3ae69e5000000012c60000011dd6f9d4eed428ddafeed3f0e1fa34a248a994524eaf5c040e4830a3569de7525a7bfdb36ad8125280f99db15e084f78d298389874cc5cfc319a0d99ab00020b91f982f441046e573a069ea91afedbc0d3ade6ec2d4da3c3b7d69501ce6d29e3942e5555be7d2e7841719e4e27e71770f4d976d1b6a73bf236b5b04e866013f1acb021c97fc3b0ea2e1460d9e7cc2435189549cc2d8cfddd2e330982a00000000b5b00006a67fa3bc570f2ea252f1a5a822f18695c410d0588b32c65382772dcb4b1532b9a012b39659f1f6e704d270651f174cab80f5f13bc96b0030447929c5efb76121f1f6aeda3aa9e86da95d7ac3658cf20012cfa17ce19e7900bd941299acc6f7c09d2678b2a224a3d4840fc7b5d4ae86a472a3dad2d5743e56fa915960c430ae43b97ea2e7d5b92386aa323b94e7913a44d51d48825106bc8512d16a2554bfffffff52d80008b57f746674c90ba8285fa180a43b0ed05e109ce178a641f4deb74373bd58975e0a84f51d260214bac05913c4d6fdde9707b19a0f83880a519b834c9b4f8260b2a3b19c1fea9b1fd46b159516c102ce6a3b5c300e6d0e60991784930dd85f7349f5e1ef5ec7b758daa51b3e59e73ec57f1c04cc1bc3995b4056a268fd4b446208974b50415e5ecccf4124b606eba468de01d622724e28cc78804cc70d7d20000000256c0000009da7b233a33ee85c3a244ce0a4a68c312353473bee24fa2255fb5c6b254bca7061c4ae20ba2d8e799d3085bf088636420806b2b50cac1b8ddc202d05f20f4ea436b775f30f252912004b56ffe7ea66dc097b019e329b39d3679c992764d5622e611a8fa9dad7c32b09006ef3d6d74036b2edf037f37dd2fc255ef4125f4ca52207035de3131c852ac05f16283fde86b33fefebe309587e13a090a51bc000000016a60000674a80ecad1158afa9cebeb051ae8228d05b87f08c5cbc29eb9eea5fabfde3655b2935ce0698b71b07a5cd66e0aa3def90336a1e83dcec8085b4e9b7a1e4486d94e50070ac2bba7acbc41ee3974e94ee66f31861e99415b6dd3f4d52d9c62510ecbcf8a2b5ac24844be8d0bf30a922eb03cfa5efca935319598bad87347e8a517aeb0dbd99ca96a2f19005dd80a4193ab9434a1f3b570e696799b4f3378fffffffea530000983afc372eb769757f84ee417d5e4dd18acac0858a9ea301acbded8b5507bd3bd7bd92c17d827dac30f890842f70af9d7fa3a3a80f5dca5cdd0498942d4e0750b417be419751529db31c62f8b65d6d99b03d6381a7dab12a51f5bb94366a88efd29de8cd35a917399fa2acd61259c4132a7e445c796e5a4fbf7d487dd0a8039a3a92c124d2f6f75ff0ead3fd9313bb24eb439acc0ac4da65a03efb3f1bf800000004a98000051ed1ed2920dc440ffb80a91f7343afc840fdf9890d3dd9015fa9ac764508c2489be1afeb124753619e7410e42f8d26e237dc2157eb375c177e5a343e4a14dbe58a8d2dc3b54541273ffabdd7b2895dd63d05914735a6974bf2501b7878a76e0760865b488528cfe7141aa5a4bce4ac60bd0b0ce01dce93e1d9abfc005dd4152200cdcf0a85b489e1ef81337edffd2d0b28bda0a0796c2a76f7e8b983fffffffffa92c0000862928f44e86629dd35e9805cf2a512ab6bf592f50c12eee4d083164a25fe7d42c9023b31ca64509c935893c7288a9448446ab648db438a4fa1e2443e8ba619b831c97cd41cb890f1443850285484622a2d922878d1db544de679d826776f47998e8490e129d52897236491d349b19c8a51f1aa61958867ded4087894bab4a455f2445d61dbf7c09c428fda01d3b47b426fb45314c6caf680548adcfc000000000129600000000033bdbc4f21594b1f64f06a047dbaf48b5d0741bed70f6d70ed8505f9c7ddd6ed7618fcb8ba535456128797e48b36d44063f62de7bfdf4a68cc336c9a917f40ad955b61bdbeeeb1fcaf5ac42a17c5ebfe3c740f9054228beae67e07d8cacd9c90ac98d49b3c45bad64318796efd5888b8381f8f47401c7548ab713f7f5ed7ef33eedb31850b04e2fe63df4009b02ca729d3053d7ad913b47f70c270fffffffeb92c00000000648696497dfac1c16189d0d2769b6a3d867e1cff8dbb3492489b9869b93a72e2f9601004b5c8bfdff43ccc7e20dfa138db468691aba0af2f00d7578f289e0a2067e091cbfa6489c7ba98abd49dba6ee82a20ba38df67146cead0499fd1b46d53b1a216a0b982af999c6472aed33c4c211925ba2b1282b92d10284797606fa31248a0dbc09d6ee54df578ad185b3c0246b40944b4ea56d869ec21efffffffff54960000000005ce3c15bf88d8eb77b0c3e84d74f44f886e6b6ad9f0bbce70ff420702095b1b5001b19a19eb1370dca081b195bda7f4932d6ff54aa203190dc8722423b5aa7c4b094b832fcaf2691b1dda81f23ab6326ff6107a7c3bf8fcfab3494598994af6dad421764773bf76e8a8b8a8e3f61d707f5909e8634a6b579f78a1fd4f6aadd5207d1889d9468b005747ccfc48d422e1666798d74b176974a144c9ffffffffa64b000000007eb342148e80f085a05bccc923d318d33890f4a9ac1c919cc58d0e7e21d96ac688eb0a574c5b0c47a77c33d0aac9a1e2f3240eb7faf22b5c67bf890ed4c4babc0e62bbf49c04ede106a96012a8278bced3106d322c69eae2ee35cc9e21c0282406cb29744af4bae1729d97c24b8518191f0db86ad1efa3bb8704ee7ae8e6da6f94adc8d32fa6367f48974f6d3fc0cd630542984a6afab957a644694100000017158000000019aa3b92bb9c2a47064905801b93c63a1d58b79b558b01735b8648f28311625a610c9e729f718498959727f0d9df957f38b94c6c5173e6576c74c4b062ec6394d95aa1252c1b230ae41abfde3d7c5011d04ff1fd427115a5001da0b3e9c34f423c37569f0055871b900699f0391fe16133378787feb60fda1254a9b82b7dee84aacd2aad5e822f1d61cf408b82404bf36db92bd60dda16c08b9dbf558000000a8ac0000001ecc25ed840f2225e78e63d8dbe7be0f25dae7666e3e552ca74d0d63ca5cbc238f0a1e2632b3ff64166d8a4542f463ef79e96e5c4694dedc7ec6764eb0f81ed95dc4887f31d19f40bb4874fc6531ba1b4d229dc20b18c4417cd1d48034f1333f3840ff618bae2749127042c6742480c6424712fed0be4cb245878cb6d2a34a28775cdf1b68e98f14c4b951028f04780ec01d7ea7c5b031c0f5984d38000000004c5600000008d684619eaf17976af4fa10a3a86918252786d0a56da1acb3c732ca0b41f06871e982e694da669b2bf5d7292bc8cc7dd4fe2b82b626ff1b2e0a7ba6bb4f3bf556ef357db6f53ecf58a50dfb4de96e9babf089baa18590312c91f03a8055d89eb8c35b6da711f2df08e5a8463834722c051f15d5ca275b3211b6642c86aebf01d33b3c3474764cbea8db50c12b3386934dacfb2d60d6f9a16be014f0eb7fffffae0b0000000750dab4be77efe163856a967231d270fc992f82130a6357f57901dc1cb945b15591034af49bd15dd0c7b3cce4266b700de58bb5f93f0e4e8f3c0dc9d3ec6bcf1ff5a0242b825701f647c91033b3aacd748fff92ea9fad81884d5eaf50b0c9a6c50ff6c8d1faf834b6752897cc08f94122197643db7aac3b66abb1ad91187a5c6572ad72b8d021a54d19386f053618e98a112055140c066d99d52980afa00000150580000016ff588a1b5891e73d79d57f4add4438ee2b43028efe1b52db7e8a2ce667a4fdc28c19b430d54363ebc5520d8871a5a62d24dc0c9234a254140fc7c131073ac7c3741e8d256c7dce9cccac8d8efe632f5791ada370fbc9ed8e073828a0ecc74bbbf4a1a41102050600c04eede3ec8f6da84681e4a6b23cd14a623569e7ab410c83a486d65156094e94d6348641079afe15977f9d4aff0c4802041d990e8fffffe982c000000611295f2df2df827709ecc2e6b5caf06992f98acd158de1c74ec05af7f17d336a29723543d09d6b5fccbe490a60dab892312a870b0ab4615187335bdff2944ecedd5cea1966bee4dc4ae7076dfb69e96af36e050889780a180f02b1fbd9ead811416172a2737ac19c2ce1de5575554ff62f9739b91ad58d88e0b8e109b7c3173ee55a75b8bf937bcf87d72ff2913355e4570085cd36158de7b5660d4c3ffffff5bd60000053cec73c855d2e3007d30f7d9052a27e36f136170862757de60d8559399abc9024f3921962fd3387ce869f24cf84bfce709ed56efc4c8ac9e3d2b9ebf1990d8240a3529ae1cd1022a8f6969d2494447d7e7864404fadf8cee2c905cf6b61858bcaf70f9d44654b4365e39265d14e89fb709b7b7bc3574971b54ca775829d876c80e069c648e61529d5275749eb9ffc1a95d38b59b1f80793ac061eadc8bbfffffa9eb000003ced583952eb4fdac77189620ca29b6a9235a62718c88a22f32a9a2e4af5172b9d57ac437de638219bb8f245f8c16816bde0c94ebe5337f451db29e52d0644b45030d7e0683fd51b8267cd65760a75b263ad98abdc6acee5fdd3a1b09464a1cd9db4348517a7ba06e0ee569484af80f1af6b2333fca8fce0b11477db8a83bdc1453c660343b15f5452dc4f79fff491178dc35d0cd57f316f65a97e04ac2e0000012f5800000057f92fdd7b582c37bffc6987f2b5a87b96a3fa1046243b4e9830c4854ee7e901a1afc673cff35d68516617cf44068ce94fd93632d009205a6d99f60c5c22599401110a80493966b7295e6acda088ceab68e393e1fed8513fe2a8d1782fe094ec65adfae36a23e9c0e00ffe102e0ffea74f082c5889d16c40d1b2e009c111c0be67597456bef890b443429ba6d6970208cda55b72adc0fd9ae786fdc1a2000000b72c0000526eab45e5f39fccf3ea0bcd01ec744011fe591e3fe01140e394130e60d2624a2f7261fbff39d0dd663130e717e7416adae99144b1d45c4b4e532f6d7629134a1b249d2d4455dfd438bc38cd9f2e15529546b29e8e4350f03c291a74b7c17113fd11d9e7b4446b0cfecb09a07921f85fae0deb09f0a3105d1ccea0af0e30607517319d7b633d5f66bedac87443cee3a27abdda5a06c195177ec2dffdf3fdffffff53960000950e7f372bee475e01ea59c7c0670af248e45f4913c6d013ee22f571ad89394dc172f6140691c1ea647cbbb35aefeb64d3a46f1b33fcdf64a83bfe19887169d49ac41a2af735271b47f514c96e1aa890e45aa70760a5fc93e1341d5a6bb96c72ac25dc4bfa4267a7b4eac2b70bf64d97830a96c272a8214d4deafd4cb852da93ebe5513980bd624cae236f29d46a6fed96e924ae3b5e7a2199fffe4b106000000025cb000000c89792d5ec7196975a94a7b3c6f9132ab69955eacb263a384d3fb51f9c4b3b8b84edfa57102a0d5860463e5d4b208e0a3ae87f36143ec330b31cd8b6f1aa837bb8abf4a2ecc868c8acd9ea6367c25c31215fba814881ae295e20d604d52eb20c3de448fa1e4cd6a69bfb8e17d9cb3c651beed81bb826a23b8f99f606459e8996175f2e00c1c09e87ff9ee7ef137dbe3da6f53fe21f8f520d2fd6bf308e80000016d5800020eec541cf00ac57eb7b96b5257311bcdb4f693689cefe9e56606e98b0e4bf672365aa560e914fcf704281721a3b4403c7fb4633ff58bc70589347d1099f918e88e347714d8de0a73503c673d5bbd520892c24812f7eeab8f10a053d6176d177b292c6171505b48950301b2cd9d462c2b6cc779cb9d2c4af9756b6665700261fdab405d4db67cf0e9718ef462972e43c48ffa1b10f9b96cd655983dd3edfffffffea6ac0005b0a0ccca3d249a7414583141ede9351183c570c9e5874e87c881bce378bb0a925564c8eb096490fc785202110926ed06bfb3f8c219115cf53da71080cb35ec7cced42e482908504cb2e1bd038136b0baf614dd4a3dbf443433f67d96a84b41ee8085c57d7024f1401da4e2b911d3d205624a02e89a0cc49e28ee12188392ab64f049fa053d264475ebffd4788a8358a7f579a5c2fa1fa6efa1d8c87f32000000004b56000002e01779562776e36e5ad99cae8f0afae93e50b9e426686845c33184dc130690064f9295c7aca30884ac59ad0fc6c371d983b7f653b1c504ca3b39a0445c9e476c214873b86223fd10ee9bc724a611ca89ab4641ef56108713c1c68fd367ff6b409cc50b2a1881a491ad6ca3848724736ef56fa2581100aad36276e081f18582a9ab030fd053d49ea593795ed2d23f681838e21fdf2caffe7ed66dcf33000000002d8b00006d233583f8d99703837e03c659b7e06eca4e02ae410c6fa225d8872fd7fc8a75db099c2557916dc2a80a467b137a83716fcddff2083d494502113e64c727753e69685d8337d120995aa5dca457effe46e89a8ba7f0c986e3d5afe6e4f3a8785f4b648f43803f51749e95e8319d6da3d4451fe6dfa6cf6fcbc16e38260d0e1fc2ff2481d7c805b12c6e9855f822c355b6bf6b50627967857b55a72d5741cfffffffd4c5800197413e0d20d785da0db67d8398efb31ae5296c750b41bf793f6d4c51efa1722fcb3ae5c568083cebc9c6efb456f07e4a4ee5af362bde679ef321828e1d004a39ef4aecf7ae1c64275db2e2c4dc07a7debd894e032d6fb26e0e7a5c3e760365125583af27a668ddf25204192aa5758dd30a1a50269bf54ebbf90cc3cc8f75a78467569091ddc4a7ae8cfe3777ffae3342596fe9370028098af4c8331813b80000000962c000004363ff98ee5f1c1b70a682a2b46f62e461d2728a16c7c42c46bd9172dd0f00437f36970dfc33b4ccad004b70517cb768879a344c6c788dfa2bf6bb855bb637d82ff9c84cc5046427db36a165f80ddef08fd28f40c261cb7e041c48e8d0df1147ad553ab474e55aa4ab1919e8e469374ca6090c66d7b06189969002061e7f07e2f9780dbef299bd5222c5fa5ff2d5e962d733610f1432e78e0041d341a000000005ad60000c4c967939ea11597fec9f7ddd8c408f448d1c73fd5c00fd1da2b56e58f62958304252c4f6656b8d22fe6483fbadea6d8e5a1eccd7a901e1fc04d6044c7574cb77f1d9ca1cdc95336a27877c83439b77e26ad79d2e7f72ae09dc2f33286a103338e0a7011af7f2b56d6578175a4f8ce925e91242cf9a51643753effa4cb42cecc734cfcd0742695d8965e3518a199b9cb8027c1ab2dd29cdae87dba19237fffffffa96b0003ab4883e9c1feb4b506b62f74ea37d4712e35e78fa2036e093905db2ff2b07e0208f097693ceb507bdd950a3bbf3e74746c9231dc21e5ae14182c0a77798067a9d59a2563fd9e045811274e92c6f4eab43ac5d697f0ac30aaf049f89a1564dd18f8f0c85808cfd0c31049955669d611b8caf3474b30f095ebe988ca7a923cc333c349ed7e2a46abd17515686b56859b811171183b126d8a339f78a5ba534000000012b580000023e43b204c6324d15d510d4689c57fbcfe69297c851a13959d917aca602e68012d27dcd26d1ba9d94e8fc919ff67067dbd1a1e789b8c7862f908b721935a1aab14c7f7f4346a2a508c7f1f53e3e904654b57c7e45cfcb24e13d8c5392456c4dbf2ccba8564e53ec9d2d0f8c3ec45fa0554b8b95728c7f802b42e79c28b016258cf76b5fdf2b608d516fa96b46a56c5e815ab93bffcd20a8db3b289f0000000000b52c0000b6d10a38a77a659241eb2678593d051723aaeff9c1672fb9d23135e8e78959fe77588e61d3d3d376c26db236ca71846fea5dcd516e5c4c8b9866907a81dec71333a1a9e5ff6124331c760f031c0191e7b7b55df1a0574049d3efe94599dfd27d2a4cd418d41c54d8f85451ab89c0b3fc9404e6ecc07585221b21633ae1f5e77bd039fb3b16b56528e42416fe7f4bb87bc59ca7857bffae236d110d96bfffffffff529600043ee7e8e444b69c65a5b99f075c6ba56e88b3d4108b52295528155983832c0c54253f96e3c7b674f587c6072914d29eb3ad4fb8c0c132e5d754c0895d34c0b72fff50901b0c500d888be9059c546d5fd7bcf7638da6c201410c2b30a6fd4313abe5e064a97352c6219c92c551d33c898016240556ae961a94d92ff4579590f21db80f8d315ac9a045819777a3402da3909d0dbbec9cf9cbba4f24beffe000000000254b0000088b6e063716b2df10116a091ef687de9313b6a6eaaf110a4aadb81044e23865b3cbce35db7f51a150386e33e10438a1738d723d49e791825c90300658d7df273c57d94c790f8b887f7bb5a5a1284f8b6b64c704f7fc3922c1d57b71943a2c2aa568abf4bdf5280fcb4b525cbd3a3ba46f4b4fd26c6c965479eeb38a95ba6af6c85b8f9a8452f2acb8465bda463e2196a410c82940afa958ded7a642efffffffffd49580003e84377332f42c4ab94887fb7185cbe3c583617da2579c4ab06ae19db72606ccbfdca5715aab2c4724da494dcbb9c8131cda94072b0a629eeb9cb7c8252d7fc4e118b8dd37df33cd6458cf86a99be9b0b64d0aeef0875c9ea742e691e0ea982d3a2dcd6e8e045b640481d8f46d1a9a57435b0ad611aacf6ac0ffb9f143c872374973d6babddfd5542a5ddcba1e6f606499f1d0d60e9ddfa6556ecb152800000000094ac000000000d872aaadd76130b0ac6ad3a3941ef3e6e1a1b1ce8563e27e6158295cb734c25f248eebd4453e05f092870094c2b6e8a6c00f636f52fb034a6dd74d177250e974b43c466c37583e30e94ffd2c135948b7e31b3ce17d596df55e5b651e519dde30263662d1d7207ca9a915ea86246f1dbeba0178b6285f44ad4dae45f5a8d775cf0d30f3bb2fb626f5374a3c417287726ad9da9f16af431f82ec9af600000005c540000000044451741783f0b4484551a2cea44aa6a83cd2ff7be93c04741b49312c2e564712a8538e92412eea297421b3ce710d679911f53a1f9849ef1d1f3edee78b3f542e21448697b6b3e6cf59a1031b1ea774e6eb54a04f5e5758095f87223f6af4041c51b75b09b3a275fe8205f09a4c275eb795375131e4d6ced50aa3705b3efc8c42156aa07091401ad77f8e9a2b0773079c30a388c662fb6a85bb5554fffffffaa2a000000019cd8743ac42011b955947b249c36eee2708bd05a64c6f4780384c4192394263c56f1a082fa3f3b2fdf24f356fc68d25295911637eeaa18cb11a9142d667b772000dfc681167466bc0b5b1ad9a712e2a4201e075a573a6cd034cbc0eaed227f773fda78bf25888daf4d1b30480c4290dc01dc68a8ee9947ce45fefdcc1b1700c7d88e4a91bf93c45b1cfc7692055d58dbd078a283a759754c7bd9d0000000001315000000001cbf3aab169ae87776e6301bb9ac1c64a9f7799d6db74414c8edb57e505501d0a2dafb5231323cc9f375ee13c1dc4ae625820b34c905566fe296983d1d2ebf017ff0015a5f59b8427efc9f9fda91dba86c299e15f2a5e09a9688236e06d6f7826513391fde92508e8874e925d0d6c1f354b43208315ca71f0451254aa06c9da57fc0805edc56312c9157dc00b135fd3230ef09210346ea2f636c94abffffffeb82800000010bd5363cb25d5079455b20a0e2612b2fde8fce94d6865545db6c82de96ee49a4a86c231e7a689357fc67b2985525a791f5b62c44c01483674b1cbb034f42f47c7c1a106e64eec17c6edb9165ba96fe8a3d2a5a1e2b22b455b76568583f273f02ded5f93d57c46b205612303a875c6f6e928ec294cd9d208b8738f440ad15b003406134ca5a514c06354ba8701a364b37ad7a877ea739d57f0bc3e4c4000000054140000001617863218d84540d2b41b2ad8a5aaab5da9ab7177a09c82150cf9cacfbe5f9ca2ebcd7fe34068d1f245c6ddf7abf980ea444401544576d4437c2d3a0eb5bf6b77551bc4b241b5a121a37b53c5ffdb7e106071d0aa94705de79c2f4a0f41a0ff92e3ef66ed89cad64864188db18ae74b717df579e097f08e5d43586f1e57da0e7aefd8b62f12b5b4a1b57cdc915d83dfd98f36ea25013e999dea52007fffffffa60a00000001be6c80068c38746c639c5481617fd70c315d7eb9f31e0324a8c5d54f39dcd0e43b66c665cecfec402e367132d1993fd7ec1fbd159b25b6c9828c0f005bc6e180b3bc513f32260044e134fa2ae7e825fb44682d91128872ca129c808e88559a434ed02bd0cbb3011decbd33b4ab252d595fa308f7b3447da57037704aac3c62fb0b34f6b21267b059c2091c46fc375bfc6152e81ec97a70fe07ff9b6000000016f5000000138d9dd7df2781da0ee5c1bba4a20960c763003c3b838bf798c9a5f5fa0b2a8dd90272c8b6adf691e56711079a81e4614d0244e641ef8bf1228cdb6e02e4ff9d7dad0f13665e7df522b3ce01190b66bec7ae81861fcf65c4677067d6b27505595e8e3f4cf254044a8510436d4eeda097ffe2f70a169cd1314ca6249392c85b59ee46140a88aecf63fe77eee04be791bfbaf262e503c0960550e050a19fffffffea7a8000000405b78a6a72c1da8662efb5599f214638854fd2423489163af5ce19eb69030c4996c29e7e3b714ff851f67c89d7c147a5190cf09ea404380ed3060e49b33ceba874f04312d02d147df84d32001c7dbf9d07891de54ddbbe35fa3bee9565fa3cc2e85548c15693ffb64e44615aac974053d1cda49916b6f823a70191ab3b882672467f854a55d037bf5b7565c787d75406f7ae63aad53f24da1708dbac00000004bd400000027e5a2d5eb233a2990c7f0e2b6dd74951eb6fdf64136594fab91701fc7050993e98d181830835eb84802426b6ba417023c86d624151ba4ab481f1f85c2624a0832f8dc3b127393f6a4016e7a8fd10517652c9548d04aebf4aa5478b386ab4964800b26570dd74cfa85daba2a99d73b4b97e9257013910f78b1c18f85380f37071a3e75ed10db634e5320fefb504c57671207fc32fe6e2f5ef1fcd038200000002dca00000058fab2fd2672f2b2027e15575a1ce60c4dd9bcf1ecb7b222fa5ae7204796a4d688d3108d073e66edcf5384e72f483fbdb7b77990f1d7bd7913a919018cadb88908ab932d7f64a9877cb142070f470af1f90bd667cad8ff42707285788d6c02e6525db4a993d017dc0adb6c626586786f1f81834d27976fd2c399645f1371b992a08a7a57d42ee652c84178140ae519cbaa9b8984ad25417b1724edd43fffffffd4e500000a019d82f4c2b8d3daa22daf7abca727c31c73f2ba6cdd8a8c7cd37d1cb0772acbf1b88078b1e5a51767bab0b2ac0aeb6f3e0cafc8bfb8fb09a5dac08802f0751f3313f298b0a9b7bb5da68b99b9f6bf546ce5464ffb897ae30ce32fb14c1771c2fb801ac8cc74d01263ac23d0a490d9a497919de3b0ee1fd8b04813bf65a2bcd3049d6e8b4bdf2212668025399d72029968c79a60b76cc2b9a1be3df8a000000009728000000f314c6ae3b61a62e69a1f8ae34d8c2e9ca65172f6ecdacdcee5282739fbfc049d98e81d8e3c327abac8e9d2710ac6a4744b1482b85b0e632165b4b13d4e1de2e9069b116882799d7ee0554d2ffbac52a838d16df3c45eefd0f77a40f8ca8cb0712ea13faa918fc0089641ce1a5eac9e7b1e4a7109256fda0a0bd3791631df8ce075079b8b81510c06397deab801f1cfeffa905a9f9d3e1e388b80745000000005b540000079f6defb43ac051d21cdf0ef953374d3310e87e9d267952009b6fce309f4912a06b898d337f120aa19664d4caa7f2f574db116e7fde6f09d30856d09172087132f1982ea3e96721e7dc1eef1f3c024e431c33d7aab3656a3cf95d64e101a6b609c8bd305871528f1b20a5fff6bc1ca5442c36a1d01e4a6cb4d0411fd76992dfc46a6df2172d8c1943d7ddb1913a0eda0a8541387367b02faced31c641e000000029aa0000803633dded6e94abdd73aed9a24f1a86072440035d1f378d6a5f46b10508bfe7cf50430ca06070909bcbee5cb70d19b391182f6281b36c41c809f955a02630f9ec637fa412a014c082358c5d2e2631e4666e3937a09694a9cc7c9dac21a2fc349c68697d8b4c4a32934d1c4b26140899613acd0fd13aefb754c6293129df0e4922e3e68dd8abef13e9071fb24b4318366d8490b085510bedfbf0be82e13000000012d500000029b196809c8ce8b1083653e47278365b695675901811cd90f8204b77ac0a59b0f3bac7cd53968284e739a14ca7c1dbb09edef6d761abfa1246488909943535f84af7dc50b8692f7acbf138748d7a22d1ebef2f2a2f7549fe53bcfaea6718b8dca65c59e90bc072036e6208bcf6e4a76acd34689096a6d9eaa206a1d9e21600e1723a7df2fea0c6611c367cbb5b5fb73a3516ecc50ea29e01e8339982e00000000b62800004171e64096025edaf3061c9b53843fb58333f9eb854723b5d9d2b8b3ba5a29c4194e96277eb6f1007479c5e27b8adf378f10bfe639b0d9e87bbdd3c7bcf1f67f2eb3388e26b469eab65d3baf158dcadf1ab2a9db61184cc293cb329611514ca9fa228ae5fcad4d376f35600288e7f508f69887ace526a560e4d97661cd4bf01e33287b11eb54994e2fb3c21491be704140c1c305c1329b058d75f746ab80000000531400028f4c05c7de882090e7a4c29e23da4f78735963121de7bb1b842f278d1321eb69ee0c3438e16fd427608b5e5a25a6f1db9f5f34af11916ac631a4c8dcd58baf2b8f21fd4dc63c2b097ba8a71e5997898c6ad306965c040e6877337ff0ea093db698b33f53fbc3ddf8fc6e78e4244fce658c9f97856101d6864a360cd761c05a21fe842a9fdf468ae21b680bc801c91e91a96e48efb83de9b47e43c3905dc0000000258a000000361caaab75d84c2c2b1ab4e8e507bcf9b8686c73a158f89f98560a572dcd3097c923baf5114f817c24a1c02530adba29b003d8dbd4bec0d29b75d345dc943a5d2d0f119b0dd60f8c3a53ff4b04d6522df8c6cf385f565b7d5796d9479467778c098d98b475c81f2a6a457aa1891bc76fae805e2d8a17d12b536b917d6a35dd73c34c3ceecbed89bd4dd28f105ca1dc9ab676a7c5abd0c7e0bb26bd800000000016b500000ca44edae16d7b8d636a3258ee0304f05cb0edf6fce008e4f998bd670d2d3425a8e0cf582b17a27bb857c7552d1c0f6f458e12e01bd4ed5e3c340d25ee591896cb206fb1aa5798966b4fc35d6262083427905b1e4940648867f5dcbe126743d362f1f2e72f9586cd4d7f8a416029ada31b14b6b1dc0f4cbace05da55a858c5ac1acb4e34c93c54372eecd59dd153de41eb099aee56444eb84d1af71ff0000000000a5a80006694c1f58ce1e80aec2880b70e551563b33e70302ce8c92af9c7aa35cad90087805cf34a38ff0db93ccd17031718054a48979a9e38888a1e04089bdb05f65a19cc66603e6d7fd9a9c927511fba983972e6677afc1f2262b5c73358b51d765ec9fc3a9805a62e2c1de3e71e7b1f1fb1a8e36909db3f26d1f5e8ce1722e0e14b51e523f357d76c0f1a6d39982dd73c4d444a89b0e6dd07e385130406fef80000000004ad40000001b0e5555baec2616158d5a747283de7cdc343639d0ac7c4fcc2b052b96e6984be491dd7a88a7c0be1250e0129856dd14d801ec6dea5f60694dbae9a2ee4a1d2e968788cd86eb07c61d29ffa5826b2916fc63679c2fab2dbeabcb6ca3ca33bbc604c6cc5a3ae40f953522bd50c48de3b7d7402f16c50be895a9b5c8beb51aeeb9e1a61e7765f6c4dea6e947882e50ee4d5b3b53e2d5e863f05d935ec0000000002d4a0000116f679bdf392dc58952db3fef8536b7427b45b02366deb2ecc8ce1aa999f45ff6ba86026b39a1d87f03bd9feed7e9533d16a11373ad854daeb77f2a4818b410cad3185e8f790517e74cd66a2942375abb380db89d0ad48a78900bee4d33545ab58a7a6d8f41601d1f8f8fb5502cd3d431b944252216e2653d01eaec62e8e275968d7a0ae252c3af6b00da692ffc6c2535bf35e87d92661f881b5438e00000000014a500007da1ccd113442c9ea2e76ea322f02a07492e7f65148bb46822ef86205fa49c7446a73787f08b3d949f20a6e907db624564caa72c9b22bca83656679def0ac8299b0c65028a0aa87e3b5318869ea4f44685162a8e203d98d44f6e23f50d3349106d0ae17826c9f0cb345db5eede233eaf7364e1812109bfd73e449861c8638cb9f514e6fe972a1c24db4d9b6dc3a62276988ef639662a5fac985df41470000000000952800001217eba2886ddc12a1a58de22aa15e1df11468fe1b7c656f601b3564509989ddcbf18d792c862a21465cb83b346cef8c550f3b07696e532e456010cf65cfd604ea9ad9003c7474b9cc4552e3fe6a9668db61b31ec816f8890a8158dcaf2258b01480b2a5c54ed3662955187d3e896b3d15fcfd871a50c79822724ec93603ea1e9584c5ede829bbe0a277eacf14a8770953b52c4d7f9ce58fcac8f360000000000052540000788db8bc4ed55617892759bb1757dce8416279a794073c008207ec7e813f683a4b7f8429c8d001b15497bc2a3ff5e61025dc989c26b6d4f2baecc9236d0c4246852ae189559f8d0af63c8513f08ad45490861ea1141ea6e04553c3dc747d854e598e8c28d39cf595e247644da13265e99f0b6aec6844f469d6f57bd12e0c36926c65ff8886c0e0a39b0aae1fae7d2eee102daa0b9460ed828b393d900000000000252a000000008038e4a21b4707d894318fe5103dc9c0dce544869c9c8fdbe7fa82e60aeefdad71504f6850417dc4783f7a9364b0ce0f19c14d744bedaa839611510b08d4027ef913b4fee2fbd3426386b2b4ecda14fd46091b846218ecfb66572bccd7c7ad76360b2588cdc66396fa6ad183d5b341b318cc4a8e549d9a31978ebd0ccf830e8047757e374b45dc9da25bb8dd71076a250a28b760973ae71a453bfa000000001504800000017b14c15e18f559bf3ba088b8ba1c99cc44a17183127c37f8285db452d52820ca1c7844bfed0910c76d47d34d0b40a45dd0b2c6f605f14877d3402783e8ab252616c5c92f536fdc401cc74688fbb393a733d78a74794f61c3825156d2a0cfe9e0b7b13f06d4f28da1f3afd7ec12b63b1972be318d2f4cca002ca9577e8496f786b2095d13197e775bf1e59562b6de5f46d9423c14da4c39ea37b5390000000009824000000220f1cbb0f3ede15875d2a38d85069973aace633c1999636699e8ac51ae77b6212195517b55165682ff0dc8f26bef6bc02d75892e42b214af3dc9986ee5850a9ba293c13b44ae41da26fc7780ee9ed93469a6b4f2a0e9ef2c72f27a269510a13665af5f856a8b2741a845fa704c39d73929643cdce79dcf52c41ea37671ecfda12fb3586affe8e99df205d1ad205f831d6b2d0b5a82ba562fa63ee67ffffffff53d200000064b1835cfea12bd6cbd6a451116f98da423ae226d0e8feddeab8e3e6009ea8b5af8ff242faf66874f907142076fd2ba8eb6f7cd95994173fd41d0a7f09cd75de1e0c89709229b68107a4eebc62dbb33869c540c6f03915f7ee9d9b0ff2b73a1fb0cb14bdd0906d9f04bab55ab4f867b2c27a8529809065a80bdcfb3d9b3819bfc74a7cb912c597b46c40fbae3893114ed1b597f589fc3f6236cc2323ffffffffa5e9000000421d55e39610a00bac698e321c5fdc0771e6375568c0ba2d639d2b7e9da33acd6e6d68f1c961c4d94e00bb33ffeb2a3fc947abeff7268bebd960edc9b08d5149786e29536d09d8ee3b5174254a2072d2981cb2304294da31a0c4f2959f42f570f3ddbf5a8a1a4b59d91f1407fa306de058c9567163a143819225997a9aff937a24d8951482d005c147b74b522e47d2bb193cfe8dcdfa5f298bb2ece80000000014e4800000c376b3b484de82469abec67f3ff6bf4d53633e8795880cdbf4d050fab5e8b0e836ae0372f638aca6d45908f3b9cd54c05f9c2e96db10695dc8ed146003f83f27a3bdfbbc6705ad910ed6c05ea1c8982236bb23640e8cee68cf31f0c49aeb3497deb7647f85cd110781a6ab55b9a5f6791f2a118ccc6398281707511d3c5dd7a173ccd3fdd925358b68ba6106e64aa920880626fac08f4ddcc4b97164000000000972400000bd13e5250b393e11de8715b047731d01e5bc148c7ff0de22c693e806391f6b134297ed18525892f537519b4058fab7db447a8bb6fdf6f6f109ca8901c584a1ae3c4a8f65dbb6580665c32085cb4395f37ac66e13b6a7c174b7698b169030f249d0b16fd93b700bdb224483f3e79fd56199113ff0e1c666e020fcfbc663ffc1e2295fc19e897f84d272ea411a8a2c6f059e7b0a68ef015bc93d17f1270000000005352000022eff1b2441cdcbd77e6d399c66712ccab73410e2c7c22c886f862d682552ac5a08fb59610408de3e13a56a161c17d260573fa063c9c34c5cb2031a4503985f47aa94a82b498973488a6fda82ff294e3b0ef256aac0e28ea9ccaaf18798229760dedfde709303abda50d7cce69d97b82606b37611b13fbbdf41dbb68510849e011f88cebfaa17fd0215340bc910a8e97ef95f2b98bfe76766e125bb8d80000000025a9000008fffe4c40da2454fba6da919bfbd641418137a752ce1d38f7705d601594765e448c1b12da6218cbe250b4a2887948f69f56c967c1b4568fec7087283e46a18cd98b9a1c43fe9cfc10ec5c5b22ffeea9270273a672c2afe24556ee5b08c54bf4e41b184a723184cd80e3af64b8e7ed048a2596dbad806feaab1b4cd4fe30baec91040733f1908f54307d6021cb06fd3b498e8b9f0f9d6a68a00c0db4300000000014c480001a9b9cf292d078a4a4376c98b75031eb8e7134efab34280db31553c03066290d2faf911358ab3ae57f73a29cd062318975be0c6714bac78e291be8c60a3cc343846931f70a6341fda0051cbb6d6ac2c5246b88ffdce3ca64b10da59018b997f27de4b8e482c26660f612bfafd9f03a75f145c98a60e9ebcdb32282dc295e78afbc4f18406f321870bc22955445c5ebc0010fde2796b289b0a899005838000000000962400003165eb14f3c23d65d017980f9f61cdd9ed19d3865c15d0ec183ee2addff6527af1c790978feb3b13d0d3749908aa9d62914c1876edc06fd0f1b06bd8e046ad762ab5379ab23244437397c498f3bf8456131b4239e04ada4c5a4d553fcaa14d33aa920b55d4468e1e0a3966f76a342f2f9f6db439155937875b035d950f71dd762b87a3c00d5fca1e3aac96184fab7b448509efa5964311487eec3b30400000000052d20000920adefee05d85b34c58b8ac2ab344c051f0b25b1eff1b0ffa8d1998695e95a1dd37d57c70b19e16d479cbc78e75c752a486dfe6880a148b29c297393182ef2fcc85f2a1db84f83a3316458c85f80ec24a58e9b71f3c3509f2149612e534197a32c4a8e801c9f1d084819e8f52b57484add485d70458f5525134bd551dd4a91c4456db7b7bb258bbcc1112ad27b36b74ab73246588999dcfdbb63115a0000000002569000008038e4a21b4707d894318fe5103dc9c0dce544869c9c8fdbe7fa82e60aeefdad71504f6850417dc4783f7a9364b0ce0f19c14d744bedaa839611510b08d4027ef913b4fee2fbd3426386b2b4ecda14fd46091b846218ecfb66572bccd7c7ad76360b2588cdc66396fa6ad183d5b341b318cc4a8e549d9a31978ebd0ccf830e8047757e374b45dc9da25bb8dd71076a250a28b760973ae71a453bfa0000000000014a4800017b14c15e18f559bf3ba088b8ba1c99cc44a17183127c37f8285db452d52820ca1c7844bfed0910c76d47d34d0b40a45dd0b2c6f605f14877d3402783e8ab252616c5c92f536fdc401cc74688fbb393a733d78a74794f61c3825156d2a0cfe9e0b7b13f06d4f28da1f3afd7ec12b63b1972be318d2f4cca002ca9577e8496f786b2095d13197e775bf1e59562b6de5f46d9423c14da4c39ea37b5390000000000009524000008038e4a21b4707d894318fe5103dc9c0dce544869c9c8fdbe7fa82e60aeefdad71504f6850417dc4783f7a9364b0ce0f19c14d744bedaa839611510b08d4027ef913b4fee2fbd3426386b2b4ecda14fd46091b846218ecfb66572bccd7c7ad76360b2588cdc66396fa6ad183d5b341b318cc4a8e549d9a31978ebd0ccf830e8047757e374b45dc9da25bb8dd71076a250a28b760973ae71a453bfa000000000005252000017b14c15e18f559bf3ba088b8ba1c99cc44a17183127c37f8285db452d52820ca1c7844bfed0910c76d47d34d0b40a45dd0b2c6f605f14877d3402783e8ab252616c5c92f536fdc401cc74688fbb393a733d78a74794f61c3825156d2a0cfe9e0b7b13f06d4f28da1f3afd7ec12b63b1972be318d2f4cca002ca9577e8496f786b2095d13197e775bf1e59562b6de5f46d9423c14da4c39ea37b539000000000002529

def lR3_xm64 : List (V × ℤ) := dec 1321 319 0x11bd0d9aa6d9618d6790207333abfc120503739c0e46beafc2e0d6f8b99937bb97a2101ffa87de74d61cdc297ccde6c97325ccd19d3b49e37181d3a4cb5f7741f7f53ce3495b8e156c6e85628403ee838a6150c9c946fde7ea3c877c64287acf5ce7378d13f718568f0a920c21e7bc35ba3625ebdb535b989a23403aa4f0732281a97bc9d674cb72d7fe2460eecf80cf6e08f459e4161e7409a924823c000b9cc00000000008de86cd536cb0c6b3c8103999d5fe090281b9ce07235f57e1706b7c5ccc9bddcbd1080ffd43ef3a6b0e6e14be66f364b992e668ce9da4f1b8c0e9d265afbba0fbfa9e71a4adc70ab63742b14201f741c530a864e4a37ef3f51e43be32143d67ae739bc689fb8c2b4785490610f3de1add1b12f5eda9adcc4d11a01d5278399140d4bde4eb3a65b96bff12307767c067b7047a2cf20b0f3a04d492411e00054e60000000281ab50a9fb4d0ae9d5cf4f771f1d0f6835dc90374ac6101e20a62a1259110cd7f684b7ea2cec7343d3843bde25c28f737d370ed980a9dfef1d63d4cc37614e0acc61b1b9e131ed921f65ef91ef202629e5fce5956293cc1d9d6de6668ec9c7c07c5e93c3d437e23be0f31691810f88ff1d6fd96560e0d8f7b1ee2ba29797fed3c106df35aa9dd3aa24ff1e3932fc6ba2acdea0f3fd58bf4a78f952101080002e530000000140d5a854fda68574eae7a7bb8f8e87b41aee481ba563080f105315092c88866bfb425bf5167639a1e9c21def12e147b9be9b876cc054eff78eb1ea661bb0a7056630d8dcf098f6c90fb2f7c8f7901314f2fe72cab149e60eceb6f3334764e3e03e2f49e1ea1bf11df0798b48c087c47f8eb7ecb2b0706c7bd8f715d14bcbff69e0836f9ad54ee9d5127f8f1c997e35d1566f5079feac5fa53c7ca908084000152980000193b97f8c9037e3f5f8435866fdd18575285a0a996008e25598fabb527f7d1b66e01cef7709b9366d4b192a521bf0836643c5c46f8d49a467fd18f9fd933962581501cfd0fa85c4b73acba9078570a40eeaa62d3904384a7094fad8ca0ea9f769046e23922fbbbf925c6c54453c2b8368ab4df7768779182717288002f9002e9737613048cb162947fccacc2f9490ade8681e3cee9aa541f5ed128d5af3abfdd7eb8cc00000c9dcbfc6481bf1fafc21ac337ee8c2ba942d054cb004712acc7d5da93fbe8db3700e77bb84dc9b36a58c95290df841b321e2e237c6a4d233fe8c7cfec99cb12c0a80e7e87d42e25b9d65d483c2b852077553169c821c25384a7d6c650754fbb4823711c917dddfc92e362a229e15c1b455a6fbbb43bc8c138b9440017c80174b9bb09824658b14a3fe656617ca4856f4340f1e774d52a0faf68946ad79d5feebf54660000001bab4a9b702206d1b189bc3514d686b5dc050dd551afbbd1f15afaaca689e81935f13f14b86fc21f3acc56e24e426b094311c9efeb1c344c15dd376622d49d33f646e8a2868d1a018a9c9e67b72c0f238e1551c472f66e3b1abc438c5d29838788c5a75999fe4bf3778802e718ad068043717bb8657eb7f0f948119f40eb127c4bc4542742fce610fb66276e807e5bc2bbe346e5f4b1787b7a289b84cb1dffffae130000000dd5a54db8110368d8c4de1a8a6b435aee0286eaa8d7dde8f8ad7d565344f40c9af89f8a5c37e10f9d662b7127213584a188e4f7f58e1a260aee9bb3116a4e99fb23745143468d00c54e4f33db960791c70aa8e2397b371d8d5e21c62e94c1c3c462d3acccff25f9bbc401738c56834021b8bddc32bf5bf87ca408cfa075893e25e22a13a17e73087db313b7403f2de15df1a372fa58bc3dbd144dc2658effffd50980000000064f475c8bc494d3fe74d967a6faf0da16f1b13b752108b5024ae465f6da2d5f5822551a823329c9963bd656b1b52317ee70f21373efabd1a682d008ecc810778bd56ae6d787e8f421a4b3ab925b8e139ec1f662086cce2222cc1df2b3871fcfa5cdd64e8c145355eb78a34ca6c32b7b488b7a9be807505a4d7957f587a419d9a1da4a8c1b2d5ec30cf2f05b64ff068247597a1718e9815aac9f119d7a64000b7cc00000000327a3ae45e24a69ff3a6cb3d37d786d0b78d89dba90845a81257232fb6d16afac112a8d411994e4cb1deb2b58da918bf7387909b9f7d5e8d34168047664083bc5eab5736bc3f47a10d259d5c92dc709cf60fb310436671111660ef959c38fe7d2e6eb27460a29aaf5bc51a6536195bda445bd4df403a82d26bcabfac3d20cecd0ed25460d96af618679782db27f834123acbd0b8c74c0ad564f88cebd3200053e600000000553cdaf37cd446f0e8fa128d642378a9fe709329a2714c4967aa5daff7a2de2648c7aabb73228aaf99ac37f6b37d98066a7f55d3f030d08b18d9470136d693b6a967269bc93b4d99fa34f2af123b9517226ba54259cbf66c4980fa13e3927ce4f9cddaf81cdd3a50d23066d14c5b8190991ce8e36f72a96d5ebc57af1d4f84789c2e4b020dd37d3f1ed58e41984e9ef10282b13c62c9d85702ca481447ffffadd3000000002a9e6d79be6a2378747d0946b211bc54ff384994d138a624b3d52ed7fbd16f132463d55db9914557ccd61bfb59becc03353faae9f81868458c6ca3809b6b49db54b3934de49da6ccfd1a7957891dca8b9135d2a12ce5fb3624c07d09f1c93e727ce6ed7c0e6e9d2869183368a62dc0c84c8e7471b7b954b6af5e2bd78ea7c23c4e17258106e9be9f8f6ac720cc274f788141589e3164ec2b8165240a23ffffd4e9800001dbacdbbcd7ff8a49b16b2c19214cf7f41decee06a9c00bcfd1e2bc4e7fb83016353c6cfe39b09a6bcb81ce7ce9b1314a4dfee18af5f54e0bfb1d6d100f4a5a14938ad71e315e8e513f9da317b432223169f8146901c0e98bbf35b3c50a9f780d8fa66009d17135d99731796febf2ab96303e090f42cca06bcc039366dba5a7465913cd3686e646452ae253c6d2f3eed7cbeb986c8fb4eb725cf4077eeed67dd80b6cc00000edd66dde6bffc524d8b5960c90a67bfa0ef6770354e005e7e8f15e273fdc180b1a9e367f1cd84d35e5c0e73e74d898a526ff70c57afaa705fd8eb68807a52d0a49c56b8f18af47289fced18bda191118b4fc0a3480e074c5df9ad9e2854fbc06c7d33004e8b89aeccb98bcb7f5f955cb181f0487a1665035e601c9b36dd2d3a32c89e69b43732322957129e36979f76be5f5cc3647da75b92e7a03bf776b3eec05366000000000446ed3081cc9846990b9b2fc0e87f6f38c22e9e34fbe0f2ac36d87a96255d9c49bfc4bfd094234be209c80d5c5f60a0bb92d3a186a634bc3192b88b29f7ee5194adb1a3dab65a944e642581dba708254acf9e5bf7f0c3a85c31ca745f3f7dc065bfe6f76107ccc1bf1ba8d22ace553bd332559be7cfdb82399ab487164f1e565c42053dc3da65b36cec20394c125137a3c6f0411070f31bf2b3c5ff6bffffad93000000000223769840e64c234c85cd97e0743fb79c61174f1a7df079561b6c3d4b12aece24dfe25fe84a11a5f104e406ae2fb0505dc969d0c3531a5e18c95c4594fbf728ca56d8d1ed5b2d4a273212c0edd38412a567cf2dfbf861d42e18e53a2f9fbee032dff37bb083e660df8dd46915672a9de9992acdf3e7edc11ccd5a438b278f2b2e21029ee1ed32d9b676101ca609289bd1e378208838798df959e2ffb5ffffd4c980000006cbb5fdf9ef5e012e3bd944129b3b0da70db012da62747e5946cac91f231eccf108ed227c9381fd332dd390a4c95f3fbecb2dc472e555ebeac78467d7cd7b4d0467ce0488293dd8d543fdfed30adcfa71d2c7bce7ad4ca235cfdf36e64b5a50437a4429e3c0e69ab88b9183b89ea0f742b863d75d71c5c449f3a2e7dcfffd70886eab18fdfa7e8eb04a4979cf1de9fbc0e4bd4109caaf18ea80fc8ba8d77fffeb5cc000000365dafefcf7af00971deca2094d9d86d386d8096d313a3f2ca365648f918f66788476913e49c0fe9996e9c85264af9fdf6596e23972aaf5f563c233ebe6bda68233e70244149eec6aa1feff69856e7d38e963de73d6a6511ae7ef9b7325ad2821bd2214f1e0734d5c45c8c1dc4f507ba15c31ebaeb8e2e224f9d173ee7ffeb84437558c7efd3f47582524bce78ef4fde0725ea084e5578c75407e45d46bbffff52e60000011e3b3fedca2029a901154df1bec60dd71fbf0c435bd3f41c5c9b459936dcc5ec0d366b3bc19ecb25c78c12dbe37687c79f51f2c5df41e3ee2925cb82e65249e59774b66c55f94dd2edda065e88d8d482df223f4d9e9bb961639b50e4be45d22cb67562b4d5ded8f41026c9338210d1f3f79828e5fe4bae2d74648a5cc2262a43df1cf4bb640e7f2875010e2e7e5cd36dd9da48e659067a739ca9b98d200000002d530000008f1d9ff6e51014d4808aa6f8df6306eb8fdf8621ade9fa0e2e4da2cc9b6e62f6069b359de0cf6592e3c6096df1bb43e3cfa8f962efa0f1f71492e5c1732924f2cbba5b362afca6e976ed032f446c6a416f911fa6cf4ddcb0b1cda8725f22e9165b3ab15a6aef6c7a08136499c10868f9fbcc1472ff25d716ba32452e61131521ef8e7a5db2073f943a8087173f2e69b6eced24732c833d39ce54dcc69000000014a980000190109cbb5a62f53c1407481f5f308fc5549d85c6c3a192084e5f82135081befa22ecf148cfd6cf0e11b18412060b408eec5fb282d8aceb2a6befd2b4cadbc84cf4d51c1634c0d7d4cffc141f559118ee4151cce8a0a5c352eeb48f18349093e1dfd856251193ab212809b54586a43ad7dd0aa28822c01b672d98dec22a8feaa8b437200fd9ff87415d7d80e0e81112de5af7ef1379df573f892d428668f5223feb9c800000c8084e5dad317a9e0a03a40faf9847e2aa4ec2e361d0c904272fc109a840df7d117678a467eb678708d8c2090305a047762fd9416c56759535f7e95a656de4267a6a8e0b1a606bea67fe0a0faac88c7720a8e6745052e1a9775a478c1a4849f0efec2b1288c9d5909404daa2c3521d6bee85514411600db396cc6f611547f5545a1b9007ecffc3a0aebec0707408896f2d7bf789bcefab9fc496a143347a911ff54e4000000c55583557661965da995e05172eb0fed4e667e9e8bedaccb9972d883b42959eb3fb5664b3f7812097b41aeaeed18e0238703d26c14092cb811c3d2b5aa2b07a7eeb54d21b5c0b72411d8a33cdc86b8cbc11c3136389aa32136caf00586cb74e028f3895891e189d78586b86e1c2fb71c49a1add5c1cf82b89658ad8ee43d27c235ed599c01a2b8b14451e3c6909cf73bd5eace8a98b04fc89ef006b9284d73ffae5200000062b3559c530030f36120d9252d7cd144ad940b4ea7944340b6122643f12d819a65b5c533bac8dcbb3965057e5d5f488547842807ee372c96edaed24161f10f4a5db820ed28e0cfbec786d820a28ed9d45bf30e8300f8b8737dcd262bc3efa1a98498f6090bb20923dbddb2b4840e404d32235212c34806ae190d51ff54c6dae811807e8ba44ae7ec84151c9d009e8dfbd533f0412aa09e9e9148be5dfb58a9ffd529000000000433118e9b64210f722d71e2909360390da17207b220c631c8baffeefa3f02a886314959c277da730276c001c953244d7f9ed16fdedc1bf313fa62b317f52e3f749cc131a77a93092effe9aeb78c0a8aa0109ef4b041c9c0cac8b9bbd629ee6fdb109736f9b53ac386f8d53f337e6add0f2c6223300cb30e137ba38c5f9d943112ed305de4c79613a6ddf9a5cf73db9467b598dc2501428eb2d4aa306fffffe994800000e14c130d5cfa6955ce3650bd67bb4ceb58a2c0bb989af955e165af64621485b37533072b170e9271e2e5a69e31e2b29595d77d2d754c3d8cd5203f2309bc840196eb16cfa1ec7b968353364ba067edd5b89e743ed8e78290276c7f675655af835598c1f6fe3a382e8e1136630bc62e61e4758a9d1b13611e94586f462ab44c371ca7869197ab4d9182874377c6690fb5647fba36f9a0d1353c7ed15a6df2963405c64000006672916de18a327eeffea103172888903e7da9d69259954e86e31228587d7164bd45f5213d7e92128a0015dc1a0ef01d3a71d16ba00019458a3b99a16003b96d114ad1af07f67ed42c9c8f0fa0da72552efc0eb1ba68bf51ace85558d7aab6b337d75a1fc09675a78fa551c35a0b3531117b8bd9b9f7cea27af82569dd108a29b3f3ff80c19c89dd69b724bc84f252727a6262babf77f2bc1ba5b03c9b774b9a02a3200000050595b7c67067075baed1bed44c1141b9cc6bd4b8433949107629fb9b3b2c16131cc4deb5b242aae2e33b6111000c38c6ce1fe00c13b5671f21a468357a093b4729404b82ef34a9ab8493dd220e68659d46e355cb395c32833f4c65d8924e0e29c104b1923959e86168cf8bd3db2479cf651312073b75d0f2cdbd647f2e1f1e593bb17862579004e6da862794eea7eed5a78bfee7c7ff15028435df8e405ffffd31900000007a39cdb607a6e006657f665e7de9d4b362688ad402ee715157675e620a984ed8da0c86f6466ec4cbaad1bdeb659ba1e8c7d22d6093d485044f3fb59f60c763bd7bda05a714f890559ed914ba472951b7b2904d0f958d236884f3686794a5a108866d26ba0fd84d42e5c4d9b256206b100a4f537bdf572026f3f84ff2aa31f62649b5c034f22ee1266645cf4fcf9f6a488b56d0fc91818270f7c16956d9236000b84800033452592b9ecc82019a5a2bc40b24093f5d4dfc0e30361407ecef4506871dd53a9c7025bcaccfd0aaad2ebf8e9c8b22f0f49b10e73dbddb4653099a31ffb6c9a6c24e65bf19d72be48c258143ee20554a978e6abf91646568fb1bd4bb48db069e940f015a9e7ae8c8a08f39537e434f145756e573cdef9b1411c74ed0b31cf3767d72a010fd7bc03f616de29785d6a6a777a48849fe5754b000803f9a2a0f961ec05424000193b9447d67e5ad9e57a664807349c0e38314fe3b17d0d2d49fe7246fd153639fd1b8a7f3ccd8dc55b9f6d3bfecd615acefb7a5c2f04132b0ead0ac2477680e7cc65c031b4f1e1124dad321b4d0c0685d9e7989816d0e7feb2081acd6012b044882a83ba0ad8f20663fedce165422fce8bf4f825291ed60643040287cf39fbc385ac8e351ce134add6b78e661203cc8bcb7ff1d7eab4114aaa0e46aa0d546ddd8002612000002c055d754f78faeb0461a9838027a94adff613878ae37b569d18c00ebd065858fde24b7bedbe351609fcfd796782791e970c802277746573a0ff138e81b75c4e3e8f13a89ea10cfed0e9b342019a3757d4ddcdfe7918224489a6f82f241db0aed88eb06a94d30d4eb50850bfb695e0a2f789c639f132698febc60041ff351c78eb9d006c2738870d5c484ce98014418fb2fac124dc8e385761d9f8e868e3f49ffd6f9000001321915f6afb7a0980185a5f5646ccbfe07842b2ac5246203234d0ad725640db5b60fc28ac7775f89dd6e8e97588b1a0af5d483d0b5058ad0388a87fd16f8aca5426b6062c5d9b535f2e681dba03ec500e115854b6af8f5282d738554a2de3f79b0d3632d87d2c2bcebc5f6f66dc126c8b18751ee62c0fafc8e6111ece59b10ad23fed24fb4deace39268ae080d6a1f10e07dba8b2854b5f30c347b7b6ef4bcd7ea7c800000ddc2e2b28c7d470b3a0c1507b58692d046270da9029d25fba628578cdb066805adb889ebc63079ee3a7d1f538e61bda8ec8e7f345c591582bc501d5a6f9b164eb312de7e546709740c6fa8ebe7c0afcdba6eaf6690c2b8f4658eb78456ec589a0ad942280c65dca577688a4b1be8e6e8d393ce5927dcbc6215e2b2bb95063d376116bc14cc269bc309c45a7b68cb49f3c550654787a61add7288533d5290000004be4000000149cab5b60cc8e1f41a9578d5b19602d499aef9a426510399deb9fb345b6dda5318f7604f87568127c78ebebeb61b523972e2a86ecb5ea613c1f4d37fdcf1d33613a6874a25292421e1f3e5ed9c7919147d673561b03da0bb7ac1076df50e7bb1caa0b6e0007d030a1a0643abc94e303ded2d946f0207562725835c4332775375d4a4027f3b5fea9deed7763189b18b7ed5c0be9b9e0f197a156d62430bf00002dd2000003276d8e12c4da00823bf33b1582736bfb60af8a615bec7225ee144569336dfbedd282bbaa3df8d6a26fba299549b01f1957dc322590c09060ad2d795e71bd80805ae863ffb935d97d548eb9ff557c8c9a2dc69acb5212dd7272af0aa11c5c5a04035c611c68c94da8500562b183fa14d70fa121fb916e27796eb84eea04ac4b2d2a2619502e0d1fedc8e476caff4fd24b9df96197bd46c6592abe5d16f934e7b014e90000000126c7130479d87b12b8b3dee8c3249c11946b1a721e0424e98f2ecda86bda0d1c15af135aea4af4f46fde75e6c3dc81c58b440ebbcb152be22b3b95143bf25eeb80c14679917c4c76cdc08da3ca4649fd63f93fb1e3bd96b505299975040f876ae797396f3646ee80cdae97fb1c929172d666765a2cd059449fdca64ae45327a7c0d4e9189cf166b9e6a6b8a1f4aa025251d6f17ab5c240fccf843bba9800000974800000048ad11fde8b1d653e60d2b3c67153c93bbd867e4d5eb73b10cc6296bcb367d4becca85ebc28f035fd3b6265de26bf0cb30a0bdbdf8bbb5f4c5dca8ed81dbd86b8c0e0f92cd381d20569a4651d221fc3e1e00017e71d1970ec18832825afba8daf18fde676cb8211530db972118067eca5fe4af822e66115a7a9e0d53041336ce32aae3d32149fd5eb4173dc9592e623c467bf841eb9d066469a58bdd60ffeec05b64000005e6a85f1f12de3de3750f0a03ad5202c226570c30c56878c23e96954421a82a37d3ca302910a960043edb290fb1bc4017c065ba96b653dd719e5e20457004d5fdbe6725df75122c85d35bfd9a44ea47db2ae941a304e2910f0dc9f5fa82dc0b10250927d323ef566604fd10103310556703f972d8760fb2a94340a58c7ab871158508928cf62e734ca2d189da5b65b96ae49818c8cb9469738391479f1d07ffffa9b2000000150e96b940c96e7af480587ed273b271e9dab5dd5652cc4a744492cf69be75b298aa7570bd248ae98e5a53a1af2262919d82bf084903cd00b7a14f63841c36ba2bb96f1422c9d6a2f2dc0acc7cbf72ad522decf52bfd2d106152168586467d28e6b798dfe28add5179fdf656f5c935f23206e59d99706ca42b379a657c155cc718e7f9688574c97f732356e3067ae6a769b8b408249c64eb6d2ecf603006000012d9000001879ccd776c8d72348764817f302db5f2f15cc4bd9d2d83ebb4eab11f354954da615b30c6ab0d4006cd089e28bf9e9713a4f4a4e342d2d0be2965776ff3a6675029d68327d67a87246da68c4f1cf5103d682be8ef754e6909bf0b7b87ab08fdaa8d910107e526e0559ca2a55d4767b54e0d6be128071d6f1179b7d058c6e9a9f9d42dcfb4a3e1df26ded5287b92743c4f65110b62b3f445433372ce43adc1f5ffeb6480003c5c8ae898bbf19652ba7d3cf16f65dc1378f9d34793209432df3a913b16687ab700c1d9ca1f2ed8fc795327e9a7a6a79a2799e2d97e521381b788cfbebfa7c66d2e3800985d6a60155fae4af539e70d2679636cb97fbdba872fb2297b029c7e033f95f351b93597e1e08ff41372d75b54520641a31ac52bafffd08961147f19213cccee011474ed8b43cdfe1fa8451b7105cfd0e005f7a5a1a8e7144831caf5fff53240001db8cd7cdb25c9236904560c64f545ca72b0e95562a113da8d342f790f9fd4eb8ea0d08e4006666bb734d2abae774241f2cd7171a5cf2d536ae7b9780bf21b35047de46c9020265e8dccb73ac57d441921445076ada8168b32b02b222d1d5397b74cdd92d6bf7278ceaf6133949dd76f6cb6f89f8435de28282240ea63b8e7dbd18afbce2af916fc47b431fc3c9d404d34be8ac9d41f09824ff400962cd15fdd7ffa5920000007d47a364bd08f571361c86212be15b5e63f35215779ce278ed267e23e592d7cd765bf1acdbceb08e8c367bdddb4290ee9a7a0026959efa9d4ed8ee427baf8da90f40d07d8e6f9b047fbe1a06f610ef677dd8af684f498f1f9af62cab4940714244be18f1436f61f4c83ea05256d5f8bc013c6632c382c35feee029f568c4fadecfcb1ef98240933fa94597ceb67d6888c59bf84528cc96408edbed0c31877fffd6b900000018ae463f87694c6ea2f287473ba0b1fb219a17f78031cb66b063c432306e6b845c6867b066ea0f1a6db50bd5ce1fbccde3fb7f7f0077bba09cf799f7767ba15cfae1e05a04fab59491b36265022500de45f05694ca7790b9c366c432969dbe1cfdc7d84f84d7bd44ee2794a10637c04e1ee92eca73fcf5f055c81550c8a850bfd03c7bbf65b77751808a242530fbe51fae5e8b8eb481daa149d0a69a5433c0000a5c8000000472dc8d2a3846f16d103c21d1ab8896037251e49c345cc6275a3e78573d2a99408d5057c59a00099f27254e4d14a8f67de4da2b5fb8562c8fe447d3b51356234dd56ef9fde876ee098b4c590883f2611cc35bd2fa657b3568fd122ace4a362154a1e9041658d02f9622f52862cbd2f23a5c973b7b2429759f0ff33bdfa651d4a4feb4b694b46e2c37d4f5fd9ecd967e43d64e822303c4546cc8fd938090000004ae400000123d753734f5031b4084c7382d0f8f8d57b878cdd93211c8d5405af2109397197c857f5f74c98ce07aa6c5cdae814e3fad0bd29bd37eadb1706072a3c57dbf4ba8f85a7c15a15d36c2be139a65b6c530c64929ecdc963904ed09a6c736627242e2bcc9f7de31ddf66d449043336ed4fca89ad1335adc9ecda21104ed8976eaa8ab16bc2f85b57c46463e284cf9e0355774ac9385182378b1228915ed0f50000002d5200000372fd4dbbebcaaa279cd552ac80cad9b3ad79f4e730ba438ce4cacaa24a4199cd5442f86a18492fa804ad9d582c77fad09fbbd11a9bee82ab9582fb1e3c88efc9cbce9ca953dcffe73dd1914f66d40ca0c9894912fa368163da424b90b338cbf9f19384d92b2d853603dae1e5f9128c6900289d90de04089679138441417b8811b141696b8c1435cf3729f8779100971c07d2f29f84c0b7f7f0471e099640000014a9000001b8123811999390622a74f1ec3a1ffddca467650ed10897942f251f6f4c3677431098d056307ee77f7b20f846264a676417b9cae5aa9bc616d182655f21664ae7310f9f55d12ec00f19432d67c99fc26ef6b532e290d10a096e29ad3fb9b780e5a7a6f0da9547295442a77c5a424490c906f2f2063a00038b4029f74793dd6c17be56113ec2121cb9424f811525172b93c261cd30fd87b1bd5a6df641b5e000000954800008f13b120eb449de26f282ecdccbc8f3e49d9a29b8bdac6dbd20bfad51322fd9af90755b1b3d288170de319b67515e244792a6fc7db8f3da7812a6bfa665bccb97b0ec3bd81f435b002038f06e8a5cc57b3b55288bb09ce4b9f8d1c0438052e8ebe57ef47738bb03d947794a2a24f2e4ba1281b15ce20109ee75ab3002aba0898689b9dee46a3975d887f794fe97c64c55ca029d5e1c95320697bab27ffffffffff526400004789d89075a24ef137941766e65e479f24ecd14dc5ed636de905fd6a89917ecd7c83aad8d9e9440b86f18cdb3a8af1223c9537e3edc79ed3c09535fd332de65cbd8761dec0fa1ad80101c7837452e62bd9daa9445d84e725cfc68e021c0297475f2bf7a3b9c5d81eca3bca5151279725d0940d8ae710084f73ad5980155d044c344dcef72351cbaec43fbca7f4be3262ae5014eaf0e4a99034bdd593ffffffffffa532000003d8c700e91006629c9bca9d52ce720aa333069d2ca651bd01a2d27a741ad7cd6764f9ac55135a9c66ed4c6175d077df8c8b3bb94d59cca14f1a38d519f2d952f0f16c267c9c8a78f5551005fc7e30c5ae50e9f9a1c18f46d55b53e2b3a3126c62c97bf61517a7886b724a5f433d9b74bb65af7ca001d51a72b32f7a57420d2d2d3fba36ec159538788a51e7cb89fde6cd34c3c46b8cdae3d3edad99a1be3823c59738800001ec6380748803314e4de54ea96739055199834e965328de80d1693d3a0d6be6b3b27cd62a89ad4e3376a630bae83befc6459ddca6ace650a78d1c6a8cf96ca97878b6133e4e453c7aaa8802fe3f1862d72874fcd0e0c7a36aada9f159d189363164bdfb0a8bd3c435b9252fa19ecdba5db2d7be5000ea8d395997bd2ba10696969fdd1b760aca9c3c4528f3e5c4fef3669a61e235c66d71e9f6d6ccd0df1c11e2ca9c4000005138ad898d817c553747389059ddf27e014bd23931427b4700ae1f57ddede5d8167a6cc32f6635c5cf04f9bbeadee89fd231c64c2ca937d12d2c0e6f8ab74bcb180b2585d6e6af6d77c1f825a13740c73365d114258b73d01bda374d930ff5cbd03ec21b471e78c0a81bb5c374e9b9194e58ab3a44ead184d7fac6a1ffcd4c8a2364f9029f48202b085b63f428901942d3469dcdde7c0ce6d14f54c2e66374a765ca2000198daa9c2485a12dee292b59bf7298b6b988a86f91c79da54d86e39dda0ce1ccdfeaefc8044181e4a0c1431343ab11cc45f58ffb99a91e933a0046c0c5a12c33bf5e2063edbdb061de754d007cb0ab199e9895e0e22028db4ee2ada95ada3cd03c07579e161066f85d3f208d0ae53e59208d583b865b8a1453a80b1a82d19d82dd201dfb82794ee8685b599f49c0f4c98113440e743fc361db616b38e355810063b2a510000c8085100c62a62cca0ecface91ca06ba1b9b593903f665db4ba8be269345891e3a725c0b636da333cd3322b3127eb57fb39370d30399a3b90f68be9db7d1d948a08203403f9c3feb67a4445a3cf3abcd070e0ccc1bc6fee3b2a67c7491f6198be1f46841909d74f69507b17fa2b4e9b6e684d1170b4b42122a2ea46da60ac0b6470903eeaa7ed1537727fbeaeff532ad0b281acf3aa9e9cdf2b18cbbb95b592000132880000184ab77c8212cb0b59bd20d3f260d84cef542891e2b4ad23b311b4a7a815b00fb19b69b337dff0fa2fa5027e61b372e5805c3614c8dd401ca4529dd223a8e8a1bd1043174f39e027b27bba6b7a58f1a584e2d0690c275f0aafbd105af7bc2fdce3c23ee5686baff34d17352589fc28eab2758fbed0ce98a63fba48d032e04e935a1141639e94ca3a162a7296629767e318d5e0a85680ddf5aceae6089c005656c0b8c4000063dcc412b3f4032aaa8758fd849918fca6f66370c8d461ea7055de818832adec5835490da4db158373131fd321331022cb5b69e6b54e35f1c15a1e167981b71c1fc21f7d62e4419b834360e7ff6ba201aedf6bb35bc559807bea1d171f9bc140ec177bdf088f5497aa6d94d0d7c6eff85dddfd1397f8be04950aab7f18311a2d256294e2d6f415ec861afcede1d164b4d1efff8ec10b85991d785cddd1550c816054620000315437d3c9c02d4be57ede2f8cc1ffdd132028a65995252c361c7e5dbc1bba1725cc3a3aff42556b19faae68dd2cf582e7df6ff8fad90de443b68229e7519346ba71ad0432299d10a0dc3b800ffe8cb5e361641036d989e8a9209a2a377a97d0b50eb1d0b00016838dac609da23035694a00a21e8fe7c93a17a9eed669bcd85b09cf8a5ff2cebd56fa923c0c01aab7d809755f6eacf04da4a5dd42b0970a4500002631000002a881a5b01a26af6e937054f49fb5a23b59909b6257280db92c3f9d87fe122d825cae0ae30be23aab1877f08806813123f57afdafc4f3bb15fa9cae10b158490347f0016e259f2344dd2b008ae7a01ccd30618b831342bd5db1ba53af4b55888e6b1e8e5b507bb48bcb8139c0678f506885110c01f35a0ebcc0a7de3128cc9f7a2c07a412c9b85c1c232436495689ac8a918d0507b0cc58d295f581435c085a0017088000714f1d6838189ce31966023424e97762ef4620e4427bf783ade1d231eb9ee13db3f8b5ba43b9b8349d59b59a1772246d627745db596f626cbc2eb362e5419e03164067f09e7efd5a51beabff99a203ca5418dd74fa6713b691d40d6a716117eeced841128ff642ae8949674df4f06e6cc3f7e80112d6adff9d1a90f069f82af0f4f829ae9a0351e7aada020d30d6bc58658eb4118b564ae8350a35c2f2ce64f5ffea8440003855790154c075bdcf52326d42ee44d1265ad247ac5f8de7f4ad9afd6425f4aa3e7226aee2c1621d8fcd53478c945c967cf4159da296068e1dc50c54a9e691ce8fe1a28a44ef9a401900a60efb9e4537efee21f18b5aee499112939cad7e87c50a4450de0921670f75a17a530631ec25fa29992b34066f82aadb5cc20ca7741c2f92a33f2c4e0ff0f6e4c71a964bc15aafd793447684ea94501c05772decc28cfff4c2200004a128e35bea82ece1d6a5bb879b0b1d0c49123a25a5bd87d558864978d43585ee136a487dc84a42a38cb4b32f1d03f688e26ec2e707880a2b6f30f02af10efe4d007c3738cf942515d3c630aab9bf1d5c85530db3e635943e81a5ee2331299651bfccfa584707c4802cdb0c6df8e62e79d2cc9563090a707c91e234a279bdf6a9ab3b38a9f0d6ae057b258bfb5cadcb6e5d70009cc588980d9d2e8e787b75f3c002df10000251fa7cfe7350c559a774a1716cd312dcb4cea0338f1655ef9c253ea366d05a8fefc8ecdc58015e47949504b9112041bfd9f92dd5f13ba76b9cc14b294d22f9d839282a20f94ec3b20729a8d1c2163ec9855a02ee005b3c99705cf065be01196861230b47ef5632dbbf0e16df1cf6b25e2466ae2c07d0e5c891ef728d49dc1eda2da8c504dbf970d55911135a05bac22aae5c570f51d83c2951c58af8ae9b4140014f8800001de700c4cb1ca312a722ff842b6168de7a951a2f6eb47767f6dce98ee800e287416bda229833cd468ca5f378e16a6541408cc2eb61a90018a6409a91985415384b24e194e87727dee97ca762aa90a1f15439c2c58bcef4c786ca76d96bf520484a8401cd8874eb37379afb9b2927c18fd633134a75bd3a8302cb216980c820cec9fa19943ad53156567e5150a21148c5b41bb2fa51c7b4b1ea30aca7c70cf7fffe97c40000a35c953c5ec86b1cdefc6de83af146f4c9f748266884715469cb223b40ce9f22cf7c6638f5c302386f228a795206a9254875756bd9b237e09ae0417ae8c58c02a4c0199b0f43dd8865437d6810b03981a9bdfd586bfa5cbc0d4b53322a794451dd4daca7a2eaf454f6675dbb062926569ef56842c41014eca738f2023ab22c588e5215e109d5f741090520ae6003b6a493bdce714f5f913a73499a2f34374b30005ba20001b17c621234e98ca8ceab052eb75586a26cac92cb84cd2b75c8c29c700faf1c3500d008889bff3771f4ee25c7942f159bd569df6f665cf527c81ff44db3c677e27dd27c03e2cdff2d7740001e9bcbfc59b89a6f24c3c2c07d6e5fa97242651af5e4b47235c8a2e35f23b53173af0771f5399fe2b7e39fb181449d495ae6f29dfcdcf98879899b893fa868cb83d1bcf38dd85060a488b376f07f23e69246d74c980029d10000b0f7032eabbbf1b66a6aa1375ca0064ffd37fa889877f6fdbefa531900f78d2c40526f3f0ce4840e479ebff9870a531e8cd0b98ef5fbc655cf84747b77a494d789fc2d60972c6e53976eb7c56052df8da2b624c8553f816bb3aaf123a6894997da183aecca8bbff47fc8056caa8497ee3c2ac465dff6ac722ffe19b2a622a863b70563286484c3dcde7df73493e2ca4ef271f22e55a8daabae8d89a9c0530e800012e8800000bb03013cfa2fe31b8c040cc2e782e012a5714c252f9d8307373d37bf3c8bb0ec7afb4a5408c76dbe69c27fef39711b2b29dea14e333af8b37a0d26dfa49eb7cb7b3eb6e17780e5d0bd2e68581a9ed3f3e40e5f3731e58259f370af4a55710070e318e5bb18c83b1f3ddc30056d07062244e8ab4c0aafe66636da9780e659e440c412ab629e4af052093a8252d5f273f6938d47a040e6cae966914d83eecdc0000b6c400000726eba1c63ab620d619ac90665d1d2d933bb82dbd01e3fc9a9e57308f28816006412c57342630c8ab617cd1b949a6f8ff46d575b5bf76ea0927f9596ca727bf76d83a91a2947fbc040d8a4b1b3e83ce347c0ca7fc705ffd9d1c0b959739fa08410e0246086f2809b73848286e2c013ae064ab7cb74c87718337fbe8356b68a971f90be04b65f5ff6ec159faa9456597a3774c3003f22e923eed96c35f54a050005362000001730c69c430cde840f6c0455b5ca0f1db06857086e3f617f15e84d2c2b85c8af0ddf27a23819d1e3e214d82898fc5d40a70c129bded43c5264314f4e1767c93aff0a424f7eeaa232c5634ca0aaa89c29cd55266bb4adac5790cb9d8c8ebbef210eaae9aec49fcc8b484d2874a8a1579e54355f3290e39f7f60bf1777c51fa69d77b7c29a2cc3796a5696029476642bbec642a8cd7fdb96e2faa3055c1fb7fffffa5b1000000b5564141b2325db5d8fe2f2d981739442700aa1aea996403730488b0ea50b4125dca82cec5ddf61d5ffdcd928d46a0819a2828a0b518fbcbeab62bdc7f41b637f16cbcbbc7b8afbbdbb7b5d1773d701ed02d351bed397b416fd6ecde0f5ad780c88a145ac82f6650f0ccb2d6c16ddcc40090a94f391c1bc3b72fbb6bd2177e919a8de282f90b1711cbf32d532e778050599b915d165dd294455afc350c33000016c88000001b18a22302aa0cb33c2d31d8a25a5c7a9ecc8499ac19bfaa01f3e318f269d587284600b74b2c823a0b26fb65edbbd3a1c15314fc264fda6bbaa9a6f923b191226f0ca696e83fcc992bfb3717c2f1662d860ecc582a4e49b70554a8643fd63c024c22eee1e2fb141509333fabe5110acfae875c73c23d8e5f2d6594b5d2c9f0cdc350b23072b2e5e433c44039b771e6594547136ce30e11e527c218c0cbacc0000a64400000c73f1d7298d20fe4d8f6cec8b8e141709461346f275dbca9a31cd15549c2ee9209c6407261c2d9eae4397837b47cef937926b0abfaa93a8cf5c67ead7a3c536225f6b6c5285619df22916dd05ec0a059f2942cacd21fe1554853f352837573d2af23518eea7fad602739b43a8b18d49525ae996125385522b06081115234e24b68cda881fd2831058b8d0b94986da3651b992142bb251e39af6f52240fbfbafff4b22000000411e2f6e52945ea8d0afd7000df4b597f20abc57a18f6aa7c9a06e8a5d1b65f6da4af25b55f051aed7c50816a4acc0859a39f04e42c075d2fb613608f16e2ca68249e6f3e742a204f245ed302c75154df97ebed8c58bbabfae914720d40a0c5094eddc26115bd6fd8aebc50ab013d25ebcbf72caed4c5c9ba66dedf526b48935454a2fa79bf6572e9f45bd33232303188f945abf06072140bdd5a0e8490000002d710000c464e9ba59882eaafcf1fb343b0819e6ae5572774ea7bd6fdc2fed9a5c8d8f1ff8a20e86c5cd05647a6abc2ea08b26106c1803f07bae1c5f269f70c824eef415f82d61bff3b375c8e2200643ff89f144069b33e7955c59e14a7a6875519b6e3dd1e6ae556d55a8a429d87b4c6a9486d507d8f8e58c7729eca3d2337c0397b4113021d4c80a20de1bb17ef97fa796e8b5975798900fcd231d48ac79e4843a53800014b8800061e9f9017cab7767cbdd17d7f0f4241086f28c362fe055b04bb54c987ce4ed9547ecebf7682d42d603d24d7f17997d5ce138b077eb8843bc9b2f16588bf4d39f4efb01e7e624fb8459c497c502df64d51283d841cfb6be4ffcf9632e198be63f39ea208a27df3d2801ff58c33c1351b6a9f632529703bd0ab6170428dab56a4b538d20008da76d9c839866b2e8fa4e55999d045edbc9111b20838c75073c3d8000095c40000002068e4d1da9fcb624fb13e52b1554548105e431cff4de21156686d5d447b972c26ed7c938ccdfaed3650e58825ca24730da49d61c97d7f2ef53275f36ffbc29eb75c101675b951c6859143fab33d02ad745ba6b3d6ea78556ed40d17b70f90fad292be639f2cc11662030b7ff0f37084ff5a7e27b83c4b9e1157cfcdca1ced4337836d0c3e16a8bfc23acffb5f0fac4922d7d4846331aea3bab7fe25ed0450005aa200003dab8940a4a2b01757c19110ae630f0d730df095e6613b8bb8bd3846f0df496833c8c89dddb604b3c3c16fd662deee4d0a6c696f322e124adf7c471222de8bbc0b3d1eb41dedbcc36009e4fa006304863408232aee903347bb5dee9b21c481d94b7adcfad36ae87bb24a768f06d271915cd81759dcc4fb870f06bd440e2f75f09645bad764364f47072505d6c690ee7abe2d440c8a32f279252122903625422800295100001ed18dfd83d84dd605b2ac95bb175be12cc973d8699551172138068a820b9a04e590e5ba64344e8aedc67ebfaa8fa0117db0a11f1befa02ddb891000a9d58457c206b17d34aaf7218e0662176c138771fefc8ea3438b156e3d9ce2e44ed3c4e165a64f27c91c1aa771b417deef55cb39bf7409d227b47fa26a3038a343d4b7f884e76244a99f32027275e96af5b4f13e02de6eba881ec687b2f1d87bcfc1e0000012a880001254d2f6c530c37e6a5e1d847d24fcecf85fa68be1ad5a50042ae01ab478cdd9d1dec1a1b59d431d46152f4a84ef81a8c65ba2d9170780b5d0626c167601fb007ab5b77974a253c572080eda6cd85dbd0e444ca06beecc434b505ab69acab0e18758506ede3a9a93ad1f0d38029cc11f334f140a6a3a65cf473ad08e71f5e12e67fe7f165e3fc8a1c84d729da66c3def6f49b157123094c208ebb8633f4fffffffea4c4000092a697b629861bf352f0ec23e927e767c2fd345f0d6ad280215700d5a3c66ece8ef60d0dacea18ea30a97a54277c0d4632dd16c8b83c05ae831360b3b00fd803d5adbbcba5129e2b904076d366c2ede8722265035f76621a5a82d5b4d655870c3ac28376f1d4d49d68f869c014e608f99a78a05351d32e7a39d684738faf09733ff3f8b2f1fe450e426b94ed3361ef7b7a4d8ab89184a610475dc319fa7fffffff4a6200002ed5dacb67e56bf889d989a750dd072fa10bf92a31b789042c60675747b998fdd0a794606b58a572da78f7c032549ced0351c7b1982737d33b6582dd57ba71b30d08fda8c458cfdc120e273016943815afbad479e308927d1ac100ce982a7874126a550ca9bc6c63991fd427fa16ee468fc523cffd5408949d63be09edfafb825de2cef25af9029897b1fbf3f3ea5f9e12bb4f6e847c0737eaace7b1ffad2b0b74ae700000176aed65b3f2b5fc44ecc4d3a86e8397d085fc9518dbc482163033aba3dccc7ee853ca3035ac52b96d3c7be0192a4e7681a8e3d8cc139be99db2c16eabdd38d986847ed4622c67ee090713980b4a1c0ad7dd6a3cf184493e8d6080674c153c3a09352a8654de3631cc8fea13fd0b772347e291e7feaa044a4eb1df04f6fd7dc12ef167792d7c814c4bd8fdf9f9f52fcf095da7b7423e039bf55673d8ffd69585ba5538000092bb15594ac99a1c2476b40c15a79b0fe534177107d1af7b7f3762a205b006ac8b153816015c05c1afe3c9b38f04510069be401b4d765d7e9771429af3feec5da2808284a8226288ef8e59e41419ba61d27651b4143edea95219bb863966cd23d6576c9de901050edc6eee7578e0d5f5e1dc23b3b20a3329df1b170d39db5380feef2695350e566940021bc9dcca8a6cef73395495e7a61d60517dce8fd8ff5b1ecb9400000a12e164a3d09691cd65deb9a99ed5b5d2782d2dc7acccd321b1acf21661271d8ac56e761262d3c96935f41159d2c8ed3d979e74a6c9a0fbf51f6c4bafd48fa9b51db01bd30b7477cc7823720a5ab8ad8947d0d43ba524a4e067907a5d9f1e485cd4d45154b4ae7a03e5afdec8e50bc1aed9b8255c61a673208acc9b456c194405a3dce4631f37e6000175cf1402a254f4f11409936fd1c30e98212bef209e9e26054a00001ec6378ae23fd63c09cd84db84345af89b6645b7aa0bea8357dda31c13b9807bd9757f4216773479fc23a064d2a96e7b091ebde492ad99c64e5ed805c7a2620da3239f1795e8990f0e846f18f5d5399907fe650a596020009ba2d61c9cad0eb87b8898b198c32f4486b340e6a0f43773ef3069272a6d7c7ef62f8dcbadb20aaeba8609f52ad238a854bf321ee00fc8368b7e84b1a383425f94176423d8a60a9e2bfa650000003706d8350f5ae9c0d44602da3a8426b06d0643235a95cf09e81e3bb5307951dfe4bb370fa78d27131780b47574c3837763836b95d925c343e007eff9070181cbc8ec22e79a8b0ba5decc8f8e7b6c7b3c0a4fc10436840dc0ff8677461fcdabac8c19733041bc2162258acb610e072f12a33e37474a67fdc83aa973e29ef38339aa56c3bea81897ce13d309275b0c4402ff0ab7e76b6895302fcaa870038026a97d718000027ad5e4a694fbf93ec1cb47be76cf6eba6dc88f813a8c48a0ca6b80ff6534e2f8606958ab920bd0649ea6fdf759370d65919803c30b69d8efebb881822e3715924fdd884e05568bc114f8909cff76a2024b19c85fe0638ae46c03bc2151eddc0e639251a64507ec6035310da7cd6a4d61fcfca3f561a514d833a03b9e69c3e903e519f67b21e05374d4c92cfad889a9bc07c9a047aff0ebaac180b83b58cc7b727ea8c0000144e928d7ffe9c0739f72025d72be2cf4f6a1c73b3245656816dda882cd253d2734dc1c40b49f285515450db0e49df46335fc31fcd4350112df34b4a2cf5c53fed66a008e526a505a1ac3c797799e23915930c25daa21100fc7c56ad837703a0c0cbef2dea891e66f6217b929e93b8ef2305324c2063bcd158897be66191401e02c2b6d4c11688bc6290330176e4a8a9ba4da3993dca1bf782dce376b6e60c29d7f4c600000005b43c31f4b1e9f62499dbe80ab4bbb5156fc979bacf815d1645db0f539d9d11cc499cafcb5016a289572a028318b20ae18e6dc2381b826f6b77d6fc7364fe1ec10b7dfd613f1fdd60caee6b7724db56c6f999aee24619a605723ce326cc25dbafaa16d64511952c4861f1eb096aeefd7c03587d445a7b3a37ab0789dbd712178aab4d02f9aae6f4625bb06cbf13da781007a92431cf371bfcd0bc28b4d8919402e100000c3f529231303f6c71f45c65f3863d0e089c6906e5d4e94846fa6595048203bbff47d786af603e7b222f528399a9244abbc1662bf94caddb0ad1d3103d7664fa47c7b5e2eefd5b119878377e35fa416e28eca0bb40e2f1fa48c741e57a432fb7bbc743676c8b0428b62a784c27357bd813dcb78771d54249121a12f09bda88b0f596815119c2e306b2fc8adf00642a49883d9ace127f0316ec0ac9ecddc079f2b5fd5080000613a64bc0b1cb04e0da1bebb270b279907c694ce543a00224b9b4a40e56f0d65f98f3bf0b72c45e0a407e89b4d2c22cb2d7ee6b87ad6993953544ca92bfd2c2f0259866806ee8d0c3ac44af4b1fb39da0f585f82344b880ae7f6c240f5b5db0f756548491bfa4ed1fedd7595403de6f0e449c3353488711d062bb11aa6654fdbd94aff015ae3043c01322c4930b50429a29dce2b05985c4abe770a688508795affe984000b9e55e706195370123cf28b7d4ab3ce71b9204c5e659b41eb2c9e38b2411e519d737145f41c95d300fcfc8ef317a3213f55f119fb926b0dfebbd6bdd36942829313683700e20db2aa36e59771f328e8498bf2064ff0e658d4126005a6d6055d53d0b337c6b81053d4f60e24b4610b739484a23cb2a6e479edef92fb9a2a88b3f328f2bd3d36e967e9fc5dd6007735a21ef79779abf20cbf9a7b2126aff2d8a6e38375be0005e485d02404fd8890ca25d61c26d85afc30ab7c2501974a371f70faf60fb1c372ca63264602e001bc319ca76f0f803b5c3d0bcc915b27e4270119dfe0d52b97cfc9300a9f3efed2d07a7b32af1953680314f2d578239eb94de74300dfefe745cb171185f7b8722be1d3fbc06a455d8002efcd046639a3f3488d49bd4eb14ab9016e6d7c010d8b4ba5142b07049bd62eb9f756b416428fc446b2f1b43eaa3bcaf841ba9f00000a9f7eded7286fa19c985e66c2e51ef84c3eb04565c9b414e90b207a7e6e06d0e57eb21158fb5fec9aba2da7be7af17e5c2181ff2a7bf67e2086c5905e275a7f4557a1ee5b20ab0ea90acd20f917df4ad1b34b03a844f93ac105f1c160683235deacd30bbdd4fa4907a65846ec8607a71484dbba143a3f3ea0363e5cdbd83b6473af971ebd47a105b0b9222be2441970bcc7cff98d9a24033b70bae672dd3867fffd2f8000000e9ac363e8f6a109b0767498ef909a6cdc2c3fa9f653f72410682649e1cc7a689e125b26079ac20b085ae3e1b149fcf5d571d46ef5d7232567a4c42ada2c6dab00ccc2691103ac3f0f5fd2aee899de55109a4063befc04f5e7e33822310c7a0c3f626e35b7611809d64b91eb267318c74ccf0c5e4f946f1f5cc2c46edf4c9acc6f7c0fbdecfb3d718de1db1b2a6368107865e7291d38a35d736eedb8e21ea0a000b740002585dc0232ed1230ac84165c873593198d4d69f4365555ca1757f57440833a7d0ceacabac5317e7f705a0c61c07452cfd720fb2400a931151fcc6245cfee926b1137144a3b97eb3a6ba0774970143d215f855eb1a0cb267d191f1926dabc0e4d67e3752b5ca10e4f80cd8e05f5bd35fee8661988c894d775884bbc639bc67745657d7d28b0dd96891bf8a766ceab3ebab5afead3c7a57b8bff263c0a8a690b6f2fff53a0001278f82fff0dd18b64c47b16e59fb25c6ece946c4170165b76fec1b21d5205dbc571c841554bad6ed82c447ecba18158554361565ee11d75e750e7a9a77e20de228633443b83da2632c00c16bc707d821ca22a028b7f1aadd7ada14e770015d6edba2889c123380cb6dd8eaea12d9d3600beb4b17395526ed0ea5846e1638a527e1b1930a634178a308d012aeadfacbdd5d58f33d07bdae72baa8ded68e24d0effffa5d00003dc0357172550acb3560212064c023cbff3b4a11081988d0c0d6f25e128883ff3f6bec60143370fc22ed53ea4b4c59ef2b264566c0fc3161ce40de8682e62423149e5034cbda4527667acfaddddb765a778d8a577ebb95993d50e67496aa5830589ea047743c5eccdf1717391c88aeaec78c62854884a1b17d58b105809d485c11a1a1dda1b6218f37a8474d531467adab1187045a1b0597662cab59afac6152ec1d6d80006ffa31a533ca24f6d00ec2d81b83d1b454c831266ca70ea28fc1e9b66533cead5c085df77381cda48d82f0b6e725cd8910933686de45494df56ed0f916f658d127b1647fdca13540eb0e1d8a0433ca4041da6ef322e3a5206ebc5e96a895430a02221c969c26f52ec21454085996d14b335dc05f0dd2d2a1d479a8869994a662bb4270683950b7cf67b02e97ad22d1441d3f9895e3e46a031acf2841fbd57bb9760ea6c0002886d8be659cb378c8be9d4d1dc34d22ae5459a7123cef2e476b909b03f43db969fcc6493a4669252b3870ccc4737775a5e67fc17f8f25da8cce5813e34846e9eb5535a28e0e420816a206200adcc7b7623987c4b1e451cbb94736e4cbcc03eee2904bb81a072ba2a81e3b7df4cacb2e63b9c12a9bd1a7babc65a66befaac09162e439d4da345c291a2349233c3c987aee3c3657d05a996e69917f9eecb76acbffff4b6000003ded4d39e2478ac09bbd2258900161b3f817e6e31608ef7b2c60bc6f8b5236597293a3723d44b24677cb03803a08ef13ab59472109afb6db51cc4a449dfc8afb74aa84806513b3794498ddd2fde2d0ee31542d473c975ee4839cd2c96e1bbd0f57257a79d2896652b8801d4e134d6dafc351abe7eb1055622e4f88b5eaa3bb9ea2d617697f12f7c89437ea77717b4e988cd6c3ddcc20d4f8b9ea644df88e4effffad9000006174472f62579d9dece108b8c37a9b67c143c617a1821e7c56dc9ef43d41368c9646580ef2fac0ef04ce59212fcee54040c006fa1bcf0a42a99d25e3e18b371ef9aed84ced3d689c6e6b384b184c8ea0a1b7ca2abb341fe8cb615c64b5e9f497b946d253ec08bdb50b9625fa67305d46f04dfb2fc6aa2e513f89615429adcb0d78c37e3697423fb94263f4ff816697f8e7983621420b6965d5ea132c3b2690ffffd4c800001fd3461405a59c498113abc95ef4183607e5b653d351ad4b24fde33536dda564b78ed7bd8efb045c8769cbc873b5a421f3ea6d53aabcd8db631780d37e7184fd5ef9b1d157bb3512e9d5de4e04e1943c2061ff389b3fbbaebd4e7d45dd6ae56451fbfbb886afda13e671410e4446b0664831e4fe843e76e63df1fb32c9e7bf1a59577578bf0f5e666afdd9b875108be2345d56635f7c3db513a8c851ffa80fffffe9640000096e5dce30d12ae83153617eeefea231e0ad56426af2c367f97c41f9dbef2a9daf6fb371be3304fcb376a197d2f7305cceb78dbbabfb700c61f940d08cb2b01f9199cac4b40e56ee4faa80361419baa784fc9cd1b83f40a7fbc0d2d2fe7a7da0e0a7437f57ff6f1186c9f5574a32f65eeb27dc5966afff130a5ea74e6ec77408f68de541e14b757de8fe9d648f5183d97e9ff8a96b39b53e2807180d2f2186200005ae000001d9646109281e2e0f33fde19041032cd136bb52f6d17b9c54381c754ae41e40fdf6bc1e3bbcbac61ffff5b858133816784d9995c83ebd02492e89fa7a1e83a5a9aa49a599e06e804ed8164b1ec325c8275077e34b7a4831be6f30d3b736cb8ab42f8bf0edd5e89e160c0f2f0502a0242cfc146712abeddf0f6d599d7a04e155d8ccd01be0d340ab946afe692fb1bdd2d696d6f7f8cf22d13cabb32d7d4bd0228002970000016986514408e4f077a0a211fda4d1b2cf4985fead819c381f66cfd315127b6eeb2b10557ae23884af2e04c87a69a3eed18c595d4df2cd2a80653e4225d1c9140dfbedc595cad3373fbc11945293f0e36649f64f914228f8280dfe9e1dfa04799e6a9c897cf5c8327cb9d899af033de27f5b0acc60110d507079db62a4f85a8959981f6498b2d6d3c49028507fa02bcaa9b8e0d7cfa015e275e4092dec33bffffffd2b80019a97eaa7144f283238386ce97dd2ecf5c10a35540423eb63ee6a656efb9995f8a3b7fbcc0c288c33de23d99f47a94d3d337b98c2e2510d5ffc0389dfa461b7e6854572a47419d671f58d6fd2d2a974a03fdd22bdd380fd2f10ddcb1302b3f09b01291e8aace479c6a37ba7003b46fc1769009f1f631033767c9c76733a94e9734b74969ef762bec93ee4e9584c57f81bb4caf3fb78020b7c0868646bee4c32c65ffeb54000cd49490c217300bb9acaca79932712c7b2cbaf77e9d40fd777aae6441b4c9fe7ee02b93ce9eb91a78303c80e2f617a24da1fdd270d86748469796855b6979c465460e0d6609aa60dfcc5fd291723def422c78133b0391a4c838613a42f1655495c6eb2ab75ca9ada31e71840de2abd6b1ba538ac8c4bd4da52f54d811d357dc05c9ec77fb0a24552e22a63251827d5e37658005307de57519ab3946fcc3a5c677fff52a00000014a1bb7e3fa28a4c307ecb966720b1f07ccc3f827d9ceccfe8ab14562e8fb92c184547602969b39bad74f02ee817171d71b7a6bff3901d21b49ab5b29106c9b4aa8d7129cc9bfda279d39079ca6c406ba17dbefcaf01760c4b8e676d64228a9264ea3d86038a7e4872097c64f98547b3154181f07862caf5d262fa016165b48fdfbb59ce52e09c6cd0524fcfa6c36a1c94d16cccfba811ba614029373000000002550000000a34e733fe9457b69735814eec5346f6e5acff5701414e3785e774aa4debd2622a8a883c00346298b3bade64e130a396d757d2c9ac1eaa4b3dd63d82ff6a558242048ffb64a654e800bb3bcdd0da92c99a29f354cc5e051abecbfddd23e6e1da5d3f5fb57a90a852bc797081f6fb5a248d898e7c2bff74cd7d9ad4a0698cd434ce1e8d988e3130eb0ca6115e61c7208f47662ee6adb211f757cd10c82d044ffffd49800000051a7399ff4a2bdb4b9ac0a77629a37b72d67fab80a0a71bc2f3ba5526f5e9311545441e001a314c59dd6f32709851cb6babe964d60f55259eeb1ec17fb52ac1210247fdb2532a74005d9de6e86d4964cd14f9aa662f028d5f65feee91f370ed2e9fafdabd4854295e3cb840fb7dad1246c4c73e15ffba66becd6a5034c66a1a670f46cc47189875865308af30e39047a3b3177356d908fbabe68864168227fffe94c0000034f021f019d324e4959a1317bbdcb259d8574d71060e7cd6efe0a25b49aa2899345ef07317351f6439b2ac715fbf050365ee6bb8abafa48171000d185dd04b28b23c8619d3d833e804cd21245c8502b63c352954e2327c1a85bb534b60b8a5975609ab75f532a90f94525d4cbbcb8a5694f9a0f39db5af7f4b539ac3884f477fd8fae91c2806654f25c7857ad096f70e3c1ad52a065d65514806ee8bb853551fff5cde00001a7810f80ce992724acd098bddee592cec2ba6b883073e6b77f0512da4d5144c9a2f78398b9a8fb21cd95638afdf8281b2f735dc55d7d240b880068c2ee82594591e430ce9ec19f4026690922e42815b1e1a94aa71193e0d42dda9a5b05c52cbab04d5bafa995487ca292ea65de5c52b4a7cd079cedad7bfa5a9cd61c427a3bfec7d748e140332a792e3c2bd684b7b871e0d6a95032eb2a8a4037745dc29aa8fffaa6f0000fa198b200d0718b20e87405f7715365e11b98ab8456b2e52f2c2c1ac5436d05a9e4948c7c70965d402c6365662adf9e9e1a818506fcaa64c3d356d1529f4e0123e9648610a98886244e01ec1fb0a404bd67369511b587812b005836aa22984575f6c461d5797a74876cd4fc4ca2a61da7b3ee4d92b47ff64f21289971a415f44e1f2ac00d5fc7e99922241cda09b8dcb12d7b4e8023150875b4ca94bab7162447017278003799c5a0cc9c8bb42ee228d0e7c3e20d5e8a981ad42df774ad81dc3e14cd5c6cd929f29c7ca8d4b4b137946f9989ecd561c6075b11dd0f7bd90608eedf06414b9bc0ffe9df7ef926a2c9377e32ca5613be3f677e113dd9e714972bd4ca0d131a5e9e8f2563bcb26c397dec0beecb8a863b21bb1459f4d20bc503dc18a989a42df01f44fead564afd18bca03e973febd779728e6c2f70d9d6ce00a87714f8fadb2880a93c00176aed4f517474f4ed1aa867bc8ff26a451872715b7789ed0b227b99ced74b7e99ed1020c2dfb0f036e36ae4aaf482acc9e5eedeccb3a857fb197a62eeb0985ec8a7660e1a0a6b376becfb2abe21c0ffcdf8681fd3841b3797bfbc4dcc8d6312d302ae9d1adf2e5517201153270bccfeb97b8896ddcfcb3570102add1667dbf706fee40c21d94837ff5e38c712fe1aaf042115fc30532dd6f5abef1b82152ee5ba804c9e00000426039111014013c6fc97de7e7ebb83e576c1d9eda31802323aae33f192a05c0ae67931cfcc079083c0042d06500fd07a3bcabe9f034dc3e992b55e0576feaa5659abfd97b9df3ab65a40d951bac7f2ad1f85248cdeedd69ef457e3587d5b1f53cac76f58b2b446b82c710fab9b005bc31be4f3cf8dad22ee6b61b40dcae10db95c88629ab516fedc75c233353c94fea49ea23aca083e37173314754a6934ca202e2f004a9daf022d2ca026c58f38012ec9f3f1028fa39b509267a8f5f4aad1fd5db9bc8b4f42554017c86ed37a025827616a51dc9f809b7574a06be745848ab28b90b9d689fb84ffee5881190affc2221ec0cc225a6f9cf88ffea656a7c59cf7a87b4c7c428fa40013ad529cf0e6ac9f58d86a0e71da28df14dc187abdbd6d6adcfa2b8c9a6a87f67539128c461853f3f11a63aa7adbb5ccae3d770cebfb78c123cdf6b9efd5178024aec853af010f4ec176ae0bbcfb5f941f71fd028fe5faef73b6c4e4360d06949e1f31b6cbb8a6d005a69dda072a22a00cae7b45e9d39d70be22be85e007a7b40fa7c6010d7b27d67afc2ee6ce972d755d71c378944d9522c3f592ecbcff897e7fbbc7e414a9ef9ab39c89879cf0c453f0246aaf1623e0537f110bf0e9cef528a381ccc574168f1cf0f5d01d30aac81d684d7f8b27fec0ea635e84f39010a354c7afe98bc0000012f1446b0a54d959149ef09d65b2a526ea80a0cd407ae3428ea58729384ed2c3bd5d1d10f04be016822ca884188dbfd4d666343ea76bbe5c79c86d27464b3be4d04d07205c68f6dade497dd7aebda3bf416552b714a09979f0c264a683cc02dd9651f6620e4614329f1d7d0fc51047d4ad25a4a673abdb493a8ab45221cf80123b44c0abf416af74cf3c0738ced1db68a25ab11b962fe31e92aaa44a5b1c622805c1e00043ccb2cd0ef404408b6c9784502f3c0ce5f4b32b626953d79a61764184b830578b9d7b67f8c592e7102e8afeb5fb013f27c3251f4295801cf91bf9ecb6832a31e0897d3c55160f87ca70b92708c4a404c588c7ac49db7181cf76a407d7b052317e59697fe141ac4ddfc5f1c42864fe5705f754336bbc5bffc01698c3913dc9cf0cf6f6f4f7e12d2a0a61bed90b7db67c06f8a833b62413a8b99a9d72bcc14a33e602a0f0000dc1c38557a94ef9723fce9deb0d74a6f9be19d675905ac327edaddc125ba8f46b06c6e3da866048ea691c07271164c850edb7851df0c14daf219ae14624dde3210b948f82e11068ee146d60a5576511217bfe81d3c0085a36ef22fbfe5c6a50a88fa8fd840c959aaf5266ed779c5e07d486abde7669695d7db7e44e67654d5169071c9a31abf14f9bdf041f74f0b6c3682b972926e31251729114d01c73c5ea600130780005b27cc7f968ce9cd54c1ca4814a38cef048405b6e0b34406ed79afb3ae02641f2b2546ddd7774da43c2dbe02f6cd810f29878f8f528a3c30c90dd20dc824054a334ce3b29e35e557c145bb4b344cd54a384c9b2ac6a9ef9cc20b89cab25219ba279a7f6f6beb1dd93dfde98d1960a926518e34fd6f1d7a99ceda4567275e6f59ed1de6684cbdff6f906a6f4a1bf3009c50cf20ca7afa3f64c6ec06b39f2ae008deeb7bc000801fe5bb6af6c6788a64d54ced5ddcc1d1cc40b3dd75dc92a76b5a0d6e3eed93e208d6a21dc16e264012fab31a04df900cda58166b5ba39cdd90ac32f2da43cda7dd0a21b2d1e616b11a9586f7296bfba099a889d7d1bd136873bba10ee6e482fd2227918bd1f4252f7c68491c8768483d4bcba92d6baa22348c8bdb64eb5857d6b8796d4afd2893a6e9641dde02212a2b37d58991b2a15fb624da323f1baae03b753de000015250a3f0992d8fb127f15dae87eb41af05aff4e423e25b65a27f023f5e3c2d20aba08cb70fd1de9d09903f5d35ade0db21781eb7b3dd9181447f621f7397d022cb7a8ba90a01306e25d5e5f7ddfaf7f98cb6152b5c082bd5a37dc9e92c2c35ab26b72758a8c47793f39a36145118b8cf9d0a6ae20ba3d6d2c2faef1d3141a00eab856c563df89ff3d3718fb802dc7d248a2d760e444c7ac392b851f8664e64fffa5ef000001bd61c6f119b8486edcc99626cd3864a20333456492b032b54fed65127d89b94d4f705de97e74283a69f2834e0bf4feef2edaebc687c976fa0a9c369e2e210118b280558e30003d34ce4b8ab2253f97df705cb384f2b6d137d2bd6a665247f03c8d885aa898a39722c8dc28d8b8457cf7e0efd883336243819446e6cc98034513a82ee6b4f699978cc5a00bc7f0ee0931a1c8193e6c4e19a0ed5d253fb8cb140016e785e725fb8036733b58fb380df75ffb23891b66842a82f281c47dccd44dd479273e781893fa7a534b7af1ce3727fdb89a8455f9412f313f41e34eb72d3482d4fab943643ad6de56b420f77f806406114ca39f66da22a48a0108c989670b281cd58e0af715a5aab71c3728eb08efafed82e21fb5cf297bcabc8c68d0148788832b4baa7a3e3dad3b64e2b4a084b4f8ae58150249987537162eb87cf88f779c28b4dd405f0a73c2e79a45e0dc96ac0be8b5a9849d8bf2019b7733ea86515210ec22fb1c3fb231033c10b365a0f6f0e2931ea5f8bec4ba800010c6e3c285cb29a9618b58e7a90ff6560b14001eaafa1c2dac2e5d3b25c9f7047609827108770b45a883615589b57ad3648a8f17208c2e677d70fad8a7cd987778a9905f039e4d6d294ad01015a505736d93f3e4d80437fc527194dad896f521fc5c02912875fec900ce7c9aaff158e0e004b9e0060f1675b5076f0b4c6ad29211df7cc3b6a855bb3554d1879310ca8847602ae4a2a4f71a1b00242f7b29410ef0886a96ecc110606750ccfdb27c0bdc6fac14073d434f7580480ef9e666f7014ed4ba8216d559d7bb4e60737d466a5fcfdede9657d517437c490288406a38bec309b044dd887ff893bdd7f410da9b80eee12eefe787567ca4610ce1058b250e38609d0503546dea1ce1e9a9727da8cfd1f614da6b083adaf006054a93ea6811a580661552ffa92b018894f357d1c5eeffe188a217e0ca7a3bacd369f34c681db5d6a078b022422df32a511d867d823f3e05817c5b6939bf8dda1da3c4e65ee9a2d9438d8c8e168160368d781cf2dc869a6782c9f7c44e49f51afa306cd79c973f183c5eaecf444d1fd30794947f2facca0b5c57180052d89b45dc731196fabfeb0d905f3d516733b2809aecad454f6eb711b8d20905d68884cf57fd4d7800011ca50534467237c8cd0baf1f31ab77734f40bf61f64a4b6ae87aa4e15969db71749476691194aa22fd6dc888a733dbc473d091edd47e352c150f36fb93d67812f232ad1395b3e3c1bd1a1a20c0d44457ae94a6f8a873d0f8b5a7d2400f0785cfe05fac6344734f65b7d3e2296b24702f22e8e21aa98b2d76cac4f1bdc0da0f515a745cccf755141abcffc6df103b106d6c236d06d5ab4f368ce53cea593427fffe96bc0000164678d629be0b1b7cd96cb0d9e322db06f2573b25ecd964ff702237615a5270d73624e16c5896598da8332db05a4da828ae56891d83ff3656cce2f3238825992972741eb7c51d399b80e60b4139fcf33915e0d39a8ee4be6865c91a49076ff3c89862c955e06214c6e08452e59b0f41f743a0968506cf7e02fad4a3c7cfacf9f9bb5e7dcde5988c1480bcaa59e6f3c2be8e51d2e86fc8d87678d4c4f2ca9c50005b1e025679e29909bcc556f011ac49d55285cddb8025beb04f531806ef2e53e762cbbba17b6eeac7466ae70d24abc24d6d6d330aab14b048b7b6165a115a4810b6af39cc1954fca546db8fcb0902ee59b93338564d37ae80bcfa97285074893468deca89419f16e094ecb9a0cfa7c287a51a9f7b8f2e1d651137e0b2259a55c813040ec13d90b0677f9d3e7ddf1041e85f13660a7755ae40f315e64eb40ceda2873e6a2100298f00f79a4b4a45d0f59c685d87f058f813e348ef0232b4d72de304e047e967a249a3e3a00da09246866e155632a6cf642c5ba7cbded6f7fa3b14f44572215c4fc1302ab07c646f14324d96fd374f396a8ee6fcd7155e006f8303f5aeffa8b069ddc23ac0d52bb9412629f41b871e2a6acc7e76358dc4e8687fcd71fc569eefff5e392c60dd9011a67e9942886d3997ef0adfe527020509eab7f3ef9875ef1b41434bb08012c780159186a83dea71fd19c33d84e0b51bb8265837639eacecedf39043baae063f8db011a0fe05b1f7fcd062486c8d85175b90868e48045117794e8a43f5fce3585baad343feb1821952b0003ca8650e63d3def59db7886ec30a6491316cec072a3f7c70844ed4c4d6365b43134c9bfe1f620c1f1ff0108e2fbedc6474a81d8ef14febf23d14f1680f025f7de65d73a341c74b329a56c89bf49db18d8f12734eae8cf0000b5bc00000a573ea65f83bf9804231862fa4bdf89137fc057c1aeabb63cbc13781081d4108f8347ad45752df305706c9a4220bee709a17a7c2d4babfa72f37cc2bec7b62d83012bd5d824787a4d038240b3f7b37c770cead6a5a4a1855c27a7c15109749aca52e7c4bd108869d1de294c66c9fa771da84583a639a58883192507f88b309fa75aa921dd9375621437373a25d59fc2f7d9c0b9548abe8d96f055de826480000052de0010ac43570e83eca0157fc8d81ab2972254e7df6876f9e28a3aeee41017acc608ed8a4900f569489099ddc66e52cc9753a14f50869eefbe99b894c2162a0ce7189639c81559793528624e62603df6e8c3588d3dce995e7282ab6af9de880237f9826413a2e9e1291f685ef7726a0d9083bcd54c22b84dea806a283e271ae28855b4545825ee3d782ba77f2d9a43539ca9f4ff68206c9a2ee83cf7c57a3207afc00000256f000718d3494796b31addea213d82d04518e2982d51ffbc05bb9bf9d4d4182e41a289d95f4c30ad335275f021b0c4339172c8295af11164f99adc5684b4cd2cfc7f60b826712111214e8c994119de1de510eb2525b28fe4103b6ff5b0a9541e2a6fc7abfe9d3f0ba892bc5f5e9c9ccebc4b6a26097c72e454321f4682102dab20fa85bd8271b00c7227ab0ff19ba9e7aa444516b9c6100f107e958001f6f24ac0f3a5ffd6a780118d5b4e5c928b8a29debab6eb0480460f73364dd9d029ce6e7e01fdd62cb7fbad7b76816e8448aa070bf41f23d4eea279644c357a1c0222fc382e456542d0860d3cadee9335321a4abaabfc7a186f774d5cabb9febac9577f25b297fe6993a8e5dc0d73f914de001953bee869a08dc0cffd4a1b2e441cb862bed957ef6378717555cef73d19e0d57ce541ee3a75706da23794e858b4edc0f9147e2daa4b38031d000a53c00247fa46d3e7a27d89c42d9162017040abb25f9ee910811c8a9e6e1981bf833dc8c3a578e372922b41a60835b7868319dec11898416de17e04e283970a097fe503682048be4ce394ec7366ae831a8557ffe8a37aa420803fa8b695cc098866f78aecf5317e7feaba8ee2233b767d1fe1b9792e152f83c602bae371219f6a0fc991e05dce6f29c4c5c937b48bd3e545516f3b4faa4161ca01a801808ad6c15987fffff4a9e19a99fce5783ddfcce910feeff5277ef28bc61168891e9f10220a1ca2d1b502d05c18d079a05e90874581c7538ba524702a678d12f53bf75c5c07cb85fc5e18ab26bccda2f64fb241080ae4eed5f111d0afc06e22ed6a2a3828ac66a61b6dc140b6ba912f955ca621bacb846c4e4ea46896cb4eec454f22dac0f48f3a848cc3017b32f1262af91044ae6af2df8029c1def818f8ab9b9a2dd04e5c94c06f3132c660000292f0cd4cfe72bc1eefe674887f77fa93bf7945e308b4448f4f8811050e5168da81682e0c683cd02f4843a2c0e3a9c5d292381533c6897a9dfbae2e03e5c2fe2f0c55935e66d17b27d920840572776af888e857e0371176b5151c145633530db6e0a05b5d4897caae5310dd65c236272752344b65a77622a7916d607a479d42466180bd997893157c88225735796fc014e0ef7c0c7c55cdcd16e8272e4a603798996330000129780000893e98f07fb2044f460ad0a0fd622f7636960257e22edb44aa99f3599fbd7146f77d2e73c9fd78884b7b50a44f8ad273a8cf8c06d52a4241cca35ca0b142c30d14f464068a62849c849ea7a84e80b0da1dbc5316f57af79d23153cdf44e07312b3306f72d7b49f000cc7ad3dcb78b81bd300599b48e1298d8d3cc18b54898e8579bc89c1fcab7220bd3dbf54a2e31ae61f158f163ee26e0bc5064257d6487ad000b9b80000449f4c783fd90227a30568507eb117bb1b4b012bf1176da2554cf9accfdeb8a37bbe9739e4febc4425bda85227c56939d467c6036a952120e651ae5058a161868a7a32034531424e424f53d42740586d0ede298b7abd7bce918a9e6fa2703989599837b96bda4f800663d69ee5bc5c0de9802ccda47094c6c69e60c5aa44c742bcde44e0fe55b9105e9edfaa51718d730f8ac78b1f713705e283212beb243d680054dc00000000ac82acf0695dd8547ce1762a9759295bc7d7030cf85086c7b2c83e82d50fd32bed47d14a912e6f34272971a4ccbaedeeeca018ca65c071b6695cc2b6b2e57d4fe1c23d39d3448f74c4e41260be3cdcd30a929e8ef47d65ceb36b55f76293e30e870d48dc1e838b22795231d71cdc1cbb9443cda948a57f3422dbd80f4b9cae76875f9acc0f91950f437d616a1017b4f1e04890976312825a9c63b21ae87fffae4e00033dd9e068b2bfd1979952fd05379489a004321db0adc8839eec4edfee1b40c64bcc242007253dad3661c2e52b7f8aab174efddbabf7385d95b6f6c2a8074b9362fa392ffb3e6edccdfd0ec9937be098aaab489af407bc421b209c18f7dd7772c9bd3b5d4b21bd1e6cdac31fe1b210993c367305bc43c3e553e218306dcc4ad1314aad98ed3961f847530f578c654c97edbd8b59fe22f5462d30a079408138f0260015270001a7810255dc6b0e0ce8bda5b5594bda33a9779395d6e8b3bddf6593b13fa02aafea5f4767ffc44a533f8b56a0049592b573ac993eee6e93c18ec09f8fc136f14c1ef04aa3100c26ad464df3efc40c77f0de92ea4bf83945befbdf4807ba5b00030bf3e027a8d4aad7222cd299e2519d6bfea0b7df2177fa6ece0fc802be445d11c9d5a5e5722bc185c94f97cbcfc9837d380cc6c356933caeedd3a5cfccaa680000099380000aa31ca5f7d20ff6c9606f2660657f663520b85e89a1bac92e5e2f3ce158b746c4ee91559fc40b6a0e3bd1845929d82b76f6272360bc63b9a46558b9e2dfbd8bfc94b71a43e84811c2231129b0395b3751a95a12bc37c38ab58730ed7b24d14fc36b84aaeb9cea2b0cbbdbd9f078fd7cc941e98aec2853b9c6d9ed8940f276c5fa4ebc4e643fae781ed87aa89962d9da35252f9d79954c523749c5036c35ced8cc05c5c007c4215a944e7051379f105db0f19e14d92d1762777b5811fc184cc9754c2e879faed4a2a857f1fb2604331e0684d514a883bb9e7a940fc6e7e853d0ef3a7dfdbfa565d5489c5bbdc0bf4abd80f65b299c8803c093727d991354d368732fa08584a7ddfd35f742535fb5e3d2b8f04815d159ad17d7638cb45a15a52cb570420c4be6e13540124dc0d8efbbbc8d9053da133c301fefef411670ddc8a72a867a009f33faa2e003e8672baadc758a4fcda008e0d7a74f63a782f5a38c98ec51e674b6b046e43deaf4fc402da010041f6d3364a0586c31b2dad2b8a275ff06cf90dea699dc94adc2f0e0d37e53a3a18cb7426b0130f7d53ee96ce2e8e511050c31f2c64d9e1b7c1988ea824ef09bee9a874bd1c64ebb063d8b867041143a616dfaf0a18aa34ff3f568e42c64271857291f1d0575ed47e19cc34d7913faea0d8c7ab7e1df55e0ab71bffd317000041b9fb14a84355d7bed5887e857db5a5fd39b164dd72b1f3eb1aae60270f5bcd6b727388e2f44d4f340fb53d218d3b01739ef7719ed0efccb7e17cd16f41554b3c46fbe348f935a2471c02b305413effd908c59e69c484f2d88280883316671b189b6deb92e576489d2483bbc1c821b9412341bf27357312c0f7d5987a88d8abf450b71add5eeaa243899493501b1ce76745d9c43224861af55a1dcfa112c358000b8380000f615296ea5039f9f9a28127afc9b211bce002d7d2e0a19fa8e046d23e26848f8588aeaf172d6bbd8616f529e895897da60381ec2785da1e7e4e0c3d4114899bd164477ff0f65ac36e41c2dbf983345cd586160e0eb201d23b1fc4d603a64f2cf8b497d91c74e878a882820802b22a22c3a2fda302c786f221e9137f0f987ebb28e3c770a4e9f99eb68951de48e406109b9d405c7971122f1ca1c34c292fce664bf541c0001087d313a47fb9a4c5d2482640954f047774a0a6f96d0c52d83295dd7469723d407494fc5ffe6ce2e8a52da84de8893ff479330ad20452f226df463ad54ca9d44373f282834ac40cd0ca287a8c593dcb8bb02f9f07191f1eae59d063753c066a138fbf5c45b54b35cb75ba0d8832f24567e782064c9caa797c94633e54fe39d1ee62b2a9ba5e964970fd55c62a613d07fe80e9247d06be23f0597dbf2930f7287ffa60e000000404de49f0241bd13d165fc839f6a54aaa4bb272ffc6282632d4447b2f1ddfddd827678147d36e4c3ef9cb87da0b8a55f75962fa2f98b2cbdfb635e19dafaa8aba70c6c1ed375b663c43faceae298e23c89b21bc32c149a5cd0d1cf30e7b98c99fe2736ea00089981c8a912e1157e455cd8f51d2e53b6ac25bcd4c48b2a1b6e4b891b6294f777140d061ed29e81b71dd64eae7f5cc7ca22d327defa6f11173bffd6f700001516c73b977a572a71f1bd82eb3dcc929cd17d7394eaffdb04b3472ea3f5968baeaabe9c883ae66d24a4c25af21e0e2a17c7cda88c0440df15f155af4607dcf8d8a241fe9aa82072253551ab5178c1fb1cea9e848c452a4f23527137b71d5045ccf3b43fe2705835fc5eda00206568f1434ca9b49ff4b6162d0ef3678f46019fcfc2a26df383b92d099e8c09c2b40b576ceafc8aadcded3faa97d00d4af88277980a7b800003ec5ab5b30f2b36b87ff4cf6462390d9e9ecd9fde1359f9f0a0bf8b2471188e6dbc8087eb13aee68b401ac772783514734816bf833df0e043491cd9599ff8762566eb7d075fac3e5710222b8da8f0e773176e8dec7bc1e92dca483aebc0935752a30623c56494dd4e5eaac781d63794ae2fdf5c195f03379ae4fbe98a31a715a2c38111ab451c878792d667f6b294c6033927e5fc37af3ec97f7e4fa8c9c889fff4bdc0001779a51b6e0d56bb59bbfafe735336155f7d2d8bc085b82a1823eef082d2cd47b8352e22f75027040447659e2b574e81a640b4689df2150080fe198edc5bafe090ac6e9153d47bf368c3d2b8d79f47ce260d3e5895b24cd247e2f2841329e613367ff6725f4d291f362eb0e3e039761842bd2683abf0c8ee49361a2d7ff9850b2da2f73db0a7cec027d507c1242f91401cd82f604a905ffc3eb0d4dc1a9828dc19fadce00012748d140ce331f1e531440750145abe50a3bf01de9d0870465cec1d90952b62ee55253f25e200af3f0ba168f5a0604df4aac8d18e1983eb06becbecdb7358490863aad840db7d2f175fd91cc57d9d1fdf6c4eca353ff630a015399fc7e3638a16e973b42b55f50cf2c670f971197f22e2a312d09e32e5faf8506fd56111e08dcfc86db8c493c8a50a92f5c869be9f78a38da1ecf759e256c28193de4312e3a54cfd4e70016dc62834382cc4112e03ee70c0d4596834d80123435cd83a159a524a7e4ee0a92fb090a5333214be7fa9e2945ca681ea3d2954bb24b8d47206dad23ee42c7c163ff18b692e6c109b0e525ccdf86f8f70da09a48f79e70db25e8deeb50f2f10e7c58b3eebad89517180d5d5d2fa5e86d8f1ce76f3172dffb7ba72697e559b222178ee5bc9d33e29cbd13c7405e7d321a7d3aa074652a7da7bbfb4b69c4975a8237c00973800005147bd59ff07286e7042fcdc3b82e84e8f3e8084ef311fc7227d650fcbe05baaa15fd0be80c0b9bd682f21c06bf08d3c2a1a34e8b5a47c6e4fee8728ae72cf9f3d21eba52011eeb2506a05d3a1b7edff71e7c00c5c2bed6826eb811d1d15583bbb2a8c753e4db2609fb5c3ce2499047974c77b8b8a728cc280aae1dec8979f1ff5cd8f675694e1f5086d56ff26e8aba94f1a7d50632e58b2f932b2f3f1ab1fb0005b5c005c9bdb70be8f3c654d7132121b2d3bb33e7addb2d83b415638f979d5bb28a065ae8b3310b423bffd2f5d4a07596a99127ec8c1e606d375ce24fe48bcf35d807b4a66ea78ba91c87d510a089d0a9005b6a778f3b77e564abbbac9ef36c4d69f79dabbfe2194e50fc1e92a983dde91e8c310848fc8c7729d48031bba9be5c65ff93eb57dd547f243652f88525a077cf55eebe872e5d8da53045303e61ada3b24c8df0029ae00003aaf95bab83d2b65e4218166ae7b2ee79f403a8a8de2f11ba147060fe2a3915092ba0d516035902350a39b050621884f3f6b2fb0f65aae6ae9bde94921c9c360572d4cba802ecdc4386679342541200acab7fb5b7145884c80551250d4494a886cf91045a2719cf5407a33a3575631fb20dc39fd1cc2eeecfc2bc1d81090680578c8ea347936fb1ee20686c5ae5f9622b53efe7a3af334f257ffa5cd405fbb000012d7001f2fc05153824ed9c671ebd117a3502a87087484e993955ab3661bc6efc45921c3178acfe81e44b17210805796c4534887898370b44263f070391702d8a6f5acd4ed5cf540845c18a6fe3f79f934e35e375db487dfa6eb98b41bb774b3add9d6b4b646c48a076ab91cbad0b80c22535b80b230ba5a343dc389a371f03343bf6967ca4818b0ab3b52b8b47e07b26391c713325abb8cdddc93ad560e5b3790b40800000b638317275fa0676c8a49ffb31622054d5d5532358b1c8d14265e1fbbdbc502780ea0911b132b423acd4f50d592995cfaa4127ced36250cb4ffc72256031595339a0ca5819f6d60117d7d749a667dc9d4a0fff5ce2cf59614cd53f39084d69443081f1188eaebfccf0600397b37510428a3dd72595bf76cbcba12134172a04797f92ba4fa4e6c0e652519a0aaed993fcf2a0f84036d87d2c00a8e413ca836a11f89e28da00531c183f3afbc0e00e341e4ddc47a217dcdf4f491d573769c9f2ad79a45cc5f9050a3003fc6d8a03dd23c060720006a3b2eb1c44715e7ee41a085cb5dc1e18ced77a4e8b98d45fb057c47ceec5ecd102e0c5f4866bf326deb6ad1248dc34c007448cc3cd08197a52378074830df5d37184cf913b22f6ea736635a5fb174261fbcfa4b590009973c96ac8d75750b41139fff3e7ef44743a10f9ebbbe6cd17e8361e11ac2100258e003dd7d29788c2ab87cd96a327ce0639be2a1200069065c9e7e76066f842f0b979ca89c54cfd572231a6b8bb4d463fb7eb4e259164c47c0e229e7f8d471168bc43fc92271aeeca0a6447d23552ba9cb0bec03ce17e145071a5978804237862a76402681453fca7511dce3313d1ca33a39a35b26d70aa9bd0f7446ba712705a9cac2d44cf40ab17281bf96496d7c14cb98cb427d6d1aa5013ad218bc24adb35d9cca60016b7001faa0cc996f79726c182718214712c94c37386eac73c938c5e8ef1319dbebf8e63addfa78c0168a3bdcea3f3f9cb6befb0d9eb22cee5e87d050c7d22b9665827bd45f9f5edaee6a79cb163b4047b5f0c1e0a5e7fc1076eaf2ad161ca06561b3b7eb72d74304d24aa8b0441e79c9602b29bb8a5208d488774e2f10fcb1a23e8988a424aed79893e153b65328e74bf91b0999084104e0a90944f0cd62d84e4d66a00000a5b80000eec89f2e4d3735de2b57b08f717b5911f5a2822a5790f6ae87fbf00074a6af4875780ffa4f234bca3edff30604610cb8ccc279ab57479541d76133b4092068674da92b856470bf3d6b3f071b102d758130e07169c3a692e62ef8979d7faee26b33e6dfbb29e6ea3d84649f57d893ddba5bbf052d5a37726fecd77430471e3238cbd46fe3f10d12b1251d0fc6d6fa86928a520c7d845db618a6e8af6a7c58ec00004adc000000e2e943a116821054af7b6c83c3d59c1317bb4b66f4073359f1fd50f47e5e506ef236aa3b53b21ebb848781314729aff44997c14f3fc25dcc524ebb6a514b8d04e066adcd39e6dd6c2702a2d274612f28167a8955c9d9d15a3701abbea20c9819c6acbd536dd016597699ee9392ffd4af0217798a460efbe97020c5b8f5cc263073371eedd710462f24f7ee8b2413554c7f9db6d2a138cc11c97f75530d3d00002d4e0af40ddc8f0b5b678cb6499674313e0d7b7db7891575fa82a7f2c3ced5e3f88a037976b1368ee6242b7f249cb3c5534dda06a50e6e0cf4bb547aac5f293c1045a0c058cf53cb27d09a42f6a3c451061346a824231f9d87360af87d20d4e31ee04badc25b7ac23a316c97a1dbb134c4f85639c33bc1463b15611e71e2376c6781121143ebd3277dbc0ddcd7554fec99153f1c7fa426e7e9a75be714a01514e635ffb9ffd4a70563eabbc0e77c8e3f460b980eea3c997d082184cb6a0cd9255459b98ac798da2cdab289c5b3bd6b63382ff2156621bed40463a9aacb371fd11a442357969f413498d149c39b167f7f91a192d83bab9617a3a679ff1afee047f95b07db14bcddb0b783bd2dffed96d3ca575e6f7230a9df03495edabdc88817b4b1b2d5e9f198a90d0e5569db3a5b0a47bd96bd9028a7f75445a13fc62f4bf6da9335e775f3b33bffffe95380719ad391c1bbf2695164a8fab4662f9b7faedc20cb9a2c7b4a68567ba94f2f454373b5c4d48176cf4275872837f0d3b5d7cde36dd54c2cea267b679fe18745c3043595ab11fafc85bae4a0c82a8a8ee4911e15af57c76bf641ee1c3bb9a8cd343d032b648b5989b70a78fed791170c46c4dc80ba8f75169caa53abeb6929f572dd5f7e38f0625c3d4834760c93021347595e4f51c5e02064dd31e62c34160f3a60000525c038cd69c8e0ddf934a8b2547d5a3317cdbfd76e1065cd163da5342b3dd4a797a2a1b9dae26a40bb67a13ac3941bf869daebe6f1b6eaa61675133db3cff0c3a2e1821acad588fd7e42dd72506415454772488f0ad7abe3b5fb20f70e1ddcd4669a1e8195b245acc4db853c7f6bc88b8623626e405d47ba8b4e5529d5f5b494fab96eafbf1c78312e1ea41a3b06498109a3acaf27a8e2f010326e98f3161a0b079d30000252e00002a1775231c598d286fc9a4b5bf4cc9c0e7076a2d9914c2d872c93a5e71755ff3ab292fa3d215e353cd58d15ae8d55c50ed37a82f701d867f486e1a60aba75f081da846d56bed1407aa956e1ae18d1f74fb8535b14add2f260e626c41bbc94fede815151b783e337916cb48dd025a0fc4663c6f5e6471a887d4e996bc0f34c7eff4fd3bde11166c4c2bceaf787737235cdb5fecda46567e6913270356636b42232fd7368000150bba918e2cc69437e4d25adfa664e07383b516cc8a616c39649d2f38baaff9d59497d1e90af1a9e6ac68ad746aae28769bd417b80ec33fa4370d3055d3af840ed4236ab5f68a03d54ab70d70c68fba7dc29ad8a56e979307313620dde4a7f6f40a8a8dbc1f19bc8b65a46e812d07e2331e37af3238d443ea74cb5e079a63f7fa7e9def088b362615e757bc3b9b91ae6daff66d232b3f34899381ab31b5a11197ea9b40000018d24fc7c1c39689640fea4931f35a7607db84c07045593d1340f5d0838b16943f6e67fffc3db7aef01f1ef287e8443a12877ab9ecdaf0288587094cafc9a954938a7f6e1a2bf2e0dfaed79e74892d4d4a2d987b417f6744338174ef712e5db1bf71a2ce6f8509bb671ff4250a0305eaa4307a4e82da1df280762f3910dce35b2ca75920d16746a48f4a510a71413b58d9ebacbe771fdfda399749923657be7ff5c9a000894b07779aee58873d5103e20907fb3949f258ff650ca3291c9ec897ea21de31a3e5edb39d821972bb0f728bb3539565156b69a90bb0ad9e77638386f322747496ef92726ae1a3410bcc59c147cb0088dd2f8bb9c92b78f4186b2f6773868b3f1ccf09b55c323fc9144b5e4a0e0cbc8c9eef16c57ccfd2b753a7888803a9c87d4b253bfbccc208539c368ddc79dace9d8f9729728c282ba7082be6b76be7fbb6bffaa4d000449f4ec25613cde32000537ec7440022eb3cbe78e36433911a62054c4add47ab8a3099a52ae135de78630cad0797d7e3700b1d4ec03381129b21b8e6d43c3afd4fac099689feb51b6d113aec560f73845cec7d55d81d6531dbd330e923e7127d67f25b2734d5233f0b4c334284c79b1935738c9b4c29d696b74e4f081699779320af44298b71622b73e9af3f2e38da0ff009ff44076594a290ff6a64f9ee3867fffd326803122c59a0f957f78626bddacfe1b9b0c520359c4053098a9c539ae2fc5174d9ddb3195aa519b2b395db78c0902ad35ca927b37d926f33fff6b33d57906a58b77e58c9f0106d647b6df67225cb5b9bc9fd52817945d4d38db12cf94bc9742eae2ae5d35661eabcd35f2ef7dcde5418bb937913f205c5a478a713a4b2fe9f075de666c230f2846083de9770fc41e663946efc4e38869c052c318d3cbd730395a2a0b27eb8b40189bd03fa93f3894398450fef7f80e0310a3daa6f3a69e911c2b6166cfb6e5df5ef10cd6dee09a91731eb93938b8c2fbdfbffc7a792aa97065cea4f4e9f13b761247fb2f956541466bf5685828703e2368d317f6fc18d2a545ae46339eb8bb501828e62e310ea0c578392168a93028cf45480f6ff578b1aa4d7f05798a8de2d2b34b91f65d67f983f316790a6db78d207aed88b245d0c353f62854e2bcbb84208fdff545a00000004619299ddcbdfd06835235d888ebaba4509c36a5ac294e875dc68dfe71ee10f70c38ae55bff16228485f58fc64d335f00bd8f8fb64b7868bf134c16154bbd00a9520aa38be3e40b3f8aa2ba9ac9a7a3bbbfc73b28146d6f336fd2659153f36f22ad163fb8360e62db85d979b0ebf9f841239f9fb9bdb8d843d7a8b3da0fe58efd2c51020c6499816c5bb990a997c10e51ff711017e2baf2fc5e9f48e47fffffa62d000000094ecdaece78a90ba058580c9501f5ae0eb8fd57a1d2b52dbadb788671cf396c7496a99fb8a4dce1e8d638029b004613657c695bca350ebeceb11db3d7becbe48b4a95a13bcdc37cc3469030542f58e38c93ba79aa086856d639fb3679933cb4b5d6532e236cb723ae0829c170278d13fb37e4995368e66fa6b764e8d4ce52b4fd98d2074564ae1e6a3c6373c7aff566b7932e1193cec4d3d3ca1e80f8f28bffd7068005509f2d537054ada0d668ec083bf58e1932058c4168d1963ed916aa27231de915a20be86092d6455a4f5fb432a96a2f34222ab7a51375c535f34b75ce491018ae101a27c6923f62e91098b16dfd09f2f3f7e5e2daf34f8c890db9c01f921555b8d92662eb2f70af97ae6a4d76f18fa933ce7c34cd77119f9455d090c734f42d7bd1ac0dca1f836beccc931cf50fa0d166b422b7aa78cd9c6c07c6d676a2639aa5ffea834002a88f668e7191651c2eadac343666e2a4085fae4b4220145bb5f2a56d3859fc5dda100b3ba6cc2f9ec733bb1ef3b7b37499269ba5191843027e4bbc7db51661e2992e939894b45a693dcc09b99cc4a5b4bbfc19d72c3bfcaf1813001abc64ff6eeeacfc28bbdda734f7ef532c03cd9d630bf4ad25f29eae4cadcb90d1dc60985ed0788b66625994062f47e49b965cac8ffa44673335ee6b09cae34a0a3bc75632fff4c1a03533a324791965fa7a86dbede346d382ba2cde7a67f07e34a413ab00eaf435cef9c0243a103429966c1442c78b248a8aca7aee2e19a0f6fe1d714e6c37440e634279bcca8563e5dcd63e71dca9ab60763cb50eeab52a69ac93b2913581b78655df0f099425567dcd0803d9fa2c41475c213d40d7f187ce3b01c31498425d692fc7e2e9f3998d6e89398dab0a1b2dc9f7ffe6c01177da79650db5e85f456d9e1c8b4002ded0188441983cfbe16bc4dac4a52d82fc48bd5df0b3fdf18fb542925ba35b5e49cd2d54874b4542b1cc9abc48a8638badd4f3334964466a1f14ba8ffb30e8c68422021136bab3edb09edd0f7f4511aad5ee6f51a79d9dc4267f20144326a4c1200c5b1bae99da118c2d99655f48cca75fce027c16ba2dae2749ae78ba10af344f823b274eae96780dc18a85767450efb10edea89c37cbaa70ad67a255a14fba22420500014f680106ba0946de7f5e8f68532d63fa831f2193183fd6a773c046b97a1e3a49dc1c919d62147710b429158792d6130495ec46809451f2821915fe7557a841c907b06cb03d1ed55044702139d78e43fbcfe3d70046e525328b621a5951920347c8580cf5c494815d26977f26b355095ae7428d78c4ad3e5cff0c7d69f3215a6386c2ff2f9514dabcc31ae291200d874f4f409f1d4bc5e8e5196cf56e90e98f20f55d5ffffe97b40001edb25cb5526fc53fec8b96e58e66382dccfb214b87195353a893c0dfc4a53e9cbc2c35cba2b2c346c8ef50cebd97dff9d465cb6a8cac7038b5a6e29ed9643a360115f89e91ac2a56ee4281bca956faf9b3e3bef427e3b76097516225e47238bcb34bed95ecbd6e9629febac5199ecd381bf22c3ed2d0689752e2cb75bc0042854563e4c7f621a186ec3d6b8da780d02f11fabcb5cb19f56797ca200a175dd7033f5b9a005c5ef1226458712cb9dcba31e0b2977ce712d0104403abdfc698b837029e3e0c43f7b610d41c5ec6c75b7859578872206d1a720ce7acb0b634a136d230e1eccbcb7e66c22a122689e22c511d3c098f65cf84dbef6ed23afb6de1574d2449a3e1d3ec185dddfd821877ba243372f30ae0277ecc747c850f10b61e545cce1347a8fd666db62fffbe8383874e551d6d89c5232751bae22ff6bad7cb697cfa76747c2b0029cd00003d5b3ced39f99e5d72857e1e14b02a3798f34bc64fa52388fa1a521f1731a7ceb11c881e549bcce17e1cd8ff253089d67a58bee7ba7803e2b69dd2ff9791028db86c72d03372a1a3dfcd22f0c54c70c9db46be01abde45d2d641777296bbb83824661b87e422914ff3cf34dbaf9ccd8df2c3d98b8f718540bc54ab0fab5f52396fcf1a191605753e0aaaedc1d14aeb4266294b8cfc5c14c54df0a2139b87cf000012e68016e2e84e87d8cbbdb34254721b594478821b49bdbc40d4743c9b67a1bacf0cf7b607c91b8bbc91bdcc911aa84c9517eff756c85a1fc9c56646ae260f66eff7b7cd1c3ae8614012367c22809c4655e16c22a4c33511162aa9fe818f0e6e2d0d3619c98fdb2a27f5ee2cc13917f816291a84cf7093b8f968d74176468eafb70043e8fc64581002dde5e5956ca9125ef3a38c548555a8dfd15a841cf0c7a5bbf31137c00b6b400c022919ac7f08dd8780ede9363903d0f51731a70abd21cf0afe105d27eead0bc8673e85f365625eeb5df2ba68a1a1f1daa17d8c68182e01bea413324a1de2dc7b71b09b00141807762f8952cf2d31aef642f4c4c473856fc6a477141dd01a17863b70ed73962f359def7352ab2d1f03b2275b7b0e147e6e0c595b22b53db64b2fe87a937a302b61ebc00a9ab8cbf622551a1e2acec900bbea0143eb31ad1f24c3800535a005f9085a3cc95b17e7f78237a22b5d753121a97d0d4cc49abb5d055b524d2bab3872f252a6691ff7d2437422d7e0b25d37cf14d812a03118f295bcc071ab8264a4c5031b1be51b23d86578a72b0d50a02faf735daecd432e80a7f7a9679b18f70830c0a3f9bb64aa36c301d83a67a4a83a8b46fc173b659c03cdcb8f1d7079df99e32efab0ac93e6aa63fee5e974078af3c878e5ba67eb2b069d74db451f64370680025ad0000325253afb1c65cf68a792f4ed66ee73b0cad2a18ba05922c169f62cea067b941d9ab05539458fbb3af4c8711186e31627f64bcd380d4fcc530ddcbc0d84f06f490994648a1de1cea19004d5483ce6494661e729653f456b1619d4870e257e51e22682d030adf1c375e04fe9293f1d39e7f1ee6c9ecb3509e58b9020d62511d2a481ff6c0dfa3b12a077f0fdd04c0740d50cbbb4ed83dd21806eed4e478296a000016c6800107a533efb7bc76d3d8f9238b7e27df45ad0bd6d0c575774f41c42b94695f38cb4773705ef1b1aaf10052e584242189cfd13523a852ce82caa651024be02e13be2a81a8b789e7d9c0a32334942c8ec961a70223a3fe48807c787201feae28a5d36405bbc642352badccf0268aaf53fe041c7f20803176af4740015c12860beb675c436f8ff92bb15d95a181eadadc56466e9fa4781360ffa3ba4a12258e758b7fffea634000c90f0ddc72e59ec4eb333e6f1643689fe14e904e28839c59d2fad09f6fae65db2ff087e855eaed6539a1d94f30a73cadbc540dc7175520d14e363569511c594121f1bab124f99fb016b6f30a2eee1a0199fa94dc772d8ba83229055c0b9e804ce3613867c24890f967b36335b3e75a14bb7b682391e02c77c36ed0449bf77fed22c7e9111d5e9e3f37ad53edeb62989baae7520c29b7ff2e20e49218f1b47ebffff4b1a0342d47b18f7e1bd6b427b2e5df6af64ac9ec74fac261422b4defa54fdad0485273d0d334ba96e9aa8538cef7122a994fe8f76339a89472f20c3cc42bf1643807748cb5baafbcb806c34a6c21daecaaa6420e78e01e3b05156c19207efe7eabc0aa1c53380af4823f4e351894c0ffb002239544a350ee946f38f8c6bc49db47461d23e0228c8eefc5c265f7d7d3522cc2991ff67a69dffe7fd6fb6f984bdf33eaa219fad6d1176042b913b00d3060387bc64560f6dea31cde430f1fef027fefa18d52c4ca90b242fda4a81e4e038e64883b62b1347c740ab0831e81d3583e3dbfd2ca3ab33fb059fd4d360e645822bd5ddd2e04e3c630d3cb9b0c9b08833af3e22af93d5e834c928ec20579ecfc25e6102f5ec0b447218397b002dc34b875c00e30d4fa70d643a9c610eef7d9f80648f4f5912ba496969fbe676f0021df1ddc09202753bf14f90cfd4b687cac60b1514e521c465e429086e1f4a96fa108943f03a04c44c9ff519ce24bdc6dad651acc587e438fbd5b7a41fbc0ac4c0a8f26dfbf17fa7929b26f701f72ece9309ca408d5afc4ae002047ea9e1e16a448e5eba150c67af6d3f3b927cf51178dd9b8c1a7aeeecd5b4431d38c8504a62c78edc239d5256c443879d3da53637177008b38df593482c15e06304fd5f81a6071426f4cf22d2a37495188dc5b0f1ffffffe95b400b0b5bdda03a5a17488b780cea68752f3b673e8dde644f0d2610295a7f2454d3ccceb6a01ec0705934686801e405c37651414b5e9813831c0914aa1b5c943bcb7e430cf534ed2c9a28a121c7baba8e6586bf4cb0c00e98bedfcc22259e9f443273f91e26dad44ca99b40280f6c384ac6627b5c2cdeb1f4875f4487d3051efb72c49c44e25b822d62c8c9706cb987c50634904a4ea1bb8c8b4beeafcb99263ea7ce7ff5a9a1ee9025e8ecb6392fa2a12a60369c07edff327b39a0679bcc97f3a3926791fbe3549286abb5903626d514df12ab862c45480244f1d20e46fb0fe4e992e3de160089b3ba6ac16f84b2404c880746b8055454ecc34be6a8e9f9bbbd9703d62fcd9b428d039576c884f9d7077b1bbcd515cfcbc2f4a58889eb7d6a8a76e1a50fe05d00eb68d4364a8763de84f8689b312415cefee3a4299741c9fec3317ff2ef33c81ffffa94d0f748f8459e63dd1ddaa3bd730d453666b115cbfe3c467b1a7378648eccd9549fe3c8cf977eda86bfa9b85171078a435cda5f76e7b5ae11e60f34a54d19129a9538cc1d2dbeef4d191908aa03831fa77014be648763f81a637b49f5bd23dc4a923a54d98296398211d953fc30119d5fdef1b7dca93b30ade829fe79b6e6bc92a2f05e1172bdd86d40d3a52a4260006b26227397315527f0a252b037b21069f73297fffd2a680001c38a6392a8c5cd8a450dc722d6f946bff7d5e8166cd43ab1cf88d2e93538c0e1b7b71e8e0f73c1c60f1ae9ed89c4cbe7ac5a099028fe34002c960d0917fc42531e8ee5c9bb941928253c37a5cec5d5a1eddcfa18b08c73abbb048c662608ca3c177743938bfaa74e060cf98210ae3f2d5e625948ed5247d1a2a55a0e3936c01a215c8331c021aae821b1a6aecb098b080718b5a1edd4eef43fa22e20f2c3000000a4b40000e1c531c95462e6c52286e3916b7ca35ffbeaf40b366a1d58e7c469749a9c6070dbdb8f4707b9e0e3078d74f6c4e265f3d62d04c8147f1a00164b06848bfe21298f4772e4ddca0c94129e1bd2e762ead0f6ee7d0c584639d5dd8246331304651e0bbba1c9c5fd53a703067cc108571f96af312ca476a923e8d152ad071c9b600d10ae4198e010d57410d8d3576584c584038c5ad0f6ea777a1fd1171079618000004a5a0000000048385a31041a089031202cc25f15c312a0467cf3e880e2c22e63bb18f67aa7dfdef4103654048822109ba41b2cdedaf15cf7dceee5aeebf5037b9e59b251900da317c3ee1328ac88db48163bb5de1774e89d35d638f42213fb440235abe02f59b64c3ca70de01435595b4d99be97598b0406160fc230f7bf4e28f9ace9e2f0dd2a689ebdb6167cf6037bfa8225d423f1b524bf6fbda916db94ea005b4037ffae6c00000000241c2d18820d0448189016612f8ae18950233e79f44071611731dd8c7b3d53efef7a081b2a024411084dd20d966f6d78ae7bee7772d775fa81bdcf2cd928c806d18be1f7099456446da40b1ddaef0bba744e9aeb1c7a1109fda2011ad5f017acdb261e5386f00a1aacada6ccdf4bacc582030b07e1187bdfa7147cd674f1786e95344f5edb0b3e7b01bdfd4112ea11f8da925fb7ded48b6dca75002da01bffd5360000008bad188d0b3ea0d81e224c1e8d822c4681707ec7459f614472a7e161258a32e4914d4d0f3a38c3b43009a245378eb244306ef7d25a96c19ae867e77e00860954fd976373cd2d14404a21aca958f8641e64675a973afaf95d8ab15b0278ee24408c9120cbf63c892091b8b4e2bbd66f1f5ea964de855129d9712ae314cf58e954a67b5b4908c07fc311d0dd431cd485cc08086d455ee4d06fb98cd91ab40603980b930002ac430190b27b87d8ef53e6ed3040f74df5051464f670e179e0579d65903d660afe217822670490838610ca984f5dfa45ca9e8fe8c6042c455387c6ac89a3a563fb11fd1c6c6b98f91dedfebab0e7243f2f7e8ab168c2448a9e5e0686293d2d07ddd4cb07feaed4d4260fc836d02a5163f29a77adeba15a5c41a1882249381612a06469f662fa2f96243a0a40c76ad6a82461bf178a6848125e8803cd659b2fcc980549800150bba6276bfa71132c343d0207ff2be4a5d0f427ace848c6909e85de99cc254dcfa29b11663b2112f76e858eabb9d5d12018e7986f75a9b3e763762ae15a4f24a65ba9274b71070754a41fc7c9df6447dbd9358848754655edb339ec816ea798d7728c433504ba4579a1627af3ae74e12acfa8a5ccfa294d4c7e22bcf99dea396e28a6f0a9ba41691bb1469f24146aa9376bcb0b5d3d6a7a58ce331023835119800264c0061f655551f65cbd413f27e487cba5f0e6c97fea8dab70e3d0d286be032611b518481fcd39b962b1e7600a23ab170a26043fb333a4875444175527897332438408e787aaf3d90f72a95452a89862b491a5a65d7ccd36363deb49b638bfda749871486665b3db05eeeb6787d1a55876c589a1c9a8328a9159c515737c2a42c0da943e552c2870d1f6550955d344543b49cc6210bd40fea05766ddf0e96ea8909a0cf7fd7160030eecba824dcb7c0e16a2687a6dc9d4c3c19a3193f800dfcfeaf68703927d4c0a91c07d53eef929179000aca3556bf888de53621bc8042b40d31ab2acab6043795896ecc5e22d941f42e1a42719f1eb7f6dfaa88e62ac16ff7690f2b07e4c41cb13f820f862ea8d1ba07ec2d94e6592a9c20b00d75b85c76c34de06291236fe1c319abeae7ddbc81edff5ceeec205a444152f2ba7d9db3ad182c5d48689db66127bfea8b0000062fb3b9c8e408e007b6007bafc58af60ece0b423461da08d7598e5c17cb2ad1cf80362e1521faf4e6f501564704bc1549b6e9f593ba77b1893cfc27ef20856e7098416abb7b7f71d13e7e8ffdc2f56b67633ef755bc253a82749e8d4c84b711775bd563d7d031c512b6a59dd87eb892caa7f08fa027c835da0e1cfbcf0e8373fd590ecb186e96ef8ffe775afa421a2bcfaae6bdf31b700d14df4284e2416fa00004c58000d2eff361162224db26c6c45b2cf072721446013cd413f812d9db4a7c459634d283c20605afac6c1df6f2dbfef172954087a7972ae71790a94f9df8199674ffd2cc19012a86900ac61215930585b7e518a242af6dc3e88bc6954e2c2a9281263ba8c732756460cd10e9fe7e287aee879c0de801a14c621e17bfd538a26f4f533e1affcd0cc824e05ba1a6ac438c9b929fe5efeaaf94867edb243d5abbbfb099bffffae0c18ed3a2693aee9cbd8f0d443ee0740bf84ac89f5c6f37b34e3185844193d7b8cdc5c5e0835765c562e3ff1ee1b3c73b938182733e8ca2f90ed9c74959d577d280dc0f9adcee2a7da3d0b8d2f91b61cb5b803ef76244434ca3a96a808d330130518e17d163287562cba56b56473a0c18d64e02fce2ce4e9f79f3f15c0cd38878fc4ed3a1dee37a68737a9b6cde03e0bf1442b8258717ed5dda03c79c1327abaee44c78015060c48b1b6d8f2cb09ef7b6b96146ca7653ff6a52cbeb58f099b95f6aa36689d418109f88891f4516bcc870850d729edafef72da77b9293228d807abeaec3f273a8d24142398ed24bae4397306ef110ba6b591803029dfca90d2b932a80c1e54bd80023e640319445d4828d7384951db341784ca599083ea5c86cddf99de65be4ebdb8a7609109f056be8e082caba7d5f2e70f07218661a72c501a12823452ce82a2ca00098300002d5eb201de94fb16464ffe86f2ad896b81b18787830a73b94a3d2fb65bc057b3cb4c4537e7016a3247ace7d8af8ebcd4ae319250af12e9d1d6c7f2bf2f8b16ec86cdb7f2c0e23eec04c8e02eb93c0d1987f68d7e180f76955af2b8929713f385f71484409c0e6fa52fb8d69b59400fc58d1cb61a4aafe64c04d6599519e06b5f51c659f133d5a3518205b923691415e47ab84ac7e7079c0de1d9be47f60ded1be005bd800c260974743d620b1a5cca44fa4e1412bfd0a7fac552b75953c4272293e8da85150ce16682911a67b0f80901ff97d22a55158c56b58f173403f62214c4001edf7dddc8ba630fbf27eacf748753abc81f38108b0a7a5eb4dc19a72a1e5dc9350e14766be61517e19156d3b94893a2963eef3b140b2f9613732528ebc99db8507c9ac8789f7c8ed95b32b6cf4625a7c181a28a2cc5b552b8e9a0171ea4966956d5a73ffa9ec00000790e0dafbb7790c2adbf80f3fc644208185afab2a6ed05c3ac041b88164e5a9ed0e4931957216a8c65ff1bcb9f0cd1ffe94a341018f39e20286d5818680a884ef5c335e7d42bd5f9caa673a6903704c7ad0bfb3bcdf649e05ebfedda5af06c84fd25378384ad8e25eddb460f6ba8ab750f23bc0b749b1b358b344aa7e232e5787bf55b8d1e53084c9ba082a97498aba9baa9730d1b254870a33f6a78ab563000012f60000355df2f48f3d999e9097db8ec2214a4b8f6042499aaddc6f2ce5e1ae4a7d713c328fea3180eef1f0f7a6171b2a7bf16ef57486c6da15eb1a493d1163c5bd0d019b2dcbf86a58b1b6b42a112375e18c2fe401bdb9e32f8ef7749387a9e4d38f07f520ac1d83fe6e3aee98872dc265ba883f72b47229a8c696a3cc2e39415f7623c5652d5788b39149e3dbba83daa08f9a06cd5f83cc3092d86e502fffe7e98d7fffeb731af7498c6c5de9a189390d3531d575b59d9b3b5b5f68bbaec3e3506db0453a8db3b957db38a8581ce01c2e72fd7c88a413488291e1998d4a77d4d8c147b0f7043d0004354c59fd78e64f09f9501c6f6b8bef91defbd615ac21b60c1f7349c14abd324eec4c8a67f5fb998440e10c91aad72618fd48f72108732b6b145f4a7723b77c052e2675bc7166f90b3c171ed6323f50e709882ca3b344dd373c921edbe8c77f33f5398d4ce422bf593b38919fc8237351cd245c970618cadaab70cf93e46ff84efe5006a210470b7f7485383d3165a4db445dd232c13f7c2136d1b17feea48ed358e62b694a73049959064660943dcfe558158aa43ee0b3d323f88c6071974e1015c9cd5b3986818ee50ab4355b52ed0c1772364cca439eea3aabebfbc8d28ea35c00ee6db762109471b3a3376f34dcf909b407fa19ab8fee89260edfaf0031d47bcfa2cffffa5cc0000b840dbee9de67b008c0990308c173a3d7267c21c4fac7b4ab93bc294a3b41d876f027dbc41a8e32fe280352e6ff927899b10a42bce109ef6de3050975fc06ad1a7d63521b46f2ccc41e25923f5f14cba898a9231c044b045dc5963d71ed263f6f2c3795660bd478b0b9e6e86da67edf01dc1881bb28d8b8ded635b85da650dbde955a7a502fd172d68e72ef4d259974fde8d78902c26059b57b83fec9db559000016d600cab7886cdfc526e3da4ab6669283742bcc30922b47e879e6ec5acb81c2b27bd2915c792a76425b70b75316f796dbbfb0fa7431e2d821e98bf14051ee5c7f1f1056b9fa71762b64d05800ee857ec6ae8804fff92e7afcb1b5f3cdb4e098696978ba9640f0cd4ffe75a9c67e253b5364ead8d910b0d98ff98b12c902f3fea31149995c1b870c19a1dbf437a745e8749fdfcf624ef8738c0f6c4cc10ee7c2e7e00718680a6b0007e0da6a8d65d5cd7176bfe0b64636380712af37566fc15f84379b73f12e2e6128878256a04843685cbf07bc2cc0ab423c6a25f4249bb43b37a6e2a98cac5c3245172263a48e910a62c977cf93718c15f41fe1707a0ae6b5d77d633866978ca6b4652fca003dda4cea50d2fc481da3d765a4db55caaa5dfb5712cbff2f8b8848883b1b73aa6aa9a47ca981c1e188a6863304e3d9d59d3f6882879a2cf9fca75c0d0004b5803487e9a91220346ebc63c12fb6a849dcddafd270d7cb12e01133e58e0a0778b00c29c860b78d7de4bc94aad74259e538ac097dbfb55a19e678178bf31eab29669c857c246bb57f0f0a94512ecf2ac2275246a97e422ff855a4df5eff4aed6976c91819117f485e4ce9c011dde025bd0089e045c0aaaf9bf8cc65d0da09a8fd78f78e8ae5b5ee28caf0e715382702d83fd1f5971c027ad0162595df7439ccc29a4b3ffad8c0e8a754542655aeddf19941d4624cdfeb4f87ea89866ce7cf8dec76e13c547e57a5d0020175d222e862449d197efc36af349f61d8224eb0f6e14211ea87843a7e61740463e64f146d446eecb38853211411ee3c5f4f19cda6109fa2748dafab1a3d0a578ef0679d91b61c174d5bc0872a24a738e55222b5dc104430970faf826a3a7c6614195dfebe1f624bb5dcbdd6e1aa6e01467b4792f59f15b0067e1f8730810cfd4c605b7f7205c0223d38a3e3308b9eac96d9b0a3b063847aa84481dd9e6eabb20eeeccfca9a21d98fe03b0158661bd244486f5aba07ac6102fc46c43e27cd7e3487c6cf1a4a670638465b38f1ec5a5128aad6872d375c4fbd666f54712abf8341602ff004d4c499b20cd88083dae7a2974446223f47b2469b9f0138ac0e2a6a1c7578140d06fe9505afbaf2925d3c389d82e83b7c387a6f7eb0b1ebdceb633197544defffe963006a9f252fde7b06f0a5fdc8b73e6ca754dae948c1d37fdba9a929470a59862a29741b4137dbad2a2ea68f81b57507a9548bc3f42e3bbd196706cf9f0b5fe717fc2b475106159bfc5d44bf2b18c120422bf5ac1d0ed5bebf6bfa4876eab9e513dacf8cc4df96d868d792ce45cc77de6a8acdb2ce52cbb1a5e196edc9e8f6a08eddc9b370f4944d35e3134aae4ee6737eeb49f85d396adba6e81b66048a917a98d1f5b3f5ad80001d31935d52923a0f57fd3860613208488b7d8f0fdf257ad83902f5ec0bab6eb22940605c1ef4ef8efdfeab2f1dc2e5249783ddde0d55fa5570f089445ffdbdd9f9ca7db54ce2191b9218ed6c4809ef6f87666d36e2a0521ee87d893552a79a767c811c8e8f87538ee1cfbc9705cbfbb4f4c4d83d9cdea6f16ca2253ccfe91a00118b60e52b085cf09e4eb1e2c22f80ea9e06c4ba780622fa7faf370ee25162effffa96c000ac19e6cb8a3ae568278e0626ed0cd62dddfb0c391c329f160a7935f69ca48ce7f4b5cff871bdf426cec4689b20ac58edfe506b71df71ba2d18c9f2939ed3a51ad49976a91b4056b6f89bdc3e0c94ebb4ca6d149d58e96bf4780c4b379620dd61fe01709f8096a6e9451e66ef19d69c3a7095785e3086efcadf23ef371d8ef0b729cc650fa3306ca7b7c9dd7fa1c86830d567e240a302a4ef4c8a3eb8fed9a7fffffd2b6002fe25e7d21894f91830704cfe86700de9a880473fad73fb6e8fa537b7cd25be0c353e1301211433197ae37eb6f507b26c5ebee30f3713076505b19f1940938c9911a5ae21762fe8d2076e2829801668efa885fa09883328c2c1aab641a9f20793f84a2fd13b9b805ae7fe09e98186d983b14081a855fd5f84a3c0d351486da1d645ce5a115dbba12461fa97f062ba9cce55f5e874fe1c7ec99e1b439570c395fffffeb5319fef5c38807d95020200d78d80247832d7114332045f1a839efc5f6f3989e49b08ea1890da9a8d8a0154ab607c7833f15f417db7b89f6000b721a043a0ed6f4d4659ee1a9d6eacea15c95736a7ed32b0fcbb624d89e93cda832183920651ed367148f7227525b14a52cab010d8efbba37e32b3e189a0535f3e109bf0c73a346a3e1edc9a9cea80fb07d7473310c414f7cd92de075f91ba50be3ca2b1dc2d42366ed0005298d0b74cef978cda3d42e048aebff9256c4d104f9c1f2d0f4099209b66969be858dbcd0b0ca059e0c86dc92b1cb15bf72e00236a68f79d0fdc97be2845a7a8370ac4c6514b97c9bcf02bf02a0337e1355324ec95028917e3034e242a04648bc08ca952319754dcfd1ffdc06edd9348ead586781355aab0b3184c8e427644798b5864b352beb5ab0b7ecf475676db631de42cf5a52a4457d0518a28087d9164f9aa886800254c0b0b9e353f9805861d341e85d7d45752d041c67adc93fe7bc760aca210e1c71e9de8aacd620d39244a59fc8e9c28869eb8dbc6b5d3b669e454f680063232869f5b190f8fc3c333c3a951923040a0d0d50a7eeabe3dcc6c7045d4eda8b7331b9aad5cb535412e8829a4c9cd49ef059039f4fc614731346560941995da579094b75949b7e6fb8535b9a91f93daeb2d826ccf48ed9e8bd4581682108742d389dea7ce800014960585cf1a9fcc02c30e9a0f42ebea2ba96820e33d6e49ff3de3b056510870e38f4ef45566b1069c92252cfe474e14434f5c6de35ae9db34f22a7b40031919434fad8c87c7e1e199e1d4a8c9182050686a853f755f1ee6363822ea76d45b998dcd56ae5a9aa0974414d264e6a4f782c81cfa7e30a3989a32b04a0ccaed2bc84a5baca4dbf37dc29adcd48fc9ed7596c13667a476cf45ea2c0b410843a169c4ef53e74000094b000000459b7dd034e966b5bad76452c3b56253de652c138229caa74d4a113de4057dd719707ba222427fe4a0f93fb3a7f5e160883f59e32d54e57fb7887702329bbe2395828ae2f48ef6c40ca425fbf3f761de2e4535b138472fedf13fd88b90ea7a45dc43bda1fc5bbb8a6a77a6b75bcc8cf6c64d5c0931ea4ff1bd9ca40e01041c8b80b1a6e323a1eb0b7b5058b39da5d7dfc315e297632226ab98ec4f52d0c308cbf5cd60000022cdbee81a74b35add6bb22961dab129ef329609c114e553a6a5089ef202beeb8cb83dd111213ff2507c9fd9d3faf0b0441facf196aa72bfdbc43b81194ddf11cac145717a477b62065212fdf9fbb0ef17229ad89c2397f6f89fec45c8753d22ee21ded0fe2dddc5353bd35bade6467b6326ae0498f527f8dece520700820e45c058d37191d0f585bda82c59ced2ebefe18af14bb1911355cc7627a968618465faa6b000000004b447820087e48fa92e013cd27a1a11a2c2b6d2abd8404a0faff16f471a973007602d5b27a2fa5eb045fdb50bd75fc48f7525dabb0659ad03a0508d6914b4f56a7eebf52f539d14fc6cf3ff408134e372c79e0f1cc713ad083ff53ee54c990be343746ec76b045a71762b4dfa87db9a833c7728228fe2ed8c18c1482e874d53d248db4539ad4462777a6ee70978729cd1e49601a426e3e840fd848aa27dfffd725800015075082e266deb6244e42ba0d18b0152c29704ec9be8acd245cb1fc8eb32707a3265aea9148f882f4662f8b730ef60ebb8af7ccd378162e625286c21be2814bcc4997338a9ee32d8946da240de80ed40b0bdc0a690941b57e9f9f4f03edc2c67e566f8deaea1da3e4aa42b32f5ce3f0504baecbec29e3513541afb7cbcd0ac19ebca2da733f96d6e1fbef02f26d37d147f311064a0fa5252fec74d1b976f59197ea92c000000240470acaea165b64efe6d5bba5c24d34e5bde60857e8162b7f2124e4a9d88e61935516ea279f178e1ba4404720be22eb46ff74ce98df618ea4cc6a06db1ac2d120ed6128570d91707a673e01946be40842e6abb928837a8988ccc796c61b03eb847e882f81b741cb718aae66a5d75beadd374a3922629ad917cd50b5c264cad23f039339572fc7f9ec04521d91efa0fb5edf05597b75ef1cdfbe484a01c00004c960000efc45276e15619da0f3e580a55401310b07cd448b211161fef6bcf5bc7f81c4b5e119528b114a4fa2c79bd7f9537bc197c780d7eb84830d83962c6a884bc28ef98d92cfa733634ceacc324a7cbb5ecdfd26ec1f2f8d217b216524206db78f6d258705679335b8bc3c2ff83348feb4d8b8c5d492fcfa43e1f68bc6bfd7e6b0e5ac2da6099b9d5d3ded0d681591f89ab4ac5bc57048572626a5369324f5371b0c8002e2b000030ec71b98f06927d0a058024e4c3a4db69bd63d1680707509fdeb739c9db7ceb58b75fd761d46d95a690c8161cffeae71a54cd3b39d5c3d23369e98e83ecd75b151ebd40332fab671fd6a84c3f57c9a6761b0dd848d9a10c97031a9a0ab068613e9198cdedd4be42c8abccb24b98b92e004a807e41a3aa751d90a5380f9df0252c821f430cd10c90d477f122392d2efa84a76aed160300c26ce845841832ca74d01515800022ef75eef7016496857782a06422e84af7b86e1344447d3e537033e81658f87ad5e5f591f817ef546b6c81eb8d8aa21e4be769289e623a02ea8b908372f74609856b850a1909aecf3938d77688d0118f4a1c0beda9e6d900bddd51c61143fff265dd0a02396d9c1a59dab8deb1c2a61a338d37c7f9f8d03dd466b0381c6d646a60e15393cc03407aad22806d32f2b61fe151ca9bf423a63df0f6a57fe78180e5ffe98ac0016ce26e5e0bdeeddaab9d28f1bcb8eb753cf7dc777a6de2d3f3a21fae9bb525c41c4ee5b1bd4ffd563dc864f2eeb096839a09c318ea89e53f086d5eb71e842071dff05abcfcf63d5d420aa53edeaac3063b95a62e82008008e8472fc040e7b45e99ee3e4422741e123e708949bd6b208253074631c031fe0ce397fe06ef7bd86fc692b9fa532913c6789d56c3ec13c41370a4c8acb71e82f6ff265b7baf4771e6fff5c1630eed65eae728c2657b09fabcb3d92d4d4912ee7af30b11aacf94028d7cf7c6c5994f25fe4897416349339a63cf2608bc1f65a80321f817366d3e03d7d293fcc89b740a09c284f4d5a59a4335d0b5cb3a87a1046d67501fbb2bf982359defd4bbb9ee9f4ac4a69f12cdd7b5e32feb562cca4361093d6bc371a916a867bae059496f4a33ee05687e2079e33d39cc3a59972e45b58ce0fbb184284c7eaea93c14b8006602a0b187d9584a137455a81478b669cb742f46e5c59ab9aa95d2d5fdcd2506381d6f7f43e29a4df4d5e57b5e6c6c2737cf14b5a97f9c3f1173dd60867b40e27bbcc228a6f14682afd0ac1ec82254a9ed44232b794acdccdcf21e7163f9579e106dcd0a95fa8ab3842a7c1b529ea75b85198211a5b2a806de3d7af3650af30efc46ba7975899921237f22a1f5a921136a47ca4e299f0f22a861493ab38b6067e1d393c33e000130580eb6956e2183cf33b5e6952a22a85cd335b58bd1d54debe514d812164924ab6d0a09fa3dd3d6b6ffe7aa1d682148511c7b327e90bcacc7dd5ba25e49b653bcf0a879f1986f37d6fc1a2dc1bc3be0fb452bd81db0e97bec97558c63424af52c0a84eabd532e194050cf9b66a4e94998960486731cb4eb799e667d4fcded1e9521b695e9eb212a54099f41cdad38fee500e5d9b9a1ad415724283c6907266cf6a31db67eb7ac00a98afe92717ac31e163e942de108f5f359073f174e208b81c26e25bfd83f52cf126e4c5b5a994a254fb16e95f60d33b2afd293fb79f1914d7bfa0712057f2db57827fccfa3b37ba56c3a159239460b7ad43fcdf434170303ea023f99ed00d55596e87593a5b682f3b1a049f35a572f9cc7dbf8de5a3e6356aac8511f88f5324cdea387b6f9a34d854131d118306d563cb24ed6141b8bcd46be07183bb2be8c47ffff53d6034bc4e5ffb1b19b7c0c3d2e3ee69ab02f5fb1a7eb96c7cfb15af3a59d8956d73cc63652ecc412124132a4e59d8055d60c65720738caecc5b212f3b43fa765d68f87cc2dffc65d6581e7e6c048f7be41dacadc5eae5f2e60e61410e95eb5bb50c6ee957605d765549f6188dd4e2ef143a851a938dfaa87e67ba825c9e3d83214819dd5e22a7047ccae4713011ec7c0b94efa8b1d73d4ee0479a139f032e65b4b00000025eb00000297c7434fc45e8f4e33cb80aac62ee793f77421afcee591c6fd511329bf949f6b3f98b0b6be3fc1fd44dfad91ed42b6cf484013e6fd666a93e764493e8940097ed81d13391b5a363c49dc8ea35f6eabbcf03cd41dba24503ae4ec34d266a3cf78a305d70c326f7e836de7de633d6d9c8b418f11553c74543044b1766b13c4b333b30ce9860d6faa14ca78a462e5959b6e07c9424f9b68e0d59df8da06e8e41fffd6e580d17bd8bdee0b31ab75304dbe21d5eafb30a86013e0526e97315ac5f259875e30c29bb567471f3297cff4fc826effecd32d57eee4dbfa61e80adab9c7d8660309e6dbd0e5ef1cf078eddee5370cdd04b4b05a2922d5167d252ac518d902c0fe66cd91e36cdc2e7139473296d8dce5e853b73fed2035c9c82ec3545a33c3fe15eb4454c57c5a574c98ea6f7a84388aedd14ee46985b05e29c79a489a1cc49ca35580000a72c00b52c3be8ffad9a35fb463a5866f141b19c0c45ef8aa136fb85a0102fd41f4551df32e2f005e04df4a80910908b9f7d23b47df1dc1374042a047dd22d0870887a2f890ccd7b483a9c4ecef5a63710ad13268f64d9c08ab5a2b978e2b1d41b5ff26182ccbf09716c52b91195fb4e4bfaea3627d8cb961d71bcd159656ea60cb316ff416de8b325a2ecbf719de59dce7ae32a054101e6c2aaee5937a0a980cab46f7fff4b96000002be713a9d93a9f0b3419eea0e806b0dbb5c279c74674d4b7a9c8a2f7f54ecef11a0557bfcc7b88dc031f30a58fb9d2810cef36fecd312f84343a3448b8607ea63ea61ac46c170eab9d7bdb1b230d91753b2842031fdc523696699fc7feebd5d346d091f280079361a8f8a12f021172e2988b056853648d84c0368c590a31453f136be7a3e64ac33e822ba29a98dc754fc280cb769a6a4eb5fe00e917b700000002dab01b470399a393a3823c4a68313573da53068eee51888879887dad7f6fa9d8281025519f7ca16d4d64b2b28ebf355a7d458a2c872955290d7b011069950e3e0caac43d5762092dd01db228457a3487d959ec98f9e5f9560220f2e18c979a0c3fd7922f15c90f658e211f1bb65c908eb699889aa554b12be13d989ddc757837b8e8ce02d3e49eb867f3eb07478943b01eff8222098613fed098d3617c813028c92287fffd4d5800d7fadb756bda97c67bfc8e69551b062df4f65125e239c70589dde55735f2a9c1130808258191fd1d6509a0ecb7d81eab52454c7e1dcfab74afda0fb8b75c72669d089245fcbc549b1e9fce21dca7f32870d1fcaedc8525e11d1ad8333503431a6dab1c251bca74ad21a9c739ea630bf2bf1d2243f25703f6a2e1edd946c8d1c4ed2eb4395f81b665d5ea2de93af09054f7eac69dd6366f3c670f8974b4313600000096ac068dc5c8d4c1251fe6089303ad5f678b2d2cc0e4a47b1a4e6515b45e14bf13fcb722d8910f60cc9ddca35e346b326c91487147adb0da132dd73b806be16f859d9c5355133e614230d45a79bbebeb344105dec6d59864423116a0aaf6d6540f4397130d5db63e5cd5e2988430b9a3ed083e1ced9fa8240fed0272c71909303eee603f902b6b4e586621688b4070fcd1613dc3dc088402d33ed9cdb3c1e01397acef67ff5b1600020e745755094e1f6d73a134e6b51974809d24fe46dd8067475282348d5e492ea11f3317ed27f15d77029897b264b875fe8bcf62ace03c079fa85834e23caaafc9f44fd97eb1c5496d7e03aff066ebed6158dd54279218ab5fd515acb0c08609f68f0d96ef868a8e4a416bf0a5a023c211addab837469fd6e7fd3f114676f554aa0c71f37a3236c5c851bae0ffbd65cfeca0bf5672270e3b5e7bbaf104294f2effffa98b002d69edc8846b40b337f7ceb20c96763b5f2caed0134e151d3609b91472d57135d930efd81b87b9bfebfe6115bd78fbdb9b258f70fc8b220a726cfc958b04a6cb765cc4c7da6f32a5750de92acd04ca0e5c4a9de836aaf40602e322d0b02e5696dcfdab127f46397f0ee5707c9d1c46913907debdc41c67645cc59666274b26f6505af4e396d882ac61d1cda3b2a1a9168190767ce545d4cdb42fa032c4bdd63fffffd2c580194d47b1b9c0131b414d308604f9816e99bdd60774e280212a45b62aa2f58c92274b58928254994839bd275c43e85866da0876687cb9e179044153038beb2bc90ebc57b33f725b51a5afe5cf4c2fc68aa3a9ebd661dbedc7901143a36e44a661dc43e029a9296724ec7c3ac86047f605bff5c875843cf7d8f08dd93d6a478bd4781cc90f57ac4679744d73c81050b2338999c7aff89babc8be38fae83fca33bfffffeb5ada1d14fc6f0f57b1a1575178359171164b51fe9adbe3dca3b18d6b288448dc93694a2fb32caf2b762f7b78bad258b0706bd74e89b93da8a25fe1242486ad72137f957c051a8777101ec31c35e0b62824a60b9827c7a5923b39bdaeb4d7cab77cb3c96d525e25f0e8859d888ba3bbe2b12ece9f78b96ed7020d6c05344a7a161afe96a497b8a789b6a94ae1c35994881f90faad55dc5b1bb3093bd0222cc8de52bb8000052d6d2210b641fd990d60478b20093cfa20c420e5363414f6f4d616110f03941deca3cf766e217684855265b6f2db07be2b59dd979caf5f84e1e93bf152189f58a1b533452069ea56fc3032bca3e25eef811380b7ffa871b213f50dd6a7c998394b2c7da160bc516a776eeb06dfc6adf837a1df65aef2b67cdb26ceac508de6cc74d5f476038154ccef9bab4327d66ec8c1425c949871d667fb9cfee4d53fccfca692d0000256b005fcd7e170dda6d593260288e160ee22946f453222c62a9f9be5337925626bd17f3762473cf0bcaf939a41df908810c94d5c7ec17af98a62d16065b1084f1f86e6ed5bc76585b618f741c9827874b85120bf7895abcf3ab07e8eaf186f3e00bae0a6d9df29ab3c7bce254d00119b397e8b1333fc8950eddb975deab7e8ad8bad9a984cff1485e6d46c3defee09dde3887042ce6b4e590cd2cf1e802726828a007ffffd6a5b54fc4dc8e385e0baf0d283bf0d74fa5e839669a38b290f41390fe50a0831cd518fd6d565758e3defa80bee383b474753952ce4f952a22665c7537bc2ec79f9f29b7fdb4ed4551a45d9f050edd24b9c84fc7ed7ba9d570141cba2aded602ec255d66b4a4f088df7ee92df6e0b8620469a09829d2b70e1cf3ed7f79e4f37781bc818013d6029cd5b4d0c02431bbce61d819a1fecbd86589b68397ada70203f63ccb1a000a52daa7e15fc35a312e2ccf8214a24e6ea1d1bdf345a1298c227b8394b91bfc9d3e881fbdb69981804b963607ab26711a7ab904f970b7a2e95d0849894a070d5e82ce1612e3dc7bdcb138dd296b847f323ccd32b61956018f55a801a93bfbcc97adca493757af07c84c2a90be3f0724785f52517a6595abb3ed16ec3827f3c2d95dd0004e79015844b25f157c33374665966e58aaee1b8b3e51cb5491869b46f6347d6d0004a962fe288a26ec40147a27e06a7fe970b9ff0138c11c465cdc81396d165e7992ab6d8d664b7ed8e68d1ce6529c1a039bcd7e176a55870d166adbf8796eb67a18f8e5b274375bfcfd5003521022d871458cb21b055b6657d3a8e421530a8026a39190556afd90d964d2c077cec0118db53fb2f499c4f6e10cc9b2f056122b8e792643e77c4f22ef5088cf39fb971a40ab8195c32d4c29a72d5d3b1db2d85c9173960000000292b17f14451376200a3d13f0353ff4b85cff809c608e232e6e409cb68b2f3cc955b6c6b325bf6c73468e73294e0d01cde6bf0bb52ac3868b356dfc3cb75b3d0c7c72d93a1badfe7ea801a908116c38a2c6590d82adb32be9d47210a985401351c8c82ab57ec86cb269603be76008c6da9fd97a4ce27b708664d9782b0915c73c9321f3be279177a844679cfdcb8d2055c0cae196a614d396ae9d8ed96c2e48b9cb0000000129580001596e26a5c568171221087e05430d28d9dc2f00d063e2f709cfdc6e1c8ca4cdfb49c278a98888fa919ced7236d44c492c44d88d6549a19855776c4466fea2657f16b8a2cb32f34994b9933d6e1d92265e85d560632733ae3b22cee9a0045f98c4986e5ea9bcb9d315a428964a071f47a18d9ea0ed9bee8373702b7d47ef92389e0c3f1e885cfbba265d2abe986ab5b9cb4896b64d37bbf2746160500cb576b332feb9a80000acb71352e2b40b8910843f02a186946cee17806831f17b84e7ee370e465266fda4e13c54c4447d48ce76b91b6a262496226c46b2a4d0cc2abbb622337f5132bf8b5c51659979a4ca5cc99eb70ec9132f42eab0319399d71d916774d0022fcc624c372f54de5ce98ad2144b25038fa3d0c6cf5076cdf741b9b815bea3f7c91c4f061f8f442e7ddd132e955f4c355adce5a44b5b269bddf93a30b028065abb59997f54d40000565cd370d4168d1cc7b85b5eb9f0613167b97c07940440018079ed1ff9b518267e0c76a9719da8af33ae7e379aad45621e15ba4a354f835f35a7d12d21bca9abd80bbe1a0aa3cd11d267e86c0769b5f514ea9c06b79cbd2f21c1d2d22014c47162b5733f1698057222ca6cda9a013b9e4a683d55f5d165dbb83f2578552020634db5561c909830652693db57875938486fa28a4bf18d1d61979931faa1d1fc8cbfae4a0000459ad8ec838b23099b1c46640f1ed6d6660e4e29c4a40987c708a87178bf8b8343a28f629a84cadf3abfaedeb528c7d501cf8e6abbe156dacba216f88191b5fd8c53c02f559b796dbaa29973b3f4cbaf748a93ba415f471dc4b8cc56816c0b25bdf6cfd7a8a6f3340d9783134fafd81bd2cd117bea7f6d724f8280fad466536d9b5edfa5e6f54a1db3abc2dae74ff2f4f457743b11531649594bc0571688e0ec001525000022cdbee81a74b35add6bb22961dab129ef329609c114e553a6a5089ef202beeb8cb83dd111213ff2507c9fd9d3faf0b0441facf196aa72bfdbc43b81194ddf11cac145717a477b62065212fdf9fbb0ef17229ad89c2397f6f89fec45c8753d22ee21ded0fe2dddc5353bd35bade6467b6326ae0498f527f8dece520700820e45c058d37191d0f585bda82c59ced2ebefe18af14bb1911355cc7627a968618466000992800000000159ff3fb4e0835764f83dc4cef6af65706d423f05aeefc934376dcd4bd8ea5944536967c43cceb5fb5c7f1ca0972295fcb9814e808c232547ed843105897190bfdeb8b6bbd41d500283ca24559462c69b8f5434396d00ec0d78ebcd19af11942b05cd7c9ea854fd1fafa2335874b6e28a21efa5fcd294bda4c61ac38c5ec6dff37d49b13ad08ccafaaefd2163f0d3dfd659dd591ee99556a881b7af37fffff5c5400000023e9a5fe55aba668d24f04b2f4987f425f621cd099d8ca12ceb6011c4661389e4420790c8955a4477304f2708777f2dd69db6e5d221bb9f3d1621a1e65a62cf93bec549127494eb4a6b9aa70b17fb23ad29e5dd3d603a98d4d05b88a8ca8a24ab6d84f9fe560cd26b05ba8a7d51e0c298034f7c8dc133b5ff4f106617a0438040fb6a4ece9cd3ad04d72acd4b30ae6c078c0ad7d12bb079704a298ec0e7fc0002a2a0000001155574acb65a9220b9d749bf6fc9ce66e94d9b3c34201424ac311da126dac22b9354aa42606bff857df1641e924ca729d1524c25781689a9770b96eece11639b22af18c7b16a17d91da5c20e77ffbeec91b7543d3feb89dcfac8ae4fc4bed4d5f2a74b23062b18a6c88eed09b3bfdfcc9f8765b9b1a6894d6e8886f2d6a793834e20a608d30f1d3ae0e39a889304be0fd4b61e21ec8c7e13c64579a89f800001315000031911255f7b9a3154a0b09cbdc0246d42b62a94a9f7c7b042adab80cf0d4efc77430ad02675a6f1582fe5791d7c41eadc554fcbf4101e975fd83e56353e4b1b47eafa0e97bd203c6a5975877134af908f80fce484d840350f68963b107ec94a601c77e3e95d355f8fc08b36f0426dde7d7cfedc4df504a9dcea598fcb9180046a824f153a877af6883d2f3da983fae7384c28d9c18de9ad9d642e0459bb42eed000b828007655a0e708356a0c14d63d5f969bb5ecad964509357adb9d7984d0397f8e8b906fee7b24701bba7b4767e1d651bf1dc68df571045edc09707bd51ee015623847d34bafc8d174fef4e237155e8e4482f13f5b25d984e8446d02d48646217a49f39f12e3039f2ebfe636565077977dfe719c637243ff219bf3cefbe5b855bbd7116f4edeaf5d7f5683db86af9262b75bc073b4ce469b35d4baaa4fa7a8dd792c0c17ff5414003bf1136ff541e4919cf6349e07cb1176edf4eeb5ffa7fe60a58e3253b67d0c82f9bcfdfc3af553d220717d8e7217b3e870b7af0d6e91479842088dd10419d3123d3e280271ca217cf2780736e6f9aa70752ec40e77695bfb68a96bf82b01a5f06b5821e4a4bc6a883e823cdb657a3336a5d1bccca4efa18ebf08d80650cb243453a1036265592c688c0f1dad3a18f240e316390d7321e9d60e016d56dc2f6c31ffffa60a000000029266b1f695b1670551752533cf5c49aebf548b47c73e374f2222e59009bbb42ec96af69021927dfb9e5c885b371b0ca67afa4367020cdf28b1619df0438c9d39478d90308e1f45eb820b049bb25d7e4ee38ccc03eddc2b7925469a76adfd8cbf0cd4beda91e6ad6dee010cdebda6a1d3d7b154521d9d7881c2fe2ecb5b06644747cbd2fedde2014032f8061cab9264294cd8e3ad9ab4ad3b97ce039119000016f500b63ff1bcf99546ccf340e268a88bc41abe8dc515080f61ee6d0a4b0db6e900367662f9ca0b4b3035d9b7d63cf0541b0fc77193808dd47c94f5465d19b5d02105a45e913e3cfd16c0deec383ddfd3853d627bc413e289be542256b1cf99971cb0ca2144026b97421e01d79185fe7eebd1063b483908928a77419dea195b57b31a122d0facefbe09cef1d2350999c055eb89402eab4e7d4724fd801c89b1808bf503000a7a805b38c09175acd679fe85fbc4a519c495e77f86399f0e3af8f802a127bc05cf4a1b3ac6bb2fdc63c1578df5d384be5d58b1dcad30ed7faca6d7be40508257c5abd0212575b792569cea9f527333cf15819f855e6bcb5dd618dcc3630aab86975d81f0a148084c8b5a857ecca2db429581404eec9c7f20b63a4f7d06fc58278474de8008406622272d2c0c10d6990c35ec83381d6fad5033cd158a9c01896f7c79c00004bd40001a276ccde822bff1f5465663d33af83a2a2d1febceef111e806c32c34030c08b84e6f6c9e4d604776789e7707edb058218efe93ed691a3793252aaa492a2ce3baf5d64fd45b610bc03085d104c90a754f5bd1b7b35109b80abf6f4578f0ccc604c1241f0ce990f46589cd08d9e36d85f77b56fdadd5e93f23b017b5f320a687366dcfd2cb830f84c1481ede16a549ed867e0fac8768e3fcb3fcb6288d0261bcc0002dca75b5e56316ac7d787f6242a91a1aca03ef477a7044e7b37c00377668d167e89c1a115083d5812d8046112d80c01c1644154c6c3d94f22635d1144196b6f1001c48d85e18e6eb6db63699a591af25489bd38302fef7809e98f266cda729a8985f87eab6b510aded4dbabaaed2292af00f4ed1c4895893a43d7ae48058198aee8cc5c4bf9c401ddacce23cc56eb00cd810964308e4fca8559768039b5ee2f807e3c90e0014e53ada588370838732c702f2bc6efb39acc26b92ce336fc7b6eddddc6b5404ec8f0d3671c815a6639853f8cce74587f568e72c25a7bcad47b5c3b9d894f8368ffcbe367a26e39360506e856d492e04194def01422548abcfdd23940f39a25a92a151046b09309d374f1ee0e63521d0c166e952264405b6192e709dc878338235aea7791efb15d57297b1f171ce3f98b03c4e784dcb86bd99a0e8c571a3f7322a6c76da000972800018c1fa25d12570aa647a9fe47c2c5e36af2d1fdbd491ac51ea4cb98f54b4c6ee1df960d701fa3f2b9044aecff8dd8647167016b56c26835ecad077da33868adb28dff21e38ba14d2006194827eb50a2b28ca5932fb597bb118cd9706c19736e6eaf23ff8d34f799c80b9d21dade1c44a656bbf23518b908c244a20f7e8adb16a03bfd51dfe5ed1babb65c1966913c245d3dce6e6a118117e693cbbb06f803ef68005b54000030788dcbca0f110edf39a61b814a9ff14c45f015738184e5af13d4fdc2c35cff4c2baf995c2952198683ce7f203172a4c47051c1bfacfbb5c4850ab90daf5bb7edf9c5efde4d90164e6b71bad892190ba0b7c634e063d1978ebf0761efd453ead0e77d4c44db0d0e5df95ed843c6352efb72d495a370b2c4390a8ecac433019c67196df7ef89ce8c99aa3e9b35b2e60ffd1ad02fd765a420314061a9c421aeffffa9aa0000b9129f827afad535a309e1b4f1fbe08b7f99592fdd32af1586831d9bba6bb69a006f9e38a88ecae7f0f7aec9197ed4831d7b15d20ec33301ddad8a8a9a27c83c75232d4e0237d684a60d613bf1fffc8abaae88cfceac2a2ec861b9dbc89a1b3c4d05b5fbcd8af46555177eacb4d24faf5aef3c96835caf1c1b7736fdf24e475e0ae98511025e0721f66ec4acc9ffe80ab336554f573779005c5a065f22f908000012d5001e9b8334796ba4412e97be57a7959cbca2e039d741e25bf18d8a899823204ddaa5ead070c61a431e3b866fa2e0bde475bd7b89c478280d543d6ed5995e1837f08ccaa07a54f0873a5e2254657e5cb7465f3aa3084c4f131a1bc2ac970f0ea2e53c73da4821f3cb4b08260cbbdc7d99d2f3923cf8e2ae16bf5aeb38afbed6d72fbd3bc489dbf5e2648427ec8aa8d0470ddaaaad715fd980ee9c173b6de50e29bfffffeb62800f28759923dbfd9df4cf7ab211d50646048d152d2845ca7faac1ac20026a457611f6e27b9cf80b0d7e8a3940e88f431ba70148e1728aba60f84b4ea6b274d7b715fb9a5cea61533cad18ad8ae1838873a1eba51e1fcf933ce104f5ff6e747bd85490642ef3c4e69f00f9eced46d566be925d4704027abb021b199e07c47ea95c6032c95b7292a47307163ea6374a323b21fc65c5c09b4c8e17b95e969d0d92681ffff53140000786521aa8bc592e992b4d0f55246df3e3f65c8162aab97b87771c3e456fa1da0859466d0e3219f0d9db8e2b42dfe73afd6c90268d37ad1808ba674223b3ddfa0addd8f50daf21dc27c925b9a1b8c06c472a0f109dbfb4d61b96509c730a8ca2953c8588854f94c4d1f952785031093215c57a2868e7da4c11256677bd39202a595ba3d31da7cc4630ada2a4bc7ea5c9bddade3b991a6bdfc7e06351f45ffffffffa58a003c6226af6c1602ee5df3090554d707117c0f6898bb6bca7010b92bcc64d1d440b0a5869a930247d6265932d876c057ea3a5d9ef05ce7f0a1f86e3e9cfcb9495e8c90d7d61d0224c0837197f41f72c36361632c02298e0c6932e34d89c36ab18a9576e71920625ab7dcf21b7578a3b4fe5eee6f90f858add5bed1cae8dcbeac1fe72cfa79b1cc173b1ef31951aa33a10921f164b7a86b28fbb5170829fd8fa1ffffffd6b5346e378e515cc13f195121ac7a8221cd08c314e6f771382fd81a4e46d234ed106dd147b851b7c912a1ffcca7e735da39d0596ceb7f98492848ae5766fb94a2373ea636039b9c0f69df74d241ce23b149fb88ac285c4c2869b4537c4313f09ab63f43990f42f978ccfbd6d396c8c0b948981a8df4ed1d8a5e7e8663b0a99f3de6cc6c697e36eb63ac19a717b438f80ec80e1fba025b8bea5bb921c9f08293973b4b80000a5a9a371ad8d22bf80171ebe0d2bfc0d712192645147d5c75ba1fc00e48505e46597f181f550b4959884f4b65fca912e13ad1b5e1b208efa70e47f5268267f1db5f7fa4123b71c10467ea8e7ceac504d0e426ca1139bc161d738c5712d975f6560f6c316979fe26ba0051441adb7171de0802a3a546800af242ad360742c2fa52a1fa51f79ce922e01f93b5f8da46fa8bd07956e6f5b479549c34e8d686f5b186b3bda00004ad40000071a9fb9c6484e028b4ba18923495bc7a23e78f69376334fa6457558958270a4a42d50df2c982d2faf4a737d28af45a4b3c1bd9a2bf9147db08541d1337e10fdfc1def4939021cfea802fd3febc29ba98a21d4274cc3d25862de30e57181d658c2d685d5140d238f33c4c8fc992768e1bfbfc1c407433d8ee1a49ae473298db114468f11bbbeba0d034937d2cc23404a754490686fea0ef5fceac5be274f4100002d4a0ca6a36adfe6ed8595ca07a250a102ae85f67b150462684fb2e7e2e86fca0b6517e9e29a1ed9ae391278633ea520795d339337b720449bf5ce083f7496c4edb503ebb5dab40848378592789ac76c93da093a4e3158eeba3213dd9d15ab8d25cdfb382101fa276021c965713de5628539de1d0f8478d79a3b72061eb97fd7921b49602a09ee3bdf01f51c206ad900938bdeabfc53b9c8f524992e2a191b7519e000000014a5065351a70e3153a4f78493ad977aeb69ae5a17c69def383347d0de68232ec31ad2b0eaaa3ead3d37dd9a4be5a598a188623af156206466e38deb4dbec83ae43b9e5e30cb96f1453155bf6a99ddaf818793652b8d4fa642778564fc95616ae64c881472b73b67e41721eb824a87ec35e8c230e00ee2f73b9de8230c9e6af6610e2c1d0f070d386e709a6d12b46a6dbdda4872c76696a35c97e54b46bab21e8cf0000000095285fcd766bebe45edd931e549b6ce03b41cb9ba9c84c4f92596f20bba043992bb59cb31d50aba4cd1cc18131611e1f5062c49a95f43967f668c4f5ce1626c23c20c0e8b067cdcedd6f14e6fe5809c10b1a0f6278a70d6ed5bff4b875a823265a5da848124fdfa642422a70becd302319d5635abb5f7d35503dbe5939048621c444039a59e67c034fad09e6f97f58bc92419878d6e5a6e1d90747cfa50e8ae8a00800000052542fe6bb35f5f22f6ec98f2a4db6701da0e5cdd4e42627c92cb7905dd021cc95dace598ea855d2668e60c098b08f0fa831624d4afa1cb3fb34627ae70b13611e1060745833e6e76eb78a737f2c04e0858d07b13c5386b76adffa5c3ad411932d2ed4240927efd3212115385f6698118ceab1ad5dafbe9aa81edf2c9c824310e22201cd2cf33e01a7d684f37cbfac5e4920cc3c6b72d370ec83a3e7d28745745004000000252a000acb71352e2b40b8910843f02a186946cee17806831f17b84e7ee370e465266fda4e13c54c4447d48ce76b91b6a262496226c46b2a4d0cc2abbb622337f5132bf8b5c51659979a4ca5cc99eb70ec9132f42eab0319399d71d916774d0022fcc624c372f54de5ce98ad2144b25038fa3d0c6cf5076cdf741b9b815bea3f7c91c4f061f8f442e7ddd132e955f4c355adce5a44b5b269bddf93a30b028065abb59998001524800565b89a9715a05c488421f8150c34a36770bc03418f8bdc273f71b872329337ed2709e2a62223ea4673b5c8db513124b11362359526866155ddb1119bfa8995fc5ae28b2ccbcd2652e64cf5b87648997a1755818c9cceb8ec8b3ba680117e631261b97aa6f2e74c5690a259281c7d1e86367a83b66fba0dcdc0adf51fbe48e27830fc7a2173eee89974aafa61aad6e72d225ad934deefc9d185814032d5dacccc0009924002b2e69b86a0b468e63dc2daf5cf83098b3dcbe03ca022000c03cf68ffcda8c133f063b54b8ced45799d73f1bcd56a2b10f0add251aa7c1af9ad3e89690de54d5ec05df0d0551e688e933f43603b4dafa8a754e035bce5e9790e0e969100a6238b15ab99f8b4c02b91165366d4d009dcf25341eaafae8b2eddc1f92bc2a901031a6daab0e484c18329349edabc3ac9c2437d14525f8c68eb0cbcc98fd50e8fe466000545200159734dc3505a34731ee16d7ae7c184c59ee5f01e5011000601e7b47fe6d46099f831daa5c676a2bcceb9f8de6ab515887856e928d53e0d7cd69f44b486f2a6af602ef8682a8f3447499fa1b01da6d7d453aa701ade72f4bc87074b48805311c58ad5ccfc5a6015c88b29b36a6804ee7929a0f557d745976ee0fc95e15480818d36d558724260c1949a4f6d5e1d64e121be8a292fc63475865e64c7ea8747f23300026290000000021c77d81d965c53422529283f51bfaac08bf57e670101cbfc54615be23c6441ff80160b4485acc6ddc6175a5a19209a405f15a140bdaf42f230495b1e84c0b37f205918663b5865d55a9b7c4f074d86673aec465b0952a43da5e497f37654e02dd8f8c4ea10ae239a01c33f66eb98ab8d7769ef2528e63b4b461ee0053f53720c419031eb392eb352c84d238c0aab273ed18cb52e932691f1002e0c7ffffffd5048000000010e3bec0ecb2e29a11294941fa8dfd56045fabf338080e5fe2a30adf11e3220ffc00b05a242d6636ee30bad2d0c904d202f8ad0a05ed7a1791824ad8f426059bf902c8c331dac32eaad4dbe2783a6c3339d76232d84a9521ed2f24bf9bb2a7016ec7c6275085711cd00e19fb375cc55c6bbb4f79294731da5a30f70029fa9b90620c818f59c9759a9642691c60555939f68c65a97499348f88017063ffffffe9824006322067353734a1a901e03386864aeff3633745586fc537412a510f2b70a8e9d398d59328086b827d93e24fcb33c3a117b24a32d6b1c49300e58c871cd0f0474b291116abc55fb98fd27154aa42b8c3944d0e029c2c4cdd163d412e9b57fe4255a439271990da330a5e2606a17e135c22e01d4019735110ec84bb117153025a2423811752a733c41c636eac7f3d7437115062ac507c61ac69f27b2696c685dd9ffff53d20031910339a9b9a50d480f019c3432577f9b19ba2ac37e29ba095288795b85474e9cc6ac9940435c13ec9f127e599e1d08bd925196b58e2498072c6438e687823a594888b55e2afdcc7e938aa55215c61ca2687014e16266e8b1ea0974dabff212ad21c938cc86d19852f130350bf09ae11700ea00cb9a88876425d88b8a9812d1211c08ba95399e20e31b7563f9eba1b88a83156283e30d634f93d934b6342eecffffa5e90000001eb1f0e88d84d181058e0eaba8d64cfb14f489e6c7934ecdda6e0464cb3130ecdf4262e8f32ea34ad6e0577b1c1b6eef13d09875ea4037945969d643668956208e0954ff657eb91dc7c9ab6294804fb5758e5fdbe199e8d0e5c356a140e899455a3bbbd9249791de151752984e40f3289835c92015105025692a69c37a72823d854006beebb17415bf032d1b883a00141cd8b68184a3514fb0e688b4463fffffd4e48000000f58f87446c268c082c70755d46b267d8a7a44f363c9a766ed370232659898766fa13174799751a56b702bbd8e0db77789e84c3af5201bca2cb4eb21b344ab104704aa7fb2bf5c8ee3e4d5b14a4027dabac72fedf0ccf46872e1ab50a0744ca2ad1dddec924bc8ef0a8ba94c272079944c1ae4900a882812b49534e1bd39411ec2a0035f75d8ba0adf81968dc41d000a0e6c5b40c251a8a7d873445a231fffffe972400d1371584fbc049f44d11e02ce0f2a7eeab2006471d6fbc174ed6c01087d38b1f6e3d98e8c658efc3765f8175ad4fdeea5957f345f7ffd3f63cceee12b71a5d189eaf14daffc1416f8ebe8c690ca2d18f49fc84ba7d3e90b48d1763bb953df1a859bb9472ffb155785a919eb135daac19a0a7f593f39bdddab4d00f024626f5651a42d7fcc841cc9f4406865f2d1c3494db4411014326f27022de0cea6b30de5fffff535200689b8ac27de024fa2688f016707953f7559003238eb7de0ba76b600843e9c58fb71ecc74632c77e1bb2fc0bad6a7ef752cabf9a2fbffe9fb1e6777095b8d2e8c4f578a6d7fe0a0b7c75f4634865168c7a4fe425d3e9f485a468bb1ddca9ef8d42cddca397fd8aabc2d48cf589aed560cd053fac9f9cdeeed5a68078123137ab28d216bfe6420e64fa203432f968e1a4a6da20880a1937938116f067535986f2fffffa5a90018c366aab45d74d75b20ea05c8d3c6848ad2f69698fa3c55fa97eb018d605de46e5e7016144af360aaea8ee129681d3b78e65d9d73ce3b2085c4553e420f46175d992f2494bf99fa3817f16c19369c6273216d4b24fe892275a6a1c24d57ae3143316886214097faa125434960fba73578d0270880861cfa6cd21dc98eb66968075dd482d9817fbae080eadaf25280292bab6711dcd27f8b04fc9bee71003ef67fffd4c4800c61b3555a2eba6bad907502e469e34245697b4b4c7d1e2afd4bf580c6b02ef2372f380b0a2579b05575477094b40e9dbc732eceb9e71d9042e22a9f2107a30baecc97924a5fccfd1c0bf8b60c9b4e313990b6a5927f44913ad350e126abd718a198b44310a04bfd5092a1a4b07dd39abc68138440430e7d36690ee4c75b34b403aeea416cc0bfdd7040756d7929401495d5b388ee693fc5827e4df738801f7b3fffe96243d36ed7ba7701f83861f0547331243a34bfda137df524d97b5bcddecfbdcc7a20a3a92d32337c127606651380aa7713f5b4bc11834015f1e743c5fa98e9f0757b6ce38514f23ec17cc1ba1d12a71ec221a7eb47662211af006b21b5fb0f4155821ba69730b761e04f0548a4e86d48e00b80075d317d1cb47e815cba34123a7a44330640736122d66b7ceb878ebe98d920e5ee7cb0cf30f162afa60782e06538000000052d21e9b76bdd3b80fc1c30f82a3998921d1a5fed09befa926cbdade6ef67dee63d1051d4969919be093b033289c0553b89fada5e08c1a00af8f3a1e2fd4c74f83abdb671c28a791f60be60dd0e89538f6110d3f5a3b31108d7803590dafd87a0aac10dd34b985bb0f02782a4527436a47005c003ae98be8e5a3f40ae5d1a091d3d2219832039b0916b35be75c3c75f4c6c9072f73e58679878b157d303c170329c000000025690f1883807275c447201d98e391eb5f8c999e7ddf4c511f7a645b8a98fb55750bdf269bceadb6aafb7753ba9c3157a87f1b021ca7f48289a815a936539118240d63bbb01dd8d4b6d30a6cfd9747e113f8d0904115b826a60f5090647c35d556729a84139e4922fe56c04dd6fc4ff755e39e781b3b5faef27c8fbac6b5a54f06e77e49fd0026754f842711fcb187b8708fffa35a660057916529d7c9784203e88000000014a4878c41c0393ae223900ecc71c8f5afc64ccf3eefa6288fbd322dc54c7daaba85ef934de756db557dbba9dd4e18abd43f8d810e53fa4144d40ad49b29c88c1206b1ddd80eec6a5b6985367ecba3f089fc6848208adc135307a848323e1aeaab394d4209cf24917f2b6026eb7e27fbaaf1cf3c0d9dafd7793e47dd635ad2a78373bf24fe80133aa7c21388fe58c3dc3847ffd1ad33002bc8b294ebe4bc2101f44000000009524000395270b30a032c3baf8770aea15bd89f6650d70b3b58c4f676cc3285258173878b02c0800e9490f2022156b99f0ed268b7fa12d2d8e584be486764256195c68d59dc7ef43d7d7aeba54635cf3b9f044db534215f1a3144062b25598ae926c4510be9dc649d9f0716fa25159f9c480e944733784d3445dc005673db825d8b9a9fe2380b4653f0d6e225b09a5899f564f280dfe3b6fa89578a525094713a7a07fffff52520001ca938598501961dd7c3b85750adec4fb3286b859dac627b3b66194292c0b9c3c5816040074a48790110ab5ccf8769345bfd09696c72c25f2433b212b0cae346acee3f7a1ebebd75d2a31ae79dcf8226da9a10af8d18a2031592acc57493622885f4ee324ecf838b7d128acfce24074a2399bc269a22ee002b39edc12ec5cd4ff11c05a329f86b7112d84d2c4cfab279406ff1db7d44abc529284a389d3d03fffffa529

set_option maxRecDepth 100000 in
theorem identZ_xm64 : single 0 cD_xm64 * toL (lH (-64) 8 7) * toL lh_xm64 ^ 2 =
      (toL (lG (-64)) * toL lh_xm64 * th px (toL lR1_xm64) - toL lR1_xm64 * th px (toL (lG (-64)) * toL lh_xm64)) +
      (toL (lG (-64)) * toL lh_xm64 * th py (toL lR2_xm64) - toL lR2_xm64 * th py (toL (lG (-64)) * toL lh_xm64)) +
      (toL (lG (-64)) * toL lh_xm64 * th pz (toL lR3_xm64) - toL lR3_xm64 * th pz (toL (lG (-64)) * toL lh_xm64)) :=
  ident_of_kron cD_xm64 (lH (-64) 8 7) lh_xm64 (lG (-64)) lR1_xm64 lR2_xm64 lR3_xm64 (-1,-1,-1) (9,9,1) 31 31
    (2 ^ 1356) (by norm_num) 993 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem ctdiv_xm64 (p s m : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ cD_xm64.natAbs * (262144 : ℤ).natAbs)
    (hdvd : p ^ s ∣ m + 2) : (p : ℤ) ^ s ∣ ct (toL (lG (-64)) ^ m * toL (lH (-64) 8 7) : L ℤ) :=
  ctdiv_of (lG (-64)) (lH (-64) 8 7) cD_xm64 (262144) (8,0,0) (1,-1,0) 1 9 lh_xm64 lr_xm64 lR1_xm64 lR2_xm64 lR3_xm64
    identZ_xm64 rfl (by norm_num [wtf]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) p s m hp hpc hdvd

/-- Row x = -64 at every prime not dividing x (every prime of `D c = 17179869184` divides x). -/
theorem row_xm64 : ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ -64 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((8 * k + 7 : ℕ) : ℤ) * OMA.S_oeis_a202750.row (-64) k := by
  intro p n r hp hpx _ hn
  have hbad : ¬ p ∣ cD_xm64.natAbs * (262144 : ℤ).natAbs :=
    not_dvd_bad (-64) p (cD_xm64.natAbs * (262144 : ℤ).natAbs) 34 hp hpx (by decide +kernel)
  exact local_of_ctdiv (-64) 8 7 p hp (fun s m hs => ctdiv_xm64 p s m hp hbad hs) n r hn

end A202750

private theorem h1_result : OMA.R_oeis_a202750_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a202750_R1_H2_R1.H1
  exact A202750.row_xm64


/-!
The x=4 fourth-power binomial mean is integral for every positive length.
The Laurent certificate and its coefficient tables were published by
@ckpxgfnksd-max in https://github.com/lefttosolve2/open-math-agents/pull/114027#issuecomment-7612167744.
The general constant-term, finite inverse and divisibility lemmas below
come from @MK-Henry's accepted proof in https://github.com/lefttosolve2/open-math-agents/pull/249699.
The extreme coefficient in our denominator polynomial is one, so the
constant-term argument applies at every prime.
-/

-- ===== ACore =====
/-! Laurent polynomials in three variables over a commutative ring, Euler operators, support bounds,
the l1 norm, list data and the Kronecker evaluation. -/

namespace A202750Four
open AddMonoidAlgebra

abbrev V := ℤ × ℤ × ℤ
abbrev L (R : Type*) [CommRing R] := AddMonoidAlgebra R V

section Basic
variable {R : Type*} [CommRing R]

lemma ext' {f g : L R} (h : ∀ m, f.coeff m = g.coeff m) : f = g :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

lemma coeff_sgl (m n : V) (r : R) : (single m r : L R).coeff n = if m = n then r else 0 := by
  rw [coeff_single, Finsupp.single_apply]

/-- The Euler operator `θ_φ`: multiply the coefficient of `m` by `φ m`. -/
noncomputable def th (φ : V →+ ℤ) : L R →+ L R where
  toFun f := ofCoeff (Finsupp.ofSupportFinite (fun m => (φ m : R) * f.coeff m)
    (f.coeff.finite_support.subset (fun m hm => by
      simp only [Function.mem_support] at hm ⊢
      exact right_ne_zero_of_mul hm)))
  map_zero' := by
    apply ext'; intro m
    simp [Finsupp.ofSupportFinite_coe]
  map_add' f g := by
    apply ext'; intro m
    simp [Finsupp.ofSupportFinite_coe, coeff_add, mul_add]

lemma th_coeff (φ : V →+ ℤ) (f : L R) (m : V) : (th φ f).coeff m = (φ m : R) * f.coeff m := by
  simp [th, Finsupp.ofSupportFinite_coe]

lemma th_single (φ : V →+ ℤ) (m : V) (r : R) : th φ (single m r : L R) = single m ((φ m : R) * r) := by
  apply ext'; intro n
  rw [th_coeff, coeff_sgl, coeff_sgl]
  split_ifs with h
  · rw [h]
  · simp

lemma th_mul (φ : V →+ ℤ) (f g : L R) : th φ (f * g) = th φ f * g + f * th φ g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f1 f2 h1 h2 => rw [add_mul, map_add, h1, h2, map_add]; ring
  | single a r =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g1 g2 h1 h2 => rw [mul_add, map_add, h1, h2, map_add]; ring
    | single b s =>
      rw [single_mul_single, th_single, th_single, th_single, single_mul_single, single_mul_single,
        ← single_add, map_add]
      congr 1
      push_cast
      ring

lemma th_pow (φ : V →+ ℤ) (f : L R) (k : ℕ) : th φ (f ^ (k+1)) = ((k+1 : ℕ) : L R) * f ^ k * th φ f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, th_mul, ih]
    push_cast
    ring

lemma th_ct (φ : V →+ ℤ) (f : L R) : (th φ f).coeff 0 = 0 := by
  rw [th_coeff, map_zero]; simp

lemma th_smul_int (φ : V →+ ℤ) (c : R) (f : L R) : th φ (single 0 c * f) = single 0 c * th φ f := by
  rw [th_mul, th_single, map_zero]; simp

end Basic

/-! Support bounds for linear forms -/

section WtB
variable {R : Type*} [CommRing R]

/-- Every monomial `m` of `f` has `φ m ≤ A`. -/
def WtB (φ : V →+ ℤ) (A : ℤ) (f : L R) : Prop := ∀ m ∈ f.coeff.support, φ m ≤ A

variable {φ : V →+ ℤ}

lemma WtB.mono {A B : ℤ} {f : L R} (h : WtB φ A f) (hAB : A ≤ B) : WtB φ B f :=
  fun m hm => (h m hm).trans hAB

lemma WtB.add {A : ℤ} {f g : L R} (hf : WtB φ A f) (hg : WtB φ A g) : WtB φ A (f + g) := by
  intro m hm
  rw [coeff_add] at hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
  · exact hf m h
  · exact hg m h

lemma WtB.neg {A : ℤ} {f : L R} (hf : WtB φ A f) : WtB φ A (-f) := by
  intro m hm
  rw [coeff_neg, Finsupp.support_neg] at hm
  exact hf m hm

lemma WtB.sub {A : ℤ} {f g : L R} (hf : WtB φ A f) (hg : WtB φ A g) : WtB φ A (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma WtB.zero (A : ℤ) : WtB φ A (0 : L R) := by
  intro m hm; simp at hm

lemma WtB.mul {A B : ℤ} {f g : L R} (hf : WtB φ A f) (hg : WtB φ B g) : WtB φ (A + B) (f * g) := by
  classical
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hm)
  rw [map_add]
  exact add_le_add (hf a ha) (hg b hb)

lemma WtB.single {A : ℤ} (m : V) (r : R) (h : φ m ≤ A) : WtB φ A (single m r : L R) := by
  intro n hn
  rw [coeff_single] at hn
  have := Finsupp.support_single_subset hn
  rw [Finset.mem_singleton] at this
  rw [this]; exact h

lemma WtB.one : WtB φ 0 (1 : L R) := by
  rw [one_def]; exact WtB.single _ _ (by simp)

lemma WtB.pow {A : ℤ} {f : L R} (hf : WtB φ A f) (k : ℕ) : WtB φ (k * A) (f ^ k) := by
  induction k with
  | zero => simpa using (WtB.one (φ := φ) (R := R))
  | succ k ih =>
    rw [pow_succ]
    have := ih.mul hf
    convert this using 1
    push_cast; ring

lemma WtB.th {A : ℤ} {f : L R} (hf : WtB φ A f) (ψ : V →+ ℤ) : WtB φ A (th ψ f) := by
  intro m hm
  apply hf m
  rw [Finsupp.mem_support_iff] at hm ⊢
  rw [th_coeff] at hm
  exact right_ne_zero_of_mul hm

lemma WtB.sum {A : ℤ} (s : Finset ℕ) (f : ℕ → L R) (h : ∀ i ∈ s, WtB φ A (f i)) :
    WtB φ A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WtB.zero (φ := φ) (R := R) A
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma WtB.map {S : Type*} [CommRing S] (F : R →+* S) {A : ℤ} {f : L R} (hf : WtB φ A f) :
    WtB φ A (mapRingHom V F f) := by
  intro m hm
  apply hf m
  rw [Finsupp.mem_support_iff] at hm ⊢
  rw [coeff_mapRingHom] at hm
  intro h0; apply hm; rw [h0, map_zero]

lemma ct_eq_zero {A : ℤ} {f : L R} (hf : WtB φ A f) (hA : A < 0) : f.coeff 0 = 0 := by
  by_contra h
  have := hf 0 (Finsupp.mem_support_iff.mpr h)
  rw [map_zero] at this
  omega

end WtB

/-! List data -/

section Lists
variable {R : Type*} [CommRing R]

/-- A Laurent polynomial from a list of (exponent, coefficient). -/
noncomputable def toL (l : List (V × ℤ)) : L R := (l.map (fun t => single t.1 (t.2 : R))).sum

lemma toL_nil : (toL [] : L R) = 0 := rfl

lemma toL_cons (t : V × ℤ) (l : List (V × ℤ)) :
    (toL (t :: l) : L R) = single t.1 (t.2 : R) + toL l := by
  simp [toL]

lemma map_toL {S : Type*} [CommRing S] (F : R →+* S) (l : List (V × ℤ)) :
    mapRingHom V F (toL l) = toL l := by
  induction l with
  | nil => simp [toL_nil]
  | cons t l ih => rw [toL_cons, toL_cons, map_add, ih, mapRingHom_single, map_intCast]

lemma toL_append (l1 l2 : List (V × ℤ)) : (toL (l1 ++ l2) : L R) = toL l1 + toL l2 := by
  simp [toL]

/-- Product of lists (no merging of equal exponents; computable). -/
def lmul (l1 l2 : List (V × ℤ)) : List (V × ℤ) :=
  l1.flatMap (fun a => l2.map (fun b => (a.1 + b.1, a.2 * b.2)))

lemma toL_map_single (a : V × ℤ) (l2 : List (V × ℤ)) :
    (toL (l2.map (fun b => (a.1 + b.1, a.2 * b.2))) : L R) = single a.1 (a.2 : R) * toL l2 := by
  induction l2 with
  | nil => simp [toL_nil]
  | cons b l ih =>
    rw [List.map_cons, toL_cons, ih, toL_cons, mul_add, single_mul_single]
    simp

lemma toL_lmul (l1 l2 : List (V × ℤ)) : (toL (lmul l1 l2) : L R) = toL l1 * toL l2 := by
  induction l1 with
  | nil => simp [lmul, toL_nil]
  | cons a l ih =>
    rw [lmul, List.flatMap_cons, toL_append, toL_map_single, ← lmul, ih, toL_cons, add_mul]

/-- Euler operator on lists (computable). -/
def thl (f : V → ℤ) (l : List (V × ℤ)) : List (V × ℤ) := l.map (fun t => (t.1, f t.1 * t.2))

lemma th_toL (φ : V →+ ℤ) (l : List (V × ℤ)) : th φ (toL l : L R) = toL (thl φ l) := by
  induction l with
  | nil => simp [toL_nil, thl]
  | cons t l ih =>
    rw [toL_cons, map_add, ih, th_single]
    simp [thl, toL_cons]

/-- Componentwise box check of the exponents of a list. -/
def inBox (a : V) (b : V) (l : List (V × ℤ)) : Bool :=
  l.all (fun t => decide (a.1 ≤ t.1.1 ∧ t.1.1 ≤ b.1 ∧ a.2.1 ≤ t.1.2.1 ∧ t.1.2.1 ≤ b.2.1 ∧
    a.2.2 ≤ t.1.2.2 ∧ t.1.2.2 ≤ b.2.2))

/-- Every monomial lies in the box `[a, b]`. -/
def Box (a b : V) (f : L R) : Prop := ∀ m ∈ f.coeff.support,
  a.1 ≤ m.1 ∧ m.1 ≤ b.1 ∧ a.2.1 ≤ m.2.1 ∧ m.2.1 ≤ b.2.1 ∧ a.2.2 ≤ m.2.2 ∧ m.2.2 ≤ b.2.2

lemma Box.mono {a b a' b' : V} {f : L R} (h : Box a b f) (h1 : a'.1 ≤ a.1) (h2 : b.1 ≤ b'.1)
    (h3 : a'.2.1 ≤ a.2.1) (h4 : b.2.1 ≤ b'.2.1) (h5 : a'.2.2 ≤ a.2.2) (h6 : b.2.2 ≤ b'.2.2) :
    Box a' b' f := by
  intro m hm
  have := h m hm
  omega

lemma Box.add {a b : V} {f g : L R} (hf : Box a b f) (hg : Box a b g) : Box a b (f + g) := by
  intro m hm
  rw [coeff_add] at hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
  · exact hf m h
  · exact hg m h

lemma Box.neg {a b : V} {f : L R} (hf : Box a b f) : Box a b (-f) := by
  intro m hm
  rw [coeff_neg, Finsupp.support_neg] at hm
  exact hf m hm

lemma Box.sub {a b : V} {f g : L R} (hf : Box a b f) (hg : Box a b g) : Box a b (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Box.mul {a b a' b' : V} {f g : L R} (hf : Box a b f) (hg : Box a' b' g) :
    Box (a + a') (b + b') (f * g) := by
  classical
  intro m hm
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset f g hm)
  have h1 := hf u hu
  have h2 := hg v hv
  simp only [Prod.fst_add, Prod.snd_add]
  omega

lemma Box.single {a b : V} (m : V) (r : R) (h : a.1 ≤ m.1 ∧ m.1 ≤ b.1 ∧ a.2.1 ≤ m.2.1 ∧ m.2.1 ≤ b.2.1 ∧
    a.2.2 ≤ m.2.2 ∧ m.2.2 ≤ b.2.2) : Box a b (single m r : L R) := by
  intro n hn
  rw [coeff_single] at hn
  have := Finsupp.support_single_subset hn
  rw [Finset.mem_singleton] at this
  rw [this]; exact h

lemma Box.toL {a b : V} (l : List (V × ℤ)) (h : inBox a b l = true) : Box a b (toL l : L R) := by
  induction l with
  | nil => intro m hm; simp [toL_nil] at hm
  | cons t l ih =>
    simp only [inBox, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toL_cons]
    apply Box.add _ (ih h.2)
    intro m hm
    rw [coeff_single] at hm
    have := Finsupp.support_single_subset hm
    rw [Finset.mem_singleton] at this
    rw [this]; exact h.1

end Lists

/-! The l1 norm over ℤ -/

section Norm

noncomputable def l1 (f : L ℤ) : ℤ := f.coeff.sum (fun _ a => |a|)

lemma l1_nonneg (f : L ℤ) : 0 ≤ l1 f := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma abs_coeff_le (f : L ℤ) (m : V) : |f.coeff m| ≤ l1 f := by
  by_cases h : m ∈ f.coeff.support
  · exact Finset.single_le_sum (f := fun m => |f.coeff m|) (fun _ _ => abs_nonneg _) h
  · rw [Finsupp.notMem_support_iff.mp h, abs_zero]; exact l1_nonneg f

lemma l1_add (f g : L ℤ) : l1 (f + g) ≤ l1 f + l1 g := by
  classical
  unfold l1
  rw [coeff_add, Finsupp.sum_of_support_subset (f.coeff + g.coeff) Finsupp.support_add _ (by simp),
    Finsupp.sum_of_support_subset f.coeff Finset.subset_union_left _ (by simp),
    Finsupp.sum_of_support_subset g.coeff Finset.subset_union_right _ (by simp),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun m _ => by simpa using abs_add_le (f.coeff m) (g.coeff m))

lemma l1_neg (f : L ℤ) : l1 (-f) = l1 f := by
  unfold l1
  rw [coeff_neg, Finsupp.sum, Finsupp.support_neg]
  simp [Finsupp.sum]

lemma l1_sub (f g : L ℤ) : l1 (f - g) ≤ l1 f + l1 g := by
  rw [sub_eq_add_neg]; exact (l1_add f (-g)).trans (by rw [l1_neg])

lemma l1_single (m : V) (c : ℤ) : l1 (single m c) = |c| := by
  unfold l1
  rw [coeff_single, Finsupp.sum_single_index (by simp)]

lemma l1_zero : l1 (0 : L ℤ) = 0 := by simp [l1]

lemma l1_fsum {ι : Type*} (s : Finset ι) (f : ι → L ℤ) : l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_add _ _).trans (add_le_add le_rfl ih)

lemma l1_mul (f g : L ℤ) : l1 (f * g) ≤ l1 f * l1 g := by
  calc l1 (f * g) = l1 (∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support,
        single (a + b) (f.coeff a * g.coeff b)) := by rw [mul_def]; rfl
    _ ≤ ∑ a ∈ f.coeff.support, l1 (∑ b ∈ g.coeff.support, single (a + b) (f.coeff a * g.coeff b)) :=
        l1_fsum _ _
    _ ≤ ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support, l1 (single (a + b) (f.coeff a * g.coeff b)) :=
        Finset.sum_le_sum (fun a _ => l1_fsum _ _)
    _ = ∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support, |f.coeff a| * |g.coeff b| := by
        simp only [l1_single, abs_mul]
    _ = l1 f * l1 g := by rw [l1, l1, Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum]

/-- Sum of absolute values of a list. -/
def labs (l : List (V × ℤ)) : ℤ := l.foldr (fun t acc => |t.2| + acc) 0

lemma l1_toL (l : List (V × ℤ)) : l1 (toL l) ≤ labs l := by
  induction l with
  | nil => simp [toL_nil, l1_zero, labs]
  | cons t l ih =>
    rw [toL_cons]
    refine (l1_add _ _).trans ?_
    rw [l1_single]
    simp only [labs, List.foldr_cons] at ih ⊢
    simp only [Int.cast_id]
    linarith

end Norm

/-! Kronecker evaluation -/

section Kron

/-- Exponent of `T` for the monomial `m` (computable). -/
def kexp (d1 d2 : ℤ) (m : V) : ℤ := m.1 + d1 * m.2.1 + d1 * d2 * m.2.2

def kexpHom (d1 d2 : ℤ) : V →+ ℤ where
  toFun := kexp d1 d2
  map_zero' := by simp [kexp]
  map_add' a b := by simp only [kexp, Prod.fst_add, Prod.snd_add]; ring

/-- The monoid hom `m ↦ T^(kexp m)` into `ℚ`. -/
noncomputable def kmon (T : ℚ) (hT : T ≠ 0) (d1 d2 : ℤ) : Multiplicative V →* ℚ where
  toFun m := T ^ (kexp d1 d2 (Multiplicative.toAdd m))
  map_one' := by
    show T ^ kexp d1 d2 (Multiplicative.toAdd 1) = 1
    simp [kexp]
  map_mul' a b := by
    show T ^ kexp d1 d2 (Multiplicative.toAdd (a * b)) =
      T ^ kexp d1 d2 (Multiplicative.toAdd a) * T ^ kexp d1 d2 (Multiplicative.toAdd b)
    rw [toAdd_mul, ← zpow_add₀ hT]
    congr 1
    exact (kexpHom d1 d2).map_add _ _

noncomputable def ev (T : ℚ) (hT : T ≠ 0) (d1 d2 : ℤ) : L ℤ →+* ℚ :=
  (AddMonoidAlgebra.lift ℤ ℚ V (kmon T hT d1 d2)).toRingHom

lemma ev_single (T : ℚ) (hT : T ≠ 0) (d1 d2 : ℤ) (m : V) (c : ℤ) :
    ev T hT d1 d2 (single m c) = c * T ^ (kexp d1 d2 m) := by
  simp [ev, kmon]

/-- Integer value of a list: `Σ c · T^(kexp m + S)` (all exponents nonnegative). -/
def kv (T : ℕ) (d1 d2 S : ℤ) (l : List (V × ℤ)) : ℤ :=
  l.foldr (fun t acc => t.2 * ((T ^ (kexp d1 d2 t.1 + S).toNat : ℕ) : ℤ) + acc) 0

def kpos (d1 d2 S : ℤ) (l : List (V × ℤ)) : Bool := l.all (fun t => decide (0 ≤ kexp d1 d2 t.1 + S))

lemma ev_toL (T : ℕ) (hT : (T : ℚ) ≠ 0) (d1 d2 S : ℤ) (l : List (V × ℤ)) (h : kpos d1 d2 S l = true) :
    ev T hT d1 d2 (toL l) * (T : ℚ) ^ S = kv T d1 d2 S l := by
  induction l with
  | nil => simp [toL_nil, kv]
  | cons t l ih =>
    simp only [kpos, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toL_cons, map_add, add_mul, ih h.2, ev_single]
    simp only [kv, List.foldr_cons]
    push_cast
    rw [mul_assoc, ← zpow_add₀ hT, ← zpow_natCast, Int.toNat_of_nonneg h.1]

/-- A Laurent polynomial over `ℤ` with small coefficients and `kexp` injective on its support
vanishes if its Kronecker value does. -/
theorem eq_zero_of_ev (T : ℕ) (hT : (T : ℚ) ≠ 0) (d1 d2 : ℤ) (P : L ℤ)
    (hinj : ∀ a ∈ P.coeff.support, ∀ b ∈ P.coeff.support, kexp d1 d2 a = kexp d1 d2 b → a = b)
    (hbd : ∀ m, |P.coeff m| < T) (h : ev T hT d1 d2 P = 0) : P = 0 := by
  classical
  by_contra hP
  have hne : P.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0; exact hP (AddMonoidAlgebra.ext h0)
  obtain ⟨m0, hm0, hmin⟩ := P.coeff.support.exists_min_image (kexp d1 d2) hne
  set e0 := kexp d1 d2 m0
  -- integer version of `T^(-e0) · ev P`
  set N : ℤ := ∑ m ∈ P.coeff.support, P.coeff m * ((T ^ (kexp d1 d2 m - e0).toNat : ℕ) : ℤ) with hN
  have hev : ev T hT d1 d2 P = ∑ m ∈ P.coeff.support, (P.coeff m : ℚ) * (T : ℚ) ^ (kexp d1 d2 m) := by
    rw [show ev T hT d1 d2 P = (AddMonoidAlgebra.lift ℤ ℚ V (kmon T hT d1 d2)) P from rfl,
      AddMonoidAlgebra.lift_apply]
    unfold Finsupp.sum
    apply Finset.sum_congr rfl
    intro m _
    dsimp only
    rw [zsmul_eq_mul]
    rfl
  have hNq : (N : ℚ) * (T : ℚ) ^ e0 = 0 := by
    rw [← h, hev, hN]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by linarith [hmin m hm]), ← zpow_add₀ hT]
    congr 2; ring
  have hN0 : N = 0 := by
    have := (mul_eq_zero.mp hNq).resolve_right (zpow_ne_zero _ hT)
    exact_mod_cast this
  -- the lowest digit
  have hsplit : N = P.coeff m0 + ∑ m ∈ P.coeff.support.erase m0,
      P.coeff m * ((T ^ (kexp d1 d2 m - e0).toNat : ℕ) : ℤ) := by
    rw [hN, ← Finset.add_sum_erase _ _ hm0]
    simp [e0]
  have hdvd : (T : ℤ) ∣ ∑ m ∈ P.coeff.support.erase m0,
      P.coeff m * ((T ^ (kexp d1 d2 m - e0).toNat : ℕ) : ℤ) := by
    apply Finset.dvd_sum
    intro m hm
    have hm' := Finset.mem_of_mem_erase hm
    have hne' : m ≠ m0 := Finset.ne_of_mem_erase hm
    have hlt : e0 < kexp d1 d2 m := by
      rcases (hmin m hm').lt_or_eq with h1 | h1
      · exact h1
      · exact absurd (hinj m hm' m0 hm0 h1.symm) hne'
    have hpos : 0 < (kexp d1 d2 m - e0).toNat := by omega
    apply Dvd.dvd.mul_left
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hpos
    rw [hk, pow_succ]
    push_cast
    exact Dvd.intro_left _ rfl
  have hd0 : (T : ℤ) ∣ P.coeff m0 := by
    have : P.coeff m0 = N - ∑ m ∈ P.coeff.support.erase m0,
        P.coeff m * ((T ^ (kexp d1 d2 m - e0).toNat : ℕ) : ℤ) := by rw [hsplit]; ring
    rw [this, hN0, zero_sub]
    exact (dvd_neg).mpr hdvd
  have hz : P.coeff m0 = 0 := Int.eq_zero_of_abs_lt_dvd hd0 (hbd m0)
  exact (Finsupp.mem_support_iff.mp hm0) hz

end Kron

end A202750Four

-- ===== ACert =====
/-! The localised certificate argument over an arbitrary commutative ring, without power series:
the inverse of the pole factor `h` is truncated at a corner, the error has very negative weight.
General weight `wt w` (a linear form), corner monomial `v`, weight bounds `K` for `G`, `H` and `KR` for the
`R_i`. -/

namespace A202750Four
open AddMonoidAlgebra

def px : V →+ ℤ where
  toFun m := m.1
  map_zero' := rfl
  map_add' _ _ := rfl

def py : V →+ ℤ where
  toFun m := m.2.1
  map_zero' := rfl
  map_add' _ _ := rfl

def pz : V →+ ℤ where
  toFun m := m.2.2
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Computable linear form `m ↦ w.1 m.1 + w.2.1 m.2.1 + w.2.2 m.2.2`. -/
def wtf (w : V) (m : V) : ℤ := w.1 * m.1 + w.2.1 * m.2.1 + w.2.2 * m.2.2

/-- The weight `w · m`. -/
def wt (w : V) : V →+ ℤ where
  toFun := wtf w
  map_zero' := by simp [wtf]
  map_add' a b := by simp only [wtf, Prod.fst_add, Prod.snd_add]; ring

lemma wt_apply (w m : V) : wt w m = wtf w m := rfl

section
variable {R : Type*} [CommRing R]

lemma WtB.of_all (w : V) (l : List (V × ℤ)) (A : ℤ) (h : l.all (fun t => decide (wtf w t.1 ≤ A)) = true) :
    WtB (wt w) A (toL l : L R) := by
  induction l with
  | nil => intro m hm; simp [toL_nil] at hm
  | cons t l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [toL_cons]
    exact (WtB.single t.1 _ h.1).add (ih h.2)

noncomputable def ct : L R →+ R where
  toFun f := f.coeff 0
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ct_apply (f : L R) : ct f = f.coeff 0 := rfl

lemma ct_natCast_mul (k : ℕ) (f : L R) : ct ((k : L R) * f) = (k : R) * ct f := by
  rw [ct_apply, ct_apply, natCast_def, coeff_single_mul_apply]
  simp

/-- One summand of the certificate, rewritten: `θ` is any Euler operator. -/
lemma piece (δ : V →+ ℤ) (G h g R0 E : L R) (n : ℕ) (hE : th δ (h * g) = - th δ E) :
    G ^ n * (G * h * th δ R0 - R0 * th δ (G * h)) * g ^ 2 =
      (h * g) * th δ (G ^ (n+1) * R0 * g) - ((n+2 : ℕ) : L R) * ((h * g) * (G ^ n * th δ G * R0 * g))
        + G ^ (n+1) * R0 * g * th δ E := by
  have e1 : th δ (G ^ (n+1) * R0 * g) =
      ((n+1 : ℕ) : L R) * G ^ n * th δ G * R0 * g + G ^ (n+1) * th δ R0 * g + G ^ (n+1) * R0 * th δ g := by
    rw [th_mul, th_mul, th_pow]; ring
  have e2 : th δ (G * h) = th δ G * h + G * th δ h := th_mul _ _ _
  have e3 : th δ h * g + h * th δ g = - th δ E := by rw [← hE, th_mul]
  rw [e1, e2]
  push_cast
  linear_combination (-(G ^ (n+1) * R0 * g)) * e3

lemma ct_th (δ : V →+ ℤ) (f : L R) : ct (th δ f) = 0 := th_ct δ f

theorem cert_main (φ : V →+ ℤ) (G H h r R1 R2 R3 : L R) (c ci : R) (v : V) (K KR : ℤ)
    (hid : H * h ^ 2 = (G * h * th px R1 - R1 * th px (G * h)) + (G * h * th py R2 - R2 * th py (G * h))
      + (G * h * th pz R3 - R3 * th pz (G * h)))
    (hh : h = single v 1 * (single 0 c + r)) (hv : 0 ≤ φ v) (hc : c * ci = 1)
    (hr : WtB φ (-1) r) (hG : WtB φ K G) (hH : WtB φ K H)
    (hR1 : WtB φ KR R1) (hR2 : WtB φ KR R2) (hR3 : WtB φ KR R3) (hK : 0 ≤ K) (hKR : 0 ≤ KR) (n : ℕ) :
    ∃ X : R, ct (G ^ n * H) = ((n+2 : ℕ) : R) * X := by
  set e : L R := -(single 0 ci * r) with he
  set M : ℕ := ((n : ℤ) * K + K + KR).toNat + 1 with hM
  have hnK : 0 ≤ (n : ℤ) * K := mul_nonneg (Int.natCast_nonneg n) hK
  have hMz : (M : ℤ) = (n : ℤ) * K + K + KR + 1 := by
    have h0 : 0 ≤ (n : ℤ) * K + K + KR := by linarith
    rw [hM]; push_cast; rw [Int.toNat_of_nonneg h0]
  have hn1 : ((n + 1 : ℕ) : ℤ) * K = (n : ℤ) * K + K := by push_cast; ring
  set E : L R := e ^ M with hEdef
  set S : L R := ∑ k ∈ Finset.range M, e ^ k with hS
  set g : L R := single (-v) ci * S with hg
  -- the truncated inverse
  have hhg : h * g = 1 - E := by
    have h1 : single v (1 : R) * single (-v) ci = single 0 ci := by
      rw [single_mul_single, one_mul, add_neg_cancel]
    have h2 : (single 0 c + r) * single 0 ci = 1 - e := by
      rw [he, add_mul, single_mul_single, add_zero, hc, ← one_def]; ring
    have h3 : (1 - e) * S = 1 - E := mul_neg_geom_sum e M
    rw [hh, hg]
    linear_combination ((single 0 c + r) * S) * h1 + S * h2 + h3
  -- weights
  have he_w : WtB φ (-1) e := by
    have := (WtB.single (φ := φ) (A := 0) (0 : V) ci (by simp)).mul hr
    rw [he]
    simpa using this.neg
  have hpow : ∀ k : ℕ, WtB φ 0 (e ^ k) := fun k => (he_w.pow k).mono (by
    have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    linarith)
  have hg_w : WtB φ 0 g := by
    have h1 := WtB.single (φ := φ) (R := R) (-v) ci (le_refl _)
    have h2 := WtB.sum (φ := φ) (A := 0) (Finset.range M) (fun k => e ^ k) (fun k _ => hpow k)
    refine (h1.mul h2).mono ?_
    rw [map_neg]; linarith
  have hE_w : WtB φ (-(M : ℤ)) E := (he_w.pow M).mono (by linarith)
  have hGn : ∀ k : ℕ, WtB φ (k * K) (G ^ k) := fun k => hG.pow k
  -- the identity, summed
  have hthE : ∀ δ : V →+ ℤ, th δ (h * g) = - th δ E := by
    intro δ
    rw [hhg, map_sub]
    have : th δ (1 : L R) = 0 := by rw [one_def, th_single]; simp
    rw [this, zero_sub]
  have key : G ^ n * H * (1 - E) ^ 2 =
      ((1 - E) * th px (G ^ (n+1) * R1 * g) - ((n+2 : ℕ) : L R) * ((1 - E) * (G ^ n * th px G * R1 * g))
        + G ^ (n+1) * R1 * g * th px E)
      + ((1 - E) * th py (G ^ (n+1) * R2 * g) - ((n+2 : ℕ) : L R) * ((1 - E) * (G ^ n * th py G * R2 * g))
        + G ^ (n+1) * R2 * g * th py E)
      + ((1 - E) * th pz (G ^ (n+1) * R3 * g) - ((n+2 : ℕ) : L R) * ((1 - E) * (G ^ n * th pz G * R3 * g))
        + G ^ (n+1) * R3 * g * th pz E) := by
    have p1 := piece px G h g R1 E n (hthE px)
    have p2 := piece py G h g R2 E n (hthE py)
    have p3 := piece pz G h g R3 E n (hthE pz)
    rw [hhg] at p1 p2 p3
    linear_combination p1 + p2 + p3 + G ^ n * g ^ 2 * hid - G ^ n * H * (h * g + 1 - E) * hhg
  -- constant terms
  have v1 : ct (G ^ n * H * E) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (φ := φ) (A := (n : ℤ) * K + K + -(M : ℤ))
    · exact ((hGn n).mul hH).mul hE_w
    · rw [hMz]; linarith
  have v2 : ct (G ^ n * H * (E * (1 - E))) = 0 := by
    rw [ct_apply]
    apply ct_eq_zero (φ := φ) (A := (n : ℤ) * K + K + (-(M : ℤ) + 0))
    · exact ((hGn n).mul hH).mul (hE_w.mul ((WtB.one (φ := φ)).sub (hE_w.mono (by linarith))))
    · rw [hMz]; linarith
  have vW : ∀ (δ : V →+ ℤ) (R0 : L R), WtB φ KR R0 →
      ct ((1 - E) * th δ (G ^ (n+1) * R0 * g)) = 0 := by
    intro δ R0 hR0
    rw [sub_mul, one_mul, map_sub, ct_th, zero_sub, neg_eq_zero, ct_apply]
    apply ct_eq_zero (φ := φ) (A := -(M : ℤ) + (((n+1 : ℕ) : ℤ) * K + KR + 0))
    · exact hE_w.mul ((((hGn (n+1)).mul hR0).mul hg_w).th δ)
    · rw [hMz]; linarith
  have vE : ∀ (δ : V →+ ℤ) (R0 : L R), WtB φ KR R0 → ct (G ^ (n+1) * R0 * g * th δ E) = 0 := by
    intro δ R0 hR0
    rw [ct_apply]
    apply ct_eq_zero (φ := φ) (A := ((n+1 : ℕ) : ℤ) * K + KR + 0 + -(M : ℤ))
    · exact (((hGn (n+1)).mul hR0).mul hg_w).mul (hE_w.th δ)
    · rw [hMz]; linarith
  refine ⟨-(ct ((1 - E) * (G ^ n * th px G * R1 * g)) + ct ((1 - E) * (G ^ n * th py G * R2 * g))
    + ct ((1 - E) * (G ^ n * th pz G * R3 * g))), ?_⟩
  have hsq : G ^ n * H * (1 - E) ^ 2 = G ^ n * H - G ^ n * H * E - G ^ n * H * (E * (1 - E)) := by ring
  have hct := congrArg ct key
  rw [hsq] at hct
  simp only [map_add, map_sub, ct_natCast_mul, v1, v2, vW px R1 hR1, vW py R2 hR2, vW pz R3 hR3,
    vE px R1 hR1, vE py R2 hR2, vE pz R3 hR3] at hct
  linear_combination hct

end

end A202750Four

-- ===== AIdent =====
/-! From an integer identity of Kronecker values (checked by the kernel) to the certificate identity
in the Laurent ring. All lists lie in one box `[lo, hi]`; the difference of the two sides then lies in
`[3 lo, 3 hi]`, where `m ↦ m.1 + d1 m.2.1 + d1 d2 m.2.2` is injective as soon as `3 (hi - lo) < d`. -/

namespace A202750Four
open AddMonoidAlgebra

lemma l1_mul3 (a b c : L ℤ) {A B C : ℤ} (ha : l1 a ≤ A) (hb : l1 b ≤ B) (hc : l1 c ≤ C) :
    l1 (a * b * c) ≤ A * B * C := by
  have h0a := l1_nonneg a
  have h0b := l1_nonneg b
  have h0c := l1_nonneg c
  calc l1 (a * b * c) ≤ l1 a * l1 b * l1 c :=
        (l1_mul _ _).trans (mul_le_mul_of_nonneg_right (l1_mul _ _) h0c)
    _ ≤ A * B * C := by
        apply mul_le_mul (mul_le_mul ha hb h0b (h0a.trans ha)) hc h0c
        exact mul_nonneg (h0a.trans ha) (h0b.trans hb)

/-- One summand `G h θR - R (θG h + G θh)` of the certificate. -/
noncomputable def term (G h R tR tG th' : L ℤ) : L ℤ := G * h * tR - R * (tG * h + G * th')

lemma l1_term (G h R tR tG th' : L ℤ) {g hh r tr tg t : ℤ} (h1 : l1 G ≤ g) (h2 : l1 h ≤ hh)
    (h3 : l1 R ≤ r) (h4 : l1 tR ≤ tr) (h5 : l1 tG ≤ tg) (h6 : l1 th' ≤ t) :
    l1 (term G h R tR tG th') ≤ g * hh * tr + (r * tg * hh + r * g * t) := by
  unfold term
  refine (l1_sub _ _).trans (add_le_add (l1_mul3 _ _ _ h1 h2 h4) ?_)
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  exact (l1_add _ _).trans (add_le_add (l1_mul3 _ _ _ h3 h5 h2) (l1_mul3 _ _ _ h3 h1 h6))

/-- Injectivity of the Kronecker exponent on a box. -/
lemma kexp_inj (d1 d2 : ℤ) (lo hi a b : V)
    (hd1 : hi.1 - lo.1 < d1) (hd2 : hi.2.1 - lo.2.1 < d2)
    (ha : lo.1 ≤ a.1 ∧ a.1 ≤ hi.1 ∧ lo.2.1 ≤ a.2.1 ∧ a.2.1 ≤ hi.2.1 ∧ lo.2.2 ≤ a.2.2 ∧ a.2.2 ≤ hi.2.2)
    (hb : lo.1 ≤ b.1 ∧ b.1 ≤ hi.1 ∧ lo.2.1 ≤ b.2.1 ∧ b.2.1 ≤ hi.2.1 ∧ lo.2.2 ≤ b.2.2 ∧ b.2.2 ≤ hi.2.2)
    (h : kexp d1 d2 a = kexp d1 d2 b) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [kexp] at h
  dsimp only at ha hb
  have hd1p : 0 < d1 := by omega
  have hd2p : 0 < d2 := by omega
  have e0 : (a1 - b1) + d1 * ((a2 - b2) + d2 * (a3 - b3)) = 0 := by linear_combination h
  have h1 : a1 - b1 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (m := d1)
    · exact ⟨-((a2 - b2) + d2 * (a3 - b3)), by linear_combination e0⟩
    · rw [abs_lt]; constructor <;> omega
  have e1 : d1 * ((a2 - b2) + d2 * (a3 - b3)) = 0 := by linear_combination e0 - h1
  have e2 : (a2 - b2) + d2 * (a3 - b3) = 0 := (mul_eq_zero.mp e1).resolve_left hd1p.ne'
  have h2 : a2 - b2 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (m := d2)
    · exact ⟨-(a3 - b3), by linear_combination e2⟩
    · rw [abs_lt]; constructor <;> omega
  have e3 : d2 * (a3 - b3) = 0 := by linear_combination e2 - h2
  have h3 : a3 - b3 = 0 := (mul_eq_zero.mp e3).resolve_left hd2p.ne'
  have : a1 = b1 := by linarith
  have : a2 = b2 := by linarith
  have : a3 = b3 := by linarith
  subst_vars; rfl

set_option maxHeartbeats 2000000 in
theorem ident_of_kron (D : ℤ) (H h G R1 R2 R3 : List (V × ℤ)) (lo hi : V) (d1 d2 : ℤ)
    (T : ℕ) (hT : (T : ℚ) ≠ 0) (S : ℤ)
    (hd1 : 3 * hi.1 - 3 * lo.1 < d1) (hd2 : 3 * hi.2.1 - 3 * lo.2.1 < d2)
    (hbox : (inBox lo hi H && inBox lo hi h && inBox lo hi G &&
      inBox lo hi (thl px G) && inBox lo hi (thl py G) && inBox lo hi (thl pz G) &&
      inBox lo hi (thl px h) && inBox lo hi (thl py h) && inBox lo hi (thl pz h) &&
      inBox lo hi R1 && inBox lo hi R2 && inBox lo hi R3 &&
      inBox lo hi (thl px R1) && inBox lo hi (thl py R2) && inBox lo hi (thl pz R3)) = true)
    (hpos : (kpos d1 d2 S H && kpos d1 d2 S h && kpos d1 d2 S G &&
      kpos d1 d2 S (thl px G) && kpos d1 d2 S (thl py G) && kpos d1 d2 S (thl pz G) &&
      kpos d1 d2 S (thl px h) && kpos d1 d2 S (thl py h) && kpos d1 d2 S (thl pz h) &&
      kpos d1 d2 S R1 && kpos d1 d2 S R2 && kpos d1 d2 S R3 &&
      kpos d1 d2 S (thl px R1) && kpos d1 d2 S (thl py R2) && kpos d1 d2 S (thl pz R3)) = true)
    (hbd : |D| * labs H * labs h * labs h +
      ((labs G * labs h * labs (thl px R1) + (labs R1 * labs (thl px G) * labs h + labs R1 * labs G * labs (thl px h))) +
       (labs G * labs h * labs (thl py R2) + (labs R2 * labs (thl py G) * labs h + labs R2 * labs G * labs (thl py h))) +
       (labs G * labs h * labs (thl pz R3) + (labs R3 * labs (thl pz G) * labs h + labs R3 * labs G * labs (thl pz h))))
      < T)
    (hk : D * kv T d1 d2 S H * kv T d1 d2 S h * kv T d1 d2 S h -
      ((kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl px R1) - kv T d1 d2 S R1 *
          (kv T d1 d2 S (thl px G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl px h))) +
       (kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl py R2) - kv T d1 d2 S R2 *
          (kv T d1 d2 S (thl py G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl py h))) +
       (kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl pz R3) - kv T d1 d2 S R3 *
          (kv T d1 d2 S (thl pz G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl pz h)))) = 0) :
    single 0 D * toL H * toL h ^ 2 =
      (toL G * toL h * th px (toL R1) - toL R1 * th px (toL G * toL h)) +
      (toL G * toL h * th py (toL R2) - toL R2 * th py (toL G * toL h)) +
      (toL G * toL h * th pz (toL R3) - toL R3 * th pz (toL G * toL h)) := by
  simp only [Bool.and_eq_true] at hbox hpos
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bH, bh⟩, bG⟩, bGx⟩, bGy⟩, bGz⟩, bhx⟩, bhy⟩, bhz⟩, b1⟩, b2⟩, b3⟩, bt1⟩, bt2⟩, bt3⟩ := hbox
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨pH, ph⟩, pG⟩, pGx⟩, pGy⟩, pGz⟩, phx⟩, phy⟩, phz⟩, p1⟩, p2⟩, p3⟩, pt1⟩, pt2⟩, pt3⟩ := hpos
  rw [th_mul, th_mul, th_mul, th_toL, th_toL, th_toL, th_toL, th_toL, th_toL, th_toL, th_toL, th_toL]
  rw [← sub_eq_zero]
  set P : L ℤ := single 0 D * toL H * toL h ^ 2 -
      (term (toL G) (toL h) (toL R1) (toL (thl px R1)) (toL (thl px G)) (toL (thl px h)) +
       term (toL G) (toL h) (toL R2) (toL (thl py R2)) (toL (thl py G)) (toL (thl py h)) +
       term (toL G) (toL h) (toL R3) (toL (thl pz R3)) (toL (thl pz G)) (toL (thl pz h))) with hP
  have hPeq : single 0 D * toL H * toL h ^ 2 -
      ((toL G * toL h * toL (thl px R1) - toL R1 * (toL (thl px G) * toL h + toL G * toL (thl px h))) +
       (toL G * toL h * toL (thl py R2) - toL R2 * (toL (thl py G) * toL h + toL G * toL (thl py h))) +
       (toL G * toL h * toL (thl pz R3) - toL R3 * (toL (thl pz G) * toL h + toL G * toL (thl pz h)))) = P := by
    rw [hP]; simp only [term]
  rw [hPeq]
  -- box of P
  have BT : ∀ (lR : List (V × ℤ)) (lt lg lh' : List (V × ℤ)), inBox lo hi lR = true →
      inBox lo hi lt = true → inBox lo hi lg = true → inBox lo hi lh' = true →
      Box (lo + lo + lo) (hi + hi + hi) (term (toL G) (toL h) (toL lR) (toL lt) (toL lg) (toL lh')) := by
    intro lR lt lg lh' hR ht hg hh'
    unfold term
    have a1 := ((Box.toL (R := ℤ) G bG).mul (Box.toL h bh)).mul (Box.toL lt ht)
    have a2 := (Box.toL (R := ℤ) lR hR).mul ((Box.toL lg hg).mul (Box.toL h bh))
    have a3 := (Box.toL (R := ℤ) lR hR).mul ((Box.toL G bG).mul (Box.toL lh' hh'))
    rw [← add_assoc, ← add_assoc] at a2 a3
    apply Box.sub a1
    rw [mul_add]
    exact Box.add a2 a3
  have BP : Box (lo + lo + lo) (hi + hi + hi) P := by
    have bD : Box (0 : V) 0 (single (0 : V) D : L ℤ) := Box.single _ _ (by simp)
    have a0 := (bD.mul (Box.toL H bH)).mul ((Box.toL (R := ℤ) h bh).mul (Box.toL h bh))
    rw [zero_add, zero_add, ← add_assoc, ← add_assoc] at a0
    rw [hP, sq]
    exact Box.sub a0 (((BT R1 _ _ _ b1 bt1 bGx bhx).add (BT R2 _ _ _ b2 bt2 bGy bhy)).add
      (BT R3 _ _ _ b3 bt3 bGz bhz))
  -- coefficient bound
  have hl1 : l1 P ≤ |D| * labs H * labs h * labs h +
      ((labs G * labs h * labs (thl px R1) + (labs R1 * labs (thl px G) * labs h + labs R1 * labs G * labs (thl px h))) +
       (labs G * labs h * labs (thl py R2) + (labs R2 * labs (thl py G) * labs h + labs R2 * labs G * labs (thl py h))) +
       (labs G * labs h * labs (thl pz R3) + (labs R3 * labs (thl pz G) * labs h + labs R3 * labs G * labs (thl pz h)))) := by
    rw [hP]
    refine (l1_sub _ _).trans (add_le_add ?_ ?_)
    · rw [sq, ← mul_assoc]
      refine (l1_mul _ _).trans ?_
      have hh0 := l1_nonneg (toL (R := ℤ) h)
      have e1 := l1_mul3 (single 0 D) (toL H) (toL h) (le_of_eq (l1_single 0 D)) (l1_toL H) (l1_toL h)
      have e0 : 0 ≤ |D| * labs H * labs h := le_trans (l1_nonneg _) e1
      exact mul_le_mul e1 (l1_toL h) hh0 e0
    · refine (l1_add _ _).trans (add_le_add ((l1_add _ _).trans (add_le_add ?_ ?_)) ?_) <;>
        exact l1_term _ _ _ _ _ _ (l1_toL _) (l1_toL _) (l1_toL _) (l1_toL _) (l1_toL _) (l1_toL _)
  apply eq_zero_of_ev T hT d1 d2 P
  · intro a ha b hb hab
    have h1 := BP a ha
    have h2 := BP b hb
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    exact kexp_inj d1 d2 (lo + lo + lo) (hi + hi + hi) a b
      (by simp only [Prod.fst_add]; linarith) (by simp only [Prod.fst_add, Prod.snd_add]; linarith)
      (by simp only [Prod.fst_add, Prod.snd_add]; exact h1)
      (by simp only [Prod.fst_add, Prod.snd_add]; exact h2) hab
  · intro m
    exact lt_of_le_of_lt ((abs_coeff_le P m).trans hl1) hbd
  · -- the Kronecker value
    have e := fun (l : List (V × ℤ)) (hl : kpos d1 d2 S l = true) => ev_toL T hT d1 d2 S l hl
    have eD : ev T hT d1 d2 (single 0 D) = D := by rw [ev_single]; simp [kexp]
    have hTS : ((T : ℚ) ^ S) ≠ 0 := zpow_ne_zero _ hT
    have hmain : ev T hT d1 d2 P * ((T : ℚ) ^ S * (T : ℚ) ^ S * (T : ℚ) ^ S) =
        ((D * kv T d1 d2 S H * kv T d1 d2 S h * kv T d1 d2 S h -
      ((kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl px R1) - kv T d1 d2 S R1 *
          (kv T d1 d2 S (thl px G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl px h))) +
       (kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl py R2) - kv T d1 d2 S R2 *
          (kv T d1 d2 S (thl py G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl py h))) +
       (kv T d1 d2 S G * kv T d1 d2 S h * kv T d1 d2 S (thl pz R3) - kv T d1 d2 S R3 *
          (kv T d1 d2 S (thl pz G) * kv T d1 d2 S h + kv T d1 d2 S G * kv T d1 d2 S (thl pz h)))) : ℤ) : ℚ) := by
      rw [hP]
      simp only [term, map_sub, map_add, map_mul, map_pow, eD]
      push_cast
      rw [← e H pH, ← e h ph, ← e G pG, ← e R1 p1, ← e R2 p2, ← e R3 p3, ← e _ pGx, ← e _ pGy, ← e _ pGz,
        ← e _ phx, ← e _ phy, ← e _ phz, ← e _ pt1, ← e _ pt2, ← e _ pt3]
      ring
    rw [hk, Int.cast_zero] at hmain
    exact (mul_eq_zero.mp hmain).resolve_right (mul_ne_zero (mul_ne_zero hTS hTS) hTS)

end A202750Four

-- ===== AFinal =====
/-! The certificate over `ZMod (p^s)` for every prime `p` not dividing `D·c` (`c` the corner coefficient). -/

namespace A202750Four
open AddMonoidAlgebra

lemma map_th {R : Type*} [CommRing R] (φ : V →+ ℤ) (f : L ℤ) :
    mapRingHom V (Int.castRingHom R) (th φ f) = th φ (mapRingHom V (Int.castRingHom R) f) := by
  apply ext'; intro m
  simp [th_coeff]

/-- The certificate argument for given data, over any ring where `c` and `D` are units. -/
theorem cert_R {R : Type*} [CommRing R] (lG lH : List (V × ℤ)) (cD c : ℤ) (v w : V) (K KR : ℤ)
    (lh lr lR1 lR2 lR3 : List (V × ℤ))
    (hid : single 0 cD * toL lH * toL lh ^ 2 =
      (toL lG * toL lh * th px (toL lR1) - toL lR1 * th px (toL lG * toL lh)) +
      (toL lG * toL lh * th py (toL lR2) - toL lR2 * th py (toL lG * toL lh)) +
      (toL lG * toL lh * th pz (toL lR3) - toL lR3 * th pz (toL lG * toL lh)))
    (hlh : lh = lmul [(v, 1)] (((0,0,0), c) :: lr)) (hv : 0 ≤ wtf w v)
    (hrw : lr.all (fun t => decide (wtf w t.1 ≤ -1)) = true)
    (hGw : lG.all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hHw : lH.all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hRw : (lR1.all (fun t => decide (wtf w t.1 ≤ KR)) && lR2.all (fun t => decide (wtf w t.1 ≤ KR)) &&
      lR3.all (fun t => decide (wtf w t.1 ≤ KR))) = true) (hK : 0 ≤ K) (hKR : 0 ≤ KR)
    (ci Di : R) (hc : (c : R) * ci = 1) (hD : (cD : R) * Di = 1) (n : ℕ) :
    ∃ X : R, ct ((toL lG : L R) ^ n * toL lH) = ((n+2 : ℕ) : R) * X := by
  simp only [Bool.and_eq_true] at hRw
  obtain ⟨⟨r1, r2⟩, r3⟩ := hRw
  have hm := congrArg (mapRingHom V (Int.castRingHom R)) hid
  simp only [map_add, map_sub, map_mul, map_pow, map_th, map_toL, mapRingHom_single, eq_intCast] at hm
  have hDi : single (0 : V) Di * single 0 (cD : R) = 1 := by
    rw [single_mul_single, add_zero, mul_comm, hD, one_def]
  have ths : ∀ (φ : V →+ ℤ) (f : L R), th φ (single 0 Di * f) = single 0 Di * th φ f :=
    fun φ f => th_smul_int φ Di f
  have sR : ∀ l : List (V × ℤ), l.all (fun t => decide (wtf w t.1 ≤ KR)) = true →
      WtB (wt w) KR (single 0 Di * toL l : L R) :=
    fun l hl => ((WtB.single (φ := wt w) (A := 0) 0 Di (by simp)).mul (WtB.of_all w l KR hl)).mono
      (by simp)
  apply cert_main (wt w) (toL lG) (toL lH) (toL lh) (toL lr) (single 0 Di * toL lR1) (single 0 Di * toL lR2)
    (single 0 Di * toL lR3) (c : R) ci v K KR
  · rw [ths, ths, ths]
    linear_combination (single (0 : V) Di) * hm - (toL lH * toL lh ^ 2) * hDi
  · rw [hlh, toL_lmul, toL_cons, toL_cons, toL_nil, add_zero]
    simp
    rfl
  · rw [wt_apply]; exact hv
  · exact hc
  · exact WtB.of_all w lr (-1) hrw
  · exact WtB.of_all w lG K hGw
  · exact WtB.of_all w lH K hHw
  · exact sR lR1 r1
  · exact sR lR2 r2
  · exact sR lR3 r3
  · exact hK
  · exact hKR

/-- An integer prime to `n` is a unit in `ZMod n`. -/
lemma int_unit (c : ℤ) (n : ℕ) (h : Nat.Coprime c.natAbs n) : ∃ ci : ZMod n, (c : ZMod n) * ci = 1 := by
  have hu := ZMod.coe_mul_inv_eq_one _ h
  rcases Int.natAbs_eq c with hc | hc
  · refine ⟨((c.natAbs : ℕ) : ZMod n)⁻¹, ?_⟩
    have e : (c : ZMod n) = ((c.natAbs : ℕ) : ZMod n) := by
      conv_lhs => rw [hc]
      exact Int.cast_natCast _
    rw [e]; exact hu
  · refine ⟨-((c.natAbs : ℕ) : ZMod n)⁻¹, ?_⟩
    have e : (c : ZMod n) = -((c.natAbs : ℕ) : ZMod n) := by
      conv_lhs => rw [hc]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, neg_mul_neg]; exact hu

/-- The certificate gives `p^s ∣ CT(G^n H)` whenever `p^s ∣ n + 2`, for every prime `p ∤ D c`. -/
theorem ctdiv_of (lG lH : List (V × ℤ)) (cD c : ℤ) (v w : V) (K KR : ℤ)
    (lh lr lR1 lR2 lR3 : List (V × ℤ))
    (hid : single 0 cD * toL lH * toL lh ^ 2 =
      (toL lG * toL lh * th px (toL lR1) - toL lR1 * th px (toL lG * toL lh)) +
      (toL lG * toL lh * th py (toL lR2) - toL lR2 * th py (toL lG * toL lh)) +
      (toL lG * toL lh * th pz (toL lR3) - toL lR3 * th pz (toL lG * toL lh)))
    (hlh : lh = lmul [(v, 1)] (((0,0,0), c) :: lr)) (hv : 0 ≤ wtf w v)
    (hrw : lr.all (fun t => decide (wtf w t.1 ≤ -1)) = true)
    (hGw : lG.all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hHw : lH.all (fun t => decide (wtf w t.1 ≤ K)) = true)
    (hRw : (lR1.all (fun t => decide (wtf w t.1 ≤ KR)) && lR2.all (fun t => decide (wtf w t.1 ≤ KR)) &&
      lR3.all (fun t => decide (wtf w t.1 ≤ KR))) = true) (hK : 0 ≤ K) (hKR : 0 ≤ KR)
    (p s n : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ cD.natAbs * c.natAbs) (hdvd : p ^ s ∣ n + 2) :
    (p : ℤ) ^ s ∣ ct (toL lG ^ n * toL lH : L ℤ) := by
  have hcop : ∀ a : ℤ, ¬ p ∣ a.natAbs → Nat.Coprime a.natAbs (p ^ s) := fun a ha =>
    Nat.Coprime.pow_right s ((Nat.Prime.coprime_iff_not_dvd hp).2 ha).symm
  have hpD : ¬ p ∣ cD.natAbs := fun h => hpc (Dvd.dvd.mul_right h _)
  have hpc' : ¬ p ∣ c.natAbs := fun h => hpc (Dvd.dvd.mul_left h _)
  obtain ⟨ci, hci⟩ := int_unit c (p ^ s) (hcop c hpc')
  obtain ⟨Di, hDi⟩ := int_unit cD (p ^ s) (hcop cD hpD)
  obtain ⟨X, hX⟩ := cert_R lG lH cD c v w K KR lh lr lR1 lR2 lR3 hid hlh hv hrw hGw hHw hRw hK hKR
    ci Di hci hDi n
  have hz : ((n + 2 : ℕ) : ZMod (p ^ s)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hct : ct ((toL lG : L (ZMod (p ^ s))) ^ n * toL lH) =
      ((ct (toL lG ^ n * toL lH : L ℤ) : ℤ) : ZMod (p ^ s)) := by
    rw [← map_toL (Int.castRingHom (ZMod (p ^ s))) lG, ← map_toL (Int.castRingHom (ZMod (p ^ s))) lH,
      ← map_pow, ← map_mul, ct_apply, ct_apply, coeff_mapRingHom]
    rfl
  rw [hct, hz, zero_mul] at hX
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ s)).mp hX
  exact_mod_cast this

end A202750Four

-- ===== ACt =====
/-! From the sum `T(n) = Σ_{k<n} (A k + B) S_k(x)` to constant terms:
`L = (1+a)(1+b)(1+c)(1 + x/(abc))`, `G = L - 1`, `H = (B - A) G - A`;
`S_k(x) = CT(L^k)`, `T(n) = Σ_J C(n, J) (J A α_J + β_J)` with `β_J = CT(G^(J-2) H)`. -/

namespace A202750Four
open AddMonoidAlgebra Polynomial Finset

/-- `L` as a list. -/
def lL (x : ℤ) : List (V × ℤ) :=
  lmul (lmul (lmul [((0,0,0),1),((1,0,0),1)] [((0,0,0),1),((0,1,0),1)]) [((0,0,0),1),((0,0,1),1)])
    [((0,0,0),1),((-1,-1,-1),x)]

/-- `G = L - 1`. -/
def lG (x : ℤ) : List (V × ℤ) := lL x ++ [((0,0,0),-1)]

/-- `H = (B - A) G - A`. -/
def lH (x A B : ℤ) : List (V × ℤ) := lmul [((0,0,0), B - A)] (lG x) ++ [((0,0,0), -A)]

/-- The coefficient at `m` as an additive map. -/
noncomputable def cfm (m : V) : L ℤ →+ ℤ where
  toFun f := f.coeff m
  map_zero' := rfl
  map_add' _ _ := rfl

lemma cfm_single (m m' : V) (r : ℤ) : cfm m (single m' r) = if m' = m then r else 0 := coeff_sgl m' m r

lemma toL_two (e : V) (a : ℤ) : (toL [((0,0,0),1),(e,a)] : L ℤ) = single e a + 1 := by
  rw [toL_cons, toL_cons, toL_nil, one_def]
  simp only [Int.cast_id, Prod.mk_zero_zero, add_zero]
  rw [add_comm]

lemma pow_binom (e : V) (a : ℤ) (k : ℕ) :
    (single e a + 1 : L ℤ) ^ k = ∑ u ∈ range (k + 1), single (u • e) (a ^ u * (k.choose u : ℤ)) := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro u _
  rw [one_pow, mul_one, single_pow, natCast_def, single_mul_single, add_zero]

lemma L_eq (x : ℤ) : (toL (lL x) : L ℤ) = (single (1,0,0) 1 + 1) * (single (0,1,0) 1 + 1) *
    (single (0,0,1) 1 + 1) * (single (-1,-1,-1) x + 1) := by
  rw [lL, toL_lmul, toL_lmul, toL_lmul, toL_two, toL_two, toL_two, toL_two]

lemma nsmul_e1 (u : ℕ) : u • ((1,0,0) : V) = ((u : ℤ), 0, 0) := by simp [Prod.smul_mk]
lemma nsmul_e2 (u : ℕ) : u • ((0,1,0) : V) = (0, (u : ℤ), 0) := by simp [Prod.smul_mk]
lemma nsmul_e3 (u : ℕ) : u • ((0,0,1) : V) = (0, 0, (u : ℤ)) := by simp [Prod.smul_mk]
lemma nsmul_m (u : ℕ) : u • ((-1,-1,-1) : V) = (-(u : ℤ), -(u : ℤ), -(u : ℤ)) := by simp [Prod.smul_mk]

/-- `CT(L^k) = S_k(x)`. -/
theorem ct_L_pow (x : ℤ) (k : ℕ) : ct ((toL (lL x) : L ℤ) ^ k) = OMA.S_oeis_a202750.row x k := by
  rw [L_eq, mul_pow, mul_pow, mul_pow, pow_binom, pow_binom, pow_binom, pow_binom, Finset.mul_sum, map_sum]
  unfold OMA.S_oeis_a202750.row
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [ct_apply, coeff_mul_single_apply, nsmul_m, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, single_mul_single, nsmul_e1, nsmul_e2, nsmul_e3]
  have hc : ∀ f : L ℤ, f.coeff ((0 : V) + -(-(j : ℤ), -(j : ℤ), -(j : ℤ))) = cfm ((j : ℤ), (j : ℤ), (j : ℤ)) f := by
    intro f; simp only [zero_add, Prod.neg_mk, neg_neg]; rfl
  rw [hc, map_sum]
  simp only [map_sum, cfm_single]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single j]
      · simp only [Prod.mk_add_mk, add_zero, zero_add, if_true]
        ring
      · intro w _ hw
        rw [if_neg]
        intro h
        apply hw
        simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq, Nat.cast_inj] at h
        tauto
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')) h
    · intro v _ hv
      apply Finset.sum_eq_zero
      intro w _
      rw [if_neg]
      intro h
      apply hv
      simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq, Nat.cast_inj] at h
      tauto
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')) h
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro v _
    apply Finset.sum_eq_zero
    intro w _
    rw [if_neg]
    intro h
    apply hu
    simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq, Nat.cast_inj] at h
    tauto
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj')) h

lemma G_eq (x : ℤ) : (toL (lG x) : L ℤ) + 1 = toL (lL x) := by
  rw [lG, toL_append, toL_cons, toL_nil, add_zero, one_def]
  simp only [Int.cast_id, Prod.mk_zero_zero]
  rw [add_assoc, ← single_add]
  simp

lemma H_eq (x A B : ℤ) : (toL (lH x A B) : L ℤ) = ((B - A : ℤ) : L ℤ) * toL (lG x) + ((-A : ℤ) : L ℤ) := by
  rw [lH, toL_append, toL_lmul, toL_cons, toL_cons, toL_nil, intCast_def, intCast_def]
  simp only [Prod.mk_zero_zero, add_zero, Int.cast_id]

/-! The binomial reduction -/

noncomputable def Sp (n : ℕ) : ℤ[X] := ∑ k ∈ range n, (X + 1) ^ k

noncomputable def Qp (n : ℕ) : ℤ[X] := ∑ i ∈ range n, C (n.choose (i+1) : ℤ) * X ^ i

noncomputable def Fp (A B : ℕ) (n : ℕ) : ℤ[X] := ∑ k ∈ range n, C (((A * k + B : ℕ) : ℤ)) * (X + 1) ^ k

lemma Sp_eq_Qp (n : ℕ) : Sp n = Qp n := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
  have h1 : X * Sp n = (X + 1) ^ n - 1 := by
    have := geom_sum_mul (X + 1 : ℤ[X]) n
    rw [add_sub_cancel_right] at this
    rw [Sp, mul_comm X, this]
  have h2 : X * Qp n = (X + 1) ^ n - 1 := by
    rw [add_pow, Finset.sum_range_succ', Qp, Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, one_pow,
      add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_natCast]
    ring
  rw [h1, h2]

lemma Fp_eq (A B n : ℕ) : Fp A B n = C (A : ℤ) * (X + 1) * derivative (Sp n) + C (B : ℤ) * Sp n := by
  rw [Fp, Sp, derivative_sum]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hd : derivative ((X + 1 : ℤ[X]) ^ k) = C (k : ℤ) * (X + 1) ^ (k - 1) := by
    have := derivative_X_add_C_pow (R := ℤ) 1 k
    rw [map_one] at this
    rw [this]
  rw [hd]
  have hk : (X + 1) * (C (k : ℤ) * (X + 1) ^ (k - 1)) = C (k : ℤ) * (X + 1 : ℤ[X]) ^ k := by
    rcases k with _ | k
    · simp
    · rw [show k + 1 - 1 = k by omega, pow_succ]; ring
  have hc : C (((A * k + B : ℕ) : ℤ)) = C (A : ℤ) * C (k : ℤ) + C (B : ℤ) := by
    push_cast; simp only [map_add, map_mul]
  rw [hc]
  linear_combination (-C (A : ℤ)) * hk

lemma Fp_formula (A B n : ℕ) : Fp A B n = ∑ i ∈ range n, C (n.choose (i+1) : ℤ) *
    (C ((A : ℤ) * i + B) * X ^ i + C ((A : ℤ) * i) * X ^ (i - 1)) := by
  rw [Fp_eq, Sp_eq_Qp, Qp, derivative_sum]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul, derivative_X_pow]
  have hk : X * (C (i : ℤ) * X ^ (i - 1)) = C (i : ℤ) * (X : ℤ[X]) ^ i := by
    rcases i with _ | i
    · simp
    · rw [show i + 1 - 1 = i by omega, pow_succ]; ring
  have e1 : C ((A : ℤ) * i + B) = C (A : ℤ) * C (i : ℤ) + C (B : ℤ) := by simp only [map_add, map_mul]
  have e2 : C ((A : ℤ) * i) = C (A : ℤ) * C (i : ℤ) := by simp only [map_mul]
  rw [e1, e2]
  linear_combination (C (A : ℤ) * C (n.choose (i+1) : ℤ)) * hk

/-- `ψ(f) = CT(f(G))`. -/
noncomputable def ψ (x : ℤ) (f : ℤ[X]) : ℤ := ct (aeval (toL (lG x) : L ℤ) f)

lemma ct_intCast_mul (a : ℤ) (f : L ℤ) : ct ((a : L ℤ) * f) = a * ct f := by
  rw [ct_apply, ct_apply, intCast_def, coeff_single_mul_apply]
  simp

lemma ψ_C_mul (x a : ℤ) (f : ℤ[X]) : ψ x (C a * f) = a * ψ x f := by
  rw [ψ, ψ, map_mul, aeval_C, eq_intCast, ct_intCast_mul]

lemma ψ_sum (x : ℤ) (s : Finset ℕ) (f : ℕ → ℤ[X]) : ψ x (∑ i ∈ s, f i) = ∑ i ∈ s, ψ x (f i) := by
  rw [ψ, map_sum, map_sum]; rfl

lemma ψ_add (x : ℤ) (f g : ℤ[X]) : ψ x (f + g) = ψ x f + ψ x g := by
  rw [ψ, ψ, ψ, map_add, map_add]

lemma ψ_L (x : ℤ) (k : ℕ) : ψ x ((X + 1) ^ k) = OMA.S_oeis_a202750.row x k := by
  rw [ψ, map_pow, map_add, aeval_X, map_one, G_eq, ct_L_pow]

/-- Divisibility of one term `C(n, j) (j a - b)`, `j = i + 1`. -/
lemma term_dvd (p r n i : ℕ) (hp : p.Prime) (hn : p ^ r ∣ n) (hi : i < n) (a b : ℤ)
    (hB : ∀ s : ℕ, p ^ s ∣ i + 1 → (p : ℤ) ^ s ∣ b) :
    (p : ℤ) ^ r ∣ (n.choose (i+1) : ℤ) * ((i + 1 : ℕ) * a - b) := by
  obtain ⟨e, t, hpt, hjt⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := i + 1) (by omega) p hp.ne_one
  have hjn : (i + 1) * n.choose (i+1) = n * (n - 1).choose i := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 - 1 = m by omega, Nat.add_one_mul_choose_eq m i]
    ring
  have h1 : p ^ r ∣ (i + 1) * n.choose (i+1) := by rw [hjn]; exact Dvd.dvd.mul_right hn _
  have h2 : p ^ r ∣ p ^ e * n.choose (i+1) := by
    have hc : Nat.Coprime (p ^ r) t := Nat.Coprime.pow_left r ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpt)
    have h3 : p ^ r ∣ (p ^ e * n.choose (i+1)) * t := by
      have : (p ^ e * n.choose (i+1)) * t = (p ^ e * t) * n.choose (i+1) := by ring
      rw [this, ← hjt]; exact h1
    exact (Nat.Coprime.dvd_mul_right hc).mp h3
  have hBe := hB e (by rw [hjt]; exact Dvd.intro _ rfl)
  have h1' : (p : ℤ) ^ r ∣ (n.choose (i+1) : ℤ) * (i + 1 : ℕ) := by
    have := Int.natCast_dvd_natCast.mpr h1
    push_cast at this ⊢
    rw [mul_comm]; exact this
  have h2' : (p : ℤ) ^ r ∣ (n.choose (i+1) : ℤ) * b := by
    have := Int.natCast_dvd_natCast.mpr h2
    push_cast at this
    obtain ⟨q, hq⟩ := hBe
    rw [hq, show (n.choose (i+1) : ℤ) * ((p : ℤ) ^ e * q) = ((p : ℤ) ^ e * (n.choose (i+1) : ℤ)) * q by ring]
    exact Dvd.dvd.mul_right this q
  rw [mul_sub, show (n.choose (i+1) : ℤ) * ((i + 1 : ℕ) * a) = (n.choose (i+1) : ℤ) * (i + 1 : ℕ) * a by ring]
  exact dvd_sub (Dvd.dvd.mul_right h1' a) h2'

/-- The local statement at a prime `p` from the divisibility of the constant terms `β_J`. -/
theorem local_of_ctdiv (x : ℤ) (A B p : ℕ) (hp : p.Prime)
    (hct : ∀ s m : ℕ, p ^ s ∣ m + 2 → (p : ℤ) ^ s ∣ ct (toL (lG x) ^ m * toL (lH x A B) : L ℤ)) :
    ∀ n r : ℕ, p ^ r ∣ n → (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n,
      ((A * k + B : ℕ) : ℤ) * OMA.S_oeis_a202750.row x k := by
  intro n r hn
  have hsum : ∑ k ∈ Finset.range n, ((A * k + B : ℕ) : ℤ) * OMA.S_oeis_a202750.row x k = ψ x (Fp A B n) := by
    rw [Fp, ψ_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [ψ_C_mul, ψ_L]
  rw [hsum, Fp_formula, ψ_sum]
  apply Finset.dvd_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [ψ_C_mul, ψ_add, ψ_C_mul, ψ_C_mul]
  have hcm : ∀ m, ψ x (X ^ m) = ct ((toL (lG x) : L ℤ) ^ m) := fun m => by rw [ψ, map_pow, aeval_X]
  rcases i with _ | i
  · -- J = 1: the term is n B CT(1)
    have h0 : (p : ℤ) ^ r ∣ (n : ℤ) := by exact_mod_cast hn
    rw [Nat.zero_add, Nat.choose_one_right]
    exact Dvd.dvd.mul_right h0 _
  · -- J = i + 2
    have hB : ∀ s : ℕ, p ^ s ∣ (i + 1) + 1 →
        (p : ℤ) ^ s ∣ -(((B : ℤ) - A) * ψ x (X ^ (i+1)) + (-(A : ℤ)) * ψ x (X ^ i)) := by
      intro s hs
      have h := hct s i hs
      have e : (toL (lG x) : L ℤ) ^ i * toL (lH x A B) =
          (((B : ℤ) - A : ℤ) : L ℤ) * toL (lG x) ^ (i+1) + ((-(A : ℤ) : ℤ) : L ℤ) * toL (lG x) ^ i := by
        rw [H_eq]; ring
      rw [e, map_add, ct_intCast_mul, ct_intCast_mul] at h
      rw [hcm, hcm, dvd_neg]; exact h
    have := term_dvd p r n (i+1) hp hn hi' ((A : ℤ) * (ψ x (X ^ (i+1)) + ψ x (X ^ i)))
      (-(((B : ℤ) - A) * ψ x (X ^ (i+1)) + (-(A : ℤ)) * ψ x (X ^ i))) hB
    rw [show i + 1 - 1 = i by omega]
    obtain ⟨q, hq⟩ := this
    exact ⟨q, by rw [← hq]; push_cast; ring⟩


end A202750Four

namespace A202750Four
open AddMonoidAlgebra

private def remainder_four : List (V × ℤ) :=
  [
   ((-3,-3,0), 8),
   ((-3,-2,0), 4),
   ((-2,-3,0), 20),
   ((-2,-2,0), 12),
   ((-2,-1,0), 4),
   ((-1,-3,0), 16),
   ((-1,-2,0), 8),
   ((-1,-1,0), -2),
   ((-1,0,0), -1),
   ((0,-3,0), 4),
   ((0,-1,0), -5)
  ]

private def denominator_four : List (V × ℤ) :=
  lmul [((3,3,0),1)] (((0,0,0),1) :: remainder_four)

private def numerator_u : List (V × ℤ) :=
  [
   ((-1,-1,-1), -49008), ((-1,-1,0), 106848), ((-1,-1,1), -67296),
   ((-1,0,-1), -38024), ((-1,0,0), -11696), ((-1,0,1), -100944),
   ((-1,1,-1), 533080), ((-1,1,0), 37416), ((-1,1,1), -33648),
   ((-1,2,-1), 33648), ((-1,2,0), 33648),
   ((0,-1,-1), -171528), ((0,-1,0), 306672), ((0,-1,1), -302832),
   ((0,0,-1), -142888), ((0,0,0), 243760), ((0,0,1), -629312),
   ((0,1,-1), 3259200), ((0,1,0), 798544), ((0,1,1), -354548),
   ((0,2,-1), 1310416), ((0,2,0), 348376), ((0,2,1), -187204),
   ((0,3,-1), 33648), ((0,3,0), 33648),
   ((1,-1,-1), -220536), ((1,-1,0), 245280), ((1,-1,1), -538368),
   ((1,0,-1), -818760), ((1,0,0), 1308168), ((1,0,1), -1395040),
   ((1,1,-1), 173324), ((1,1,0), -355288), ((1,1,1), -3820),
   ((1,2,-1), -3153294), ((1,2,0), -3622282), ((1,2,1), 357662),
   ((1,3,-1), -1613126), ((1,3,0), -1424931), ((1,3,1), 141354),
   ((1,4,-1), -8412), ((1,4,0), -8412),
   ((2,-1,-1), -122520), ((2,-1,0), -35712), ((2,-1,1), -471072),
   ((2,0,-1), -1327304), ((2,0,0), 2210112), ((2,0,1), -1418688),
   ((2,1,-1), -5723958), ((2,1,0), 367602), ((2,1,1), 1563558),
   ((2,2,-1), -5171794), ((2,2,0), -1415226), ((2,2,1), 328202),
   ((2,3,-1), -50472), ((2,3,0), -573734), ((2,3,1), -2172790),
   ((2,4,-1), -8412), ((2,4,0), -704054), ((2,4,1), -745714),
   ((3,-1,-1), -24504), ((3,-1,0), -114816), ((3,-1,1), -201888),
   ((3,0,-1), -579760), ((3,0,0), 1529240), ((3,0,1), -664784),
   ((3,1,-1), -3137514), ((3,1,0), 2415967), ((3,1,1), 1888624),
   ((3,2,-1), -783792), ((3,2,0), 972373), ((3,2,1), -401075),
   ((3,3,-1), 1562654), ((3,3,0), -1295026), ((3,3,1), -2553675),
   ((3,4,-1), 8412), ((3,4,0), 8412),
   ((4,-1,0), -33648), ((4,-1,1), -33648),
   ((4,0,-1), 33648), ((4,0,0), 371840), ((4,0,1), -112768),
   ((4,1,-1), 33648), ((4,1,0), 931949), ((4,1,1), 642146),
   ((4,2,-1), -42060), ((4,2,0), -966172), ((4,2,1), -184411),
   ((4,3,-1), -33648), ((4,3,0), -1012713), ((4,3,1), -239531),
   ((4,4,-1), 8412), ((4,4,0), 704054), ((4,4,1), 745714)
  ]

private def numerator_v : List (V × ℤ) :=
  [
   ((-1,-1,-1), 854224), ((-1,-1,0), 542096), ((-1,-1,1), 67296),
   ((-1,0,-1), 1281336), ((-1,0,0), 880440), ((-1,0,1), 168240),
   ((-1,1,-1), 427112), ((-1,1,0), 371992), ((-1,1,1), 134592),
   ((-1,2,0), 33648), ((-1,2,1), 33648),
   ((0,-1,-1), -785208), ((0,-1,0), -16664904), ((0,-1,1), 235536),
   ((0,0,-1), -966704), ((0,0,0), -24985328), ((0,0,1), 887024),
   ((0,1,-1), -464424), ((0,1,0), -7918464), ((0,1,1), 960408),
   ((0,2,-1), -282928), ((0,2,0), 345680), ((0,2,1), 342568),
   ((0,3,0), 33648), ((0,3,1), 33648),
   ((1,-1,-1), -6133312), ((1,-1,0), -44036184), ((1,-1,1), 302832),
   ((1,0,-1), -8650792), ((1,0,0), -73160880), ((1,0,1), -7519564),
   ((1,1,-1), 185924), ((1,1,0), -40422564), ((1,1,1), -12637080),
   ((1,2,-1), 4110130), ((1,2,0), -7712308), ((1,2,1), -4952090),
   ((1,3,-1), 1406726), ((1,3,0), 1539931), ((1,3,1), -145818),
   ((1,4,0), -8412), ((1,4,1), -8412),
   ((2,-1,-1), -6527752), ((2,-1,0), -35942920), ((2,-1,1), 168240),
   ((2,0,-1), -8638512), ((2,0,0), -63859696), ((2,0,1), -21408888),
   ((2,1,-1), 1997374), ((2,1,0), -34967340), ((2,1,1), -36459654),
   ((2,2,-1), 2661624), ((2,2,0), -5797736), ((2,2,1), -18292336),
   ((2,3,-1), -1438098), ((2,3,0), -1853969), ((2,3,1), -2660877),
   ((2,4,-1), 8412), ((2,4,0), 666540), ((2,4,1), 748933),
   ((3,-1,-1), -2067520), ((3,-1,0), -9147384), ((3,-1,1), 33648),
   ((3,0,-1), -2303056), ((3,0,0), -19714004), ((3,0,1), -17552188),
   ((3,1,-1), 2130152), ((3,1,0), -8182659), ((3,1,1), -27378406),
   ((3,2,-1), 1949752), ((3,2,0), 2407985), ((3,2,1), -7149394),
   ((3,3,-1), -415936), ((3,3,0), 1461087), ((3,3,1), 3114853),
   ((3,4,0), 120135), ((3,4,1), 471677),
   ((4,-1,-1), -33648), ((4,-1,0), -33648),
   ((4,0,-1), -67296), ((4,0,0), -3149420), ((4,0,1), -4381648),
   ((4,1,-1), 8412), ((4,1,0), -3073712), ((4,1,1), -4381648),
   ((4,2,-1), 75708), ((4,2,0), 3928363), ((4,2,1), 5477060),
   ((4,3,-1), 25236), ((4,3,0), 3107360), ((4,3,1), 4381648),
   ((4,4,-1), -8412), ((4,4,0), -778943), ((4,4,1), -1095412)
  ]

private def numerator_w : List (V × ℤ) :=
  [
   ((-1,-1,-1), -560), ((-1,-1,0), -560),
   ((-1,0,-1), 3576), ((-1,0,0), -63720), ((-1,0,1), -67296),
   ((-1,1,-1), -35888), ((-1,1,0), -136832), ((-1,1,1), -100944),
   ((-1,2,-1), -35888), ((-1,2,0), -69536), ((-1,2,1), -33648),
   ((-1,3,-1), -551712), ((-1,3,0), -551712),
   ((0,-1,-1), -20808), ((0,-1,0), 46488), ((0,-1,1), 67296),
   ((0,0,-1), -9568), ((0,0,0), -144112), ((0,0,1), -95616),
   ((0,1,-1), 234264), ((0,1,0), -164740), ((0,1,1), -404604),
   ((0,2,-1), -1120), ((0,2,0), -225708), ((0,2,1), -87220),
   ((0,3,-1), -8592004), ((0,3,0), -8488284), ((0,3,1), -34208),
   ((0,4,0), -137928), ((0,4,1), -137928),
   ((1,-1,-1), -39224), ((1,-1,0), 196312), ((1,-1,1), 235536),
   ((1,0,-1), 216544), ((1,0,0), 1224828), ((1,0,1), 4836668),
   ((1,1,-1), -23916), ((1,1,0), 8281452), ((1,1,1), 6419492),
   ((1,2,-1), -177318), ((1,2,0), 246100), ((1,2,1), 2714548),
   ((1,3,-1), -21667068), ((1,3,0), -19567283), ((1,3,1), 98124),
   ((1,4,-1), 8412), ((1,4,0), -2122765), ((1,4,1), -2131177),
   ((2,-1,-1), 8672), ((2,-1,0), 311504), ((2,-1,1), 302832),
   ((2,0,-1), -28808), ((2,0,0), 6357344), ((2,0,1), 11928928),
   ((2,1,-1), 61938), ((2,1,0), 19051692), ((2,1,1), 17377840),
   ((2,2,-1), 85736), ((2,2,0), 5850010), ((2,2,1), 8819439),
   ((2,3,-1), -10741158), ((2,3,0), -5032306), ((2,3,1), 2370465),
   ((2,4,0), -5430853), ((2,4,1), -5430853),
   ((3,-1,-1), 61296), ((3,-1,0), 229536), ((3,-1,1), 168240),
   ((3,0,-1), -224848), ((3,0,0), 7323700), ((3,0,1), 9300190),
   ((3,1,-1), -1679810), ((3,1,0), 12240139), ((3,1,1), 12061595),
   ((3,2,-1), -4167556), ((3,2,0), -566856), ((3,2,1), 2632067),
   ((3,3,-1), 1535770), ((3,3,0), 510441), ((3,3,1), -554627),
   ((3,4,-1), -8412), ((3,4,0), -3185979), ((3,4,1), -3177567),
   ((4,-1,-1), 33648), ((4,-1,0), 67296), ((4,-1,1), 33648),
   ((4,0,-1), 33648), ((4,0,0), 2269898), ((4,0,1), 2236250),
   ((4,1,-1), -42060), ((4,1,0), 1364847), ((4,1,1), 1406907),
   ((4,2,-1), -33648), ((4,2,0), -3633984), ((4,2,1), -3600336),
   ((4,3,-1), 8412), ((4,3,0), -2845046), ((4,3,1), -2853458),
   ((4,4,0), 745511), ((4,4,1), 745511)
  ]


set_option maxRecDepth 100000 in
private theorem certificate_four :
    single 0 (1:ℤ) * toL (lH 4 24 17) * toL denominator_four ^ 2 =
      (toL (lG 4) * toL denominator_four * th px (toL numerator_u) -
        toL numerator_u * th px (toL (lG 4) * toL denominator_four)) +
      (toL (lG 4) * toL denominator_four * th py (toL numerator_v) -
        toL numerator_v * th py (toL (lG 4) * toL denominator_four)) +
      (toL (lG 4) * toL denominator_four * th pz (toL numerator_w) -
        toL numerator_w * th pz (toL (lG 4) * toL denominator_four)) :=
  ident_of_kron 1 (lH 4 24 17) denominator_four (lG 4) numerator_u numerator_v numerator_w
    (-1,-1,-1) (4,4,1) 16 16 (2^80) (by norm_num) 273 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
private theorem ct_four (p s m : ℕ) (hp : p.Prime) (hd : p^s ∣ m+2) :
    (p:ℤ)^s ∣ ct (toL (lG 4)^m * toL (lH 4 24 17) : L ℤ) :=
  ctdiv_of (lG 4) (lH 4 24 17) 1 1 (3,3,0) (1,1,0) 2 8 denominator_four remainder_four
    numerator_u numerator_v numerator_w certificate_four rfl (by norm_num [wtf])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) p s m hp (by simpa using hp.not_dvd_one) hd

/-- The unit corner yields the local theorem even at two. -/
theorem row_four_at_prime (p n r : ℕ) (hp : p.Prime) (hn : p^r ∣ n) :
    (p:ℤ)^r ∣ ∑ k ∈ Finset.range n, ((24*k+17:ℕ):ℤ) * OMA.S_oeis_a202750.row 4 k :=
  local_of_ctdiv 4 24 17 p hp (fun s m hd => ct_four p s m hp hd) n r hn

theorem mean_four : OMA.S_oeis_a202750.integerMean 4 24 17 1 := by
  intro n hn
  simpa only [Int.cast_ofNat, Nat.cast_one, one_mul] using
    (OMA.R_oeis_a202750_R1.dvd_of_prime_pow n
      (∑ k ∈ Finset.range n, ((24*k+17:ℕ):ℤ) * OMA.S_oeis_a202750.row 4 k)
      (fun p r hp hdiv => row_four_at_prime p n r hp hdiv))

end A202750Four

private theorem h2_result : OMA.R_oeis_a202750_R1_H2_R1.H2 := by
  intro p n r hp _ _ hn
  exact A202750Four.row_four_at_prime p n r hp hn

-- ===== AData_x36 =====
/-! Row x = 36 (A = 8, B = 7): certificate data generated by gen/gen_row.py from cert_x36.json.
`D = 729` ({3: 6}), corner (4, 0, 0) with weight (1, -1, 0) and coefficient -432; lists encoded as natural
numbers (`dec`, 243 bits per entry). -/

namespace A202750
open AddMonoidAlgebra

def cD_x36 : ℤ := 729

def lr_x36 : List (V × ℤ) := dec 243 18 0x294e50000000000000000000000000000000000000000000000000000000a4a9aa0000000000000000000000000000000000000000000000000000005875314000000000000000000000000000000000000000000000000000000f2ea5a80000000000000000000000000000000000000000000000000000000794e48000000000000000000000000000000000000000000000000000002c9a9a9000000000000000000000000000000000000000000000000000000cef5312000000000000000000000000000000000000000000000000000001afea5a4000000000000000000000000000000000000000000000000000001afd4a480000000000000000000000000000000000000000000000000000000c29c80000000000000000000000000000000000000000000000000000007975350000000000000000000000000000000000000000000000000000001dcea620000000000000000000000000000000000000000000000000000001e5d4b40000000000000000000000000000000000000000000000000000001afa94800000000000000000000000000000000000000000000000000000035f534e0000000000000000000000000000000000000000000000000000015eea61c0000000000000000000000000000000000000000000000000000006bd4b38000000000000000000000000000000000000000000000000000001afa986

def lh_x36 : List (V × ℤ) := lmul [((4,0,0), 1)] (((0,0,0), -432) :: lr_x36)

def lR1_x36 : List (V × ℤ) := dec 243 99 0x13219a12bf3415735e72a669482fed13b4cfd3637b0cedbf2d8b7bc000000a90f31e009f3517eb59838971698a79feb80ac683fb3d28c8014f78000261c82b14be68539a5b510ec3b2e9c810d718dd53d5353cbd61f3adcf00004e9196d8f743f1d679febb4cfc4e738ea05038720b5d79fbb77e7539e0014fc01d2d189e14370c413c70ad5aef83548fd40d65ca681bebbe18b6bc002b2c460c6627b65d0368d7e8b18bddc60a2482698752720ccf8a1614d780164766f8a0665cfc7a3f845288435d8855ad91a77a8a00be3dae63c2d8f002dd62eace1ed2becc47a52ac17915f61dfe28a0bb43abae0a801638531e0079599e042886045c0b576e2f2743ddb77a24c8639be34849650a390b5bc00f99851def255c21738e0e192699e4ff47044f2e9cbac88f870602a14b7800d67bea2ef65a81c4e7e13cbd421ae91f9203bc4aaf8e977f0c98102d4f001b90f1b04e87872d08576ec00cf83feea91ff22a6a6a683bda68b40529e0000004c86684afcd055cd79ca99a520bfb44ed33f4d8dec33b6fcb60b7b8000002a43cc78027cd45fad660e25c5a629e7fae02b1a0fecf4a320014f700009675f0a2d94f46f35a44ad17897ac2ef40a8e5f771e8577f1fe71adce0009a89d9cc1645a5c088169a8a4b6a8af701f6145d21f32f7680c065539c0011f4815cdc22bde9415cfe709a22ca65cd7477c53b2687315aab9ee973800de85ff19eb3e6b60c6ee00aae54c74cd0d1b682532a27f0dc6663116d7009e16f0c67fb49090adc6ebbbd16695eeffe1b836a7c2d9ca9e0d7db29ae0114914cafcbf7c48fc6413a0f2ef75bba36082cca134fc9f8ef274604b5c0130f493c94f18d707aaffc4558d60eb2c4661b603d42d05c7b7c0950b6381f74acfae1064ad91532d62f8b4237bf3e51047fcf1c91728973314214c703d36e17e9563c21c261e4d39bcea056ea07b237c164c58d07257a6d4258e00ad26716980bd9bee160bce7c5e708290f22204b504317af9aa9d2085adc2447508d9cb3d1115ccf68248afcf5346a0ce641b3b78fc686cb641d0a5b8490363d0261e1a5629bca54eeeff37b1f5ca7c336b7777083cf302f812b70028373be8ce30f854eb7a3b637c650bb5eb60b34e00eabc67d25c8302d4e1244a6c4c515e688f66f282091c55e159c88e76a112ecaabec9398b80529c25485a10769a7df8a2d4323b5ce94cc1fbde1e9a3f34db91ba5070f8095381acb418f029620ba8cc7b49ae10e6eec30d6ad5fb81905e028652d6014970374a3fa540ce4e0680b83aea0b9d1bef0674030db13342f55ff647c0252e00000033a78665d10ca051189bf482a94e334ece97878c99094eb76145bda000001c875d376814428d61d816597f035c4962f0e9e4cabff1ee1c00a7b400069c995d497174f0e2109087b483a40564edcab51e3100919dbe18d6e68011ddd19c087108156cf747bffcdd6e2676e41621254ba988f59a256a9cd0023e902b9b8457bd282b9fce1344594cb9ae8ef8a764d0e62b5573df4b9a00dd8ff8f41e9f264ea350df27b6c6701081ef564b99fad24cfb306b0b6b417dfeb2b23ae21ff54f9dfd468cf3fd6a80ea353814df9bd9eeb548214d682ee2d67a5f89c94550a8f812b9ca0f06e3fbd9e207650158285a77d825ad00e7065130a676fd1cc1efc0549dc9d55ac2604b0cbdea82119c38c305b1a3cc9ecd66edaab83a47801c1993a49e3aba3b14c37413988ab0619ab0a6347b6878920977b2bf4de06571e9497ab48f10cd2dcf0b2e9abae7814e12c68058b1ba79992e8e513f7ec4be17c53a3e3e7d7d15738b5ce2cfde2c42d6d382ff16b38da2d9eb9999d52fc91cce8180cc5c2c4797662d74e2d91852da73976aa58a7ac230601cc0a3163ef3a950739d56a8329ca0d23736dc095b40141b9df467187c2a75bd1db1be3285daf5b059a700755e33e92e41816a699d282f93e8f94daa6c30f9a5ba39cc180bb3ae707ac718e6fc3f9d60294d354725c17a382439543c0e3fd35b93fb44da1edc4f58e9fa40a2a4ac04a9a2830e25683e13117d32b8ee85195a6624942040f942588d03c97c4100a4b452ef5f77e1357509c114585f116ba9e689ae049489cce4700ff16ba012968000000b7a8fa4d91f40120577fd725e8327d89fafe53bb03af50c4e82dec000000656f8453392b974c068e885aa728649326e6cdd82638b18780053d80001b93b22a5c03278010c53d36eab3ebfbd3db4cb9473c4cebfeb78eb73000bce6f0a819f53d8fdfde399908d851b39a93fda7f90490aa420cf7d4e600183d483d5c6219fae50a577e69aef7a308906e7d7640d01c3a67b03a5cc0065da99cfc8d12d3ad5994e644ed9a96c19c705f22a26c188c6be2085b58167abcddcf8e759d7f67134b12cadc8beb1b40c6e6fe5936cafd90b60a6b02d9e68dda11a2217b361edf8a5bc2e0b4660ee6dc23e69dd69360d6c12d600688d2f6053e3368fb0bf4e34bd2a370e369e2c5039a75909c0f671c2d8c33b0a5ff033a50d275a7aa344cdf31068184be52de3332d077281969853186a37ab6cd678ce60b2f605eca0f40a110193b4136b89768c656023aa0963001381b46c8ce35b8cb4a1a0f86492c72d45f65dbf7e57e4cc426d70616b6259dc8a973cbed80f5464c70ca9c7285fc40ef2d710085e9ce0f4455c296c4dc118ad8ae093773c65f3256fcb89eca8d7058fbfe7ad460b1eb82804ad800359efa8bbd96a07139f84f2f5086ba47e480ef12abe3a5dfc326040b530d0e0a0183f5a921514f1a7c5b052717e3df8c573509596a784f9c36014a61b04da1fcfb6fbf6ec64742a12406415ec7954af18b9f8817b5c96ce0254c1418712b41f0988be995c77428cad33124a10207ca12c4681e4be208052582977afbbf09aba84e08a2c2f88b5d4f344d7024a44e6723807f8b5d0094b0000058a8578e7a360cedac940083453aad872759a31c5b31297c6717d6e5800a786ac41edf8971a74f0b9298c4bb5bcbdc6fa2f7acd4a183a6a8fa9cb00158bce6f6e901717e8093153ec29bfad5cf2295313c7d56e6ccdf1f4b960051e4e93f3a056225fff5de3549987f46f9ca243e3ea513ab1dae410b6ac259577e5792619fcc0686aa40ded39286f157c09c6e0022a30508d4214d584d206cf8d3ca5c1f542a1c00c9cecf4bc31de83b09bcc305d6006e7025ab006fa408d73fef7e967337d52ba0ade5da7029c31676979f7aecea5585b165d67bc1dae838e46901ff14449f2673ede07c41c91ceb8febca04df90a62cc16ef178c63e8d47d32ad9771c27c0980132c45af34f6103752f475012c580068e7f9336d575a831f488e516c79df6e7f70eab244458203108b682d6b3c029554c9448439501c04733cc48e1ef901ecf33e57de86e50e6f8e052d67c081c8f19268fbf45fa54f3ecb053052cab1b44e5c6c61f9b7e9b7c095ac5828123d2c7b01aa69e58674e4a0ad338dbbfcf3ab9ce28eabbd782014a58b6755addeb43f907d43052fc460b6f4ed8999adf9a36d9d5015a7920254b06b2d063c0a5882ea331ed26b8439bbb0c35ab57ee0641780a194b58052560dd28fe950339381a02e0eba82e746fbc19d00c36c4cd0bd57fd91f0094ac0012f161b345d9b3240ac2680bf5b62221edcd6fa782bb93c2cdd66816d50177850819dd3744407e64364f7b831cb01e47168b66de986a90f579029aa03043cea4e58046217fba5ca37d518ebc914f47b67814e4a6c8eb22804b54003348fea7afc0ba11e5503f221bf325269aeffb9f9861dc234d65640b62855a49e14605a8c2ba2d9a122b13653112b822e497076d09b45afda6014c50b29ae276bf0bcc286c2adfeb8b1e9833d8e39170a5427337feaca0c0258a1d96157991c395f2b8ceb89ed57f51a4728ab7f810ba8228f2c452a0052d43d0892b311c8edd59cb78756722deac2b74b3b0678acaf3b4865bc5c095a80d3732a28e7f9a63657118baca898a6a9e1df0d8fd59574be1fec36014a501b3f7eaae72b63812478b96c493c9ac2485ccc678c8b334867646dc0254a03afb0cad463d6280e0b1e09bcad5feecfb86e3bafd934f721f26e280531207c06764c3b991ee4702b1c1703d93d357c9988a393fe1bf6995d140096241a1188fb376848d308fcae504917babe47a116043d4c574f5f3f60c014b4835b3bb065bdf3ffe112aaac719554f1a1aff2e9080f98a2c3d9b6f402569

def lR2_x36 : List (V × ℤ) := dec 243 93 0x28a10dc175d1e1b2002225aaca297872104cf344b61358add582def00000a2843705d74786c8008896ab28a5e1c84133cd12d84d62b755ff5b9e00006ed75fed623a2eeccec38ec2bc52bc972e11ee110d866120a40deb6bc0001aa9b106f551bc1cd01668b814ab370adab27fa5177cb232141bfd6c780002c90a7e366d569f5a4f24150ef58b01d1d1467a291506bab7961fad6f00001b6cb615c920debe8ce3d96ce20f314cfe33f10194804242234ff5a9e000001e78ca51185d694580199c40179f1a558c39b673888e82826020b7b800010e7c665d6e3a17bec1bac4770c44abd18ddfcf68f21dd64e4a6694f7000018fd8a2fafb618eb2052d6fca87c61727099a11abdbcef7c13f8fadce00000db3949180e50caa7386738e68b0c5cf2d34f919ea1214e3215ff539c0011e554c4e60f358cf90473d7fd82ef0e39d6c233c0c71b2e3cfe2109738000295e76b29f5bc9fb1e79571afb9a26eacca40b50c6f97c2ce2843d6d7009e0054a63da1bd8e20f7f59f02ca6605e5e1cc01cb158a67d584ebca9ae011e554c4e60f358cf90473d7fd82ef0e39d6c233c0c71b2e3cfe20ff4b5c00062cd88a4544d79ecaa68d4940ab833f288d709066c9694395c496eb6381891a2d03a3b6a5d90db1e4fae984867002d441ace3b1a6a5c903b43d4c7030d271a92a07e47e30f358d60c69342c68fde36863859626f1987ed3a58e0005d9d0ab63127e4d9ea3e72e47a69ab4f3d1b3d8e760abc0ee750375adc1709c40054362665903dbfc115be86b94d61fb861cab5fb8517c409fea5b82ef9fe84dbe7ec920dabb016f977b38557d3bdc7da0aa759601b169fd2b700019af7b32c82a94482aeefb59bf6c5faa997fb5707000f5e6570eafad4e0989f2fd1781fc987b4ee4645e0747e908ca94e8c10aaa7d74d65513f529c13a125c7f9257b89d45748aa83ab9e36cdd790372aa731d0514d25cbe95380bb6c66395610c106f47972245dd2a6f3d3a54546139f2de49280a7fd49701828cc09d02e21e4b692cf96c970c2b99ae1ec92aaa664b19f23dfbfa52e000001508582ff99aa24c7562bc8b6ad6ddb73384a98061a789775e8f5bda00019124a8dc76619c52308b5a958926822cabfb62aeee05ae14cfee4a7b400009c8a8feb49087445219ad45bb3821315c178232c049671508fec16e680034e2557d3bc19f4062337f6226dd96c67820512dca6bb24e2c17dd29cd00368a0eef88e5e5735780c445726fb8e982754dc2b2819baaecef2c04b9a000e9bc12100d23e5b201d3265fc042dcdeed1ea7431a49bb18573b9eb6b41d6bc4a31aa93ac78faead8ae68febbee8106c62004975ca8020e671d4d6842d0594f228824d45444fca2a190a8c2c9dd002f1af022a508aecc0fa5ad000fbe1c2f3527042f958efca060c07e0c08afe4946a4f21cf7728e8f5b1a3968f48569531cdade083a16122190288807230f00920a56ef8a1870ea6348ded406cf0cac7662662bd845266de72f87925a3cce0e939175dac27d2c6800730b08fd3cda5d84f42dceb5627e1c497e4554802dc284a4c1771fad6d2f02d8dd6090d1b360da310ba170726ec6a94df20cdd25ace617e18e752da78e7349a9401d97a8ac2cc9697a99b0e1a556d80adac5e11544cd01be95b400186662a9c2bd09d73c544d28a4d3a95afd9546245d0af2cb3d66efd6a693055b91d60fcfc0c5ad0a2e50a568d55aeee7b5f71d5edd5d208736fa94d3178498dd13a11addbeddc11c565def3bf8919285eff3d3b09d7b8f9f4a9a18bf07d045284d92834ad8c050af2c40cfd7754093377569d14dfadfea4b43fbda88bbe47b1288914133bd21910e0b6fa59f555430a416617cd1fd296800002138a91d368ccc684239c7d8411681d96b9bbf4831e08a7851cfadec00009db4b321f993ba268230102a64824df012b1f4d07a846d34c074853d80001d68b994b2739185ce6f088e6888fdab0b791fdd9c76b56be56050b730005f67c49dafceecfca421178d2186e4793b02d676c1d004380123e014e600341ab8f451e9744d6d0c351dc5323b474fc7bbe2e07ed9e647bf0a425cc001038bf0b4f3912b49e310213c5b957cb613979b5d7dddb93450b9ff5b582157f96cc6ac0f429e84c820adbc29e324cf657d5e9f78704e5b32feea6b05711f455549887e6593fa4a1d12da5a8d81c86096a57119f13c57471d2d6000c6a0918476596bbb5a5b770d905ac4c1bc6165db7235e8b2fabfcfad8c35f47c49d544c9ba820cce77d7854eb6e2e8cfbf92e12d4144e23181f53189138e27c26a630405fd95e26ea1ab1e9d1a8c8daf58c4b98b836c1c5e9630002aabf0f68f2af5a2678b142370bc0e87eff4156b2d5837facac94dd6b622a6bc3b0cfa7a1175585c84e0329559512463182a4b9d3bbd02a5803a96c601a3a42582150c5e38ccdf4fcf49a358718c7814c719c50194cd7d3f4ad80005fe2bf45ae6219710882f70bc52db2572671d9815ae3c708d366beb530bfe8b7ebc985e5eba7c7f77cb77b2055ede514f7b5b5ebac0b773b57d4a6223d01a6d9d55cb3326e8e1cca9fa7461229c428ce52abfeb3086264fa54c0ff5f305951f84862fd527669c494c6d61ebb6014a4bff431a6ff2fff52582d9f0f84622517bd0025f78abb047ed582d0e88755463ebc2ebce54fe94b00002a1ba5a02dbd9442e0e7d10972e7c41fd04a7344cb6b892444f6816e5800a0f7100bcbd951b99290af802ca3bc7e606db19f1c2f13a45d76e029cb0041c379280cfe37d6fdd507050af2ba327d635169db4aef22e7665404b96001ad7bc3403b7a55feeae5d88d0d12513f9f6a6f749fa63f457ea0eeb6ac420d5f75fe0ca5ed08c1275b42fe80e0bd78cf67dcac0dd25a65888bd4d58bcec5298f8d6e7328756da8bfedc946cfcda3fdd3dfd0cd06d24fd2fa5ab000fde972a1b070e32b191dbe663db5b080208631d2006a8726f0e9075b166e7d8f5b8f28e408f33abc57ab0190abbe88da6bba1ad6b17e3a335aea62d37eac19b437651c35b864351e2c7f04a208eb703c3ef4003eb1019bfd2c58000e5253ccc3a2298d75b86eeead394b6c2e5f2ea33ede429d902d77ad6b371a061f84d8a172ff54282cc62bc8552e62b68feedd10827bbb0c15f52d69c0f8fa6443acaafd680120af7efd4408b33a5608d11a06d3e97f087e95ac5b1c56e319a211c35c913acc5b3ca82c4682b1ae11a64ce6b026199fd4a590e8ce2c89f707eb1873bcb9652b436fab4a75ca88e78b1163687992fa54b068420b657e3a0c10a01a0cf056900e8c94e907618fec145c412f82ff525613ca6e40f70cc7a1e940a1d2845427138e0c36b1554e52c7e379f6afe94ac0010a84fb0d1780fecca607efbe1cce08d77f0221652600c5a05ee17d6d5030411e6c4b43df5d64b86396f699b09bc03b45ea0750a917ef70341fa9aa093c10ec449f80fcf70c4fd720295c2681a4de1e9b8fbde7cdcc1feff4b5400085427d868bc07f665303f7df0e67046bbf8110b2930062d02f70beb6287ac03fcc0583ca20860e3627814674b00aab8e81a7d564c096034a07d4c5169128d787eb2dfe3db9eb07f3145e66fb42f26ceaaefc5efb73fb6ffa58a1c111713dbc247004904aee928f80c913c211d7095001a997465a79df52d451cb20f000430ab08468365cfd4d51a5ff7f7616f1473a9cd61a56bfe95a80d36af91a292b77bf4f60330b0cfaedd0cea86c310b0ae2fba59c3afd4a5027fa7da9a75552c5ee64a7adc53a415c56f5a281f6ab13c20f8aa37fa54a06b28edb4aaf16baeaf46261ab66adf4439bf64cf7b1ece9f65c6b57f531214300f68b0488b24052405db40e61a48c8e96bd0a15cc0fa2c10accfe96241aca3b6d2abc5aebabd18986ad9ab7d10e6fd933dec7b3a7d971ad5fd4b4850c03da2c1222c901490176d0398692323a5af42857303e8b042b33fa569

def lR3_x36 : List (V × ℤ) := dec 243 107 0x53983851abafcc21b635587b31e6329c9000eeab0237700b11292b0b7bc00a73070a3575f98436c6ab0f663cc65392001dd56046ee01622525614f78000361c65c63796709e7edbc18a9e550cc8e2c4ba2bee3934c7de2482d8f00006c38cb8c6f2ce13cfdb783153caa1991c5897457dc72698fbc490531e002b8fa46a4169f1420ccdd12a56759f96258802f4a030684b1bbaff6b5bc00571f48d482d3e284199ba254aceb3f2c4b1005e94060d0963775fed4b78009cc1bbda13c6e1d38141509829444fd343902f54bcbdd6a4ef35662d4f001398377b4278dc3a70282a13052889fa687205ea9797bad49de6acc529e0053bc173bcf10b34dcadc2f1ca876e21ee9c47f597d29111bb9dcb80b7b800a7782e779e21669b95b85e3950edc43dd388feb2fa52223773b97014f7000013b4afcb86e538afac1fa4248c28401837d630cf42de8b0559f322dce05b71c9a3a736813ba5be07142ed900c78f9681f3f6d08bf6b7933740539c0bc182fb259c8cf035a2c1c09f9b9e90179cfdd4a9e97fa83655588a0973800a22fd050668c791109b14e8d025919cb7d07b2cc17af3ecebf7e08d6d70000a43ccbf6e4fce12f90e7731521b98b5393a8bf083b9e1e42897ffa5ae003159ef25bfeda88f594192c0eabaeb3774b533d765df4336f8f72b7531c000fff087ba82c94f30d5dea8fa45eb8a128bed9812de4a579981473e96380cbe82523293492f6015eb2236223c763d3ad70916f41bd0c960559116b701ac888b0da6e8427364360cec597ec9889e7e3f50476d5f7a6bb5a46296e000102c5e3088ef40ecf5bdf5b14e7b5cb820cdce2a7f18d475f4ed3f4adc06618b0aac225ef70502334f9b59f80599f73a2b9ce73be16c7855a78b538000257bd91be09ec055d1cd6883ff2b43e567eb7fe3d4d97b456bf1814a7018eac697067782d9d9282c7a07e45d746da356e42b095b2a040b5097a54e02bd9b56b250087653ad44134647113e190644139376b125d8d0dc9b0525c057b36ad64a010eca75a88268c8e227c320c882726ed624bb1a1b936094b80000357a273b0b75c850b1714e7c780fffc274819c57eadf2b570e3d16f6800006af44e7616eb90a162e29cf8f01fff84e90338afd5be56ae1c7a29ed00002ed1c1733a7ce9c11363964c78b1c1628663c8d34145b0857bc145b9a0bb525b8059755527898940b6e9a13be644f754b2f4b3ae33527a1daca7341768caeeec2bb68b9265568bbefb7d6641e2fa49d5ff6aa1f4d9327212e6808e675f6ae6bf143e4e4da87dbf77617be0c83bab06e928d311be52f29ad0125bfb488a61e80cc36239a50115dbdec7bff6583d1e4d7ccf8cf8284b5a010c26c2d5d4a096e63c7a122113a5c0ca35c967e7bb0dcef9f153690a63401e2c2a3c35bf5a94fd88c56f660fafbed8ba908812dc90b44009e9c12c680001bf3e63979772ff3b94feaa39bac360afc5bd789aaeda71064c702d6d0ba8d6b9b059280b5b72f370ce0d513d202a63f23f54d0ab626d438b852da17cd703293bf508d043849f6c11654c0a7db077a16c52d1fff8b9dfc095b4000fe5fc4059a4c9bf91d8009331c9f6d4e67af744bc3a0db7113c7a16a6bcce5cbd6a1e7613abe329c14cdf69d1e01bbb829425441d921251fd4294d7cb52bd534857d5d3b8773b907357fbc12da23dc99e307584c05c35104a9aebfd9958210e83b09f60db9ba5fe6de1825a86cdfc2a59a222e6c7de0a4b5d7fb32b0421d07613ec1b7374bfcdbc304b50d9bf854b34445cd8fbc1296800000208c7a454f407b266d686a58852434042955a22737432c86f182dec0000004118f48a9e80f64cdad0d4b10a48680852ab444e6e86590de3053d8002d42b3927d707cc546d3054b65670e9919ff8163b8459ae7e74a23eb73000be6afda5f6e3c2bb5ef89ade84324ade145a0d0e836b89e68352f0d4e6000cc274f23c7fce68c9a77002573d2f2de0d7882a278cde703458273a5cc04e40f8e2d6f24caec885ef40d523df3544bea98c0adbf5a9b3932f5a53580a02eff752aaf87a3761f213712b906815e572135e71fc727b8d0341096b00002361f89b8691927603ed86084145f89127429777edb061e55e05416c60857a7e4c2df334f7eb8a89711499e2a1aeedc92a7ebf92cd167dc150298c10eb2639f43cd6c71aa3cb3bbc16fd5c4bacf0a4977eab6c2e3352d304b1800005a10152ef4aa6c14620e5a1819be41ff32e84902ce95f19a3e3a0b5b061907a75f47e7ec98686d556c7c76d6e4d72527fb0b05c3c459675a414b60c2768df690e86a292e654283621a65bc5c74a8d0b704fa4da5a9da40256c002bf63fea1f21034c91c69b44a877287515cfcec0e691dbd68a7f8285a982bf6aecc2e1f5c9a93219b67c18c1a55d0b8fa10a689f0e29b601dc60a5304ad8b55d88e0ff74934a2e6c1908d41d57b4839dfec5bb8c0d2e696012a60370438d0c3d6bc8a9bdb0fa96b7c6a05856fcd0c9e9f3e53ce04bd50292c06e0871a187ad791537b61f52d6f8d40b0adf9a193d3e7ca79c097aa04a58002d5284f69c0b418a8d69f13c07cadadc620315f17fe7305e88bbee6b72c00b218099c3c472b16a9bbe86a193364ef3d543c62f7f9f6359e9f8fd4e5800af96b2b6c118326e0feb1010980d9d94bf9848f746dc7bdc94309fa5cb0305fc27159b40f4e86c813d56d05f038b47b242c0cd22c6fe5cffc1c5b560d689d62de07cf28cec65379e733ff587e30abb569714dced526b4b14a6ac0eb7fac9cc1f6790d1b3e8beb798831e94a54eda05d0d19d3c94c5c012d580000af68ec754c9612659b78e5d4180962ffbec7cb8f1fecf88210f82d8b1493e689ce1cba5bd082cd1e88dcce570cb70ab702eaf84b80623ef805316293d7ce033907ab5c43221bbf39055c46036ff35f0b10fe6e51347340962c005b37bcb25bd1efd10596f1b6854b01954ff09a017f821ae424969816b58a95ea90dc0bbc283d0549bc69f162044385f1829b941e91a0b494250296b15153aaad693240fb0398bbc063638989e93a53e18b003a6408d3cc604ad606b984196cc2c9fb10535d5bc837e99a3cbce31324d0374cea2799fe0b52c294fa13579613daea5f1160eda33793c37f55b9db40b27d0f379718014a5851e2827ae672c6f23086c77567a60d2c10720bf57171bee091781f60254b09593fd6288f25f4823983b95b41cc8ea02feeebe9f4c421b73e73e20525612b27fac511e4be904730772b683991d405fddd7d3e988436e7ce7c4094ac00005859ac5c5b7135790d821642691f93e67e13fbab42a875bcf09d16f500000b0b358b8b6e26af21b042c84d23f27ccfc27f7568550eb79e13a29ea000078d5e2af45d2521c7e80b12c2265d2bfd4341f8b30ad4524b3a8e5b940000c57eef305dec097c76405737103bdb8c695e4140c0064f6aef034a7280cbca9a64d62d6552c58a913cf2ec6ec3aa366e03cce7be5c5df31bc96d5018b3501a89535a9ab4998dc078833c6a7035ea4ab1076a293cb2314429aa00185da6ca961b4befc4bd6cb91fc20fd2dbe7bf987251b1222c0ec4f4b54000015eb54578b3938b145cc23e3f26d943d13cac651206bc5766e4aeb629dadc8e07a04f61dc5bb6c7f1cd7fff86b7d851f6cfd29cd9fb608db014c53cfea58bde787499eaa32c76c4e7b49f71ee242013f244aff9884f568258a032e8f97d3531a2f5aed3a5c0cd74cb3a9f71e59b51b5011498922ccf5ad4181ae5d9999260189b4beb1a47b1be8c55020dc6ce9539e07899c3040a5a82fd76bbb2cfce5fba8ea23e069030a727a47c5eaa1d82b604676243812b5000bcbff00c4fb46b1b5b64a84cc0e54c5f78ab45f6a490c1557ac3a02d4a04cc7646583ad810ce8e91aa209dcec4e5ef6ab2d5e9b9484421b224052940998ec8cb075b0219d1d2354413b9d89cbded565abd372908843644809529e42d272696c8ce9c977241d04fb9b361151fdd625a8f8da1db234f7014953c85a4e4d2d919d392ee483a09f7366c22a3fbac4b51f1b43b6469ee0252a00031b270f3f36fae1417992c855b21c331a6eb3d90557ec23a47585053920006364e1e7e6df5c282f32590ab64386634dd67b20aafd84748eb0a097240043f84f8297464e30072863a8d359468be75d51be4b6176e4a50efe14d480087f09f052e8c9c600e50c751a6b28d17cebaa37c96c2edc94a1dfc25a975b9668b44dc384e5d4aa73bc8117fa1bbc6edad85ce4ac97849e7a085312eb72cd1689b8709cba954e779022ff43778ddb5b0b9c9592f093cf41096240cc764ac86ae3c186d0239b2788261200c56ec2199f0423635d2504814b48198ec9590d5c7830da047364f104c24018add84333e0846c6ba4a0902569728c3159b7afaea8c95c34f1ce46c943e6c0449d77d7426e5748e4d3f5292e51862b36f5f5d5192b869e39c8d9287cd80893aefae84dcae91c9a7e95240d457ee0dd9aaf87ec6d13d565901f5eb67c0aeb57922d9802a1c140149481a8afdc1bb355f0fd8da27aacb203ebd6cf815d6af245b30054382802529

set_option maxRecDepth 100000 in
theorem identZ_x36 : single 0 cD_x36 * toL (lH 36 8 7) * toL lh_x36 ^ 2 =
      (toL (lG 36) * toL lh_x36 * th px (toL lR1_x36) - toL lR1_x36 * th px (toL (lG 36) * toL lh_x36)) +
      (toL (lG 36) * toL lh_x36 * th py (toL lR2_x36) - toL lR2_x36 * th py (toL (lG 36) * toL lh_x36)) +
      (toL (lG 36) * toL lh_x36 * th pz (toL lR3_x36) - toL lR3_x36 * th pz (toL (lG 36) * toL lh_x36)) :=
  ident_of_kron cD_x36 (lH 36 8 7) lh_x36 (lG 36) lR1_x36 lR2_x36 lR3_x36 (-1,-1,-1) (5,5,1) 19 19
    (2 ^ 256) (by norm_num) 381 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem ctdiv_x36 (p s m : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ cD_x36.natAbs * (-432 : ℤ).natAbs)
    (hdvd : p ^ s ∣ m + 2) : (p : ℤ) ^ s ∣ ct (toL (lG 36) ^ m * toL (lH 36 8 7) : L ℤ) :=
  ctdiv_of (lG 36) (lH 36 8 7) cD_x36 (-432) (4,0,0) (1,-1,0) 1 5 lh_x36 lr_x36 lR1_x36 lR2_x36 lR3_x36
    identZ_x36 rfl (by norm_num [wtf]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) p s m hp hpc hdvd

/-- Row x = 36 at every prime not dividing x (every prime of `D c = 314928` divides x). -/
theorem row_x36 : ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 36 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((8 * k + 7 : ℕ) : ℤ) * OMA.S_oeis_a202750.row 36 k := by
  intro p n r hp hpx _ hn
  have hbad : ¬ p ∣ cD_x36.natAbs * (-432 : ℤ).natAbs :=
    not_dvd_bad 36 p (cD_x36.natAbs * (-432 : ℤ).natAbs) 9 hp hpx (by decide +kernel)
  exact local_of_ctdiv 36 8 7 p hp (fun s m hs => ctdiv_x36 p s m hp hbad hs) n r hn

end A202750

private theorem h3_result : OMA.R_oeis_a202750_R1_H2_R1.H3 := by
  unfold OMA.R_oeis_a202750_R1_H2_R1.H3
  exact A202750.row_x36

theorem OMA.solution : OMA.R_oeis_a202750_R1.H2 :=
  OMA.R_oeis_a202750_R1_H2_R1.main h1_result h2_result h3_result
