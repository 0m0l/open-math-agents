import OMAReductions.R_oeis_a202750_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction oeis-a202750.R1.H4.R1.

-- Reduction oeis-a202750.R1.H4.R1 of step oeis-a202750.R1.H4 (rows x = 196, -324, 1296, 5776 of A202750)
-- Credit: @MK-Henry
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- The step is the conjunction of the local statements of four rows at the primes not dividing x. The rows need
-- different certificates (different pole curves on G = 0 for each x), so they are proved independently:
-- H1 is the row x = 196, H2 the row x = -324, H3 the row x = 1296, H4 the row x = 5776, each stated exactly as in
-- the step.

namespace OMA.R_oeis_a202750_R1_H4_R1

open OMA.S_oeis_a202750

/-- Row x = 196 at the primes not dividing x. -/
def H1 : Prop :=
  ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 196 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((120 * k + 109 : ℕ) : ℤ) * row 196 k

/-- Row x = -324 at the primes not dividing x. -/
def H2 : Prop :=
  ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ -324 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((34 * k + 31 : ℕ) : ℤ) * row (-324) k

/-- Row x = 1296 at the primes not dividing x. -/
def H3 : Prop :=
  ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 1296 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((130 * k + 121 : ℕ) : ℤ) * row 1296 k

/-- Row x = 5776 at the primes not dividing x. -/
def H4 : Prop :=
  ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 5776 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((816 * k + 769 : ℕ) : ℤ) * row 5776 k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a202750_R1.H4 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a202750_R1.H4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a202750_R1_H4_R1

-- Adapted from proofs/oeis-a202750.R1.H4.R1.H1.lean.
namespace Child0

-- Step oeis-a202750.R1.H4.R1.H1. Credit: @MK-Henry

/-! Rows x = x196 of step R1.H4.R1.H1 at the primes not dividing x.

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

-- ===== AData_x196 =====
/-! Row x = 196 (A = 120, B = 109): certificate data generated by gen/gen_row.py from cert_x196.json.
`D = 1000` ({2: 3, 5: 3}), corner (6, 0, 0) with weight (1, -1, 0) and coefficient -5488; lists encoded as natural
numbers (`dec`, 425 bits per entry). -/

namespace A202750
open AddMonoidAlgebra

def cD_x196 : ℤ := 1000

def lr_x196 : List (V × ℤ) := dec 425 45 0x92a0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035e54f500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091c2a72800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4155354000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007753a98a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002831d4b5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ca82400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000507753d2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025bab29c9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034e7b14d4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010b960a62400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002831f52d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000156ffa94900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002795040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018072a7a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d63285390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063e9fa9a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000234939d4c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000176bccea5a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048da9f529000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d2a07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c04d4f38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000117120a71c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086672f534e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001184caba987000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab855bd4b380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021b497ea51c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038540c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004edba9e600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8d1d4e3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000162ceaea698000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d7debf530c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da388fa96600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063108fd4a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055bea7940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000323e7538a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023e1f7a9a5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000606d47d4c28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004864b7ea594000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001069bff528a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000156fa9c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000960fd4d2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087fe7ea610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000834dff52c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020d37fa944

def lh_x196 : List (V × ℤ) := lmul [((6,0,0), 1)] (((0,0,0), -5488) :: lr_x196)

def lR1_x196 : List (V × ℤ) := dec 425 190 0xb429a7ca789c49bde53c73dbf9388975181e7fa9fa893b74da2d1f0421ce06f12ed9616a82ed536422dc8b95f5c6200000000001d28c9155513f26a7308e22fc87b0516c8e143edd0e3accc9cdd537821d7d04beb872e79bed1ef3a75a82a9281b7ae11000000000008f61dd88d824007fc1dc78174ba9f3e7d59108fa93ceb0133d6539a5fa5e77be09f8fd737e9a72db2c712711757d5088000000005678759cf8562e42a62d87e41c73de038092b645f8352f472dd00bb23f1d8729d66a073e155c4721244749c46efbe0b7c400000000226bb6ad6eaeed438eb81b3fe600fdc3a155859512a6583c6399eee3a294a7aad8d236fc0139455f8b326cbddb9cc053e20000000074f3c71ecb1eb284ae0faa54f940484699c639fc78bcda64b1539aff35d461339f65b622b405b2df735b71d4593cb82dd1000000002e70a4694e8ea10d8f7aed4c8005cfd493b39487dcba1cc6f2c3ca7e5a68acce65c661b9d5bbf96f2953ef005d756014e88000000048400976a2e7b950d9f6cdf3376a89111cbfa13e1c1c4762276ea30b828d120a1e1e66c6dfa8c8a50f93ddde97965e0b6c400000001cad46beb960636e753c28d3a913cffc21e4a11fa50a00fc1419bf6bf67e95be46771d8dfc25ce5d03055b599a2ca405362000000017efa1bffc533d2672da537fc9e848fdbd6f8242ee81f459c397ac1b1385dcdeff18b76e0f374e58ca5d10310fd66a02d910000000098145ffc95961d4ff5d9839edddab349e855ab512b7f6e2ad38719d87f4b64de9f3232ca4b71a3d0960ec957002f1814c880000000407f60a65e93f5fdcf6b773860080eb98c2ca4cf8128fe7667c926feda224df0fd4f00c554ce8dbe5f11105be25dd80b5c4000000019a3e5e875cd97e5021f7f71b9a852492209c77a1609f9f4bf4c3d022c34b0c2446781ee83cd9c17cb3f550810c300052e20000000044cb05e47bc8840cfb84ae0e194c19c46594a01f8c19d70ba04604e7a37c69552e12f0b45e6d50c1ba539d895b11802d51000000001b6392000ccc6c8143c454c1a8050006ba831d03b86933cba1675f6e341dd827589716bcb62647928a2f6b713618a014a88000000000000781bc531a5bd867e98d2f7e7fb7b064e1014551bfc5b7cf891736a02c13404a0c9e640f1ac9e3798173db263feb8c0000000000131a24264084346a36a83f9a766244ecf26659f473147eb2f7a847caf0f2b100ad564a93b1d2716206dc8f7b8c0ff5c200000000003fdeb57566a87f14c2bcb3f8b87a4819c604d179886c0103f3f2986138b182de5b1e445a59cf905b6552c9df865f02a1000000000048cce0de86bd661ce7f214fcf1828faf4f7296e56b3a3813507fdb37841630252f0ac355e957a391ffeea1cf9b80813080000000025a5863b97913f25992cdb41f7795447c4815e27e2673a9e04dc185ec09bf6c4cda59582fc10b1532a6595aacebc9a0b7c000000005ce3448ea7b0736a7b724cf0e7565974a5b84cb1677267a61860a976e543ad987cbbc1aadac3c76d58a2834b5c8d5cf53e000000006dbb4df139c62fa7efe1359f02c1ed6a48bbff9cb793b6baf30ba884af9ec2ab37a60b3e0e236214d9a1878cc96919fa5f0000000038cf3699dcbd12e0d2f328c6e70dac34bdf5dca6bf5ec4d09792e4bfa227cb3ee489a4bc176b1967e3f14fb2fc15847d6e8000000029f7e46dd9a88d340fc98cfc5f74c0a464dca9b0e499f9d09e0eb002a6d48b5a767aae872de6557c3fbbff70a5756dbea7400000003d5c5cf2c48dce09bcf1df2b9b2797f9e68c8ac9f4e1c3d27e19a193063490f3c6285a8ff369163a126ecca37d5d37ff4ba0000000140f3f6839057cb6726c99ae68448a4437be8b653ce6b11c4dbe563811e080877fb18f86fedbcefb75f6e120df8c5077adb0000000053368f77ca5eea369dff1ec7c6b69c0ef6771c5cc2f326530d5dfe0dae49c387366f667f6fc38b512e297e6d5b2959c14d80000000e56da4227f1381d0b5a559e91b4179376dff77409647359abe1a19a51180a81d0917bf51a5bc86afa9ec20ad8993d97e96c000000017c4bd42bd05ba3b493797e851629dc960152d18c86743d8332947d9f79ff80df99ff8b25caff7080173f0db8824753f5b200000006a889ad5b39bcda197df17dd438f683373f39fe5acce6f57f9f8225c3360c6d3829b5b27455f0851242a756d10db063029900000001275d7114bf8badcb962b8a6510ebd8436b7e27797d9874e6c63324201db6a9a0c974d429cf707f7e66fd30032ad45a7d2c8000000014351a2f0a1145331745bc9e09afd4aa4bf04afabbf3fd3a4040321c9c9d5d5c00931ef1837876e697c993f60d635380b5c0000001891b562052af391749041af9eebd5448575e366d1bd122fd3975c5410be7807e1d23d79e09a7e211381b4bbde8c3c14052e00000001e600793e3cb4660511e00d7301def3c2fb0912608d6a33acdd227778e4eb334ba4c9e8d69c6e93032e568ffd09dc80025700000000248bdb2161c28626e59e7c777d706db055f6f510c26dba3e2d25329b0eda17f5407a0fdfd22a12e6eafc6bb0f8614c016a800000025830c5ba50b66e45f7143a8133f137818a987b5c285890da7e8564f08e95181a951fcb8586cdc4d575085aa268ea8100a5400000006c2cda9986b36f389408835461b38e0acac8a166423cdd90ee254f6826ab17bfa215843d17518334be6c3e933fe1d4804aa00000002a0d6e397b4fba36de97901b4f3f42b4d9aeb840fa4b38ceb4b171aaaed199d886b059b985483ce920261fd3dace100029300000000a2e60505a4417cc8bd62403b3d29f1d2579a0aaddee259079474dedfa4029fa8a70c6d251a6e00f804764380a1c798012980000000000001274444c4b771eaa1e25bf6c4f4e3c4d53cdca68f770b933865910f46c59fe0b5f0560a521daf9e008e77abe07eb8bc0000000002f367722ce77fd49ce5dcd207488392a379599343662ee0fd3c7737cfec08f6823087c6ebf7a7b0bea1dc51f9841f5c1e0000000016638d1c7b43471691f067babb5fe231893c145962a09da24b5717188f2f6c04cd49d9ef6af70e4be4062f0088f7a02a0f0000000018444af4d794775ef7fb5c545080da8fc526324c79136806702a9e67d6b2100c65039671f8728bdb554f8b4533d5801307800000006dbdded933b3b3c483ead176f776433317fac0a754f48d4c0be4301675af48a3445e9cc5ec3618298a5809512aa5960b7bc0000002c2936008a26f9840997264037980b05bba0769486f2934b6e1ac073a4ac8847f6d7727c85cd756c3f78ebba30ce14df53de0000002febccfd82bb2a189ca857b2192b4114c77607868528987418847ed86098fee4bc09982c4d246063e983716031ac888fa5ef0000000e9e9ca84ba1835823634a4ac30265977100f755dd39099884584ce97096a5a139fd268510f8ff01d0d69b8bde87fa53d6e78000005a513b42f61b7f0a34f34ad050f0dcc14af9c26417f4211bb07ffd245e31dd4a8d64bfcc454bf1d16a463321045040380a73c00000516f7fafd12af9ee71a275ee1a794339b38923c26aa6b770b04b13f83a9a96207002a920b46f024bf0ced3693c7ec99e04b9e000000015cbf98f790490755754070161dfd548adc795666010d339e84947e39d21f65fe6f6e4e477a747651cbe5a928058f2fadaf000000756af01f3a516717322c443c30b7722ea2dcbb75aa81cc10ed3fd36ca7a7954b16c48637e4ac7c3c526407d36fc06e5fd4d780000136e9a6fd2511051d2bece7cbf3f6fe0a1162a7e39b640f3c100a68a6b3d13c72e106e59fd99f6d6dff220bd3b07be264096bc000001aa8daa72124296946aa43703cb6fba86fc39e9a9be41156501d97b5369c9cceb8ac2ab2c452e5297a1728c1cced312405b1e00000916838527d982b90d1e4daf02134981ef45303c2b8f41a04a863a5b212326ce6e3e6bbbdb934b1c8b4c92d5a4f1c1146fa98f0000007b3c6c21f626ad14cf530954984c836451dd1cf58c272e4a71ee230b5fc532c4f92850f6f06bf76a721b4000816c73d7d2c78000004c37f1eccddf63c8385a7a285625495634a525fc10662b45b2a5bc3fb32f78a5380cf8e4c7bdcbb46fb6215603d635180b5bc00000d1a3e7977553e7e29e1031e5bc6b06c84d69bca51b340d3d2e33cc49af172e5ba4220d677893b92d7bd3e999dc7484fff52de00000406b325ac2a8ce96aeb0d85e783f4eb25ffdf284f159bb0944a50ae0f7d84dd0bd639275077534a216140fe5609ac347fa56f0000003c98d5b0c30920516f8d5f516b4888b27f7a6b0bc9e8c2ecbdadad520a8216c88815af06e12d4aa2a5a0a7447db7ea4016a7800000ba80b633f55f87f2edd20a2c14a8da6e4e6639a7cc7cea221b66fbd934ce00f0f21913e9f2d61a3ee02eba9cbe5f40000a53c000000d3f98c4cba9b17c61c21ed2791c5b224c0872bbaed26d6ae9ae040cc9169f30f5c892159a73d893ec4a8a954e5b3be804a9e000002cae451d1304b5da4c81091d043336e02749a3c509efec5b9ffc88c559beb3760f1b5f551d9cc0b7b22881d1187af1000292f000000ad146555fe8594954938643ef0fc90ef7d13ab58bcd07e980dbc2ccd9e42c9a3317d33f76c14e10784bda7b8abe4118012978000000000001865a40e15aa7f51b70ada5b1f14fd47db442149af4295627d8b71888f3e90f0a902c5311710234ae4b8883c4feb8b80000000003fdd4e69e91666ba1597f4419c1ff5f3b5407a21acfbb509020062a442d8a3a6c1fb2289402bd3a6547c2a448babf5c1c00000000382129ff92e97936fef942727f6c760132da74896f3128980ef44479f53cd5472f58eeaf046b15a35460f132f582602a0e000000003ba7e2ef3ca2501ecc49eda49b3cc3f6c4a890fbfefa5fba7e68c569efcb121e78537c82d81997d0870e365f74c230130700000000af9b930cd24d35f30f07291014ca83808697b6a5ab3f01d6d0b8a1ea0b3d74b4b45f2eff1fa61d2ea88672e41ee99e0b7b800000083e0346fc4c4c1dd0f8501575d0e2cf99c6118f507b7f920042772d26a311280d58893c04b01153d61bc230c9e3b1e4f53dc0000008b6ef02ff46f5ec4014af2c512234e59f0a09c33a92241ec2b33e9d53b0f7f64c0b0884afcd75effc092128f2a21c26fa5ee000000121b60827d9479f49389f557c4cc5fc71314fd95d2729e3c40b62f43c7d969cfe8d96cbe181a7f91ebd03d4d7a43f82fd6e700000172fffd24b3bc3c37f7aca53e239717a4954ba56769b1d30bbd9f4ef7fe0aa3b8682e9a7c12e3082895a054d051d5f5000a7380000151ed1c2725e8fb9953b9527581e5c3eb07c1e16d23b6f882507fa4928239f1eaeccaa7b4ff1f8f87afd689ddc6823db804b9c000000eda2a1dd2c0f513ca90cb8b5a6fe33335148b6793f6c25fbec12c8261652a73c27d6aafbe61483501897e3610ec91a802dae00000b2e9c4326f7bc1f3570d140784b7a084f68ad891e364213419ca27ae3893d21a99c46fc3f9dc3e5e90dc7ad0db7758bbfd4d7000004eae782d1b9b28213303e63b4f24b9368f6a0f9f07791a80fb6ddf1699fd488ea0b079b7cd6632afde2b06311c2bbea13e96b8000008d9210e70abff7de4844d7eb5e5d88cb52f8aeb830d558e2c9f0a9e1fbd7518cd61041c3cdb906adb1b1c0cebf82a6e805b1c000027c7dcb01120dc2ce3188930820025d6d0085e979e5a92951e2192e72fdea8b62a222a487a99a1a162ea3eac69cad9b69fa98e00002b92c7d7ec0c2d609c42d2ce06168fcac8c87d72f4a6d2c76c928cbcb003e6621ee50094f6891af63569f707fefa537fcfd2c70000015f56c5400a82288eb94fad6f3cc92815f2f5dffca3d4af7214b65ceca7615077ab9e4077ecfd002985b1d4bf00825d080b5b80000abda928b5b80efeb632a8d32d6a700448db6126e30a56cb39ca382031e6323b973bd2bfc92cdc0880a39c0ad5a91c6a3c052dc000022db632b767e7000db474a93045e5960c65b9f4936e7ec7bbfb6084865bff467dd1f4d3f06f50112347957897199ba6f7fa56e00000112c4e7091868636dda997133500a74eaefba218e0115356befa7aa97327c6ab6b886a6686b279f0dc6b6f8b91e3d65c016a700002ad7cfdc2508c6324ace687d33988f8db09ffdbf086d7a2d27183619af0ac649bcf9822e1c520a03d03eeb8d485d3b4ab00a538000072c4f20625a3564d0e14e2f20ba7cb971c84580333a1157f9f54cd8a131e77bccebd67ac4159d673d029653fd22e4934804a9c00004a15a92f443d750eaa2502e01c9c72849b7ece9a78f2851428549b3fb1fb42087548ae11d5ce434eb3a32a123a79063000292e000011efb3ad8f05f5ed5a5a417285cc0e505905460d04fa8c2d85a89e4a3fdf09f461e4ae4485d8fcbb4efdc58eb9d02a0c801297000000000000106bcbf5c9a8e9634ee4d7e4b761d1dcac32c7a2d3808215fbe2c77e606a1ca1fb9a7ae10a99a199cb2d6f63abeb8b40000000002cadac6ba07161a6b2de835a20a0fb897d9db0c29abb54af36e31ee854900731f7e0fc0bcd1a2f19d2f8a7cfd1def5c1a000000004b10a26184b9e3206939142ef16d31ffe5e57c8fcc9bad761519f7233ac27cc0e3adbd37f5a1ea9cdfe18e580254502a0d000000004eddf39bbca283f4a5f0ec1205a2c65340bc2378897f1214ec8a82d179c2b428484ba8f267744688d54284a0e875e0130680000000a434a2caff06d91774a01887d63adfcf31c2755d949313200d255329218141e87ebbe1fe3a3a7f25ab7d953aeb0f2c0b7b4000000d46e2fc98a07924df3684ab3973f7023f3f37794a503f1aaf24449793d9d22cf2bd35b20755516561a42868260934e7f53da000000ddb8c1b23632075f556ba5f86df0a719a0f5a0be3a89f85cdd06cf8f926b9040038710e6709fe976cbd19596ccbfdd2fa5ed00000005503f41adb72836cd219c285bec7faf9fd426daf1aae407e5b489ee5534e574d03336a2b15333a271c2281e23f196cfd6e6800002145441f529b9238629d92ecf018ed4914ecabc116bdd7c45ef6fb082b11955a97b921a14c563535bd22882a74a0778740a73400001d210ed1f349c3651043a6136e6bc2d7a2a07270652a1283bc51369f95e4249a8c85e125f18b6627907816d414f6aaa2e04b9a000001feee7eaa5d19f133876eb772cf1a1169aca22dbb8e05034e738ae45e78893dfaf376719a39d045beea3ccfd185a8cc602dad000027ad886801e9d9f6a0987d8971d56be4164b37d524dd099eb9f6c5686c42abfe28d700c089f29820a168e747d3f0e7b9ffd4d6800020ecd75e10ad47094b28d0cfe49f68cd11255a6f6ac58e8ad459bac42458d345c6fd05b00fcd9fb58b364a4566cd4d9a0fe96b40000105981ffdf28d14b463a635699289bdc834c6b67b2c4dd23e9472b8bedd8dd65ed65ff537f3fbb0ef5b999b03d58a455c05b1a0000039fc4fc23107628e0dbbc1c2bf824b0a9f1041273c2894df97fde2efa00942b78f15ac7f89da7e2f8ce26787dcd61d480298d0000743f414e6fa25a99f69462cd2a89c6e43ff56bb80f3c1437c1111bda41c53c34ab19b9ace571b481aa45635c7e997e423fd2c6800002931c98d86eec63c714c5ed8b03e2bd492b19ba6c3bcbc13685a6d7861eb7643c415f50ddf25ea8cfc90ab9d41ab5b5b00b5b40004cf93820333bfcbc3352144a18491c14b824c0955b8335e146cfa8e7041c514816bf6845168e2565b9c54678b392244e50052da0000a52357c888b8802b8f664decbb9bdb65c27a2c415cdcbd4350a2de1616ec1dc7d16cbbf7cc424c7bfb9dac91b1433eb340256d000002163899c251412174d13257a57c72f81924d62b74fbf8a9f6489fbe16d19221f979cb1538ad48e7206af1535ea733e60016a68000d6ffdecdfc363b5af433dc80841c7837faae39e803b2a77514b9475b6c3b9c1663e8ccf8dfabd66d080a16ba31dca77fd00a53400033a95edc4faba72812e4db3e1ab5ee826240bd2255737110e381df797cf8e1d77a709eaac236955981b967b1e23ec7b69804a9a00014fed49812e0be2885020ba2a280c57deaee8b5df0f6ae4cb396d7900768059f6abeebcbefdb20e9245d08c3f5ae015d000292d000051547761e111f21cf90d9db19379810bd45c9874eed7621318ce998608128f5663e6e43e16420bdbd3ba4b93a8c57693801296800000000000046103307a0ae8e7483d065f1fd5d1902deb686fafde008e654d8a8819b5e580875c6508cfa06f5c362e3fd64feb8b00000000000cf92c357cb974032369ca10c573e5111479891d25538a9d563f7b7b403cc845c3e8702fad9c0bf206e337d486bbf5c180000000032ead91b670db43f409ba25986f594c35c6a3eac1f95bc57e009a1b13458ea0023772606372efc8c9eadd12620ea302a0c00000000351563f79794c51fbe75d9f87019de1a7f438e0748da738e155d3a8325a5831b1cf7d9194f7a91efca9e00a76163081306000000005545dbe7a74420de2cd1e41344a0eb491d3983f3426b2e0f4ae447e227ebd420236c1f4062c50c7e4f7739f6fff2080b7b0000000c5a56cfbd5f3be04dbe9ec13584ca0669d256158c194de635312912f581e5aa3301999d95a0a4c271dc254d6c8f1feff53d8000000ccc6a80ed70a996950155cc514d4a7995422a5170ee347f16d40035a0fe2b39d5e2fee795451d20d44304d92007d942fa5ec0000000488182b114a15e4fdbd95428e27342a1e8a654d5646cc9ad8b37c6be93aed97735f621ebc207575d1819f873d552e8016e60000014541af468464760031f546cbfc95ca1614071cd1263aff32fe6ca599e570129f69a2ec246b1dff0e094a3237d0faa1280a73000000fc2b9b97241a8d812096c206376d99074fb244b5e40ab81fcf9b16f10baab714ad86c76aae123c781ce17db3a417dd6404b98000001a1bd654af8acdff03339deadc0bd89c84a8003089fd6aa3c900b877629cb8d98fce9d16359b069d7e148efeb017fd8e02dac000037996a8a59360907914654fc9592402adf3f18a5709ce23eecbd8a12ea5df070ded2bece13cfbc67c68ac65414ecc625cfd4d60000372f730dc5905aafe0e7bb34cb22429314a5df9a7e55c654ad4c1214597713298e65094097845ed03f437be808d21c9adfe96b000000e41f82f0a478d5986131990512b78bf87e1707e2fb8656ddb0084a94ec8424b2ce5f4ff71b4605dcd9d231412cf38a1005b180000dcfb9a7e17d5f4c127c41ef41161239f030e8ab3def602431b4a9b1b4911bd49cef9c774a7b253b6d2b8ef90986e065e00298c000019f1347ec72fd60e3f5e151dfbf3d2bc7c8191ce80090ad815a850d46be71a6f5f03ddbac58731b381f02c9c0420ae3bbfd2c600000269c49cfa5bbbebb8c4ed2a1655301c56aed8445e7c9f9a61680b0007daeb136b859e10aac977118a0ed43bd959cbbfa00b5b0000b52be03de8ab2f81186b22afbbd4ef6bd6da48980036ea2dbaa8abf8262f120e52b0121ba24e758b1cb23312796770b680052d80003b04878a20692881044b6f27ab5265225fe1d720241f0dd90909173ec67482dae7d03e28ea45be9a19f48ae8b6e9def6b40256c0000021093f2469319ae9fc090755e545fb9fc0880fa52657a8b525479ffafd128ed557d038779e189ef8086a8777262bb768016a60001b935ceb332951b3bcdd501fc865da00726be8cd011655c71a7dbe1f570e630216d2dd1c1757fe0f52ac8b463d513d42aa00a53000087721baf5d1efcd610b5760505022d5b7a96ccedfb747d880cac9aa443215a83c308e00fcf6703db4bca749205ea92805004a9800028d2097ecc32e44243121f62826ce8408d4e19db12f604a4a6663ed62eb275d6aebe2f1895e09f204bb501e525e50688000292c00009e2047dff9f191a0dbd5df5980df373cae09075dc6dab76bdb9b725816b48bfb36278ff28427c7f0c054cc865d0a3f0c001296000000000000cec429199063d340192258937b15365ba1d57d74520c016343d22c38f9189335befe05b656d1daace0fea5c83feb82c000000001b4f566002ff1f61411edf61d00c20a672fc430a2ec7a77ba0675c394fdc74fcfe9741e65e1bcb3681c37f86cb6a805416000000001c4facc850d7e09976a5410d089654526601e55937ebf95cd831b8ce7a7a680e75d984da4c85a32a8e32227b6723c0260b0000000027665d3bf92da529b7eb8456daa37194ac1761218777a6322e780fdc2c265fd4e731494f6776b74d61061f95302a8016f58000000c8f220c62e9d2d10be64d517e48844c31a0f6b63dcff241eda1da06471909d359173f6901484d6885ab3cdc36675c4fea7ac000000cf54101b8a7e2e511f7ca0ac972a0ddafbbe65f87b7c317d219248a4673e852c7a762d8a1b718d12d27f01202cd6b2ff4bd6000000058ab154caa9317b6b647c7b0e887ac5f36f9f3763480b5b3d034cba4696331df7496e7d88fa6ad3409bb4c9f27cbd202dcb000000a000927251e39637ff3f331eae4d21f13cefbfde05d7c3f7472f8acbe5e661a95e8470492694045abd0095f7b59bfea014e58000004bb8cdee80e9075470126b53de48f6e60b6e9275b6327da306f765b9b4a3abadf186c4405309454dbe25b154cdb36e100972c000001078d52daf69067e337e7ae3eac15b26954e9a01d7a513af068edf1c5224f59ede2a529228d19072d75c04cbce74286805b560000428831d433d5d63f7bfb555da6417ef25ab573ddf8bc057734271c9d125d90089c3bb344c304da57984d0a3b45f849857fa9ab0000491393640bde118e3c6f151cbb1f929b7c49a3059a56a27aa65bb82c7c147755d6ab3d9f9ace0c83431c77adf06a8ac75fd2d5800000bc736f1151024da0cd5b66dd8414f62e8bb175a623c0cea7df9a930e2296b9376cdf9953c978b3e7e1faaa3d3382f3e00b62c000308db78ce93a24c76bb43a3f561eab0040e373b6717d476aeaa2f53afd873f552273e6fc66520a4795afe7fa8bdcc7be880531600017ba552c4b5581a795fdeff4e1f30632af26567230b7b65d6b923096509d4752a107e686e1e836462a28307cdd69a6baa40258b000002408e71f14d1d934e9e2229ef3847d3a6d54bfe35ba466d175fffa5567417e74f8d40ad716a196af5de262d1c284aee8016b5800196c3c2f01781ca2976a401fc3c52105738e2185ea50a889a69587d77a88f2946019a47f7d1f68e2fbf23bef986460c27800a5ac000c29affe3d1d14b05b8d4d0e97f98b9b893e76cde039eae348e097f74e8ebec99536679c50f6e8149dc86210819762ab68004ad60000020eb2651d53b7330365afd49bf1aea547a9b9e9f188a5d6710318158d7bb0867428c102e4f2f4f24b3a902e23a13dfc002d4b00038c6f913a6bcd430459caa6e309511e33627f0437a0f57b72b464b70d4bbb25e42bd8d6e98b7a305393836b0ae45504f18014a580014fd5c7a69a429f069f594303b3863fe10ab9f04ff6059a31684504efbd7ae17a80d4fd9f3196d4a07563071272e5090a400952c00050c74c7aea9e65f2e613a3107579c462e5255e6ed0c9fe5f0f97da179d4f1f45acb9405a1dc58300cf813ba3338d533c0005256000138e958259644cb7299c97ae1cabd5243cbc626037ce34a844f6b7f1e174c0a3036e21ea80584ce5c6a922c2a56c3263a00252b00000000010c84d7db6858bc53bb388657caad36defef272796ab7eb0553137bbae0a69e5d51c03a7a0bb8cfac73c0da0e430016f500000002b346983f1b5d8a90afa22557acad32bea309e794b3ee55fb094632e0d977a19663c19f36d583fcba5030d32d3956bfea7a80000002c7a933f3e2bdaf162e7d6397719b4a3f9f7b3f8f3e3c88c7d5f9605216f651c54e1d0bf32e3526b98701dda3b43adff4bd4000000006264ca0aef638b54ffe4826fcffd4099331535923c68d1b092b4ed6bb6e32bde0d63ba61f782a2cbf8ee6a9b431b802dca0000002719efb80c48b9b072811be056211478a868b2e20ff2e1bfc1a61de95923167cc4aa72abc3c6276a7fb6df110ee6d2a014e5000000129f2123fb066b52ed2ba7faabf2df6d91376554e9b9a712c55a377b26b52ec89f7adf299ba3a644030331dc81bedab0097280000000e5141c99f4d8d194ef65749b8dac96d5946a9b87681cb28c77613d59f56970cd386494026efb3aac74adba635cc6e005b5400000ad48f932bdf623be0ec2601efad2ec3b2ac2173e2659090e91305013f64ae4c810315173a929a430b65f61b9e34fd01ffa9aa00000de83fd10a21fed1b2c8ecf1e0b11cb5c55b34df18a0df763704dcea43d9a556b8e50160bd57a5e0ab6525e32dc71b391fd2d50000001cea92db7185332ad201d2fb49c03465559f16478034269d223cd2b42576c9887d4917a76beaa31ed9ac4004d4c967400b62800021bcfdc2f12dfd21eecd8eb32f055522ca1da2083f58ecc33d3d6737a1ae5135b6a973a42d974a165ffe3175531a1ac6b00531400019fefe5150379f1e357ae95ad858927f5eab58f31d555d726055131cb57cb49afde1ea5737cec48f75239b1b1c4eb2a5080258a0000006afb1e8265b3f923d49f69a577ef6d947ac7c63a594584be7bdd9f037d6d723c7f88d8d4cba4bed5d060b1e1a6dedc0016b50000dfb76453912cd7c3ee588c9e5a45847b06d3d70d7ba34d058895ff664082c4ebe13ab7ba848223027aeaf0ed6314c5af800a5a800088560f941cfaab2e1fa1f2f55ce46a6d7d72c52ffd4e74b8dea4590994f272bdcf77ee380096b70e9a91ac95006083f02004ad40000006956e105dd8b0a33e1232a8596bc8774bb8b95304e879149cd6b3782b256814a6e8d0094309763a8a550093a5372cc002d4a0001d3dedb1213f040a4e01dd5e48f5659c76641fab977e992e510f16a8554f0d3567b778b19d091308b387e38f6ebce568b0014a50000c8cf1cb99ed88ba9cbdf2001cb3ddb9b283d3af0455f0629011c2ce6a24ce185c59ae36f3d691db4f0a590c82fb8543b8009528000283eda7d03034d3683070cea22d78ad7145436562f89fd5dd2edd1c8594e983c38e6c5de8c8e224b1bc47c75c0673550000525400009be622ce6632ac6c1d3f0778b189246e4dd66c38664e9f344113d94c07f682cc67dee474824b46ed5c452e9a1ad4047800252a00000014e453aed8f10bc803db7831185bebdbdf715752956367cc7f8265a3e8548393e8fa4be67e1fde6b656d661d23e1dd8014e4800000146b5d75aa045bf342617b6eca80ce053cbef83a89de92e0c41818b2fb5a8368f91076d70a460ca4ab5f34c101c1144009724000004e5f9a99a57d760338b1e332806489ddb7f853cf93b23a21a96be6977522ad1d148015a07f818fd1b91ed9956bf42480053520000048b9856ebd103e186b2903d9cf1aa0f45df393b94b93e36e5193154f169ad2fa2f9ea4754e8575703c818473c045ef10025a9000022470345cef5e3a515b2439c8647620856043ff0f6c13bfa41e3b123768d147494865fbdba6dd5afb90540d0f721e8c40014c4800020a4aa5a7a10b86927789b30c4f982442b774adc3eb6de7370796eb68b19c7b71f76c571c674a788dea9200bb97acd84000962400018543df13b8ed19eb3539addf5d99aa109138617377d4862b04f080500b06a4675c0645b0d9da100f3ebabfd8a98b59480052d200011a474e5da0b4f156dbae95e09e3db5e123d1f8c0f0c8da47d4277d08d1dc2032ef9402b53847646cb1222d3ed8ee0a1200256900006060b2a31c5194b8459445a294f42ebad0b163e9021cce9a744fb62cfcda649f2562db582f71a0ad605199c08e014a3c0014a480002ed67363adca85d3b838abbcf35f109aae813d66b73a4a56bb61a09f86f9688005d6c71c0acc6365c8290890a63befae0009524000080c9219009a42a4809b02953a2b1bc49daa71446fe865df9095f6c1ab761e7271c7c12c8282d3a89f274c178ce17110000525200001f2e06f6147088e26c3fce4b56b5074942c47c0b47a9530a736a5ea8ce64808f47f960e41a0f0e2f78daa2eb9ef73418002529

def lR2_x196 : List (V × ℤ) := dec 425 196 0x6598bc46967285d1e07a9a08e0c85c9a412e0222d527d12c916e09e2aa63fb4c080d30d84ce70c063a372f29d71880000000000002c9dab386eb48fd3997860b3e9dbb2f135228813edb2e171f32d42514002ea0399464d9fcc76c2f3b8fcb56b68a8c40000000000012eac5b924adfd956976d403a72ff93e0e22e665d1b069f2a1bed281df0f4875282a74c2f0fc5a927e2c4672d205c220000000000084eb0e181f24972663e14ac2a8b3da6e98f6e010b424ea4e2476d5920eb3592ab8a171ec1121cf76171b8725507aa11000000000001e76f3adaa95d0196b68c362142e4d6f32f61d8ea3aaa5d90454a61a65f449336c7849e914f2e4822526a17d62c16f880000000000d60e3b78bf9482ee88886e2d66a880f695d101c163c0392eecb3242c7bc6debd4409f6a4ac4c7437fc2ffca06b2ea7c40000000000164f4849c01b37b47f2cec16a86a712b03056ded69ae98fec7a12812d28370f082211030f12a35422c4c28dd1e605ba200000000009cc1849345d8d71b1ca7b8348ffbca982376fde192cf7d33cd640400cd3c0432a4db572c720a98bba446fdda96d7a9d10000000000093b7d0b0e1d094e3904442399de1c3796b7a389068cbbf31cb24fc469cd6db225c11587bf0176819dc284714f6616d8800000000040deb7a2dd046efae33b12e15daaed8b3fce0fd6b295c61be5021e1c57d7591f9b807d4407834230929c5fce3dcd6a6c40000000000233a1c80f9a32e5f41ee829a7eb7b1c66e0445a845a883a71b25ce9105f0f8fafcd8e833388db9126fe137b35ac05b220000000000f7847be3129beecd3ba2b6b4560d472b7daae7d056066244631515e96bc90e3ff6feb0dc85a5866ec6ed84b0f92fa9910000000000047d7cf94ea54ed92e26eb2501c8220d0f7ecac58053b12aa52489e44a5364fe583cdfe9166289acef58e308bc8816b880000000001f8cb753a7d6f5d10c0d7c29007429d7bbef55d65080be5d9b35c12549d92bfb0b784c2b400050782de525111711ea5c4000000000003c7fd73a08b34ecc88c901f29ebe6c7a14259e9af6ee608f6db66a54c10550c146928587ea3d240c98e387325805aa200000000001a9171f59acff76cabd576079497b7724d6b3acf6c36855c4ccef37db773835a249b32ab286c0dde777d987a2e5fa95100000000000016caae84964d97409331586dd527ccefc9cd28171c2609e763d45db2a357149d3ab638b0f99d31dc86beef83b41718000000000001685dd3b4c694d7f64a9e9acca7db3edc2d3c238298b787dc826e504b9f301d79d42417e4ce5d319fd22c419d01ea8c00000000000398be258b680a1fd6e881ba1193c93868cb4e450b293b4aa4fc7fc5d9578d7e07d611f032dbad208bc13c1b9f6375c2000000000004372a90dadda34817865db2e93c668dbe5e3edcd9c0dc141b8d8923f32b941747e10f84f629aae6bb0841d8c8143aa1000000000048afb6f4e0ca359f7c613969cf5fcbfec8da9f4291e66007477ed6be313f49361137365ac736febd4cb02951c3a07d308000000000032d42e1bd5d20a9286ecd7be9b9ffb21bd0b8a8ddf0538d571881b3429040ef44a1d06ab3ed0152982d39b78d3c4eb7c000000006c4c772ae410733ed5ed3a86f5d882d545525387af50f67fde689d8416d60db8b1f83c069be2ce5667244e60578b90853e000000006c45bddcc42d35359146283047915d3385dafd3b29547f0ad7d4efe0a406450ddefa3e4c8e14961f4f9112e1cb6714025f00000000001bbd793c9a44dc6d0e179e091324f898406f96cb357898c3f8a4c1ad314cd9cffe215497b46f34480370b070e3509d6e80000000560021addbbf468517e8a59f749cb664cdc6fe37077f757d32a23910335fbb5711d5b57a412ce44e6cf9dab5a4959a50a740000000572ec22ab72d3434cb04d62430ad2e116e5b1cb058aa0ad8bb24a292032e12fa9289b9401ad592fcf109bd1d922457c04ba0000000000960f31a264603650efbf362521cb1b744f59212d7c871cdfe5d629f294b6aab9a43d15db0b5fb97cc6c25bd56d733adb00000001f606493d27b08408ec75b206c24529c334e4350508b93244131026dc75ac47257b0d98a4a7fe461d715f72d547bb29a14d80000001fec2bb2cbc779306b156bde1f64f99adae7e75c5c7e46173269d48faafd55f1d7b31f8d57216392469c4fb3c8ca7270096c0000000001b252a708e820665484831508467354feec2173619d5f46e16e4cdc8b9249dc4a5bf9aebfc0e8f115489bbbaf2527f5b2000000067e1fc7896c2a20fcb53f51d3ad23a11f4894a8b6e010977d5e441fccec1834e9cbc39ae5ff014ffec5d89e5565eac80299000000069aefbafab5d56c91312b8cdabacbc9bed61d0445a57819495757b5a9a48c957a919b6deb978943acdf79adad1df573812c80000000002659738b4606eef5b6a52963b321eafd985db5d4ec9f209fd35cc8cfece74b26092f97b619cb2f561c22d130d8013eb5c0000000c6b18bc9eede9433f24aa1220524b83669ba159c9176a11924675a79d45a4e417bf68bcd8347a27557437dd4519d528052e0000000c99f68f142a63c8564ae21d00f1e48a268083519a80a79b43118d5ab58d3e1696b8826e2405fc580ded589b9cda4df80257000000000014db46781987dd029d0bd2029a995076ab62098af255fb1aabe853f841eb03d40cd86b07e4b0486735b0e968f485fd6a80000000cb7a49516db0568d153b20d37447237661fb17d5bdfba9e1f9efef1172b53de3d3712dbda9a0210652dbc0d4eec7d280a540000000cd9904f2a6f14b741d7b72f3d87585ca570429cf4c0512f49701c569bf85576a60792bdb3744c76f39072bfc4657a6804aa00000000ac466a143d9d05f6817d6d881be09f77ef536d47ad3411baa5d8e31c5af5ceda222a0e06730d682d5a6efd4ba2d8f8029300000000ad228ae74936fc2be2eeb1a4ec2d12598ca530ae90dbda1156be1f8178dc13b7e573833f56f68cff5871d432c1f8f801298000000000000354cf6509e740a62856ac0a57e9c00e36829caececd008f6c0d417601b2284674881b82da7ea05523e177e94c80b8bc000000000031af1ccfff78a88a54c74c092bfacfc246f38734051ad93923712c50d52101638d099acb4c8afa3adc98327e3497545e0000000000bb38d305fa2496dbc41e1558491176b3bb024e4a80e28339f43bfedcf31c5ff744db9bdc77b593e492542af89acbae0f0000000001073aa65abb82d8b51e9bdbced7cd27c4200e76d2e786f28c5b06ec552bd048681c48ccb3482dbb4e9f014952242a1507800000000d3eedb34e08d6326fb3135d7618fc58fbd2c997387b536617325bb5e47daebb96a6f27679287ab359b82e816c908fe983c000000000c956b930fece12738a9bc52b53b102ce4417e4a91a65f6a209b30c854103a0a8834aac3c8562b7476598da08a79405bde0000001577abab3f812e33c234c47762e6ef8c39706f9677349f497ec1f5160e4632b434d29076028cabdc2b4c3564567d799429ef0000001964da1c48b219442ae6b50a94ae9fbe2cf617412556819734dd57fc5c241a6e5698ab63d82a2f19c15d9f9846d9edc812f78000000015f1818f98984dc1b5065ee081ac79461cde326a332599e2776bfac21f7575ef4698ca171274d4b3585bfc66c6fdb10b73c000002265eadd20768190e45352f4f53b14e13270b96c09890345a24cdf08d546a28629a09394a25c8f79d812167fd8c7776d7539e00000218b3a8fa762f11a45b34053f219fbb984fde429d552d528df6695cec5a50b92ff05d9546b92bd3748cf1496599e9508fa5cf0000000050697e2188427a90b0e2685bda2d491c50ea8fe91d41e6a77a29e1a87410a07cf75562c01563ff6af3a795ab67799416d780000122a84e7bc5d1f479392f4d561004a9d55a17f61d9f68d81a33064397fc89a6f0f8e28a8733311d3a89c4da7150a0b143ea6bc000012032cbaca30aa065613c72ece1e7e02806e2dab1a9347cd7afdc57a5396bdbe8b89176df62b178567f259450afdfeaa9f4b5e000000002033c8f20b4afc20d86207c672dfd9a1f03d96de1cd537782a0c77cd54752c3c258b8403b4489774cc111e6f05ccc02d8f000002e9b7dd06fdef89aa009f85e9146791f52e21d746e1dfa62e1d1ceffc6a3af076cf775c47a7ddc7f635a24e8c21cb6c0bd4c7800002d7871993aa6482cd157ac47cb9d508658352ff9bb5ae7c52c942728d851488e67e71ff168100fe5ce6d25ef989e0f58be963c00000000cdaff193d13c7201ccd54aa48aae1effe2a358f30416076b122047528cbbf2a093af1ac2b53307b79c78c332c327df5ade0000023ca87062c214ffcaa78516f2f0111cb51b3acfcfdcaf27d8d246b765d95670b66389d450376840dd870371c3897546a7a96f00000202eebcef45f3f57e108d828db7445866ad9d1c2d39dfaa234fc6381a4c72b9b1cefc4d38b3d6e0336c736daa3a9b997fd2b7800000000dbe01f9b7a49a0323df917e55446a01227262c4dc7ac3fc0b96fadeb30305981387c84f2325011477d98cbcdf0e6feb53c0000016e4a0dbfc544c305876de82f8f97198027cc315eef346ba66aad2812a077930654dd6d104f9b953dd80bc237f7e45280529e000001b5f031d1d75fbdcde708fade7527e0a3fb7fa68f6a3dbd59a971fc0bd7f2a127e4ae19d39b9724a4aa4642290bc54f40254f000000412d0dee2c042df2b7cd200690016df112d81d83fdf844eead046a1ffecd382db11f673096ccffb81b5af13c09bec540149780000044e552773f4fce4ed057127312b184855cb2be70950ab1022a95a2380f6e7adbf06039c37459f6ae40ff36b32aca24c0094bc00000000000368d5486126a584c14a859edf549ea0a89fc50d5449fee70694247db278feacfffb9cb90d61c728cab80a216e505c5c000000000032b87a21d2115a178579c1d13d447095b65100294ac620f52906b9a7e1c714b0f71b09eaebdc3b8a8aa41b33ed6faa2e0000000000e2d72e160c17618b4d2320186ac77b738942c2e3b450603c1a88af1a5cb673c478db81cdea3f9111eaa44cf51701d707000000000100c406f76f2e633d927a3c3626e0ec3aa84eee928e2f9c9c67e734ace405a0acb1f3aeaeb2dadd16dd69a784c8050a838000000011589d81db7d0163ed7ffaba648760ddecb517ddd406ab3ebcde11c4c45d33efcc9a600b1dfe50a6d48c35ea6082e3f4c1c000000000e49432268b9a043865c466e2c27d48d3bed21a676eec441041d8555067a9aabb591574b675029039c22f7546829442dee0000001f37e6f5768a8c83daf5519549c451b81481b555f23f638c4842164af0b10d4da29ed204040c50bb5505144fc5d0915e14f700000027950af4a4c18be725feab7738f7aece0774c9d28d034419cfca665b0d8f9404ee54d0d8b746970a106218bf19c6ea7c097b8000000016ebf3cea20131adf51b033943be68c723103d31c3044350bfa21586b1e18e080a33079693ae94caa2ca737e3fc28205b9c00000494e29883af684f7e4c127e50e6ca4f3e6554465f14097d8f4497e750d0d7e8e0b6b94603e36f7a58712408684eca324fa9ce0000054c4bec707b8d97c9f2ccbea8c83c0b3293aed90337f4efab29dc6eea809e741ac51705e211b3adf2bcdf27917399d80fd2e70000000096faec7511e7b989b3a6807ff0b01df2d1ffaa630235d3431d8719030d799e52cfadf47e6cee52cf74db1bb28aadefeb6b8000001d6cc4f42aa28c638650c23e259f4998bf41c03811c375dd3e65cd1c75ffc6d11b0afd4b98f83b8df7c4d26ecf23ea8d0535c0000033c55478bf0364d792acee61c8696718d0d46a8242dcfb9194ba417e9d39c7ea68c0b5a9dc1bb95c7653bf5b828c2050fa5ae00000005898f4aec8b8241a48e6e5328955d9340fb5818fdfd6106f8a3bb817edce1b938bf406ff1b89dc9b9cb369763af5e87d6c700000c0a0f58ffd7a08ba2585dc2f1ed248b81d8c2edd10804a7cd3adc4a711385591bf638e2079b6bd223c9f8286698fbfc280a6380000b83718e40a42c1538a23028daed83a2eb65a3066f5cde4e1b457de5011e3d2fb590599a201617b9a9643226390b6067bc04b1c0000000c8851f4756ae1eb7018b1b10da5c2e971aeb2597f2bc8758bc15d4b13845bdce81bd04c24ff00b6c6cda039c9103a6fad6e00002cd8d094d0ac353e3f2db7744983874920c5acd753e940f4658dd8c86e6ccd04f9de0a23a072be137cbe9ddc05381706f814b700002d3684e48660cacf416eba308f1f070ee1afe4db701a825caa65d26f5ddf259024a6d3c43fcd7ffddb687204e6f55fe900095b800000008f0dc11f8e506f2c827dfe92a5e9ce6414a5d871d19fc8a57fa7aef242afc1fdf3138dda4fe8f77b9992af394ee757f5a9c00003ef7740b3dfe8360b71a017e38f1d16139e0a79b5bc6f6bfb5ae6c40d6f00f2a741c6dcf5bffa8bd3fc7fda66453e34460294e000040926c1280f72ae8ff6c26e172b4ce90c09dff9169de0080f29667a54c80f1229a1112111982a24c2e226fb42a369f9fa012a7000003ebd6f8bf9619871c1feb25f313057acfcaa444dc74d5ba79526e434318bbec862a0478f936849a400a643c29733044200a4b8000040d65f05b3c78889f7796a05313172c47d04681d45a845282f089eca89da67be17a78e3555d098b2dc6ff2d0d4f462da004a5c000000000001a38728192d823b61d5d424906754d11c12c497076dc258dc66849f2928c104e3638a6059c2b97e4c432dd66a342e2d000000000018d3f5ae7bf0b3495c7928dd31f9580ab9457173682c4a1619bd473711afd6645e34c2821cc6b3a53c16f553912ed51680000000008c9e725dcffd8d6b286c9f59e1942b95f338ca06de64de1db3905407969f5e8ef0698414c7c86f600134a92ce268eb8340000000002f650074f05ab86c76e8c928ae5d1574c8144b598029f93937a6237ceb5cb116f5003d2cfb12113b25c32799c6608541a00000000c5448316d904092080397e87cca92235e0ab33ac728611424bbf16aed318b0384d8ee5df3dee7f1147c045c2064c7fa60d00000000030c7b49e83b9ab3390b174d43fb5f3687b7a4d241fc9ef5d5443f0a6d1c55b07f8e9eabbca59718d4127caa12b153d6f680000019cdbbe7024cf029baa8325b43154fb949aab820f7c2994f8ff8e1ce2434abc4baacf8f2873e0aaf57d80c308469b9560a7b4000002186781f87caf80918b9d66072ceebff901c04235855db0733e8a2b22c68c0f72e71fc4cddbf393ecc27d2d673bec26604bda0000000041ce720f797d0354e449da83d575794d549a3bda252a350a44f8212a2c837a123ca768911cdf5ebdf7c247f8e658bfadcd00000308e8559b1991e0c1a708ff731f403c3fb992c5e40316420ea71659ae77358cb8ae502fca2379be868b60a635d23f9533d4e680000402d69fe29cdcef68e29bb4706cb4885cbfd19dbb57ccea9ecd4e69ce0f784f275c3f69dbb071bb075891a75dc92278c3e97340000001ee17d36da87c31cd74236712a466dc45d3cb2626f3df2888b4ef40cb832b75ae4581efdcf0109688c64a02d11fb143f5b5a0000357b7d8f8ef31d690ea8a6ba357e226872f0c4e6ae0d5f08f077483ba7f1bf922e7982f97fc3c5390b5ef4333bb967c21029ad000035a63bc82b880c71ea5e7723cfb89e58448995d5372a63d41f7408a8c83d78770dee67bca6776c904206fda069bd19046012d68000000b8b3b86537068482b0e3d66ce623c3b01705501b67b220bbb566ab9b5227e63c08b22f3bdc338e05b27666efbfc78f3eb63400019965a2e72cf24c74ff40ca7d1c8c15cf0cfc29a7d4124ce2e11a95d36255f93cefb91ee667263e170ff92b2961cadc04a0531a0001ca7b25333d37ad6c1a56df3345195ec71cffb28a963c8f798404adab2e4ecd0d77cb8994dc730b0c4f9874e37d115c6680258d00000017817740d0b27783ec161b20941ed8525928a300fafef18ae320408bef56e12fb5b8be675973da51b29c8ea8902d094fd6b6800036cfab48b20d54e1e45368391ea2d7a3132a38bc9b624ddf158377a0f50104505c49e90ba3d95a7ac6f1d687408d5bf8400a5b400043b5fa6b75a2b0b97207cd0d1e4327d120f2302f98a41705ff64ca5a283f54a2d6125d2e79765974db8b9bea23f77470d804ada0000001008d56af49ed083f13a24aa48fe6127f7c03744315ca232c52435ec7c2d5608eef2d149cf0448c13b7fe547421aceffad4d0000237b2b3799f6b81c5465f2810f36f0767829dc97873d690773e34f21f066aec5ae0613ced419df621656c234b318b717f014a6800037de0f589f1cd6fdd9ec553502f28d86d87b0e2da4744814361914439d278500b8b38473dcbd1eff787a036e6d48310eb0095340000071450776661d7b38873a7ab12596e263e84a74d5c4cafe0f2eb5767d801710ead75a4c8bf791d9f257934e2ba3f3e72ff525a00000fdec424abbcc632279c1f987b88037e5c9136d6b8c9dae95c43d01af02750ae870d075e7b36e39e3e40db16ce77c4cf00252d0000000000004af7e754ad1bc77f3e0c58d37db22cde4db647ef3f0652e17f7b932ba6646767bd232c6306d4e6af62ca395038171600000000000486983a6115980f23f2d75a974470de2cac5b49de30653ef36979973a5715e648e719a2fe32859987e7be1fa015ea8b00000000002d99cd18f952bb2dfe4bc12791212255154d67f3b0d3ef586f0c4e8d9bd40b34d21df67c3c264905e8b6df8b988ff5c1800000000003185c4a9600cc9891d9eb3e6dba944e30bcff046f6d020ed4862edcb93e0991e1b17ef9aff1df7e1e3ae503ee8c02a0c00000000485da56e792f794304f3f6c5b64a8ad70800103b7878a77fe4917c095343eff68628b81141055d3ef6f825e7578c27d30600000000071a01f0ab5d873fc8ef6b4bc4ec62528ff1168385a06762420004a59a45a835631267965b072736fa673e059e697beb7b0000000c5808b3cc53bcb6718747fe980dcbe788efab72608a19b4709c84d9a1b76be9ffb70baa0f572cb724f27ea7882b797f053d800000107c613384e0f137412130165d51886b90f5c1b32a96d8ffb00732e5d5c2aebba3c5b463f5de1048c4493cd2e663d039025ec00000000af68884939fb28a336f9c3c7d782754a47233b266bb529165602b02a07fb7e3f0527f4ff0ba6985cee5925c87dfc47d6e6000000b958c8ca3b7a4a4e73b25689981051f2088b6ef83635861e6e0bd61eaf9c4b2ee1614685c733bf5132f564dde9fd3befea73000001095dcaa588c882a374b00f3e6ad15c0eb66ef6c18c8ee6a3d2fb42244a1cbdcb7c5d98978a1fc0ae6ce9b21411ec8ecbf4b9800000019332ff530865e01f99a2bffa40b61ed3c2319fb8bd494c2ae0d98aa2197be02352a2ab87e52784c6e03a3a31f2850cfadac000033b6a6a6820ef3738ad120946c8a93c97bc620405a4ec0a2b565874e081268e03f9a29ddc05cf0cb759b5f2107d28b417814d600003c7823eb3a60578506f577ec059ab3f64607e9305cb4968abede3f163f27d434f4deee1131b0089c3ab5a4b435cc07e180096b00000008be78c2ac1e7ee9fd69c229187595cf0fd159b0c01bf8b5b57e73d051a97e8b6b0b3e5223cb285ee58d0c3a3dcc231ff5b180000c042997cbe7844d8a8bbb3efbf58a962ccea483b85a16d67dc06f15a53b0d77d9b70b051c699e3aaac82f9e15a714ac280298c000124b93fce95fc4e836aa859a3d7a70331e5ead5cc7a0fb5618013a80daa18153ad033ea121da8593af1a185c89fd893bd0012c600000011534bab6a098ec7217ed5396e66cc4f89de72aff7c34472d1bfa6baebd2fa5ef416016005b511666b067f4464f6d98feb5b00000ce3a75cff938050504653f533b2fabbb16cd19ab31fa988181bd0d01b0a11ed3b2647668587d8026d5126c9e9c7347d6bf52d80000a200845eedf2cfbfdeb6401fc99616db352ba9e2d870f57d1e36e23ab2f9537e547a51bf10078d00388cf7a7096ae51840256c0000000ba4611027add6d51dff24740bb830a691e097093f89c9870f05aa320d2ece6cf11a6b78ebf3d18d8ee2c2895ca8733fd6a60000583ea95139fad202f289155d45ebdc0b833ae9ba7f17ab3c5fddb45478f37e0c18b43d5a62796630e95194e458bd9f37afea530000343d328b20eb0daf1f415edf0b7e4370dc9d077cc0b2446d11316051764738dcde91c587b7b59b262a2e587c00499da32ff4a980000a450a531ea0cc7b9adb5a53d086c6cb44a0f588c6d3f0af9b43c2e07fbf306189e6701c8d9ebae70b57be1f72e36ed23ffa92c00007ad5b6f5b122a1e6d0c20071e9ae05e9d56761615e1d6f0205d5d3b342b0fc12b9145b3ce27a9ba0a5de890a5efd8d67ffd29600000000001889dbf43343e43a6258dec78e436b845af5b6169f28674be9fa1e1a490a134c1905bb9d734fd931dd75026ad7efeb82c0000000000dfa92ffbee05ed44c1c3bab3d6dd9ed45fefc4a59ccae3bf3c5f4e0ebf45ecce5f988cad8029b4a53c4d738ac2805416000000002a55f3e65938e26f266e1e8e25af02837ecdd9448ef0161bf07adb8a2a89fd6b8b20a78da853b5ad8d4700843314bfa60b0000000008cf2a8250e66d47995328db2eed1778a85bfb1cc239031420ab8e137ae7a85217402be03323e167e8287323cfc027d6f58000000ca46ac580eb9def08e3f5b22d802a601531b19a7a9c75d101e7e060d81f621ab70798388288eeaac2196882e6ff790e0a7ac0000011db67b8cf638ace6671f52c126deeff63d7146e0568a2e66e2c435af893e08e44330a692a293e29d5d3ee8c1305716004bd600000000e6551124c28f701aae1b00f08aae2a6afeab3dbd8b89db29c21144349388ed27e926a36d7e680f30eb8ce671139eefadcb00000018fc068f9c1809aa4fec95f0716a8c511a6385035fd517d3f3493739990bb4079b665e7bd79224b814cc4486672240e7d4e5800000199931c1452b82eadec459c7bd92a72c3876802173fbac7ed2f613bbd56719d4e399caa9c3941846b73d690151e6ff900972c00000021c01c047dcca1b6d8f065de7c736940002d5f74c2afaef6b1b7d793dfe319835824b612709d6e0d64345c97088bac3f5b56000047ce0b5f014efbb7a2b0c30199069c91a32623f81a5e2f5712effd37c20cbf0b8437f58f8bf5bcd990fea718b95835aa8029ab0000606a39dcf6a9069ab96688ae723e8be2d80323e4e5e3a901b9ee603d315df4b7754197c69499689fc8751d50041f1043e012d58000000ba7de7ba1aeba1fc4c0accf2d62bf677f5f883cf53b1ce608fac9f24f43aa69abb91261c5fc60dbff68961104864ecfeb62c0000947214b7f35fa1de5495868ce91aee422579e9783d3c99e00d373743acdc8d0e1e21523a64ce637c9e4edf8ed9bee3653f531600006d61e8393d29c0c639cccae07b3a61d12927713708066bf8cd1ae3c5d53c77da0f164e9f87ceb6d653774e26d70bd50040258b00000016f50d3e6c9d0d5dd9f938b7b87b6e31f903c7fb3af4bc2e674b8ecb2b927447586ef95e1629501a90cb4992d4ff3abfd6b58000abae6eca103a55cd6c45f45ce8a2f0095ad378510d2fceede4174f689fb58e7eaa3dd5287e8119ac40672f26e7abb5e0ffea5ac0006e4efb90d04145fa3d31246c8e2d7717152e2adc0f5e0752434314dfdb9e3c353b2d525d5894bbe535e761ff36b82923bff4ad60000000f5595ad0173f372f102f30f445a865ccce0bf9ea5f347c964d77f868400ede4dd20f9dbb121e640102bb758e90b91ffad4b0001af0f7904cc87751fea31e9e873e0e9ac49534a64617b9e0a672f32ce753c5439f0c9053cc94c3e0a576fed5e06788778bfd4a580014a68ead30f028c324aa1c5a06eb204022d03a32e26367d00ee8d134443369c8e717da723e5f83bcb316488db1686fed6bfe952c000283a2a1c89b83dec7c52e4a5bcaa3df963ffe2020607385dfe80f72e6211b51bc3608be7a2189afbdd6236e55fc0b29d9ff525600020ac6fb131f7514ea2425de4a12ca57cede3c69dba54a84d1951efd0d81612f4be3f7a6dbbe6fcc503d4937033161c065ffa52b00000000013f36181602014c6f001c88980e2a38546c2189a191acd19fed8f5c47e4acf61bef49adc05f0625c5886cdc2f835fd6f500000002ab63cb3c70b8735879b1d288b4d2acc378b343aabcacca95237b57b9b6e73147b1ea1df025332ad1db0b0531f77e780a7a800000041f430253b0065c0981369672ba77f5f27f00179512214911a8f9334870741d2dd76bde1d776dec42f0811d7b38cb6004bd400000000256856d2943c26f502035801d1a8f299e4abee20ef124090bdd6ccd06ccc44d7460aa25c8b22b86d25fcc1cd91653fadca0000000e14aa24baf9a3ae55fc00234237f7ee7ec3a60196c0da8ebf9e6725571165fd2540edabd10300bc6bc35eab3f55498fd4e50000002cd72eb24017b7ac4fd22898b09d172c47b381cb8e7cfa82ec5a43710f8db5fd2529029b5f73bec74402febb215e8d1009728000000082ed2fe106d28859870bb4065dcf511aa059c17344bfe1fa986fccd97ccaf0f175253843e6f9857e04f4a64f7ce25ff5b5400000db20721e5a6e326c6873d75c1ea50a31329fd6b6829124bcf6d60e1e39d7d7e92179db29fa10b5aac8527f5488a5e7a2029aa000017e9b4b61fa6e7ddc30fea7a0b2e491489b944ffbe74ca7485cc09b1575499f40911ad38f82d6b2e7d85c598f12ac05e6012d500000002e5eab9fb26a904a5fd42517968ec20ec3751f2e28594ab36b524337b187e0002ed283ed61cdb49ca1c1503c26e581feb6280001720825c4c53805ec34cdaa0215b6e4369c8305f1f194b94d2b6269f2f4028d2bb16dd24817c925ba423c7c4177156b437f53140000ee452c447fe4285f20cefecbb25174abbdadc19e25007263ad78c88b8f56511e3465faeaf49ddcf4cf3615a2057455ed7fa58a00000005ba607ea51935f71de883137a8111f2c3d0ba103e3531e2f6ab4a8fea427a8a90533a762bb4843d836ab4137a4380ffd6b50000a2ef4f9e8db8a1f897dbfa57aeac3645693ce0e2babbae8bc05b55ce51d0fd9675441f82231df6c6eaeb7e56ee6296881fea5a80007f46974506d8a55051910b8b6b999a1087bba96cf829cbc604e83de0b9dbdbe9eaf0089af967c81a72a0596e23f109b55ff4ad400000003d195a9c36623fa13f0576251ab614c828b26b57ece2141f9c7870a9c2c51b1b58cd1a41d2302d3acf1cd62518255ffad4a00015ab1bbed6a493ddf072b2e369a77c68daf18562b5a35adeacccbe0d2b8bc141a94ec99b5c195e77f3b0edbc00db277ea7fd4a500011b7e43be0d4030352a5a7ccf688d62991f9136377f274a97f61118fe0554aa5553b822091fc24af2d51fb4dfc709c1607fe95280001e106c16fc14bf036755c24a2e0b408f924899b2953c935a57a5d1d91ef53f9e51851ab68cd77eb2fe802a852470de4a7ff52540001914a87de070aafc0f2dd2bb45eea20180ffd030d6ba7709ca6ef2f9c5a789bd532c3affe1c318abdcec520efe3bcdaa7ffa52a00000014fb0761f7aaff074b7664b0790341b4a9fa6c86326e24fe53b2b4dc662af9ce0efd9cc84d15bd6bc96fcc943ad2afbfd4e480000011bc29d8ea69ca995bbc090913ef14add6ffee8a7e36c9603072190d0ea787d227fdd932b5b39b19988c364152b7f33fe9724000004ead5baf60c13c5b5afbf995c5cc36657d6b16f73d1d0ab9b9de263a7f2128c4b8370bef2111865433633f2bdc96130ff53520000042819ced6f0cb7bf180121e20ac08d8be63fbe87594d7328b5abddf0f6f43d5415f7ee7e2961859ffc0dcb74f631d02ffa5a90000226bd81cba548a67f7ce3d31868957cc66deda0c2abcb4b1415130b9979e81d6109815389e77aac4d67b6ba33081a856ffd4c480001d18b4a7e09590639a807ed2e4b43ded34bbe35b3711e261cf7b31196c0adad4c99c7857321aaa75fe4609032bb5cb14ffe96240001861b9145951375efa32160314a148db7388851df39afffd8e442d2e20baf14cf66bb9b2c594c3a0c2976c3e425bd73d9ff52d2000149c2aa19469f0f1381b04800caa5688055a6bb5f1acab05484c981cac87b056b9797fe86e2838be3ec6f10ce9a0c52edffa5690000606129ea09b9838982a7de8aabe6f5d5ecd6628877a9f9f0507ceed475556b8a94dd0838221bde27255993c8ee37d759ffd4a480005178603c74d5fab07d67c981b39246fe93a7afcc33cbad11de8c2313fb5197ed67b61dc0f2b1107d94c4193c13fd056dffe9524000080818d380cf75a0cae3528b8e533f272911dd8b5f4e2a295c0a693c5f1c73a0e1bd1604ad825283431ccc50be84a7477ff525200006ca080509bc7f8eb51dfb7579a185ea8c4df9510450f916d28bad96ff9c21fe734f2d25698ec15fcc65acc501aa6b1e7ffa529

def lR3_x196 : List (V × ℤ) := dec 425 181 0x6647e20ba80a6fd75e6a7566cf3b5cae61afa5ee349727a5d47f8da6129647194c2652e220800f342169b6bd9ae3100000000000003323f105d40537ebaf353ab3679dae5730d7d2f71a4b93d2ea3fc6d3094b238ca61329711040079a10b4db5ecd5188000000008256003a47cacf27f5bef6925d612b4b1a334415c102b79533ddaa90b32b1efb12d99b99a48586a29571a86177817cb7c400000000412b001d23e56793fadf7b492eb095a58d19a20ae0815bca99eed54859958f7d896ccdccd242c3514ab8d430bbc0be53e2000000002b96ee7ea8ec0dc9027c5fcf74d7133ef70a2f1791f488f201a0c0859b3956a792bb6d5ba96e60c0141a2e90fd7ea52d910000000015cb773f547606e4813e2fe7ba6b899f7b85178bc8fa447900d06042cd9cab53c95db6add4b730600a0d17487ebf5294c88000000002c05d352546851feb02860461354d57f992110b4704af9589c8ecca59d23c048c9da6cde95ec847dbec41a3cec287eb544000000001602e9a92a3428ff5814302309aa6abfcc90885a38257cac4e476652ce91e02464ed366f4af6423edf620d1e76143f52a200000002e0da2144946af1ac39246318e1f9b21fc417efb4fc5b2ca5a6d4ac3624dcc58b4e328625c80438226d6a867842c78cae3000000001706d10a24a3578d61c92318c70fcd90fe20bf7da7e2d9652d36a561b126e62c5a7194312e4021c1136b5433c2163c6551800000000000005fe19e96dc7e492fbcbe615963d7de30429bb195d0d31153681e39ea5e355c82726b780c675ba98d77846e06deb84000000000068c2d84d4ca993af2f0ffa5c5310076ce81215f980aa755506dabad69db6b9467604594c44d807fd51b8722fce8135be0000000000343e4271962b4de195bb599a7b8a460b34df4841c2f6ef19eccaa8419ddba5b8f72c122e77d192d40ab653b2b478025f00000001213f00a3d64554f42211b1560b55dbc856c710863bfa3f4d93a997b4c04fe69f0082c249889c025dd1796bc56283362d6e800000002cfe2715e0a91df95f7915eca5d9e955eace020b015c2d4f87885352a6f4c54b433814acccd5bb9d31d8330505af41e2a740000000321b0d486160d3efd7f4d40e30f11243a1592e6d6659ef39391b189ed70f6e12da62d5292f7484a007bea2dde1b36c584ba00000000005ce931da6cb58f323fba7f0975a656989f08e3fb725066c83ceb44d14612532b3e70a3a88229a6a6dda1af6d220322db00000000030d35b3d55734dd8c957315ac3cf20e97f3998ad7ac22c5ffdb36e1edb4fe41896189f6f5a4fe913094f8f8778aa5794d80000000013cc754c0bfa12a5017c7d7941c8563564052d1738528fab7c706a408f7e3a2e22bfd5378a864e05ea223e9cbeda90096c0000000004706b3b1737df2ba90f3dfcb0b3107223a199d1a696d0acab80de72b80fd5615c36dbec43e7fcbb3a336ceb96d66355b20000000006c5e010de04b97fa5894d7e42e804167d11837cc5e66ccf38bcbc7de1f943145c8884dcf0d75792eb040ea2a500408259000000010b688f0b1490534d5472d676dadb9445026097eeb479434b46528fb3ac9c6602abd9a133c375d76b98087076b99c019d6b800000000074ea756ca5b766d59eacd1f00e6679155947da5ac4b05f52e9be8812b25f927e51dec3fbb31b8ac532032e7a6c9efea5c000000043039f3f7c2daa4f96dcff55efbae67897c3fa9253eebf7143be33643fd47c80429cfa21bc8306fced3edec2093745a84ae0000000003ab0f4c54632e306bde9c442c3628f1c2452e7cb799c3fcbc23cee085b9dcec36aeac887c06fd72c189df7f87cdabfa950000000001bd743dabc8ea63dfafbebe4bf7ad5628d0662f03d33c756c5f4ad9343d302e7903e504239e51b57712d1bf064824fd2a8000000022483cee31221f8f4cc3193d0d90e6043b06f525af8f8a2d7b88e5260c89beb9463de393f3fcb0f4df6dae7de1867bfea4c000000011241e7718910fc7a6618c9e86c873021d837a92d7c7c516bdc472930644df5ca31ef1c9f9fe587a6fb6d73ef0c33dff4a6000000199668cb228e7574d10eab3c18a35711dfdb1ea5818bcf9ca1bd48603c08193399feae63c366801e802e7bd149b3fd17eae2f000000ccb346591473aba6887559e0c51ab88efed8f52c0c5e7ce50dea4301e040c99ccff5731e1b3400f40173de8a4d9fe8bf55178000000085842564f31a530f3094ea04ac0986915f97080f225bafcfcb5283431bd58ee35d5a3da8a789dfe41fcdafd5d811938b83c0000045e5ff21d7b024ce03ff24e9ba04cebd56d197f75ec530baf1fbf871bbb82bde3a269d40699bfa338e00ee103513973a1541e0000023426ddf6f67286c5a5534acff9de8c337e3f9f4cfa05fb635851af19423c0c272c9333c6805c3624ad02c0f820c706d3a60f000000016c6076848db2759d8954b5bc7206f730df789d30390da2af0f3d62c9fa169f2c87030ef0345da671190f46d6aaca1696f78000000000368d4977acdb8160b67a5609ac7951826381b5add1b7dd2a3f21a323ac88df4e79b656de85df52175f01f382a3820a7bc0000000008d1eb89df91125ef0c5d80376377d692264529e1fc619d4a3370c12c4a1a4675ad3b126855702a4bd72ebfdeba2f04bde00000000bb3097ce5621294dd912d9dd268d9d75249f47168a607879a42d34d74dab96d0b8b6254bc1b8727600b267c62c90afa9cf00000001df7a303d1a5eb0f4bf76fa564e35e6322e8b22c911075bb72377e44ea137bfba87c94be0b83132aa3ada42e31a80d7d2e78000006e62661f69f545541362b7f3a0fdcb39339c21623dd03f8a34a71186a0ecb7749fa1145749075475e3e37ecf4f4e140f0b6bc0000338eca0ff2303e1d28024a6f9e48c08f0a7d15aaccd38e40581b24cd5ad3a73a90b41faee33c5f3b4d0bbdaa5121c167c3535e00001ba3ff57e98bd65c308ea27f15988aa8cc0daddbfb27b19a416f33e8720bd045528a02841b365ed3339f6bbd9e4ea2a92fa5af0000001090199e486aa0d014efc2e916782d56f9cf3d0d2482aefb73184907e8443b74b9b65def3e79c46e9a3f3ee6b48db3aa16c780000013b529a110a7d612ec2026428269c9a72f7b5c86930caa96d82f0791857727b8b77d66b382bbc16dbf5f1c94827d92c00a63c00000097b8bcad32fff64a70999a76dbcc930c3fab5bda2e17f00c4209448c1bf5aae94c04f4448b296fecaaf4f0e47d78b9204b1e000000004deb4af84341362db1d4c6d197c9ff2439d4c63073b541aa256c5559ca8bf0a9ceae1d784fc53f9e76bd73f88c7eb82d6f000000506e22ee656bbc2317bbd02dd6b189414e2d6171ed51a8ff2403e85c195433fdd05dc7b0806d3163595ec68d98ed343014b78000001fb6828e3b9c7c3742e834f704008089be8316529d90da6d91a5cf42bb44502b4ae54ccc84de8b72a51cf77b18729185095bc000000002760895f07324b24e22058b21f47cc356c5308e3ba679e5964df17d1827ef14d92ee368efa25054e6d9f347db703c05a9e00001909bbed60b3c70934851224fb4a3863f55520a4c4ddba810ca8db894f1ced3c916f5af6caa384880a6f4681b0c3d9962fa94f00000c847930fa167a5e9ffd85b365b7fc29922bec1704dc71394ad6f66c0699e73421515047ed1f961a09e4aa245053734697d2a78000000c0943b175162722007e1d7e37902252111c46b60d17f234fab28ece0402a957a31fc2be950f795010d1b823e7af16200a4bc000000604a1d8ba8b1391003f0ebf1bc81129088e235b068bf91a7d594767020154abd18fe15f4a87bca80868dc11f3d78b1004a5e00000000a126bfe4f1e7bdbd623964e0841571cba79a8ac21d44a704b5fc7f130bd2edf15144e811a512ebb6891847cc86d0952e2e0000000050935ff278f3dedeb11cb270420ab8e5d3cd45610ea253825afe3f8985e976f8a8a27408d28975db448c23e643684a951700004df6ff6a597edb6fa8303cc893ad0d81193ecb6673f89296dfa3e34a726b48183831768e48ec8d0e05785873dbed1cb6df6a838000272e506909450b7ff8d2da550fcc4ff5ef585747a1f77ede4d3eb581a5e0fc5f68b6d002f7f2c6a0700dcbde18f3a23e9574c1c000000003d889537e7f6d99337c66af053bab7a23258ebef82c4cf31b3acd72168371c48e18a6494a137ba32a5402833c20c0dadee000000000355ec94bf04914438dcb53e8074f2a5da2e71a466356467666e523fe5394fceee9e8990045741bb38da6b67c3f50814f70000006632510feaebda738ebd8b73014c80fd7ca1ea5bb3e8f0a6b14c98f2c26596d3d3ef8f1259837bb784a029cecf1c03f4097b80002a3f528f1fc4e1470f241018a8fe26098b664e3f6627d4d56ff3a32acb2154cb32a71ccf67d46a7160ee725ce4296d4590a5b9c000155ba9500ae5f88c4a91e0cee1cb1a46152e06c7c7328e8a7e0f3abd2a2c2f7013e3366a85b5ac826ba6348bda3568b6ef529ce0000011630706cd098b499789702c0e21e3b4796e5b6e3890aaf0ba424e13386c75589ac1c7175dbf6a4a44782a451ca9e6e7212e700000000606bb743bb0a9b9c74f3640b199c9d9d5121bb0ef4f777528eb777b93b2fb9ade3f227dcaa544d46bad4f77557fc2c0b6b80000028abc9a4830820d9ce7b8fb3683114dacc01b4ce615a126b8b7e856ae0fd3f5cd5ebb2364e2cbe81cf34fca8a976bca33535c000000732ed4c5594ebec9054b74868ff49fc0a92311dda3fb1c2a38a843b69aedc256fc8ac49f034f9668a7670b6abb60581825ae0000a8fc206565e7c40fd916f350974cea88e97fc9be48735ffdca7075cac673aa41178024b5eae071dc7fbde434602075fcafd6c700000156d27d79693d0232bb82e1dff51c59bcc409e0381160d88ecd0dc463df878c9e5e3c0e3db7ac924ca27d992e231ae30bea63800029952f3690b004fcf7cdf9d7dbc0f2383c2ba93975052516de0bdf19c7395c8ab05741660bb1e9658caca5b2304e9c49a804b1c0000100eb9be4d56c56fa60e9464dde9037f47a57a8fed7d69e5c549a264ebad394466790ac9fe42d224295f7d6fc125c48064296e0000082b0d0bfe116b6ddbaf5d984bf823156590bad00e1ef81b0c10977ea9fe3d0dd729ad32ee32f2bb0e3efb23195ac8e5e812b7000000001d6d3f0e115c48c50b35124fa9410303692ca3d209522fce44c83b14f3a04eb749b6f249e84b4bd561cf1e90a4bd7feb5380000005d95e45b96359c11f04ef5f04655c9666d53a68679a99447bf09d462e6d4b3798ca527e1193684dc703c57c2ebc511ff529c000000174e2fc706d0a937aaec2926eaca9fc64b8b9ff4232d2d78e68ece81f30bb26aafad675a9fe4c0385a8a3ae99175be3fa54e00000174ff9978d73bbd59563f189254b06c80c206db875859176f945e0fdaf45e3fe03371b41f4292b5099418e88af86555001497000000ba7fccbc6b9ddeacab1f8c492a58364061036dc3ac2c8bb7ca2f07ed7a2f1ff019b8da0fa1495a84ca0c74457c32aa80094b80000032e4db218fde15818677f1bdecbda54285c5ca9808dc2d3b1e97bc1f8fa6883d66b828cf74e4886d1c284eb9a1de1f5525c5a0000019726d90c7ef0ac0c33bf8def65ed2a142e2e54c046e169d8f4bde0fc7d3441eb35c1467ba7244368e14275cd0ef0faa92a2d00000000006dbe76b63fed54e00070ec420e7a2b8a92d8bc89b88fde5b94dae478904750678992b7959788359ef998f39f81ad170680000046f0f0068dd98fdc787ce7434dbd54f520bc8066eb6faeacf31aec7be7dafe690c769e46205d74c6ba0724e26b70831f2a834000000f6c4bc934d60adfa78cc2f53c95dcc9e9223de4a7455b036f029246af8c86a11a4f1111bc9e9db9855035920875692284c1a00000000027b7056aee5c67ed8e8140f16cb32c6a2c6bf42e1fb83cebadc2bc3e98c11c4e40c9fb56dae3dc01811f88b09680baded000000cc7d66c5dca2563417937fd2288d794ba0e47f9e36aacb1bafb7e54b14b6b0e29b18ecf4c7ae954fe467102457f607d494f6800000001a8f0cf493f10c072ddddb64d729c000865ab4ee746ca0e461fcbfb04e96f4b6b8b7474a16a60f4dd8af23ea20fbf5e97b40002a3b9bbb54fb51cc61575c1e3426504a38d1c4cf23b7eb24958d7bebac5b33ea26cb14612fc04c02df468726109452ac38e5b9a00015015f68016159e075054f030d752109df4e0c53353851a7272f386e40850d89a627a294139a66194678c4029b7a1ffc68e29cd00000016af0e0ceaa4fa94136b0825acf3f4d1dbd32c98e0cb12f42f8b79ffa083a17c72bee3c7fd7cf258515c4de552d0d44fd2e680405cdfb05c27c13d7e58e389077e9d247193dcfddc9583d9de11bde5bb4c6f36c36afb982f7af814ccf72103af2334b81ea96b6b400000308a427a6140e6cd11675a5aa94ab9fb0476b0335d2e36f84f3b5d9cd5aeec4954cf146b805b60dd128b4c9dd9a5e5250535a0102c52ee7688ae55e16ac2db4054312442ad37368d73042188be6fc18cbffd4cc3639fe5c345ac92ad920b50df9d2bc74023425ad00009e60541d4ae3896e7c8a2f55d6981912f13edf9398bd2b9f6bf0ed8b4f3f62d622f9c8983411a6f3fe51630ba1d26f922414c68000054fbdf7c70b89870792bb9fc27ece57e078776e685ac3b11739d9b6df6fbe25bf3d18f125c945738318c7a7619471c83fe9634020587870c4d45873adc77afe1f5faee69e0d76decc91d31cae9b47f7f658f4aee6139bf92a888cfceb19c2390db1500d98fe85ada00001d1e35d0463508eeaace6f8814694805d340d0187ab9afc5337e414d3c43925ad5a6cbcfe0712d2513e9182e6c7a916f80296d0081533b92d57bc48e14db1a892167a9352fe4c19bc09f77eec0225949efdb468bb5e9d1f5cc8facd748db9fdf466c3ce6b2afd2b6800000003c2522a0a3205e9c65ff6e62d2c4194500b5dcfeb11bbc22077db1e1793319e7dab01cca2319b080239dd1e0c8f9d1eb53400010fc7b5bff1a85d5c1031f44dae7c6a03193411f7ea7638d95c06eb46ecaf1e691c3def98bc547799522ae529a9951f41b0529a00008825731cc2e3f0d460fac5c75066d982bd47cd2e2db7c881e5666d9d10ffba65467534140c1cd3b2d86422847a6ccc54e0254d00002a4a06d83b140524ef613c614ec0e98967ff0852d201b74994d033d33f662941984bd635354f2923295607274f48dff240149680001525036c1d8a029277b09e30a76074c4b3ff84296900dba4ca6819e99fb314a0cc25eb1a9aa7949194ab0393a7a46ff920094b4000000000000955da4918eddf67093a523726cde39c631f3edb09d9f308e6ed05a43aff322476e7b0bf6a97b83d095ee5c976f5c580000000000004aaed248c76efb3849d291b9366f1ce318f9f6d84ecf984737682d21d7f99123b73d85fb54bdc1e84af72e4bb7aa2c00000236d7a10f056af53a55e43c0303923362dbfe411592b89420654017309e74d065e61d990d8304787b3b1befbd2986b590170600004f09db7a4f14f24aee37f60c015d418bbb40d967f70e7b5b0072e7893c68e7886a4ea01e96e9c533c4dcff4ae0c170206f0a83000026f737d7307d5b24c5ab9c01bfa22d825fc083d53c9e8798563a64e7ffbb8153f5d2a382f4020d54340006dc44490ebd7584c1800000001e86bd85b66eac35b7d7eb36cd018d0b48466f241f31b9fe279b8000b0227dfa47825f74094e031884689039accd227a9ec00000000039ce8e4dcc613cdd8ca8cd1db153a1d67c03b717026ae0c43d54eec213983c796c6883a66fd1626e9b04a5f47502812f60000000045d8b6ff325fb0b3c45ed984724afc7457fcf1f6303ee48e6383e0f4f9b5c495885427b640040a7f8173f4e6dc0abe0b73000000004f31d83a8821f7df386941f80ea43353f781068c3a896ac20ea55aa0738de3c91e9a8d51e6fe9a12a5a62b9001feabf5398000000015d7a3a7d519dc71362b0219ef646d21c3ace07e86ebc06f01c8641a1285278b8556cbd84f010be9afc207249c587bfa5cc0080b8e38f29e39cda4721e928c5fd02b984d44a037f628677267d03b595f81fc9b92f3c82f080c20c217685fe24fefed178a9d6d600004f57613250d1e60925a08c74f072c406de1d51e810045f0b3c6d7f61e1673da372cb50b0140d34fad1bce15238c18d84d80a6b002055def11d06440e6bfbc6789ddf9f18f4a621e79db7026d1102724c0a95b6117d171a586932682256a9dfe36d5ec901bf5b84b580001521c6a979a3e771e4bdc52388e9fad11e9f6a91c65d6cbfc1a90929955641602a1f125e0e8abfb44001a0c82bb2ef585b42d8c620ce356bb81286548382812b68474b88bd0d3e4ffb733d73321745e42521066d39d8eb10dc71677edf36c0e01cc15f7e1e3ffd4c6314722a5ecb34751ab062333b0c24c074cd464bc6cdaed6545e8fd5fd92dc130dd4509c0fcc760d9536eb1a188ccfb6fbce105e9630020590a1345e3ead5ed399d3dafc791686821539ff6d2240b9563104c3bec82fb030298524fa1b36f51d41a131f39a3ab01e005ad80000e2d33de3645822baab9ae168d2bba7c20e0f1ae5e4696ff19a2e8e958afcbb5268ba6509bcfa89f1446e3b06f811d17878296c00006f7052b4c79e141ae8fa8a7d48b8a0f6364794f1171f64b80678eeec003fe30b909458ed1ea5df30b379a35c54ef5a625012b6000000005d70b6527a09d13dbd4f3fd54912fea139245236f2a3286b3608759ce310b4f1dd14c80ca5f18c8c7d4f5203cb9d67eb5318c4038628820c384bc60ba045bb522c71006baecffc020b3bd812a189ac52a1415668647f120e434d5faa7fc64128d1cc8cef05298c6201c72a9782dbff8c013b34aa9124018b7d010e452b3851b7014ce01e42ca30bf3688b7ae03f24359abca7439ae3ef214390254c00009e1be1cb62068a04cc9ff17aecd2dcd0fc4a2b10aef519e8b2f318bf180ec52ac401b294cbd74bfa91f926383874fca270149600004f0df0e5b1034502664ff8bd76696e687e251588577a8cf459798c5f8c0762956200d94a65eba5fd48fc931c1c3a7e5138094b00000000000725bb1ff7161f0ae310a6f239b5a243bbe3ec1fb38ade12d0cd7851bd2b6263eb0963528d9c290ebb2ca7ee3f1c05c1600000000002a14eb3f0ee02751b129fbadd71488affc1c591e8fe6ae4ed61e5c8d64e24bd60364303153595ccedf27c7f1ada02a0b0000000000078c76e054e86882b3ad9df1fb4c44b6f18183ef86382123d826b300423c63a4aa7375318cc3f5d37d1ebbc0259fd30580000000cdea58d55452c67fb72788b74eec5ceb5cdd58ab0eccf9b6563a88a8abe8248cf26269fad2773786af99f4e2c6c025eb7ac0006bf15f3db8c5a27e90fb05735126f4e978edc0e9b2d53ab8b0127141d3810776aed6482e55c01e1b5ae601a420e72bef89053d6000363f9bb2baaba75100a652596dd165202abdfb2b28a3785a028cb1d2da6bd77c7048c0475f71bcf59219eb4c4ed15f1768025eb00000002aa9e758ecc85e9b2dc192a8a9453648d5e054a38f93e416601ca0f33a2c9335f6a6be2f290e8e55207942e2d2482d7d6e5800001197e65bc4fe75ac6d946664094d6a04c1ffe113366087fb4b6e9370ed0f6b3028b7e0c22532d7950d51b33f1f97a48740a72c00000007817a32b1b9cc0c5d78759b3892bb3afb6ced6e13c804cb83caed14cb719be0524d0cbf5151c6247f8ec7042c2737bf4b96000001f3ea8fb6f9243d59c817766df35f0a0a4ec376d109b495f9f230c7a61bd5f32691478f85a43729e661e7ada9d7a6158fa9ab0000012e43a3cbe7a6917af342b5e3777d4adb10b9ee39f9d310eee9f609608c07788212daf2f8a4a06c5d9cad2012cd28964012d580000000aea006a2f720ccd9e117be24df0d7fe9481d8fde683f4811f8f4bb36e23c82c2d169e6a7161f379a0616068e6a14080b62d8a36493efa0815f6dd0f5cabf6045a4984309edb28ba8c383d31bc20d2b5dc930eba4d06fda1821de000de3effea0e9c3aaacf5316c51b28a72940d73b2fa490b940ff777bcb0b4de760de605ba08b9e00335ead7570571e5d39e34562fe2d25bb7b4caab6b667afa58b000000004e115a406c177b59024deb8622562f989826b5e6508bf22e84a91d9329674e4f125d389f67368f429ed8aa976b9c9fd6b580411b2996a6ce84b0a7c6879421dae4332bf6b0e6330acded80e6650e858521857d2b11e7f8703dafee5c92f5075e3f0dee560a5ac0208e36307e7e3525cf031134fd203d2bff32a0074b71707b4798d7da3780eb8458b1127aa5331b3917a943ae5c452a33bd9a04ad600000000d23abfa9d07317e06ab85724e2e2476a1570961e2c92c76c54481ef5f4c167be44f322b85accb4ebf8c98f4c4dc11fad4b631268d30ea975c7bf65130aa3e87894f655687767ee2e21c9c96aec0a84d05b69c68f704a2dd5741d1724d5b59613fcbc99bc14a5b189346ed87b5d85462949d2bf55a660bced898ffa42e8b76640318fcbd74b37acdeea3d140ab26874bfdd59b36936195416a00952c0003a40f3473e16c48545ba99bbaf72919a60d756acbc776ca15e29b236d136895b54d847f51e7d4d3ec185da8560e910bf10052560001d2079a39f0b6242a2dd4cddd7b948cd306bab565e3bb650af14d91b689b44adaa6c23fa8f3ea69f60c2ed42b074885f880252b00000235cc0e62dc1ad172d6ae5f83da62ffd889a9ca94b3f5234b54a06fac4eb663077ec01e8b9f669535ad8d3c62f9f0536fd7050000011ae607316e0d68b96b572fc1ed317fec44d4e54a59fa91a5aa5037d6275b3183bf600f45cfb34a9ad6c69e317cf829b7ea828000000000014fa00ea285ae5fa9eafd28814e1b456e10ecf91f156708373bc0e9b22f9e9583208ce6cbecb15832c8550c6477f5bd40000046ba3a15ebf42929842829189a60ac2097149f2f406e6d3de2fe220bcae84a10a9cf924de4b7657163c307992c9b7202029ea0000000005c78b03c101f0041190eced4466649c10e7290362c2f95f717da10c32b63c4a128065b9efc60835ebcb87bf1cce8012f50000000001138bdff89d949e9e037457ca5becd341126ba8b5dcd34f25dced8183fd70b91de31ece6094dd48f0f79b9f1fd1740b72800000dc9ace39ea933b21b754d5b7a77fedf2be4b3e23c2471f5276eab9eb302cad98aa2b5c917a4658c8d5e4f3062c457805f5394000002790ebc9e017fcb29c7ef477f328c8875e624a3002c1c71d7146a32ed67dd5d42f0e634926fd65d8a7ee09fa3facc92ffa5ca000000002f33ca2621cc7a221b9a542e26f5cd82be25426dedf1927ae11789a810abada1474c0192c1eed418517dadb107713c16d50000004698a2f5a713fa4a8361b26cba10d8a52e5227ce29defccf754717a04d51dd2689bc34f93c0190d772421674f75305620a6a80000069dd8c33b0b8ca18ec40f27f1cc1834352ee95a2d3dede5f370b52fa95f8d10ec65823d7db7d5a54ac84c76f92480fdbf4b540000000000689a4a765af680b6b5e638c519c61042fc15dadcf94fbc1244c16a87634dba2334cd82ec33abf468d5ab6484acafad8a000000be4aa1baf67a4f54ceb61fa76256c0e57b611052a0d43f3fa24ef3610ecf29ebe1f3bc1503e0d0b26f3e6b8807e9554bd4c5000000cfc69bb4ec2bd318ba2ff0f99a8f74ffd17ab34d3771e152d2885e824de48231e7891695244d08d347d512cb5eee06b009628000008d7ea5c097229bdcfd781df00e6bf80eca5676f549a2ae0ef1977811792ab3ac7034801ed03464588652ce429f80502bf5ad400012c2bbb94c0a08b54d008ba17cf2fd812a28be196ae84888e6efbf17199f3db6fb97460cfed2cdf5085628eba684e4de2f8296a0000963d89b52791ce0d9385ae3475ca8ba7f06bac8960dbb19c2736f63937b4ffeab2cee1d4e718efa1ed74285dc938667b8012b5000000000c55d6cc2fc8b9b2f918530ac98b02b3d0374393effd2e720113ed42b6cb31f6e09ef4e24a55d308af15dfcc7c0ebe0b5280004b9c232acc3a28730345bb560d91e81dd42a49d4d9dc3ed4aba9b18558a96e6f9b56e346d8cf616f8eb226c6ea6eecc5000529400025ce1195661d143981a2ddab06c8f40eea1524ea6cee1f6a55d4d8c2ac54b737cdab71a36c67b0b7c759136375377662800254a00009ab7535384c1b979b9fc2946ab0a301889c07a8bda05a25de5fc7615e74423e5869631c241c579de8ed3f08e4f742c8fc0149500004d5ba9a9c260dcbcdcfe14a35585180c44e03d45ed02d12ef2fe3b0af3a211f2c34b18e120e2bcef4769f84727ba1647e0094a80006c4c0ec0ec212216fb1760483cccf2f872597fc67671ebc16b32b55ffb10e8f46f42c5d8b982a28f4638088ef1d6fff86ff53d2000362607607610910b7d8bb0241e66797c392cbfe33b38f5e0b5995aaffd88747a37a162ec5cc15147a31c044778eb7ffc37fa5e900000000141fdc3af56b35123e31b9a498550fd7ff96afd8a247da43571e9e39d25076b1cee009f5b26d14a54cf2bf007826bfd4e4800000000a0fee1d7ab59a891f18dcd24c2a87ebffcb57ec5123ed21ab8f4f1ce9283b58e77004fad9368a52a6795f803c135fe972400000068d65a85d295e580a93757c67b5eea7935ce3b496f0225fe8d014ad7b1cb1eaa73beee62768212679b34fd10a520e1805352000000346b2d42e94af2c0549babe33daf753c9ae71da4b78112ff4680a56bd8e58f5539df77313b410933cd9a7e88529070c025a9000001758fb2a6e97a90aa28ae9b3c7a5f9af57fa23dedd1f1e9e43c99040f2f9639fc923db50fe6d52a5e4ab5d8b1c71e0cf014c4800000bac7d95374bd485514574d9e3d2fcd7abfd11ef6e8f8f4f21e4c820797cb1cfe491eda87f36a952f255aec58e38f0678096240000a03397d28f242ee4c66be1d981a3aed26404f0f0908659d589f5661de90aaefcf32287016484e2d69bce84439ab4aec88052d200005019cbe9479217726335f0ecc0d1d7693202787848432ceac4fab30ef485577e79914380b242716b4de74221cd5a5764402569000163cdd2dc01fb91154f483a3f4f2f626a5f6ea85f7f3c8a47d5b81e658dead9b06d018e3df88248f8bb694751ce1b76bcbfd4a48000b1e6e96e00fdc88aa7a41d1fa797b1352fb7542fbf9e4523eadc0f32c6f56cd83680c71efc41247c5db4a3a8e70dbb5e5fe952400009b7814d0ae005dbe8ef087afe656ec06db1ac018ee8e26e52da067f054f5885ae2bd62fe37c96f9cf0d8b530a1a37273c0525200004dbc0a6857002edf477843d7f32b76036d8d600c7747137296d033f82a7ac42d715eb17f1be4b7ce786c5a9850d1b939e02529

set_option maxRecDepth 100000 in
theorem identZ_x196 : single 0 cD_x196 * toL (lH 196 120 109) * toL lh_x196 ^ 2 =
      (toL (lG 196) * toL lh_x196 * th px (toL lR1_x196) - toL lR1_x196 * th px (toL (lG 196) * toL lh_x196)) +
      (toL (lG 196) * toL lh_x196 * th py (toL lR2_x196) - toL lR2_x196 * th py (toL (lG 196) * toL lh_x196)) +
      (toL (lG 196) * toL lh_x196 * th pz (toL lR3_x196) - toL lR3_x196 * th pz (toL (lG 196) * toL lh_x196)) :=
  ident_of_kron cD_x196 (lH 196 120 109) lh_x196 (lG 196) lR1_x196 lR2_x196 lR3_x196 (-1,-1,-1) (7,7,1) 25 25
    (2 ^ 450) (by norm_num) 651 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem ctdiv_x196 (p s m : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ cD_x196.natAbs * (-5488 : ℤ).natAbs)
    (hdvd : p ^ s ∣ m + 2) : (p : ℤ) ^ s ∣ ct (toL (lG 196) ^ m * toL (lH 196 120 109) : L ℤ) :=
  ctdiv_of (lG 196) (lH 196 120 109) cD_x196 (-5488) (6,0,0) (1,-1,0) 1 7 lh_x196 lr_x196 lR1_x196 lR2_x196 lR3_x196
    identZ_x196 rfl (by norm_num [wtf]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) p s m hp hpc hdvd

end A202750

-- ===== CartierResidue =====
/-! The finite Laurent action on coefficient functions. No convergence or
cohomology is needed for logarithmic differentiation and constant terms. -/
namespace A329105.CartierResidue

open scoped BigOperators
open AddMonoidAlgebra

variable {G : Type*} [AddCommGroup G]

abbrev Laurent (G : Type*) := AddMonoidAlgebra ℤ G

noncomputable def act (f : Laurent G) (v : G → ℤ) (e : G) : ℤ :=
  f.coeff.sum fun a c => c * v (e - a)

@[simp] lemma act_single (a : G) (c : ℤ) (v : G → ℤ) (e : G) :
    act (single a c : Laurent G) v e = c * v (e - a) := by
  simp [act, Finsupp.sum_single_index]

@[simp] lemma act_add (f g : Laurent G) (v : G → ℤ) (e : G) :
    act (f + g) v e = act f v e + act g v e := by
  classical
  simp only [act, coeff_add]
  exact Finsupp.sum_add_index (fun _ _ => zero_mul _) (fun _ _ _ _ => add_mul _ _ _)

@[simp] lemma act_add_right (f : Laurent G) (v w : G → ℤ) (e : G) :
    act f (v + w) e = act f v e + act f w e := by
  simp only [act, Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp] lemma act_one (v : G → ℤ) (e : G) : act (1 : Laurent G) v e = v e := by
  change act (single 0 1 : Laurent G) v e = _
  simp

lemma induction_single_add {R : Type*} [Semiring R] {P : AddMonoidAlgebra R G → Prop} (f : AddMonoidAlgebra R G)
    (hs : ∀ a c, P (single a c))
    (ha : ∀ a b, P a → P b → P (a+b)) : P f := by
  have h : ∀ fc : G →₀ R, P (ofCoeff fc) := by
    intro fc
    induction fc using Finsupp.induction_linear with
    | zero => simpa using hs 0 0
    | add f g hf hg => exact ha (ofCoeff f) (ofCoeff g) hf hg
    | single a c => exact hs a c
  exact h f.coeff

lemma act_mul (f g : Laurent G) (v : G → ℤ) (e : G) :
    act (f*g) v e = act f (act g v) e := by
  induction f using induction_single_add with
  | hs a c =>
    induction g using induction_single_add with
    | hs b d => simp [single_mul_single, mul_assoc, sub_sub]
    | ha f g hf hg => simp [mul_add, hf, hg, mul_add]
  | ha f g hf hg => simp [add_mul, hf, hg]

lemma act_coeff (f g : Laurent G) (e : G) : act f g.coeff e = (f*g).coeff e := by
  rw [coeff_mul_apply_left]
  simp only [act, sub_eq_add_neg, add_comm e]

@[simp] lemma act_zsmul_left (f : Laurent G) (k : ℤ) (v : G → ℤ) (e : G) :
    act (k • f) v e = k * act f v e := by
  induction f using induction_single_add with
  | hs a c => simp [smul_single, mul_assoc]
  | ha f g hf hg => simp only [smul_add, act_add, hf, hg, mul_add]

lemma coeff_int_mul (f : Laurent G) (z : ℤ) (a : G) :
    ((z : Laurent G)*f).coeff a = z*f.coeff a := by
  have hz : (z : Laurent G) = z • (1 : Laurent G) := by simp [zsmul_eq_mul]
  rw [hz, ← act_coeff, act_zsmul_left, act_one]

@[simp] lemma act_int_mul (f : Laurent G) (k : ℤ) (v : G → ℤ) (e : G) :
    act f (fun a => k * v a) e = k * act f v e := by
  simp only [act, Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

noncomputable def logPolyOver {R : Type*} [CommRing R] (w : G →+ ℤ) (f : AddMonoidAlgebra R G) : AddMonoidAlgebra R G :=
  ofCoeff (Finsupp.onFinset f.coeff.support (fun a => (w a : R) * f.coeff a) (by
    intro a ha
    exact Finsupp.mem_support_iff.mpr (fun h => ha (by rw [h, mul_zero]))))

@[simp] lemma logPolyOver_coeff {R : Type*} [CommRing R] (w : G →+ ℤ) (f : AddMonoidAlgebra R G) (a : G) :
    (logPolyOver w f).coeff a = (w a : R) * f.coeff a := rfl

lemma logPolyOver_add {R : Type*} [CommRing R] (w : G →+ ℤ) (f g : AddMonoidAlgebra R G) :
    logPolyOver w (f+g) = logPolyOver w f + logPolyOver w g := by
  ext e
  simp [mul_add]

lemma logPolyOver_single {R : Type*} [CommRing R] (w : G →+ ℤ) (a : G) (c : R) :
    logPolyOver w (single a c) = single a ((w a:R)*c) := by
  classical
  ext e
  by_cases h : a=e
  · subst e; simp
  · simp [coeff_single, h]

lemma logPolyOver_mul {R : Type*} [CommRing R] (w : G →+ ℤ) (f g : AddMonoidAlgebra R G) :
    logPolyOver w (f*g) = logPolyOver w f*g + f*logPolyOver w g := by
  induction f using induction_single_add with
  | hs a c =>
    induction g using induction_single_add with
    | hs b d => simp only [single_mul_single, logPolyOver_single, map_add, Int.cast_add, ← single_add]; congr 1; ring
    | ha f g hf hg => simp only [mul_add, logPolyOver_add, hf, hg]; abel
  | ha f g hf hg => simp only [add_mul, logPolyOver_add, hf, hg]; abel

noncomputable abbrev logPoly (w : G →+ ℤ) (f : Laurent G) : Laurent G := logPolyOver w f

@[simp] lemma logPoly_coeff (w : G →+ ℤ) (f : Laurent G) (a : G) :
    (logPoly w f).coeff a = w a * f.coeff a := by
  simpa only [Int.cast_id] using logPolyOver_coeff w f a

lemma logPoly_add (w : G →+ ℤ) (f g : Laurent G) :
    logPoly w (f+g) = logPoly w f + logPoly w g := logPolyOver_add w f g

lemma logPoly_single (w : G →+ ℤ) (a : G) (c : ℤ) :
    logPoly w (single a c) = single a (w a*c) := by
  simpa only [Int.cast_id] using logPolyOver_single w a c

lemma logPoly_mul (w : G →+ ℤ) (f g : Laurent G) :
    logPoly w (f*g) = logPoly w f*g + f*logPoly w g := logPolyOver_mul w f g

lemma logPoly_pow_succ (w : G →+ ℤ) (f : Laurent G) (n : ℕ) :
    logPoly w (f^(n+1)) = (n+1 : ℤ) • (f^n * logPoly w f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ f (n+1), logPoly_mul, ih, smul_mul_assoc, Nat.cast_succ, add_smul, one_smul]
    have h : f^n * logPoly w f * f = f^(n+1) * logPoly w f := by
      rw [mul_assoc, mul_comm (logPoly w f) f, ← mul_assoc, ← pow_succ]
    rw [h, add_smul, add_smul, one_smul]

lemma act_log_zero (w : G →+ ℤ) (f : Laurent G) (v : G → ℤ) :
    act f (fun a => w a*v a) 0 = -act (logPoly w f) v 0 := by
  classical
  induction f using induction_single_add with
  | hs a c => simp [logPoly_single]; ring
  | ha f g hf hg => simp only [act_add, logPoly_add, hf, hg]; ring

lemma dvd_act_log (w : G →+ ℤ) (f : Laurent G) (v : G → ℤ) (n : ℕ) :
    (n+1 : ℤ) ∣ act (f^(n+1)) (fun a => w a*v a) 0 := by
  rw [act_log_zero, logPoly_pow_succ]
  refine ⟨-act (f^n * logPoly w f) v 0, ?_⟩
  rw [act_zsmul_left, mul_neg]

@[simp] lemma act_sub_right (f : Laurent G) (v w : G → ℤ) (e : G) :
    act f (v - w) e = act f v e - act f w e := by
  simp only [act, Finsupp.sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dvd_act_of_pointwise (f : Laurent G) (v : G → ℤ) (e : G) (m : ℤ)
    (h : ∀ a, m ∣ v a) : m ∣ act f v e := by
  exact Finset.dvd_sum fun a _ => dvd_mul_of_dvd_right (h (e-a)) _

abbrev XYZ := ℤ × ℤ × ℤ

def xExp : XYZ →+ ℤ where
  toFun := Prod.fst
  map_zero' := rfl
  map_add' _ _ := rfl

def yExp : XYZ →+ ℤ where
  toFun e := e.2.1
  map_zero' := rfl
  map_add' _ _ := rfl

def zExp : XYZ →+ ℤ where
  toFun e := e.2.2
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Coefficients selected by the r-fold Cartier operator, reduced modulo a fixed
power of p. Lifts of these finitely used coefficients to integers need not be
compatible across different moduli. -/
def CartierCondition (p r : ℕ) (W : XYZ → ℤ) : Prop :=
  ∀ s ≤ r, ∀ e : XYZ, (p : ℤ)^s ∣ e.1 → (p : ℤ)^s ∣ e.2.1 →
    (p : ℤ)^s ∣ e.2.2 → (p : ℤ)^s ∣ W e

lemma cartier_decompose (p r : ℕ) (hp : p.Prime) (W : XYZ → ℤ)
    (hw : CartierCondition p r W) :
    ∃ Vx Vy Vz R : XYZ → ℤ,
      ∀ e, W e = e.1*Vx e + e.2.1*Vy e + e.2.2*Vz e + (p : ℤ)^r*R e := by
  have hv : ∀ e : XYZ, ∃ vx vy vz R : ℤ,
      W e = e.1*vx + e.2.1*vy + e.2.2*vz + (p : ℤ)^r*R := by
    intro e
    let m : ℤ := (p : ℤ)^r
    let g₁ := Int.gcd e.2.2 m
    let g₂ := Int.gcd e.2.1 (g₁ : ℤ)
    let g := Int.gcd e.1 (g₂ : ℤ)
    have hg₁z : (g₁ : ℤ) ∣ e.2.2 := Int.gcd_dvd_left _ _
    have hg₁m : (g₁ : ℤ) ∣ m := Int.gcd_dvd_right _ _
    have hg₂y : (g₂ : ℤ) ∣ e.2.1 := Int.gcd_dvd_left _ _
    have hg₂₁ : (g₂ : ℤ) ∣ (g₁ : ℤ) := Int.gcd_dvd_right _ _
    have hgx : (g : ℤ) ∣ e.1 := Int.gcd_dvd_left _ _
    have hg₂ : (g : ℤ) ∣ (g₂ : ℤ) := Int.gcd_dvd_right _ _
    have hgm : g ∣ p^r := by
      have hd : (g : ℤ) ∣ (p : ℤ)^r := hg₂.trans (hg₂₁.trans hg₁m)
      exact_mod_cast hd
    obtain ⟨s, hs, he⟩ := (Nat.dvd_prime_pow hp).1 hgm
    have hg' : (g : ℤ) = (p : ℤ)^s := by exact_mod_cast he
    have hf : (g : ℤ) ∣ W e := by
      rw [hg'] at hgx hg₂ ⊢
      exact hw s hs e hgx (hg₂.trans hg₂y) (hg₂.trans (hg₂₁.trans hg₁z))
    obtain ⟨k, hk⟩ := hf
    refine ⟨Int.gcdA e.1 (g₂ : ℤ)*k,
      Int.gcdA e.2.1 (g₁ : ℤ)*Int.gcdB e.1 (g₂ : ℤ)*k,
      Int.gcdA e.2.2 m*Int.gcdB e.2.1 (g₁ : ℤ)*Int.gcdB e.1 (g₂ : ℤ)*k,
      Int.gcdB e.2.2 m*Int.gcdB e.2.1 (g₁ : ℤ)*Int.gcdB e.1 (g₂ : ℤ)*k, ?_⟩
    change W e = _ + m * _
    rw [hk]
    have h₀ : (g : ℤ) = _ := Int.gcd_eq_gcd_ab e.1 (g₂ : ℤ)
    have h₁ : (g₂ : ℤ) = _ := Int.gcd_eq_gcd_ab e.2.1 (g₁ : ℤ)
    have h₂ : (g₁ : ℤ) = _ := Int.gcd_eq_gcd_ab e.2.2 m
    linear_combination k*h₀ + k*(Int.gcdB e.1 (g₂ : ℤ))*h₁ +
      k*(Int.gcdB e.1 (g₂ : ℤ))*(Int.gcdB e.2.1 (g₁ : ℤ))*h₂
  choose vx vy vz rem h using hv
  exact ⟨vx, vy, vz, rem, h⟩

/-- The Cartier condition on a pole-two expansion implies the weighted
constant-term congruence at every index divisible by this prime power. -/
theorem dvd_const_of_cartier (p r k : ℕ) (hp : p.Prime) (hn : p^r ∣ k+2)
    (F H : Laurent XYZ) (W : XYZ → ℤ) (hw : CartierCondition p r W)
    (hW : ∀ e, (p : ℤ)^r ∣ act (F^2) W e - H.coeff e) :
    (p : ℤ)^r ∣ (F^k * H).coeff 0 := by
  have hn' : (p : ℤ)^r ∣ (k : ℤ)+1+1 := by
    exact_mod_cast hn
  obtain ⟨vx, vy, vz, rem, h⟩ := cartier_decompose p r hp W hw
  let vx' : XYZ → ℤ := fun e => xExp e*vx e
  let vy' : XYZ → ℤ := fun e => yExp e*vy e
  let vz' : XYZ → ℤ := fun e => zExp e*vz e
  have he : W = vx'+vy'+vz'+fun e => (p : ℤ)^r*rem e := funext h
  have d1 := hn'.trans (dvd_act_log xExp F vx (k+1))
  have d2 := hn'.trans (dvd_act_log yExp F vy (k+1))
  have d3 := hn'.trans (dvd_act_log zExp F vz (k+1))
  have dW : (p : ℤ)^r ∣ act (F^(k+2)) W 0 := by
    rw [he, act_add_right, act_add_right, act_add_right, act_int_mul]
    exact dvd_add (dvd_add (dvd_add d1 d2) d3) (dvd_mul_right _ _)
  have hd := dvd_act_of_pointwise (F^k) (act (F^2) W - H.coeff) 0 ((p : ℤ)^r) hW
  rw [act_sub_right, ← act_mul, ← pow_add, act_coeff] at hd
  exact (dvd_sub dW hd).trans (by rw [sub_sub_cancel])


end A329105.CartierResidue

-- ===== CartierAction =====
namespace A329105.CartierResidue

open AddMonoidAlgebra
variable {G : Type*} [AddCommGroup G]

noncomputable def dilate {R : Type*} [CommSemiring R] (p : ℕ) :
    AddMonoidAlgebra R G →+* AddMonoidAlgebra R G :=
  AddMonoidAlgebra.mapDomainRingHom R (nsmulAddMonoidHom p)

/-- The formal-coefficient Cartier operation does not require the coefficient
function to have finite support. -/
def select (p : ℕ) (v : G → ℤ) (e : G) : ℤ := v (p • e)

lemma select_comp (p q : ℕ) (v : G → ℤ) :
    select p (select q v) = select (p*q) v := by
  funext e
  simp only [select, smul_smul, Nat.mul_comm q p]

theorem cartierCondition_iff_select (p r : ℕ) (W : XYZ → ℤ) :
    CartierCondition p r W ↔ ∀ s ≤ r, ∀ e : XYZ, (p : ℤ)^s ∣ select (p^s) W e := by
  constructor
  · intro h s hs e
    apply h s hs (p^s • e)
    · change (p : ℤ)^s ∣ (p^s : ℕ) • e.1
      simp
    · change (p : ℤ)^s ∣ (p^s : ℕ) • e.2.1
      simp
    · change (p : ℤ)^s ∣ (p^s : ℕ) • e.2.2
      simp
  · intro h s hs e hx hy hz
    obtain ⟨x, hx⟩ := hx
    obtain ⟨y, hy⟩ := hy
    obtain ⟨z, hz⟩ := hz
    have he : e = (p^s : ℕ) • (x,y,z) := by
      apply Prod.ext
      · change e.1 = (p^s : ℕ) • x
        simpa only [nsmul_eq_mul, Nat.cast_pow] using hx
      · apply Prod.ext
        · change e.2.1 = (p^s : ℕ) • y
          simpa only [nsmul_eq_mul, Nat.cast_pow] using hy
        · change e.2.2 = (p^s : ℕ) • z
          simpa only [nsmul_eq_mul, Nat.cast_pow] using hz
    rw [he]
    exact h s hs (x,y,z)

lemma select_act (p : ℕ) (f : Laurent G) (v : G → ℤ) (e : G) :
    select p (act (dilate p f) v) e = act f (select p v) e := by
  induction f using induction_single_add with
  | hs a c => simp [dilate, mapDomain_single, select, smul_sub]
  | ha f g hf hg => simp only [map_add, select, act_add] at hf hg ⊢; rw [hf, hg]

lemma dilate_frobenius_zmod (p : ℕ) [Fact p.Prime] (f : Laurent G) :
    AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p)) (f^p) =
      AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p)) (dilate p f) := by
  have : CharP (AddMonoidAlgebra (ZMod p) G) p :=
    charP_of_injective_algebraMap' (ZMod p) p
  induction f using induction_single_add with
  | hs a c => simp [dilate, mapDomain_single, single_pow, ZMod.pow_card]
  | ha f g hf hg =>
    simp only [map_add, map_pow] at hf hg ⊢
    rw [add_pow_char, hf, hg]

lemma dvd_frobenius_coeff (p : ℕ) (hp : p.Prime) (f : Laurent G) (e : G) :
    (p : ℤ) ∣ (dilate p f - f^p).coeff e := by
  have : Fact p.Prime := ⟨hp⟩
  have he := congrArg (fun f : AddMonoidAlgebra (ZMod p) G => f.coeff e)
    (dilate_frobenius_zmod p f)
  simp only [coeff_mapRingHom, Int.coe_castRingHom] at he
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  simpa only [coeff_sub, Finsupp.sub_apply, Int.cast_sub, sub_eq_zero] using he.symm

@[simp] lemma act_sub_left (f g : Laurent G) (v : G → ℤ) (e : G) :
    act (f-g) v e = act f v e - act g v e := by
  have h := act_add (f-g) g v e
  rw [sub_add_cancel] at h
  omega

private lemma dvd_act_left (m : ℤ) (f : Laurent G) (v : G → ℤ) (e : G)
    (h : ∀ a, m ∣ f.coeff a) : m ∣ act f v e :=
  Finset.dvd_sum fun a _ => dvd_mul_of_dvd_left (h a) _

private lemma dvd_act_sq (m : ℤ) (f : Laurent G) (v : G → ℤ) (e : G)
    (h : ∀ a, m ∣ f.coeff a) : m^2 ∣ act (f^2) v e := by
  rw [pow_two f, act_mul]
  apply Finset.dvd_sum
  intro a _
  simpa only [pow_two] using mul_dvd_mul (h a) (dvd_act_left m f v (e-a) h)

/-- Finite second-order Cartier congruence for a pole-two numerator. After
multiplying by `F²` the expression involves only two strided polynomials.
It holds for an arbitrary coefficient solution modulo p², before imposing
any support bound or using an inverse of F. -/
theorem select_pole_two (p : ℕ) (hp : p.Prime) (F H : Laurent G) (W : G → ℤ)
    (hW : ∀ e, (p : ℤ)^2 ∣ act (F^2) W e - H.coeff e) (e : G) :
    (p : ℤ)^2 ∣ act (F^2) (select p W) e -
      (2*act F (select p (F^(p-2)*H).coeff) e - select p (F^(2*p-2)*H).coeff e) := by
  let D := dilate p F
  let P := F^p
  let L := (2*D-P)*F^(p-2)
  have hF : D^2 = L*F^2 + (D-P)^2 := by
    have hpow : F^(p-2)*F^2 = P := by
      rw [← pow_add, Nat.sub_add_cancel hp.two_le]
    rw [show L*F^2=(2*D-P)*P from calc
      L*F^2 = (2*D-P)*(F^(p-2)*F^2) := mul_assoc _ _ _
      _ = (2*D-P)*P := congrArg (fun Q => (2*D-P)*Q) hpow]
    ring
  have hl : (p : ℤ)^2 ∣ act (L*F^2) W (p • e) - (L*H).coeff (p • e) := by
    have hh := dvd_act_of_pointwise L (act (F^2) W - H.coeff) (p • e) ((p:ℤ)^2) hW
    rwa [act_sub_right, ← act_mul, act_coeff] at hh
  have herr := dvd_act_sq ((p:ℤ)) (D-P) W (p • e) (dvd_frobenius_coeff p hp F)
  have hh : (p : ℤ)^2 ∣ act (D^2) W (p • e) - (L*H).coeff (p • e) := by
    rw [hF, act_add, add_sub_right_comm]
    exact dvd_add hl herr
  have hL : L*H = 2*(D*(F^(p-2)*H)) - F^(2*p-2)*H := by
    have hpow : F^p*F^(p-2) = F^(2*p-2) := by
      rw [← pow_add, show p+(p-2)=2*p-2 by have := hp.two_le; omega]
    rw [← hpow]
    dsimp [L,P]
    ring
  have hselect : (L*H).coeff (p • e) =
      2*act F (select p (F^(p-2)*H).coeff) e - select p (F^(2*p-2)*H).coeff e := by
    rw [hL, coeff_sub, Finsupp.sub_apply]
    change (((2 : ℤ) : Laurent G)*(D*(F^(p-2)*H))).coeff (p • e) - _ = _
    rw [coeff_int_mul, ← act_coeff]
    change 2*select p (act (dilate p F) (F^(p-2)*H).coeff) e - _ = _
    rw [select_act]
    rfl
  rw [hselect] at hh
  change (p : ℤ)^2 ∣ select p (act ((dilate p F)^2) W) e - _ at hh
  rwa [← map_pow, select_act] at hh


open scoped Pointwise

/-- Support in the lattice cube of the given radius. -/
def InBox (f : Laurent XYZ) (r : ℕ) : Prop :=
  ∀ e, f.coeff e ≠ 0 → e.1.natAbs ≤ r ∧ e.2.1.natAbs ≤ r ∧ e.2.2.natAbs ≤ r

lemma InBox.mul {f g : Laurent XYZ} {r s : ℕ} (hf : InBox f r) (hg : InBox g s) :
    InBox (f*g) (r+s) := by
  intro e hne
  have h := support_coeff_mul_subset f g (Finsupp.mem_support_iff.mpr hne)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 h
  obtain ⟨a₁, a₂, a₃⟩ := hf a (Finsupp.mem_support_iff.mp ha)
  obtain ⟨b₁, b₂, b₃⟩ := hg b (Finsupp.mem_support_iff.mp hb)
  exact ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add a₁ b₁),
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add a₂ b₂),
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add a₃ b₃)⟩

lemma InBox.pow {f : Laurent XYZ} (h : InBox f 1) (k : ℕ) : InBox (f^k) k := by
  induction k with
  | zero =>
    intro e hn
    by_cases hz : e = 0
    · subst e; simp
    · exfalso
      apply hn
      rw [pow_zero]
      change (single (0 : XYZ) 1 : Laurent XYZ).coeff e = 0
      simp [coeff_single, Ne.symm hz]
  | succ k ih => simpa only [pow_succ] using ih.mul h

lemma select_scalar_of_box {f : Laurent XYZ} {k p : ℕ} (hb : InBox f k) (hk : k < p) :
    select p f.coeff = (single (0 : XYZ) (f.coeff 0) : Laurent XYZ).coeff := by
  classical
  funext e
  by_cases he : e = 0
  · subst e; simp [select]
  · have hh : f.coeff (p • e) = 0 := by
      by_contra hn
      have h := hb (p • e) hn
      change (p • e.1).natAbs ≤ k ∧ (p • e.2.1).natAbs ≤ k ∧ (p • e.2.2).natAbs ≤ k at h
      simp only [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at h
      have hvan : ∀ a : ℤ, p*a.natAbs ≤ k → a = 0 := by
        intro a ha
        by_contra hne
        have h₀ : 1 ≤ a.natAbs := by
          have h₀ : a.natAbs ≠ 0 := fun h₀ => hne (Int.natAbs_eq_zero.mp h₀)
          omega
        have h₁ := Nat.mul_le_mul_left p h₀
        omega
      exact he (Prod.ext (hvan _ h.1) (Prod.ext (hvan _ h.2.1) (hvan _ h.2.2)))
    rw [select, hh]
    simp [coeff_single, Ne.symm he]

/-- The form of the second-order Cartier congruence used by the finite
certificates: the smaller strided polynomial is a single constant. -/
theorem select_pole_two_box (p : ℕ) (hp : p.Prime) (F H : Laurent XYZ) (W : XYZ → ℤ)
    (hf : InBox F 1) (hh : InBox H 1)
    (hW : ∀ e, (p : ℤ)^2 ∣ act (F^2) W e - H.coeff e) (e : XYZ) :
    (p : ℤ)^2 ∣ act (F^2) (select p W) e -
      (2*(F^(p-2)*H).coeff 0 * F.coeff e - select p (F^(2*p-2)*H).coeff e) := by
  have hb : InBox (F^(p-2)*H) (p-2+1) := (hf.pow _).mul hh
  have hs := select_scalar_of_box hb (show p-2+1 < p by have := hp.two_le; omega)
  have ht := select_pole_two p hp F H W hW e
  rw [hs, act_coeff, coeff_mul_single_apply, neg_zero, add_zero] at ht
  convert ht using 1
  ring

end A329105.CartierResidue

-- ===== CartierInverse =====
namespace A329105.CartierResidue

open AddMonoidAlgebra
variable {G : Type*} [AddCommGroup G]

/-- Coefficient functions bounded above for an integral weight. -/
def AtMost (w : G →+ ℤ) (b : ℤ) (v : G → ℤ) : Prop :=
  ∀ e, b < w e → v e = 0

lemma AtMost.mono {w : G →+ ℤ} {b c : ℤ} {v : G → ℤ}
    (h : AtMost w b v) (hbc : b ≤ c) : AtMost w c v :=
  fun e he => h e (hbc.trans_lt he)

lemma AtMost.sub {w : G →+ ℤ} {b : ℤ} {v v' : G → ℤ}
    (h : AtMost w b v) (h' : AtMost w b v') : AtMost w b (v-v') := by
  intro e he
  simp [h e he, h' e he]

lemma AtMost.act {w : G →+ ℤ} {a b : ℤ} {f : Laurent G} {v : G → ℤ}
    (hf : AtMost w a f.coeff) (hv : AtMost w b v) : AtMost w (a+b) (act f v) := by
  classical
  intro e he
  apply Finset.sum_eq_zero
  intro t ht
  have hta : w t ≤ a := by
    by_contra! h
    exact (Finsupp.mem_support_iff.mp ht) (hf t h)
  have het : b < w (e-t) := by rw [map_sub]; omega
  change f.coeff t * v (e-t) = 0
  rw [hv _ het, mul_zero]

lemma AtMost.single (w : G →+ ℤ) (t : G) (c : ℤ) :
    AtMost w (w t) (single t c : Laurent G).coeff := by
  classical
  intro e he
  have ht : t ≠ e := by intro h; rw [h] at he; exact (lt_irrefl _ he)
  simp only [coeff_single, Finsupp.single_apply, ht, if_false]

lemma AtMost.one (w : G →+ ℤ) : AtMost w 0 (1 : Laurent G).coeff := by
  change AtMost w 0 (AddMonoidAlgebra.single 0 1 : Laurent G).coeff
  simpa only [map_zero] using AtMost.single w 0 1

lemma AtMost.pow {w : G →+ ℤ} {a : ℤ} {f : Laurent G}
    (hf : AtMost w a f.coeff) (n : ℕ) : AtMost w ((n : ℤ)*a) (f^n).coeff := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul, pow_zero] using AtMost.one w
  | succ n ih =>
    have h := ih.act hf
    simp only [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact fun e he => (act_coeff (f^n) f e).symm.trans (h e he)

lemma act_sum_left {ι : Type*} (s : Finset ι) (f : ι → Laurent G) (v : G → ℤ) (e : G) :
    act (∑ i ∈ s, f i) v e = ∑ i ∈ s, act (f i) v e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act]
  | @insert a s ha ih => simp [ha, ih]

/-- Geometric inversion at a negative-weight remainder. The coefficient uses
only terms that can reach its weight. -/
noncomputable def geomInverse (w : G →+ ℤ) (R : Laurent G) (b : ℤ)
    (v : G → ℤ) (e : G) : ℤ :=
  ∑ i ∈ Finset.range ((b-w e).toNat+1), act (R^i) v e

private lemma geom_term_vanish {w : G →+ ℤ} {R : Laurent G} {b : ℤ} {v : G → ℤ}
    (hR : AtMost w (-1) R.coeff) (hv : AtMost w b v) {e : G} {i : ℕ}
    (hi : b - w e < i) : act (R^i) v e = 0 := by
  apply (hR.pow i).act hv
  omega

lemma geomInverse_truncate {w : G →+ ℤ} {R : Laurent G} {b : ℤ} {v : G → ℤ}
    (hR : AtMost w (-1) R.coeff) (hv : AtMost w b v) {e : G} {n : ℕ}
    (hn : b - w e < n) :
    geomInverse w R b v e = act (∑ i ∈ Finset.range n, R^i) v e := by
  rw [act_sum_left, geomInverse]
  let m := (b-w e).toNat+1
  have hm : b-w e < m := by dsimp [m]; omega
  rcases le_total m n with h | h
  · apply Finset.sum_subset (Finset.range_subset_range.mpr h)
    intro i _ hi
    apply geom_term_vanish hR hv
    have hi' : m ≤ i := by simpa only [Finset.mem_range, not_lt] using hi
    omega
  · symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr h)
    intro i _ hi
    apply geom_term_vanish hR hv
    have hi' : n ≤ i := by simpa only [Finset.mem_range, not_lt] using hi
    omega

lemma geomInverse_bound {w : G →+ ℤ} {R : Laurent G} {b : ℤ} {v : G → ℤ}
    (hR : AtMost w (-1) R.coeff) (hv : AtMost w b v) :
    AtMost w b (geomInverse w R b v) := by
  intro e he
  rw [geomInverse_truncate hR hv (n := 1) (by omega)]
  simp [hv _ he]

/-- Convolution with `1-R` inverts the coefficientwise geometric expansion. -/
theorem act_geomInverse {w : G →+ ℤ} {R : Laurent G} {b : ℤ} {v : G → ℤ}
    (hR : AtMost w (-1) R.coeff) (hv : AtMost w b v) :
    act (1-R) (geomInverse w R b v) = v := by
  classical
  funext e
  let n := (b-w e).toNat+1
  let S : Laurent G := ∑ i ∈ Finset.range n, R^i
  have hn : b-w e < n := by dsimp [n]; omega
  have h0 := (AtMost.one w).sub (hR.mono (by decide : (-1 : ℤ) ≤ 0))
  have htr : act (1-R) (geomInverse w R b v) e = act (1-R) (act S v) e := by
    change (1-R).coeff.sum (fun a c => c * geomInverse w R b v (e-a)) =
      (1-R).coeff.sum (fun a c => c * act S v (e-a))
    apply Finset.sum_congr rfl
    intro a ha
    change (1-R).coeff a * geomInverse w R b v (e-a) = (1-R).coeff a * act S v (e-a)
    congr 1
    have ha' : w a ≤ 0 := by
      by_contra! hh
      exact (Finsupp.mem_support_iff.mp ha) (h0 a hh)
    exact geomInverse_truncate hR hv (show b-w (e-a) < n by rw [map_sub]; omega)
  rw [htr, ← act_mul, mul_comm (1-R) S, show S*(1-R)=1-R^n from geom_sum_mul_neg R n,
    act_sub_left, act_one, geom_term_vanish hR hv hn, sub_zero]

lemma bounded_solution_unique {w : G →+ ℤ} {R : Laurent G} {b : ℤ} {v : G → ℤ}
    (hR : AtMost w (-1) R.coeff) (hv : AtMost w b v)
    (h0 : act (1-R) v = 0) : v = 0 := by
  have h : ∀ e, v e = act R v e := by
    intro e
    have he := congrFun h0 e
    rw [act_sub_left, act_one, Pi.zero_apply] at he
    omega
  have hn : ∀ n : ℕ, ∀ e, v e = act (R^n) v e := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro e
      rw [pow_succ, act_mul, show act R v = v from (funext h).symm]
      exact ih e
  funext e
  let n := (b-w e).toNat+1
  rw [hn n e, geom_term_vanish hR hv (show b-w e < n by dsimp [n]; omega)]
  rfl

def Bounded (w : G →+ ℤ) (v : G → ℤ) : Prop := ∃ b, AtMost w b v

lemma Bounded.sub {w : G →+ ℤ} {v v' : G → ℤ}
    (hv : Bounded w v) (hv' : Bounded w v') : Bounded w (v-v') := by
  obtain ⟨a, ha⟩ := hv
  obtain ⟨b, hb⟩ := hv'
  exact ⟨max a b, (ha.mono (le_max_left ..)).sub (hb.mono (le_max_right ..))⟩

/-- A Laurent polynomial whose unique top-weight monomial has coefficient one. -/
structure MonicVertex (w : G →+ ℤ) (F : Laurent G) where
  u : G
  R : Laurent G
  lower : AtMost w (-1) R.coeff
  factor : F = single u 1 * (1-R)

noncomputable def MonicVertex.of_top (w : G →+ ℤ) (F : Laurent G) (u : G)
    (hu : F.coeff u = 1) (htop : ∀ e, w u ≤ w e → e ≠ u → F.coeff e = 0) :
    MonicVertex w F := by
  classical
  let R : Laurent G := 1 - single (-u) 1 * F
  refine ⟨u, R, ?_, ?_⟩
  · intro e he
    have hprod : (single (-u) 1 * F).coeff e = F.coeff (u+e) := by
      rw [coeff_single_mul_apply, neg_neg, one_mul]
    change (1 - single (-u) 1 * F).coeff e = 0
    rw [coeff_sub, Finsupp.sub_apply, hprod]
    change (single 0 1 : Laurent G).coeff e - _ = 0
    by_cases hz : e = 0
    · subst e; simp [hu]
    · rw [show F.coeff (u+e) = 0 from htop _ (by rw [map_add]; omega) (by simpa using hz)]
      simp [coeff_single, Ne.symm hz]
  · dsimp [R]
    rw [sub_sub_cancel, ← mul_assoc, single_mul_single, add_neg_cancel, one_mul]
    change F = 1*F
    rw [one_mul]

lemma Bounded.coeff (w : G →+ ℤ) (F : Laurent G) : Bounded w F.coeff := by
  classical
  refine ⟨(∑ e ∈ F.coeff.support, (w e).natAbs : ℕ), ?_⟩
  intro e he
  by_contra hn
  have h := Finset.single_le_sum (f := fun a => (w a).natAbs)
    (fun a _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hn)
  omega

lemma Bounded.act {w : G →+ ℤ} {v : G → ℤ} (f : Laurent G) (hv : Bounded w v) :
    Bounded w (act f v) := by
  obtain ⟨a, ha⟩ := Bounded.coeff w f
  obtain ⟨b, hb⟩ := hv
  exact ⟨a+b, ha.act hb⟩

theorem MonicVertex.solve {w : G →+ ℤ} {F : Laurent G}
    (hF : MonicVertex w F) {v : G → ℤ} (hv : Bounded w v) :
    ∃ V, Bounded w V ∧ act F V = v := by
  let T : Laurent G := single (-hF.u) 1
  obtain ⟨b, hb⟩ := hv.act T
  refine ⟨geomInverse w hF.R b (act T v), ⟨b, geomInverse_bound hF.lower hb⟩, ?_⟩
  funext e
  calc
    act F (geomInverse w hF.R b (act T v)) e =
        act (single hF.u 1 * (1-hF.R)) (geomInverse w hF.R b (act T v)) e :=
      congrArg (fun Q => act Q (geomInverse w hF.R b (act T v)) e) hF.factor
    _ = v e := by
      rw [act_mul, act_geomInverse hF.lower hb, ← act_mul]
      simp [T, single_mul_single]

theorem MonicVertex.cancel_dvd {w : G →+ ℤ} {F : Laurent G}
    (hF : MonicVertex w F) {v : G → ℤ} (hv : Bounded w v) (m : ℤ)
    (hd : ∀ e, m ∣ act F v e) : ∀ e, m ∣ v e := by
  let S := act (1-hF.R) v
  have hS : ∀ e, m ∣ S e := by
    intro e
    have h := hd (e+hF.u)
    have he := congrArg (fun Q => act Q v (e+hF.u)) hF.factor
    rw [act_mul, act_single, one_mul, add_sub_cancel_right] at he
    rw [he] at h
    exact h
  obtain ⟨a, ha⟩ := hv.act (1-hF.R)
  let V := geomInverse w hF.R a S
  have hV : Bounded w V := ⟨a, geomInverse_bound hF.lower ha⟩
  have hvV : Bounded w (v-V) := hv.sub hV
  have hV0 : act (1-hF.R) (v-V) = 0 := by
    funext e
    rw [act_sub_right, show act (1-hF.R) V = S from act_geomInverse hF.lower ha]
    exact sub_self _
  obtain ⟨b, hb⟩ := hvV
  have hv' : v = V := sub_eq_zero.mp (bounded_solution_unique hF.lower hb hV0)
  intro e
  rw [hv', show V e = geomInverse w hF.R a S e from rfl, geomInverse]
  exact Finset.dvd_sum fun n _ => dvd_act_of_pointwise (hF.R^n) S e m hS

theorem MonicVertex.solve_pow {w : G →+ ℤ} {F : Laurent G}
    (hF : MonicVertex w F) {v : G → ℤ} (hv : Bounded w v) (k : ℕ) :
    ∃ V, Bounded w V ∧ act (F^k) V = v := by
  induction k with
  | zero => exact ⟨v, hv, by funext e; simp⟩
  | succ k ih =>
    obtain ⟨V, hV, hk⟩ := ih
    obtain ⟨Z,hZ,hz⟩ := hF.solve hV
    exact ⟨Z, hZ, by funext e; rw [pow_succ, act_mul, hz, hk]⟩

theorem MonicVertex.cancel_pow_dvd {w : G →+ ℤ} {F : Laurent G}
    (hF : MonicVertex w F) {v : G → ℤ} (hv : Bounded w v) (m : ℤ) (k : ℕ)
    (hd : ∀ e, m ∣ act (F^k) v e) : ∀ e, m ∣ v e := by
  induction k with
  | zero => simpa only [pow_zero, act_one] using hd
  | succ k ih =>
    have h : ∀ e, m ∣ act F (act (F^k) v) e := by
      intro e
      rw [← act_mul, ← pow_succ']
      exact hd e
    exact ih (hF.cancel_dvd (hv.act _) m h)

end A329105.CartierResidue

-- ===== CartierLifting =====
namespace A329105.CartierResidue

open AddMonoidAlgebra
open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

noncomputable def pole {w : G →+ ℤ} {F : Laurent G} (hF : MonicVertex w F)
    (k : ℕ) (H : Laurent G) : G → ℤ :=
  Classical.choose (hF.solve_pow (Bounded.coeff w H) k)

lemma pole_bounded {w : G →+ ℤ} {F : Laurent G} (hF : MonicVertex w F)
    (k : ℕ) (H : Laurent G) : Bounded w (pole hF k H) :=
  (Classical.choose_spec (hF.solve_pow (Bounded.coeff w H) k)).1

@[simp] lemma act_pole {w : G →+ ℤ} {F : Laurent G} (hF : MonicVertex w F)
    (k : ℕ) (H : Laurent G) : act (F^k) (pole hF k H) = H.coeff :=
  (Classical.choose_spec (hF.solve_pow (Bounded.coeff w H) k)).2

lemma act_pole_of_le {w : G →+ ℤ} {F : Laurent G} (hF : MonicVertex w F)
    {k n : ℕ} (hkn : k ≤ n) (H : Laurent G) :
    act (F^n) (pole hF k H) = (F^(n-k)*H).coeff := by
  funext e
  have he : F^n = F^(n-k)*F^k := by rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [he, act_mul, act_pole, act_coeff]

lemma Bounded.select {w : G →+ ℤ} {v : G → ℤ} (h : Bounded w v) {p : ℕ} (hp : 0 < p) :
    Bounded w (select p v) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨max b 0, fun e he => hb _ ?_⟩
  rw [map_nsmul, nsmul_eq_mul]
  have he0 : 0 ≤ w e := (le_max_right b 0).trans he.le
  have hep : 1 ≤ (p:ℤ) := by exact_mod_cast hp
  exact ((le_max_left b 0).trans_lt he).trans_le (by
    simpa using mul_le_mul_of_nonneg_right hep he0)

lemma Bounded.sum {ι : Type*} (s : Finset ι) {w : G →+ ℤ} (f : ι → G → ℤ)
    (hf : ∀ i ∈ s, Bounded w (f i)) : Bounded w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [AtMost]⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨b,hb⟩ := hf a (Finset.mem_insert_self _ _)
    obtain ⟨c,hc⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨max b c, fun e he => ?_⟩
    simp only [Pi.add_apply, hb e ((le_max_left b c).trans_lt he),
      hc e ((le_max_right b c).trans_lt he), zero_add]

lemma Bounded.const_mul {w : G →+ ℤ} {v : G → ℤ} (h : Bounded w v) (c : ℤ) :
    Bounded w (fun e => c * v e) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b, fun e he => by change c*v e = 0; rw [hb e he, mul_zero]⟩

lemma act_sum_right {ι : Type*} (s : Finset ι) (f : Laurent G) (v : ι → G → ℤ) (e : G) :
    act f (∑ i ∈ s, v i) e = ∑ i ∈ s, act f (v i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, act_add_right, ih]

lemma coeff_select_poly (p : ℕ) (hp : p ≠ 0) : Function.Injective (fun e : XYZ => p • e) := by
  intro a b hab
  rcases a with ⟨a₁,a₂,a₃⟩
  rcases b with ⟨b₁,b₂,b₃⟩
  have hx : p • a₁ = p • b₁ := congrArg Prod.fst hab
  have hy : p • a₂ = p • b₂ := congrArg (fun e : XYZ => e.2.1) hab
  have hz : p • a₃ = p • b₃ := congrArg (fun e : XYZ => e.2.2) hab
  simp only [nsmul_eq_mul] at hx hy hz
  have hpn : (p:ℤ) ≠ 0 := by exact_mod_cast hp
  exact Prod.ext (mul_left_cancel₀ hpn hx) (Prod.ext (mul_left_cancel₀ hpn hy) (mul_left_cancel₀ hpn hz))

noncomputable def stride (p : ℕ) (hp : p ≠ 0) (f : Laurent XYZ) : Laurent XYZ :=
  ofCoeff (Finsupp.comapDomain (fun e => p • e) f.coeff (coeff_select_poly p hp).injOn)

@[simp] lemma stride_coeff (p : ℕ) (hp : p ≠ 0) (f : Laurent XYZ) :
    (stride p hp f).coeff = select p f.coeff := rfl

lemma InBox.stride {p m : ℕ} (hp : 0 < p) (hm : 0 < m) {F : Laurent XYZ}
    (hb : InBox F (p*m-1)) : InBox (stride p hp.ne' F) (m-1) := by
  intro e he
  have hh := hb (p • e) he
  change (p • e.1).natAbs ≤ p*m-1 ∧ (p • e.2.1).natAbs ≤ p*m-1 ∧
    (p • e.2.2).natAbs ≤ p*m-1 at hh
  simp only [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at hh
  have bound : ∀ a : ℕ, p*a ≤ p*m-1 → a ≤ m-1 := by
    intro a ha
    by_contra! h
    have hl := Nat.mul_le_mul_left p (show m ≤ a by omega)
    have hp0 : 0 < p*m := Nat.mul_pos hp hm
    omega
  exact ⟨bound _ hh.1, bound _ hh.2.1, bound _ hh.2.2⟩

/-- The Frobenius correction is an integral Laurent polynomial. -/
noncomputable def correction (p : ℕ) (F : Laurent G) : Laurent G :=
  ofCoeff ((dilate p F - F^p).coeff.mapRange (fun c => c/(p:ℤ)) (by simp))

lemma correction_eq (p : ℕ) (hp : p.Prime) (F : Laurent G) :
    F^p = dilate p F - ((p:ℤ) : Laurent G)*correction p F := by
  ext e
  have hd := dvd_frobenius_coeff p hp F e
  have hh : (correction p F).coeff e = (dilate p F - F^p).coeff e / (p:ℤ) :=
    Finsupp.mapRange_apply (hf := by simp)
  simp only [coeff_sub, Finsupp.sub_apply, coeff_int_mul, hh] at hd ⊢
  rw [Int.mul_ediv_cancel' hd]
  ring

lemma select_sub (p : ℕ) (v v' : G → ℤ) (e : G) : select p (v-v') e =
    select p v e - select p v' e := rfl

/-- The sum of the choices of powers in a product of truncated geometric sums. -/
def shiftSum {l r : ℕ} (a : Fin l → Fin r) : ℕ := ∑ i, (a i).val

lemma shiftSum_le {l r : ℕ} (a : Fin l → Fin r) : shiftSum a ≤ l*(r-1) := by
  unfold shiftSum
  simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin l => r-1)
    (fun i _ => show (a i).val ≤ r-1 by have := (a i).isLt; omega)

lemma homogeneous_geom_pow {R : Type*} [CommRing R] (T D : R) (l r : ℕ) :
    (∑ i : Fin r, T^(i.val)*D^(r-1-i.val))^l =
      ∑ a : Fin l → Fin r, T^(shiftSum a)*D^(l*(r-1)-shiftSum a) := by
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, shiftSum]
  have hsum : (∑ i, (r-1-(a i).val)) = l*(r-1) - (∑ i, (a i).val) := by
    rw [Finset.sum_tsub_distrib]
    · simp
    · intro i _; have := (a i).isLt; omega
  rw [hsum]

lemma dvd_act_polynomial (m : ℤ) (R : Laurent G) (V : G → ℤ) (e : G)
    (h : (m : Laurent G) ∣ R) : m ∣ act R V e := by
  obtain ⟨Q,hQ⟩ := h
  rw [hQ, ← zsmul_eq_mul, act_zsmul_left]
  exact dvd_mul_right _ _

/-- A finite formula for the Cartier image of a pole at any positive pole order
and at any positive precision. The sum is over choices from truncated geometric
series; no division by factorials or coefficients takes place. -/
theorem pole_cartier_expansion {w : XYZ →+ ℤ} {F : Laurent XYZ} (hF : MonicVertex w F)
    (p : ℕ) (hp : p.Prime) (k l r : ℕ) (hkl : k ≤ p*l) (hr : 0 < r)
    (H : Laurent XYZ) (e : XYZ) :
    (p : ℤ)^r ∣ select p (pole hF k H) e -
      ∑ a : Fin l → Fin r, (p : ℤ)^(shiftSum a) *
        pole hF (l+shiftSum a)
          (stride p hp.ne_zero (correction p F ^ shiftSum a * (F^(p*l-k)*H))) e := by
  classical
  let D := dilate p F
  let E := correction p F
  let T : Laurent XYZ := ((p:ℤ):Laurent XYZ)*E
  let A := F^(p*l-k)*H
  let n := l*(r-1)
  let N := l+n
  let S : Laurent XYZ := ∑ i : Fin r, T^(i.val)*D^(r-1-i.val)
  let V := pole hF k H
  let term (a : Fin l → Fin r) : XYZ → ℤ :=
    fun e => (p : ℤ)^shiftSum a * pole hF (l+shiftSum a)
      (stride p hp.ne_zero (E^shiftSum a*A)) e
  let W : XYZ → ℤ := ∑ a, term a
  have hDN : N = r*l := by
    dsimp [N,n]
    rw [Nat.add_comm l, ← Nat.mul_succ, show (r-1).succ=r by omega, Nat.mul_comm]
  have hSt : (D-T)*S = D^r-T^r := by
    dsimp only [S]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => T^i*D^(r-1-i))]
    exact (Commute.all T D).mul_neg_geom_sum₂ r
  have hfd : ((↑((p:ℤ)^r)) : Laurent XYZ) ∣ D^N - (F^(p*l))*S^l := by
    rw [hDN, pow_mul D, pow_mul F p l, correction_eq p hp F, ← mul_pow, hSt]
    apply Dvd.dvd.trans _ ((Commute.all (D^r) (D^r-T^r)).sub_dvd_pow_sub_pow l)
    rw [sub_sub_cancel, show T^r = ((↑((p:ℤ)^r)) : Laurent XYZ)*E^r from by
      simp [T, mul_pow]]
    exact dvd_mul_right _ _
  have hnum : ∀ x, (p : ℤ)^r ∣ act (D^N) V x - (S^l*A).coeff x := by
    intro x
    have hh := dvd_act_polynomial _ _ V x hfd
    rw [act_sub_left, mul_comm (F^(p*l)) (S^l), act_mul, act_pole_of_le hF hkl H,
      act_coeff] at hh
    exact hh
  have hb : Bounded w (select p V - W) :=
    ((pole_bounded hF k H).select hp.pos).sub (Bounded.sum Finset.univ term (fun a _ =>
      (pole_bounded hF _ _).const_mul _))
  have hd : ∀ x, (p : ℤ)^r ∣ act (F^N) (select p V - W) x := by
    intro x
    have h := hnum (p • x)
    have hL : act (D^N) V (p • x) = act (F^N) (select p V) x := by
      change select p (act ((dilate p F)^N) V) x = _
      rw [← map_pow, select_act]
    have hR : (S^l*A).coeff (p • x) = act (F^N) W x := by
      change (S^l*A).coeff (p • x) = act (F^N) (∑ a, term a) x
      have hS : S^l = ∑ a : Fin l → Fin r, T^(shiftSum a)*D^(n-shiftSum a) :=
        homogeneous_geom_pow T D l r
      rw [hS, Finset.sum_mul, coeff_sum,
        Finsupp.finsetSum_apply, act_sum_right]
      apply Finset.sum_congr rfl
      intro a _
      let j := shiftSum a
      have hj : j ≤ n := shiftSum_le a
      have hjN : l+j ≤ N := by dsimp [N]; omega
      have heN : N-(l+j)=n-j := by dsimp [N]; omega
      have hrearrange : T^j*D^(n-j)*A =
          ((↑((p:ℤ)^j)) : Laurent XYZ)*(D^(n-j)*(E^j*A)) := by
        simp only [T, mul_pow, Int.cast_pow]
        ring
      change (T^j*D^(n-j)*A).coeff (p • x) =
        act (F^N) (fun y => (p:ℤ)^j*pole hF (l+j) (stride p hp.ne_zero (E^j*A)) y) x
      rw [hrearrange, coeff_int_mul, ← act_coeff, act_int_mul, act_pole_of_le hF hjN,
        heN, ← act_coeff, stride_coeff]
      congr 1
      change select p (act ((dilate p F)^(n-j)) (E^j*A).coeff) x = _
      rw [← map_pow, select_act]
    rwa [hL, hR, ← act_sub_right] at h
  have h := hF.cancel_pow_dvd hb ((p:ℤ)^r) N hd e
  simpa only [Pi.sub_apply, V, W, Finset.sum_apply, term, E, A] using h

end A329105.CartierResidue

-- ===== CartierWeights =====
namespace A329105.CartierResidue

open AddMonoidAlgebra
open scoped BigOperators

variable {w : XYZ →+ ℤ} {F : Laurent XYZ}

lemma InBox.mono {f : Laurent XYZ} {a b : ℕ} (h : InBox f a) (hab : a ≤ b) : InBox f b := by
  intro e he
  obtain ⟨h₁,h₂,h₃⟩ := h e he
  exact ⟨h₁.trans hab,h₂.trans hab,h₃.trans hab⟩

lemma InBox.pow_support {f : Laurent XYZ} {a : ℕ} (h : InBox f a) (k : ℕ) :
    InBox (f^k) (k*a) := by
  induction k with
  | zero => simpa only [zero_mul, pow_zero] using InBox.pow (f := (0 : Laurent XYZ)) (by
      intro e he
      exact (he (by rfl)).elim) 0
  | succ k ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul h

lemma InBox.sub {f g : Laurent XYZ} {r : ℕ} (hf : InBox f r) (hg : InBox g r) :
    InBox (f-g) r := by
  intro e he
  by_cases h : f.coeff e = 0
  · apply hg
    intro h'
    apply he
    rw [coeff_sub, Finsupp.sub_apply, h, h', sub_zero]
  · exact hf e h

lemma InBox.dilate {f : Laurent XYZ} {p a : ℕ} (hp : p ≠ 0) (h : InBox f a) :
    InBox (dilate p f) (p*a) := by
  intro e he
  let E : XYZ ↪ XYZ := ⟨fun e => p • e, coeff_select_poly p hp⟩
  have he' : e ∈ (f.coeff.mapDomain E).support := Finsupp.mem_support_iff.mpr he
  rw [Finsupp.support_mapDomain_embedding] at he'
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp he'
  obtain ⟨h₁,h₂,h₃⟩ := h u (Finsupp.mem_support_iff.mp hu)
  change (p • u.1).natAbs ≤ p*a ∧ (p • u.2.1).natAbs ≤ p*a ∧ (p • u.2.2).natAbs ≤ p*a
  simp only [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact ⟨Nat.mul_le_mul_left p h₁, Nat.mul_le_mul_left p h₂, Nat.mul_le_mul_left p h₃⟩

lemma InBox.correction {f : Laurent XYZ} {p : ℕ} (hp : p ≠ 0) (h : InBox f 1) :
    InBox (correction p f) p := by
  intro e he
  have hD : InBox (CartierResidue.dilate p f) p := by simpa only [mul_one] using h.dilate hp
  have hd := hD.sub (h.pow p)
  apply hd
  intro he'
  apply he
  change ((CartierResidue.dilate p f - f^p).coeff.mapRange (fun c => c/(p:ℤ)) (by simp) : XYZ →₀ ℤ) e = 0
  rw [Finsupp.mapRange_apply, he', Int.zero_ediv]

lemma lift_numerator_box {p k l j : ℕ} (hp : p.Prime) (hk : 0 < k) (hl : 0 < l)
    (hkl : k ≤ p*l) (hf : InBox F 1) {H : Laurent XYZ} (hH : InBox H (k-1)) :
    InBox (stride p hp.ne_zero (correction p F^j * (F^(p*l-k)*H))) (l+j-1) := by
  apply InBox.stride hp.pos (by omega)
  have hb := ((hf.correction hp.ne_zero).pow_support j).mul ((hf.pow (p*l-k)).mul hH)
  rw [Nat.mul_add]
  have he : j*p+(p*l-k+(k-1)) = p*l+p*j-1 := by
    rw [Nat.mul_comm j p]
    omega
  rwa [← he]

/-- A coarse pole weight sufficient for the integral Cartier filtration.
Using this weight avoids factorial denominators. -/
def poleWeight (k : ℕ) : ℕ := (k-1)/3

def firstPole (p k : ℕ) : ℕ := (k-1)/p+1

lemma firstPole_bound {p k : ℕ} (hp : 0 < p) (hk : 0 < k) : k ≤ p*firstPole p k := by
  have hd := Nat.mod_add_div (k-1) p
  have hm := Nat.mod_lt (k-1) hp
  unfold firstPole
  rw [Nat.mul_add, mul_one]
  omega

lemma firstPole_pos (p k : ℕ) : 0 < firstPole p k := Nat.succ_pos _

lemma firstPole_one_of_le {p k : ℕ} (hk : 0 < k) (h : k ≤ p) : firstPole p k = 1 := by
  unfold firstPole
  rw [Nat.div_eq_of_lt (by omega), zero_add]

lemma weight_large_pole {p k : ℕ} (hp : 3 ≤ p) (hl : 1 < firstPole p k) :
    poleWeight (firstPole p k) + 1 ≤ poleWeight k := by
  have h := Nat.div_mul_le_self (k-1) p
  have h' := Nat.mul_le_mul_left ((k-1)/p) hp
  unfold firstPole at hl ⊢
  unfold poleWeight
  omega

lemma weight_correction {p k j : ℕ} (hp : 3 ≤ p) (hk : 0 < k) (hj : 0 < j) :
    poleWeight (firstPole p k+j) + 1 ≤ j+poleWeight k := by
  have h := Nat.div_mul_le_self (k-1) p
  have h' := Nat.mul_le_mul_left ((k-1)/p) hp
  rcases Nat.eq_or_lt_of_le hk with h₁ | h₂
  · subst k
    simp [firstPole, poleWeight]
    omega
  · have hl : firstPole p k + 1 ≤ k := by unfold firstPole; omega
    unfold poleWeight
    omega

lemma weight_low_remainder {j : ℕ} (hj : 2 ≤ j) : poleWeight (1+j)+2 ≤ j := by
  unfold poleWeight
  omega

lemma pole_eq {hF : MonicVertex w F} {k : ℕ} {H : Laurent XYZ} {V : XYZ → ℤ}
    (hV : Bounded w V) (he : act (F^k) V = H.coeff) : V = pole hF k H := by
  have hb := hV.sub (pole_bounded hF k H)
  have hd : ∀ e, (0:ℤ) ∣ act (F^k) (V-pole hF k H) e := by
    intro e
    rw [act_sub_right, he, act_pole, sub_self]
  funext e
  exact sub_eq_zero.mp (zero_dvd_iff.mp (hF.cancel_pow_dvd hb 0 k hd e))

lemma pole_const_mul (hF : MonicVertex w F) (k : ℕ) (H : Laurent XYZ) (z : ℤ) :
    pole hF k ((z : Laurent XYZ)*H) = fun e => z * pole hF k H e := by
  symm
  apply pole_eq ((pole_bounded hF k H).const_mul z)
  funext e
  rw [act_int_mul, act_pole, coeff_int_mul]

lemma pole_over_one (hF : MonicVertex w F) : pole hF 2 F = pole hF 1 1 := by
  symm
  apply pole_eq (pole_bounded hF 1 1)
  simpa using act_pole_of_le hF (by decide : 1≤2) (1 : Laurent XYZ)

end A329105.CartierResidue

-- ===== CartierIterates =====
namespace A329105.CartierResidue

open AddMonoidAlgebra
open scoped BigOperators
variable {w : XYZ →+ ℤ} {F : Laurent XYZ}

lemma pole_add (hF : MonicVertex w F) (k : ℕ) (H J : Laurent XYZ) :
    pole hF k (H+J) = pole hF k H + pole hF k J := by
  symm
  apply pole_eq
  · obtain ⟨a,ha⟩ := pole_bounded hF k H
    obtain ⟨b,hb⟩ := pole_bounded hF k J
    refine ⟨max a b, fun e he => ?_⟩
    simp only [Pi.add_apply, ha e ((le_max_left a b).trans_lt he),
      hb e ((le_max_right a b).trans_lt he), add_zero]
  · funext e
    rw [act_add_right, act_pole, act_pole, coeff_add, Finsupp.add_apply]

lemma InBox.zero_eq_cast {H : Laurent XYZ} (h : InBox H 0) :
    H = ((H.coeff 0 : ℤ) : Laurent XYZ) := by
  classical
  ext e
  change H.coeff e = (single (0 : XYZ) (H.coeff 0) : Laurent XYZ).coeff e
  by_cases he : e = 0
  · subst e; simp
  · rw [coeff_single, Finsupp.single_apply, if_neg (Ne.symm he)]
    by_contra hn
    obtain ⟨hx,hy,hz⟩ := h e hn
    exact he (Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hx))
      (Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hy))
        (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hz))))

lemma cube_first_term {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : k ≤ p)
    (hf : InBox F 1) {H : Laurent XYZ} (hH : InBox H (k-1)) :
    stride p hp.ne_zero (F^(p-k)*H) =
      ((F^(p-k)*H).coeff 0 : Laurent XYZ) := by
  have hb := (hf.pow (p-k)).mul hH
  have hb' : InBox (F^(p-k)*H) (p*1-1) := by
    simpa only [mul_one, show p-k+(k-1)=p-1 by omega] using hb
  have hs := (InBox.stride hp.pos (by decide : 0<1) hb').zero_eq_cast
  simpa only [stride_coeff, select, smul_zero] using hs

lemma pow_dvd_mul_of_weighted (P : ℤ) {u v s t : ℕ} {x : ℤ}
    (huv : u ≤ v) (hst : t ≤ (v-u)+s) (h : P^s ∣ P^u*x) : P^t ∣ P^v*x := by
  apply (pow_dvd_pow P hst).trans
  have hh := mul_dvd_mul (dvd_refl (P^(v-u))) h
  rw [← pow_add, ← mul_assoc, ← pow_add, Nat.sub_add_cancel huv] at hh
  exact hh

lemma pole_iterate_expansion (hF : MonicVertex w F) (p : ℕ) (hp : p.Prime)
    (k l r n : ℕ) (hkl : k ≤ p*l) (hr : 0<r) (H : Laurent XYZ) (e : XYZ) :
    (p : ℤ)^r ∣ select (p^(n+1)) (pole hF k H) e -
      ∑ a : Fin l → Fin r, (p : ℤ)^shiftSum a *
        select (p^n) (pole hF (l+shiftSum a)
          (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H)))) e := by
  simpa only [select, smul_smul, pow_succ' p n] using
    pole_cartier_expansion hF p hp k l r hkl hr H ((p^n) • e)

/-- A finite certificate on pole-two numerators implies the iterated Cartier
congruence for every prime-power precision. `S` can be a finite list of lifts or
an entire subspace. The correction need only land in `S` modulo `p`. -/
theorem iterates_of_pole_two_certificate (hF : MonicVertex w F) (p : ℕ) (hp : p.Prime)
    (hp5 : 3 ≤ p) (hbox : InBox F 1) (S : Laurent XYZ → Prop)
    (hseed : S F) (hS : ∀ H, S H → InBox H 1)
    (hzero : ∀ H, S H → (p : ℤ) ∣ (F^(p-2)*H).coeff 0)
    (hstep : ∀ H, S H → ∃ J Q : Laurent XYZ, S J ∧ InBox Q 1 ∧
      stride p hp.ne_zero (correction p F*(F^(p-2)*H)) = J+((p:ℤ):Laurent XYZ)*Q)
    (n : ℕ) :
    (∀ H, S H → ∀ e, (p : ℤ)^n ∣ select (p^n) (pole hF 2 H) e) ∧
    (∀ k : ℕ, 0<k → ∀ H, InBox H (k-1) → ∀ e,
      (p : ℤ)^(n-1) ∣ (p : ℤ)^poleWeight k * select (p^n) (pole hF k H) e) := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · intro H hH e
      have hex := pole_iterate_expansion hF p hp 2 1 (n+1) n (by omega) (by omega) H e
      refine dvd_add hex (Finset.dvd_sum fun a _ => ?_) |>.trans (by rw [sub_add_cancel])
      let j := shiftSum a
      let K := stride p hp.ne_zero (correction p F^j * (F^(p*1-2)*H))
      have hK : InBox K (1+j-1) := lift_numerator_box hp (by decide) (by decide)
        (by omega) hbox (hS H hH)
      change (p:ℤ)^(n+1) ∣ (p:ℤ)^j*select (p^n) (pole hF (1+j) K) e
      by_cases hj : j=0
      · have hb := cube_first_term hp (by decide : 0<2) (by omega : 2≤p) hbox (hS H hH)
        obtain ⟨b,hb0⟩ := hzero H hH
        have hK0 : K = ((F^(p-2)*H).coeff 0 : Laurent XYZ) := by
          simpa only [K, hj, pow_zero, one_mul, mul_one] using hb
        rw [hj, pow_zero, one_mul, add_zero, hK0]
        rw [← mul_one ((F^(p-2)*H).coeff 0 : Laurent XYZ), pole_const_mul, ← pole_over_one hF]
        change (p:ℤ)^(n+1) ∣ (F^(p-2)*H).coeff 0 * select (p^n) (pole hF 2 F) e
        rw [hb0, mul_assoc, pow_succ']
        exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right (ih.1 F hseed e) _)
      by_cases hj1 : j=1
      · obtain ⟨J,Q,hJ,hQ,hK1⟩ := hstep H hH
        have heK : K = J+((p:ℤ):Laurent XYZ)*Q := by
          simpa only [K, hj1, pow_one, mul_one] using hK1
        rw [hj1, pow_one, heK, pole_add, pole_const_mul]
        change (p:ℤ)^(n+1) ∣ (p:ℤ)*(select (p^n) (pole hF 2 J) e +
          (p:ℤ)*select (p^n) (pole hF 2 Q) e)
        rw [mul_add]
        apply dvd_add
        · rw [pow_succ']; exact mul_dvd_mul (dvd_refl _) (ih.1 J hJ e)
        · rw [← mul_assoc, ← pow_two]
          apply pow_dvd_mul_of_weighted (u := poleWeight 2) (s := n-1)
          · decide
          · have : poleWeight 2 = 0 := rfl
            omega
          · exact ih.2 2 (by decide) Q hQ e
      · apply pow_dvd_mul_of_weighted (u := poleWeight (1+j)) (s := n-1)
        · have hh := weight_low_remainder (j := j) (by omega); omega
        · have hh := weight_low_remainder (j := j) (by omega); omega
        · exact ih.2 _ (by omega) K hK e
    · intro k hk H hH e
      by_cases hn : n=0
      · simp [hn]
      let l := firstPole p k
      have hl : 0<l := firstPole_pos p k
      have hkl : k≤p*l := firstPole_bound hp.pos hk
      have hex := pole_iterate_expansion hF p hp k l (n+1) n hkl (by omega) H e
      have hex' : (p:ℤ)^n ∣ (p:ℤ)^poleWeight k *
          (select (p^(n+1)) (pole hF k H) e -
            ∑ a : Fin l → Fin (n+1), (p:ℤ)^shiftSum a *
              select (p^n) (pole hF (l+shiftSum a)
                (stride p hp.ne_zero (correction p F^shiftSum a*(F^(p*l-k)*H)))) e) :=
        dvd_mul_of_dvd_right ((pow_dvd_pow (p:ℤ) (Nat.le_succ n)).trans hex) _
      rw [mul_sub, Finset.mul_sum] at hex'
      refine dvd_add hex' (Finset.dvd_sum fun a _ => ?_) |>.trans (by rw [sub_add_cancel])
      let j := shiftSum a
      let K := stride p hp.ne_zero (correction p F^j*(F^(p*l-k)*H))
      have hK : InBox K (l+j-1) := lift_numerator_box hp hk hl hkl hbox hH
      change (p:ℤ)^n ∣ (p:ℤ)^poleWeight k * ((p:ℤ)^j * select (p^n) (pole hF (l+j) K) e)
      by_cases hj : j=0
      · by_cases hl1 : l=1
        · have hb := cube_first_term hp hk (by simpa only [hl1,mul_one] using hkl) hbox hH
          have heK : K = ((F^(p-k)*H).coeff 0 : Laurent XYZ) := by
            simpa only [K, hj, hl1, pow_zero, one_mul, mul_one] using hb
          rw [hj, hl1, add_zero, pow_zero, one_mul, heK,
            ← mul_one ((F^(p-k)*H).coeff 0 : Laurent XYZ), pole_const_mul, ← pole_over_one hF]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (ih.1 F hseed e) _) _
        · rw [← mul_assoc, ← pow_add]
          have hh := weight_large_pole hp5 (show 1 < firstPole p k by change 1<l; omega)
          apply pow_dvd_mul_of_weighted (u := poleWeight (l+j)) (s := n-1)
          · simpa only [hj, add_zero] using (Nat.le_of_succ_le hh)
          · simp only [hj, add_zero]; change poleWeight l + 1 ≤ poleWeight k at hh; omega
          · exact ih.2 _ (by omega) K hK e
      · rw [← mul_assoc, ← pow_add]
        have hh := weight_correction hp5 hk (show 0<j by omega)
        change poleWeight (l+j)+1≤j+poleWeight k at hh
        apply pow_dvd_mul_of_weighted (u := poleWeight (l+j)) (s := n-1)
        · omega
        · omega
        · exact ih.2 _ (by omega) K hK e


/-- At a prime where the first Cartier functional vanishes on the whole cube,
every pole-two numerator in that cube satisfies the Cartier condition at every
precision. Only the single mod-p functional remains as a hypothesis. -/
theorem cartier_of_cube_vanishing (hF : MonicVertex w F) (p : ℕ) (hp : p.Prime)
    (hp5 : 3 ≤ p) (hbox : InBox F 1)
    (hzero : ∀ H, InBox H 1 → (p : ℤ) ∣ (F^(p-2)*H).coeff 0)
    (H : Laurent XYZ) (hH : InBox H 1) (r : ℕ) :
    CartierCondition p r (pole hF 2 H) := by
  apply (cartierCondition_iff_select ..).2
  intro s _ e
  have hstep : ∀ A, InBox A 1 → ∃ J Q : Laurent XYZ, InBox J 1 ∧ InBox Q 1 ∧
      stride p hp.ne_zero (correction p F*(F^(p-2)*A)) = J+((p:ℤ):Laurent XYZ)*Q := by
    intro A hA
    have hb := lift_numerator_box (F := F) (k := 2) (l := 1) (j := 1) hp
      (by decide) (by decide) (by omega) hbox hA
    refine ⟨stride p hp.ne_zero (correction p F*(F^(p-2)*A)),0,?_,?_,by rw [mul_zero,add_zero]⟩
    · simpa only [pow_one, mul_one] using hb
    · intro a ha; exact (ha (by rfl)).elim
  exact (iterates_of_pole_two_certificate hF p hp hp5 hbox (fun A => InBox A 1)
    hbox (fun _ h => h) hzero hstep s).1 H hH e


private lemma stride_dilate_mul (p : ℕ) (hp : p ≠ 0) (f g : Laurent XYZ) :
    stride p hp (dilate p f*g) = f*stride p hp g := by
  ext e
  simp only [stride_coeff, ← act_coeff]
  have h : (dilate p f*g).coeff = act (dilate p f) g.coeff :=
    funext fun a => (act_coeff (dilate p f) g a).symm
  rw [h, select_act]

lemma stride_const_mul (p : ℕ) (hp : p ≠ 0) (c : ℤ) (f : Laurent XYZ) :
    stride p hp ((c : Laurent XYZ)*f) = (c : Laurent XYZ)*stride p hp f := by
  ext e
  rw [coeff_int_mul]
  change (((c : Laurent XYZ)*f).coeff (p • e)) = c*f.coeff (p • e)
  exact coeff_int_mul _ _ _

/-- The first correction has an exact numerator identity; one can certify it
modulo p² without constructing the formal expansions. -/
theorem correction_balance (p : ℕ) (hp : p.Prime) (hbox : InBox F 1)
    (H : Laurent XYZ) (hH : InBox H 1) :
    ((p:ℤ):Laurent XYZ)*stride p hp.ne_zero (correction p F*(F^(p-2)*H)) =
      (((F^(p-2)*H).coeff 0 : ℤ) : Laurent XYZ)*F - stride p hp.ne_zero (F^(2*p-2)*H) := by
  have hP : F^p*(F^(p-2)*H) = F^(2*p-2)*H := by
    rw [← mul_assoc, ← pow_add, show p+(p-2)=2*p-2 by have := hp.two_le; omega]
  have heq : ((p:ℤ):Laurent XYZ)*(correction p F*(F^(p-2)*H)) =
      dilate p F*(F^(p-2)*H)-F^(2*p-2)*H := by
    rw [← hP, ← sub_mul, correction_eq p hp F, sub_sub_cancel, mul_assoc]
  have hs : ∀ A B : Laurent XYZ,
      stride p hp.ne_zero (A-B) = stride p hp.ne_zero A-stride p hp.ne_zero B := by
    intro A B
    ext e
    rfl
  rw [← stride_const_mul, heq, hs, stride_dilate_mul,
    cube_first_term hp (by decide : 0<2) hp.two_le hbox hH, mul_comm F]


lemma InBox.const_mul {H : Laurent XYZ} {r : ℕ} (h : InBox H r) (z : ℤ) :
    InBox ((z : Laurent XYZ)*H) r := by
  intro e he
  apply h
  intro hh
  exact he (by rw [coeff_int_mul, hh, mul_zero])

/-- Convert a modular numerator certificate, of the type generated by the
finite verifier, into the exact successor equation needed for all levels. -/
theorem correction_of_mod_square (p : ℕ) (hp : p.Prime) (hbox : InBox F 1)
    (H J : Laurent XYZ) (hH : InBox H 1) (hJ : InBox J 1) (b : ℤ)
    (hb : (F^(p-2)*H).coeff 0 = (p:ℤ)*b)
    (hN : ∀ e, (p:ℤ)^2 ∣
      (2*((((F^(p-2)*H).coeff 0 : ℤ) : Laurent XYZ)*F) -
        stride p hp.ne_zero (F^(2*p-2)*H)-((p:ℤ):Laurent XYZ)*J).coeff e) :
    ∃ Q : Laurent XYZ, InBox Q 1 ∧
      stride p hp.ne_zero (correction p F*(F^(p-2)*H)) =
        (J-(b:Laurent XYZ)*F)+((p:ℤ):Laurent XYZ)*Q := by
  let K := stride p hp.ne_zero (correction p F*(F^(p-2)*H))
  let J' := J-(b:Laurent XYZ)*F
  let R := K-J'
  have hK : InBox K 1 := by
    have h := lift_numerator_box (F := F) (k := 2) (l := 1) (j := 1)
      hp (by decide) (by decide) (by simpa using hp.two_le) hbox hH
    simpa only [K, pow_one, mul_one] using h
  have hR : InBox R 1 := hK.sub (hJ.sub (hbox.const_mul b))
  have hd : ∀ e, (p:ℤ) ∣ R.coeff e := by
    intro e
    have heq : ((p:ℤ):Laurent XYZ)*R =
        2*((((F^(p-2)*H).coeff 0 : ℤ) : Laurent XYZ)*F) -
          stride p hp.ne_zero (F^(2*p-2)*H)-((p:ℤ):Laurent XYZ)*J := by
      have h := correction_balance p hp hbox H hH
      change ((p:ℤ):Laurent XYZ)*K = _ at h
      dsimp only [R,J']
      rw [mul_sub, h, hb, Int.cast_mul, mul_sub]
      ring
    have h := hN e
    rw [← heq, coeff_int_mul, pow_two] at h
    have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact (mul_dvd_mul_iff_left hp0).mp h
  let Q : Laurent XYZ := ofCoeff (R.coeff.mapRange (fun c => c/(p:ℤ)) (by simp))
  have hq : ∀ e, Q.coeff e = R.coeff e/(p:ℤ) :=
    fun _ => Finsupp.mapRange_apply (hf := by simp)
  refine ⟨Q, ?_, ?_⟩
  · intro e he
    apply hR
    intro hr
    exact he (by rw [hq, hr, Int.zero_ediv])
  · have hqeq : ((p:ℤ):Laurent XYZ)*Q = R := by
      ext e
      rw [coeff_int_mul, hq, Int.mul_ediv_cancel' (hd e)]
    rw [hqeq]
    change K = J'+R
    dsimp only [R]
    abel

end A329105.CartierResidue

-- ===== ACart =====
/-! Supersingular primes: the Cartier criterion of A329105 (`iterates_of_pole_two_certificate`) for
`F = G = L - 1`, `H = (B - A) G - A`, with the state set `S = {J ∈ cube : p ∣ CT(F^(p-2) J)}`.
The step condition reduces by linearity to 27 integer facts on the cube monomials,
`p ∣ b(ψ(e)) - λ b(e)` with `b(J) = CT(F^(p-2) J)`, `ψ(J) = stride_p(correction_p(F) F^(p-2) J)`, and
`p b(ψ(e)) = CT((dilate F^(p-1) F^(p-2) - dilate F^(p-2) F^(2p-2)) e)` is evaluated through the closed form of
the coefficients of `F^k`. -/

namespace A202750
open AddMonoidAlgebra Finset
open A329105.CartierResidue

/-! ## Closed-form coefficients of `L^t` and `F^k` -/

def chooseF (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

lemma chooseF_eq (n k : ℕ) : chooseF n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

def cb (t : ℕ) (z : ℤ) : ℤ := if 0 ≤ z then (chooseF t z.toNat : ℤ) else 0

def cL (x : ℤ) (t : ℕ) (u : V) : ℤ :=
  ∑ j ∈ range (t + 1), (chooseF t j : ℤ) * x ^ j * (cb t (u.1 + j) * cb t (u.2.1 + j) * cb t (u.2.2 + j))

def cF (x : ℤ) (k : ℕ) (u : V) : ℤ :=
  ∑ t ∈ range (k + 1), (-1) ^ (k - t) * (chooseF k t : ℤ) * cL x t u

lemma sum1 (t : ℕ) (z : ℤ) :
    (∑ a ∈ range (t + 1), if (a : ℤ) = z then ((t.choose a : ℕ) : ℤ) else 0) = cb t z := by
  unfold cb
  split_ifs with hz
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, (Int.toNat_of_nonneg hz).symm⟩
    simp only [Nat.cast_inj, Int.toNat_natCast, chooseF_eq]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · rw [Finset.mem_range, not_lt] at hn
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · apply Finset.sum_eq_zero
    intro a _
    rw [if_neg]; omega

lemma Pt_coeff (t : ℕ) (v : V) :
    (((single (1,0,0) 1 + 1) ^ t * (single (0,1,0) 1 + 1) ^ t * (single (0,0,1) 1 + 1) ^ t : L ℤ)).coeff v =
      cb t v.1 * cb t v.2.1 * cb t v.2.2 := by
  have hpt : ∀ a b c : ℕ, (if ((a : ℤ), (b : ℤ), (c : ℤ)) = v then
      ((t.choose a : ℕ) : ℤ) * ((t.choose b : ℕ) : ℤ) * ((t.choose c : ℕ) : ℤ) else 0) =
      ((if (a : ℤ) = v.1 then ((t.choose a : ℕ) : ℤ) else 0) * (if (b : ℤ) = v.2.1 then ((t.choose b : ℕ) : ℤ) else 0)) *
        (if (c : ℤ) = v.2.2 then ((t.choose c : ℕ) : ℤ) else 0) := by
    intro a b c
    obtain ⟨v1, v2, v3⟩ := v
    by_cases h1 : (a : ℤ) = v1 <;> by_cases h2 : (b : ℤ) = v2 <;> by_cases h3 : (c : ℤ) = v3 <;>
      simp [h1, h2, h3]
  rw [pow_binom, pow_binom, pow_binom]
  simp only [Finset.sum_mul, Finset.mul_sum, single_mul_single, nsmul_e1, nsmul_e2, nsmul_e3, one_pow, one_mul,
    Prod.mk_add_mk, add_zero, zero_add]
  change cfm v _ = _
  simp only [map_sum, cfm_single, hpt]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum1]

lemma coeff_L_pow (x : ℤ) (t : ℕ) (u : V) : ((toL (lL x) : L ℤ) ^ t).coeff u = cL x t u := by
  rw [L_eq, mul_pow, mul_pow, mul_pow, pow_binom (-1,-1,-1), Finset.mul_sum]
  change cfm u _ = _
  rw [map_sum]
  unfold cL
  apply Finset.sum_congr rfl
  intro j _
  change ((single (1,0,0) 1 + 1) ^ t * (single (0,1,0) 1 + 1) ^ t * (single (0,0,1) 1 + 1) ^ t *
    single (j • ((-1,-1,-1) : V)) (x ^ j * ((t.choose j : ℕ) : ℤ)) : L ℤ).coeff u = _
  rw [coeff_mul_single_apply, nsmul_m, Pt_coeff, chooseF_eq]
  obtain ⟨u1, u2, u3⟩ := u
  simp only [Prod.mk_add_mk, Prod.neg_mk, neg_neg]
  ring

lemma coeff_F_pow (x : ℤ) (k : ℕ) (u : V) : ((toL (lG x) : L ℤ) ^ k).coeff u = cF x k u := by
  have hG : (toL (lG x) : L ℤ) = toL (lL x) + (-1) := by rw [← G_eq]; ring
  rw [hG, add_pow]
  change cfm u _ = _
  rw [map_sum]
  unfold cF
  apply Finset.sum_congr rfl
  intro t _
  have e : (toL (lL x) : L ℤ) ^ t * (-1) ^ (k - t) * ((k.choose t : ℕ) : L ℤ) =
      (toL (lL x)) ^ t * ((((-1) ^ (k - t) * ((k.choose t : ℕ) : ℤ) : ℤ)) : L ℤ) := by
    push_cast; ring
  rw [e]
  change ((toL (lL x)) ^ t * ((((-1) ^ (k - t) * ((k.choose t : ℕ) : ℤ) : ℤ)) : L ℤ)).coeff u = _
  rw [intCast_def, coeff_mul_single_apply, neg_zero, add_zero, coeff_L_pow, chooseF_eq]
  push_cast
  ring

/-! ## Stride, dilation and the cube -/

lemma stride_add' (p : ℕ) (hp : p ≠ 0) (f g : Laurent XYZ) :
    stride p hp (f + g) = stride p hp f + stride p hp g := by
  ext e
  simp only [stride_coeff, select, coeff_add, Finsupp.add_apply]

lemma ct_mul_stride (p : ℕ) (hp : p ≠ 0) (f g : Laurent XYZ) :
    (f * stride p hp g).coeff 0 = (dilate p f * g).coeff 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f1 f2 h1 h2 => rw [add_mul, coeff_add, Finsupp.add_apply, h1, h2, map_add, add_mul, coeff_add,
      Finsupp.add_apply]
  | single a c =>
    have hd : dilate p (single a c : Laurent XYZ) = single (p • a) c := by
      simp [dilate]
    rw [hd, coeff_single_mul_apply, coeff_single_mul_apply, stride_coeff]
    simp [select, smul_neg]

def cubeFin : Finset V := ({-1, 0, 1} : Finset ℤ) ×ˢ (({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ))

lemma mem_cubeFin (e : V) : e ∈ cubeFin ↔ e.1.natAbs ≤ 1 ∧ e.2.1.natAbs ≤ 1 ∧ e.2.2.natAbs ≤ 1 := by
  simp only [cubeFin, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  omega

lemma coeff_dil_mul (p : ℕ) (f g : Laurent XYZ) (m : V)
    (hg : ∀ w, w ∉ cubeFin → g.coeff (m - p • w) = 0) :
    (dilate p f * g).coeff m = ∑ w ∈ cubeFin, f.coeff w * g.coeff (m - p • w) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f1 f2 h1 h2 =>
    rw [map_add, add_mul, coeff_add, Finsupp.add_apply, h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro w _
    rw [coeff_add, Finsupp.add_apply, add_mul]
  | single a c =>
    have hd : dilate p (single a c : Laurent XYZ) = single (p • a) c := by
      simp [dilate]
    rw [hd, coeff_single_mul_apply]
    have hs : ∀ w, (single a c : Laurent XYZ).coeff w * g.coeff (m - p • w) =
        if a = w then c * g.coeff (m - p • a) else 0 := by
      intro w
      rw [coeff_single, Finsupp.single_apply]
      split_ifs with h
      · rw [h]
      · simp
    simp only [hs]
    rw [Finset.sum_ite_eq]
    rw [show -(p • a) + m = m - p • a by abel]
    split_ifs with ha
    · rfl
    · rw [hg a ha, mul_zero]

lemma inbox_decomp (H : Laurent XYZ) (hH : InBox H 1) :
    H = ∑ e ∈ cubeFin, single e (H.coeff e) := by
  apply ext'; intro m
  change cfm m H = cfm m (∑ e ∈ cubeFin, single e (H.coeff e))
  rw [map_sum]
  simp only [cfm_single]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · by_contra hne
    exact hm ((mem_cubeFin m).2 (hH m hne))

/-! ## The Cartier criterion for `G` -/

def vW : XYZ →+ ℤ := xExp + yExp + zExp

noncomputable def cubeVertex' (F : Laurent XYZ) (hF : InBox F 1)
    (hTop : F.coeff (1,1,1) = 1) : MonicVertex vW F :=
  MonicVertex.of_top vW F (1,1,1) hTop (by
    intro e he ht
    by_contra hn
    obtain ⟨hx,hy,hz⟩ := hF e hn
    change 3 ≤ e.1+e.2.1+e.2.2 at he
    have hx' : e.1 ≤ (e.1.natAbs : ℤ) := Int.le_natAbs
    have hy' : e.2.1 ≤ (e.2.1.natAbs : ℤ) := Int.le_natAbs
    have hz' : e.2.2 ≤ (e.2.2.natAbs : ℤ) := Int.le_natAbs
    exact ht (Prod.ext (by change e.1 = (1:ℤ); omega)
      (Prod.ext (by change e.2.1 = (1:ℤ); omega) (by change e.2.2 = (1:ℤ); omega))))

lemma inbox_of_list (l : List (V × ℤ)) (h : inBox (-1,-1,-1) (1,1,1) l = true) : InBox (toL l : Laurent XYZ) 1 := by
  intro e he
  have := Box.toL (R := ℤ) l h e (Finsupp.mem_support_iff.mpr he)
  simp only at this
  omega

/-- `b(ψ(J))`, additive in `J`. -/
noncomputable def bpsi (F : Laurent XYZ) (p : ℕ) (hp : p ≠ 0) : Laurent XYZ →+ ℤ where
  toFun J := (F ^ (p - 2) * stride p hp (correction p F * (F ^ (p - 2) * J))).coeff 0
  map_zero' := by
    have : stride p hp (0 : Laurent XYZ) = 0 := by ext e; simp [stride_coeff, select]
    simp [this]
  map_add' J K := by
    rw [mul_add, mul_add, stride_add', mul_add, coeff_add, Finsupp.add_apply]

noncomputable def bfun (F : Laurent XYZ) (p : ℕ) : Laurent XYZ →+ ℤ where
  toFun J := (F ^ (p - 2) * J).coeff 0
  map_zero' := by simp
  map_add' J K := by rw [mul_add, coeff_add, Finsupp.add_apply]

lemma single_eq_int_mul (e : V) (c : ℤ) : (single e c : Laurent XYZ) = (c : Laurent XYZ) * single e 1 := by
  rw [intCast_def, single_mul_single, zero_add, mul_one]
  simp

lemma bpsi_single (F : Laurent XYZ) (p : ℕ) (hp : p ≠ 0) (e : V) (c : ℤ) :
    bpsi F p hp (single e c) = c * bpsi F p hp (single e 1) := by
  change (F ^ (p - 2) * stride p hp (correction p F * (F ^ (p - 2) * single e c))).coeff 0 =
    c * (F ^ (p - 2) * stride p hp (correction p F * (F ^ (p - 2) * single e 1))).coeff 0
  rw [single_eq_int_mul e c]
  rw [show correction p F * (F ^ (p - 2) * ((c : Laurent XYZ) * single e 1)) =
      (c : Laurent XYZ) * (correction p F * (F ^ (p - 2) * single e 1)) by ring, stride_const_mul,
    show F ^ (p - 2) * ((c : Laurent XYZ) * stride p hp (correction p F * (F ^ (p - 2) * single e 1))) =
      (c : Laurent XYZ) * (F ^ (p - 2) * stride p hp (correction p F * (F ^ (p - 2) * single e 1))) by ring,
    coeff_int_mul]

lemma bfun_single (F : Laurent XYZ) (p : ℕ) (e : V) (c : ℤ) :
    bfun F p (single e c) = c * bfun F p (single e 1) := by
  change (F ^ (p - 2) * single e c).coeff 0 = c * (F ^ (p - 2) * single e 1).coeff 0
  rw [single_eq_int_mul e c, show F ^ (p - 2) * ((c : Laurent XYZ) * single e 1) =
    (c : Laurent XYZ) * (F ^ (p - 2) * single e 1) by ring, coeff_int_mul]

lemma two_le_natAbs_mul {p : ℕ} {w : ℤ} (h : 2 ≤ w.natAbs) : 2 * p ≤ ((p : ℤ) * w).natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  calc 2 * p = p * 2 := by ring
    _ ≤ p * w.natAbs := Nat.mul_le_mul_left p h

lemma win_coord (p : ℕ) (hp : 1 ≤ p) (e w : ℤ) (hb : (-e - (p : ℤ) * w).natAbs ≤ 2 * p - 2) (he : e.natAbs ≤ 1) :
    w.natAbs ≤ 1 := by
  by_contra h
  push_neg at h
  have k := two_le_natAbs_mul (p := p) (w := w) (by omega)
  have t := Int.natAbs_add_le (-e - (p : ℤ) * w) e
  have e1 : (-e - (p : ℤ) * w) + e = -((p : ℤ) * w) := by ring
  rw [e1, Int.natAbs_neg] at t
  omega

set_option maxHeartbeats 2000000 in
/-- `p · b(ψ(e))` through the closed-form coefficients. -/
lemma bpsi_formula (x : ℤ) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hFb : InBox (toL (lG x) : Laurent XYZ) 1)
    (e : V) (he : e ∈ cubeFin) :
    (p : ℤ) * bpsi (toL (lG x)) p hp.ne_zero (single e 1) =
      (∑ w ∈ cubeFin, cF x (p - 1) w * cF x (p - 2) (-e - p • w)) -
      ∑ w ∈ cubeFin, cF x (p - 2) w * cF x (2 * p - 2) (-e - p • w) := by
  set F : Laurent XYZ := toL (lG x)
  have hcorr := correction_eq p hp F
  change (p : ℤ) * (F ^ (p - 2) * stride p hp.ne_zero (correction p F * (F ^ (p - 2) * single e 1))).coeff 0 = _
  rw [← coeff_int_mul, show ((p : ℤ) : Laurent XYZ) * (F ^ (p - 2) * stride p hp.ne_zero
      (correction p F * (F ^ (p - 2) * single e 1))) = F ^ (p - 2) * (((p : ℤ) : Laurent XYZ) *
      stride p hp.ne_zero (correction p F * (F ^ (p - 2) * single e 1))) by ring, ← stride_const_mul,
    ct_mul_stride]
  have hpc : ((p : ℤ) : Laurent XYZ) * (correction p F * (F ^ (p - 2) * single e 1)) =
      (dilate p F - F ^ p) * (F ^ (p - 2) * single e 1) := by
    rw [hcorr]; ring
  rw [hpc]
  have hpow : F ^ p * F ^ (p - 2) = F ^ (2 * p - 2) := by rw [← pow_add]; congr 1; omega
  have hdil : dilate p (F ^ (p - 2)) * dilate p F = dilate p (F ^ (p - 1)) := by
    rw [← map_mul, ← pow_succ]; congr 2; omega
  have hsplit : dilate p (F ^ (p - 2)) * ((dilate p F - F ^ p) * (F ^ (p - 2) * single e 1)) =
      (dilate p (F ^ (p - 1)) * F ^ (p - 2) - dilate p (F ^ (p - 2)) * F ^ (2 * p - 2)) * single e 1 := by
    rw [← hdil, ← hpow]; ring
  rw [hsplit, coeff_mul_single_apply, zero_add, coeff_sub, Finsupp.sub_apply]
  have win : ∀ (b : ℕ), b ≤ 2 * p - 2 → ∀ w, w ∉ cubeFin → (F ^ b).coeff (-e - p • w) = 0 := by
    intro b hb w hw
    by_contra hne
    have hbx := (hFb.pow b) _ hne
    rw [mem_cubeFin] at hw he
    apply hw
    obtain ⟨e1, e2, e3⟩ := e
    obtain ⟨w1, w2, w3⟩ := w
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd,
      nsmul_eq_mul, Prod.neg_mk, Prod.smul_mk, Prod.mk_sub_mk] at hbx he ⊢
    exact ⟨win_coord p (by omega) e1 w1 (by omega) he.1, win_coord p (by omega) e2 w2 (by omega) he.2.1,
      win_coord p (by omega) e3 w3 (by omega) he.2.2⟩
  rw [coeff_dil_mul p _ _ _ (win (p - 2) (by omega)), coeff_dil_mul p _ _ _ (win (2 * p - 2) le_rfl)]
  simp only [F, coeff_F_pow, mul_one]

lemma bfun_formula (x : ℤ) (p : ℕ) (e : V) :
    bfun (toL (lG x)) p (single e 1) = cF x (p - 2) (-e) := by
  change (((toL (lG x)) ^ (p - 2) * single e (1 : ℤ)) : L ℤ).coeff 0 = _
  rw [coeff_mul_single_apply, zero_add, coeff_F_pow, mul_one]

set_option maxHeartbeats 2000000 in
/-- The Cartier criterion for one row at one supersingular prime. -/
theorem cartier_row (x A B : ℤ) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (lam : ℤ)
    (hbG : inBox (-1,-1,-1) (1,1,1) (lG x) = true) (hTop1 : cF x 1 (1,1,1) = 1)
    (hbH : inBox (-1,-1,-1) (1,1,1) (lH x A B) = true)
    (hseed : (p : ℤ) ∣ cF x (p - 1) 0)
    (hHz : (p : ℤ) ∣ (B - A) * cF x (p - 1) 0 - A * cF x (p - 2) 0)
    (hcube : ∀ e ∈ cubeFin, (p : ℤ) ^ 2 ∣ (∑ w ∈ cubeFin, cF x (p - 1) w * cF x (p - 2) (-e - p • w)) -
      (∑ w ∈ cubeFin, cF x (p - 2) w * cF x (2 * p - 2) (-e - p • w)) - p * lam * cF x (p - 2) (-e)) :
    ∀ s m : ℕ, p ^ s ∣ m + 2 → (p : ℤ) ^ s ∣ ct (toL (lG x) ^ m * toL (lH x A B) : L ℤ) := by
  set F : Laurent XYZ := toL (lG x) with hFdef
  have hFb : InBox F 1 := inbox_of_list (lG x) hbG
  have hTop : F.coeff (1,1,1) = 1 := by
    have := coeff_F_pow x 1 (1,1,1)
    rw [pow_one] at this
    rw [this, hTop1]
  have hp0 := hp.ne_zero
  let hF := cubeVertex' F hFb hTop
  set S : Laurent XYZ → Prop := fun J => InBox J 1 ∧ (p : ℤ) ∣ bfun F p J with hS
  have hlin : ∀ J, InBox J 1 → (p : ℤ) ∣ bpsi F p hp0 J - lam * bfun F p J := by
    intro J hJ
    rw [inbox_decomp J hJ, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro e he
    rw [bpsi_single, bfun_single]
    have h1 := hcube e he
    have h2 := bpsi_formula x p hp hp3 hFb e he
    rw [← bfun_formula x p e] at h1
    rw [← h2] at h1
    have h3 : (p : ℤ) ∣ bpsi F p hp0 (single e 1) - lam * bfun F p (single e 1) := by
      have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
      obtain ⟨q, hq⟩ := h1
      refine ⟨q, ?_⟩
      have : (p : ℤ) * (bpsi F p hp0 (single e 1) - lam * bfun F p (single e 1)) = (p : ℤ) * ((p : ℤ) * q) := by
        rw [show (p : ℤ) * ((p : ℤ) * q) = (p : ℤ) ^ 2 * q by ring, ← hq]; ring
      have := mul_left_cancel₀ hp' this
      linarith
    obtain ⟨q, hq⟩ := h3
    exact ⟨J.coeff e * q, by rw [show J.coeff e * bpsi F p hp0 (single e 1) - lam * (J.coeff e *
      bfun F p (single e 1)) = J.coeff e * (bpsi F p hp0 (single e 1) - lam * bfun F p (single e 1)) by ring, hq]; ring⟩
  have hstep : ∀ H, S H → ∃ J Q : Laurent XYZ, S J ∧ InBox Q 1 ∧
      stride p hp0 (correction p F * (F ^ (p - 2) * H)) = J + ((p : ℤ) : Laurent XYZ) * Q := by
    intro H ⟨hHb, hHd⟩
    have hb := lift_numerator_box (F := F) (k := 2) (l := 1) (j := 1) hp
      (by decide) (by decide) (by omega) hFb (by simpa using hHb)
    refine ⟨stride p hp0 (correction p F * (F ^ (p - 2) * H)), 0, ⟨?_, ?_⟩, ?_, by rw [mul_zero, add_zero]⟩
    · simpa only [pow_one, mul_one] using hb
    · have h1 := hlin H hHb
      have h2 : (p : ℤ) ∣ bpsi F p hp0 H := by
        have := dvd_add h1 (Dvd.dvd.mul_left hHd lam)
        simpa using this
      exact h2
    · intro a ha; exact (ha (by rfl)).elim
  have hH : S (toL (lH x A B)) := by
    refine ⟨inbox_of_list _ hbH, ?_⟩
    change (p : ℤ) ∣ (F ^ (p - 2) * toL (lH x A B)).coeff 0
    have e : F ^ (p - 2) * toL (lH x A B) =
        ((B - A : ℤ) : Laurent XYZ) * F ^ (p - 1) + ((-A : ℤ) : Laurent XYZ) * F ^ (p - 2) := by
      rw [H_eq, show p - 1 = p - 2 + 1 by omega, pow_succ]; ring
    rw [e, coeff_add, Finsupp.add_apply, coeff_int_mul, coeff_int_mul, coeff_F_pow, coeff_F_pow]
    obtain ⟨q, hq⟩ := hHz
    exact ⟨q, by rw [← hq]; ring⟩
  have hseedF : S F := by
    refine ⟨hFb, ?_⟩
    change (p : ℤ) ∣ (F ^ (p - 2) * F).coeff 0
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, coeff_F_pow]
    exact hseed
  intro s m hs
  have hw : CartierCondition p s (pole hF 2 (toL (lH x A B))) := by
    apply (cartierCondition_iff_select ..).2
    intro s' _ e
    exact (iterates_of_pole_two_certificate hF p hp hp3 hFb S hseedF (fun _ h => h.1) (fun _ h => h.2)
      hstep s').1 _ hH e
  exact dvd_const_of_cartier p s m hp hs F (toL (lH x A B)) (pole hF 2 (toL (lH x A B))) hw
    (fun e => by rw [act_pole, sub_self]; exact dvd_zero _)

end A202750

-- ===== ARow_x196 =====
/-! Row x = 196: the certificate (corner (6,0,0), D = 2^3 5^3, corner coefficient -2^4 7^3) for all primes except
2, 5, 7, and the Cartier criterion at the supersingular prime 5 (λ = 1). -/

namespace A202750

set_option maxRecDepth 100000 in
theorem cart_x196_5 : ∀ s m : ℕ, 5 ^ s ∣ m + 2 →
    (5 : ℤ) ^ s ∣ ct (toL (lG 196) ^ m * toL (lH 196 120 109) : L ℤ) :=
  cartier_row 196 120 109 5 (by norm_num) (by norm_num) 1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Row x = 196 at every prime not dividing x. -/
theorem row_x196 : ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 196 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((120 * k + 109 : ℕ) : ℤ) * OMA.S_oeis_a202750.row 196 k := by
  intro p n r hp hpx _ hn
  by_cases h5 : p = 5
  · subst h5
    exact local_of_ctdiv 196 120 109 5 hp (fun s m hs => cart_x196_5 s m hs) n r hn
  · have hbad : ¬ p ∣ cD_x196.natAbs * (-5488 : ℤ).natAbs := by
      intro h
      have h1 : p ∣ (196 * 5) ^ 10 := h.trans (by decide +kernel)
      have h2 := hp.dvd_of_dvd_pow h1
      rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
      · exact hpx (by exact_mod_cast h3)
      · exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h3)
    exact local_of_ctdiv 196 120 109 p hp (fun s m hs => ctdiv_x196 p s m hp hbad hs) n r hn

end A202750

theorem result : OMA.R_oeis_a202750_R1_H4_R1.H1 := by
  unfold OMA.R_oeis_a202750_R1_H4_R1.H1
  exact A202750.row_x196

end Child0

-- Adapted from proofs/oeis-a202750.R1.H4.R1.H2.lean.
namespace Child1

-- Step oeis-a202750.R1.H4.R1.H2. Credit: @MK-Henry

/-! Rows x = xm324 of step R1.H4.R1.H2 at the primes not dividing x.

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

-- ===== AData_xm324 =====
/-! Row x = -324 (A = 34, B = 31): certificate data generated by gen/gen_row.py from cert_xm324.json.
`D = 1` ({}), corner (12, 0, 0) with weight (1, -1, 0) and coefficient 2125764; lists encoded as natural
numbers (`dec`, 80 bits per entry). -/

namespace A202750
open AddMonoidAlgebra

def decE7w_xm324 (e : ℕ) : V × ℤ :=
  ((((e % 128 : ℕ) : ℤ) - 64, (((e / 128) % 128 : ℕ) : ℤ) - 64, (((e / 16384) % 128 : ℕ) : ℤ) - 64),
    if (e / 2097152) % 2 = 0 then (((e / 2097152) / 2 : ℕ) : ℤ) else -((((e / 2097152) / 2 : ℕ) : ℤ) + 1))

def dec7w_xm324 (w : ℕ) : ℕ → ℕ → List (V × ℤ)
  | 0, _ => []
  | k+1, N => decE7w_xm324 (N % 2 ^ w) :: dec7w_xm324 w k (N / 2 ^ w)

def cD_xm324 : ℤ := 1

def lr_xm324 : List (V × ℤ) := dec7w_xm324 80 165 0xd250264000000000010f5d9025c00000000007c1865025400000000016d4651024c000000000203a259024400000000018d4651023c0000000002f2bda902340000000009d19341022c0000000011f1157502240000000012738019021c000000000b0aadf5021400000000039f7231020c00000000000054490263f0000000009a4ca9025bf000000028ea1d310253f000000112fb0e11024bf0000002f0bede110243f0000002d656e2f1023bf0000004b5adcaff0233f000001353fe073f022bf000001df74e1cf70223f000001adace63d7021bf000000e8bdbf6ef0213f00000047156ca8f020bf00000009708689f0203f00000000000cbb50263e0000000022408e1025be000000128d726c10253e00000203f5d5d81024be00000cc007266490243e0000294dbe0e9e1023be000056c24dd71510233e0000834566fbfe1022be000092fe83a33d50223e000076224cb6341021be00003f7623187510213e00001426af4cea1020be000002d6afebcd10203e00000000000cb610263d0000000039b83b1025bd000000376180ea10253d00000d1acedf2c1024bd0000a94160cc2a10243d00039c2834e6901023bd000aaf7cbd9eee10233d001316c7d0b23a1022bd0015814f0725cc10223d000f50ff66f0e51021bd0006a0de2c324010213d0001902741596a1020bd0000260f0329bc10203d000000000006d090263c000000002326751025bc00000045a3910290253c00002b6c260bc41024bc0003a83b7bada990243c001b7d2422dbf91023bc0066680d35db0890233c00dd2eac93f2721022bc0129129b09587210223c00fd2ae4a67a981021bc0085b777d78d2510213c00281166b4c6b41020bc000538e7253bd410203c00000000001e2b10263b0000000016cdd8f025bb0000001df665a3f0253b00005c77e1159c1024bb000ae765223fd710243b00674bb0710b2f1023bb01c7567fdb005e10233b0469d1cbafced61022bb06b506ebdf3c8410223b06698b7e7ae4a81021bb03c785f3e9857010213b01425b14ffa7c01020bb002e95e095f38010203b00000000005d8c90263a00000000121ff1f025ba000000f84ba186f0253a00008bc0f3aa1e1024ba001391a8bb5cda90243a00e12adcc9f14c1023ba0478fbdc47ded210233a0c71d333b3988c1022ba14d95e2813e62210223a15b7611fddeff01021ba0dd1d5626f565010213a04ef34ee91db001020ba00c25fc893af2010203a000000000084f61026390000000051b8281025b9000001a4b44f49f0253900009a21382eaa1024b900162439d8d5bc10243901321c72cd861a1023b906f2b9bddc8b48102339156fdc7ec2147c1022b9271b94dd003ca81022392bcf94f5dfc1001021b91db5581c7b0dc01021390b382fcc9228c01020b901d08e891412801020390000000000642d502638000000009f3f199025b800000187aacef7b025380000791672b6531024b8000fe4424a285d102438010963fb762d381023b806e2577118ccea102338177a1dc4a47f981022b82e6f377b87e75810223837ac2a20f9df401021b82804d918f3e0a01021380fe69e821f88801020b802b078ba2f978010203800000000002764902637000000007fa73a9025b7000000da05cb56f0253700003f7470d8631024b70007047d23cf96102437008fd55a0200681023b7044efe78cafef01023371053b09b7a00c01022b72318262822fd801022372d0d8aa98f35001021b7224cf110665c001021370e50691d7149001020b702869fdd3dda0010203700000000000668502636000000003274f81025b600000044497946f025360000139417a3fa1024b60001c397138bd1102436002d03f2a71eb01023b6019b827bba719010233606e695579336801022b6104beb7d487e201022361686c7cdbe5d001021b61234de4b3f500010213607fb8539c09e001020b60177ea4f41510010203600000000081bf11025b5000000093eab57f0253500000298a74f4a1024b5000037dad9ccbc10243500067faf3764801023b5004ecc2401fbc010233501944e7f388ec01022b504343a4611d680102235065553a4c1f3001021b505768472c2f400102135028560910c7a001020b5007bc24ea33c0010203500000000081bf11025340000000980be6bf024b4000002e9a94cb410243400002045314ec01023b40004f5731951a010233400248ab53201801022b4007454eb165a8010223400c359fdb55c001021b400b56fd3ae8500102134005866382b74001020b40011ae0b3be400102034

def lh_xm324 : List (V × ℤ) := lmul [((12,0,0), 1)] (((0,0,0), 2125764) :: lr_xm324)

def lR1_xm324 : List (V × ℤ) := dec7w_xm324 80 564 0xd25066cd000000000006f050664d000000000005c6f0264d0000000000204b5065cd0000000000349bb025cd0000000001067090654d000000000088fcf0254d0000000005fd385064cd000000000041e29024cd0000000013b96b10644d0000000003fb92d0244d000000002780d99063cd00000000086d729023cd0000000032ca6610634d0000000007612010234d000000002a7f7bd062cd00000000001f5b1022cd000000001666ff50624d0000000005bf8970224d00000000068c255061cd0000000005734cb021cd000000000083df90614d0000000002557cf0214d00000000003b903060cd000000000074477020cd00000000000cd070604d0000000000066830204d00000000000616d066cc0000000001fe3490664c00000000002a80b0264c00000000010aeb4fe64c0000000009e1d71065cc00000000112896f025cc0000000006aff68fe5cc0000000066ed1d30654c00000000c9e14e30254c000000000f1f9f4fe54c0000000371d5ef7064cc00000004001eda3024cc0000000009785c0fe4cc0000000aeec7f670644c0000000b9fa725f0244c0000000007764a6fe44c000000125c16eff063cc0000001642dff5f023cc0000000016363f0fe3cc000000108cf39a70634c0000001f2bd18670234c000000006e237c8fe34c000000050f705a3062cc00000022adf31c7022cc00000000829de20fe2cc00000005036e2b90624c0000001f91e3d8b0224c0000000008c7a04fe24c000000066c9e071061cc000000165d3ad8f021cc000000007644c16fe1cc000000031c93e9d0614c0000000b1927e730214c0000000076a6ebafe14c00000000b50cc51060cc000000035368a33020cc0000000031db31efe0cc000000000edde490604c00000000722dc470204c00000000081bf0efe04c000000000011ffd066cb000000000d40d850664b00000000009da2f0264b0000000007bae1cfe64b0000000129a51f1065cb000000009becb8f025cb000000027b553b0fe5cb000000006aec9ed0654b0000000ce7051970254b0000000e923d564fe54b00000059a6709eb064cb00000028b6a3bcf024cb0000001deb53ff0fe4cb000002638d2219f0644b0000003ff4115150244b000000015c0bf76fe44b000007afbae81bf063cb000002a7edbbd99023cb000000789dda3defe3cb00000ebbe43e6370634b000007b64e652a90234b000000eab8d68b6fe34b0000122b4e12e9b062cb00000ceabc2fe09022cb000000ac0d321defe2cb00000eb57df5f0b0624b00000e23a8329a10224b000000300f9116cfe24b000007aadda49ef061cb00000a5ce55f379021cb000000c43f8ab30fe1cb00000266ddbf5f30614b000004eee50a7510214b000000a1b467b94fe14b000000615efcdb3060cb0000016215efd49020cb0000003dc6896f0fe0cb000000046d6da970604b0000002c6a9981d0204b0000000978a27b0fe04b000000000019715066ca0000000023312250664a0000000001d0bfb0264a0000000016d9aecfe64a00000006f5dde29065ca00000002b56524f025ca00000010fe6dad8fe5ca00000046fef64290654a00000026fefd9af0254a000001e71ae72d0fe54a000001d07380bff064ca000002328f3b9a5024ca00000a9a4c03370fe4ca00001370a67c9bf0644a00003d114b6b6f10244a00001c5ed920a58fe44a000044c4e25c73f063ca000177850841721023ca00002d9765e5fb0fe3ca000086a47dd97bf0634a00046eae90b11790234a00002d7dc362850fe34a0000a5ebf75c0eb062ca0007ef60360b289022ca00001168982c8a0fe2ca00008636c59a61b0624a000906817d374ed0224a00001b76c5236f2fe24a000046e7a6f4ce7061ca0006a15e5930c91021ca0000363de035746fe1ca0000172c40b23e70614a00031001a2005990214a00002b7a2b469fefe14a0000040faafa727060ca0000cfdc5b5acf5020ca0000117aaae654efe0ca00000040a0b5dc70604a00001833d228d410204a000002e0207256efe04a000000000013869066c9000000001d88c8d066490000000004c72e70264900000000204cc64fe64900000015181db75065c9000000074debe0f025c90000002edf636a0fe5c900000200fbafd990654900000041867286d0254900000c6376d4ee0fe5490000070d2f26421064c9000017c7378c8b9024c9000097160bf0680fe4c90000081bbc50ce10644900037cd3c406b09024490002de3a7d935c8fe44900002ec95631dc1063c90015e19c17267d9023c90006e4ae80a6dc0fe3c90001089fa8e523106349004010041150a310234900081f41224b5f0fe34900027e7959a94e9062c9006ccef0d969159022c900021780d00a7c0fe2c90003137c2e0e0250624900744530c535411022490006700a09abd9afe2490001fcd9fa1fa3d061c900500bb17690aa9021c90008c3e02293edefe1c900008cb1e9104a9061490022ceae5f92255021490005059ac93306efe149000006d12321b5f060c90008cca7839aa41020c900015e92088d9befe0c90000087cc75c47f060490000ffad58917a10204900002338533deeefe049000000000024fb9066c8000000004727e1f066480000000009a2027026480000000018c9c08fe6480000002b07fdda9065c80000000cd62acc3025c80000002d85ff900fe5c8000006835b9b641065480000024e7b654f102548000028c4a881488fe54800004ed2c139a49064c800007f7d77a9d59024c8000358f7cfb3fa0fe4c80001e8d443fb131064480010f6abaf565590244800169e5df945ad8fe448000803ecb506b41063c8007370778d1ed49023c80045b669a9140b0fe3c80016054f49b490906348015b082aeeea2e102348006b0fcabff0748fe3480025e7007962281062c80225ae75da2fed9022c8003dca1c2cec7a0fe2c80027be0ea552f110624801c88aa717d0e21022480033c3f55609e5efe2480017d5ba6b63519061c8008ad9d3819c3dd021c80077375f6ab54cefe1c800069847781bcf90614800409a386a8b0bf02148005b0fb91f6a3cefe148000016871b434bf060c8003e904da80526f020c80021b1e4de03d1efe0c8000051de77ac89f06048000e09afdae4c3f02048000512d8221217efe04800000000007bb79066c700000001009632706647000000000cb27ef02647000000002ef3498fe647000000443aea951065c70000000eee9fe6f025c70000004b3778d5efe5c700000bdd8d3f55906547000004fffec8f6902547000056dad156a48fe54700010ea9e59cb51064c70001d70aaf9a359024c7000a11758058be0fe4c7000801224901de9064470023c50fbc73a21024470055787e97c3d28fe4470022854e9599291063c701135f7a101b1e9023c701358725ccf6c20fe3c7005c6b4204c849906347037c3850c9907d1023470226ed47a257588fe347009a79e0dab59d9062c7053c4922c5a4941022c7018f0ae792acc20fe2c7009defa919407510624702a2fcaa505c1d90224700dc30d6242661efe247005bf4189196a81061c70285c50308c02bf021c702c099c6cb5e9fefe1c7001790caa1455810614704610bd669ba12f0214702641a575d30eaefe147000186482127a7f060c70262c258b842abf020c700faf4f694ceabefe0c700017cc693384ff060470078faf78906dff0204700295cf970b7abefe0470000000000e2829066c60000000180f93070664600000000091052702646000000009d0ff58fe6460000005586ebbc1065c60000000ab9dc27f025c60000013658ccc0efe5c600000cd72fe76c1065460000036d77522a9025460000854ba199ad0fe5460001fdb6f4b8789064c60004b837870bf99024c600120b7e00b7c20fe4c6001102285df8499064460013415e7454af10244600b8e5b847207b8fe446004b9c40d127fd1063c600ea01df2dccf21023c602f3c8e9f6b4450fe3c600ca5b130362cb1063460405505e68b77010234605c2cdda573ac40fe346014ef120a461231062c6067c01a83a11d49022c60485330b602f060fe2c601507ffa06ed1f106246010f017754bdec102246029041a5afb3cdefe24600bc5b30713d001061c60984bdf61a8487f021c608cbf123c10507efe1c600293a48e289a81061460c9f9e18fae963f02146080012c1d2455fefe1460007d390727c8ff060c606b77be1b01077f020c60366fa89e07d7fefe0c60004114608efcff06046015976ac3c70a7f020460093c9e7fdbb9fefe0460000000000e9235066c50000000152a92f306645000000000098a4f02645000000011f8fac8fe6450000004f06d396d065c5000000027ebd68b025c5000001e29a60b7efe5c5000007fcc56e5f9065450000050c95123ff0254500009740c7c51b0fe54500025234481207d064c500084373e4ddae1024c5001429e560748c0fe4c50015f3966b9bf610644500418d997ccd1930244500f72d7e290ec88fe44500648f7b9e3e799063c50138d716b7a1a5f023c50457d5fc075d700fe3c5010e3d3e3267391063450099c31aff22e570234508ee6d084089a20fe34501bb901e875b841062c5029707155ba21c1022c506eec7717834e80fe2c501b308095122d81062450119ffce468bfc10224505595e1dcf3f25efe24500e3a5297214481061c507c48c6b3a5d5bf021c51060835da5bdefefe1c5002223127f78501061450c54dd19b041aff021450ec76e0d2124efefe1450013d16cd25e7ff060c5074ae819b55f57f020c506430b35c54f3fefe0c500071e11cc44fff060450192ce08a7f92ff02045010e2ec080635fefe04500000000008b91d066c400000000b4e0387066440000000004eb5f5026440000000127f9c04fe6440000003134f45b1065c4000000046850aa9025c4000001b1beb4a56fe5c400000245c62b09d0654400000dfe5f71dab0254400007b05b2897b4fe5440001b98bc5e7ef1064c40009c9d647db0bd024c4000e051cd4bb340fe4c40012101fa588ea90644400a244f2a6c4d970244400d0b5a247971f0fe44400557775bab58f1063c4042e2df111a1a87023c403eee9107cfd1e0fe3c400e6e35a4bc863106344087d3036d9b8fbf0234408297685e62c9e0fe3440176251ed0c4b81062c404f2178deef905f022c405a578d60c9e940fe2c4016022428d180410624405d8784ff3f15c10224406da557fa953afefe24400a17da40b03d01061c40acbf8109af2a81021c41108f1b89872ffefe1c40000902cbef2101061440689f14fb859c81021440e4bf69ad9c25fefe144001d698f4efc7ff060c401b5a738bc15401020c405a502b5c0ebbfefe0c400083dc80bbcbff0604400283d2c0fc56010204400dfea311b84ffefe04400000000002dccd066c300000000367dd7b0664300000000045d6a10264300000000b13008cfe64300000012a443681065c3000000065b697e1025c3000000ebc58a5cefe5c300000030baf74a30654300000ee6ca9a1bf02543000042ec3e22f64fe5430000cc116d3d85d064c30007b71ed9231b9024c30005bc482c24270fe4c30009694bddaa2490644300aee044441733302443006c92456815770fe443002e6816de46581063c3052331c291fcf3f023c3021a2b020487400fe3c3007e450461f3281063430cc4badf4ce105f023430417492811211a0fe34300c813454a4fa81062c30bb0d23211be0bf022c3021d25b7622f780fe2c300ae382cbb2e9010624306097e3d72794010224303e5048a506727efe2430039c6b74d71801061c31911e7825f8a181021c30682ff9a3a42bfefe1c300198488e7f33ff0614319efd5beecc330102143035c6e63551c5fefe143001afc51e8b03ff060c30ce100696114601020c3004d88323f897fefe0c300064fdd825d7ff0604302a0f12824ca001020430029d8dcf1bd800fe043000000000006685066c20000000007144bb066420000000001a9f6502642000000003a24efcfe642000000039d42659065c2000000043498b71025c2000000486a62dc6fe5c200000047f795cc706542000008bb8936dd702542000015a7274a740fe542000035442adadf9064c20003e1056a9cf85024c2000128a3ffee2f0fe4c20002ed68f7259d9064420068394c0db2cff02442001f9c6d7709350fe442000f690b244fc01063c2037ff5c3b2634ff023c2008eee93ce5eb80fe3c2002a7c52061fa81063420a6bb18268eacbf0234200d02c8be3afe00fe3420040a45b52bc501062c20db44ec6f001e7f022c20062d7466dac800fe2c2002fb5c77b1c1010624202bea093aece17f02242018ffe269180e00fe242000181b96c34801061c21090d9e49b23c01021c205a99e04967b000fe1c200176a802184fff0614217e122e269ed8010214207b145f50f90000fe142000f254929f07ff060c20e2f4879ff75401020c204a34c0f6411000fe0c20003159bd6be7ff060420341301702be80102042010eb58dfc89000fe0420000000000066850664100000000004012902641000000000822594fe6410000000038ee8ad065c1000000017b12e79025c100000009c237b9efe5c10000000bbd6113706541000002c7c1a86bb0254100000334203e550fe541000005cd93adb21064c1000120123913801024c100000ad24c8d940fe4c100007783e4f9b0106441002137266ab6adf024410003cd86aad7350fe4410002cceccf61b81063c1015f11fea81cf3f023c100056c744dbc100fe3c10007f4271e85301063410532a1a1537a2ff02341001147c5df93afefe341000b368cb7efc01062c109d4fb24a98667f022c10090df069a1e400fe2c100053b1c1ff6c0106241086e980dd2664ff0224103d76761de64a00fe2410005c3ba1f083ff061c1015f8ebb50fe001021c1086ded67046d000fe1c100094b13469b7ff0614109593df9e4a14010214108f1d5809970000fe1410004c96737f5fff060c10758188a8693801020c104b3aa2d2158000fe0c10000df82228ffff0604101edefd9016d0010204100fc28009e15000fe04100000000000cd07065c00000000038bd2ed025c000000000081bf0efe5c0000000004fd70d90654000000060bcbb47f0254000000009bab58f0fe5400000001504116bf064c0000024669cb9251024c0000003312a8bb1efe4c00000063710cc7610644000044557adb0e7f0244000000b99321d77efe440000035107d89b01063c0004865aa9fa5c7f023c000038b7c2c8d7fefe3c00000a2361ae6b01063400184388f8cf907f023400000c14684a7200fe3400000c4755fee801062c003f72e15374a3ff022c0008719f3d9d8400fe2c00000201ee6403ff06240054f9d583e1a5ff022400239315f90c4000fe240000157f8c4667ff061c002d9907330433ff021c0042719ffaf8d000fe1c000017287d5f07ff0614000f483977afa801021400410482ebd87000fe1400000a7a199ebfff060c001c9288f117b001020c002099e42693e000fe0c000001bf04451fff060400093c0cb991600102040006a14436758000fe04000000000081bf110253f00000000081bf10fe53f000000284ad577f024bf0000000980be6befe4bf0000145a205a8010243f000002e9a94cb40fe43f0005c8800f0cd7f023bf00002045314ec00fe3bf0033839fa444eff0233f0004f5731951a00fe33f00ae53cb75a5dff022bf00248ab53201800fe2bf012169183fb83ff0223f007454eb165a800fe23f00e73c365b067ff021bf00c359fdb55c000fe1bf00338ef73909fff0213f00b56fd3ae85000fe13f00249f6069c6001020bf005866382b74000fe0bf0011ae0b3be40010203f0011ae0b3be4000fe03f

def lR2_xm324 : List (V × ℤ) := dec7w_xm324 80 549 0xd97066cc0000000000000e7026cc00000000000c06b0664c000000000010a2f0264c000000000000d22fe64c000000000555ca9065cc00000000050c673025cc0000000001102fafe5cc000000006f01a090654c0000000011887c70254c0000000008d0e3afe54c000000030cbc445064cc000000004497c49024cc000000001e95eb2fe4cc0000000b1d3fa210644c0000000224d03550244c00000000370e8a6fe44c0000001820de481063cc00000005960a259023cc00000000390e8a6fe3cc0000002098133e10634c00000007168b3310234c0000000048003f6fe34c0000001a8350801062cc000000032a1f729022cc00000000cc450e6fe2cc0000000a513bf650624c000000034a67c270224c00000001bc2a8b2fe24c00000001b1de347061cc0000000608d52c3021cc00000002464958afe1cc00000003d6417870614c0000000417fe4870214c00000001d7e2e0afe14c00000001a5f188b060cc000000016024ba7020cc00000000eaa2022fe0cc0000000040d2b770604c0000000030a13db0204c00000000421313efe04c00000000081bf0efdfcc000000000005f0b066cb000000000000a97026cb00000000026da670664b0000000000c5ab70264b00000000010f5d6fe64b000000008b60b55065cb0000000003ea733025cb000000000f4aa7efe5cb0000000aa60fd6d0654b00000010134c6ff0254b000000029fa4b66fe54b0000004369e09c5064cb000000bbf943de3024cb00000013b0f6aaefe4cb000000eda4467410644b000003c2b022eab0244b0000004013ee51efe44b00000237bf73ee9063cb00000b0184d9c87023cb0000005c6ebde9efe3cb000003eedb1da590634b0000140e59be9df0234b0000001db676df0fe34b0000054ccab30dd062cb000016e30a5f3ff022cb00000180b538760fe2cb0000054f8ffe6190624b00000eb60ba902f0224b00000315cb0bfa8fe24b000003c76aa8225061cb000002203b71103021cb0000038ebf44d00fe1cb000001c8f41b91d0614b0000049ecf233010214b0000029791f7778fe14b0000007fa52d80d060cb00000402d1463fd020cb000001303efe6d0fe0cb0000000fe817c310604b0000016db4b7b750204b00000050962b150fe04b0000003350d114101fcb0000000970868a0fdfcb000000000010ba3066ca00000000000334f026ca000000000f1380f0664a0000000003cb4130264a0000000006b76d2fe64a00000002644c0ed065ca00000000d7d59e5025ca000000028d4dc32fe5ca000000773b2b5190654a000000a7ae4248b0254a0000001ea42eddefe54a000004e0409b081064ca000011cd9bd747b024ca00000223357305efe4ca0000106d87bbf490644a0000844eb9f710f0244a00000e939c78ae6fe44a0000090c92ebee9063ca0001f37d70e456f023ca00003567abb6566fe3ca0000502589109ef0634a00047f568a1708f0234a00007f703fc85aefe34a0000fc745794253062ca0006da65960956f022ca0000da9064e386efe2ca0001758a304051f0624a0007261363e547b0224a00011853664a812fe24a000144976d51153061ca000524dd604cd73021ca00010b93330f232fe1ca0000a9b93c002a70614a000282fa26cdca30214a0000b723589cbcefe14a000031b13138907060ca0000cb1a47f0803020ca00005421e036a8efe0ca000006497cde2970604a0000254eaea159f0204a00001710507dacefe04a00000301bc402bf01fca000002d6afebccefdfca00000000001838f066c9000000000008aaf026c900000000275485306649000000000ab837302649000000001029b2efe64900000003a81796d065c900000005438524d025c90000000ea14ccbefe5c90000023f19c2bc1065490000029b3e1208302549000001fda5902eefe54900001a6a49a5e41064c900009b05b18d387024c9000015caa4b1d1efe4c900004bddebcc3290644900072b37f630aa7024490000c5fc563b43efe4490000624c2d3cc37063c900211c87a3d776f023c900044a2bf19a93efe3c9000420b674e8d7f06349004d6d5650b791702349000e234b8f0af5efe349000aeca08f5a84f062c9005ec6d0c002e97022c9001d55144f51b3efe2c9000fb5faf7fb4b30624900297d2e46da5f3022490027e9718847e2efe249000dbebac47d833061c9002a8d55674dac5021c9002425298b5b93efe1c9000755bab0377bf06149004c7c4916c329d021490015864b19b56aefe149000234bfed81a5f060c90032a9713859271020c900080b261af3c9efe0c9000049aa3e0ff9f0604900108928da32791020490001b075f36695efe049000234ac4cad14101fc90000260f0329bbefdfc900000000001a13f066c800000000000e99f026c80000000029f49d706648000000001438baf0264800000000101d286fe64800000002a7cf707065c80000000fadf89e5025c8000000203f100b6fe5c8000005cc479a9490654800000435f1315270254800000a994442056fe5480000417a14821a9064c80002d821a8969df024c80000ab309c866e6fe4c80000459efcc387906448002a967da931b97024480005ec4090ca4d6fe4480004deb71af1e4f063c800de111f9e3fdc7023c800223fd5d053766fe3c80018d6194319b9f06348023caf46794711702348007f268cd306e56fe348003a03fd23e5877062c8030a25bab5b657f022c80132855da129326fe2c8004f8fa561bf2ef0624801a532fa2a2bec70224801ea6b95586623efe2480043e59641fced7061c801249db3c0e20f5021c8020e5fa2bc531fefe1c80023a1f8c77917706148029a8f7fd64a99102148017767ffdef7baefe148000a91a5392103f060c801e99bb861665f1020c800aaebdde5b7c8efe0c800015c2bfb7445f0604800ae665c1ab5b8102048002d03f024cb9fefe04800194e67cb4bec101fc8000538e7253bd3efdfc8000000000032247066c700000000001005f026c70000000017e6ab106647000000001bf99cf026470000000008be0cefe647000000166372df7065c70000001b2ce2d61025c70000000cf68e6befe5c70000090868816a906547000001b434843410254700001dd618b150efe547000052c67ae38d1064c7000847b9456f877024c70002fd4bf28f59efe4c700016bb4c782def06447008a3eaaac588d702447001b782531106cefe44700147e130277067063c7030640c94778faf023c70095b5bcb2d2b3efe3c70053383e01dbb4706347083f6f2a57faabf02347022b59159e3226efe34700b3fd36eb44fe7062c70badca7c6aed277022c7058fbe4f7bbb49efe2c700ec392df33435f062470656707969c2bb70224709c8568a6d67f5efe24700c297108eb52ff061c7054a413e65e7081021c70bb2bd03d5804befe1c700628dd114cd7ff061470bbd8e8a7eaaa0102147095523bfe05077efe147001c1359bd95a7f060c708c8b67e24c3b41020c704c16a96bba54fefe0c70003711ad1d01ff06047033292f5bcf8c81020470166c585005a7fefe0470079600d267028101fc7002e95e095f37fefdfc700000000006a7b7066c600000000000b82f026c600000000837cce106646000000001e072f70264600000000268bf86fe6460000002f4faf107065c60000001b6573291025c60000005862d1f18fe5c6000009183ab891106546000013bf19e10f102546000037c6a084feefe54600002d6836c7139064c6000fe2986fbd04f024c600077368196092efe4c60004e64bb5eecef0644601147063ec1884f02446004ad1ff7b22506fe446002c9b08aac04a7063c606640c0a5f5eb17023c60183f82f9ed6126fe3c600a5b33936ace4f06346124c5fb2fb207d70234605569e8e512575efe346015794e724c3fcf062c61ae9a89238a4a27022c60dd4437b5976c1efe2c601b4005438f67af062460ec8300b7aa4d3f0224619e7692bdc66b9efe2460159e3319b28d7f061c60dc1494e68f3701021c621d5448489b911efe1c600a6c09d757e87f061461e5a5d85f14dbc1021461db3cc71b31c5fefe146002c549497c46ff060c617031604ada5901020c610a41f50e57c0fefe0c60004e91f3ee8aff060460879b4b23d4df8102046055e94668ee3dfefe04601445d9b545770101fc600c25fc893af1fefdfc6000000000089f8f066c50000000000053cf026c500000000b26f4b90664500000000193bbc7026450000000076eac7efe64500000037b6f7f67065c50000000c6b5eb91025c5000000dd8c924c0fe5c5000006298a2ae8106545000027091a96a390254500004bfe82c33defe54500000885248d4cf064c500149b3390a1c87024c5000ad3223e7f6befe4c5000704f063ee0c706445016877a5540260702445007a766fae6cd7efe44500385d8db4dea87063c508f18f8993c82e7023c50264575f488bb3efe3c500caa98872d0d3f063451beeab1d365bf070234507aad9d99f179defe345019b5cf970ba23f062c52e1a7087e59021f022c51322afdd3d6803efe2c501fbdfb7ffc8b3f06245221c44eec5024df0224525d092d20a92a3efe245018192e9881097f061c50905f6ad6fad541021c536b9c6d42e4107efe1c500aca3ad3ed8bff061452871a05fcb4be810214535c0e90ac9d77fefe145002841b99ff4bff060c522717d8f4884381020c52171e85bb6eb7fefe0c500036c3350e73ff060450d6b53adfdc9401020450bd6ff1515833fefe0450212da6161ada0101fc501d08e8914127fefdfc5000000000065347066c40000000000015f7026c4000000007d9782506644000000000fefcbf0264400000000a8ab852fe64400000026d15be47065c40000000462ca3b3025c4000001045b863d4fe5c4000002d2b79b4e906544000029eb90f25410254400004ab3d6cbadafe544000019044bfcebb064c400121b35f5f8877024c4000940ec41e3132fe4c4000566cacbe8f97064440138c284c03c25b02444007a1cdfb4526fefe444002a459c77845af063c408bddf33d7658d7023c40241c0378e0bc0efe3c400979eccf6f6f2f063441fc9deab639325f0234405e86f31b6136defe34401307261f20e5ff062c43fef73c63109f1f022c40ca97354210c21efe2c4016c2a93bc0083f062444600e626c9cebbf022441b55e2a700c37fefe2440101f21e5753eff061c41ebebadf611d87f021c430654b27d01457efe1c4006384775a348ff061440f73a679664b4810214439266bb5732e1fefe144000fa9c30a1cbff060c41a43b329b755101020c428fca73780611fefe0c4000044c4bb20c01060440c7765d6294ee01020441027b96ab7b2ffefe044022224ce2e6b40101fc402b078ba2f977fefdfc400000000002778b066c3000000000000287026c3000000002ea71d9066430000000006faf9702643000000007ef0a96fe6430000000ed9caa1b065c300000009b097eab025c3000000ad34b3c40fe5c3000000cb0f8332d0654300001b755c684e1025430000311da928146fe54300000bbdb3ba123064c3000a8ae56f7ec03024c3000467221ae78aefe4c30002341a1a3ed4f0644300b2e7b73fcc5fb0244300483190c1cd3eefe4430011e038551d8ff063c3061760192c3003f023c30121ca7f91639defe3c30041418a51af6ff063431b0d554836a317f023430136856496ba77efe34300810dcd43a097f062c3427adadc6af203f022c300eed07778b5700fe2c3009053b708361ff062435e929978505127f02243019a27849729ffefe24300556001e2833ff061c34ba0c967e700e7f021c311571676f1d17fefe1c300115c0305f6bff061431af7a3a554ca3ff0214321deeb6e2771ffefe1430005c7e0deafc01060c30384db7ec8e1401020c31ec8598cf80fffefe0c3000292a011b30010604305eb38afd8a7401020430de57557e760ffefe04301598dd5e88d80101fc302869fdd3dd9ffefdfc3000000000006683066c2000000000734551066420000000001dc453026420000000031e19a2fe6420000000259c6e43065c200000005d5ac153025c20000003efd72edcfe5c200000014db38af90654200000ae72c5c67d0254200001312a86cc4efe54200000146ac147a7064c20003d922b656a13024c20000ee8566e5a4efe4c2000061950e342b70644200408e4ea4fb89f0244200169311f82808efe442000382bc911627f063c202f1d1ac0f8f1bf023c20024c88ddb7080efe3c2000d1053c951c7f063420ff41cba7c03cbf0234201a937e53ad5a00fe342001782b1a3ad8ff062c22d7555ecc4f70ff022c2079d1149b0f3b00fe2c200127b4494fbcff062424aaefc325f2ef7f022420c68321a19c3200fe2420001e4262a9fc01061c248889c03cd52eff021c2059b66befc1ae00fe1c2000e2abef94e00106142279f8502ddba3ff021420888fdd81c72ffefe14200097a60ef1b801060c20998ac2123e43ff020c20d80d4540f27ffefe0c200021a296fdc801060420071f91a8b44801020420757c3714dfcffefe042007b20a9aa3d00101fc20177ea4f4150ffefdfc200000000000668306641000000000039aa30264100000000081bf0efe6410000000007ca8bd065c100000001aa26e5b025c100000009e474d00fe5c10000000311a587f06541000002650664cad0254100000365808e96efe5410000004dd5bc4a1064c10000c7b80b6a9cf024c10000030ab8a52e0fe4c1000000689fa221f06441000d358e53d592f02441000252e5f3d195efe441000014fd9650e7f063c100e346b43df5d7f023c1001d3432ea55240fe3c1000006cb00117ff0634105a54f5b6b0887f0234101534a41cbfa800fe3410001b693a5a1401062c111acde4e5fa8b7f022c104d52aec6664800fe2c100065e7fef4b801062411f6b852e2fe23ff022410870d7ca9a1dc00fe241000a7d01557cc01061c121550d8459fe5ff021c106f30c7de057800fe1c1000925cfc4340010614114c78f15e6613ff0214100d2090e2ffb000fe141000421c59e0a001060c106d63daab2057ff020c10302d1ecf25dffefe0c10000c391de3e0010604100c3afcd62a0fff02041022cfa58e105ffefe0410012f1552de200101fc1007bc24ea33bffefdfc100000000000cd09065c00000000030a13db025c0000000001037e20fe5c0000000000ef785706540000000383a55c510254000000012f960e6efe540000000048b4fe41064c00000106bdfe974f024c0000005c9c9bf0b0fe4c000000037990d9a1064400001268eaaa7abf024400000437d8ca8a00fe4400000080909f1301063c0001fdd27aea6a3f023c0000a0841baa54c0fe3c000004194cabc9010634000e2b6a1127d07f02340004dea984c05e00fe3400000f193f3ce001062c002ef5f80935acff022c001083f184564e00fe2c00001ec895697401062400575f47d82131ff0224001d67e314f11000fe2400002536b2b48801061c006147f06cf17fff021c001b9e4b9fc0b800fe1c00001aa685e9480106140040a0e671ba47ff0214000a2e2465011000fe1400000a7a199ec001060c0017b6e546c7dfff020c00039ad850b48ffefe0c000001bf0445200106040003b5a936da1fff020400046b82cef8fffefe0400011ae0b3be3ffefdfc0

def lR3_xm324 : List (V × ℤ) := dec7w_xm324 80 615 0x1adb066cd000000000001adb026cd0000000000023c10664d0000000000023c10264d0000000000665ed065cd0000000000665ed025cd00000000019d6cd0654d00000000019d6cd0254d0000000001cdf41064cd0000000001cdf41024cd0000000003770130644d0000000003770130244d000000000d0c44b063cd000000000d0c44b023cd00000000104b7e30634d00000000104b7e30234d0000000007b0807062cd0000000007b0807022cd0000000003109810624d0000000003109810224d0000000005eab21061cd0000000005eab21021cd0000000003195e50614d0000000003195e50214d0000000000b38f5060cd0000000000b38f5020cd00000000000d0190604d00000000000d0190204d00000000000a773066cc00000000000a773026cc00000000022de030664c00000000011736b0264c000000000115ce0fe64c00000000025fd91065cc00000000012c2f9025cc000000000123daafe5cc000000008b5aeed0654c000000004565f050254c000000004549876fe54c000000029425865064cc0000000148e4435024cc0000000148bfdfafe4cc00000004bfd7ee50644c000000025d4962d0244c000000025d86a4efe44c000000011034f79063cc0000000084062c9023cc0000000084efda6fe3cc0000000b5bb48cf0634c00000005b39de2b0234c00000005b2dedc0fe34c0000001712d30bf062cc0000000b90e22c7022cc0000000b9246758fe2cc00000016794e8a30624c0000000b44923370224c0000000b4716610fe24c0000000c3856e47061cc00000006233c3ab021cc0000000621f7c04fe1cc000000036f94c730614c00000001bd342d30214c00000001b76da78fe14c000000004dafe8f060cc000000002a0176f020cc0000000024941f4fe0cc000000000968e7d0604c00000000037a8490204c0000000005e7c9efe04c00000000003e03f01fcc00000000003e03efdfcc000000000017ca3066cb000000000017ca3026cb000000000d51d9f0664b0000000006a6f4f0264b0000000006a5c2cfe64b0000000141bf777065cb00000000a0e69af025cb00000000a0de7d0fe5cb000000002e029ad0654b00000000004e5cf0254b000000000031284fe54b0000004963a9581064cb000000241b5515d024cb000000241b0490efe4cb000001c3df995310644b000000e0b14dc010244b000000e0aed1ab6fe44b0000054e69cded5063cb000002a7a0bcd29023cb000002a79b470cefe3cb0000098e49237990634b000004ce3d017510234b000004ce3a72f16fe34b00000aea087988d062cb0000058447fb1b1022cb000005845316dbefe2cb000007d941f20550624b000003fd585b2110224b000003fd7103172fe24b00000343c277cd5061cb000001ac13eb5a9021cb000001ac29aa86efe1cb0000008c359a4010614b00000049388b8e50214b0000004940033aafe14b00000015b00d8c7060cb0000000a9bbbea3020cb0000000a9d3dc30fe0cb000000091a760570604b000000049cbda470204b000000049ec7ec0fe04b000000000044a9101fcb000000000044a90fdfcb00000000000e97b066ca00000000000e97b026ca000000001dad40b0664a000000000ed1cf30264a000000000ed03d8fe64a00000008461f6ef065ca0000000421c4fc3025ca0000000421c25dcfe5ca0000005b2d0a45f0654a0000002e1a6f3d70254a0000002e19890e0fe54a000000304b9791b064ca0000002d1460d87024ca0000002d1461f30fe4ca00000be078b63b90644a0000057a11b177d0244a00000579d6aceaefe44a000046321a74a99063ca000021cbb585595023ca000021ca3442836fe3ca0000cb0040ffa4d0634a0000630cd845ff90234a0000630812ccc0efe34a000165867b43555062ca0000af5a8aa981d022ca0000af517ca57eefe2ca000198a958dea910624a0000c8e788125c10224a0000c8dca2a1b06fe24a00013201e3591a5061ca000096bb011ed2d021ca000096b2bf1ddb2fe1ca00009156690fab10614a000047ccd5fd9ed0214a000047c9350a54efe14a000027cf3ba3519060ca000013c327b94d5020ca000013c27fef62efe0ca000004cbf2022490604a000002660e62f450204a0000026626adadefe04a0000000005a923f01fca0000000005a923efdfca0000000000203f9066c90000000000203f9026c9000000000cc9e7706649000000000661a4b026490000000006640fcfe64900000018fa9cdc3065c90000000c775448b025c90000000c772ea70fe5c90000026f81c8e2306549000001381ed3c03025490000013817a8880fe54900000d1774ec12f064c9000007042a9a63b024c900000703df798a0fe4c90000023f8f496c106449000005ab0a91cc302449000005aadeb3c08fe4490000ecec6d9b175063c9000053b201b87a9023c9000053a80c7a2befe3c90003d8998e222e506349000191514307f410234900019113f161a0efe34900085be1bf47769062c90003a295a14337d022c90003a1dc935648efe2c9000b4f3fe1b1dd506249000523528273d8d02249000521fe09d2642fe2490009e33d0649dfd061c90004a220342bb49021c90004a0898f46b5efe1c90005756e1c74f990614900029c7486dcc090214900029b3663172fefe1490001bc64f45aafd060c90000d7177c4e1b5020c90000d679a2d47fefe0c900003e282b1ec650604900001e3c6d09b610204900001e0f41c44aefe04900000002d7f452101fc900000002d7f4520fdfc900000000003cfd1066c800000000003cfd1026c8000000004d52069066480000000026b1c790264800000000268489efe6480000002fd31854b065c800000017df5db9f025c800000017df26ad8fe5c80000073ff35dc27065480000039c379ed33025480000039c216b460fe54800003ea3f7b13db064c8000020964cd2423024c80000209434d1028fe4c800009bbd61455cf06448000071ef8ece8a702448000071e42c3bb40fe4480000c1ff6768d45063c80000a8f3094b00b023c80000a8f3f25f098fe3c80008335d79d31e906348000094f143154cd0234800009421133741efe348001760257a19725062c800050adc32bfd05022c80005075aa69de66fe2c80025d6545adf7d506248000b5a2550bcf4d02248000b523edfb873efe24800264acfb777231061c8000ddb7992131c1021c8000dd05acd8681efe1c80017f8f055a2b85061480009ca9472792f1021480009c06e9fef70efe14800087fa76cc8afd060c80003c430358362d020c80003be5441c179efe0c800014e23183148d0604800009ce9dd534fd0204800009af6c50dbeefe048000000247ec4b3101fc8000000247ec4b30fdfc8000000000009cc1066c7000000000009cc1026c700000000c41f6f506647000000006300edd026470000000060ea886fe647000000418b48827065c700000020c7d55bb025c700000020c5f75e0fe5c700000c0651dcfef06547000005f5094f0f302547000005f4de854b8fe547000094d0d31cc13064c700004c7435e73db024c700004c6d9af8d00fe4c7000230312d65083064470001759ea892c470244700017565e47e558fe44700026b56c21e9cb063c70004c83c1ad5c17023c70004c7a675d7040fe3c70007bb3b83f9c5106347000ad805da7566302347000ad8893b61e58fe347002568f233aee39062c7000dca846048517022c7000dd1822fae180fe2c7004bb85791f18f50624700045fa13f24c2702247000474653221170fe2470058e8f494594f5061c7000b938d92c3605021c7000b7084436064efe1c7003e228177222710614700106d5bbeaced102147001048128e3b34efe1470017f5f5d292539060c70008c95e4ec58f9020c70008b0aa7a0fd8efe0c70003ed95a8358e9060470001c4370393ccd020470001baec07a4ceefe047000000c1f0b705101fc7000000c1f0b7050fdfc7000000000049b6b066c6000000000049b6b026c600000000e8847f9066460000000079d0a9902646000000006ea294efe646000000415a839b7065c600000020d530637025c600000020cac18e8fe5c600000c0b009ff4f06546000005eae766c6702546000005eab352520fe5460000d8db390aee3064c600006ed5b5f0187024c600006eca1477f30fe4c60003ff2fbf284a706446000282f361a33ab0244600028266c52f6e0fe4460008061036d8527063c6000aa95316a8f47023c6000aa7212e07748fe3c60001175c3c87ac3063460021483d634e9f702346002144f51891df0fe34600247c06131a72d062c600406cc789e491b022c600406ffe0f92760fe2c60063fa183e6629d0624600459055fb30ecf022460045a9dbb3587a0fe2460087f1a1b9378d5061c600215bd58a73baf021c600219651c63cf30fe1c6006829b0800f441061460004271faab59e1021460003db3d12af3cefe146002ac9a92d2aa7d060c6000ac689dd8db9d020c6000a8c0a04760befe0c6000756f183fb365060460003223454953c902046000309533df64defe0460000023fa68df6101fc60000023fa68df60fdfc60000000000643fb066c50000000000643fb026c5000000009cf644d0664500000000606371902645000000003cc7cd6fe6450000002d3ce2453065c500000016ee33fbf025c500000016cb7a9a0fe5c50000076e31a9a6b065450000039729c83df02545000003970bb2d70fe5450000d123e55c387064c500006b0ea1d47f7024c500006b0241055e0fe4c50004aab539e23df064450002b69b1521453024450002b5c5f830c08fe445000c072ef21561b063c5000d272665d3383023c5000d22fada60580fe3c5000c1bcbec1a91f06345003086844676a030234500307c1c201c400fe345001436f9abedce1062c5006fb4cafa7745b022c5006fa77e7cfe010fe2c5005a2e526c672dd062450094f2c880703b7022450094f5379d433f0fe245008d4d285edbf61061c5006acbeefac42c7021c5006af971a6c9110fe1c5007488c8f410e2106145001e91d8e6e85c702145001ee92d9d2bfb0fe145003218468e68945060c50004d7cd68b044d020c5000484b0ebafcfefe0c50008dabbddd70750604500038e4194564dd02045000365685a953eefe045000004228263b7101fc5000004228263b70fdfc500000000004745f066c400000000004745f026c4000000003a9500d066440000000041187d102644000000000633a80fe6440000001441e36df065c40000000a7a7cf3f025c40000000a33e1e54fe5c4000002c780c3657065440000014af3bb5a7025440000014b0bb3328fe5440000886e4a9f08f064c40000466d8f518cb024c40000466562ec104fe4c40003c498189a77b064440001fc5179b150b024440001fb7c13f7390fe444000b94b7f078897063c4000a1cfa2feae97023c4000a17ff11ef5c0fe3c40010fa8fa6690b70634400291477f74b45702344002904c92166ab0fe344000139001b4d21d062c4006a72c1a7b30ab022c4006a52c2459c440fe2c40034f46182d2a010624400a178ab10946270224400a1525bd20ab80fe2440061c70f44bc0e1061c4008871d880a8367021c40088692107aaa10fe1c400561a615351a7d0614400374332a42cfbb021440037715ec81b480fe144002651f785d536d060c40003f5f9616bceb020c400043b563570880fe0c40006e7f895e5c9d06044000294d258731c10204400026abc69afe0efe044000004e5f97093101fc4000004e5f970930fdfc40000000000269d7066c30000000000269d7026c30000000009bfe3d066430000000033a5dcd026430000000029b216cfe64300000005858ad5b065c30000000309b87d7025c300000002aca4490fe5c30000009a5e2589b06543000000419e1b8330254300000041e51e9e4fe54300003acd4b353af064c300001ec3913da3f024c300001ec0291d9e0fe4c300021cb5e3d8e17064430001034224d6a6b02443000102b1905e2c0fe4430007a96d22b0303063c300050faf744762b023c300050ba45487e70fe3c3000e23a3eaa2c0b063430014f22471cd373023430014e36d0dfcc00fe34300099113068d827062c3003add72c134d2f022c3003ab97bfeb9fe0fe2c3000ea4f1506f2d9062430062daa3e52133b0224300629fce4a98490fe2430028388ca9131f9061c3005dc20dd11f6e3021c3005d8be416ffd00fe1c300274b59c72f55106143002cca6088b3f2302143002cbf6db84c980fe1430012481018c90ed060c30006a904b91ebfb020c30006c5190ae1d10fe0c300035bf2d185bb9060430001277065657390204300010cfdaac00aefe043000003be660f29101fc3000003be660f290fdfc3000000000011f03066c2000000000011f03026c2000000000029ed90664200000000290cd35026420000000028cf428fe64200000000f70f26b065c200000000a92229b025c200000000576ab3cfe5c200000011f88b89b06542000000063a7527b02542000000068629fb0fe54200000f4759d8287064c200000819fe585b3024c2000008190311580fe4c20000c2d562d2ce30644200005852f1ea5af02442000058121caf540fe442000354e2d74fa93063c20001a929e88215f023c20001a6e538edd00fe3c20007ae5c9deebf30634200065489846f4530234200064b5afc6bc10fe34200099e9f0699d73062c20012293c88c8cb7022c2001210dbff96830fe2c20003f0e91e2a063062420020f2ab94c351b022420020c58ce927ca0fe2420005a8c03033649061c200226d3d8af9417021c2002237f9ddc0da0fe1c20008daee7f2c33506142001287fb72ab8d3021420012674ed943a20fe1420004bf45daeb76d060c20003983cb1dcd0f020c200039657c862ec0fe0c20000ec7a740f9bd06042000049573c37325020420000405b2e06aaefe042000001c7c04bb2101fc2000001c7c04bb20fdfc2000000000005053066c1000000000005053026c10000000000016db066410000000016b0f05026410000000016ada8cfe6410000000020a933b065c100000000271c163025c100000000063641efe5c100000000fc3012706541000000003e0b01f02541000000006a2b4c0fe541000001d215661f3064c1000000f8ad7e583024c1000000f86ce0fb0fe4c1000024b9656854b06441000010bb23a4f2702441000010a99cc00d0fe4410000d22604e9ee3063c1000055cf8545b9b023c1000054fb4ee67d0fe3c1000279f6e008ceb06341000118321b71283023410001147253d6750fe34100046b060c1ec9b062c10002c479d013d0b022c10002b9feefc0cd0fe2c100048bf25337e6b062410004ff427e02b1b022410004eac631b79d0fe241000249a923fd84b061c10005971b4e24c7f021c100057c4e80aa890fe1c10000182b00c69ab0614100035836cd0d8270214100034370b18e4e0fe141000061c90eabc75060c10000c7164caafcf020c10000c00d73ec230fe0c100001bf039516dd060410000076de6fb459020410000068a3b3a4aefe0410000007a2464e1101fc10000007a2464e10fdfc10000000000004ff066c00000000000004ff026c00000000000005150664000000000065b4650264000000000065aa50fe640000000000006ab3065c0000000000654567025c000000000064d09efe5c00000000021091eb06540000000000a31fd7025400000000016d63d0fe54000000000641c4e1064c0000000003770639024c00000000044fe6defe4c0000001dce1cffaf06440000000f675083a702440000000f44c942d0fe44000001465a4daad3063c0000007eb034d7ab023c0000007c17c1d7f0fe3c000005a0d49e5f130634000001985f3890e702340000018a1a53be90fe3400000d15d7cfec5b062c000002ab51752633022c0000027f163705b0fe2c0000115b5bae61af0624000002cb8a92605b022400000271e4063170fe2400000d2b5498386b061c00000258044ed5ef021c000001e05d87dcb0fe1c0000054d01adff7b0614000001909c5d68ab02140000012dd7a0e030fe14000000df81b36fd3060c000000854c0bf947020c0000005a3615cdb0fe0c000000000000c9090604000000027ee2c2cf0204000000027ee2c2cefe0400000000decb919101fc00000000decb9190fdfc00000000000654010263f000000000065400fe63f000000000066d4f025bf000000000066d4efe5bf000000000054cc10253f000000000054cc0fe53f000000000087bcf024bf000000000087bcefe4bf0000000000c2e810243f0000000000c2e80fe43f000000011db5bbf023bf000000011db5bbefe3bf0000000b2e7b4af0233f0000000b2e7b4aefe33f0000002da5f1caf022bf0000002da5f1caefe2bf00000063886778f0223f00000063886778efe23f0000007f47db53f021bf0000007f47db53efe1bf00000061f28774f0213f00000061f28774efe13f0000002b55e070f020bf0000002b55e070efe0bf00000008ca4b7af0203f00000008ca4b7aefe03f000000000fe6e1f01fbf000000000fe6e1efdfbf

set_option maxRecDepth 100000 in
theorem identZ_xm324 : single 0 cD_xm324 * toL (lH (-324) 34 31) * toL lh_xm324 ^ 2 =
      (toL (lG (-324)) * toL lh_xm324 * th px (toL lR1_xm324) - toL lR1_xm324 * th px (toL (lG (-324)) * toL lh_xm324)) +
      (toL (lG (-324)) * toL lh_xm324 * th py (toL lR2_xm324) - toL lR2_xm324 * th py (toL (lG (-324)) * toL lh_xm324)) +
      (toL (lG (-324)) * toL lh_xm324 * th pz (toL lR3_xm324) - toL lR3_xm324 * th pz (toL (lG (-324)) * toL lh_xm324)) :=
  ident_of_kron cD_xm324 (lH (-324) 34 31) lh_xm324 (lG (-324)) lR1_xm324 lR2_xm324 lR3_xm324 (-1,-1,-1) (13,13,1) 43 43
    (2 ^ 137) (by norm_num) 1893 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem ctdiv_xm324 (p s m : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ cD_xm324.natAbs * (2125764 : ℤ).natAbs)
    (hdvd : p ^ s ∣ m + 2) : (p : ℤ) ^ s ∣ ct (toL (lG (-324)) ^ m * toL (lH (-324) 34 31) : L ℤ) :=
  ctdiv_of (lG (-324)) (lH (-324) 34 31) cD_xm324 (2125764) (12,0,0) (1,-1,0) 1 13 lh_xm324 lr_xm324 lR1_xm324 lR2_xm324 lR3_xm324
    identZ_xm324 rfl (by norm_num [wtf]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) p s m hp hpc hdvd

/-- Row x = -324 at every prime not dividing x (every prime of `D c = 2125764` divides x). -/
theorem row_xm324 : ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ -324 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((34 * k + 31 : ℕ) : ℤ) * OMA.S_oeis_a202750.row (-324) k := by
  intro p n r hp hpx _ hn
  have hbad : ¬ p ∣ cD_xm324.natAbs * (2125764 : ℤ).natAbs :=
    not_dvd_bad (-324) p (cD_xm324.natAbs * (2125764 : ℤ).natAbs) 12 hp hpx (by decide +kernel)
  exact local_of_ctdiv (-324) 34 31 p hp (fun s m hs => ctdiv_xm324 p s m hp hbad hs) n r hn

end A202750

theorem result : OMA.R_oeis_a202750_R1_H4_R1.H2 := by
  unfold OMA.R_oeis_a202750_R1_H4_R1.H2
  exact A202750.row_xm324

end Child1

-- Adapted from proofs/oeis-a202750.R1.H4.R1.H3.lean.
namespace Child2

-- Step oeis-a202750.R1.H4.R1.H3. Credit: @MK-Henry

/-! Rows x = x1296 of step R1.H4.R1.H3 at the primes not dividing x.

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

-- ===== AData_x1296 =====
/-! Row x = 1296 (A = 130, B = 121): certificate data generated by gen/gen_row.py from cert_x1296.json.
`D = 1` ({}), corner (12, 0, 0) with weight (1, -1, 0) and coefficient -514147280633856; lists encoded as natural
numbers (`dec`, 116 bits per entry). -/

namespace A202750
open AddMonoidAlgebra

def decE7w_x1296 (e : ℕ) : V × ℤ :=
  ((((e % 128 : ℕ) : ℤ) - 64, (((e / 128) % 128 : ℕ) : ℤ) - 64, (((e / 16384) % 128 : ℕ) : ℤ) - 64),
    if (e / 2097152) % 2 = 0 then (((e / 2097152) / 2 : ℕ) : ℤ) else -((((e / 2097152) / 2 : ℕ) : ℤ) + 1))

def dec7w_x1296 (w : ℕ) : ℕ → ℕ → List (V × ℤ)
  | 0, _ => []
  | k+1, N => decE7w_x1296 (N % 2 ^ w) :: dec7w_x1296 w k (N / 2 ^ w)

def cD_x1296 : ℤ := 1

def lr_x1296 : List (V × ℤ) := dec7w_x1296 116 165 0x1b6663c050264000000000000008a91fd6632f025c000000000000013d599df7c2f02540000000000001c020b23a1aff024c000000000000f39f526ab8f7f0244000000000003f02e98fd5f5ff023c00000000000a152e6a26171ff02340000000000119c42be0806fff022c00000000001580502bd51fbff02240000000000120d74175676fff021c000000000009e81148d42afff021400000000000330e1b3765ffff020c0000000000000000245b971110263f00000000000022672e0bedff025bf00000000004820bf66a2adc10253f0000000000fa814bd5f8b2ff024bf000000000286ef8ed71937ff0243f0000000016e85abbc3d3e001023bf0000000065f413978a8188010233f00000000b2b56ea11351e001022bf00000000a0762acf57abd0010223f0000000042a33afcd6a80001021bf00000000012fd069830e3fff0213f000000000b3404114d8affff020bf0000000002e9429ad9f5ffff0203f0000000000000056c67cb9110263e0000000000018366f47175bf025be0000000000d7a17d2baa7aff0253e00000000b4e22b6a023d20ff024be000000047b2b61b22d5609010243e000000179e194d061d127801023be0000000dcdd84ed5da6320010233e00000052dc94abb9351edfff022be000000c4511e52215b314fff0223e000000c549d52bf474d1bfff021be000000686f292ea698c6ffff0213e0000001c4911178fdd70ffff020be000000030e29dfa30c44ffff0203e00000000000002ad1ffb27010263d00000000000f07aa6232a8ff025bd0000000003895725285ae2ff0253d00000004743879320c754001024bd000000404ac2a61eeeb414010243d00000146237d06166ede5fff023bd000009627d85bce019fd9fff0233d000012be89912f9bfce1ffff022bd00000cfea77fa7b9647b7fff0223d000004f54505a9983a6f0001021bd00000d03925ac2a92f9d00010213d0000075b8c25e6c752600001020bd0000016de3b81c294fb400010203d00000000000009c99832c1810263c000000000043edafd4fe89ff025bc00000000135792c103457d010253c00000017ed283ecc624c1c01024bc0000013c30be194cec79d3ff0243c000040470938625db0347fff023bc000191520f3da12ced7a1fff0233c00048cc8733e3e1075207fff022bc0007a6144687db85f623ffff0223c0007f63b336927645dcdffff021bc00051a21b6ac091602faffff0213c0001daabdfbb966e8e93ffff020bc00004b1a78df13fca183ffff0203c000000000000161ad89312010263b0000000000b0f10965abffff025bb0000000066fb59db481a48010253b0000000f4d3c76f623d06001024bb0000091e70c11f38f9fabfff0243b0001903ea1a89be3a8b3ffff023bb000aee227ae4a3d4cea0ffff0233b0023943cd9c92c80517bffff022bb0042468feb6cac0f629dffff0223b004b36d654f6f83acbbfffff021bb0033a73e70e97bf7d737ffff0213b0013cb9af8865dff249fffff020bb000341ce9b646fd5607fffff0203b0000000000002194471d46010263a00000000012e0715d1e847ff025ba00000000c224ee84400aa0010253a00000050c8ae38a11268dfff024ba0000120cc33d50eb14fb9fff0243a00048ae725a95c75295effff023ba0023c3bb977498fbfe0bffff0233a007eab52b841e92c6843ffff022ba00fbec581119cab954bdffff0223a012d289f88867ebc8dc7ffff021ba00d7a02b657427893fdfffff0213a005576d5db6ea62b82dfffff020ba000e73b4fcaa5aa274dfffff0203a00000000000022648c3d1001026390000000001641338de89dfff025b900000000b7713f4a2a9e600102539000000c3c9d01c288fe7ffff024b900000c243a2ad82765377fff024390007a7c15b4b9c03f2d3ffff023b900437620c9c78963a34bffff0233901009587683b07c7debfffff022b9021acbac054785823ebfffff0223902a107db246f1c5194dfffff021b901f3c777baed0547459fffff0213900cc431cfaef540d9bffffff020b90023739ca182e4087d7fffff0203900000000000016ab3c016401026380000000001226d38f3762fff025b80000000051a10546a339f00102538000000c6698845b7a5127fff024b80000055c7c9149f3863f0001024380007facb371df650742dffff023b8004e4f94caeb63729205ffff02338013e9f9bb51e29a2ed9fffff022b802c12fc3f0f5be5c752bffff022380397ef430810a6bc14efffff021b802c486272ccdcfd9938fffff02138012aaf98362c5d6ceb7fffff020b8003539e57aed0c3d3a7fffff0203800000000000008a446c3d0010263700000000009cef0dcda9ffff025b700000000031ab99b18bdc001025370000006967dd752bd7f2ffff024b700000cde57f345e264040001024370005189b4849147b3d9fffff023b700380c5e69065e8ef177ffff0233700f591f61e39adfce61fffff022b7024008fb167b76e0f7efffff022370313f5c8c64bc23343ffffff021b702772145dd1bae9aee3fffff021370112de9f7c699305caffffff020b7003255a21082983a21ffffff02037000000000000017179149001026360000000000327dc7eb5dbfff025b6000000000b0d68aa677effff025360000001c8a83737b44b0ffff024b60000071bb2e8ba52b4110001024360001d26df11aa0d01987ffff023b6001764f39f791eafa05fffff0233600711cd27137781b70dfffff022b6011d68a9b43170ca14cfffff02236019ceedf6d9d425329bfffff021b601599c9c140302240affffff02136009be1fad7d204f8c0ffffff020b6001d5d1972f43307ccffffff020360000000000074e74f818ffff025b500000000031502411942ffff0253500000003161d21cd013fffff024b500000154b8ea76ab9fe4000102435000044fa7000c813685fffff023b50004dd83dde7f91ee59fffff02335001bcda7cca389c8e1ffffff022b5004dda9735f22c58107fffff022350078ec3aa7fc684a80ffffff021b5006a813e140ee28f82ffffff021350031e75ed2555f831fffffff020b50009ae3a5b2b95b05bffffff020350000000000074e74f818ffff025340000000002daa5b0e9c3ffff024b400000003086d45cc40a3ffff0243400000173f76d4d72bac00001023b400004dff5f4c6915d65fffff023340002a743d438eb1c6e7fffff022b40008d72df4ec1b53c17fffff02234000f1dfce371c2448bffffff021b4000e26bdbf1d6c6060ffffff021340006ea29aed5fd34d3ffffff020b400016208562acc3dc3ffffff02034

def lh_x1296 : List (V × ℤ) := lmul [((12,0,0), 1)] (((0,0,0), -0x1d39d3e064000) :: lr_x1296)

def lR1_x1296 : List (V × ℤ) := dec7w_x1296 116 604 0x507cc504bd066cd000000000000000a46656817026cd0000000000000ac656d49bcd0664d00000000000045b3905606a50264d0000000000000120fd1f5ef1065cd000000000000d0a1c7b04ea9025cd000000000002ca1ec8d13d050654d00000000000f728e7872a5fd0254d00000000001289510e3a2dc1064cd000000000083d270296d6191024cd00000000003345cac848acb10644d00000000022d4ceee897c3610244d00000000004b47904bc4c701063cd0000000005ca5b0076542181023cd00000000001dcebfa2dc91810634d000000000aad413e4adc5b810234d00000000008bb6a0fca4bfff062cd000000000e0b905532b48c01022cd000000000170d9ac11a7b1ff0624d000000000d15ee32ad264c010224d0000000001cbc5afaea91fff061cd00000000085daf56a3006001021cd000000000145e27284e41bff0614d000000000374a2740e00cc010214d00000000007db55a2e1e7fff060cd0000000000d1f18aaab9b001020cd0000000000148ca8f9c64fff0604d0000000000155828aa19a0010204d00000000000000bb49d0c6ad066cc0000000000000017e8be0e77026cc00000000000274ea851dd93b0664c0000000000013fd04c772a950264c00000000000197ef855c60d6fe64c000000000065c9090ee98a8f065cc00000000025d312ea42728c3025cc00000000001781b9da9b2284fe5cc0000000002cfa5ef4e5defcd0654c000000000633cab70bbf00910254c000000000019aa57046718b0fe54c00000000049c43d931709adf064cc0000000006eb7c8f9655c281024cc00000000012e2849e2ba2f10fe4cc00000000495791e46459332f0644c00000001143f4e0b791850bf0244c0000000014021bed4458fe00fe44c0000000084499a2653faf6ff063cc00000004994d010e93d6ca7f023cc0000000061a8dd19afa0e380fe3cc0000000039cfaeefac8b94810634c00000008abe0283c3bd65dff0234c00000000f98edd3eeff60e00fe34c00000001c628b893ab26dc01062cc0000000904c74ac7b4951fff022cc000000018bb92051fda22600fe2cc00000002630787a5fdeb52010624c000000052df91ee89ad9c3ff0224c000000019e0d80905a337800fe24c0000000171c344c05cd64001061cc0000000143ded5a127c9a3ff021cc000000012129c1fd174d2400fe1cc000000004f5d72e81abdec010614c000000002dc419cbedb150010214c00000000836175f2cae07000fe14c00000000113aa665090e9fff060cc0000000028bd0f0cb6000001020cc00000000243ea4e780609000fe0cc00000000084497fc7eca2fff0604c000000000561be5c6927c0010204c0000000005411ccedc400000fe04c000000000015eb5ee84affff01fcc0000000000491091b0fa0000fdfcc00000000000010593df1bbe1066cb00000000000002164944fcbf026cb00000000000b191a2d764d090664b00000000000d8e94abff30f10264b000000000003b53ca1971a36fe64b0000000007bb6709ac66afed065cb00000000050ca3ac4d7b8f85025cb000000000d88638993456894fe5cb000000012c8cdc7b9927a9d50654b000000064c67e413b5351b590254b00000000dbe522f57ef1e3cefe54b0000000da5a991166d2b1e7f064cb0000002495a3da2b05e5386f024cb00000000228cec49da2c74aefe4cb0000001f3e976ea3ba89476f0644b000000c5dfec6baaf4a05adf0244b0000000f38b1e80efd4ced00fe44b0000005a7505b2d3567fab81063cb0000000baea41c50efe4a57f023cb000000164fa9c17b17970d80fe3cb000001500d19949d5886ab810634b00000520e421039c6d12fd010234b0000004cc8c6b6e2c77aa1fefe34b0000013b42cc2b23700dac01062cb00000c65d703020de6a96e01022cb0000012fcfc37df5bc7961fefe2cb0000004098b0d2d9584111ff0624b00000e6ef768ee349f64ec010224b000001d6a5a7627cb18947fefe24b000001436ce12fc8e14fa3ff061cb00000994cf19d2fa0d81a401021cb00000199015445e534674bfefe1cb000000eee32659fb51330bff0614b000003a1638431572b7dd8010214b000000d25470d2f0cac00ffefe14b0000004acdc57608c62a3fff060cb000000b32346c935eec19001020cb0000003c21106e3147db2ffefe0cb00000008a005d04e1785efff0604b0000000bd5bf6c043be120010204b0000000734077246496cfffefe04b0000000008d1b32f762cffff01fcb000000001d65aa9e34960000fdfcb0000000000008db7500222f1066ca000000000000121766cf405f026ca00000000002a0829caebb3b10664a0000000000860ab871df13b90264a000000000052dc22ee96a2befe64a00000000202a68c67546e963065ca000000002022aba08b1246c1025ca00000000282359555985a2defe5ca0000000978cd1fed895426a30654a00000022b57c0544ad7ba85f0254a0000001f534c4453bf5a607efe54a0000008ca518c5756a36fadf064ca000002f2a789871ed41570bf024ca0000020fc48f425391243c00fe4ca000005080fcf0bee70fd96b10644a000010cf1e82d308525cc2810244a00000319a32210ffc70fce00fe44a0000198f36d7ec738dba5381063ca000081d930ad313404596f01023ca0000225747590d0bf6020dfefe3ca00001fee13532bc492176e810634a0001044d64d2b4cccb224c010234a0000802da04afe4b4bcdfffefe34a0000095d0f8c9832c8258fff062ca00006cb054c0391e24fef801022ca0000aac95b232e0d49b61ffefe2ca00002d6a631711681753bdff0624a000150e7016a510422ae37ff0224a00004025de9de6b198793ffefe24a0000146fb1d19dab06a4d3ff061ca00025893271383048b789fff021ca00004b981188e35b4766e000fe1ca000010534cd468ee96423c010614a0001b9d37e2a216e863a5fff0214a00006252fb2342d957c88000fe14a0000109c5ca56d4b960ce001060ca0000a07ff9b0b7c11dc8bfff020ca00002bac90084ef946460000fe0ca000003fc78a00a399da830010604a000017c4a4c23e4174727fff0204a000007587a82e4b33a520000fe04a00000009333966b9b2b0ffff01fca0000001eaabf566afe4e0000fdfca00000000000249cbd06daf81066c90000000000004ac8511372ff026c900000000007cf22e68f8a9df0664900000000029634e6e24b60c1026490000000002ce43160f98235efe64900000000e24a7787dbfd8c1f065c900000000b71dcaa0019dc68f025c9000000003f7dfa82e26505eefe5c900000029f0d0220a02ed9ebf06549000000f1be277dc311cda79f02549000000d917093c9d6c1ddc00fe549000003ddd93edbecb2d29d81064c9000011d3dd66b453cf02a801024c900000537ea04134ced89f1c0fe4c90000ac185a4ba21c81bc41010644900018fbefb213ee85cb992810244900009008bbf162c9867308fefe44900037a64907b2871c585d801063c90007188445fe290e869eaf01023c90002d1fbb286d65fad74dffefe3c900078b92ef8ddc42ee3c4001063490014d9f19628f513e9583401023490002c459b0b6e72bcbefcffefe34900072ffb1df5fb55beb30001062c90034373dc0f3d17b4ff78001022c90008aa151367ec41bcce2800fe2c900009451afc3c5d1da3c9fff062490060dc697b4721955433700102249001b392740ef75b9b1c88000fe2490008b838500585ab5fc35fff061c900732047698608207e4ed001021c90020bf2e3cff2c68df635000fe1c900093292d078e3ac68e53fff06149005193fcf1e6e7c45cc060010214900141b7837f1c20167910000fe1490004549ce08ff40d449d7fff060c9001f6cfc89c1a950b8100001020c90005fa7527fbcdb129a3c000fe0c90000cf35637d99025618ffff06049000519f45e4691c1db7a800102049000087b1f85eb1f377370000fe0490000044080aab592ca4d000101fc900000e2c578e5d3ea255fffefdfc9000000000005daf0b451d481066c8000000000000bf5aa4a2f4ff026c80000000002b2cafd7c289e7f0664800000000079f4a567de93b4102648000000000b99004587d60afefe64800000000fd95dbc2a11f004f065c800000004f24ab8ca9baa007f025c800000005302cf2a457cd4480fe5c80000000833cacb9ac7ecdaf106548000000ca8cb92eec6721247f0254800000413a0cb1d73d879a300fe5480000204ddb9ff1fe33437a81064c800008686bda7e8f8f9234301024c800006d8a6f46a194b91249fefe4c80004b249079db0da9392fac106448000886ece23ada3853f5ec0102448000a873a9d096963ab8b5bfefe448001b4dd8fc54b417c6a5ce01063c8000f7f7c519e24738eace001023c8002696f96bf8360dde92effefe3c800440526642886fd9321fa010634800282d96b99ca8773dec100102348000f4ee58b8b0be8b0195ffefe348004caf7a69e688e8ce91a001062c8013bfff7c0d7853059a4a001022c800a89178d61601bf0a314000fe2c8000556fb8404aa13bc4908010624803de0f85dd10e5823cc6c001022480191b0a8c5883c0de4bc8000fe2480058578fa7a1191269f48fff061c805d584d7ed693b14a7ed8001021c801a094bec09e9d9b98988000fe1c800681705ad5bc8130a508fff0614804b2688103e28206095b80010214800e2141f00d21bc769130000fe1480033caf2b21a1322de2c7fff060c801f3adcea7c83696a6b30001020c80043460b70d9430353f60000fe0c80009fc4f88fde2bea5ab3fff0604800532fd6bbf8e1002f14000102048000e55c6fce701e6e3c40000fe0480000dd05bf74e779f56fffff01fc80002e0bdd385ae4132200000fdfc800000000000a3926d1602801066c70000000000014e1abe220fff026c700000000047de635172decff06647000000000f02c7db39a2480102647000000001dad1b07b45b9cfefe64700000001b66d2daa312d0981065c70000000c96a785b94eef637f025c700000015824e6da6fec6f380fe5c70000010d996ea37e1369708106547000004b739aa2a4feaf17801025470000012bc6262e14d7cb4300fe547000056a7bb447e14d593fc01064c70000f0ffd65eedd1a9a6ff01024c70001f7dab9fea199f49993fefe4c70010161ef5c090a47ee8f20106447002096b0669b2a38889a440102447003a7231027fbb38150993fefe4470067b9b1ce329b76d0367001063c7001069cd357572a79f098401023c700f26249288a6b7e689787fefe3c70117cf8b57231dc7f892b00106347004b198af5700a0783ae3fff0234700e9ad4399ead29fd706dffefe3470150ab054ff5957318520001062c7039e943cefbd6be7fcb8a001022c7021227959036c9a5faa78000fe2c7001cee59dcaf54aadafbc0010624710520c59366f4e4110b480010224705eed2b327f2574e7d4f8000fe247019c4f5fff33848a15007fff061c71bc64da4c9547727dd640001021c705e5b581ae974d6f85c28000fe1c701f52ecbe0d509b832cb7fff0614717dd8ad3f700978e3e2c00010214702ddbbba0c4e2c04260b0000fe14700fe943cce7a6a7fe0dbffff060c70a53c0955c3504cafc970001020c700f32d3c6ee5f400a61c0000fe0c70031ce821ba99971081dffff0604701ba3d726a145917f8f40001020470071c13bd2f5accefcec0000fe047000aa6bb3cca8b76060bffff01fc70023811acaa3263414280000fdfc700000000000c7aaecd95ca01066c600000000000197d4f41e03ff026c60000000003001f851a4e6dff066460000000014d787e95851c801026460000000033d08e66a1028ffefe6460000000566cdd5e8a870e681065c60000001252b10438db7553ff025c6000000264e2e602bdc395800fe5c600000239be0bf0a797d286810654600000f461ed7652792068001025460000121c69a4ac39f0793ffefe546000070ecb35b3dff8bd05401064c600003920cf79f0e08376b7ff024c60002e1b08f04137579f38ffefe4c60020edecd1e9decf108142010644600648ea5832c8529e96250010244600a9d6bc0c3db9f65df67ffefe44600e79b040bdad704350bd001063c60074d11eba11088bb0b86001023c6032b26fb9087b8a2ee943ffefe3c60292bf506f16d561eeb2f0010634601a90193221037a7428dffff02346048e3fb9e282e225ee89fffefe346032e7c82f8828476e6750001062c603cf9c52b2baee3dd5ef0001022c601547674406ffaf5506e0000fe2c60021b06e4f799db7d238c0010624620728475a49a75de3a4e000102246091e80336621a4b0dcc80000fe246046d56678f971ae1ff637fff061c640759c947fd93a0af0900001021c60763007470ea0121eb900000fe1c605654f021de7ea70fa057fff061463c0ad5125281798a7620000102146016a06df820dc7d1e9e00000fe14602c57bc3ed7690eddbc3ffff060c61b3b07ef2e2638eba4080001020c600d2e8e9eb48b4bd30b00000fe0c6008c5a958cdf4040c9adffff060460486c256c150b8096b5000010204601bd0ff03ce56037c3000000fe0460035208ac82c5f67801fffff01fc600b11723f093e8ae55c00000fdfc600000000000a79e5c3774c01066c5000000000001565eb176b7ff026c500000000006ffccdca48e801066450000000014b03d00b668d80102645000000003f3faafa910223fefe64500000005db0d78ebcd49d801065c5000000114f644f97feff51ff025c50000002539e0126da1d1d600fe5c50000024ed50483983cb0000106545000015d6332c777a1867a001025450000276390c7fd4c1a225ffefe545000042aa4c08ab87a45ae001064c500031961243e08eb2a049fff024c500004177a200899304efd7fefe4c5002b3eab823ae6748cd6c0010644500d98e77f0d661bfbfe5100102445012dee19e11517c541575ffefe4450146c9ee88c6e906e5fc8001063c501ce5b508531ade743aba001023c5062b3ca7c584f523f1fdfffefe3c503c437c114f4abd976c70001063450427440a9837f1708108ffff023450a058b9bc9f31587e5c1fffefe34504aaac282a65c42f01e20001062c508cc0c10a9e6c342004dffff022c501e4e4875c84f7d9fea0fffefe2c5004d3fd606a0e6e3f4fbffff0624514b3b28efa061b2a71ba00010224506cd5334ae5096e844900000fe24507d7acdcb11e740b125fffff061c548ae7b9ae9a640b2b5aa0001021c5027557ceba8f297464b1fffefe1c5096f62a96976e2fac26fffff061455142ff687d7509b321f00001021450b630d3e50d151615d7ffffefe14504e09dac1aa4c60816bfffff060c52808f96bcb24a5eac9800001020c50326934b078b04a74d17fffefe0c500f967fdeffad3c4157fffff060450677e2a49be41d2ba3d0000102045041016b771a3c64a78a00000fe0450095b5f4da87bc00d71fffff01fc501f309302dc472ad77c00000fdfc5000000000005bf9902348c01066c4000000000000bbdd109f37ff026c400000000020faf51b1d0a40106644000000000e6ec0bc3cf7c80102644000000003518b57e4d0477fefe6440000000343272aeec3296201065c40000000b72c54cac6a0d63ff025c400000014197d719ef2bdf400fe5c400000164d91457e3e15486010654400001212525b6336f24bb001025440000264ffc3399c2850c2ffefe544000003d87d33e34d8a548fff064c40004f9b3856889cae1605fff024c40003e58df6b8bea878465000fe4c40024fa73174aca27942518010644401311209d5fbfa7926ab4001024440157cee0cddc7fe7ff8f7ffefe4440128b1e4309e89f8369c4001063c40349830ab2ad91e417008001023c4072f57a781e8c758df347ffefe3c4038209e2fdd276fed916400106344077e2db3ffabbc28f629ffff023440a67bfd28a8097426ef5fffefe344043e55583dc6b10ec8bc0001062c422d03beac39e7ec52df3ffff022c4025436b270a1eb61b0fe0000fe2c40120dfef64b997e16fe2ffff062442087c210e62dab468dffffff0224409b910544092d0f930080000fe2440940c56dcc4430c16565ffff061c4147c7b0a5286f1fbfe9c0001021c40df615ba6ce75dfb582bfffefe1c40ae1e3c07ab7cae62e29ffff0614436d04e64dac4690d03f00001021441e17c5bb39db8ff78a6ffffefe14405a53f9b8c396ca008efffff060c420d1adc17e69fe5cf2200001020c40a9d774619e60305a42ffffefe0c4012343ad3829fe8fb427ffff0604404bceaeb5809fbd79840000102044062a692aaf8583547e800000fe044010a0886554fd0d127ffffff01fc40376c7151c5f62b930000000fdfc4000000000001d9fe38b9a001066c30000000000003c827f123fff026c300000000015a10356144c801066430000000006b9ec8c276cf00102643000000001d228658ebf0f7fefe64300000000f5d51db280d67c01065c300000005b28fe9c8cb358bff025c30000000557f462338167b400fe5c3000000845684e75bcb912401065430000090d4d837f11a19db80102543000013a1bb63112b0b356ffefe54300001d623b0bc82d29533fff064c3000408b7bfa402afe6e84fff024c30004b0d16e276e462e5a1000fe4c30013ff0629fecc02fdf8500106443010df0e5c51aaf77f11a20010244300f7f86926631d56437e7ffefe44300a93c1b2367757c3c1d8001063c30349f04074fdb31c9ef80001023c304deb6c5b783d810c65f7ffefe3c30208ff9cb212ec11dd8980010634308cae28307bcc2187a16ffff0234303290ad552d512e2f98dfffefe343024e6b65ab08e2a736340001062c330effd7d88fb793078c5ffff022c310a974510230196f4dc60000fe2c3018b3b67b61c405fbe29ffff0624349ed631a9f12e89ac213ffff02243198a3e38eb23217e2c680000fe2430741b2a82ef515abaa53ffff061c32662122ddc2fe72fab9bffff021c3089f0efecca1697eee0bfffefe1c3084aaa75b7b002e8e83bffff0614308aee679be4ef3cd28b80001021432381cd28a823036e6baffffefe143044ee4dcf27687d7e5ffffff060c30d150ddcd66149be48b00001020c30f0b21c5556fc720e46ffffefe0c300e026af61be1ba9702fffff0604300cd9c50488390c1ac2000010204306497eb7221df244bf800000fe0430136ae96a24eed66157fffff01fc3040b9b4b725c6ca99d000000fdfc300000000000043d53ac67001066c200000000000008a8d67b5fff026c200000000005e727050dd3001066420000000001e0e91ee6c188010264200000000096258f1a0e43ffefe6420000000022e137c342517c01065c2000000023878cebd1b23ffff025c2000000008b36cf4722c56000fe5c20000001e40cff48be344bc01065420000029f380a470a2827600102542000004f360de6471c0ab7ffefe5420000100ec3fdf0aa25265fff064c20001d7f7756742084145bfff024c200026117afc54d652a5d0000fe4c200063b1e80dab83c92cf300106442009143ffce29889f6c30800102442006a1e3d3eb36b34f005fffefe4420037da70424d659bd29f8001063c201f045ed0a54a361e6db0001023c201b4095c85de334acb2dfffefe3c200ad7d87e30136d4839280010634205ad9142bdf56f25334bffff02342035b6dcff8b296736ba00000fe34200a62e02aeec5489c1c00001062c221b1f6bc89cdab76ffa7ffff022c218135cc664e9f2728d400000fe2c2011d2bd91753189dcf0dffff0624238a3a217c76bf363f6e7ffff02242232802a5a9cdef0cfcc00000fe24203a4ad42215e8e8cb673ffff061c22803fcc6a07cbc7352dfffff021c206231c7a93725d9020200000fe1c2040763289923ea8ddb63ffff06142085d4ceaabb73f70709fffff0214216d634091ebc324a167ffffefe1420217f13aeba20af3cc9fffff060c20145102d45d7aa5d86400001020c20c0f426929abab1890fffffefe0c2006dcfdbb3b96485f34fffff06042015453ed389b4f1a727fffff02042044f70a85c83161f1e000000fe04200ef18328a6461c5ccffffff01fc2031cfb5322a3f09356000000fdfc200000000000871fe8252a0010664100000000003ccc0c8232000102641000000000157cc80a8365ffefe6410000000001e77ecbed47a001065c1000000009dd5d75b71ddcfff025c1000000002fc8d82726429000fe5c10000000390bb86ae7b9a8001065410000005e18d2093f4d5be00102541000000610fbdd39c1fc5fffefe541000002fc85b82f91a41f7fff064c1000073932d02cf7f5e5affff024c10000837df844e19f06a3c000fe4c10000db63751cf0aa9a98000106441002b3e2c97483f6e3a468001024410016d5af89b598fd6ae0fffefe441000881a088f7d25654b00001063c100b10f89d6a735b16cbf0001023c10031dd0713f0862633bffffefe3c1001a4dfb11885bcc9038000106341015bd5c5c7ebaa4cdd1bffff02341036be93b82202c165df00000fe341000bb13f3b82fdd2a6e00001062c1099d8b7f5704403542dfffff022c10ff0734602d04bf630e80000fe2c1006c1c72f432f69d447fffff062410fdcc65a27d4bac64f4fffff0224118754be494e8e6ec8e800000fe241010fd3a91950eef7789fffff061c109e01d553418121d8a6fffff021c10a4a21b81ce6510be9d00000fe1c101223e97ff1ee3171dffffff0614100f316c85bb58ecd7e1fffff0214107ce6168721614c0c8fffffefe1410096ab9e9529133ed67fffff060c100453eeb61c7812719000001020c105a896bcf4ad4dbcba3ffffefe0c1001f1dbb92c2f36db9ffffff0604100fc7b8fd1126328a17fffff0204101eb1855a56ed0fa5f000000fe041007521fb6a5f5a287affffff01fc1018671460d3dd7319a000000fdfc1000000000007f7514e7ecfff065c000000000160d8ecc6212ffff025c00000000016f2675b2e840000fe5c000000000044a7502f3120fff0654000000002e2a44521724480010254000000009360b639421150000fe5400000000329e34cb273937fff064c000000bbfffe5beb0621cffff024c0000006c302e7d12d7ab40000fe4c00000005dfada20f25c1ec0010644000055c8f207253f4838c00010244000016f9320ed61223a0bfffefe44000002d5adb7b2228701e0001063c000271eb5497473f2e7800001023c000026595cb9a79e522000000fe3c0000075f72b426c38a99a000106340005300ef3e75d8b073f00001023400110c400f29ea36e93e00000fe340000300f4449a8964f91fffff062c000952873716af2bb5ba00001022c004fd043b8396af545c800000fe2c000110c227588491796f7ffff0624001d0c237d8fed1be4e800001022400862ef996d1e983ecb800000fe240002306f452612c2f0b0fffff061c0037eef06c2679d0f2d000001021c004d4a3057a88201588000000fe1c000241167731266abdd8fffff06140030b8dada9c477ebf4800001021400123064a6265e878b2fffffefe1400012b05b53909650ea7fffff060c000ddd91f0c40945af3000001020c00172924a631789e37bfffffefe0c00003e3b772585e6db73fffff06040003cda9ff8286491d3ffffff020400080e623bebb3f98d4000000fe040002130c8140325ca5fffffff01fc0006ea29aed5fd34d40000000fdfc000000000119c17e9f440ffff0253f00000000178bd6f388910000fe53f000000054519a3b5e01d0001024bf000000089ef447130f5e0000fe4bf00000a3a9cf3dfac28b7ffff0243f000006cef74cc15f662c0000fe43f0004dcbc061594abbe540001023bf0001d71701fbcba3b157fffefe3bf002ba90ca9acd679bee000010233f00158251fa17008781e00000fe33f00a5bbeadbb0d2d0eae00001022bf0091214f23e7d6a42e400000fe2bf015820d294595550bc0000010223f011d0bf55101c903fe800000fe23f019a72899311a26f67800001021bf00c95c90855671b46b000000fe1bf010c215baee0d290b30000010213f00031d4d3e5dbfd90efffffefe13f004c37d2c8202a36d5000001020bf0027ccffba69865c01fffffefe0bf0002c410ac55987b87ffffff0203f000f365bb3d6c6a76c000000fe03f00042619028064b94bffffff01fbf000dd4535dabfa69a8000000fdfbf

def lR2_x1296 : List (V × ℤ) := dec7w_x1296 116 604 0x1b6663c05066cd000000000000000db331e021026cd00000000000008a76970272b0664d000000000000453b4b81395f0264d0000000000001c7eb9b5df5f065cd000000000000e3f5cdaefaff025cd000000000001d3f64c19972f0654d00000000000e9fb260ccb97f0254d000000000010fa15d8e5aa7f064cd000000000087d0aec72d53ff024cd00000000004e3cdeb681857f0644d000000000271e6f5b40c2bff0244d0000000000e055d0323767ff063cd000000000702ae8191bb3fff023cd0000000001bb171282e1e1ff0634d000000000dd8b894170f0fff0234d000000000271c92e9dd26bff062cd00000000138e4974ee935fff022cd000000000278dc4432b96bff0624d0000000013c6e22195cb5fff0224d0000000001bf585602aa1fff061cd000000000dfac2b01550ffff021cd0000000000d18f2fc4a8afff0614d00000000068c797e25457fff0214d00000000003a5c902f7effff060cd0000000001d2e4817bf7ffff020cd0000000000074e74f818ffff0604d00000000003a73a7c0c7ffff0204d00000000000000599e5c6d53066cc000000000000001a72d26c01026cc0000000000000723cd4cdcd50664c00000000000154bd61d4375f0264c0000000000000573af7910bcfe64c000000000063abe2d72ac98d065cc00000000025dbdafdc75a829025cc00000000001b8cf8ac0cb512fe5cc0000000000a5c238beb0cceb0654c00000000058c262b60d0dfb70254c00000000005ab7713a02229efe54c000000000068af4f92d7487f064cc0000000015eea37bbce1735f024cc0000000005d1cd1c457851cefe4cc00000000348eb3a3170411d10644c00000000eb9261cca742e8a10244c00000000360c2b8d8329cd7efe44c00000000f41b2a89e8b78b81063cc000000053f69e9be765ca001023cc00000000f913c9070658027efe3cc00000001ff82453f7847ab810634c0000000c87e35d2ccca661010234c00000002ca3131cfde6417fefe34c0000000252ec404457b57801062cc00000011a94694af211efc01022cc00000005829e73eead1e7dfefe2cc000000017b8d4d216a4bc2010624c0000001082624d125233d4010224c00000007c83f7b6870e5d3fefe24c000000005b17d3c14b35bc01061cc0000000b1012e2fdac502801021cc00000007dec53d1d7c4ed3fefe1cc0000000024fe901d18d64bff0614c00000005b6892922a30d28010214c00000005902a39d27b9bdffefe14c000000001dfb0a6dcefdbfff060cc0000000253c911a0b596a001020cc000000029b26d91315084ffefe0cc0000000005daca768cc12fff0604c00000000aa19f46dff3220010204c00000000b9ccaf073550fffefe04c0000000017f2215919ef000101fcc000000001742c661d796fffefdfcc0000000000000042a0625771066cb000000000000031344006b11026cb00000000000030df6551fb490664b00000000000e7ecc63f70b9b0264b000000000001a62835218794fe64b0000000003c11337c22b470f065cb0000000004b7c07180ffa3c7025cb00000000009e4fefc6ea189afe5cb000000013bbcf61c0bfb3d270654b000000066669398f01bcd0e70254b00000000b1ea5863f2c843a0fe54b00000006d450c832462454a1064cb00000023e2650f97f120a301024cb00000001f0938bfc6dc23d2efe4cb000000300ccffb1bff7bede10644b000001010bf29491b780ca210244b0000000b9d2c4597b366c77efe44b00000034429ff02a7b6fc001063cb00000118b388b1f5b0eead01023cb000000228a8debe0d0e7f380fe3cb000000a97fbf7a16a5b2c6ff0634b000003d7f898620feeb7feff0234b00000106833ee86ad4d84800fe34b0000024b5a507a8a6dccbbff062cb00000dd2710b6c38577eafff022cb000002655087f48e75353e00fe2cb0000032e07412adea753c3ff0624b00001486a6cb4c6b0cbe3fff0224b000002f1656fe4d4a7374400fe24b000002761eacfc5c2601efff061cb000011b786f99b4b3e1587ff021cb000001ffde675a57474e4400fe1cb0000011c9e01997ed37967ff0614b00000987f24bb5c4073327ff0214b00000099c2c4e795f647e000fe14b0000004646b5a5e10f13dfff060cb0000032b841105e0bdfaffff020cb0000001680b282d2f3a4affefe0cb0000000758946ecb3b6a1fff0604b00000099adf0b2a4262c5fff0204b0000001db6270ce0abf5fffefe04b0000000caf453177e6efffff01fcb000000063d8c7b1e2a35fffefdfcb0000000000000a7a029395cf066ca00000000000018689eb34901026ca00000000002cf4f7c2e9404f0664a00000000008e77171112c80f0264a000000000002ab4c99ccee00fe64a000000000ebc940c85def33b065ca0000000014c9f0a01a6ac75f025ca00000000106e32ea0095f1befe5ca0000000e48d4d62df5aa75550654a0000001f84b97d7afe2f62810254a00000001497d68825fe2ae80fe54a000000747bd7a5ae23460f21064ca0000033c1feed3ba62126ec1024ca000001475e823aebccbd73befe4ca00000425ab27f1de5305a7ef0644a000012d7de12ed561f8d03ff0244a000006804cbe9826b86e0b00fe44a00001ecf382aa9db10f09f7f063ca00009b1c39cb21c90ab6ecff023ca000032eb11d40cf6d9b18500fe3ca00004baea2610b5808fff47f0634a0001500bbcdfedd39365b7ff0234a00004c7131581b53f731f000fe34a0000529c03394614f16b97ff062ca0000ba1478d1ed6e535637ff022ca000059270c850e5b0b0447fefe2ca0000144d2cf4606eb6beb9ff0624a0001825100096a8506cb90010224a0001afdf59c2c023b2115ffefe24a00002dd8d525e141f8723401061ca0003261994d6952e381dc001021ca00026d6a1674bcd1224b5ffefe1ca000033778b767f54cf5974010614a000299b328ce75587e8b00010214a0001da79a41ebd7db2fd7ffefe14a000016187327fd719a9f6001060ca00011bdac2b310018058c001020ca0000cceba3829eaf7e0fbffefe0ca000003962063f3053c3290010604a00003af74ccd35c1e80400010204a00002ebb5b0f21911c54fffefe04a00000437aecbaf5eccb7000101fca000004486dc10d2e3912fffefdfca0000000000006be00e0e1fbf066c90000000000005c3f8b2730d1026c90000000000a22c7e31ff135f066490000000002a164d4cfd728cf02649000000000053b019138a9590fe6490000000072e13d23a297a5d1065c900000000e1c60add1694aae1025c90000000024b3d269042ec2d0fe5c90000003461f3ba13f7a49fb106549000000c8085ba0fea4f9736102549000000195bc21c9f2ec46b80fe549000003f97a6454eab36349ff064c9000009ddb8271976a0a9727f024c9000001be41226bde59fd41befe4c90000acb6174e14a3d05f9c3f064490001ff256ecc4e7307ced37f02449000067c3d60c592d1b8cf600fe4490004a756017d9cad59e609ff063c9000f43f649cb6fb889f649ff023c90000814065551b0ef844fe00fe3c9000f7467563262c6a67645ff06349003ee64f7caaf2b507783bff02349000602a904325b2d50fc5ffefe349001ea36185d1a8e0c9c73fff062c900a6db07a67176ad1a955fff022c90015c4a4f9d18c5b1756a7fefe2c900272514a100fa26ee9257ff062490126963456fa06b24172dfff02249001d294cf1907028d51daffefe2490020cb895c2c2a4f45672fff061c901597e54a088a28873b35fff021c9000c5b8c1289dfdead3baffefe1c900118236a45c70cbd3894fff06149010800afe9deb1cb876f9fff02149000a8771f971bca9d93a8000fe14900056c32a685a3e70b4dffff060c9007d84cd341ec25525bc7fff020c9000f34c40939346a7ef44000fe0c90000be383ff842a41ff03fff0604900217a71370179a3e3b17fff020490006fbe0b1f6bfabeacc0000fe0490003ca05c252396367cdffff01fc900012b24a2038d1a9ef00000fdfc9000000000001a90d776b51ff066c8000000000000d9d0daba7be1026c80000000000964cd5645ccaff0664800000000074dbcaac00771ff0264800000000028336583717f580fe64800000001d20b3bc6865f5bd1065c800000004be30ffe95dcb3881025c8000000002196838f50ba0f7efe5c80000002ec8c4f5595efa83ef065480000005ddd68939ee4267501025480000010167ac38f1883c05fefe548000016157794c080befdc57f064c8000073f33d8fdd8864128aff024c8000013f8f10afe0aadb05700fe4c80003f3f55589263264a1a8bf06448000762f7c079534096897fff0244800016ceca5c62334b5eb1c00fe448001ecc06eea1e45ffdb35dff063c8002f37d86083cba70ade5bff023c8001564b49fe04311e7645bfefe3c8007224b6a8e3f8a3bb44d9ff0634800abfa536f7e2435c434dfff0234800bf38e9164415e4b2757ffefe34800f8d967e6d3a034b8a03fff062c80166e8c51b09587fa1693fff022c802894d6c0045575afb045ffefe2c80157fe2be7a1902f0be4c7ff06248016de24452aaa169477affff0224804d666aaf1f106ccede6fffefe2480132a9b1f5539cd4b411efff061c800050b9bc58f3e6adb0e0001021c805cdcb9ef7a3c9bacd8bfffefe1c800ab7f8d0ac7f8c6b2506fff0614801b9be68f5036ba4c8a9000102148048832ca460ac204f841fffefe1480036de951e159203a8f67fff060c801e4df223374518051a10001020c802435c1a84ac292062f0fffefe0c80007ad35d437f73a21f2bfff0604800e4b11ac41d9c093c1000010204800a9b65369bda94ba283fffefe0480029da200e8162b03ef4000101fc8001656e52a5f549a206bfffefdfc8000000000003e49282e288ff066c70000000000015ff1c0929741026c7000000000073f17d91d2080106647000000000d83ac485687e47f02647000000000919bd07bb8a6b80fe64700000001c3728f0a5d9ae901065c70000000a21f63cb799ed0b01025c7000000054a9e5bbaba6b1e7efe5c7000001970f6358d0e715c7ff0654700000443aec7a53cb26d2cff0254700000339605c110404d2a7fefe5470000209442c9323da15487ff064c7000118bf1d42b943d0b89dff024c70000bb4ddabf0da21bb15200fe4c7000ae5d03c35a77dc5cf87ff064470005b0384d845343764193ff0244700070c11e5df53aeb716d000fe447005fa0c2c008b27bf5a51fff063c70028a405df081de419d2e7ff023c7006925129e1677e30a85dffefe3c7017d690722df6c5ef15dffff06347009b1132bbb4e6496a585fff0234703b4ebb12eb39cdf5c757ffefe347036bfde32d502c46d1b3ffff062c70083e3cb3ae837301bbd0001022c70cfb33f451825b5319ff3ffefe2c704e9a381b1b2f2ec0092ffff0624708d5b7a7c79893174b6000010224719da07a577fa310002727ffefe247048031daf663826668e6ffff061c7186fb76a68dd4ea23e200001021c720acc4928ede0e04732c7ffefe1c70290de1963d651cf45f7ffff06147215ff47e40ce9898a8b30001021471b08d0a8ca13a6aa837ffffefe14700d4e955dc81729b2f67ffff060c7193d90a12387cf222dda0001020c70e55494f3e019a37c21dfffefe0c7001e085fbc0a9b9ed347ffff060470a25a4082da6b107bddc0001020470472f388eff3b474ea5ffffefe04701b31b63838f67df8e38000101fc7009e030fa5c05fc1666ffffefdfc70000000000060fe9ead1abff066c60000000000018ad620dd2d81026c600000000010907a5a9eac401066460000000011af6ab3ef0a29ff0264600000000147232f05d386c00fe6460000000145753452d134ee7f065c60000000bc1816d5e2040d401025c60000000f8e814d232a7c9bfefe5c6000002970f9392a0d3c6007f0654600000b3a876caf6a850527ff0254600000173bd0f539061592000fe5460000016a4b1f71be02286bff064c60000ba02ba680baf825f7fff024c60002164b37ea668d98b0e800fe4c6001172f698f635f9600c29ff0644600103a06d24d7d08e8d7a00102446002032c49a37157c39bc2000fe44600a7cf52ba3b7798018bcfff063c60026ea44da9d8fd9e6e15fff023c6006d98915f5def675c819ffefe3c602bb31bd9019c693ac97afff0634602be529e912918fc2b25ffff02346066e9edeaaedb04c63effffefe3460670ec27f38429cb1f3fffff062c604a4af9bbbaf87a3d5c47fff022c618837a0f1be7af7302fcfffefe2c6096713442698c5390c35bfff062460d78b0dcb19862c728ce00010224632171fa61027ce25cc37fffefe24608b382aed7eea64289d47fff061c63c31450d3e371bbfec900001021c63fc99e4ab9c1d0be8dd7fffefe1c604fc91631543405af4747fff061465f0f941abd184591bd4800010214634f5b5c9fd99a799cf1ffffefe146019e6f017b1200937a53ffff060c64d6f9814832017c44c700001020c61c474d4ee90438dac017fffefe0c6003a62a41de47117abf9ffff0604620a21400253136c7e72000010204608e897a97cdee4ef435ffffefe04605a7abdb09c4534dfd20000101fc60143efc15532dff50b1ffffefdfc6000000000006534a8359e7ff066c50000000000012ba2d320df01026c50000000000349966136b2c010664500000000109ae74c229f6dff02645000000001ef6478e79cb0600fe64500000003cc570265c47785ff065c500000007cfa10cfa44e0ac01025c500000013db53ce91125f21fefe5c5000001be198011bde2f501ff0654500000d4d18d9403b945aabff0254500000f2cf70e682088cbf000fe5450000280d748f872a025e9001064c50001273176b83bdfbdcbc001024c5000240a1a71162e8cddd1800fe4c500110fe7760e1cacdcfc87ff064450024bb92f1b7b15aa3a87001024450055f69094d301ea435a4000fe44500ab0eb52548573f37903fff063c500c71eb204ac5be0f335bfff023c5012acc45222de39b52ca4000fe3c502cc01849255870d54b3bfff063450a0e774d540e119c30e07fff0234500e5f3bda164e74c2277fffefe345068b9e12061400279e85ffff062c51ddaf8e7f5329ed00fdcffff022c50c02b54e83e80cfba416fffefe2c5096968c5b728e12d2deaffff0624519eccfba1c176fbeb0cbffff022451c870a47886f9594abb1fffefe2450887ff5ce8438f6cae75ffff061c525f27739cffcc4378bf40001021c5232bc04857f5f77562b1fffefe1c504c42771012274ee6a01ffff061456edfacf91c3e6bd380b40001021451a0288f9a9953aab266ffffefe145018078a76e94dd8d39afffff060c56d0fe502f727aa54cf200001020c50bf59eedb8e300189ca7fffefe0c500345961000820b96a87ffff0604532b6a9345b91f4dda330000102045034f70cbf5035239ff7ffffefe045095e518fbc4671790fc0000101fc50071ea5b76bfcb9618fffffefdfc50000000000043ae1926c8bff066c400000000000090de037c1a01026c400000000009cfd4b5fa6a3ff06644000000000af4a2584e005fff02644000000001fa7645817dbec00fe64400000002fe0510ab3e5195ff065c400000002d299cd0da809f801025c40000000bf01af26d91c903fefe5c4000000470ca37551f0b5b5ff065440000089a0ef26d2ff6a897ff025440000164108d0ec0e9a8ce000fe54400002633107512abbb965001064c40002a6f342ec56c214286001024c400001531c8cfb671ecfbd000fe4c40009b4aeeb0e4678d7ebf7ff0644400175f86fb5537c1ee8ca001024440085e023a14e8f00e2fb0000fe444005a5708236da95f3c49bfff063c4014014b724be6b6024e47fff023c403a87eddedbae34e4e230000fe3c40151bb4019223ff42bdc3fff063440d1dce6ed28e2d986022ffff023440ab7ddaa928bf69376000000fe34402a81d55fc2b2b790303ffff062c42cc616ef7aebf4054f89ffff022c412b039bb1acfe3adc8be0000fe2c4031e260595ced179edf0ffff062444420aca1469b213cb5abffff0224419bcd0c8c1c8fb4a60ec0000fe244021c5c500bdbb9b9d8cdffff061c41edaf1396d6522174637ffff021c4213870b4cc0211f5060c0000fe1c400bb52ea86bb63ee18c5ffff061442d08458f49c9bd7ae648000102144230c3a40104399d123200000fe1440012987d7a87e5577b4fffff060c448efa1c3e82f70d425a00001020c4185ab567fc43142d1a500000fe0c40003a62a9a6a81a7b24800010604428720b4e8aaf4854f620000102044096ba9f43a8bc52e67800000fe044084200e0ac007a936c80000101fc401869530bf667f2264800000fdfc4000000000001a199ea095fff066c300000000000027a4f9facc01026c300000000007222cc760447ff066430000000004ccd1e318775bff026430000000014d7b7bd0c3d3400fe6430000000103fc6ad59750ffff065c3000000008338172cbe469801025c300000001dde35bda00d3fbfefe5c30000003b2e8bd7677306280106543000002eff2f9fbba3c0327ff0254300000ec2bb2bba49ade0a000fe54300000b8efb9def0610cde001064c300023a531b9f83b91e708001024c30001b8d370698ac84f352ffefe4c3000286183c8930606e135fff0644300059e33d183803c1e63dfff024430079d0121cd379eebbf08000fe44300084c6ad86993d9b18dffff063c30050507b21027e983915ffff023c30405245c98331cebb2518000fe3c3002dbb394acad9dd28f70001063430323695e5e6dea040b06ffff023430d289b577e51c7ba2a280000fe343013dcd35dd2e694b8a7c0001062c30f58461c5c445c8e56b3ffff022c31730ee92be4760290c3e0000fe2c3031a75fd746ba120dcb4000106243230a2f5d18c51c85a4ffffff022431a6de5314630fadc93640000fe2430423e29159e0fddffbe00001061c32504e3d27ff57b342cc7ffff021c318c287f97d44b1fc40a40000fe1c30322eae2b3db44cf37680001061430968d02c388696a75067ffff0214316541dd6b33f58ef94e00000fe1430146e7cfc16e744af0600001060c30f5b2d9bdafa4d5d04000001020c31010d3280fc8ecac73500000fe0c30037c07db311e62b88a00001060430dbcd9bba3c722bee9a000010204306e242519cd4d37316000000fe0430370e22aae0ba9000100000101fc3013f0a4a6c32a5d3bc000000fdfc3000000000000466612076fff066c20000000000000491ff6bc801026c200000000000fe09ccbadefff0664200000000013eaaec310fcfff026420000000007f1109d0ab74000fe642000000001baf5ae8d5565bff065c20000000023052d8a6abf2001025c2000000014e898fab96778000fe5c200000019c5feaf44c88234010654200000061d35073074d1bffff02542000004aadd9ae504df978000fe542000000ac5fa10fada0045fff064c20000ed46483a0321327f4001024c20001492188cc04a28b52bffefe4c200001741bfedc0f33948900106442000e261d59ea5b8b642dffff02442003c59f548ff6ec363930000fe442000fc5cd862c8aeab0ac8001063c200da954dcdf77ae6b4630001023c201f4ed2b3cddb6f7f2f50000fe3c20086a0bb25b9c16590ff800106342075bc8ed870e0e58859800010234204c5c6132f368c851d100000fe34201eec1ee769519a3ae180001062c21497c3acdb07a85b3ae00001022c2003d336a37ead51f16e7fffefe2c203e75deb5b6e36f4e0560001062421acb4a14a862e4497e1000010224216fd03d78fe5aee1571ffffefe24204abc2c9f93f0b100e940001061c20f6d8072bfdd4d8036400001021c23286cd2ce98f9b9a2f1ffffefe1c2034fcf13a7a23bbbad5400010614200f7d4ab44a5697f948000010214236e1cea519804a23e87ffffefe142014a20b300098fe419e00001060c20225180da129bd7195bfffff020c221a1ef72a0800eb286bffffefe0c200368576cc12cad4ab10000106042000abcc05ab519c17dffffff020420b25025480165ca4d4fffffefe042004a55c7b7d79f47f700000101fc2018f641f0c5b2754dafffffefdfc20000000000048b4336bd600106641000000000024b2238fd14fff026410000000001537c69d5c41000fe64100000000025e79106ef29001065c10000000015f4e28394346001025c1000000007c701cb56d415000fe5c1000000020598e77c6a7570010654100000008020ddb5fabb36001025410000008ea74ad351cfe58000fe5410000009162ab8640d4deffff064c100002c919ff70135968a8001024c100004cc4fd7e50029287bffefe4c100001bb54a2236e7bc84c0010644100065660823d2069a2d37fff02441000cd1d9cb1957ac09260000fe4410007332aa9a6807e2d8e0001063c100c5d7046b75b0c456660001023c100477cac4ffefdabf71e0000fe3c1003ae39c685fc8e39fe20001063410687f1a273dbcd10d0c4000102341010902ea905ba8b24a1ffffefe34100d5f7f347b088ea9c600001062c114b8ad2031e7da0ea4700001022c10bb0c549f17210ca88e7fffefe2c101ae86fa6a9d41873ec8000106241226bb79cbb1aed987ea000010224127b12cefef466397cd2ffffefe241020276287cdd12a206900001061c12098a45617e604b4de200001021c1484dfb6d3a61e812072ffffefe1c1016ca7d15532327f1e700001061411174be30658014c940600001021414e95f3c215f68463037ffffefe141008e03ad2e1a5d2b41000001060c104c4bb9c7033b5f2f6800001020c13331e91b19e2dbe821bffffefe0c100177642c412857450c000010604100792a214bb9dccbbe8000010204112841059cc8e0b94d3fffffefe0410000d5707b961d5f2dffffff01fc102dde7a377a8ea745ffffffefdfc1000000000014f493078ed001065c00000000004ec74e8be218001025c000000000011cf3d1cbcefffefe5c00000000008447e01fb5810010654000000001f6d6b1241a80000102540000000007fd2b67702fdfffefe54000000008bb05619e17d88001064c00000021dc9eeed0929e30001024c000000076cf69714492d6fffefe4c0000004221f3e4ed4938cbfff064400000e4d537a7bcdbbf73ffff0244000002b45b567aa38608c0000fe4400000db88b65a8d7cb1020001063c00032a96443c77d4153240001023c0000b8196e57e6b72bf2bfffefe3c000087bdef58ad6d02ca600010634001ade7aeb1f891eb6b0000010234000e351b528db444328fffffefe3400020f7181f1dbee8df000001062c005c6786007ea9180bca00001022c005aae3a30996abbabb9ffffefe2c00044b643c570c46f7ab80001062400b0dc13df96cc107f6800001022401243b96b79be3096ea7ffffefe2400053f1902b1e35c73d100001061c00d1fc16c757f4b512f000001021c022259411d883d40f977ffffefe1c0003c6b25f9913b430b900001061400a1141016b5e683f100000010214026c96bc7b951c35fd1fffffefe1400017cc4f7575cffc37800001060c004f6a6c19b1abc9573000001020c01a7a0f5dee4734988efffffefe0c00003f7629393a2aa09400001060400176b229c967de300c000001020400a033d3a040ccc9763fffffefe04000332b34742f84ed5400000101fc0019d7fbca3fc8c23ebfffffefdfc00000000000664a65915e00010253f0000000001b6636a25dbfffefe53f00000000285b5a125a160001024bf00000000acf538e0efcbfffefe4bf0000002a9deee0d851b000010243f000000b6a4db3155f05ffffefe43f0000142d12006b1aad87ffff023bf000056780401cb049e900000fe3bf00042f9fae3382eb82c000010233f0011f0ac584a7a3a797ffffefe33f002969acd14a9abfc4400001022bf00b17bc0133fbbc8247ffffefe2bf00a0ea3900065a22a00000010223f02b1a2ab24ad824b3ffffffefe23f014f6857d5221e543d000001021bf059d760ab5ffefb229fffffefe1bf0199c234e3d48d04f60000010213f06dc1bbe198eeea78bfffffefe13f0126eca8034fc628e6000001020bf04eff63dc50cbef86bfffffefe0bf00742abc460b0444500000010203f01f1dbb92c2f36db9ffffffefe03f00135c74b6572b60b800000101fbf0052f9f43207de79effffffefdfbf

def lR3_x1296 : List (V × ℤ) := dec7w_x1296 116 615 0xae9fdb03e3066cd00000000000000ae9fdb03e3026cd0000000000000077cc830b070664d0000000000000077cc830b070264d0000000000003b88f890ce39065cd0000000000003b88f890ce39025cd0000000000031d43611a65330654d0000000000031d43611a65330254d000000000008c7431eb016d3064cd000000000008c7431eb016d3024cd00000000002be8d61f60dabd0644d00000000002be8d61f60dabd0244d000000000117259fb70297e1063cd000000000117259fb70297e1023cd0000000002de0bbdd18fe88d0634d0000000002de0bbdd18fe88d0234d0000000004c9f80b00af18cd062cd0000000004c9f80b00af18cd022cd00000000059f985ebf90ecad0624d00000000059f985ebf90ecad0224d0000000004a9e17294a55255061cd0000000004a9e17294a55255021cd000000000296948a804e81fd0614d000000000296948a804e81fd0214d0000000000dae06527db4055060cd0000000000dae06527db4055020cd0000000000204f57ab02e4d10604d0000000000204f57ab02e4d10204d0000000000000111ace8e009066cc0000000000000111ace8e009026cc0000000000031d3f250888f50664c0000000000014d685ac40a7d0264c000000000001d036a3c0b9a2fe64c000000000007a5ba2214681b065cc00000000000399b4e5100167025cc0000000000040d9fef58e250fe5cc000000000219e7c99f2b71370654c00000000010d43e8168cb17b0254c00000000010c9926396687f0fe54c000000000de608ad7c209fd9064cc0000000006f47caee3287879024cc0000000006f506117ae500befe4cc000000003d2bebcce34e5b2d0644c000000001e9a1b3e7435c7310244c000000001e9dd129b85e18befe44c0000000034f201db2c638db7063cc000000001a7f13052fdbc3c7023cc000000001a69e58633b8ccc0fe3cc0000000251a10fb6f3605a970634c000000012901600007c833270234c0000000128aa0f84b1848000fe34c00000004df35b461d7a9add7062cc000000027039a8ce877caf13022cc000000026ef4a237d753d4c0fe2cc000000050b9dcd88f66aee670624c00000002885f8927f8c924770224c0000000282e081e4750ea4c0fe24c00000002bc472731bfef4283061cc0000000165e7aba8101ecf9f021cc0000000155bbf1506efa96c0fe1cc0000000096feb6f4c847e8ab0614c0000000058dc120cab6a2de30214c000000003d9c231d7d823940fe14c0000000015047d64fe8d4e49060cc00000000023be888bbb7417b020cc00000000177871c0a9b5743efe0cc000000000b9c76ed94b1a8490604c00000000008c62c99edfa3470204c000000000c326f312c6e56befe04c00000000014fd1c0ed82a2ff01fcc00000000014fd1c0ed82a2fefdfcc000000000000100f8f416b83066cb000000000000100f8f416b83026cb00000000000e838fa60b5d230664b000000000006ff9abc28cbaf0264b000000000007856ace7d3ba4fe64b00000000050548839416b8e3065cb00000000028352a4932b1e2b025cb000000000282db1a4ca58de4fe5cb000000001f8fe62a7f2e31fd0654b000000000fcd1e327d624e050254b000000000fcc6f455a75a19efe54b000000064bb3fb6b21d621c9064cb0000000325e54928aa5e4bd5024cb0000000325e456545f3a822efe4cb00000015872a95cb6f21e1d70644b0000000ac4a825686f21740f0244b0000000ac4a9573365434800fe44b0000009a6927329cbfa8609f063cb0000004d39ca92006ae22627023cb0000004d39d201e78c1ad340fe3cb000000af529dc697690505070634b00000057b73998b04262b9a70234b00000057b7967bace9532c80fe34b0000011c78fe9470e197ca69062cb0000008e1e77d7f865a9fc2d022cb0000008e1cb500611390237efe2cb000003910326217fb07e4bd90624b000001c8532e4b694ca2f3b90224b000001c84c89d12d6c97617efe24b000003dcdf92c879825dd671061cb000001ee469b4a8d4c686ba5021cb000001ee3528535ea474ca7efe1cb0000021f4e09bbcc7e83beed0614b0000010f98dadca7ff7cc7d10214b0000010f7cdcb228af4cdc3efe14b000000972cdda57b0d502215060cb0000004b9bb0e45cd6dda0d9020cb0000004b81cec977c24116befe0cb00000010cc0d8f21e8fb9c150604b000000086bbc5a900376d51d0204b000000085f016b49d81bb37efe04b00000000014e90fdaeeaec8101fcb00000000014e90fdaeeaec80fdfcb0000000000009f80be76966b066ca0000000000009f80be76966b026ca0000000000085a61119107a30664a000000000004753ba371511f0264a000000000003e2c66e77dd80fe64a000000002983d21fa61f9bcd065ca0000000014c251d32b17d62d025ca0000000014c1cb9f3c69972efe5ca00000002de309ec70a896c9b0654a000000016ed87ed3d12886470254a000000016ed8c4b85fa71440fe54a000000040b2fd86fb4311e99064ca00000001fb74877f95ee8051024ca00000001fb7a8c8dd8569cbefe4ca0000025b378c00fb3ac92a5b0644a0000012d7594d3c4669c3c1f0244a0000012d744d7d9cfee65080fe44a0000022f7a6367ee41b9cc17063ca0000011a07d46061d1c9c14b023ca0000011a0b5fe8becccbe980fe3ca000017a4464c36f01a08bd490634a00000bc8cd22de869c0868050234a00000bc8ac33c898d306d9fefe34a000039291c254f1f3b2b3a09062ca00001c8dcc81ae5ad12a4e31022ca00001c8d9e6dcd44e959c87efe2ca000018964a9c8efee47833010624a00000c5920f3643454dbcfcd0224a00000c595988e0dfdaa4917efe24a00003aad9854a20336788bcb061ca00001d3a3f8ae9a9abd51383021ca00001d395a5cded28ed26580fe1ca00005562edf99d80e554eaf70614a00002a9d043932e38a5d76070214a00002a9bec74952077fa1700fe14a00002c280eb8bc973f7873a3060ca0000160d7f60ddee8728f467020ca0000160cd1fc170d68e40ac0fe0ca000008515dc299028fc6d0d70604a00000427f3409de93a05a4330204a00000427bb5f86dc5ef88540fe04a0000000003cd1d2d7f90dabf01fca0000000003cd1d2d7f90dabefdfca0000000000022e44a40626db066c90000000000022e44a40626db026c9000000000119e3b1a5ba99dd0664900000000008d28421cf0d8250264900000000008ced9c49e04aeefe6490000000068e6e3412291f6e9065c9000000003478a531b024a131025c9000000003478cd6aa5fd3f2efe5c9000000055ed05122c30b31030654900000002adc69516a54db5af0254900000002adbf41a1bf146580fe5490000004f64d6426ea24e53e1064c900000027ca8aa3f284826e9d024c900000027ca00b60e106b483efe4c900000523f06fcb47b46879bf064490000028f1e22c95635f0e7d7024490000028f1d0c5087125cb780fe4490001181c556a2a2254fbff8d063c900008c09acaac7a820d2a1f9023c900008c09335e34fd3f2836befe3c90007f365944bbd745d7c3bb1063490003f9b68f15f41b777e2195023490003f9b5d78368df3cfd917efe3490018141451e3be45dff0b93d062c9000c09caa1b3a851e5a7dbad022c9000c09cf4bdbfd648756337efe2c900290d0610b867706acff9050624900148426fbe7971468e0a8990224900148434b175fc6fa923677efe249002ae6f98261c3ef1b14f9c1061c900156e0cdba65b7d4e9fd699021c900156e1534ccbd518d635ffefe1c9001b83119fb8aca5a3d6fa5906149000dbc03735d4a36675ffbd502149000dbbf7053ab772dcbaf8befe149000a00604cf4f75461e0a625060c90004fd8fe587636a79733cf5020c90004fd7a196bdf44bffc077efe0c9000195864dc92f3fbced3a45060490000ca4b18404661278b3579020490000ca3ecb450a8a27096e3efe049000000013cb2f507a26bba8101fc9000000013cb2f507a26bba80fdfc90000000000046f0c8544752b066c80000000000046f0c8544752b026c800000000032d6756aea5e049066480000000001921ed69dd307bd0264800000000019c05fb0a75b73efe64800000000adcd9db3e13ea82f065c80000000057030ad95f7a19ff025c800000000570cab85c3cc3ec0fe5c800000020a3ba083df53e864d0654800000010369183217d7ba9e9025480000001036b4fee4ac41077efe5480000054816ca9bd9072b21eb064c8000002a0be07cf6b3d87c8a3024c8000002a0bf665c27a0cd21c0fe4c80000c3b8824374fce2cbb82706448000061f4bd26dbaca8971bb302448000061f4ade5de14224ed600fe44800035b9a74e9ca2831052b25063c80001ab515f5f60c888d9d89d023c80001ab502a6c483c66ccb3fefe3c8002f2b668582e7c30d07eec50634800178d6ff99be3ecd16755f10234800178da6d5c4eac3b4e60b3efe34800b1ab25e6522a08a76f449d062c80058cd7bc5fca154b0651e2d022c80058cf2c5c35d56450ad14fefe2c8015da9fd3920abc9141d109d0624800aedf6ca8fa532d467ab38d0224800aee4de4ec84a841162c03efe2480196d6c77d3f0df7d286c2ad061c800cb919cb344f6a8b3a64ecd021c800cb9b6b6c74e422286d5bbefe1c8011ad4c7d44c8d1a64fb778d06148008d9847946ec217ee98bad902148008da315aa54d692e755a3fefe148006d0bb14f6741bde9ac9069060c800369fd1b2126c76362a63b9020c80036a71f8dc3a7790cbea27efe0c80011fd5cabb7bc24b7cef1e5060480009041eba500c6ad39d246d02048000906ec1a7325a4924ee9befe0480000003c0935433f676107bf01fc80000003c0935433f676107befdfc800000000000551bbdd51bbdb066c700000000000551bbdd51bbdb026c7000000000365755a7945e2c10664700000000020e3b4aa5f55dd902647000000000158daf0daa52f3efe64700000002c207b6efc534a627065c7000000016217ec2e48e396ab025c7000000016161e0acc9d11c00fe5c70000005b01ca64aaecadd309065470000002d65c52ed8145816e1025470000002d64f34d1616accbfefe54700002057abe1a2cbe805b683064c70000101a0ead4600936d0fcb024c70000101a07d9463b852ecbc0fe4c7000527ddf7b8d41a5990020f0644700029400788422d051787717024470002940178b4979aa9036d40fe4470008f697ed41dc3ef95c88cb063c700048c272fa62c238dd858c7023c700048c4eb0b83597dfa71980fe3c70065c47becea4314d7874e790634700328caf13cc23597889912d0234700328d62300f28c066c439befe34702256d62cb9af4f18818c6cd062c70112066d30cd284340cc32d9022c7011210d02e1b1e395fcb1fbefe2c704e6e011a97a8ac86ddf3c35062470272e414df6926fcb538d7cd0224702730d1daab7a8cbfed12a3efe247063c6b4d314b77e2bbeba9c1061c7031e812787d3d8c2b4f01dfd021c7031ed5deb1dabc2f12f8ea3efe1c7049b495154a5ea5b4528cc5d06147024e8f7e7de04e424fdc92c902147024ef702b1f4cb48cce3793efe14701daeef4fbb036f8b72aaaad060c700ee1cf5faaacddf5ea78b19020c700ee68a1efc0f79bdd3fcb3efe0c70050ea56a510d1b75b2ee9e5060470028992ddcc6b11bb095ea39020470028b7e3122deb68a53cf17efe047000002aad53bddf990636dbf01fc7000002aad53bddf990636dbefdfc7000000000000fefb80ea5de7066c6000000000000fefb80ea5de7026c600000000009f5b0f5f01277d0664600000000056c419def13a981026460000000004cae4e22fafce40fe64600000002b227ed77e8ea96e3065c6000000015f8a04f4a3cd453b025c6000000015551f19d69fb4200fe5c60000000207cfde2cfdac10e7065460000000055436833d19dc4bb0254600000000601c9cd429cc4d80fe54600003fb3e56e6fe0743fb40f064c600001fc23bfd0f129a868d93024c600001fc21c8a7c15a5465880fe4c6000f58a993830fba929da817064460007a9affbfca10ec28f6c7f024460007a9b6f0efc0ca385523c0fe4460042beeda4d7e07a976939ff063c6002187ef8352b145893f7303023c600218909e8541756a3ee6f00fe3c60020eff8a37b7138226e6c7106346000f4c3d35a9df487b43318902346000f4a43db2cbb2f7dc788befe346034275811ab1d123ca8a4799062c6019e059babda5d36646ad289022c6019e1ce45b38f9bcdd26c07efe2c6095d395c4b35c7c6c3d094e10624604aa44335746214c5a4b59c10224604aac6b7c4070ccb392d973efe2460d48a5c1918819ec7de339a1061c606a1bde8bb66439ba2530439021c606a2f46ca1739033bd2d38befe1c60a80345eefbf23bde3da99450614605404770447e2b3df3fa2a05021460541e3ed4c8a971f7c3ca3fefe146046f61c8ffeb2d9f55a0d361060c602388f44a9a4bf8d0b78f8ad020c60239ce05250071c25f356e3efe0c600c8795f2ca4f9fa850f9dad06046006470e4d34d0e4405eec8b5020460064f757c9be52c570dff93efe04600000c009cbee3ef93dfedbf01fc600000c009cbee3ef93dfedbefdfc600000000000a2cac10a3f48d066c500000000000a2cac10a3f48d026c5000000000226aec333b8c90b066450000000018d58a9cec573a1902645000000001afcc021fc7dcf80fe645000000007117701b778568ab065c50000000053b3f68f95829877025c5000000001fe167fb159c11c0fe5c5000001004bf8c9d515b48cef065450000007e797eef444b68c093025450000007eae07d321b3f7e5c0fe54500002c6d4c40310446f4b233064c500001649fa725ac8b626c30f024c500001649c196febce53f5980fe4c50019df558f6d1cf74483273706445000ce56fee676c9b875a2d9f02445000ce57f5e518b20d9db2f00fe44500a017d1b289af283d4c8b0f063c5005034f386aab9f730d92ee3023c50050386e47d58329ba4a2680fe3c501083bbd7b69f7ad7e2bda37063450086312dfbb7b39af6c5ebb7023450086408c7f27f41bade16000fe34501cd7548b2c371b8e9f9fcc5062c500dfe9b6844db0c69d12df8d022c500dff1e3a15ab7e928b108fefe2c509b6098e9102ee286139ea190624504cfe9000bec28f2447ac0a90224504d0b6206dff000aa1ef8e7efe245107501c67dd6a631904a3de9061c50830b43051d23372e0f19281021c5083314887d418c1e9edc51fefe1c50e49471407aed292e95cc7bd06145072043d6f84c3cb25fc8e96d021450723c26ed7be0a2c16e445fefe145066a301d872f67015c1355bd060c50334448e6dc68075711674bd020c50337237c75f162ed44e817befe0c5012f2e5e09d5376f3abffb9d06045009763c3850886407e674fa9020450098a6e4df6895b51851e9fefe04500001db95d3f010a3c11c93f01fc500001db95d3f010a3c11c93efdfc50000000000160150f74878f9066c40000000000160150f74878f9026c4000000000283576955c47eff06644000000004590f14b40ca6c910264400000000481b2124e09400c0fe64400000000ce8ece151d37b0d1065c4000000001fdd4bfcb8ef8435025c400000000ad89e32429025cbefe5c400000173606ad3203e4f4a1f06544000000b80b6588f2c7a8596702544000000b8993a39386bb66940fe54400001035942dcc70c7156af1064c4000007d4343f81f48f0b7f29024c4000007d489b52d2013f0fefefe4c4001ac1849a340792ed170e2306444000d503b81c1157467ca0ea302444000d50488e183b851f88d8c0fe44400d0fe1343fff2753cfb3abf063c400688ae6dc0232c0c8cc6e0b023c4006891177e4baf035e527480fe3c4023d8076db6ddcc38a595f43063440120e60fb2c0622cd2c571930234401210ca820c752d413b5ff00fe34401ac01357411bdde21acec7b062c400dde731c279cc53507576bb022c400de2758c0a1bc4e4b9f4480fe2c404308eb60f7558633b01760506244020a83b8cf09d513b142976902244020afb29f26326aee2045fbefe2440b5dc7170d8304348c289ee9061c405a13cca8f75e2d17b1f4185021c405a3c65f881f573491fee67efe1c40ba35291084e8e037a126c7d0614405c989d720070a1b9a9bfdb10214405cdf472d071ce646bd6997efe14405bad3ef9c470e2355535fe1060c402da5b95d33b66ad96b7f6c1020c402de4fdf00030f8e3cccd83efe0c401200e1c17da50ee0d706c4d06044008f2aa848d8896090f13a650204400910096d0b65212639df83efe04400002ce79e3dc20101163a3f01fc400002ce79e3dc20101163a3efdfc4000000000018811aae9ddb15066c3000000000018811aae9ddb15026c300000000016ad2e6b49776db06643000000007560d342ca5406dd026430000000076d7cd4d3cd04b80fe64300000000769b7ec4b0fd5c75065c3000000003aed50baea98d9b7025c300000000b14ed3c88d888bfefe5c3000000eb32329dfdc052a33f06543000000749cfe655a451d6a7f025430000007588fec944d7265d00fe54300002b253988be53c46fa519064c3000015564949356c6f4e06c9024c300001556d8b92923883c11fefe4c30010f3a7b787229499454bff0644300086c7e1c89221e71977d970244300086c7ca86db06fa862df00fe44300a0c02395e56bc6a4e49a9b063c30050587a5689a8588423b113023c300505f37fac02e941c0069c0fe3c30239a5b24bd55f14fac32c9b06343011e2e74c00a714e6af1648702343011e63407cea0281e96a9400fe343039278d6b729e70b1f5962c3062c301ce62cbf4b53e0ef15d9fc3022c301cef4a363af71c5893fb7c0fe2c301942ec63e53f14d2e7f60970624300d2b495cd0fa8ae4630657f0224300d3203f5bd25b6fe886cc40fe243031c823221d1a5257c9cfe1d061c30185efc4e5d16926fbc9c341021c3018713af6e08d327ed668bbefe1c30527b9a98222c62aa20c599106143028e777a375ffe62d6992c7502143029195fd73c70b8a37db897efe1430307c1e1c186f3e772308065060c301813c94e98c3c03daf95171020c3018480478b4c38e2030acc3efe0c300a845a13c39768d9029f78106043005334541324676c741022dd020430054da7fd8f0445d34eaa1fefe04300002a99e3eb5cff605bbf3f01fc300002a99e3eb5cff605bbf3efdfc3000000000010463213901e05066c2000000000010463213901e05026c200000000007a5b237a5c95c706642000000007c90059d36438e2d02642000000007d153df6ce96d540fe642000000000c0cea8698bc1231065c20000000076d2bbc4acaeab73025c20000000082dc0d4cdb0929befe5c200000045926ceb83c2b6841306542000000223aba6d7bdd42e6f70254200000023343a4a454a2e0b40fe542000017f0288ff728cfd83011064c200000be3e46860dcba32ea05024c200000be49e87b59d3095f3fefe4c2000609feaa3d19a958c214b3064420002ffdf522eabb259f38157024420002ffd57db86b3e5d85c980fe4420046a46091663aa0207b95cf063c200234c3a3381496ec80a92db023c2002350b9cbb828e3ae624000fe3c2013206fb91500a4c8500ed930634200997f637b4f5e9e48c7ff87023420099a9f78c3624c127914a40fe34202916b054016e9572d60ed07062c2014a66f6e3197ba6c279f94b022c2014afe2dd5eec22650fe2a40fe2c202c5cfc63091b51698d972ab062420165028374449663b95113bb022420165f6362a51f855ed7bffc0fe2420103d8419749d4226c584b87061c20082f9fd1efa2e41020bcb5b021c2008363a7e75ecc234696fe80fe1c200b8965f9eb82f8e0602e5e106142005bef5adb707d09ccd7269102142005cd1012f8606f31539923efe14200cdb826ccbfa292d957d629060c200665a57ba0ee55ace9318f9020c20067d22563ee94a596fa96fefe0c200373315fa908a73dfadfcfd06042001b32c3fba31aba8fed326102042001c137685b03ca5187605befe042000018d89259de3c9e8b07ff01fc2000018d89259de3c9e8b07fefdfc20000000000061f2e8ed1fc1d066c10000000000061f2e8ed1fc1d026c1000000000016824e1774201b0664100000000523759a7217e6f6d02641000000005252f9f91d18c440fe64100000000034b36240a32e7f7065c10000000053f0c8ac1e1fbcc7025c10000000050a6e54e48b0347efe5c1000000077e7c24d626e41ae706541000000036d947f824f2cbbbf0254100000004121d83e3bfc2d300fe5410000047059ba8b278243511d064c10000023610690e954b3ea3f9024c100000236a10cef3b56b1253efe4c10000e57596e38de42980ccdb064410000720bb83b6647331aebd70244100007205ba35d71555715100fe441000f505b790173aeb00228ab063c10007a5eac579adef0f1ec00b023c10007a79bc182463cf78a30c0fe3c10053f31e9d2dcafea00f6e4b06341002a0752a3a1307df8df641b02341002a1aee3180efb351419300fe34100df23d511896b6a8e5c03a7062c1006fb1db4fe2823c86d0b7cb022c1007006823eeded65521d42c0fe2c1013f2761f32ae8f3cb940a2306241009f4697bad9647941cc476302241009ffcaee0283ef332200780fe24100f00e210bd547f351a3eac3061c10076ed434f51b63b41409af3021c10077b292c50e4b80099b7940fe1c1004942f9d74f18edfd1181770614100237bf0cca447436e26c19b021410023c3c52b563904bbc19f80fe1410008e5ef76638530a83d909d060c10004dfa52b25bc714f799ba1020c10005159b84b4f23a99d441fefe0c10007ab05b42e6cbc0328608d060410003d09927ce48e5f9b152ed0204100040cb053ef64538b53d57efe0410000082459b7af59ba2f443f01fc10000082459b7af59ba2f443efdfc1000000000001012aaaabc765066c0000000000001012aaaabc765026c000000000000101aa8f6f052306640000000001efbd8ddccf1813902640000000001efddbb3070c4dc0fe64000000000000f61f2d280cc1f065c0000000001f09203710658d57025c0000000001efbc11977ff8dbefe5c00000000002e8945b3cffc6a306540000000001d866984fbaf91750254000000000207a2378929ba880fe540000000078df792f2049a26c3064c000000003e52bec7bc95b8637024c000000003a96888a92291c980fe4c0000004b607993c4dbff33b090644000000258cbd7534b4ed5e8810244000000259defb622cf5a5623efe4400000ff700cac80e53f64799b063c000007eeac1028ad3b168de1b023c000007f2ed4c728f8696ae640fe3c00008c8eae3de044f3fa4edff06340000460c3510fe4a2d80d10630234000046533296b1f1de3521940fe340001d9260046dfbf778263f4b062c0000eba582be70fc9a62d7667022c0000ed2768108688a10219f40fe2c0003316cb7fb7f1a6d55c785306240001954f50c6829702a97e52b02240001994f405328007a62d7d80fe240003064b304a5f7db7b42f3d7061c00017c5b619ad9767d0b0e76b021c00018215a4513328e448ca9c0fe1c00018106dee986b65ff08141706140000b9b396625cde9a06f032b02140000be04b997ee5653c2b7fc0fe1400005058d892d4c9a68555a7f060c000024fd634c08952829a4713020c0000264db7e543ae499609080fe0c0000010a9df5c7542b4bad793060400000015c33e6f66f5853ea3f020400000015c33e6f66f5853ea3efe040000001229252a5f7cb973b3f01fc0000001229252a5f7cb973b3efdfc0000000000515e80005a16a410263f000000000515e80005a16a40fe63f0000000005186f76220a063f025bf0000000005186f76220a063efe5bf0000000005180cf397d99e010253f0000000005180cf397d99e00fe53f000000000516809326b09e3f024bf000000000516809326b09e3efe4bf000000000636fe8c27f3bfc10243f000000000636fe8c27f3bfc0fe43f00000000b77c292dee51277f023bf00000000b77c292dee51277efe3bf00000025c89c520183b85a410233f00000025c89c520183b85a40fe33f0000014cce321df9c1eb2001022bf0000014cce321df9c1eb2000fe2bf000004603713a778205f8f410223f000004603713a778205f8f40fe23f0000078c8d854f95335ed6c1021bf0000078c8d854f95335ed6c0fe1bf0000072122146bc7740d8a810213f0000072122146bc7740d8a80fe13f000003863304989e0c1a4681020bf000003863304989e0c1a4680fe0bf000000b9896ab9bcd7e5d8010203f000000b9896ab9bcd7e5d800fe03f00000001c4210904c21ca2c101fbf00000001c4210904c21ca2c0fdfbf

set_option maxRecDepth 100000 in
theorem identZ_x1296 : single 0 cD_x1296 * toL (lH 1296 130 121) * toL lh_x1296 ^ 2 =
      (toL (lG 1296) * toL lh_x1296 * th px (toL lR1_x1296) - toL lR1_x1296 * th px (toL (lG 1296) * toL lh_x1296)) +
      (toL (lG 1296) * toL lh_x1296 * th py (toL lR2_x1296) - toL lR2_x1296 * th py (toL (lG 1296) * toL lh_x1296)) +
      (toL (lG 1296) * toL lh_x1296 * th pz (toL lR3_x1296) - toL lR3_x1296 * th pz (toL (lG 1296) * toL lh_x1296)) :=
  ident_of_kron cD_x1296 (lH 1296 130 121) lh_x1296 (lG 1296) lR1_x1296 lR2_x1296 lR3_x1296 (-1,-1,-1) (13,13,1) 43 43
    (2 ^ 207) (by norm_num) 1893 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem ctdiv_x1296 (p s m : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ cD_x1296.natAbs * (-0x1d39d3e064000 : ℤ).natAbs)
    (hdvd : p ^ s ∣ m + 2) : (p : ℤ) ^ s ∣ ct (toL (lG 1296) ^ m * toL (lH 1296 130 121) : L ℤ) :=
  ctdiv_of (lG 1296) (lH 1296 130 121) cD_x1296 (-0x1d39d3e064000) (12,0,0) (1,-1,0) 1 13 lh_x1296 lr_x1296 lR1_x1296 lR2_x1296 lR3_x1296
    identZ_x1296 rfl (by norm_num [wtf]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) p s m hp hpc hdvd

/-- Row x = 1296 at every prime not dividing x (every prime of `D c = 514147280633856` divides x). -/
theorem row_x1296 : ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 1296 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((130 * k + 121 : ℕ) : ℤ) * OMA.S_oeis_a202750.row 1296 k := by
  intro p n r hp hpx _ hn
  have hbad : ¬ p ∣ cD_x1296.natAbs * (-0x1d39d3e064000 : ℤ).natAbs :=
    not_dvd_bad 1296 p (cD_x1296.natAbs * (-0x1d39d3e064000 : ℤ).natAbs) 22 hp hpx (by decide +kernel)
  exact local_of_ctdiv 1296 130 121 p hp (fun s m hs => ctdiv_x1296 p s m hp hbad hs) n r hn

end A202750

theorem result : OMA.R_oeis_a202750_R1_H4_R1.H3 := by
  unfold OMA.R_oeis_a202750_R1_H4_R1.H3
  exact A202750.row_x1296

end Child2

-- Adapted from proofs/oeis-a202750.R1.H4.R1.H4.lean.
namespace Child3

-- Step oeis-a202750.R1.H4.R1.H4. Credit: @MK-Henry

/-! Rows x = x5776 of step R1.H4.R1.H4 at the primes not dividing x.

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

-- ===== AData_x5776 =====
/-! Row x = 5776 (A = 816, B = 769): certificate data generated by gen/gen_row.py from cert_x5776.json.
`D = 1` ({}), corner (8, 0, 0) with weight (1, -1, 0) and coefficient -40568406016; lists encoded as natural
numbers (`dec`, 86 bits per entry). -/

namespace A202750
open AddMonoidAlgebra

def cD_x5776 : ℤ := 1

def lr_x5776 : List (V × ℤ) := dec 86 74 0x13d814a92800000000070014c41aa2a0000000004c46edf84a828000000000d04b2f8c29ea00000000667a5b9d2ea728000000048b32baaffa9aa000000014d44a978fea62800000002cddcf8fffa96a00000000000049edc6a924000000000b8f5ecaa2a290000002a6b7e4eb290a824000002d4b5f1092f7a9e9000003e41801be283ea724000015c757e8041bfa9a90000028c4d9ca555fea624000000d36b1ae9800296900000053d454a80000a52400000000000094c912a48000000000d26dc24d0a8a0000002ba80e093197aa080000983fe2295e93bea7a000111d9598bf15fffa9c8000b67202929d5d0fea6a00039c71e877fccd3fa9880008d69c9901bfdffea5a000087083bba7c3fffa94800000000000465ebf0a91c000000011129dae17aa27000003ba83be79f53ea81c00111bf996a0ff0bfa9e7001591436343cfb2fea71c00bdca9b7fb4fef7fa9a70037ae103d0771cbfea61c0087f38362c2287ffa96700087378439555fffea51c000000000021f76042a46000000010755c085bea89800001469fce7988bfaa06000b6770372c0ebefea79800c019e461740a47fa9c600563b35db2d02c3fea698015a59b32ddaa48ffa9860031adb41362b45ffea5980032b96b540887fffa946000000000006479400a914000000052fc7175bfaa25000002405bc83276fea8140039d1078c4b6ed7fa9e5003b577117b4231bfea714016fbb2ec926839ffa9a5004815b055533a9ffea6140086031d4ba83cfffa96500087474a344dffffea514000000000006b2c002a4400000000b731be1ffea890000001304c4d9c5c02a040008d8d84d21efe3fea79000a6bea08b69158ffa9c4003e4dce00f02b1ffea69000944f4d076552fffa9840009b9a4ee429b7ffea59000087474a344dffffa9440000000025c842fffea88c0000014d1a96b30002a0300021c3ecd19e81ffea78c003cb6ddf757e17ffa9c30018c37b1189053ffea68c0031cb651540b5fffa9830000c082fd4a6efffea58c0000000097210bfffaa02000000541fe52e0000a7880008732423b027fffa9c200043a3a51a26ffffea68800087474a344dffffa982

def lh_x5776 : List (V × ℤ) := lmul [((8,0,0), 1)] (((0,0,0), -40568406016) :: lr_x5776)

def lR1_x5776 : List (V × ℤ) := dec 86 331 0xc670c82e730000000000023f7a44a9cc0000000000027b027a673000000000e0a537022b94c00000001033e36671aa53000000000dff8ac7a0994c0000000129bf248622e3300000000a20832ad84a8cc00000000608d35cf7a6330000000056e34c1feeb84c000000023ce9fc95e2a1300000000402cdced9e984c0000000d213962c65adf30000000e93b5670bdea7cc0000000c6725dbe0025f300000000805d324e9ab74c000000b4a87f78745a9d30000000c4a38524980974c000000293fcf794842db30000003c7f660c2e0ea6cc0000004e022b04a0025b30000000cad46a85890b64c000000b5dc27e987fa9930000001005df3dc800964c0000000c86ca3cb002d73000000157d82a2d7fea5cc0000001b27f0280002573000000028272f6cffeb54c0000001b285b53fffa953000000012e42180000954c00000004b9085ffffad33000000012e4217fffea4cc000000000021cd907ae72000000000006bf3602a9c800000000000447b4026720000000032eb81c34ab948000000011da3c2d002a5200000000411020173e99480000054de2c1095502e3200000622d21ffbe3eca8c80000054c48b76bd12a6320000090f594bf48b52b848000063849d51c8d57aa12000004568d067c4e38984800003ae86ecd6899cadf20000944565a642e0b6a7c800009302bf2cd36f925f2000020a025d456015cb7480003b64a4dc168d9ba9d200004a902b455e71f097480000fad6eb245e2c02db20000a726886fcbd3bea6c80000ff1a09d66da2425b200000b6a72823965f0b6480000d89d009f3b33fa9920000129dbf15734a009648000058cb75da8907fad7200000562af59d6eefea5c80000114018eadd3ffa572000005428bb6804ffeb5480000123b7b74e90002952000002a01c77ddfffe954800000a711884400002d320000029ff6af9b0000a4c8000000000016f5327ae71000000000002789052a9c400000000000b5a270267100000001815a787c88b944000000081f4712c552a51000000003533641c80994400000d1f3caad2c1cae31000014a22e160607aaa8c4000025b4c6ff76ef326310004af5e47e5514d7ab8440058965b60ad94514aa110004b81a10811f17c098440056090af04746d9badf100a2097342e4a25c92a7c4009a62d3d36aee63d25f100054935456a7672d2b7440721f2adbb9d1f3afa9d1007ccaaa8c4b0f20109744016a8a9d36ccc110c2db1028f6b45d4f728b50ea6c403394eed6fb489ff425b1008dbf53a16a3802b0b644085816f89d56972ffa99100ba2ea1d6709a7b00964400d4707765f4896002d71010ac22700c3aff8fea5c4015e7f52c7210d4002571001a69525965e96ffeb54401621ded2ec3a07ffa9510010e44b8be22b0000954400436f2d811c7ffffad310010e3f76bfcfcfffea4c40000000002d6f2e082e70000000000084e84804a9c000000000008ccc55fa67000000003c9d5a0bf84b9400000002778a7bc659aa5000000001ba1e7c34c09940000074705ffb2c619ae300000a09f38590254cea8c000002c615afc6b1272630002643c73c5019bfeeb84002c0df9e9e3059eadaa10001404a43a311512389840019ce28d64656dceeadf00390ac37e6256fc1e6a7c0018919de3594d13ac25f0001a1a614f004d15a4b7401cb9551a96271ba8fa9d000ec02c7ebd94f31a09740065b588710dbb36882db00643908ecb8483665ea6c005b1c5555f8d7d7a025b001fb5cddd577d92c10b640050051ef7b2faaabfa9900168a6d8436258ec00964001527617fb1bbec002d7001170842d2349e1300a5c00321cb0c81d992800257000d070c53578648ffeb54000c0a19ae404820002950002e8762387d1e0000954001956cc9a291fffffad300030a42ad0105efffea4c000000000080e5a8002e6f000000000151744260a9bc00000000022ddc467a66f00000002a8f191dbdab93c000000c0ab6cef754aa4f00000003ee4d7f0f9e993c0000d8d9851b1ce59ae2f0001280057d851b612a8bc0000c6bb2f0f8036aa62f007bbb1bcd1f5ee2d2b83c087ab56de926b2297aa0f0006acbbb4e3a3568e983c0385cb19d29affc6dadef0915bba47b0a9a85bea7bc0097382e48c37b187a5ef00ba69dd253ee24810b73c3053be742035c691fa9cf0075143ecc7039a57e973c0b265629ce6012d382daf02c14b3ab00553d880a6bc0319e6672b4f3bd2fa5af01b5eedc839be84f00b63c57b37f15619bee500298f00b368dc25d70a78fe963c060a00a06d2ddd7ffad6f14094577d8b701f100a5bc0145993fcd8782fffa56f028cbc9637216c7ffeb53c1813941fcaaf70000294f000eb5c9fb796afffe953c03f62d8962d7dffffad2f000a7a9395b7f70000a4bc00000000093b638a02e6e0000000001453f1dd0a9b80000000003752601fa66e0000000f029f4ff01eb93800000132582e8c0ebaa4e0000001078f95e297e993800009821e7498a4b2ae2e0000d00722b3876686a8b8000160f9ddd3161dfa62e00ccc04e0e7e98008ab8380cf983c65786b25bfaa0e007bc0540e85effd5e983804eb97083f1cddb2badee0da58a0d5e9a184ebea7b80669262338fe9879fa5ee014a8b8a6a6585e060b73845042c26698dfa49fa9ce0299018a6c7b86677e973807b7b2cc7c92ec6602dae0cc827d904028f2780a6b80df665d0fdbe15cffa5ae026fb9aedb871169beb638dbdb9560823300980298e03eaa06ed248ed0ffe963815daeffd63230457fad6e341a9c12782df18000a5b80a845c4ff7d0f47ffa56e042411a23494e6dffeb538460c659824a2d6000294e00b9eff32dae5dfffe9538054894521bcf3ffffad2e00be2888dfd6e80000a4b80000000004f8aa8002e6d000000000070805380a9b40000000002d73601fa66d00000010677d19606eb934000000df0a413b7d3aa4d000000115e8243c87e993400000b9f68ace5e83ae2d000012c0c9014a702ea8b400006db649d10fbdba62d00b8f912d8c617a6beb8340a2582037726a4c7faa0d00b8946c4e675e107e983404ffc21927f23c8a7aded0cf2047e5215661f7ea7b4084a61ee4ffd1b9afa5ed009b687927c2a8ed00b7348021cbcd75727027fa9cd031faf1805f4bc8bfe973403a1cc5be22ee0f9fadad126728fad7ac0c21fea6b410e630c3819f7c3ffa5ad06c83750fc418d7dfeb634af132daf4131bf200298d04c67874821d6353fe96341df8d82ae9d42d4ffad6d4133393d5c3842a400a5b40d515b8709a1ca7ffa56d03be7789486a697ffeb53466e712bbbd7e4a800294d0101daf79546fdfffe953403f68c288ba33ffffad2d0112c3389c06620000a4b400000000010bee0002e6c00000000000f122ffea9b00000000001341e7ffa66c000000075fd1f10bfeb9300000003ed31d2eaffaa4c0000000509041067fe99300000201a8d0c54de42e2c00002435039d4bf4a0a8b000004b89addb5fe80262c005724ead286a2ad2eb830034ee9c459259785faa0c004f97edcb0f7586fe9830038aa8bf3d2b1395fadec077c9bca81c2bfe17ea7b0027bc2c1c545e50ffa5ec00afeb8385a5f9e9beb730b5ca31ee07820bc7fa9cc01fa02edf6460f3ffe97300c37536d76833517fadac46432271a1771f0ffea6b0107f63395419fd3ffa5ac06ecaefdf059fcb3feb6302436ccc5efb0b09ffa98c03d3cfba9e01d96ffe963015ce8c1ec6ce305ffad6c2bfe8a5847fe656000a5b007caa79c4cda9efffa56c01d5cff30892fe7ffeb53058d6b1ac90a7a3000294c0093f5f929354ffffe95300195d5de9ce9fffffad2c00a2c1c546edd80000a4b000000000003595fffaa6b00000000000d657ffe99ac00000004b9a26f3ffae4b0000000173177e9000a92c00000008bbbf66000264b0000029a15ef475400b8ac0000195e30b6320002a2b0000057cce2ee1f80098ac00432f6ac12c02c7fae0b000d7961dc22f68d00a82c00507beb2a32d1640260b005f13092c2d9eaffeb7ac08d436280784807bfa9eb009f53248c78b2040097ac03e8cdfda3b14717fadcb247614c25596536ffea72c0232755d78e9536ffa5cb02bcb9ebeaf29b53feb6ad274b878260474faffa9ab02ef37e1639cda5ffe96ac0feedc0eb09324dffad8b24e2a7a3364319bffea62c0900a497edddfcfffa58b0244c16d69f9d28ffeb5ac355de762013213000296b00887cde9445b27ffe95ac01aaf90235162ffffad4b0abec2b55b110e8000a52c007ed2d591091ffffa54b0010e8e94689bffffeb4ac008fbbbed792e0000292b000000012e42180000a92800000004b90860000264a00000001345fcecffeb8a800000aedb4a2247ffaa2a0000029a80bdebfffe98a800000a994d98714002e0a0011af3561cfba8000a82800438a41d039b1000260a00111eacca6b0e3ffeb7a80065b5e7332e257ffa9ea00753f8c9d1b77200097a801bda43a0df5f97ffadca0ee5ee6725c64a7ffea72800110ccfe317a180025ca012ad990e737027ffeb6a889da31f77192897ffa9aa011ea937fa3e6abffe96a80547e9bc973f49fffad8a16bbfd0ed4701f3ffea6280327671af62d89fffa58a008b6cb4a1e863fffeb5a803113568c998bdfffa96a000b47acd75c80fffe95a80018105fa94ddffffad4a023bf2236223c70000a52800000004b908600002a29000000012e4218000098a400000004b9085ffffae09000002e5545a9cfffea82400000a8cd79573fffa6090000029fd0e7580000b7a400480d7eb29c7400029e90010eb3625ce02000097a400438e9d20db7ffffadc9026cd49a26fcf3fffea7240008882c1cfba800025c90032b81ad473cffffeb6a418b64ea2e6dfd7fffa9a9002e808181facffffe96a400caeaef4e74fffffad8904cc132da2d417fffea624007ed2d591091ffffa5890010e8e94689bffffeb5a40475698219521ffffa969

def lR2_x5776 : List (V × ℤ) := dec 86 341 0x27b027ae73000000000002de3ae2a9cc0000000000027b0282673000000000dff8ac7a0b94c0000000102fa026f92a53000000000dfeec06fe994c00000000608d35cf7ae33000000007da2d0ff8aa8cc00000000288f0ab10263300000000402cdced9eb84c0000000442b0c15c8aa130000000058502a6180984c0000000c6725dbe002df30000000e9770a328a0a7cc0000000b667268297a5f30000000c4a38524980b74c000000d6f5ec166fc29d30000000f6401c9417e974c0000004e022b04a002db30000004de8496b0f80a6cc0000007f2b0c4dc5fa5b30000001005df3dc800b64c000000da6a76f25402993000000238669feeffe964c0000001b27f0280002d730000000f604e707800a5cc0000005b3f6d1f1ffa573000000012e42180000b54c0000000550296bfffa95300000007f83e21fffe954c00000004b9085ffffa933000000012e4217fffe94cc00000000000351cae2e7200000000000a1342a0a9c8000000000006c2b67a672000000002db3e5fd66b948000000013c980add5aa520000000009196a47f4994800000548b6f809eefae3200000620602b12b1f6a8c80000054ef2404bebb263200000452ddbc0dc104b84800005591fe9f1818e2a120000030289f3bdec62984800009298066e9ef802df20000a5cbea3f11e8f8a7c80000a48f37f4d6842a5f200004a5c95bc789a5cb7480004d223670201b1829d200006f8015ac90537e97480000fe7c3b8d4f11c2db20000dce9a0d2cedf20a6c800022a7407d14d00ba5b20000129b2a1035cf70b64800005a6629c2ff3a0299200005298283f9e34fe96480000110959b081effad720000268985a33190fea5c80000397b7336eb63fa57200000298b53d112ffeb54800001f768329bafffa952000006efa7f6cdc000954800000004b908600002d320000029d4e9ae50000a4c800000a836584b40002532000000000003b45638b9c400000000000e837d9aa7100000000000125dc1e99c4000000001c338df502e51000000021756fee13aa94400000003193fb1ecb265100000791be742f90b0b8c400005a3a4ecbdafb72a3100000421c07fb8795298c40012e13a6f95d11632e1100160cec4a65a29380a84400134eee3305c66eaa61100267e856e4b44661cb7c402bcf2dbc8550f95c29f1002be13698ec46323a97c401f0b7e51d3344f6a2dd1021cdefec2bdbf79a0a7440291db8dc430d4117a5d100cd23593457da4e10b6c40d03dc61d728aa66029b1014bef372a1d72a52e96c402e45c960f852a2282d910294fbc8fe80eaf280a6440622950e7d0a165ffa59100571dc7968a136e00b5c403879e4f32fce9c0029710111b1c4ee9c72affe95c400431cb45485ea0002d510005dc7045ad949ffea54401a1f198af03807ffa5510000029d746327fffeb4c400409ac066b917fffa9310010e5f3905a15fffe94c400000000008d1f4e9ae700000000000a1478a76a9c000000000009163c6826700000000173fc19ee2cb94000000024f218526502a5000000002bd7ad92d629940000049fb72174390d2e30000093b5d1d871d238a8c00000a7b1409195af2a630001a35e801c849a758b84002a3c7830028c39582a1000271204b59875a01698400235d192d7f4c240d2df003ce291b55580473b8a7c0043a2c476f369b5bba5f0015c46a57f49ec4fccb74021f73d47eb51a429829d0032aa86d6a1401555e9740081432f5268ceb1502db0077ad8397142c686a0a6c01513924f3592318efa5b001f5446b2f3fa64ab0b640078e65824c5e5763fa990053d7b7eb0083ee2fe964004db5ea5a6c4dee802d7008ea8565d60f4d58fea5c00c6da9260afd01c3fa570006e88b8f6107df000b54019e3ce1359d9447ffa9500103bdd71dc3b21ffe9540004379a352a9200002d300194db4e33ed88fffea4c0008fbfbcbc0703fffa5300000000000976b1e96b9bc000000000576f6348aa6f0000000000671e200099bc000000002fd7b9b06ae4f0000002ae4c0a999d0a93c0000002765d68994aa64f0000081b89135c4e02b8bc0003fe4472775c6882a2f000023c1e5fad9c6ba98bc009b8116c3a59c3be2e0f01f1d25890ee1edb70a83c0197ea8f3d017ef6ba60f00abcecd392a429ba8b7bc216a2ca291838ccc829ef0223b6a2eac921645e97bc05343a4c699570e042dcf0cea13cf04186ad840a73c14d80c5d74861b8dfa5cf01d7e3aa4a9f90b520b6bc0a679b12e9d6fc7c029af077d7f294e2f92b93e96bc09f03a05991467fd02d8f13e32520202c9221fea63c1abe10fe69ecef0ffa58f02879979c650f89600b5bc7acffbe8b8c26917fa96f037b9527364a89e5fe95bc05bf0d14bb31368002d4f135ed8fe4058e6dffea53c03785730cd20b37ffa54f00547cc993fa380000b4bc129e2940c8e1dffffa92f000ca91b7ec3f7fffe94bc0000000003d42abd3ae6e00000000014e78e4d6a9b80000000001d8ad820266e000000048caa69b20eb9380000010d250ef95642a4e00000003189b4faafe993800007871290521e6cae2e0000c6451e941d5a98a8b80000f7285ef5bedf8262e000160281914df0502b8380bc03a616a39473682a0e003bbf0241fe90e3de98380035f9505dbf4a3042dee06cecd9578e8104180a7b80657d32a81411c8efa5ee00a3214ebfb4c5fc60b73804d2852b0a6d8c06029ce0441aa4e623ad0ea7e973809531ef99596767002dae06841306155e50c87ea6b819f0cd75bca027d7fa5ae046dcefd195182f3c0b6381b1ee81a82d113fffa98e065e3442465aefe3fe9638131fd278acb19c6802d6e09b09ceed4a6d1bbfea5b80f999499bda4afeffa56e02c39b0dee4043e000b5382b4b8db193ae6a7ffa94e013a3cb5c3054e9ffe953802a43a6312ef000002d2e0410d1324b958dfffea4b800762b1d7e1c37fffa52e0000000000c78d067eb9b40000000002ce2d59faa6d00000000003fa2200099b40000000d4397a9d43ae4d0000003762a990b3e0a934000000375b155cf24264d0000008a5cac02f5deb8b4000112233769cdf182a2d00005152216f9121d098b4007352001f7a1a93bae0d0286e60ff8c96ee340a83401e6d638507f35800260d0059ebf8474ec61adeb7b40f3536399b622e97fa9ed003e14ae202a7434c097b40401f3b60566b5e502dcd1bdcac31feab3cb6fea7340c645d7ae32a1ea7fa5cd0508b43d711bebbc80b6b440a0fa7b30090baffa9ad072e7bac83a8a7ebfe96b41fb7bb361024654802d8d2ba19c893e1dcf9000a6342062a39e9c44473ffa58d06816f956e5ab70c00b5b4ed401036c59a34e00296d05def3a917cbe267fe95b40c1eda5141381c0002d4d15eb9aa0928ca40000a5340a355c86512dc7fffa54d00a9167bc238100000b4b40372d3578a6470000292d00765876afa703fffe94b400000000014727fffae6c00000000003f8047fea9b000000000003596000266c0000000298d527f400b9300000006c83bacec002a4c0000000f3bb404640099300000418d8897b825c2e2c0000016b11a50064e0a8b0000026c2eae993dc0262c0010077cad9a83ff30b83005349ebe864a83e202a0c00b5483349816062009830010abfb6b6bbb24e02dec0b6cf9cd226be4db7ea7b003041cad995454dc025ec0233e344830355d7c0b730b35319f23792b53ffa9cc0333912b0f6a07ebfe973019c989bc92ef678802dac1bc78900c1afb5f3fea6b01fd7656aab1831cffa5ac0820bd60420f4b7c00b630daaf250a2a9bc9000298c0838593ed793ec1ffe96301482dea42494d52002d6c511fdd3a65e50a4000a5b0156e72b1b45ba1fffa56c01c5bed39292928000b5308670cd62052cc0000294c02523e81ab8cfdfffe95300152323982c3000002d2c02d50211b052080000a4b001e1edf85a55dffffa52c00000000000d657ffeb9ac00000000003595fffaa6b00000003c884755000b92c00000020540b668002a4b00000004b917723000992c000007af97a54e1002e2b00000825758bb15ffea8ac00002a3eaa6e9dbffa62b002b03c19baa2caa00b82c01a2d4bd0bd234a802a0b0043947c92238d7e00982c030d77985f8fc78002deb07db24cf57c07f9dfea7ac000ab940bb6f2fa7fa5eb027be06b36d86b5600b72c7694b37c85d3051ffa9cb02bdfd454bdfac2ffe972c134063ea59f1095002dab18790b594db29d37fea6ac177411ef66aaf89ffa5ab04b6d23e07d0437800b62c531f441fe87785800298b055aaa2f7d10bafffe962c08bbdf2ac6350a4002d6b272c96965da8330000a5ac0a646e0ecf968ffffa56b0075a311e97bd40000b52c415d65089de048000294b00c9d1f8c8085dfffe952c0043a3a51a27000002d2b010a545a16f9900000a4ac009830337ad7bffffa52b000000012e42180000b92800000004b908600002a4a0000029af1f0312ffeb8a800000b07a27c997ffaa2a0000000364fe04fffe98a800438e9e26f3cac002e0a00113a5223902f4000a82800001df9a377ce000260a006ed8fe8c64ad4000b7a806f983c1dc3163fffa9ea003089c3a9003dbffe97a805568078a3db5d8002dca075df07b770eb5fffea72804dcee2188fd1bfffa5ca0216d09bcc73108000b6a821a282124baf74fffa9aa028f91112a96f73ffe96a806669c0f85413a0002d8a0086c202ac21348000a6280925157eea5345fffa58a008087e345b21c0000b5a817bbe7ead1374c000296a00cde7c74a9cb8fffe95a80018105fa94de00002d4a028de9e93ad50a0000a528003624d73cef37fffa54a000000012e42180000b8a400000004b908600002a290000029ea2a53ffffeb82400000a8e9cf897fffaa0900000002a814b5fffe98240043841ddd3e200002de90010ec2eaf26be0000a7a40000179e58221800025e900439bc21caab00000b7240010af1358fa1ffffa9c900260038627b77fffe97240195cb5aa044400002da900721b9b5edb23fffea6a401c878f178124ffffa5a90043a3a51a27000000b624024fd7e4a4d53ffffa989007224269c21cffffe96240043a3a51a27000002d690036f4f6253faffffea5a4009830337ad7bffffa569

def lR3_x5776 : List (V × ℤ) := dec 86 352 0x4345bc6b9cc000000000010d16f1aa73000000000025d71138b94c000000000094e14262a530000000000009ec09e994c00000000fd9a5b78eae330000000031670c169aa8cc0000000037fe2b1e8263300000000dde23fa48cb84c0000000316fbc8c2b2a130000000018234d73de984c00000003c5dbef96a2df300000000b14a1ef808a7cc0000000100b373b67a5f30000000c268abf812eb74c0000002433052224ba9d30000000319c976f800974c0000007f039384793adb30000001376ac8ed4cea6cc0000003128e14926025b30000001df6fde5f6d6b64c00000029d9cc933b5a99300000013808ac12800964c00000027786a5ef37ad730000000627c4a60b20a5cc00000040177cf720025730000000180cf5e99f8b54c000000212b2da267e295300000006c9fc0a0000954c00000004b908600002d33000000025c84300000a4cc00000004b90860000253300000000001034eb9cb9c80000000000434eb0f2a720000000000009ec0a099c800000001a9bdcc5352e5200000000358c129248a94800000000d391ec6cca652000000023d9594b64ab8c8000000048447a0151aa32000000011caf41f6a098c8000013cb67d54ccc32e12000002796e37237a38a848000009e5e29e5d584a612000014d06d2fafdf6eb7c8000029a2540be6a76a9f200000a682d3c7a352897c80001a6b6d1f641465add2000034c9f354b5fd92a7480000d390ccf8db08425d200007ff4c8fb976942b6c80000ff424f0a151f8a9b2000040236f353e762096c800008bc73488aa566ad920000114d4f20b03f2aa6480000468d77811f14025920000167cb895ea53d0b5c800002d37a3c44e38a297200000b2eed186a107e95c800001b1036f1c57f82d5200000362b0b5fbd7e8a54800000d84c134aaf7fa5520000029d746327fffeb4c80000053a349d0c51fa9320000014ee73be4eb8094c8000000000227ea8feae7100000000008bab519aa9c4000000000006c2b67a6710000000192c4d07372b944000000031e3327f98aa5100000000cb3ce9f1d499440000115c75c4b208aae310000022b8c24dacaa2a8c4000008ae30ac39c5526310000070eac18cea02ab84400000e13c6498a60faa110000038500769b423498440043d7a7a2a49f27dadf100087b1dd8917162c2a7c40021ec780f5b20cd925f10076ecce7f258ebc66b74400eddc4a8dbbf1634a9d1003b76f937d21a8760974404a00b19d29c8ec06adb1009401dbad06d7ddc2a6c4025006383dda7fd6425b101473a7385cc56d412b644028e71109a0931565a99100a39bf58eec10f6c096440231ff222f8aef08dad7100463e6356124d6bbea5c40118f91bcdfe411d0257100098feb10e3eaaef0b54400132220507213f8229510004c88ada2e359afe9544004379a352a9200002d3100086f33f9e66e2e00a4c40021bcd36b0f6747fa5310000000003cd76624eb9c0000000000f3a70f9baa7000000000000125dc1e99c0000000143750833b7ae5000000010e2d87fa4e6a9400000002f562bb5636a65000000a822f8d5d8970b8c00000153cbb45791962a30000005327a1977120698c000301bb2332b5833c2e100006034334a9b4d2b0a84000180d7f1b4cc26a1a61000263e22e7236adf1eb7c0004cab01ba8e38f6ba9f000132add0c81fb02b097c005d907543405b2fcfadd000bb664d534072a68ea74002ed9c2fb101452f825d0039bead3b862f6cdb6b6c0073a1f94056d3e917a9b001ce8dfbdf0c32300096c00fc49b322e600db9bad9001f919fcd8b17f074ea64007e4a6618da8fab502590018c089c0d832d484ab5c00318d089e1aa49d26a97000c6472b7bce0cf7c095c00186ddca67596e7c02d500030d9f0aaf5bce678a54000c343798553b03dfa55000547cc993fa380000b4c000a8f9474957b01c02930002a3e77c1a44bf8fe94c0000000001f93f0546ae6f0000000007c0a3237aa9bc00000000009163c68266f000000043e9724b240b93c00000119736839685aa4f0000004a9e076aa372993c0000fda2fa234b1f42e2f00001ffd19fe67d0cca8bc00007db06c73f234ea62f005495125f499ef0d8b83c00a927aea0d2f949a2a0f002a4a7cf5ee1bc6ce983c00d38d2e0516f94572def001a2e59c5c527ffa4a7bc0068b943ae8122167a5ef02074e28dc3f30e686b73c04127f27f90395f26a9cf0104a0ec4a12abffc0973c127da7076fc423643adaf0251434986e23c4f82a6bc09455df132578fde025af04301e9e34e5fab1dab63c0865618223007f2f5a98f02198be912026e2080963c04131f767cc6aa0b0ad6f0082d4bd171b11ff66a5bc020c48b0e7615a880256f011cd75c26069f16f0b53c0239a79b12800838e294f008e4fae444adfb2be953c02a43a6312ef000002d2f00548514f8b03a7000a4bc0152260f302e163ffa52f0000000007944d26e2b9b8000000001cb4bc1b8aa6e0000000000671e200099b800000057924247e9f2e4e000000868545045c1ea93800000271b80726bdfa64e000048c19c7ff03008b8b8000093cb945045b592a2e000023cff50366420e98b80335b84182dee80af2e0e0066b7156dfba4e4f4a838019ae0ee38ed775e7a60e012ab8238b3ae331c4b7b8025336164da193dd829ee0094d0684dff98e0fe97b807bd47c70e8b285d8adce00f95dd6cc044099eea73803e56555f2fb64d7025ce043ee13934b268212eb6b80884dbfede3575794a9ae0221551f15a018fe8096b807e234ce7b95ed754ad8e00fd0e213c5053c5eea63803f5568b72459ba40258e00b0e749f44988c130b5b801616cb0a21db5ff2296e005814d22b3894b3be95b8058239a4c488172312d4e00b04f68b485bd018ca53802c0f44a3b72ff98fa54e00a9167bc238100000b4b801520ddd826df61c0292e00549304619c9278fe94b8000000000dfc07accae6d000000000308d68ab2a9b40000000001d8ad820266d00000014c454c0b238b93400000229b278c50a7aa4d0000009f33dfb990ce993400002991a431fb1dd2e2d000005c6cb212600b0a8b40000127495d7cf96ba62d00d4fccd43d5e79fd8b83401a9fc3bf8d51ef3f2a0d006a803cdfb0fadf3e9834065754e851bc4d45b2ded00ca6560508c331b98a7b40329bbb42c28aa26fa5ed01a054b3a32d6d1e26b73403482a1e0d37f2859a9cd00d1f771fd58c3194097341079163777400f849adad02109bb5d66f1bda12a6b40842d96f1c83d227025ad01202a292498cec7eeb634023f39d2655c63be4a98d009010ab018af4f500963403fd00a54c4b2e1e52d6d008017fccb4b9c2590a5b401ffcd1f59c021ccfa56d00b6e8ad7774abe720b534016df5b19e1461a95294d005b8863f373af94fe95340152323982c3000002d2d002a3be33b6553c640a4b400a942ac952db0e6fa52d00000000009f3f8342b9b000000000017e758d0aa6c00000000003fa2200099b0000000124f65420b42e4c0000004ffe0ff176b2a930000001524b0404a4fa64c000013c2aa921400dab8b00000263d489d34658aa2c00000a33e1de317a8098b0011aa6fabf5919f122e0c002354726f94e75eaca830008d54602fb8f91efa60c009d0450cb33ec55ccb7b0013933a2d9286d6a429ec004e58a6fa3033247e97b006217e77bb31caf84adcc00c56ff66f8650db2ea73003155acd4aa8fa5b025cc03654927f5b1fd298ab6b006ced28b6765d7d26a9ac01b3caffed8272a18096b004c6e80c8ae875a0dad8c00987348f6f15db1aea6300262cf909019f7c60258c00541e74ee74d09cfcb5b000aa07bf73623cf13296c002a6c9ede5cd7f6fe95b000407a13fa1069bb82d4c00080e19a4ce12aacca53000207e0286cf8912fa54c0010e8e94689c00000b4b00021bb8902e11b080292c00087a0705d1793dfe94b000000000000a169712e6b00000000000feb25c4a9ac00000000003596000266b00000002c976ceab6eb92c000000642e275b789aa4b00000016421f0ede3e992c00000d6708e492250ae2b0000019521c44b1b4ea8ac00000711d62a72f40262b001a4ee4720dc5c6ceb82c0034a05306ab2b314aa0b000d27e6abd607ad40982c0195326480f82ff6dadeb0032ad7a31871e9062a7ac00caa3081e0b2996025eb01839897490e3c60eeb72c0308ef06e093fafdda9cb00c230b5036d3022c0972c0851727d103f6f5c5adab010a9f551d620a6e8ea6ac042ad42eda9e9883025ab00bae05cdd71c82e8eb62c01753fea509755d00a98b005d85e1c3d9043940962c0057ffde6ffabfd072d6b000b25e1b886ca5030a5ac002c4411b4af12bdfa56b000ae4d157f8a28672b52c0015d5b989bfec00fa94b00056f62f9c94875c0952c000001c6c73a8987fa92b00000071b1cea261fe94ac0000000000049b4532e6a00000000000126d14ca9a800000004b8bc40fbcae4a0000000351ccfaf9fea928000000088e730fa6fa64a0000029bf6664110ecb8a800000542d2301448b2a2a0000014b41c85b0efe98a8004394850df79d5efae0a000872932989edf72aa8280021ca37c065a6c70260a005dd724cbac32012ab7a800bbada685885134fa9ea002eecce7f8e0d2b0097a8039a0d5b37db7559badca00734d8159744185aea72801cd4bf79b12efe2025ca00ec34675ac6317602b6a801d88cdc3dc7b9fb4a9aa00763ab0ed3e2f790096a8011eeea77f61f7c6bad8a0023d3652fdb2fc75aa628008fd6a9702066ca0258a000ae4d15811671024b5a80015e33dcf5c29e40296a00056c01e85c4210fe95a800000000000bedd7fad4a000000be0c07dd483ea528000002f8301f7520fa54a0000005faee58666c0a4a80000017ebb96199b0252a0000000019fbd242c0a9240000000067ef490b02649000000012e4217fffeb8a400000002bc94f184faa29000000007f1cdb9ec098a400000a7f439d600002e090000014ff1b4d0ccc0a8240000053f7cca1cccfa6090010e3a74836dffffeb7a40021c50ef5fc5b6ffa9e9000872638ab7c9240097a400cae06b51cf3ffffadc90019592bcfd94e70bea72400657bbc126a063d025c90032babbd39d3ffffeb6a4006558f5dd9b10fbfa9a90019647e5c367bc10096a40043a3a51a26fffffad8900086cf530b6aeba3ea6240021efd0574c45170258900000252a9e85aed00a5a40000094aa7a16bb4025690000005d801323d3bea52400000176004c8f4efa549000000004349965ffea4a4000000010d26597ffa529

set_option maxRecDepth 100000 in
theorem identZ_x5776 : single 0 cD_x5776 * toL (lH 5776 816 769) * toL lh_x5776 ^ 2 =
      (toL (lG 5776) * toL lh_x5776 * th px (toL lR1_x5776) - toL lR1_x5776 * th px (toL (lG 5776) * toL lh_x5776)) +
      (toL (lG 5776) * toL lh_x5776 * th py (toL lR2_x5776) - toL lR2_x5776 * th py (toL (lG 5776) * toL lh_x5776)) +
      (toL (lG 5776) * toL lh_x5776 * th pz (toL lR3_x5776) - toL lR3_x5776 * th pz (toL (lG 5776) * toL lh_x5776)) :=
  ident_of_kron cD_x5776 (lH 5776 816 769) lh_x5776 (lG 5776) lR1_x5776 lR2_x5776 lR3_x5776 (-1,-1,-1) (9,9,1) 31 31
    (2 ^ 157) (by norm_num) 993 (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem ctdiv_x5776 (p s m : ℕ) (hp : p.Prime) (hpc : ¬ p ∣ cD_x5776.natAbs * (-40568406016 : ℤ).natAbs)
    (hdvd : p ^ s ∣ m + 2) : (p : ℤ) ^ s ∣ ct (toL (lG 5776) ^ m * toL (lH 5776 816 769) : L ℤ) :=
  ctdiv_of (lG 5776) (lH 5776 816 769) cD_x5776 (-40568406016) (8,0,0) (1,-1,0) 1 10 lh_x5776 lr_x5776 lR1_x5776 lR2_x5776 lR3_x5776
    identZ_x5776 rfl (by norm_num [wtf]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) p s m hp hpc hdvd

/-- Row x = 5776 at every prime not dividing x (every prime of `D c = 40568406016` divides x). -/
theorem row_x5776 : ∀ p n r : ℕ, p.Prime → ¬ (p : ℤ) ∣ 5776 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((816 * k + 769 : ℕ) : ℤ) * OMA.S_oeis_a202750.row 5776 k := by
  intro p n r hp hpx _ hn
  have hbad : ¬ p ∣ cD_x5776.natAbs * (-40568406016 : ℤ).natAbs :=
    not_dvd_bad 5776 p (cD_x5776.natAbs * (-40568406016 : ℤ).natAbs) 14 hp hpx (by decide +kernel)
  exact local_of_ctdiv 5776 816 769 p hp (fun s m hs => ctdiv_x5776 p s m hp hbad hs) n r hn

end A202750

theorem result : OMA.R_oeis_a202750_R1_H4_R1.H4 := by
  unfold OMA.R_oeis_a202750_R1_H4_R1.H4
  exact A202750.row_x5776

end Child3

theorem OMA.solution : OMA.R_oeis_a202750_R1.H4 := OMA.R_oeis_a202750_R1_H4_R1.main Child0.result Child1.result Child2.result Child3.result
