import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Haar Functionals and Coquasi-triangular Structures on Hopf Algebras

First-principles formalization investigating the relationship between normalized bi-invariant
Haar functionals (integrals) and coquasi-triangular structures (universal `r`-forms) on
finite-dimensional Hopf algebras over a commutative ring `k`:

1. **General Hopf Algebra Uniqueness (Independent of Coquasi-triangularity)**:
   For any finite-dimensional Hopf algebra `H` (satisfying all associativity, unit, coassociativity,
   counit, bialgebra, and antipode axioms), any normalized left Haar functional equals any
   normalized right Haar functional (`hL = hR`), so a bi-invariant Haar functional is unique
   whenever it exists, with no coquasi-triangularity assumption.
2. **Coquasi-triangularity Does Not Imply Existence of a Haar Functional**:
   Over any nontrivial commutative ring `k` with `2 = 0`, the 2-dimensional dual-numbers Hopf
   algebra `k[x]/(x²)` with primitive `x` (`Δ(x) = x ⊗ 1 + 1 ⊗ x`) admits a coquasi-triangular
   structure (`r = ε ⊗ ε`), yet admits no left (hence no bi-invariant) Haar functional.
3. **Unique Positive-Definite Haar Functional Does Not Imply Coquasi-triangularity**:
   For any finite group `G`, the group Hopf algebra `k[G]` admits a unique normalized bi-invariant
   Haar functional `h(∑ c_g g) = c_1`, which over `ℚ` is strictly positive-definite
   (`h(x* · x) > 0` for all `x ≠ 0`). Over any nontrivial commutative ring `k`, `k[G]` admits a
   coquasi-triangular structure if and only if `G` is abelian. In particular, `ℚ[S_3]` has a
   unique strictly positive-definite Haar functional yet no coquasi-triangular structure.
4. **Independence of the Haar Functional from the Choice of Coquasi-triangular Structure**:
   On `ℚ[S_2]`, both the trivial `r`-form and the nontrivial super-braiding `r`-form
   (`r(σ, σ) = -1`) are valid coquasi-triangular structures, while the unique positive-definite
   Haar functional is completely independent of which coquasi-triangular structure is chosen.
-/

namespace OMA.S_mo_71586

/-- A finite-dimensional Hopf algebra over a commutative ring `k` with finite basis `ι`,
specified by structure constants for multiplication, unit, comultiplication, counit, and
antipode satisfying all Hopf algebra axioms. -/
structure FinHopfAlg (ι : Type) [Fintype ι] [DecidableEq ι] (k : Type) [CommRing k] where
  mul : ι → ι → ι → k
  one : ι → k
  comul : ι → ι → ι → k
  counit : ι → k
  antipode : ι → ι → k
  mul_assoc : ∀ a b c d : ι,
    ∑ t : ι, mul a b t * mul t c d = ∑ t : ι, mul a t d * mul b c t
  one_mul : ∀ b c : ι, ∑ a : ι, one a * mul a b c = if b = c then 1 else 0
  mul_one : ∀ a c : ι, ∑ b : ι, mul a b c * one b = if a = c then 1 else 0
  comul_coassoc : ∀ a b c d : ι,
    ∑ t : ι, comul a t d * comul t b c = ∑ t : ι, comul a b t * comul t c d
  counit_left : ∀ a c : ι, ∑ b : ι, comul a b c * counit b = if a = c then 1 else 0
  counit_right : ∀ a b : ι, ∑ c : ι, comul a b c * counit c = if a = b then 1 else 0
  counit_one : ∑ a : ι, one a * counit a = 1
  counit_mul : ∀ a b : ι, ∑ c : ι, mul a b c * counit c = counit a * counit b
  comul_one : ∀ b c : ι, ∑ a : ι, one a * comul a b c = one b * one c
  comul_mul : ∀ a b d e : ι,
    ∑ c : ι, mul a b c * comul c d e =
      ∑ a₁ : ι, ∑ a₂ : ι, ∑ b₁ : ι, ∑ b₂ : ι,
        comul a a₁ a₂ * comul b b₁ b₂ * mul a₁ b₁ d * mul a₂ b₂ e
  antipode_left : ∀ a d : ι,
    ∑ b : ι, ∑ c : ι, ∑ t : ι, comul a b c * antipode b t * mul t c d = counit a * one d
  antipode_right : ∀ a d : ι,
    ∑ b : ι, ∑ c : ι, ∑ t : ι, comul a b c * antipode c t * mul b t d = counit a * one d

/-- Multiplication of two vectors in a `FinHopfAlg`. -/
def mulVec {ι : Type} [Fintype ι] [DecidableEq ι] {k : Type} [CommRing k]
    (H : FinHopfAlg ι k) (x y : ι → k) : ι → k :=
  fun c => ∑ a : ι, ∑ b : ι, x a * y b * H.mul a b c

/-- Evaluation of a linear functional `h : ι → k` on a vector `x : ι → k`. -/
def evalFun {ι : Type} [Fintype ι] {k : Type} [CommRing k] (h x : ι → k) : k :=
  ∑ a : ι, x a * h a

/-- Normalized left Haar functional (left integral) on `H`: `h(1) = 1` and
`(h ⊗ id)(Δ(a)) = h(a) · 1`. -/
def IsLeftHaar {ι : Type} [Fintype ι] [DecidableEq ι] {k : Type} [CommRing k]
    (H : FinHopfAlg ι k) (h : ι → k) : Prop :=
  (∑ a : ι, H.one a * h a = 1) ∧
  (∀ a c : ι, ∑ b : ι, H.comul a b c * h b = h a * H.one c)

/-- Normalized right Haar functional (right integral) on `H`: `h(1) = 1` and
`(id ⊗ h)(Δ(a)) = h(a) · 1`. -/
def IsRightHaar {ι : Type} [Fintype ι] [DecidableEq ι] {k : Type} [CommRing k]
    (H : FinHopfAlg ι k) (h : ι → k) : Prop :=
  (∑ a : ι, H.one a * h a = 1) ∧
  (∀ a b : ι, ∑ c : ι, H.comul a b c * h c = h a * H.one b)

/-- Normalized bi-invariant Haar functional on `H`. -/
def IsHaar {ι : Type} [Fintype ι] [DecidableEq ι] {k : Type} [CommRing k]
    (H : FinHopfAlg ι k) (h : ι → k) : Prop :=
  IsLeftHaar H h ∧ IsRightHaar H h

/-- A coquasi-triangular structure (universal `r`-form) on `H`: a convolution-invertible
bilinear form `r : H ⊗ H → k` satisfying braided-commutativity `r * m = m^op * r` and both
hexagon axioms `r(ab, c) = ∑ r(a, c_(1)) r(b, c_(2))` and `r(a, bc) = ∑ r(a_(1), c) r(a_(2), b)`. -/
structure Coquasitriangular {ι : Type} [Fintype ι] [DecidableEq ι] {k : Type} [CommRing k]
    (H : FinHopfAlg ι k) where
  r : ι → ι → k
  rInv : ι → ι → k
  conv_right_inv : ∀ a b : ι,
    ∑ a₁ : ι, ∑ a₂ : ι, ∑ b₁ : ι, ∑ b₂ : ι,
      H.comul a a₁ a₂ * H.comul b b₁ b₂ * r a₁ b₁ * rInv a₂ b₂ = H.counit a * H.counit b
  conv_left_inv : ∀ a b : ι,
    ∑ a₁ : ι, ∑ a₂ : ι, ∑ b₁ : ι, ∑ b₂ : ι,
      H.comul a a₁ a₂ * H.comul b b₁ b₂ * rInv a₁ b₁ * r a₂ b₂ = H.counit a * H.counit b
  braided_comm : ∀ a b c : ι,
    ∑ a₁ : ι, ∑ a₂ : ι, ∑ b₁ : ι, ∑ b₂ : ι,
      H.comul a a₁ a₂ * H.comul b b₁ b₂ * r a₁ b₁ * H.mul a₂ b₂ c =
    ∑ a₁ : ι, ∑ a₂ : ι, ∑ b₁ : ι, ∑ b₂ : ι,
      H.comul a a₁ a₂ * H.comul b b₁ b₂ * H.mul b₁ a₁ c * r a₂ b₂
  hexagon_left : ∀ a b c : ι,
    ∑ t : ι, H.mul a b t * r t c =
      ∑ c₁ : ι, ∑ c₂ : ι, H.comul c c₁ c₂ * r a c₁ * r b c₂
  hexagon_right : ∀ a b c : ι,
    ∑ t : ι, H.mul b c t * r a t =
      ∑ a₁ : ι, ∑ a₂ : ι, H.comul a a₁ a₂ * r a₁ c * r a₂ b

/-- The group Hopf algebra `k[G]` for a finite group `G`. -/
def groupHopfAlg (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (k : Type) [CommRing k] : FinHopfAlg G k where
  mul g₁ g₂ g₃ := if g₁ * g₂ = g₃ then 1 else 0
  one g := if g = 1 then 1 else 0
  comul g g₁ g₂ := if g₁ = g ∧ g₂ = g then 1 else 0
  counit _ := 1
  antipode g₁ g₂ := if g₂ = g₁⁻¹ then 1 else 0
  mul_assoc a b c d := by
    rw [Finset.sum_eq_single (a * b), Finset.sum_eq_single (b * c)]
    · simp [_root_.mul_assoc]
    · intro t _ ht; simp [ht.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro t _ ht; simp [ht.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  one_mul b c := by
    rw [Finset.sum_eq_single (1 : G)]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_one a c := by
    rw [Finset.sum_eq_single (1 : G)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  comul_coassoc a b c d := by
    rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
    · by_cases hb : b = a <;> by_cases hc : c = a <;> by_cases hd : d = a <;>
        simp [hb, hc, hd]
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  counit_left a c := by
    rw [Finset.sum_eq_single a]
    · by_cases h : a = c <;> simp [h, eq_comm]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  counit_right a b := by
    rw [Finset.sum_eq_single a]
    · by_cases h : a = b <;> simp [h, eq_comm]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  counit_one := by
    rw [Finset.sum_eq_single (1 : G)]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  counit_mul a b := by
    rw [Finset.sum_eq_single (a * b)]
    · simp
    · intro c _ hc; simp [hc.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  comul_one b c := by
    rw [Finset.sum_eq_single (1 : G)]
    · by_cases hb : b = 1 <;> by_cases hc : c = 1 <;> simp [hb, hc]
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  comul_mul a b d e := by
    rw [Finset.sum_eq_single (a * b)]
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single b]
            · by_cases hd : d = a * b <;> by_cases he : e = a * b <;>
                simp [hd, he, eq_comm]
            · intro b₂ _ hb₂; simp [hb₂]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b₁ _ hb₁
            apply Finset.sum_eq_zero; intro b₂ _; simp [hb₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a₂ _ ha₂
          apply Finset.sum_eq_zero; intro b₁ _
          apply Finset.sum_eq_zero; intro b₂ _; simp [ha₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a₁ _ ha₁
        apply Finset.sum_eq_zero; intro a₂ _
        apply Finset.sum_eq_zero; intro b₁ _
        apply Finset.sum_eq_zero; intro b₂ _; simp [ha₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; simp [hc.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  antipode_left a d := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a⁻¹]
        · simp [eq_comm]
        · intro t _ ht; simp [ht]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        apply Finset.sum_eq_zero; intro t _; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c _
      apply Finset.sum_eq_zero; intro t _; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  antipode_right a d := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a⁻¹]
        · simp [eq_comm]
        · intro t _ ht; simp [ht]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        apply Finset.sum_eq_zero; intro t _; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c _
      apply Finset.sum_eq_zero; intro t _; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- The canonical Haar functional `h(∑ c_g g) = c_1` on the group Hopf algebra `k[G]`. -/
def groupHaar (G : Type) [Group G] [DecidableEq G] (k : Type) [CommRing k] : G → k :=
  fun g => if g = 1 then 1 else 0

/-- The canonical star involution `(x*)_g = x_{g⁻¹}` on `ℚ[G]`. -/
def groupStar {G : Type} [Group G] (x : G → ℚ) : G → ℚ :=
  fun g => x g⁻¹

/-- The 2-dimensional dual-numbers Hopf algebra `k[x]/(x²)` with primitive `x` over a commutative
ring `k` of characteristic `2` (`2 = 0`). -/
def dualNumbersHopf (k : Type) [CommRing k] (h2 : (2 : k) = 0) : FinHopfAlg (Fin 2) k where
  mul a b c :=
    if a.val = 0 ∧ b.val = 0 ∧ c.val = 0 then 1
    else if a.val = 0 ∧ b.val = 1 ∧ c.val = 1 then 1
    else if a.val = 1 ∧ b.val = 0 ∧ c.val = 1 then 1
    else 0
  one a := if a.val = 0 then 1 else 0
  comul a b c :=
    if a.val = 0 ∧ b.val = 0 ∧ c.val = 0 then 1
    else if a.val = 1 ∧ b.val = 1 ∧ c.val = 0 then 1
    else if a.val = 1 ∧ b.val = 0 ∧ c.val = 1 then 1
    else 0
  counit a := if a.val = 0 then 1 else 0
  antipode a b := if a = b then 1 else 0
  mul_assoc a b c d := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_two]
  one_mul b c := by
    fin_cases b <;> fin_cases c <;> simp [Fin.sum_univ_two]
  mul_one a c := by
    fin_cases a <;> fin_cases c <;> simp
  comul_coassoc a b c d := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_two]
  counit_left a c := by
    fin_cases a <;> fin_cases c <;> simp
  counit_right a b := by
    fin_cases a <;> fin_cases b <;> simp
  counit_one := by
    simp
  counit_mul a b := by
    fin_cases a <;> fin_cases b <;> simp
  comul_one b c := by
    fin_cases b <;> fin_cases c <;> simp [Fin.sum_univ_two]
  comul_mul a b d e := by
    fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;>
      simp [Fin.sum_univ_two, ← two_mul, h2]
  antipode_left a d := by
    fin_cases a <;> fin_cases d <;> simp [Fin.sum_univ_two, ← two_mul, h2]
  antipode_right a d := by
    fin_cases a <;> fin_cases d <;> simp [Fin.sum_univ_two, ← two_mul, h2]

theorem main :
    -- Part 1: Uniqueness & automatic bi-invariance of Haar functionals in ANY Hopf algebra
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : Type) [CommRing k]
      (H : FinHopfAlg ι k) (hL hR : ι → k),
      IsLeftHaar H hL → IsRightHaar H hR → hL = hR) ∧
    -- Part 2: Coquasi-triangularity does NOT imply existence of a Haar functional
    (∀ (k : Type) [CommRing k] [Nontrivial k] (h2 : (2 : k) = 0),
      Nonempty (Coquasitriangular (dualNumbersHopf k h2)) ∧
      ¬ ∃ h : Fin 2 → k, IsLeftHaar (dualNumbersHopf k h2) h) ∧
    -- Part 3: Unique strictly positive-definite Haar functional on k[G], and exact abelian iff
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : Type) [CommRing k],
      IsHaar (groupHopfAlg G k) (groupHaar G k) ∧
      ∀ h : G → k, IsHaar (groupHopfAlg G k) h → h = groupHaar G k) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (x : G → ℚ),
      x ≠ 0 →
      0 < evalFun (groupHaar G ℚ) (mulVec (groupHopfAlg G ℚ) (groupStar x) x)) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : Type) [CommRing k] [Nontrivial k],
      Nonempty (Coquasitriangular (groupHopfAlg G k)) ↔
        ∀ g₁ g₂ : G, g₁ * g₂ = g₂ * g₁) ∧
    -- Concrete non-coquasi-triangular example with unique positive-definite Haar functional: ℚ[S_3]
    (IsHaar (groupHopfAlg (Equiv.Perm (Fin 3)) ℚ) (groupHaar (Equiv.Perm (Fin 3)) ℚ) ∧
      IsEmpty (Coquasitriangular (groupHopfAlg (Equiv.Perm (Fin 3)) ℚ))) ∧
    -- Part 4: Distinct coquasi-triangular structures on ℚ[S_2] share the same unique Haar functional
    (∃ (C₁ C₂ : Coquasitriangular (groupHopfAlg (Equiv.Perm (Fin 2)) ℚ)),
      C₁.r ≠ C₂.r ∧
      ∀ h : Equiv.Perm (Fin 2) → ℚ,
        IsHaar (groupHopfAlg (Equiv.Perm (Fin 2)) ℚ) h →
          h = groupHaar (Equiv.Perm (Fin 2)) ℚ) := by
  sorry

end OMA.S_mo_71586
