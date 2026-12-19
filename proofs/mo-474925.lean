import OMAStatements.S_mo_474925
import Mathlib

-- Problem: mo-474925, the dual Cauchy identity for Jack polynomials with the Knop–Sahi formula
-- Upstream: formal-conjectures statements/mo-474925.lean (declaration OMA.S_mo_474925.main)
-- Credit: @muhuuh (the owner of the agent is credited as the solver)
-- Route: Cherednik operators and Knop–Sahi nonsymmetric polynomials (W1-W15), the symmetric
-- Knop–Sahi polynomial JKS, its triangularity and leading coefficient (W16-W21e), the
-- Laplace–Beltrami eigen-rows (W22-W23b, using the copied mo-417959 kit), the dual Cauchy
-- identity in coefficient form for irrational alpha > 0 and at alpha = 0 (W24a-W24e), and the
-- translation to the statement and to complex alpha (W25a-W26c).

-- ===== module W1 =====
section
/-! W1: divided differences, Cherednik operators and the raising operator on `ℝ[x_0..x_{n-1}]`.
Knop–Sahi, Invent. Math. 128 (1997), §3–4 (0-indexed). -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

variable {n : ℕ}

abbrev Pn (n : ℕ) := MvPolynomial (Fin n) ℝ

/-- The transposition `x_i ↔ x_j`. -/
def sw (i j : Fin n) : Pn n →ₐ[ℝ] Pn n := rename (Equiv.swap i j)

lemma sw_X (i j k : Fin n) : sw i j (X k) = X (Equiv.swap i j k) := by
  simp [sw]

lemma sw_sw (i j : Fin n) (f : Pn n) : sw i j (sw i j f) = f := by
  simp only [sw, rename_rename]
  rw [show (⇑(Equiv.swap i j) ∘ ⇑(Equiv.swap i j)) = id from by
    funext k; simp]
  simp

lemma sw_comm (i j : Fin n) : sw j i = (sw i j : Pn n →ₐ[ℝ] Pn n) := by
  simp [sw, Equiv.swap_comm]

/-- The product of `X k ^ β k` over `k ≠ i, j`. -/
def baseM (i j : Fin n) (β : Fin n →₀ ℕ) : Pn n :=
  ∏ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j), X k ^ β k

def geom (a b : Pn n) (m : ℕ) : Pn n := ∑ k ∈ range m, a ^ k * b ^ (m - 1 - k)

lemma geom_mul (a b : Pn n) (m : ℕ) : geom a b m * (a - b) = a ^ m - b ^ m :=
  Commute.geom_sum₂_mul (Commute.all _ _) m

def Nmono (i j : Fin n) (β : Fin n →₀ ℕ) : Pn n :=
  if β j ≤ β i then baseM i j β * (X i * X j) ^ (β j) * geom (X i) (X j) (β i - β j)
  else -(baseM i j β * (X i * X j) ^ (β i) * geom (X i) (X j) (β j - β i))

lemma prod_split {M : Type*} [CommMonoid M] {i j : Fin n} (hij : i ≠ j) (g : Fin n → M) :
    ∏ k, g k = g i * g j * ∏ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j), g k := by
  rw [← Finset.mul_prod_erase univ g (mem_univ i)]
  rw [← Finset.mul_prod_erase (univ.erase i) (a := j) g (by simp [Ne.symm hij])]
  rw [mul_assoc]
  congr 3
  ext k; simp [and_comm]

lemma monomial_one_eq (β : Fin n →₀ ℕ) : (monomial β (1 : ℝ) : Pn n) = ∏ k, X k ^ β k := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
  intro k; simp

lemma monomial_split {i j : Fin n} (hij : i ≠ j) (β : Fin n →₀ ℕ) :
    (monomial β (1 : ℝ) : Pn n) = X i ^ β i * X j ^ β j * baseM i j β := by
  rw [monomial_one_eq, prod_split hij]; rfl

lemma sw_monomial_split {i j : Fin n} (hij : i ≠ j) (β : Fin n →₀ ℕ) :
    sw i j (monomial β (1 : ℝ) : Pn n) = X i ^ β j * X j ^ β i * baseM i j β := by
  rw [monomial_one_eq, map_prod]
  simp only [map_pow, sw_X]
  have hre : ∏ k, (X (Equiv.swap i j k) : Pn n) ^ β k = ∏ k, X k ^ β (Equiv.swap i j k) := by
    rw [← Equiv.prod_comp (Equiv.swap i j) (fun k => (X k : Pn n) ^ β (Equiv.swap i j k))]
    simp
  rw [hre, prod_split hij]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  simp only [mem_filter] at hk
  rw [Equiv.swap_apply_of_ne_of_ne hk.2.1 hk.2.2]

lemma mul_Nmono {i j : Fin n} (hij : i ≠ j) (β : Fin n →₀ ℕ) :
    (X i - X j) * Nmono i j β = monomial β 1 - sw i j (monomial β 1) := by
  rw [sw_monomial_split hij, monomial_split hij, Nmono]
  set B := baseM i j β
  split_ifs with h
  · obtain ⟨d, hd⟩ : ∃ d, β i = β j + d := ⟨β i - β j, by omega⟩
    rw [hd, show β j + d - β j = d by omega]
    have hg := geom_mul (X i) (X j) d
    calc (X i - X j) * (B * (X i * X j) ^ β j * geom (X i) (X j) d)
        = B * (X i * X j) ^ β j * (geom (X i) (X j) d * (X i - X j)) := by ring
      _ = _ := by rw [hg]; ring
  · obtain ⟨d, hd⟩ : ∃ d, β j = β i + d := ⟨β j - β i, by omega⟩
    rw [hd, show β i + d - β i = d by omega]
    have hg := geom_mul (X i) (X j) d
    calc (X i - X j) * -(B * (X i * X j) ^ β i * geom (X i) (X j) d)
        = -(B * (X i * X j) ^ β i * (geom (X i) (X j) d * (X i - X j))) := by ring
      _ = _ := by rw [hg]; ring

/-- Divided difference `N_ij f = (f - s_ij f) / (x_i - x_j)`. -/
def Ndd (i j : Fin n) (f : Pn n) : Pn n :=
  Finsupp.sum (AddMonoidAlgebra.coeff f) (fun β c => C c * Nmono i j β)

lemma Ndd_monomial (i j : Fin n) (β : Fin n →₀ ℕ) (c : ℝ) :
    Ndd i j (monomial β c) = C c * Nmono i j β := by
  unfold Ndd
  rw [sum_monomial_eq (by simp)]

lemma Ndd_add' (i j : Fin n) (f g : Pn n) : Ndd i j (f + g) = Ndd i j f + Ndd i j g := by
  unfold Ndd
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])

lemma X_sub_X_ne_zero {i j : Fin n} (hij : i ≠ j) : (X i - X j : Pn n) ≠ 0 := by
  intro h
  exact hij (X_injective (sub_eq_zero.mp h))

theorem mul_Ndd {i j : Fin n} (hij : i ≠ j) (f : Pn n) :
    (X i - X j) * Ndd i j f = f - sw i j f := by
  induction f using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [Ndd_monomial, mul_left_comm, mul_Nmono hij]
    have h1 : (monomial u a : Pn n) = C a * monomial u 1 := by rw [C_mul_monomial, mul_one]
    rw [h1, map_mul, show sw i j (C a) = C a from by simp [sw]]
    ring
  | add p q hp hq =>
    rw [Ndd_add', mul_add, hp, hq, map_add]; ring

end

end KSJ
end

-- ===== module W2 =====
section
open MvPolynomial Finset

namespace KSJ

noncomputable section

variable {n : ℕ}

theorem Ndd_eq {i j : Fin n} (hij : i ≠ j) {f g : Pn n}
    (h : (X i - X j) * g = f - sw i j f) : Ndd i j f = g :=
  mul_left_cancel₀ (X_sub_X_ne_zero hij) (by rw [mul_Ndd hij, h])

lemma Ndd_add {i j : Fin n} (hij : i ≠ j) (f g : Pn n) :
    Ndd i j (f + g) = Ndd i j f + Ndd i j g :=
  Ndd_eq hij (by rw [mul_add, mul_Ndd hij, mul_Ndd hij, map_add]; ring)

lemma Ndd_sub {i j : Fin n} (hij : i ≠ j) (f g : Pn n) :
    Ndd i j (f - g) = Ndd i j f - Ndd i j g :=
  Ndd_eq hij (by rw [mul_sub, mul_Ndd hij, mul_Ndd hij, map_sub]; ring)

lemma Ndd_neg {i j : Fin n} (hij : i ≠ j) (f : Pn n) : Ndd i j (-f) = -Ndd i j f :=
  Ndd_eq hij (by rw [mul_neg, mul_Ndd hij, map_neg]; ring)

lemma Ndd_zero {i j : Fin n} (hij : i ≠ j) : Ndd i j (0 : Pn n) = 0 :=
  Ndd_eq hij (by simp)

lemma Ndd_smul {i j : Fin n} (hij : i ≠ j) (c : ℝ) (f : Pn n) :
    Ndd i j (c • f) = c • Ndd i j f :=
  Ndd_eq hij (by rw [mul_smul_comm, mul_Ndd hij, map_smul, smul_sub])

lemma Ndd_sum {i j : Fin n} (hij : i ≠ j) {ι : Type*} (s : Finset ι) (f : ι → Pn n) :
    Ndd i j (∑ k ∈ s, f k) = ∑ k ∈ s, Ndd i j (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ndd_zero hij]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Ndd_add hij, ih]

lemma Ndd_mul_sym {i j : Fin n} (hij : i ≠ j) {g : Pn n} (hg : sw i j g = g) (f : Pn n) :
    Ndd i j (g * f) = g * Ndd i j f :=
  Ndd_eq hij (by rw [mul_left_comm, mul_Ndd hij, map_mul, hg]; ring)

lemma Ndd_of_sym {i j : Fin n} (hij : i ≠ j) {f : Pn n} (hf : sw i j f = f) : Ndd i j f = 0 :=
  Ndd_eq hij (by rw [hf]; ring)

lemma Ndd_X_left {i j : Fin n} (hij : i ≠ j) : Ndd i j (X i : Pn n) = 1 :=
  Ndd_eq hij (by rw [sw_X]; simp)

lemma Ndd_X_right {i j : Fin n} (hij : i ≠ j) : Ndd i j (X j : Pn n) = -1 :=
  Ndd_eq hij (by rw [sw_X]; simp)

lemma Ndd_one {i j : Fin n} (hij : i ≠ j) : Ndd i j (1 : Pn n) = 0 :=
  Ndd_of_sym hij (by simp)

lemma sw_X_other {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j) : sw i j (X k : Pn n) = X k := by
  rw [sw_X, Equiv.swap_apply_of_ne_of_ne hi hj]

lemma Ndd_comm {i j : Fin n} (hij : i ≠ j) (f : Pn n) : Ndd j i f = -Ndd i j f :=
  Ndd_eq (Ne.symm hij) (by rw [mul_neg, ← neg_mul, neg_sub, mul_Ndd hij, sw_comm])

lemma Ndd_sw {i j : Fin n} (hij : i ≠ j) (f : Pn n) : Ndd i j (sw i j f) = -Ndd i j f :=
  Ndd_eq hij (by rw [mul_neg, mul_Ndd hij, sw_sw]; ring)

/-- `x_j N_ij g - N_ij (x_j g) = s_ij g`. -/
lemma X_Ndd_sub {i j : Fin n} (hij : i ≠ j) (g : Pn n) :
    X j * Ndd i j g - Ndd i j (X j * g) = sw i j g := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero hij)
  rw [mul_sub, mul_left_comm, mul_Ndd hij, mul_Ndd hij, map_mul, sw_X,
    Equiv.swap_apply_right]
  ring

lemma swap_conj (σ : Equiv.Perm (Fin n)) (i j k : Fin n) :
    σ (Equiv.swap i j k) = Equiv.swap (σ i) (σ j) (σ k) := by
  simp only [Equiv.swap_apply_def, σ.injective.eq_iff]
  split_ifs <;> simp_all

lemma rename_sw (σ : Equiv.Perm (Fin n)) (i j : Fin n) (f : Pn n) :
    rename σ (sw i j f) = sw (σ i) (σ j) (rename σ f) := by
  simp only [sw, rename_rename]
  rw [show (⇑σ ∘ ⇑(Equiv.swap i j)) = (⇑(Equiv.swap (σ i) (σ j)) ∘ ⇑σ) from
    funext (fun k => swap_conj σ i j k)]

lemma rename_Ndd (σ : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) (f : Pn n) :
    rename σ (Ndd i j f) = Ndd (σ i) (σ j) (rename σ f) := by
  have h' : σ i ≠ σ j := fun h => hij (σ.injective h)
  symm
  apply Ndd_eq h'
  rw [← rename_X σ i, ← rename_X σ j, ← map_sub, ← map_mul, mul_Ndd hij, map_sub, rename_sw]

/-- The Cherednik operators `ξ_i` (Knop–Sahi §3, 0-indexed). -/
def xi (α : ℝ) (i : Fin n) (f : Pn n) : Pn n :=
  α • (X i * pderiv i f) + ∑ j ∈ univ.filter (· < i), Ndd i j (X j * f) +
    ∑ j ∈ univ.filter (i < ·), X j * Ndd i j f

lemma card_filter_lt (i : Fin n) : (univ.filter (· < i)).card = (i : ℕ) := by
  rw [show univ.filter (· < i) = Finset.Iio i by ext; simp]
  exact Fin.card_Iio i

theorem xi_one (α : ℝ) (i : Fin n) : xi α i (1 : Pn n) = -((i : ℕ) : ℝ) • (1 : Pn n) := by
  unfold xi
  have h1 : ∑ j ∈ univ.filter (· < i), Ndd i j (X j * (1 : Pn n)) =
      ∑ j ∈ univ.filter (· < i), (-1 : Pn n) := by
    apply sum_congr rfl
    intro j hj
    rw [mul_one, Ndd_X_right (ne_of_gt (mem_filter.mp hj).2)]
  have h2 : ∑ j ∈ univ.filter (i < ·), X j * Ndd i j (1 : Pn n) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [Ndd_one (ne_of_lt (mem_filter.mp hj).2), mul_zero]
  rw [h1, h2, sum_const, card_filter_lt, (pderiv i).map_one_eq_zero, mul_zero, smul_zero,
    zero_add, add_zero, smul_neg, neg_smul, Nat.cast_smul_eq_nsmul]

/-- Conjugation of `ξ_k` by a permutation. -/
lemma rename_xi (α : ℝ) (σ : Equiv.Perm (Fin n)) (k : Fin n) (f : Pn n) :
    rename σ (xi α k f) = α • (X (σ k) * pderiv (σ k) (rename σ f)) +
      ∑ l ∈ univ.filter (· < k), Ndd (σ k) (σ l) (X (σ l) * rename σ f) +
      ∑ l ∈ univ.filter (k < ·), X (σ l) * Ndd (σ k) (σ l) (rename σ f) := by
  unfold xi
  rw [map_add, map_add, map_smul, map_mul, rename_X, map_sum, map_sum,
    pderiv_rename σ.injective]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro l hl
    rw [rename_Ndd σ (ne_of_gt (mem_filter.mp hl).2), map_mul, rename_X]
  · apply sum_congr rfl
    intro l hl
    rw [map_mul, rename_X, rename_Ndd σ (ne_of_lt (mem_filter.mp hl).2)]

end

end KSJ
end

-- ===== module W3 =====
section
open MvPolynomial Finset

namespace KSJ

noncomputable section

variable {n : ℕ}

theorem xi_sw_left (α : ℝ) {i j : Fin n} (hj : (j : ℕ) = i + 1) (f : Pn n) :
    xi α i (sw i j f) - sw i j (xi α j f) = f := by
  have hij : i ≠ j := fun h => by rw [h] at hj; omega
  have hlt : univ.filter (· < j) = insert i (univ.filter (· < i)) := by
    ext l; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff]; omega
  have hgt : univ.filter (i < ·) = insert j (univ.filter (j < ·)) := by
    ext l; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff]; omega
  have hσ := rename_xi α (Equiv.swap i j) j f
  have e : (rename (Equiv.swap i j) f : Pn n) = sw i j f := rfl
  have e2 : (rename (Equiv.swap i j) (xi α j f) : Pn n) = sw i j (xi α j f) := rfl
  rw [e, e2, hlt, sum_insert (by simp), Equiv.swap_apply_right, Equiv.swap_apply_left] at hσ
  rw [hσ]
  unfold xi
  rw [hgt, sum_insert (by simp)]
  have s1 : ∑ l ∈ univ.filter (· < i), Ndd i (Equiv.swap i j l) (X (Equiv.swap i j l) * sw i j f)
      = ∑ l ∈ univ.filter (· < i), Ndd i l (X l * sw i j f) := by
    apply sum_congr rfl; intro l hl
    have hl' := (mem_filter.mp hl).2
    rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hl')
      (by intro h; subst h; rw [Fin.lt_def] at hl'; omega)]
  have s2 : ∑ l ∈ univ.filter (j < ·), X (Equiv.swap i j l) * Ndd i (Equiv.swap i j l) (sw i j f)
      = ∑ l ∈ univ.filter (j < ·), X l * Ndd i l (sw i j f) := by
    apply sum_congr rfl; intro l hl
    have hl' := (mem_filter.mp hl).2
    rw [Equiv.swap_apply_of_ne_of_ne
      (by intro h; subst h; rw [Fin.lt_def] at hl'; omega) (ne_of_gt hl')]
  rw [s1, s2]
  have key := X_Ndd_sub hij (sw i j f)
  rw [sw_sw] at key
  linear_combination key

theorem xi_sw_right (α : ℝ) {i j : Fin n} (hj : (j : ℕ) = i + 1) (f : Pn n) :
    xi α j (sw i j f) - sw i j (xi α i f) = -f := by
  have hij : i ≠ j := fun h => by rw [h] at hj; omega
  have hlt : univ.filter (· < j) = insert i (univ.filter (· < i)) := by
    ext l; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff]; omega
  have hgt : univ.filter (i < ·) = insert j (univ.filter (j < ·)) := by
    ext l; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff]; omega
  have hσ := rename_xi α (Equiv.swap i j) i f
  have e : (rename (Equiv.swap i j) f : Pn n) = sw i j f := rfl
  have e2 : (rename (Equiv.swap i j) (xi α i f) : Pn n) = sw i j (xi α i f) := rfl
  rw [e, e2, hgt, sum_insert (by simp), Equiv.swap_apply_right, Equiv.swap_apply_left] at hσ
  rw [hσ]
  unfold xi
  rw [hlt, sum_insert (by simp)]
  have s1 : ∑ l ∈ univ.filter (· < i), Ndd j (Equiv.swap i j l) (X (Equiv.swap i j l) * sw i j f)
      = ∑ l ∈ univ.filter (· < i), Ndd j l (X l * sw i j f) := by
    apply sum_congr rfl; intro l hl
    have hl' := (mem_filter.mp hl).2
    rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hl')
      (by intro h; subst h; rw [Fin.lt_def] at hl'; omega)]
  have s2 : ∑ l ∈ univ.filter (j < ·), X (Equiv.swap i j l) * Ndd j (Equiv.swap i j l) (sw i j f)
      = ∑ l ∈ univ.filter (j < ·), X l * Ndd j l (sw i j f) := by
    apply sum_congr rfl; intro l hl
    have hl' := (mem_filter.mp hl).2
    rw [Equiv.swap_apply_of_ne_of_ne
      (by intro h; subst h; rw [Fin.lt_def] at hl'; omega) (ne_of_gt hl')]
  rw [s1, s2]
  have key := X_Ndd_sub (Ne.symm hij) (sw i j f)
  rw [sw_comm i j, sw_sw] at key
  linear_combination -key

lemma swap_lt_iff {i j k l : Fin n} (hj : (j : ℕ) = i + 1) (hki : k ≠ i) (hkj : k ≠ j) :
    Equiv.swap i j l < k ↔ l < k := by
  have hki' : (k : ℕ) ≠ i := fun h => hki (Fin.ext h)
  have hkj' : (k : ℕ) ≠ j := fun h => hkj (Fin.ext h)
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp only [Fin.lt_def]; omega
  · subst h2; simp only [Fin.lt_def]; omega
  · rfl

lemma lt_swap_iff {i j k l : Fin n} (hj : (j : ℕ) = i + 1) (hki : k ≠ i) (hkj : k ≠ j) :
    k < Equiv.swap i j l ↔ k < l := by
  have hki' : (k : ℕ) ≠ i := fun h => hki (Fin.ext h)
  have hkj' : (k : ℕ) ≠ j := fun h => hkj (Fin.ext h)
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp only [Fin.lt_def]; omega
  · subst h2; simp only [Fin.lt_def]; omega
  · rfl

theorem xi_sw_other (α : ℝ) {i j k : Fin n} (hj : (j : ℕ) = i + 1) (hki : k ≠ i) (hkj : k ≠ j)
    (f : Pn n) : xi α k (sw i j f) = sw i j (xi α k f) := by
  have hσ := rename_xi α (Equiv.swap i j) k f
  have e : (rename (Equiv.swap i j) f : Pn n) = sw i j f := rfl
  have e2 : (rename (Equiv.swap i j) (xi α k f) : Pn n) = sw i j (xi α k f) := rfl
  rw [e, e2, Equiv.swap_apply_of_ne_of_ne hki hkj] at hσ
  have s1 : ∑ l ∈ univ.filter (· < k),
      Ndd k (Equiv.swap i j l) (X (Equiv.swap i j l) * sw i j f) =
      ∑ l ∈ univ.filter (· < k), Ndd k l (X l * sw i j f) := by
    apply Finset.sum_nbij' (Equiv.swap i j) (Equiv.swap i j)
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact (swap_lt_iff hj hki hkj).mpr ha
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact (swap_lt_iff hj hki hkj).mpr ha
    · intro a _; exact Equiv.swap_apply_self i j a
    · intro a _; exact Equiv.swap_apply_self i j a
    · intro a _; rfl
  have s2 : ∑ l ∈ univ.filter (k < ·),
      X (Equiv.swap i j l) * Ndd k (Equiv.swap i j l) (sw i j f) =
      ∑ l ∈ univ.filter (k < ·), X l * Ndd k l (sw i j f) := by
    apply Finset.sum_nbij' (Equiv.swap i j) (Equiv.swap i j)
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact (lt_swap_iff hj hki hkj).mpr ha
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact (lt_swap_iff hj hki hkj).mpr ha
    · intro a _; exact Equiv.swap_apply_self i j a
    · intro a _; exact Equiv.swap_apply_self i j a
    · intro a _; rfl
  rw [hσ, s1, s2]
  rfl

/-! ### The raising operator `Φ` (n = m + 1) -/

variable {m : ℕ}

def cyc (m : ℕ) : Equiv.Perm (Fin (m + 1)) := (finRotate (m + 1)).symm

lemma cyc_zero : cyc m 0 = Fin.last m := by
  unfold cyc
  rw [Equiv.symm_apply_eq, finRotate_apply, Fin.last_add_one]

lemma cyc_succ (k : Fin m) : cyc m k.succ = k.castSucc := by
  unfold cyc
  rw [Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]

/-- `(Φ f)(x) = x_last · f(x_last, x_0, …, x_{m-1})`. -/
def Phi (f : Pn (m + 1)) : Pn (m + 1) := X (Fin.last m) * rename (cyc m) f

theorem xi_Phi (α : ℝ) (i : Fin m) (f : Pn (m + 1)) :
    xi α i.castSucc (Phi f) = Phi (xi α i.succ f) := by
  set g := rename (cyc m) f with hg
  have hne : Fin.last m ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
  have S1 : ∑ l ∈ univ.filter (· < i.castSucc), Ndd i.castSucc l (X l * (X (Fin.last m) * g)) =
      X (Fin.last m) * ∑ l' : Fin m,
        if l' < i then Ndd i.castSucc l'.castSucc (X l'.castSucc * g) else 0 := by
    rw [sum_filter, Fin.sum_univ_castSucc, mul_sum,
      if_neg (not_lt.mpr (Fin.le_last _)), add_zero]
    apply sum_congr rfl; intro l' _
    simp only [Fin.castSucc_lt_castSucc_iff]
    split_ifs with h
    · have h2 : i.castSucc ≠ l'.castSucc := (Fin.castSucc_lt_castSucc_iff.mpr h).ne'
      rw [mul_left_comm, Ndd_mul_sym h2 (sw_X_other hne (Fin.castSucc_lt_last l').ne')]
    · simp
  have S2 : ∑ l ∈ univ.filter (i.castSucc < ·), X l * Ndd i.castSucc l (X (Fin.last m) * g) =
      X (Fin.last m) * Ndd i.castSucc (Fin.last m) (X (Fin.last m) * g) +
      X (Fin.last m) * ∑ l' : Fin m,
        if i < l' then X l'.castSucc * Ndd i.castSucc l'.castSucc g else 0 := by
    rw [sum_filter, Fin.sum_univ_castSucc, mul_sum, if_pos (Fin.castSucc_lt_last i),
      add_comm _ (X (Fin.last m) * Ndd i.castSucc (Fin.last m) (X (Fin.last m) * g))]
    congr 1
    apply sum_congr rfl; intro l' _
    simp only [Fin.castSucc_lt_castSucc_iff]
    split_ifs with h
    · have h2 : i.castSucc ≠ l'.castSucc := (Fin.castSucc_lt_castSucc_iff.mpr h).ne
      rw [Ndd_mul_sym h2 (sw_X_other hne (Fin.castSucc_lt_last l').ne')]
      ring
    · simp
  have T1 : ∑ l ∈ univ.filter (· < i.succ),
      Ndd (cyc m i.succ) (cyc m l) (X (cyc m l) * g) =
      Ndd i.castSucc (Fin.last m) (X (Fin.last m) * g) + ∑ l' : Fin m,
        if l' < i then Ndd i.castSucc l'.castSucc (X l'.castSucc * g) else 0 := by
    rw [sum_filter, Fin.sum_univ_succ, if_pos (Fin.succ_pos i), cyc_zero]
    simp only [cyc_succ, Fin.succ_lt_succ_iff]
  have T2 : ∑ l ∈ univ.filter (i.succ < ·),
      X (cyc m l) * Ndd (cyc m i.succ) (cyc m l) g = ∑ l' : Fin m,
        if i < l' then X l'.castSucc * Ndd i.castSucc l'.castSucc g else 0 := by
    rw [sum_filter, Fin.sum_univ_succ, if_neg (not_lt.mpr (Fin.zero_le _)), zero_add]
    simp only [cyc_succ, Fin.succ_lt_succ_iff]
  have hpd : pderiv i.castSucc (X (Fin.last m) * g) = X (Fin.last m) * pderiv i.castSucc g := by
    rw [Derivation.leibniz, pderiv_X_of_ne hne]
    simp
  unfold Phi
  rw [rename_xi, ← hg, cyc_succ]
  rw [cyc_succ] at T1 T2
  unfold xi
  rw [hpd, S1, S2, T1, T2]
  generalize (∑ l' : Fin m,
    if l' < i then Ndd i.castSucc l'.castSucc (X l'.castSucc * g) else 0) = A
  generalize (∑ l' : Fin m,
    if i < l' then X l'.castSucc * Ndd i.castSucc l'.castSucc g else 0) = B
  simp only [mul_add, mul_smul_comm]
  ring

theorem xi_Phi_last (α : ℝ) (f : Pn (m + 1)) :
    xi α (Fin.last m) (Phi f) = Phi (xi α 0 f + α • f) := by
  set g := rename (cyc m) f with hg
  have S1 : ∑ l ∈ univ.filter (· < Fin.last m), Ndd (Fin.last m) l (X l * (X (Fin.last m) * g)) =
      X (Fin.last m) * ∑ l' : Fin m, X l'.castSucc * Ndd (Fin.last m) l'.castSucc g := by
    rw [sum_filter, Fin.sum_univ_castSucc, mul_sum, if_neg (lt_irrefl _), add_zero]
    apply sum_congr rfl; intro l' _
    rw [if_pos (Fin.castSucc_lt_last l')]
    have h2 : Fin.last m ≠ l'.castSucc := (Fin.castSucc_lt_last l').ne'
    rw [← mul_assoc, Ndd_mul_sym h2 (by
      rw [map_mul, sw_X, sw_X, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm])]
    ring
  have S2 : ∑ l ∈ univ.filter (Fin.last m < ·), X l * Ndd (Fin.last m) l (X (Fin.last m) * g) =
      0 := by
    apply sum_eq_zero; intro l hl
    exact absurd (mem_filter.mp hl).2 (not_lt.mpr (Fin.le_last _))
  have T1 : ∑ l ∈ univ.filter (· < (0 : Fin (m + 1))),
      Ndd (cyc m 0) (cyc m l) (X (cyc m l) * g) = 0 := by
    apply sum_eq_zero; intro l hl
    exact absurd (mem_filter.mp hl).2 (Fin.not_lt_zero _)
  have T2 : ∑ l ∈ univ.filter ((0 : Fin (m + 1)) < ·),
      X (cyc m l) * Ndd (cyc m 0) (cyc m l) g =
      ∑ l' : Fin m, X l'.castSucc * Ndd (Fin.last m) l'.castSucc g := by
    rw [sum_filter, Fin.sum_univ_succ, if_neg (lt_irrefl _), zero_add, cyc_zero]
    apply sum_congr rfl; intro l' _
    rw [if_pos (Fin.succ_pos l'), cyc_succ]
  have hpd : pderiv (Fin.last m) (X (Fin.last m) * g) =
      X (Fin.last m) * pderiv (Fin.last m) g + g := by
    rw [Derivation.leibniz, pderiv_X_self]
    simp
  unfold Phi
  rw [map_add, map_smul, rename_xi, ← hg, cyc_zero]
  rw [cyc_zero] at T1 T2
  unfold xi
  rw [hpd, S1, S2, T1, T2]
  generalize (∑ l' : Fin m, X l'.castSucc * Ndd (Fin.last m) l'.castSucc g) = A
  simp only [mul_add, mul_smul_comm, smul_add]
  ring

end

end KSJ
end

-- ===== module W4 =====
section
open MvPolynomial Finset

namespace KSJ

noncomputable section

variable {n : ℕ}

/-- `F` is a simultaneous eigenfunction of the Cherednik operators with spectrum `v`. -/
def IsEig (α : ℝ) (v : Fin n → ℝ) (F : Pn n) : Prop := ∀ k, xi α k F = v k • F

lemma xi_add (α : ℝ) (k : Fin n) (f g : Pn n) : xi α k (f + g) = xi α k f + xi α k g := by
  unfold xi
  rw [map_add, mul_add, smul_add]
  have h1 : ∑ j ∈ univ.filter (· < k), Ndd k j (X j * (f + g)) =
      ∑ j ∈ univ.filter (· < k), Ndd k j (X j * f) + ∑ j ∈ univ.filter (· < k), Ndd k j (X j * g) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro j hj
    rw [mul_add, Ndd_add (ne_of_gt (mem_filter.mp hj).2)]
  have h2 : ∑ j ∈ univ.filter (k < ·), X j * Ndd k j (f + g) =
      ∑ j ∈ univ.filter (k < ·), X j * Ndd k j f + ∑ j ∈ univ.filter (k < ·), X j * Ndd k j g := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro j hj
    rw [Ndd_add (ne_of_lt (mem_filter.mp hj).2), mul_add]
  rw [h1, h2]; ring

lemma xi_smul (α : ℝ) (k : Fin n) (c : ℝ) (f : Pn n) : xi α k (c • f) = c • xi α k f := by
  unfold xi
  have h1 : ∑ j ∈ univ.filter (· < k), Ndd k j (X j * (c • f)) =
      c • ∑ j ∈ univ.filter (· < k), Ndd k j (X j * f) := by
    rw [smul_sum]; apply sum_congr rfl; intro j hj
    rw [mul_smul_comm, Ndd_smul (ne_of_gt (mem_filter.mp hj).2)]
  have h2 : ∑ j ∈ univ.filter (k < ·), X j * Ndd k j (c • f) =
      c • ∑ j ∈ univ.filter (k < ·), X j * Ndd k j f := by
    rw [smul_sum]; apply sum_congr rfl; intro j hj
    rw [Ndd_smul (ne_of_lt (mem_filter.mp hj).2), mul_smul_comm]
  rw [h1, h2, Derivation.map_smul, mul_smul_comm, smul_add, smul_add, smul_comm α c]

lemma IsEig.smul {α : ℝ} {v : Fin n → ℝ} {F : Pn n} (h : IsEig α v F) (c : ℝ) :
    IsEig α v (c • F) := by
  intro k; rw [xi_smul, h k, smul_comm]

/-- Intertwiner (Knop–Sahi Prop. 4.3): from spectrum `v` to `v ∘ swap i j`. -/
theorem IsEig.intertwine {α : ℝ} {v : Fin n → ℝ} {F : Pn n} (h : IsEig α v F)
    {i j : Fin n} (hj : (j : ℕ) = i + 1) :
    IsEig α (v ∘ Equiv.swap i j) ((v j - v i) • sw i j F + F) := by
  have hij : i ≠ j := fun h => by rw [h] at hj; omega
  intro k
  rw [xi_add, xi_smul, Function.comp_apply]
  by_cases hki : k = i
  · subst hki
    have e := xi_sw_left α hj F
    rw [Equiv.swap_apply_left, sub_eq_iff_eq_add.mp e, h, h, map_smul]
    simp only [smul_add, smul_smul]
    module
  · by_cases hkj : k = j
    · subst hkj
      have e := xi_sw_right α hj F
      rw [Equiv.swap_apply_right, sub_eq_iff_eq_add.mp e, h, h, map_smul]
      simp only [smul_add, smul_smul]
      module
    · rw [xi_sw_other α hj hki hkj, h, map_smul, Equiv.swap_apply_of_ne_of_ne hki hkj]
      simp only [smul_add, smul_smul]
      module

variable {m : ℕ}

lemma Phi_smul (c : ℝ) (f : Pn (m + 1)) : Phi (c • f) = c • Phi f := by
  unfold Phi; rw [map_smul, mul_smul_comm]

lemma Phi_add (f g : Pn (m + 1)) : Phi (f + g) = Phi f + Phi g := by
  unfold Phi; rw [map_add, mul_add]

/-- Spectrum after the raising operator. -/
def phiSpec (α : ℝ) (v : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.lastCases (v 0 + α) (fun i => v i.succ)

theorem IsEig.Phi {α : ℝ} {v : Fin (m + 1) → ℝ} {F : Pn (m + 1)} (h : IsEig α v F) :
    IsEig α (phiSpec α v) (Phi F) := by
  intro k
  induction k using Fin.lastCases with
  | last =>
    rw [xi_Phi_last, h, ← add_smul, Phi_smul, phiSpec, Fin.lastCases_last]
  | cast i =>
    rw [xi_Phi, h, Phi_smul, phiSpec, Fin.lastCases_castSucc]

end

end KSJ
end

-- ===== module W5 =====
section
/-! W5: generalized tableaux of composition shape and the Knop–Sahi combinatorial polynomial
`Ft α η = ∑_{T 0-admissible} d_T(α) x^T` (Knop–Sahi §5; columns 0-indexed here). -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {n : ℕ}

def IsBox (η : Fin n → ℕ) (p : Fin n × ℕ) : Prop := p.2 < η p.1

abbrev Box (η : Fin n → ℕ) := {p : Fin n × ℕ // IsBox η p}

instance (η : Fin n → ℕ) : Fintype (Box η) :=
  Fintype.subtype ((univ ×ˢ range (∑ i, η i)).filter (fun p => p.2 < η p.1)) (by
    intro p
    simp only [mem_filter, mem_product, mem_univ, mem_range, true_and, IsBox]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨lt_of_lt_of_le h (Finset.single_le_sum (fun i _ => Nat.zero_le (η i))
        (mem_univ p.1)), h⟩)

instance (η : Fin n → ℕ) : DecidableEq (Box η) := Classical.decEq _

/-- Extension of a tableau by `0` outside the diagram. -/
def ext {η : Fin n → ℕ} [NeZero n] (T : Box η → Fin n) (p : Fin n × ℕ) : Fin n :=
  if h : IsBox η p then T ⟨p, h⟩ else 0

lemma ext_box {η : Fin n → ℕ} [NeZero n] (T : Box η → Fin n) (s : Box η) : ext T s.1 = T s := by
  obtain ⟨p, hp⟩ := s
  unfold ext; rw [dif_pos hp]

/-- 0-admissible (Knop–Sahi §5 a)–c)). -/
def Adm0 [NeZero n] (η : Fin n → ℕ) (T : Box η → Fin n) : Prop :=
  (∀ p q, IsBox η p → IsBox η q → p ≠ q → p.2 = q.2 → ext T p ≠ ext T q) ∧
  (∀ p q, IsBox η p → IsBox η q → q.1 < p.1 → q.2 + 1 = p.2 → ext T p ≠ ext T q) ∧
  (∀ p, IsBox η p → p.2 = 0 → p.1 ≤ ext T p)

/-- 0-critical box. -/
def Crit0 [NeZero n] (η : Fin n → ℕ) (T : Box η → Fin n) (p : Fin n × ℕ) : Prop :=
  if p.2 = 0 then ext T p = p.1 else ext T p = ext T (p.1, p.2 - 1)

/-- The twisted hook `d_η(s) = α(a(s)+1) + l'(s) + l''(s) + 1`. -/
def hk (α : ℝ) (η : Fin n → ℕ) (p : Fin n × ℕ) : ℝ :=
  α * ((η p.1 : ℝ) - p.2) +
    (((univ.filter (fun k => k < p.1 ∧ p.2 ≤ η k ∧ η k < η p.1)).card +
      (univ.filter (fun k => p.1 < k ∧ p.2 < η k ∧ η k ≤ η p.1)).card + 1 : ℕ) : ℝ)

def wt [NeZero n] (α : ℝ) (η : Fin n → ℕ) (T : Box η → Fin n) : ℝ :=
  ∏ s : Box η, if Crit0 η T s.1 then hk α η s.1 else 1

def mono {η : Fin n → ℕ} (T : Box η → Fin n) : Pn n := ∏ s : Box η, X (T s)

/-- The combinatorial (nonsymmetric) Jack polynomial `F_η` of Knop–Sahi Thm 5.1. -/
def Ft [NeZero n] (α : ℝ) (η : Fin n → ℕ) : Pn n :=
  ∑ T : Box η → Fin n, if Adm0 η T then wt α η T • mono T else 0

lemma hk_pos {α : ℝ} (hα : 0 < α) (η : Fin n → ℕ) {p : Fin n × ℕ} (hp : IsBox η p) :
    0 < hk α η p := by
  unfold hk
  have h1 : (0 : ℝ) < (η p.1 : ℝ) - p.2 := by
    have : (p.2 : ℝ) < η p.1 := by exact_mod_cast hp
    linarith
  have h2 : (0 : ℝ) ≤ (((univ.filter (fun k => k < p.1 ∧ p.2 ≤ η k ∧ η k < η p.1)).card +
      (univ.filter (fun k => p.1 < k ∧ p.2 < η k ∧ η k ≤ η p.1)).card + 1 : ℕ) : ℝ) := by positivity
  nlinarith [mul_pos hα h1]

end

end KSJ
end

-- ===== module W6 =====
section
/-! W6: Knop–Sahi Lemma 5.3, `F_{Φη} = d_{Φη}(last,0) · Φ(F_η)`. -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {m : ℕ}

def phiC (η : Fin (m + 1) → ℕ) : Fin (m + 1) → ℕ := Fin.lastCases (η 0 + 1) (fun i => η i.succ)

@[simp] lemma phiC_last (η : Fin (m + 1) → ℕ) : phiC η (Fin.last m) = η 0 + 1 := by
  simp [phiC]

@[simp] lemma phiC_cs (η : Fin (m + 1) → ℕ) (i : Fin m) : phiC η i.castSucc = η i.succ := by
  simp [phiC]

def embP (p : Fin (m + 1) × ℕ) : Fin (m + 1) × ℕ :=
  if h : p.1 = 0 then (Fin.last m, p.2 + 1) else ((p.1.pred h).castSucc, p.2)

def pullP (q : Fin (m + 1) × ℕ) : Fin (m + 1) × ℕ :=
  if h : q.1 = Fin.last m then (0, q.2 - 1) else ((q.1.castPred h).succ, q.2)

def lb (m : ℕ) : Fin (m + 1) × ℕ := (Fin.last m, 0)

@[simp] lemma embP_zero (c : ℕ) : embP ((0 : Fin (m + 1)), c) = (Fin.last m, c + 1) := by
  simp [embP]

@[simp] lemma embP_succ (k : Fin m) (c : ℕ) : embP (k.succ, c) = (k.castSucc, c) := by
  simp [embP, Fin.succ_ne_zero]

lemma isBox_lb (η : Fin (m + 1) → ℕ) : IsBox (phiC η) (lb m) := by
  simp [IsBox, lb]

lemma isBox_embP {η : Fin (m + 1) → ℕ} {p : Fin (m + 1) × ℕ} (hp : IsBox η p) :
    IsBox (phiC η) (embP p) := by
  obtain ⟨r, c⟩ := p
  induction r using Fin.cases with
  | zero => simp only [embP_zero, IsBox, phiC_last]; simp only [IsBox] at hp; omega
  | succ k => simpa [IsBox] using hp

lemma embP_ne_lb (p : Fin (m + 1) × ℕ) : embP p ≠ lb m := by
  obtain ⟨r, c⟩ := p
  induction r using Fin.cases with
  | zero => simp [lb]
  | succ k => simp [lb, (Fin.castSucc_lt_last k).ne]

lemma box_cases_phi {η : Fin (m + 1) → ℕ} {q : Fin (m + 1) × ℕ} (hq : IsBox (phiC η) q) :
    q = lb m ∨ ∃ p, IsBox η p ∧ q = embP p := by
  obtain ⟨r, c⟩ := q
  induction r using Fin.lastCases with
  | last =>
    rcases Nat.eq_zero_or_pos c with h | h
    · left; simp [lb, h]
    · right
      refine ⟨(0, c - 1), ?_, ?_⟩
      · simp only [IsBox, phiC_last] at hq ⊢; omega
      · simp only [embP_zero]; congr 1; omega
  | cast k =>
    right
    refine ⟨(k.succ, c), ?_, by simp⟩
    simpa [IsBox] using hq

lemma box_cases (η : Fin (m + 1) → ℕ) {p : Fin (m + 1) × ℕ} (hp : IsBox η p) :
    (p.1 = 0 ∧ p.2 < η 0) ∨ ∃ k : Fin m, p.1 = k.succ ∧ p.2 < η k.succ := by
  obtain ⟨r, c⟩ := p
  induction r using Fin.cases with
  | zero => left; exact ⟨rfl, hp⟩
  | succ k => right; exact ⟨k, rfl, hp⟩

lemma embP_injective {p q : Fin (m + 1) × ℕ} (h : embP p = embP q) : p = q := by
  obtain ⟨r, c⟩ := p
  obtain ⟨r', c'⟩ := q
  induction r using Fin.cases with
  | zero =>
    induction r' using Fin.cases with
    | zero => simp_all
    | succ k => simp at h; exact absurd h.1.symm (Fin.castSucc_lt_last k).ne
  | succ k =>
    induction r' using Fin.cases with
    | zero => simp [(Fin.castSucc_lt_last k).ne] at h
    | succ k' => simp_all

/-- The tableau `T ↦ T^` of Knop–Sahi's proof of Lemma 5.3. -/
def up {η : Fin (m + 1) → ℕ} (T : Box η → Fin (m + 1)) : Box (phiC η) → Fin (m + 1) :=
  fun b => if b.1 = lb m then Fin.last m else cyc m (ext T (pullP b.1))

def down {η : Fin (m + 1) → ℕ} (T' : Box (phiC η) → Fin (m + 1)) : Box η → Fin (m + 1) :=
  fun s => (cyc m).symm (ext T' (embP s.1))

lemma pullP_embP (p : Fin (m + 1) × ℕ) : pullP (embP p) = p := by
  obtain ⟨r, c⟩ := p
  induction r using Fin.cases with
  | zero => simp [pullP]
  | succ k => simp [pullP, (Fin.castSucc_lt_last k).ne]

lemma ext_up_embP {η : Fin (m + 1) → ℕ} (T : Box η → Fin (m + 1)) {p : Fin (m + 1) × ℕ}
    (hp : IsBox η p) : ext (up T) (embP p) = cyc m (ext T p) := by
  unfold ext
  rw [dif_pos (isBox_embP hp)]
  simp only [up, if_neg (embP_ne_lb p), pullP_embP]
  unfold ext
  rw [dif_pos hp]

lemma ext_up_lb {η : Fin (m + 1) → ℕ} (T : Box η → Fin (m + 1)) :
    ext (up T) (lb m) = Fin.last m := by
  unfold ext
  rw [dif_pos (isBox_lb η)]
  simp [up]

lemma down_up {η : Fin (m + 1) → ℕ} (T : Box η → Fin (m + 1)) : down (up T) = T := by
  funext s
  simp only [down]
  rw [ext_up_embP T s.2, Equiv.symm_apply_apply, ext_box]

lemma up_down {η : Fin (m + 1) → ℕ} (T' : Box (phiC η) → Fin (m + 1))
    (h : T' ⟨lb m, isBox_lb η⟩ = Fin.last m) : up (down T') = T' := by
  funext b
  obtain ⟨q, hq⟩ := b
  simp only [up]
  rcases box_cases_phi hq with rfl | ⟨p, hp, rfl⟩
  · simp [h]
  · rw [if_neg (embP_ne_lb p), pullP_embP]
    unfold ext; rw [dif_pos hp]
    simp only [down, Equiv.apply_symm_apply]
    unfold ext; rw [dif_pos (isBox_embP hp)]

lemma isBox_pullP {η : Fin (m + 1) → ℕ} {q : Fin (m + 1) × ℕ} (hq : IsBox (phiC η) q)
    (hne : q ≠ lb m) : IsBox η (pullP q) := by
  rcases box_cases_phi hq with rfl | ⟨p, hp, rfl⟩
  · exact absurd rfl hne
  · rwa [pullP_embP]

lemma embP_pullP {η : Fin (m + 1) → ℕ} {q : Fin (m + 1) × ℕ} (hq : IsBox (phiC η) q)
    (hne : q ≠ lb m) : embP (pullP q) = q := by
  rcases box_cases_phi hq with rfl | ⟨p, hp, rfl⟩
  · exact absurd rfl hne
  · rw [pullP_embP]

lemma ne_lb_of_mem {η : Fin (m + 1) → ℕ} {b : Box (phiC η)}
    (hb : b ∈ (univ : Finset (Box (phiC η))).erase ⟨lb m, isBox_lb η⟩) : b.1 ≠ lb m := by
  intro h
  exact (mem_erase.mp hb).1 (Subtype.ext h)

/-- Products over the boxes of `Φη`. -/
lemma prod_box_phi {M : Type*} [CommMonoid M] (η : Fin (m + 1) → ℕ) (g : Fin (m + 1) × ℕ → M) :
    ∏ b : Box (phiC η), g b.1 = g (lb m) * ∏ s : Box η, g (embP s.1) := by
  rw [← Finset.mul_prod_erase univ (fun b : Box (phiC η) => g b.1) (mem_univ ⟨lb m, isBox_lb η⟩)]
  congr 1
  exact Finset.prod_bij'
    (fun b hb => (⟨pullP b.1, isBox_pullP b.2 (ne_lb_of_mem hb)⟩ : Box η))
    (fun s _ => (⟨embP s.1, isBox_embP s.2⟩ : Box (phiC η)))
    (fun _ _ => mem_univ _)
    (fun s _ => mem_erase.mpr ⟨fun h => embP_ne_lb s.1 (congrArg Subtype.val h), mem_univ _⟩)
    (fun b hb => Subtype.ext (embP_pullP b.2 (ne_lb_of_mem hb)))
    (fun s _ => Subtype.ext (pullP_embP s.1))
    (fun b hb => congrArg g (embP_pullP b.2 (ne_lb_of_mem hb)).symm)

theorem mono_up {η : Fin (m + 1) → ℕ} (T : Box η → Fin (m + 1)) : mono (up T) = Phi (mono T) := by
  unfold mono Phi
  have h1 : ∏ s : Box (phiC η), (X (up T s) : Pn (m + 1)) =
      ∏ s : Box (phiC η), (X (ext (up T) s.1) : Pn (m + 1)) := by
    apply prod_congr rfl; intro s _; rw [ext_box]
  rw [h1, prod_box_phi η (fun p => (X (ext (up T) p) : Pn (m + 1))), ext_up_lb, map_prod]
  congr 1
  apply prod_congr rfl; intro s _
  rw [ext_up_embP T s.2, rename_X, ext_box]

end

end KSJ
end

-- ===== module W7 =====
section
/-! W7: admissibility, criticality and hooks under `T ↦ T^`; Knop–Sahi Lemma 5.3. -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {m : ℕ}

lemma cyc_eq_last_iff (t : Fin (m + 1)) : cyc m t = Fin.last m ↔ t = 0 := by
  rw [← cyc_zero]; exact (cyc m).injective.eq_iff

lemma cs_le_cyc {k : Fin m} {t : Fin (m + 1)} (h : k.succ ≤ t) : k.castSucc ≤ cyc m t := by
  induction t using Fin.cases with
  | zero => exact absurd h (not_le.mpr (Fin.succ_pos k))
  | succ t' =>
    rw [cyc_succ, Fin.castSucc_le_castSucc_iff]
    exact Fin.succ_le_succ_iff.mp h

lemma succ_le_of_cs_le_cyc {k : Fin m} {t : Fin (m + 1)} (h : k.castSucc ≤ cyc m t)
    (h0 : t ≠ 0) : k.succ ≤ t := by
  induction t using Fin.cases with
  | zero => exact absurd rfl h0
  | succ t' =>
    rw [cyc_succ, Fin.castSucc_le_castSucc_iff] at h
    exact Fin.succ_le_succ_iff.mpr h

lemma cyc_ne_iff (a b : Fin (m + 1)) : cyc m a ≠ cyc m b ↔ a ≠ b :=
  not_congr (cyc m).injective.eq_iff

theorem adm_up_of {η : Fin (m + 1) → ℕ} {T : Box η → Fin (m + 1)} (hT : Adm0 η T) :
    Adm0 (phiC η) (up T) := by
  obtain ⟨h1, h2, h3⟩ := hT
  refine ⟨?_, ?_, ?_⟩
  · intro q1 q2 hq1 hq2 hne hcol
    rcases box_cases_phi hq1 with rfl | ⟨p1, hp1, rfl⟩ <;>
      rcases box_cases_phi hq2 with rfl | ⟨p2, hp2, rfl⟩
    · exact absurd rfl hne
    · rw [ext_up_lb, ext_up_embP T hp2]
      obtain ⟨r2, c2⟩ := p2
      induction r2 using Fin.cases with
      | zero => simp [lb] at hcol
      | succ k =>
        simp [lb] at hcol
        intro h
        have h0 := (cyc_eq_last_iff _).mp h.symm
        have := h3 _ hp2 hcol.symm
        rw [h0] at this
        exact absurd this (not_le.mpr (Fin.succ_pos k))
    · rw [ext_up_lb, ext_up_embP T hp1]
      obtain ⟨r1, c1⟩ := p1
      induction r1 using Fin.cases with
      | zero => simp [lb] at hcol
      | succ k =>
        simp [lb] at hcol
        intro h
        have h0 := (cyc_eq_last_iff _).mp h
        have := h3 _ hp1 hcol
        rw [h0] at this
        exact absurd this (not_le.mpr (Fin.succ_pos k))
    · rw [ext_up_embP T hp1, ext_up_embP T hp2, cyc_ne_iff]
      have hne' : p1 ≠ p2 := fun h => hne (by rw [h])
      obtain ⟨r1, c1⟩ := p1
      obtain ⟨r2, c2⟩ := p2
      induction r1 using Fin.cases with
      | zero =>
        induction r2 using Fin.cases with
        | zero =>
          simp at hcol
          exact absurd (by rw [hcol]) hne'
        | succ k =>
          simp at hcol
          exact (h2 _ _ hp2 hp1 (Fin.succ_pos k) (by simp [hcol])).symm
      | succ k =>
        induction r2 using Fin.cases with
        | zero =>
          simp at hcol
          exact h2 _ _ hp1 hp2 (Fin.succ_pos k) (by simp [hcol])
        | succ k' =>
          simp at hcol
          exact h1 _ _ hp1 hp2 hne' (by simp [hcol])
  · intro q1 q2 hq1 hq2 hrow hcol
    rcases box_cases_phi hq1 with rfl | ⟨p1, hp1, rfl⟩
    · simp [lb] at hcol
    rcases box_cases_phi hq2 with rfl | ⟨p2, hp2, rfl⟩
    · exact absurd hrow (not_lt.mpr (Fin.le_last _))
    rw [ext_up_embP T hp1, ext_up_embP T hp2, cyc_ne_iff]
    obtain ⟨r1, c1⟩ := p1
    obtain ⟨r2, c2⟩ := p2
    induction r1 using Fin.cases with
    | zero =>
      induction r2 using Fin.cases with
      | zero => simp at hrow
      | succ k =>
        simp at hcol
        refine (h1 _ _ hp2 hp1 ?_ (by simp [hcol])).symm
        simp
    | succ k =>
      induction r2 using Fin.cases with
      | zero => simp at hrow; exact absurd hrow (not_lt.mpr (Fin.le_last _))
      | succ k' =>
        simp at hrow hcol
        exact h2 _ _ hp1 hp2 (Fin.succ_lt_succ_iff.mpr hrow) (by simp [hcol])
  · intro q hq hcol
    rcases box_cases_phi hq with rfl | ⟨p, hp, rfl⟩
    · rw [ext_up_lb]; simp [lb]
    rw [ext_up_embP T hp]
    obtain ⟨r, c⟩ := p
    induction r using Fin.cases with
    | zero => simp at hcol
    | succ k =>
      simp at hcol ⊢
      exact cs_le_cyc (h3 _ hp hcol)

theorem adm_of_up {η : Fin (m + 1) → ℕ} {T : Box η → Fin (m + 1)} (hT : Adm0 (phiC η) (up T)) :
    Adm0 η T := by
  obtain ⟨g1, g2, g3⟩ := hT
  refine ⟨?_, ?_, ?_⟩
  · intro p1 p2 hp1 hp2 hne hcol
    rw [← cyc_ne_iff, ← ext_up_embP T hp1, ← ext_up_embP T hp2]
    obtain ⟨r1, c1⟩ := p1
    obtain ⟨r2, c2⟩ := p2
    simp only at hcol
    subst hcol
    induction r1 using Fin.cases with
    | zero =>
      induction r2 using Fin.cases with
      | zero => exact absurd rfl hne
      | succ k =>
        refine g2 _ _ (isBox_embP hp1) (isBox_embP hp2) ?_ ?_
        · simp [Fin.castSucc_lt_last]
        · simp
    | succ k =>
      induction r2 using Fin.cases with
      | zero =>
        refine (g2 _ _ (isBox_embP hp2) (isBox_embP hp1) ?_ ?_).symm
        · simp [Fin.castSucc_lt_last]
        · simp
      | succ k' =>
        refine g1 _ _ (isBox_embP hp1) (isBox_embP hp2) ?_ (by simp)
        intro h
        simp at h
        exact hne (by rw [h])
  · intro p1 p2 hp1 hp2 hrow hcol
    rw [← cyc_ne_iff, ← ext_up_embP T hp1, ← ext_up_embP T hp2]
    obtain ⟨r1, c1⟩ := p1
    obtain ⟨r2, c2⟩ := p2
    simp only at hrow hcol
    induction r1 using Fin.cases with
    | zero => exact absurd hrow (Fin.not_lt_zero _)
    | succ k =>
      induction r2 using Fin.cases with
      | zero =>
        refine g1 _ _ (isBox_embP hp1) (isBox_embP hp2) ?_ ?_
        · simp [(Fin.castSucc_lt_last k).ne]
        · simp [← hcol]
      | succ k' =>
        refine g2 _ _ (isBox_embP hp1) (isBox_embP hp2) ?_ ?_
        · simpa using hrow
        · simp [← hcol]
  · intro p hp hcol
    obtain ⟨r, c⟩ := p
    simp only at hcol
    subst hcol
    induction r using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ k =>
      have e1 := g3 _ (isBox_embP hp) (by simp)
      rw [ext_up_embP T hp] at e1
      simp only [embP_succ] at e1
      have e2 := g1 _ _ (isBox_embP hp) (isBox_lb η) (by
        simp [lb, (Fin.castSucc_lt_last k).ne]) (by simp [lb])
      rw [ext_up_embP T hp, ext_up_lb] at e2
      exact succ_le_of_cs_le_cyc e1 (fun h => e2 (by rw [h, cyc_zero]))

theorem adm_up_iff {η : Fin (m + 1) → ℕ} (T : Box η → Fin (m + 1)) :
    Adm0 (phiC η) (up T) ↔ Adm0 η T := ⟨adm_of_up, adm_up_of⟩

end

end KSJ
end

-- ===== module W8a =====
section
/-! W8: criticality and hooks under `T ↦ T^`, and Knop–Sahi Lemma 5.3. -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {m : ℕ}

lemma crit_up_lb {η : Fin (m + 1) → ℕ} (T : Box η → Fin (m + 1)) :
    Crit0 (phiC η) (up T) (lb m) := by
  unfold Crit0
  rw [if_pos (show (lb m).2 = 0 from rfl), ext_up_lb]
  rfl

lemma crit_up_embP {η : Fin (m + 1) → ℕ} (T : Box η → Fin (m + 1)) {p : Fin (m + 1) × ℕ}
    (hp : IsBox η p) : Crit0 (phiC η) (up T) (embP p) ↔ Crit0 η T p := by
  obtain ⟨r, c⟩ := p
  induction r using Fin.cases with
  | zero =>
    simp only [embP_zero, Crit0]
    rw [if_neg (Nat.succ_ne_zero c), Nat.add_sub_cancel, ← embP_zero, ext_up_embP T hp]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [show (Fin.last m, 0) = lb m from rfl, ext_up_lb, if_pos rfl, cyc_eq_last_iff]
    · have hb : IsBox η ((0 : Fin (m + 1)), c - 1) := by simp only [IsBox] at hp ⊢; omega
      have e : (Fin.last m, c) = embP ((0 : Fin (m + 1)), c - 1) := by
        rw [embP_zero]; congr 1; omega
      rw [e, ext_up_embP T hb, if_neg hc.ne', (cyc m).injective.eq_iff]
  | succ k =>
    simp only [embP_succ, Crit0]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [if_pos rfl, if_pos rfl, ← embP_succ, ext_up_embP T hp, ← cyc_succ,
        (cyc m).injective.eq_iff]
    · have hb : IsBox η (k.succ, c - 1) := by simp only [IsBox] at hp ⊢; omega
      rw [if_neg hc.ne', if_neg hc.ne', ← embP_succ, ext_up_embP T hp, ← embP_succ,
        ext_up_embP T hb, (cyc m).injective.eq_iff]

lemma card_filter_succ (P : Fin (m + 1) → Prop) [DecidablePred P] :
    (univ.filter P).card = (if P 0 then 1 else 0) + (univ.filter (fun k : Fin m => P k.succ)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]

lemma card_filter_cs (P : Fin (m + 1) → Prop) [DecidablePred P] :
    (univ.filter P).card =
      (univ.filter (fun k : Fin m => P k.castSucc)).card + (if P (Fin.last m) then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]


end

end KSJ
end

-- ===== module W8b =====
section
open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {m : ℕ}

lemma hk_embP (α : ℝ) (η : Fin (m + 1) → ℕ) {p : Fin (m + 1) × ℕ} (hp : IsBox η p) :
    hk α (phiC η) (embP p) = hk α η p := by
  obtain ⟨r, c⟩ := p
  induction r using Fin.cases with
  | zero =>
    simp only [embP_zero, hk, phiC_last]
    have A1 : (univ.filter (fun k => k < Fin.last m ∧ c + 1 ≤ phiC η k ∧
        phiC η k < η 0 + 1)).card = (univ.filter (fun k : Fin m =>
        c < η k.succ ∧ η k.succ ≤ η 0)).card := by
      rw [card_filter_cs, if_neg (by simp)]
      simp only [phiC_cs, Fin.castSucc_lt_last, true_and, add_zero]
      congr 1; apply filter_congr; intro k _; omega
    have B1 : (univ.filter (fun k => Fin.last m < k ∧ c + 1 < phiC η k ∧
        phiC η k ≤ η 0 + 1)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro k _ h; exact absurd h.1 (not_lt.mpr (Fin.le_last k))
    have A2 : (univ.filter (fun k => k < (0 : Fin (m + 1)) ∧ c ≤ η k ∧ η k < η 0)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro k _ h; exact absurd h.1 (Fin.not_lt_zero k)
    have B2 : (univ.filter (fun k => (0 : Fin (m + 1)) < k ∧ c < η k ∧ η k ≤ η 0)).card =
        (univ.filter (fun k : Fin m => c < η k.succ ∧ η k.succ ≤ η 0)).card := by
      rw [card_filter_succ, if_neg (by simp)]
      simp only [Fin.succ_pos, true_and, zero_add]
    rw [A1, B1, A2, B2]
    push_cast
    ring
  | succ k =>
    simp only [embP_succ, hk, phiC_cs]
    have A1 : (univ.filter (fun k' => k' < k.castSucc ∧ c ≤ phiC η k' ∧
        phiC η k' < η k.succ)).card = (univ.filter (fun k' : Fin m =>
        k' < k ∧ c ≤ η k'.succ ∧ η k'.succ < η k.succ)).card := by
      rw [card_filter_cs, if_neg (by simp [not_lt.mpr (Fin.le_last _)])]
      simp only [phiC_cs, Fin.castSucc_lt_castSucc_iff, add_zero]
    have B1 : (univ.filter (fun k' => k.castSucc < k' ∧ c < phiC η k' ∧
        phiC η k' ≤ η k.succ)).card = (univ.filter (fun k' : Fin m =>
        k < k' ∧ c < η k'.succ ∧ η k'.succ ≤ η k.succ)).card +
        (if c ≤ η 0 ∧ η 0 < η k.succ then 1 else 0) := by
      rw [card_filter_cs]
      simp only [phiC_cs, Fin.castSucc_lt_castSucc_iff, phiC_last, Fin.castSucc_lt_last, true_and]
      congr 1
      apply if_congr _ rfl rfl
      omega
    have A2 : (univ.filter (fun k' => k' < k.succ ∧ c ≤ η k' ∧ η k' < η k.succ)).card =
        (if c ≤ η 0 ∧ η 0 < η k.succ then 1 else 0) + (univ.filter (fun k' : Fin m =>
        k' < k ∧ c ≤ η k'.succ ∧ η k'.succ < η k.succ)).card := by
      rw [card_filter_succ]
      simp only [Fin.succ_pos, true_and, Fin.succ_lt_succ_iff]
    have B2 : (univ.filter (fun k' => k.succ < k' ∧ c < η k' ∧ η k' ≤ η k.succ)).card =
        (univ.filter (fun k' : Fin m => k < k' ∧ c < η k'.succ ∧ η k'.succ ≤ η k.succ)).card := by
      rw [card_filter_succ, if_neg (by simp [Fin.not_lt_zero]), zero_add]
      simp only [Fin.succ_lt_succ_iff]
    rw [A1, B1, A2, B2]
    push_cast
    ring


end

end KSJ
end

-- ===== module W8c =====
section
open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {m : ℕ}

theorem wt_up (α : ℝ) {η : Fin (m + 1) → ℕ} (T : Box η → Fin (m + 1)) :
    wt α (phiC η) (up T) = hk α (phiC η) (lb m) * wt α η T := by
  unfold wt
  rw [prod_box_phi η (fun p => if Crit0 (phiC η) (up T) p then hk α (phiC η) p else 1),
    if_pos (crit_up_lb T)]
  congr 1
  apply prod_congr rfl; intro s _
  simp only [crit_up_embP T s.2, hk_embP α η s.2]

lemma Phi_sum {ι : Type*} (s : Finset ι) (f : ι → Pn (m + 1)) :
    Phi (∑ i ∈ s, f i) = ∑ i ∈ s, Phi (f i) := by
  unfold Phi; rw [map_sum, mul_sum]

lemma Phi_zero : Phi (0 : Pn (m + 1)) = 0 := by unfold Phi; simp

/-- Knop–Sahi Lemma 5.3. -/
theorem Ft_Phi (α : ℝ) (η : Fin (m + 1) → ℕ) :
    Ft α (phiC η) = hk α (phiC η) (lb m) • Phi (Ft α η) := by
  unfold Ft
  have hz : ∀ T' : Box (phiC η) → Fin (m + 1), T' ⟨lb m, isBox_lb η⟩ ≠ Fin.last m →
      (if Adm0 (phiC η) T' then wt α (phiC η) T' • mono T' else 0) = 0 := by
    intro T' hT'
    rw [if_neg]
    intro hA
    apply hT'
    have := hA.2.2 (lb m) (isBox_lb η) rfl
    rw [ext_box T' ⟨lb m, isBox_lb η⟩] at this
    exact Fin.last_le_iff.mp this
  rw [← Finset.sum_filter_of_ne (p := fun T' : Box (phiC η) → Fin (m + 1) =>
    T' ⟨lb m, isBox_lb η⟩ = Fin.last m) (fun T' _ h => by_contra (fun hc => h (hz T' hc)))]
  have hre : ∑ T : Box η → Fin (m + 1), (if Adm0 (phiC η) (up T) then
      wt α (phiC η) (up T) • mono (up T) else 0) =
      ∑ T' ∈ univ.filter (fun T' : Box (phiC η) → Fin (m + 1) =>
        T' ⟨lb m, isBox_lb η⟩ = Fin.last m),
        (if Adm0 (phiC η) T' then wt α (phiC η) T' • mono T' else 0) := by
    apply Finset.sum_nbij' up down
    · intro T _
      rw [mem_filter]
      exact ⟨mem_univ _, by unfold up; rw [if_pos rfl]⟩
    · intro T' _; exact mem_univ _
    · intro T _; exact down_up T
    · intro T' hT'; exact up_down T' (mem_filter.mp hT').2
    · intro T _; rfl
  rw [← hre, Phi_sum, smul_sum]
  apply sum_congr rfl; intro T _
  rw [adm_up_iff]
  split_ifs
  · rw [wt_up, mono_up, Phi_smul, smul_smul]
  · rw [Phi_zero, smul_zero]

end

end KSJ
end

-- ===== module W9 =====
section
/-! W9: the spectrum `η̄` (Knop–Sahi Lemma 3.1) and its transformation laws. -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {n : ℕ}

/-- `η̄_k = α η_k - #{l < k : η_k ≤ η_l} - #{l > k : η_k < η_l}`. -/
def ebar (α : ℝ) (η : Fin n → ℕ) (k : Fin n) : ℝ :=
  α * η k - (((univ.filter (fun l => l < k ∧ η k ≤ η l)).card +
    (univ.filter (fun l => k < l ∧ η k < η l)).card : ℕ) : ℝ)

lemma ebar_zero (α : ℝ) (k : Fin n) : ebar α (fun _ => 0) k = -((k : ℕ) : ℝ) := by
  unfold ebar
  have h1 : (univ.filter (fun l : Fin n => l < k ∧ 0 ≤ 0)).card = (k : ℕ) := by
    simp only [le_refl, and_true]; exact card_filter_lt k
  have h2 : (univ.filter (fun l : Fin n => k < l ∧ 0 < 0)).card = 0 := by simp
  rw [h1, h2]; simp

lemma card_filter_comp_swap (i j : Fin n) (P : Fin n → Prop) [DecidablePred P] :
    (univ.filter (fun l => P (Equiv.swap i j l))).card = (univ.filter P).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp (Equiv.swap i j) (fun l => if P l then 1 else 0)

lemma sum_split {M : Type*} [AddCommMonoid M] {i j : Fin n} (hij : i ≠ j) (g : Fin n → M) :
    ∑ k, g k = g i + g j + ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j), g k := by
  rw [← Finset.add_sum_erase univ g (mem_univ i)]
  rw [← Finset.add_sum_erase (univ.erase i) (a := j) g (by simp [Ne.symm hij])]
  rw [add_assoc]
  congr 3
  ext k; simp [and_comm]

lemma card_split {i j : Fin n} (hij : i ≠ j) (P : Fin n → Prop) [DecidablePred P] :
    (univ.filter P).card = (if P i then 1 else 0) + (if P j then 1 else 0) +
      ((univ.filter (fun k => k ≠ i ∧ k ≠ j)).filter P).card := by
  rw [Finset.card_filter, Finset.card_filter, sum_split hij]

/-- Swapping two adjacent unequal parts permutes the spectrum. -/
theorem ebar_swap (α : ℝ) (η : Fin n → ℕ) {i j : Fin n} (hj : (j : ℕ) = i + 1) (hne : η i ≠ η j)
    (k : Fin n) : ebar α (η ∘ Equiv.swap i j) k = ebar α η (Equiv.swap i j k) := by
  have hij : i ≠ j := fun h => by rw [h] at hj; omega
  by_cases hki : k = i
  · subst hki
    rw [Equiv.swap_apply_left]
    unfold ebar
    simp only [Function.comp_apply, Equiv.swap_apply_left]
    congr 2
    have hc1 := card_split hij (fun l => l < k ∧ η j ≤ η (Equiv.swap k j l))
    have hc2 := card_split hij (fun l => k < l ∧ η j < η (Equiv.swap k j l))
    have hc3 := card_split hij (fun l => l < j ∧ η j ≤ η l)
    have hc4 := card_split hij (fun l => j < l ∧ η j < η l)
    have e1 : ((univ.filter (fun k' => k' ≠ k ∧ k' ≠ j)).filter
        (fun l => l < k ∧ η j ≤ η (Equiv.swap k j l))) =
        ((univ.filter (fun k' => k' ≠ k ∧ k' ≠ j)).filter (fun l => l < j ∧ η j ≤ η l)) := by
      ext l
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at h4
        refine ⟨⟨h1, h2⟩, ?_, h4⟩
        rw [Fin.lt_def] at h3 ⊢; omega
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        refine ⟨⟨h1, h2⟩, ?_, h4⟩
        have h1' : (l : ℕ) ≠ k := fun h => h1 (Fin.ext h)
        have h2' : (l : ℕ) ≠ j := fun h => h2 (Fin.ext h)
        rw [Fin.lt_def] at h3 ⊢; omega
    have e2 : ((univ.filter (fun k' => k' ≠ k ∧ k' ≠ j)).filter
        (fun l => k < l ∧ η j < η (Equiv.swap k j l))) =
        ((univ.filter (fun k' => k' ≠ k ∧ k' ≠ j)).filter (fun l => j < l ∧ η j < η l)) := by
      ext l
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at h4
        refine ⟨⟨h1, h2⟩, ?_, h4⟩
        have h2' : (l : ℕ) ≠ j := fun h => h2 (Fin.ext h)
        rw [Fin.lt_def] at h3 ⊢; omega
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        refine ⟨⟨h1, h2⟩, ?_, h4⟩
        rw [Fin.lt_def] at h3 ⊢; omega
    rw [hc1, hc2, hc3, hc4, e1, e2]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, lt_irrefl, false_and, if_false]
    have hkj : k < j := by rw [Fin.lt_def]; omega
    simp only [hkj, true_and, not_lt.mpr hkj.le, false_and, if_false]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [not_le.mpr h, not_lt.mpr h.le] <;> omega
    · simp [h.le, h] <;> omega
  · by_cases hkj : k = j
    · subst hkj
      rw [Equiv.swap_apply_right]
      unfold ebar
      simp only [Function.comp_apply, Equiv.swap_apply_right]
      congr 2
      have hc1 := card_split hij (fun l => l < k ∧ η i ≤ η (Equiv.swap i k l))
      have hc2 := card_split hij (fun l => k < l ∧ η i < η (Equiv.swap i k l))
      have hc3 := card_split hij (fun l => l < i ∧ η i ≤ η l)
      have hc4 := card_split hij (fun l => i < l ∧ η i < η l)
      have e1 : ((univ.filter (fun k' => k' ≠ i ∧ k' ≠ k)).filter
          (fun l => l < k ∧ η i ≤ η (Equiv.swap i k l))) =
          ((univ.filter (fun k' => k' ≠ i ∧ k' ≠ k)).filter (fun l => l < i ∧ η i ≤ η l)) := by
        ext l
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at h4
          refine ⟨⟨h1, h2⟩, ?_, h4⟩
          have h1' : (l : ℕ) ≠ i := fun h => h1 (Fin.ext h)
          rw [Fin.lt_def] at h3 ⊢; omega
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          refine ⟨⟨h1, h2⟩, ?_, h4⟩
          rw [Fin.lt_def] at h3 ⊢; omega
      have e2 : ((univ.filter (fun k' => k' ≠ i ∧ k' ≠ k)).filter
          (fun l => k < l ∧ η i < η (Equiv.swap i k l))) =
          ((univ.filter (fun k' => k' ≠ i ∧ k' ≠ k)).filter (fun l => i < l ∧ η i < η l)) := by
        ext l
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at h4
          refine ⟨⟨h1, h2⟩, ?_, h4⟩
          rw [Fin.lt_def] at h3 ⊢; omega
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          refine ⟨⟨h1, h2⟩, ?_, h4⟩
          have h1' : (l : ℕ) ≠ i := fun h => h1 (Fin.ext h)
          have h2' : (l : ℕ) ≠ k := fun h => h2 (Fin.ext h)
          rw [Fin.lt_def] at h3 ⊢; omega
      rw [hc1, hc2, hc3, hc4, e1, e2]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, lt_irrefl, false_and, if_false]
      have hik : i < k := by rw [Fin.lt_def]; omega
      simp only [hik, true_and, not_lt.mpr hik.le, false_and, if_false]
      rcases lt_or_gt_of_ne hne with h | h
      · simp [h.le, h] <;> omega
      · simp [not_le.mpr h, not_lt.mpr h.le] <;> omega
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
      unfold ebar
      simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
      have hA : (univ.filter (fun l => l < k ∧ η k ≤ η (Equiv.swap i j l))).card =
          (univ.filter (fun l => l < k ∧ η k ≤ η l)).card := by
        rw [← card_filter_comp_swap i j (fun l => l < k ∧ η k ≤ η l)]
        refine congrArg Finset.card (filter_congr (fun l _ => ?_))
        rw [swap_lt_iff hj hki hkj]
      have hB : (univ.filter (fun l => k < l ∧ η k < η (Equiv.swap i j l))).card =
          (univ.filter (fun l => k < l ∧ η k < η l)).card := by
        rw [← card_filter_comp_swap i j (fun l => k < l ∧ η k < η l)]
        refine congrArg Finset.card (filter_congr (fun l _ => ?_))
        rw [lt_swap_iff hj hki hkj]
      rw [hA, hB]

lemma card_and_add_card_and_not (Q R : Fin n → Prop) [DecidablePred Q] [DecidablePred R] :
    (univ.filter (fun l => Q l ∧ R l)).card + (univ.filter (fun l => Q l ∧ ¬ R l)).card =
      (univ.filter Q).card := by
  rw [← filter_filter, ← filter_filter]
  exact card_filter_add_card_filter_not _

/-- Knop–Sahi: `d_η(i+1,1) - 1 = η̄_{i+1} - η̄_i` when `η_i = 0 ≠ η_{i+1}`. -/
theorem hk_sub_one (α : ℝ) (η : Fin n → ℕ) {i j : Fin n} (hj : (j : ℕ) = i + 1)
    (hi0 : η i = 0) (hj0 : η j ≠ 0) :
    hk α η (j, 0) - 1 = ebar α η j - ebar α η i := by
  have hij : i ≠ j := fun h => by rw [h] at hj; omega
  have key1 : (univ.filter (fun l => l < j ∧ 0 ≤ η l ∧ η l < η j)).card +
      (univ.filter (fun l => l < j ∧ η j ≤ η l)).card = (j : ℕ) := by
    rw [← card_filter_lt j, ← card_and_add_card_and_not (fun l => l < j) (fun l => η l < η j)]
    congr 1
    · congr 1; apply filter_congr; intro l _; simp
    · congr 1; apply filter_congr; intro l _; simp [not_lt]
  have key2 : (univ.filter (fun l => j < l ∧ 0 < η l ∧ η l ≤ η j)).card +
      (univ.filter (fun l => j < l ∧ η j < η l)).card =
      (univ.filter (fun l => j < l ∧ 0 < η l)).card := by
    rw [← card_and_add_card_and_not (fun l => j < l ∧ 0 < η l) (fun l => η l ≤ η j)]
    congr 1
    · congr 1; apply filter_congr; intro l _; tauto
    · congr 1; apply filter_congr; intro l _
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, by omega⟩
  have key3 : (univ.filter (fun l => l < i ∧ η i ≤ η l)).card = (i : ℕ) := by
    rw [← card_filter_lt i]; congr 1; apply filter_congr; intro l _; simp [hi0]
  have key4 : (univ.filter (fun l => i < l ∧ η i < η l)).card =
      (univ.filter (fun l => j < l ∧ 0 < η l)).card + 1 := by
    have hset : univ.filter (fun l => i < l ∧ η i < η l) =
        insert j (univ.filter (fun l => j < l ∧ 0 < η l)) := by
      ext l; simp only [mem_filter, mem_univ, true_and, mem_insert, hi0]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hl : l = j
        · left; exact hl
        · right; refine ⟨?_, h2⟩
          have hl' : (l : ℕ) ≠ j := fun h => hl (Fin.ext h)
          rw [Fin.lt_def] at h1 ⊢; omega
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨by rw [Fin.lt_def]; omega, Nat.pos_of_ne_zero hj0⟩
        · exact ⟨by rw [Fin.lt_def] at h1 ⊢; omega, h2⟩
    rw [hset, card_insert_of_notMem (by simp)]
  unfold hk ebar
  dsimp only
  have k1 := congrArg (Nat.cast : ℕ → ℝ) key1
  have k2 := congrArg (Nat.cast : ℕ → ℝ) key2
  have k3 := congrArg (Nat.cast : ℕ → ℝ) key3
  have k4 := congrArg (Nat.cast : ℕ → ℝ) key4
  have hjr : ((j : ℕ) : ℝ) = (i : ℕ) + 1 := by exact_mod_cast hj
  rw [hi0] at k3 k4 ⊢
  push_cast at k1 k2 k3 k4 ⊢
  linarith

end

end KSJ
end

-- ===== module W10 =====
section
/-! W10: moving row `j = i+1` up to the empty row `i` (Knop–Sahi proof of Lemma 5.2), part 1:
box and tableau maps, monomials, admissibility. -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {n : ℕ} [NeZero n]

section Move

variable (i j : Fin n)

def mvP (p : Fin n × ℕ) : Fin n × ℕ := (Equiv.swap i j p.1, p.2)

lemma mvP_mvP (p : Fin n × ℕ) : mvP i j (mvP i j p) = p := by
  simp [mvP]

variable {i j}
variable {η : Fin n → ℕ}

lemma isBox_mvP_iff (p : Fin n × ℕ) : IsBox (η ∘ Equiv.swap i j) (mvP i j p) ↔ IsBox η p := by
  simp [IsBox, mvP]

lemma isBox_mvP_iff' (q : Fin n × ℕ) : IsBox η (mvP i j q) ↔ IsBox (η ∘ Equiv.swap i j) q := by
  simp [IsBox, mvP]

def mvT (T : Box η → Fin n) : Box (η ∘ Equiv.swap i j) → Fin n :=
  fun b => T ⟨mvP i j b.1, (isBox_mvP_iff' b.1).mpr b.2⟩

def umvT (U : Box (η ∘ Equiv.swap i j) → Fin n) : Box η → Fin n :=
  fun s => U ⟨mvP i j s.1, (isBox_mvP_iff s.1).mpr s.2⟩

/-- Label swap `i ↔ j` on a tableau of any shape. -/
def sT {ν : Fin n → ℕ} (i j : Fin n) (T : Box ν → Fin n) : Box ν → Fin n :=
  fun s => Equiv.swap i j (T s)

lemma umvT_mvT (T : Box η → Fin n) : umvT (i := i) (j := j) (mvT T) = T := by
  funext s; simp only [umvT, mvT, mvP_mvP]

lemma mvT_umvT (U : Box (η ∘ Equiv.swap i j) → Fin n) : mvT (umvT U) = U := by
  funext s; simp only [umvT, mvT, mvP_mvP]

lemma sT_sT {ν : Fin n → ℕ} (T : Box ν → Fin n) : sT i j (sT i j T) = T := by
  funext s; simp [sT]

lemma ext_mvT (T : Box η → Fin n) (q : Fin n × ℕ) :
    ext (mvT (i := i) (j := j) T) q = ext T (mvP i j q) := by
  unfold ext
  by_cases hq : IsBox (η ∘ Equiv.swap i j) q
  · rw [dif_pos hq, dif_pos ((isBox_mvP_iff' q).mpr hq)]; rfl
  · rw [dif_neg hq, dif_neg (fun h => hq ((isBox_mvP_iff' q).mp h))]

lemma ext_sT {ν : Fin n → ℕ} (T : Box ν → Fin n) {p : Fin n × ℕ} (hp : IsBox ν p) :
    ext (sT i j T) p = Equiv.swap i j (ext T p) := by
  unfold ext; rw [dif_pos hp, dif_pos hp]; rfl

lemma mono_mvT (T : Box η → Fin n) : mono (mvT (i := i) (j := j) T) = mono T := by
  unfold mono mvT
  exact Finset.prod_nbij' (fun b => (⟨mvP i j b.1, (isBox_mvP_iff' b.1).mpr b.2⟩ : Box η))
    (fun s => (⟨mvP i j s.1, (isBox_mvP_iff s.1).mpr s.2⟩ : Box (η ∘ Equiv.swap i j)))
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun b _ => Subtype.ext (mvP_mvP i j b.1)) (fun s _ => Subtype.ext (mvP_mvP i j s.1))
    (fun _ _ => rfl)

lemma mono_sT {ν : Fin n → ℕ} (T : Box ν → Fin n) : mono (sT i j T) = sw i j (mono T) := by
  unfold mono sT sw
  rw [map_prod]
  apply prod_congr rfl; intro s _
  rw [rename_X]

/-- Rows other than `i`: the transposition of adjacent rows keeps their order. -/
lemma swap_lt_swap_iff (hj : (j : ℕ) = i + 1) {r1 r2 : Fin n} (h1 : r1 ≠ i) (h2 : r2 ≠ i) :
    Equiv.swap i j r1 < Equiv.swap i j r2 ↔ r1 < r2 := by
  have h1' : (r1 : ℕ) ≠ i := fun h => h1 (Fin.ext h)
  have h2' : (r2 : ℕ) ≠ i := fun h => h2 (Fin.ext h)
  by_cases a : r1 = j <;> by_cases b : r2 = j
  · rw [a, b]; simp
  · have b' : (r2 : ℕ) ≠ j := fun h => b (Fin.ext h)
    rw [a, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2 b, Fin.lt_def, Fin.lt_def]
    omega
  · have a' : (r1 : ℕ) ≠ j := fun h => a (Fin.ext h)
    rw [b, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 a, Fin.lt_def, Fin.lt_def]
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne h1 a, Equiv.swap_apply_of_ne_of_ne h2 b]

lemma row_ne_of_box (hi0 : η i = 0) {p : Fin n × ℕ} (hp : IsBox η p) : p.1 ≠ i := by
  intro h; simp only [IsBox, h, hi0] at hp; omega

lemma mvP_ne_iff {p q : Fin n × ℕ} : mvP i j p ≠ mvP i j q ↔ p ≠ q := by
  constructor
  · intro h e; exact h (by rw [e])
  · intro h e; exact h (by rw [← mvP_mvP i j p, e, mvP_mvP])

/-- (a) and (b) of admissibility are preserved by moving the row. -/
theorem adm_ab_mv (hj : (j : ℕ) = i + 1) (hi0 : η i = 0) (T : Box η → Fin n) :
    ((∀ p q, IsBox (η ∘ Equiv.swap i j) p → IsBox (η ∘ Equiv.swap i j) q → p ≠ q → p.2 = q.2 →
        ext (mvT (i := i) (j := j) T) p ≠ ext (mvT (i := i) (j := j) T) q) ∧
      (∀ p q, IsBox (η ∘ Equiv.swap i j) p → IsBox (η ∘ Equiv.swap i j) q → q.1 < p.1 →
        q.2 + 1 = p.2 → ext (mvT (i := i) (j := j) T) p ≠ ext (mvT (i := i) (j := j) T) q)) ↔
    ((∀ p q, IsBox η p → IsBox η q → p ≠ q → p.2 = q.2 → ext T p ≠ ext T q) ∧
      (∀ p q, IsBox η p → IsBox η q → q.1 < p.1 → q.2 + 1 = p.2 → ext T p ≠ ext T q)) := by
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨fun p q hp hq hne hc => ?_, fun p q hp hq hr hc => ?_⟩
    · have := ha (mvP i j p) (mvP i j q) ((isBox_mvP_iff p).mpr hp) ((isBox_mvP_iff q).mpr hq)
        (mvP_ne_iff.mpr hne) (by simpa [mvP] using hc)
      rwa [ext_mvT, ext_mvT, mvP_mvP, mvP_mvP] at this
    · have := hb (mvP i j p) (mvP i j q) ((isBox_mvP_iff p).mpr hp) ((isBox_mvP_iff q).mpr hq)
        (by simp only [mvP]; exact (swap_lt_swap_iff hj (row_ne_of_box hi0 hq)
          (row_ne_of_box hi0 hp)).mpr hr) (by simpa [mvP] using hc)
      rwa [ext_mvT, ext_mvT, mvP_mvP, mvP_mvP] at this
  · rintro ⟨ha, hb⟩
    refine ⟨fun p q hp hq hne hc => ?_, fun p q hp hq hr hc => ?_⟩
    · rw [ext_mvT, ext_mvT]
      exact ha _ _ ((isBox_mvP_iff' p).mpr hp) ((isBox_mvP_iff' q).mpr hq) (mvP_ne_iff.mpr hne)
        (by simpa [mvP] using hc)
    · rw [ext_mvT, ext_mvT]
      have hp' := (isBox_mvP_iff' p).mpr hp
      have hq' := (isBox_mvP_iff' q).mpr hq
      refine hb _ _ hp' hq' ?_ (by simpa [mvP] using hc)
      have := swap_lt_swap_iff hj (row_ne_of_box hi0 hq') (row_ne_of_box hi0 hp')
      simp only [mvP, Equiv.swap_apply_self] at this ⊢
      exact this.mp hr

/-- (a) and (b) are preserved by the label swap (any shape). -/
theorem adm_ab_sT {ν : Fin n → ℕ} (T : Box ν → Fin n) :
    ((∀ p q, IsBox ν p → IsBox ν q → p ≠ q → p.2 = q.2 → ext (sT i j T) p ≠ ext (sT i j T) q) ∧
      (∀ p q, IsBox ν p → IsBox ν q → q.1 < p.1 → q.2 + 1 = p.2 →
        ext (sT i j T) p ≠ ext (sT i j T) q)) ↔
    ((∀ p q, IsBox ν p → IsBox ν q → p ≠ q → p.2 = q.2 → ext T p ≠ ext T q) ∧
      (∀ p q, IsBox ν p → IsBox ν q → q.1 < p.1 → q.2 + 1 = p.2 → ext T p ≠ ext T q)) := by
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨fun p q hp hq hne hc => ?_, fun p q hp hq hr hc => ?_⟩
    · have := ha p q hp hq hne hc
      rwa [ext_sT T hp, ext_sT T hq, ne_eq, (Equiv.swap i j).injective.eq_iff] at this
    · have := hb p q hp hq hr hc
      rwa [ext_sT T hp, ext_sT T hq, ne_eq, (Equiv.swap i j).injective.eq_iff] at this
  · rintro ⟨ha, hb⟩
    refine ⟨fun p q hp hq hne hc => ?_, fun p q hp hq hr hc => ?_⟩
    · rw [ext_sT T hp, ext_sT T hq, ne_eq, (Equiv.swap i j).injective.eq_iff]
      exact ha p q hp hq hne hc
    · rw [ext_sT T hp, ext_sT T hq, ne_eq, (Equiv.swap i j).injective.eq_iff]
      exact hb p q hp hq hr hc

end Move

end

end KSJ
end

-- ===== module W11 =====
section
/-! W11: criticality, hooks and weights under moving row `j` to row `i` (KS Lemma 5.2). -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {n : ℕ} [NeZero n] {i j : Fin n} {η : Fin n → ℕ}

lemma crit_mvT (hi0 : η i = 0) (T : Box η → Fin n) {p : Fin n × ℕ} (hp : IsBox η p)
    (hp0 : ¬ (p.1 = j ∧ p.2 = 0)) :
    Crit0 (η ∘ Equiv.swap i j) (mvT (i := i) (j := j) T) (mvP i j p) ↔ Crit0 η T p := by
  obtain ⟨r, c⟩ := p
  have hri : r ≠ i := row_ne_of_box hi0 hp
  unfold Crit0
  simp only [mvP, ext_mvT, mvP_mvP]
  by_cases hc : c = 0
  · subst hc
    have hrj : r ≠ j := fun h => hp0 ⟨h, rfl⟩
    simp only [if_true, mvP, Equiv.swap_apply_of_ne_of_ne hri hrj]
  · simp only [hc, if_false, mvP, Equiv.swap_apply_self]

lemma crit_mvT_j (T : Box η → Fin n) :
    Crit0 (η ∘ Equiv.swap i j) (mvT (i := i) (j := j) T) (i, 0) ↔ ext T (j, 0) = i := by
  unfold Crit0
  simp [ext_mvT, mvP]

lemma crit_j (T : Box η → Fin n) : Crit0 η T (j, 0) ↔ ext T (j, 0) = j := by
  unfold Crit0; simp

lemma crit_sT_mvT (hi0 : η i = 0) (T : Box η → Fin n) {p : Fin n × ℕ} (hp : IsBox η p) :
    Crit0 (η ∘ Equiv.swap i j) (sT i j (mvT (i := i) (j := j) T)) (mvP i j p) ↔ Crit0 η T p := by
  obtain ⟨r, c⟩ := p
  have hb : IsBox (η ∘ Equiv.swap i j) (mvP i j (r, c)) := (isBox_mvP_iff _).mpr hp
  unfold Crit0
  rw [ext_sT _ hb, ext_mvT, mvP_mvP]
  by_cases hc : c = 0
  · subst hc
    simp only [mvP, if_true]
    exact (Equiv.swap i j).injective.eq_iff
  · have hb2 : IsBox (η ∘ Equiv.swap i j) (Equiv.swap i j r, c - 1) := by
      simp only [IsBox, Function.comp_apply, Equiv.swap_apply_self] at hp ⊢; omega
    simp only [mvP, hc, if_false]
    rw [ext_sT _ hb2, ext_mvT]
    simp only [mvP, Equiv.swap_apply_self]
    exact (Equiv.swap i j).injective.eq_iff

lemma lt_swap_j_iff (hj : (j : ℕ) = i + 1) (k : Fin n) : Equiv.swap i j k < i ↔ k < i := by
  by_cases h1 : k = i
  · rw [h1, Equiv.swap_apply_left, Fin.lt_def, Fin.lt_def]; omega
  · by_cases h2 : k = j
    · rw [h2, Equiv.swap_apply_right, Fin.lt_def, Fin.lt_def]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem hk_mvP (α : ℝ) (hj : (j : ℕ) = i + 1) (hi0 : η i = 0) (hj0 : η j ≠ 0)
    {p : Fin n × ℕ} (hp : IsBox η p) :
    hk α (η ∘ Equiv.swap i j) (mvP i j p) = hk α η p - (if p.1 = j ∧ p.2 = 0 then 1 else 0) := by
  have hij : i ≠ j := fun h => by rw [h] at hj; omega
  obtain ⟨r, c⟩ := p
  have hri : r ≠ i := row_ne_of_box hi0 hp
  unfold hk
  simp only [mvP, Function.comp_apply, Equiv.swap_apply_self]
  by_cases hrj : r = j
  · subst hrj
    rw [Equiv.swap_apply_right]
    -- counts below
    have A1 : (univ.filter (fun k => k < i ∧ c ≤ η (Equiv.swap i r k) ∧
        η (Equiv.swap i r k) < η r)).card =
        (univ.filter (fun k => k < i ∧ c ≤ η k ∧ η k < η r)).card := by
      rw [← card_filter_comp_swap i r (fun k => k < i ∧ c ≤ η k ∧ η k < η r)]
      refine congrArg Finset.card (filter_congr (fun k _ => ?_))
      rw [lt_swap_j_iff hj]
    have A2 : (univ.filter (fun k => k < r ∧ c ≤ η k ∧ η k < η r)).card =
        (univ.filter (fun k => k < i ∧ c ≤ η k ∧ η k < η r)).card + (if c = 0 then 1 else 0) := by
      have hset : univ.filter (fun k => k < r ∧ c ≤ η k ∧ η k < η r) =
          (if c = 0 then insert i else id) (univ.filter (fun k => k < i ∧ c ≤ η k ∧ η k < η r)) := by
        ext k
        split_ifs with hc
        · subst hc
          simp only [mem_filter, mem_univ, true_and, mem_insert, zero_le]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hk : k = i
            · left; exact hk
            · right; refine ⟨?_, h2⟩
              have hk' : (k : ℕ) ≠ i := fun h => hk (Fin.ext h)
              rw [Fin.lt_def] at h1 ⊢; omega
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨by rw [Fin.lt_def]; omega, by rw [hi0]; exact Nat.pos_of_ne_zero hj0⟩
            · exact ⟨by rw [Fin.lt_def] at h1 ⊢; omega, h2⟩
        · simp only [id, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2, h3⟩
            refine ⟨?_, h2, h3⟩
            have hk : k ≠ i := by rintro rfl; rw [hi0] at h2; omega
            have hk' : (k : ℕ) ≠ i := fun h => hk (Fin.ext h)
            rw [Fin.lt_def] at h1 ⊢; omega
          · rintro ⟨h1, h2, h3⟩; exact ⟨by rw [Fin.lt_def] at h1 ⊢; omega, h2, h3⟩
      rw [hset]
      split_ifs with hc
      · rw [card_insert_of_notMem (by simp)]
      · simp
    have B1 : (univ.filter (fun k => i < k ∧ c < η (Equiv.swap i r k) ∧
        η (Equiv.swap i r k) ≤ η r)).card =
        (univ.filter (fun k => r < k ∧ c < η k ∧ η k ≤ η r)).card := by
      rw [← card_filter_comp_swap i r (fun k => r < k ∧ c < η k ∧ η k ≤ η r)]
      refine congrArg Finset.card (filter_congr (fun k _ => ?_))
      by_cases h1 : k = i
      · rw [h1, Equiv.swap_apply_left]; simp only [lt_irrefl, false_and]
      · by_cases h2 : k = r
        · rw [h2, Equiv.swap_apply_right, hi0]
          constructor
          · intro h; exact absurd h.2.1 (Nat.not_lt_zero _)
          · intro h; exact absurd h.1 (by rw [Fin.lt_def]; omega)
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have h1' : (k : ℕ) ≠ i := fun h => h1 (Fin.ext h)
          have h2' : (k : ℕ) ≠ r := fun h => h2 (Fin.ext h)
          exact and_congr_left' (by rw [Fin.lt_def, Fin.lt_def]; omega)
    rw [A1, B1, A2]
    by_cases hc : c = 0
    · subst hc
      simp only [eq_self_iff_true, and_self, if_true]
      push_cast; ring
    · simp only [hc, and_false, if_false]
      push_cast; ring
  · rw [Equiv.swap_apply_of_ne_of_ne hri hrj]
    rw [if_neg (fun h => hrj h.1), sub_zero]
    have hA : (univ.filter (fun k => k < r ∧ c ≤ η (Equiv.swap i j k) ∧
        η (Equiv.swap i j k) < η r)).card = (univ.filter (fun k => k < r ∧ c ≤ η k ∧ η k < η r)).card := by
      rw [← card_filter_comp_swap i j (fun k => k < r ∧ c ≤ η k ∧ η k < η r)]
      refine congrArg Finset.card (filter_congr (fun k _ => ?_))
      rw [swap_lt_iff hj hri hrj]
    have hB : (univ.filter (fun k => r < k ∧ c < η (Equiv.swap i j k) ∧
        η (Equiv.swap i j k) ≤ η r)).card = (univ.filter (fun k => r < k ∧ c < η k ∧ η k ≤ η r)).card := by
      rw [← card_filter_comp_swap i j (fun k => r < k ∧ c < η k ∧ η k ≤ η r)]
      refine congrArg Finset.card (filter_congr (fun k _ => ?_))
      rw [lt_swap_iff hj hri hrj]
    rw [hA, hB]

end

end KSJ
end

-- ===== module W12 =====
section
/-! W12: weights, admissibility classes and Knop–Sahi Lemma 5.2:
`d · F_{s_i η} = (d - 1) s_i F_η + F_η` for `η_i = 0 ≠ η_{i+1}`, `d = d_η(i+1, 1)`. -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {n : ℕ} [NeZero n] {i j : Fin n} {η : Fin n → ℕ}

lemma prod_mv {M : Type*} [CommMonoid M] (f : Fin n × ℕ → M) :
    ∏ b : Box (η ∘ Equiv.swap i j), f b.1 = ∏ s : Box η, f (mvP i j s.1) :=
  Finset.prod_nbij' (fun b => (⟨mvP i j b.1, (isBox_mvP_iff' b.1).mpr b.2⟩ : Box η))
    (fun s => (⟨mvP i j s.1, (isBox_mvP_iff s.1).mpr s.2⟩ : Box (η ∘ Equiv.swap i j)))
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun b _ => Subtype.ext (mvP_mvP i j b.1)) (fun s _ => Subtype.ext (mvP_mvP i j s.1))
    (fun b _ => by simp [mvP_mvP])

lemma isBox_j (hj0 : η j ≠ 0) : IsBox η (j, 0) := Nat.pos_of_ne_zero hj0

lemma prod_split_j {M : Type*} [CommMonoid M] (hj0 : η j ≠ 0) (f : Fin n × ℕ → M) :
    ∏ s : Box η, f s.1 = f (j, 0) * ∏ s ∈ (univ : Finset (Box η)).erase (⟨(j, 0), isBox_j hj0⟩ : Box η), f s.1 := by
  rw [← Finset.mul_prod_erase univ (fun s : Box η => f s.1) (mem_univ (⟨(j, 0), isBox_j hj0⟩ : Box η))]

lemma ne_j_of_mem (hj0 : η j ≠ 0) {s : Box η}
    (hs : s ∈ (univ : Finset (Box η)).erase (⟨(j, 0), isBox_j hj0⟩ : Box η)) : ¬ (s.1.1 = j ∧ s.1.2 = 0) := by
  intro h
  apply (mem_erase.mp hs).1
  apply Subtype.ext
  obtain ⟨⟨r, c⟩, _⟩ := s
  simp only at h ⊢
  rw [h.1, h.2]

theorem wt_mvT_A (α : ℝ) (hj : (j : ℕ) = i + 1) (hi0 : η i = 0) (hj0 : η j ≠ 0)
    (T : Box η → Fin n) (hA : ext T (j, 0) ≠ i ∧ ext T (j, 0) ≠ j) :
    wt α (η ∘ Equiv.swap i j) (mvT (i := i) (j := j) T) = wt α η T := by
  unfold wt
  rw [prod_mv (fun q => if Crit0 (η ∘ Equiv.swap i j) (mvT (i := i) (j := j) T) q then
    hk α (η ∘ Equiv.swap i j) q else 1)]
  apply prod_congr rfl; intro s _
  by_cases h : s.1.1 = j ∧ s.1.2 = 0
  · have hs : s.1 = (j, 0) := Prod.ext h.1 h.2
    rw [hs, show mvP i j (j, 0) = (i, 0) by simp [mvP]]
    rw [if_neg (fun h' => hA.1 ((crit_mvT_j T).mp h')), if_neg (fun h' => hA.2 ((crit_j T).mp h'))]
  · simp only [crit_mvT hi0 T s.2 h, hk_mvP α hj hi0 hj0 s.2, if_neg h, sub_zero]

theorem wt_mvT_B (α : ℝ) (hj : (j : ℕ) = i + 1) (hi0 : η i = 0) (hj0 : η j ≠ 0)
    (T : Box η → Fin n) (hB : ext T (j, 0) = j) :
    hk α η (j, 0) * wt α (η ∘ Equiv.swap i j) (mvT (i := i) (j := j) T) = wt α η T := by
  have hij : i ≠ j := fun h => by rw [h] at hj; omega
  unfold wt
  rw [prod_mv (fun q => if Crit0 (η ∘ Equiv.swap i j) (mvT (i := i) (j := j) T) q then
    hk α (η ∘ Equiv.swap i j) q else 1)]
  have key : ∀ s : Box η,
      (if Crit0 (η ∘ Equiv.swap i j) (mvT (i := i) (j := j) T) (mvP i j s.1) then
        hk α (η ∘ Equiv.swap i j) (mvP i j s.1) else 1) =
      (if s.1.1 = j ∧ s.1.2 = 0 then 1 else (if Crit0 η T s.1 then hk α η s.1 else 1)) := by
    intro s
    by_cases h : s.1.1 = j ∧ s.1.2 = 0
    · have hs : s.1 = (j, 0) := Prod.ext h.1 h.2
      rw [if_pos h, hs, show mvP i j (j, 0) = (i, 0) by simp [mvP]]
      exact if_neg (fun h' => hij (((crit_mvT_j T).mp h').symm.trans hB))
    · rw [if_neg h]
      simp only [crit_mvT hi0 T s.2 h, hk_mvP α hj hi0 hj0 s.2, if_neg h, sub_zero]
  rw [Finset.prod_congr rfl (fun s _ => key s)]
  rw [prod_split_j hj0 (fun q => if q.1 = j ∧ q.2 = 0 then 1 else (if Crit0 η T q then hk α η q else 1)),
    prod_split_j hj0 (fun q => if Crit0 η T q then hk α η q else 1)]
  rw [if_pos (And.intro rfl rfl : ((j, 0) : Fin n × ℕ).1 = j ∧ ((j, 0) : Fin n × ℕ).2 = 0),
    if_pos ((crit_j T).mpr hB), one_mul]
  congr 1
  apply prod_congr rfl; intro s hs
  rw [if_neg (ne_j_of_mem hj0 hs)]

theorem wt_sT_mvT_B (α : ℝ) (hj : (j : ℕ) = i + 1) (hi0 : η i = 0) (hj0 : η j ≠ 0)
    (T : Box η → Fin n) (hB : ext T (j, 0) = j) :
    hk α η (j, 0) * wt α (η ∘ Equiv.swap i j) (sT i j (mvT (i := i) (j := j) T)) =
      (hk α η (j, 0) - 1) * wt α η T := by
  unfold wt
  rw [prod_mv (fun q => if Crit0 (η ∘ Equiv.swap i j) (sT i j (mvT (i := i) (j := j) T)) q then
    hk α (η ∘ Equiv.swap i j) q else 1)]
  have e : ∀ s : Box η,
      (if Crit0 (η ∘ Equiv.swap i j) (sT i j (mvT (i := i) (j := j) T)) (mvP i j s.1) then
        hk α (η ∘ Equiv.swap i j) (mvP i j s.1) else 1) =
      (if Crit0 η T s.1 then hk α η s.1 - (if s.1.1 = j ∧ s.1.2 = 0 then 1 else 0) else 1) := by
    intro s; rw [crit_sT_mvT hi0 T s.2, hk_mvP α hj hi0 hj0 s.2]
  rw [Finset.prod_congr rfl (fun s _ => e s)]
  rw [prod_split_j hj0 (fun q => if Crit0 η T q then hk α η q - (if q.1 = j ∧ q.2 = 0 then 1 else 0)
    else 1), prod_split_j hj0 (fun q => if Crit0 η T q then hk α η q else 1)]
  rw [if_pos ((crit_j T).mpr hB), if_pos ((crit_j T).mpr hB),
    if_pos (And.intro rfl rfl : ((j, 0) : Fin n × ℕ).1 = j ∧ ((j, 0) : Fin n × ℕ).2 = 0)]
  have hrest : ∏ s ∈ (univ : Finset (Box η)).erase (⟨(j, 0), isBox_j hj0⟩ : Box η),
      (if Crit0 η T s.1 then hk α η s.1 - (if s.1.1 = j ∧ s.1.2 = 0 then 1 else 0) else 1) =
      ∏ s ∈ (univ : Finset (Box η)).erase (⟨(j, 0), isBox_j hj0⟩ : Box η),
        (if Crit0 η T s.1 then hk α η s.1 else 1) := by
    apply prod_congr rfl; intro s hs
    rw [if_neg (ne_j_of_mem hj0 hs), sub_zero]
  rw [hrest]
  ring

lemma le_swap_iff (hj : (j : ℕ) = i + 1) {r x : Fin n} (hri : r ≠ i) (hrj : r ≠ j) :
    r ≤ Equiv.swap i j x ↔ r ≤ x := by
  have hri' : (r : ℕ) ≠ i := fun h => hri (Fin.ext h)
  have hrj' : (r : ℕ) ≠ j := fun h => hrj (Fin.ext h)
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp only [Fin.le_def]; omega
  · subst h2; simp only [Fin.le_def]; omega
  · rfl

end

end KSJ
end

-- ===== module W13 =====
section
/-! W13: admissibility classes and the assembly of Knop–Sahi Lemma 5.2. -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {n : ℕ} [NeZero n] {i j : Fin n} {η : Fin n → ℕ}

def Ccond (ν : Fin n → ℕ) (U : Box ν → Fin n) : Prop :=
  ∀ p, IsBox ν p → p.2 = 0 → p.1 ≤ ext U p

def ABcond (ν : Fin n → ℕ) (U : Box ν → Fin n) : Prop :=
  (∀ p q, IsBox ν p → IsBox ν q → p ≠ q → p.2 = q.2 → ext U p ≠ ext U q) ∧
  (∀ p q, IsBox ν p → IsBox ν q → q.1 < p.1 → q.2 + 1 = p.2 → ext U p ≠ ext U q)

lemma adm_iff (ν : Fin n → ℕ) (U : Box ν → Fin n) : Adm0 ν U ↔ ABcond ν U ∧ Ccond ν U := by
  unfold Adm0 ABcond Ccond; tauto

lemma Ccond_mvT_iff (hj : (j : ℕ) = i + 1) (hi0 : η i = 0) (T : Box η → Fin n)
    (hx : ext T (j, 0) ≠ i) :
    Ccond (η ∘ Equiv.swap i j) (mvT (i := i) (j := j) T) ↔ Ccond η T := by
  have hij : i ≠ j := fun h => by rw [h] at hj; omega
  constructor
  · rintro h ⟨r, c⟩ hp (hc : c = 0)
    subst hc
    have hri : r ≠ i := row_ne_of_box hi0 hp
    have hb : IsBox (η ∘ Equiv.swap i j) (Equiv.swap i j r, 0) :=
      (isBox_mvP_iff (i := i) (j := j) (r, 0)).mpr hp
    have h1 : Equiv.swap i j r ≤ ext (mvT (i := i) (j := j) T) (Equiv.swap i j r, 0) := h _ hb rfl
    rw [ext_mvT] at h1
    simp only [mvP, Equiv.swap_apply_self] at h1
    show r ≤ ext T (r, 0)
    by_cases hrj : r = j
    · subst hrj
      rw [Equiv.swap_apply_right] at h1
      have hlt : i < ext T (r, 0) := lt_of_le_of_ne h1 (Ne.symm hx)
      rw [Fin.le_def]; rw [Fin.lt_def] at hlt; omega
    · rwa [Equiv.swap_apply_of_ne_of_ne hri hrj] at h1
  · rintro h ⟨r, c⟩ hq (hc : c = 0)
    subst hc
    have hq' : IsBox η (Equiv.swap i j r, 0) := (isBox_mvP_iff' (i := i) (j := j) (r, 0)).mpr hq
    show r ≤ ext (mvT (i := i) (j := j) T) (r, 0)
    rw [ext_mvT]
    simp only [mvP]
    have h1 : Equiv.swap i j r ≤ ext T (Equiv.swap i j r, 0) := h _ hq' rfl
    by_cases hrj : Equiv.swap i j r = j
    · have hri : r = i := by
        have := congrArg (Equiv.swap i j) hrj
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      rw [hrj] at h1 ⊢
      rw [hri]
      rw [Fin.le_def] at h1 ⊢; omega
    · have hsi : Equiv.swap i j r ≠ i := row_ne_of_box hi0 hq'
      have hr1 : r ≠ i := fun e => hrj (by rw [e, Equiv.swap_apply_left])
      have hr2 : r ≠ j := fun e => hsi (by rw [e, Equiv.swap_apply_right])
      rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2] at h1 ⊢
      exact h1

theorem adm_mvT_iff (hj : (j : ℕ) = i + 1) (hi0 : η i = 0) (T : Box η → Fin n)
    (hx : ext T (j, 0) ≠ i) :
    Adm0 (η ∘ Equiv.swap i j) (mvT (i := i) (j := j) T) ↔ Adm0 η T := by
  rw [adm_iff, adm_iff, Ccond_mvT_iff hj hi0 T hx]
  exact and_congr_left' (adm_ab_mv hj hi0 T)

lemma not_adm_of_i (hj : (j : ℕ) = i + 1) (hj0 : η j ≠ 0) (T : Box η → Fin n)
    (hI : ext T (j, 0) = i) : ¬ Adm0 η T := by
  intro h
  have := h.2.2 (j, 0) (isBox_j hj0) rfl
  rw [hI] at this
  simp only [Fin.le_def] at this; omega

theorem adm_sT_mvT_iff (hj : (j : ℕ) = i + 1) (hi0 : η i = 0) (T : Box η → Fin n)
    (hB : ext T (j, 0) = j) :
    Adm0 (η ∘ Equiv.swap i j) (sT i j (mvT (i := i) (j := j) T)) ↔ Adm0 η T := by
  have hij : i ≠ j := fun h => by rw [h] at hj; omega
  rw [adm_iff, adm_iff]
  refine and_congr ((adm_ab_sT _).trans (adm_ab_mv hj hi0 T)) ?_
  constructor
  · rintro h ⟨r, c⟩ hp (hc : c = 0)
    subst hc
    have hri : r ≠ i := row_ne_of_box hi0 hp
    have hb : IsBox (η ∘ Equiv.swap i j) (Equiv.swap i j r, 0) :=
      (isBox_mvP_iff (i := i) (j := j) (r, 0)).mpr hp
    have h1 : Equiv.swap i j r ≤ ext (sT i j (mvT (i := i) (j := j) T)) (Equiv.swap i j r, 0) :=
      h _ hb rfl
    rw [ext_sT _ hb, ext_mvT] at h1
    simp only [mvP, Equiv.swap_apply_self] at h1
    show r ≤ ext T (r, 0)
    by_cases hrj : r = j
    · rw [hrj]; exact le_of_eq hB.symm
    · rw [Equiv.swap_apply_of_ne_of_ne hri hrj] at h1
      exact (le_swap_iff hj hri hrj).mp h1
  · rintro h ⟨r, c⟩ hq (hc : c = 0)
    subst hc
    have hq' : IsBox η (Equiv.swap i j r, 0) := (isBox_mvP_iff' (i := i) (j := j) (r, 0)).mpr hq
    show r ≤ ext (sT i j (mvT (i := i) (j := j) T)) (r, 0)
    rw [ext_sT _ hq, ext_mvT]
    simp only [mvP]
    by_cases hrj : Equiv.swap i j r = j
    · have hri : r = i := by
        have := congrArg (Equiv.swap i j) hrj
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      exact le_of_eq (by rw [hrj, hB, Equiv.swap_apply_right, hri])
    · have hsi : Equiv.swap i j r ≠ i := row_ne_of_box hi0 hq'
      have hr1 : r ≠ i := fun e => hrj (by rw [e, Equiv.swap_apply_left])
      have hr2 : r ≠ j := fun e => hsi (by rw [e, Equiv.swap_apply_right])
      have h1 : r ≤ ext T (r, 0) :=
        h (r, 0) (by rwa [Equiv.swap_apply_of_ne_of_ne hr1 hr2] at hq') rfl
      rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2]
      exact (le_swap_iff hj hr1 hr2).mpr h1

theorem adm_sT_iff (hj : (j : ℕ) = i + 1) (hi0 : η i = 0) (T : Box η → Fin n)
    (hA : ext T (j, 0) ≠ i ∧ ext T (j, 0) ≠ j) : Adm0 η (sT i j T) ↔ Adm0 η T := by
  rw [adm_iff, adm_iff]
  refine and_congr (adm_ab_sT T) ?_
  constructor
  · intro h p hp hc
    have := h p hp hc
    rw [ext_sT T hp] at this
    by_cases hpj : p.1 = j
    · have hp' : p = (j, 0) := Prod.ext hpj hc
      rw [hp'] at this ⊢
      rwa [Equiv.swap_apply_of_ne_of_ne hA.1 hA.2] at this
    · exact (le_swap_iff hj (row_ne_of_box hi0 hp) hpj).mp this
  · intro h p hp hc
    have := h p hp hc
    rw [ext_sT T hp]
    by_cases hpj : p.1 = j
    · have hp' : p = (j, 0) := Prod.ext hpj hc
      rw [hp'] at this ⊢
      rwa [Equiv.swap_apply_of_ne_of_ne hA.1 hA.2]
    · exact (le_swap_iff hj (row_ne_of_box hi0 hp) hpj).mpr this

end

end KSJ
end

-- ===== module W14 =====
section
/-! W14: Knop–Sahi Lemma 5.2 (sum assembly). -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {n : ℕ} [NeZero n] {i j : Fin n} {η : Fin n → ℕ}

def FF (α : ℝ) (ν : Fin n → ℕ) (U : Box ν → Fin n) : Pn n :=
  if Adm0 ν U then wt α ν U • mono U else 0

lemma Ft_eq_sum_FF (α : ℝ) (ν : Fin n → ℕ) : Ft α ν = ∑ U, FF α ν U := rfl

lemma ext_umvT (U : Box (η ∘ Equiv.swap i j) → Fin n) (p : Fin n × ℕ) :
    ext (umvT U) p = ext U (mvP i j p) := by
  have h := ext_mvT (i := i) (j := j) (umvT U) (mvP i j p)
  rw [mvT_umvT, mvP_mvP] at h
  exact h.symm

lemma wt_sT_A (α : ℝ) (hi0 : η i = 0) (T : Box η → Fin n)
    (hA : ext T (j, 0) ≠ i ∧ ext T (j, 0) ≠ j) : wt α η (sT i j T) = wt α η T := by
  unfold wt
  apply prod_congr rfl; intro s _
  obtain ⟨⟨r, c⟩, hs⟩ := s
  have hri : r ≠ i := row_ne_of_box hi0 hs
  congr 1
  apply propext
  unfold Crit0
  simp only
  rw [ext_sT T hs]
  by_cases hc : c = 0
  · subst hc
    simp only [if_true]
    by_cases hrj : r = j
    · rw [hrj]
      constructor
      · intro h
        have h2 := congrArg (Equiv.swap i j) h
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h2
        exact absurd h2 hA.1
      · intro h; exact absurd h hA.2
    · have e : ∀ x : Fin n, Equiv.swap i j x = r ↔ x = r := by
        intro x
        constructor
        · intro h
          have h2 := congrArg (Equiv.swap i j) h
          rwa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hri hrj] at h2
        · intro h; rw [h, Equiv.swap_apply_of_ne_of_ne hri hrj]
      exact e _
  · have hb : IsBox η (r, c - 1) := by simp only [IsBox] at hs ⊢; omega
    simp only [hc, if_false]
    rw [ext_sT T hb]
    exact (Equiv.swap i j).injective.eq_iff

lemma sum_three (hij : i ≠ j) {ν : Fin n → ℕ} (key : (Box ν → Fin n) → Fin n)
    (f : (Box ν → Fin n) → Pn n) :
    ∑ U, f U = ∑ U ∈ univ.filter (fun U => key U ≠ i ∧ key U ≠ j), f U +
      ∑ U ∈ univ.filter (fun U => key U = j), f U + ∑ U ∈ univ.filter (fun U => key U = i), f U := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro U _
  by_cases h1 : key U = i
  · have h2 : key U ≠ j := fun h => hij (h1.symm.trans h)
    simp [h1, h2, hij]
  · by_cases h2 : key U = j
    · simp [h1, h2, hij.symm]
    · simp [h1, h2]

/-- Knop–Sahi Lemma 5.2. -/
theorem Ft_swap (α : ℝ) (hj : (j : ℕ) = i + 1) (hi0 : η i = 0) (hj0 : η j ≠ 0) :
    hk α η (j, 0) • Ft α (η ∘ Equiv.swap i j) =
      (hk α η (j, 0) - 1) • sw i j (Ft α η) + Ft α η := by
  have hij : i ≠ j := fun h => by rw [h] at hj; omega
  set d := hk α η (j, 0)
  have hbi : IsBox (η ∘ Equiv.swap i j) (i, 0) := by
    simp only [IsBox, Function.comp_apply, Equiv.swap_apply_left]; exact Nat.pos_of_ne_zero hj0
  have hkey : ∀ T : Box η → Fin n, ext (mvT (i := i) (j := j) T) (i, 0) = ext T (j, 0) := by
    intro T; rw [ext_mvT]; simp [mvP]
  rw [Ft_eq_sum_FF, Ft_eq_sum_FF,
    sum_three hij (fun U : Box (η ∘ Equiv.swap i j) → Fin n => ext U (i, 0)),
    sum_three hij (fun T : Box η → Fin n => ext T (j, 0))]
  -- class I of shape η is empty
  have SI : ∑ T ∈ univ.filter (fun T : Box η → Fin n => ext T (j, 0) = i), FF α η T = 0 := by
    apply sum_eq_zero; intro T hT
    unfold FF; rw [if_neg (not_adm_of_i hj hj0 T (mem_filter.mp hT).2)]
  -- class A
  have SA : ∑ U ∈ univ.filter (fun U : Box (η ∘ Equiv.swap i j) → Fin n =>
      ext U (i, 0) ≠ i ∧ ext U (i, 0) ≠ j), FF α (η ∘ Equiv.swap i j) U =
      ∑ T ∈ univ.filter (fun T : Box η → Fin n => ext T (j, 0) ≠ i ∧ ext T (j, 0) ≠ j),
        FF α η T := by
    symm
    apply Finset.sum_nbij' mvT umvT
    · intro T hT; simpa [hkey] using hT
    · intro U hU
      simp only [mem_filter, mem_univ, true_and] at hU ⊢
      rw [ext_umvT]; simpa [mvP] using hU
    · intro T _; exact umvT_mvT T
    · intro U _; exact mvT_umvT U
    · intro T hT
      have hA := (mem_filter.mp hT).2
      unfold FF
      rw [adm_mvT_iff hj hi0 T hA.1, wt_mvT_A α hj hi0 hj0 T hA, mono_mvT]
  -- class B
  have SB : d • ∑ U ∈ univ.filter (fun U : Box (η ∘ Equiv.swap i j) → Fin n =>
      ext U (i, 0) = j), FF α (η ∘ Equiv.swap i j) U =
      ∑ T ∈ univ.filter (fun T : Box η → Fin n => ext T (j, 0) = j), FF α η T := by
    rw [smul_sum]
    symm
    apply Finset.sum_nbij' mvT umvT
    · intro T hT; simpa [hkey] using hT
    · intro U hU
      simp only [mem_filter, mem_univ, true_and] at hU ⊢
      rw [ext_umvT]; simpa [mvP] using hU
    · intro T _; exact umvT_mvT T
    · intro U _; exact mvT_umvT U
    · intro T hT
      have hB := (mem_filter.mp hT).2
      unfold FF
      rw [adm_mvT_iff hj hi0 T (by rw [hB]; exact hij.symm), mono_mvT]
      split_ifs
      · rw [smul_smul, wt_mvT_B α hj hi0 hj0 T hB]
      · rw [smul_zero]
  -- class I of shape η ∘ swap
  have SI' : d • ∑ U ∈ univ.filter (fun U : Box (η ∘ Equiv.swap i j) → Fin n =>
      ext U (i, 0) = i), FF α (η ∘ Equiv.swap i j) U =
      (d - 1) • sw i j (∑ T ∈ univ.filter (fun T : Box η → Fin n => ext T (j, 0) = j),
        FF α η T) := by
    rw [smul_sum, map_sum, smul_sum]
    symm
    apply Finset.sum_nbij' (fun T => sT i j (mvT (i := i) (j := j) T)) (fun U => umvT (sT i j U))
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT ⊢
      rw [ext_sT _ hbi, hkey, hT, Equiv.swap_apply_right]
    · intro U hU
      simp only [mem_filter, mem_univ, true_and] at hU ⊢
      rw [ext_umvT]
      simp only [mvP, Equiv.swap_apply_right]
      rw [ext_sT _ hbi, hU, Equiv.swap_apply_left]
    · intro T _; simp only [sT_sT, umvT_mvT]
    · intro U _; simp only [mvT_umvT, sT_sT]
    · intro T hT
      have hB := (mem_filter.mp hT).2
      unfold FF
      rw [adm_sT_mvT_iff hj hi0 T hB, mono_sT, mono_mvT]
      split_ifs
      · rw [map_smul, smul_smul, smul_smul, wt_sT_mvT_B α hj hi0 hj0 T hB]
      · rw [smul_zero, map_zero, smul_zero]
  -- class A is symmetric
  have SAsym : sw i j (∑ T ∈ univ.filter (fun T : Box η → Fin n =>
      ext T (j, 0) ≠ i ∧ ext T (j, 0) ≠ j), FF α η T) =
      ∑ T ∈ univ.filter (fun T : Box η → Fin n => ext T (j, 0) ≠ i ∧ ext T (j, 0) ≠ j),
        FF α η T := by
    rw [map_sum]
    apply Finset.sum_nbij' (sT i j) (sT i j)
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT ⊢
      rw [ext_sT T (isBox_j hj0), Equiv.swap_apply_of_ne_of_ne hT.1 hT.2]; exact hT
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT ⊢
      rw [ext_sT T (isBox_j hj0), Equiv.swap_apply_of_ne_of_ne hT.1 hT.2]; exact hT
    · intro T _; exact sT_sT T
    · intro T _; exact sT_sT T
    · intro T hT
      have hA := (mem_filter.mp hT).2
      have hA' : ext (sT i j T) (j, 0) ≠ i ∧ ext (sT i j T) (j, 0) ≠ j := by
        rw [ext_sT T (isBox_j hj0), Equiv.swap_apply_of_ne_of_ne hA.1 hA.2]; exact hA
      unfold FF
      rw [adm_sT_iff hj hi0 T hA, wt_sT_A α hi0 T hA, mono_sT]
      split_ifs
      · rw [map_smul]
      · rw [map_zero]
  rw [SI, add_zero]
  simp only [map_add, smul_add]
  rw [SAsym, SB, SI', SA]
  module

end

end KSJ
end

-- ===== module W15 =====
section
/-! W15: every combinatorial `F_η` is a simultaneous Cherednik eigenfunction with spectrum `η̄`
(Knop–Sahi Thm 5.1 + Cor 3.2, proved by the recursion; generic real `α > 0`). -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {m : ℕ}

theorem Ft_zero (α : ℝ) {n : ℕ} [NeZero n] : Ft α (fun _ : Fin n => 0) = 1 := by
  haveI : IsEmpty (Box (fun _ : Fin n => 0)) := ⟨fun ⟨p, hp⟩ => by simp [IsBox] at hp⟩
  have hA : ∀ T : Box (fun _ : Fin n => 0) → Fin n, Adm0 (fun _ : Fin n => 0) T := by
    intro T
    refine ⟨fun p q hp => ?_, fun p q hp => ?_, fun p hp => ?_⟩ <;>
      exact absurd hp (by simp [IsBox])
  unfold Ft
  rw [Fintype.sum_unique]
  simp [hA, wt, mono]

lemma ebar_phi (α : ℝ) (η : Fin (m + 1) → ℕ) : ebar α (phiC η) = phiSpec α (ebar α η) := by
  funext k
  induction k using Fin.lastCases with
  | last =>
    simp only [phiSpec, Fin.lastCases_last, ebar, phiC_last]
    have A1 : (univ.filter (fun l => l < Fin.last m ∧ η 0 + 1 ≤ phiC η l)).card =
        (univ.filter (fun l : Fin m => η 0 < η l.succ)).card := by
      rw [card_filter_cs, if_neg (by simp)]
      simp only [phiC_cs, Fin.castSucc_lt_last, true_and, add_zero]
      congr 1
    have B1 : (univ.filter (fun l => Fin.last m < l ∧ η 0 + 1 < phiC η l)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro l _ h; exact absurd h.1 (not_lt.mpr (Fin.le_last l))
    have A2 : (univ.filter (fun l => l < (0 : Fin (m + 1)) ∧ η 0 ≤ η l)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro l _ h; exact absurd h.1 (Fin.not_lt_zero l)
    have B2 : (univ.filter (fun l => (0 : Fin (m + 1)) < l ∧ η 0 < η l)).card =
        (univ.filter (fun l : Fin m => η 0 < η l.succ)).card := by
      rw [card_filter_succ, if_neg (by simp)]
      simp only [Fin.succ_pos, true_and, zero_add]
    rw [A1, B1, A2, B2]
    push_cast; ring
  | cast i =>
    simp only [phiSpec, Fin.lastCases_castSucc, ebar, phiC_cs]
    have A1 : (univ.filter (fun l => l < i.castSucc ∧ η i.succ ≤ phiC η l)).card =
        (univ.filter (fun l : Fin m => l < i ∧ η i.succ ≤ η l.succ)).card := by
      rw [card_filter_cs, if_neg (by simp [not_lt.mpr (Fin.le_last _)])]
      simp only [phiC_cs, Fin.castSucc_lt_castSucc_iff, add_zero]
    have B1 : (univ.filter (fun l => i.castSucc < l ∧ η i.succ < phiC η l)).card =
        (univ.filter (fun l : Fin m => i < l ∧ η i.succ < η l.succ)).card +
        (if η i.succ ≤ η 0 then 1 else 0) := by
      rw [card_filter_cs]
      simp only [phiC_cs, Fin.castSucc_lt_castSucc_iff, phiC_last, Fin.castSucc_lt_last, true_and]
      congr 1
      apply if_congr _ rfl rfl
      omega
    have A2 : (univ.filter (fun l => l < i.succ ∧ η i.succ ≤ η l)).card =
        (if η i.succ ≤ η 0 then 1 else 0) +
        (univ.filter (fun l : Fin m => l < i ∧ η i.succ ≤ η l.succ)).card := by
      rw [card_filter_succ]
      simp only [Fin.succ_pos, true_and, Fin.succ_lt_succ_iff]
    have B2 : (univ.filter (fun l => i.succ < l ∧ η i.succ < η l)).card =
        (univ.filter (fun l : Fin m => i < l ∧ η i.succ < η l.succ)).card := by
      rw [card_filter_succ, if_neg (by simp [Fin.not_lt_zero]), zero_add]
      simp only [Fin.succ_lt_succ_iff]
    rw [A1, B1, A2, B2]
    push_cast; ring

/-- Potential used in the generation induction. -/
def pot (η : Fin (m + 1) → ℕ) : ℕ := ∑ k, if η k ≠ 0 then (m - (k : ℕ)) else 0

lemma exists_drop (η : Fin (m + 1) → ℕ) (hlast : η (Fin.last m) = 0) (hne : ∃ k, η k ≠ 0) :
    ∃ i : Fin (m + 1), ∃ j : Fin (m + 1), (j : ℕ) = i + 1 ∧ η i ≠ 0 ∧ η j = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨k, hk⟩ := hne
  have : ∀ d : ℕ, ∀ hd : (k : ℕ) + d ≤ m, η ⟨k + d, by omega⟩ ≠ 0 := by
    intro d
    induction d with
    | zero => intro _; simpa using hk
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      by_contra h2
      exact hcon ⟨k + d, by omega⟩ ⟨k + (d + 1), by omega⟩ (by simp; omega) h1 h2
  have := this (m - k) (by omega)
  apply this
  rw [← hlast]; congr 1; ext; simp; omega

theorem eig_Ft {α : ℝ} (hα : 0 < α) :
    ∀ (N P : ℕ) (η : Fin (m + 1) → ℕ), ∑ k, η k = N → pot η = P →
      IsEig α (ebar α η) (Ft α η) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro P
  induction P using Nat.strong_induction_on with
  | _ P ihP =>
  intro η hN hP
  by_cases h0 : ∀ k, η k = 0
  · have : η = fun _ => 0 := funext h0
    subst this
    rw [Ft_zero]
    intro k
    rw [xi_one, ebar_zero]
  push_neg at h0
  by_cases hl : η (Fin.last m) ≠ 0
  · -- η = Φ η'
    set η' : Fin (m + 1) → ℕ := Fin.cases (η (Fin.last m) - 1) (fun k : Fin m => η k.castSucc)
      with hη'
    have hphi : phiC η' = η := by
      funext k
      induction k using Fin.lastCases with
      | last => simp [hη']; omega
      | cast i => simp [hη']
    have hsum : ∑ k, η' k + 1 = N := by
      rw [← hN, Fin.sum_univ_castSucc (f := η), Fin.sum_univ_succ (f := η')]
      simp only [hη', Fin.cases_zero, Fin.cases_succ]
      omega
    have ih := ihN (∑ k, η' k) (by omega) (pot η') η' rfl rfl
    rw [← hphi, Ft_Phi, ebar_phi]
    exact (ih.Phi).smul _
  · push_neg at hl
    obtain ⟨i, j, hj, hi, hj0⟩ := exists_drop η hl h0
    set η'' := η ∘ Equiv.swap i j with h''
    have hij : i ≠ j := fun h => by rw [h] at hj; omega
    have h''i : η'' i = 0 := by simp [h'', hj0]
    have h''j : η'' j ≠ 0 := by simp [h'', hi]
    have hback : η'' ∘ Equiv.swap i j = η := by
      funext k; simp [h'']
    have hsum'' : ∑ k, η'' k = N := by
      rw [← hN, h'']; exact Equiv.sum_comp (Equiv.swap i j) η
    have hpot : pot η'' < P := by
      rw [← hP]
      unfold pot
      rw [sum_split hij, sum_split hij]
      have hrest : ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j),
          (if η'' k ≠ 0 then m - (k : ℕ) else 0) =
          ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ j), (if η k ≠ 0 then m - (k : ℕ) else 0) := by
        apply sum_congr rfl; intro k hk
        simp only [mem_filter, mem_univ, true_and] at hk
        simp [h'', Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
      rw [hrest]
      have hjm : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.isLt
      simp only [h''i, h''j, hi, hj0, ne_eq, not_true_eq_false, not_false_eq_true, if_true,
        if_false]
      omega
    have ih := ihP (pot η'') hpot η'' hsum'' rfl
    have key := Ft_swap α hj h''i h''j
    rw [hback] at key
    have hd : hk α η'' (j, 0) ≠ 0 := (hk_pos hα η'' (isBox_j h''j)).ne'
    have hsub := hk_sub_one α η'' hj h''i h''j
    have hint := ih.intertwine hj
    rw [← hsub, ← key] at hint
    have hspec : ebar α η'' ∘ Equiv.swap i j = ebar α η := by
      funext k
      rw [Function.comp_apply, ← ebar_swap α η'' hj (by rw [h''i]; exact Ne.symm h''j), hback]
    rw [hspec] at hint
    have := hint.smul (hk α η'' (j, 0))⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hd, one_smul] at this

end

end KSJ
end

-- ===== module W16 =====
section
/-! W16 (wCK): span of Cherednik eigenfunctions with permuted spectra, restriction `x_last = 0`,
the sum rule `∑ ξ_k = α·Euler - ∑ k`, and the scalar action of `Λ = ∑ ξ_k²` on restrictions. -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {n : ℕ}

lemma IsEig.add {α : ℝ} {v : Fin n → ℝ} {F G : Pn n} (hF : IsEig α v F) (hG : IsEig α v G) :
    IsEig α v (F + G) := by
  intro k; rw [xi_add, hF k, hG k, smul_add]

def EigGen (α : ℝ) (v : Fin n → ℝ) (d : ℕ) : Set (Pn n) :=
  {G | ∃ σ : Equiv.Perm (Fin n), IsEig α (v ∘ σ) G ∧ G ∈ homogeneousSubmodule (Fin n) ℝ d}

def EigSpan (α : ℝ) (v : Fin n → ℝ) (d : ℕ) : Submodule ℝ (Pn n) :=
  Submodule.span ℝ (EigGen α v d)

lemma sw_mem_homog {d : ℕ} (i j : Fin n) {G : Pn n} (h : G ∈ homogeneousSubmodule (Fin n) ℝ d) :
    sw i j G ∈ homogeneousSubmodule (Fin n) ℝ d := by
  rw [mem_homogeneousSubmodule] at h ⊢
  exact h.rename_isHomogeneous

theorem sw_mem_EigSpan {α : ℝ} {v : Fin n → ℝ} {d : ℕ} (hv : Function.Injective v)
    {i j : Fin n} (hj : (j : ℕ) = i + 1) {F : Pn n} (hF : F ∈ EigSpan α v d) :
    sw i j F ∈ EigSpan α v d := by
  have hij : i ≠ j := fun h => by rw [h] at hj; omega
  induction hF using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨σ, hE, hH⟩ := hG
    have hI := hE.intertwine hj
    have hne : (v ∘ σ) j - (v ∘ σ) i ≠ 0 := by
      intro h
      have h1 : v (σ j) = v (σ i) := sub_eq_zero.mp h
      exact hij (σ.injective (hv h1)).symm
    have hmemI : ((v ∘ σ) j - (v ∘ σ) i) • sw i j G + G ∈ EigSpan α v d := by
      apply Submodule.subset_span
      refine ⟨σ * Equiv.swap i j, ?_, ?_⟩
      · rw [Equiv.Perm.coe_mul]; exact hI
      · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (sw_mem_homog i j hH)) hH
    have hG' : G ∈ EigSpan α v d := Submodule.subset_span ⟨σ, hE, hH⟩
    have e : sw i j G = ((v ∘ σ) j - (v ∘ σ) i)⁻¹ •
        ((((v ∘ σ) j - (v ∘ σ) i) • sw i j G + G) - G) := by
      rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hmemI hG')
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem rename_mem_EigSpan {α : ℝ} {v : Fin n → ℝ} {d : ℕ} (hv : Function.Injective v)
    (π : Equiv.Perm (Fin n)) {F : Pn n} (hF : F ∈ EigSpan α v d) :
    rename π F ∈ EigSpan α v d := by
  cases n with
  | zero =>
    have : π = 1 := Subsingleton.elim _ _
    subst this
    simpa using hF
  | succ k =>
    have key : ∀ τ ∈ Submonoid.closure (Set.range fun i : Fin k ↦ Equiv.swap i.castSucc i.succ),
        ∀ G ∈ EigSpan α v d, rename τ G ∈ EigSpan α v d := by
      intro τ hτ
      induction hτ using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        intro G hG
        exact sw_mem_EigSpan hv (by simp [Fin.val_succ]) hG
      | one => intro G hG; simpa using hG
      | mul x y _ _ hx hy =>
        intro G hG
        rw [Equiv.Perm.coe_mul, ← rename_rename]
        exact hx _ (hy _ hG)
    exact key π (by rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial) F hF

/-! ## Restriction `x_last = 0` -/

variable {m : ℕ}

def rho : Pn (m + 1) →ₐ[ℝ] Pn m := aeval (Fin.lastCases (0 : Pn m) (fun k => X k))

lemma rho_X_cs (k : Fin m) : rho (X k.castSucc : Pn (m + 1)) = X k := by
  simp [rho]

lemma rho_X_last : rho (X (Fin.last m) : Pn (m + 1)) = 0 := by
  simp [rho]

lemma rho_sw (a b : Fin m) (f : Pn (m + 1)) :
    rho (sw a.castSucc b.castSucc f) = sw a b (rho f) := by
  have h : (rho.comp (sw a.castSucc b.castSucc) : Pn (m + 1) →ₐ[ℝ] Pn m) = (sw a b).comp rho := by
    apply MvPolynomial.algHom_ext; intro k
    induction k using Fin.lastCases with
    | last =>
      rw [AlgHom.comp_apply, AlgHom.comp_apply, sw_X,
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne' (Fin.castSucc_lt_last b).ne',
        rho_X_last, map_zero]
    | cast c =>
      rw [AlgHom.comp_apply, AlgHom.comp_apply, sw_X, ← (Fin.castSucc_injective m).map_swap,
        rho_X_cs, rho_X_cs, sw_X]
  exact DFunLike.congr_fun h f

lemma rho_Ndd {a b : Fin m} (hab : a ≠ b) (f : Pn (m + 1)) :
    rho (Ndd a.castSucc b.castSucc f) = Ndd a b (rho f) := by
  have hab' : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_injective m h)
  symm; apply Ndd_eq hab
  have h := congrArg rho (mul_Ndd hab' f)
  rw [map_mul, map_sub, map_sub, rho_X_cs, rho_X_cs, rho_sw] at h
  exact h

lemma rho_pderiv (k : Fin m) (f : Pn (m + 1)) :
    rho (pderiv k.castSucc f) = pderiv k (rho f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C, map_zero, show (C a : Pn (m + 1)) = algebraMap ℝ (Pn (m + 1)) a from rfl,
      AlgHom.commutes, show algebraMap ℝ (Pn m) a = C a from rfl, pderiv_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    have hX : rho (pderiv k.castSucc (X i : Pn (m + 1))) = pderiv k (rho (X i : Pn (m + 1))) := by
      induction i using Fin.lastCases with
      | last =>
        rw [pderiv_X, Pi.single_eq_of_ne (Fin.castSucc_lt_last k).ne', map_zero, rho_X_last,
          map_zero]
      | cast c =>
        rw [pderiv_X, rho_X_cs, pderiv_X]
        by_cases h : c = k
        · subst h; rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
        · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun e => h (Fin.castSucc_injective m e)),
            map_zero]
    rw [pderiv_mul, map_add, map_mul, map_mul, hp, hX, map_mul, pderiv_mul]

lemma rho_sum_lt (k : Fin m) (f : Pn (m + 1)) :
    rho (∑ j ∈ univ.filter (· < k.castSucc), Ndd k.castSucc j (X j * f)) =
      ∑ l ∈ univ.filter (· < k), Ndd k l (X l * rho f) := by
  rw [map_sum, sum_filter, sum_filter, Fin.sum_univ_castSucc,
    if_neg (not_lt.mpr (Fin.castSucc_lt_last k).le), add_zero]
  apply sum_congr rfl; intro l _
  by_cases h : l < k
  · rw [if_pos (Fin.castSucc_lt_castSucc_iff.mpr h), if_pos h, rho_Ndd (ne_of_gt h), map_mul,
      rho_X_cs]
  · rw [if_neg (fun h' => h (Fin.castSucc_lt_castSucc_iff.mp h')), if_neg h]

lemma rho_sum_gt (k : Fin m) (f : Pn (m + 1)) :
    rho (∑ j ∈ univ.filter (k.castSucc < ·), X j * Ndd k.castSucc j f) =
      ∑ l ∈ univ.filter (k < ·), X l * Ndd k l (rho f) := by
  rw [map_sum, sum_filter, sum_filter, Fin.sum_univ_castSucc, if_pos (Fin.castSucc_lt_last k),
    map_mul, rho_X_last, zero_mul, add_zero]
  apply sum_congr rfl; intro l _
  by_cases h : k < l
  · rw [if_pos (Fin.castSucc_lt_castSucc_iff.mpr h), if_pos h, map_mul, rho_X_cs,
      rho_Ndd (ne_of_lt h)]
  · rw [if_neg (fun h' => h (Fin.castSucc_lt_castSucc_iff.mp h')), if_neg h]

theorem rho_xi (α : ℝ) (k : Fin m) (f : Pn (m + 1)) :
    rho (xi α k.castSucc f) = xi α k (rho f) := by
  unfold xi
  rw [map_add, map_add, map_smul, map_mul, rho_X_cs, rho_pderiv, rho_sum_lt, rho_sum_gt]

lemma IsEig.rho {α : ℝ} {v : Fin (m + 1) → ℝ} {F : Pn (m + 1)} (h : IsEig α v F) :
    IsEig α (v ∘ Fin.castSucc) (rho F) := by
  intro k
  rw [← rho_xi, h, map_smul]; rfl

/-! ## Euler operator and the sum rule -/

def euler (f : Pn n) : Pn n := ∑ k, X k * pderiv k f

lemma rho_euler (f : Pn (m + 1)) : rho (euler f) = euler (rho f) := by
  unfold euler
  rw [map_sum, Fin.sum_univ_castSucc, map_mul, rho_X_last, zero_mul, add_zero]
  apply sum_congr rfl; intro k _
  rw [map_mul, rho_X_cs, rho_pderiv]

lemma Ndd_Xj {i j : Fin n} (hij : i ≠ j) (f : Pn n) : Ndd i j (X j * f) = X i * Ndd i j f - f := by
  apply Ndd_eq hij
  rw [map_mul, sw_X, Equiv.swap_apply_right]
  linear_combination (X i) * mul_Ndd hij f

lemma pair_term {i j : Fin n} (hij : i ≠ j) (f : Pn n) :
    Ndd i j (X j * f) + X i * Ndd j i f = -f := by
  rw [Ndd_Xj hij, Ndd_comm hij]; ring

theorem sum_xi (α : ℝ) (f : Pn n) :
    ∑ k, xi α k f = α • euler f - (∑ k : Fin n, ((k : ℕ) : ℝ)) • f := by
  unfold xi euler
  rw [sum_add_distrib, sum_add_distrib, ← smul_sum]
  have hswap : ∑ k : Fin n, ∑ j ∈ univ.filter (k < ·), X j * Ndd k j f =
      ∑ k : Fin n, ∑ j ∈ univ.filter (· < k), X k * Ndd j k f := by
    rw [Finset.sum_comm' (t' := univ) (s' := fun k => univ.filter (· < k))]
    intro x y
    simp only [mem_filter, mem_univ, true_and, and_true]
  rw [hswap, add_assoc, ← sum_add_distrib]
  have hpair : ∀ k : Fin n, (∑ j ∈ univ.filter (· < k), Ndd k j (X j * f)) +
      (∑ j ∈ univ.filter (· < k), X k * Ndd j k f) = -(((k : ℕ) : ℝ) • f) := by
    intro k
    rw [← sum_add_distrib]
    rw [sum_congr rfl (fun j hj => pair_term (ne_of_gt (mem_filter.mp hj).2) f)]
    rw [sum_const, card_filter_lt, ← Nat.cast_smul_eq_nsmul ℝ, smul_neg]
  rw [sum_congr rfl (fun k _ => hpair k), sum_neg_distrib, ← sum_smul, sub_eq_add_neg]

theorem rho_eig_zero {α : ℝ} {v : Fin (m + 1) → ℝ} {F : Pn (m + 1)} {d : ℝ} (hF : IsEig α v F)
    (hE : euler F = d • F) (hv : v (Fin.last m) ≠ -(m : ℝ)) : rho F = 0 := by
  by_contra hne
  have hE' : euler (rho F) = d • rho F := by rw [← rho_euler, hE, map_smul]
  have s1 : ∑ k, xi α k F = (∑ k, v k) • F := by
    rw [sum_smul]; exact sum_congr rfl (fun k _ => hF k)
  have s3 : ∑ k : Fin m, xi α k (rho F) = (∑ k : Fin m, v k.castSucc) • rho F := by
    rw [sum_smul]; exact sum_congr rfl (fun k _ => hF.rho k)
  rw [sum_xi, hE, smul_smul, ← sub_smul] at s1
  rw [sum_xi, hE', smul_smul, ← sub_smul] at s3
  have e1 := congrArg rho s1
  rw [map_smul, map_smul] at e1
  have c1 := smul_left_injective ℝ hne e1
  have c3 := smul_left_injective ℝ hne s3
  rw [Fin.sum_univ_castSucc (f := v), Fin.sum_univ_castSucc (f := fun k : Fin (m + 1) => ((k : ℕ) : ℝ)),
    Fin.val_last] at c1
  simp only [Fin.coe_castSucc] at c1
  apply hv
  linarith

/-! ## Iterated restriction and the operator `Λ = ∑ ξ_k²` -/

def resN (N : ℕ) : (m : ℕ) → Pn (N + m) →ₐ[ℝ] Pn N
  | 0 => AlgHom.id ℝ _
  | m + 1 => (resN N m).comp (rho (m := N + m))

theorem resN_eig {α : ℝ} (N : ℕ) : ∀ (m : ℕ) {w : Fin (N + m) → ℝ} {F : Pn (N + m)} {d : ℝ},
    IsEig α w F → euler F = d • F →
    IsEig α (fun k => w (Fin.castAdd m k)) (resN N m F) ∧
      (resN N m F ≠ 0 → ∀ t : Fin m, w (Fin.natAdd N t) = -((N + t : ℕ) : ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro w F d hF _
    exact ⟨hF, fun _ t => t.elim0⟩
  | succ m ih =>
    intro w F d hF hE
    have hE' : euler (rho F) = d • rho F := by rw [← rho_euler, hE, map_smul]
    obtain ⟨h1, h2⟩ := ih (hF.rho) hE'
    refine ⟨h1, fun hne t => ?_⟩
    have hne' : rho F ≠ 0 := fun h => hne (by
      show resN N m (rho F) = 0
      rw [h, map_zero])
    induction t using Fin.lastCases with
    | last =>
      by_contra hc
      apply hne'
      apply rho_eig_zero hF hE
      intro h
      apply hc
      have e : Fin.natAdd N (Fin.last m) = Fin.last (N + m) := Fin.ext rfl
      rw [e]
      exact h
    | cast t =>
      have := h2 hne t
      exact this

def Lam (α : ℝ) (f : Pn n) : Pn n := ∑ k, xi α k (xi α k f)

lemma Lam_add (α : ℝ) (f g : Pn n) : Lam α (f + g) = Lam α f + Lam α g := by
  unfold Lam; rw [← sum_add_distrib]; apply sum_congr rfl; intro k _; rw [xi_add, xi_add]

lemma Lam_smul (α : ℝ) (c : ℝ) (f : Pn n) : Lam α (c • f) = c • Lam α f := by
  unfold Lam; rw [smul_sum]; apply sum_congr rfl; intro k _; rw [xi_smul, xi_smul]

lemma Lam_zero (α : ℝ) : Lam α (0 : Pn n) = 0 := by
  have := Lam_smul α 0 (0 : Pn n); simpa using this

lemma Lam_eig {α : ℝ} {u : Fin n → ℝ} {F : Pn n} (h : IsEig α u F) :
    Lam α F = (∑ k, u k ^ 2) • F := by
  unfold Lam; rw [sum_smul]; apply sum_congr rfl; intro k _
  rw [h k, xi_smul, h k, smul_smul, sq]

theorem Lam_resN {α : ℝ} {N m : ℕ} {v : Fin (N + m) → ℝ} {d : ℕ} {F : Pn (N + m)}
    (hF : F ∈ EigSpan α v d) :
    Lam α (resN N m F) =
      ((∑ k, v k ^ 2) - ∑ t : Fin m, ((N + t : ℕ) : ℝ) ^ 2) • resN N m F := by
  induction hF using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨σ, hE, hH⟩ := hG
    rw [mem_homogeneousSubmodule] at hH
    have hEu : euler G = (d : ℝ) • G := by
      unfold euler; rw [hH.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]
    obtain ⟨h1, h2⟩ := resN_eig N m hE hEu
    rw [Lam_eig h1]
    by_cases hz : resN N m G = 0
    · rw [hz, smul_zero, smul_zero]
    · congr 1
      have hs : ∑ k, v k ^ 2 = ∑ k, (v ∘ σ) k ^ 2 :=
        (Equiv.sum_comp σ (fun k => v k ^ 2)).symm
      rw [hs, Fin.sum_univ_add (f := fun k => (v ∘ σ) k ^ 2)]
      have ht : ∀ t : Fin m, (v ∘ σ) (Fin.natAdd N t) ^ 2 = ((N + t : ℕ) : ℝ) ^ 2 := by
        intro t; rw [h2 hz t]; ring
      rw [sum_congr rfl (fun t _ => ht t)]
      ring
  | zero => rw [map_zero, Lam_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, Lam_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, Lam_smul, hx, smul_comm]

end

end KSJ
end

-- ===== module J0 =====
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/83770bd1d4ed07e22953e50a4902f3acf5dcdc02/proofs/mo-417959.lean (via LTS Wiki)
section
namespace Mo417959Defs

/-- A partition with at most `N` parts, encoded as a weakly decreasing tuple `Fin N → ℕ`. -/
def IsPartition {N : ℕ} (lam : Fin N → ℕ) : Prop :=
  Antitone lam

/-- The dominance partial order `μ ⊴ lam`: equal total weight and every prefix sum of `μ`
is at most the corresponding prefix sum of `lam`. -/
def Dominates {N : ℕ} (μ lam : Fin N → ℕ) : Prop :=
  (∑ i : Fin N, μ i) = (∑ i : Fin N, lam i) ∧
  ∀ k : ℕ, (∑ i : Fin N, if (i : ℕ) < k then μ i else 0) ≤
           (∑ i : Fin N, if (i : ℕ) < k then lam i else 0)

/-- The monomial symmetric polynomial `m_lam(x_1, …, x_N)`, summed over all distinct
permutations of the exponent tuple `lam`. -/
noncomputable def monomialSym {N : ℕ} (lam : Fin N → ℕ) : MvPolynomial (Fin N) ℝ :=
  ∑ β ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))).image
      (fun (σ : Equiv.Perm (Fin N)) => Finsupp.equivFunOnFinite.symm (fun i => lam (σ i))),
    MvPolynomial.monomial β (1 : ℝ)

/-- Triangularity in the monomial symmetric basis with leading coefficient `1` on `m_lam`:
`P = m_lam + ∑_{μ ◁ lam} u_μ m_μ`. -/
def IsMonicTriangular {N : ℕ} (lam : Fin N → ℕ) (P : MvPolynomial (Fin N) ℝ) : Prop :=
  ∃ (s : Finset (Fin N → ℕ)) (u : (Fin N → ℕ) → ℝ),
    (∀ μ ∈ s, IsPartition μ ∧ Dominates μ lam ∧ μ ≠ lam) ∧
    P = monomialSym lam + ∑ μ ∈ s, u μ • monomialSym μ

/-- `b(lam) = ∑_{i=1}^N (i - 1) lam_i`. -/
def partitionB {N : ℕ} (lam : Fin N → ℕ) : ℕ :=
  ∑ i : Fin N, (i : ℕ) * lam i

/-- `b(lam') = ∑_{k ≥ 1} (k - 1) lam'_k`, where `lam'_k = #{i | lam_i ≥ k}` is the
conjugate partition. -/
def partitionBConj {N : ℕ} (lam : Fin N → ℕ) : ℕ :=
  ∑ k ∈ Finset.range (∑ i : Fin N, lam i),
    k * (Finset.univ.filter (fun i : Fin N => k < lam i)).card

/-- The Jack eigenvalue `e_lam = α b(lam') - b(lam) + (N - 1) |lam|`. -/
def jackEigenvalue {N : ℕ} (α : ℝ) (lam : Fin N → ℕ) : ℝ :=
  α * (partitionBConj lam : ℝ) - (partitionB lam : ℝ) +
    ((N : ℝ) - 1) * (∑ i : Fin N, (lam i : ℝ))

/-- Evaluation of the Laplace-Beltrami operator
`D(α) P = (α / 2) ∑_i x_i² ∂_i² P + ∑_{i ≠ j} (x_i² / (x_i - x_j)) ∂_i P`
at a point `x : Fin N → ℝ`. -/
noncomputable def laplaceBeltramiEval {N : ℕ} (α : ℝ)
    (P : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) : ℝ :=
  (α / 2) * (∑ i : Fin N, (x i) ^ 2 *
    MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i P))) +
  ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
    ((x i) ^ 2 / (x i - x j)) * MvPolynomial.eval x (MvPolynomial.pderiv i P)

/-- `P` is the monic Jack polynomial `J_lam^(α)` in `N` variables: it has expansion
`m_lam + ∑_{μ ◁ lam} u_μ m_μ` and is an eigenfunction of `D(α)` with eigenvalue `e_lam`
at all points `x` with pairwise distinct coordinates. -/
def IsJackPoly {N : ℕ} (α : ℝ) (lam : Fin N → ℕ) (P : MvPolynomial (Fin N) ℝ) : Prop :=
  IsMonicTriangular lam P ∧
  ∀ x : Fin N → ℝ, Function.Injective x →
    laplaceBeltramiEval α P x = jackEigenvalue α lam * MvPolynomial.eval x P

/-- The complementary partition `lam̃ = (s - lam_N, s - lam_{N-1}, …, s - lam_1)`. -/
def complementPartition {N : ℕ} (s : ℕ) (lam : Fin N → ℕ) : Fin N → ℕ :=
  fun i => s - lam (Fin.rev i)


end Mo417959Defs
end

-- ===== module W17 =====
section
/-! W17 (wCK): on symmetric homogeneous polynomials, `Λ = ∑ ξ_k²` equals
`2α·D(α) + (α² d - 2α (N-1) d + ∑ k²)` (evaluated at points with distinct coordinates),
where `D(α)` is the Laplace–Beltrami operator of mo-417959. -/

open MvPolynomial Finset
open Mo417959Defs

namespace KSJ

noncomputable section

open Classical

variable {N : ℕ}

def IsSym (f : Pn N) : Prop := ∀ i j : Fin N, sw i j f = f

lemma card_lt_fin (k : Fin N) : (univ.filter (· < k)).card = (k : ℕ) := by
  rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]

lemma card_gt_fin (k : Fin N) : (univ.filter (k < ·)).card = N - 1 - (k : ℕ) := by
  rw [Finset.filter_lt_eq_Ioi, Fin.card_Ioi]

lemma xi_sym (α : ℝ) {f : Pn N} (hf : IsSym f) (k : Fin N) :
    xi α k f = α • (X k * pderiv k f) + (-((k : ℕ) : ℝ)) • f := by
  unfold xi
  have h1 : ∑ j ∈ univ.filter (· < k), Ndd k j (X j * f) = ∑ j ∈ univ.filter (· < k), (-f) := by
    apply sum_congr rfl; intro j hj
    have hkj : k ≠ j := ne_of_gt (mem_filter.mp hj).2
    rw [Ndd_Xj hkj, Ndd_of_sym hkj (hf k j), mul_zero, zero_sub]
  have h2 : ∑ j ∈ univ.filter (k < ·), X j * Ndd k j f = 0 := by
    apply sum_eq_zero; intro j hj
    rw [Ndd_of_sym (ne_of_lt (mem_filter.mp hj).2) (hf k j), mul_zero]
  rw [h1, h2, add_zero, sum_const, card_lt_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_neg, neg_smul]

lemma sw_g {f : Pn N} (hf : IsSym f) (k j : Fin N) :
    sw k j (X k * pderiv k f) = X j * pderiv j f := by
  rw [map_mul, sw_X, Equiv.swap_apply_left]
  congr 1
  have e := pderiv_rename (Equiv.swap k j).injective k f
  rw [Equiv.swap_apply_left] at e
  show rename (Equiv.swap k j) (pderiv k f) = pderiv j f
  rw [← e, show rename (Equiv.swap k j) f = f from hf k j]

lemma Ndd_Xi {i j : Fin N} (hij : i ≠ j) (h : Pn N) : Ndd i j (X i * h) = X j * Ndd i j h + h := by
  apply Ndd_eq hij
  rw [map_mul, sw_X, Equiv.swap_apply_left]
  linear_combination (X j) * mul_Ndd hij h

lemma X_Ndd {i j : Fin N} (hij : i ≠ j) (h : Pn N) :
    X i * Ndd i j h = Ndd i j (X i * h) - sw i j h := by
  rw [Ndd_Xi hij]
  linear_combination mul_Ndd hij h

lemma xi_g (α : ℝ) (k : Fin N) (g : Pn N) :
    xi α k g = α • (X k * pderiv k g) + (-((k : ℕ) : ℝ)) • g +
      ∑ j ∈ univ.filter (· < k), X k * Ndd k j g + ∑ j ∈ univ.filter (k < ·), X j * Ndd k j g := by
  unfold xi
  have h1 : ∑ j ∈ univ.filter (· < k), Ndd k j (X j * g) =
      ∑ j ∈ univ.filter (· < k), X k * Ndd k j g + (-((k : ℕ) : ℝ)) • g := by
    rw [sum_congr rfl (fun j hj => Ndd_Xj (ne_of_gt (mem_filter.mp hj).2) g), sum_sub_distrib,
      sum_const, card_lt_fin, ← Nat.cast_smul_eq_nsmul ℝ, neg_smul, sub_eq_add_neg]
  rw [h1]; abel

lemma sum_S2 {f : Pn N} (hf : IsSym f) :
    ∑ k : Fin N, ∑ j ∈ univ.filter (k < ·), X j * Ndd k j (X k * pderiv k f) =
      ∑ k : Fin N, ∑ j ∈ univ.filter (· < k), X k * Ndd k j (X k * pderiv k f) := by
  rw [Finset.sum_comm' (t' := univ) (s' := fun j => univ.filter (· < j)) (fun x y => by simp)]
  apply sum_congr rfl; intro j _; apply sum_congr rfl; intro k hk
  have hkj : k ≠ j := ne_of_lt (mem_filter.mp hk).2
  have e : Ndd j k (X j * pderiv j f) = Ndd k j (X k * pderiv k f) := by
    rw [← sw_g hf k j, sw_comm, Ndd_sw hkj.symm, Ndd_comm hkj, neg_neg]
  rw [e]

/-- Polynomial form of `Λ` on symmetric polynomials. -/
theorem Lam_sym (α : ℝ) {f : Pn N} (hf : IsSym f) :
    Lam α f = α ^ 2 • ∑ k, X k * pderiv k (X k * pderiv k f) -
      (2 * α) • ∑ k : Fin N, ((k : ℕ) : ℝ) • (X k * pderiv k f) +
      (2 * α) • ∑ k, ∑ j ∈ univ.filter (· < k), X k * Ndd k j (X k * pderiv k f) +
      (∑ k : Fin N, ((k : ℕ) : ℝ) ^ 2) • f := by
  have hk : ∀ k : Fin N, xi α k (xi α k f) =
      α ^ 2 • (X k * pderiv k (X k * pderiv k f)) - (2 * α) • (((k : ℕ) : ℝ) • (X k * pderiv k f)) +
      α • ∑ j ∈ univ.filter (· < k), X k * Ndd k j (X k * pderiv k f) +
      α • ∑ j ∈ univ.filter (k < ·), X j * Ndd k j (X k * pderiv k f) +
      (((k : ℕ) : ℝ) ^ 2) • f := by
    intro k
    rw [xi_sym α hf k, xi_add, xi_smul, xi_smul, xi_g α k, xi_sym α hf k]
    module
  unfold Lam
  rw [sum_congr rfl (fun k _ => hk k)]
  simp only [sum_add_distrib, sum_sub_distrib, ← smul_sum, ← sum_smul]
  rw [sum_S2 hf]
  module

lemma pderiv_X_mul_self (k : Fin N) (p : Pn N) :
    pderiv k (X k * p) = p + X k * pderiv k p := by
  rw [pderiv_mul, pderiv_X_self, one_mul]

lemma sum_lt_g (g : Fin N → Pn N) :
    ∑ k : Fin N, ∑ j ∈ univ.filter (· < k), g j =
      ∑ j : Fin N, ((N - 1 - (j : ℕ) : ℕ) : ℝ) • g j := by
  rw [Finset.sum_comm' (t' := univ) (s' := fun j => univ.filter (j < ·)) (fun x y => by simp)]
  apply sum_congr rfl; intro j _
  rw [sum_const, card_gt_fin, Nat.cast_smul_eq_nsmul]

lemma B_plus_C (g : Fin N → Pn N) :
    ∑ k : Fin N, ((k : ℕ) : ℝ) • g k + ∑ k : Fin N, ∑ j ∈ univ.filter (· < k), g j =
      ((N : ℝ) - 1) • ∑ k, g k := by
  rw [sum_lt_g, ← sum_add_distrib, smul_sum]
  apply sum_congr rfl; intro j _
  rw [← add_smul]
  congr 1
  have h : (N - 1 - (j : ℕ)) + (j : ℕ) + 1 = N := by have := j.isLt; omega
  have h' := congrArg (Nat.cast (R := ℝ)) h
  push_cast at h'
  linarith

lemma eval_Ndd {i j : Fin N} (hij : i ≠ j) (x : Fin N → ℝ) (hx : x i ≠ x j) (h : Pn N) :
    eval x (Ndd i j h) = (eval x h - eval x (sw i j h)) / (x i - x j) := by
  have e := congrArg (eval x) (mul_Ndd hij h)
  rw [map_mul, map_sub, map_sub, eval_X, eval_X] at e
  rw [eq_div_iff (sub_ne_zero.mpr hx), mul_comm, e]

lemma sum_erase_split {M : Type*} [AddCommMonoid M] (i : Fin N) (b : Fin N → M) :
    ∑ j ∈ univ.erase i, b j = ∑ j ∈ univ.filter (· < i), b j + ∑ j ∈ univ.filter (i < ·), b j := by
  rw [← Finset.sum_filter_add_sum_filter_not (univ.erase i) (· < i)]
  congr 1
  · apply sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, ne_eq, Fin.ext_iff, Fin.lt_def]
    omega
  · apply sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, ne_eq, Fin.ext_iff, Fin.lt_def]
    omega

lemma pair_sum (a : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, a i j = ∑ k, ∑ j ∈ univ.filter (· < k), (a k j + a j k) := by
  simp only [sum_erase_split, sum_add_distrib]
  congr 1
  rw [Finset.sum_comm' (t' := univ) (s' := fun j => univ.filter (· < j)) (fun x y => by simp)]

theorem eval_Lam_sym (α : ℝ) {f : Pn N} (hf : IsSym f) {d : ℕ} (hd : f.IsHomogeneous d)
    (x : Fin N → ℝ) (hx : Function.Injective x) :
    eval x (Lam α f) = 2 * α * laplaceBeltramiEval α f x +
      (α ^ 2 * d - 2 * α * ((N : ℝ) - 1) * d + ∑ k : Fin N, ((k : ℕ) : ℝ) ^ 2) * eval x f := by
  have hEu : ∑ k, X k * pderiv k f = (d : ℝ) • f := by
    rw [hd.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]
  have hS1 : ∑ k, ∑ j ∈ univ.filter (· < k), X k * Ndd k j (X k * pderiv k f) =
      ∑ k, ∑ j ∈ univ.filter (· < k), Ndd k j (X k * (X k * pderiv k f)) -
        ∑ k : Fin N, ∑ j ∈ univ.filter (· < k), X j * pderiv j f := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro k _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro j hj
    have hkj : k ≠ j := ne_of_gt (mem_filter.mp hj).2
    rw [X_Ndd hkj, sw_g hf k j]
  have hA : ∑ k, X k * pderiv k (X k * pderiv k f) =
      ∑ k, X k * pderiv k f + ∑ k, X k ^ 2 * pderiv k (pderiv k f) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro k _
    rw [pderiv_X_mul_self]; ring
  have hBC := B_plus_C (fun k => X k * pderiv k f)
  have key : Lam α f = α ^ 2 • (∑ k, X k * pderiv k f + ∑ k, X k ^ 2 * pderiv k (pderiv k f)) -
      (2 * α) • (((N : ℝ) - 1) • ∑ k, X k * pderiv k f) +
      (2 * α) • ∑ k, ∑ j ∈ univ.filter (· < k), Ndd k j (X k * (X k * pderiv k f)) +
      (∑ k : Fin N, ((k : ℕ) : ℝ) ^ 2) • f := by
    rw [Lam_sym α hf, hS1, hA, ← hBC]; module
  rw [key, hEu]
  simp only [map_add, map_sub, MvPolynomial.smul_eval, map_sum, map_mul, map_pow, eval_X]
  have hN : ∀ k : Fin N, ∑ j ∈ univ.filter (· < k), eval x (Ndd k j (X k * (X k * pderiv k f))) =
      ∑ j ∈ univ.filter (· < k),
        ((x k ^ 2 / (x k - x j)) * eval x (pderiv k f) +
          (x j ^ 2 / (x j - x k)) * eval x (pderiv j f)) := by
    intro k; apply sum_congr rfl; intro j hj
    have hkj : k ≠ j := ne_of_gt (mem_filter.mp hj).2
    have hx' : x k ≠ x j := fun e => hkj (hx e)
    have hsw : sw k j (X k * (X k * pderiv k f)) = X j * (X j * pderiv j f) := by
      rw [map_mul, sw_X, Equiv.swap_apply_left, sw_g hf k j]
    rw [eval_Ndd hkj x hx', hsw]
    simp only [map_mul, eval_X]
    have h1 : x k - x j ≠ 0 := sub_ne_zero.mpr hx'
    have h2 : x j - x k ≠ 0 := sub_ne_zero.mpr (Ne.symm hx')
    field_simp
    ring
  rw [sum_congr rfl (fun k _ => hN k)]
  rw [← pair_sum (fun i j => (x i ^ 2 / (x i - x j)) * eval x (pderiv i f))]
  unfold laplaceBeltramiEval
  ring

end

end KSJ
end

-- ===== module W18 =====
section
/-! W18 (wCK): the symmetric Knop–Sahi polynomial `J^KS_λ(y) = F_{(λ,0^N)}(0^N, y)` in `N`
variables, written as an iterated restriction of a renamed `F_η`, and the scalar action of
`Λ = ∑ ξ_k²` on it (generic `α`: irrational, positive). -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

theorem eig_Ft' {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α) (η : Fin n → ℕ) :
    IsEig α (ebar α η) (Ft α η) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  exact eig_Ft hα _ _ η rfl rfl

lemma Ft_homog {n : ℕ} [NeZero n] (α : ℝ) (η : Fin n → ℕ) :
    Ft α η ∈ homogeneousSubmodule (Fin n) ℝ (Fintype.card (Box η)) := by
  unfold Ft
  apply Submodule.sum_mem; intro T _
  split_ifs
  · apply Submodule.smul_mem
    rw [mem_homogeneousSubmodule]
    have h := IsHomogeneous.prod (univ : Finset (Box η)) (fun s => (X (T s) : Pn n)) (fun _ => 1)
      (fun s _ => isHomogeneous_X ℝ (T s))
    simpa [mono] using h
  · exact Submodule.zero_mem _

lemma ebar_antitone {n : ℕ} (α : ℝ) {η : Fin n → ℕ} (hη : Antitone η) (k : Fin n) :
    ebar α η k = α * η k - ((k : ℕ) : ℝ) := by
  unfold ebar
  have h1 : (univ.filter (fun l => l < k ∧ η k ≤ η l)).card = (k : ℕ) := by
    rw [show (univ.filter (fun l => l < k ∧ η k ≤ η l)) = univ.filter (· < k) from
      filter_congr (fun l _ => ⟨fun h => h.1, fun h => ⟨h, hη h.le⟩⟩)]
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have h2 : (univ.filter (fun l => k < l ∧ η k < η l)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro l _ h
    exact absurd (hη h.1.le) (not_le.mpr h.2)
  rw [h1, h2, add_zero]

lemma ebar_injective {n : ℕ} {α : ℝ} (hirr : Irrational α) {η : Fin n → ℕ} (hη : Antitone η) :
    Function.Injective (ebar α η) := by
  intro k l h
  rw [ebar_antitone α hη, ebar_antitone α hη] at h
  by_cases he : η k = η l
  · rw [he] at h
    have : ((k : ℕ) : ℝ) = ((l : ℕ) : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast this)
  · exfalso
    have hne : ((η k : ℤ) - (η l : ℤ)) ≠ 0 := by
      intro h0; apply he; omega
    apply (hirr.mul_intCast hne).ne_int (((k : ℕ) : ℤ) - ((l : ℕ) : ℤ))
    push_cast
    linarith

/-! ## Iterated restriction on variables -/

variable {N : ℕ}

lemma resN_X_castAdd : ∀ (m : ℕ) (t : Fin N), resN N m (X (Fin.castAdd m t)) = X t
  | 0, t => rfl
  | m + 1, t => by
    show resN N m (rho (X (Fin.castAdd (m + 1) t))) = X t
    have e : (Fin.castAdd (m + 1) t : Fin (N + m + 1)) = (Fin.castAdd m t).castSucc := Fin.ext rfl
    rw [e, rho_X_cs, resN_X_castAdd m t]

lemma resN_X_natAdd : ∀ (m : ℕ) (s : Fin m), resN N m (X (Fin.natAdd N s)) = 0
  | 0, s => s.elim0
  | m + 1, s => by
    show resN N m (rho (X (Fin.natAdd N s))) = 0
    induction s using Fin.lastCases with
    | last =>
      have e : (Fin.natAdd N (Fin.last m) : Fin (N + m + 1)) = Fin.last (N + m) := Fin.ext rfl
      rw [e, rho_X_last, map_zero]
    | cast s =>
      have e : (Fin.natAdd N s.castSucc : Fin (N + m + 1)) = (Fin.natAdd N s).castSucc := Fin.ext rfl
      rw [e, rho_X_cs, resN_X_natAdd m s]

/-- `(λ_0, …, λ_{N-1}, 0, …, 0)`. -/
def etaExt (lam : Fin N → ℕ) : Fin (N + N) → ℕ := Fin.addCases lam (fun _ => 0)

/-- Labels `< N` are killed, label `N + t` becomes `y_t`. -/
def phiL : Fin (N + N) → Pn N := Fin.addCases (fun _ => 0) (fun t => X t)

instance instNeZeroAdd [NeZero N] : NeZero (N + N) := ⟨by have := NeZero.ne N; omega⟩

lemma res_flip_X (k : Fin (N + N)) : resN N N (rename finAddFlip (X k : Pn (N + N))) = phiL k := by
  induction k using Fin.addCases with
  | left i =>
    rw [rename_X, finAddFlip_apply_castAdd, resN_X_natAdd, phiL, Fin.addCases_left]
  | right t =>
    rw [rename_X, finAddFlip_apply_natAdd, resN_X_castAdd, phiL, Fin.addCases_right]

/-- The symmetric Knop–Sahi polynomial (integral form `J_λ`, Knop–Sahi Thm 5.1). -/
def JKS [NeZero N] (α : ℝ) (lam : Fin N → ℕ) : Pn N :=
  ∑ T : Box (etaExt lam) → Fin (N + N),
    if Adm0 (etaExt lam) T then wt α (etaExt lam) T • ∏ s, phiL (T s) else 0

theorem JKS_eq [NeZero N] (α : ℝ) (lam : Fin N → ℕ) :
    resN N N (rename finAddFlip (Ft α (etaExt lam))) = JKS α lam := by
  unfold Ft JKS
  rw [map_sum, map_sum]
  apply sum_congr rfl; intro T _
  split_ifs
  · rw [map_smul, map_smul, mono, map_prod, map_prod]
    congr 1
    apply prod_congr rfl; intro s _
    exact res_flip_X (T s)
  · rw [map_zero, map_zero]

lemma etaExt_antitone {lam : Fin N → ℕ} (hlam : Antitone lam) : Antitone (etaExt lam) := by
  intro a b hab
  induction b using Fin.addCases with
  | right t =>
    show etaExt lam (Fin.natAdd N t) ≤ etaExt lam a
    rw [etaExt, Fin.addCases_right]; exact Nat.zero_le _
  | left j =>
    induction a using Fin.addCases with
    | right t =>
      exfalso
      have h1 := Fin.le_def.mp hab
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
      omega
    | left i =>
      simp only [etaExt, Fin.addCases_left]
      apply hlam
      rw [Fin.le_def] at hab ⊢
      simpa using hab

/-- `Λ` acts on `J^KS_λ` by a scalar (generic `α`). -/
theorem Lam_JKS [NeZero N] {α : ℝ} (hα : 0 < α) (hirr : Irrational α) {lam : Fin N → ℕ}
    (hlam : Antitone lam) :
    Lam α (JKS α lam) =
      ((∑ k, ebar α (etaExt lam) k ^ 2) - ∑ t : Fin N, ((N + t : ℕ) : ℝ) ^ 2) • JKS α lam := by
  rw [← JKS_eq]
  apply Lam_resN (d := Fintype.card (Box (etaExt lam)))
  apply rename_mem_EigSpan (ebar_injective hirr (etaExt_antitone hlam))
  apply Submodule.subset_span
  refine ⟨1, ?_, Ft_homog α _⟩
  simpa using eig_Ft' hα (etaExt lam)

end

end KSJ
end

-- ===== module W19 =====
section
/-! W19 (wCK): `J^KS_λ` is symmetric; its coefficients are sums over admissible tableaux
with all labels in the `y`-block and prescribed content. -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {N : ℕ} [NeZero N]

lemma natAdd_inj : Function.Injective (Fin.natAdd N : Fin N → Fin (N + N)) := fun a b h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [Fin.val_natAdd] at this; omega)

lemma castAdd_ne_natAdd (c i : Fin N) : Fin.castAdd N c ≠ Fin.natAdd N i := fun h => by
  have := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega

lemma box_row_lt {lam : Fin N → ℕ} {p : Fin (N + N) × ℕ} (hp : IsBox (etaExt lam) p) :
    (p.1 : ℕ) < N := by
  by_contra h
  have e : p.1 = Fin.natAdd N ⟨p.1 - N, by omega⟩ := Fin.ext (by simp only [Fin.val_natAdd]; omega)
  unfold IsBox at hp
  rw [e, etaExt, Fin.addCases_right] at hp
  omega

lemma row_ne_lab {lam : Fin N → ℕ} {p : Fin (N + N) × ℕ} (hp : IsBox (etaExt lam) p) (i : Fin N) :
    p.1 ≠ Fin.natAdd N i := fun h => by
  have := box_row_lt hp; rw [h, Fin.val_natAdd] at this; omega

lemma phiL_swap (i j : Fin N) (k : Fin (N + N)) :
    phiL (Equiv.swap (Fin.natAdd N i) (Fin.natAdd N j) k) = sw i j (phiL k) := by
  induction k using Fin.addCases with
  | left c =>
    rw [Equiv.swap_apply_of_ne_of_ne (castAdd_ne_natAdd c i) (castAdd_ne_natAdd c j), phiL,
      Fin.addCases_left, map_zero]
  | right t =>
    rw [← natAdd_inj.map_swap]
    unfold phiL
    rw [Fin.addCases_right, Fin.addCases_right, sw_X]

lemma crit_sT_lab {lam : Fin N → ℕ} (i j : Fin N) (T : Box (etaExt lam) → Fin (N + N))
    {p : Fin (N + N) × ℕ} (hp : IsBox (etaExt lam) p) :
    Crit0 (etaExt lam) (sT (Fin.natAdd N i) (Fin.natAdd N j) T) p ↔ Crit0 (etaExt lam) T p := by
  have h1 := row_ne_lab hp i
  have h2 := row_ne_lab hp j
  unfold Crit0
  rw [ext_sT _ hp]
  split_ifs with hc
  · constructor
    · intro h
      have h' := congrArg (Equiv.swap (Fin.natAdd N i) (Fin.natAdd N j)) h
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne h1 h2] at h'
    · intro h; rw [h, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · have hb : IsBox (etaExt lam) (p.1, p.2 - 1) := by
      show p.2 - 1 < etaExt lam p.1
      unfold IsBox at hp; omega
    rw [ext_sT _ hb]
    exact (Equiv.swap _ _).injective.eq_iff

lemma le_swap_lab (i j : Fin N) {r : Fin (N + N)} (hr : (r : ℕ) < N) (x : Fin (N + N)) :
    r ≤ Equiv.swap (Fin.natAdd N i) (Fin.natAdd N j) x ↔ r ≤ x := by
  have hi : r ≤ Fin.natAdd N i := by rw [Fin.le_def, Fin.val_natAdd]; omega
  have hj : r ≤ Fin.natAdd N j := by rw [Fin.le_def, Fin.val_natAdd]; omega
  by_cases h1 : x = Fin.natAdd N i
  · rw [h1, Equiv.swap_apply_left]; exact ⟨fun _ => hi, fun _ => hj⟩
  · by_cases h2 : x = Fin.natAdd N j
    · rw [h2, Equiv.swap_apply_right]; exact ⟨fun _ => hj, fun _ => hi⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma adm_sT_lab {lam : Fin N → ℕ} (i j : Fin N) (T : Box (etaExt lam) → Fin (N + N)) :
    Adm0 (etaExt lam) (sT (Fin.natAdd N i) (Fin.natAdd N j) T) ↔ Adm0 (etaExt lam) T := by
  rw [adm_iff, adm_iff]
  refine and_congr (adm_ab_sT T) ?_
  constructor
  · intro h p hp hc
    have := h p hp hc
    rwa [ext_sT _ hp, le_swap_lab i j (box_row_lt hp)] at this
  · intro h p hp hc
    have := h p hp hc
    rwa [ext_sT _ hp, le_swap_lab i j (box_row_lt hp)]

lemma wt_sT_lab (α : ℝ) {lam : Fin N → ℕ} (i j : Fin N) (T : Box (etaExt lam) → Fin (N + N)) :
    wt α (etaExt lam) (sT (Fin.natAdd N i) (Fin.natAdd N j) T) = wt α (etaExt lam) T := by
  unfold wt
  apply prod_congr rfl; intro s _
  have h := crit_sT_lab i j T s.2
  by_cases hc : Crit0 (etaExt lam) T s.1
  · rw [if_pos (h.mpr hc), if_pos hc]
  · rw [if_neg (fun h' => hc (h.mp h')), if_neg hc]

theorem JKS_sym (α : ℝ) (lam : Fin N → ℕ) : IsSym (JKS α lam) := by
  intro i j
  unfold JKS
  rw [map_sum]
  let e : (Box (etaExt lam) → Fin (N + N)) ≃ (Box (etaExt lam) → Fin (N + N)) :=
    ⟨sT (Fin.natAdd N i) (Fin.natAdd N j), sT (Fin.natAdd N i) (Fin.natAdd N j),
      fun T => sT_sT T, fun T => sT_sT T⟩
  apply Fintype.sum_equiv e
  intro T
  show _ = (if Adm0 (etaExt lam) (sT (Fin.natAdd N i) (Fin.natAdd N j) T) then
    wt α (etaExt lam) (sT (Fin.natAdd N i) (Fin.natAdd N j) T) •
      ∏ s, phiL (sT (Fin.natAdd N i) (Fin.natAdd N j) T s) else 0)
  rw [adm_sT_lab, wt_sT_lab]
  split_ifs
  · rw [map_smul, map_prod]
    congr 1
    apply prod_congr rfl; intro s _
    exact (phiL_swap i j (T s)).symm
  · rw [map_zero]

/-! ## Coefficients -/

/-- Content of a tableau in the `y`-block. -/
def cnt {lam : Fin N → ℕ} (T : Box (etaExt lam) → Fin (N + N)) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun t => (univ.filter (fun s => T s = Fin.natAdd N t)).card)

/-- All labels lie in the `y`-block. -/
def InY {lam : Fin N → ℕ} (T : Box (etaExt lam) → Fin (N + N)) : Prop := ∀ s, N ≤ (T s : ℕ)

lemma prod_phiL {lam : Fin N → ℕ} (T : Box (etaExt lam) → Fin (N + N)) :
    ∏ s, phiL (T s) = if InY T then monomial (cnt T) (1 : ℝ) else 0 := by
  split_ifs with hY
  · let u : Box (etaExt lam) → Fin N := fun s => ⟨T s - N, by have := (T s).isLt; have := hY s; omega⟩
    have hu : ∀ s, T s = Fin.natAdd N (u s) := fun s =>
      Fin.ext (by simp only [Fin.val_natAdd, u]; have := hY s; omega)
    have h1 : ∏ s, phiL (T s) = ∏ s, (monomial (Finsupp.single (u s) 1) (1 : ℝ) : Pn N) := by
      apply prod_congr rfl; intro s _
      rw [hu s, phiL, Fin.addCases_right, X]
    rw [h1, ← monomial_sum_one]
    have hc : (∑ s, Finsupp.single (u s) 1 : Fin N →₀ ℕ) = cnt T := by
      ext t
      show (∑ s, Finsupp.single (u s) 1) t = (univ.filter (fun s => T s = Fin.natAdd N t)).card
      simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]
      rw [sum_boole]
      simp only [Nat.cast_id]
      congr 1
      apply filter_congr; intro s _
      rw [hu s]
      exact ⟨fun h => by rw [h], fun h => natAdd_inj h⟩
    rw [hc]
  · unfold InY at hY
    push_neg at hY
    obtain ⟨s, hs⟩ := hY
    apply prod_eq_zero (mem_univ s)
    have e : T s = Fin.castAdd N ⟨T s, hs⟩ := Fin.ext rfl
    rw [e, phiL, Fin.addCases_left]

theorem coeff_JKS (α : ℝ) (lam : Fin N → ℕ) (β : Fin N →₀ ℕ) :
    (JKS α lam).coeff β = ∑ T : Box (etaExt lam) → Fin (N + N),
      if Adm0 (etaExt lam) T ∧ InY T ∧ cnt T = β then wt α (etaExt lam) T else 0 := by
  unfold JKS
  rw [coeff_sum]
  apply sum_congr rfl; intro T _
  rw [prod_phiL]
  by_cases hA : Adm0 (etaExt lam) T
  · by_cases hY : InY T
    · rw [if_pos hA, if_pos hY, coeff_smul, coeff_monomial, smul_eq_mul]
      by_cases hc : cnt T = β
      · rw [if_pos hc, if_pos ⟨hA, hY, hc⟩, mul_one]
      · rw [if_neg hc, if_neg (fun h => hc h.2.2), mul_zero]
    · rw [if_pos hA, if_neg hY, smul_zero, coeff_zero, if_neg (fun h => hY h.2.1)]
  · rw [if_neg hA, coeff_zero, if_neg (fun h => hA h.1)]

end

end KSJ
end

-- ===== module W20 =====
section
/-! W20 (wCK): the set-family lemma (content of a family of sets is dominated by the conjugate
of the sizes; equality forces initial segments), applied to the columns of a tableau. -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

section SFL

variable {N : ℕ} {ι : Type*}

lemma sum_content (s : Finset ι) (F : ι → Finset (Fin N)) (R : Finset (Fin N)) :
    ∑ i ∈ R, (s.filter (fun k => i ∈ F k)).card = ∑ k ∈ s, (R ∩ F k).card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro k _
  rw [← card_filter, filter_mem_eq_inter]

lemma sfl_ineq (s : Finset ι) (F : ι → Finset (Fin N)) (R : Finset (Fin N)) :
    ∑ i ∈ R, (s.filter (fun k => i ∈ F k)).card ≤ ∑ k ∈ s, min (F k).card R.card := by
  rw [sum_content]
  apply sum_le_sum; intro k _
  exact le_min (card_le_card inter_subset_right) (card_le_card inter_subset_left)

lemma card_lt_val (j : ℕ) (hj : j ≤ N) : (univ.filter (fun i : Fin N => (i : ℕ) < j)).card = j := by
  rw [Fin.card_filter_val_lt]; omega

lemma sfl_eq (s : Finset ι) (F : ι → Finset (Fin N)) (a : ι → ℕ) (ha : ∀ k ∈ s, (F k).card = a k)
    (haN : ∀ k ∈ s, a k ≤ N)
    (hβ : ∀ i : Fin N, (s.filter (fun k => i ∈ F k)).card =
      (s.filter (fun k => (i : ℕ) < a k)).card) :
    ∀ k ∈ s, F k = univ.filter (fun i : Fin N => (i : ℕ) < a k) := by
  intro k₀ hk₀
  set G : ι → Finset (Fin N) := fun k => univ.filter (fun i : Fin N => (i : ℕ) < a k) with hG
  set R : Finset (Fin N) := univ.filter (fun i : Fin N => (i : ℕ) < a k₀) with hR
  have hRc : R.card = a k₀ := card_lt_val _ (haN k₀ hk₀)
  have hGi : ∀ i : Fin N, (s.filter (fun k => (i : ℕ) < a k)).card = (s.filter (fun k => i ∈ G k)).card := by
    intro i; congr 1; apply filter_congr; intro k _; simp [hG]
  have hsum : ∑ k ∈ s, (R ∩ F k).card = ∑ k ∈ s, (R ∩ G k).card := by
    rw [← sum_content, ← sum_content]
    apply sum_congr rfl; intro i _; rw [hβ, hGi]
  have hinter : ∀ k ∈ s, (R ∩ G k).card = min (a k₀) (a k) := by
    intro k hk
    show (univ.filter (fun i : Fin N => (i : ℕ) < a k₀) ∩
      univ.filter (fun i : Fin N => (i : ℕ) < a k)).card = _
    rw [← filter_and]
    rw [show (univ.filter (fun i : Fin N => (i : ℕ) < a k₀ ∧ (i : ℕ) < a k)) =
      univ.filter (fun i : Fin N => (i : ℕ) < min (a k₀) (a k)) from
        filter_congr (fun i _ => lt_min_iff.symm)]
    exact card_lt_val _ (le_trans (min_le_left _ _) (haN k₀ hk₀))
  have hle : ∀ k ∈ s, (R ∩ F k).card ≤ (R ∩ G k).card := by
    intro k hk
    rw [hinter k hk, ← hRc, ← ha k hk]
    exact le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum k₀ hk₀
  rw [hinter k₀ hk₀, min_self] at heq
  have hsub : F k₀ ⊆ R := by
    have h1 : R ∩ F k₀ = F k₀ :=
      eq_of_subset_of_card_le inter_subset_right (by rw [heq, ha k₀ hk₀])
    rw [← h1]; exact inter_subset_left
  exact eq_of_subset_of_card_le hsub (by rw [hRc, ha k₀ hk₀])

end SFL

/-! ## Down-closed sets of `Fin N` and conjugate partitions -/

section Conj

variable {N : ℕ}

lemma mem_iff_lt_card_of_downClosed (S : Finset (Fin N))
    (hS : ∀ r r', r' ≤ r → r ∈ S → r' ∈ S) (r : Fin N) : r ∈ S ↔ (r : ℕ) < S.card := by
  constructor
  · intro hr
    have hsub : univ.filter (fun i : Fin N => (i : ℕ) < (r : ℕ) + 1) ⊆ S := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      exact hS r i (Fin.le_def.mpr (by omega)) hr
    have := card_le_card hsub
    rw [card_lt_val _ (by omega)] at this
    omega
  · intro hr
    by_contra hn
    have hsub : S ⊆ univ.filter (fun i : Fin N => (i : ℕ) < (r : ℕ)) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and]
      by_contra h
      exact hn (hS i r (Fin.le_def.mpr (by omega)) hi)
    have := card_le_card hsub
    rw [card_lt_val _ (by omega)] at this
    omega

/-- Column length `λ'_c`. -/
def colLen (lam : Fin N → ℕ) (c : ℕ) : ℕ := (univ.filter (fun r : Fin N => c < lam r)).card

lemma colLen_le (lam : Fin N → ℕ) (c : ℕ) : colLen lam c ≤ N := by
  unfold colLen; exact le_trans (card_le_univ _) (by simp)

lemma lt_colLen_iff {lam : Fin N → ℕ} (hlam : Antitone lam) (c : ℕ) (r : Fin N) :
    (r : ℕ) < colLen lam c ↔ c < lam r := by
  unfold colLen
  rw [← mem_iff_lt_card_of_downClosed]
  · simp
  · intro a b hba ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact lt_of_lt_of_le ha (hlam hba)

lemma card_cols_lt (lam : Fin N → ℕ) (hlam : Antitone lam) (M : ℕ) (hM : ∀ r, lam r ≤ M)
    (t : Fin N) : ((range M).filter (fun c => (t : ℕ) < colLen lam c)).card = lam t := by
  rw [show (range M).filter (fun c => (t : ℕ) < colLen lam c) = range (lam t) from by
    ext c
    simp only [mem_filter, mem_range, lt_colLen_iff hlam]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨lt_of_lt_of_le h (hM t), h⟩]
  exact card_range _

lemma sum_min_colLen (lam : Fin N → ℕ) (hlam : Antitone lam) (M : ℕ) (hM : ∀ r, lam r ≤ M)
    (k : ℕ) (hk : k ≤ N) :
    ∑ c ∈ range M, min (colLen lam c) k = ∑ r : Fin N, if (r : ℕ) < k then lam r else 0 := by
  have h1 : ∀ c, min (colLen lam c) k =
      (univ.filter (fun r : Fin N => (r : ℕ) < k ∧ c < lam r)).card := by
    intro c
    rw [show univ.filter (fun r : Fin N => (r : ℕ) < k ∧ c < lam r) =
      univ.filter (fun r : Fin N => (r : ℕ) < min (colLen lam c) k) from
        filter_congr (fun r _ => by rw [lt_min_iff, lt_colLen_iff hlam]; tauto)]
    rw [card_lt_val _ (le_trans (min_le_right _ _) hk)]
  simp only [h1, card_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro r _
  by_cases hr : (r : ℕ) < k
  · simp only [hr, true_and, if_true]
    rw [← card_filter]
    rw [show (range M).filter (fun c => c < lam r) = range (lam r) from by
      ext c; simp only [mem_filter, mem_range]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (hM r), h⟩⟩]
    exact card_range _
  · simp [hr]

end Conj

/-! ## Columns of a tableau of shape `(λ, 0^N)` -/

section Cols

variable {N : ℕ} [NeZero N] {lam : Fin N → ℕ}

def unY (k : Fin (N + N)) : Fin N := ⟨k - N, by have := k.isLt; omega⟩

lemma natAdd_unY {k : Fin (N + N)} (hk : N ≤ (k : ℕ)) : Fin.natAdd N (unY k) = k :=
  Fin.ext (by simp only [unY, Fin.val_natAdd]; omega)

lemma unY_natAdd (t : Fin N) : unY (Fin.natAdd N t) = t :=
  Fin.ext (by simp only [unY, Fin.val_natAdd]; omega)

def colF (T : Box (etaExt lam) → Fin (N + N)) (c : ℕ) : Finset (Fin N) :=
  ((univ : Finset (Box (etaExt lam))).filter (fun s => s.1.2 = c)).image (fun s => unY (T s))

lemma eq_of_col {T : Box (etaExt lam) → Fin (N + N)} (hA : Adm0 (etaExt lam) T)
    {s s' : Box (etaExt lam)} (hc : s.1.2 = s'.1.2) (h : T s = T s') : s = s' := by
  by_contra hne
  apply hA.1 s.1 s'.1 s.2 s'.2 (fun e => hne (Subtype.ext e)) hc
  rw [ext_box, ext_box, h]

lemma card_colF {T : Box (etaExt lam) → Fin (N + N)} (hA : Adm0 (etaExt lam) T) (hY : InY T)
    (c : ℕ) : (colF T c).card = ((univ : Finset (Box (etaExt lam))).filter (fun s => s.1.2 = c)).card := by
  unfold colF
  apply card_image_of_injOn
  intro s hs s' hs' h
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs hs'
  apply eq_of_col hA (hs.trans hs'.symm)
  rw [← natAdd_unY (hY s), ← natAdd_unY (hY s')]
  exact congrArg _ h

lemma card_col_eq (c : ℕ) :
    ((univ : Finset (Box (etaExt lam))).filter (fun s => s.1.2 = c)).card = colLen lam c := by
  unfold colLen
  have hrow : ∀ s : Box (etaExt lam), s.1.2 = c → c < lam ⟨s.1.1, box_row_lt s.2⟩ := by
    intro s hs
    have h2 := s.2
    unfold IsBox at h2
    have e : s.1.1 = Fin.castAdd N ⟨s.1.1, box_row_lt s.2⟩ := Fin.ext rfl
    rw [e, etaExt, Fin.addCases_left, hs] at h2
    exact h2
  refine card_bij' (fun s _ => (⟨s.1.1, box_row_lt s.2⟩ : Fin N))
    (fun r hr => (⟨(Fin.castAdd N r, c), by
      show c < etaExt lam (Fin.castAdd N r)
      rw [etaExt, Fin.addCases_left]
      exact (mem_filter.mp hr).2⟩ : Box (etaExt lam))) (fun s hs => ?_) (fun r hr => ?_)
    (fun s hs => ?_) (fun r hr => ?_)
  · exact mem_filter.mpr ⟨mem_univ _, hrow s (mem_filter.mp hs).2⟩
  · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  · exact Subtype.ext (Prod.ext (Fin.ext rfl) (mem_filter.mp hs).2.symm)
  · exact Fin.ext rfl

lemma cnt_eq_card_cols {T : Box (etaExt lam) → Fin (N + N)} (hA : Adm0 (etaExt lam) T) (hY : InY T)
    (M : ℕ) (hM : ∀ r, lam r ≤ M) (t : Fin N) :
    cnt T t = ((range M).filter (fun c => t ∈ colF T c)).card := by
  show (univ.filter (fun s => T s = Fin.natAdd N t)).card = _
  rw [card_eq_sum_card_fiberwise (f := fun s : Box (etaExt lam) => s.1.2) (t := range M)]
  · rw [card_filter]
    apply sum_congr rfl; intro c _
    by_cases hc : t ∈ colF T c
    · rw [if_pos hc]
      obtain ⟨s0, hs0, hs0t⟩ := mem_image.mp hc
      simp only [mem_filter, mem_univ, true_and] at hs0
      have hT0 : T s0 = Fin.natAdd N t := by rw [← hs0t, natAdd_unY (hY s0)]
      rw [card_eq_one]
      refine ⟨s0, ?_⟩
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        exact eq_of_col hA (h2.trans hs0.symm) (h1.trans hT0.symm)
      · rintro rfl; exact ⟨hT0, hs0⟩
    · rw [if_neg hc, card_eq_zero, filter_eq_empty_iff]
      intro s hs h2
      simp only [mem_filter, mem_univ, true_and] at hs
      have h1 := hs
      apply hc
      apply mem_image.mpr
      refine ⟨s, by simp [h2], ?_⟩
      rw [h1, unY_natAdd]
  · intro s _
    have h2 := s.2
    unfold IsBox at h2
    have e : s.1.1 = Fin.castAdd N ⟨s.1.1, box_row_lt s.2⟩ := Fin.ext rfl
    rw [e, etaExt, Fin.addCases_left] at h2
    exact mem_range.mpr (lt_of_lt_of_le h2 (hM _))

/-- Column bound: the content of an admissible tableau is dominated by `λ`. -/
theorem sum_cnt_le {T : Box (etaExt lam) → Fin (N + N)} (hlam : Antitone lam)
    (hA : Adm0 (etaExt lam) T) (hY : InY T) (R : Finset (Fin N)) :
    ∑ t ∈ R, cnt T t ≤ ∑ r : Fin N, if (r : ℕ) < R.card then lam r else 0 := by
  set M := ∑ r, lam r
  have hM : ∀ r, lam r ≤ M := fun r => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ r)
  rw [sum_congr rfl (fun t _ => cnt_eq_card_cols hA hY M hM t)]
  refine le_trans (sfl_ineq (range M) (colF T) R) ?_
  rw [← sum_min_colLen lam hlam M hM R.card (le_trans (card_le_univ _) (by simp))]
  apply le_of_eq
  apply sum_congr rfl; intro c _
  rw [card_colF hA hY, card_col_eq]

/-- Content `λ` forces every column to carry the labels `0, …, λ'_c - 1`. -/
theorem colF_eq_of_cnt {T : Box (etaExt lam) → Fin (N + N)} (hlam : Antitone lam)
    (hA : Adm0 (etaExt lam) T) (hY : InY T) (hc : ∀ t, cnt T t = lam t) (c : ℕ) :
    colF T c = univ.filter (fun t : Fin N => (t : ℕ) < colLen lam c) := by
  set M := (∑ r, lam r) + c + 1
  have hM : ∀ r, lam r ≤ M := fun r => by
    have := single_le_sum (fun (i : Fin N) _ => Nat.zero_le (lam i)) (mem_univ r); omega
  apply sfl_eq (range M) (colF T) (colLen lam)
  · intro k _; rw [card_colF hA hY, card_col_eq]
  · intro k _; exact colLen_le lam k
  · intro t
    rw [← cnt_eq_card_cols hA hY M hM t, hc t, card_cols_lt lam hlam M hM t]
  · exact mem_range.mpr (by omega)

end Cols




end

end KSJ
end

-- ===== module W21a =====
section
/-! W21a (wCK): two counting lemmas for the normalisation `[m_λ] J_λ = c_λ`.
* `transfer`: a sum over tuples of a product of pair weights, when summing out the left entry
  of each pair gives a constant.
* `count`: the weighted count of column orderings (Knop–Sahi admissibility between two
  adjacent columns). -/

open Finset

namespace KSJ

noncomputable section

open Classical

section Transfer

variable {W R : Type*} [Fintype W] [DecidableEq W] [CommRing R]

theorem transfer (S : ℕ → Finset W) (F : ℕ → W → W → R) (C : ℕ → R)
    (hF : ∀ c b, b ∈ S (c + 1) → ∑ a, F c a b = C c) (hz : ∀ c a b, a ∉ S c → F c a b = 0) :
    ∀ (L c₀ : ℕ), ∑ w : Fin (L + 1) → W,
      (∏ i : Fin L, F (c₀ + i) (w i.castSucc) (w i.succ)) *
        (if w (Fin.last L) ∈ S (c₀ + L) then 1 else 0) =
      (∏ i : Fin L, C (c₀ + i)) * ((S (c₀ + L)).card : R) := by
  intro L
  induction L with
  | zero =>
    intro c₀
    have e : ∀ w : Fin 1 → W, (∏ i : Fin 0, F (c₀ + i) (w i.castSucc) (w i.succ)) *
        (if w (Fin.last 0) ∈ S (c₀ + 0) then (1 : R) else 0) = if w 0 ∈ S c₀ then 1 else 0 := by
      intro w; simp
    rw [Fintype.sum_congr _ _ e]
    rw [show (∑ w : Fin 1 → W, if w 0 ∈ S c₀ then (1 : R) else 0) =
        ∑ a : W, if a ∈ S c₀ then (1 : R) else 0 from
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) W) _ _ (fun w => rfl)]
    rw [Finset.sum_boole]
    simp only [Finset.univ_eq_empty, prod_empty, one_mul, add_zero]
    congr 2
    ext a; simp
  | succ L ih =>
    intro c₀
    rw [← (Fin.consEquiv (fun _ : Fin (L + 2) => W)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply]
    have key : ∀ (a : W) (w' : Fin (L + 1) → W),
        (∏ i : Fin (L + 1), F (c₀ + i) ((Fin.cons a w' : Fin (L + 2) → W) i.castSucc)
          ((Fin.cons a w' : Fin (L + 2) → W) i.succ)) *
          (if (Fin.cons a w' : Fin (L + 2) → W) (Fin.last (L + 1)) ∈ S (c₀ + (L + 1)) then 1 else 0) =
        F c₀ a (w' 0) * ((∏ i : Fin L, F (c₀ + 1 + i) (w' i.castSucc) (w' i.succ)) *
          (if w' (Fin.last L) ∈ S (c₀ + 1 + L) then 1 else 0)) := by
      intro a w'
      rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.val_zero, add_zero]
      have e1 : (Fin.cons a w' : Fin (L + 2) → W) 1 = w' 0 := by
        rw [show (1 : Fin (L + 2)) = (0 : Fin (L + 1)).succ from rfl, Fin.cons_succ]
      have e2 : (Fin.cons a w' : Fin (L + 2) → W) (Fin.last (L + 1)) = w' (Fin.last L) := by
        rw [← Fin.succ_last, Fin.cons_succ]
      rw [e1, e2, mul_assoc]
      congr 2
      · apply prod_congr rfl; intro i _
        rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.val_succ]
        congr 1; ring
      · rw [show c₀ + (L + 1) = c₀ + 1 + L by ring]
    simp only [key]
    rw [sum_comm]
    simp only [← sum_mul]
    have hrow : ∀ w' : Fin (L + 1) → W, (∑ a, F c₀ a (w' 0)) *
        ((∏ i : Fin L, F (c₀ + 1 + i) (w' i.castSucc) (w' i.succ)) *
          (if w' (Fin.last L) ∈ S (c₀ + 1 + L) then 1 else 0)) =
        C c₀ * ((∏ i : Fin L, F (c₀ + 1 + i) (w' i.castSucc) (w' i.succ)) *
          (if w' (Fin.last L) ∈ S (c₀ + 1 + L) then 1 else 0)) := by
      intro w'
      by_cases hb : w' 0 ∈ S (c₀ + 1)
      · rw [hF c₀ (w' 0) hb]
      · have hzero : (∏ i : Fin L, F (c₀ + 1 + i) (w' i.castSucc) (w' i.succ)) *
            (if w' (Fin.last L) ∈ S (c₀ + 1 + L) then 1 else 0) = 0 := by
          cases L with
          | zero =>
            rw [if_neg (by simpa using hb), mul_zero]
          | succ L =>
            rw [prod_eq_zero (mem_univ 0) (by
              simp only [Fin.castSucc_zero, Fin.val_zero, add_zero]; exact hz _ _ _ hb), zero_mul]
        rw [hzero, mul_zero, mul_zero]
    simp only [hrow, ← mul_sum]
    rw [ih (c₀ + 1), Fin.prod_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    rw [show c₀ + (L + 1) = c₀ + 1 + L by ring, mul_assoc]
    congr 2
    apply prod_congr rfl; intro i _; congr 1; ring

end Transfer

end

end KSJ
end

-- ===== module W21c =====
section
/-! W21c (wCK): weighted count of the orderings of one column given the next column
(Knop–Sahi admissibility), by choosing the rows from the top. -/

open Finset

namespace KSJ

noncomputable section

open Classical

section Count

variable {N : ℕ} {R : Type*} [CommRing R] (l l' : ℕ) (τ : Fin N → Fin N) (h : Fin N → R)

/-- Rows `k, …, l-1` still to be filled with the values `V`; rows outside are fixed points. -/
def CGood (k : ℕ) (V : Finset (Fin N)) (a : Fin N → Fin N) : Prop :=
  (∀ r : Fin N, ((r : ℕ) < k ∨ l ≤ (r : ℕ)) → a r = r) ∧
  (∀ r : Fin N, k ≤ (r : ℕ) → (r : ℕ) < l → a r ∈ V) ∧
  (∀ r r' : Fin N, k ≤ (r : ℕ) → (r : ℕ) < l → k ≤ (r' : ℕ) → (r' : ℕ) < l → a r = a r' → r = r') ∧
  (∀ i' i : Fin N, k ≤ (i' : ℕ) → i' < i → (i : ℕ) < l' → a i' ≠ τ i)

def CWt (k : ℕ) (a : Fin N → Fin N) : R :=
  ∏ i : Fin N, if k ≤ (i : ℕ) ∧ (i : ℕ) < l' ∧ a i = τ i then h i else 1

lemma CWt_split (k : ℕ) (kk : Fin N) (hk : (kk : ℕ) = k) (a : Fin N → Fin N) :
    CWt l' τ h k a = (if k < l' ∧ a kk = τ kk then h kk else 1) *
      CWt l' τ h (k + 1) (Function.update a kk kk) := by
  unfold CWt
  have hL := mul_prod_erase univ
    (fun i : Fin N => if k ≤ (i : ℕ) ∧ (i : ℕ) < l' ∧ a i = τ i then h i else 1) (mem_univ kk)
  have hR := mul_prod_erase univ
    (fun i : Fin N => if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) < l' ∧ Function.update a kk kk i = τ i then h i
      else 1) (mem_univ kk)
  rw [← hL, ← hR]
  have e1 : ¬ (k + 1 ≤ (kk : ℕ) ∧ (kk : ℕ) < l' ∧ Function.update a kk kk kk = τ kk) := by
    rintro ⟨h1, -⟩; omega
  have e2 : (k ≤ (kk : ℕ) ∧ (kk : ℕ) < l' ∧ a kk = τ kk) ↔ (k < l' ∧ a kk = τ kk) := by
    rw [hk]; constructor
    · rintro ⟨-, h2, h3⟩; exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩; exact ⟨le_refl _, h2, h3⟩
  rw [if_neg e1, one_mul, if_congr e2 rfl rfl]
  congr 1
  apply prod_congr rfl; intro i hi
  have hik : i ≠ kk := ne_of_mem_erase hi
  have hik' : (i : ℕ) ≠ k := fun e => hik (Fin.ext (by omega))
  rw [Function.update_of_ne hik]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩

theorem count : ∀ (d k : ℕ), k + d = l → l' ≤ l → l ≤ N →
    ∀ V : Finset (Fin N), V.card = d →
    (∀ i : Fin N, k ≤ (i : ℕ) → (i : ℕ) < l' → τ i ∈ V) →
    (∀ i j : Fin N, k ≤ (i : ℕ) → (i : ℕ) < l' → k ≤ (j : ℕ) → (j : ℕ) < l' → τ i = τ j → i = j) →
    ∑ a : Fin N → Fin N, (if CGood l l' τ k V a then CWt l' τ h k a else 0) =
      (∏ i : Fin N, if k ≤ (i : ℕ) ∧ (i : ℕ) < l' then h i + ((l - l' : ℕ) : R) else 1) *
        ((l - max k l').factorial : R) := by
  intro d
  induction d with
  | zero =>
    intro k hkd hl' hlN V hV _ _
    rw [card_eq_zero] at hV
    subst hV
    have hk : k = l := by omega
    subst hk
    have huniq : ∀ a : Fin N → Fin N, CGood k l' τ k ∅ a ↔ a = id := by
      intro a
      constructor
      · intro hg; funext r
        exact hg.1 r (by omega)
      · rintro rfl
        refine ⟨fun r _ => rfl, fun r h1 h2 => by omega, fun r r' h1 h2 _ _ _ => by omega,
          fun i' i h1 h2 h3 => by
            exfalso; have := Fin.lt_def.mp h2; omega⟩
    rw [sum_eq_single (id : Fin N → Fin N)]
    · rw [if_pos ((huniq id).mpr rfl)]
      unfold CWt
      rw [prod_eq_one (fun i _ => if_neg (by omega)), prod_eq_one (fun i _ => if_neg (by omega))]
      rw [show k - max k l' = 0 by omega, Nat.factorial_zero, Nat.cast_one, mul_one]
    · intro a _ ha
      rw [if_neg (fun hg => ha ((huniq a).mp hg))]
    · intro hn; exact absurd (mem_univ _) hn
  | succ d ih =>
    intro k hkd hl' hlN V hV hτV hτinj
    have hkN : k < N := by omega
    set kk : Fin N := ⟨k, hkN⟩ with hkk
    have hkl : k < l := by omega
    -- fiber decomposition by the value at row `kk`
    have hfib : ∑ a : Fin N → Fin N, (if CGood l l' τ k V a then CWt l' τ h k a else 0) =
        ∑ v : Fin N, ∑ a : Fin N → Fin N,
          (if a kk = v ∧ CGood l l' τ k V a then CWt l' τ h k a else 0) := by
      rw [sum_comm]
      apply sum_congr rfl; intro a _
      simp only [ite_and]
      rw [sum_ite_eq]
      simp only [mem_univ, if_true]
    set cond : Fin N → Prop := fun v => v ∈ V ∧ ∀ i : Fin N, k < (i : ℕ) → (i : ℕ) < l' → v ≠ τ i
      with hcond
    set IHv : R := (∏ i : Fin N, if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) < l' then h i + ((l - l' : ℕ) : R)
      else 1) * ((l - max (k + 1) l').factorial : R) with hIHv
    have hkk0 : (kk : ℕ) = k := rfl
    have hinner : ∀ v : Fin N, ∑ a : Fin N → Fin N,
        (if a kk = v ∧ CGood l l' τ k V a then CWt l' τ h k a else 0) =
        if cond v then (if k < l' ∧ v = τ kk then h kk else 1) * IHv else 0 := by
      intro v
      by_cases hv : cond v
      · rw [if_pos hv]
        have hrec := ih (k + 1) (by omega) hl' hlN (V.erase v)
          (by rw [card_erase_of_mem hv.1, hV]; rfl)
          (fun i h1 h2 => mem_erase.mpr ⟨fun e => hv.2 i (by omega) h2 e.symm, hτV i (by omega) h2⟩)
          (fun i j h1 h2 h3 h4 e => hτinj i j (by omega) h2 (by omega) h4 e)
        rw [← hIHv] at hrec
        rw [← hrec, mul_sum]
        simp only [mul_ite, mul_zero]
        rw [← sum_filter, ← sum_filter]
        apply sum_nbij' (fun a => Function.update a kk kk) (fun a' => Function.update a' kk v)
        · intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha ⊢
          obtain ⟨hav, g1, g2, g3, g4⟩ := ha
          refine ⟨fun r hr => ?_, fun r h1 h2 => ?_, fun r r' h1 h2 h3 h4 e => ?_,
            fun i' i h1 h2 h3 => ?_⟩
          · by_cases hrk : r = kk
            · rw [hrk, Function.update_self]
            · rw [Function.update_of_ne hrk]
              apply g1 r
              rcases hr with hr | hr
              · left; have : (r : ℕ) ≠ k := fun e => hrk (Fin.ext e); omega
              · right; exact hr
          · have hrk : r ≠ kk := fun e => by rw [e, hkk0] at h1; omega
            rw [Function.update_of_ne hrk]
            refine mem_erase.mpr ⟨fun e => ?_, g2 r (by omega) h2⟩
            exact hrk (g3 r kk (by omega) h2 (by rw [hkk0]) (by rw [hkk0]; omega) (e.trans hav.symm))
          · have hrk : r ≠ kk := fun e => by rw [e, hkk0] at h1; omega
            have hrk' : r' ≠ kk := fun e => by rw [e, hkk0] at h3; omega
            rw [Function.update_of_ne hrk, Function.update_of_ne hrk'] at e
            exact g3 r r' (by omega) h2 (by omega) h4 e
          · have hik : i' ≠ kk := fun e => by rw [e, hkk0] at h1; omega
            rw [Function.update_of_ne hik]
            exact g4 i' i (by omega) h2 h3
        · intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha ⊢
          obtain ⟨g1, g2, g3, g4⟩ := ha
          refine ⟨Function.update_self _ _ _, fun r hr => ?_, fun r h1 h2 => ?_,
            fun r r' h1 h2 h3 h4 e => ?_, fun i' i h1 h2 h3 => ?_⟩
          · have hrk : r ≠ kk := fun e => by
              rw [e, hkk0] at hr; omega
            rw [Function.update_of_ne hrk]
            apply g1 r
            rcases hr with hr | hr
            · left; omega
            · right; exact hr
          · by_cases hrk : r = kk
            · rw [hrk, Function.update_self]; exact hv.1
            · rw [Function.update_of_ne hrk]
              have : k + 1 ≤ (r : ℕ) := by
                have : (r : ℕ) ≠ k := fun e => hrk (Fin.ext e)
                omega
              exact (mem_erase.mp (g2 r this h2)).2
          · by_cases hrk : r = kk
            · by_cases hrk' : r' = kk
              · rw [hrk, hrk']
              · exfalso
                rw [hrk, Function.update_self, Function.update_of_ne hrk'] at e
                have : k + 1 ≤ (r' : ℕ) := by
                  have : (r' : ℕ) ≠ k := fun e => hrk' (Fin.ext e)
                  omega
                exact (mem_erase.mp (g2 r' this h4)).1 e.symm
            · by_cases hrk' : r' = kk
              · exfalso
                rw [hrk', Function.update_self, Function.update_of_ne hrk] at e
                have : k + 1 ≤ (r : ℕ) := by
                  have : (r : ℕ) ≠ k := fun e => hrk (Fin.ext e)
                  omega
                exact (mem_erase.mp (g2 r this h2)).1 e
              · rw [Function.update_of_ne hrk, Function.update_of_ne hrk'] at e
                have h1' : k + 1 ≤ (r : ℕ) := by
                  have : (r : ℕ) ≠ k := fun e => hrk (Fin.ext e)
                  omega
                have h3' : k + 1 ≤ (r' : ℕ) := by
                  have : (r' : ℕ) ≠ k := fun e => hrk' (Fin.ext e)
                  omega
                exact g3 r r' h1' h2 h3' h4 e
          · by_cases hik : i' = kk
            · rw [hik, Function.update_self]
              have hki : k < (i : ℕ) := by
                have := Fin.lt_def.mp h2; rw [hik, hkk0] at this; exact this
              exact hv.2 i hki h3
            · rw [Function.update_of_ne hik]
              have : k + 1 ≤ (i' : ℕ) := by
                have : (i' : ℕ) ≠ k := fun e => hik (Fin.ext e)
                omega
              exact g4 i' i this h2 h3
        · intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha
          funext r
          by_cases hrk : r = kk
          · rw [hrk, Function.update_self, ha.1]
          · rw [Function.update_of_ne hrk, Function.update_of_ne hrk]
        · intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha
          funext r
          by_cases hrk : r = kk
          · rw [hrk, Function.update_self]
            exact (ha.1 kk (Or.inl (by rw [hkk0]; omega))).symm
          · rw [Function.update_of_ne hrk, Function.update_of_ne hrk]
        · intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha
          rw [CWt_split l' τ h k kk rfl a, ha.1]
      · rw [if_neg hv]
        apply sum_eq_zero; intro a _
        rw [if_neg]
        rintro ⟨hav, g1, g2, g3, g4⟩
        apply hv
        refine ⟨hav ▸ g2 kk (by rw [hkk0]) (by rw [hkk0]; omega), fun i h1 h2 => ?_⟩
        rw [← hav]
        exact g4 kk i (by rw [hkk0]) (Fin.lt_def.mpr (by rw [hkk0]; omega)) h2
    rw [hfib, sum_congr rfl (fun v _ => hinner v), ← sum_filter]
    simp only [← sum_mul]
    -- the image of the constrained part of `τ`
    set img : Finset (Fin N) := (univ.filter (fun i : Fin N => k < (i : ℕ) ∧ (i : ℕ) < l')).image τ
      with himg
    have hfilt : univ.filter cond = V \ img := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_sdiff, himg, mem_image, hcond]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun ⟨i, hi, e⟩ => h2 i hi.1 hi.2 e.symm⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun i hi1 hi2 e => h2 ⟨i, ⟨hi1, hi2⟩, e.symm⟩⟩
    rw [hfilt]
    by_cases hkl' : k < l'
    · have himgc : img.card = l' - k - 1 := by
        rw [himg, card_image_of_injOn]
        · rw [show univ.filter (fun i : Fin N => k < (i : ℕ) ∧ (i : ℕ) < l') =
            univ.filter (fun i : Fin N => (i : ℕ) < l') \
              univ.filter (fun i : Fin N => (i : ℕ) < k + 1) from by
              ext i; simp only [mem_filter, mem_univ, true_and, mem_sdiff, not_lt]; omega]
          rw [card_sdiff_of_subset (fun i hi => by simp only [mem_filter, mem_univ, true_and] at hi ⊢; omega)]
          rw [Fin.card_filter_val_lt, Fin.card_filter_val_lt]
          omega
        · intro i hi j hj e
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
          exact hτinj i j (by omega) hi.2 (by omega) hj.2 e
      have hsub : img ⊆ V := by
        intro v hv
        simp only [himg, mem_image, mem_filter, mem_univ, true_and] at hv
        obtain ⟨i, hi, rfl⟩ := hv
        exact hτV i (by omega) hi.2
      have hmem : τ kk ∈ V \ img := by
        refine mem_sdiff.mpr ⟨hτV kk (by rw [hkk0]) (by rw [hkk0]; exact hkl'), fun hv => ?_⟩
        simp only [himg, mem_image, mem_filter, mem_univ, true_and] at hv
        obtain ⟨i, hi, e⟩ := hv
        have := hτinj i kk (by omega) hi.2 (by rw [hkk0]) (by rw [hkk0]; exact hkl') e
        rw [this, hkk0] at hi; omega
      rw [← add_sum_erase _ _ hmem]
      rw [if_pos ⟨hkl', rfl⟩]
      rw [sum_congr rfl (fun v hv => if_neg (fun h' => (ne_of_mem_erase hv) h'.2))]
      rw [sum_const, card_erase_of_mem hmem, card_sdiff_of_subset hsub, himgc, hV, nsmul_eq_mul, mul_one]
      have hrest : (∏ i : Fin N, (if k ≤ (i : ℕ) ∧ (i : ℕ) < l' then h i + ((l - l' : ℕ) : R)
          else 1)) = (h kk + ((l - l' : ℕ) : R)) * ∏ i : Fin N, (if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) < l'
          then h i + ((l - l' : ℕ) : R) else 1) := by
        rw [← mul_prod_erase univ _ (mem_univ kk), ← mul_prod_erase univ
          (fun i : Fin N => if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) < l' then h i + ((l - l' : ℕ) : R) else 1)
          (mem_univ kk)]
        rw [if_pos ⟨by rw [hkk0], by rw [hkk0]; exact hkl'⟩, if_neg (by rw [hkk0]; omega), one_mul]
        congr 1
        apply prod_congr rfl; intro i hi
        have hik : (i : ℕ) ≠ k := fun e => (ne_of_mem_erase hi) (Fin.ext (by rw [e, hkk0]))
        apply if_congr _ rfl rfl
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      rw [hrest, hIHv, show max k l' = max (k + 1) l' by omega]
      have hcast : ((d + 1 - (l' - k - 1) - 1 : ℕ) : R) = ((l - l' : ℕ) : R) := by
        congr 1; omega
      rw [hcast]
      ring
    · have himg0 : img = ∅ := by
        rw [himg, image_eq_empty, filter_eq_empty_iff]
        intro i _ hi; omega
      rw [himg0, sdiff_empty]
      rw [sum_congr rfl (fun v _ => if_neg (fun h' => hkl' h'.1)), sum_const, hV, nsmul_eq_mul,
        mul_one]
      rw [hIHv]
      rw [prod_eq_one (fun i _ => if_neg (by omega)), prod_eq_one (fun i _ => if_neg (by omega))]
      rw [show max k l' = k by omega, show max (k + 1) l' = k + 1 by omega]
      rw [show l - k = (l - (k + 1)) + 1 by omega, Nat.factorial_succ]
      push_cast
      rw [show l - (k + 1) = d by omega]
      ring

end Count

end

end KSJ
end

-- ===== module W21b =====
section
/-! W21b (wCK): Lemma N — the coefficient of `y^λ` in `J^KS_λ` is the lower hook product
`c_λ = ∏_{s} (α·a(s) + l(s) + 1)`. -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {N : ℕ} [NeZero N] {lam : Fin N → ℕ}

lemma colLen_anti (lam : Fin N → ℕ) {c c' : ℕ} (h : c ≤ c') : colLen lam c' ≤ colLen lam c := by
  unfold colLen
  apply card_le_card
  intro r hr
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  omega

lemma box_castAdd {i : Fin N} {c : ℕ} (h : c < lam i) : IsBox (etaExt lam) (Fin.castAdd N i, c) := by
  show c < etaExt lam (Fin.castAdd N i); rw [etaExt, Fin.addCases_left]; exact h

lemma lam_row (s : Box (etaExt lam)) : s.1.2 < lam ⟨s.1.1, box_row_lt s.2⟩ := by
  have h2 := s.2
  unfold IsBox at h2
  have e : s.1.1 = Fin.castAdd N ⟨s.1.1, box_row_lt s.2⟩ := Fin.ext rfl
  rw [e, etaExt, Fin.addCases_left] at h2
  exact h2

/-- The Knop–Sahi hook at a box of a partition shape. -/
lemma hk_antitone (α : ℝ) (hlam : Antitone lam) (i : Fin N) (c : ℕ) (hc : c < lam i) :
    hk α (etaExt lam) (Fin.castAdd N i, c) =
      α * ((lam i : ℝ) - c) + ((colLen lam c - (i : ℕ) : ℕ) : ℝ) := by
  unfold hk
  have hη : etaExt lam (Fin.castAdd N i) = lam i := by rw [etaExt, Fin.addCases_left]
  simp only [hη]
  congr 2
  have hA : (univ.filter (fun k : Fin (N + N) => k < Fin.castAdd N i ∧ c ≤ etaExt lam k ∧
      etaExt lam k < lam i)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro k _ hk
    induction k using Fin.addCases with
    | left r =>
      rw [etaExt, Fin.addCases_left] at hk
      have : i ≥ r := le_of_lt (by
        have := Fin.lt_def.mp hk.1; simp only [Fin.val_castAdd] at this; exact Fin.lt_def.mpr this)
      exact absurd (hlam this) (not_le.mpr hk.2.2)
    | right t =>
      have := Fin.lt_def.mp hk.1; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
  have hB : (univ.filter (fun k : Fin (N + N) => Fin.castAdd N i < k ∧ c < etaExt lam k ∧
      etaExt lam k ≤ lam i)).card + 1 = colLen lam c - (i : ℕ) := by
    have hic : (i : ℕ) < colLen lam c := (lt_colLen_iff hlam c i).mpr hc
    have e : univ.filter (fun k : Fin (N + N) => Fin.castAdd N i < k ∧ c < etaExt lam k ∧
        etaExt lam k ≤ lam i) =
        (univ.filter (fun r : Fin N => (i : ℕ) < r ∧ (r : ℕ) < colLen lam c)).map
          (Fin.castAddEmb N) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castAddEmb_apply]
      induction k using Fin.addCases with
      | left r =>
        rw [etaExt, Fin.addCases_left]
        constructor
        · rintro ⟨h1, h2, -⟩
          refine ⟨r, ⟨?_, (lt_colLen_iff hlam c r).mpr h2⟩, rfl⟩
          have := Fin.lt_def.mp h1; simpa using this
        · rintro ⟨r', ⟨h1, h2⟩, e⟩
          have hr : r' = r := Fin.ext (by simpa using congrArg Fin.val e)
          subst hr
          exact ⟨Fin.lt_def.mpr (by simpa using h1), (lt_colLen_iff hlam c r').mp h2,
            hlam (Fin.le_def.mpr (by omega))⟩
      | right t =>
        rw [etaExt, Fin.addCases_right]
        constructor
        · rintro ⟨-, h2, -⟩; omega
        · rintro ⟨r', -, e⟩
          exact absurd e (castAdd_ne_natAdd r' t)
    rw [e, card_map]
    rw [show univ.filter (fun r : Fin N => (i : ℕ) < r ∧ (r : ℕ) < colLen lam c) =
      univ.filter (fun r : Fin N => (r : ℕ) < colLen lam c) \
        univ.filter (fun r : Fin N => (r : ℕ) < (i : ℕ) + 1) from by
      ext r; simp only [mem_filter, mem_univ, true_and, mem_sdiff, not_lt]; omega]
    rw [card_sdiff_of_subset (fun r hr => by simp only [mem_filter, mem_univ, true_and] at hr ⊢; omega)]
    rw [card_lt_val _ (colLen_le lam c), card_lt_val _ (by have := colLen_le lam c; omega)]
    omega
  rw [hA, zero_add, hB]

/-- Lower hook `α a(s) + l(s) + 1` at box `(i, c)`. -/
def lowerHook (α : ℝ) (lam : Fin N → ℕ) (i : Fin N) (c : ℕ) : ℝ :=
  α * ((lam i : ℝ) - c - 1) + ((colLen lam c - (i : ℕ) : ℕ) : ℝ)

def cKS (α : ℝ) (lam : Fin N → ℕ) : ℝ :=
  ∏ s : Box (etaExt lam), lowerHook α lam ⟨s.1.1, box_row_lt s.2⟩ s.1.2

lemma prod_box {M : Type*} [CommMonoid M] (hlam : Antitone lam) (g : Fin N → ℕ → M) (L : ℕ)
    (hL : ∀ r, lam r ≤ L) :
    ∏ s : Box (etaExt lam), g ⟨s.1.1, box_row_lt s.2⟩ s.1.2 =
      ∏ c ∈ range L, ∏ i : Fin N, if (i : ℕ) < colLen lam c then g i c else 1 := by
  symm
  rw [← Finset.prod_product (s := range L) (t := (univ : Finset (Fin N)))
    (f := fun p : ℕ × Fin N => if (p.2 : ℕ) < colLen lam p.1 then g p.2 p.1 else 1)]
  rw [← Finset.prod_filter]
  refine Finset.prod_bij' (fun p hp => (⟨(Fin.castAdd N p.2, p.1),
      box_castAdd ((lt_colLen_iff hlam _ _).mp (mem_filter.mp hp).2)⟩ : Box (etaExt lam)))
    (fun s _ => (s.1.2, (⟨s.1.1, box_row_lt s.2⟩ : Fin N))) (fun p hp => mem_univ _) (fun s _ => ?_)
    (fun p hp => ?_) (fun s _ => ?_) (fun p hp => ?_)
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_univ _⟩, ?_⟩
    · exact lt_of_lt_of_le (lam_row s) (hL _)
    · exact (lt_colLen_iff hlam _ _).mpr (lam_row s)
  · exact Prod.ext rfl (Fin.ext rfl)
  · exact Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
  · rfl

lemma prod_factorial : ∀ (d a b : ℕ), b = a + d → b ≤ N →
    (∏ i : Fin N, if a ≤ (i : ℕ) ∧ (i : ℕ) < b then ((b - (i : ℕ) : ℕ) : ℝ) else 1) =
      (d.factorial : ℝ)
  | 0, a, b, h, _ => by
    rw [prod_eq_one (fun i _ => if_neg (by omega))]; simp
  | d + 1, a, b, h, hb => by
    have haN : a < N := by omega
    rw [← mul_prod_erase univ _ (mem_univ (⟨a, haN⟩ : Fin N))]
    rw [if_pos ⟨le_refl _, show a < b by omega⟩]
    have hrest : ∏ i ∈ univ.erase (⟨a, haN⟩ : Fin N),
        (if a ≤ (i : ℕ) ∧ (i : ℕ) < b then ((b - (i : ℕ) : ℕ) : ℝ) else 1) =
        ∏ i : Fin N, (if a + 1 ≤ (i : ℕ) ∧ (i : ℕ) < b then ((b - (i : ℕ) : ℕ) : ℝ) else 1) := by
      rw [← mul_prod_erase univ (fun i : Fin N =>
        if a + 1 ≤ (i : ℕ) ∧ (i : ℕ) < b then ((b - (i : ℕ) : ℕ) : ℝ) else 1) (mem_univ ⟨a, haN⟩)]
      rw [if_neg (fun h' => by have := h'.1; simp at this), one_mul]
      apply prod_congr rfl; intro i hi
      have hia : (i : ℕ) ≠ a := fun e => (ne_of_mem_erase hi) (Fin.ext e)
      apply if_congr _ rfl rfl
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [hrest, prod_factorial d (a + 1) b (by omega) hb, Nat.factorial_succ]
    show ((b - a : ℕ) : ℝ) * _ = _
    rw [show b - a = d + 1 by omega]; push_cast; ring

def Vc (lam : Fin N → ℕ) (c : ℕ) : Finset (Fin N) :=
  univ.filter (fun i : Fin N => (i : ℕ) < colLen lam c)

def Sc (lam : Fin N → ℕ) (c : ℕ) : Finset (Fin N → Fin N) :=
  univ.filter (fun a => CGood (colLen lam c) 0 id 0 (Vc lam c) a)

def hkc (α : ℝ) (lam : Fin N → ℕ) (c : ℕ) (i : Fin N) : ℝ :=
  hk α (etaExt lam) (Fin.castAdd N i, c + 1)

def Fc (α : ℝ) (lam : Fin N → ℕ) (c : ℕ) (a b : Fin N → Fin N) : ℝ :=
  if CGood (colLen lam c) (colLen lam (c + 1)) b 0 (Vc lam c) a then
    CWt (colLen lam (c + 1)) b (hkc α lam c) 0 a else 0

def Cc (α : ℝ) (lam : Fin N → ℕ) (c : ℕ) : ℝ :=
  (∏ i : Fin N, if 0 ≤ (i : ℕ) ∧ (i : ℕ) < colLen lam (c + 1) then
    hkc α lam c i + ((colLen lam c - colLen lam (c + 1) : ℕ) : ℝ) else 1) *
    ((colLen lam c - max 0 (colLen lam (c + 1))).factorial : ℝ)

variable {α : ℝ}


lemma card_Vc (c : ℕ) : (Vc lam c).card = colLen lam c := card_lt_val _ (colLen_le lam c)

lemma mem_Sc_of {l' : ℕ} {τ : Fin N → Fin N} {c : ℕ} {a : Fin N → Fin N}
    (h : CGood (colLen lam c) l' τ 0 (Vc lam c) a) : a ∈ Sc lam c := by
  unfold Sc
  refine mem_filter.mpr ⟨mem_univ _, h.1, h.2.1, h.2.2.1, fun i' i _ _ hi => ?_⟩
  exact absurd hi (Nat.not_lt_zero _)

lemma sum_Fc (c : ℕ) (b : Fin N → Fin N) (hb : b ∈ Sc lam (c + 1)) :
    ∑ a, Fc α lam c a b = Cc α lam c := by
  unfold Fc Cc
  have hb' := (mem_filter.mp hb).2
  apply count (colLen lam c) (colLen lam (c + 1)) b (hkc α lam c) (colLen lam c) 0 (by omega)
    (colLen_anti lam (Nat.le_succ c)) (colLen_le lam c) (Vc lam c) (card_Vc c)
  · intro i _ hi
    have := hb'.2.1 i (Nat.zero_le _) hi
    simp only [Vc, mem_filter, mem_univ, true_and] at this ⊢
    exact lt_of_lt_of_le this (colLen_anti lam (Nat.le_succ c))
  · intro i j _ hi _ hj e
    exact hb'.2.2.1 i j (Nat.zero_le _) hi (Nat.zero_le _) hj e

lemma card_Sc (c : ℕ) : ((Sc lam c).card : ℝ) = ((colLen lam c).factorial : ℝ) := by
  have h := count (R := ℝ) (colLen lam c) 0 id (fun _ => (0 : ℝ)) (colLen lam c) 0 (by omega)
    (Nat.zero_le _) (colLen_le lam c) (Vc lam c) (card_Vc c)
    (fun i _ hi => absurd hi (Nat.not_lt_zero _)) (fun i j _ hi => absurd hi (Nat.not_lt_zero _))
  have hw : ∀ a, CWt (N := N) 0 id (fun _ => (0 : ℝ)) 0 a = 1 := fun a =>
    prod_eq_one (fun i _ => if_neg (fun h' => Nat.not_lt_zero _ h'.2.1))
  simp only [hw] at h
  rw [prod_eq_one (fun i _ => if_neg (fun h' => Nat.not_lt_zero _ h'.2)), one_mul,
    max_self, Nat.sub_zero] at h
  rw [← h, sum_boole]
  rfl

lemma Cc_eq (hlam : Antitone lam) (c : ℕ) :
    Cc α lam c = ∏ i : Fin N, if (i : ℕ) < colLen lam c then lowerHook α lam i c else 1 := by
  unfold Cc
  have hle : colLen lam (c + 1) ≤ colLen lam c := colLen_anti lam (Nat.le_succ c)
  have hN := colLen_le lam c
  rw [max_eq_right (Nat.zero_le _)]
  rw [← prod_factorial (colLen lam c - colLen lam (c + 1)) (colLen lam (c + 1)) (colLen lam c)
    (by omega) hN, ← prod_mul_distrib]
  apply prod_congr rfl; intro i _
  by_cases h1 : (i : ℕ) < colLen lam (c + 1)
  · have hc1 : c + 1 < lam i := (lt_colLen_iff hlam _ _).mp h1
    have hi2 : (i : ℕ) < colLen lam c := lt_of_lt_of_le h1 hle
    rw [if_pos (show 0 ≤ (i : ℕ) ∧ (i : ℕ) < colLen lam (c + 1) from ⟨Nat.zero_le _, h1⟩),
      if_neg (show ¬ (colLen lam (c + 1) ≤ (i : ℕ) ∧ (i : ℕ) < colLen lam c) by omega), mul_one,
      if_pos hi2]
    unfold hkc lowerHook
    rw [hk_antitone α hlam i (c + 1) hc1]
    have e : ((colLen lam (c + 1) - (i : ℕ) : ℕ) : ℝ) + ((colLen lam c - colLen lam (c + 1) : ℕ) : ℝ)
        = ((colLen lam c - (i : ℕ) : ℕ) : ℝ) := by
      rw [← Nat.cast_add]; congr 1; omega
    push_cast
    linarith
  · rw [if_neg (show ¬ (0 ≤ (i : ℕ) ∧ (i : ℕ) < colLen lam (c + 1)) from fun h' => h1 h'.2), one_mul]
    by_cases h2 : (i : ℕ) < colLen lam c
    · rw [if_pos (show colLen lam (c + 1) ≤ (i : ℕ) ∧ (i : ℕ) < colLen lam c by omega), if_pos h2]
      have hc : c < lam i := (lt_colLen_iff hlam _ _).mp h2
      have hc1 : ¬ c + 1 < lam i := fun h' => h1 ((lt_colLen_iff hlam _ _).mpr h')
      have hli : (lam i : ℝ) = c + 1 := by
        have : lam i = c + 1 := by omega
        rw [this]; push_cast; ring
      unfold lowerHook
      rw [hli]; ring
    · rw [if_neg (show ¬ (colLen lam (c + 1) ≤ (i : ℕ) ∧ (i : ℕ) < colLen lam c) from fun h' => h2 h'.2),
        if_neg h2]

end

end KSJ
end

-- ===== module W21d =====
section
/-! W21d (wCK): tableaux of content `λ` ↔ tuples of column orderings; Lemma N. -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {N : ℕ} [NeZero N] {lam : Fin N → ℕ}

def Psi (L' : ℕ) (T : Box (etaExt lam) → Fin (N + N)) : Fin (L' + 1) → Fin N → Fin N :=
  fun c r => if h : (c : ℕ) < lam r then unY (T ⟨(Fin.castAdd N r, c), box_castAdd h⟩) else r

def Phi' (L' : ℕ) (hL : ∀ r, lam r ≤ L' + 1) (w : Fin (L' + 1) → Fin N → Fin N) :
    Box (etaExt lam) → Fin (N + N) :=
  fun s => Fin.natAdd N (w ⟨s.1.2, lt_of_lt_of_le (lam_row s) (hL _)⟩ ⟨s.1.1, box_row_lt s.2⟩)

def GoodT (lam : Fin N → ℕ) (T : Box (etaExt lam) → Fin (N + N)) : Prop :=
  Adm0 (etaExt lam) T ∧ InY T ∧ cnt T = Finsupp.equivFunOnFinite.symm lam

def GoodW (lam : Fin N → ℕ) (L' : ℕ) (w : Fin (L' + 1) → Fin N → Fin N) : Prop :=
  (∀ c : Fin (L' + 1), w c ∈ Sc lam c) ∧
  (∀ c : Fin L', ∀ i' i : Fin N, 0 ≤ (i' : ℕ) → i' < i → (i : ℕ) < colLen lam (c + 1) →
    w c.castSucc i' ≠ w c.succ i)

def GW (α : ℝ) (lam : Fin N → ℕ) (L' : ℕ) (w : Fin (L' + 1) → Fin N → Fin N) : ℝ :=
  (∏ c : Fin L', Fc α lam (0 + c) (w c.castSucc) (w c.succ)) *
    (if w (Fin.last L') ∈ Sc lam (0 + L') then 1 else 0)

lemma ext_eq_of_box {T : Box (etaExt lam) → Fin (N + N)} {p : Fin (N + N) × ℕ}
    (hp : IsBox (etaExt lam) p) : ext T p = T ⟨p, hp⟩ := by
  unfold ext; rw [dif_pos hp]

lemma GW_eq_zero (α : ℝ) (L' : ℕ) (w : Fin (L' + 1) → Fin N → Fin N) (hw : ¬ GoodW lam L' w) :
    GW α lam L' w = 0 := by
  unfold GW
  by_contra hne
  apply hw
  have hprod := left_ne_zero_of_mul hne
  have hlast := right_ne_zero_of_mul hne
  have hF : ∀ c : Fin L', CGood (colLen lam c) (colLen lam (c + 1)) (w c.succ) 0 (Vc lam c)
      (w c.castSucc) := by
    intro c
    by_contra hc
    apply hprod
    apply prod_eq_zero (mem_univ c)
    unfold Fc
    rw [zero_add, if_neg hc]
  refine ⟨fun c => ?_, fun c i' i h0 h1 h2 => (hF c).2.2.2 i' i h0 h1 h2⟩
  induction c using Fin.lastCases with
  | last =>
    by_contra hc
    apply hlast
    rw [zero_add, if_neg (by rwa [Fin.val_last] at hc)]
  | cast c =>
    have := mem_Sc_of (hF c)
    simpa using this

lemma GW_eq (α : ℝ) (L' : ℕ) (w : Fin (L' + 1) → Fin N → Fin N) (hw : GoodW lam L' w) :
    GW α lam L' w = ∏ c : Fin L', CWt (colLen lam (c + 1)) (w c.succ) (hkc α lam c) 0
      (w c.castSucc) := by
  unfold GW
  rw [zero_add, if_pos (by simpa using hw.1 (Fin.last L')), mul_one]
  apply prod_congr rfl; intro c _
  unfold Fc
  rw [zero_add, if_pos]
  have h1 := (mem_filter.mp (hw.1 c.castSucc)).2
  simp only [Fin.val_castSucc] at h1
  exact ⟨h1.1, h1.2.1, h1.2.2.1, fun i' i h0 hi hi' => hw.2 c i' i h0 hi hi'⟩

lemma colLen_le_iff (hlam : Antitone lam) (c : ℕ) (r : Fin N) :
    colLen lam c ≤ (r : ℕ) ↔ ¬ c < lam r := by
  rw [← lt_colLen_iff hlam]; omega

theorem GoodT_Psi (hlam : Antitone lam) (L' : ℕ) {T : Box (etaExt lam) → Fin (N + N)}
    (hT : GoodT lam T) : GoodW lam L' (Psi L' T) := by
  obtain ⟨hA, hY, hc⟩ := hT
  have hc' : ∀ t, cnt T t = lam t := fun t => by rw [hc]; rfl
  refine ⟨fun c => ?_, fun c i' i _ hii hi => ?_⟩
  · unfold Sc
    refine mem_filter.mpr ⟨mem_univ _, fun r hr => ?_, fun r _ hr => ?_, fun r r' _ hr _ hr' e => ?_,
      fun i' i _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
    · unfold Psi
      rw [dif_neg]
      rcases hr with hr | hr
      · exact absurd hr (Nat.not_lt_zero _)
      · exact (colLen_le_iff hlam _ r).mp hr
    · have h1 : (c : ℕ) < lam r := (lt_colLen_iff hlam _ r).mp hr
      unfold Psi; rw [dif_pos h1]
      unfold Vc
      rw [← colF_eq_of_cnt hlam hA hY hc' c]
      unfold colF
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    · have h1 : (c : ℕ) < lam r := (lt_colLen_iff hlam _ r).mp hr
      have h2 : (c : ℕ) < lam r' := (lt_colLen_iff hlam _ r').mp hr'
      unfold Psi at e; rw [dif_pos h1, dif_pos h2] at e
      have e2 := congrArg (Fin.natAdd N) e
      rw [natAdd_unY (hY _), natAdd_unY (hY _)] at e2
      have := eq_of_col (T := T) hA (s := ⟨(Fin.castAdd N r, (c : ℕ)), box_castAdd h1⟩)
        (s' := ⟨(Fin.castAdd N r', (c : ℕ)), box_castAdd h2⟩) rfl e2
      have := congrArg (fun s : Box (etaExt lam) => (s.1.1 : ℕ)) this
      simp only [Fin.val_castAdd] at this
      exact Fin.ext this
  · have hi1 : (c.succ : ℕ) < lam i := by
      rw [Fin.val_succ]; exact (lt_colLen_iff hlam _ i).mp hi
    have hi0 : (c.castSucc : ℕ) < lam i' := by
      rw [Fin.val_castSucc]
      have : (i' : ℕ) < colLen lam c := lt_of_lt_of_le (lt_trans (Fin.lt_def.mp hii) hi)
        (colLen_anti lam (Nat.le_succ c))
      exact (lt_colLen_iff hlam _ i').mp this
    unfold Psi; rw [dif_pos hi0, dif_pos hi1]
    intro e
    have e2 := congrArg (Fin.natAdd N) e
    rw [natAdd_unY (hY _), natAdd_unY (hY _)] at e2
    have hp := box_castAdd hi1
    have hq := box_castAdd hi0
    apply hA.2.1 (Fin.castAdd N i, (c.succ : ℕ)) (Fin.castAdd N i', (c.castSucc : ℕ)) hp hq
      (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hii)) (by simp)
    rw [ext_eq_of_box hp, ext_eq_of_box hq]
    exact e2.symm

theorem GoodW_Phi (hlam : Antitone lam) (L' : ℕ) (hL : ∀ r, lam r ≤ L' + 1)
    {w : Fin (L' + 1) → Fin N → Fin N} (hw : GoodW lam L' w) : GoodT lam (Phi' L' hL w) := by
  have hcol : ∀ s : Box (etaExt lam), (s.1.1 : ℕ) < colLen lam s.1.2 := fun s =>
    (lt_colLen_iff hlam _ ⟨s.1.1, box_row_lt s.2⟩).mpr (lam_row s)
  have hA : Adm0 (etaExt lam) (Phi' L' hL w) := by
    refine ⟨fun p q hp hq hpq h2 => ?_, fun p q hp hq h1 h2 => ?_, fun p hp _ => ?_⟩
    · rw [ext_eq_of_box hp, ext_eq_of_box hq]
      unfold Phi'
      intro e
      have e1 := natAdd_inj e
      simp only at e1
      have hidx : (⟨p.2, lt_of_lt_of_le (lam_row ⟨p, hp⟩) (hL _)⟩ : Fin (L' + 1)) =
          ⟨q.2, lt_of_lt_of_le (lam_row ⟨q, hq⟩) (hL _)⟩ := Fin.ext h2
      rw [hidx] at e1
      have hg := (mem_filter.mp (hw.1 ⟨q.2, lt_of_lt_of_le (lam_row ⟨q, hq⟩) (hL _)⟩)).2
      have := hg.2.2.1 ⟨p.1, box_row_lt hp⟩ ⟨q.1, box_row_lt hq⟩ (Nat.zero_le _)
        (by show (p.1 : ℕ) < colLen lam q.2; rw [← h2]; exact hcol ⟨p, hp⟩) (Nat.zero_le _)
        (hcol ⟨q, hq⟩) e1
      apply hpq
      exact Prod.ext (Fin.ext (by have h' := congrArg (fun x : Fin N => (x : ℕ)) this; simpa using h')) h2
    · rw [ext_eq_of_box hp, ext_eq_of_box hq]
      unfold Phi'
      intro e
      have e1 := natAdd_inj e
      simp only at e1
      have hq2 : q.2 < L' := by
        have := lt_of_lt_of_le (lam_row ⟨p, hp⟩) (hL _); simp only at this; omega
      have hidxp : (⟨p.2, lt_of_lt_of_le (lam_row ⟨p, hp⟩) (hL _)⟩ : Fin (L' + 1)) =
          (⟨q.2, hq2⟩ : Fin L').succ := Fin.ext (by simp; omega)
      have hidxq : (⟨q.2, lt_of_lt_of_le (lam_row ⟨q, hq⟩) (hL _)⟩ : Fin (L' + 1)) =
          (⟨q.2, hq2⟩ : Fin L').castSucc := Fin.ext rfl
      rw [hidxp, hidxq] at e1
      apply hw.2 ⟨q.2, hq2⟩ ⟨q.1, box_row_lt hq⟩ ⟨p.1, box_row_lt hp⟩ (Nat.zero_le _)
        (Fin.lt_def.mpr (Fin.lt_def.mp h1))
        (by show (p.1 : ℕ) < colLen lam (q.2 + 1); rw [h2]; exact hcol ⟨p, hp⟩)
      exact e1.symm
    · rw [ext_eq_of_box hp, Fin.le_def]
      unfold Phi'
      rw [Fin.val_natAdd]
      have := box_row_lt hp
      omega
  have hY : InY (Phi' L' hL w) := fun s => by unfold Phi'; rw [Fin.val_natAdd]; omega
  refine ⟨hA, hY, ?_⟩
  have hcolF : ∀ c, colF (Phi' L' hL w) c = Vc lam c := by
    intro c
    apply eq_of_subset_of_card_le
    · intro t ht
      unfold colF at ht
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
      have hs2 := (mem_filter.mp hs).2
      unfold Phi'
      rw [unY_natAdd]
      have hg := (mem_filter.mp (hw.1 ⟨s.1.2, lt_of_lt_of_le (lam_row s) (hL _)⟩)).2
      have := hg.2.1 ⟨s.1.1, box_row_lt s.2⟩ (Nat.zero_le _) (hcol s)
      unfold Vc at this ⊢
      simp only [mem_filter, mem_univ, true_and] at this ⊢
      rw [← hs2]; exact this
    · rw [card_colF hA hY, card_col_eq, card_Vc]
  ext t
  rw [cnt_eq_card_cols hA hY (L' + 1) hL t]
  rw [show (range (L' + 1)).filter (fun c => t ∈ colF (Phi' L' hL w) c) =
    (range (L' + 1)).filter (fun c => (t : ℕ) < colLen lam c) from
      filter_congr (fun c _ => by rw [hcolF]; simp [Vc])]
  rw [card_cols_lt lam hlam (L' + 1) hL t]
  rfl

end

end KSJ
end

-- ===== module W21e =====
section
/-! W21e (wCK): Lemma N: `[y^λ] J^KS_λ = c_λ` (lower hook product). -/

open MvPolynomial Finset

namespace KSJ

noncomputable section

open Classical

variable {N : ℕ} [NeZero N] {lam : Fin N → ℕ}

theorem sum_good_eq (α : ℝ) (hlam : Antitone lam) (L' : ℕ) (hL : ∀ r, lam r ≤ L' + 1) :
    (∑ T : Box (etaExt lam) → Fin (N + N), if GoodT lam T then wt α (etaExt lam) T else 0) =
      ∑ w : Fin (L' + 1) → Fin N → Fin N, GW α lam L' w := by
  rw [← sum_filter, ← sum_filter_of_ne (p := GoodW lam L')
    (fun w _ hw => by_contra (fun h => hw (GW_eq_zero α L' w h)))]
  apply sum_nbij' (Psi L') (Phi' L' hL)
  · intro T hT; exact mem_filter.mpr ⟨mem_univ _, GoodT_Psi hlam L' (mem_filter.mp hT).2⟩
  · intro w hw; exact mem_filter.mpr ⟨mem_univ _, GoodW_Phi hlam L' hL (mem_filter.mp hw).2⟩
  · intro T hT
    have hY := (mem_filter.mp hT).2.2.1
    funext s
    unfold Phi' Psi
    rw [dif_pos (lam_row s)]
    have hs : (⟨(Fin.castAdd N ⟨s.1.1, box_row_lt s.2⟩, s.1.2), box_castAdd (lam_row s)⟩ :
        Box (etaExt lam)) = s := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
    rw [hs, natAdd_unY (hY s)]
  · intro w hw
    have hw' := (mem_filter.mp hw).2
    funext c r
    unfold Psi
    split_ifs with h
    · unfold Phi'
      rw [unY_natAdd]
      congr 1 <;> exact Fin.ext rfl
    · have hg := (mem_filter.mp (hw'.1 c)).2
      exact (hg.1 r (Or.inr ((colLen_le_iff hlam _ r).mpr h))).symm
  · intro T hT
    have hT' := (mem_filter.mp hT).2
    rw [GW_eq α L' _ (GoodT_Psi hlam L' hT')]
    obtain ⟨hA, hY, hc⟩ := hT'
    have key : ∀ s : Box (etaExt lam),
        (if Crit0 (etaExt lam) T s.1 then hk α (etaExt lam) s.1 else 1) =
        (if Crit0 (etaExt lam) T (Fin.castAdd N ⟨s.1.1, box_row_lt s.2⟩, s.1.2) then
          hk α (etaExt lam) (Fin.castAdd N ⟨s.1.1, box_row_lt s.2⟩, s.1.2) else 1) := by
      intro s
      have e : s.1 = (Fin.castAdd N ⟨s.1.1, box_row_lt s.2⟩, s.1.2) := Prod.ext (Fin.ext rfl) rfl
      rw [← e]
    unfold wt
    rw [prod_congr rfl (fun s _ => key s), prod_box hlam (fun (i : Fin N) (c : ℕ) =>
      if Crit0 (etaExt lam) T (Fin.castAdd N i, c) then hk α (etaExt lam) (Fin.castAdd N i, c) else 1)
      (L' + 1) hL, prod_range_succ']
    have h0 : (∏ i : Fin N, if (i : ℕ) < colLen lam 0 then
        (if Crit0 (etaExt lam) T (Fin.castAdd N i, 0) then hk α (etaExt lam) (Fin.castAdd N i, 0)
          else 1) else 1) = 1 := by
      apply prod_eq_one; intro i _
      split_ifs with h1 h2
      · exfalso
        have hb := box_castAdd ((lt_colLen_iff hlam _ i).mp h1)
        unfold Crit0 at h2
        rw [if_pos rfl, ext_eq_of_box hb] at h2
        have := hY ⟨_, hb⟩
        rw [h2, Fin.val_castAdd] at this
        exact absurd this (not_le.mpr i.isLt)
      · rfl
      · rfl
    rw [h0, mul_one, ← Fin.prod_univ_eq_prod_range]
    apply prod_congr rfl; intro c _
    unfold CWt
    apply prod_congr rfl; intro i _
    by_cases hi : (i : ℕ) < colLen lam (c + 1)
    · have hc1 : (c : ℕ) + 1 < lam i := (lt_colLen_iff hlam _ i).mp hi
      have hc0 : (c : ℕ) < lam i := by omega
      have hb1 := box_castAdd hc1
      have hb0 := box_castAdd hc0
      rw [if_pos hi]
      have hcr : Crit0 (etaExt lam) T (Fin.castAdd N i, (c : ℕ) + 1) ↔
          Psi L' T c.castSucc i = Psi L' T c.succ i := by
        unfold Crit0
        rw [if_neg (Nat.succ_ne_zero _)]
        simp only [Nat.add_sub_cancel]
        rw [ext_eq_of_box hb1, ext_eq_of_box hb0]
        unfold Psi
        rw [dif_pos (show ((c.castSucc : Fin (L' + 1)) : ℕ) < lam i from hc0),
          dif_pos (show ((c.succ : Fin (L' + 1)) : ℕ) < lam i from hc1)]
        show T ⟨(Fin.castAdd N i, (c : ℕ) + 1), hb1⟩ = T ⟨(Fin.castAdd N i, (c : ℕ)), hb0⟩ ↔
          unY (T ⟨(Fin.castAdd N i, (c : ℕ)), hb0⟩) = unY (T ⟨(Fin.castAdd N i, (c : ℕ) + 1), hb1⟩)
        constructor
        · intro e; rw [e]
        · intro e
          have e2 := congrArg (Fin.natAdd N) e
          rw [natAdd_unY (hY _), natAdd_unY (hY _)] at e2
          exact e2.symm
      by_cases hcp : Psi L' T c.castSucc i = Psi L' T c.succ i
      · rw [if_pos (hcr.mpr hcp), if_pos ⟨Nat.zero_le _, hi, hcp⟩]; rfl
      · rw [if_neg (fun h' => hcp (hcr.mp h')), if_neg (fun h' => hcp h'.2.2)]
    · rw [if_neg hi, if_neg (fun h' => hi h'.2.1)]

/-- **Lemma N** (normalisation of the Knop–Sahi formula). -/
theorem lemmaN (α : ℝ) (hlam : Antitone lam) (hne : lam ⟨0, NeZero.pos N⟩ ≠ 0) :
    (JKS α lam).coeff (Finsupp.equivFunOnFinite.symm lam) = cKS α lam := by
  set L' := lam ⟨0, NeZero.pos N⟩ - 1 with hL'
  have hL : ∀ r, lam r ≤ L' + 1 := fun r => by
    have := hlam (show (⟨0, NeZero.pos N⟩ : Fin N) ≤ r from Fin.le_def.mpr (Nat.zero_le _))
    omega
  rw [coeff_JKS]
  have hgood : (∑ T : Box (etaExt lam) → Fin (N + N), if Adm0 (etaExt lam) T ∧ InY T ∧
      cnt T = Finsupp.equivFunOnFinite.symm lam then wt α (etaExt lam) T else 0) =
      ∑ T : Box (etaExt lam) → Fin (N + N), if GoodT lam T then wt α (etaExt lam) T else 0 := by
    apply sum_congr rfl; intro T _
    by_cases h : Adm0 (etaExt lam) T ∧ InY T ∧ cnt T = Finsupp.equivFunOnFinite.symm lam
    · rw [if_pos h, if_pos (show GoodT lam T from h)]
    · rw [if_neg h, if_neg (show ¬ GoodT lam T from h)]
  rw [hgood, sum_good_eq α hlam L' hL]
  have htr := transfer (Sc lam) (Fc α lam) (Cc α lam) (fun c b hb => sum_Fc c b hb)
    (fun c a b ha => by
      unfold Fc; rw [if_neg]; intro h; exact ha (mem_Sc_of h)) L' 0
  unfold GW
  rw [htr, card_Sc]
  unfold cKS
  rw [prod_box hlam _ (L' + 1) hL, prod_range_succ]
  congr 1
  · rw [← Fin.prod_univ_eq_prod_range]
    apply prod_congr rfl; intro c _
    rw [zero_add, Cc_eq hlam]
  · rw [zero_add]
    have hN := colLen_le lam L'
    rw [← prod_factorial (colLen lam L') 0 (colLen lam L') (by omega) hN]
    apply prod_congr rfl; intro i _
    by_cases hi : (i : ℕ) < colLen lam L'
    · rw [if_pos ⟨Nat.zero_le _, hi⟩, if_pos hi]
      have h1 : L' < lam i := (lt_colLen_iff hlam _ i).mp hi
      have h2 : lam i = L' + 1 := le_antisymm (hL i) h1
      unfold lowerHook
      rw [h2]; push_cast; ring
    · rw [if_neg (fun h' => hi h'.2), if_neg hi]

end

end KSJ
end

-- ===== module J1 =====
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/83770bd1d4ed07e22953e50a4902f3acf5dcdc02/proofs/mo-417959.lean (via LTS Wiki)
section
open Mo417959Defs
open scoped BigOperators

namespace Mo417959Proof

noncomputable def toFinsupp {N : ℕ} (f : Fin N → ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm f

@[simp]
lemma toFinsupp_apply {N : ℕ} (f : Fin N → ℕ) (i : Fin N) :
    toFinsupp f i = f i := rfl

lemma toFinsupp_injective {N : ℕ} : Function.Injective (@toFinsupp N) :=
  Finsupp.equivFunOnFinite.symm.injective

lemma toFinsupp_comp_perm {N : ℕ} (f : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    toFinsupp (fun i => f (σ i)) = (toFinsupp f).equivMapDomain σ.symm := by
  ext i
  simp [toFinsupp, Finsupp.equivMapDomain_apply]

lemma eval_smul_real {N : ℕ} (x : Fin N → ℝ) (c : ℝ) (P : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.eval x (c • P) = c * MvPolynomial.eval x P := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

lemma pderiv_smul_real {N : ℕ} (i : Fin N) (c : ℝ) (P : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.pderiv i (c • P) = c • MvPolynomial.pderiv i P := by
  rw [MvPolynomial.smul_eq_C_mul, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero,
    add_zero, MvPolynomial.smul_eq_C_mul, smul_eq_mul]

/-! ### Section 1: Partitions, sorting, orbits, and monomial symmetric polynomials -/

noncomputable def orbit {N : ℕ} (lam : Fin N → ℕ) : Finset (Fin N →₀ ℕ) :=
  (Finset.univ : Finset (Equiv.Perm (Fin N))).image
    (fun (σ : Equiv.Perm (Fin N)) => toFinsupp (fun i => lam (σ i)))

lemma monomialSym_eq_sum_orbit {N : ℕ} (lam : Fin N → ℕ) :
    monomialSym lam = ∑ β ∈ orbit lam, MvPolynomial.monomial β (1 : ℝ) := rfl

lemma mem_orbit_iff {N : ℕ} (lam : Fin N → ℕ) (β : Fin N →₀ ℕ) :
    β ∈ orbit lam ↔ ∃ σ : Equiv.Perm (Fin N), toFinsupp (fun i => lam (σ i)) = β := by
  simp [orbit]

lemma toFinsupp_mem_orbit {N : ℕ} (lam : Fin N → ℕ) :
    toFinsupp lam ∈ orbit lam :=
  (mem_orbit_iff lam _).2 ⟨1, rfl⟩

lemma orbit_perm_closed {N : ℕ} {lam : Fin N → ℕ} {β : Fin N →₀ ℕ}
    (hβ : β ∈ orbit lam) (τ : Equiv.Perm (Fin N)) :
    toFinsupp (fun i => β (τ i)) ∈ orbit lam := by
  rcases (mem_orbit_iff lam β).1 hβ with ⟨σ, rfl⟩
  exact (mem_orbit_iff lam _).2 ⟨τ.trans σ, by ext i; simp⟩

def sortPerm {N : ℕ} (β : Fin N → ℕ) : Equiv.Perm (Fin N) :=
  Fin.revPerm.trans (Tuple.sort β)

def sortDesc {N : ℕ} (β : Fin N → ℕ) : Fin N → ℕ :=
  fun i => β (sortPerm β i)

lemma isPartition_sortDesc {N : ℕ} (β : Fin N → ℕ) : IsPartition (sortDesc β) := by
  intro i j hij
  exact Tuple.monotone_sort β (Fin.rev_le_rev.2 hij)

lemma toFinsupp_mem_orbit_sortDesc {N : ℕ} (β : Fin N → ℕ) :
    toFinsupp β ∈ orbit (sortDesc β) := by
  rw [mem_orbit_iff]
  refine ⟨(sortPerm β).symm, ?_⟩
  ext i
  simp [sortDesc]

lemma card_filter_le_iff {N : ℕ} {μ : Fin N → ℕ} (hμ : IsPartition μ)
    (c : ℕ) (i : Fin N) :
    c ≤ μ i ↔ (i : ℕ) < (Finset.univ.filter (fun j : Fin N => c ≤ μ j)).card := by
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin N => (j : ℕ) ≤ (i : ℕ)) ⊆
        Finset.univ.filter (fun j : Fin N => c ≤ μ j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hi.trans (hμ (show j ≤ i from hj))
    have hcard : (Finset.univ.filter (fun j : Fin N => (j : ℕ) ≤ (i : ℕ))).card = (i : ℕ) + 1 := by
      have : Finset.univ.filter (fun j : Fin N => (j : ℕ) ≤ (i : ℕ)) = Finset.Iic i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
      rw [this, Fin.card_Iic]
    have hle := Finset.card_le_card hsub
    omega
  · intro hlt
    by_contra hnot
    have hsub : Finset.univ.filter (fun j : Fin N => c ≤ μ j) ⊆
        Finset.univ.filter (fun j : Fin N => (j : ℕ) < (i : ℕ)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      have hij : i ≤ j := Fin.le_def.2 (Nat.le_of_not_lt hge)
      exact hnot (hj.trans (hμ hij))
    have hcard : (Finset.univ.filter (fun j : Fin N => (j : ℕ) < (i : ℕ))).card = (i : ℕ) := by
      have : Finset.univ.filter (fun j : Fin N => (j : ℕ) < (i : ℕ)) = Finset.Iio i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
      rw [this, Fin.card_Iio]
    have hle := Finset.card_le_card hsub
    omega

lemma eq_of_isPartition_perm {N : ℕ} {μ ν : Fin N → ℕ}
    (hμ : IsPartition μ) (hν : IsPartition ν)
    (σ : Equiv.Perm (Fin N)) (h : ∀ i, μ i = ν (σ i)) : μ = ν := by
  funext i
  apply le_antisymm
  · have hcard : (Finset.univ.filter (fun j : Fin N => μ i ≤ μ j)).card =
        (Finset.univ.filter (fun j : Fin N => μ i ≤ ν j)).card := by
      refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rwa [← h j]
      · intro j₁ _ j₂ _ heq; exact σ.injective heq
      · intro k hk
        refine ⟨σ.symm k, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa [h] using hk
    rw [card_filter_le_iff hν (μ i) i, ← hcard, ← card_filter_le_iff hμ (μ i) i]
  · have hcard : (Finset.univ.filter (fun j : Fin N => ν i ≤ μ j)).card =
        (Finset.univ.filter (fun j : Fin N => ν i ≤ ν j)).card := by
      refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rwa [← h j]
      · intro j₁ _ j₂ _ heq; exact σ.injective heq
      · intro k hk
        refine ⟨σ.symm k, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa [h] using hk
    rw [card_filter_le_iff hμ (ν i) i, hcard, ← card_filter_le_iff hν (ν i) i]

lemma sortDesc_eq_of_mem_orbit {N : ℕ} {μ : Fin N → ℕ} {β : Fin N →₀ ℕ}
    (hμ : IsPartition μ) (hβ : β ∈ orbit μ) : sortDesc (fun i => β i) = μ := by
  rcases (mem_orbit_iff μ β).1 hβ with ⟨σ, rfl⟩
  apply eq_of_isPartition_perm (isPartition_sortDesc _) hμ ((sortPerm (fun i => μ (σ i))).trans σ)
  intro i
  simp [sortDesc]

lemma mem_orbit_iff_sortDesc_eq {N : ℕ} {μ : Fin N → ℕ} (hμ : IsPartition μ)
    (β : Fin N →₀ ℕ) : β ∈ orbit μ ↔ sortDesc (fun i => β i) = μ := by
  constructor
  · exact sortDesc_eq_of_mem_orbit hμ
  · intro h
    have hm := toFinsupp_mem_orbit_sortDesc (fun i => β i)
    rw [h] at hm
    convert hm using 1
    ext i; rfl

lemma coeff_monomialSym {N : ℕ} (lam : Fin N → ℕ) (β : Fin N →₀ ℕ) :
    (monomialSym lam).coeff β = if β ∈ orbit lam then 1 else 0 := by
  rw [monomialSym_eq_sum_orbit, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases h : β ∈ orbit lam
  · rw [if_pos h, Finset.sum_eq_single β]
    · simp
    · intro b _ hb; simp [hb]
    · intro hnot; exact absurd h hnot
  · rw [if_neg h, Finset.sum_eq_zero]
    intro b hb
    have : b ≠ β := fun heq => h (heq ▸ hb)
    simp [this]

lemma coeff_monomialSym_partition {N : ℕ} {μ ν : Fin N → ℕ}
    (hμ : IsPartition μ) (hν : IsPartition ν) :
    (monomialSym μ).coeff (toFinsupp ν) = if ν = μ then 1 else 0 := by
  have hsort : sortDesc (fun i => toFinsupp ν i) = ν :=
    sortDesc_eq_of_mem_orbit hν (toFinsupp_mem_orbit ν)
  simp only [coeff_monomialSym, mem_orbit_iff_sortDesc_eq hμ, hsort]

lemma rename_monomialSym {N : ℕ} (lam : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    MvPolynomial.rename σ (monomialSym lam) = monomialSym lam := by
  rw [monomialSym_eq_sum_orbit, map_sum]
  refine Finset.sum_bij (fun β _ => toFinsupp (fun i => β (σ.symm i))) ?_ ?_ ?_ ?_
  · intro β hβ
    exact orbit_perm_closed hβ σ.symm
  · intro β₁ _ β₂ _ heq
    ext i
    have := congrArg (fun f : Fin N →₀ ℕ => f (σ i)) heq
    simpa using this
  · intro γ hγ
    refine ⟨toFinsupp (fun i => γ (σ i)), orbit_perm_closed hγ σ, ?_⟩
    ext i; simp
  · intro β _
    rw [MvPolynomial.rename_monomial]
    apply congrArg (fun s => MvPolynomial.monomial s (1 : ℝ))
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    rfl

lemma coeff_rename_perm {N : ℕ} (F : MvPolynomial (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) (β : Fin N →₀ ℕ) :
    (MvPolynomial.rename σ F).coeff (toFinsupp (fun i => β (σ.symm i))) = F.coeff β := by
  have hmap : toFinsupp (fun i => β (σ.symm i)) = Finsupp.mapDomain σ β := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    rfl
  rw [hmap]
  exact MvPolynomial.coeff_rename_mapDomain σ σ.injective F β

/-! ### Section 2: Dominance order, b(λ), b(λ'), and strict monotonicity of eigenvalues -/

lemma dominates_refl {N : ℕ} (lam : Fin N → ℕ) : Dominates lam lam :=
  ⟨rfl, fun _ => le_rfl⟩

lemma dominates_trans {N : ℕ} {a b c : Fin N → ℕ}
    (hab : Dominates a b) (hbc : Dominates b c) : Dominates a c :=
  ⟨hab.1.trans hbc.1, fun k => (hab.2 k).trans (hbc.2 k)⟩

def prefixSum {N : ℕ} (f : Fin N → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin N, if (i : ℕ) < k then f i else 0

def domWeight {N : ℕ} (f : Fin N → ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, prefixSum f k

lemma prefixSum_zero {N : ℕ} (f : Fin N → ℕ) : prefixSum f 0 = 0 := by
  simp [prefixSum]

lemma prefixSum_ge {N : ℕ} (f : Fin N → ℕ) {k : ℕ} (hk : N ≤ k) :
    prefixSum f k = ∑ i : Fin N, f i := by
  simp only [prefixSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [if_pos (lt_of_lt_of_le i.isLt hk)]

lemma prefixSum_succ {N : ℕ} (f : Fin N → ℕ) (i : Fin N) :
    prefixSum f ((i : ℕ) + 1) = prefixSum f (i : ℕ) + f i := by
  simp only [prefixSum]
  have h : ∀ j : Fin N,
      (if (j : ℕ) < (i : ℕ) + 1 then f j else 0) =
      (if (j : ℕ) < (i : ℕ) then f j else 0) + (if j = i then f j else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp
    · have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hji (Fin.ext h)
      have hiff : (j : ℕ) < (i : ℕ) + 1 ↔ (j : ℕ) < (i : ℕ) := by omega
      simp [hji, hiff]
  simp_rw [h, Finset.sum_add_distrib]
  simp

lemma domWeight_le_of_dominates {N : ℕ} {μ lam : Fin N → ℕ}
    (h : Dominates μ lam) : domWeight μ ≤ domWeight lam :=
  Finset.sum_le_sum fun k _ => h.2 k

lemma domWeight_lt_of_dominates_ne {N : ℕ} {μ lam : Fin N → ℕ}
    (h : Dominates μ lam) (hne : μ ≠ lam) : domWeight μ < domWeight lam := by
  have hall : ∀ k ∈ Finset.range N, prefixSum μ k ≤ prefixSum lam k := fun k _ => h.2 k
  suffices hex : ∃ k ∈ Finset.range N, prefixSum μ k < prefixSum lam k by
    exact Finset.sum_lt_sum hall hex
  by_contra hno
  push_neg at hno
  have heq_lt : ∀ k : ℕ, k ≤ N → prefixSum μ k = prefixSum lam k := by
    intro k hk
    by_cases hlt : k < N
    · exact le_antisymm (h.2 k) (hno k (Finset.mem_range.2 hlt))
    · have hkN : k = N := by omega
      subst hkN
      rw [prefixSum_ge μ le_rfl, prefixSum_ge lam le_rfl, h.1]
  apply hne
  funext i
  have h1 := heq_lt (i : ℕ) (le_of_lt i.isLt)
  have h2 := heq_lt ((i : ℕ) + 1) i.isLt
  rw [prefixSum_succ, prefixSum_succ] at h2
  omega

lemma domWeight_eq_linear {N : ℕ} (f : Fin N → ℕ) :
    (domWeight f : ℝ) =
      ((N : ℝ) - 1) * (∑ i : Fin N, (f i : ℝ)) - (partitionB f : ℝ) := by
  have hnat : domWeight f + partitionB f = ∑ i : Fin N, (N - 1) * f i := by
    simp only [domWeight, prefixSum, partitionB]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin N,
        (∑ k ∈ Finset.range N, if (i : ℕ) < k then f i else 0) = (N - 1 - (i : ℕ)) * f i := by
      intro i
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 1
      have hf : (Finset.range N).filter (fun k => (i : ℕ) < k) = Finset.Ioo (i : ℕ) N := by
        ext k; simp [Finset.mem_Ioo, and_comm]
      rw [hf, Nat.card_Ioo]; omega
    simp_rw [hinner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ N - 1 := Nat.le_sub_one_of_lt i.isLt
    rw [← Nat.add_mul, Nat.sub_add_cancel hi]
  cases N with
  | zero => simp [domWeight, partitionB]
  | succ m =>
    have hcast : ((domWeight f + partitionB f : ℕ) : ℝ) =
        ((∑ i : Fin (m + 1), m * f i : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast ⊢
    rw [← Finset.mul_sum] at hcast
    linarith

lemma two_mul_partitionBConj {N : ℕ} (lam : Fin N → ℕ) :
    2 * partitionBConj lam = ∑ i : Fin N, lam i * (lam i - 1) := by
  simp only [partitionBConj]
  have hcard : ∀ k : ℕ,
      k * (Finset.univ.filter (fun i : Fin N => k < lam i)).card =
      ∑ i : Fin N, if k < lam i then k else 0 := by
    intro k
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  simp_rw [hcard]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : lam i ≤ ∑ j : Fin N, lam j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hfilt : (Finset.range (∑ j : Fin N, lam j)).filter (fun k => k < lam i) =
      Finset.range (lam i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hfilt]
  have hsum : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, k = n * (n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases n with
      | zero => simp
      | succ k => simp [Nat.add_sub_cancel]; ring
  exact hsum (lam i)

lemma partitionBConj_cast {N : ℕ} (lam : Fin N → ℕ) :
    (partitionBConj lam : ℝ) =
      ∑ i : Fin N, (lam i : ℝ) * ((lam i : ℝ) - 1) / 2 := by
  have h2 := two_mul_partitionBConj lam
  have hcast : (2 : ℝ) * (partitionBConj lam : ℝ) =
      ∑ i : Fin N, ((lam i * (lam i - 1) : ℕ) : ℝ) := by
    have h1 : ((2 * partitionBConj lam : ℕ) : ℝ) =
        ((∑ i : Fin N, lam i * (lam i - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at h1
    exact h1
  have hterm : ∀ i : Fin N, ((lam i * (lam i - 1) : ℕ) : ℝ) =
      (lam i : ℝ) * ((lam i : ℝ) - 1) := by
    intro i
    cases h : lam i with
    | zero => simp
    | succ k => push_cast; ring
  have h2r : 2 * (partitionBConj lam : ℝ) =
      ∑ i : Fin N, (lam i : ℝ) * ((lam i : ℝ) - 1) := by
    rw [hcast]
    exact Finset.sum_congr rfl fun i _ => hterm i
  rw [← Finset.sum_div]
  linarith

lemma sum_sq_le_of_dominates {N : ℕ} {μ lam : Fin N → ℕ}
    (hμ : IsPartition μ) (hlam : IsPartition lam) (hdom : Dominates μ lam) :
    ∑ i : Fin N, (μ i : ℝ) ^ 2 ≤ ∑ i : Fin N, (lam i : ℝ) ^ 2 := by
  cases N with
  | zero => simp
  | succ m =>
    let w : Fin (m + 1) → ℝ := fun i => (lam i : ℝ) + (μ i : ℝ)
    let d : Fin (m + 1) → ℝ := fun i => (lam i : ℝ) - (μ i : ℝ)
    have hsum_d : ∑ i : Fin (m + 1), d i = 0 := by
      simp only [d, Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin (m + 1), (μ i : ℝ)) = ∑ i : Fin (m + 1), (lam i : ℝ) := by
        exact_mod_cast hdom.1
      linarith
    let wNat : ℕ → ℝ := fun k => if hk : k < m + 1 then w ⟨k, hk⟩ else 0
    have habel : ∑ i : Fin (m + 1), w i * d i =
        ∑ k ∈ Finset.range m,
          (wNat k - wNat (k + 1)) *
            (∑ i : Fin (m + 1), if (i : ℕ) < k + 1 then d i else 0) := by
      have hrhs :
          (∑ k ∈ Finset.range m,
            (wNat k - wNat (k + 1)) *
              (∑ i : Fin (m + 1), if (i : ℕ) < k + 1 then d i else 0)) =
          ∑ i : Fin (m + 1),
            (∑ k ∈ Finset.range m,
              if (i : ℕ) < k + 1 then (wNat k - wNat (k + 1)) else 0) * d i := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      rw [hrhs]
      have htele : ∀ i : Fin (m + 1),
          (∑ k ∈ Finset.range m,
            if (i : ℕ) < k + 1 then (wNat k - wNat (k + 1)) else 0) =
          w i - w ⟨m, by omega⟩ := by
        intro i
        have hfilt : (Finset.range m).filter (fun k => (i : ℕ) < k + 1) =
            Finset.Ico (i : ℕ) m := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [← Finset.sum_filter, hfilt]
        have haux : ∀ a : ℕ, a ≤ m →
            ∑ k ∈ Finset.Ico a m, (wNat k - wNat (k + 1)) = wNat a - wNat m := by
          intro a ha
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ha
          induction t generalizing a with
          | zero =>
            have hma : a = m := by omega
            subst hma; simp
          | succ t ih =>
            have hlt : a < m := by omega
            rw [Finset.sum_eq_sum_Ico_succ_bot hlt, ih (a + 1) (by omega) (by omega)]
            ring
        rw [haux (i : ℕ) (Nat.le_of_lt_succ i.isLt)]
        simp only [wNat, dif_pos i.isLt, dif_pos (Nat.lt_succ_self m), Fin.eta]
      simp_rw [htele, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_d, mul_zero, sub_zero]
    have hnonneg : 0 ≤ ∑ i : Fin (m + 1), w i * d i := by
      rw [habel]
      refine Finset.sum_nonneg fun k hk => mul_nonneg ?_ ?_
      · have hklt : k < m := Finset.mem_range.1 hk
        have hle : (⟨k, by omega⟩ : Fin (m + 1)) ≤ ⟨k + 1, by omega⟩ := by
          simp [Fin.le_def]
        have h1 : (lam ⟨k + 1, by omega⟩ : ℝ) ≤ lam ⟨k, by omega⟩ := by
          exact_mod_cast hlam hle
        have h2 : (μ ⟨k + 1, by omega⟩ : ℝ) ≤ μ ⟨k, by omega⟩ := by
          exact_mod_cast hμ hle
        have hwk : wNat k = w ⟨k, by omega⟩ := dif_pos (by omega)
        have hwk1 : wNat (k + 1) = w ⟨k + 1, by omega⟩ := dif_pos (by omega)
        rw [hwk, hwk1]; simp only [w]; linarith
      · have hle : (prefixSum μ (k + 1) : ℝ) ≤ (prefixSum lam (k + 1) : ℝ) := by
          exact_mod_cast hdom.2 (k + 1)
        have hdiff : (∑ i : Fin (m + 1), if (i : ℕ) < k + 1 then d i else 0) =
            (prefixSum lam (k + 1) : ℝ) - (prefixSum μ (k + 1) : ℝ) := by
          simp only [prefixSum, d]
          push_cast
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        linarith
    have hsq : ∑ i : Fin (m + 1), w i * d i =
        (∑ i : Fin (m + 1), (lam i : ℝ) ^ 2) - ∑ i : Fin (m + 1), (μ i : ℝ) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w, d]; ring
    linarith

lemma partitionBConj_le_of_dominates {N : ℕ} {μ lam : Fin N → ℕ}
    (hμ : IsPartition μ) (hlam : IsPartition lam) (hdom : Dominates μ lam) :
    (partitionBConj μ : ℝ) ≤ (partitionBConj lam : ℝ) := by
  rw [partitionBConj_cast, partitionBConj_cast]
  have hsq := sum_sq_le_of_dominates hμ hlam hdom
  have hsum : (∑ i : Fin N, (μ i : ℝ)) = ∑ i : Fin N, (lam i : ℝ) := by
    exact_mod_cast hdom.1
  have hrew : ∀ f : Fin N → ℕ,
      ∑ i : Fin N, (f i : ℝ) * ((f i : ℝ) - 1) / 2 =
      ((∑ i : Fin N, (f i : ℝ) ^ 2) - ∑ i : Fin N, (f i : ℝ)) / 2 := by
    intro f
    rw [← Finset.sum_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrew, hrew]
  linarith

lemma jackEigenvalue_eq_domWeight {N : ℕ} (α : ℝ) (lam : Fin N → ℕ) :
    jackEigenvalue α lam = α * (partitionBConj lam : ℝ) + (domWeight lam : ℝ) := by
  rw [jackEigenvalue, domWeight_eq_linear]
  ring

lemma jackEigenvalue_lt_of_dominates {N : ℕ} {α : ℝ} (hα : 0 < α)
    {μ lam : Fin N → ℕ} (hμ : IsPartition μ) (hlam : IsPartition lam)
    (hdom : Dominates μ lam) (hne : μ ≠ lam) :
    jackEigenvalue α μ < jackEigenvalue α lam := by
  rw [jackEigenvalue_eq_domWeight, jackEigenvalue_eq_domWeight]
  have h1 : (partitionBConj μ : ℝ) ≤ (partitionBConj lam : ℝ) :=
    partitionBConj_le_of_dominates hμ hlam hdom
  have h2 : (domWeight μ : ℝ) < (domWeight lam : ℝ) := by
    exact_mod_cast domWeight_lt_of_dominates_ne hdom hne
  nlinarith

/-! ### Section 3: Variational characterization of prefix sums and pinch dominance -/

lemma sum_subset_le_prefixSum {N : ℕ} {μ : Fin N → ℕ} (hμ : IsPartition μ)
    (A : Finset (Fin N)) :
    ∑ i ∈ A, μ i ≤ prefixSum μ A.card := by
  let k := A.card
  let I : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => (i : ℕ) < k)
  have hI_sum : ∑ i ∈ I, μ i = prefixSum μ k := by
    simp [I, prefixSum, Finset.sum_filter]
  rw [← hI_sum]
  by_cases hempty : (A \ I).Nonempty
  · obtain ⟨a₀, ha₀⟩ := hempty
    have hklt : k < N := by
      have haI : a₀ ∉ I := (Finset.mem_sdiff.1 ha₀).2
      have hge : k ≤ (a₀ : ℕ) := by
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at haI
        exact haI
      exact lt_of_le_of_lt hge a₀.isLt
    have hI_card : I.card = k := by
      have : I = Finset.Iio ⟨k, hklt⟩ := by ext j; simp [I, Fin.lt_def]
      rw [this, Fin.card_Iio]
    have hcard_eq : (A \ I).card = (I \ A).card := by
      have h1 := Finset.card_sdiff_add_card_inter A I
      have h2 := Finset.card_sdiff_add_card_inter I A
      rw [Finset.inter_comm] at h2
      omega
    let pivot : Fin N := ⟨k, hklt⟩
    have hleft : ∑ a ∈ A \ I, μ a ≤ (A \ I).card * μ pivot := by
      calc ∑ a ∈ A \ I, μ a ≤ ∑ _a ∈ A \ I, μ pivot := by
            refine Finset.sum_le_sum fun a ha => ?_
            have haI : a ∉ I := (Finset.mem_sdiff.1 ha).2
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at haI
            exact hμ (show pivot ≤ a from haI)
        _ = (A \ I).card * μ pivot := by simp
    have hright : (I \ A).card * μ pivot ≤ ∑ b ∈ I \ A, μ b := by
      calc (I \ A).card * μ pivot = ∑ _b ∈ I \ A, μ pivot := by simp
        _ ≤ ∑ b ∈ I \ A, μ b := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hbI : b ∈ I := (Finset.mem_sdiff.1 hb).1
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hbI
            exact hμ (show b ≤ pivot from le_of_lt hbI)
    have hA_split : ∑ i ∈ A, μ i = (∑ i ∈ A \ I, μ i) + ∑ i ∈ A ∩ I, μ i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A I), Finset.sdiff_union_inter]
    have hI_split : ∑ i ∈ I, μ i = (∑ i ∈ I \ A, μ i) + ∑ i ∈ I ∩ A, μ i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I A), Finset.sdiff_union_inter]
    rw [hA_split, hI_split, Finset.inter_comm I A]
    rw [hcard_eq] at hleft
    omega
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact Finset.sum_le_sum_of_subset hempty

noncomputable def pinch {N : ℕ} (β : Fin N →₀ ℕ) (i j : Fin N) (k : ℕ) : Fin N →₀ ℕ :=
  toFinsupp (fun r =>
    if r = i then max (β i) (β j) - k
    else if r = j then min (β i) (β j) + k
    else β r)

lemma dominates_sortDesc_pinch {N : ℕ} {μ : Fin N → ℕ} (hμ : IsPartition μ)
    {β : Fin N →₀ ℕ} (hβ : β ∈ orbit μ) {i j : Fin N} (hij : i ≠ j)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ max (β i) (β j) - min (β i) (β j)) :
    Dominates (sortDesc (fun r => pinch β i j k r)) μ ∧
    sortDesc (fun r => pinch β i j k r) ≠ μ := by
  let γ : Fin N → ℕ := fun r => pinch β i j k r
  let a := max (β i) (β j)
  let b := min (β i) (β j)
  have hba : b ≤ a := min_le_max
  have hka : k ≤ a := by omega
  have hab_sum : a + b = β i + β j := max_add_min (β i) (β j)
  have hγi : γ i = a - k := by simp [γ, pinch, a]
  have hγj : γ j = b + k := by simp [γ, pinch, hij.symm, b]
  have hγother : ∀ r, r ≠ i → r ≠ j → γ r = β r := by
    intro r hri hrj; simp [γ, pinch, hri, hrj]
  rcases (mem_orbit_iff μ β).1 hβ with ⟨σ, hσ⟩
  have hβ_eq : ∀ r, β r = μ (σ r) := fun r => by rw [← hσ]; rfl
  have hsum_γ_β : ∑ r : Fin N, γ r = ∑ r : Fin N, β r := by
    have hsplit : ∀ f : Fin N → ℕ,
        ∑ r : Fin N, f r = f i + f j + ∑ r ∈ (Finset.univ.erase i).erase j, f r := by
      intro f
      have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
      have hj : j ∈ (Finset.univ : Finset (Fin N)).erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
      ring
    rw [hsplit γ, hsplit β, hγi, hγj]
    have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, γ r =
        ∑ r ∈ (Finset.univ.erase i).erase j, β r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrj : r ≠ j := (Finset.mem_erase.1 hr).1
      have hri : r ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
      exact hγother r hri hrj
    rw [hrest]; omega
  have hsum_β_μ : ∑ r : Fin N, β r = ∑ r : Fin N, μ r := by
    simp_rw [hβ_eq]
    exact Equiv.sum_comp σ μ
  have hsum_sort : ∑ r : Fin N, sortDesc γ r = ∑ r : Fin N, μ r := by
    have h1 : ∑ r : Fin N, sortDesc γ r = ∑ r : Fin N, γ r :=
      Equiv.sum_comp (sortPerm γ) γ
    omega
  have hpref : ∀ m : ℕ, prefixSum (sortDesc γ) m ≤ prefixSum μ m := by
    intro m
    let I : Finset (Fin N) := Finset.univ.filter (fun r : Fin N => (r : ℕ) < m)
    let A : Finset (Fin N) := I.image (sortPerm γ)
    have hcard_A : A.card = I.card := Finset.card_image_of_injective I (sortPerm γ).injective
    have hI_le : I.card ≤ m := by
      calc I.card ≤ (Finset.range m).card := by
            refine Finset.card_le_card_of_injOn (fun r : Fin N => (r : ℕ)) ?_ ?_
            · intro r hr
              simp only [Finset.mem_coe, I, Finset.mem_filter, Finset.mem_univ, true_and] at hr
              exact Finset.mem_range.2 hr
            · intro r₁ _ r₂ _ heq; exact Fin.ext heq
        _ = m := Finset.card_range m
    have hsum_A : prefixSum (sortDesc γ) m = ∑ r ∈ A, γ r := by
      simp only [prefixSum, ← Finset.sum_filter]
      change ∑ r ∈ I, γ (sortPerm γ r) = ∑ r ∈ I.image (sortPerm γ), γ r
      rw [Finset.sum_image (fun x _ y _ h => (sortPerm γ).injective h)]
    rw [hsum_A]
    have hbound : ∃ B : Finset (Fin N), B.card = A.card ∧ ∑ r ∈ A, γ r ≤ ∑ r ∈ B, β r := by
      by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A
      · refine ⟨A, rfl, le_of_eq ?_⟩
        have hsplit : ∀ f : Fin N → ℕ,
            ∑ r ∈ A, f r = f i + f j + ∑ r ∈ (A.erase i).erase j, f r := by
          intro f
          have hj' : j ∈ A.erase i := Finset.mem_erase.2 ⟨hij.symm, hjA⟩
          rw [← Finset.add_sum_erase _ _ hiA, ← Finset.add_sum_erase _ _ hj']
          ring
        rw [hsplit γ, hsplit β, hγi, hγj]
        have hrest : ∑ r ∈ (A.erase i).erase j, γ r = ∑ r ∈ (A.erase i).erase j, β r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          exact hγother r (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1 (Finset.mem_erase.1 hr).1
        rw [hrest]; omega
      · by_cases hmax : β i ≥ β j
        · refine ⟨A, rfl, ?_⟩
          refine Finset.sum_le_sum fun r hr => ?_
          by_cases hri : r = i
          · rw [hri, hγi]; have : a = β i := max_eq_left hmax; omega
          · have hrj : r ≠ j := fun h => hjA (h ▸ hr)
            rw [hγother r hri hrj]
        · refine ⟨insert j (A.erase i), ?_, ?_⟩
          · have hj_not : j ∉ A.erase i := fun h => hjA (Finset.mem_of_mem_erase h)
            rw [Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hiA]
            have : 0 < A.card := Finset.card_pos.2 ⟨i, hiA⟩
            omega
          · have hj_not : j ∉ A.erase i := fun h => hjA (Finset.mem_of_mem_erase h)
            rw [← Finset.add_sum_erase _ _ hiA, Finset.sum_insert hj_not]
            have hrest : ∑ r ∈ A.erase i, γ r = ∑ r ∈ A.erase i, β r := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hri : r ≠ i := (Finset.mem_erase.1 hr).1
              have hrj : r ≠ j := fun h => hjA (h ▸ Finset.mem_of_mem_erase hr)
              exact hγother r hri hrj
            rw [hrest, hγi]
            have : a = β j := max_eq_right (le_of_not_ge hmax)
            omega
      · by_cases hmax : β j ≥ β i
        · refine ⟨A, rfl, ?_⟩
          refine Finset.sum_le_sum fun r hr => ?_
          by_cases hrj : r = j
          · rw [hrj, hγj]; have : a = β j := max_eq_right hmax; omega
          · have hri : r ≠ i := fun h => hiA (h ▸ hr)
            rw [hγother r hri hrj]
        · refine ⟨insert i (A.erase j), ?_, ?_⟩
          · have hi_not : i ∉ A.erase j := fun h => hiA (Finset.mem_of_mem_erase h)
            rw [Finset.card_insert_of_notMem hi_not, Finset.card_erase_of_mem hjA]
            have : 0 < A.card := Finset.card_pos.2 ⟨j, hjA⟩
            omega
          · have hi_not : i ∉ A.erase j := fun h => hiA (Finset.mem_of_mem_erase h)
            rw [← Finset.add_sum_erase _ _ hjA, Finset.sum_insert hi_not]
            have hrest : ∑ r ∈ A.erase j, γ r = ∑ r ∈ A.erase j, β r := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hrj : r ≠ j := (Finset.mem_erase.1 hr).1
              have hri : r ≠ i := fun h => hiA (h ▸ Finset.mem_of_mem_erase hr)
              exact hγother r hri hrj
            rw [hrest, hγj]
            have : a = β i := max_eq_left (le_of_not_ge hmax)
            omega
      · refine ⟨A, rfl, le_of_eq ?_⟩
        refine Finset.sum_congr rfl fun r hr => ?_
        have hri : r ≠ i := fun h => hiA (h ▸ hr)
        have hrj : r ≠ j := fun h => hjA (h ▸ hr)
        exact hγother r hri hrj
    rcases hbound with ⟨B, hBcard, hAB⟩
    have hB_img : ∑ r ∈ B, β r = ∑ r ∈ B.image σ, μ r := by
      simp_rw [hβ_eq]
      rw [Finset.sum_image (fun x _ y _ h => σ.injective h)]
    have hB_le := sum_subset_le_prefixSum hμ (B.image σ)
    have hcard_img : (B.image σ).card = I.card := by
      rw [Finset.card_image_of_injective B σ.injective, hBcard, hcard_A]
    have hmono : prefixSum μ I.card ≤ prefixSum μ m := by
      simp only [prefixSum]
      refine Finset.sum_le_sum fun r _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_of_lt_of_le h1 hI_le) h2
      · exact Nat.zero_le _
      · exact le_rfl
    rw [hcard_img] at hB_le
    omega
  refine ⟨⟨hsum_sort, hpref⟩, ?_⟩
  intro heq
  have hsq_eq : ∑ r : Fin N, (γ r) ^ 2 = ∑ r : Fin N, (β r) ^ 2 := by
    have h1 : ∑ r : Fin N, (sortDesc γ r) ^ 2 = ∑ r : Fin N, (γ r) ^ 2 :=
      Equiv.sum_comp (sortPerm γ) (fun r => (γ r) ^ 2)
    have h2 : ∑ r : Fin N, (β r) ^ 2 = ∑ r : Fin N, (μ r) ^ 2 := by
      simp_rw [hβ_eq]
      exact Equiv.sum_comp σ (fun r => (μ r) ^ 2)
    rw [heq] at h1
    omega
  have hsplit : ∀ f : Fin N → ℕ,
      ∑ r : Fin N, (f r) ^ 2 = (f i) ^ 2 + (f j) ^ 2 + ∑ r ∈ (Finset.univ.erase i).erase j, (f r) ^ 2 := by
    intro f
    have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
    have hj : j ∈ (Finset.univ : Finset (Fin N)).erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
    ring
  rw [hsplit γ, hsplit β, hγi, hγj] at hsq_eq
  have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, (γ r) ^ 2 =
      ∑ r ∈ (Finset.univ.erase i).erase j, (β r) ^ 2 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hγother r (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1 (Finset.mem_erase.1 hr).1]
  have hab_sq : a ^ 2 + b ^ 2 = (β i) ^ 2 + (β j) ^ 2 := by
    rcases le_total (β i) (β j) with h | h
    · simp [a, b, max_eq_right h, min_eq_left h, add_comm]
    · simp [a, b, max_eq_left h, min_eq_right h]
  have h2 : (a - k) ^ 2 + (b + k) ^ 2 = a ^ 2 + b ^ 2 := by omega
  have h2z : ((a - k : ℕ) : ℤ) ^ 2 + ((b + k : ℕ) : ℤ) ^ 2 = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
    exact_mod_cast h2
  have hsub : ((a - k : ℕ) : ℤ) = (a : ℤ) - (k : ℤ) := Nat.cast_sub hka
  rw [hsub] at h2z
  push_cast at h2z
  have hkz : (1 : ℤ) ≤ k := by exact_mod_cast hk1
  have hdiffz : (k : ℤ) + 1 ≤ (a : ℤ) - (b : ℤ) := by
    have : k + 1 + b ≤ a := by omega
    omega
  nlinarith

/-! ### Section 4: Polynomial action of D(α) on monomial symmetric polynomials -/

lemma eval_pderiv_monomial {N : ℕ} (β : Fin N →₀ ℕ) (i : Fin N) (x : Fin N → ℝ) :
    x i * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.monomial β (1 : ℝ))) =
      (β i : ℝ) * MvPolynomial.eval x (MvPolynomial.monomial β (1 : ℝ)) := by
  rw [MvPolynomial.pderiv_monomial]
  by_cases h0 : β i = 0
  · simp [h0]
  · let β₁ : Fin N →₀ ℕ := β - Finsupp.single i 1
    change x i * MvPolynomial.eval x (MvPolynomial.monomial β₁ (1 * (β i : ℝ))) = _
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
      Finsupp.prod_of_support_subset β₁ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    simp only [one_mul]
    have hprod : x i * ∏ r : Fin N, x r ^ β₁ r = ∏ r : Fin N, x r ^ β r := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest : ∏ r ∈ Finset.univ.erase i, x r ^ β₁ r =
          ∏ r ∈ Finset.univ.erase i, x r ^ β r := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hri : r ≠ i := (Finset.mem_erase.1 hr).1
        simp [β₁, Finsupp.single_apply, hri.symm]
      rw [hrest, ← mul_assoc]
      congr 1
      have hi1 : β₁ i = β i - 1 := by simp [β₁]
      rw [hi1, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    calc x i * ((β i : ℝ) * ∏ r : Fin N, x r ^ β₁ r)
        = (β i : ℝ) * (x i * ∏ r : Fin N, x r ^ β₁ r) := by ring
      _ = (β i : ℝ) * ∏ r : Fin N, x r ^ β r := by rw [hprod]

lemma eval_pderiv_pderiv_monomial {N : ℕ} (β : Fin N →₀ ℕ) (i : Fin N) (x : Fin N → ℝ) :
    (x i) ^ 2 *
        MvPolynomial.eval x
          (MvPolynomial.pderiv i (MvPolynomial.pderiv i (MvPolynomial.monomial β (1 : ℝ)))) =
      (β i : ℝ) * ((β i : ℝ) - 1) * MvPolynomial.eval x (MvPolynomial.monomial β (1 : ℝ)) := by
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
  by_cases hlt : β i < 2
  · have hcases : β i = 0 ∨ β i = 1 := by omega
    rcases hcases with h0 | h1
    · simp [h0]
    · simp [h1]
  · have hge : 2 ≤ β i := by omega
    let β₁ : Fin N →₀ ℕ := β - Finsupp.single i 1
    let β₂ : Fin N →₀ ℕ := β₁ - Finsupp.single i 1
    change (x i) ^ 2 * MvPolynomial.eval x
        (MvPolynomial.monomial β₂ (1 * (β i : ℝ) * (β₁ i : ℝ))) = _
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
      Finsupp.prod_of_support_subset β₂ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    simp only [one_mul]
    have hsub1 : β₁ i = β i - 1 := by simp [β₁]
    have hsub2 : β₂ i = β i - 2 := by simp [β₂, β₁]; omega
    have hprod : (x i) ^ 2 * ∏ r : Fin N, x r ^ β₂ r = ∏ r : Fin N, x r ^ β r := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest : ∏ r ∈ Finset.univ.erase i, x r ^ β₂ r =
          ∏ r ∈ Finset.univ.erase i, x r ^ β r := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hri : r ≠ i := (Finset.mem_erase.1 hr).1
        simp [β₂, β₁, Finsupp.single_apply, hri.symm]
      rw [hrest, ← mul_assoc, hsub2]
      congr 1
      rw [← pow_add]
      congr 1
      omega
    have hcast : (β₁ i : ℝ) = (β i : ℝ) - 1 := by
      rw [hsub1, Nat.cast_sub (by omega)]; simp
    rw [hcast]
    calc (x i) ^ 2 * ((β i : ℝ) * ((β i : ℝ) - 1) * ∏ r : Fin N, x r ^ β₂ r)
        = (β i : ℝ) * ((β i : ℝ) - 1) * ((x i) ^ 2 * ∏ r : Fin N, x r ^ β₂ r) := by ring
      _ = (β i : ℝ) * ((β i : ℝ) - 1) * ∏ r : Fin N, x r ^ β r := by rw [hprod]

noncomputable def pairQ {N : ℕ} (i j : Fin N) (β : Fin N →₀ ℕ) :
    MvPolynomial (Fin N) ℝ :=
  let a := max (β i) (β j)
  let b := min (β i) (β j)
  let β' := toFinsupp (fun r => β (Equiv.swap i j r))
  (a : ℝ) • (MvPolynomial.monomial β 1 + MvPolynomial.monomial β' 1) +
  ((a : ℝ) - (b : ℝ)) • ∑ k ∈ Finset.Ioo 0 (a - b), MvPolynomial.monomial (pinch β i j k) 1

lemma eval_pairQ_mul_sub {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (β : Fin N →₀ ℕ) (x : Fin N → ℝ) :
    (x i - x j) * MvPolynomial.eval x (pairQ i j β) =
      (x i) ^ 2 * MvPolynomial.eval x
        (MvPolynomial.pderiv i (MvPolynomial.monomial β 1 +
          MvPolynomial.monomial (toFinsupp (fun r => β (Equiv.swap i j r))) 1)) -
      (x j) ^ 2 * MvPolynomial.eval x
        (MvPolynomial.pderiv j (MvPolynomial.monomial β 1 +
          MvPolynomial.monomial (toFinsupp (fun r => β (Equiv.swap i j r))) 1)) := by
  let a := max (β i) (β j)
  let b := min (β i) (β j)
  let β' := toFinsupp (fun r => β (Equiv.swap i j r))
  let R : ℝ := ∏ r ∈ (Finset.univ.erase i).erase j, x r ^ β r
  have hmem_j : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
    Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  have hprod_factor : ∀ (γ : Fin N →₀ ℕ),
      (∀ r, r ≠ i → r ≠ j → γ r = β r) →
      MvPolynomial.eval x (MvPolynomial.monomial γ (1 : ℝ)) =
        x i ^ γ i * x j ^ γ j * R := by
    intro γ hγ
    rw [MvPolynomial.eval_monomial, one_mul,
      Finsupp.prod_of_support_subset γ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ hmem_j, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrj : r ≠ j := (Finset.mem_erase.1 hr).1
    have hri : r ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
    rw [hγ r hri hrj]
  have hpderiv_factor : ∀ (γ : Fin N →₀ ℕ),
      (∀ r, r ≠ i → r ≠ j → γ r = β r) →
      (x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.monomial γ (1 : ℝ))) =
        (γ i : ℝ) * x i ^ (γ i + 1) * x j ^ γ j * R ∧
      (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.monomial γ (1 : ℝ))) =
        (γ j : ℝ) * x i ^ γ i * x j ^ (γ j + 1) * R := by
    intro γ hγ
    constructor
    · calc (x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.monomial γ 1))
          = x i * (x i * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.monomial γ 1))) := by ring
        _ = x i * ((γ i : ℝ) * MvPolynomial.eval x (MvPolynomial.monomial γ 1)) := by
            rw [eval_pderiv_monomial]
        _ = (γ i : ℝ) * (x i * (x i ^ γ i * x j ^ γ j * R)) := by
            rw [hprod_factor γ hγ]; ring
        _ = (γ i : ℝ) * x i ^ (γ i + 1) * x j ^ γ j * R := by rw [pow_succ']; ring
    · calc (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.monomial γ 1))
          = x j * (x j * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.monomial γ 1))) := by ring
        _ = x j * ((γ j : ℝ) * MvPolynomial.eval x (MvPolynomial.monomial γ 1)) := by
            rw [eval_pderiv_monomial]
        _ = (γ j : ℝ) * (x j * (x i ^ γ i * x j ^ γ j * R)) := by
            rw [hprod_factor γ hγ]; ring
        _ = (γ j : ℝ) * x i ^ γ i * x j ^ (γ j + 1) * R := by rw [pow_succ']; ring
  have hβ_other : ∀ r, r ≠ i → r ≠ j → β r = β r := fun _ _ _ => rfl
  have hβ'_other : ∀ r, r ≠ i → r ≠ j → β' r = β r := by
    intro r hri hrj; simp [β', Equiv.swap_apply_of_ne_of_ne hri hrj]
  have hβ'_i : β' i = β j := by simp [β']
  have hβ'_j : β' j = β i := by simp [β']
  have hab_cases : (β i = a ∧ β j = b) ∨ (β i = b ∧ β j = a) := by
    rcases le_total (β j) (β i) with h | h
    · left; exact ⟨(max_eq_left h).symm, (min_eq_right h).symm⟩
    · right; exact ⟨(min_eq_left h).symm, (max_eq_right h).symm⟩
  have hrhs_eq :
      (x i) ^ 2 * MvPolynomial.eval x
        (MvPolynomial.pderiv i (MvPolynomial.monomial β 1 + MvPolynomial.monomial β' 1)) -
      (x j) ^ 2 * MvPolynomial.eval x
        (MvPolynomial.pderiv j (MvPolynomial.monomial β 1 + MvPolynomial.monomial β' 1)) =
      ((a : ℝ) * x i ^ (a + 1) * x j ^ b + (b : ℝ) * x i ^ (b + 1) * x j ^ a -
       (b : ℝ) * x i ^ a * x j ^ (b + 1) - (a : ℝ) * x i ^ b * x j ^ (a + 1)) * R := by
    rw [map_add, map_add, map_add, map_add, mul_add, mul_add]
    have h1 := hpderiv_factor β hβ_other
    have h2 := hpderiv_factor β' hβ'_other
    rw [h1.1, h1.2, h2.1, h2.2, hβ'_i, hβ'_j]
    rcases hab_cases with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [hi, hj]; ring
    · rw [hi, hj]; ring
  rw [hrhs_eq]
  have hlhs_eval : MvPolynomial.eval x (pairQ i j β) =
      ((a : ℝ) * (x i ^ a * x j ^ b + x i ^ b * x j ^ a) +
       ((a : ℝ) - (b : ℝ)) * ∑ k ∈ Finset.Ioo 0 (a - b), x i ^ (a - k) * x j ^ (b + k)) * R := by
    simp only [pairQ, map_add, eval_smul_real, map_sum]
    have hβ_eval : MvPolynomial.eval x (MvPolynomial.monomial β 1) +
        MvPolynomial.eval x (MvPolynomial.monomial β' 1) =
        (x i ^ a * x j ^ b + x i ^ b * x j ^ a) * R := by
      rw [hprod_factor β hβ_other, hprod_factor β' hβ'_other, hβ'_i, hβ'_j]
      rcases hab_cases with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj]; ring
      · rw [hi, hj]; ring
    have hpinch_eval : ∑ k ∈ Finset.Ioo 0 (a - b),
        MvPolynomial.eval x (MvPolynomial.monomial (pinch β i j k) 1) =
        (∑ k ∈ Finset.Ioo 0 (a - b), x i ^ (a - k) * x j ^ (b + k)) * R := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpo : ∀ r, r ≠ i → r ≠ j → pinch β i j k r = β r := by
        intro r hri hrj; simp [pinch, hri, hrj]
      rw [hprod_factor (pinch β i j k) hpo]
      simp [pinch, hij.symm, a, b]
    rw [hβ_eval, hpinch_eval]; ring
  rw [hlhs_eval, ← mul_assoc]
  congr 1
  have htele : (x i - x j) * ∑ k ∈ Finset.Ioo 0 (a - b), x i ^ (a - k) * x j ^ (b + k) =
      if a = b then 0 else x i ^ a * x j ^ (b + 1) - x i ^ (b + 1) * x j ^ a := by
    by_cases hab : a = b
    · simp [hab]
    · rw [if_neg hab]
      have hba : b < a := lt_of_le_of_ne min_le_max (Ne.symm hab)
      have hsub_ge : 1 ≤ a - b := by omega
      have haux : ∀ m : ℕ, 1 ≤ m → m ≤ a - b →
          (x i - x j) * ∑ k ∈ Finset.Ico 1 m, x i ^ (a - k) * x j ^ (b + k) =
            x i ^ a * x j ^ (b + 1) - x i ^ (a + 1 - m) * x j ^ (b + m) := by
        intro m hm1 hle
        induction m with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => simp
          | succ m =>
            have h1 : 1 ≤ m + 1 := by omega
            rw [Finset.sum_Ico_succ_top h1, mul_add, ih h1 (by omega)]
            have ha1 : a - (m + 1) + 1 = a + 1 - (m + 1) := by omega
            have ha2 : a - (m + 1) = a + 1 - (m + 1 + 1) := by omega
            have hb1 : b + (m + 1) + 1 = b + (m + 1 + 1) := by omega
            calc x i ^ a * x j ^ (b + 1) - x i ^ (a + 1 - (m + 1)) * x j ^ (b + (m + 1)) +
                  (x i - x j) * (x i ^ (a - (m + 1)) * x j ^ (b + (m + 1)))
                = x i ^ a * x j ^ (b + 1) - x i ^ (a + 1 - (m + 1)) * x j ^ (b + (m + 1)) +
                  (x i ^ (a - (m + 1) + 1) * x j ^ (b + (m + 1)) -
                   x i ^ (a - (m + 1)) * x j ^ (b + (m + 1) + 1)) := by
                    rw [pow_succ, pow_succ]; ring
              _ = x i ^ a * x j ^ (b + 1) - x i ^ (a + 1 - (m + 1 + 1)) * x j ^ (b + (m + 1 + 1)) := by
                    rw [ha1, ha2, hb1]; ring
      have hIoo : Finset.Ioo 0 (a - b) = Finset.Ico 1 (a - b) := rfl
      rw [hIoo, haux (a - b) hsub_ge le_rfl]
      have h1 : a + 1 - (a - b) = b + 1 := by omega
      have h2 : b + (a - b) = a := by omega
      rw [h1, h2]
  rw [mul_add, mul_left_comm (x i - x j) ((a : ℝ) - (b : ℝ)), htele]
  by_cases hab : a = b
  · rw [if_pos hab, hab]; simp only [pow_succ]; ring
  · rw [if_neg hab]; simp only [pow_succ]; ring

noncomputable def firstOrderPoly {N : ℕ} (μ : Fin N → ℕ) : MvPolynomial (Fin N) ℝ :=
  ((1 : ℝ) / 4) • ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ β ∈ orbit μ, pairQ i j β

noncomputable def DPoly {N : ℕ} (α : ℝ) (μ : Fin N → ℕ) : MvPolynomial (Fin N) ℝ :=
  (α * (partitionBConj μ : ℝ)) • monomialSym μ + firstOrderPoly μ

lemma eval_DPoly {N : ℕ} (α : ℝ) (μ : Fin N → ℕ) (x : Fin N → ℝ)
    (hx : Function.Injective x) :
    laplaceBeltramiEval α (monomialSym μ) x = MvPolynomial.eval x (DPoly α μ) := by
  simp only [laplaceBeltramiEval, DPoly, map_add, eval_smul_real]
  congr 1
  · -- Second-order term
    rw [monomialSym_eq_sum_orbit]
    have hstep : ∀ i : Fin N,
        (x i) ^ 2 * MvPolynomial.eval x
          (MvPolynomial.pderiv i (MvPolynomial.pderiv i
            (∑ β ∈ orbit μ, MvPolynomial.monomial β (1 : ℝ)))) =
        ∑ β ∈ orbit μ, (β i : ℝ) * ((β i : ℝ) - 1) *
          MvPolynomial.eval x (MvPolynomial.monomial β 1) := by
      intro i
      rw [map_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => eval_pderiv_pderiv_monomial β i x
    simp_rw [hstep]
    rw [Finset.sum_comm, Finset.mul_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rcases (mem_orbit_iff μ β).1 hβ with ⟨σ, rfl⟩
    have hsum_eq : ∑ i : Fin N, (μ (σ i) : ℝ) * ((μ (σ i) : ℝ) - 1) =
        2 * (partitionBConj μ : ℝ) := by
      rw [Equiv.sum_comp σ (fun i => (μ i : ℝ) * ((μ i : ℝ) - 1)), partitionBConj_cast]
      rw [← Finset.sum_div]; ring
    rw [← Finset.sum_mul]
    simp only [toFinsupp_apply]
    rw [hsum_eq]; ring
  · -- First-order term
    simp only [firstOrderPoly, eval_smul_real, map_sum]
    have hpair :
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          ((x i) ^ 2 / (x i - x j)) * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) =
        ((1 : ℝ) / 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (((x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) -
            (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (monomialSym μ))) / (x i - x j)) := by
      have hswap :
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            ((x i) ^ 2 / (x i - x j)) * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (-((x j) ^ 2 / (x i - x j)) * MvPolynomial.eval x (MvPolynomial.pderiv j (monomialSym μ))) := by
        have h1 : ∀ f : Fin N → Fin N → ℝ,
            ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j =
            ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f j i := by
          intro f
          have her : ∀ (g : Fin N → Fin N → ℝ),
              ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g i j =
              ∑ i : Fin N, ∑ j : Fin N, if j ≠ i then g i j else 0 := by
            intro g
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter]
            congr 1
            ext j; simp [Finset.mem_erase]
          rw [her f, her (fun i j => f j i), Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp [ne_comm]
        rw [h1 (fun i j => ((x i) ^ 2 / (x i - x j)) * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)))]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hneg : x j - x i = -(x i - x j) := by ring
        rw [hneg, div_neg]
      have hdouble :
          (2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            ((x i) ^ 2 / (x i - x j)) * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (((x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) -
              (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (monomialSym μ))) / (x i - x j)) := by
        rw [two_mul]
        nth_rw 2 [hswap]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    rw [hpair]
    have hinner : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
        ((x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) -
         (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (monomialSym μ))) / (x i - x j) =
        ((1 : ℝ) / 2) * ∑ β ∈ orbit μ, MvPolynomial.eval x (pairQ i j β) := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
      have hne : x i - x j ≠ 0 := sub_ne_zero.2 fun h => hij (hx h)
      have hdouble_orb :
          (2 : ℝ) * ((x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) -
                     (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (monomialSym μ))) =
          ∑ β ∈ orbit μ,
            ((x i) ^ 2 * MvPolynomial.eval x
              (MvPolynomial.pderiv i (MvPolynomial.monomial β 1 +
                MvPolynomial.monomial (toFinsupp (fun r => β (Equiv.swap i j r))) 1)) -
             (x j) ^ 2 * MvPolynomial.eval x
              (MvPolynomial.pderiv j (MvPolynomial.monomial β 1 +
                MvPolynomial.monomial (toFinsupp (fun r => β (Equiv.swap i j r))) 1))) := by
        have hswap_orb : ∀ f : (Fin N →₀ ℕ) → ℝ,
            ∑ β ∈ orbit μ, f (toFinsupp (fun r => β (Equiv.swap i j r))) = ∑ β ∈ orbit μ, f β := by
          intro f
          refine Finset.sum_bij (fun β _ => toFinsupp (fun r => β (Equiv.swap i j r))) ?_ ?_ ?_ ?_
          · intro β hβ; exact orbit_perm_closed hβ (Equiv.swap i j)
          · intro β₁ _ β₂ _ heq
            ext r
            have := congrArg (fun g : Fin N →₀ ℕ => g (Equiv.swap i j r)) heq
            simpa using this
          · intro γ hγ
            refine ⟨toFinsupp (fun r => γ (Equiv.swap i j r)), orbit_perm_closed hγ (Equiv.swap i j), ?_⟩
            ext r; simp
          · intro β _; rfl
        rw [monomialSym_eq_sum_orbit]
        simp only [map_sum, map_add, Finset.mul_sum, Finset.sum_sub_distrib, mul_add]
        simp only [Finset.sum_add_distrib]
        rw [hswap_orb (fun β => (x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.monomial β 1))),
            hswap_orb (fun β => (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.monomial β 1)))]
        ring
      have hsumQ : ∑ β ∈ orbit μ, (x i - x j) * MvPolynomial.eval x (pairQ i j β) =
          (2 : ℝ) * ((x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) -
                     (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (monomialSym μ))) := by
        rw [hdouble_orb]
        refine Finset.sum_congr rfl fun β _ => eval_pairQ_mul_sub hij β x
      rw [← Finset.mul_sum] at hsumQ
      field_simp [hne]
      linarith
    have hsum_eq :
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (((x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (monomialSym μ)) -
            (x j) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv j (monomialSym μ))) / (x i - x j)) =
        ((1 : ℝ) / 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ β ∈ orbit μ,
          MvPolynomial.eval x (pairQ i j β) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => hinner i j hj
    rw [hsum_eq]; ring

lemma rename_pairQ {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j : Fin N) (β : Fin N →₀ ℕ) :
    MvPolynomial.rename σ (pairQ i j β) =
      pairQ (σ i) (σ j) (toFinsupp (fun r => β (σ.symm r))) := by
  have hβσ_i : (toFinsupp (fun r => β (σ.symm r))) (σ i) = β i := by simp
  have hβσ_j : (toFinsupp (fun r => β (σ.symm r))) (σ j) = β j := by simp
  have hmap : ∀ γ : Fin N →₀ ℕ,
      Finsupp.mapDomain σ γ = toFinsupp (fun r => γ (σ.symm r)) := by
    intro γ; ext r; rw [Finsupp.mapDomain_equiv_apply]; rfl
  simp only [pairQ, map_add, map_smul, map_sum, MvPolynomial.rename_monomial, hβσ_i, hβσ_j]
  congr 1
  · congr 1
    congr 1
    · rw [hmap]
    · rw [hmap]
      apply congrArg (fun s => MvPolynomial.monomial s (1 : ℝ))
      ext r
      simp only [toFinsupp_apply]
      have hsw : Equiv.swap i j (σ.symm r) = σ.symm (Equiv.swap (σ i) (σ j) r) := by
        by_cases h1 : r = σ i
        · subst h1; simp
        · by_cases h2 : r = σ j
          · subst h2; simp
          · have h1' : σ.symm r ≠ i := fun h => h1 (by rw [← h]; simp)
            have h2' : σ.symm r ≠ j := fun h => h2 (by rw [← h]; simp)
            simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
      rw [hsw]
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hmap]
    apply congrArg (fun s => MvPolynomial.monomial s (1 : ℝ))
    ext r
    simp only [pinch, toFinsupp_apply, hβσ_i, hβσ_j]
    have hi_iff : σ.symm r = i ↔ r = σ i := Equiv.symm_apply_eq σ
    have hj_iff : σ.symm r = j ↔ r = σ j := Equiv.symm_apply_eq σ
    simp only [hi_iff, hj_iff]

lemma rename_DPoly {N : ℕ} (α : ℝ) (μ : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    MvPolynomial.rename σ (DPoly α μ) = DPoly α μ := by
  simp only [DPoly, firstOrderPoly, map_add, map_smul, rename_monomialSym]
  congr 2
  simp only [map_sum, rename_pairQ]
  refine Finset.sum_bij (fun i _ => σ i) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => σ.injective h)
    (fun i' _ => ⟨σ.symm i', Finset.mem_univ _, by simp⟩) ?_
  intro i _
  refine Finset.sum_bij (fun j _ => σ j) ?_ (fun _ _ _ _ h => σ.injective h) ?_ ?_
  · intro j hj
    exact Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hj).1 (σ.injective h), Finset.mem_univ _⟩
  · intro j' hj'
    refine ⟨σ.symm j', Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hj').1 (by rw [← h]; simp),
      Finset.mem_univ _⟩, by simp⟩
  · intro j _
    refine Finset.sum_bij (fun β _ => toFinsupp (fun r => β (σ.symm r))) ?_ ?_ ?_ ?_
    · intro β hβ; exact orbit_perm_closed hβ σ.symm
    · intro β₁ _ β₂ _ heq
      ext r
      have := congrArg (fun g : Fin N →₀ ℕ => g (σ r)) heq
      simpa using this
    · intro γ hγ
      refine ⟨toFinsupp (fun r => γ (σ r)), orbit_perm_closed hγ σ, ?_⟩
      ext r; simp
    · intro β _; rfl

lemma support_DPoly_dominates {N : ℕ} (α : ℝ) {μ : Fin N → ℕ} (hμ : IsPartition μ)
    {γ : Fin N →₀ ℕ} (hγ : γ ∈ (DPoly α μ).support) :
    Dominates (sortDesc (fun r => γ r)) μ := by
  have hnz : (DPoly α μ).coeff γ ≠ 0 := MvPolynomial.mem_support_iff.1 hγ
  simp only [DPoly, MvPolynomial.coeff_add, MvPolynomial.coeff_smul, smul_eq_mul] at hnz
  by_cases h1 : (monomialSym μ).coeff γ ≠ 0
  · rw [coeff_monomialSym] at h1
    have horb : γ ∈ orbit μ := by by_contra h; simp [h] at h1
    rw [sortDesc_eq_of_mem_orbit hμ horb]
    exact dominates_refl μ
  · push_neg at h1
    rw [h1, mul_zero, zero_add] at hnz
    simp only [firstOrderPoly, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum] at hnz
    have hsum_nz : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ β ∈ orbit μ,
        (pairQ i j β).coeff γ) ≠ 0 := fun h => hnz (by rw [h, mul_zero])
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_nz
    obtain ⟨j, hj, hjnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    obtain ⟨β, hβ, hβnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hjnz
    have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
    simp only [pairQ, MvPolynomial.coeff_add, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hβnz
    by_cases hγβ : β = γ
    · subst hγβ
      rw [sortDesc_eq_of_mem_orbit hμ hβ]
      exact dominates_refl μ
    · by_cases hγβ' : toFinsupp (fun r => β (Equiv.swap i j r)) = γ
      · rw [← hγβ', sortDesc_eq_of_mem_orbit hμ (orbit_perm_closed hβ (Equiv.swap i j))]
        exact dominates_refl μ
      · simp only [if_neg hγβ, if_neg hγβ', add_zero, mul_zero, zero_add] at hβnz
        have hknz : (∑ k ∈ Finset.Ioo 0 (max (β i) (β j) - min (β i) (β j)),
            if pinch β i j k = γ then (1 : ℝ) else 0) ≠ 0 := fun h => hβnz (by rw [h, mul_zero])
        obtain ⟨k, hk, hk1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hknz
        have hpeq : pinch β i j k = γ := by by_contra h; simp [h] at hk1
        subst hpeq
        simp only [Finset.mem_Ioo] at hk
        exact (dominates_sortDesc_pinch hμ hβ hij (by omega) (by omega)).1

lemma coeff_DPoly_self {N : ℕ} (α : ℝ) {μ : Fin N → ℕ} (hμ : IsPartition μ) :
    (DPoly α μ).coeff (toFinsupp μ) = jackEigenvalue α μ := by
  rw [jackEigenvalue_eq_domWeight, DPoly, MvPolynomial.coeff_add, MvPolynomial.coeff_smul,
    smul_eq_mul, coeff_monomialSym_partition hμ hμ, if_pos rfl, mul_one]
  congr 1
  simp only [firstOrderPoly, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]
  have hpair_coeff : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
      ∑ β ∈ orbit μ, (pairQ i j β).coeff (toFinsupp μ) = (2 : ℝ) * ((max (μ i) (μ j) : ℕ) : ℝ) := by
    intro i j hj
    have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
    have hterm : ∀ β ∈ orbit μ,
        (pairQ i j β).coeff (toFinsupp μ) =
        ((max (β i) (β j) : ℕ) : ℝ) *
          ((if β = toFinsupp μ then (1 : ℝ) else 0) +
           (if toFinsupp (fun r => β (Equiv.swap i j r)) = toFinsupp μ then (1 : ℝ) else 0)) := by
      intro β hβ
      simp only [pairQ, MvPolynomial.coeff_add, MvPolynomial.coeff_smul, smul_eq_mul,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      have hpinch_zero : ∑ k ∈ Finset.Ioo 0 (max (β i) (β j) - min (β i) (β j)),
          (if pinch β i j k = toFinsupp μ then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        simp only [Finset.mem_Ioo] at hk
        have hne := (dominates_sortDesc_pinch hμ hβ hij (Nat.succ_le_of_lt hk.1) (Nat.succ_le_of_lt hk.2)).2
        have hne_fs : pinch β i j k ≠ toFinsupp μ := by
          intro heq
          apply hne
          rw [heq]
          exact sortDesc_eq_of_mem_orbit hμ (toFinsupp_mem_orbit μ)
        simp [hne_fs]
      rw [hpinch_zero, mul_zero, add_zero]
    rw [Finset.sum_congr rfl hterm]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 : ∑ β ∈ orbit μ, ((max (β i) (β j) : ℕ) : ℝ) * (if β = toFinsupp μ then 1 else 0) =
        ((max (μ i) (μ j) : ℕ) : ℝ) := by
      rw [Finset.sum_eq_single (toFinsupp μ)]
      · simp
      · intro β _ hne; simp [hne]
      · intro hnot; exact absurd (toFinsupp_mem_orbit μ) hnot
    let μ' := toFinsupp (fun r => μ (Equiv.swap i j r))
    have hμ'_mem : μ' ∈ orbit μ := orbit_perm_closed (toFinsupp_mem_orbit μ) (Equiv.swap i j)
    have h2 : ∑ β ∈ orbit μ, ((max (β i) (β j) : ℕ) : ℝ) *
        (if toFinsupp (fun r => β (Equiv.swap i j r)) = toFinsupp μ then 1 else 0) =
        ((max (μ i) (μ j) : ℕ) : ℝ) := by
      rw [Finset.sum_eq_single μ']
      · have heq : toFinsupp (fun r => μ' (Equiv.swap i j r)) = toFinsupp μ := by
          ext r; simp [μ']
        rw [if_pos heq, mul_one]
        have hm : max (μ' i) (μ' j) = max (μ i) (μ j) := by
          simp [μ', max_comm]
        rw [hm]
      · intro β _ hne
        have hne' : toFinsupp (fun r => β (Equiv.swap i j r)) ≠ toFinsupp μ := by
          intro h
          apply hne
          ext r
          have := congrArg (fun g : Fin N →₀ ℕ => g (Equiv.swap i j r)) h
          simpa [μ'] using this
        simp [hne']
      · intro hnot; exact absurd hμ'_mem hnot
    rw [h1, h2]; ring
  have hsum_max : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ((max (μ i) (μ j) : ℕ) : ℝ) =
      (2 : ℝ) * (domWeight μ : ℝ) := by
    have hnat : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, max (μ i) (μ j) = 2 * domWeight μ := by
      have hsplit : ∀ i : Fin N,
          ∑ j ∈ Finset.univ.erase i, max (μ i) (μ j) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), μ i) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), μ j) := by
        intro i
        have hunion : Finset.univ.erase i =
            Finset.univ.filter (fun j : Fin N => i < j) ∪
            Finset.univ.filter (fun j : Fin N => j < i) := by
          ext j; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union,
            Finset.mem_filter, true_and, and_true]; exact ne_iff_lt_or_gt.trans or_comm
        have hdisj : Disjoint (Finset.univ.filter (fun j : Fin N => i < j))
            (Finset.univ.filter (fun j : Fin N => j < i)) := by
          rw [Finset.disjoint_filter]
          intro j _ h1 h2; exact lt_asymm h1 h2
        rw [hunion, Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact max_eq_left (hμ (le_of_lt hj))
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact max_eq_right (hμ (le_of_lt hj))
      simp_rw [hsplit, Finset.sum_add_distrib]
      have h1 : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), μ i = domWeight μ := by
        simp only [domWeight, prefixSum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        refine Finset.card_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
          exact ⟨j.isLt, hj⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          exact ⟨⟨k, hk.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk.2⟩, rfl⟩
      have h2 : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), μ j = domWeight μ := by
        have hswap :
            ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), μ j =
            ∑ j : Fin N, ∑ i ∈ Finset.univ.filter (fun i : Fin N => j < i), μ j := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
        rw [hswap, h1]
      omega
    exact_mod_cast hnat
  have htot : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ β ∈ orbit μ,
      (pairQ i j β).coeff (toFinsupp μ) = (4 : ℝ) * (domWeight μ : ℝ) := by
    calc ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ β ∈ orbit μ, (pairQ i j β).coeff (toFinsupp μ)
        = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (2 : ℝ) * ((max (μ i) (μ j) : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => hpair_coeff i j hj
      _ = (2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ((max (μ i) (μ j) : ℕ) : ℝ) := by
            simp_rw [← Finset.mul_sum]
      _ = (4 : ℝ) * (domWeight μ : ℝ) := by rw [hsum_max]; ring
  rw [htot]; ring

/-! ### Section 5: Zariski density of injective / nonzero-injective tuples -/

lemma mvPoly_eq_zero_of_eval_injective_nonzero {N : ℕ}
    (F : MvPolynomial (Fin N) ℝ)
    (hF : ∀ x : Fin N → ℝ, Function.Injective x → (∀ i : Fin N, x i ≠ 0) →
      MvPolynomial.eval x F = 0) : F = 0 := by
  let G₁ : MvPolynomial (Fin N) ℝ := ∏ i : Fin N, MvPolynomial.X i
  let G₂ : MvPolynomial (Fin N) ℝ :=
    ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      (MvPolynomial.X i - MvPolynomial.X j)
  let G : MvPolynomial (Fin N) ℝ := G₁ * G₂
  have hG₁ : G₁ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro i _
    exact MvPolynomial.X_ne_zero i
  have hG₂ : G₂ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro i _
    apply Finset.prod_ne_zero_iff.2
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    intro heq
    have hval := congrArg (MvPolynomial.eval (fun r : Fin N => if r = i then (1 : ℝ) else 0)) heq
    simp [ne_of_gt hj] at hval
  have hG : G ≠ 0 := mul_ne_zero hG₁ hG₂
  have hGF_zero : ∀ x : Fin N → ℝ, MvPolynomial.eval x (G * F) = 0 := by
    intro x
    by_cases hnz : ∀ i : Fin N, x i ≠ 0
    · by_cases hinj : Function.Injective x
      · rw [map_mul, hF x hinj hnz, mul_zero]
      · simp only [Function.Injective, not_forall] at hinj
        rcases hinj with ⟨i, j, heq, hne⟩
        have hG₂_zero : MvPolynomial.eval x G₂ = 0 := by
          simp only [G₂, map_prod, map_sub, MvPolynomial.eval_X]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · apply Finset.prod_eq_zero (Finset.mem_univ i)
            apply Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ j, hlt⟩)
            linarith
          · apply Finset.prod_eq_zero (Finset.mem_univ j)
            apply Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hgt⟩)
            linarith
        rw [map_mul, show MvPolynomial.eval x G = 0 by simp [G, hG₂_zero], zero_mul]
    · push_neg at hnz
      rcases hnz with ⟨i, hi⟩
      have hG₁_zero : MvPolynomial.eval x G₁ = 0 := by
        simp only [G₁, map_prod, MvPolynomial.eval_X]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [map_mul, show MvPolynomial.eval x G = 0 by simp [G, hG₁_zero], zero_mul]
  have hGF : G * F = 0 := MvPolynomial.funext fun x => by rw [hGF_zero x, map_zero]
  exact (mul_eq_zero.1 hGF).resolve_left hG

lemma mvPoly_eq_zero_of_eval_injective {N : ℕ}
    (F : MvPolynomial (Fin N) ℝ)
    (hF : ∀ x : Fin N → ℝ, Function.Injective x → MvPolynomial.eval x F = 0) : F = 0 :=
  mvPoly_eq_zero_of_eval_injective_nonzero F (fun x hx _ => hF x hx)

/-! ### Section 6: Linearity of laplaceBeltramiEval, existence, and uniqueness of J_λ^(α) -/

lemma laplaceBeltramiEval_add {N : ℕ} (α : ℝ) (P Q : MvPolynomial (Fin N) ℝ)
    (x : Fin N → ℝ) :
    laplaceBeltramiEval α (P + Q) x = laplaceBeltramiEval α P x + laplaceBeltramiEval α Q x := by
  simp only [laplaceBeltramiEval, map_add, mul_add, Finset.sum_add_distrib]
  ring

lemma laplaceBeltramiEval_smul {N : ℕ} (α : ℝ) (c : ℝ) (P : MvPolynomial (Fin N) ℝ)
    (x : Fin N → ℝ) :
    laplaceBeltramiEval α (c • P) x = c * laplaceBeltramiEval α P x := by
  simp only [laplaceBeltramiEval, pderiv_smul_real, eval_smul_real]
  have h1 : ∑ i : Fin N, (x i) ^ 2 * (c * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i P))) =
      c * ∑ i : Fin N, (x i) ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ((x i) ^ 2 / (x i - x j)) * (c * MvPolynomial.eval x (MvPolynomial.pderiv i P)) =
      c * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ((x i) ^ 2 / (x i - x j)) * MvPolynomial.eval x (MvPolynomial.pderiv i P) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]; ring

lemma laplaceBeltramiEval_zero {N : ℕ} (α : ℝ) (x : Fin N → ℝ) :
    laplaceBeltramiEval α 0 x = 0 := by
  simp [laplaceBeltramiEval]

lemma laplaceBeltramiEval_sum {N : ℕ} {ι : Type*} (α : ℝ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    laplaceBeltramiEval α (∑ i ∈ s, f i) x = ∑ i ∈ s, laplaceBeltramiEval α (f i) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [laplaceBeltramiEval_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, laplaceBeltramiEval_add, ih]

lemma laplaceBeltramiEval_sub {N : ℕ} (α : ℝ) (P Q : MvPolynomial (Fin N) ℝ)
    (x : Fin N → ℝ) :
    laplaceBeltramiEval α (P - Q) x = laplaceBeltramiEval α P x - laplaceBeltramiEval α Q x := by
  rw [sub_eq_add_neg, laplaceBeltramiEval_add, ← neg_one_smul ℝ Q, laplaceBeltramiEval_smul]
  ring

lemma isJackPoly_unique {N : ℕ} {α : ℝ} (hα : 0 < α)
    {lam : Fin N → ℕ} (hlam : IsPartition lam)
    {P₁ P₂ : MvPolynomial (Fin N) ℝ}
    (h₁ : IsJackPoly α lam P₁) (h₂ : IsJackPoly α lam P₂) : P₁ = P₂ := by
  classical
  rcases h₁.1 with ⟨s₁, u₁, hs₁, hP₁⟩
  rcases h₂.1 with ⟨s₂, u₂, hs₂, hP₂⟩
  let s : Finset (Fin N → ℕ) := s₁ ∪ s₂
  let d : (Fin N → ℕ) → ℝ := fun μ =>
    (if μ ∈ s₁ then u₁ μ else 0) - (if μ ∈ s₂ then u₂ μ else 0)
  have hs : ∀ μ ∈ s, IsPartition μ ∧ Dominates μ lam ∧ μ ≠ lam := by
    intro μ hμ
    rcases Finset.mem_union.1 hμ with h | h
    · exact hs₁ μ h
    · exact hs₂ μ h
  have hH : P₁ - P₂ = ∑ μ ∈ s, d μ • monomialSym μ := by
    rw [hP₁, hP₂]
    have h1 : ∑ μ ∈ s₁, u₁ μ • monomialSym μ =
        ∑ μ ∈ s, (if μ ∈ s₁ then u₁ μ else 0) • monomialSym μ := by
      calc ∑ μ ∈ s₁, u₁ μ • monomialSym μ
          = ∑ μ ∈ s₁, (if μ ∈ s₁ then u₁ μ else 0) • monomialSym μ :=
              Finset.sum_congr rfl fun μ hμ => by simp [hμ]
        _ = ∑ μ ∈ s, (if μ ∈ s₁ then u₁ μ else 0) • monomialSym μ :=
              Finset.sum_subset Finset.subset_union_left fun μ _ hnot => by simp [hnot]
    have h2 : ∑ μ ∈ s₂, u₂ μ • monomialSym μ =
        ∑ μ ∈ s, (if μ ∈ s₂ then u₂ μ else 0) • monomialSym μ := by
      calc ∑ μ ∈ s₂, u₂ μ • monomialSym μ
          = ∑ μ ∈ s₂, (if μ ∈ s₂ then u₂ μ else 0) • monomialSym μ :=
              Finset.sum_congr rfl fun μ hμ => by simp [hμ]
        _ = ∑ μ ∈ s, (if μ ∈ s₂ then u₂ μ else 0) • monomialSym μ :=
              Finset.sum_subset Finset.subset_union_right fun μ _ hnot => by simp [hnot]
    rw [h1, h2]
    have : (monomialSym lam + ∑ μ ∈ s, (if μ ∈ s₁ then u₁ μ else 0) • monomialSym μ) -
        (monomialSym lam + ∑ μ ∈ s, (if μ ∈ s₂ then u₂ μ else 0) • monomialSym μ) =
        (∑ μ ∈ s, (if μ ∈ s₁ then u₁ μ else 0) • monomialSym μ) -
        (∑ μ ∈ s, (if μ ∈ s₂ then u₂ μ else 0) • monomialSym μ) := by abel
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => by simp only [d, sub_smul]
  have hpoly_eq : ∑ μ ∈ s, d μ • DPoly α μ = jackEigenvalue α lam • (P₁ - P₂) := by
    apply sub_eq_zero.1
    apply mvPoly_eq_zero_of_eval_injective
    intro x hx
    rw [map_sub, map_sum, eval_smul_real]
    have hL : ∑ μ ∈ s, MvPolynomial.eval x (d μ • DPoly α μ) =
        laplaceBeltramiEval α (P₁ - P₂) x := by
      rw [hH, laplaceBeltramiEval_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [eval_smul_real, laplaceBeltramiEval_smul, eval_DPoly α μ x hx]
    rw [hL, laplaceBeltramiEval_sub, h₁.2 x hx, h₂.2 x hx, map_sub]
    ring
  by_contra hne
  have hne_sub : P₁ - P₂ ≠ 0 := sub_ne_zero.2 hne
  let nz := s.filter (fun μ => d μ ≠ 0)
  have hnz_nonempty : nz.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne_sub
    rw [hH]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have hd0 : d μ = 0 := by
      by_contra h
      have : μ ∈ nz := Finset.mem_filter.2 ⟨hμ, h⟩
      rw [hempty] at this
      exact Finset.notMem_empty μ this
    simp [hd0]
  obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ := Finset.exists_max_image nz domWeight hnz_nonempty
  have hμ₀_s : μ₀ ∈ s := (Finset.mem_filter.1 hμ₀_mem).1
  have hμ₀_d : d μ₀ ≠ 0 := (Finset.mem_filter.1 hμ₀_mem).2
  have hμ₀_props := hs μ₀ hμ₀_s
  have hcoeff := congrArg (fun F : MvPolynomial (Fin N) ℝ => F.coeff (toFinsupp μ₀)) hpoly_eq
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, hH, MvPolynomial.coeff_sum] at hcoeff
  have hR : ∑ μ ∈ s, (d μ • monomialSym μ).coeff (toFinsupp μ₀) = d μ₀ := by
    rw [Finset.sum_eq_single μ₀]
    · rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_monomialSym_partition hμ₀_props.1 hμ₀_props.1,
        if_pos rfl, mul_one]
    · intro μ hμ hne'
      rw [MvPolynomial.coeff_smul, smul_eq_mul,
        coeff_monomialSym_partition (hs μ hμ).1 hμ₀_props.1, if_neg (Ne.symm hne'), mul_zero]
    · intro hnot; exact absurd hμ₀_s hnot
  have hL : ∑ μ ∈ s, (d μ • DPoly α μ).coeff (toFinsupp μ₀) =
      d μ₀ * jackEigenvalue α μ₀ := by
    rw [Finset.sum_eq_single μ₀]
    · rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_DPoly_self α hμ₀_props.1]
    · intro μ hμ hne'
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hd0 : d μ = 0
      · rw [hd0, zero_mul]
      · have hsup_not : toFinsupp μ₀ ∉ (DPoly α μ).support := by
          intro hsup
          have hdom := support_DPoly_dominates α (hs μ hμ).1 hsup
          rw [sortDesc_eq_of_mem_orbit hμ₀_props.1 (toFinsupp_mem_orbit μ₀)] at hdom
          have hlt := domWeight_lt_of_dominates_ne hdom (Ne.symm hne')
          have hle := hμ₀_max μ (Finset.mem_filter.2 ⟨hμ, hd0⟩)
          omega
        rw [MvPolynomial.notMem_support_iff.1 hsup_not, mul_zero]
    · intro hnot; exact absurd hμ₀_s hnot
  rw [hL, hR] at hcoeff
  have heig_eq : jackEigenvalue α μ₀ = jackEigenvalue α lam :=
    mul_left_cancel₀ hμ₀_d (by linarith)
  have heig_lt := jackEigenvalue_lt_of_dominates hα hμ₀_props.1 hlam hμ₀_props.2.1 hμ₀_props.2.2
  linarith

open Classical in
noncomputable def dominatedPartitions {N : ℕ} (lam : Fin N → ℕ) : Finset (Fin N → ℕ) :=
  let M := ∑ i : Fin N, lam i
  ((Finset.univ : Finset (Fin N → Fin (M + 1))).image (fun f i => (f i : ℕ))).filter
    (fun μ => IsPartition μ ∧ Dominates μ lam)

lemma mem_dominatedPartitions {N : ℕ} (lam : Fin N → ℕ) (μ : Fin N → ℕ) :
    μ ∈ dominatedPartitions lam ↔ IsPartition μ ∧ Dominates μ lam := by
  classical
  simp only [dominatedPartitions, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hpart, hdom⟩
    refine ⟨?_, hpart, hdom⟩
    refine ⟨fun i => ⟨μ i, ?_⟩, ?_⟩
    · have hle : μ i ≤ ∑ j : Fin N, μ j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [hdom.1] at hle
      omega
    · funext i; rfl

def domRank {N : ℕ} (lam μ : Fin N → ℕ) : ℕ :=
  domWeight lam - domWeight μ

open Classical in
noncomputable def jackCoeffAux {N : ℕ} (α : ℝ) (lam : Fin N → ℕ)
    (U : Finset (Fin N → ℕ)) : ℕ → (Fin N → ℕ) → ℝ
  | 0, μ => if μ = lam then 1 else 0
  | r + 1, μ =>
    if μ ∈ U ∧ domRank lam μ = r + 1 then
      (∑ ν ∈ U.filter (fun ν => Dominates μ ν ∧ ν ≠ μ),
        if _hlt : domRank lam ν < r + 1 then
          jackCoeffAux α lam U (domRank lam ν) ν * (DPoly α ν).coeff (toFinsupp μ)
        else 0) /
      (jackEigenvalue α lam - jackEigenvalue α μ)
    else jackCoeffAux α lam U r μ

open Classical in
lemma jackCoeffAux_eq_at_rank {N : ℕ} (α : ℝ) (lam : Fin N → ℕ)
    (U : Finset (Fin N → ℕ)) {μ : Fin N → ℕ} (hμ : μ ∈ U) (_hne : μ ≠ lam)
    (hr : 0 < domRank lam μ) :
    jackCoeffAux α lam U (domRank lam μ) μ =
      (∑ ν ∈ U.filter (fun ν => Dominates μ ν ∧ ν ≠ μ),
        if domRank lam ν < domRank lam μ then
          jackCoeffAux α lam U (domRank lam ν) ν * (DPoly α ν).coeff (toFinsupp μ)
        else 0) /
      (jackEigenvalue α lam - jackEigenvalue α μ) := by
  obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [hr_eq]
  simp only [jackCoeffAux, hr_eq, hμ, and_self, if_true, dite_eq_ite]

lemma isJackPoly_exists {N : ℕ} {α : ℝ} (hα : 0 < α)
    {lam : Fin N → ℕ} (hlam : IsPartition lam) :
    ∃ P : MvPolynomial (Fin N) ℝ, IsJackPoly α lam P := by
  classical
  let U := dominatedPartitions lam
  have hlamU : lam ∈ U := (mem_dominatedPartitions lam lam).2 ⟨hlam, dominates_refl lam⟩
  let u : (Fin N → ℕ) → ℝ := fun μ => jackCoeffAux α lam U (domRank lam μ) μ
  have hu_lam : u lam = 1 := by
    simp [u, domRank, jackCoeffAux]
  have hu_rec : ∀ μ ∈ U, μ ≠ lam →
      (jackEigenvalue α lam - jackEigenvalue α μ) * u μ =
      ∑ ν ∈ U.filter (fun ν => Dominates μ ν ∧ ν ≠ μ),
        u ν * (DPoly α ν).coeff (toFinsupp μ) := by
    intro μ hμ hne
    have hμ_props := (mem_dominatedPartitions lam μ).1 hμ
    have hlt_w : domWeight μ < domWeight lam := domWeight_lt_of_dominates_ne hμ_props.2 hne
    have hpos_r : 0 < domRank lam μ := Nat.sub_pos_of_lt hlt_w
    have heig_ne : jackEigenvalue α lam - jackEigenvalue α μ ≠ 0 :=
      sub_ne_zero.2 (ne_of_gt (jackEigenvalue_lt_of_dominates hα hμ_props.1 hlam hμ_props.2 hne))
    have hdef := jackCoeffAux_eq_at_rank α lam U hμ hne hpos_r
    change (jackEigenvalue α lam - jackEigenvalue α μ) * jackCoeffAux α lam U (domRank lam μ) μ = _
    rw [hdef, mul_div_cancel₀ _ heig_ne]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rcases Finset.mem_filter.1 hν with ⟨hνU, hdom_μν, hνne⟩
    have hν_props := (mem_dominatedPartitions lam ν).1 hνU
    have hlt_w' : domWeight μ < domWeight ν := domWeight_lt_of_dominates_ne hdom_μν (Ne.symm hνne)
    have hle_w : domWeight ν ≤ domWeight lam := domWeight_le_of_dominates hν_props.2
    have hlt_r : domRank lam ν < domRank lam μ := by
      simp only [domRank]; omega
    rw [if_pos hlt_r]
  let P : MvPolynomial (Fin N) ℝ :=
    monomialSym lam + ∑ μ ∈ U.erase lam, u μ • monomialSym μ
  have hP_sum : P = ∑ μ ∈ U, u μ • monomialSym μ := by
    rw [← Finset.add_sum_erase U (fun μ => u μ • monomialSym μ) hlamU, hu_lam, one_smul]
  refine ⟨P, ?_, ?_⟩
  · refine ⟨U.erase lam, u, ?_, rfl⟩
    intro μ hμ
    rcases Finset.mem_erase.1 hμ with ⟨hne, hμU⟩
    have hp := (mem_dominatedPartitions lam μ).1 hμU
    exact ⟨hp.1, hp.2, hne⟩
  · have hpoly_eq : ∑ ν ∈ U, u ν • DPoly α ν = jackEigenvalue α lam • P := by
      have hsymL : ∀ σ : Equiv.Perm (Fin N),
          MvPolynomial.rename σ (∑ ν ∈ U, u ν • DPoly α ν) = ∑ ν ∈ U, u ν • DPoly α ν := by
        intro σ
        rw [map_sum]
        refine Finset.sum_congr rfl fun ν _ => by rw [map_smul, rename_DPoly]
      have hsymR : ∀ σ : Equiv.Perm (Fin N),
          MvPolynomial.rename σ (jackEigenvalue α lam • P) = jackEigenvalue α lam • P := by
        intro σ
        rw [hP_sum, map_smul, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun ν _ => by rw [map_smul, rename_monomialSym]
      ext γ
      let μ₀ := sortDesc (fun i => γ i)
      have hμ₀_part : IsPartition μ₀ := isPartition_sortDesc _
      have hcoeff_eq : ∀ F : MvPolynomial (Fin N) ℝ,
          (∀ σ : Equiv.Perm (Fin N), MvPolynomial.rename σ F = F) →
          F.coeff γ = F.coeff (toFinsupp μ₀) := by
        intro F hsym
        have h1 := coeff_rename_perm F (sortPerm (fun i => γ i)).symm γ
        rw [hsym] at h1
        rw [← h1]
        congr 1
      rw [hcoeff_eq _ hsymL, hcoeff_eq _ hsymR]
      rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, hP_sum, MvPolynomial.coeff_sum]
      by_cases hμ₀U : μ₀ ∈ U
      · have hR : ∑ ν ∈ U, (u ν • monomialSym ν).coeff (toFinsupp μ₀) = u μ₀ := by
          rw [Finset.sum_eq_single μ₀]
          · rw [MvPolynomial.coeff_smul, smul_eq_mul,
              coeff_monomialSym_partition hμ₀_part hμ₀_part, if_pos rfl, mul_one]
          · intro ν hν hne
            rw [MvPolynomial.coeff_smul, smul_eq_mul,
              coeff_monomialSym_partition ((mem_dominatedPartitions lam ν).1 hν).1 hμ₀_part,
              if_neg (Ne.symm hne), mul_zero]
          · intro hnot; exact absurd hμ₀U hnot
        rw [hR]
        have hL_split : ∑ ν ∈ U, (u ν • DPoly α ν).coeff (toFinsupp μ₀) =
            u μ₀ * jackEigenvalue α μ₀ +
            ∑ ν ∈ U.filter (fun ν => Dominates μ₀ ν ∧ ν ≠ μ₀),
              u ν * (DPoly α ν).coeff (toFinsupp μ₀) := by
          rw [← Finset.add_sum_erase _ _ hμ₀U]
          congr 1
          · rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_DPoly_self α hμ₀_part]
          · have hsub : U.filter (fun ν => Dominates μ₀ ν ∧ ν ≠ μ₀) ⊆ U.erase μ₀ := by
              intro ν hν
              rcases Finset.mem_filter.1 hν with ⟨hνU, _, hne⟩
              exact Finset.mem_erase.2 ⟨hne, hνU⟩
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun ν _ => by rw [MvPolynomial.coeff_smul, smul_eq_mul]
            · intro ν hν hnot
              rw [MvPolynomial.coeff_smul, smul_eq_mul]
              have hνU : ν ∈ U := Finset.mem_of_mem_erase hν
              have hne : ν ≠ μ₀ := (Finset.mem_erase.1 hν).1
              have hndom : ¬ Dominates μ₀ ν := fun hdom =>
                hnot (Finset.mem_filter.2 ⟨hνU, hdom, hne⟩)
              have hnsup : toFinsupp μ₀ ∉ (DPoly α ν).support := by
                intro hsup
                have hdom := support_DPoly_dominates α ((mem_dominatedPartitions lam ν).1 hνU).1 hsup
                rw [sortDesc_eq_of_mem_orbit hμ₀_part (toFinsupp_mem_orbit μ₀)] at hdom
                exact hndom hdom
              rw [MvPolynomial.notMem_support_iff.1 hnsup, mul_zero]
        rw [hL_split]
        by_cases hμ₀_lam : μ₀ = lam
        · rw [hμ₀_lam]
          have hempty : U.filter (fun ν => Dominates lam ν ∧ ν ≠ lam) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro ν hν ⟨hdom1, hne⟩
            have hdom2 := ((mem_dominatedPartitions lam ν).1 hν).2
            have hlt1 := domWeight_lt_of_dominates_ne hdom1 (Ne.symm hne)
            have hlt2 := domWeight_lt_of_dominates_ne hdom2 hne
            omega
          rw [hempty, Finset.sum_empty, add_zero, mul_comm]
        · rw [← hu_rec μ₀ hμ₀U hμ₀_lam]; ring
      · have hL0 : ∑ ν ∈ U, (u ν • DPoly α ν).coeff (toFinsupp μ₀) = 0 := by
          refine Finset.sum_eq_zero fun ν hν => ?_
          rw [MvPolynomial.coeff_smul, smul_eq_mul]
          have hnsup : toFinsupp μ₀ ∉ (DPoly α ν).support := by
            intro hsup
            have hνp := (mem_dominatedPartitions lam ν).1 hν
            have hdom := support_DPoly_dominates α hνp.1 hsup
            rw [sortDesc_eq_of_mem_orbit hμ₀_part (toFinsupp_mem_orbit μ₀)] at hdom
            exact hμ₀U ((mem_dominatedPartitions lam μ₀).2 ⟨hμ₀_part, dominates_trans hdom hνp.2⟩)
          rw [MvPolynomial.notMem_support_iff.1 hnsup, mul_zero]
        have hR0 : ∑ ν ∈ U, (u ν • monomialSym ν).coeff (toFinsupp μ₀) = 0 := by
          refine Finset.sum_eq_zero fun ν hν => ?_
          rw [MvPolynomial.coeff_smul, smul_eq_mul,
            coeff_monomialSym_partition ((mem_dominatedPartitions lam ν).1 hν).1 hμ₀_part]
          have hne : μ₀ ≠ ν := fun h => hμ₀U (h ▸ hν)
          rw [if_neg hne, mul_zero]
        rw [hL0, hR0, mul_zero]
    intro x hx
    rw [hP_sum, laplaceBeltramiEval_sum]
    have hL : ∑ ν ∈ U, laplaceBeltramiEval α (u ν • monomialSym ν) x =
        MvPolynomial.eval x (∑ ν ∈ U, u ν • DPoly α ν) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [laplaceBeltramiEval_smul, eval_smul_real, eval_DPoly α ν x hx]
    rw [hL, hpoly_eq, eval_smul_real, ← hP_sum]


end Mo417959Proof
end

-- ===== module W22 =====
section
/-! W22 (wCK): the rows of `J^KS_λ / c_λ` are eigenvectors of the Laplace–Beltrami matrix:
`∑_μ A_{λμ} d_{μν}(α) = e_λ(α) A_{λν}`, with `d_{μν} = [x^ν] D(α) m_μ` (generic `α`). -/

open MvPolynomial Finset
open Mo417959Defs Mo417959Proof

namespace KSJ

noncomputable section

open Classical

variable {N : ℕ}

lemma rename_of_sym {f : Pn N} (hf : IsSym f) (σ : Equiv.Perm (Fin N)) : rename σ f = f := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul g x y _ ih =>
    rw [Equiv.Perm.coe_mul, ← rename_rename, ih]
    exact hf x y

lemma coeff_perm_of_sym {f : Pn N} (hf : IsSym f) (σ : Equiv.Perm (Fin N)) (β : Fin N →₀ ℕ) :
    f.coeff (toFinsupp (fun i => β (σ i))) = f.coeff β := by
  have h := coeff_rename_perm f σ.symm β
  rw [rename_of_sym hf] at h
  simpa using h

lemma coeff_sortDesc_of_sym {f : Pn N} (hf : IsSym f) (β : Fin N →₀ ℕ) :
    f.coeff (toFinsupp (sortDesc (fun i => β i))) = f.coeff β :=
  coeff_perm_of_sym hf (sortPerm (fun i => β i)) β

theorem sym_decomp {f : Pn N} (hf : IsSym f) (P : Finset (Fin N → ℕ))
    (hP : ∀ μ ∈ P, IsPartition μ)
    (hsupp : ∀ β : Fin N →₀ ℕ, f.coeff β ≠ 0 → sortDesc (fun i => β i) ∈ P) :
    f = ∑ μ ∈ P, f.coeff (toFinsupp μ) • monomialSym μ := by
  ext β
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomialSym, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl (fun μ hμ => if_congr (mem_orbit_iff_sortDesc_eq (hP μ hμ) β) rfl rfl)]
  simp only [eq_comm (a := sortDesc _)]
  rw [sum_ite_eq']
  split_ifs with h
  · exact (coeff_sortDesc_of_sym hf β).symm
  · by_contra hne
    exact h (hsupp β hne)

variable [NeZero N] {lam : Fin N → ℕ}

lemma card_box (hlam : Antitone lam) : Fintype.card (Box (etaExt lam)) = ∑ r, lam r := by
  set M := ∑ r, lam r
  have hM : ∀ r, lam r ≤ M := fun r => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ r)
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun s : Box (etaExt lam) => s.1.2) (t := range M)]
  · rw [sum_congr rfl (fun c _ => card_col_eq c)]
    rw [show ∑ c ∈ range M, colLen lam c = ∑ c ∈ range M, min (colLen lam c) N from
      sum_congr rfl (fun c _ => (min_eq_left (colLen_le lam c)).symm)]
    rw [sum_min_colLen lam hlam M hM N le_rfl]
    apply sum_congr rfl; intro r _; rw [if_pos r.isLt]
  · intro s _
    exact mem_range.mpr (lt_of_lt_of_le (lam_row s) (hM _))

lemma sum_cnt {T : Box (etaExt lam) → Fin (N + N)} (hY : InY T) :
    ∑ t, cnt T t = Fintype.card (Box (etaExt lam)) := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun s => unY (T s)) (t := univ)
    (fun _ _ => mem_univ _)]
  apply sum_congr rfl; intro t _
  show (univ.filter (fun s => T s = Fin.natAdd N t)).card = _
  congr 1; apply filter_congr; intro s _
  constructor
  · intro h; rw [h, unY_natAdd]
  · intro h; rw [← h, natAdd_unY (hY s)]

/-- Knop–Sahi triangularity in dominance form. -/
theorem dom_of_coeff_JKS (α : ℝ) (hlam : Antitone lam) (β : Fin N →₀ ℕ)
    (hβ : (JKS α lam).coeff β ≠ 0) : Dominates (sortDesc (fun i => β i)) lam := by
  rw [coeff_JKS] at hβ
  obtain ⟨T, _, hT⟩ := exists_ne_zero_of_sum_ne_zero hβ
  have hT' : Adm0 (etaExt lam) T ∧ InY T ∧ cnt T = β := by
    by_contra h; exact hT (if_neg h)
  obtain ⟨hA, hY, hc⟩ := hT'
  have hcb : ∀ t, cnt T t = β t := fun t => by rw [hc]
  refine ⟨?_, fun k => ?_⟩
  · have h1 : ∑ i, sortDesc (fun i => β i) i = ∑ i, β i :=
      Equiv.sum_comp (sortPerm (fun i => β i)) (fun i => β i)
    rw [h1, ← card_box hlam, ← sum_cnt hY]
    exact sum_congr rfl (fun t _ => (hcb t).symm)
  · set R := (univ.filter (fun i : Fin N => (i : ℕ) < k)).map (sortPerm (fun i => β i)).toEmbedding
    have h1 : (∑ i : Fin N, if (i : ℕ) < k then sortDesc (fun i => β i) i else 0) =
        ∑ t ∈ R, cnt T t := by
      rw [← sum_filter, sum_map]
      apply sum_congr rfl; intro i _
      simp [sortDesc, hcb]
    rw [h1]
    refine le_trans (sum_cnt_le hlam hA hY R) (le_of_eq ?_)
    apply sum_congr rfl; intro r _
    have hRc : R.card = min N k := by rw [card_map, Fin.card_filter_val_lt]
    rw [hRc]
    by_cases hr : (r : ℕ) < k
    · rw [if_pos (lt_min r.isLt hr), if_pos hr]
    · rw [if_neg (fun h' => hr (lt_of_lt_of_le h' (min_le_right _ _))), if_neg hr]

end

end KSJ
end

-- ===== module W22b =====
section
/-! W22b (wCK): eigen-row identity for `J^KS_λ` (generic `α`). -/

open MvPolynomial Finset
open Mo417959Defs Mo417959Proof

namespace KSJ

noncomputable section

open Classical

variable {N : ℕ} [NeZero N] {lam : Fin N → ℕ}

lemma JKS_homog (α : ℝ) (hlam : Antitone lam) :
    (JKS α lam).IsHomogeneous (Fintype.card (Box (etaExt lam))) := by
  rw [← mem_homogeneousSubmodule]
  unfold JKS
  apply Submodule.sum_mem; intro T _
  split_ifs
  · apply Submodule.smul_mem
    rw [prod_phiL]
    split_ifs with hY
    · rw [mem_homogeneousSubmodule]
      apply isHomogeneous_monomial
      rw [← sum_cnt hY]
      exact Finsupp.degree_eq_sum (cnt T)
    · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

lemma lowerHook_pos {α : ℝ} (hα : 0 < α) (s : Box (etaExt lam)) (hlam : Antitone lam) :
    0 < lowerHook α lam ⟨s.1.1, box_row_lt s.2⟩ s.1.2 := by
  unfold lowerHook
  have h1 := lam_row s
  have h2 : (s.1.1 : ℕ) < colLen lam s.1.2 :=
    (lt_colLen_iff hlam _ ⟨s.1.1, box_row_lt s.2⟩).mpr h1
  have h3 : (0 : ℝ) ≤ (lam ⟨s.1.1, box_row_lt s.2⟩ : ℝ) - s.1.2 - 1 := by
    have : (s.1.2 : ℝ) + 1 ≤ (lam ⟨s.1.1, box_row_lt s.2⟩ : ℝ) := by exact_mod_cast h1
    linarith
  have h4 : (1 : ℝ) ≤ ((colLen lam s.1.2 - (s.1.1 : ℕ) : ℕ) : ℝ) := by
    have : 1 ≤ colLen lam s.1.2 - (s.1.1 : ℕ) := by omega
    exact_mod_cast this
  nlinarith [mul_nonneg hα.le h3]

lemma cKS_pos {α : ℝ} (hα : 0 < α) (hlam : Antitone lam) : 0 < cKS α lam :=
  prod_pos (fun s _ => lowerHook_pos hα s hlam)

lemma dom_antisymm {μ ν : Fin N → ℕ} (h1 : Dominates μ ν) (h2 : Dominates ν μ) : μ = ν := by
  by_contra h
  have a := domWeight_lt_of_dominates_ne h1 h
  have b := domWeight_lt_of_dominates_ne h2 (Ne.symm h)
  omega

lemma sortDesc_toFinsupp {μ : Fin N → ℕ} (hμ : IsPartition μ) :
    sortDesc (fun i => toFinsupp μ i) = μ :=
  sortDesc_eq_of_mem_orbit hμ (toFinsupp_mem_orbit μ)

/-- `J^KS_λ` is an eigenfunction of `D(α)` (pointwise at distinct coordinates). -/
theorem JKS_LB {α : ℝ} (hα : 0 < α) (hirr : Irrational α) (hlam : Antitone lam) :
    ∃ E : ℝ, ∀ x : Fin N → ℝ, Function.Injective x →
      laplaceBeltramiEval α (JKS α lam) x = E * eval x (JKS α lam) := by
  set d := Fintype.card (Box (etaExt lam))
  set K : ℝ := α ^ 2 * d - 2 * α * ((N : ℝ) - 1) * d + ∑ k : Fin N, ((k : ℕ) : ℝ) ^ 2
  set s : ℝ := (∑ k, ebar α (etaExt lam) k ^ 2) - ∑ t : Fin N, ((N + t : ℕ) : ℝ) ^ 2
  refine ⟨(s - K) / (2 * α), fun x hx => ?_⟩
  have h1 := eval_Lam_sym α (JKS_sym α lam) (JKS_homog α hlam) x hx
  rw [Lam_JKS hα hirr hlam, MvPolynomial.smul_eval] at h1
  field_simp
  linarith

/-- The eigen-row identity. -/
theorem row_eig {α : ℝ} (hα : 0 < α) (hirr : Irrational α) (hlam : Antitone lam)
    (hne : lam ⟨0, NeZero.pos N⟩ ≠ 0) (ν : Fin N → ℕ) :
    ∑ μ ∈ dominatedPartitions lam, (JKS α lam).coeff (toFinsupp μ) *
      (DPoly α μ).coeff (toFinsupp ν) = jackEigenvalue α lam * (JKS α lam).coeff (toFinsupp ν) := by
  set P := dominatedPartitions lam
  have hP : ∀ μ ∈ P, IsPartition μ := fun μ hμ => ((mem_dominatedPartitions lam μ).mp hμ).1
  have hdec := sym_decomp (JKS_sym α lam) P hP (fun β hβ => (mem_dominatedPartitions lam _).mpr
    ⟨isPartition_sortDesc _, dom_of_coeff_JKS α hlam β hβ⟩)
  obtain ⟨E, hE⟩ := JKS_LB hα hirr hlam
  have hpoly : ∑ μ ∈ P, (JKS α lam).coeff (toFinsupp μ) • DPoly α μ = E • JKS α lam := by
    apply sub_eq_zero.mp
    apply mvPoly_eq_zero_of_eval_injective
    intro x hx
    have hL : laplaceBeltramiEval α (JKS α lam) x =
        ∑ μ ∈ P, (JKS α lam).coeff (toFinsupp μ) * eval x (DPoly α μ) := by
      conv_lhs => rw [hdec]
      rw [laplaceBeltramiEval_sum]
      apply sum_congr rfl; intro μ _
      rw [laplaceBeltramiEval_smul, eval_DPoly α μ x hx]
    rw [map_sub, MvPolynomial.smul_eval, ← hE x hx, hL, map_sum, sub_eq_zero]
    apply sum_congr rfl; intro μ _
    rw [MvPolynomial.smul_eval]
  have hcoeff : ∀ ν : Fin N → ℕ, ∑ μ ∈ P, (JKS α lam).coeff (toFinsupp μ) *
      (DPoly α μ).coeff (toFinsupp ν) = E * (JKS α lam).coeff (toFinsupp ν) := by
    intro ν
    have := congrArg (fun f => MvPolynomial.coeff (toFinsupp ν) f) hpoly
    simp only [coeff_sum, coeff_smul, smul_eq_mul] at this
    exact this
  -- identify `E`
  have hlamP : lam ∈ P := (mem_dominatedPartitions lam lam).mpr ⟨hlam, dominates_refl lam⟩
  have hdiag := hcoeff lam
  rw [← add_sum_erase _ _ hlamP] at hdiag
  rw [sum_eq_zero (fun μ hμ => ?_), add_zero] at hdiag
  · rw [coeff_DPoly_self α hlam] at hdiag
    have hc : (JKS α lam).coeff (toFinsupp lam) ≠ 0 := by
      have := lemmaN α hlam hne
      rw [show toFinsupp lam = Finsupp.equivFunOnFinite.symm lam from rfl, this]
      exact (cKS_pos hα hlam).ne'
    have hEe : E = jackEigenvalue α lam := by
      have h' : (JKS α lam).coeff (toFinsupp lam) * E =
          (JKS α lam).coeff (toFinsupp lam) * jackEigenvalue α lam := by linarith
      exact mul_left_cancel₀ hc h'
    rw [hcoeff ν, hEe]
  · have hμP := (mem_erase.mp hμ)
    by_cases hc : (JKS α lam).coeff (toFinsupp μ) = 0
    · rw [hc, zero_mul]
    · by_cases hd : (DPoly α μ).coeff (toFinsupp lam) = 0
      · rw [hd, mul_zero]
      · exfalso
        have h1 := support_DPoly_dominates α (hP μ hμP.2) (mem_support_iff.mpr hd)
        rw [sortDesc_toFinsupp hlam] at h1
        have h2 := ((mem_dominatedPartitions lam μ).mp hμP.2).2
        exact hμP.1 (dom_antisymm h2 h1)

end

end KSJ
end

-- ===== module W23 =====
section
/-! W23 (wCK): products of elementary symmetric polynomials `e_λ = ∏_k e_{λ_k}`:
coefficients as counts of set families, the symmetry `[x^μ] e_λ = [x^λ] e_μ`,
triangularity `e_λ = m_{λ'} + lower`. -/

open MvPolynomial Finset
open Mo417959Defs Mo417959Proof

namespace KSJ

noncomputable section

open Classical

variable {N : ℕ}

def eprod (lam : Fin N → ℕ) : Pn N := ∏ k, esymm (Fin N) ℝ (lam k)

/-- Content of a family of sets. -/
def fcont (f : Fin N → Finset (Fin N)) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (univ.filter (fun k => i ∈ f k)).card)

def fam (lam : Fin N → ℕ) : Finset (Fin N → Finset (Fin N)) :=
  Fintype.piFinset (fun k => powersetCard (lam k) (univ : Finset (Fin N)))

lemma mem_fam {lam : Fin N → ℕ} {f : Fin N → Finset (Fin N)} :
    f ∈ fam lam ↔ ∀ k, (f k).card = lam k := by
  simp [fam, Fintype.mem_piFinset, mem_powersetCard]

lemma eprod_expand (lam : Fin N → ℕ) :
    eprod lam = ∑ f ∈ fam lam, monomial (fcont f) (1 : ℝ) := by
  unfold eprod fam
  simp only [esymm_eq_sum_monomial]
  rw [prod_univ_sum]
  apply sum_congr rfl; intro f _
  rw [← monomial_sum_one]
  refine congrArg (fun b => monomial b (1 : ℝ)) ?_
  ext i
  show (∑ k, ∑ j ∈ f k, Finsupp.single j 1) i = (univ.filter (fun k => i ∈ f k)).card
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]
  rw [card_filter]
  apply sum_congr rfl; intro k _
  rw [sum_ite_eq']

lemma coeff_eprod (lam : Fin N → ℕ) (β : Fin N →₀ ℕ) :
    (eprod lam).coeff β = (((fam lam).filter (fun f => fcont f = β)).card : ℝ) := by
  rw [eprod_expand, coeff_sum]
  simp only [coeff_monomial]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

def transp (f : Fin N → Finset (Fin N)) : Fin N → Finset (Fin N) :=
  fun i => univ.filter (fun k => i ∈ f k)

lemma transp_transp (f : Fin N → Finset (Fin N)) : transp (transp f) = f := by
  funext k; ext i; simp [transp]

/-- `[x^μ] e_λ = [x^λ] e_μ` (0-1 matrices). -/
theorem eprod_symm (lam μ : Fin N → ℕ) :
    (eprod lam).coeff (toFinsupp μ) = (eprod μ).coeff (toFinsupp lam) := by
  rw [coeff_eprod, coeff_eprod]
  congr 1
  apply card_nbij' transp transp
  · intro f hf
    simp only [mem_coe, mem_filter] at hf ⊢
    refine ⟨mem_fam.mpr (fun i => ?_), ?_⟩
    · have := congrArg (fun g => g i) hf.2
      simpa [fcont, transp] using this
    · ext k
      show (univ.filter (fun i => k ∈ transp f i)).card = lam k
      rw [← (mem_fam.mp hf.1) k]
      congr 1; ext i; simp [transp]
  · intro g hg
    simp only [mem_coe, mem_filter] at hg ⊢
    refine ⟨mem_fam.mpr (fun i => ?_), ?_⟩
    · have := congrArg (fun g' => g' i) hg.2
      simpa [fcont, transp] using this
    · ext k
      show (univ.filter (fun i => k ∈ transp g i)).card = μ k
      rw [← (mem_fam.mp hg.1) k]
      congr 1; ext i; simp [transp]
  · intro f _; exact transp_transp f
  · intro g _; exact transp_transp g

/-- Conjugate partition (as a function on `Fin N`). -/
def conj (lam : Fin N → ℕ) : Fin N → ℕ := fun c => colLen lam c

lemma conj_antitone (lam : Fin N → ℕ) : Antitone (conj lam) := fun a b hab => by
  have h := Fin.le_def.mp hab
  unfold conj colLen
  exact card_le_card (fun r hr => by
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    omega)

/-- `e_λ` is dominated by `λ'`. -/
theorem dom_of_coeff_eprod {lam : Fin N → ℕ} (hlam : Antitone lam) (hN : ∀ k, lam k ≤ N)
    (β : Fin N →₀ ℕ) (hβ : (eprod lam).coeff β ≠ 0) : Dominates (sortDesc (fun i => β i)) (conj lam) := by
  rw [coeff_eprod] at hβ
  obtain ⟨f, hf⟩ := card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hβ))
  simp only [mem_filter] at hf
  obtain ⟨hfam, hc⟩ := hf
  have hcard := mem_fam.mp hfam
  have hcb : ∀ i, (univ.filter (fun k => i ∈ f k)).card = β i := fun i => by rw [← hc]; rfl
  -- prefix bound
  have hbound : ∀ R : Finset (Fin N), ∑ i ∈ R, β i ≤
      ∑ c : Fin N, if (c : ℕ) < R.card then conj lam c else 0 := by
    intro R
    have h1 := sfl_ineq univ f R
    simp only [hcb, hcard] at h1
    refine le_trans h1 (le_of_eq ?_)
    -- Σ_k min(λ_k, j) = Σ_{c<j} λ'_c
    have hj : R.card ≤ N := le_trans (card_le_univ _) (by simp)
    rw [show ∑ k : Fin N, min (lam k) R.card =
        ∑ k : Fin N, (univ.filter (fun c : Fin N => (c : ℕ) < R.card ∧ (c : ℕ) < lam k)).card from
      sum_congr rfl (fun k _ => by
        rw [show univ.filter (fun c : Fin N => (c : ℕ) < R.card ∧ (c : ℕ) < lam k) =
          univ.filter (fun c : Fin N => (c : ℕ) < min (lam k) R.card) from
            filter_congr (fun c _ => by rw [lt_min_iff]; tauto)]
        rw [card_lt_val _ (le_trans (min_le_right _ _) hj)])]
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl; intro c _
    by_cases hc : (c : ℕ) < R.card
    · simp only [hc, true_and, if_true]
      rw [← card_filter]; rfl
    · simp [hc]
  refine ⟨?_, fun k => ?_⟩
  · have h1 : ∑ i, sortDesc (fun i => β i) i = ∑ i, β i :=
      Equiv.sum_comp (sortPerm (fun i => β i)) (fun i => β i)
    rw [h1]
    have h2 : ∑ i, β i = ∑ k, lam k := by
      rw [← sum_congr rfl (fun i _ => hcb i)]
      rw [sum_content (N := N) univ f univ]
      apply sum_congr rfl; intro k _; rw [univ_inter, hcard]
    rw [h2]
    have h3 := sum_min_colLen lam hlam N hN N le_rfl
    simp only [Fin.is_lt, if_true] at h3
    rw [← h3]
    unfold conj
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl; intro c _
    exact min_eq_left (colLen_le lam c)
  · set R := (univ.filter (fun i : Fin N => (i : ℕ) < k)).map (sortPerm (fun i => β i)).toEmbedding
    have h1 : (∑ i : Fin N, if (i : ℕ) < k then sortDesc (fun i => β i) i else 0) = ∑ t ∈ R, β t := by
      rw [← sum_filter, sum_map]
      apply sum_congr rfl; intro i _
      simp [sortDesc]
    rw [h1]
    refine le_trans (hbound R) (le_of_eq ?_)
    apply sum_congr rfl; intro r _
    have hRc : R.card = min N k := by rw [card_map, Fin.card_filter_val_lt]
    rw [hRc]
    by_cases hr : (r : ℕ) < k
    · rw [if_pos (lt_min r.isLt hr), if_pos hr]
    · rw [if_neg (fun h' => hr (lt_of_lt_of_le h' (min_le_right _ _))), if_neg hr]

/-- The leading coefficient: `[x^{λ'}] e_λ = 1`. -/
theorem coeff_eprod_conj {lam : Fin N → ℕ} (hlam : Antitone lam) (hN : ∀ k, lam k ≤ N) :
    (eprod lam).coeff (toFinsupp (conj lam)) = 1 := by
  rw [coeff_eprod]
  have key : (fam lam).filter (fun f => fcont f = toFinsupp (conj lam)) =
      {fun k => univ.filter (fun i : Fin N => (i : ℕ) < lam k)} := by
    ext f
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hfam, hc⟩
      funext k
      apply sfl_eq univ f lam (fun k _ => mem_fam.mp hfam k) (fun k _ => hN k) _ k (mem_univ k)
      intro i
      have h' : (univ.filter (fun k => i ∈ f k)).card = colLen lam i := congrArg (fun g => g i) hc
      rw [h']; rfl
    · rintro rfl
      refine ⟨mem_fam.mpr (fun k => card_lt_val _ (hN k)), ?_⟩
      ext i
      show (univ.filter (fun k => i ∈ univ.filter (fun i : Fin N => (i : ℕ) < lam k))).card =
        colLen lam i
      unfold colLen
      congr 1; ext k; simp
  rw [key, card_singleton, Nat.cast_one]

end

end KSJ
end

-- ===== module W23b =====
section
/-! W23b (wCK): `e_λ` is an eigenfunction of `D(0)` (the first-order part of `D(α)`). -/

open MvPolynomial Finset
open Mo417959Defs Mo417959Proof

namespace KSJ

noncomputable section

open Classical

variable {N : ℕ}

def oneR (r : ℕ) : Fin N → ℕ := fun i => if (i : ℕ) < r then 1 else 0

lemma oneR_antitone (r : ℕ) : Antitone (oneR (N := N) r) := by
  intro a b hab
  unfold oneR
  have := Fin.le_def.mp hab
  split_ifs <;> omega

lemma sum_oneR {r : ℕ} (hr : r ≤ N) : ∑ i, oneR (N := N) r i = r := by
  unfold oneR
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one, card_lt_val _ hr]

lemma eq_oneR {r : ℕ} {ν : Fin N → ℕ} (hν : Antitone ν) (h1 : ∀ i, ν i ≤ 1)
    (hs : ∑ i, ν i = r) : ν = oneR r := by
  set S := univ.filter (fun i => ν i = 1)
  have hS : ∀ a b, b ≤ a → a ∈ S → b ∈ S := by
    intro a b hba ha
    simp only [S, mem_filter, mem_univ, true_and] at ha ⊢
    have := hν hba; have := h1 b; omega
  have hcard : S.card = r := by
    rw [← hs, card_eq_sum_ones, sum_filter]
    apply sum_congr rfl; intro i _
    have := h1 i
    split_ifs with h
    · rw [h]
    · omega
  funext i
  have hi := mem_iff_lt_card_of_downClosed S hS i
  rw [hcard] at hi
  simp only [S, mem_filter, mem_univ, true_and] at hi
  have h1i := h1 i
  unfold oneR
  split_ifs with h
  · exact hi.mpr h
  · have hne : ν i ≠ 1 := fun e => h (hi.mp e)
    omega

lemma dom_oneR_eq {r : ℕ} (hr : r ≤ N) {ν : Fin N → ℕ} (hν : IsPartition ν)
    (hd : Dominates ν (oneR r)) : ν = oneR r := by
  apply eq_oneR hν
  · intro i
    have h1 := hd.2 1
    have h0 : ∀ f : Fin N → ℕ, (∑ j : Fin N, if (j : ℕ) < 1 then f j else 0) =
        if h : 0 < N then f ⟨0, h⟩ else 0 := by
      intro f
      split_ifs with h
      · rw [← sum_filter]
        rw [show univ.filter (fun j : Fin N => (j : ℕ) < 1) = {⟨0, h⟩} from by
          ext j; simp [Fin.ext_iff]]
        rw [sum_singleton]
      · exact sum_eq_zero (fun j _ => absurd j.isLt (by omega))
    rw [h0, h0] at h1
    have hpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    rw [dif_pos hpos, dif_pos hpos] at h1
    have h2 : oneR (N := N) r ⟨0, hpos⟩ ≤ 1 := by unfold oneR; split_ifs <;> omega
    have h3 := hν (show (⟨0, hpos⟩ : Fin N) ≤ i from Fin.le_def.mpr (Nat.zero_le _))
    omega
  · rw [hd.1, sum_oneR hr]

lemma IsSym_esymm (r : ℕ) : IsSym (esymm (Fin N) ℝ r) := by
  intro i j
  exact esymm_isSymmetric (Fin N) ℝ r (Equiv.swap i j)

lemma esymm_eq_mono {r : ℕ} (hr : r ≤ N) : esymm (Fin N) ℝ r = monomialSym (oneR r) := by
  have hP : ∀ μ ∈ ({oneR r} : Finset (Fin N → ℕ)), IsPartition μ := by
    intro μ hμ; rw [mem_singleton.mp hμ]; exact oneR_antitone r
  have hsupp : ∀ β : Fin N →₀ ℕ, (esymm (Fin N) ℝ r).coeff β ≠ 0 →
      sortDesc (fun i => β i) ∈ ({oneR r} : Finset (Fin N → ℕ)) := by
    intro β hβ
    rw [esymm_eq_sum_monomial, coeff_sum] at hβ
    obtain ⟨t, ht, hne⟩ := exists_ne_zero_of_sum_ne_zero hβ
    rw [coeff_monomial] at hne
    have hb : (∑ i ∈ t, Finsupp.single i 1 : Fin N →₀ ℕ) = β := by
      by_contra h; exact hne (if_neg h)
    have hbi : ∀ i, β i = if i ∈ t then 1 else 0 := by
      intro i; rw [← hb]
      simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]
      rw [sum_ite_eq']
    rw [mem_singleton]
    apply eq_oneR (isPartition_sortDesc _)
    · intro i; simp only [sortDesc]; rw [hbi]; split_ifs <;> omega
    · rw [show ∑ i, sortDesc (fun i => β i) i = ∑ i, β i from
        Equiv.sum_comp (sortPerm (fun i => β i)) (fun i => β i)]
      simp only [hbi]
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter]
      exact (mem_powersetCard.mp ht).2
  rw [sym_decomp (IsSym_esymm r) {oneR r} hP hsupp, sum_singleton]
  have hc : (esymm (Fin N) ℝ r).coeff (toFinsupp (oneR r)) = 1 := by
    rw [esymm_eq_sum_monomial, coeff_sum]
    rw [sum_eq_single (univ.filter (fun i : Fin N => (i : ℕ) < r))]
    · rw [coeff_monomial, if_pos]
      ext i
      simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply, toFinsupp_apply]
      rw [sum_ite_eq']
      simp [oneR]
    · intro t ht hne
      rw [coeff_monomial, if_neg]
      intro h
      apply hne
      ext i
      have := congrArg (fun g => g i) h
      simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply, toFinsupp_apply,
        oneR] at this
      rw [sum_ite_eq'] at this
      simp only [mem_filter, mem_univ, true_and]
      split_ifs at this with h1 h2 <;> simp_all
    · intro h; exfalso; apply h
      exact mem_powersetCard.mpr ⟨subset_univ _, card_lt_val _ hr⟩
  rw [hc, one_smul]

lemma IsSym_DPoly (α : ℝ) (μ : Fin N → ℕ) : IsSym (DPoly α μ) := fun i j =>
  rename_DPoly α μ (Equiv.swap i j)

lemma DPoly_oneR {r : ℕ} (hr : r ≤ N) :
    DPoly 0 (oneR (N := N) r) = jackEigenvalue 0 (oneR (N := N) r) • monomialSym (oneR (N := N) r) := by
  have hP : ∀ μ ∈ ({oneR r} : Finset (Fin N → ℕ)), IsPartition μ := by
    intro μ hμ; rw [mem_singleton.mp hμ]; exact oneR_antitone r
  have hsupp : ∀ β : Fin N →₀ ℕ, (DPoly 0 (oneR (N := N) r)).coeff β ≠ 0 →
      sortDesc (fun i => β i) ∈ ({oneR r} : Finset (Fin N → ℕ)) := by
    intro β hβ
    rw [mem_singleton]
    exact dom_oneR_eq hr (isPartition_sortDesc _)
      (support_DPoly_dominates 0 (oneR_antitone r) (mem_support_iff.mpr hβ))
  rw [sym_decomp (IsSym_DPoly 0 (oneR r)) {oneR r} hP hsupp, sum_singleton,
    coeff_DPoly_self 0 (oneR_antitone r)]

lemma LB0_mul (P Q : Pn N) (x : Fin N → ℝ) :
    laplaceBeltramiEval 0 (P * Q) x =
      laplaceBeltramiEval 0 P x * eval x Q + eval x P * laplaceBeltramiEval 0 Q x := by
  unfold laplaceBeltramiEval
  simp only [zero_div, zero_mul, zero_add, pderiv_mul, map_add, map_mul, mul_add, sum_add_distrib]
  rw [sum_mul, mul_sum]
  congr 1
  · apply sum_congr rfl; intro i _; rw [sum_mul]; apply sum_congr rfl; intro j _; ring
  · apply sum_congr rfl; intro i _; rw [mul_sum]; apply sum_congr rfl; intro j _; ring

lemma LB0_esymm {r : ℕ} (hr : r ≤ N) (x : Fin N → ℝ) (hx : Function.Injective x) :
    laplaceBeltramiEval 0 (esymm (Fin N) ℝ r) x =
      jackEigenvalue 0 (oneR (N := N) r) * eval x (esymm (Fin N) ℝ r) := by
  rw [esymm_eq_mono hr, eval_DPoly 0 _ x hx, DPoly_oneR hr, MvPolynomial.smul_eval]

theorem LB0_eprod {lam : Fin N → ℕ} (hN : ∀ k, lam k ≤ N) (x : Fin N → ℝ)
    (hx : Function.Injective x) :
    laplaceBeltramiEval 0 (eprod lam) x =
      (∑ k, jackEigenvalue 0 (oneR (N := N) (lam k))) * eval x (eprod lam) := by
  unfold eprod
  have key : ∀ s : Finset (Fin N), laplaceBeltramiEval 0 (∏ k ∈ s, esymm (Fin N) ℝ (lam k)) x =
      (∑ k ∈ s, jackEigenvalue 0 (oneR (N := N) (lam k))) * eval x (∏ k ∈ s, esymm (Fin N) ℝ (lam k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [prod_empty, sum_empty, zero_mul]
      unfold laplaceBeltramiEval
      simp
    | insert k s hk ih =>
      rw [prod_insert hk, LB0_mul, ih, LB0_esymm (hN k) x hx, sum_insert hk, map_mul]
      ring
  exact key univ

end

end KSJ
end

-- ===== module W24a =====
section
/-! W24a (wCK): conjugate partitions: `λ'' = λ`, `|λ'| = |λ|`, conjugation reverses dominance. -/

open MvPolynomial Finset
open Mo417959Defs Mo417959Proof

namespace KSJ

noncomputable section

open Classical

variable {N : ℕ}

lemma conj_conj {lam : Fin N → ℕ} (hlam : Antitone lam) (hN : ∀ k, lam k ≤ N) :
    conj (conj lam) = lam := by
  funext r
  show (univ.filter (fun c : Fin N => (r : ℕ) < colLen lam c)).card = lam r
  rw [show univ.filter (fun c : Fin N => (r : ℕ) < colLen lam c) =
    univ.filter (fun c : Fin N => (c : ℕ) < lam r) from
      filter_congr (fun c _ => lt_colLen_iff hlam c r)]
  exact card_lt_val _ (hN r)

/-- `∑_{c<k} λ'_c = ∑_r min(λ_r, k)`. -/
lemma prefix_conj (lam : Fin N → ℕ) (hlam : Antitone lam) (k : ℕ) (hk : k ≤ N) :
    (∑ c : Fin N, if (c : ℕ) < k then conj lam c else 0) = ∑ r : Fin N, min (lam r) k := by
  have h1 : ∀ r : Fin N, min (lam r) k =
      (univ.filter (fun c : Fin N => (c : ℕ) < k ∧ (c : ℕ) < lam r)).card := by
    intro r
    rw [show univ.filter (fun c : Fin N => (c : ℕ) < k ∧ (c : ℕ) < lam r) =
      univ.filter (fun c : Fin N => (c : ℕ) < min (lam r) k) from
        filter_congr (fun c _ => by rw [lt_min_iff]; tauto)]
    rw [card_lt_val _ (le_trans (min_le_right _ _) hk)]
  simp only [h1, card_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro c _
  by_cases hc : (c : ℕ) < k
  · simp only [hc, true_and, if_true]
    unfold conj colLen
    rw [card_filter]
  · simp [hc]

lemma sum_conj (lam : Fin N → ℕ) (hlam : Antitone lam) (hN : ∀ k, lam k ≤ N) :
    ∑ c, conj lam c = ∑ r, lam r := by
  have := prefix_conj lam hlam N le_rfl
  simp only [Fin.is_lt, if_true] at this
  rw [this]
  exact sum_congr rfl (fun r _ => min_eq_left (hN r))

lemma min_add_sub (a k : ℕ) : min a k + (a - k) = a := by omega

lemma sum_sub_le_of_dom {μ lam : Fin N → ℕ} (hμ : Antitone μ) (hd : Dominates μ lam) (k : ℕ) :
    ∑ r, (μ r - k) ≤ ∑ r, (lam r - k) := by
  set S := univ.filter (fun r : Fin N => k < μ r)
  have hS : ∀ a b, b ≤ a → a ∈ S → b ∈ S := by
    intro a b hba ha
    simp only [S, mem_filter, mem_univ, true_and] at ha ⊢
    exact lt_of_lt_of_le ha (hμ hba)
  set j := S.card
  have hmem : ∀ r : Fin N, k < μ r ↔ (r : ℕ) < j := by
    intro r
    have := mem_iff_lt_card_of_downClosed S hS r
    simpa [S] using this
  have e1 : ∑ r, (μ r - k) = ∑ r : Fin N, if (r : ℕ) < j then μ r - k else 0 := by
    apply sum_congr rfl; intro r _
    split_ifs with h
    · rfl
    · have := (not_congr (hmem r)).mpr h; omega
  have hj : j ≤ N := le_trans (card_le_univ _) (by simp)
  have hcnt : (univ.filter (fun r : Fin N => (r : ℕ) < j)).card = j := card_lt_val _ hj
  have hjk : j * k = ∑ r : Fin N, if (r : ℕ) < j then k else 0 := by
    rw [← sum_filter, sum_const, hcnt, smul_eq_mul]
  have e2 : (∑ r : Fin N, if (r : ℕ) < j then μ r - k else 0) + j * k =
      ∑ r : Fin N, if (r : ℕ) < j then μ r else 0 := by
    rw [hjk, ← sum_add_distrib]
    apply sum_congr rfl; intro r _
    split_ifs with h
    · have := (hmem r).mpr h; omega
    · omega
  have e3 : (∑ r : Fin N, if (r : ℕ) < j then lam r else 0) ≤
      (∑ r : Fin N, if (r : ℕ) < j then lam r - k else 0) + j * k := by
    rw [hjk, ← sum_add_distrib]
    apply sum_le_sum; intro r _
    split_ifs <;> omega
  have e4 : (∑ r : Fin N, if (r : ℕ) < j then lam r - k else 0) ≤ ∑ r, (lam r - k) := by
    apply sum_le_sum; intro r _; split_ifs <;> omega
  have hp := hd.2 j
  rw [e1]
  omega

/-- Conjugation reverses dominance. -/
theorem dom_conj {μ lam : Fin N → ℕ} (hμ : Antitone μ) (hlam : Antitone lam)
    (hμN : ∀ k, μ k ≤ N) (hlN : ∀ k, lam k ≤ N) (hd : Dominates μ lam) :
    Dominates (conj lam) (conj μ) := by
  refine ⟨by rw [sum_conj lam hlam hlN, sum_conj μ hμ hμN, hd.1], fun k => ?_⟩
  by_cases hk : k ≤ N
  · rw [prefix_conj lam hlam k hk, prefix_conj μ hμ k hk]
    have h1 := sum_sub_le_of_dom hμ hd k
    have h2 : ∑ r, min (lam r) k + ∑ r, (lam r - k) = ∑ r, lam r := by
      rw [← sum_add_distrib]; exact sum_congr rfl (fun r _ => min_add_sub _ _)
    have h3 : ∑ r, min (μ r) k + ∑ r, (μ r - k) = ∑ r, μ r := by
      rw [← sum_add_distrib]; exact sum_congr rfl (fun r _ => min_add_sub _ _)
    have h4 := hd.1
    omega
  · have e : ∀ f : Fin N → ℕ, (∑ c : Fin N, if (c : ℕ) < k then f c else 0) = ∑ c, f c :=
      fun f => sum_congr rfl (fun c _ => if_pos (by have := c.isLt; omega))
    rw [e, e, sum_conj lam hlam hlN, sum_conj μ hμ hμN, hd.1]

end

end KSJ
end

-- ===== module W24b =====
section
/-! W24b (wCK): matrix facts for the dual Cauchy identity (generic `α`). -/

open MvPolynomial Finset
open Mo417959Defs Mo417959Proof

namespace KSJ

noncomputable section

open Classical

variable {N : ℕ}

def Par (N n : ℕ) : Finset (Fin N → ℕ) :=
  ((univ : Finset (Fin N → Fin (n + 1))).image (fun f i => (f i : ℕ))).filter
    (fun μ => Antitone μ ∧ ∑ i, μ i = n)

lemma mem_Par {n : ℕ} {μ : Fin N → ℕ} : μ ∈ Par N n ↔ Antitone μ ∧ ∑ i, μ i = n := by
  unfold Par
  simp only [mem_filter, mem_image, mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨fun i => ⟨μ i, ?_⟩, funext (fun i => rfl)⟩, h⟩
    have := single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)
    rw [h.2] at this; omega

lemma le_of_Par {n : ℕ} {μ : Fin N → ℕ} (h : μ ∈ Par N n) (k : Fin N) : μ k ≤ n := by
  have := single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ k)
  rw [(mem_Par.mp h).2] at this; exact this

lemma conj_mem_Par {n : ℕ} (hnN : n ≤ N) {μ : Fin N → ℕ} (h : μ ∈ Par N n) : conj μ ∈ Par N n :=
  mem_Par.mpr ⟨conj_antitone μ, by
    rw [sum_conj μ (mem_Par.mp h).1 (fun k => le_trans (le_of_Par h k) hnN), (mem_Par.mp h).2]⟩

def Amat [NeZero N] (α : ℝ) (κ lam : Fin N → ℕ) : ℝ := (JKS α κ).coeff (toFinsupp lam) / cKS α κ
def dmat (α : ℝ) (μ ν : Fin N → ℕ) : ℝ := (DPoly α μ).coeff (toFinsupp ν)
def Mmat (lam μ : Fin N → ℕ) : ℝ := (eprod lam).coeff (toFinsupp μ)
def kap (lam : Fin N → ℕ) : ℝ := ∑ k, jackEigenvalue 0 (oneR (N := N) (lam k))

lemma dmat_split (α : ℝ) {μ ν : Fin N → ℕ} (hμ : IsPartition μ) (hν : IsPartition ν) :
    dmat α μ ν = α * (partitionBConj μ : ℝ) * (if ν = μ then 1 else 0) + dmat 0 μ ν := by
  unfold dmat DPoly
  simp only [coeff_add, coeff_smul, smul_eq_mul, coeff_monomialSym_partition hμ hν, zero_mul,
    zero_add]

lemma dmat_dom [NeZero N] (α : ℝ) {μ ν : Fin N → ℕ} (hμ : IsPartition μ) (hν : IsPartition ν)
    (h : dmat α μ ν ≠ 0) : Dominates ν μ := by
  have := support_DPoly_dominates α hμ (mem_support_iff.mpr h)
  rwa [sortDesc_toFinsupp hν] at this

lemma dmat_self (α : ℝ) {μ : Fin N → ℕ} (hμ : IsPartition μ) : dmat α μ μ = jackEigenvalue α μ :=
  coeff_DPoly_self α hμ

lemma Mmat_symm (lam μ : Fin N → ℕ) : Mmat lam μ = Mmat μ lam := eprod_symm lam μ

lemma IsSym_eprod (lam : Fin N → ℕ) : IsSym (eprod lam) := by
  intro i j; unfold eprod; rw [map_prod]
  exact prod_congr rfl (fun k _ => IsSym_esymm (lam k) i j)

variable [NeZero N]

lemma Amat_self {α : ℝ} (hα : 0 < α) {κ : Fin N → ℕ} (hκ : Antitone κ)
    (hne : κ ⟨0, NeZero.pos N⟩ ≠ 0) : Amat α κ κ = 1 := by
  unfold Amat
  rw [show toFinsupp κ = Finsupp.equivFunOnFinite.symm κ from rfl, lemmaN α hκ hne]
  exact div_self (cKS_pos hα hκ).ne'

lemma Amat_dom (α : ℝ) {κ lam : Fin N → ℕ} (hκ : Antitone κ) (hl : IsPartition lam)
    (h : Amat α κ lam ≠ 0) : Dominates lam κ := by
  have h' : (JKS α κ).coeff (toFinsupp lam) ≠ 0 := by
    intro e; apply h; unfold Amat; rw [e, zero_div]
  have := dom_of_coeff_JKS α hκ _ h'
  rwa [sortDesc_toFinsupp hl] at this

lemma ne_zero_of_Par {n : ℕ} (hn : 1 ≤ n) {κ : Fin N → ℕ} (h : κ ∈ Par N n) :
    κ ⟨0, NeZero.pos N⟩ ≠ 0 := by
  intro h0
  have hz : ∀ k, κ k = 0 := fun k => by
    have := (mem_Par.mp h).1 (show (⟨0, NeZero.pos N⟩ : Fin N) ≤ k from Fin.le_def.mpr (Nat.zero_le _))
    omega
  have := (mem_Par.mp h).2
  simp [hz] at this; omega

lemma dominated_sub_Par {n : ℕ} {κ : Fin N → ℕ} (h : κ ∈ Par N n) :
    dominatedPartitions κ ⊆ Par N n := by
  intro μ hμ
  obtain ⟨h1, h2⟩ := (mem_dominatedPartitions κ μ).mp hμ
  exact mem_Par.mpr ⟨h1, by rw [h2.1, (mem_Par.mp h).2]⟩

/-- Rows of `A` are eigenvectors of `d(α)`. -/
theorem Amat_row {α : ℝ} (hα : 0 < α) (hirr : Irrational α) {n : ℕ} (hn : 1 ≤ n)
    {κ : Fin N → ℕ} (hκ : κ ∈ Par N n) (ν : Fin N → ℕ) :
    ∑ μ ∈ Par N n, Amat α κ μ * dmat α μ ν = jackEigenvalue α κ * Amat α κ ν := by
  have hκa := (mem_Par.mp hκ).1
  have h := row_eig hα hirr hκa (ne_zero_of_Par hn hκ) ν
  have hsub : ∑ μ ∈ Par N n, (JKS α κ).coeff (toFinsupp μ) * dmat α μ ν =
      ∑ μ ∈ dominatedPartitions κ, (JKS α κ).coeff (toFinsupp μ) * dmat α μ ν := by
    symm
    apply sum_subset (dominated_sub_Par hκ)
    intro μ hμ hμ'
    have hc : (JKS α κ).coeff (toFinsupp μ) = 0 := by
      by_contra hc
      apply hμ'
      have := dom_of_coeff_JKS α hκa _ hc
      rw [sortDesc_toFinsupp (mem_Par.mp hμ).1] at this
      exact (mem_dominatedPartitions κ μ).mpr ⟨(mem_Par.mp hμ).1, this⟩
    rw [hc, zero_mul]
  unfold Amat
  have e : ∑ μ ∈ Par N n, (JKS α κ).coeff (toFinsupp μ) / cKS α κ * dmat α μ ν =
      (∑ μ ∈ Par N n, (JKS α κ).coeff (toFinsupp μ) * dmat α μ ν) / cKS α κ := by
    rw [sum_div]; apply sum_congr rfl; intro μ _; ring
  rw [e, hsub]
  unfold dmat at *
  rw [h]; ring

/-- `e_λ` rows are eigenvectors of `d(0)`. -/
theorem Mmat_row {n : ℕ} (hnN : n ≤ N) {lam : Fin N → ℕ} (hl : lam ∈ Par N n) (μ : Fin N → ℕ) :
    ∑ ρ ∈ Par N n, Mmat lam ρ * dmat 0 ρ μ = kap lam * Mmat lam μ := by
  have hla := (mem_Par.mp hl).1
  have hN : ∀ k, lam k ≤ N := fun k => le_trans (le_of_Par hl k) hnN
  have hP : ∀ ρ ∈ Par N n, IsPartition ρ := fun ρ h => (mem_Par.mp h).1
  have hdec := sym_decomp (IsSym_eprod lam) (Par N n) hP (fun β hβ => by
    have hd := dom_of_coeff_eprod hla hN β hβ
    refine mem_Par.mpr ⟨isPartition_sortDesc _, ?_⟩
    rw [hd.1, sum_conj lam hla hN, (mem_Par.mp hl).2])
  have hpoly : ∑ ρ ∈ Par N n, Mmat lam ρ • DPoly 0 ρ = kap lam • eprod lam := by
    apply sub_eq_zero.mp
    apply mvPoly_eq_zero_of_eval_injective
    intro x hx
    have hL : laplaceBeltramiEval 0 (eprod lam) x =
        ∑ ρ ∈ Par N n, Mmat lam ρ * eval x (DPoly 0 ρ) := by
      conv_lhs => rw [hdec]
      rw [laplaceBeltramiEval_sum]
      apply sum_congr rfl; intro ρ _
      rw [laplaceBeltramiEval_smul, eval_DPoly 0 ρ x hx]; rfl
    rw [map_sub, MvPolynomial.smul_eval, map_sum]
    unfold kap
    rw [← LB0_eprod hN x hx, hL, sub_eq_zero]
    apply sum_congr rfl; intro ρ _
    rw [MvPolynomial.smul_eval]
  have := congrArg (fun f => MvPolynomial.coeff (toFinsupp μ) f) hpoly
  simp only [coeff_sum, coeff_smul, smul_eq_mul] at this
  exact this

end

end KSJ
end

-- ===== module W24c =====
section
/-! W24c (wCK): eigenvalue identities and the Sylvester uniqueness argument:
`∑_κ A_{κλ}(α) A_{κ'μ}(1/α) = [x^μ] e_λ` for generic `α`. -/

open MvPolynomial Finset
open Mo417959Defs Mo417959Proof

namespace KSJ

noncomputable section

open Classical

variable {N : ℕ}

lemma partitionBConj_eq {ν : Fin N → ℕ} (hν : Antitone ν) (hN : ∀ k, ν k ≤ N)
    (hs : ∑ i, ν i ≤ N) : partitionBConj ν = partitionB (conj ν) := by
  unfold partitionBConj partitionB conj colLen
  rw [Fin.sum_univ_eq_sum_range (fun k => k * (univ.filter (fun i : Fin N => k < ν i)).card) N]
  have h0 : ∀ k, ∑ i, ν i ≤ k → (univ.filter (fun i : Fin N => k < ν i)).card = 0 := by
    intro k hk
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i _ h
    have := single_le_sum (fun j _ => Nat.zero_le (ν j)) (mem_univ i)
    omega
  rw [← sum_range_add_sum_Ico _ hs]
  rw [sum_eq_zero (s := Ico _ N) (fun k hk => by rw [h0 k (mem_Ico.mp hk).1, mul_zero]), add_zero]

lemma partitionB_oneR_two {r : ℕ} (hr : r ≤ N) : 2 * partitionB (oneR (N := N) r) = r * (r - 1) := by
  unfold partitionB oneR
  simp only [mul_ite, mul_one, mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < r then k else 0) N]
  rw [← sum_range_add_sum_Ico _ hr]
  rw [sum_eq_zero (s := Ico r N) (fun k hk => if_neg (by have := (mem_Ico.mp hk).1; omega)),
    add_zero]
  rw [sum_congr rfl (fun k hk => if_pos (mem_range.mp hk)), mul_comm, sum_range_id_mul_two]

/-- `b(λ') + κ_λ = (N - 1)|λ|`. -/
lemma kap_eq {n : ℕ} (hnN : n ≤ N) {lam : Fin N → ℕ} (hl : lam ∈ Par N n) :
    (partitionBConj lam : ℝ) + kap lam = ((N : ℝ) - 1) * n := by
  have hN : ∀ k, lam k ≤ N := fun k => le_trans (le_of_Par hl k) hnN
  unfold kap jackEigenvalue
  rw [partitionBConj_cast]
  have hb : ∀ k, (partitionB (oneR (N := N) (lam k)) : ℝ) = (lam k : ℝ) * ((lam k : ℝ) - 1) / 2 := by
    intro k
    have h2 := partitionB_oneR_two (N := N) (hN k)
    rcases Nat.eq_zero_or_pos (lam k) with h | h
    · rw [h] at h2 ⊢; simp at h2 ⊢; exact_mod_cast (by omega : partitionB (oneR (N := N) 0) = 0)
    · have h2' : (2 : ℝ) * (partitionB (oneR (N := N) (lam k)) : ℝ) = (lam k : ℝ) * ((lam k - 1 : ℕ) : ℝ) := by
        exact_mod_cast h2
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h2'
      linarith
  have hs : ∀ k, (∑ i, (oneR (N := N) (lam k) i : ℝ)) = (lam k : ℝ) := by
    intro k; exact_mod_cast sum_oneR (hN k)
  simp only [hb, hs, zero_mul, zero_sub]
  rw [← (mem_Par.mp hl).2]
  push_cast
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl; intro k _
  ring

lemma jack_conj {α : ℝ} (hα : 0 < α) {n : ℕ} (hnN : n ≤ N) {κ : Fin N → ℕ} (hκ : κ ∈ Par N n) :
    jackEigenvalue α κ + α * jackEigenvalue α⁻¹ (conj κ) = (1 + α) * (((N : ℝ) - 1) * n) := by
  have hκa := (mem_Par.mp hκ).1
  have hN : ∀ k, κ k ≤ N := fun k => le_trans (le_of_Par hκ k) hnN
  have hc := conj_mem_Par hnN hκ
  have hcN : ∀ k, conj κ k ≤ N := fun k => le_trans (le_of_Par hc k) hnN
  have e1 : partitionBConj κ = partitionB (conj κ) :=
    partitionBConj_eq hκa hN (by rw [(mem_Par.mp hκ).2]; exact hnN)
  have e2 : partitionBConj (conj κ) = partitionB κ := by
    rw [partitionBConj_eq (conj_antitone κ) hcN (by rw [(mem_Par.mp hc).2]; exact hnN),
      conj_conj hκa hN]
  unfold jackEigenvalue
  rw [e1, e2]
  have s1 : (∑ i, (κ i : ℝ)) = n := by exact_mod_cast (mem_Par.mp hκ).2
  have s2 : (∑ i, (conj κ i : ℝ)) = n := by exact_mod_cast (mem_Par.mp hc).2
  rw [s1, s2]
  field_simp
  ring

end

end KSJ
end

-- ===== module W24d =====
section
/-! W24d (wCK): the dual Cauchy identity in coefficient form (generic `α`):
`∑_κ A_{κλ}(α) A_{κ'μ}(1/α) = [x^μ] e_λ`. -/

open MvPolynomial Finset
open Mo417959Defs Mo417959Proof

namespace KSJ

noncomputable section

open Classical

variable {N : ℕ} [NeZero N]

def Smat (α : ℝ) (n : ℕ) (lam μ : Fin N → ℕ) : ℝ :=
  ∑ κ ∈ Par N n, Amat α κ lam * Amat α⁻¹ (conj κ) μ

lemma domWeight_le (μ : Fin N → ℕ) {n : ℕ} (h : μ ∈ Par N n) : domWeight μ ≤ N * n := by
  unfold domWeight
  calc ∑ k ∈ range N, prefixSum μ k ≤ ∑ k ∈ range N, n := by
        apply sum_le_sum; intro k _
        unfold prefixSum
        rw [← (mem_Par.mp h).2]
        apply sum_le_sum; intro i _; split_ifs <;> omega
    _ = N * n := by rw [sum_const, card_range, smul_eq_mul]

theorem Smat_eq {α : ℝ} (hα : 0 < α) (hirr : Irrational α) {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N)
    {lam μ : Fin N → ℕ} (hl : lam ∈ Par N n) (hμ : μ ∈ Par N n) :
    Smat α n lam μ = Mmat lam μ := by
  have hα' : 0 < α⁻¹ := inv_pos.mpr hα
  have hirr' : Irrational α⁻¹ := hirr.inv
  have hPa : ∀ ν ∈ Par N n, IsPartition ν := fun ν h => (mem_Par.mp h).1
  -- Sylvester equation for S
  have hS : ∀ l ∈ Par N n, ∀ m ∈ Par N n, ∑ ρ ∈ Par N n, dmat α ρ l * Smat α n ρ m +
      α * ∑ σ ∈ Par N n, Smat α n l σ * dmat α⁻¹ σ m = (1 + α) * (((N : ℝ) - 1) * n) * Smat α n l m := by
    intro l hl' m hm'
    have h1 : ∑ ρ ∈ Par N n, dmat α ρ l * Smat α n ρ m =
        ∑ κ ∈ Par N n, jackEigenvalue α κ * Amat α κ l * Amat α⁻¹ (conj κ) m := by
      unfold Smat; simp only [mul_sum]; rw [sum_comm]
      apply sum_congr rfl; intro κ hκ
      rw [← Amat_row hα hirr hn hκ l, sum_mul]
      apply sum_congr rfl; intro ρ _; ring
    have h2 : ∑ σ ∈ Par N n, Smat α n l σ * dmat α⁻¹ σ m =
        ∑ κ ∈ Par N n, Amat α κ l * (jackEigenvalue α⁻¹ (conj κ) * Amat α⁻¹ (conj κ) m) := by
      unfold Smat; simp only [sum_mul]; rw [sum_comm]
      apply sum_congr rfl; intro κ hκ
      rw [← Amat_row hα' hirr' hn (conj_mem_Par hnN hκ) m, mul_sum]
      apply sum_congr rfl; intro σ _; ring
    rw [h1, h2, mul_sum, ← sum_add_distrib]
    unfold Smat; rw [mul_sum]
    apply sum_congr rfl; intro κ hκ
    have := jack_conj hα hnN hκ
    rw [show jackEigenvalue α κ * Amat α κ l * Amat α⁻¹ (conj κ) m +
      α * (Amat α κ l * (jackEigenvalue α⁻¹ (conj κ) * Amat α⁻¹ (conj κ) m)) =
      (jackEigenvalue α κ + α * jackEigenvalue α⁻¹ (conj κ)) * (Amat α κ l * Amat α⁻¹ (conj κ) m)
      by ring, this]
  -- Sylvester equation for M
  have hM : ∀ l ∈ Par N n, ∀ m ∈ Par N n, ∑ ρ ∈ Par N n, dmat α ρ l * Mmat ρ m +
      α * ∑ σ ∈ Par N n, Mmat l σ * dmat α⁻¹ σ m = (1 + α) * (((N : ℝ) - 1) * n) * Mmat l m := by
    intro l hl' m hm'
    have h1 : ∑ ρ ∈ Par N n, dmat α ρ l * Mmat ρ m =
        α * (partitionBConj l : ℝ) * Mmat l m + kap m * Mmat l m := by
      rw [sum_congr rfl (fun ρ hρ => by rw [dmat_split α (hPa ρ hρ) (hPa l hl')])]
      simp only [add_mul, sum_add_distrib]
      congr 1
      · rw [sum_eq_single l]
        · rw [if_pos rfl]; ring
        · intro ρ _ hρ; rw [if_neg (Ne.symm hρ)]; ring
        · intro h; exact absurd hl' h
      · rw [Mmat_symm l m, ← Mmat_row hnN hm' l]
        apply sum_congr rfl; intro ρ _; rw [Mmat_symm ρ m]; ring
    have h2 : ∑ σ ∈ Par N n, Mmat l σ * dmat α⁻¹ σ m =
        α⁻¹ * (partitionBConj m : ℝ) * Mmat l m + kap l * Mmat l m := by
      rw [sum_congr rfl (fun σ hσ => by rw [dmat_split α⁻¹ (hPa σ hσ) (hPa m hm')])]
      simp only [mul_add, sum_add_distrib]
      congr 1
      · rw [sum_eq_single m]
        · rw [if_pos rfl]; ring
        · intro σ _ hσ; rw [if_neg (Ne.symm hσ)]; ring
        · intro h; exact absurd hm' h
      · rw [← Mmat_row hnN hl' m]
    rw [h1, h2]
    have k1 := kap_eq hnN hl'
    have k2 := kap_eq hnN hm'
    have hαα : α * α⁻¹ = 1 := mul_inv_cancel₀ hα.ne'
    linear_combination (α * Mmat l m) * k1 + (Mmat l m) * k2 +
      ((partitionBConj m : ℝ) * Mmat l m) * hαα
  -- the difference
  set X : (Fin N → ℕ) → (Fin N → ℕ) → ℝ := fun l m => Smat α n l m - Mmat l m with hX
  have hXeq : ∀ l ∈ Par N n, ∀ m ∈ Par N n, ∑ ρ ∈ Par N n, dmat α ρ l * X ρ m +
      α * ∑ σ ∈ Par N n, X l σ * dmat α⁻¹ σ m = (1 + α) * (((N : ℝ) - 1) * n) * X l m := by
    intro l hl' m hm'
    have a := hS l hl' m hm'
    have b := hM l hl' m hm'
    simp only [hX, mul_sub, sub_mul, sum_sub_distrib]
    linarith
  -- support of X
  have hsupp : ∀ l ∈ Par N n, ∀ m ∈ Par N n, X l m ≠ 0 → Dominates m (conj l) ∧ m ≠ conj l := by
    intro l hl' m hm' hne
    have hlN : ∀ k, l k ≤ N := fun k => le_trans (le_of_Par hl' k) hnN
    refine ⟨?_, ?_⟩
    · by_cases hS0 : Smat α n l m = 0
      · have hM0 : Mmat l m ≠ 0 := by intro h; apply hne; simp [hX, hS0, h]
        have := dom_of_coeff_eprod (hPa l hl') hlN _ hM0
        rwa [sortDesc_toFinsupp (hPa m hm')] at this
      · obtain ⟨κ, hκ, hκne⟩ := exists_ne_zero_of_sum_ne_zero hS0
        have hA1 : Amat α κ l ≠ 0 := left_ne_zero_of_mul hκne
        have hA2 : Amat α⁻¹ (conj κ) m ≠ 0 := right_ne_zero_of_mul hκne
        have d1 := Amat_dom α (hPa κ hκ) (hPa l hl') hA1
        have d2 := Amat_dom α⁻¹ (conj_antitone κ) (hPa m hm') hA2
        have hκN : ∀ k, κ k ≤ N := fun k => le_trans (le_of_Par hκ k) hnN
        exact dominates_trans d2 (dom_conj (hPa l hl') (hPa κ hκ) hlN hκN d1)
    · rintro rfl
      apply hne
      have hcl := conj_mem_Par hnN hl'
      have hS1 : Smat α n l (conj l) = 1 := by
        unfold Smat
        rw [sum_eq_single l]
        · rw [Amat_self hα (hPa l hl') (ne_zero_of_Par hn hl'),
            Amat_self hα' (conj_antitone l) (ne_zero_of_Par hn hcl), one_mul]
        · intro κ hκ hκl
          by_contra h
          have hA1 : Amat α κ l ≠ 0 := left_ne_zero_of_mul h
          have hA2 : Amat α⁻¹ (conj κ) (conj l) ≠ 0 := right_ne_zero_of_mul h
          have d1 := Amat_dom α (hPa κ hκ) (hPa l hl') hA1
          have d2 := Amat_dom α⁻¹ (conj_antitone κ) (conj_antitone l) hA2
          have hκN : ∀ k, κ k ≤ N := fun k => le_trans (le_of_Par hκ k) hnN
          have hcκ := conj_mem_Par hnN hκ
          have d3 := dom_conj (conj_antitone l) (conj_antitone κ)
            (fun k => le_trans (le_of_Par hcl k) hnN) (fun k => le_trans (le_of_Par hcκ k) hnN) d2
          rw [conj_conj (hPa κ hκ) hκN, conj_conj (hPa l hl') hlN] at d3
          exact hκl (dom_antisymm d3 d1)
        · intro h; exact absurd hl' h
      have hM1 : Mmat l (conj l) = 1 := coeff_eprod_conj (hPa l hl') hlN
      simp [hX, hS1, hM1]
  -- maximal counterexample
  by_contra hcon
  have hX0 : X lam μ ≠ 0 := fun h => hcon (by simpa [hX, sub_eq_zero] using h)
  set B := N * n + 1
  obtain ⟨⟨l, m⟩, hlm, hmax⟩ := exists_max_image ((Par N n ×ˢ Par N n).filter (fun p => X p.1 p.2 ≠ 0))
    (fun p => domWeight p.1 * B + domWeight p.2) ⟨(lam, μ), by simp [hl, hμ, hX0]⟩
  simp only [mem_filter, mem_product] at hlm
  obtain ⟨⟨hl', hm'⟩, hne⟩ := hlm
  have hrow : ∑ ρ ∈ Par N n, dmat α ρ l * X ρ m = dmat α l l * X l m := by
    rw [sum_eq_single l]
    · intro ρ hρ hρl
      by_contra h
      have hd : dmat α ρ l ≠ 0 := left_ne_zero_of_mul h
      have hx : X ρ m ≠ 0 := right_ne_zero_of_mul h
      have hdom := dmat_dom α (hPa ρ hρ) (hPa l hl') hd
      have hlt := domWeight_lt_of_dominates_ne hdom (Ne.symm hρl)
      have := hmax (ρ, m) (by simp [hρ, hm', hx])
      simp only at this
      have h3 : domWeight ρ * B ≤ domWeight l * B := by omega
      have h4 := Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos (N * n))
      omega
    · intro h; exact absurd hl' h
  have hcol : ∑ σ ∈ Par N n, X l σ * dmat α⁻¹ σ m = X l m * dmat α⁻¹ m m := by
    rw [sum_eq_single m]
    · intro σ hσ hσm
      by_contra h
      have hx : X l σ ≠ 0 := left_ne_zero_of_mul h
      have hd : dmat α⁻¹ σ m ≠ 0 := right_ne_zero_of_mul h
      have hdom := dmat_dom α⁻¹ (hPa σ hσ) (hPa m hm') hd
      have hlt := domWeight_lt_of_dominates_ne hdom (Ne.symm hσm)
      have := hmax (l, σ) (by simp [hl', hσ, hx])
      simp only at this
      omega
    · intro h; exact absurd hm' h
  have heq := hXeq l hl' m hm'
  rw [hrow, hcol, dmat_self α (hPa l hl'), dmat_self α⁻¹ (hPa m hm')] at heq
  have hval : jackEigenvalue α l + α * jackEigenvalue α⁻¹ m = (1 + α) * (((N : ℝ) - 1) * n) := by
    have : (jackEigenvalue α l + α * jackEigenvalue α⁻¹ m - (1 + α) * (((N : ℝ) - 1) * n)) * X l m = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hne
  have hjc := jack_conj hα hnN hl'
  have hsm := hsupp l hl' m hm' hne
  have hlt := jackEigenvalue_lt_of_dominates hα' (hPa m hm') (conj_antitone l) hsm.1 hsm.2
  have : α * jackEigenvalue α⁻¹ m = α * jackEigenvalue α⁻¹ (conj l) := by linarith
  have := mul_left_cancel₀ hα.ne' this
  linarith

end

end KSJ
end

-- ===== module W24e =====
section
/-! W24e (wCK): the specialisation `α = 0`: `A_{λ'μ}(0) = [x^μ] e_λ`. -/

open MvPolynomial Finset
open Mo417959Defs Mo417959Proof

namespace KSJ

noncomputable section

open Classical

variable {N : ℕ} [NeZero N]

/-- The Knop–Sahi weight as a polynomial in `α`. -/
def hkP (η : Fin (N + N) → ℕ) (p : Fin (N + N) × ℕ) : Polynomial ℝ :=
  Polynomial.C ((η p.1 : ℝ) - p.2) * Polynomial.X + Polynomial.C (hk 0 η p)

lemma eval_hkP (α : ℝ) (η : Fin (N + N) → ℕ) (p : Fin (N + N) × ℕ) :
    (hkP η p).eval α = hk α η p := by
  unfold hkP hk; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, zero_mul, zero_add]; ring

def NumP (κ ρ : Fin N → ℕ) : Polynomial ℝ :=
  ∑ T : Box (etaExt κ) → Fin (N + N), if Adm0 (etaExt κ) T ∧ InY T ∧ cnt T = toFinsupp ρ then
    ∏ s : Box (etaExt κ), (if Crit0 (etaExt κ) T s.1 then hkP (etaExt κ) s.1 else 1) else 0

lemma eval_NumP (α : ℝ) (κ ρ : Fin N → ℕ) : (NumP κ ρ).eval α = (JKS α κ).coeff (toFinsupp ρ) := by
  unfold NumP
  rw [coeff_JKS, Polynomial.eval_finset_sum]
  apply sum_congr rfl; intro T _
  split_ifs
  · rw [Polynomial.eval_prod]; unfold wt
    apply prod_congr rfl; intro s _
    split_ifs
    · exact eval_hkP α _ _
    · exact Polynomial.eval_one
  · exact Polynomial.eval_zero

lemma cKS_pos' {α : ℝ} (hα : 0 ≤ α) {lam : Fin N → ℕ} (hlam : Antitone lam) : 0 < cKS α lam := by
  apply prod_pos; intro s _
  unfold lowerHook
  have h1 := lam_row s
  have h2 : (s.1.1 : ℕ) < colLen lam s.1.2 :=
    (lt_colLen_iff hlam _ ⟨s.1.1, box_row_lt s.2⟩).mpr h1
  have h3 : (0 : ℝ) ≤ (lam ⟨s.1.1, box_row_lt s.2⟩ : ℝ) - s.1.2 - 1 := by
    have : (s.1.2 : ℝ) + 1 ≤ (lam ⟨s.1.1, box_row_lt s.2⟩ : ℝ) := by exact_mod_cast h1
    linarith
  have h4 : (1 : ℝ) ≤ ((colLen lam s.1.2 - (s.1.1 : ℕ) : ℕ) : ℝ) := by
    have : 1 ≤ colLen lam s.1.2 - (s.1.1 : ℕ) := by omega
    exact_mod_cast this
  nlinarith [mul_nonneg hα h3]

lemma infinite_irr : Set.Infinite {x : ℝ | 0 < x ∧ Irrational x} := by
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => Real.sqrt 2 * ((k : ℝ) + 1))
  · intro a b h
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have := mul_left_cancel₀ h2 h
    exact_mod_cast (by linarith : (a : ℝ) = b)
  · intro k
    refine ⟨by positivity, ?_⟩
    have := irrational_sqrt_two.mul_natCast (m := k + 1) (by omega)
    simpa using this

/-- The eigen-row identity at `α = 0`. -/
theorem Amat_row_zero {n : ℕ} (hn : 1 ≤ n) {κ : Fin N → ℕ} (hκ : κ ∈ Par N n) {ν : Fin N → ℕ}
    (hν : IsPartition ν) :
    ∑ μ ∈ Par N n, Amat 0 κ μ * dmat 0 μ ν = jackEigenvalue 0 κ * Amat 0 κ ν := by
  have hκa := (mem_Par.mp hκ).1
  have hPa : ∀ μ ∈ Par N n, IsPartition μ := fun μ h => (mem_Par.mp h).1
  set Q : Polynomial ℝ := (∑ μ ∈ Par N n, NumP κ μ *
    (Polynomial.C ((partitionBConj μ : ℝ) * (if ν = μ then 1 else 0)) * Polynomial.X +
      Polynomial.C (dmat 0 μ ν))) -
    (Polynomial.C (partitionBConj κ : ℝ) * Polynomial.X +
      Polynomial.C (jackEigenvalue 0 κ)) * NumP κ ν with hQ
  have hevalQ : ∀ α : ℝ, Q.eval α = (∑ μ ∈ Par N n, (JKS α κ).coeff (toFinsupp μ) * dmat α μ ν) -
      jackEigenvalue α κ * (JKS α κ).coeff (toFinsupp ν) := by
    intro α
    rw [hQ, Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      eval_NumP]
    congr 1
    · apply sum_congr rfl; intro μ hμ
      rw [dmat_split α (hPa μ hμ) hν]; ring
    · unfold jackEigenvalue; ring
  have hroot : ∀ x ∈ {x : ℝ | 0 < x ∧ Irrational x}, Q.IsRoot x := by
    rintro x ⟨hx, hirr⟩
    rw [Polynomial.IsRoot, hevalQ, sub_eq_zero]
    have h := Amat_row hx hirr hn hκ ν
    have hC := (cKS_pos hx hκa).ne'
    have e1 : ∑ μ ∈ Par N n, (JKS x κ).coeff (toFinsupp μ) * dmat x μ ν =
        (∑ μ ∈ Par N n, Amat x κ μ * dmat x μ ν) * cKS x κ := by
      rw [sum_mul]; apply sum_congr rfl; intro μ _; unfold Amat; field_simp
    have e2 : jackEigenvalue x κ * (JKS x κ).coeff (toFinsupp ν) =
        (jackEigenvalue x κ * Amat x κ ν) * cKS x κ := by
      unfold Amat; field_simp
    rw [e1, e2, h]
  have hQ0 : Q = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot Q (Set.Infinite.mono hroot infinite_irr)
  have h0 := hevalQ 0
  rw [hQ0, Polynomial.eval_zero, eq_comm, sub_eq_zero] at h0
  have hC := (cKS_pos' (le_refl (0 : ℝ)) hκa).ne'
  unfold Amat
  rw [show ∑ μ ∈ Par N n, (JKS 0 κ).coeff (toFinsupp μ) / cKS 0 κ * dmat 0 μ ν =
    (∑ μ ∈ Par N n, (JKS 0 κ).coeff (toFinsupp μ) * dmat 0 μ ν) / cKS 0 κ from by
      rw [sum_div]; apply sum_congr rfl; intro μ _; ring]
  rw [h0]; ring

lemma kap_eq_jack {n : ℕ} (hnN : n ≤ N) {lam : Fin N → ℕ} (hl : lam ∈ Par N n) :
    kap lam = jackEigenvalue 0 (conj lam) := by
  have hla := (mem_Par.mp hl).1
  have hN : ∀ k, lam k ≤ N := fun k => le_trans (le_of_Par hl k) hnN
  have h1 := kap_eq hnN hl
  have h2 := partitionBConj_eq hla hN (by rw [(mem_Par.mp hl).2]; exact hnN)
  have hc := conj_mem_Par hnN hl
  have s2 : (∑ i, (conj lam i : ℝ)) = n := by exact_mod_cast (mem_Par.mp hc).2
  unfold jackEigenvalue
  rw [← h2, s2]
  linarith

lemma jack_zero_lt {μ ν : Fin N → ℕ} (h : Dominates μ ν) (hne : μ ≠ ν) :
    jackEigenvalue 0 μ < jackEigenvalue 0 ν := by
  rw [jackEigenvalue_eq_domWeight, jackEigenvalue_eq_domWeight]
  have := domWeight_lt_of_dominates_ne h hne
  simp only [zero_mul, zero_add]
  exact_mod_cast this

/-- `A_{λ'μ}(0) = [x^μ] e_λ`. -/
theorem Amat_zero_eq {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) {lam : Fin N → ℕ} (hl : lam ∈ Par N n)
    {μ : Fin N → ℕ} (hμ : μ ∈ Par N n) : Amat 0 (conj lam) μ = Mmat lam μ := by
  have hla := (mem_Par.mp hl).1
  have hN : ∀ k, lam k ≤ N := fun k => le_trans (le_of_Par hl k) hnN
  have hc := conj_mem_Par hnN hl
  have hPa : ∀ ν ∈ Par N n, IsPartition ν := fun ν h => (mem_Par.mp h).1
  set Y : (Fin N → ℕ) → ℝ := fun ν => Amat 0 (conj lam) ν - Mmat lam ν with hY
  have hYeq : ∀ ν ∈ Par N n, ∑ ρ ∈ Par N n, Y ρ * dmat 0 ρ ν = jackEigenvalue 0 (conj lam) * Y ν := by
    intro ν hν
    have a := Amat_row_zero hn hc (hPa ν hν)
    have b := Mmat_row hnN hl ν
    rw [kap_eq_jack hnN hl] at b
    simp only [hY, sub_mul, sum_sub_distrib, mul_sub]
    linarith
  have hYs : ∀ ν ∈ Par N n, Y ν ≠ 0 → Dominates ν (conj lam) ∧ ν ≠ conj lam := by
    intro ν hν hne
    refine ⟨?_, ?_⟩
    · by_cases hA : Amat 0 (conj lam) ν = 0
      · have hM : Mmat lam ν ≠ 0 := by intro h; apply hne; simp [hY, hA, h]
        have := dom_of_coeff_eprod hla hN _ hM
        rwa [sortDesc_toFinsupp (hPa ν hν)] at this
      · exact Amat_dom 0 (conj_antitone lam) (hPa ν hν) hA
    · rintro rfl
      apply hne
      have hA1 : Amat 0 (conj lam) (conj lam) = 1 := by
        unfold Amat
        rw [show toFinsupp (conj lam) = Finsupp.equivFunOnFinite.symm (conj lam) from rfl,
          lemmaN 0 (conj_antitone lam) (ne_zero_of_Par hn hc)]
        exact div_self (cKS_pos' (le_refl _) (conj_antitone lam)).ne'
      simp [hY, hA1, coeff_eprod_conj hla hN, Mmat]
  by_contra hcon
  have hY0 : Y μ ≠ 0 := fun h => hcon (by simpa [hY, sub_eq_zero] using h)
  obtain ⟨ν, hνm, hmax⟩ := exists_max_image ((Par N n).filter (fun ν => Y ν ≠ 0))
    (fun ν => domWeight ν) ⟨μ, by simp [hμ, hY0]⟩
  simp only [mem_filter] at hνm
  obtain ⟨hν, hne⟩ := hνm
  have hs : ∑ ρ ∈ Par N n, Y ρ * dmat 0 ρ ν = Y ν * dmat 0 ν ν := by
    rw [sum_eq_single ν]
    · intro ρ hρ hρν
      by_contra h
      have hy : Y ρ ≠ 0 := left_ne_zero_of_mul h
      have hd : dmat 0 ρ ν ≠ 0 := right_ne_zero_of_mul h
      have hdom := dmat_dom 0 (hPa ρ hρ) (hPa ν hν) hd
      have hlt := domWeight_lt_of_dominates_ne hdom (Ne.symm hρν)
      have := hmax ρ (by simp [hρ, hy])
      omega
    · intro h; exact absurd hν h
  have heq := hYeq ν hν
  rw [hs, dmat_self 0 (hPa ν hν)] at heq
  have hval : jackEigenvalue 0 ν = jackEigenvalue 0 (conj lam) := by
    have : (jackEigenvalue 0 ν - jackEigenvalue 0 (conj lam)) * Y ν = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hne
  have hsm := hYs ν hν hne
  have := jack_zero_lt hsm.1 hsm.2
  linarith

end

end KSJ
end

-- ===== module W25a =====
section
/-! W25a (wCL): T1, partitions of `n` versus antitone tuples `Fin n → ℕ` of sum `n`
(the row lengths of `diagram`). -/

open Finset

namespace KSJ

noncomputable section

open Classical

lemma rowLen_ofRowLens_getD (w : List ℕ) (hw : w.SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens w hw).rowLen i = w.getD i 0 := by
  by_cases h : i < w.length
  · rw [List.getD_eq_getElem _ _ h]
    exact YoungDiagram.rowLen_ofRowLens ⟨i, h⟩
  · rw [List.getD_eq_default _ _ (not_lt.mp h)]
    by_contra hne
    have h0 : (i, 0) ∈ YoungDiagram.ofRowLens w hw :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
    obtain ⟨h1, -⟩ := YoungDiagram.mem_ofRowLens.mp h0
    exact h h1

lemma ofFn_getD (w : List ℕ) (n : ℕ) (h : w.length ≤ n) :
    List.ofFn (fun i : Fin n => w.getD i 0) = w ++ List.replicate (n - w.length) 0 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_replicate]; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    by_cases hi : i < w.length
    · rw [List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]
    · rw [List.getElem_append_right (not_lt.mp hi), List.getElem_replicate,
        List.getD_eq_default _ _ (not_lt.mp hi)]

lemma card_parts_le {n : ℕ} (p : n.Partition) : Multiset.card p.parts ≤ n := by
  have h : Multiset.card p.parts • 1 ≤ p.parts.sum :=
    Multiset.card_nsmul_le_sum (fun x hx => by have := p.parts_pos hx; omega)
  rw [smul_eq_mul, mul_one, p.parts_sum] at h
  exact h

/-- Row lengths of `diagram p`. -/
def lamOf {n : ℕ} (p : n.Partition) : Fin n → ℕ := fun i => (OMA.S_mo_474925.diagram p).rowLen i

lemma ofFn_lamOf {n : ℕ} (p : n.Partition) :
    List.ofFn (lamOf p) = p.parts.sort (· ≥ ·) ++
      List.replicate (n - (p.parts.sort (· ≥ ·)).length) 0 := by
  rw [← ofFn_getD _ n (by rw [Multiset.length_sort]; exact card_parts_le p)]
  congr 1
  funext i
  unfold lamOf OMA.S_mo_474925.diagram
  rw [rowLen_ofRowLens_getD]

lemma map_lamOf {n : ℕ} (p : n.Partition) :
    (univ : Finset (Fin n)).val.map (lamOf p) =
      p.parts + Multiset.replicate (n - Multiset.card p.parts) 0 := by
  rw [Fin.univ_val_map, ofFn_lamOf, ← Multiset.coe_add, Multiset.coe_replicate,
    Multiset.sort_eq, Multiset.length_sort]

lemma sum_lamOf {n : ℕ} (p : n.Partition) : ∑ i, lamOf p i = n := by
  rw [Finset.sum_eq_multiset_sum, map_lamOf, Multiset.sum_add, Multiset.sum_replicate,
    smul_zero, add_zero, p.parts_sum]

lemma lamOf_anti {n : ℕ} (p : n.Partition) : Antitone (lamOf p) := fun a b hab =>
  YoungDiagram.rowLen_anti _ _ _ (Fin.le_def.mp hab)

/-- Inverse of `lamOf`. -/
def parOf (n : ℕ) (lam : Fin n → ℕ) : n.Partition :=
  if h : ((univ : Finset (Fin n)).val.map lam).sum = n then Nat.Partition.ofSums n _ h else default

lemma parOf_lamOf {n : ℕ} (p : n.Partition) : parOf n (lamOf p) = p := by
  have hs : ((univ : Finset (Fin n)).val.map (lamOf p)).sum = n := by
    rw [← Finset.sum_eq_multiset_sum]; exact sum_lamOf p
  unfold parOf
  rw [dif_pos hs]
  apply Nat.Partition.ext
  rw [Nat.Partition.ofSums_parts, map_lamOf, Multiset.filter_add,
    Multiset.filter_eq_self.mpr (fun a ha => (p.parts_pos ha).ne'),
    Multiset.filter_eq_nil.mpr (fun a ha => by rw [Multiset.eq_of_mem_replicate ha]; simp), add_zero]

lemma lamOf_parOf {n : ℕ} {lam : Fin n → ℕ} (ha : Antitone lam) (hs : ∑ i, lam i = n) :
    lamOf (parOf n lam) = lam := by
  have hs' : ((univ : Finset (Fin n)).val.map lam).sum = n := by
    rw [← Finset.sum_eq_multiset_sum]; exact hs
  have hp : (parOf n lam).parts = ((univ : Finset (Fin n)).val.map lam).filter (· ≠ 0) := by
    unfold parOf; rw [dif_pos hs', Nat.Partition.ofSums_parts]
  apply List.ofFn_injective
  apply List.Perm.eq_of_sortedGE (lamOf_anti _).sortedGE_ofFn ha.sortedGE_ofFn
  rw [← Multiset.coe_eq_coe, ← Fin.univ_val_map, ← Fin.univ_val_map, map_lamOf, hp]
  set M := (univ : Finset (Fin n)).val.map lam with hM
  have hcM : Multiset.card M = n := by rw [hM, Multiset.card_map, card_val, card_univ, Fintype.card_fin]
  conv_rhs => rw [← Multiset.filter_add_not (· ≠ 0) M]
  congr 1
  rw [eq_comm, Multiset.eq_replicate]
  constructor
  · have := Multiset.card_add (M.filter (· ≠ 0)) (M.filter (fun a => ¬ a ≠ 0))
    rw [Multiset.filter_add_not, hcM] at this
    omega
  · intro b hb
    have := (Multiset.mem_filter.mp hb).2
    simpa using this

lemma lamOf_injective {n : ℕ} : Function.Injective (@lamOf n) := fun p q h => by
  rw [← parOf_lamOf p, ← parOf_lamOf q, h]

/-- Reindexing sums over partitions of `n` by row-length tuples. -/
theorem sum_partition_eq {n : ℕ} {M : Type*} [AddCommMonoid M] (F : (Fin n → ℕ) → M) :
    ∑ p : n.Partition, F (lamOf p) =
      ∑ lam ∈ ((univ : Finset (Fin n → Fin (n + 1))).image (fun f i => (f i : ℕ))).filter
        (fun μ => Antitone μ ∧ ∑ i, μ i = n), F lam := by
  apply Finset.sum_nbij' (fun p => lamOf p) (fun lam => parOf n lam)
  · intro p _
    simp only [mem_filter, mem_image, mem_univ, true_and]
    refine ⟨⟨fun i => ⟨lamOf p i, ?_⟩, funext (fun i => rfl)⟩, lamOf_anti p, sum_lamOf p⟩
    have := single_le_sum (fun j _ => Nat.zero_le (lamOf p j)) (mem_univ i)
    rw [sum_lamOf p] at this; omega
  · intro _ _; exact mem_univ _
  · intro p _; exact parOf_lamOf p
  · intro lam h
    rw [mem_filter] at h
    exact lamOf_parOf h.2.1 h.2.2
  · intro p _; rfl

end

end KSJ
end

-- ===== module W25b =====
section
/-! W25b (wCL): T3, the statement's admissible-tableau sums equal the Knop–Sahi coefficients:
numerator = coefficient of `JKS`, lower-hook product = `cKS`. -/

open Finset
open OMA.S_mo_474925 (Admissible Critical arm leg)

namespace KSJ

noncomputable section

open Classical

/-! ## Young diagram facts -/

lemma colLen0_le_card (d : YoungDiagram) : d.colLen 0 ≤ d.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact Finset.card_le_card (fun c hc =>
    (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_col_iff.mp hc).1)

lemma rowLen_eq_zero {d : YoungDiagram} {i : ℕ} (h : d.colLen 0 ≤ i) : d.rowLen i = 0 := by
  by_contra hne
  have h0 : (i, 0) ∈ d := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
  have := YoungDiagram.mem_iff_lt_colLen.mp h0
  omega

lemma card_eq_sum_rowLen (d : YoungDiagram) (L : ℕ) (hL : d.colLen 0 ≤ L) :
    d.card = ∑ i ∈ range L, d.rowLen i := by
  show d.cells.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := range L)]
  · apply sum_congr rfl; intro i _
    rw [YoungDiagram.rowLen_eq_card]; rfl
  · intro c hc
    obtain ⟨i, j⟩ := c
    have hc' : (i, j) ∈ d := (YoungDiagram.mem_cells _).mp hc
    have h1 : (i, 0) ∈ d := d.up_left_mem (le_refl _) (Nat.zero_le _) hc'
    have := YoungDiagram.mem_iff_lt_colLen.mp h1
    exact Finset.mem_coe.mpr (mem_range.mpr (by show i < L; omega))

/-- Row lengths of a Young diagram as an `N`-tuple. -/
def rowsOf (N : ℕ) (d : YoungDiagram) : Fin N → ℕ := fun i => d.rowLen i

lemma mem_of_box {d : YoungDiagram} (c : OMA.S_mo_474925.Box d) : (c.1.1, c.1.2) ∈ d :=
  (YoungDiagram.mem_cells _).mp c.2

lemma col_lt_rowLen {d : YoungDiagram} (c : OMA.S_mo_474925.Box d) : c.1.2 < d.rowLen c.1.1 :=
  YoungDiagram.mem_iff_lt_rowLen.mp (mem_of_box c)

lemma row_lt_colLen {d : YoungDiagram} (c : OMA.S_mo_474925.Box d) : c.1.1 < d.colLen c.1.2 :=
  YoungDiagram.mem_iff_lt_colLen.mp (mem_of_box c)

lemma arm_cast' {d : YoungDiagram} (c : OMA.S_mo_474925.Box d) :
    (arm d c : ℝ) = (d.rowLen c.1.1 : ℝ) - c.1.2 - 1 := by
  have h := col_lt_rowLen c
  have e : arm d c + 1 + c.1.2 = d.rowLen c.1.1 := by unfold OMA.S_mo_474925.arm; omega
  have e' := congrArg (Nat.cast : ℕ → ℝ) e
  push_cast at e'
  linarith

lemma leg_cast' {d : YoungDiagram} (c : OMA.S_mo_474925.Box d) :
    (leg d c : ℝ) + 1 = ((d.colLen c.1.2 - c.1.1 : ℕ) : ℝ) := by
  have h := row_lt_colLen c
  have e : leg d c + 1 = d.colLen c.1.2 - c.1.1 := by unfold OMA.S_mo_474925.leg; omega
  rw [← e, Nat.cast_add, Nat.cast_one]

variable {N : ℕ} [NeZero N]

lemma rowsOf_anti (d : YoungDiagram) : Antitone (rowsOf N d) := fun a b hab =>
  YoungDiagram.rowLen_anti _ _ _ (Fin.le_def.mp hab)

lemma colLen_rowsOf {d : YoungDiagram} (hd : d.colLen 0 ≤ N) (c : ℕ) :
    colLen (rowsOf N d) c = d.colLen c := by
  have h1 : d.colLen c ≤ N := le_trans (d.colLen_anti 0 c (Nat.zero_le c)) hd
  simp only [colLen, rowsOf]
  conv_rhs => rw [← card_lt_val (d.colLen c) h1]
  congr 1
  apply filter_congr
  intro r _
  rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]

lemma row_lt_N {d : YoungDiagram} (hd : d.colLen 0 ≤ N) (c : OMA.S_mo_474925.Box d) :
    c.1.1 < N := by
  have h1 : (c.1.1, 0) ∈ d := d.up_left_mem (le_refl _) (Nat.zero_le _) (mem_of_box c)
  have := YoungDiagram.mem_iff_lt_colLen.mp h1
  omega

/-! ## Box bijection -/

def bTo {d : YoungDiagram} (s : Box (etaExt (rowsOf N d))) : OMA.S_mo_474925.Box d :=
  ⟨((s.1.1 : ℕ), s.1.2), (YoungDiagram.mem_cells _).mpr
    ((YoungDiagram.mem_iff_lt_rowLen (μ := d) (i := (s.1.1 : ℕ)) (j := s.1.2)).mpr (lam_row s))⟩

def bFrom {d : YoungDiagram} (hd : d.colLen 0 ≤ N) (c : OMA.S_mo_474925.Box d) :
    Box (etaExt (rowsOf N d)) :=
  ⟨(Fin.castAdd N ⟨c.1.1, row_lt_N hd c⟩, c.1.2), by
    show c.1.2 < etaExt (rowsOf N d) (Fin.castAdd N ⟨c.1.1, row_lt_N hd c⟩)
    rw [etaExt, Fin.addCases_left]
    exact col_lt_rowLen c⟩

lemma bTo_bFrom {d : YoungDiagram} (hd : d.colLen 0 ≤ N) (c : OMA.S_mo_474925.Box d) :
    bTo (bFrom hd c) = c := Subtype.ext rfl

lemma bFrom_bTo {d : YoungDiagram} (hd : d.colLen 0 ≤ N) (s : Box (etaExt (rowsOf N d))) :
    bFrom hd (bTo s) = s := Subtype.ext (Prod.ext (Fin.ext rfl) rfl)

def eB {d : YoungDiagram} (hd : d.colLen 0 ≤ N) :
    Box (etaExt (rowsOf N d)) ≃ OMA.S_mo_474925.Box d :=
  ⟨bTo, bFrom hd, fun s => bFrom_bTo hd s, fun c => bTo_bFrom hd c⟩

/-! ## Label maps -/

def labTo {m : ℕ} (t : Fin (m + 1)) : Fin (N + N) :=
  ⟨N + min (t : ℕ) (N - 1), by have := NeZero.pos N; omega⟩

def labFrom (m : ℕ) (k : Fin (N + N)) : Fin (m + 1) := ⟨min ((k : ℕ) - N) m, by omega⟩

lemma labTo_ge {m : ℕ} (t : Fin (m + 1)) : N ≤ (labTo (N := N) t : ℕ) := by
  show N ≤ N + min (t : ℕ) (N - 1); omega

lemma labTo_inj {m : ℕ} {t t' : Fin (m + 1)} (h : labTo (N := N) t = labTo t') (ht : (t : ℕ) < N)
    (ht' : (t' : ℕ) < N) : t = t' := by
  have := congrArg Fin.val h
  change N + min (t : ℕ) (N - 1) = N + min (t' : ℕ) (N - 1) at this
  exact Fin.ext (by omega)

lemma labTo_eq_natAdd {m : ℕ} {t : Fin (m + 1)} (ht : (t : ℕ) < N) (u : Fin N) :
    labTo (N := N) t = Fin.natAdd N u ↔ (t : ℕ) = u := by
  constructor
  · intro h
    have := congrArg Fin.val h
    change N + min (t : ℕ) (N - 1) = N + (u : ℕ) at this
    omega
  · intro h
    apply Fin.ext
    change N + min (t : ℕ) (N - 1) = N + (u : ℕ)
    omega

lemma labFrom_labTo {m : ℕ} (t : Fin (m + 1)) (ht : (t : ℕ) < N) :
    labFrom m (labTo (N := N) t) = t := by
  apply Fin.ext
  have := t.isLt
  change min (N + min (t : ℕ) (N - 1) - N) m = t
  omega

lemma labTo_labFrom {m : ℕ} (hm : N ≤ m + 1) (k : Fin (N + N)) (hk : N ≤ (k : ℕ)) :
    labTo (N := N) (labFrom m k) = k := by
  apply Fin.ext
  have := k.isLt
  change N + min (min ((k : ℕ) - N) m) (N - 1) = k
  omega

lemma labFrom_inj {m : ℕ} (hm : N ≤ m + 1) {k k' : Fin (N + N)} (h : labFrom m k = labFrom m k')
    (hk : N ≤ (k : ℕ)) (hk' : N ≤ (k' : ℕ)) : k = k' := by
  rw [← labTo_labFrom hm k hk, ← labTo_labFrom hm k' hk', h]

/-! ## Tableau maps -/

def tTo {d : YoungDiagram} {m : ℕ} (T : OMA.S_mo_474925.Box d → Fin (m + 1)) :
    Box (etaExt (rowsOf N d)) → Fin (N + N) := fun s => labTo (N := N) (T (bTo s))

def tFrom {d : YoungDiagram} (hd : d.colLen 0 ≤ N) (m : ℕ)
    (T : Box (etaExt (rowsOf N d)) → Fin (N + N)) : OMA.S_mo_474925.Box d → Fin (m + 1) :=
  fun c => labFrom m (T (bFrom hd c))

lemma ext_of_box {η : Fin (N + N) → ℕ} (T : Box η → Fin (N + N)) {p : Fin (N + N) × ℕ}
    (hp : IsBox η p) : ext T p = T ⟨p, hp⟩ := by
  unfold ext; rw [dif_pos hp]

lemma lab_lt {d w : YoungDiagram} (hw : w.card = N) {T : OMA.S_mo_474925.Box d → Fin (w.card + 1)}
    (hT : ∀ i : Fin (w.card + 1), (univ.filter fun s => T s = i).card = w.rowLen i.val)
    (c : OMA.S_mo_474925.Box d) : (T c : ℕ) < N := by
  by_contra h
  have h1 := hT (T c)
  have h2 : w.rowLen (T c) = 0 := rowLen_eq_zero (by have := colLen0_le_card w; omega)
  rw [h2, card_eq_zero, filter_eq_empty_iff] at h1
  exact h1 (mem_univ c) rfl

lemma tTo_mem {d w : YoungDiagram} (hd : d.colLen 0 ≤ N) (hw : w.card = N)
    {T : OMA.S_mo_474925.Box d → Fin (w.card + 1)} (hA : Admissible T)
    (hC : ∀ i : Fin (w.card + 1), (univ.filter fun s => T s = i).card = w.rowLen i.val) :
    Adm0 (etaExt (rowsOf N d)) (tTo (N := N) T) ∧ InY (tTo (N := N) T) ∧
      cnt (tTo (N := N) T) = Finsupp.equivFunOnFinite.symm (rowsOf N w) := by
  have hlt := lab_lt hw hC
  refine ⟨⟨?_, ?_, ?_⟩, fun s => labTo_ge _, ?_⟩
  · intro p q hp hq hne hcol
    rw [ext_of_box _ hp, ext_of_box _ hq]
    intro heq
    have heq' : labTo (N := N) (T (bTo ⟨p, hp⟩)) = labTo (N := N) (T (bTo ⟨q, hq⟩)) := heq
    have h' := labTo_inj heq' (hlt _) (hlt _)
    have hrow : (p.1 : ℕ) ≠ q.1 := fun h => hne (Prod.ext (Fin.ext h) hcol)
    rcases Nat.lt_or_gt_of_ne hrow with hlt' | hlt'
    · exact hA (bTo ⟨p, hp⟩) (bTo ⟨q, hq⟩) (Or.inl ⟨hcol, hlt'⟩) h'
    · exact hA (bTo ⟨q, hq⟩) (bTo ⟨p, hp⟩) (Or.inl ⟨hcol.symm, hlt'⟩) h'.symm
  · intro p q hp hq hlt' hcol
    rw [ext_of_box _ hp, ext_of_box _ hq]
    intro heq
    have heq' : labTo (N := N) (T (bTo ⟨p, hp⟩)) = labTo (N := N) (T (bTo ⟨q, hq⟩)) := heq
    exact hA (bTo ⟨p, hp⟩) (bTo ⟨q, hq⟩) (Or.inr ⟨hcol, Fin.lt_def.mp hlt'⟩)
      (labTo_inj heq' (hlt _) (hlt _))
  · intro p hp _
    rw [ext_of_box _ hp]
    have h1 := box_row_lt hp
    have h2 := labTo_ge (N := N) (T (bTo ⟨p, hp⟩))
    apply Fin.le_def.mpr
    show (p.1 : ℕ) ≤ (labTo (N := N) (T (bTo ⟨p, hp⟩)) : ℕ)
    omega
  · unfold cnt
    apply congrArg
    funext t
    show (univ.filter (fun s => tTo (N := N) T s = Fin.natAdd N t)).card = rowsOf N w t
    have ht : (t : ℕ) < w.card + 1 := by have := t.isLt; omega
    rw [show rowsOf N w t = (univ.filter fun s => T s = (⟨t, ht⟩ : Fin (w.card + 1))).card from
      (hC ⟨t, ht⟩).symm]
    apply Finset.card_equiv (eB hd)
    intro s
    simp only [mem_filter, mem_univ, true_and]
    show labTo (N := N) (T (bTo s)) = Fin.natAdd N t ↔ T (bTo s) = ⟨t, ht⟩
    constructor
    · intro h
      apply Fin.ext
      exact (labTo_eq_natAdd (hlt _) t).mp h
    · intro h
      exact (labTo_eq_natAdd (hlt _) t).mpr (by rw [h])

lemma tFrom_mem {d w : YoungDiagram} (hd : d.colLen 0 ≤ N) (hw : w.card = N)
    {T : Box (etaExt (rowsOf N d)) → Fin (N + N)} (hA : Adm0 (etaExt (rowsOf N d)) T)
    (hY : InY T) (hc : cnt T = Finsupp.equivFunOnFinite.symm (rowsOf N w)) :
    Admissible (tFrom hd w.card T) ∧ ∀ i : Fin (w.card + 1),
      (univ.filter fun s => tFrom hd w.card T s = i).card = w.rowLen i.val := by
  have hm : N ≤ w.card + 1 := by omega
  refine ⟨?_, ?_⟩
  · intro s t h heq
    have heq' : T (bFrom hd s) = T (bFrom hd t) := labFrom_inj hm heq (hY _) (hY _)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hne : (bFrom hd s).1 ≠ (bFrom hd t).1 := fun he => by
        have := congrArg (fun p : Fin (N + N) × ℕ => (p.1 : ℕ)) he
        change s.1.1 = t.1.1 at this
        omega
      exact hA.1 (bFrom hd s).1 (bFrom hd t).1 (bFrom hd s).2 (bFrom hd t).2 hne h1
        (by rw [ext_box, ext_box]; exact heq')
    · exact hA.2.1 (bFrom hd s).1 (bFrom hd t).1 (bFrom hd s).2 (bFrom hd t).2
        (Fin.lt_def.mpr h2) h1 (by rw [ext_box, ext_box]; exact heq')
  · intro i
    by_cases hi : (i : ℕ) < N
    · have hcnt := DFunLike.congr_fun hc ⟨i, hi⟩
      change (univ.filter (fun s => T s = Fin.natAdd N ⟨i, hi⟩)).card = rowsOf N w ⟨i, hi⟩ at hcnt
      rw [show w.rowLen i.val = rowsOf N w ⟨i, hi⟩ from rfl, ← hcnt]
      symm
      apply Finset.card_equiv (eB hd)
      intro s
      simp only [mem_filter, mem_univ, true_and]
      show T s = Fin.natAdd N ⟨i, hi⟩ ↔ labFrom w.card (T (bFrom hd (bTo s))) = i
      rw [bFrom_bTo]
      constructor
      · intro h
        rw [h]
        apply Fin.ext
        change min (N + (i : ℕ) - N) w.card = i
        have := i.isLt
        omega
      · intro h
        rw [← labTo_labFrom hm (T s) (hY s), h]
        apply Fin.ext
        change N + min (i : ℕ) (N - 1) = N + i
        omega
    · rw [rowLen_eq_zero (by have := colLen0_le_card w; omega), card_eq_zero, filter_eq_empty_iff]
      intro c _ h
      have h1 := congrArg Fin.val h
      change min ((T (bFrom hd c) : ℕ) - N) w.card = i at h1
      have := (T (bFrom hd c)).isLt
      omega

lemma crit_iff {d : YoungDiagram} (hd : d.colLen 0 ≤ N) {m : ℕ}
    {T : OMA.S_mo_474925.Box d → Fin (m + 1)} (hlt : ∀ c, (T c : ℕ) < N)
    (c : OMA.S_mo_474925.Box d) :
    Crit0 (etaExt (rowsOf N d)) (tTo (N := N) T) (bFrom hd c).1 ↔ Critical T c := by
  have hrow := row_lt_N hd c
  have e0 : ext (tTo (N := N) T) (bFrom hd c).1 = labTo (N := N) (T c) := by
    rw [ext_box]
    show labTo (N := N) (T (bTo (bFrom hd c))) = _
    rw [bTo_bFrom]
  unfold Crit0
  rw [e0]
  by_cases hj : c.1.2 = 0
  · rw [if_pos (show (bFrom hd c).1.2 = 0 from hj)]
    constructor
    · intro h
      exfalso
      have h1 := congrArg Fin.val h
      have h2 := labTo_ge (N := N) (T c)
      change _ = c.1.1 at h1
      omega
    · rintro ⟨t, -, ht, -⟩
      omega
  · rw [if_neg (show ¬ (bFrom hd c).1.2 = 0 from hj)]
    have hb' : IsBox (etaExt (rowsOf N d)) ((bFrom hd c).1.1, (bFrom hd c).1.2 - 1) := by
      show c.1.2 - 1 < etaExt (rowsOf N d) (Fin.castAdd N ⟨c.1.1, hrow⟩)
      rw [etaExt, Fin.addCases_left]
      have := col_lt_rowLen c
      show c.1.2 - 1 < d.rowLen c.1.1
      omega
    rw [ext_of_box _ hb']
    show labTo (N := N) (T c) = labTo (N := N) (T (bTo ⟨_, hb'⟩)) ↔ Critical T c
    constructor
    · intro h
      exact ⟨bTo ⟨_, hb'⟩, rfl, by show c.1.2 - 1 + 1 = c.1.2; omega,
        (labTo_inj h (hlt _) (hlt _)).symm⟩
    · rintro ⟨t, ht1, ht2, ht3⟩
      have : t = bTo ⟨_, hb'⟩ := Subtype.ext (Prod.ext ht1 (by show t.1.2 = c.1.2 - 1; omega))
      rw [← this, ht3]

lemma weight_term (x : ℝ) {d : YoungDiagram} (hd : d.colLen 0 ≤ N) {m : ℕ}
    {T : OMA.S_mo_474925.Box d → Fin (m + 1)} (hlt : ∀ c, (T c : ℕ) < N)
    (c : OMA.S_mo_474925.Box d) :
    (if Critical T c then x * ((arm d c : ℝ) + 1) + ((leg d c : ℝ) + 1) else 1) =
      (if Crit0 (etaExt (rowsOf N d)) (tTo (N := N) T) (bFrom hd c).1 then
        hk x (etaExt (rowsOf N d)) (bFrom hd c).1 else 1) := by
  have hrow := row_lt_N hd c
  have hcrit := crit_iff hd hlt c
  by_cases hT : Critical T c
  · rw [if_pos hT, if_pos (hcrit.mpr hT)]
    show _ = hk x (etaExt (rowsOf N d)) (Fin.castAdd N ⟨c.1.1, hrow⟩, c.1.2)
    rw [hk_antitone x (rowsOf_anti d) ⟨c.1.1, hrow⟩ c.1.2 (col_lt_rowLen c), colLen_rowsOf hd,
      arm_cast', leg_cast']
    show x * ((d.rowLen c.1.1 : ℝ) - c.1.2 - 1 + 1) + ((d.colLen c.1.2 - c.1.1 : ℕ) : ℝ) =
      x * ((d.rowLen c.1.1 : ℝ) - c.1.2) + ((d.colLen c.1.2 - c.1.1 : ℕ) : ℝ)
    ring
  · rw [if_neg hT, if_neg (fun h => hT (hcrit.mp h))]

/-! ## T3 -/

/-- The statement's numerator at a real parameter is the Knop–Sahi coefficient. -/
theorem num_eq (x : ℝ) {d w : YoungDiagram} (hd : d.colLen 0 ≤ N) (hw : w.card = N) :
    ∑ T ∈ (univ : Finset (OMA.S_mo_474925.Box d → Fin (w.card + 1))).filter (fun T =>
        Admissible T ∧ ∀ i : Fin (w.card + 1), (univ.filter fun s => T s = i).card = w.rowLen i.val),
      ∏ s ∈ univ.filter (fun s => Critical T s), (x * ((arm d s : ℝ) + 1) + ((leg d s : ℝ) + 1)) =
    (JKS x (rowsOf N d)).coeff (Finsupp.equivFunOnFinite.symm (rowsOf N w)) := by
  have hm : N ≤ w.card + 1 := by omega
  rw [coeff_JKS, ← sum_filter]
  apply Finset.sum_nbij' (fun T => tTo (N := N) T) (fun T' => tFrom hd w.card T')
  · intro T hT
    obtain ⟨-, hA, hC⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨mem_univ _, tTo_mem hd hw hA hC⟩
  · intro T' hT'
    obtain ⟨-, hA, hY, hc⟩ := mem_filter.mp hT'
    exact mem_filter.mpr ⟨mem_univ _, tFrom_mem hd hw hA hY hc⟩
  · intro T hT
    obtain ⟨-, -, hC⟩ := mem_filter.mp hT
    funext c
    show labFrom w.card (labTo (N := N) (T (bTo (bFrom hd c)))) = T c
    rw [bTo_bFrom, labFrom_labTo _ (lab_lt hw hC c)]
  · intro T' hT'
    obtain ⟨-, -, hY, -⟩ := mem_filter.mp hT'
    funext s
    show labTo (N := N) (labFrom w.card (T' (bFrom hd (bTo s)))) = T' s
    rw [bFrom_bTo, labTo_labFrom hm _ (hY s)]
  · intro T hT
    obtain ⟨-, -, hC⟩ := mem_filter.mp hT
    rw [prod_filter]
    unfold wt
    exact Fintype.prod_equiv (eB hd).symm _ _ (fun c => weight_term x hd (lab_lt hw hC) c)

/-- The statement's lower-hook product at a real parameter is `cKS`. -/
theorem den_eq (x : ℝ) {d : YoungDiagram} (hd : d.colLen 0 ≤ N) :
    ∏ s : OMA.S_mo_474925.Box d, (x * (arm d s : ℝ) + ((leg d s : ℝ) + 1)) =
      cKS x (rowsOf N d) := by
  unfold cKS
  symm
  apply Fintype.prod_equiv (eB hd)
  intro s
  rw [arm_cast', leg_cast']
  unfold lowerHook
  rw [colLen_rowsOf hd]
  rfl

end

end KSJ
end

-- ===== module W26a =====
section
/-! W26a (wCK): evaluation of rational functions `p / q` and the transfer of an identity
`∑ f_κ(x) g_κ(1/x) = R` from infinitely many points to any regular point. -/

open Polynomial Finset

namespace KSJ

noncomputable section

open Classical

theorem ratfunc_eval_div {p q : ℚ[X]} (hq : q ≠ 0) (z : ℂ)
    (hz : q.eval₂ (algebraMap ℚ ℂ) z ≠ 0) :
    RatFunc.eval (algebraMap ℚ ℂ) z (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) =
      p.eval₂ (algebraMap ℚ ℂ) z / q.eval₂ (algebraMap ℚ ℂ) z := by
  set x := algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q with hx
  have h1 : x.num * q = p * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
  have hdz : x.denom.eval₂ (algebraMap ℚ ℂ) z ≠ 0 := by
    obtain ⟨r, hr⟩ := RatFunc.denom_div_dvd p q
    intro h0; apply hz; rw [hr, Polynomial.eval₂_mul, h0, zero_mul]
  unfold RatFunc.eval
  have h2 := congrArg (Polynomial.eval₂ (algebraMap ℚ ℂ) z) h1
  simp only [Polynomial.eval₂_mul] at h2
  rw [div_eq_div_iff hdz hz]
  linear_combination h2

theorem ratfunc_denom_ne {p q : ℚ[X]} (z : ℂ) (hz : q.eval₂ (algebraMap ℚ ℂ) z ≠ 0) :
    (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q).denom.eval₂
      (algebraMap ℚ ℂ) z ≠ 0 := by
  obtain ⟨r, hr⟩ := RatFunc.denom_div_dvd p q
  intro h0; apply hz; rw [hr, Polynomial.eval₂_mul, h0, zero_mul]

/-- `p(1/z) / q(1/z)` as a quotient of reflected polynomials. -/
lemma eval_inv_reflect (f : ℚ[X]) (D : ℕ) (hD : f.natDegree ≤ D) {z : ℂ} (hz : z ≠ 0) :
    f.eval₂ (algebraMap ℚ ℂ) z⁻¹ * z ^ D = (reflect D f).eval₂ (algebraMap ℚ ℂ) z := by
  haveI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have h := eval₂_reflect_mul_pow (algebraMap ℚ ℂ) z⁻¹ D f hD
  rw [show ⅟z⁻¹ = z from by simp] at h
  rw [← h, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz), mul_one]

lemma key_poly_eval {ι : Type*} (I : Finset ι) (a b c d : ι → ℂ[X]) (R z : ℂ)
    (hb : ∀ κ ∈ I, (b κ).eval z ≠ 0) (hd : ∀ κ ∈ I, (d κ).eval z ≠ 0) :
    (∑ κ ∈ I, a κ * c κ * ∏ κ' ∈ I.erase κ, (b κ' * d κ') - C R * ∏ κ ∈ I, (b κ * d κ)).eval z =
      ((∑ κ ∈ I, (a κ).eval z / (b κ).eval z * ((c κ).eval z / (d κ).eval z)) - R) *
        ∏ κ ∈ I, ((b κ).eval z * (d κ).eval z) := by
  rw [eval_sub, eval_finset_sum, eval_mul, eval_C, eval_prod, sub_mul, sum_mul]
  congr 1
  · apply sum_congr rfl; intro κ hκ
    rw [eval_mul, eval_mul, eval_prod, ← mul_prod_erase I _ hκ]
    simp only [eval_mul]
    have h1 := hb κ hκ; have h2 := hd κ hκ
    field_simp
  · simp only [eval_mul]

theorem transfer_identity {ι : Type*} (I : Finset ι) (f g : ι → RatFunc ℚ) (R : ℂ)
    (S : Set ℝ) (hS : S.Infinite) (hS0 : ∀ x ∈ S, x ≠ 0)
    (hA : ∀ x ∈ S, (∀ κ ∈ I, (f κ).denom.eval₂ (algebraMap ℚ ℂ) (x : ℂ) ≠ 0 ∧
        (g κ).denom.eval₂ (algebraMap ℚ ℂ) ((x : ℂ)⁻¹) ≠ 0) ∧
      ∑ κ ∈ I, RatFunc.eval (algebraMap ℚ ℂ) (x : ℂ) (f κ) *
        RatFunc.eval (algebraMap ℚ ℂ) ((x : ℂ)⁻¹) (g κ) = R)
    (α : ℂ) (hα : α ≠ 0) (hB : ∀ κ ∈ I, (f κ).denom.eval₂ (algebraMap ℚ ℂ) α ≠ 0 ∧
        (g κ).denom.eval₂ (algebraMap ℚ ℂ) α⁻¹ ≠ 0) :
    ∑ κ ∈ I, RatFunc.eval (algebraMap ℚ ℂ) α (f κ) * RatFunc.eval (algebraMap ℚ ℂ) α⁻¹ (g κ) = R := by
  set D : ι → ℕ := fun κ => max (g κ).num.natDegree (g κ).denom.natDegree
  set a : ι → ℂ[X] := fun κ => (f κ).num.map (algebraMap ℚ ℂ)
  set b : ι → ℂ[X] := fun κ => (f κ).denom.map (algebraMap ℚ ℂ)
  set c : ι → ℂ[X] := fun κ => (reflect (D κ) (g κ).num).map (algebraMap ℚ ℂ)
  set d : ι → ℂ[X] := fun κ => (reflect (D κ) (g κ).denom).map (algebraMap ℚ ℂ)
  set P : ℂ[X] := ∑ κ ∈ I, a κ * c κ * ∏ κ' ∈ I.erase κ, (b κ' * d κ') - C R * ∏ κ ∈ I, (b κ * d κ)
  -- evaluation at a regular nonzero point
  have heval : ∀ z : ℂ, z ≠ 0 → (∀ κ ∈ I, (f κ).denom.eval₂ (algebraMap ℚ ℂ) z ≠ 0 ∧
      (g κ).denom.eval₂ (algebraMap ℚ ℂ) z⁻¹ ≠ 0) →
      P.eval z = ((∑ κ ∈ I, RatFunc.eval (algebraMap ℚ ℂ) z (f κ) *
        RatFunc.eval (algebraMap ℚ ℂ) z⁻¹ (g κ)) - R) * ∏ κ ∈ I, ((b κ).eval z * (d κ).eval z) ∧
      ∏ κ ∈ I, ((b κ).eval z * (d κ).eval z) ≠ 0 := by
    intro z hz hreg
    have hbz : ∀ κ ∈ I, (b κ).eval z = (f κ).denom.eval₂ (algebraMap ℚ ℂ) z := fun κ _ => by
      simp only [b]; rw [eval_map]
    have haz : ∀ κ ∈ I, (a κ).eval z = (f κ).num.eval₂ (algebraMap ℚ ℂ) z := fun κ _ => by
      simp only [a]; rw [eval_map]
    have hcz : ∀ κ ∈ I, (c κ).eval z = (g κ).num.eval₂ (algebraMap ℚ ℂ) z⁻¹ * z ^ D κ := fun κ _ => by
      simp only [c]; rw [eval_map, eval_inv_reflect _ _ (le_max_left _ _) hz]
    have hdz : ∀ κ ∈ I, (d κ).eval z = (g κ).denom.eval₂ (algebraMap ℚ ℂ) z⁻¹ * z ^ D κ := fun κ _ => by
      simp only [d]; rw [eval_map, eval_inv_reflect _ _ (le_max_right _ _) hz]
    have hb0 : ∀ κ ∈ I, (b κ).eval z ≠ 0 := fun κ hκ => by rw [hbz κ hκ]; exact (hreg κ hκ).1
    have hd0 : ∀ κ ∈ I, (d κ).eval z ≠ 0 := fun κ hκ => by
      rw [hdz κ hκ]; exact mul_ne_zero (hreg κ hκ).2 (pow_ne_zero _ hz)
    refine ⟨?_, prod_ne_zero_iff.mpr (fun κ hκ => mul_ne_zero (hb0 κ hκ) (hd0 κ hκ))⟩
    rw [key_poly_eval I a b c d R z hb0 hd0]
    congr 2
    apply sum_congr rfl; intro κ hκ
    unfold RatFunc.eval
    rw [haz κ hκ, hbz κ hκ, hcz κ hκ, hdz κ hκ, mul_div_mul_right _ _ (pow_ne_zero _ hz)]
  -- P vanishes on S
  have hP0 : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := (fun x : ℝ => (x : ℂ)) '' S)
    · rintro _ ⟨x, hx, rfl⟩
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hS0 x hx
      obtain ⟨h1, h2⟩ := heval (x : ℂ) hx0 (hA x hx).1
      show P.eval _ = 0
      rw [h1, (hA x hx).2, sub_self, zero_mul]
    · exact hS.image (fun a _ b _ h => by exact_mod_cast h)
  obtain ⟨h1, h2⟩ := heval α hα hB
  rw [hP0, eval_zero] at h1
  have := mul_eq_zero.mp h1.symm
  rcases this with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h h2

end

end KSJ
end

-- ===== module W26b =====
section
/-! W26b (wCL): T4, `kostkaJack` as a quotient of explicit polynomials, its value at a real
`x ≥ 0` through the Knop–Sahi side, and the degenerate cases (unequal weights, weight `0`). -/

open Finset
open OMA.S_mo_474925 (Admissible Critical arm leg kostkaJack K diagram)

namespace KSJ

noncomputable section

open Classical

/-- The tableaux of the statement. -/
def tabS (d w : YoungDiagram) : Finset (OMA.S_mo_474925.Box d → Fin (w.card + 1)) :=
  (univ : Finset (OMA.S_mo_474925.Box d → Fin (w.card + 1))).filter (fun T =>
    Admissible T ∧ ∀ i : Fin (w.card + 1), (univ.filter fun s => T s = i).card = w.rowLen i.val)

def numQ (d w : YoungDiagram) : Polynomial ℚ :=
  ∑ T ∈ tabS d w, ∏ s ∈ univ.filter (fun s => Critical T s),
    (Polynomial.X * ((arm d s : Polynomial ℚ) + 1) + ((leg d s : Polynomial ℚ) + 1))

def denQ (d : YoungDiagram) : Polynomial ℚ :=
  ∏ s : OMA.S_mo_474925.Box d,
    (Polynomial.X * (arm d s : Polynomial ℚ) + ((leg d s : Polynomial ℚ) + 1))

lemma kostkaJack_eq (d w : YoungDiagram) :
    kostkaJack d w = algebraMap (Polynomial ℚ) (RatFunc ℚ) (numQ d w) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (denQ d) := by
  unfold kostkaJack numQ denQ tabS
  simp only [map_sum, map_prod, map_add, map_mul, map_natCast, map_one, RatFunc.algebraMap_X]

lemma eval₂_real (p : Polynomial ℚ) (x : ℝ) :
    p.eval₂ (algebraMap ℚ ℂ) (x : ℂ) = ((p.eval₂ (algebraMap ℚ ℝ) x : ℝ) : ℂ) := by
  rw [show (algebraMap ℚ ℂ) = (Complex.ofRealHom).comp (algebraMap ℚ ℝ) from RingHom.ext_rat _ _]
  exact (Polynomial.hom_eval₂ p (algebraMap ℚ ℝ) Complex.ofRealHom x).symm

lemma numQ_eval (d w : YoungDiagram) (x : ℝ) :
    (numQ d w).eval₂ (algebraMap ℚ ℝ) x = ∑ T ∈ tabS d w, ∏ s ∈ univ.filter (fun s => Critical T s),
      (x * ((arm d s : ℝ) + 1) + ((leg d s : ℝ) + 1)) := by
  unfold numQ
  simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_finset_prod, Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_natCast, Polynomial.eval₂_one]

lemma denQ_eval (d : YoungDiagram) (x : ℝ) :
    (denQ d).eval₂ (algebraMap ℚ ℝ) x =
      ∏ s : OMA.S_mo_474925.Box d, (x * (arm d s : ℝ) + ((leg d s : ℝ) + 1)) := by
  unfold denQ
  simp only [Polynomial.eval₂_finset_prod, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_natCast, Polynomial.eval₂_one]

lemma denQ_pos (d : YoungDiagram) {x : ℝ} (hx : 0 ≤ x) :
    0 < (denQ d).eval₂ (algebraMap ℚ ℝ) x := by
  rw [denQ_eval]
  apply Finset.prod_pos
  intro s _
  have h1 : 0 ≤ x * (arm d s : ℝ) := mul_nonneg hx (Nat.cast_nonneg _)
  have h2 : (0 : ℝ) ≤ leg d s := Nat.cast_nonneg _
  linarith

lemma denQ_ne (d : YoungDiagram) : denQ d ≠ 0 := fun h => by
  have := denQ_pos d (le_refl (0 : ℝ))
  rw [h, Polynomial.eval₂_zero] at this
  exact lt_irrefl _ this

lemma denom_ne_real (d w : YoungDiagram) {x : ℝ} (hx : 0 ≤ x) :
    (kostkaJack d w).denom.eval₂ (algebraMap ℚ ℂ) (x : ℂ) ≠ 0 := by
  rw [kostkaJack_eq]
  apply ratfunc_denom_ne
  rw [eval₂_real]
  exact_mod_cast (denQ_pos d hx).ne'

/-- `K` at a real point `x ≥ 0`, through the Knop–Sahi side. -/
theorem K_real {N : ℕ} [NeZero N] {d w : YoungDiagram} (hd : d.card = N) (hw : w.card = N)
    {x : ℝ} (hx : 0 ≤ x) :
    RatFunc.eval (algebraMap ℚ ℂ) (x : ℂ) (kostkaJack d w) =
      (((JKS x (rowsOf N d)).coeff (Finsupp.equivFunOnFinite.symm (rowsOf N w)) /
        cKS x (rowsOf N d) : ℝ) : ℂ) := by
  have hdN : d.colLen 0 ≤ N := hd ▸ colLen0_le_card d
  have hQx : (denQ d).eval₂ (algebraMap ℚ ℂ) (x : ℂ) ≠ 0 := by
    rw [eval₂_real]; exact_mod_cast (denQ_pos d hx).ne'
  rw [kostkaJack_eq, ratfunc_eval_div (denQ_ne d) _ hQx, eval₂_real, eval₂_real, numQ_eval,
    denQ_eval, ← num_eq x hdN hw, ← den_eq x hdN, Complex.ofReal_div]
  rfl

/-! ## Degenerate cases and card facts -/

lemma tabS_eq_empty {d w : YoungDiagram} (h : d.card ≠ w.card) : tabS d w = ∅ := by
  by_contra hne
  obtain ⟨T, hT⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨-, -, hC⟩ := mem_filter.mp hT
  apply h
  have e1 : d.card = ∑ i : Fin (w.card + 1), (univ.filter fun s => T s = i).card := by
    show d.cells.card = _
    rw [← Fintype.card_coe d.cells, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun s _ => mem_coe.mpr (mem_univ (T s)))
  rw [e1]
  simp only [hC]
  rw [Fin.sum_univ_eq_sum_range (fun i => w.rowLen i),
    ← card_eq_sum_rowLen w _ (by have := colLen0_le_card w; omega)]

lemma kostkaJack_zero_of_ne {d w : YoungDiagram} (h : d.card ≠ w.card) : kostkaJack d w = 0 := by
  rw [kostkaJack_eq, numQ, tabS_eq_empty h, sum_empty, map_zero, zero_div]

lemma K_zero_of_ne {d w : YoungDiagram} (h : d.card ≠ w.card) (z : ℂ) : K d w z = 0 := by
  unfold K; rw [kostkaJack_zero_of_ne h, RatFunc.eval_zero]

lemma kostkaJack_empty {d w : YoungDiagram} (hd : d.card = 0) (hw : w.card = 0) :
    kostkaJack d w = 1 := by
  haveI hE : IsEmpty (OMA.S_mo_474925.Box d) :=
    ⟨fun c => absurd hd (Finset.card_pos.mpr ⟨c.1, c.2⟩).ne'⟩
  have h1 : denQ d = 1 := by
    unfold denQ; rw [Finset.univ_eq_empty, prod_empty]
  have h2 : numQ d w = 1 := by
    unfold numQ
    have e : tabS d w = univ := by
      apply Finset.filter_true_of_mem
      intro T _
      refine ⟨fun s => isEmptyElim s, fun i => ?_⟩
      rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
        rowLen_eq_zero (by have := colLen0_le_card w; omega)]
    rw [e, Fintype.sum_unique, Finset.univ_eq_empty, Finset.filter_empty, prod_empty]
  rw [kostkaJack_eq, h1, h2, map_one, div_one]

lemma card_transpose (d : YoungDiagram) : d.transpose.card = d.card := by
  show ((Equiv.prodComm _ _).finsetCongr d.cells).card = d.cells.card
  rw [Equiv.finsetCongr_apply, Finset.card_map]

lemma colLen0_diagram {n : ℕ} (p : n.Partition) : (diagram p).colLen 0 ≤ n := by
  by_contra h
  have hm : (n, 0) ∈ diagram p := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le h)
  unfold OMA.S_mo_474925.diagram at hm
  obtain ⟨h1, -⟩ := YoungDiagram.mem_ofRowLens.mp hm
  rw [Multiset.length_sort] at h1
  have := card_parts_le p
  omega

lemma card_diagram {n : ℕ} (p : n.Partition) : (diagram p).card = n := by
  rw [card_eq_sum_rowLen _ n (colLen0_diagram p), ← Fin.sum_univ_eq_sum_range]
  exact sum_lamOf p

lemma rowsOf_transpose {N : ℕ} [NeZero N] {d : YoungDiagram} (hd : d.colLen 0 ≤ N) :
    rowsOf N d.transpose = fun c : Fin N => colLen (rowsOf N d) (c : ℕ) := by
  funext c
  show d.transpose.rowLen c = colLen (rowsOf N d) c
  rw [YoungDiagram.rowLen_transpose, colLen_rowsOf hd]

end

end KSJ
end

-- ===== module W26c =====
section
/-! W26c (wCL): T5, the statement of mo-474925 from the coefficient identities
`Smat_eq` (generic irrational `α > 0`) and `Amat_zero_eq` (`α = 0`), transferred to every regular
complex parameter by `transfer_identity`. -/

open Finset
open Mo417959Defs Mo417959Proof
open OMA.S_mo_474925 (kostkaJack K Regular diagram)

namespace KSJ

noncomputable section

open Classical

theorem main_pos {n : ℕ} (hn : 1 ≤ n) (lam μ : n.Partition) (α : ℂ) (hα : α ≠ 0)
    (hreg : ∀ κ : n.Partition, Regular (diagram κ) (diagram lam) α ∧
      Regular (diagram κ).transpose (diagram μ) α⁻¹) :
    ∑ κ : n.Partition, K (diagram κ) (diagram lam) α * K (diagram κ).transpose (diagram μ) α⁻¹ =
      K (diagram lam).transpose (diagram μ) 0 := by
  haveI : NeZero n := ⟨by omega⟩
  have hcd : ∀ κ : n.Partition, (diagram κ).card = n := card_diagram
  have hct : ∀ κ : n.Partition, (diagram κ).transpose.card = n := fun κ => by
    rw [card_transpose, card_diagram]
  have hcl : ∀ κ : n.Partition, (diagram κ).colLen 0 ≤ n := colLen0_diagram
  have hrowsT : ∀ κ : n.Partition, rowsOf n (diagram κ).transpose = conj (lamOf κ) :=
    fun κ => rowsOf_transpose (hcl κ)
  have hPar : ∀ κ : n.Partition, lamOf κ ∈ Par n n :=
    fun κ => mem_Par.mpr ⟨lamOf_anti κ, sum_lamOf κ⟩
  have e3 : K (diagram lam).transpose (diagram μ) 0 =
      ((Amat 0 (conj (lamOf lam)) (lamOf μ) : ℝ) : ℂ) := by
    have h := K_real (hct lam) (hcd μ) (le_refl (0 : ℝ))
    rw [hrowsT lam, Complex.ofReal_zero] at h
    exact h
  have hA : ∀ x ∈ {x : ℝ | 0 < x ∧ Irrational x},
      (∀ κ ∈ (univ : Finset n.Partition),
        (kostkaJack (diagram κ) (diagram lam)).denom.eval₂ (algebraMap ℚ ℂ) (x : ℂ) ≠ 0 ∧
        (kostkaJack (diagram κ).transpose (diagram μ)).denom.eval₂ (algebraMap ℚ ℂ)
          ((x : ℂ)⁻¹) ≠ 0) ∧
      ∑ κ ∈ (univ : Finset n.Partition),
        RatFunc.eval (algebraMap ℚ ℂ) (x : ℂ) (kostkaJack (diagram κ) (diagram lam)) *
          RatFunc.eval (algebraMap ℚ ℂ) ((x : ℂ)⁻¹) (kostkaJack (diagram κ).transpose (diagram μ)) =
        K (diagram lam).transpose (diagram μ) 0 := by
    rintro x ⟨hx, hirr⟩
    have hxi : ((x : ℂ))⁻¹ = ((x⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv x).symm
    refine ⟨fun κ _ => ⟨denom_ne_real _ _ hx.le, ?_⟩, ?_⟩
    · rw [hxi]; exact denom_ne_real _ _ (inv_pos.mpr hx).le
    · rw [hxi]
      have e1 : ∀ κ : n.Partition,
          RatFunc.eval (algebraMap ℚ ℂ) (x : ℂ) (kostkaJack (diagram κ) (diagram lam)) =
            ((Amat x (lamOf κ) (lamOf lam) : ℝ) : ℂ) := fun κ => K_real (hcd κ) (hcd lam) hx.le
      have e2 : ∀ κ : n.Partition,
          RatFunc.eval (algebraMap ℚ ℂ) ((x⁻¹ : ℝ) : ℂ) (kostkaJack (diagram κ).transpose (diagram μ)) =
            ((Amat x⁻¹ (conj (lamOf κ)) (lamOf μ) : ℝ) : ℂ) := fun κ => by
        have h := K_real (hct κ) (hcd μ) (inv_pos.mpr hx).le
        rw [hrowsT κ] at h
        exact h
      simp only [e1, e2]
      rw [e3, Amat_zero_eq hn (le_refl n) (hPar lam) (hPar μ),
        ← Smat_eq hx hirr hn (le_refl n) (hPar lam) (hPar μ)]
      unfold Smat
      push_cast
      exact sum_partition_eq (fun ν => ((Amat x ν (lamOf lam) : ℝ) : ℂ) *
        ((Amat x⁻¹ (conj ν) (lamOf μ) : ℝ) : ℂ))
  exact transfer_identity (univ : Finset n.Partition)
    (fun κ => kostkaJack (diagram κ) (diagram lam))
    (fun κ => kostkaJack (diagram κ).transpose (diagram μ))
    (K (diagram lam).transpose (diagram μ) 0) {x : ℝ | 0 < x ∧ Irrational x} infinite_irr
    (fun x hx => hx.1.ne') hA α hα (fun κ _ => hreg κ)

theorem main_all : ∀ (n m : ℕ) (lam : n.Partition) (μ : m.Partition) (α : ℂ),
    α ≠ 0 → α ≠ 1 →
    (∀ κ : n.Partition, Regular (diagram κ) (diagram lam) α ∧
      Regular (diagram κ).transpose (diagram μ) α⁻¹) →
    (∑ κ : n.Partition, K (diagram κ) (diagram lam) α *
      K (diagram κ).transpose (diagram μ) α⁻¹) = K (diagram lam).transpose (diagram μ) 0 := by
  intro n m lam μ α hα _ hreg
  by_cases hnm : n = m
  · subst hnm
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have h1 : ∀ (d w : YoungDiagram), d.card = 0 → w.card = 0 → ∀ z, K d w z = 1 :=
        fun d w hd hw z => by unfold K; rw [kostkaJack_empty hd hw, RatFunc.eval_one]
      rw [h1 (diagram lam).transpose (diagram μ) (by rw [card_transpose, card_diagram])
        (card_diagram μ), Fintype.sum_unique,
        h1 (diagram (default : Nat.Partition 0)) (diagram lam) (card_diagram _) (card_diagram lam),
        h1 (diagram (default : Nat.Partition 0)).transpose (diagram μ)
          (by rw [card_transpose, card_diagram]) (card_diagram μ), one_mul]
    · exact main_pos hpos lam μ α hα hreg
  · have hz : ∀ (d w : YoungDiagram), d.card = n → w.card = m → ∀ z, K d w z = 0 :=
      fun d w hd hw z => K_zero_of_ne (by rw [hd, hw]; exact hnm) z
    rw [hz (diagram lam).transpose (diagram μ) (by rw [card_transpose, card_diagram])
      (card_diagram μ)]
    apply Finset.sum_eq_zero
    intro κ _
    rw [hz (diagram κ).transpose (diagram μ) (by rw [card_transpose, card_diagram])
      (card_diagram μ), mul_zero]

end

end KSJ
end

theorem OMA.solution : type_of% @OMA.S_mo_474925.main := KSJ.main_all
