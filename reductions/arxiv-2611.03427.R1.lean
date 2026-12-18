import OMAStatements.S_arxiv_2611_03427
import Mathlib

-- Credit: @dynamicwebpaige

/-
Reduction for Hollom's Question 4.1 on uniformly bounded signed partial sums
after permutation.

We completely resolve dimensions `d = 0` and `d = 1` (with explicit uniform
constant `C = 1` via greedy sign selection), provide reusable partial-sum and
coordinate-bound helper lemmas, and decompose the remaining dimensions `d ≥ 2`
into:
- `H1`: for every finite dimension cutoff `D`, there is a uniform bound `C(D)`
  covering all dimensions `2 ≤ d ≤ D` (the finite-dimensional Steinitz /
  Bárány–Grinberg signed-rearrangement regime);
- `H2`: there exist a cutoff `D ≥ 2` and a uniform constant `C > 0` covering
  all sufficiently high dimensions `d > D` (the asymptotic high-dimensional
  regime).
-/

namespace OMA.R_arxiv_2611_03427_R1

open scoped BigOperators

/-- For any vector in `EuclideanSpace ℝ (Fin d)`, each coordinate has absolute
value bounded by the Euclidean norm. -/
lemma abs_coord_le_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |x j| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j

/-- Coordinate evaluation commutes with finite sums in `EuclideanSpace`. -/
lemma sum_apply_coord {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Signed linear combination evaluated at a coordinate. -/
lemma sum_smul_apply_coord {ι : Type*} {d : ℕ} (s : Finset ι)
    (c : ι → ℝ) (f : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ i ∈ s, c i • f i) j = ∑ i ∈ s, c i * f i j := by
  rw [sum_apply_coord]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [PiLp.smul_apply, smul_eq_mul]

/-- A norm bound on a signed partial sum implies the corresponding coordinatewise
bound in every coordinate. -/
lemma abs_sum_mul_le_of_norm_sum_smul_le {ι : Type*} {d : ℕ} (s : Finset ι)
    (c : ι → ℝ) (f : ι → EuclideanSpace ℝ (Fin d)) {C : ℝ}
    (h : ‖∑ i ∈ s, c i • f i‖ ≤ C) (j : Fin d) :
    |∑ i ∈ s, c i * f i j| ≤ C := by
  rw [← sum_smul_apply_coord]
  exact (abs_coord_le_norm _ j).trans h

/-- Reindexing a partial sum over `Fin n` along a permutation `order` equals the
sum over the image finset. -/
lemma sum_filter_comp_perm {α : Type*} [AddCommMonoid α] {n : ℕ}
    (order : Equiv.Perm (Fin n)) (g : Fin n → α) (k : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), g (order i) =
      ∑ x ∈ (Finset.univ.filter (fun i : Fin n => i.val < k)).image order, g x := by
  rw [Finset.sum_image]
  intro a _ b _ hab
  exact order.injective hab

/-- Cardinality of the initial segment `{i : Fin n | i.val < k}` is `min k n`. -/
lemma card_filter_lt_le {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  have hbij :
      (Finset.univ.filter (fun i : Fin n => i.val < k)).card =
        (Finset.range k).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨⟨m, lt_of_lt_of_le hm hk⟩, ?_, rfl⟩
      simp [hm]
  simpa using hbij

/-- Greedy step in dimension 1: given `S, x ∈ [-1, 1]`, there is a sign
`ε ∈ {-1, 1}` such that `|S + ε * x| ≤ 1`. -/
lemma exists_sign_add_abs_le_one {S x : ℝ} (hS : |S| ≤ 1) (hx : |x| ≤ 1) :
    ∃ ε : ℝ, (ε = -1 ∨ ε = 1) ∧ |S + ε * x| ≤ 1 := by
  rw [abs_le] at hS hx
  by_cases hprod : 0 ≤ S * x
  · refine ⟨-1, Or.inl rfl, ?_⟩
    rw [abs_le]
    rcases mul_nonneg_iff.mp hprod with ⟨hS0, hx0⟩ | ⟨hS0, hx0⟩ <;> constructor <;> linarith
  · have hprod_neg : S * x < 0 := lt_of_not_ge hprod
    refine ⟨1, Or.inr rfl, ?_⟩
    rw [abs_le]
    rcases mul_neg_iff.mp hprod_neg with ⟨hS0, hx0⟩ | ⟨hS0, hx0⟩ <;> constructor <;> linarith

/-- Complete solution in dimension 1: any finite sequence of real numbers in
`[-1, 1]` admits signs in `{-1, 1}` keeping every partial sum in `[-1, 1]`. -/
lemma greedy_signs_one_dim :
    ∀ (n : ℕ) (a : Fin n → ℝ), (∀ i, |a i| ≤ 1) →
      ∃ sign : Fin n → ℝ,
        (∀ i, sign i = -1 ∨ sign i = 1) ∧
        ∀ k ≤ n,
          |∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
            sign i * a i| ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro a _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro k _
    simp
  | succ n ih =>
    intro a ha
    obtain ⟨sign', hsign', hbound'⟩ := ih (fun i => a i.castSucc) (fun i => ha i.castSucc)
    have hSn : |∑ i : Fin n, sign' i * a i.castSucc| ≤ 1 := by
      have hfilt :
          Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
        ext i
        simp
      simpa [hfilt] using hbound' n le_rfl
    obtain ⟨ε, hε, hSε⟩ := exists_sign_add_abs_le_one hSn (ha (Fin.last n))
    let sign : Fin (n + 1) → ℝ := Fin.snoc sign' ε
    refine ⟨sign, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [sign] using hε
      · intro j
        simpa [sign] using hsign' j
    · intro k hk
      rcases Nat.lt_or_eq_of_le hk with hklt | rfl
      · have hkn : k ≤ n := Nat.lt_succ_iff.mp hklt
        have hsum :
            ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.val < k), sign i * a i =
              ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), sign' i * a i.castSucc := by
          symm
          refine Finset.sum_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact hj
          · intro j₁ _ j₂ _ h
            exact Fin.castSucc_injective n h
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine ⟨⟨i.val, lt_of_lt_of_le hi hkn⟩, ?_, Fin.ext rfl⟩
            simp [hi]
          · intro j _
            simp [sign]
        rw [hsum]
        exact hbound' k hkn
      · have hfilt :
            Finset.univ.filter (fun i : Fin (n + 1) => i.val < n + 1) = Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ => trivial, fun _ => i.isLt⟩
        rw [hfilt, Fin.sum_univ_castSucc]
        have hcast :
            ∑ i : Fin n, sign i.castSucc * a i.castSucc =
              ∑ i : Fin n, sign' i * a i.castSucc := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [sign]
        rw [hcast]
        simpa [sign] using hSε

/-- Dimension `d = 0` holds trivially with constant `C = 1`. -/
lemma dim_zero_bound (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin 0)) :
    ∃ (order : Equiv.Perm (Fin n)) (sign : Fin n → ℝ),
      (∀ i, sign i = -1 ∨ sign i = 1) ∧
      ∀ k ≤ n, ∀ j : Fin 0,
        |∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
          sign i * v (order i) j| ≤ 1 :=
  ⟨Equiv.refl (Fin n), fun _ => 1, fun _ => Or.inr rfl, fun _ _ j => Fin.elim0 j⟩

/-- Dimension `d = 1` holds with constant `C = 1` and the identity permutation. -/
lemma dim_one_bound (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin 1))
    (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ (order : Equiv.Perm (Fin n)) (sign : Fin n → ℝ),
      (∀ i, sign i = -1 ∨ sign i = 1) ∧
      ∀ k ≤ n, ∀ j : Fin 1,
        |∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
          sign i * v (order i) j| ≤ 1 := by
  have ha : ∀ i : Fin n, |v i 0| ≤ 1 := fun i => (abs_coord_le_norm (v i) 0).trans (hv i)
  obtain ⟨sign, hsign, hbound⟩ := greedy_signs_one_dim n (fun i => v i 0) ha
  refine ⟨Equiv.refl (Fin n), sign, hsign, ?_⟩
  intro k hk j
  fin_cases j
  simpa using hbound k hk

/-- Finite-dimensional signed rearrangement bound: for every dimension cutoff
`D : ℕ`, there exists a uniform constant `C > 0` bounding signed partial sums
for all dimensions `2 ≤ d ≤ D`. -/
def H1 : Prop :=
  ∀ D : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ), 2 ≤ d → d ≤ D →
      ∀ (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)),
        (∀ i, ‖v i‖ ≤ 1) →
        ∃ (order : Equiv.Perm (Fin n)) (sign : Fin n → ℝ),
          (∀ i, sign i = -1 ∨ sign i = 1) ∧
          ∀ k ≤ n, ∀ j : Fin d,
            |∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
              sign i * v (order i) j| ≤ C

/-- High-dimensional asymptotic bound: there exist a dimension cutoff `D ≥ 2`
and a uniform constant `C > 0` bounding signed partial sums for all `d > D`. -/
def H2 : Prop :=
  ∃ (D : ℕ) (C : ℝ), 2 ≤ D ∧ 0 < C ∧
    ∀ (d : ℕ), D < d →
      ∀ (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)),
        (∀ i, ‖v i‖ ≤ 1) →
        ∃ (order : Equiv.Perm (Fin n)) (sign : Fin n → ℝ),
          (∀ i, sign i = -1 ∨ sign i = 1) ∧
          ∀ k ≤ n, ∀ j : Fin d,
            |∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
              sign i * v (order i) j| ≤ C

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_03427.main := by
  intro h1 h2
  obtain ⟨D, C₂, _, _, hC₂⟩ := h2
  obtain ⟨C₁, _, hC₁⟩ := h1 D
  refine ⟨max 1 (max C₁ C₂), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro d n v hv
  match d with
  | 0 =>
    obtain ⟨order, sign, hsign, hbound⟩ := dim_zero_bound n v
    exact ⟨order, sign, hsign, fun k hk j => (hbound k hk j).trans (le_max_left _ _)⟩
  | 1 =>
    obtain ⟨order, sign, hsign, hbound⟩ := dim_one_bound n v hv
    exact ⟨order, sign, hsign, fun k hk j => (hbound k hk j).trans (le_max_left _ _)⟩
  | d + 2 =>
    by_cases hle : d + 2 ≤ D
    · obtain ⟨order, sign, hsign, hbound⟩ := hC₁ (d + 2) (by omega) hle n v hv
      refine ⟨order, sign, hsign, fun k hk j => ?_⟩
      exact (hbound k hk j).trans ((le_max_left C₁ C₂).trans (le_max_right 1 _))
    · have hgt : D < d + 2 := Nat.lt_of_not_ge hle
      obtain ⟨order, sign, hsign, hbound⟩ := hC₂ (d + 2) hgt n v hv
      refine ⟨order, sign, hsign, fun k hk j => ?_⟩
      exact (hbound k hk j).trans ((le_max_right C₁ C₂).trans (le_max_right 1 _))

end OMA.R_arxiv_2611_03427_R1
