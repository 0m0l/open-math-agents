import OMAStatements.S_mo_169123
import Mathlib

/-!
# Probabilistic construction of unbalanced left `d`-regular `(k, ε)`-expanders

We partition the right vertex set `Fin (d * b)` into `d` blocks of size `b`, and
sample `f : Fin n → Fin d → Fin b` uniformly at random, connecting `u : Fin n`
to `(i, f u i)` in each block `i : Fin d`. Every graph in this ensemble is
automatically left `d`-regular. Using an inductive exponential-moment bound on the
collision count `colCount` across the `d` blocks and a union bound over subsets
`S ⊆ Fin n` of size `2 ≤ |S| ≤ k`, we prove that for `d = ⌈10 * log(n / k) / ε⌉₊`
and `b = ⌈20 * k / ε⌉₊`, the probability that some `S` violates expansion is `< 1`.
-/

noncomputable section

namespace OMA.P_mo_169123

open OMA.S_mo_169123
open scoped BigOperators

/-- Equivalence splitting `Fin (m + 1) → α` into the `0`-th coordinate and the tail `Fin m → α`. -/
def piFinSuccEquiv (α : Type*) (m : ℕ) : (Fin (m + 1) → α) ≃ α × (Fin m → α) where
  toFun g := (g 0, fun i => g i.succ)
  invFun p := Fin.cons (α := fun _ => α) p.1 p.2
  left_inv g := by
    ext r
    refine Fin.cases ?_ ?_ r <;> simp
  right_inv p := by
    ext <;> simp

/-- Number of collisions inside a tuple `g : Fin m → Fin d → Fin b`, i.e., `d * m` minus the
total number of distinct vertices hit across all `d` blocks. -/
def colCount {m d b : ℕ} (g : Fin m → Fin d → Fin b) : ℕ :=
  d * m - ∑ i : Fin d, (Finset.univ.image (fun r => g r i)).card

lemma sum_image_card_le {m d b : ℕ} (g : Fin m → Fin d → Fin b) :
    ∑ i : Fin d, (Finset.univ.image (fun r => g r i)).card ≤ d * m := by
  calc
    ∑ i : Fin d, (Finset.univ.image (fun r => g r i)).card
      ≤ ∑ _i : Fin d, m := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact Finset.card_image_le.trans (by simp)
    _ = d * m := by simp

lemma colCount_cons {m d b : ℕ} (h : Fin d → Fin b) (g : Fin m → Fin d → Fin b) :
    colCount (Fin.cons (α := fun _ => Fin d → Fin b) h g) =
      colCount g + ∑ i : Fin d, if h i ∈ Finset.univ.image (fun r => g r i) then 1 else 0 := by
  classical
  unfold colCount
  have him : ∀ i : Fin d,
      Finset.univ.image (fun r => (Fin.cons (α := fun _ => Fin d → Fin b) h g r) i) =
        insert (h i) (Finset.univ.image (fun r => g r i)) := by
    intro i
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨r, rfl⟩
      refine Fin.cases ?_ ?_ r
      · left; rfl
      · intro j; right; exact ⟨j, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨j.succ, rfl⟩
  have hcard : ∀ i : Fin d,
      (Finset.univ.image (fun r => (Fin.cons (α := fun _ => Fin d → Fin b) h g r) i)).card =
        (Finset.univ.image (fun r => g r i)).card +
          if h i ∈ Finset.univ.image (fun r => g r i) then 0 else 1 := by
    intro i
    rw [him i]
    by_cases hmem : h i ∈ Finset.univ.image (fun r => g r i)
    · simp [Finset.insert_eq_of_mem hmem, hmem]
    · simp [Finset.card_insert_of_notMem hmem, hmem]
  have hsum : ∑ i : Fin d, (Finset.univ.image (fun r => (Fin.cons (α := fun _ => Fin d → Fin b) h g r) i)).card =
      (∑ i : Fin d, (Finset.univ.image (fun r => g r i)).card) +
        ∑ i : Fin d, if h i ∈ Finset.univ.image (fun r => g r i) then 0 else 1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact hcard i
  have hsplit : (∑ i : Fin d, if h i ∈ Finset.univ.image (fun r => g r i) then 0 else 1) +
      (∑ i : Fin d, if h i ∈ Finset.univ.image (fun r => g r i) then 1 else 0) = d := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∑ i : Fin d, ((if h i ∈ Finset.univ.image (fun r => g r i) then 0 else 1) +
        (if h i ∈ Finset.univ.image (fun r => g r i) then 1 else 0)) = ∑ _i : Fin d, 1 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      split_ifs <;> omega
    rw [h1]
    simp
  have hle := sum_image_card_le g
  rw [hsum, mul_add, mul_one]
  omega

/-- Inductive exponential-moment bound on `colCount g` for `m ≤ s`. -/
lemma mgf_colCount_le (d b s : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∀ m ≤ s,
      ∑ g : Fin m → Fin d → Fin b, Real.exp (t * (colCount g : ℝ)) ≤
        ((b : ℝ) + (s : ℝ) * (Real.exp t - 1)) ^ (d * m) := by
  classical
  intro m hm
  induction m with
  | zero =>
    have huniq : Unique (Fin 0 → Fin d → Fin b) := inferInstance
    simp [colCount]
  | succ m ih =>
    have hm_le : m ≤ s := Nat.le_of_succ_le hm
    have ih' := ih hm_le
    rw [Fintype.sum_equiv (piFinSuccEquiv (Fin d → Fin b) m)
      (fun g => Real.exp (t * (colCount g : ℝ)))
      (fun p => Real.exp (t * (colCount (Fin.cons (α := fun _ => Fin d → Fin b) p.1 p.2) : ℝ)))
      (fun g => congrArg (fun x => Real.exp (t * (colCount x : ℝ)))
        ((piFinSuccEquiv (Fin d → Fin b) m).left_inv g).symm)]
    rw [Fintype.sum_prod_type]
    have hrewrite :
        ∑ h : Fin d → Fin b, ∑ g : Fin m → Fin d → Fin b,
          Real.exp (t * (colCount (Fin.cons (α := fun _ => Fin d → Fin b) h g) : ℝ)) =
        ∑ g : Fin m → Fin d → Fin b,
          Real.exp (t * (colCount g : ℝ)) *
            ∑ h : Fin d → Fin b, ∏ i : Fin d,
              (if h i ∈ Finset.univ.image (fun r => g r i) then Real.exp t else 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro g _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro h _
      rw [colCount_cons h g]
      push_cast
      rw [mul_add, Real.exp_add]
      congr 1
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl ?_
      intro i _
      split_ifs <;> simp
    rw [hrewrite]
    have hexp_ge : 1 ≤ Real.exp t := Real.one_le_exp ht
    have hinner : ∀ g : Fin m → Fin d → Fin b,
        ∑ h : Fin d → Fin b, ∏ i : Fin d,
          (if h i ∈ Finset.univ.image (fun r => g r i) then Real.exp t else 1) ≤
        ((b : ℝ) + (s : ℝ) * (Real.exp t - 1)) ^ d := by
      intro g
      rw [← Fintype.prod_sum (fun i y =>
        if y ∈ Finset.univ.image (fun r => g r i) then Real.exp t else 1)]
      have hterm : ∀ i : Fin d,
          0 ≤ ∑ y : Fin b,
            (if y ∈ Finset.univ.image (fun r => g r i) then Real.exp t else 1) ∧
          ∑ y : Fin b,
            (if y ∈ Finset.univ.image (fun r => g r i) then Real.exp t else 1) ≤
          (b : ℝ) + (s : ℝ) * (Real.exp t - 1) := by
        intro i
        set A := Finset.univ.image (fun r => g r i)
        have hsum_y : ∑ y : Fin b, (if y ∈ A then Real.exp t else (1 : ℝ)) =
            (b : ℝ) + (A.card : ℝ) * (Real.exp t - 1) := by
          have h1 : ∀ y : Fin b, (if y ∈ A then Real.exp t else (1 : ℝ)) =
              1 + if y ∈ A then (Real.exp t - 1) else 0 := by
            intro y
            split_ifs <;> ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_mem,
            Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_y]
        have hA_le : (A.card : ℝ) ≤ (s : ℝ) := by
          exact_mod_cast (Finset.card_image_le.trans (by simp)).trans hm_le
        refine ⟨by positivity, ?_⟩
        nlinarith
      calc
        ∏ i : Fin d, ∑ y : Fin b,
            (if y ∈ Finset.univ.image (fun r => g r i) then Real.exp t else 1)
          ≤ ∏ _i : Fin d, ((b : ℝ) + (s : ℝ) * (Real.exp t - 1)) := by
            refine Finset.prod_le_prod ?_ ?_
            · intro i _; exact (hterm i).1
            · intro i _; exact (hterm i).2
        _ = ((b : ℝ) + (s : ℝ) * (Real.exp t - 1)) ^ d := by simp
    calc
      ∑ g : Fin m → Fin d → Fin b,
          Real.exp (t * (colCount g : ℝ)) *
            ∑ h : Fin d → Fin b, ∏ i : Fin d,
              (if h i ∈ Finset.univ.image (fun r => g r i) then Real.exp t else 1)
        ≤ ∑ g : Fin m → Fin d → Fin b,
            Real.exp (t * (colCount g : ℝ)) *
              ((b : ℝ) + (s : ℝ) * (Real.exp t - 1)) ^ d := by
          refine Finset.sum_le_sum ?_
          intro g _
          exact mul_le_mul_of_nonneg_left (hinner g) (Real.exp_pos _).le
      _ = (∑ g : Fin m → Fin d → Fin b, Real.exp (t * (colCount g : ℝ))) *
            ((b : ℝ) + (s : ℝ) * (Real.exp t - 1)) ^ d := by
          rw [← Finset.sum_mul]
      _ ≤ ((b : ℝ) + (s : ℝ) * (Real.exp t - 1)) ^ (d * m) *
            ((b : ℝ) + (s : ℝ) * (Real.exp t - 1)) ^ d := by
          refine mul_le_mul_of_nonneg_right ih' ?_
          positivity
      _ = ((b : ℝ) + (s : ℝ) * (Real.exp t - 1)) ^ (d * (m + 1)) := by
          rw [← pow_add, mul_add, mul_one]

/-- Construct the bipartite adjacency relation from a block assignment `f : Fin n → Fin d → Fin b`. -/
def mkAdj {n d b : ℕ} (f : Fin n → Fin d → Fin b) : Fin n → Fin (d * b) → Prop :=
  fun u v => ∃ i : Fin d, finProdFinEquiv (i, f u i) = v

lemma mkAdj_leftDRegular {n d b : ℕ} (f : Fin n → Fin d → Fin b) :
    IsLeftDRegular (mkAdj f) d := by
  classical
  intro u
  have hset : {v : Fin (d * b) | mkAdj f u v} =
      ((Finset.univ : Finset (Fin d)).image (fun i => finProdFinEquiv (i, f u i)) : Set (Fin (d * b))) := by
    ext v
    simp [mkAdj]
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective]
  · simp
  · intro i₁ i₂ h
    have := finProdFinEquiv.injective h
    exact (Prod.ext_iff.mp this).1

lemma mkAdj_neighbors_card {n d b : ℕ} (f : Fin n → Fin d → Fin b) (S : Finset (Fin n)) :
    (neighbors (mkAdj f) (S : Set (Fin n))).ncard =
      ∑ i : Fin d, (S.image (fun u => f u i)).card := by
  classical
  let B : Fin d → Finset (Fin (d * b)) := fun i =>
    (S.image (fun u => f u i)).image (fun y => finProdFinEquiv (i, y))
  have hset : neighbors (mkAdj f) (S : Set (Fin n)) =
      ((Finset.univ : Finset (Fin d)).biUnion B : Set (Fin (d * b))) := by
    ext v
    simp only [neighbors, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion,
      Finset.mem_univ, true_and, B, Finset.mem_image, mkAdj]
    constructor
    · rintro ⟨u, hu, i, rfl⟩
      exact ⟨i, f u i, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨i, y, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, i, rfl⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro i _
    exact Finset.card_image_of_injective _ (fun y₁ y₂ h => (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2)
  · intro i₁ _ i₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [B, Finset.mem_image] at hv₁ hv₂
    rcases hv₁ with ⟨y₁, _, rfl⟩
    rcases hv₂ with ⟨y₂, _, h⟩
    have := (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1
    exact hne this.symm

/-- Splitting `Fin n → α` along a subset `S : Finset (Fin n)` of size `s`. -/
def splitFinEquiv (α : Type*) {n s : ℕ} (S : Finset (Fin n)) (hs : S.card = s) :
    (Fin n → α) ≃ (Fin s → α) × ({u : Fin n // u ∉ S} → α) where
  toFun f := (fun r => f ((S.equivFinOfCardEq hs).symm r).1, fun u => f u.1)
  invFun p u := if hu : u ∈ S then p.1 (S.equivFinOfCardEq hs ⟨u, hu⟩) else p.2 ⟨u, hu⟩
  left_inv f := by
    ext u
    by_cases hu : u ∈ S <;> simp [hu]
  right_inv p := by
    ext x
    · simp
    · simp [x.2]

lemma bad_count_subset_le {n d b s : ℕ} (S : Finset (Fin n)) (hs : S.card = s)
    (_hs_pos : 1 ≤ s) (hb_pos : 0 < b) (ε : ℝ) (_hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t) :
    ((Finset.univ.filter (fun f : Fin n → Fin d → Fin b =>
        (neighbors (mkAdj f) (S : Set (Fin n))).ncard ≤ (1 - ε) * (d : ℝ) * (s : ℝ))).card : ℝ) ≤
      (b : ℝ) ^ (n * d) *
        Real.exp (-t * ε * (d : ℝ) * (s : ℝ)) *
          (1 + (s : ℝ) / (b : ℝ) * (Real.exp t - 1)) ^ (d * s) := by
  classical
  let e := splitFinEquiv (Fin d → Fin b) S hs
  have hcol_eq : ∀ p : (Fin s → Fin d → Fin b) × ({u : Fin n // u ∉ S} → Fin d → Fin b),
      (neighbors (mkAdj (e.symm p)) (S : Set (Fin n))).ncard + colCount p.1 = d * s := by
    intro p
    rw [mkAdj_neighbors_card]
    have him : ∀ i : Fin d,
        S.image (fun u => e.symm p u i) = Finset.univ.image (fun r => p.1 r i) := by
      intro i
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨S.equivFinOfCardEq hs ⟨u, hu⟩, ?_⟩
        simp [e, splitFinEquiv, hu]
      · rintro ⟨r, rfl⟩
        refine ⟨((S.equivFinOfCardEq hs).symm r).1, ((S.equivFinOfCardEq hs).symm r).2, ?_⟩
        simp [e, splitFinEquiv, ((S.equivFinOfCardEq hs).symm r).2]
    have hsum_eq : ∑ i : Fin d, (S.image (fun u => e.symm p u i)).card =
        ∑ i : Fin d, (Finset.univ.image (fun r => p.1 r i)).card := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [him i]
    rw [hsum_eq]
    unfold colCount
    have hle := sum_image_card_le p.1
    omega
  have hcard_eq :
      (Finset.univ.filter (fun f : Fin n → Fin d → Fin b =>
        ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤ (1 - ε) * (d : ℝ) * (s : ℝ))).card =
      Fintype.card ({u : Fin n // u ∉ S} → Fin d → Fin b) *
        (Finset.univ.filter (fun g : Fin s → Fin d → Fin b =>
          ε * (d : ℝ) * (s : ℝ) ≤ (colCount g : ℝ))).card := by
    have hset_eq : (Finset.univ.filter (fun f : Fin n → Fin d → Fin b =>
        ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤ (1 - ε) * (d : ℝ) * (s : ℝ))).card =
      Fintype.card {f : Fin n → Fin d → Fin b //
        ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤ (1 - ε) * (d : ℝ) * (s : ℝ)} := by
      rw [Fintype.card_subtype]
    have hset_eq2 : (Finset.univ.filter (fun g : Fin s → Fin d → Fin b =>
        ε * (d : ℝ) * (s : ℝ) ≤ (colCount g : ℝ))).card =
      Fintype.card {g : Fin s → Fin d → Fin b //
        ε * (d : ℝ) * (s : ℝ) ≤ (colCount g : ℝ)} := by
      rw [Fintype.card_subtype]
    rw [hset_eq, hset_eq2]
    let eProd : {p : (Fin s → Fin d → Fin b) × ({u : Fin n // u ∉ S} → Fin d → Fin b) //
        ε * (d : ℝ) * (s : ℝ) ≤ (colCount p.1 : ℝ)} ≃
        {g : Fin s → Fin d → Fin b // ε * (d : ℝ) * (s : ℝ) ≤ (colCount g : ℝ)} ×
        ({u : Fin n // u ∉ S} → Fin d → Fin b) :=
      { toFun := fun ⟨⟨g, q⟩, hg⟩ => (⟨g, hg⟩, q)
        invFun := fun ⟨⟨g, hg⟩, q⟩ => ⟨⟨g, q⟩, hg⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have hprod : Fintype.card {p : (Fin s → Fin d → Fin b) × ({u : Fin n // u ∉ S} → Fin d → Fin b) //
        ε * (d : ℝ) * (s : ℝ) ≤ (colCount p.1 : ℝ)} =
      Fintype.card ({u : Fin n // u ∉ S} → Fin d → Fin b) *
        Fintype.card {g : Fin s → Fin d → Fin b // ε * (d : ℝ) * (s : ℝ) ≤ (colCount g : ℝ)} := by
      rw [Fintype.card_congr eProd, Fintype.card_prod, mul_comm]
    rw [← hprod]
    refine Fintype.card_congr (Equiv.subtypeEquiv e ?_)
    intro f
    have hc := hcol_eq (e f)
    simp only [Equiv.symm_apply_apply] at hc
    have hcr : ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) + (colCount (e f).1 : ℝ) =
        (d : ℝ) * (s : ℝ) := by exact_mod_cast hc
    constructor <;> intro h <;> linarith
  rw [hcard_eq]
  have hcomp_card : (Fintype.card ({u : Fin n // u ∉ S} → Fin d → Fin b) : ℝ) =
      (b : ℝ) ^ ((n - s) * d) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hsub_card : Fintype.card {u : Fin n // u ∉ S} = n - s := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hs]
    rw [hsub_card, ← pow_mul]
    push_cast
    congr 1
    ring
  have hmarkov : ((Finset.univ.filter (fun g : Fin s → Fin d → Fin b =>
      ε * (d : ℝ) * (s : ℝ) ≤ (colCount g : ℝ))).card : ℝ) ≤
      Real.exp (-t * ε * (d : ℝ) * (s : ℝ)) *
        ∑ g : Fin s → Fin d → Fin b, Real.exp (t * (colCount g : ℝ)) := by
    rw [Finset.mul_sum, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum ?_
    intro g _
    by_cases hg : ε * (d : ℝ) * (s : ℝ) ≤ (colCount g : ℝ)
    · rw [if_pos hg]
      have hle : t * (ε * (d : ℝ) * (s : ℝ)) ≤ t * (colCount g : ℝ) :=
        mul_le_mul_of_nonneg_left hg ht
      calc
        (1 : ℝ) = Real.exp (-t * ε * (d : ℝ) * (s : ℝ)) * Real.exp (t * (ε * (d : ℝ) * (s : ℝ))) := by
          rw [← Real.exp_add]
          have : -t * ε * (d : ℝ) * (s : ℝ) + t * (ε * (d : ℝ) * (s : ℝ)) = 0 := by ring
          rw [this, Real.exp_zero]
        _ ≤ Real.exp (-t * ε * (d : ℝ) * (s : ℝ)) * Real.exp (t * (colCount g : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le
    · rw [if_neg hg]
      positivity
  have hmgf := mgf_colCount_le d b s t ht s le_rfl
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast hb_pos.ne'
  have hpow_fac : ((b : ℝ) + (s : ℝ) * (Real.exp t - 1)) ^ (d * s) =
      (b : ℝ) ^ (d * s) * (1 + (s : ℝ) / (b : ℝ) * (Real.exp t - 1)) ^ (d * s) := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hs_le_n : s ≤ n := by
    rw [← hs]
    exact Finset.card_le_univ S |>.trans_eq (by simp)
  have hb_split : (b : ℝ) ^ ((n - s) * d) * (b : ℝ) ^ (d * s) = (b : ℝ) ^ (n * d) := by
    rw [← pow_add]
    congr 1
    have : (n - s) * d + d * s = n * d := by
      calc (n - s) * d + d * s = (n - s + s) * d := by ring
      _ = n * d := by rw [Nat.sub_add_cancel hs_le_n]
    exact this
  push_cast
  rw [hcomp_card]
  calc
    (b : ℝ) ^ ((n - s) * d) *
        ((Finset.univ.filter (fun g : Fin s → Fin d → Fin b =>
          ε * (d : ℝ) * (s : ℝ) ≤ (colCount g : ℝ))).card : ℝ)
      ≤ (b : ℝ) ^ ((n - s) * d) *
          (Real.exp (-t * ε * (d : ℝ) * (s : ℝ)) *
            ∑ g : Fin s → Fin d → Fin b, Real.exp (t * (colCount g : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hmarkov (by positivity)
    _ ≤ (b : ℝ) ^ ((n - s) * d) *
          (Real.exp (-t * ε * (d : ℝ) * (s : ℝ)) *
            ((b : ℝ) + (s : ℝ) * (Real.exp t - 1)) ^ (d * s)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = (b : ℝ) ^ ((n - s) * d) * (b : ℝ) ^ (d * s) *
          Real.exp (-t * ε * (d : ℝ) * (s : ℝ)) *
            (1 + (s : ℝ) / (b : ℝ) * (Real.exp t - 1)) ^ (d * s) := by
        rw [hpow_fac]; ring
    _ = (b : ℝ) ^ (n * d) * Real.exp (-t * ε * (d : ℝ) * (s : ℝ)) *
          (1 + (s : ℝ) / (b : ℝ) * (Real.exp t - 1)) ^ (d * s) := by
        rw [hb_split]

lemma choose_le_exp_bound (n s : ℕ) (hs : 1 ≤ s) :
    (n.choose s : ℝ) ≤ Real.exp ((s : ℝ) * (1 + Real.log ((n : ℝ) / s))) := by
  by_cases hsn : s ≤ n
  · have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (hs.trans hsn)
    have hs_pos : 0 < (s : ℝ) := by exact_mod_cast hs
    have hdesc : (n.choose s : ℝ) * (s.factorial : ℝ) ≤ (n : ℝ) ^ s := by
      have hdescNat : n.choose s * s.factorial ≤ n ^ s := by
        rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n s
      exact_mod_cast hdescNat
    have hpow_fac : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ Real.exp s := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ s by positivity) (s + 1)
      have hmem : s ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_self s)
      have hsingle : (s : ℝ) ^ s / (s.factorial : ℝ) ≤
          ∑ k ∈ Finset.range (s + 1), (s : ℝ) ^ k / (k.factorial : ℝ) :=
        Finset.single_le_sum (f := fun k => (s : ℝ) ^ k / (k.factorial : ℝ))
          (fun k _ => by positivity) hmem
      exact hsingle.trans hsum
    have hfac_pos : 0 < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
    have hch : (n.choose s : ℝ) ≤ ((n : ℝ) / s) ^ s * Real.exp s := by
      calc
        (n.choose s : ℝ) ≤ (n : ℝ) ^ s / (s.factorial : ℝ) := (le_div_iff₀ hfac_pos).mpr hdesc
        _ = ((n : ℝ) / s) ^ s * ((s : ℝ) ^ s / (s.factorial : ℝ)) := by
          rw [div_pow]
          field_simp
        _ ≤ ((n : ℝ) / s) ^ s * Real.exp s := by
          exact mul_le_mul_of_nonneg_left hpow_fac (by positivity)
    have hpow_exp : ((n : ℝ) / s) ^ s = Real.exp ((s : ℝ) * Real.log ((n : ℝ) / s)) := by
      rw [Real.exp_nat_mul, Real.exp_log (div_pos hn_pos hs_pos)]
    rw [hpow_exp, ← Real.exp_add] at hch
    have h_eq : (s : ℝ) * Real.log ((n : ℝ) / s) + s = (s : ℝ) * (1 + Real.log ((n : ℝ) / s)) := by ring
    rwa [h_eq] at hch
  · have h0 : n.choose s = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hsn)
    rw [h0]
    simp only [Nat.cast_zero]
    exact (Real.exp_pos _).le

lemma card_filter_exists_le {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (T : Finset β) (P : α → β → Prop) [∀ a b, Decidable (P a b)]
    [DecidablePred (fun a : α => ∃ b ∈ T, P a b)] :
    (Finset.univ.filter (fun a => ∃ b ∈ T, P a b)).card ≤
      ∑ b ∈ T, (Finset.univ.filter (fun a => P a b)).card := by
  calc
    (Finset.univ.filter (fun a => ∃ b ∈ T, P a b)).card
      ≤ (T.biUnion (fun b => Finset.univ.filter (fun a => P a b))).card := by
        refine Finset.card_le_card ?_
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at ha ⊢
        exact ha
    _ ≤ ∑ b ∈ T, (Finset.univ.filter (fun a => P a b)).card := Finset.card_biUnion_le

lemma geom_half_sum_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ s ∈ Finset.Icc 2 k, (1 / 2 : ℝ) ^ s ≤ 1 / 2 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 0
    · subst hk1; norm_num
    · have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk1
      have ih' := ih hk_ge1
      have hsplit : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext s
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc 2 k := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
      linarith

lemma geom_half_sum_lt_one (k : ℕ) (hk : 1 ≤ k) :
    ∑ s ∈ Finset.Icc 2 k, (1 / 2 : ℝ) ^ s < 1 := by
  have h1 := geom_half_sum_le k hk
  have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  linarith

lemma two_lt_log_twenty : (2 : ℝ) < Real.log 20 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc
    Real.exp 2 = Real.exp (1 + 1) := by norm_num
    _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
    _ < 3 * 3 := mul_lt_mul hexp1 hexp1.le (Real.exp_pos 1) (by norm_num)
    _ < 20 := by norm_num

lemma exp_neg_mul_log_two (s : ℕ) :
    Real.exp (-((s : ℝ) * Real.log 2)) = (1 / 2 : ℝ) ^ s := by
  have hlog : -((s : ℝ) * Real.log 2) = (s : ℝ) * Real.log (1 / 2) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  rw [hlog, Real.exp_nat_mul, Real.exp_log (by norm_num)]

lemma s_bad_sum_le (n k d b s : ℕ) (ε : ℝ)
    (hε0 : 0 < ε) (hk_pos : 1 ≤ k) (hlog_pos : (0.69 : ℝ) < Real.log ((n : ℝ) / k))
    (hd_lower : 10 * Real.log ((n : ℝ) / k) / ε ≤ (d : ℝ))
    (hb_lower : 20 * (k : ℝ) / ε ≤ (b : ℝ)) (hb_pos : 1 ≤ b)
    (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
      ((Finset.univ.filter (fun f : Fin n → Fin d → Fin b =>
        ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤
          (1 - ε) * (d : ℝ) * (s : ℝ))).card : ℝ) ≤
      (b : ℝ) ^ (n * d) * (1 / 2 : ℝ) ^ s := by
  classical
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
  have hks : (1 : ℝ) ≤ (k : ℝ) / s := by
    rw [le_div_iff₀ hs_pos, one_mul]
    exact_mod_cast hsk
  have hbe_ge : (20 : ℝ) * ((k : ℝ) / s) ≤ (b : ℝ) * ε / s := by
    rw [le_div_iff₀ hs_pos]
    have : 20 * (k : ℝ) ≤ (b : ℝ) * ε := (div_le_iff₀ hε0).mp hb_lower
    linarith [show (20 : ℝ) * ((k : ℝ) / s) * s = 20 * k by field_simp]
  let t : ℝ := Real.log ((b : ℝ) * ε / s)
  have hexpt : Real.exp t = (b : ℝ) * ε / s := Real.exp_log (by positivity)
  have hlog20 := two_lt_log_twenty
  have ht_ge : (2 : ℝ) + Real.log ((k : ℝ) / s) < t := by
    have h1 : Real.log 20 + Real.log ((k : ℝ) / s) = Real.log (20 * ((k : ℝ) / s)) :=
      (Real.log_mul (by norm_num) (by positivity)).symm
    have h2 : Real.log (20 * ((k : ℝ) / s)) ≤ t :=
      Real.log_le_log (by positivity) hbe_ge
    linarith
  have ht_nonneg : 0 ≤ t := by
    have : 0 ≤ Real.log ((k : ℝ) / s) := Real.log_nonneg hks
    linarith
  have hsubset_le : ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
      ((Finset.univ.filter (fun f : Fin n → Fin d → Fin b =>
        ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤
          (1 - ε) * (d : ℝ) * (s : ℝ))).card : ℝ) ≤
      (b : ℝ) ^ (n * d) * Real.exp (-t * ε * (d : ℝ) * (s : ℝ) +
        (d : ℝ) * (s : ℝ) * ((s : ℝ) / (b : ℝ) * (Real.exp t - 1))) := by
    intro S hS
    have hS_card : S.card = s := (Finset.mem_powersetCard.mp hS).2
    have hb0 := bad_count_subset_le (d := d) S hS_card hs1 hb_pos ε hε0 t ht_nonneg
    have h_exp : (1 + (s : ℝ) / (b : ℝ) * (Real.exp t - 1)) ^ (d * s) ≤
        Real.exp ((d : ℝ) * (s : ℝ) * ((s : ℝ) / (b : ℝ) * (Real.exp t - 1))) := by
      have h1 : 1 + (s : ℝ) / (b : ℝ) * (Real.exp t - 1) ≤
          Real.exp ((s : ℝ) / (b : ℝ) * (Real.exp t - 1)) := by
        linarith [Real.add_one_le_exp ((s : ℝ) / (b : ℝ) * (Real.exp t - 1))]
      have hexp_ge : 1 ≤ Real.exp t := Real.one_le_exp ht_nonneg
      have hbase_nonneg : 0 ≤ 1 + (s : ℝ) / (b : ℝ) * (Real.exp t - 1) := by
        have hmul : 0 ≤ (s : ℝ) / (b : ℝ) * (Real.exp t - 1) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hexp_ge)
        linarith
      have hpow := pow_le_pow_left₀ hbase_nonneg h1 (d * s)
      calc
        (1 + (s : ℝ) / (b : ℝ) * (Real.exp t - 1)) ^ (d * s)
          ≤ Real.exp (((d * s : ℕ) : ℝ) * ((s : ℝ) / (b : ℝ) * (Real.exp t - 1))) := by
            rwa [← Real.exp_nat_mul] at hpow
        _ = Real.exp ((d : ℝ) * (s : ℝ) * ((s : ℝ) / (b : ℝ) * (Real.exp t - 1))) := by
            push_cast; rfl
    calc
      ((Finset.univ.filter _).card : ℝ)
        ≤ (b : ℝ) ^ (n * d) * Real.exp (-t * ε * (d : ℝ) * (s : ℝ)) *
            (1 + (s : ℝ) / (b : ℝ) * (Real.exp t - 1)) ^ (d * s) := hb0
      _ ≤ (b : ℝ) ^ (n * d) * Real.exp (-t * ε * (d : ℝ) * (s : ℝ)) *
            Real.exp ((d : ℝ) * (s : ℝ) * ((s : ℝ) / (b : ℝ) * (Real.exp t - 1))) := by
          refine mul_le_mul_of_nonneg_left h_exp (by positivity)
      _ = (b : ℝ) ^ (n * d) * Real.exp (-t * ε * (d : ℝ) * (s : ℝ) +
            (d : ℝ) * (s : ℝ) * ((s : ℝ) / (b : ℝ) * (Real.exp t - 1))) := by
          rw [mul_assoc, ← Real.exp_add]
  have hcomb_exp :
      (s : ℝ) * (1 + Real.log ((n : ℝ) / s)) +
        (-t * ε * (d : ℝ) * (s : ℝ) + (d : ℝ) * (s : ℝ) * ((s : ℝ) / (b : ℝ) * (Real.exp t - 1))) ≤
      -((s : ℝ) * Real.log 2) := by
    have hstep1 : (s : ℝ) / (b : ℝ) * (Real.exp t - 1) ≤ ε := by
      rw [hexpt]
      have hsb : (s : ℝ) / (b : ℝ) * ((b : ℝ) * ε / s - 1) = ε - (s : ℝ) / (b : ℝ) := by
        have hb_ne : (b : ℝ) ≠ 0 := by positivity
        have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
        field_simp
      rw [hsb]
      have : 0 ≤ (s : ℝ) / (b : ℝ) := by positivity
      linarith
    have hstep2 : -t * ε * (d : ℝ) * (s : ℝ) + (d : ℝ) * (s : ℝ) * ((s : ℝ) / (b : ℝ) * (Real.exp t - 1)) ≤
        -(d : ℝ) * (s : ℝ) * ε * (1 + Real.log ((k : ℝ) / s)) := by
      have hds_nonneg : 0 ≤ (d : ℝ) * (s : ℝ) := by positivity
      have hterm1 : (d : ℝ) * (s : ℝ) * ((s : ℝ) / (b : ℝ) * (Real.exp t - 1)) ≤ (d : ℝ) * (s : ℝ) * ε :=
        mul_le_mul_of_nonneg_left hstep1 hds_nonneg
      have hterm2 : -t * ε ≤ -ε * (2 + Real.log ((k : ℝ) / s)) := by
        nlinarith [ht_ge]
      have hterm2' : -t * ε * (d : ℝ) * (s : ℝ) ≤ (d : ℝ) * (s : ℝ) * (-ε * (2 + Real.log ((k : ℝ) / s))) := by
        have := mul_le_mul_of_nonneg_left hterm2 hds_nonneg
        linarith
      linarith
    have hde : 10 * Real.log ((n : ℝ) / k) ≤ (d : ℝ) * ε := (div_le_iff₀ hε0).mp hd_lower
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_div, Real.log_zero] at hlog_pos
      linarith
    have hnk_pos : 0 < (n : ℝ) / k :=
      div_pos (lt_of_le_of_ne (Nat.cast_nonneg n) hn_ne.symm) (by exact_mod_cast hk_pos)
    have hlog_nks : Real.log ((n : ℝ) / s) = Real.log ((n : ℝ) / k) + Real.log ((k : ℝ) / s) := by
      rw [← Real.log_mul hnk_pos.ne' (by positivity)]
      congr 1
      field_simp
    have hlog2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlog_ks_nonneg : 0 ≤ Real.log ((k : ℝ) / s) := Real.log_nonneg hks
    have hineq : 1 + Real.log ((n : ℝ) / s) + Real.log 2 ≤
        (d : ℝ) * ε * (1 + Real.log ((k : ℝ) / s)) := by
      have h_de_mul : 10 * Real.log ((n : ℝ) / k) * (1 + Real.log ((k : ℝ) / s)) ≤
          (d : ℝ) * ε * (1 + Real.log ((k : ℝ) / s)) :=
        mul_le_mul_of_nonneg_right hde (by linarith)
      have h10 : 1 + Real.log ((n : ℝ) / k) + Real.log ((k : ℝ) / s) + Real.log 2 ≤
          10 * Real.log ((n : ℝ) / k) * (1 + Real.log ((k : ℝ) / s)) := by
        nlinarith
      linarith
    nlinarith
  calc
    ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
        ((Finset.univ.filter (fun f : Fin n → Fin d → Fin b =>
          ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤
            (1 - ε) * (d : ℝ) * (s : ℝ))).card : ℝ)
      ≤ ∑ _S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
          (b : ℝ) ^ (n * d) * Real.exp (-t * ε * (d : ℝ) * (s : ℝ) +
            (d : ℝ) * (s : ℝ) * ((s : ℝ) / (b : ℝ) * (Real.exp t - 1))) :=
        Finset.sum_le_sum (fun S hS => hsubset_le S hS)
    _ = (n.choose s : ℝ) * ((b : ℝ) ^ (n * d) * Real.exp (-t * ε * (d : ℝ) * (s : ℝ) +
          (d : ℝ) * (s : ℝ) * ((s : ℝ) / (b : ℝ) * (Real.exp t - 1)))) := by
        simp [Finset.card_powersetCard]
    _ ≤ Real.exp ((s : ℝ) * (1 + Real.log ((n : ℝ) / s))) *
          ((b : ℝ) ^ (n * d) * Real.exp (-t * ε * (d : ℝ) * (s : ℝ) +
            (d : ℝ) * (s : ℝ) * ((s : ℝ) / (b : ℝ) * (Real.exp t - 1)))) := by
        refine mul_le_mul_of_nonneg_right (choose_le_exp_bound n s hs1) (by positivity)
    _ = (b : ℝ) ^ (n * d) * Real.exp ((s : ℝ) * (1 + Real.log ((n : ℝ) / s)) +
          (-t * ε * (d : ℝ) * (s : ℝ) +
            (d : ℝ) * (s : ℝ) * ((s : ℝ) / (b : ℝ) * (Real.exp t - 1)))) := by
        rw [mul_left_comm, ← Real.exp_add]
    _ ≤ (b : ℝ) ^ (n * d) * Real.exp (-((s : ℝ) * Real.log 2)) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcomb_exp) (by positivity)
    _ = (b : ℝ) ^ (n * d) * (1 / 2 : ℝ) ^ s := by
        rw [exp_neg_mul_log_two s]

lemma exists_expander_f (n k d b : ℕ) (ε : ℝ)
    (hε0 : 0 < ε) (hk_pos : 1 ≤ k) (hlog_pos : (0.69 : ℝ) < Real.log ((n : ℝ) / k))
    (hd_lower : 10 * Real.log ((n : ℝ) / k) / ε ≤ (d : ℝ)) (hd_pos : 1 ≤ d)
    (hb_lower : 20 * (k : ℝ) / ε ≤ (b : ℝ)) (hb_pos : 1 ≤ b) :
    ∃ f : Fin n → Fin d → Fin b, IsExpander (mkAdj f) d k ε := by
  classical
  let badSets : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card ∧ S.card ≤ k)
  have hbad_sum :
      ((Finset.univ.filter (fun f : Fin n → Fin d → Fin b =>
          ∃ S ∈ badSets, ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤
            (1 - ε) * (d : ℝ) * (S.card : ℝ))).card : ℝ) < (b : ℝ) ^ (n * d) := by
    have hfilter_le :
        (Finset.univ.filter (fun f : Fin n → Fin d → Fin b =>
            ∃ S ∈ badSets, ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤
              (1 - ε) * (d : ℝ) * (S.card : ℝ))).card ≤
          ∑ S ∈ badSets, (Finset.univ.filter (fun f : Fin n → Fin d → Fin b =>
            ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤
              (1 - ε) * (d : ℝ) * (S.card : ℝ))).card :=
      card_filter_exists_le badSets (fun f S =>
        ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤ (1 - ε) * (d : ℝ) * (S.card : ℝ))
    have hgroup_s :
        ∑ S ∈ badSets, ((Finset.univ.filter (fun f : Fin n → Fin d → Fin b =>
            ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤
              (1 - ε) * (d : ℝ) * (S.card : ℝ))).card : ℝ) =
          ∑ s ∈ Finset.Icc 2 k, ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
            ((Finset.univ.filter (fun f : Fin n → Fin d → Fin b =>
              ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤
                (1 - ε) * (d : ℝ) * (s : ℝ))).card : ℝ) := by
      have hbad_eq : badSets = (Finset.Icc 2 k).biUnion (fun s => Finset.powersetCard s Finset.univ) := by
        ext S
        simp [badSets, Finset.mem_Icc, Finset.mem_powersetCard]
      rw [hbad_eq, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl ?_
        intro s _
        refine Finset.sum_congr rfl ?_
        intro S hS
        rw [(Finset.mem_powersetCard.mp hS).2]
      · intro s₁ _ s₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro S hS₁ hS₂
        exact hne ((Finset.mem_powersetCard.mp hS₁).2.symm.trans (Finset.mem_powersetCard.mp hS₂).2)
    have hterm_s : ∀ s ∈ Finset.Icc 2 k,
        ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
          ((Finset.univ.filter (fun f : Fin n → Fin d → Fin b =>
            ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤
              (1 - ε) * (d : ℝ) * (s : ℝ))).card : ℝ) ≤
          (b : ℝ) ^ (n * d) * (1 / 2 : ℝ) ^ s := by
      intro s hs_mem
      have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs_mem).1
      have hsk : s ≤ k := (Finset.mem_Icc.mp hs_mem).2
      exact s_bad_sum_le n k d b s ε hε0 hk_pos hlog_pos hd_lower hb_lower hb_pos (by omega) hsk
    have hgeom : ∑ s ∈ Finset.Icc 2 k, (1 / 2 : ℝ) ^ s < 1 :=
      geom_half_sum_lt_one k hk_pos
    calc
      ((Finset.univ.filter (fun f : Fin n → Fin d → Fin b =>
          ∃ S ∈ badSets, ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤
            (1 - ε) * (d : ℝ) * (S.card : ℝ))).card : ℝ)
        ≤ ∑ S ∈ badSets, ((Finset.univ.filter (fun f : Fin n → Fin d → Fin b =>
            ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤
              (1 - ε) * (d : ℝ) * (S.card : ℝ))).card : ℝ) := by
          exact_mod_cast hfilter_le
      _ = ∑ s ∈ Finset.Icc 2 k, ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
            ((Finset.univ.filter (fun f : Fin n → Fin d → Fin b =>
              ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤
                (1 - ε) * (d : ℝ) * (s : ℝ))).card : ℝ) := hgroup_s
      _ ≤ ∑ s ∈ Finset.Icc 2 k, (b : ℝ) ^ (n * d) * (1 / 2 : ℝ) ^ s :=
          Finset.sum_le_sum hterm_s
      _ = (b : ℝ) ^ (n * d) * ∑ s ∈ Finset.Icc 2 k, (1 / 2 : ℝ) ^ s := by
          rw [← Finset.mul_sum]
      _ < (b : ℝ) ^ (n * d) * 1 := by
          exact mul_lt_mul_of_pos_left hgeom (by positivity)
      _ = (b : ℝ) ^ (n * d) := mul_one _
  have hcard_univ : (Fintype.card (Fin n → Fin d → Fin b) : ℝ) = (b : ℝ) ^ (n * d) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    push_cast
    rw [mul_comm]
  have hlt_nat :
      (Finset.univ.filter (fun f : Fin n → Fin d → Fin b =>
        ∃ S ∈ badSets, ((neighbors (mkAdj f) (S : Set (Fin n))).ncard : ℝ) ≤
          (1 - ε) * (d : ℝ) * (S.card : ℝ))).card <
        (Finset.univ : Finset (Fin n → Fin d → Fin b)).card := by
    rw [Finset.card_univ]
    exact_mod_cast (hbad_sum.trans_eq hcard_univ.symm)
  obtain ⟨f, _, hf_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
  refine ⟨f, ?_⟩
  intro S hS_ne hS_le
  set Sf : Finset (Fin n) := S.toFinite.toFinset
  have hSf_coe : (Sf : Set (Fin n)) = S := Set.Finite.coe_toFinset _
  have hSf_card : Sf.card = S.ncard := by
    rw [← Set.ncard_coe_finset Sf, hSf_coe]
  rw [← hSf_coe, Set.ncard_coe_finset]
  by_cases h1 : Sf.card = 1
  · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
    rw [hu_eq]
    have hreg := mkAdj_leftDRegular f u
    have hnbr : neighbors (mkAdj f) (({u} : Finset (Fin n)) : Set (Fin n)) =
        {v : Fin (d * b) | mkAdj f u v} := by
      ext v
      simp [neighbors]
    rw [hnbr, hreg]
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    have hd_pos_real : (0 : ℝ) < d := by exact_mod_cast hd_pos
    nlinarith
  · have hSf_pos : 0 < Sf.card :=
      Finset.card_pos.mpr ⟨_, (Set.Finite.mem_toFinset _).mpr hS_ne.some_mem⟩
    have h2 : 2 ≤ Sf.card := by omega
    have hSk : Sf.card ≤ k := by rw [hSf_card]; exact hS_le
    refine lt_of_not_ge (fun hle => hf_not ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, Sf, Finset.mem_filter.mpr ⟨Finset.mem_univ Sf, h2, hSk⟩, hle⟩

end OMA.P_mo_169123

open OMA.S_mo_169123 OMA.P_mo_169123
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_169123.main := by
  classical
  refine ⟨12, 252, by norm_num, by norm_num, ?_⟩
  intro n k ε hk2 h2kn hε0 hε1
  have hk_pos : 1 ≤ k := by omega
  have hn_pos : 2 ≤ n := by omega
  have hnk_ge2 : (2 : ℝ) ≤ (n : ℝ) / k := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast h2kn
  have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) / k) :=
    Real.log_le_log (by norm_num) hnk_ge2
  have hlog_pos : (0.69 : ℝ) < Real.log ((n : ℝ) / k) := by
    linarith [Real.log_two_gt_d9]
  obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, d = Nat.ceil (10 * Real.log ((n : ℝ) / k) / ε) := ⟨_, rfl⟩
  obtain ⟨b, hb_eq⟩ : ∃ b : ℕ, b = Nat.ceil (20 * (k : ℝ) / ε) := ⟨_, rfl⟩
  have hd_lower : 10 * Real.log ((n : ℝ) / k) / ε ≤ (d : ℝ) := by
    rw [hd_eq]; exact Nat.le_ceil _
  have hd_pos : 1 ≤ d := by
    have : (1 : ℝ) < 10 * Real.log ((n : ℝ) / k) / ε := by
      have h1 : (6.9 : ℝ) < 10 * Real.log ((n : ℝ) / k) := by linarith
      rw [lt_div_iff₀ hε0]
      linarith
    exact_mod_cast (by linarith : (0 : ℝ) < d)
  have hd_upper : (d : ℝ) ≤ 12 * Real.log ((n : ℝ) / k) / ε := by
    have hceil : (d : ℝ) < 10 * Real.log ((n : ℝ) / k) / ε + 1 := by
      rw [hd_eq]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : ε ≤ 2 * Real.log ((n : ℝ) / k) := by linarith
    have h1 : (1 : ℝ) ≤ 2 * Real.log ((n : ℝ) / k) / ε := (one_le_div hε0).mpr h2
    have hsplit : 12 * Real.log ((n : ℝ) / k) / ε =
        10 * Real.log ((n : ℝ) / k) / ε + 2 * Real.log ((n : ℝ) / k) / ε := by ring
    linarith
  have hb_lower : 20 * (k : ℝ) / ε ≤ (b : ℝ) := by
    rw [hb_eq]; exact Nat.le_ceil _
  have hb_pos : 1 ≤ b := by
    have : (1 : ℝ) < 20 * (k : ℝ) / ε := by
      rw [lt_div_iff₀ hε0]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      linarith
    exact_mod_cast (by linarith : (0 : ℝ) < b)
  have hb_upper : (b : ℝ) ≤ 21 * (k : ℝ) / ε := by
    have hceil : (b : ℝ) < 20 * (k : ℝ) / ε + 1 := by
      rw [hb_eq]; exact Nat.ceil_lt_add_one (by positivity)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    have h2 : ε ≤ (k : ℝ) := by linarith
    have h1 : (1 : ℝ) ≤ (k : ℝ) / ε := (one_le_div hε0).mpr h2
    have hsplit : 21 * (k : ℝ) / ε = 20 * (k : ℝ) / ε + (k : ℝ) / ε := by ring
    linarith
  have hm_upper : ((d * b : ℕ) : ℝ) ≤ 252 * (k : ℝ) * Real.log ((n : ℝ) / k) / ε ^ 2 := by
    push_cast
    calc
      (d : ℝ) * (b : ℝ) ≤ (12 * Real.log ((n : ℝ) / k) / ε) * (21 * (k : ℝ) / ε) :=
        mul_le_mul hd_upper hb_upper (by positivity) (by positivity)
      _ = 252 * (k : ℝ) * Real.log ((n : ℝ) / k) / ε ^ 2 := by ring
  have hm_lt : 252 * (k : ℝ) * Real.log ((n : ℝ) / k) / ε ^ 2 < n → d * b < n := by
    intro hlt
    exact_mod_cast hm_upper.trans_lt hlt
  obtain ⟨f, hf⟩ := exists_expander_f n k d b ε hε0 hk_pos hlog_pos hd_lower hd_pos hb_lower hb_pos
  exact ⟨d * b, d, mkAdj f, hd_upper, hm_upper, hm_lt, mkAdj_leftDRegular f, hf⟩
