import OMAStatements.S_mo_234065
import Mathlib.Tactic.Ring

/-!
# Proof of mo-234065: Reduced simplicial homology of iterated finite joins

We prove all four parts constructively using an explicit coordinate-wise chain homotopy on
`JoinChain X k`:
- For each coordinate `i : Fin (k + 1)`, we define the partial boundary `dOp i`, cone homotopy
  `sOp x₀ i`, and cycle projection `piOp x₀ i`, satisfying `dOp i ∘ sOp i + sOp i ∘ dOp i = id - piOp i`
  and standard (anti-)commutation relations across distinct coordinates.
- Telescoping gives `joinBoundary ∘ totalH + totalH ∘ joinBoundary = id - totalP`, where
  `totalP` vanishes on all chains of vertex-count `j ≤ k` (proving `H̃_d = 0` for `d < k`)
  and projects top-degree chains onto `TopCycles X k` (giving `H̃_k ≅ ℤ^{(|X| - 1)^(k + 1)}`).
-/

open OMA.S_mo_234065

namespace OMA.P_mo_234065

private lemma mul_sum_int {ι : Type*} (s : Finset ι) (a : ℤ) (f : ι → ℤ) :
    a * ∑ x ∈ s, f x = ∑ x ∈ s, a * f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih => rw [Finset.sum_insert hxs, mul_add, ih, Finset.sum_insert hxs]

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

private lemma signBefore_mul_self (σ : JoinCell X k) (i : Fin (k + 1)) :
    signBefore σ i * signBefore σ i = 1 := by
  dsimp [signBefore]
  rw [← pow_add, ← two_mul, pow_mul]
  simp

private lemma signBefore_update_same (σ : JoinCell X k) (i : Fin (k + 1)) (v : Option X) :
    signBefore (Function.update σ i v) i = signBefore σ i := by
  dsimp [signBefore]
  congr 2
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hr, hs⟩
    refine ⟨hr, ?_⟩
    rwa [Function.update_of_ne (ne_of_lt hr)] at hs
  · rintro ⟨hr, hs⟩
    refine ⟨hr, ?_⟩
    rwa [Function.update_of_ne (ne_of_lt hr)]

private lemma signBefore_update_gt (σ : JoinCell X k) {i j : Fin (k + 1)} (hij : i < j) (v : Option X) :
    signBefore (Function.update σ j v) i = signBefore σ i := by
  dsimp [signBefore]
  congr 2
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hr, hs⟩
    refine ⟨hr, ?_⟩
    rwa [Function.update_of_ne (ne_of_lt (lt_trans hr hij))] at hs
  · rintro ⟨hr, hs⟩
    refine ⟨hr, ?_⟩
    rwa [Function.update_of_ne (ne_of_lt (lt_trans hr hij))]

private lemma signBefore_update_lt_some (σ : JoinCell X k) {i j : Fin (k + 1)} (hij : i < j)
    (hnone : σ i = none) (x : X) :
    signBefore (Function.update σ i (some x)) j = -signBefore σ j := by
  dsimp [signBefore]
  have hset : Finset.univ.filter (fun r : Fin (k + 1) => r < j ∧ (Function.update σ i (some x) r).isSome) =
      insert i (Finset.univ.filter (fun r : Fin (k + 1) => r < j ∧ (σ r).isSome)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hri : r = i
    · subst hri
      simp [hij, hnone]
    · simp [hri, Function.update_of_ne hri]
  have hnotmem : i ∉ Finset.univ.filter (fun r : Fin (k + 1) => r < j ∧ (σ r).isSome) := by
    simp [hnone]
  rw [hset, Finset.card_insert_of_notMem hnotmem, pow_succ]
  ring

private lemma signBefore_update_lt_none (σ : JoinCell X k) {i j : Fin (k + 1)} (hij : i < j)
    {x : X} (hsome : σ i = some x) :
    signBefore (Function.update σ i none) j = -signBefore σ j := by
  have h1 := signBefore_update_lt_some (Function.update σ i none) hij (Function.update_self i none σ) x
  have hupd : Function.update (Function.update σ i none) i (some x) = σ := by
    ext r
    by_cases hri : r = i
    · subst hri; simp [hsome]
    · simp [Function.update_of_ne hri]
  rw [hupd] at h1
  omega

private lemma signBefore_update_some_of_some (σ : JoinCell X k) (i j : Fin (k + 1))
    {x y : X} (hsome : σ i = some x) :
    signBefore (Function.update σ i (some y)) j = signBefore σ j := by
  dsimp [signBefore]
  congr 2
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hri : r = i
  · subst hri; simp [hsome]
  · simp [Function.update_of_ne hri]

private lemma cellCard_update_none {σ : JoinCell X k} {i : Fin (k + 1)} {x : X} (h : σ i = some x) :
    cellCard (Function.update σ i none) + 1 = cellCard σ := by
  dsimp [cellCard]
  have hset : Finset.univ.filter (fun r : Fin (k + 1) => (σ r).isSome) =
      insert i (Finset.univ.filter (fun r : Fin (k + 1) => (Function.update σ i none r).isSome)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hri : r = i
    · subst hri; simp [h]
    · simp [hri, Function.update_of_ne hri]
  have hnotmem : i ∉ Finset.univ.filter (fun r : Fin (k + 1) => (Function.update σ i none r).isSome) := by
    simp
  rw [hset, Finset.card_insert_of_notMem hnotmem]

private lemma cellCard_update_some_of_some {σ : JoinCell X k} {i : Fin (k + 1)} {x y : X} (h : σ i = some x) :
    cellCard (Function.update σ i (some y)) = cellCard σ := by
  dsimp [cellCard]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hri : r = i
  · subst hri; simp [h]
  · simp [Function.update_of_ne hri]

private lemma cellCard_eq_of_all_isSome {σ : JoinCell X k} (h : ∀ i, (σ i).isSome) :
    cellCard σ = k + 1 := by
  dsimp [cellCard]
  have hset : Finset.univ.filter (fun i : Fin (k + 1) => (σ i).isSome) = Finset.univ := by
    ext i; simp [h i]
  rw [hset, Finset.card_univ, Fintype.card_fin]

private def dOp (i : Fin (k + 1)) (c : JoinChain X k) (τ : JoinCell X k) : ℤ :=
  if τ i = none then signBefore τ i * ∑ x : X, c (Function.update τ i (some x)) else 0

private def sOp (x₀ : X) (i : Fin (k + 1)) (c : JoinChain X k) (τ : JoinCell X k) : ℤ :=
  if τ i = some x₀ then signBefore τ i * c (Function.update τ i none) else 0

private def piOp (x₀ : X) (i : Fin (k + 1)) (c : JoinChain X k) (τ : JoinCell X k) : ℤ :=
  match τ i with
  | none => 0
  | some y =>
    if y = x₀ then
      -(∑ z : { x : X // x ≠ x₀ }, c (Function.update τ i (some z.1)))
    else c τ

private lemma joinBoundary_eq_sum_dOp (c : JoinChain X k) (τ : JoinCell X k) :
    joinBoundary c τ = ∑ i : Fin (k + 1), dOp i c τ := rfl

private lemma dOp_add (i : Fin (k + 1)) (c₁ c₂ : JoinChain X k) (τ : JoinCell X k) :
    dOp i (fun σ => c₁ σ + c₂ σ) τ = dOp i c₁ τ + dOp i c₂ τ := by
  dsimp [dOp]
  by_cases hi : τ i = none
  · simp [hi, Finset.sum_add_distrib, mul_add]
  · simp [hi]

private lemma dOp_sub (i : Fin (k + 1)) (c₁ c₂ : JoinChain X k) (τ : JoinCell X k) :
    dOp i (fun σ => c₁ σ - c₂ σ) τ = dOp i c₁ τ - dOp i c₂ τ := by
  dsimp [dOp]
  by_cases hi : τ i = none
  · simp [hi, Finset.sum_sub_distrib, mul_sub]
  · simp [hi]

private lemma dOp_sum {ι : Type*} (s : Finset ι) (i : Fin (k + 1)) (f : ι → JoinChain X k) (τ : JoinCell X k) :
    dOp i (fun σ => ∑ r ∈ s, f r σ) τ = ∑ r ∈ s, dOp i (f r) τ := by
  dsimp [dOp]
  by_cases hi : τ i = none
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_comm, mul_sum_int]
  · simp [hi]

private lemma sOp_add (x₀ : X) (i : Fin (k + 1)) (c₁ c₂ : JoinChain X k) (τ : JoinCell X k) :
    sOp x₀ i (fun σ => c₁ σ + c₂ σ) τ = sOp x₀ i c₁ τ + sOp x₀ i c₂ τ := by
  dsimp [sOp]
  by_cases hi : τ i = some x₀
  · simp [hi, mul_add]
  · simp [hi]

private lemma sOp_sum {ι : Type*} (s : Finset ι) (x₀ : X) (i : Fin (k + 1)) (f : ι → JoinChain X k) (τ : JoinCell X k) :
    sOp x₀ i (fun σ => ∑ r ∈ s, f r σ) τ = ∑ r ∈ s, sOp x₀ i (f r) τ := by
  dsimp [sOp]
  by_cases hi : τ i = some x₀
  · simp only [hi, ↓reduceIte, mul_sum_int]
  · simp [hi]

private lemma piOp_add (x₀ : X) (i : Fin (k + 1)) (c₁ c₂ : JoinChain X k) (τ : JoinCell X k) :
    piOp x₀ i (fun σ => c₁ σ + c₂ σ) τ = piOp x₀ i c₁ τ + piOp x₀ i c₂ τ := by
  dsimp [piOp]
  cases τ i with
  | none => simp
  | some y =>
    by_cases hy : y = x₀
    · simp only [hy, ↓reduceIte, Finset.sum_add_distrib]; ring
    · simp [hy]

private lemma piOp_sub (x₀ : X) (i : Fin (k + 1)) (c₁ c₂ : JoinChain X k) (τ : JoinCell X k) :
    piOp x₀ i (fun σ => c₁ σ - c₂ σ) τ = piOp x₀ i c₁ τ - piOp x₀ i c₂ τ := by
  dsimp [piOp]
  cases τ i with
  | none => simp
  | some y =>
    by_cases hy : y = x₀
    · simp only [hy, ↓reduceIte, Finset.sum_sub_distrib]; ring
    · simp [hy]

private lemma piOp_zero (x₀ : X) (i : Fin (k + 1)) (τ : JoinCell X k) :
    piOp x₀ i (fun _ => 0) τ = 0 := by
  dsimp [piOp]
  cases τ i with
  | none => rfl
  | some y =>
    by_cases hy : y = x₀ <;> simp [hy]

private lemma piOp_sum {ι : Type*} (s : Finset ι) (x₀ : X) (i : Fin (k + 1)) (f : ι → JoinChain X k) (τ : JoinCell X k) :
    piOp x₀ i (fun σ => ∑ r ∈ s, f r σ) τ = ∑ r ∈ s, piOp x₀ i (f r) τ := by
  dsimp [piOp]
  cases τ i with
  | none => simp
  | some y =>
    by_cases hy : y = x₀
    · simp only [hy, ↓reduceIte, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
    · simp [hy]

private lemma dOp_dOp_self (i : Fin (k + 1)) (c : JoinChain X k) (τ : JoinCell X k) :
    dOp i (dOp i c) τ = 0 := by
  dsimp [dOp]
  by_cases hi : τ i = none
  · simp [hi]
  · simp [hi]

private lemma dOp_dOp_lt {i j : Fin (k + 1)} (hij : i < j) (c : JoinChain X k) (τ : JoinCell X k) :
    dOp i (dOp j c) τ + dOp j (dOp i c) τ = 0 := by
  have hne : i ≠ j := ne_of_lt hij
  dsimp [dOp]
  by_cases hi : τ i = none
  · by_cases hj : τ j = none
    · simp only [hi, hj, ↓reduceIte, Function.update_of_ne hne, Function.update_of_ne hne.symm]
      have h1 : ∑ x : X, signBefore (Function.update τ i (some x)) j *
          ∑ y : X, c (Function.update (Function.update τ i (some x)) j (some y)) =
          -(signBefore τ j * ∑ x : X, ∑ y : X, c (Function.update (Function.update τ i (some x)) j (some y))) := by
        have hterm : ∀ x : X, signBefore (Function.update τ i (some x)) j *
            ∑ y : X, c (Function.update (Function.update τ i (some x)) j (some y)) =
            -(signBefore τ j * ∑ y : X, c (Function.update (Function.update τ i (some x)) j (some y))) := by
          intro x
          rw [signBefore_update_lt_some τ hij hi x]
          ring
        rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_neg_distrib, ← mul_sum_int]
      have h2 : ∑ y : X, signBefore (Function.update τ j (some y)) i *
          ∑ x : X, c (Function.update (Function.update τ j (some y)) i (some x)) =
          signBefore τ i * ∑ x : X, ∑ y : X, c (Function.update (Function.update τ i (some x)) j (some y)) := by
        have hterm : ∀ y : X, signBefore (Function.update τ j (some y)) i *
            ∑ x : X, c (Function.update (Function.update τ j (some y)) i (some x)) =
            signBefore τ i * ∑ x : X, c (Function.update (Function.update τ i (some x)) j (some y)) := by
          intro y
          rw [signBefore_update_gt τ hij (some y)]
          congr 1
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Function.update_comm hne.symm]
        rw [Finset.sum_congr rfl (fun y _ => hterm y), ← mul_sum_int, Finset.sum_comm]
      rw [h1, h2]
      ring
    · simp [hi, hj, Function.update_of_ne hne.symm]
  · simp [hi, Function.update_of_ne hne]

private lemma dOp_dOp_anticomm (i j : Fin (k + 1)) (c : JoinChain X k) (τ : JoinCell X k) :
    dOp i (dOp j c) τ + dOp j (dOp i c) τ = 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact dOp_dOp_lt hij c τ
  · rw [dOp_dOp_self, add_zero]
  · rw [add_comm]
    exact dOp_dOp_lt hji c τ

private lemma joinBoundary_joinBoundary (c : JoinChain X k) :
    joinBoundary (joinBoundary c) = 0 := by
  funext τ
  have h1 : joinBoundary (joinBoundary c) τ = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), dOp i (dOp j c) τ := by
    rw [joinBoundary_eq_sum_dOp]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact dOp_sum Finset.univ i (fun j => dOp j c) τ
  have h2 : 2 * (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), dOp i (dOp j c) τ) = 0 := by
    have hswap : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), dOp i (dOp j c) τ) =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), dOp j (dOp i c) τ := by
      rw [Finset.sum_comm]
    calc
      2 * (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), dOp i (dOp j c) τ)
          = (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), dOp i (dOp j c) τ) +
            (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), dOp j (dOp i c) τ) := by
              rw [← hswap]; ring
      _ = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (dOp i (dOp j c) τ + dOp j (dOp i c) τ) := by
            simp only [Finset.sum_add_distrib]
      _ = 0 := by
            simp [dOp_dOp_anticomm]
  rw [h1]
  have : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), dOp i (dOp j c) τ) = 0 := by omega
  exact this

private lemma dOp_sOp_same (x₀ : X) (i : Fin (k + 1)) (c : JoinChain X k) (τ : JoinCell X k) :
    dOp i (sOp x₀ i c) τ + sOp x₀ i (dOp i c) τ = c τ - piOp x₀ i c τ := by
  cases hτ : τ i with
  | none =>
    have hs : sOp x₀ i (dOp i c) τ = 0 := by simp [sOp, hτ]
    have hp : piOp x₀ i c τ = 0 := by simp [piOp, hτ]
    rw [hs, hp, add_zero, sub_zero]
    dsimp [dOp]
    rw [if_pos hτ]
    have hsum : ∑ x : X, sOp x₀ i c (Function.update τ i (some x)) = signBefore τ i * c τ := by
      have hterm : ∀ x : X, sOp x₀ i c (Function.update τ i (some x)) =
          if x = x₀ then signBefore τ i * c τ else 0 := by
        intro x
        dsimp [sOp]
        rw [Function.update_self]
        by_cases hx : x = x₀
        · subst hx
          simp only [↓reduceIte, signBefore_update_same]
          have hupd : Function.update (Function.update τ i (some x)) i none = τ := by
            ext r
            by_cases hri : r = i
            · subst hri; simp [hτ]
            · simp [Function.update_of_ne hri]
          rw [hupd]
        · simp [hx]
      rw [Finset.sum_congr rfl (fun x _ => hterm x)]
      simp
    rw [hsum, ← mul_assoc, signBefore_mul_self, one_mul]
  | some y =>
    have hd : dOp i (sOp x₀ i c) τ = 0 := by simp [dOp, hτ]
    rw [hd, zero_add]
    by_cases hy : y = x₀
    · subst hy
      dsimp [sOp, dOp, piOp]
      rw [hτ]
      simp only [↓reduceIte, Function.update_self, signBefore_update_same, ← mul_assoc, signBefore_mul_self, one_mul]
      have hsplit : ∑ x : X, c (Function.update (Function.update τ i none) i (some x)) =
          c τ + ∑ z : { x : X // x ≠ y }, c (Function.update τ i (some z.1)) := by
        have hupd : ∀ x : X, Function.update (Function.update τ i none) i (some x) =
            Function.update τ i (some x) := fun x => Function.update_idem _ _ _
        simp only [hupd]
        have hself : Function.update τ i (some y) = τ := by
          ext r
          by_cases hri : r = i
          · subst hri; simp [hτ]
          · simp [Function.update_of_ne hri]
        rw [← Finset.add_sum_erase Finset.univ (fun x : X => c (Function.update τ i (some x))) (Finset.mem_univ y)]
        rw [hself]
        congr 1
        refine Finset.sum_bij (fun x hx => (⟨x, (Finset.mem_erase.mp hx).1⟩ : { x : X // x ≠ y }))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun z _ => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hsplit]
      ring
    · simp [sOp, piOp, hτ, hy]

private lemma dOp_sOp_ne (x₀ : X) {i j : Fin (k + 1)} (hne : i ≠ j) (c : JoinChain X k) (τ : JoinCell X k) :
    dOp i (sOp x₀ j c) τ + sOp x₀ j (dOp i c) τ = 0 := by
  dsimp [dOp, sOp]
  by_cases hi : τ i = none
  · by_cases hj : τ j = some x₀
    · simp only [hi, hj, ↓reduceIte, Function.update_of_ne hne, Function.update_of_ne hne.symm]
      have hcomm : ∀ x : X, Function.update (Function.update τ i (some x)) j none =
          Function.update (Function.update τ j none) i (some x) :=
        fun x => Function.update_comm hne _ _ τ
      rcases lt_or_gt_of_ne hne with hij | hji
      · have h1 : ∑ x : X, signBefore (Function.update τ i (some x)) j *
            c (Function.update (Function.update τ i (some x)) j none) =
            -(signBefore τ j * ∑ x : X, c (Function.update (Function.update τ j none) i (some x))) := by
          have hterm : ∀ x : X, signBefore (Function.update τ i (some x)) j *
              c (Function.update (Function.update τ i (some x)) j none) =
              -(signBefore τ j * c (Function.update (Function.update τ j none) i (some x))) := by
            intro x
            rw [signBefore_update_lt_some τ hij hi x, hcomm x]
            ring
          rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_neg_distrib, ← mul_sum_int]
        rw [h1, signBefore_update_gt τ hij none]
        ring
      · have h1 : ∑ x : X, signBefore (Function.update τ i (some x)) j *
            c (Function.update (Function.update τ i (some x)) j none) =
            signBefore τ j * ∑ x : X, c (Function.update (Function.update τ j none) i (some x)) := by
          have hterm : ∀ x : X, signBefore (Function.update τ i (some x)) j *
              c (Function.update (Function.update τ i (some x)) j none) =
              signBefore τ j * c (Function.update (Function.update τ j none) i (some x)) := by
            intro x
            rw [signBefore_update_gt τ hji (some x), hcomm x]
          rw [Finset.sum_congr rfl (fun x _ => hterm x), ← mul_sum_int]
        rw [h1, signBefore_update_lt_none τ hji hj]
        ring
    · simp [hi, hj, Function.update_of_ne hne.symm]
  · simp [hi, Function.update_of_ne hne]

private lemma dOp_piOp_same (x₀ : X) (i : Fin (k + 1)) (c : JoinChain X k) (τ : JoinCell X k) :
    dOp i (piOp x₀ i c) τ = 0 := by
  dsimp [dOp]
  by_cases hi : τ i = none
  · rw [if_pos hi]
    have hsum : ∑ x : X, piOp x₀ i c (Function.update τ i (some x)) = 0 := by
      rw [← Finset.add_sum_erase Finset.univ (fun x : X => piOp x₀ i c (Function.update τ i (some x))) (Finset.mem_univ x₀)]
      have h0 : piOp x₀ i c (Function.update τ i (some x₀)) =
          -(∑ z : { x : X // x ≠ x₀ }, c (Function.update τ i (some z.1))) := by
        dsimp [piOp]
        rw [Function.update_self]
        simp only [↓reduceIte, Function.update_idem]
      have hrest : ∑ x ∈ Finset.univ.erase x₀, piOp x₀ i c (Function.update τ i (some x)) =
          ∑ z : { x : X // x ≠ x₀ }, c (Function.update τ i (some z.1)) := by
        refine Finset.sum_bij (fun x hx => (⟨x, (Finset.mem_erase.mp hx).1⟩ : { x : X // x ≠ x₀ }))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun z _ => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩, rfl⟩)
          (fun x hx => by
            have hxne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
            dsimp [piOp]
            rw [Function.update_self]
            simp [hxne])
      rw [h0, hrest, neg_add_cancel]
    rw [hsum, mul_zero]
  · rw [if_neg hi]

private lemma piOp_dOp_same (x₀ : X) (i : Fin (k + 1)) (c : JoinChain X k) (τ : JoinCell X k) :
    piOp x₀ i (dOp i c) τ = 0 := by
  dsimp [piOp]
  cases hτ : τ i with
  | none => rfl
  | some y =>
    by_cases hy : y = x₀
    · simp only [hy, ↓reduceIte]
      have h0 : ∀ z : { x : X // x ≠ x₀ }, dOp i c (Function.update τ i (some z.1)) = 0 := by
        intro z; simp [dOp]
      simp [h0]
    · simp [hy, dOp, hτ]

private lemma dOp_piOp_ne (x₀ : X) {i j : Fin (k + 1)} (hne : i ≠ j) (c : JoinChain X k) (τ : JoinCell X k) :
    dOp i (piOp x₀ j c) τ = piOp x₀ j (dOp i c) τ := by
  dsimp [dOp, piOp]
  by_cases hi : τ i = none
  · rw [if_pos hi]
    cases hj : τ j with
    | none =>
      have h0 : ∀ x : X, (match Function.update τ i (some x) j with
          | none => 0
          | some y => if y = x₀ then -(∑ z : { x_1 : X // x_1 ≠ x₀ }, c (Function.update (Function.update τ i (some x)) j (some z.1)))
              else c (Function.update τ i (some x))) = 0 := by
        intro x
        rw [Function.update_of_ne hne.symm, hj]
      simp [h0]
    | some y =>
      by_cases hy : y = x₀
      · simp only [hy, ↓reduceIte]
        have h1 : ∀ x : X, (match Function.update τ i (some x) j with
            | none => 0
            | some w => if w = x₀ then -(∑ z : { x_1 : X // x_1 ≠ x₀ }, c (Function.update (Function.update τ i (some x)) j (some z.1)))
                else c (Function.update τ i (some x))) =
            -(∑ z : { x_1 : X // x_1 ≠ x₀ }, c (Function.update (Function.update τ j (some z.1)) i (some x))) := by
          intro x
          rw [Function.update_of_ne hne.symm, hj, hy]
          simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl (fun z _ => ?_)
          rw [Function.update_comm hne]
        rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_neg_distrib, Finset.sum_comm, mul_neg, mul_sum_int]
        congr 1
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [Function.update_of_ne hne, if_pos hi, signBefore_update_some_of_some τ j i hj]
      · simp only [hy, ↓reduceIte, if_pos hi]
        congr 1
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Function.update_of_ne hne.symm, hj]
        simp [hy]
  · rw [if_neg hi]
    cases hj : τ j with
    | none => rfl
    | some y =>
      by_cases hy : y = x₀
      · simp only [hy, ↓reduceIte]
        have h0 : ∀ z : { x : X // x ≠ x₀ },
            (if Function.update τ j (some z.1) i = none then
              signBefore (Function.update τ j (some z.1)) i * ∑ x : X, c (Function.update (Function.update τ j (some z.1)) i (some x))
            else 0) = 0 := by
          intro z
          rw [Function.update_of_ne hne, if_neg hi]
        simp [h0]
      · simp [hy, hi]

private lemma piOp_piOp_comm (x₀ : X) {i j : Fin (k + 1)} (hne : i ≠ j)
    (c : JoinChain X k) (σ : JoinCell X k) :
    piOp x₀ i (piOp x₀ j c) σ = piOp x₀ j (piOp x₀ i c) σ := by
  dsimp [piOp]
  cases hσi : σ i with
  | none =>
    cases hσj : σ j with
    | none => rfl
    | some y =>
      by_cases hy : y = x₀
      · simp only [hy, ↓reduceIte]
        have h0 : ∀ z : { x : X // x ≠ x₀ },
            (match Function.update σ j (some z.1) i with
              | none => 0
              | some w => if w = x₀ then -(∑ z' : { x : X // x ≠ x₀ }, c (Function.update (Function.update σ j (some z.1)) i (some z'.1)))
                  else c (Function.update σ j (some z.1))) = 0 := by
          intro z; rw [Function.update_of_ne hne, hσi]
        simp [h0]
      · simp [hy, hσi]
  | some w =>
    by_cases hw : w = x₀
    · simp only [hw, ↓reduceIte]
      cases hσj : σ j with
      | none =>
        have h0 : ∀ z : { x : X // x ≠ x₀ },
            (match Function.update σ i (some z.1) j with
              | none => 0
              | some y => if y = x₀ then -(∑ z' : { x : X // x ≠ x₀ }, c (Function.update (Function.update σ i (some z.1)) j (some z'.1)))
                  else c (Function.update σ i (some z.1))) = 0 := by
          intro z; rw [Function.update_of_ne hne.symm, hσj]
        simp [h0]
      | some y =>
        by_cases hy : y = x₀
        · simp only [hy, ↓reduceIte]
          have hL : ∀ z : { x : X // x ≠ x₀ },
              (match Function.update σ i (some z.1) j with
                | none => 0
                | some y' => if y' = x₀ then -(∑ z' : { x : X // x ≠ x₀ }, c (Function.update (Function.update σ i (some z.1)) j (some z'.1)))
                    else c (Function.update σ i (some z.1))) =
              -(∑ z' : { x : X // x ≠ x₀ }, c (Function.update (Function.update σ i (some z.1)) j (some z'.1))) := by
            intro z; rw [Function.update_of_ne hne.symm, hσj, hy]; simp
          have hR : ∀ z' : { x : X // x ≠ x₀ },
              (match Function.update σ j (some z'.1) i with
                | none => 0
                | some w' => if w' = x₀ then -(∑ z : { x : X // x ≠ x₀ }, c (Function.update (Function.update σ j (some z'.1)) i (some z.1)))
                    else c (Function.update σ j (some z'.1))) =
              -(∑ z : { x : X // x ≠ x₀ }, c (Function.update (Function.update σ i (some z.1)) j (some z'.1))) := by
            intro z'
            rw [Function.update_of_ne hne, hσi, hw]
            simp only [↓reduceIte]
            congr 1
            refine Finset.sum_congr rfl (fun z _ => ?_)
            rw [Function.update_comm hne.symm]
          rw [Finset.sum_congr rfl (fun z _ => hL z), Finset.sum_congr rfl (fun z' _ => hR z'),
            Finset.sum_neg_distrib, Finset.sum_neg_distrib, Finset.sum_comm]
        · simp only [hy, ↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl (fun z _ => ?_)
          rw [Function.update_of_ne hne.symm, hσj]; simp [hy]
    · simp only [hw, ↓reduceIte]
      cases hσj : σ j with
      | none => rfl
      | some y =>
        by_cases hy : y = x₀
        · simp only [hy, ↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl (fun z _ => ?_)
          rw [Function.update_of_ne hne, hσi]; simp [hw]
        · simp [hy, hσi, hw]

private def prefPi (x₀ : X) : ℕ → JoinChain X k → JoinChain X k
  | 0, c => c
  | m + 1, c =>
    if hm : m < k + 1 then piOp x₀ ⟨m, hm⟩ (prefPi x₀ m c) else prefPi x₀ m c

private lemma prefPi_add (x₀ : X) (m : ℕ) (c₁ c₂ : JoinChain X k) (τ : JoinCell X k) :
    prefPi x₀ m (fun σ => c₁ σ + c₂ σ) τ = prefPi x₀ m c₁ τ + prefPi x₀ m c₂ τ := by
  induction m generalizing τ with
  | zero => rfl
  | succ m ih =>
    dsimp [prefPi]
    split_ifs with hm
    · rw [← piOp_add]
      congr 1
      funext σ
      exact ih σ
    · exact ih τ

private lemma prefPi_sub (x₀ : X) (m : ℕ) (c₁ c₂ : JoinChain X k) (τ : JoinCell X k) :
    prefPi x₀ m (fun σ => c₁ σ - c₂ σ) τ = prefPi x₀ m c₁ τ - prefPi x₀ m c₂ τ := by
  induction m generalizing τ with
  | zero => rfl
  | succ m ih =>
    dsimp [prefPi]
    split_ifs with hm
    · rw [← piOp_sub]
      congr 1
      funext σ
      exact ih σ
    · exact ih τ

private lemma prefPi_zero (x₀ : X) (m : ℕ) (τ : JoinCell X k) :
    prefPi x₀ m (fun _ => 0) τ = 0 := by
  induction m generalizing τ with
  | zero => rfl
  | succ m ih =>
    dsimp [prefPi]
    split_ifs with hm
    · have : prefPi x₀ m (fun _ => 0) = fun _ => 0 := funext ih
      rw [this, piOp_zero]
    · exact ih τ

private lemma prefPi_sum {ι : Type*} (s : Finset ι) (x₀ : X) (m : ℕ) (f : ι → JoinChain X k) (τ : JoinCell X k) :
    prefPi x₀ m (fun σ => ∑ r ∈ s, f r σ) τ = ∑ r ∈ s, prefPi x₀ m (f r) τ := by
  induction m generalizing τ with
  | zero => rfl
  | succ m ih =>
    dsimp [prefPi]
    split_ifs with hm
    · rw [← piOp_sum]
      congr 1
      funext σ
      exact ih σ
    · exact ih τ

private lemma dOp_prefPi_of_lt (x₀ : X) (m : ℕ) {j : Fin (k + 1)} (hj : j.1 < m) (c : JoinChain X k) (τ : JoinCell X k) :
    dOp j (prefPi x₀ m c) τ = 0 := by
  induction m generalizing τ with
  | zero => omega
  | succ m ih =>
    dsimp [prefPi]
    split_ifs with hm
    · by_cases hjm : j.1 = m
      · have hjeq : j = ⟨m, hm⟩ := Fin.ext hjm
        rw [hjeq]
        exact dOp_piOp_same x₀ ⟨m, hm⟩ _ τ
      · have hne : j ≠ ⟨m, hm⟩ := fun h => hjm (congrArg Fin.val h)
        rw [dOp_piOp_ne x₀ hne]
        have hzero : dOp j (prefPi x₀ m c) = fun _ => 0 := funext (ih (by omega))
        rw [hzero, piOp_zero]
    · exact ih (by omega) τ

private lemma dOp_prefPi_of_ge (x₀ : X) (m : ℕ) {j : Fin (k + 1)} (hj : m ≤ j.1) (c : JoinChain X k) (τ : JoinCell X k) :
    dOp j (prefPi x₀ m c) τ = prefPi x₀ m (dOp j c) τ := by
  induction m generalizing τ with
  | zero => rfl
  | succ m ih =>
    dsimp [prefPi]
    split_ifs with hm
    · have hne : j ≠ ⟨m, hm⟩ := fun h => by have hv : j.1 = m := congrArg Fin.val h; omega
      rw [dOp_piOp_ne x₀ hne]
      congr 1
      funext σ
      exact ih (by omega) σ
    · exact ih (by omega) τ

private lemma prefPi_dOp_of_lt (x₀ : X) (m : ℕ) {j : Fin (k + 1)} (hj : j.1 < m) (c : JoinChain X k) (τ : JoinCell X k) :
    prefPi x₀ m (dOp j c) τ = 0 := by
  induction m generalizing τ with
  | zero => omega
  | succ m ih =>
    dsimp [prefPi]
    split_ifs with hm
    · by_cases hjm : j.1 = m
      · have hjeq : j = ⟨m, hm⟩ := Fin.ext hjm
        rw [hjeq]
        have hcomm : prefPi x₀ m (dOp ⟨m, hm⟩ c) = dOp ⟨m, hm⟩ (prefPi x₀ m c) :=
          funext (fun σ => (dOp_prefPi_of_ge x₀ m (le_refl m) c σ).symm)
        rw [hcomm]
        exact piOp_dOp_same x₀ ⟨m, hm⟩ _ τ
      · have hzero : prefPi x₀ m (dOp j c) = fun _ => 0 := funext (ih (by omega))
        rw [hzero, piOp_zero]
    · exact ih (by omega) τ

private def totalP (x₀ : X) (c : JoinChain X k) : JoinChain X k :=
  prefPi x₀ (k + 1) c

private def totalH (x₀ : X) (c : JoinChain X k) (τ : JoinCell X k) : ℤ :=
  ∑ i : Fin (k + 1), prefPi x₀ i.1 (sOp x₀ i c) τ

private lemma joinBoundary_totalP (x₀ : X) (c : JoinChain X k) :
    joinBoundary (totalP x₀ c) = 0 := by
  funext τ
  rw [joinBoundary_eq_sum_dOp]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  exact dOp_prefPi_of_lt x₀ (k + 1) j.2 c τ

private lemma homotopy_identity (x₀ : X) (c : JoinChain X k) (τ : JoinCell X k) :
    joinBoundary (totalH x₀ c) τ + totalH x₀ (joinBoundary c) τ = c τ - totalP x₀ c τ := by
  have h1 : joinBoundary (totalH x₀ c) τ =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), dOp j (prefPi x₀ i.1 (sOp x₀ i c)) τ := by
    rw [joinBoundary_eq_sum_dOp]
    have hinner : ∀ j : Fin (k + 1), dOp j (totalH x₀ c) τ =
        ∑ i : Fin (k + 1), dOp j (prefPi x₀ i.1 (sOp x₀ i c)) τ := fun j => by
      change dOp j (fun σ => ∑ i : Fin (k + 1), prefPi x₀ i.1 (sOp x₀ i c) σ) τ = _
      exact dOp_sum Finset.univ j (fun i : Fin (k + 1) => prefPi x₀ i.1 (sOp x₀ i c)) τ
    rw [Finset.sum_congr rfl (fun j _ => hinner j), Finset.sum_comm]
  have h2 : totalH x₀ (joinBoundary c) τ =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), prefPi x₀ i.1 (sOp x₀ i (dOp j c)) τ := by
    dsimp [totalH]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hs : sOp x₀ i (joinBoundary c) = fun σ => ∑ j : Fin (k + 1), sOp x₀ i (dOp j c) σ :=
      funext (fun σ => sOp_sum Finset.univ x₀ i (fun j => dOp j c) σ)
    rw [hs]
    exact prefPi_sum Finset.univ x₀ i.1 (fun j => sOp x₀ i (dOp j c)) τ
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hrow : ∀ i : Fin (k + 1),
      (∑ j : Fin (k + 1), dOp j (prefPi x₀ i.1 (sOp x₀ i c)) τ) +
      (∑ j : Fin (k + 1), prefPi x₀ i.1 (sOp x₀ i (dOp j c)) τ) =
      prefPi x₀ i.1 c τ - prefPi x₀ (i.1 + 1) c τ := by
    intro i
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ j : Fin (k + 1),
        dOp j (prefPi x₀ i.1 (sOp x₀ i c)) τ + prefPi x₀ i.1 (sOp x₀ i (dOp j c)) τ =
        if j = i then prefPi x₀ i.1 c τ - prefPi x₀ (i.1 + 1) c τ else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl, dOp_prefPi_of_ge x₀ j.1 (le_refl _), ← prefPi_add]
        have hsum : (fun σ => dOp j (sOp x₀ j c) σ + sOp x₀ j (dOp j c) σ) =
            (fun σ => c σ - piOp x₀ j c σ) := funext (dOp_sOp_same x₀ j c)
        rw [hsum, prefPi_sub]
        congr 1
        have hnext : prefPi x₀ (j.1 + 1) c τ = piOp x₀ j (prefPi x₀ j.1 c) τ := by
          simp [prefPi, j.2]
        rw [hnext]
        clear hsum hnext
        have hpi_comm : ∀ m : ℕ, m ≤ j.1 → ∀ σ, prefPi x₀ m (piOp x₀ j c) σ = piOp x₀ j (prefPi x₀ m c) σ := by
          intro m
          induction m with
          | zero => intro _ _; rfl
          | succ m ihm =>
            intro hm σ
            have hmk : m < k + 1 := by omega
            have hL : prefPi x₀ (m + 1) (piOp x₀ j c) σ = piOp x₀ ⟨m, hmk⟩ (prefPi x₀ m (piOp x₀ j c)) σ := by
              simp [prefPi, hmk]
            have hR : prefPi x₀ (m + 1) c = piOp x₀ ⟨m, hmk⟩ (prefPi x₀ m c) := by
              funext ρ; simp [prefPi, hmk]
            rw [hL, hR]
            have hstep : prefPi x₀ m (piOp x₀ j c) = piOp x₀ j (prefPi x₀ m c) :=
              funext (ihm (by omega))
            rw [hstep]
            have hne : (⟨m, hmk⟩ : Fin (k + 1)) ≠ j := fun h => by
              have hv : m = j.1 := congrArg Fin.val h; omega
            exact piOp_piOp_comm x₀ hne (prefPi x₀ m c) σ
        exact hpi_comm j.1 (le_refl _) τ
      · rw [if_neg hji]
        by_cases hjlt : j.1 < i.1
        · rw [dOp_prefPi_of_lt x₀ i.1 hjlt]
          have hs_comm : sOp x₀ i (dOp j c) = fun σ => -(dOp j (sOp x₀ i c) σ) := by
            funext σ
            have := dOp_sOp_ne x₀ hji c σ
            omega
          rw [hs_comm]
          have hneg : prefPi x₀ i.1 (fun σ => -(dOp j (sOp x₀ i c) σ)) τ = -(prefPi x₀ i.1 (dOp j (sOp x₀ i c)) τ) := by
            have := prefPi_sub x₀ i.1 (fun _ => 0) (dOp j (sOp x₀ i c)) τ
            simp only [zero_sub, prefPi_zero] at this
            exact this
          rw [hneg, prefPi_dOp_of_lt x₀ i.1 hjlt]
          ring
        · have hjge : i.1 ≤ j.1 := by omega
          rw [dOp_prefPi_of_ge x₀ i.1 hjge, ← prefPi_add]
          have hzero : (fun σ => dOp j (sOp x₀ i c) σ + sOp x₀ i (dOp j c) σ) = fun _ => 0 :=
            funext (dOp_sOp_ne x₀ hji c)
          rw [hzero, prefPi_zero]
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    simp
  rw [Finset.sum_congr rfl (fun i _ => hrow i)]
  -- Telescope `∑ i : Fin (k + 1), (prefPi i c τ - prefPi (i + 1) c τ) = prefPi 0 c τ - prefPi (k + 1) c τ`
  have hrange : (∑ i : Fin (k + 1), (prefPi x₀ i.1 c τ - prefPi x₀ (i.1 + 1) c τ)) =
      ∑ m ∈ Finset.range (k + 1), (prefPi x₀ m c τ - prefPi x₀ (m + 1) c τ) := by
    refine Finset.sum_bij (fun (i : Fin (k + 1)) _ => i.1)
      (fun i _ => Finset.mem_range.mpr i.2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hrange]
  have htele : ∀ n : ℕ, (∑ m ∈ Finset.range n, (prefPi x₀ m c τ - prefPi x₀ (m + 1) c τ)) =
      prefPi x₀ 0 c τ - prefPi x₀ n c τ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  exact htele (k + 1)

private lemma isHomog_sOp (x₀ : X) (i : Fin (k + 1)) {j : ℕ} {c : JoinChain X k} (hc : IsHomog j c) :
    IsHomog (j + 1) (sOp x₀ i c) := by
  intro σ hcard
  dsimp [sOp]
  by_cases hi : σ i = some x₀
  · rw [if_pos hi]
    have hupd : cellCard (Function.update σ i none) ≠ j := by
      intro h
      apply hcard
      have := cellCard_update_none hi
      omega
    rw [hc _ hupd, mul_zero]
  · rw [if_neg hi]

private lemma isHomog_piOp (x₀ : X) (i : Fin (k + 1)) {j : ℕ} {c : JoinChain X k} (hc : IsHomog j c) :
    IsHomog j (piOp x₀ i c) := by
  intro σ hcard
  dsimp [piOp]
  cases hi : σ i with
  | none => rfl
  | some y =>
    by_cases hy : y = x₀
    · simp only [hy, ↓reduceIte]
      have h0 : ∀ z : { x : X // x ≠ x₀ }, c (Function.update σ i (some z.1)) = 0 := by
        intro z
        apply hc
        rwa [cellCard_update_some_of_some hi]
      simp [h0]
    · simp [hy, hc σ hcard]

private lemma isHomog_prefPi (x₀ : X) (m : ℕ) {j : ℕ} {c : JoinChain X k} (hc : IsHomog j c) :
    IsHomog j (prefPi x₀ m c) := by
  induction m with
  | zero => exact hc
  | succ m ih =>
    dsimp [prefPi]
    split_ifs with hm
    · exact isHomog_piOp x₀ ⟨m, hm⟩ ih
    · exact ih

private lemma isHomog_totalH (x₀ : X) {j : ℕ} {c : JoinChain X k} (hc : IsHomog j c) :
    IsHomog (j + 1) (totalH x₀ c) := by
  intro σ hcard
  dsimp [totalH]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  exact isHomog_prefPi x₀ i.1 (isHomog_sOp x₀ i hc) σ hcard

private lemma prefPi_eq_zero_of_none (x₀ : X) (m : ℕ) (c : JoinChain X k) (σ : JoinCell X k)
    {i : Fin (k + 1)} (hi : i.1 < m) (hnone : σ i = none) :
    prefPi x₀ m c σ = 0 := by
  induction m generalizing σ with
  | zero => omega
  | succ m ih =>
    dsimp [prefPi]
    split_ifs with hm
    · by_cases him : i.1 = m
      · have hieq : i = ⟨m, hm⟩ := Fin.ext him
        rw [← hieq]
        simp [piOp, hnone]
      · have hne : i ≠ ⟨m, hm⟩ := fun h => him (congrArg Fin.val h)
        dsimp [piOp]
        cases hσm : σ ⟨m, hm⟩ with
        | none => rfl
        | some y =>
          by_cases hy : y = x₀
          · simp only [hy, ↓reduceIte]
            have h0 : ∀ z : { x : X // x ≠ x₀ }, prefPi x₀ m c (Function.update σ ⟨m, hm⟩ (some z.1)) = 0 := by
              intro z
              exact ih _ (by omega) (by rw [Function.update_of_ne hne]; exact hnone)
            simp [h0]
          · simp [hy, ih σ (by omega) hnone]
    · exact ih σ (by omega) hnone

private lemma totalP_eq_zero_of_isHomog_le (x₀ : X) {j : ℕ} (hj : j ≤ k) {c : JoinChain X k}
    (hc : IsHomog j c) : totalP x₀ c = 0 := by
  funext σ
  by_cases hall : ∀ i : Fin (k + 1), (σ i).isSome
  · have hcard : cellCard σ ≠ j := by
      rw [cellCard_eq_of_all_isSome hall]
      omega
    exact isHomog_prefPi x₀ (k + 1) hc σ hcard
  · have hex : ∃ i : Fin (k + 1), ¬ (σ i).isSome := by
      by_contra hnone
      apply hall
      intro i
      by_contra hi
      exact hnone ⟨i, hi⟩
    rcases hex with ⟨i, hi⟩
    have hnone : σ i = none := by
      cases h : σ i with
      | none => rfl
      | some _ => simp [h] at hi
    exact prefPi_eq_zero_of_none x₀ (k + 1) c σ i.2 hnone

private lemma lower_homology_vanishes [Nonempty X] {j : ℕ} (hj : j ≤ k) (c : JoinChain X k)
    (hhom : IsHomog j c) (hcyc : joinBoundary c = 0) :
    ∃ w : JoinChain X k, IsHomog (j + 1) w ∧ joinBoundary w = c := by
  rcases ‹Nonempty X› with ⟨x₀⟩
  refine ⟨totalH x₀ c, isHomog_totalH x₀ hhom, ?_⟩
  funext τ
  have h := homotopy_identity x₀ c τ
  have hP : totalP x₀ c τ = 0 := congrFun (totalP_eq_zero_of_isHomog_le x₀ hj hhom) τ
  have hH0 : totalH x₀ (joinBoundary c) τ = 0 := by
    rw [hcyc]
    dsimp [totalH]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hs0 : sOp x₀ i (0 : JoinChain X k) = fun _ => 0 := by
      funext σ; simp [sOp]
    rw [hs0, prefPi_zero]
  rw [hH0, hP, add_zero, sub_zero] at h
  exact h

private lemma totalH_eq_zero_of_top (x₀ : X) {c : JoinChain X k} (hc : IsHomog (k + 1) c) :
    totalH x₀ c = 0 := by
  funext τ
  dsimp [totalH]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hs0 : sOp x₀ i c = fun _ => 0 := by
    funext σ
    dsimp [sOp]
    by_cases hi : σ i = some x₀
    · rw [if_pos hi]
      have hcard : cellCard (Function.update σ i none) ≠ k + 1 := by
        have hle : cellCard σ ≤ k + 1 := by
          dsimp [cellCard]
          exact le_trans (Finset.card_filter_le _ _) (by simp)
        have hlt := cellCard_update_none hi
        omega
      rw [hc _ hcard, mul_zero]
    · rw [if_neg hi]
  rw [hs0, prefPi_zero]

private lemma prefPi_eval_ne (x₀ : X) (m : ℕ) (c : JoinChain X k) (σ : JoinCell X k)
    (hne : ∀ i : Fin (k + 1), ∃ y : X, σ i = some y ∧ y ≠ x₀) :
    prefPi x₀ m c σ = c σ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [prefPi]
    split_ifs with hm
    · rcases hne ⟨m, hm⟩ with ⟨y, hy, hyne⟩
      dsimp [piOp]
      rw [hy]
      simp [hyne, ih]
    · exact ih

private def embedTop (x₀ : X) (a : (Fin (k + 1) → { x : X // x ≠ x₀ }) → ℤ) (σ : JoinCell X k) : ℤ :=
  if h : ∀ i : Fin (k + 1), ∃ y : { x : X // x ≠ x₀ }, σ i = some y.1 then
    a (fun i =>
      match hσ : σ i with
      | some y => ⟨y, by rcases h i with ⟨z, hz⟩; rw [hσ] at hz; cases hz; exact z.2⟩
      | none => False.elim (by rcases h i with ⟨z, hz⟩; rw [hσ] at hz; exact absurd hz (by simp)))
  else 0

private lemma embedTop_isHomog (x₀ : X) (a : (Fin (k + 1) → { x : X // x ≠ x₀ }) → ℤ) :
    IsHomog (k + 1) (embedTop x₀ a) := by
  intro σ hcard
  dsimp [embedTop]
  rw [dif_neg]
  intro h
  apply hcard
  apply cellCard_eq_of_all_isSome
  intro i
  rcases h i with ⟨y, hy⟩
  simp [hy]

private lemma embedTop_eval (x₀ : X) (a : (Fin (k + 1) → { x : X // x ≠ x₀ }) → ℤ)
    (y : Fin (k + 1) → { x : X // x ≠ x₀ }) :
    embedTop x₀ a (fun i => some (y i).1) = a y := by
  dsimp [embedTop]
  rw [dif_pos (fun i => ⟨y i, rfl⟩)]

private lemma embedTop_add (x₀ : X) (a₁ a₂ : (Fin (k + 1) → { x : X // x ≠ x₀ }) → ℤ) (σ : JoinCell X k) :
    embedTop x₀ (a₁ + a₂) σ = embedTop x₀ a₁ σ + embedTop x₀ a₂ σ := by
  dsimp [embedTop]
  split_ifs with h
  · rfl
  · simp

private lemma totalP_eq_of_eq_on_all_ne (x₀ : X) (c₁ c₂ : JoinChain X k)
    (heq : ∀ σ : JoinCell X k, (∀ i : Fin (k + 1), ∃ y : X, σ i = some y ∧ y ≠ x₀) → c₁ σ = c₂ σ) :
    totalP x₀ c₁ = totalP x₀ c₂ := by
  have hgen : ∀ m : ℕ, ∀ σ : JoinCell X k,
      (∀ i : Fin (k + 1), m ≤ i.1 → ∃ y : X, σ i = some y ∧ y ≠ x₀) →
      prefPi x₀ m c₁ σ = prefPi x₀ m c₂ σ := by
    intro m
    induction m with
    | zero =>
      intro σ hσ
      exact heq σ (fun i => hσ i (Nat.zero_le _))
    | succ m ih =>
      intro σ hσ
      dsimp [prefPi]
      split_ifs with hm
      · dsimp [piOp]
        cases hσm : σ ⟨m, hm⟩ with
        | none => rfl
        | some y =>
          by_cases hy : y = x₀
          · simp only [hy, ↓reduceIte]
            congr 1
            refine Finset.sum_congr rfl (fun z _ => ?_)
            apply ih
            intro i hi
            by_cases him : i.1 = m
            · have hieq : i = ⟨m, hm⟩ := Fin.ext him
              rw [hieq, Function.update_self]
              exact ⟨z.1, rfl, z.2⟩
            · have hne : i ≠ ⟨m, hm⟩ := fun h => him (congrArg Fin.val h)
              rw [Function.update_of_ne hne]
              exact hσ i (by omega)
          · simp only [hy, ↓reduceIte]
            apply ih
            intro i hi
            by_cases him : i.1 = m
            · have hieq : i = ⟨m, hm⟩ := Fin.ext him
              rw [hieq]
              exact ⟨y, hσm, hy⟩
            · exact hσ i (by omega)
      · exact ih σ (fun i hi => hσ i (by omega))
  funext σ
  exact hgen (k + 1) σ (fun i hi => by omega)

private def topHomologyIso (x₀ : X) :
    AddIso ((Fin (k + 1) → { x : X // x ≠ x₀ }) → ℤ) (TopCycles X k) where
  toFun a :=
    ⟨totalP x₀ (embedTop x₀ a),
      ⟨isHomog_prefPi x₀ (k + 1) (embedTop_isHomog x₀ a), joinBoundary_totalP x₀ _⟩⟩
  invFun c := fun y => c.1 (fun i => some (y i).1)
  left_inv a := by
    funext y
    dsimp [totalP]
    rw [prefPi_eval_ne x₀ (k + 1) (embedTop x₀ a) (fun i => some (y i).1) (fun i => ⟨(y i).1, rfl, (y i).2⟩)]
    exact embedTop_eval x₀ a y
  right_inv c := by
    apply Subtype.ext
    have hP : totalP x₀ c.1 = c.1 := by
      funext τ
      have h := homotopy_identity x₀ c.1 τ
      have hH1 : totalH x₀ c.1 = 0 := totalH_eq_zero_of_top x₀ c.2.1
      have hH2 : totalH x₀ (joinBoundary c.1) τ = 0 := by
        rw [c.2.2]
        dsimp [totalH]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hs0 : sOp x₀ i (0 : JoinChain X k) = fun _ => 0 := by funext σ; simp [sOp]
        rw [hs0, prefPi_zero]
      have hB0 : joinBoundary (totalH x₀ c.1) τ = 0 := by
        rw [hH1]
        simp [joinBoundary]
      rw [hB0, hH2] at h
      omega
    refine Eq.trans ?_ hP
    apply totalP_eq_of_eq_on_all_ne x₀
    intro σ hσ
    let y : Fin (k + 1) → { x : X // x ≠ x₀ } := fun i =>
      match h : σ i with
      | some w => ⟨w, by rcases hσ i with ⟨u, hu, hune⟩; rw [h] at hu; cases hu; exact hune⟩
      | none => False.elim (by rcases hσ i with ⟨u, hu, _⟩; rw [h] at hu; exact absurd hu (by simp))
    have hσeq : σ = fun i => some (y i).1 := by
      funext i
      dsimp only [y]
      split
      · rename_i w hw
        exact hw
      · rename_i hw
        rcases hσ i with ⟨u, hu, _⟩
        rw [hw] at hu
        exact absurd hu (by simp)
    rw [hσeq, embedTop_eval]
  map_add a₁ a₂ := by
    apply Subtype.ext
    funext σ
    change totalP x₀ (embedTop x₀ (a₁ + a₂)) σ = totalP x₀ (embedTop x₀ a₁) σ + totalP x₀ (embedTop x₀ a₂) σ
    have h1 : embedTop x₀ (a₁ + a₂) = fun τ => embedTop x₀ a₁ τ + embedTop x₀ a₂ τ :=
      funext (embedTop_add x₀ a₁ a₂)
    rw [h1]
    exact prefPi_add x₀ (k + 1) _ _ σ

private lemma card_elem_abelian_two (s k : ℕ) :
    Fintype.card (Fin (k + 1) → { x : Fin s → ZMod 2 // x ≠ 0 }) = (2 ^ s - 1) ^ (k + 1) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have h1 : Fintype.card { x : Fin s → ZMod 2 // x = 0 } = 1 := by
    rw [Fintype.card_subtype_eq]
  rw [h1]

private lemma card_zmod3_join :
    Fintype.card (Fin 2 → { x : ZMod 3 // x ≠ 0 }) = 4 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype_eq]
  rfl

end OMA.P_mo_234065

theorem OMA.solution : type_of% @OMA.S_mo_234065.main :=
  ⟨fun _ _ _ _ c => OMA.P_mo_234065.joinBoundary_joinBoundary c,
   fun _ _ _ _ _ _ hj c hhom hcyc => OMA.P_mo_234065.lower_homology_vanishes hj c hhom hcyc,
   fun _ _ _ x₀ _ => ⟨OMA.P_mo_234065.topHomologyIso x₀⟩,
   ⟨OMA.P_mo_234065.card_elem_abelian_two, OMA.P_mo_234065.card_zmod3_join⟩⟩
