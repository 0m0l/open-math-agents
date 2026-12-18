import OMAReductions.R_mo_190646_R1_H2_R1

-- Credit: @longvvy

/-!
# Proof of `mo-190646.R1.H2.R1.H1`: Hall-Littlewood positivity at `-t` for `n = 5`

For any 2-separated weight `lam : Fin 5 → ℕ` (`lam (i+1) + 2 ≤ lam i`), we expand
`antisym 5 lam` over all `2^10 = 1024` tournament orientations `s : Fin 10 → Bool`
grouped by `(card s, deg s)`.

Since `0 ≤ deg s i ≤ 4`, no strict inversion `e i < e j` can occur with `j ≥ i + 2`.
Hence every degree sequence `d : Fin 5 → Fin 5` with distinct exponents `e d i = lam i + d i`
has `0`, `1`, or `2` disjoint adjacent inversions. Each `2`-inversion term is directly
Schur-positive, while each `1`-inversion term `(i, i + 1)` has `g := lam i - lam (i+1) ∈ {2, 3}`
and cancels against a unique `0`-inversion degree sequence `target d` of the same cardinality.
A uniform degree-count dominance inequality (verified in the Lean kernel via 10-step exact
trie DP) shows that every `0`-inversion fiber retains a nonnegative net coefficient,
establishing Schur positivity and hence monomial nonnegativity for all 2-separated `lam` in `n = 5`.
-/

open scoped BigOperators
open MvPolynomial
open OMA.S_mo_190646 (num antisym vandermonde)

namespace OMA.P_mo_190646_R1_H2_R1_H1

private abbrev R5 := MvPolynomial (Option (Fin 5)) ℤ

private def IsNonneg5 (p : R5) : Prop := ∀ m, 0 ≤ p.coeff m

private lemma isNonneg5_zero : IsNonneg5 0 := fun m => by simp

private lemma isNonneg5_one : IsNonneg5 1 := fun m => by
  rw [MvPolynomial.coeff_one]; split_ifs <;> omega

private lemma isNonneg5_X (a : Option (Fin 5)) : IsNonneg5 (X a) := fun m => by
  rw [MvPolynomial.coeff_X]; split_ifs <;> omega

private lemma isNonneg5_add {p q : R5} (hp : IsNonneg5 p) (hq : IsNonneg5 q) :
    IsNonneg5 (p + q) := fun m => by
  rw [MvPolynomial.coeff_add]; exact add_nonneg (hp m) (hq m)

private lemma isNonneg5_sum {ι : Type*} (s : Finset ι) (f : ι → R5)
    (hf : ∀ i ∈ s, IsNonneg5 (f i)) : IsNonneg5 (∑ i ∈ s, f i) := fun m => by
  rw [MvPolynomial.coeff_sum]; exact Finset.sum_nonneg fun i hi => hf i hi m

private lemma isNonneg5_mul {p q : R5} (hp : IsNonneg5 p) (hq : IsNonneg5 q) :
    IsNonneg5 (p * q) := fun m => by
  rw [MvPolynomial.coeff_mul]; exact Finset.sum_nonneg fun ab _ => mul_nonneg (hp ab.1) (hq ab.2)

private lemma isNonneg5_pow {p : R5} (hp : IsNonneg5 p) (k : ℕ) : IsNonneg5 (p ^ k) := by
  induction k with
  | zero => simpa using isNonneg5_one
  | succ k ih => rw [pow_succ]; exact isNonneg5_mul ih hp

private lemma isNonneg5_zsmul {p : R5} (hp : IsNonneg5 p) {c : ℤ} (hc : 0 ≤ c) :
    IsNonneg5 (c • p) := fun m => by
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  exact mul_nonneg hc (hp m)

private noncomputable def altPoly5 (e : Fin 5 → ℕ) : R5 :=
  ∑ τ : Equiv.Perm (Fin 5), (Equiv.Perm.sign τ : ℤ) • ∏ i : Fin 5, X (some (τ i)) ^ e i

private lemma schur5_pos (e : Fin 5 → ℕ) (he : ∀ i j : Fin 5, i < j → e j < e i) :
    ∃ Q : R5, IsNonneg5 Q ∧ Q * vandermonde 5 = altPoly5 e :=
  OMA.R_mo_190646_R1_H2_R1.schur_exists_nonneg 5 (fun i => X (some i))
    (fun i => isNonneg5_X (some i)) e he

private lemma altPoly5_comp_perm (e : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 5)) :
    altPoly5 (e ∘ σ) = (Equiv.Perm.sign σ : ℤ) • altPoly5 e := by
  unfold altPoly5
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun τ => ?_
  have hsign : (Equiv.Perm.sign τ : ℤ) = (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign (τ * σ⁻¹) : ℤ) := by
    have h1 : Equiv.Perm.sign (τ * σ⁻¹) = Equiv.Perm.sign τ * Equiv.Perm.sign σ⁻¹ := map_mul _ _ _
    have h2 : Equiv.Perm.sign σ⁻¹ = Equiv.Perm.sign σ := Equiv.Perm.sign_inv σ
    have h3 : ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ)) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h1, h2, Units.val_mul]
    calc (Equiv.Perm.sign τ : ℤ)
        = 1 * (Equiv.Perm.sign τ : ℤ) := (one_mul _).symm
      _ = ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ)) * (Equiv.Perm.sign τ : ℤ) := by rw [h3]
      _ = (Equiv.Perm.sign σ : ℤ) * ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign σ : ℤ)) := by ring
  have hprod : (∏ i : Fin 5, (X (some (τ i)) : R5) ^ e (σ i)) =
      ∏ i : Fin 5, X (some ((τ * σ⁻¹) i)) ^ e i := by
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp [Equiv.Perm.mul_apply]
  change (Equiv.Perm.sign τ : ℤ) • ∏ i : Fin 5, (X (some (τ i)) : R5) ^ e (σ i) =
    (Equiv.Perm.sign σ : ℤ) • ((Equiv.Perm.sign (τ * σ⁻¹) : ℤ) •
      ∏ i : Fin 5, (X (some ((τ * σ⁻¹) i)) : R5) ^ e i)
  rw [smul_smul, ← hsign, hprod]

private lemma altPoly5_comp_swap (e : Fin 5 → ℕ) {i j : Fin 5} (hij : i ≠ j) :
    altPoly5 (e ∘ Equiv.swap i j) = -altPoly5 e := by
  rw [altPoly5_comp_perm, Equiv.Perm.sign_swap hij]
  simp

private lemma altPoly5_eq_zero_of_eq (e : Fin 5 → ℕ) {i j : Fin 5} (hij : i ≠ j)
    (heq : e i = e j) : altPoly5 e = 0 := by
  have hcomp : e ∘ Equiv.swap i j = e := by
    ext k
    by_cases hki : k = i
    · subst hki; simp [Equiv.swap_apply_left, heq]
    · by_cases hkj : k = j
      · subst hkj; simp [Equiv.swap_apply_right, heq]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hneg := altPoly5_comp_swap e hij
  rw [hcomp] at hneg
  have h2 : (2 : ℤ) • altPoly5 e = 0 := by
    rw [two_smul]
    calc altPoly5 e + altPoly5 e = altPoly5 e + (-altPoly5 e) := by nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel _
  ext m
  have hm := congrArg (fun p : R5 => p.coeff m) h2
  rw [MvPolynomial.coeff_smul, smul_eq_mul] at hm
  simp only [MvPolynomial.coeff_zero] at hm ⊢
  omega

/-! ### Part 2: Tournament expansion over `Fin 10 → Bool` -/

private def edgeList : List (Fin 5 × Fin 5) :=
  [(3,4),(2,4),(2,3),(1,4),(1,3),(1,2),(0,4),(0,3),(0,2),(0,1)]

private def edgeFn (e : Fin 10) : Fin 5 × Fin 5 :=
  edgeList.get ⟨e.val, by simp [edgeList]⟩

private def maskCard (s : Fin 10 → Bool) : ℕ :=
  (Finset.univ.filter fun e : Fin 10 => s e = true).card

private def maskDeg (s : Fin 10 → Bool) (i : Fin 5) : ℕ :=
  (Finset.univ.filter fun e : Fin 10 =>
    (s e = false ∧ (edgeFn e).1 = i) ∨ (s e = true ∧ (edgeFn e).2 = i)).card

private lemma maskCard_le (s : Fin 10 → Bool) : maskCard s ≤ 10 := by
  calc maskCard s ≤ (Finset.univ : Finset (Fin 10)).card := Finset.card_filter_le _ _
    _ = 10 := by simp

private lemma maskDeg_le (s : Fin 10 → Bool) (i : Fin 5) : maskDeg s i ≤ 4 := by
  have hsub : (Finset.univ.filter fun e : Fin 10 =>
      (s e = false ∧ (edgeFn e).1 = i) ∨ (s e = true ∧ (edgeFn e).2 = i)) ⊆
      Finset.univ.filter fun e : Fin 10 => (edgeFn e).1 = i ∨ (edgeFn e).2 = i := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rcases he with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hcard : ∀ j : Fin 5,
      (Finset.univ.filter fun e : Fin 10 => (edgeFn e).1 = j ∨ (edgeFn e).2 = j).card = 4 := by
    decide
  exact (Finset.card_le_card hsub).trans_eq (hcard i)

private lemma maskDeg_sum (s : Fin 10 → Bool) : ∑ i : Fin 5, maskDeg s i = 10 := by
  unfold maskDeg
  let f : Fin 10 → Fin 5 := fun e => if s e = true then (edgeFn e).2 else (edgeFn e).1
  have heq : ∀ i : Fin 5,
      (Finset.univ.filter fun e : Fin 10 =>
        (s e = false ∧ (edgeFn e).1 = i) ∨ (s e = true ∧ (edgeFn e).2 = i)) =
      Finset.univ.filter (fun e : Fin 10 => f e = i) := by
    intro i; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    cases hse : s e <;> simp
  simp_rw [heq]
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion (fun i : Fin 5 => Finset.univ.filter (fun e : Fin 10 => f e = i)) =
        Finset.univ := by
      ext e; simp
    rw [huniv]; simp
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e hi hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hij (hi.symm.trans hj)

private lemma maskDeg_eq_endpoint_card (s : Fin 10 → Bool) (i : Fin 5) :
    maskDeg s i = (Finset.univ.filter fun e : Fin 10 =>
      (if s e = true then (edgeFn e).2 else (edgeFn e).1) = i).card := by
  unfold maskDeg
  congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : s e <;> simp

private lemma prod_edges_eq :
    (∏ i : Fin 5, ∏ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j),
      (X (some i) + X none * X (some j) : R5)) =
    ∏ e : Fin 10, (X (some (edgeFn e).1) + X none * X (some (edgeFn e).2)) := by
  rw [Finset.prod_sigma']
  let target : Finset (Σ _ : Fin 5, Fin 5) :=
    Finset.univ.sigma fun i : Fin 5 => Finset.univ.filter fun j : Fin 5 => i < j
  have hbij : ∀ e : Fin 10, (⟨(edgeFn e).1, (edgeFn e).2⟩ : Σ _ : Fin 5, Fin 5) ∈ target := by
    decide
  have hinj : Function.Injective (fun e : Fin 10 => (⟨(edgeFn e).1, (edgeFn e).2⟩ : Σ _ : Fin 5, Fin 5)) := by
    decide
  have hcard : target.card = 10 := by decide
  have hsurj : Finset.univ.image (fun e : Fin 10 => (⟨(edgeFn e).1, (edgeFn e).2⟩ : Σ _ : Fin 5, Fin 5)) = target := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨e, _, rfl⟩ := hy
      exact hbij e
    · rw [Finset.card_image_of_injective _ hinj, hcard]
      simp
  symm
  refine Finset.prod_bij (fun (e : Fin 10) _ => (⟨(edgeFn e).1, (edgeFn e).2⟩ : Σ _ : Fin 5, Fin 5))
    (fun e _ => hbij e) (fun a _ b _ h => hinj h) ?_ (fun _ _ => rfl)
  intro x hx
  have hx' : x ∈ target := hx
  rw [← hsurj, Finset.mem_image] at hx'
  obtain ⟨e, _, rfl⟩ := hx'
  exact ⟨e, Finset.mem_univ e, rfl⟩

private lemma prod_add_bool {n : ℕ} (f g : Fin n → R5) :
    (∏ e : Fin n, (f e + g e)) =
    ∑ s : Fin n → Bool, ∏ e : Fin n, if s e = true then g e else f e := by
  classical
  have hcomm : (∏ e : Fin n, (f e + g e)) = ∏ e ∈ (Finset.univ : Finset (Fin n)), (g e + f e) :=
    Finset.prod_congr rfl fun e _ => add_comm _ _
  rw [hcomm, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_bij (fun (S : Finset (Fin n)) _ (e : Fin n) => decide (e ∈ S))
    (fun _ _ => Finset.mem_univ _)
    (fun S₁ _ S₂ _ h => by ext e; simpa using congrFun h e)
    (fun s _ => ⟨Finset.univ.filter (fun e => s e = true), Finset.mem_univ _, by ext e; simp⟩)
    fun S _ => ?_
  symm
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : Fin n => e ∈ S)]
  congr 1
  · refine Finset.prod_congr (by ext e; simp) fun e he => by simp [he]
  · refine Finset.prod_congr (by ext e; simp) fun e he => by
      have hns : e ∉ S := (Finset.mem_sdiff.mp he).2
      simp [hns]

private lemma prod_ite_const_one {α M : Type*} [CommMonoid M] (S : Finset α)
    (p : α → Prop) [DecidablePred p] (c : M) :
    (∏ e ∈ S, if p e then c else (1 : M)) = c ^ (S.filter p).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma prod_fiber_pow {α β M : Type*} [CommMonoid M] [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β) (hf : ∀ a ∈ S, f a ∈ T) (g : β → M) :
    (∏ e ∈ S, g (f e)) = ∏ i ∈ T, g i ^ (S.filter (fun e => f e = i)).card := by
  rw [← Finset.prod_fiberwise_of_maps_to hf]
  refine Finset.prod_congr rfl fun i _ => ?_
  calc (∏ e ∈ S.filter (fun e => f e = i), g (f e))
      = ∏ _e ∈ S.filter (fun e => f e = i), g i :=
        Finset.prod_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
    _ = g i ^ (S.filter (fun e => f e = i)).card := Finset.prod_const _

private lemma prod_mask_factor (s : Fin 10 → Bool) :
    (∏ e : Fin 10,
      if s e = true then (X none * X (some (edgeFn e).2) : R5) else X (some (edgeFn e).1)) =
    X none ^ maskCard s * ∏ i : Fin 5, X (some i) ^ maskDeg s i := by
  let f : Fin 10 → Fin 5 := fun e => if s e = true then (edgeFn e).2 else (edgeFn e).1
  have hfactor : (∏ e : Fin 10,
      if s e = true then (X none * X (some (edgeFn e).2) : R5) else X (some (edgeFn e).1)) =
      (∏ e : Fin 10, if s e = true then (X none : R5) else 1) *
      (∏ e : Fin 10, (X (some (f e)) : R5)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    cases hse : s e <;> simp [f, hse]
  have hL : (∏ e : Fin 10, if s e = true then (X none : R5) else 1) = X none ^ maskCard s :=
    prod_ite_const_one Finset.univ (fun e : Fin 10 => s e = true) (X none : R5)
  have hR : (∏ e : Fin 10, (X (some (f e)) : R5)) = ∏ i : Fin 5, X (some i) ^ maskDeg s i := by
    rw [prod_fiber_pow Finset.univ Finset.univ f (fun _ _ => Finset.mem_univ _) (fun i => (X (some i) : R5))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [maskDeg_eq_endpoint_card s i]
  rw [hfactor, hL, hR]

private lemma prod_edges_expand :
    (∏ e : Fin 10, (X (some (edgeFn e).1) + X none * X (some (edgeFn e).2) : R5)) =
    ∑ s : Fin 10 → Bool, X none ^ maskCard s * ∏ i : Fin 5, X (some i) ^ maskDeg s i := by
  rw [prod_add_bool (fun e => (X (some (edgeFn e).1) : R5)) (fun e => X none * X (some (edgeFn e).2))]
  exact Finset.sum_congr rfl fun s _ => prod_mask_factor s

private lemma antisym5_eq_mask_sum (lam : Fin 5 → ℕ) :
    antisym 5 lam =
      ∑ s : Fin 10 → Bool, X none ^ maskCard s * altPoly5 (fun i => lam i + maskDeg s i) := by
  classical
  unfold antisym num
  rw [prod_edges_eq, prod_edges_expand]
  have hmul : ∀ σ : Equiv.Perm (Fin 5),
      rename (Option.map σ)
        ((∏ i : Fin 5, (X (some i) : R5) ^ lam i) *
          ∑ s : Fin 10 → Bool, (X none : R5) ^ maskCard s * ∏ i : Fin 5, (X (some i) : R5) ^ maskDeg s i) =
      ∑ s : Fin 10 → Bool,
        (X none : R5) ^ maskCard s * ∏ i : Fin 5, (X (some (σ i)) : R5) ^ (lam i + maskDeg s i) := by
    intro σ
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, map_mul, map_pow, rename_X, map_prod, map_prod]
    simp only [Option.map_none, Option.map_some, map_pow, rename_X]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm
  simp_rw [hmul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold altPoly5
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm]

/-! ### Part 3: Exact degree-sequence counts via 10-step 5-ary Trie DP -/

private inductive T5 (α : Type) where
  | empty : T5 α
  | node : α → α → α → α → α → T5 α

private def T5.get {α : Type} (defVal : α) : T5 α → ℕ → α
  | .empty, _ => defVal
  | .node a0 _ _ _ _, 0 => a0
  | .node _ a1 _ _ _, 1 => a1
  | .node _ _ a2 _ _, 2 => a2
  | .node _ _ _ a3 _, 3 => a3
  | .node _ _ _ _ a4, 4 => a4
  | .node _ _ _ _ _, _ => defVal

private def T5.add {α : Type} (f : α → α → α) : T5 α → T5 α → T5 α
  | .empty, b => b
  | a, .empty => a
  | .node a0 a1 a2 a3 a4, .node b0 b1 b2 b3 b4 =>
    .node (f a0 b0) (f a1 b1) (f a2 b2) (f a3 b3) (f a4 b4)

private def T5.shift {α : Type} (defVal : α) : T5 α → T5 α
  | .empty => .empty
  | .node a0 a1 a2 a3 _ => .node defVal a0 a1 a2 a3

private def T5.map {α : Type} (f : α → α) : T5 α → T5 α
  | .empty => .empty
  | .node a0 a1 a2 a3 a4 => .node (f a0) (f a1) (f a2) (f a3) (f a4)

private lemma T5.get_add {α : Type} (defVal : α) (f : α → α → α)
    (hl : ∀ x, f defVal x = x) (hr : ∀ x, f x defVal = x)
    (a b : T5 α) (i : ℕ) :
    (a.add f b).get defVal i = f (a.get defVal i) (b.get defVal i) := by
  cases a with
  | empty => simp [T5.add, T5.get, hl]
  | node a0 a1 a2 a3 a4 =>
    cases b with
    | empty => simp [T5.add, T5.get, hr]
    | node b0 b1 b2 b3 b4 =>
      match i with
      | 0 | 1 | 2 | 3 | 4 => rfl
      | n + 5 => simp [T5.add, T5.get, hl]

private lemma T5.get_map {α : Type} (defVal : α) (f : α → α) (hf : f defVal = defVal)
    (a : T5 α) (i : ℕ) :
    (a.map f).get defVal i = f (a.get defVal i) := by
  cases a with
  | empty => simp [T5.map, T5.get, hf]
  | node a0 a1 a2 a3 a4 =>
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | n + 5 => simp [T5.map, T5.get, hf]

private lemma T5.get_shift {α : Type} (defVal : α) (a : T5 α) {i : ℕ} (hi : i ≤ 4) :
    (a.shift defVal).get defVal i = if i = 0 then defVal else a.get defVal (i - 1) := by
  cases a with
  | empty => simp [T5.shift, T5.get]
  | node a0 a1 a2 a3 a4 =>
    interval_cases i <;> rfl

private abbrev T5_1 := T5 ℕ
private abbrev T5_2 := T5 T5_1
private abbrev T5_3 := T5 T5_2
private abbrev T5_4 := T5 T5_3
private abbrev DegMap := T5 T5_4

private def add1 (a b : T5_1) : T5_1 := T5.add (· + ·) a b
private def add2 (a b : T5_2) : T5_2 := T5.add add1 a b
private def add3 (a b : T5_3) : T5_3 := T5.add add2 a b
private def add4 (a b : T5_4) : T5_4 := T5.add add3 a b
private def dmAdd (a b : DegMap) : DegMap := T5.add add4 a b

private def dmGet (m : DegMap) (d0 d1 d2 d3 d4 : ℕ) : ℕ :=
  ((((m.get .empty d0).get .empty d1).get .empty d2).get .empty d3).get 0 d4

private def dmShift (v : ℕ) (m : DegMap) : DegMap :=
  match v with
  | 0 => m.shift .empty
  | 1 => m.map (T5.shift .empty)
  | 2 => m.map (T5.map (T5.shift .empty))
  | 3 => m.map (T5.map (T5.map (T5.shift .empty)))
  | _ => m.map (T5.map (T5.map (T5.map (T5.shift 0))))

private lemma dmGet_empty (d0 d1 d2 d3 d4 : ℕ) : dmGet .empty d0 d1 d2 d3 d4 = 0 := rfl

private lemma dmGet_add (a b : DegMap) (d0 d1 d2 d3 d4 : ℕ) :
    dmGet (dmAdd a b) d0 d1 d2 d3 d4 = dmGet a d0 d1 d2 d3 d4 + dmGet b d0 d1 d2 d3 d4 := by
  have h4 : (dmAdd a b).get .empty d0 = add4 (a.get .empty d0) (b.get .empty d0) :=
    T5.get_add .empty add4 (fun _ => rfl) (fun x => by cases x <;> rfl) a b d0
  have h3 : ∀ x y : T5_4, (add4 x y).get .empty d1 = add3 (x.get .empty d1) (y.get .empty d1) :=
    fun x y => T5.get_add .empty add3 (fun _ => rfl) (fun z => by cases z <;> rfl) x y d1
  have h2 : ∀ x y : T5_3, (add3 x y).get .empty d2 = add2 (x.get .empty d2) (y.get .empty d2) :=
    fun x y => T5.get_add .empty add2 (fun _ => rfl) (fun z => by cases z <;> rfl) x y d2
  have h1 : ∀ x y : T5_2, (add2 x y).get .empty d3 = add1 (x.get .empty d3) (y.get .empty d3) :=
    fun x y => T5.get_add .empty add1 (fun _ => rfl) (fun z => by cases z <;> rfl) x y d3
  have h0 : ∀ x y : T5_1, (add1 x y).get 0 d4 = x.get 0 d4 + y.get 0 d4 :=
    fun x y => T5.get_add 0 (· + ·) Nat.zero_add Nat.add_zero x y d4
  unfold dmGet
  rw [h4, h3, h2, h1, h0]

private lemma dmGet_shift (v : Fin 5) (m : DegMap) (d : Fin 5 → ℕ) (hd : ∀ i, d i ≤ 4) :
    dmGet (dmShift v.val m) (d 0) (d 1) (d 2) (d 3) (d 4) =
      if d v = 0 then 0
      else dmGet m
        (if v = 0 then d 0 - 1 else d 0)
        (if v = 1 then d 1 - 1 else d 1)
        (if v = 2 then d 2 - 1 else d 2)
        (if v = 3 then d 3 - 1 else d 3)
        (if v = 4 then d 4 - 1 else d 4) := by
  fin_cases v
  · change dmGet (m.shift (T5.empty : T5_4)) _ _ _ _ _ = _
    unfold dmGet; rw [T5.get_shift (T5.empty : T5_4) m (hd 0)]
    by_cases h0 : d 0 = 0
    · simp [h0, T5.get]
    · simp [h0]
  · change dmGet (m.map (T5.shift (T5.empty : T5_3))) _ _ _ _ _ = _
    unfold dmGet
    rw [T5.get_map (T5.empty : T5_4) (T5.shift (T5.empty : T5_3)) rfl m (d 0),
      T5.get_shift (T5.empty : T5_3) (m.get .empty (d 0)) (hd 1)]
    by_cases h1 : d 1 = 0
    · simp [h1, T5.get]
    · simp [h1]
  · change dmGet (m.map (T5.map (T5.shift (T5.empty : T5_2)))) _ _ _ _ _ = _
    unfold dmGet
    rw [T5.get_map (T5.empty : T5_4) _ rfl m (d 0),
      T5.get_map (T5.empty : T5_3) (T5.shift (T5.empty : T5_2)) rfl _ (d 1),
      T5.get_shift (T5.empty : T5_2) _ (hd 2)]
    by_cases h2 : d 2 = 0
    · simp [h2, T5.get]
    · simp [h2]
  · change dmGet (m.map (T5.map (T5.map (T5.shift (T5.empty : T5_1))))) _ _ _ _ _ = _
    unfold dmGet
    rw [T5.get_map (T5.empty : T5_4) _ rfl m (d 0),
      T5.get_map (T5.empty : T5_3) _ rfl _ (d 1),
      T5.get_map (T5.empty : T5_2) (T5.shift (T5.empty : T5_1)) rfl _ (d 2),
      T5.get_shift (T5.empty : T5_1) _ (hd 3)]
    by_cases h3 : d 3 = 0
    · simp [h3, T5.get]
    · simp [h3]
  · change dmGet (m.map (T5.map (T5.map (T5.map (T5.shift 0))))) _ _ _ _ _ = _
    unfold dmGet
    rw [T5.get_map (T5.empty : T5_4) _ rfl m (d 0),
      T5.get_map (T5.empty : T5_3) _ rfl _ (d 1),
      T5.get_map (T5.empty : T5_2) _ rfl _ (d 2),
      T5.get_map (T5.empty : T5_1) (T5.shift 0) rfl _ (d 3),
      T5.get_shift 0 _ (hd 4)]
    by_cases h4 : d 4 = 0
    · simp [h4]
    · simp [h4]

private def dmZero : DegMap :=
  .node (.node (.node (.node (.node 1 0 0 0 0) .empty .empty .empty .empty) .empty .empty .empty .empty) .empty .empty .empty .empty) .empty .empty .empty .empty

private lemma dmGet_zero_nat (a0 a1 a2 a3 a4 : ℕ) :
    dmGet dmZero a0 a1 a2 a3 a4 = if a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 then 1 else 0 := by
  have hget_succ : ∀ {α : Type} (defVal : α) (x : α) (n : ℕ),
      T5.get defVal (.node x defVal defVal defVal defVal) (n + 1) = defVal := fun _ _ n => by
    match n with | 0 | 1 | 2 | 3 => rfl | _ + 4 => rfl
  cases a0 with
  | succ n =>
    simp only [Nat.succ_ne_zero, false_and, ↓reduceIte, dmGet, dmZero]
    rw [hget_succ]; rfl
  | zero =>
    cases a1 with
    | succ n =>
      simp only [Nat.succ_ne_zero, false_and, and_false, ↓reduceIte, dmGet, dmZero]
      change (((T5.get (T5.empty : T5_3) (.node (.node (.node (.node 1 0 0 0 0) .empty .empty .empty .empty) .empty .empty .empty .empty) .empty .empty .empty .empty) (n + 1)).get .empty a2).get .empty a3).get 0 a4 = 0
      rw [hget_succ]; rfl
    | zero =>
      cases a2 with
      | succ n =>
        simp only [Nat.succ_ne_zero, false_and, and_false, ↓reduceIte, dmGet, dmZero]
        change ((T5.get (T5.empty : T5_2) (.node (.node (.node 1 0 0 0 0) .empty .empty .empty .empty) .empty .empty .empty .empty) (n + 1)).get .empty a3).get 0 a4 = 0
        rw [hget_succ]; rfl
      | zero =>
        cases a3 with
        | succ n =>
          simp only [Nat.succ_ne_zero, false_and, and_false, ↓reduceIte, dmGet, dmZero]
          change (T5.get (T5.empty : T5_1) (.node (.node 1 0 0 0 0) .empty .empty .empty .empty) (n + 1)).get 0 a4 = 0
          rw [hget_succ]; rfl
        | zero =>
          cases a4 with
          | zero => rfl
          | succ n =>
            simp only [Nat.succ_ne_zero, and_false, ↓reduceIte, dmGet, dmZero]
            exact hget_succ 0 1 n

private lemma dmGet_zero (d : Fin 5 → ℕ) :
    dmGet dmZero (d 0) (d 1) (d 2) (d 3) (d 4) = if ∀ i : Fin 5, d i = 0 then 1 else 0 := by
  rw [dmGet_zero_nat]
  have hiff : (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 ∧ d 3 = 0 ∧ d 4 = 0) ↔ (∀ i : Fin 5, d i = 0) := by
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  simp [hiff]

private structure K11 where
  k0 : DegMap
  k1 : DegMap
  k2 : DegMap
  k3 : DegMap
  k4 : DegMap
  k5 : DegMap
  k6 : DegMap
  k7 : DegMap
  k8 : DegMap
  k9 : DegMap
  k10 : DegMap

private def K11.init : K11 :=
  ⟨dmZero,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty,.empty⟩

private def K11.get (m : K11) : ℕ → DegMap
  | 0 => m.k0 | 1 => m.k1 | 2 => m.k2 | 3 => m.k3 | 4 => m.k4 | 5 => m.k5
  | 6 => m.k6 | 7 => m.k7 | 8 => m.k8 | 9 => m.k9 | 10 => m.k10 | _ => .empty

private def K11.step (a b : ℕ) (m : K11) : K11 :=
  let sA := dmShift a
  let sB := dmShift b
  { k0  := sA m.k0
    k1  := dmAdd (sA m.k1) (sB m.k0)
    k2  := dmAdd (sA m.k2) (sB m.k1)
    k3  := dmAdd (sA m.k3) (sB m.k2)
    k4  := dmAdd (sA m.k4) (sB m.k3)
    k5  := dmAdd (sA m.k5) (sB m.k4)
    k6  := dmAdd (sA m.k6) (sB m.k5)
    k7  := dmAdd (sA m.k7) (sB m.k6)
    k8  := dmAdd (sA m.k8) (sB m.k7)
    k9  := dmAdd (sA m.k9) (sB m.k8)
    k10 := dmAdd (sA m.k10) (sB m.k9) }

private lemma K11.get_step (a b : Fin 5) (m : K11) {k : ℕ} (hk : k ≤ 10)
    (d : Fin 5 → ℕ) :
    dmGet ((K11.step a.val b.val m).get k) (d 0) (d 1) (d 2) (d 3) (d 4) =
      dmGet (dmShift a.val (m.get k)) (d 0) (d 1) (d 2) (d 3) (d 4) +
        if k = 0 then 0 else dmGet (dmShift b.val (m.get (k - 1))) (d 0) (d 1) (d 2) (d 3) (d 4) := by
  interval_cases k <;> simp [K11.step, K11.get, dmGet_add]

private def dpOfList : List (Fin 5 × Fin 5) → K11
  | [] => K11.init
  | (a, b) :: rest => K11.step a.val b.val (dpOfList rest)

private def listCard (n : ℕ) (s : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun e : Fin n => s e = true).card

private def listDeg (l : List (Fin 5 × Fin 5)) (s : Fin l.length → Bool) (i : Fin 5) : ℕ :=
  (Finset.univ.filter fun e : Fin l.length =>
    (s e = false ∧ (l.get e).1 = i) ∨ (s e = true ∧ (l.get e).2 = i)).card

private def listDegCount (l : List (Fin 5 × Fin 5)) (k : ℕ) (d : Fin 5 → ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin l.length → Bool)).filter fun s =>
    listCard l.length s = k ∧ listDeg l s = d).card

private lemma listCard_cons (n : ℕ) (c : Bool) (t : Fin n → Bool) :
    listCard (n + 1) (Fin.cons c t) = (if c = true then 1 else 0) + listCard n t := by
  unfold listCard
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

private lemma listDeg_cons (a b : Fin 5) (rest : List (Fin 5 × Fin 5))
    (c : Bool) (t : Fin rest.length → Bool) (i : Fin 5) :
    listDeg ((a, b) :: rest) (Fin.cons c t) i =
      (if (c = false ∧ a = i) ∨ (c = true ∧ b = i) then 1 else 0) + listDeg rest t i := by
  unfold listDeg
  rw [Finset.card_filter, Finset.card_filter]
  let f : Fin (rest.length + 1) → Bool := Fin.cons c t
  change (∑ e : Fin (rest.length + 1),
      if (f e = false ∧ (((a, b) :: rest).get e).1 = i) ∨
         (f e = true ∧ (((a, b) :: rest).get e).2 = i) then 1 else 0) = _
  rw [Fin.sum_univ_succ]
  simp [f, Fin.cons_zero, Fin.cons_succ]

private lemma dpOfList_correct (l : List (Fin 5 × Fin 5)) :
    ∀ k ≤ 10, ∀ d : Fin 5 → ℕ, (∀ i, d i ≤ 4) →
      dmGet ((dpOfList l).get k) (d 0) (d 1) (d 2) (d 3) (d 4) = listDegCount l k d := by
  induction l with
  | nil =>
    intro k hk d _
    unfold dpOfList listDegCount
    dsimp only [List.length_nil]
    have hcard_nil : ∀ s : Fin 0 → Bool, listCard 0 s = 0 ∧ listDeg [] s = fun _ => 0 := by
      intro s; exact ⟨by simp [listCard], funext fun i => by simp [listDeg]⟩
    by_cases hk0 : k = 0
    · subst hk0
      simp only [K11.init, K11.get]
      rw [dmGet_zero d]
      by_cases hd0 : ∀ i : Fin 5, d i = 0
      · rw [if_pos hd0]
        have hEq : (Finset.univ.filter fun s : Fin 0 → Bool =>
            listCard 0 s = 0 ∧ listDeg [] s = d) = Finset.univ := by
          ext s; simp [(hcard_nil s).1, (hcard_nil s).2, funext hd0]
        rw [hEq]; simp
      · rw [if_neg hd0]
        have hEq : (Finset.univ.filter fun s : Fin 0 → Bool =>
            listCard 0 s = 0 ∧ listDeg [] s = d) = ∅ := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro ⟨_, hdeg⟩
          rw [(hcard_nil s).2] at hdeg
          exact hd0 fun i => (congrFun hdeg i).symm
        rw [hEq]; simp
    · have hget : K11.init.get k = .empty := by interval_cases k <;> first | contradiction | rfl
      rw [hget, dmGet_empty]
      have hEq : (Finset.univ.filter fun s : Fin 0 → Bool =>
          listCard 0 s = k ∧ listDeg [] s = d) = ∅ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro ⟨hc, _⟩; rw [(hcard_nil s).1] at hc; exact hk0 hc.symm
      rw [hEq]; simp
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    intro k hk d hd
    dsimp only [dpOfList]
    rw [K11.get_step a b _ hk d, dmGet_shift a _ d hd]
    let S := (Finset.univ : Finset (Fin (rest.length + 1) → Bool)).filter fun s =>
      listCard (rest.length + 1) s = k ∧ listDeg ((a, b) :: rest) s = d
    let S0 := S.filter fun s => s 0 = false
    let S1 := S.filter fun s => s 0 = true
    have hsplit : listDegCount ((a, b) :: rest) k d = S0.card + S1.card := by
      change S.card = S0.card + S1.card
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro s h0 h1
        have h0' := (Finset.mem_filter.mp h0).2
        have h1' := (Finset.mem_filter.mp h1).2
        simp [h0'] at h1'
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext s
      simp only [Finset.mem_union, Finset.mem_filter, S0, S1]
      cases h : s 0 <;> simp
    rw [hsplit]
    congr 1
    · by_cases hda : d a = 0
      · rw [if_pos hda]
        symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro s hs
        have hsS := (Finset.mem_filter.mp hs).1
        have hs0 := (Finset.mem_filter.mp hs).2
        have hdeg := (Finset.mem_filter.mp hsS).2.2
        have hseq : s = Fin.cons false (fun e => s e.succ) := by
          ext e; refine Fin.cases (by simp [hs0]) (fun j => by simp) e
        have hval := congrFun hdeg a
        rw [hseq, listDeg_cons] at hval
        simp at hval; omega
      · rw [if_neg hda]
        let d' : Fin 5 → ℕ := fun i => if i = a then d a - 1 else d i
        have hd' : ∀ i, d' i ≤ 4 := fun i => by
          dsimp [d']; split_ifs with h
          · have := hd a; omega
          · exact hd i
        have harg : dmGet ((dpOfList rest).get k)
            (if a = 0 then d 0 - 1 else d 0) (if a = 1 then d 1 - 1 else d 1)
            (if a = 2 then d 2 - 1 else d 2) (if a = 3 then d 3 - 1 else d 3)
            (if a = 4 then d 4 - 1 else d 4) =
            dmGet ((dpOfList rest).get k) (d' 0) (d' 1) (d' 2) (d' 3) (d' 4) := by
          fin_cases a <;> simp [d']
        rw [harg, ih k hk d' hd']
        unfold listDegCount
        refine Finset.card_bij (fun t _ => Fin.cons false t) ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S0, S, Fin.cons_zero]
          refine ⟨⟨?_, ?_⟩, trivial⟩
          · rw [listCard_cons]; simpa using ht.1
          · ext i
            rw [listDeg_cons, ht.2]
            dsimp [d']
            by_cases hia : i = a
            · subst hia; simp; omega
            · simp [hia, Ne.symm hia]
        · intro t₁ _ t₂ _ h
          ext e
          have := congrFun h e.succ
          simpa [Fin.cons_succ] using this
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S0, S] at hs
          have hseq : Fin.cons false (fun e => s e.succ) = s := by
            ext e; refine Fin.cases (by simp [hs.2]) (fun j => by simp) e
          refine ⟨fun e => s e.succ, ?_, hseq⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hc := hs.1.1; rw [← hseq, listCard_cons] at hc
          have hdeg := hs.1.2
          refine ⟨by simpa using hc, ?_⟩
          ext i
          have hi := congrFun hdeg i
          rw [← hseq, listDeg_cons] at hi
          dsimp [d']
          by_cases hia : i = a
          · subst hia
            simp only [↓reduceIte, true_and, Bool.false_eq_true, false_and, or_false] at hi ⊢
            omega
          · simp only [hia, ↓reduceIte, Ne.symm hia, and_false, Bool.false_eq_true, false_and, or_self, zero_add] at hi ⊢
            exact hi
    · by_cases hk0 : k = 0
      · rw [if_pos hk0]
        symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro s hs
        have hsS := (Finset.mem_filter.mp hs).1
        have hs0 := (Finset.mem_filter.mp hs).2
        have hc := (Finset.mem_filter.mp hsS).2.1
        have hseq : s = Fin.cons true (fun e => s e.succ) := by
          ext e; refine Fin.cases (by simp [hs0]) (fun j => by simp) e
        rw [hseq, listCard_cons] at hc
        simp at hc; omega
      · rw [if_neg hk0, dmGet_shift b _ d hd]
        by_cases hdb : d b = 0
        · rw [if_pos hdb]
          symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro s hs
          have hsS := (Finset.mem_filter.mp hs).1
          have hs0 := (Finset.mem_filter.mp hs).2
          have hdeg := (Finset.mem_filter.mp hsS).2.2
          have hseq : s = Fin.cons true (fun e => s e.succ) := by
            ext e; refine Fin.cases (by simp [hs0]) (fun j => by simp) e
          have hval := congrFun hdeg b
          rw [hseq, listDeg_cons] at hval
          simp at hval; omega
        · rw [if_neg hdb]
          let d' : Fin 5 → ℕ := fun i => if i = b then d b - 1 else d i
          have hd' : ∀ i, d' i ≤ 4 := fun i => by
            dsimp [d']; split_ifs with h
            · have := hd b; omega
            · exact hd i
          have harg : dmGet ((dpOfList rest).get (k - 1))
              (if b = 0 then d 0 - 1 else d 0) (if b = 1 then d 1 - 1 else d 1)
              (if b = 2 then d 2 - 1 else d 2) (if b = 3 then d 3 - 1 else d 3)
              (if b = 4 then d 4 - 1 else d 4) =
              dmGet ((dpOfList rest).get (k - 1)) (d' 0) (d' 1) (d' 2) (d' 3) (d' 4) := by
            fin_cases b <;> simp [d']
          rw [harg, ih (k - 1) (by omega) d' hd']
          unfold listDegCount
          refine Finset.card_bij (fun t _ => Fin.cons true t) ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, S, Fin.cons_zero]
            refine ⟨⟨?_, ?_⟩, trivial⟩
            · rw [listCard_cons]; simp [ht.1]; omega
            · ext i
              rw [listDeg_cons, ht.2]
              dsimp [d']
              by_cases hib : i = b
              · subst hib; simp; omega
              · simp [hib, Ne.symm hib]
          · intro t₁ _ t₂ _ h
            ext e
            have := congrFun h e.succ
            simpa [Fin.cons_succ] using this
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, S] at hs
            have hseq : Fin.cons true (fun e => s e.succ) = s := by
              ext e; refine Fin.cases (by simp [hs.2]) (fun j => by simp) e
            refine ⟨fun e => s e.succ, ?_, hseq⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hc := hs.1.1; rw [← hseq, listCard_cons] at hc
            have hdeg := hs.1.2
            refine ⟨by simp at hc; omega, ?_⟩
            ext i
            have hi := congrFun hdeg i
            rw [← hseq, listDeg_cons] at hi
            dsimp [d']
            by_cases hib : i = b
            · subst hib
              simp only [↓reduceIte, Bool.true_eq_false, false_and, true_and, false_or] at hi ⊢
              omega
            · simp only [hib, ↓reduceIte, Bool.true_eq_false, false_and, Ne.symm hib, and_false, or_self, zero_add] at hi ⊢
              exact hi

private def degCount (k : ℕ) (d : Fin 5 → ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 10 → Bool)).filter fun s => maskCard s = k ∧ maskDeg s = d).card

private lemma edgeList_len : edgeList.length = 10 := rfl

private lemma edgeList_get_eq (e : Fin 10) : edgeList.get (Fin.cast edgeList_len.symm e) = edgeFn e := by
  fin_cases e <;> rfl

private lemma degCount_eq_dp (k : ℕ) (hk : k ≤ 10) (d : Fin 5 → ℕ) (hd : ∀ i, d i ≤ 4) :
    degCount k d = dmGet ((dpOfList edgeList).get k) (d 0) (d 1) (d 2) (d 3) (d 4) := by
  rw [dpOfList_correct edgeList k hk d hd]
  unfold degCount listDegCount
  let φ : (Fin 10 → Bool) → (Fin edgeList.length → Bool) := fun s e => s (Fin.cast edgeList_len e)
  let ψ : (Fin edgeList.length → Bool) → (Fin 10 → Bool) := fun s e => s (Fin.cast edgeList_len.symm e)
  have hcard_eq : ∀ s : Fin 10 → Bool, listCard edgeList.length (φ s) = maskCard s := fun s => by
    unfold listCard maskCard
    refine Finset.card_bij (fun e _ => Fin.cast edgeList_len e)
      (fun e he => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at he ⊢; exact he)
      (fun a _ b _ h => Fin.ext (congrArg Fin.val h))
      (fun e he => ⟨Fin.cast edgeList_len.symm e, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at he ⊢; exact he, rfl⟩)
  have hdeg_eq : ∀ s : Fin 10 → Bool, listDeg edgeList (φ s) = maskDeg s := fun s => by
    ext i
    unfold listDeg maskDeg
    refine Finset.card_bij (fun e _ => Fin.cast edgeList_len e) ?_
      (fun a _ b _ h => Fin.ext (congrArg Fin.val h)) ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at he ⊢
      have hget : edgeList.get e = edgeFn (Fin.cast edgeList_len e) := by
        simpa using edgeList_get_eq (Fin.cast edgeList_len e)
      rwa [← hget]
    · intro e he
      refine ⟨Fin.cast edgeList_len.symm e, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at he ⊢
      rwa [edgeList_get_eq e]
  refine Finset.card_bij (fun s _ => φ s) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨(hcard_eq s).trans hs.1, (hdeg_eq s).trans hs.2⟩
  · intro s₁ _ s₂ _ h
    ext e
    exact congrFun h (Fin.cast edgeList_len.symm e)
  · intro t ht
    refine ⟨ψ t, ?_, by ext e; rfl⟩
    have hφψ : φ (ψ t) = t := by ext e; rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rw [← hcard_eq (ψ t), ← hdeg_eq (ψ t), hφψ]
    exact ht

private def dm_0 : DegMap := (.node .empty .empty .empty .empty (.node .empty .empty .empty (.node .empty .empty (.node .empty (.node 1 0 0 0 0) .empty .empty .empty) .empty .empty) .empty))
private def dm_1 : DegMap := (.node .empty .empty .empty (.node .empty .empty .empty (.node .empty .empty (.node .empty (.node 0 1 0 0 0) (.node 1 0 0 0 0) .empty .empty) (.node .empty (.node 1 0 0 0 0) .empty .empty .empty) .empty) (.node .empty .empty (.node .empty (.node 1 0 0 0 0) .empty .empty .empty) .empty .empty)) (.node .empty .empty (.node .empty .empty (.node .empty (.node 0 1 0 0 0) (.node 1 0 0 0 0) .empty .empty) (.node .empty (.node 1 0 0 0 0) .empty .empty .empty) .empty) (.node .empty (.node .empty (.node 0 1 0 0 0) (.node 1 0 0 0 0) .empty .empty) (.node (.node 0 1 0 0 0) .empty .empty .empty .empty) .empty .empty) .empty))
private def dm_2 : DegMap := (.node .empty .empty (.node .empty .empty .empty (.node .empty .empty (.node .empty .empty (.node 0 1 0 0 0) .empty .empty) (.node .empty (.node 0 1 0 0 0) (.node 1 0 0 0 0) .empty .empty) .empty) (.node .empty .empty (.node .empty (.node 0 1 0 0 0) (.node 1 0 0 0 0) .empty .empty) (.node .empty (.node 1 0 0 0 0) .empty .empty .empty) .empty)) (.node .empty .empty (.node .empty .empty (.node .empty (.node 0 0 1 0 0) (.node 0 2 0 0 0) (.node 1 0 0 0 0) .empty) (.node .empty (.node 0 2 0 0 0) (.node 2 0 0 0 0) .empty .empty) (.node .empty (.node 1 0 0 0 0) .empty .empty .empty)) (.node .empty (.node .empty (.node 0 0 1 0 0) (.node 0 2 0 0 0) (.node 1 0 0 0 0) .empty) (.node (.node 0 0 1 0 0) (.node 0 3 0 0 0) (.node 2 0 0 0 0) .empty .empty) (.node (.node 0 1 0 0 0) (.node 1 0 0 0 0) .empty .empty .empty) .empty) (.node .empty (.node .empty (.node 0 1 0 0 0) (.node 1 0 0 0 0) .empty .empty) (.node (.node 0 1 0 0 0) .empty .empty .empty .empty) .empty .empty)) (.node .empty (.node .empty .empty (.node .empty .empty (.node 0 1 0 0 0) .empty .empty) (.node .empty (.node 0 1 0 0 0) (.node 1 0 0 0 0) .empty .empty) .empty) (.node .empty (.node .empty (.node 0 0 1 0 0) (.node 0 2 0 0 0) (.node 1 0 0 0 0) .empty) (.node (.node 0 0 1 0 0) (.node 0 2 0 0 0) (.node 1 0 0 0 0) .empty .empty) (.node (.node 0 1 0 0 0) .empty .empty .empty .empty) .empty) (.node (.node .empty .empty (.node 0 1 0 0 0) .empty .empty) (.node (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty .empty .empty) .empty .empty .empty) .empty))
private def dm_3 : DegMap := (.node .empty (.node .empty .empty .empty (.node .empty .empty .empty (.node .empty .empty (.node 0 1 0 0 0) .empty .empty) .empty) (.node .empty .empty (.node .empty .empty (.node 0 1 0 0 0) .empty .empty) (.node .empty (.node 0 1 0 0 0) (.node 1 0 0 0 0) .empty .empty) .empty)) (.node .empty .empty (.node .empty .empty (.node .empty .empty (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty) (.node .empty (.node 0 0 1 0 0) (.node 0 3 0 0 0) (.node 1 0 0 0 0) .empty) (.node .empty (.node 0 1 0 0 0) (.node 1 0 0 0 0) .empty .empty)) (.node .empty (.node .empty .empty (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty) (.node .empty (.node 0 0 3 0 0) (.node 0 4 0 0 0) (.node 2 0 0 0 0) .empty) (.node (.node 0 0 1 0 0) (.node 0 3 0 0 0) (.node 2 0 0 0 0) .empty .empty) (.node .empty (.node 1 0 0 0 0) .empty .empty .empty)) (.node .empty (.node .empty (.node 0 0 1 0 0) (.node 0 2 0 0 0) (.node 1 0 0 0 0) .empty) (.node (.node 0 0 1 0 0) (.node 0 2 0 0 0) (.node 1 0 0 0 0) .empty .empty) (.node (.node 0 1 0 0 0) .empty .empty .empty .empty) .empty)) (.node .empty (.node .empty .empty (.node .empty .empty (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty) (.node .empty (.node 0 0 1 0 0) (.node 0 3 0 0 0) (.node 1 0 0 0 0) .empty) (.node .empty (.node 0 1 0 0 0) (.node 1 0 0 0 0) .empty .empty)) (.node .empty (.node .empty (.node 0 0 0 1 0) (.node 0 0 3 0 0) (.node 0 3 0 0 0) (.node 1 0 0 0 0)) (.node (.node 0 0 0 1 0) (.node 0 0 4 0 0) (.node 0 6 0 0 0) (.node 2 0 0 0 0) .empty) (.node (.node 0 0 2 0 0) (.node 0 4 0 0 0) (.node 2 0 0 0 0) .empty .empty) (.node (.node 0 1 0 0 0) .empty .empty .empty .empty)) (.node (.node .empty .empty (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty) (.node (.node 0 0 0 1 0) (.node 0 0 3 0 0) (.node 0 4 0 0 0) (.node 1 0 0 0 0) .empty) (.node (.node 0 0 2 0 0) (.node 0 3 0 0 0) (.node 1 0 0 0 0) .empty .empty) (.node (.node 0 1 0 0 0) .empty .empty .empty .empty) .empty) (.node (.node .empty .empty (.node 0 1 0 0 0) .empty .empty) (.node (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty .empty .empty) .empty .empty .empty)) (.node (.node .empty .empty .empty (.node .empty .empty (.node 0 1 0 0 0) .empty .empty) .empty) (.node .empty (.node .empty .empty (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty) (.node .empty (.node 0 0 2 0 0) (.node 0 2 0 0 0) (.node 1 0 0 0 0) .empty) (.node (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty .empty .empty) .empty) (.node (.node .empty .empty (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty) (.node (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 2 0 0 0) .empty .empty) (.node (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty .empty .empty) .empty .empty) (.node (.node .empty (.node 0 0 1 0 0) .empty .empty .empty) .empty .empty .empty .empty) .empty))
private def dm_4 : DegMap := (.node (.node .empty .empty .empty .empty (.node .empty .empty .empty (.node .empty .empty (.node 0 1 0 0 0) .empty .empty) .empty)) (.node .empty .empty (.node .empty .empty .empty (.node .empty .empty (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty) (.node .empty .empty (.node 0 1 0 0 0) .empty .empty)) (.node .empty .empty (.node .empty .empty (.node 0 0 2 0 0) (.node 0 2 0 0 0) .empty) (.node .empty (.node 0 0 2 0 0) (.node 0 3 0 0 0) (.node 1 0 0 0 0) .empty) (.node .empty (.node 0 1 0 0 0) (.node 1 0 0 0 0) .empty .empty)) (.node .empty (.node .empty .empty (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty) (.node .empty (.node 0 0 2 0 0) (.node 0 2 0 0 0) (.node 1 0 0 0 0) .empty) (.node (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty .empty .empty) .empty)) (.node .empty (.node .empty .empty (.node .empty .empty .empty (.node 0 0 1 0 0) .empty) (.node .empty .empty (.node 0 0 2 0 0) (.node 0 2 0 0 0) .empty) (.node .empty (.node 0 0 1 0 0) (.node 0 2 0 0 0) (.node 1 0 0 0 0) .empty)) (.node .empty (.node .empty .empty (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0)) (.node .empty (.node 0 0 0 2 0) (.node 0 0 6 0 0) (.node 0 5 0 0 0) (.node 1 0 0 0 0)) (.node (.node 0 0 0 1 0) (.node 0 0 5 0 0) (.node 0 6 0 0 0) (.node 2 0 0 0 0) .empty) (.node (.node 0 0 1 0 0) (.node 0 2 0 0 0) (.node 1 0 0 0 0) .empty .empty)) (.node (.node .empty .empty .empty (.node 0 0 1 0 0) .empty) (.node .empty (.node 0 0 0 2 0) (.node 0 0 5 0 0) (.node 0 4 0 0 0) (.node 1 0 0 0 0)) (.node (.node 0 0 0 2 0) (.node 0 0 6 0 0) (.node 0 6 0 0 0) (.node 2 0 0 0 0) .empty) (.node (.node 0 0 2 0 0) (.node 0 3 0 0 0) (.node 1 0 0 0 0) .empty .empty) (.node (.node 0 1 0 0 0) .empty .empty .empty .empty)) (.node (.node .empty .empty (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty) (.node (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 2 0 0 0) .empty .empty) (.node (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty .empty .empty) .empty .empty)) (.node (.node .empty .empty .empty (.node .empty .empty (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty) (.node .empty .empty (.node 0 1 0 0 0) .empty .empty)) (.node .empty (.node .empty .empty (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0)) (.node .empty (.node 0 0 0 2 0) (.node 0 0 5 0 0) (.node 0 4 0 0 0) (.node 1 0 0 0 0)) (.node (.node 0 0 0 1 0) (.node 0 0 4 0 0) (.node 0 4 0 0 0) (.node 1 0 0 0 0) .empty) (.node (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty .empty .empty)) (.node (.node .empty .empty (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0)) (.node (.node 0 0 0 0 1) (.node 0 0 0 3 0) (.node 0 0 6 0 0) (.node 0 4 0 0 0) .empty) (.node (.node 0 0 0 2 0) (.node 0 0 6 0 0) (.node 0 5 0 0 0) (.node 1 0 0 0 0) .empty) (.node (.node 0 0 2 0 0) (.node 0 2 0 0 0) .empty .empty .empty) .empty) (.node (.node .empty (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0) .empty) (.node (.node 0 0 0 1 0) (.node 0 0 3 0 0) (.node 0 2 0 0 0) .empty .empty) (.node (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty .empty .empty) .empty .empty) (.node (.node .empty (.node 0 0 1 0 0) .empty .empty .empty) .empty .empty .empty .empty)) (.node (.node .empty .empty (.node .empty .empty (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty) (.node .empty (.node 0 0 1 0 0) .empty .empty .empty) .empty) (.node (.node .empty .empty .empty (.node 0 0 1 0 0) .empty) (.node .empty (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0) .empty) (.node (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0) .empty .empty) .empty .empty) (.node (.node .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0) .empty .empty) (.node .empty (.node 0 0 1 0 0) .empty .empty .empty) .empty .empty .empty) .empty .empty))
private def dm_5 : DegMap := (.node (.node .empty .empty .empty (.node .empty .empty .empty (.node .empty .empty (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty) (.node .empty .empty (.node 0 1 0 0 0) .empty .empty)) (.node .empty .empty (.node .empty .empty (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty) (.node .empty (.node 0 0 1 0 0) .empty .empty .empty) .empty)) (.node .empty (.node .empty .empty .empty (.node .empty .empty .empty (.node 0 0 1 0 0) .empty) (.node .empty .empty (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty)) (.node .empty .empty (.node .empty .empty (.node 0 0 0 1 0) (.node 0 0 3 0 0) (.node 0 1 0 0 0)) (.node .empty (.node 0 0 0 1 0) (.node 0 0 4 0 0) (.node 0 3 0 0 0) .empty) (.node .empty (.node 0 0 2 0 0) (.node 0 2 0 0 0) (.node 1 0 0 0 0) .empty)) (.node .empty (.node .empty .empty (.node 0 0 0 1 0) (.node 0 0 3 0 0) (.node 0 1 0 0 0)) (.node .empty (.node 0 0 0 3 0) (.node 0 0 6 0 0) (.node 0 4 0 0 0) (.node 1 0 0 0 0)) (.node (.node 0 0 0 1 0) (.node 0 0 4 0 0) (.node 0 3 0 0 0) (.node 1 0 0 0 0) .empty) (.node (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty .empty .empty)) (.node (.node .empty .empty .empty (.node 0 0 1 0 0) .empty) (.node .empty (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0) .empty) (.node (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0) .empty .empty) .empty .empty)) (.node (.node .empty .empty .empty (.node .empty .empty .empty (.node 0 0 1 0 0) .empty) (.node .empty .empty (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty)) (.node .empty (.node .empty .empty .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0)) (.node .empty .empty (.node 0 0 0 3 0) (.node 0 0 4 0 0) (.node 0 2 0 0 0)) (.node .empty (.node 0 0 0 3 0) (.node 0 0 6 0 0) (.node 0 4 0 0 0) (.node 1 0 0 0 0)) (.node (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 2 0 0 0) .empty .empty)) (.node (.node .empty .empty .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0)) (.node .empty (.node 0 0 0 0 1) (.node 0 0 0 4 0) (.node 0 0 6 0 0) (.node 0 2 0 0 0)) (.node (.node 0 0 0 0 1) (.node 0 0 0 6 0) (.node 0 0 10 0 0) (.node 0 6 0 0 0) (.node 1 0 0 0 0)) (.node (.node 0 0 0 2 0) (.node 0 0 6 0 0) (.node 0 4 0 0 0) (.node 1 0 0 0 0) .empty) (.node (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty .empty .empty)) (.node (.node .empty .empty (.node 0 0 0 2 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0)) (.node (.node 0 0 0 0 1) (.node 0 0 0 4 0) (.node 0 0 6 0 0) (.node 0 3 0 0 0) .empty) (.node (.node 0 0 0 2 0) (.node 0 0 4 0 0) (.node 0 3 0 0 0) .empty .empty) (.node (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty .empty .empty) .empty) (.node (.node .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0) .empty .empty) (.node .empty (.node 0 0 1 0 0) .empty .empty .empty) .empty .empty .empty)) (.node (.node .empty .empty (.node .empty .empty (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0)) (.node .empty (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0) .empty) (.node .empty (.node 0 0 1 0 0) .empty .empty .empty)) (.node (.node .empty .empty .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0)) (.node .empty (.node 0 0 0 0 1) (.node 0 0 0 3 0) (.node 0 0 4 0 0) (.node 0 1 0 0 0)) (.node (.node 0 0 0 0 1) (.node 0 0 0 4 0) (.node 0 0 6 0 0) (.node 0 3 0 0 0) .empty) (.node (.node 0 0 0 1 0) (.node 0 0 3 0 0) (.node 0 1 0 0 0) .empty .empty) .empty) (.node (.node .empty (.node 0 0 0 0 1) (.node 0 0 0 2 0) (.node 0 0 2 0 0) .empty) (.node .empty (.node 0 0 0 3 0) (.node 0 0 4 0 0) (.node 0 1 0 0 0) .empty) (.node (.node 0 0 0 1 0) (.node 0 0 3 0 0) (.node 0 1 0 0 0) .empty .empty) .empty .empty) (.node (.node .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0) .empty .empty) (.node .empty (.node 0 0 1 0 0) .empty .empty .empty) .empty .empty .empty) .empty) (.node (.node .empty (.node .empty .empty .empty (.node 0 0 1 0 0) .empty) (.node .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0) .empty .empty) .empty .empty) (.node (.node .empty .empty (.node 0 0 0 1 0) .empty .empty) (.node .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0) .empty .empty) .empty .empty .empty) .empty .empty .empty))
private def dm_6 : DegMap := (.node (.node .empty .empty (.node .empty .empty .empty (.node .empty .empty .empty (.node 0 0 1 0 0) .empty) (.node .empty .empty (.node 0 0 1 0 0) (.node 0 1 0 0 0) .empty)) (.node .empty .empty (.node .empty .empty (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0)) (.node .empty (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0) .empty) (.node .empty (.node 0 0 1 0 0) .empty .empty .empty)) (.node .empty (.node .empty .empty .empty (.node 0 0 1 0 0) .empty) (.node .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0) .empty .empty) .empty .empty)) (.node (.node .empty .empty .empty .empty (.node .empty .empty .empty (.node 0 0 1 0 0) .empty)) (.node .empty .empty (.node .empty .empty .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0)) (.node .empty .empty (.node 0 0 0 2 0) (.node 0 0 3 0 0) (.node 0 1 0 0 0)) (.node .empty (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0) .empty)) (.node .empty (.node .empty .empty .empty (.node 0 0 0 2 0) (.node 0 0 2 0 0)) (.node .empty (.node 0 0 0 0 1) (.node 0 0 0 5 0) (.node 0 0 6 0 0) (.node 0 2 0 0 0)) (.node .empty (.node 0 0 0 4 0) (.node 0 0 6 0 0) (.node 0 3 0 0 0) (.node 1 0 0 0 0)) (.node (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0) .empty .empty)) (.node (.node .empty .empty .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0)) (.node .empty (.node 0 0 0 0 1) (.node 0 0 0 4 0) (.node 0 0 4 0 0) (.node 0 1 0 0 0)) (.node (.node 0 0 0 0 1) (.node 0 0 0 4 0) (.node 0 0 5 0 0) (.node 0 2 0 0 0) .empty) (.node (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0) .empty .empty) .empty) (.node (.node .empty .empty (.node 0 0 0 1 0) .empty .empty) (.node .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0) .empty .empty) .empty .empty .empty)) (.node (.node .empty .empty (.node .empty .empty .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0)) (.node .empty .empty (.node 0 0 0 2 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0)) (.node .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0) .empty .empty)) (.node (.node .empty .empty .empty .empty (.node 0 0 0 1 0)) (.node .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 3 0) (.node 0 0 2 0 0)) (.node .empty (.node 0 0 0 0 2) (.node 0 0 0 6 0) (.node 0 0 6 0 0) (.node 0 2 0 0 0)) (.node (.node 0 0 0 0 1) (.node 0 0 0 4 0) (.node 0 0 5 0 0) (.node 0 2 0 0 0) .empty) (.node .empty (.node 0 0 1 0 0) .empty .empty .empty)) (.node (.node .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 2 0) (.node 0 0 1 0 0)) (.node .empty (.node 0 0 0 0 2) (.node 0 0 0 6 0) (.node 0 0 5 0 0) (.node 0 1 0 0 0)) (.node (.node 0 0 0 0 1) (.node 0 0 0 5 0) (.node 0 0 6 0 0) (.node 0 2 0 0 0) .empty) (.node (.node 0 0 0 1 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0) .empty .empty) .empty) (.node (.node .empty (.node 0 0 0 0 1) (.node 0 0 0 2 0) (.node 0 0 1 0 0) .empty) (.node .empty (.node 0 0 0 2 0) (.node 0 0 2 0 0) .empty .empty) (.node .empty (.node 0 0 1 0 0) .empty .empty .empty) .empty .empty) .empty) (.node (.node .empty (.node .empty .empty .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0)) (.node .empty (.node 0 0 0 0 1) (.node 0 0 0 2 0) (.node 0 0 2 0 0) .empty) (.node .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0) .empty .empty) .empty) (.node (.node .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 1 0) .empty) (.node .empty (.node 0 0 0 0 1) (.node 0 0 0 3 0) (.node 0 0 2 0 0) .empty) (.node .empty (.node 0 0 0 2 0) (.node 0 0 2 0 0) .empty .empty) .empty .empty) (.node (.node .empty .empty (.node 0 0 0 1 0) .empty .empty) (.node .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0) .empty .empty) .empty .empty .empty) .empty .empty) (.node (.node .empty (.node .empty .empty (.node 0 0 0 1 0) .empty .empty) .empty .empty .empty) .empty .empty .empty .empty))
private def dm_7 : DegMap := (.node (.node .empty (.node .empty .empty .empty .empty (.node .empty .empty .empty (.node 0 0 1 0 0) .empty)) (.node .empty .empty (.node .empty .empty .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0)) (.node .empty .empty (.node 0 0 0 2 0) (.node 0 0 2 0 0) (.node 0 1 0 0 0)) (.node .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0) .empty .empty)) (.node .empty (.node .empty .empty .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0)) (.node .empty (.node 0 0 0 0 1) (.node 0 0 0 2 0) (.node 0 0 2 0 0) .empty) (.node .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0) .empty .empty) .empty) (.node .empty (.node .empty .empty (.node 0 0 0 1 0) .empty .empty) .empty .empty .empty)) (.node (.node .empty .empty .empty (.node .empty .empty .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0)) (.node .empty .empty (.node 0 0 0 1 0) .empty .empty)) (.node .empty (.node .empty .empty .empty .empty (.node 0 0 0 1 0)) (.node .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 3 0) (.node 0 0 2 0 0)) (.node .empty (.node 0 0 0 0 1) (.node 0 0 0 4 0) (.node 0 0 3 0 0) (.node 0 1 0 0 0)) (.node .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0) .empty .empty)) (.node (.node .empty .empty .empty .empty (.node 0 0 0 1 0)) (.node .empty .empty (.node 0 0 0 0 2) (.node 0 0 0 4 0) (.node 0 0 2 0 0)) (.node .empty (.node 0 0 0 0 2) (.node 0 0 0 6 0) (.node 0 0 4 0 0) (.node 0 1 0 0 0)) (.node (.node 0 0 0 0 1) (.node 0 0 0 3 0) (.node 0 0 3 0 0) (.node 0 1 0 0 0) .empty) .empty) (.node (.node .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 1 0) .empty) (.node .empty (.node 0 0 0 0 1) (.node 0 0 0 3 0) (.node 0 0 1 0 0) .empty) (.node .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0) .empty .empty) .empty .empty) .empty) (.node (.node .empty (.node .empty .empty .empty .empty (.node 0 0 0 1 0)) (.node .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 2 0) (.node 0 0 1 0 0)) (.node .empty (.node 0 0 0 0 1) (.node 0 0 0 2 0) (.node 0 0 1 0 0) .empty) .empty) (.node (.node .empty .empty .empty (.node 0 0 0 0 1) .empty) (.node .empty .empty (.node 0 0 0 0 2) (.node 0 0 0 3 0) (.node 0 0 1 0 0)) (.node .empty (.node 0 0 0 0 2) (.node 0 0 0 4 0) (.node 0 0 3 0 0) .empty) (.node .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0) .empty .empty) .empty) (.node (.node .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 1 0) .empty) (.node .empty (.node 0 0 0 0 1) (.node 0 0 0 3 0) (.node 0 0 1 0 0) .empty) (.node .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0) .empty .empty) .empty .empty) .empty .empty) (.node (.node .empty (.node .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 1 0) .empty) (.node .empty .empty (.node 0 0 0 1 0) .empty .empty) .empty .empty) (.node .empty (.node .empty .empty (.node 0 0 0 1 0) .empty .empty) .empty .empty .empty) .empty .empty .empty) .empty)
private def dm_8 : DegMap := (.node (.node .empty (.node .empty .empty .empty (.node .empty .empty .empty (.node 0 0 0 1 0) (.node 0 0 1 0 0)) (.node .empty .empty (.node 0 0 0 1 0) .empty .empty)) (.node .empty (.node .empty .empty .empty .empty (.node 0 0 0 1 0)) (.node .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 2 0) (.node 0 0 1 0 0)) (.node .empty (.node 0 0 0 0 1) (.node 0 0 0 2 0) (.node 0 0 1 0 0) .empty) .empty) (.node .empty (.node .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 1 0) .empty) (.node .empty .empty (.node 0 0 0 1 0) .empty .empty) .empty .empty) .empty) (.node (.node .empty .empty (.node .empty .empty .empty .empty (.node 0 0 0 1 0)) (.node .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 1 0) .empty) .empty) (.node .empty (.node .empty .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 1 0)) (.node .empty .empty (.node 0 0 0 0 2) (.node 0 0 0 3 0) (.node 0 0 1 0 0)) (.node .empty (.node 0 0 0 0 1) (.node 0 0 0 2 0) (.node 0 0 1 0 0) .empty) .empty) (.node (.node .empty .empty .empty (.node 0 0 0 0 1) .empty) (.node .empty .empty (.node 0 0 0 0 2) (.node 0 0 0 2 0) .empty) (.node .empty (.node 0 0 0 0 1) (.node 0 0 0 2 0) (.node 0 0 1 0 0) .empty) .empty .empty) .empty .empty) (.node (.node .empty (.node .empty .empty .empty (.node 0 0 0 0 1) .empty) (.node .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 1 0) .empty) .empty .empty) (.node .empty (.node .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 1 0) .empty) (.node .empty .empty (.node 0 0 0 1 0) .empty .empty) .empty .empty) .empty .empty .empty) .empty .empty)
private def dm_9 : DegMap := (.node (.node .empty (.node .empty .empty (.node .empty .empty .empty .empty (.node 0 0 0 1 0)) (.node .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 1 0) .empty) .empty) (.node .empty (.node .empty .empty .empty (.node 0 0 0 0 1) .empty) (.node .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 1 0) .empty) .empty .empty) .empty .empty) (.node (.node .empty .empty (.node .empty .empty .empty (.node 0 0 0 0 1) .empty) .empty .empty) (.node .empty (.node .empty .empty .empty (.node 0 0 0 0 1) .empty) (.node .empty .empty (.node 0 0 0 0 1) (.node 0 0 0 1 0) .empty) .empty .empty) .empty .empty .empty) .empty .empty .empty)
private def dm_10 : DegMap := (.node (.node .empty (.node .empty .empty (.node .empty .empty .empty (.node 0 0 0 0 1) .empty) .empty .empty) .empty .empty .empty) .empty .empty .empty .empty)

private def tVal : K11 := ⟨dm_0, dm_1, dm_2, dm_3, dm_4, dm_5, dm_6, dm_7, dm_8, dm_9, dm_10⟩

private lemma dpOfList_eq_tVal : dpOfList edgeList = tVal := rfl

private def reqPair (m : DegMap) (d0 d1 d2 d3 d4 : ℕ) (i g : ℕ) : ℕ :=
  match i with
  | 0 => if g ≤ d1 ∧ d0 + g ≤ 4 ∧ d1 < d0 + g then dmGet m (d1 - g) (d0 + g) d2 d3 d4 else 0
  | 1 => if g ≤ d2 ∧ d1 + g ≤ 4 ∧ d2 < d1 + g then dmGet m d0 (d2 - g) (d1 + g) d3 d4 else 0
  | 2 => if g ≤ d3 ∧ d2 + g ≤ 4 ∧ d3 < d2 + g then dmGet m d0 d1 (d3 - g) (d2 + g) d4 else 0
  | _ => if g ≤ d4 ∧ d3 + g ≤ 4 ∧ d4 < d3 + g then dmGet m d0 d1 d2 (d4 - g) (d3 + g) else 0

private def natMax (a b : ℕ) : ℕ := if a.ble b then b else a

private lemma natMax_eq_max (a b : ℕ) : natMax a b = max a b := by
  unfold natMax
  cases h : a.ble b
  · have hgt : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    have hle : b ≤ a := by omega
    simp [Nat.max_eq_left hle]
  · have hle : a ≤ b := Nat.ble_eq.mp h
    simp [Nat.max_eq_right hle]

private def reqPairB (m : DegMap) (d0 d1 d2 d3 d4 : ℕ) (i g : ℕ) : ℕ :=
  match i with
  | 0 => if (g.ble d1 && (d0 + g).ble 4) && d1.blt (d0 + g) then dmGet m (d1 - g) (d0 + g) d2 d3 d4 else 0
  | 1 => if (g.ble d2 && (d1 + g).ble 4) && d2.blt (d1 + g) then dmGet m d0 (d2 - g) (d1 + g) d3 d4 else 0
  | 2 => if (g.ble d3 && (d2 + g).ble 4) && d3.blt (d2 + g) then dmGet m d0 d1 (d3 - g) (d2 + g) d4 else 0
  | _ => if (g.ble d4 && (d3 + g).ble 4) && d4.blt (d3 + g) then dmGet m d0 d1 d2 (d4 - g) (d3 + g) else 0

private lemma reqPairB_eq (m : DegMap) (d0 d1 d2 d3 d4 i g : ℕ) :
    reqPairB m d0 d1 d2 d3 d4 i g = reqPair m d0 d1 d2 d3 d4 i g := by
  match i with
  | 0 => simp [reqPairB, reqPair, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, and_assoc]
  | 1 => simp [reqPairB, reqPair, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, and_assoc]
  | 2 => simp [reqPairB, reqPair, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, and_assoc]
  | n + 3 => simp [reqPairB, reqPair, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, and_assoc]

private def checkOne (m : DegMap) (d0 d1 d2 d3 d4 : ℕ) : Bool :=
  let r0 := natMax (reqPairB m d0 d1 d2 d3 d4 0 2) (reqPairB m d0 d1 d2 d3 d4 0 3)
  let r1 := natMax (reqPairB m d0 d1 d2 d3 d4 1 2) (reqPairB m d0 d1 d2 d3 d4 1 3)
  let r2 := natMax (reqPairB m d0 d1 d2 d3 d4 2 2) (reqPairB m d0 d1 d2 d3 d4 2 3)
  let r3 := natMax (reqPairB m d0 d1 d2 d3 d4 3 2) (reqPairB m d0 d1 d2 d3 d4 3 3)
  (r0 + r1 + r2 + r3).ble (dmGet m d0 d1 d2 d3 d4)

private def checkDM (m : DegMap) : Bool :=
  [0,1,2,3,4].all fun d0 =>
  [0,1,2,3,4].all fun d1 =>
  [0,1,2,3,4].all fun d2 =>
  [0,1,2,3,4].all fun d3 =>
    let s := d0 + d1 + d2 + d3
    if s.ble 10 && (10 - s).ble 4 then
      checkOne m d0 d1 d2 d3 (10 - s)
    else true

private lemma check_0 : checkDM dm_0 = true := rfl
private lemma check_1 : checkDM dm_1 = true := rfl
private lemma check_2 : checkDM dm_2 = true := rfl
private lemma check_3 : checkDM dm_3 = true := rfl
private lemma check_4 : checkDM dm_4 = true := rfl
private lemma check_5 : checkDM dm_5 = true := rfl
private lemma check_6 : checkDM dm_6 = true := rfl
private lemma check_7 : checkDM dm_7 = true := rfl
private lemma check_8 : checkDM dm_8 = true := rfl
private lemma check_9 : checkDM dm_9 = true := rfl
private lemma check_10 : checkDM dm_10 = true := rfl

private lemma checkDM_spec {m : DegMap} (h : checkDM m = true)
    (d : Fin 5 → ℕ) (hd : ∀ i, d i ≤ 4) (hsum : ∑ i : Fin 5, d i = 10) :
    max (reqPair m (d 0) (d 1) (d 2) (d 3) (d 4) 0 2) (reqPair m (d 0) (d 1) (d 2) (d 3) (d 4) 0 3) +
    max (reqPair m (d 0) (d 1) (d 2) (d 3) (d 4) 1 2) (reqPair m (d 0) (d 1) (d 2) (d 3) (d 4) 1 3) +
    max (reqPair m (d 0) (d 1) (d 2) (d 3) (d 4) 2 2) (reqPair m (d 0) (d 1) (d 2) (d 3) (d 4) 2 3) +
    max (reqPair m (d 0) (d 1) (d 2) (d 3) (d 4) 3 2) (reqPair m (d 0) (d 1) (d 2) (d 3) (d 4) 3 3) ≤
    dmGet m (d 0) (d 1) (d 2) (d 3) (d 4) := by
  have hmem : ∀ x : ℕ, x ≤ 4 → x ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
    intro x hx; interval_cases x <;> simp
  unfold checkDM at h
  have h0 := List.all_eq_true.mp h (d 0) (hmem _ (hd 0))
  have h1 := List.all_eq_true.mp h0 (d 1) (hmem _ (hd 1))
  have h2 := List.all_eq_true.mp h1 (d 2) (hmem _ (hd 2))
  have h3 := List.all_eq_true.mp h2 (d 3) (hmem _ (hd 3))
  have hs : d 0 + d 1 + d 2 + d 3 + d 4 = 10 := by
    simpa [Fin.sum_univ_five, add_assoc] using hsum
  have hcond : ((d 0 + d 1 + d 2 + d 3).ble 10 && (10 - (d 0 + d 1 + d 2 + d 3)).ble 4) = true := by
    have := hd 4
    simp only [Bool.and_eq_true, Nat.ble_eq]; omega
  have hd4 : 10 - (d 0 + d 1 + d 2 + d 3) = d 4 := by omega
  dsimp only at h3
  rw [if_pos hcond, hd4] at h3
  unfold checkOne at h3
  have hle := Nat.ble_eq.mp h3
  simpa only [natMax_eq_max, reqPairB_eq] using hle

private lemma tVal_check (k : ℕ) (hk : k ≤ 10) : checkDM (tVal.get k) = true := by
  interval_cases k
  · exact check_0
  · exact check_1
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact check_10

/-! ### Part 4: Uniform 0/1/2-inversion decomposition and fiberwise cancellation -/

private abbrev D5 := {d : Fin 5 → Fin 5 // ∑ i : Fin 5, (d i).val = 10}

private def dVal (d : D5) (i : Fin 5) : ℕ := (d.1 i).val

private def unswapVal (d : Fin 5 → ℕ) (i : Fin 4) (g : ℕ) : Fin 5 → ℕ :=
  fun u =>
    if u = i.castSucc then d i.succ - g
    else if u = i.succ then d i.castSucc + g
    else d u

private lemma reqPair_eq_degCount (k : ℕ) (hk : k ≤ 10) (d : D5) (i : Fin 4) (g : ℕ)
    (hcond : g ≤ dVal d i.succ ∧ dVal d i.castSucc + g ≤ 4 ∧ dVal d i.succ < dVal d i.castSucc + g) :
    reqPair (tVal.get k) (dVal d 0) (dVal d 1) (dVal d 2) (dVal d 3) (dVal d 4) i.val g =
      degCount k (unswapVal (dVal d) i g) := by
  have hd_le : ∀ j, dVal d j ≤ 4 := fun j => Nat.le_of_lt_succ (d.1 j).isLt
  have hu_le : ∀ j, unswapVal (dVal d) i g j ≤ 4 := by
    intro j; unfold unswapVal
    split_ifs
    · have := hd_le i.succ; omega
    · exact hcond.2.1
    · exact hd_le j
  rw [degCount_eq_dp k hk _ hu_le, dpOfList_eq_tVal]
  fin_cases i
  · have hc : g ≤ dVal d 1 ∧ dVal d 0 + g ≤ 4 ∧ dVal d 1 < dVal d 0 + g := hcond
    change (if g ≤ dVal d 1 ∧ dVal d 0 + g ≤ 4 ∧ dVal d 1 < dVal d 0 + g then _ else _) = _
    rw [if_pos hc]; simp [unswapVal]
  · have hc : g ≤ dVal d 2 ∧ dVal d 1 + g ≤ 4 ∧ dVal d 2 < dVal d 1 + g := hcond
    change (if g ≤ dVal d 2 ∧ dVal d 1 + g ≤ 4 ∧ dVal d 2 < dVal d 1 + g then _ else _) = _
    rw [if_pos hc]; simp [unswapVal]
  · have hc : g ≤ dVal d 3 ∧ dVal d 2 + g ≤ 4 ∧ dVal d 3 < dVal d 2 + g := hcond
    change (if g ≤ dVal d 3 ∧ dVal d 2 + g ≤ 4 ∧ dVal d 3 < dVal d 2 + g then _ else _) = _
    rw [if_pos hc]; simp [unswapVal]
  · have hc : g ≤ dVal d 4 ∧ dVal d 3 + g ≤ 4 ∧ dVal d 4 < dVal d 3 + g := hcond
    change (if g ≤ dVal d 4 ∧ dVal d 3 + g ≤ 4 ∧ dVal d 4 < dVal d 3 + g then _ else _) = _
    rw [if_pos hc]; simp [unswapVal]

private lemma degCount_dominance (k : ℕ) (hk : k ≤ 10) (d : D5)
    (S : Finset (Fin 4)) (f : Fin 4 → ℕ) (hf : ∀ i ∈ S,
      (f i = 2 ∨ f i = 3) ∧
      f i ≤ dVal d i.succ ∧ dVal d i.castSucc + f i ≤ 4 ∧ dVal d i.succ < dVal d i.castSucc + f i) :
    ∑ i ∈ S, degCount k (unswapVal (dVal d) i (f i)) ≤ degCount k (dVal d) := by
  have hd_le : ∀ j, dVal d j ≤ 4 := fun j => Nat.le_of_lt_succ (d.1 j).isLt
  let m := tVal.get k
  let bound : Fin 4 → ℕ := fun i =>
    max (reqPair m (dVal d 0) (dVal d 1) (dVal d 2) (dVal d 3) (dVal d 4) i.val 2)
        (reqPair m (dVal d 0) (dVal d 1) (dVal d 2) (dVal d 3) (dVal d 4) i.val 3)
  have hle1 : ∑ i ∈ S, degCount k (unswapVal (dVal d) i (f i)) ≤ ∑ i ∈ S, bound i := by
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hg, hc1, hc2, hc3⟩ := hf i hi
    rw [← reqPair_eq_degCount k hk d i (f i) ⟨hc1, hc2, hc3⟩]
    rcases hg with h2 | h3
    · rw [h2]; exact le_max_left _ _
    · rw [h3]; exact le_max_right _ _
  have hle2 : ∑ i ∈ S, bound i ≤ ∑ i : Fin 4, bound i :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsum4 : ∑ i : Fin 4, bound i = bound 0 + bound 1 + bound 2 + bound 3 := by
    simp [Fin.sum_univ_four, add_assoc]
  have hdom := checkDM_spec (tVal_check k hk) (dVal d) hd_le d.2
  rw [degCount_eq_dp k hk (dVal d) hd_le, dpOfList_eq_tVal]
  calc ∑ i ∈ S, degCount k (unswapVal (dVal d) i (f i))
      ≤ ∑ i : Fin 4, bound i := hle1.trans hle2
    _ = bound 0 + bound 1 + bound 2 + bound 3 := hsum4
    _ ≤ dmGet m (dVal d 0) (dVal d 1) (dVal d 2) (dVal d 3) (dVal d 4) := hdom

private lemma sep2_diff (lam : Fin 5 → ℕ)
    (hlam : ∀ i j : Fin 5, j.val = i.val + 1 → lam j + 2 ≤ lam i)
    {i j : Fin 5} (hij : i < j) :
    lam j + 2 * (j.val - i.val) ≤ lam i := by
  have h01 : lam 1 + 2 ≤ lam 0 := hlam 0 1 rfl
  have h12 : lam 2 + 2 ≤ lam 1 := hlam 1 2 rfl
  have h23 : lam 3 + 2 ≤ lam 2 := hlam 2 3 rfl
  have h34 : lam 4 + 2 ≤ lam 3 := hlam 3 4 rfl
  have hlt : i.val < j.val := hij
  fin_cases i <;> fin_cases j <;> simp at hlt ⊢ <;> omega

private lemma fin4_nonadj_card_le_two (S : Finset (Fin 4))
    (h : ∀ i : Fin 3, ¬ (i.castSucc ∈ S ∧ i.succ ∈ S)) : S.card ≤ 2 := by
  have h01 : ¬ ((0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S) := h 0
  have h12 : ¬ ((1 : Fin 4) ∈ S ∧ (2 : Fin 4) ∈ S) := h 1
  have h23 : ¬ ((2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S) := h 2
  have hcard : S.card =
      (if (0 : Fin 4) ∈ S then 1 else 0) +
      (if (1 : Fin 4) ∈ S then 1 else 0) +
      (if (2 : Fin 4) ∈ S then 1 else 0) +
      (if (3 : Fin 4) ∈ S then 1 else 0) := by
    have : S.card = ∑ i : Fin 4, if i ∈ S then 1 else 0 := by simp
    rw [this, Fin.sum_univ_four, add_assoc, add_assoc]
  by_cases c0 : (0 : Fin 4) ∈ S <;> by_cases c1 : (1 : Fin 4) ∈ S <;>
  by_cases c2 : (2 : Fin 4) ∈ S <;> by_cases c3 : (3 : Fin 4) ∈ S <;>
    simp_all

private lemma swap_adj_val (i : Fin 4) (x : Fin 5) :
    (Equiv.swap i.castSucc i.succ x).val =
      if x.val = i.val then i.val + 1
      else if x.val = i.val + 1 then i.val
      else x.val := by
  by_cases h1 : x = i.castSucc
  · subst h1; simp [Equiv.swap_apply_left]
  · by_cases h2 : x = i.succ
    · subst h2
      simp [Equiv.swap_apply_right]
    · have hv1 : x.val ≠ i.val := fun hv => h1 (Fin.ext hv)
      have hv2 : x.val ≠ i.val + 1 := fun hv => h2 (Fin.ext hv)
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2, hv1, hv2]

private lemma swap_adj_order (i : Fin 4) (a b : Fin 5) (hab : a < b)
    (hne : ¬ (a = i.castSucc ∧ b = i.succ)) :
    Equiv.swap i.castSucc i.succ a < Equiv.swap i.castSucc i.succ b ∧
    ¬ (Equiv.swap i.castSucc i.succ a = i.castSucc ∧ Equiv.swap i.castSucc i.succ b = i.succ) := by
  have hlt : a.val < b.val := hab
  have hne_v : ¬ (a.val = i.val ∧ b.val = i.val + 1) := by
    intro ⟨h1, h2⟩; exact hne ⟨Fin.ext h1, Fin.ext h2⟩
  have ha := swap_adj_val i a
  have hb := swap_adj_val i b
  constructor
  · change (Equiv.swap i.castSucc i.succ a).val < (Equiv.swap i.castSucc i.succ b).val
    rw [ha, hb]; split_ifs <;> omega
  · intro ⟨h1, h2⟩
    have hv1 : (Equiv.swap i.castSucc i.succ a).val = i.val := congrArg Fin.val h1
    have hv2 : (Equiv.swap i.castSucc i.succ b).val = i.val + 1 := congrArg Fin.val h2
    rw [ha] at hv1; rw [hb] at hv2
    split_ifs at hv1 hv2 <;> omega

private lemma swap_two_adj_val (p q : Fin 4) (hpq : p.val + 2 ≤ q.val) (x : Fin 5) :
    ((Equiv.swap p.castSucc p.succ * Equiv.swap q.castSucc q.succ) x).val =
      if x.val = p.val then p.val + 1
      else if x.val = p.val + 1 then p.val
      else if x.val = q.val then q.val + 1
      else if x.val = q.val + 1 then q.val
      else x.val := by
  change (Equiv.swap p.castSucc p.succ (Equiv.swap q.castSucc q.succ x)).val = _
  rw [swap_adj_val p, swap_adj_val q]
  split_ifs <;> omega

private lemma swap_two_adj_order (p q : Fin 4) (hpq : p.val + 2 ≤ q.val)
    (a b : Fin 5) (hab : a < b)
    (hnp : ¬ (a = p.castSucc ∧ b = p.succ)) (hnq : ¬ (a = q.castSucc ∧ b = q.succ)) :
    let σ : Equiv.Perm (Fin 5) := Equiv.swap p.castSucc p.succ * Equiv.swap q.castSucc q.succ
    σ a < σ b ∧ ¬ (σ a = p.castSucc ∧ σ b = p.succ) ∧ ¬ (σ a = q.castSucc ∧ σ b = q.succ) := by
  intro σ
  have hlt : a.val < b.val := hab
  have hnp_v : ¬ (a.val = p.val ∧ b.val = p.val + 1) := by
    intro ⟨h1, h2⟩; exact hnp ⟨Fin.ext h1, Fin.ext h2⟩
  have hnq_v : ¬ (a.val = q.val ∧ b.val = q.val + 1) := by
    intro ⟨h1, h2⟩; exact hnq ⟨Fin.ext h1, Fin.ext h2⟩
  have ha := swap_two_adj_val p q hpq a
  have hb := swap_two_adj_val p q hpq b
  refine ⟨?_, ?_, ?_⟩
  · change (σ a).val < (σ b).val
    dsimp only [σ]; rw [ha, hb]; split_ifs <;> omega
  · intro ⟨h1, h2⟩
    have hv1 : (σ a).val = p.val := congrArg Fin.val h1
    have hv2 : (σ b).val = p.val + 1 := congrArg Fin.val h2
    dsimp only [σ] at hv1 hv2; rw [ha] at hv1; rw [hb] at hv2
    split_ifs at hv1 hv2 <;> omega
  · intro ⟨h1, h2⟩
    have hv1 : (σ a).val = q.val := congrArg Fin.val h1
    have hv2 : (σ b).val = q.val + 1 := congrArg Fin.val h2
    dsimp only [σ] at hv1 hv2; rw [ha] at hv1; rw [hb] at hv2
    split_ifs at hv1 hv2 <;> omega

private lemma swap_two_adj_at_p (p q : Fin 4) (hpq : p.val + 2 ≤ q.val) :
    let σ : Equiv.Perm (Fin 5) := Equiv.swap p.castSucc p.succ * Equiv.swap q.castSucc q.succ
    σ p.castSucc = p.succ ∧ σ p.succ = p.castSucc := by
  intro σ
  constructor
  · apply Fin.ext; dsimp only [σ]; rw [swap_two_adj_val p q hpq]; simp
  · apply Fin.ext; dsimp only [σ]; rw [swap_two_adj_val p q hpq]; simp

private lemma swap_two_adj_at_q (p q : Fin 4) (hpq : p.val + 2 ≤ q.val) :
    let σ : Equiv.Perm (Fin 5) := Equiv.swap p.castSucc p.succ * Equiv.swap q.castSucc q.succ
    σ q.castSucc = q.succ ∧ σ q.succ = q.castSucc := by
  intro σ
  constructor
  · apply Fin.ext; dsimp only [σ]; rw [swap_two_adj_val p q hpq]
    split_ifs <;> simp at * <;> omega
  · apply Fin.ext; dsimp only [σ]; rw [swap_two_adj_val p q hpq]
    split_ifs <;> simp at * <;> omega

private lemma swap_adj_strictAnti (v : Fin 5 → ℕ) (i : Fin 4)
    (hi : v i.castSucc < v i.succ)
    (hother : ∀ a b : Fin 5, a < b → ¬ (a = i.castSucc ∧ b = i.succ) → v b < v a) :
    ∀ a b : Fin 5, a < b → (v ∘ Equiv.swap i.castSucc i.succ) b < (v ∘ Equiv.swap i.castSucc i.succ) a := by
  intro a b hab
  dsimp only [Function.comp_apply]
  by_cases hpair : a = i.castSucc ∧ b = i.succ
  · rcases hpair with ⟨rfl, rfl⟩
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right, hi]
  · obtain ⟨hlt', hnot⟩ := swap_adj_order i a b hab hpair
    exact hother _ _ hlt' hnot

private lemma swap_two_adj_strictAnti (v : Fin 5 → ℕ) (p q : Fin 4) (hpq : p.val + 2 ≤ q.val)
    (hp : v p.castSucc < v p.succ) (hq : v q.castSucc < v q.succ)
    (hother : ∀ a b : Fin 5, a < b → ¬ (a = p.castSucc ∧ b = p.succ) →
      ¬ (a = q.castSucc ∧ b = q.succ) → v b < v a) :
    let σ : Equiv.Perm (Fin 5) := Equiv.swap p.castSucc p.succ * Equiv.swap q.castSucc q.succ
    ∀ a b : Fin 5, a < b → (v ∘ σ) b < (v ∘ σ) a := by
  intro σ a b hab
  dsimp only [Function.comp_apply]
  by_cases h1 : a = p.castSucc ∧ b = p.succ
  · rcases h1 with ⟨rfl, rfl⟩
    obtain ⟨h1', h2'⟩ := swap_two_adj_at_p p q hpq
    rw [h1', h2']; exact hp
  · by_cases h2 : a = q.castSucc ∧ b = q.succ
    · rcases h2 with ⟨rfl, rfl⟩
      obtain ⟨h1', h2'⟩ := swap_two_adj_at_q p q hpq
      rw [h1', h2']; exact hq
    · obtain ⟨hlt', hnp, hnq⟩ := swap_two_adj_order p q hpq a b hab h1 h2
      exact hother _ _ hlt' hnp hnq

theorem main_n5 (lam : Fin 5 → ℕ)
    (hlam : ∀ i j : Fin 5, j.val = i.val + 1 → lam j + 2 ≤ lam i)
    (P : R5) (hP : P * vandermonde 5 = antisym 5 lam) :
    IsNonneg5 P := by
  classical
  let e (d : D5) (i : Fin 5) : ℕ := lam i + dVal d i
  let invSet (d : D5) : Finset (Fin 4) :=
    Finset.univ.filter fun i : Fin 4 => e d i.castSucc < e d i.succ
  have hno_far : ∀ (d : D5) {i j : Fin 5}, i.val + 2 ≤ j.val → e d j ≤ e d i := by
    intro d i j hij
    have hlt : i < j := Fin.lt_def.mpr (by omega)
    have hsep := sep2_diff lam hlam hlt
    have hdj : dVal d j ≤ 4 := Nat.le_of_lt_succ (d.1 j).isLt
    dsimp [e]; omega
  have hinv_le2 : ∀ d : D5, (invSet d).card ≤ 2 := by
    intro d
    apply fin4_nonadj_card_le_two
    intro i ⟨h1, h2⟩
    simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hfar := hno_far d (i := i.castSucc.castSucc) (j := i.succ.succ) (by simp)
    change e d i.castSucc.castSucc < e d i.castSucc.succ at h1
    change e d i.succ.castSucc < e d i.succ.succ at h2
    have hmid : i.castSucc.succ = i.succ.castSucc := by ext; simp
    rw [hmid] at h1
    omega
  have hgroup : antisym 5 lam =
      ∑ k : Fin 11, X none ^ k.val *
        ∑ d : D5, (degCount k.val (dVal d) : ℤ) • altPoly5 (e d) := by
    rw [antisym5_eq_mask_sum lam]
    let pairOf (s : Fin 10 → Bool) : Fin 11 × D5 :=
      (⟨maskCard s, Nat.lt_succ_of_le (maskCard_le s)⟩,
       ⟨fun i => ⟨maskDeg s i, Nat.lt_succ_of_le (maskDeg_le s i)⟩, maskDeg_sum s⟩)
    rw [← Finset.sum_fiberwise_of_maps_to (g := pairOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hcongr : ∀ s ∈ Finset.univ.filter (fun s => pairOf s = (k, d)),
        X none ^ maskCard s * altPoly5 (fun i => lam i + maskDeg s i) =
        X none ^ k.val * altPoly5 (e d) := by
      intro s hs
      have hpeq := (Finset.mem_filter.mp hs).2
      have hk : maskCard s = k.val := congrArg (fun p => p.1.val) hpeq
      have hd : maskDeg s = dVal d := by
        ext i
        have := congrArg (fun p => (p.2.1 i).val) hpeq
        simpa [pairOf, dVal] using this
      rw [hk, hd]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const]
    have hcard_eq : (Finset.univ.filter (fun s => pairOf s = (k, d))).card = degCount k.val (dVal d) := by
      unfold degCount
      congr 1; ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairOf]
      constructor
      · intro h
        exact ⟨congrArg (fun p => p.1.val) h,
          funext fun i => congrArg (fun p => (p.2.1 i).val) h⟩
      · rintro ⟨hk, hd⟩
        refine Prod.ext (Fin.ext hk) (Subtype.ext (funext fun i => Fin.ext (congrFun hd i)))
    rw [hcard_eq, nsmul_eq_mul, zsmul_eq_mul]
    push_cast; ring
  have hinner : ∀ k : Fin 11,
      ∃ Qk : R5, IsNonneg5 Qk ∧
        Qk * vandermonde 5 = ∑ d : D5, (degCount k.val (dVal d) : ℤ) • altPoly5 (e d) := by
    intro k
    let Dup  : Finset D5 := Finset.univ.filter fun d => ¬ Function.Injective (e d)
    let Pos0 : Finset D5 := Finset.univ.filter fun d => Function.Injective (e d) ∧ (invSet d).card = 0
    let Neg1 : Finset D5 := Finset.univ.filter fun d => Function.Injective (e d) ∧ (invSet d).card = 1
    let Pos2 : Finset D5 := Finset.univ.filter fun d => Function.Injective (e d) ∧ (invSet d).card = 2
    have hpart : (∑ d : D5, (degCount k.val (dVal d) : ℤ) • altPoly5 (e d)) =
        (∑ d ∈ Dup,  (degCount k.val (dVal d) : ℤ) • altPoly5 (e d)) +
        (∑ d ∈ Pos2, (degCount k.val (dVal d) : ℤ) • altPoly5 (e d)) +
        ((∑ d ∈ Pos0, (degCount k.val (dVal d) : ℤ) • altPoly5 (e d)) +
         (∑ d ∈ Neg1, (degCount k.val (dVal d) : ℤ) • altPoly5 (e d))) := by
      have hd1 : Disjoint Dup Pos2 := by
        rw [Finset.disjoint_left]; intro d h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
      have hd2 : Disjoint Pos0 Neg1 := by
        rw [Finset.disjoint_left]; intro d h1 h2
        have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
      have hd3 : Disjoint (Dup ∪ Pos2) (Pos0 ∪ Neg1) := by
        rw [Finset.disjoint_left]; intro d h1 h2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Dup, Pos2, Pos0, Neg1] at h1 h2
        rcases h1 with h1 | ⟨_, hc⟩ <;> rcases h2 with ⟨hi, hc'⟩ | ⟨hi, hc'⟩
        · exact h1 hi
        · exact h1 hi
        · omega
        · omega
      rw [← Finset.sum_union hd1, ← Finset.sum_union hd2, ← Finset.sum_union hd3]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, Dup, Pos2, Pos0, Neg1]
      by_cases hinj : Function.Injective (e d)
      · have hle := hinv_le2 d
        have hc : (invSet d).card = 0 ∨ (invSet d).card = 1 ∨ (invSet d).card = 2 := by omega
        rcases hc with h0 | h1 | h2
        · exact Or.inr (Or.inl ⟨hinj, h0⟩)
        · exact Or.inr (Or.inr ⟨hinj, h1⟩)
        · exact Or.inl (Or.inr ⟨hinj, h2⟩)
      · exact Or.inl (Or.inl hinj)
    have hdup0 : ∑ d ∈ Dup, (degCount k.val (dVal d) : ℤ) • altPoly5 (e d) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hni := (Finset.mem_filter.mp hd).2
      unfold Function.Injective at hni
      push Not at hni
      obtain ⟨i, j, heq, hne⟩ := hni
      rw [altPoly5_eq_zero_of_eq (e d) hne heq, smul_zero]
    have hpos0_dec : ∀ d ∈ Pos0, ∀ a b : Fin 5, a < b → e d b < e d a := by
      intro d hd a b hab
      obtain ⟨hinj, hc0⟩ := (Finset.mem_filter.mp hd).2
      have hne : e d a ≠ e d b := fun h => ne_of_lt hab (hinj h)
      by_cases hstep : b.val = a.val + 1
      · let i : Fin 4 := ⟨a.val, by have := b.isLt; omega⟩
        have ha : i.castSucc = a := Fin.ext rfl
        have hb : i.succ = b := Fin.ext hstep.symm
        have hnot : i ∉ invSet d := by rw [Finset.card_eq_zero.mp hc0]; simp
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, ha, hb, not_lt] at hnot
        omega
      · have hfar := hno_far d (i := a) (j := b) (by have : a.val < b.val := hab; omega)
        omega
    have hpos2_ex : ∀ d ∈ Pos2, ∃ Q : R5, IsNonneg5 Q ∧ Q * vandermonde 5 = altPoly5 (e d) := by
      intro d hd
      obtain ⟨hinj, hc2⟩ := (Finset.mem_filter.mp hd).2
      obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hc2
      have hex_ord : ∃ p q : Fin 4, p.val + 2 ≤ q.val ∧ invSet d = {p, q} := by
        have hno_adj : ∀ a b : Fin 4, a ∈ invSet d → b ∈ invSet d → b.val ≠ a.val + 1 := by
          intro a b ha hb hba
          simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hfar := hno_far d (i := a.castSucc) (j := b.succ) (by simp [hba])
          have hmid : a.succ = b.castSucc := Fin.ext (by simp [hba])
          rw [hmid] at ha
          omega
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · refine ⟨i, j, ?_, hpair⟩
          have hne1 := hno_adj i j (by rw [hpair]; simp) (by rw [hpair]; simp)
          have : i.val < j.val := hlt; omega
        · refine ⟨j, i, ?_, by rw [hpair, Finset.pair_comm]⟩
          have hne1 := hno_adj j i (by rw [hpair]; simp) (by rw [hpair]; simp)
          have : j.val < i.val := hgt; omega
      obtain ⟨p, q, hpq, hset⟩ := hex_ord
      let σ : Equiv.Perm (Fin 5) := Equiv.swap p.castSucc p.succ * Equiv.swap q.castSucc q.succ
      have hsign : (Equiv.Perm.sign σ : ℤ) = 1 := by
        have hp_ne : p.castSucc ≠ p.succ := by intro h; have := congrArg Fin.val h; simp at this
        have hq_ne : q.castSucc ≠ q.succ := by intro h; have := congrArg Fin.val h; simp at this
        simp [σ, map_mul, Equiv.Perm.sign_swap hp_ne, Equiv.Perm.sign_swap hq_ne]
      have hp_in : e d p.castSucc < e d p.succ :=
        (Finset.mem_filter.mp (by rw [hset]; simp : p ∈ invSet d)).2
      have hq_in : e d q.castSucc < e d q.succ :=
        (Finset.mem_filter.mp (by rw [hset]; simp : q ∈ invSet d)).2
      have hother : ∀ a b : Fin 5, a < b → ¬ (a = p.castSucc ∧ b = p.succ) →
          ¬ (a = q.castSucc ∧ b = q.succ) → e d b < e d a := by
        intro a b hab hnp hnq
        have hne : e d a ≠ e d b := fun h => ne_of_lt hab (hinj h)
        by_cases hstep : b.val = a.val + 1
        · let r : Fin 4 := ⟨a.val, by have := b.isLt; omega⟩
          have ha : r.castSucc = a := Fin.ext rfl
          have hb : r.succ = b := Fin.ext hstep.symm
          have hrp : r ≠ p := fun h => hnp ⟨by rw [← ha, h], by rw [← hb, h]⟩
          have hrq : r ≠ q := fun h => hnq ⟨by rw [← ha, h], by rw [← hb, h]⟩
          have hr_not : r ∉ invSet d := by rw [hset]; simp [hrp, hrq]
          simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, ha, hb, not_lt] at hr_not
          omega
        · have hfar := hno_far d (i := a) (j := b) (by have : a.val < b.val := hab; omega)
          omega
      have hdec : ∀ a b : Fin 5, a < b → (e d ∘ σ) b < (e d ∘ σ) a :=
        swap_two_adj_strictAnti (e d) p q hpq hp_in hq_in hother
      obtain ⟨Q, hQnn, hQeq⟩ := schur5_pos (e d ∘ σ) hdec
      refine ⟨Q, hQnn, ?_⟩
      rw [hQeq, altPoly5_comp_perm, hsign, one_smul]
    choose Q2 hQ2_nn hQ2_eq using fun d : {d // d ∈ Pos2} => hpos2_ex d.1 d.2
    have hneg1_props : ∀ d ∈ Neg1,
        ∃ i : Fin 4,
          invSet d = {i} ∧
          let g := lam i.castSucc - lam i.succ
          (g = 2 ∨ g = 3) ∧
          g ≤ dVal d i.succ ∧ dVal d i.castSucc + g ≤ 4 ∧
          ∃ t : D5, t ∈ Pos0 ∧
            dVal d = unswapVal (dVal t) i g ∧
            g ≤ dVal t i.succ ∧ dVal t i.castSucc + g ≤ 4 ∧ dVal t i.succ < dVal t i.castSucc + g ∧
            altPoly5 (e d) = -altPoly5 (e t) := by
      intro d hd
      obtain ⟨hinj, hc1⟩ := (Finset.mem_filter.mp hd).2
      obtain ⟨i, hset⟩ := Finset.card_eq_one.mp hc1
      have hi_lt : e d i.castSucc < e d i.succ :=
        (Finset.mem_filter.mp (by rw [hset]; simp : i ∈ invSet d)).2
      have hlam_i : lam i.succ + 2 ≤ lam i.castSucc := hlam i.castSucc i.succ (by simp)
      have hdi_le : dVal d i.castSucc ≤ 4 := Nat.le_of_lt_succ (d.1 i.castSucc).isLt
      have hdj_le : dVal d i.succ ≤ 4 := Nat.le_of_lt_succ (d.1 i.succ).isLt
      let g := lam i.castSucc - lam i.succ
      have hg23 : g = 2 ∨ g = 3 := by dsimp [e, g] at hi_lt ⊢; omega
      have hdg1 : g ≤ dVal d i.succ := by dsimp [e, g] at hi_lt ⊢; omega
      have hdg2 : dVal d i.castSucc + g ≤ 4 := by dsimp [e, g] at hi_lt ⊢; omega
      have hne_ij : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
      let tFn : Fin 5 → Fin 5 := fun u =>
        if u = i.castSucc then ⟨dVal d i.succ - g, by omega⟩
        else if u = i.succ then ⟨dVal d i.castSucc + g, by omega⟩
        else d.1 u
      have ht_sum : ∑ u : Fin 5, (tFn u).val = 10 := by
        have hsum_d := d.2
        have hdiff : ∑ u : Fin 5, (tFn u).val = ∑ u : Fin 5, (d.1 u).val := by
          have hpt : ∀ u : Fin 5, (tFn u).val =
              if u = i.castSucc then (d.1 i.succ).val - g
              else if u = i.succ then (d.1 i.castSucc).val + g
              else (d.1 u).val := fun u => by dsimp [tFn, dVal]; split_ifs <;> rfl
          simp_rw [hpt]
          have hdg1' : g ≤ (d.1 i.succ).val := hdg1
          fin_cases i
          · have : g ≤ (d.1 1).val := hdg1'
            simp only [Fin.sum_univ_five]; simp; omega
          · have : g ≤ (d.1 2).val := hdg1'
            simp only [Fin.sum_univ_five]; simp; omega
          · have : g ≤ (d.1 3).val := hdg1'
            simp only [Fin.sum_univ_five]; simp; omega
          · have : g ≤ (d.1 4).val := hdg1'
            simp only [Fin.sum_univ_five]; simp; omega
        rw [hdiff, hsum_d]
      let t : D5 := ⟨tFn, ht_sum⟩
      have he_t : e t = e d ∘ Equiv.swap i.castSucc i.succ := by
        ext u
        dsimp [e, dVal, t, tFn]
        by_cases hu1 : u = i.castSucc
        · subst hu1; simp only [↓reduceIte, Equiv.swap_apply_left]
          change lam i.castSucc + (dVal d i.succ - g) = lam i.succ + dVal d i.succ
          dsimp [g] at hdg1 ⊢; omega
        · by_cases hu2 : u = i.succ
          · subst hu2; simp only [hu1, ↓reduceIte, Equiv.swap_apply_right]
            change lam i.succ + (dVal d i.castSucc + g) = lam i.castSucc + dVal d i.castSucc
            dsimp [g]; omega
          · simp [hu1, hu2, Equiv.swap_apply_of_ne_of_ne hu1 hu2]
      have ht_inj : Function.Injective (e t) := by
        rw [he_t]; exact hinj.comp (Equiv.swap i.castSucc i.succ).injective
      have hother1 : ∀ a b : Fin 5, a < b → ¬ (a = i.castSucc ∧ b = i.succ) → e d b < e d a := by
        intro a b hab hni
        have hne : e d a ≠ e d b := fun h => ne_of_lt hab (hinj h)
        by_cases hstep : b.val = a.val + 1
        · let r : Fin 4 := ⟨a.val, by have := b.isLt; omega⟩
          have ha : r.castSucc = a := Fin.ext rfl
          have hb : r.succ = b := Fin.ext hstep.symm
          have hri : r ≠ i := fun h => hni ⟨by rw [← ha, h], by rw [← hb, h]⟩
          have hr_not : r ∉ invSet d := by rw [hset]; simp [hri]
          simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, ha, hb, not_lt] at hr_not
          omega
        · have hfar := hno_far d (i := a) (j := b) (by have : a.val < b.val := hab; omega)
          omega
      have ht_dec : ∀ a b : Fin 5, a < b → e t b < e t a := by
        rw [he_t]
        exact swap_adj_strictAnti (e d) i hi_lt hother1
      have ht_mem : t ∈ Pos0 := by
        simp only [Pos0, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨ht_inj, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun r hr => ?_)⟩
        have hlt := (Finset.mem_filter.mp hr).2
        have hgt := ht_dec r.castSucc r.succ (Fin.castSucc_lt_succ (i := r))
        omega
      have ht_i : dVal t i.castSucc = dVal d i.succ - g := by simp [t, tFn, dVal]
      have ht_j : dVal t i.succ = dVal d i.castSucc + g := by simp [t, tFn, dVal, hne_ij.symm]
      have hunswap : dVal d = unswapVal (dVal t) i g := by
        ext u
        unfold unswapVal
        by_cases hu1 : u = i.castSucc
        · subst hu1; simp [ht_j]
        · by_cases hu2 : u = i.succ
          · subst hu2; simp [hu1, ht_i]; omega
          · simp [hu1, hu2, t, tFn, dVal]
      have halt : altPoly5 (e d) = -altPoly5 (e t) := by
        rw [he_t, altPoly5_comp_swap (e d) hne_ij, neg_neg]
      refine ⟨i, hset, hg23, hdg1, hdg2, t, ht_mem, hunswap, ?_, ?_, ?_, halt⟩
      · rw [ht_j]; omega
      · rw [ht_i]; omega
      · rw [ht_i, ht_j]; dsimp [e, g] at hi_lt ⊢; omega
    let idxOf (d : D5) : Fin 4 :=
      if hd : d ∈ Neg1 then Classical.choose (hneg1_props d hd) else 0
    let targetOf (d : D5) : D5 :=
      if hd : d ∈ Neg1 then Classical.choose (Classical.choose_spec (hneg1_props d hd)).2.2.2.2 else d
    have hneg1_spec : ∀ d (hd : d ∈ Neg1),
        let i := idxOf d
        let t := targetOf d
        let g := lam i.castSucc - lam i.succ
        (g = 2 ∨ g = 3) ∧
        t ∈ Pos0 ∧
        dVal d = unswapVal (dVal t) i g ∧
        g ≤ dVal t i.succ ∧ dVal t i.castSucc + g ≤ 4 ∧ dVal t i.succ < dVal t i.castSucc + g ∧
        altPoly5 (e d) = -altPoly5 (e t) := by
      intro d hd
      have h1 := Classical.choose_spec (hneg1_props d hd)
      have h2 := Classical.choose_spec h1.2.2.2.2
      dsimp only [idxOf, targetOf]
      rw [dif_pos hd, dif_pos hd]
      exact ⟨h1.2.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩
    have hmerge :
        (∑ d ∈ Pos0, (degCount k.val (dVal d) : ℤ) • altPoly5 (e d)) +
        (∑ d ∈ Neg1, (degCount k.val (dVal d) : ℤ) • altPoly5 (e d)) =
        ∑ t ∈ Pos0,
          ((degCount k.val (dVal t) : ℤ) -
            ∑ d ∈ Neg1.filter (fun d => targetOf d = t), (degCount k.val (dVal d) : ℤ)) •
            altPoly5 (e t) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := targetOf) (t := Pos0)
        (fun d hd => (hneg1_spec d hd).2.1)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hfib : (∑ d ∈ Neg1.filter (fun d => targetOf d = t),
          (degCount k.val (dVal d) : ℤ) • altPoly5 (e d)) =
          -(∑ d ∈ Neg1.filter (fun d => targetOf d = t), (degCount k.val (dVal d) : ℤ)) • altPoly5 (e t) := by
        rw [neg_smul, Finset.sum_smul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdN := (Finset.mem_filter.mp hd).1
        have hdt := (Finset.mem_filter.mp hd).2
        have halt := (hneg1_spec d hdN).2.2.2.2.2.2
        rw [hdt] at halt
        rw [halt, smul_neg]
      rw [hfib, sub_smul, sub_eq_add_neg, neg_smul]
    have hfib_nn : ∀ t ∈ Pos0,
        0 ≤ (degCount k.val (dVal t) : ℤ) -
          ∑ d ∈ Neg1.filter (fun d => targetOf d = t), (degCount k.val (dVal d) : ℤ) := by
      intro t _
      let F := Neg1.filter (fun d => targetOf d = t)
      have hinj_idx : Set.InjOn idxOf (F : Set D5) := by
        intro d₁ hd₁ d₂ hd₂ heq_i
        have h1N := (Finset.mem_filter.mp hd₁).1
        have h1t := (Finset.mem_filter.mp hd₁).2
        have h2N := (Finset.mem_filter.mp hd₂).1
        have h2t := (Finset.mem_filter.mp hd₂).2
        have hu1 := (hneg1_spec d₁ h1N).2.2.1
        have hu2 := (hneg1_spec d₂ h2N).2.2.1
        rw [h1t] at hu1; rw [h2t, ← heq_i] at hu2
        have hdval : dVal d₁ = dVal d₂ := hu1.trans hu2.symm
        exact Subtype.ext (funext fun u => Fin.ext (congrFun hdval u))
      have hsum_le : ∑ d ∈ F, degCount k.val (dVal d) ≤ degCount k.val (dVal t) := by
        have heq_img : ∑ d ∈ F, degCount k.val (dVal d) =
            ∑ i ∈ F.image idxOf,
              degCount k.val (unswapVal (dVal t) i (lam i.castSucc - lam i.succ)) := by
          rw [Finset.sum_image hinj_idx]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdN := (Finset.mem_filter.mp hd).1
          have hdt := (Finset.mem_filter.mp hd).2
          have hu := (hneg1_spec d hdN).2.2.1
          rw [hdt] at hu
          rw [hu]
        rw [heq_img]
        refine degCount_dominance k.val (Nat.le_of_lt_succ k.isLt) t (F.image idxOf)
          (fun i => lam i.castSucc - lam i.succ) ?_
        intro i hi
        rw [Finset.mem_image] at hi
        obtain ⟨d, hd, rfl⟩ := hi
        have hdN := (Finset.mem_filter.mp hd).1
        have hdt := (Finset.mem_filter.mp hd).2
        have hs := hneg1_spec d hdN
        rw [hdt] at hs
        exact ⟨hs.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
      have hcast : (∑ d ∈ F, (degCount k.val (dVal d) : ℤ)) ≤ (degCount k.val (dVal t) : ℤ) := by
        exact_mod_cast hsum_le
      exact sub_nonneg.mpr hcast
    choose Q0 hQ0_nn hQ0_eq using fun t : {t // t ∈ Pos0} => schur5_pos (e t.1) (hpos0_dec t.1 t.2)
    let Qk : R5 :=
      (∑ d : {d // d ∈ Pos2}, (degCount k.val (dVal d.1) : ℤ) • Q2 d) +
      (∑ t : {t // t ∈ Pos0},
        ((degCount k.val (dVal t.1) : ℤ) -
          ∑ d ∈ Neg1.filter (fun d => targetOf d = t.1), (degCount k.val (dVal d) : ℤ)) • Q0 t)
    refine ⟨Qk, ?_, ?_⟩
    · apply isNonneg5_add
      · exact isNonneg5_sum _ _ fun d _ => isNonneg5_zsmul (hQ2_nn d) (Int.natCast_nonneg _)
      · exact isNonneg5_sum _ _ fun t _ => isNonneg5_zsmul (hQ0_nn t) (hfib_nn t.1 t.2)
    · rw [hpart, hdup0, zero_add, hmerge]
      dsimp only [Qk]
      rw [add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · rw [← Finset.sum_coe_sort Pos2 (fun d => (degCount k.val (dVal d) : ℤ) • altPoly5 (e d))]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [smul_mul_assoc, hQ2_eq d]
      · rw [← Finset.sum_coe_sort Pos0]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [smul_mul_assoc, hQ0_eq t]
  choose QK hQK_nn hQK_eq using hinner
  let Q : R5 := ∑ k : Fin 11, X none ^ k.val * QK k
  have hQnn : IsNonneg5 Q :=
    isNonneg5_sum _ _ fun k _ => isNonneg5_mul (isNonneg5_pow (isNonneg5_X none) k.val) (hQK_nn k)
  have hQeq : Q * vandermonde 5 = antisym 5 lam := by
    rw [hgroup]
    dsimp only [Q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, hQK_eq k]
  have hPQ : P = Q := mul_right_cancel₀ (OMA.R_mo_190646_R1_H2_R1.vandermonde_ne_zero 5) (hP.trans hQeq.symm)
  rw [hPQ]
  exact hQnn

end OMA.P_mo_190646_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_190646_R1_H2_R1.H1 :=
  fun lam hlam _ P hP => OMA.P_mo_190646_R1_H2_R1_H1.main_n5 lam hlam P hP
