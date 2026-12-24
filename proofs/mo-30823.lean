import OMAStatements.S_mo_30823
import Mathlib

open OMA.S_mo_30823

namespace OMA30823

section Helpers

variable {k : Type*} [CommRing k] {m n s t : ℕ}

lemma isBihom_zero (a b : ℕ) : IsBihom (0 : MvPolynomial (Fin m ⊕ Fin n) k) a b := by
  intro d hd; simp at hd

lemma isBihom_C (c : k) : IsBihom (MvPolynomial.C c : MvPolynomial (Fin m ⊕ Fin n) k) 0 0 := by
  intro d hd
  have : d = 0 := by
    by_contra hne
    have := MvPolynomial.mem_support_iff.mp hd
    simp [MvPolynomial.coeff_C] at this
    exact hne this.1.symm
  subst this; simp

lemma isBihom_add {g₁ g₂ : MvPolynomial (Fin m ⊕ Fin n) k} {a b : ℕ}
    (h₁ : IsBihom g₁ a b) (h₂ : IsBihom g₂ a b) : IsBihom (g₁ + g₂) a b := by
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact h₁ d h
  · exact h₂ d h

lemma isBihom_mul {g₁ g₂ : MvPolynomial (Fin m ⊕ Fin n) k} {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : IsBihom g₁ a₁ b₁) (h₂ : IsBihom g₂ a₂ b₂) : IsBihom (g₁ * g₂) (a₁ + a₂) (b₁ + b₂) := by
  intro d hd
  rcases Finset.mem_add.mp (MvPolynomial.support_mul g₁ g₂ hd) with ⟨d₁, hd₁, d₂, hd₂, heq⟩
  subst heq
  obtain ⟨ha₁, hb₁⟩ := h₁ d₁ hd₁
  obtain ⟨ha₂, hb₂⟩ := h₂ d₂ hd₂
  constructor
  · rw [Finsupp.sum_add_index' (fun v => by cases v <;> rfl) (fun v e₁ e₂ => by cases v <;> rfl), ha₁, ha₂]
  · rw [Finsupp.sum_add_index' (fun v => by cases v <;> rfl) (fun v e₁ e₂ => by cases v <;> rfl), hb₁, hb₂]

lemma isBihom_X_inl (i : Fin m) :
    IsBihom (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin n) k) 1 0 := by
  intro d hd
  have : d = Finsupp.single (Sum.inl i) 1 := by
    by_contra hne
    have := MvPolynomial.mem_support_iff.mp hd
    simp [MvPolynomial.coeff_X, Ne.symm hne] at this
  subst this; simp

lemma isBihom_X_inr (j : Fin n) :
    IsBihom (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin n) k) 0 1 := by
  intro d hd
  have : d = Finsupp.single (Sum.inr j) 1 := by
    by_contra hne
    have := MvPolynomial.mem_support_iff.mp hd
    simp [MvPolynomial.coeff_X, Ne.symm hne] at this
  subst this; simp

/-- Monomial `x`-degree (`Sum.inl` total degree). -/
def xDeg (d : (Fin m ⊕ Fin n) →₀ ℕ) : ℕ :=
  d.sum fun v e => match v with | Sum.inl _ => e | Sum.inr _ => 0

/-- Monomial `y`-degree (`Sum.inr` total degree). -/
def yDeg (d : (Fin m ⊕ Fin n) →₀ ℕ) : ℕ :=
  d.sum fun v e => match v with | Sum.inl _ => 0 | Sum.inr _ => e

lemma xDeg_add (d₁ d₂ : (Fin m ⊕ Fin n) →₀ ℕ) : xDeg (d₁ + d₂) = xDeg d₁ + xDeg d₂ :=
  Finsupp.sum_add_index' (fun v => by cases v <;> rfl) (fun v _ _ => by cases v <;> rfl)

lemma yDeg_add (d₁ d₂ : (Fin m ⊕ Fin n) →₀ ℕ) : yDeg (d₁ + d₂) = yDeg d₁ + yDeg d₂ :=
  Finsupp.sum_add_index' (fun v => by cases v <;> rfl) (fun v _ _ => by cases v <;> rfl)

lemma isHomogeneous_zero_eq_C {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ k} (hp : p.IsHomogeneous 0) :
    p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
  ext d
  by_cases hd : d = 0
  · subst hd; simp
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
    by_contra hne
    have hdeg : d.sum (fun _ e => e) = 0 := by simpa [Finsupp.weight_apply] using hp hne
    have hall : ∀ v ∈ d.support, d v = 0 := by
      intro v hv
      have hle : d v ≤ d.sum fun _ e => e := by
        unfold Finsupp.sum
        exact Finset.single_le_sum (f := fun x => d x) (fun _ _ => Nat.zero_le _) hv
      omega
    apply hd; ext v
    by_cases hv : v ∈ d.support
    · exact hall v hv
    · exact Finsupp.notMem_support_iff.mp hv

lemma prod_X_inr_succ {d : ℕ} (j : Fin n) (β : Fin d → Fin n) :
    (∏ r : Fin (d + 1), (MvPolynomial.X (Sum.inr
      (if hr : r.1 = 0 then j else β ⟨r.1 - 1, by omega⟩)) : MvPolynomial (Fin m ⊕ Fin n) k)) =
    MvPolynomial.X (Sum.inr j) * ∏ r : Fin d, MvPolynomial.X (Sum.inr (β r)) := by
  rw [Fin.prod_univ_succ]; simp

lemma prod_X_inr_split {D : ℕ} (h1 : 1 ≤ D) (j : Fin n) (β : Fin (D - 1) → Fin n) :
    (∏ r : Fin D, (MvPolynomial.X (Sum.inr
      (if hr : r.1 = 0 then j else β ⟨r.1 - 1, by omega⟩)) : MvPolynomial (Fin m ⊕ Fin n) k)) =
    MvPolynomial.X (Sum.inr j) * ∏ r : Fin (D - 1), MvPolynomial.X (Sum.inr (β r)) := by
  have : ∀ (N : ℕ) (hN : N = D - 1) (β' : Fin N → Fin n),
      (∏ r : Fin (N + 1), (MvPolynomial.X (Sum.inr
        (if hr : r.1 = 0 then j else β' ⟨r.1 - 1, by omega⟩)) : MvPolynomial (Fin m ⊕ Fin n) k)) =
      MvPolynomial.X (Sum.inr j) * ∏ r : Fin N, MvPolynomial.X (Sum.inr (β' r)) :=
    fun _ _ β' => prod_X_inr_succ j β'
  obtain ⟨N, rfl⟩ : ∃ N, D = N + 1 := ⟨D - 1, by omega⟩
  exact prod_X_inr_succ j β

lemma prod_of_len_eq {α : Type*} (l : List α) (r : ℕ) (hl : l.length = r)
    (g : α → MvPolynomial (Fin m ⊕ Fin n) k) :
    (∏ u : Fin r, g (l.get (u.cast hl.symm))) = (l.map g).prod := by
  subst hl
  change (∏ u : Fin l.length, g (l.get u)) = (l.map g).prod
  rw [← List.prod_ofFn]
  congr 1
  exact List.ext_get (by simp) fun i h1 h2 => by simp

/-- `k`-linear projection onto the bidegree-`(a, b)` component of `k[x_i, y_j]`. -/
noncomputable def bihomPart (a b : ℕ) :
    MvPolynomial (Fin m ⊕ Fin n) k →ₗ[k] MvPolynomial (Fin m ⊕ Fin n) k where
  toFun g := g.support.sum fun d =>
    if xDeg d = a ∧ yDeg d = b then MvPolynomial.monomial d (MvPolynomial.coeff d g) else 0
  map_add' g₁ g₂ := by
    have hcoeff : ∀ (g : MvPolynomial (Fin m ⊕ Fin n) k) (S : Finset ((Fin m ⊕ Fin n) →₀ ℕ)),
        g.support ⊆ S →
        g.support.sum (fun d => if xDeg d = a ∧ yDeg d = b then MvPolynomial.monomial d (MvPolynomial.coeff d g) else 0) =
        S.sum (fun d => if xDeg d = a ∧ yDeg d = b then MvPolynomial.monomial d (MvPolynomial.coeff d g) else 0) := by
      intro g S hS
      apply Finset.sum_subset hS
      intro d _ hd
      simp [MvPolynomial.notMem_support_iff.mp hd]
    rw [hcoeff (g₁ + g₂) (g₁.support ∪ g₂.support) MvPolynomial.support_add,
      hcoeff g₁ (g₁.support ∪ g₂.support) Finset.subset_union_left,
      hcoeff g₂ (g₁.support ∪ g₂.support) Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d _
    split_ifs <;> simp [map_add]
  map_smul' c g := by
    have hsub : (c • g).support ⊆ g.support := MvPolynomial.support_smul
    rw [RingHom.id_apply, Finset.smul_sum]
    rw [show (c • g).support.sum _ = g.support.sum (fun d =>
        if xDeg d = a ∧ yDeg d = b then MvPolynomial.monomial d (MvPolynomial.coeff d (c • g)) else 0) from
      Finset.sum_subset hsub fun d _ hd => by simp [MvPolynomial.notMem_support_iff.mp hd]]
    apply Finset.sum_congr rfl; intro d _
    split_ifs <;> simp [MvPolynomial.coeff_smul, MvPolynomial.smul_monomial]

lemma coeff_bihomPart (a b : ℕ) (g : MvPolynomial (Fin m ⊕ Fin n) k) (d : (Fin m ⊕ Fin n) →₀ ℕ) :
    MvPolynomial.coeff d (bihomPart a b g) =
      if xDeg d = a ∧ yDeg d = b then MvPolynomial.coeff d g else 0 := by
  simp only [bihomPart, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum]
  by_cases hd : d ∈ g.support
  · rw [Finset.sum_eq_single d]
    · split_ifs <;> simp
    · intro d' _ hne; split_ifs <;> simp [MvPolynomial.coeff_monomial, hne]
    · intro h; exact absurd hd h
  · rw [MvPolynomial.notMem_support_iff.mp hd, ite_self]
    apply Finset.sum_eq_zero; intro d' hd'
    have hne : d' ≠ d := fun h => hd (h ▸ hd')
    split_ifs <;> simp [MvPolynomial.coeff_monomial, hne]

lemma bihomPart_eq_self {a b : ℕ} {g : MvPolynomial (Fin m ⊕ Fin n) k} (h : IsBihom g a b) :
    bihomPart a b g = g := by
  ext d; rw [coeff_bihomPart]
  by_cases hd : d ∈ g.support
  · have hh := h d hd; exact if_pos hh
  · rw [MvPolynomial.notMem_support_iff.mp hd, ite_self]

lemma bihomPart_mul_bihom {a b c d : ℕ}
    (q g : MvPolynomial (Fin m ⊕ Fin n) k) (hg : IsBihom g c d) :
    bihomPart a b (q * g) =
      if c ≤ a ∧ d ≤ b then bihomPart (a - c) (b - d) q * g else 0 := by
  ext e
  rw [coeff_bihomPart]
  by_cases hle : c ≤ a ∧ d ≤ b
  · rw [if_pos hle, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    split_ifs with he
    · apply Finset.sum_congr rfl; intro ⟨e₁, e₂⟩ hmem
      have hadd : e₁ + e₂ = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
      rw [coeff_bihomPart]
      by_cases he₂ : e₂ ∈ g.support
      · obtain ⟨hx₂, hy₂⟩ := hg e₂ he₂
        change xDeg e₂ = c at hx₂; change yDeg e₂ = d at hy₂
        have hx : xDeg e₁ + xDeg e₂ = xDeg e := by rw [← hadd, xDeg_add]
        have hy : yDeg e₁ + yDeg e₂ = yDeg e := by rw [← hadd, yDeg_add]
        dsimp only
        rw [if_pos ⟨by omega, by omega⟩]
      · simp [MvPolynomial.notMem_support_iff.mp he₂]
    · symm; apply Finset.sum_eq_zero; intro ⟨e₁, e₂⟩ hmem
      have hadd : e₁ + e₂ = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
      rw [coeff_bihomPart]
      by_cases he₂ : e₂ ∈ g.support
      · obtain ⟨hx₂, hy₂⟩ := hg e₂ he₂
        change xDeg e₂ = c at hx₂; change yDeg e₂ = d at hy₂
        have hx : xDeg e₁ + xDeg e₂ = xDeg e := by rw [← hadd, xDeg_add]
        have hy : yDeg e₁ + yDeg e₂ = yDeg e := by rw [← hadd, yDeg_add]
        dsimp only
        rw [if_neg (by intro ⟨h1, h2⟩; exact he ⟨by omega, by omega⟩), zero_mul]
      · simp [MvPolynomial.notMem_support_iff.mp he₂]
  · rw [if_neg hle, MvPolynomial.coeff_zero]
    split_ifs with he
    · rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero; intro ⟨e₁, e₂⟩ hmem
      have hadd : e₁ + e₂ = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
      by_cases he₂ : e₂ ∈ g.support
      · obtain ⟨hx₂, hy₂⟩ := hg e₂ he₂
        change xDeg e₂ = c at hx₂; change yDeg e₂ = d at hy₂
        have hx : xDeg e₁ + xDeg e₂ = xDeg e := by rw [← hadd, xDeg_add]
        have hy : yDeg e₁ + yDeg e₂ = yDeg e := by rw [← hadd, yDeg_add]
        omega
      · simp [MvPolynomial.notMem_support_iff.mp he₂]
    · rfl

lemma isBihom_bihomPart (a b : ℕ) (g : MvPolynomial (Fin m ⊕ Fin n) k) :
    IsBihom (bihomPart a b g) a b := by
  intro d hd
  have := MvPolynomial.mem_support_iff.mp hd
  rw [coeff_bihomPart] at this
  by_contra h
  change ¬ (xDeg d = a ∧ yDeg d = b) at h
  rw [if_neg h] at this; exact this rfl

/-- Product of `z_{xs[r], ys[r]}` over paired lists. -/
noncomputable def zipProd (xs : List (Fin m)) (ys : List (Fin n)) :
    MvPolynomial (Fin m × Fin n) k :=
  ((xs.zip ys).map MvPolynomial.X).prod

lemma zipProd_nil_left (ys : List (Fin n)) : zipProd (k := k) (m := m) [] ys = 1 := by simp [zipProd]
lemma zipProd_nil_right (xs : List (Fin m)) : zipProd (k := k) (n := n) xs [] = 1 := by simp [zipProd]
lemma zipProd_cons (i : Fin m) (xs : List (Fin m)) (j : Fin n) (ys : List (Fin n)) :
    zipProd (k := k) (i :: xs) (j :: ys) = MvPolynomial.X (i, j) * zipProd xs ys := by
  simp [zipProd]

lemma zipProd_append {xs₁ xs₂ : List (Fin m)} {ys₁ ys₂ : List (Fin n)}
    (hlen : xs₁.length = ys₁.length) :
    zipProd (k := k) (xs₁ ++ xs₂) (ys₁ ++ ys₂) = zipProd xs₁ ys₁ * zipProd xs₂ ys₂ := by
  simp [zipProd, List.zip_append hlen]

lemma zipProd_isHomogeneous {xs : List (Fin m)} {ys : List (Fin n)}
    (hlen : xs.length = ys.length) :
    (zipProd (k := k) xs ys).IsHomogeneous xs.length := by
  induction xs generalizing ys with
  | nil => simp [zipProd, MvPolynomial.isHomogeneous_one]
  | cons i xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons j ys =>
      rw [zipProd_cons, List.length_cons, add_comm]
      exact (MvPolynomial.isHomogeneous_X _ _).mul (ih (by simpa using hlen))

lemma segreMap_zipProd {xs : List (Fin m)} {ys : List (Fin n)} (hlen : xs.length = ys.length) :
    segreMap k m n (zipProd xs ys) =
      (xs.map fun i => MvPolynomial.X (Sum.inl i)).prod *
      (ys.map fun j => MvPolynomial.X (Sum.inr j)).prod := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [zipProd]
    | cons _ _ => simp at hlen
  | cons i xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons j ys =>
      rw [zipProd_cons, map_mul, ih (by simpa using hlen)]
      simp only [segreMap, MvPolynomial.aeval_X, List.map_cons, List.prod_cons]
      ring

/-- The ideal generated by the `2 × 2` Segre minors. -/
noncomputable def minorIdeal (k : Type*) [CommRing k] (m n : ℕ) :
    Ideal (MvPolynomial (Fin m × Fin n) k) :=
  Ideal.span { g | ∃ i₁ i₂ j₁ j₂, g = segreMinor k m n i₁ i₂ j₁ j₂ }

lemma zipProd_sub_swap_y_mem (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) (xs : List (Fin m)) (ys : List (Fin n)) :
    zipProd (k := k) (i₁ :: i₂ :: xs) (j₁ :: j₂ :: ys) -
      zipProd (k := k) (i₁ :: i₂ :: xs) (j₂ :: j₁ :: ys) ∈ minorIdeal k m n := by
  simp only [zipProd_cons]
  have heq : MvPolynomial.X (i₁, j₁) * (MvPolynomial.X (i₂, j₂) * zipProd (k := k) xs ys) -
      MvPolynomial.X (i₁, j₂) * (MvPolynomial.X (i₂, j₁) * zipProd xs ys) =
      segreMinor k m n i₁ i₂ j₁ j₂ * zipProd xs ys := by
    unfold segreMinor; ring
  rw [heq]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i₁, i₂, j₁, j₂, rfl⟩)

lemma zipProd_sub_swap_x_mem (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) (xs : List (Fin m)) (ys : List (Fin n)) :
    zipProd (k := k) (i₁ :: i₂ :: xs) (j₁ :: j₂ :: ys) -
      zipProd (k := k) (i₂ :: i₁ :: xs) (j₁ :: j₂ :: ys) ∈ minorIdeal k m n := by
  have heq : zipProd (k := k) (i₂ :: i₁ :: xs) (j₁ :: j₂ :: ys) =
      zipProd (k := k) (i₁ :: i₂ :: xs) (j₂ :: j₁ :: ys) := by
    simp only [zipProd_cons]; ring
  rw [heq]; exact zipProd_sub_swap_y_mem i₁ i₂ j₁ j₂ xs ys

lemma zipProd_sub_perm_y_mem (xs : List (Fin m)) {ys₁ ys₂ : List (Fin n)}
    (hlen : xs.length = ys₁.length) (hp : ys₁.Perm ys₂) :
    zipProd (k := k) xs ys₁ - zipProd (k := k) xs ys₂ ∈ minorIdeal k m n := by
  induction hp generalizing xs with
  | nil => simp
  | cons j _ ih =>
    cases xs with
    | nil => simp at hlen
    | cons i xs =>
      simp only [zipProd_cons, ← mul_sub]
      exact Ideal.mul_mem_left _ _ (ih xs (by simpa using hlen))
  | swap j₁ j₂ ys =>
    cases xs with
    | nil => simp at hlen
    | cons i₁ xs =>
      cases xs with
      | nil => simp at hlen
      | cons i₂ xs => exact zipProd_sub_swap_y_mem i₁ i₂ j₂ j₁ xs ys
  | trans hp₁ _ ih₁ ih₂ =>
    have hl2 : xs.length = _ := hlen.trans hp₁.length_eq
    have := Ideal.add_mem _ (ih₁ xs hlen) (ih₂ xs hl2)
    simpa [sub_add_sub_cancel] using this

lemma zipProd_sub_perm_x_mem {xs₁ xs₂ : List (Fin m)} (ys : List (Fin n))
    (hlen : xs₁.length = ys.length) (hp : xs₁.Perm xs₂) :
    zipProd (k := k) xs₁ ys - zipProd (k := k) xs₂ ys ∈ minorIdeal k m n := by
  induction hp generalizing ys with
  | nil => simp
  | cons i _ ih =>
    cases ys with
    | nil => simp at hlen
    | cons j ys =>
      simp only [zipProd_cons, ← mul_sub]
      exact Ideal.mul_mem_left _ _ (ih ys (by simpa using hlen))
  | swap i₁ i₂ xs =>
    cases ys with
    | nil => simp at hlen
    | cons j₁ ys =>
      cases ys with
      | nil => simp at hlen
      | cons j₂ ys => exact zipProd_sub_swap_x_mem i₂ i₁ j₁ j₂ xs ys
  | trans hp₁ _ ih₁ ih₂ =>
    have hl2 : _ = ys.length := hp₁.length_eq.symm.trans hlen
    have := Ideal.add_mem _ (ih₁ ys hlen) (ih₂ ys hl2)
    simpa [sub_add_sub_cancel] using this

/-- Expand a `Finsupp` exponent into a list of variables (with multiplicity). -/
noncomputable def expToList {α : Type*} (d : α →₀ ℕ) : List α :=
  (d.sum fun a e => Multiset.replicate e a).toList

lemma expToList_length {α : Type*} (d : α →₀ ℕ) :
    (expToList d).length = d.sum fun _ e => e := by
  induction d using Finsupp.induction with
  | zero => simp [expToList]
  | single_add a e d ha he ih =>
    unfold expToList at ih ⊢
    rw [Multiset.length_toList] at ih ⊢
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Multiset.replicate_add _ _ _),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index rfl,
      Multiset.card_add, Multiset.card_replicate, ih]

lemma list_prod_X_expToList {α : Type*} (d : α →₀ ℕ) :
    ((expToList d).map (MvPolynomial.X (R := k))).prod = MvPolynomial.monomial d 1 := by
  induction d using Finsupp.induction with
  | zero => simp [expToList]
  | single_add a e d ha he ih =>
    have hm : ((Finsupp.single a e + d).sum fun x c => Multiset.replicate c x) =
        Multiset.replicate e a + d.sum fun x c => Multiset.replicate c x := by
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Multiset.replicate_add _ _ _)]
      congr 1; exact Finsupp.sum_single_index (by simp)
    have hperm : (expToList (Finsupp.single a e + d)).Perm (List.replicate e a ++ expToList d) := by
      rw [← Multiset.coe_eq_coe]
      change ((expToList (Finsupp.single a e + d) : Multiset α)) =
        (List.replicate e a : Multiset α) + (expToList d : Multiset α)
      simp only [expToList, Multiset.coe_toList, Multiset.coe_replicate]
      exact hm
    rw [(hperm.map (MvPolynomial.X (R := k))).prod_eq, List.map_append, List.prod_append,
      List.map_replicate, List.prod_replicate, ih]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]

/-- The `x`-marginal of a `Fin m × Fin n` exponent. -/
noncomputable def xMarg (d : (Fin m × Fin n) →₀ ℕ) : Fin m →₀ ℕ :=
  d.sum fun p e => Finsupp.single p.1 e

/-- The `y`-marginal of a `Fin m × Fin n` exponent. -/
noncomputable def yMarg (d : (Fin m × Fin n) →₀ ℕ) : Fin n →₀ ℕ :=
  d.sum fun p e => Finsupp.single p.2 e

/-- The combined `(x, y)` exponent in `Fin m ⊕ Fin n`. -/
noncomputable def xyExp (dx : Fin m →₀ ℕ) (dy : Fin n →₀ ℕ) : (Fin m ⊕ Fin n) →₀ ℕ :=
  (dx.sum fun i e => Finsupp.single (Sum.inl i) e) +
  (dy.sum fun j e => Finsupp.single (Sum.inr j) e)

lemma xMarg_sum_eq (d : (Fin m × Fin n) →₀ ℕ) :
    (xMarg d).sum (fun _ e => e) = d.sum fun _ e => e := by
  induction d using Finsupp.induction with
  | zero => simp [xMarg]
  | single_add p e d hp he ih =>
    unfold xMarg at ih ⊢
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _),
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih]
    simp [Finsupp.sum_single_index]

lemma yMarg_sum_eq (d : (Fin m × Fin n) →₀ ℕ) :
    (yMarg d).sum (fun _ e => e) = d.sum fun _ e => e := by
  induction d using Finsupp.induction with
  | zero => simp [yMarg]
  | single_add p e d hp he ih =>
    unfold yMarg at ih ⊢
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _),
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih]
    simp [Finsupp.sum_single_index]

lemma segreMap_monomial (d : (Fin m × Fin n) →₀ ℕ) (c : k) :
    segreMap k m n (MvPolynomial.monomial d c) =
      MvPolynomial.monomial (xyExp (xMarg d) (yMarg d)) c := by
  rw [MvPolynomial.monomial_eq, map_mul, segreMap, MvPolynomial.aeval_C]
  have hprod : MvPolynomial.aeval (fun p : Fin m × Fin n =>
      (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) : MvPolynomial (Fin m ⊕ Fin n) k))
      (d.prod fun p e => (MvPolynomial.X p : MvPolynomial (Fin m × Fin n) k) ^ e) =
      MvPolynomial.monomial (xyExp (xMarg d) (yMarg d)) 1 := by
    induction d using Finsupp.induction with
    | zero => simp [xyExp, xMarg, yMarg]
    | single_add p e d hp he ih =>
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        map_mul, ih, Finsupp.prod_single_index (h := fun x (e : ℕ) => (MvPolynomial.X x : MvPolynomial (Fin m × Fin n) k) ^ e) (pow_zero _),
        map_pow, MvPolynomial.aeval_X, mul_pow]
      have hx : xMarg (Finsupp.single p e + d) = Finsupp.single p.1 e + xMarg d := by
        unfold xMarg
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _)]
        simp [Finsupp.sum_single_index]
      have hy : yMarg (Finsupp.single p e + d) = Finsupp.single p.2 e + yMarg d := by
        unfold yMarg
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _)]
        simp [Finsupp.sum_single_index]
      have hxy : xyExp (Finsupp.single p.1 e + xMarg d) (Finsupp.single p.2 e + yMarg d) =
          Finsupp.single (Sum.inl p.1) e + Finsupp.single (Sum.inr p.2) e +
          xyExp (xMarg d) (yMarg d) := by
        unfold xyExp
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _),
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _)]
        simp [Finsupp.sum_single_index]; abel
      rw [hx, hy, hxy, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]; simp
  rw [show MvPolynomial.aeval _ (d.prod fun p e => MvPolynomial.X p ^ e) = _ from hprod]
  change MvPolynomial.C c * MvPolynomial.monomial _ 1 = _
  rw [MvPolynomial.C_mul_monomial, mul_one]

lemma xyExp_inj {dx₁ dx₂ : Fin m →₀ ℕ} {dy₁ dy₂ : Fin n →₀ ℕ}
    (h : xyExp dx₁ dy₁ = xyExp dx₂ dy₂) : dx₁ = dx₂ ∧ dy₁ = dy₂ := by
  have hx_val : ∀ (dx : Fin m →₀ ℕ) (dy : Fin n →₀ ℕ) (i : Fin m),
      xyExp dx dy (Sum.inl i) = dx i := by
    intro dx dy i; unfold xyExp
    rw [Finsupp.add_apply]
    have h1 : (dx.sum fun a e => Finsupp.single (Sum.inl a : Fin m ⊕ Fin n) e) (Sum.inl i) = dx i := by
      induction dx using Finsupp.induction with
      | zero => simp
      | single_add a e d _ _ ih =>
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _),
          Finsupp.add_apply, ih, Finsupp.sum_single_index (Finsupp.single_zero _)]
        by_cases ha : a = i <;> simp [ha]
    have h2 : (dy.sum fun b e => Finsupp.single (Sum.inr b : Fin m ⊕ Fin n) e) (Sum.inl i) = 0 := by
      induction dy using Finsupp.induction with
      | zero => simp
      | single_add b e d _ _ ih =>
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _),
          Finsupp.add_apply, ih, Finsupp.sum_single_index (Finsupp.single_zero _)]; simp
    rw [h1, h2, add_zero]
  have hy_val : ∀ (dx : Fin m →₀ ℕ) (dy : Fin n →₀ ℕ) (j : Fin n),
      xyExp dx dy (Sum.inr j) = dy j := by
    intro dx dy j; unfold xyExp
    rw [Finsupp.add_apply]
    have h1 : (dx.sum fun a e => Finsupp.single (Sum.inl a : Fin m ⊕ Fin n) e) (Sum.inr j) = 0 := by
      induction dx using Finsupp.induction with
      | zero => simp
      | single_add a e d _ _ ih =>
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _),
          Finsupp.add_apply, ih, Finsupp.sum_single_index (Finsupp.single_zero _)]; simp
    have h2 : (dy.sum fun b e => Finsupp.single (Sum.inr b : Fin m ⊕ Fin n) e) (Sum.inr j) = dy j := by
      induction dy using Finsupp.induction with
      | zero => simp
      | single_add b e d _ _ ih =>
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _),
          Finsupp.add_apply, ih, Finsupp.sum_single_index (Finsupp.single_zero _)]
        by_cases hb : b = j <;> simp [hb]
    rw [h1, h2, zero_add]
  exact ⟨Finsupp.ext fun i => by rw [← hx_val dx₁ dy₁ i, ← hx_val dx₂ dy₂ i, h],
    Finsupp.ext fun j => by rw [← hy_val dx₁ dy₁ j, ← hy_val dx₂ dy₂ j, h]⟩

lemma zipProd_sub_monomial_mem (d : (Fin m × Fin n) →₀ ℕ) :
    MvPolynomial.monomial d (1 : k) -
      zipProd ((expToList (xMarg d)).mergeSort (· ≤ ·))
        ((expToList (yMarg d)).mergeSort (· ≤ ·)) ∈ minorIdeal k m n := by
  let ps : List (Fin m × Fin n) := expToList d
  let xs : List (Fin m) := ps.map Prod.fst
  let ys : List (Fin n) := ps.map Prod.snd
  have hmon : MvPolynomial.monomial d (1 : k) = zipProd xs ys := by
    rw [← list_prod_X_expToList (k := k) d]
    unfold zipProd
    congr 1; simp only [xs, ys, ps]
    clear xs ys ps
    induction (expToList d) with
    | nil => simp
    | cons a l ih => simp [ih]
  have hpx : xs.Perm (expToList (xMarg d)) := by
    rw [← Multiset.coe_eq_coe]
    have h1 : (xs : Multiset (Fin m)) = (d.sum fun p e => Multiset.replicate e p).map Prod.fst := by
      dsimp only [xs, ps, expToList]
      exact (Multiset.map_coe Prod.fst _).symm.trans (by rw [Multiset.coe_toList])
    have h2 : (expToList (xMarg d) : Multiset (Fin m)) =
        (xMarg d).sum fun i e => Multiset.replicate e i := Multiset.coe_toList _
    rw [h1, h2]; unfold xMarg
    clear h1 h2 xs ys ps hmon
    induction d using Finsupp.induction with
    | zero => simp
    | single_add p e d _ _ ih =>
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Multiset.replicate_add _ _ _),
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _),
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Multiset.replicate_add _ _ _),
        Multiset.map_add, ih]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), Multiset.map_replicate]
  have hpy : ys.Perm (expToList (yMarg d)) := by
    rw [← Multiset.coe_eq_coe]
    have h1 : (ys : Multiset (Fin n)) = (d.sum fun p e => Multiset.replicate e p).map Prod.snd := by
      dsimp only [ys, ps, expToList]
      exact (Multiset.map_coe Prod.snd _).symm.trans (by rw [Multiset.coe_toList])
    have h2 : (expToList (yMarg d) : Multiset (Fin n)) =
        (yMarg d).sum fun j e => Multiset.replicate e j := Multiset.coe_toList _
    rw [h1, h2]; unfold yMarg
    clear h1 h2 xs ys ps hmon hpx
    induction d using Finsupp.induction with
    | zero => simp
    | single_add p e d _ _ ih =>
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Multiset.replicate_add _ _ _),
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _),
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Multiset.replicate_add _ _ _),
        Multiset.map_add, ih]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), Multiset.map_replicate]
  have hpxs : xs.Perm ((expToList (xMarg d)).mergeSort (· ≤ ·)) :=
    hpx.trans (List.mergeSort_perm _ _).symm
  have hpys : ys.Perm ((expToList (yMarg d)).mergeSort (· ≤ ·)) :=
    hpy.trans (List.mergeSort_perm _ _).symm
  have hlen : xs.length = ys.length := by simp [xs, ys]
  have h1 := zipProd_sub_perm_x_mem (k := k) ys hlen hpxs
  have h2 := zipProd_sub_perm_y_mem (k := k) ((expToList (xMarg d)).mergeSort (· ≤ ·))
    (hpxs.length_eq.symm.trans hlen) hpys
  rw [hmon]
  simpa [sub_add_sub_cancel] using Ideal.add_mem _ h1 h2

/-- Exact kernel of the Segre map equals the ideal of `2 × 2` minors. -/
lemma ker_segreMap_eq_minorIdeal :
    RingHom.ker (segreMap k m n).toRingHom = minorIdeal k m n := by
  apply le_antisymm
  · intro F hF
    have hσF : segreMap k m n F = 0 := hF
    let canon (d : (Fin m × Fin n) →₀ ℕ) : MvPolynomial (Fin m × Fin n) k :=
      zipProd ((expToList (xMarg d)).mergeSort (· ≤ ·))
        ((expToList (yMarg d)).mergeSort (· ≤ ·))
    let F₀ := F.support.sum fun d => MvPolynomial.C (MvPolynomial.coeff d F) * canon d
    have hdiff : F - F₀ ∈ minorIdeal k m n := by
      have hFeq : F = F.support.sum fun d => MvPolynomial.C (MvPolynomial.coeff d F) * MvPolynomial.monomial d 1 := by
        conv_lhs => rw [F.as_sum]
        apply Finset.sum_congr rfl; intro d _; simp [MvPolynomial.C_mul_monomial]
      rw [hFeq]
      rw [← Finset.sum_sub_distrib]
      apply Ideal.sum_mem; intro d _
      rw [← mul_sub]
      exact Ideal.mul_mem_left _ _ (zipProd_sub_monomial_mem d)
    have hF₀_zero : F₀ = 0 := by
      let pairs : Finset ((Fin m →₀ ℕ) × (Fin n →₀ ℕ)) := F.support.image fun d => (xMarg d, yMarg d)
      have hgroup : F₀ = pairs.sum fun q =>
          MvPolynomial.C (F.support.sum fun d => if (xMarg d, yMarg d) = q then MvPolynomial.coeff d F else 0) *
          zipProd ((expToList q.1).mergeSort (· ≤ ·)) ((expToList q.2).mergeSort (· ≤ ·)) := by
        simp only [F₀, map_sum, Finset.sum_mul, canon]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d hd
        rw [Finset.sum_eq_single (xMarg d, yMarg d)]
        · simp
        · intro q _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_image_of_mem _ hd) h
      rw [hgroup]
      apply Finset.sum_eq_zero; intro ⟨dx, dy⟩ _
      have hc : (F.support.sum fun d => if (xMarg d, yMarg d) = (dx, dy) then MvPolynomial.coeff d F else 0) = 0 := by
        have h0 := congrArg (MvPolynomial.coeff (xyExp dx dy)) hσF
        rw [MvPolynomial.coeff_zero] at h0
        rw [F.as_sum, map_sum] at h0
        simp only [segreMap_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h0
        have hsum_eq : (F.support.sum fun d => if (xMarg d, yMarg d) = (dx, dy) then MvPolynomial.coeff d F else 0) =
            F.support.sum fun x => if xyExp (xMarg x) (yMarg x) = xyExp dx dy then MvPolynomial.coeff x F else 0 := by
          apply Finset.sum_congr rfl; intro d _
          by_cases heq : (xMarg d, yMarg d) = (dx, dy)
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
          · rw [if_neg heq, if_neg (fun h => heq (Prod.ext (xyExp_inj h).1 (xyExp_inj h).2))]
        exact hsum_eq.trans h0
      rw [hc, map_zero, zero_mul]
    rw [hF₀_zero, sub_zero] at hdiff
    exact hdiff
  · rw [minorIdeal, Ideal.span_le]
    rintro g ⟨i₁, i₂, j₁, j₂, rfl⟩
    change segreMap k m n (segreMinor k m n i₁ i₂ j₁ j₂) = 0
    simp [segreMinor, segreMap]; ring

/-- `segreMap` takes degree-`D` homogeneous polynomials to bidegree-`(D, D)` polynomials. -/
lemma segreMap_isBihom {D : ℕ} {F : MvPolynomial (Fin m × Fin n) k} (hF : F.IsHomogeneous D) :
    IsBihom (segreMap k m n F) D D := by
  have hFeq : F = F.support.sum fun d => MvPolynomial.monomial d (MvPolynomial.coeff d F) := F.as_sum
  rw [hFeq, map_sum]
  have hsum : ∀ (S : Finset ((Fin m × Fin n) →₀ ℕ)),
      (∀ d ∈ S, IsBihom (segreMap k m n (MvPolynomial.monomial d (MvPolynomial.coeff d F))) D D) →
      IsBihom (S.sum fun d => segreMap k m n (MvPolynomial.monomial d (MvPolynomial.coeff d F))) D D := by
    intro S hS; induction S using Finset.cons_induction with
    | empty => simp [isBihom_zero]
    | cons a S ha ih =>
      rw [Finset.sum_cons]
      exact isBihom_add (hS a (by simp)) (ih fun d hd => hS d (by simp [hd]))
  apply hsum; intro d hd
  rw [segreMap_monomial]
  have hdeg : d.sum (fun _ e => e) = D := by
    have := hF (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply] using this
  intro e he
  have hed : e = xyExp (xMarg d) (yMarg d) := by
    by_contra hne; have := MvPolynomial.mem_support_iff.mp he
    simp [MvPolynomial.coeff_monomial, Ne.symm hne] at this
  subst hed
  have hx : xDeg (xyExp (xMarg d) (yMarg d)) = (xMarg d).sum fun _ e => e := by
    unfold xDeg xyExp
    rw [Finsupp.sum_add_index' (fun v => by cases v <;> rfl) (fun v _ _ => by cases v <;> rfl)]
    have h1 : ∀ (dx : Fin m →₀ ℕ),
        (dx.sum fun i e => Finsupp.single (Sum.inl i : Fin m ⊕ Fin n) e).sum
          (fun v e => match v with | Sum.inl _ => e | Sum.inr _ => 0) = dx.sum fun _ e => e := by
      intro dx; induction dx using Finsupp.induction with
      | zero => simp
      | single_add a e d _ _ ih =>
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _),
          Finsupp.sum_add_index' (fun v => by cases v <;> rfl) (fun v _ _ => by cases v <;> rfl),
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih]; simp [Finsupp.sum_single_index]
    have h2 : ∀ (dy : Fin n →₀ ℕ),
        (dy.sum fun j e => Finsupp.single (Sum.inr j : Fin m ⊕ Fin n) e).sum
          (fun v e => match v with | Sum.inl _ => e | Sum.inr _ => 0) = 0 := by
      intro dy; induction dy using Finsupp.induction with
      | zero => simp
      | single_add b e d _ _ ih =>
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _),
          Finsupp.sum_add_index' (fun v => by cases v <;> rfl) (fun v _ _ => by cases v <;> rfl), ih]; simp [Finsupp.sum_single_index]
    rw [h1, h2, add_zero]
  have hy : yDeg (xyExp (xMarg d) (yMarg d)) = (yMarg d).sum fun _ e => e := by
    unfold yDeg xyExp
    rw [Finsupp.sum_add_index' (fun v => by cases v <;> rfl) (fun v _ _ => by cases v <;> rfl)]
    have h1 : ∀ (dx : Fin m →₀ ℕ),
        (dx.sum fun i e => Finsupp.single (Sum.inl i : Fin m ⊕ Fin n) e).sum
          (fun v e => match v with | Sum.inl _ => 0 | Sum.inr _ => e) = 0 := by
      intro dx; induction dx using Finsupp.induction with
      | zero => simp
      | single_add a e d _ _ ih =>
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _),
          Finsupp.sum_add_index' (fun v => by cases v <;> rfl) (fun v _ _ => by cases v <;> rfl), ih]; simp [Finsupp.sum_single_index]
    have h2 : ∀ (dy : Fin n →₀ ℕ),
        (dy.sum fun j e => Finsupp.single (Sum.inr j : Fin m ⊕ Fin n) e).sum
          (fun v e => match v with | Sum.inl _ => 0 | Sum.inr _ => e) = dy.sum fun _ e => e := by
      intro dy; induction dy using Finsupp.induction with
      | zero => simp
      | single_add b e d _ _ ih =>
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _),
          Finsupp.sum_add_index' (fun v => by cases v <;> rfl) (fun v _ _ => by cases v <;> rfl),
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih]; simp [Finsupp.sum_single_index]
    rw [h1, h2, zero_add]
  exact ⟨hx.trans ((xMarg_sum_eq d).trans hdeg), hy.trans ((yMarg_sum_eq d).trans hdeg)⟩

lemma segreMap_homogeneousComponent (D : ℕ) (F : MvPolynomial (Fin m × Fin n) k) :
    bihomPart D D (segreMap k m n F) = segreMap k m n (MvPolynomial.homogeneousComponent D F) := by
  have hdec : F = Finset.sum (Finset.range (F.totalDegree + 1)) fun d => MvPolynomial.homogeneousComponent d F :=
    (MvPolynomial.sum_homogeneousComponent F).symm
  conv_lhs => rw [hdec, map_sum, map_sum]
  by_cases hD : D ≤ F.totalDegree
  · rw [Finset.sum_eq_single D]
    · exact bihomPart_eq_self (segreMap_isBihom (MvPolynomial.homogeneousComponent_isHomogeneous D F))
    · intro d _ hne
      ext e; rw [coeff_bihomPart, MvPolynomial.coeff_zero]
      by_cases he : e ∈ (segreMap k m n (MvPolynomial.homogeneousComponent d F)).support
      · obtain ⟨hx, _⟩ := segreMap_isBihom (MvPolynomial.homogeneousComponent_isHomogeneous d F) e he
        change xDeg e = d at hx
        rw [if_neg (by intro ⟨h1, _⟩; exact hne (hx.symm.trans h1))]
      · rw [MvPolynomial.notMem_support_iff.mp he, ite_self]
    · intro h; simp [Finset.mem_range] at h; omega
  · have hz : MvPolynomial.homogeneousComponent D F = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero D F (by omega)
    rw [hz, map_zero]
    apply Finset.sum_eq_zero; intro d hd
    have hlt : d < D := by simp [Finset.mem_range] at hd; omega
    ext e; rw [coeff_bihomPart, MvPolynomial.coeff_zero]
    by_cases he : e ∈ (segreMap k m n (MvPolynomial.homogeneousComponent d F)).support
    · obtain ⟨hx, _⟩ := segreMap_isBihom (MvPolynomial.homogeneousComponent_isHomogeneous d F) e he
      change xDeg e = d at hx
      rw [if_neg (by intro ⟨h1, _⟩; omega)]
    · rw [MvPolynomial.notMem_support_iff.mp he, ite_self]

/-- Split a `Fin m ⊕ Fin n` monomial into its `x`-list and `y`-list. -/
noncomputable def xListOf (d : (Fin m ⊕ Fin n) →₀ ℕ) : List (Fin m) :=
  (d.sum fun v e => match v with | Sum.inl i => Multiset.replicate e i | Sum.inr _ => 0).toList

noncomputable def yListOf (d : (Fin m ⊕ Fin n) →₀ ℕ) : List (Fin n) :=
  (d.sum fun v e => match v with | Sum.inl _ => 0 | Sum.inr j => Multiset.replicate e j).toList

lemma xListOf_length (d : (Fin m ⊕ Fin n) →₀ ℕ) : (xListOf d).length = xDeg d := by
  induction d using Finsupp.induction with
  | zero => simp [xListOf, xDeg]
  | single_add v e d _ _ ih =>
    unfold xListOf xDeg at ih ⊢
    rw [Multiset.length_toList] at ih ⊢
    rw [Finsupp.sum_add_index' (fun u => by cases u <;> simp) (fun u _ _ => by cases u <;> simp [Multiset.replicate_add]),
      Finsupp.sum_add_index' (fun u => by cases u <;> rfl) (fun u _ _ => by cases u <;> rfl),
      Finsupp.sum_single_index (by cases v <;> simp), Finsupp.sum_single_index (by cases v <;> rfl),
      Multiset.card_add, ih]
    cases v <;> simp

lemma yListOf_length (d : (Fin m ⊕ Fin n) →₀ ℕ) : (yListOf d).length = yDeg d := by
  induction d using Finsupp.induction with
  | zero => simp [yListOf, yDeg]
  | single_add v e d _ _ ih =>
    unfold yListOf yDeg at ih ⊢
    rw [Multiset.length_toList] at ih ⊢
    rw [Finsupp.sum_add_index' (fun u => by cases u <;> simp) (fun u _ _ => by cases u <;> simp [Multiset.replicate_add]),
      Finsupp.sum_add_index' (fun u => by cases u <;> rfl) (fun u _ _ => by cases u <;> rfl),
      Finsupp.sum_single_index (by cases v <;> simp), Finsupp.sum_single_index (by cases v <;> rfl),
      Multiset.card_add, ih]
    cases v <;> simp

lemma prod_xListOf_mul_yListOf (d : (Fin m ⊕ Fin n) →₀ ℕ) :
    ((xListOf d).map fun i => (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin n) k)).prod *
    ((yListOf d).map fun j => (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin n) k)).prod =
    MvPolynomial.monomial d 1 := by
  induction d using Finsupp.induction with
  | zero => simp [xListOf, yListOf]
  | single_add v e d _ _ ih =>
    cases v with
    | inl i =>
      have hx : ((xListOf (Finsupp.single (Sum.inl i) e + d)).Perm (List.replicate e i ++ xListOf d)) := by
        rw [← Multiset.coe_eq_coe]
        change (xListOf (Finsupp.single (Sum.inl i) e + d) : Multiset (Fin m)) =
          (List.replicate e i : Multiset (Fin m)) + (xListOf d : Multiset (Fin m))
        simp only [xListOf, Multiset.coe_toList, Multiset.coe_replicate]
        rw [Finsupp.sum_add_index' (fun u => by cases u <;> simp) (fun u _ _ => by cases u <;> simp [Multiset.replicate_add])]
        congr 1; exact Finsupp.sum_single_index (by simp)
      have hy : yListOf (Finsupp.single (Sum.inl i) e + d) = yListOf d := by
        unfold yListOf
        rw [Finsupp.sum_add_index' (fun u => by cases u <;> simp) (fun u _ _ => by cases u <;> simp [Multiset.replicate_add])]
        rw [Finsupp.sum_single_index (by simp), zero_add]
      rw [(hx.map _).prod_eq, hy, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
        mul_assoc, ih, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
    | inr j =>
      have hx : xListOf (Finsupp.single (Sum.inr j) e + d) = xListOf d := by
        unfold xListOf
        rw [Finsupp.sum_add_index' (fun u => by cases u <;> simp) (fun u _ _ => by cases u <;> simp [Multiset.replicate_add])]
        rw [Finsupp.sum_single_index (by simp), zero_add]
      have hy : ((yListOf (Finsupp.single (Sum.inr j) e + d)).Perm (List.replicate e j ++ yListOf d)) := by
        rw [← Multiset.coe_eq_coe]
        change (yListOf (Finsupp.single (Sum.inr j) e + d) : Multiset (Fin n)) =
          (List.replicate e j : Multiset (Fin n)) + (yListOf d : Multiset (Fin n))
        simp only [yListOf, Multiset.coe_toList, Multiset.coe_replicate]
        rw [Finsupp.sum_add_index' (fun u => by cases u <;> simp) (fun u _ _ => by cases u <;> simp [Multiset.replicate_add])]
        congr 1; exact Finsupp.sum_single_index (by simp)
      rw [hx, (hy.map _).prod_eq, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
        mul_left_comm, ih, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]

/-- Diagonal surjectivity of `segreMap` onto bidegree-`(D, D)` polynomials. -/
lemma segreMap_surj_bihom (D : ℕ) (g : MvPolynomial (Fin m ⊕ Fin n) k) (hg : IsBihom g D D) :
    ∃ F : MvPolynomial (Fin m × Fin n) k, F.IsHomogeneous D ∧ segreMap k m n F = g := by
  let F := g.support.sum fun d => MvPolynomial.C (MvPolynomial.coeff d g) * zipProd (xListOf d) (yListOf d)
  refine ⟨F, ?_, ?_⟩
  · have hsum : ∀ (S : Finset ((Fin m ⊕ Fin n) →₀ ℕ)),
        (∀ d ∈ S, (MvPolynomial.C (MvPolynomial.coeff d g) * zipProd (xListOf d) (yListOf d)).IsHomogeneous D) →
        (S.sum fun d => MvPolynomial.C (MvPolynomial.coeff d g) * zipProd (xListOf d) (yListOf d)).IsHomogeneous D := by
      intro S hS; induction S using Finset.cons_induction with
      | empty => simp [MvPolynomial.isHomogeneous_zero]
      | cons a S ha ih =>
        rw [Finset.sum_cons]
        exact (hS a (by simp)).add (ih fun d hd => hS d (by simp [hd]))
    apply hsum; intro d hd
    obtain ⟨hx, hy⟩ := hg d hd
    have hlx : (xListOf d).length = D := (xListOf_length d).trans hx
    have hly : (yListOf d).length = D := (yListOf_length d).trans hy
    simpa [hlx] using (MvPolynomial.isHomogeneous_C _ _).mul (zipProd_isHomogeneous (hlx.trans hly.symm))
  · conv_rhs => rw [g.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro d hd
    obtain ⟨hx, hy⟩ := hg d hd
    have hlx : (xListOf d).length = D := (xListOf_length d).trans hx
    have hly : (yListOf d).length = D := (yListOf_length d).trans hy
    rw [map_mul, segreMap_zipProd (hlx.trans hly.symm), prod_xListOf_mul_yListOf]
    simp [segreMap, MvPolynomial.C_mul_monomial]

lemma zLiftX_isHomogeneous {D : ℕ} (f : MvPolynomial (Fin m) k) (α : Fin D → Fin n) :
    (zLiftX f α).IsHomogeneous D := by
  unfold zLiftX
  have hsum : ∀ (S : Finset (Fin m →₀ ℕ)),
      (∀ d ∈ S, (MvPolynomial.C (MvPolynomial.coeff d f) *
        if h : (d.sum fun i e => Multiset.replicate e i).toList.length = D then
          ∏ r : Fin D, MvPolynomial.X ((d.sum fun i e => Multiset.replicate e i).toList.get (r.cast h.symm), α r)
        else 0).IsHomogeneous D) →
      (S.sum fun d => MvPolynomial.C (MvPolynomial.coeff d f) *
        if h : (d.sum fun i e => Multiset.replicate e i).toList.length = D then
          ∏ r : Fin D, MvPolynomial.X ((d.sum fun i e => Multiset.replicate e i).toList.get (r.cast h.symm), α r)
        else 0).IsHomogeneous D := by
    intro S hS; induction S using Finset.cons_induction with
    | empty => simp [MvPolynomial.isHomogeneous_zero]
    | cons a S ha ih =>
      rw [Finset.sum_cons]; exact (hS a (by simp)).add (ih fun d hd => hS d (by simp [hd]))
  apply hsum; intro d _
  split_ifs with h
  · have hprod : (∏ r : Fin D, (MvPolynomial.X
        ((d.sum fun i e => Multiset.replicate e i).toList.get (r.cast h.symm), α r) :
        MvPolynomial (Fin m × Fin n) k)).IsHomogeneous D := by
      simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun r : Fin D => MvPolynomial.X ((d.sum fun i e => Multiset.replicate e i).toList.get (r.cast h.symm), α r))
        (fun _ => 1) (fun r _ => MvPolynomial.isHomogeneous_X _ _)
    simpa using (MvPolynomial.isHomogeneous_C _ _).mul hprod
  · simp [MvPolynomial.isHomogeneous_zero]

lemma segreMap_zLiftX {D : ℕ} {f : MvPolynomial (Fin m) k} (hf : f.IsHomogeneous D) (α : Fin D → Fin n) :
    segreMap k m n (zLiftX f α) =
      (∏ r : Fin D, MvPolynomial.X (Sum.inr (α r))) * MvPolynomial.rename Sum.inl f := by
  unfold zLiftX; rw [map_sum]
  conv_rhs => rw [f.as_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d hd
  have hlen : (d.sum fun i e => Multiset.replicate e i).toList.length = D := by
    rw [show (d.sum fun i e => Multiset.replicate e i).toList = expToList d from rfl, expToList_length]
    simpa [Finsupp.weight_apply] using hf (MvPolynomial.mem_support_iff.mp hd)
  rw [dif_pos hlen, map_mul, map_prod]
  simp only [segreMap, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.prod_mul_distrib]
  have hpx : (∏ r : Fin D, (MvPolynomial.X (Sum.inl ((expToList d).get (r.cast hlen.symm))) :
      MvPolynomial (Fin m ⊕ Fin n) k)) = MvPolynomial.rename Sum.inl (MvPolynomial.monomial d 1) := by
    have h1 := prod_of_len_eq (expToList d) D hlen (fun i => (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin n) k))
    rw [h1, ← list_prod_X_expToList (k := k) d, map_list_prod, List.map_map]
    congr 1; apply List.map_congr_left; intro i _; simp
  rw [show (∏ r : Fin D, (MvPolynomial.X (Sum.inl ((d.sum fun i e => Multiset.replicate e i).toList.get (r.cast hlen.symm))) :
      MvPolynomial (Fin m ⊕ Fin n) k)) =
      MvPolynomial.rename Sum.inl (MvPolynomial.monomial d 1) from hpx]
  have halg : (algebraMap k (MvPolynomial (Fin m ⊕ Fin n) k)) (MvPolynomial.coeff d f) =
      MvPolynomial.C (MvPolynomial.coeff d f) := rfl
  rw [halg, MvPolynomial.rename_monomial]
  have hc : (MvPolynomial.C (MvPolynomial.coeff d f) : MvPolynomial (Fin m ⊕ Fin n) k) *
      MvPolynomial.monomial (Finsupp.mapDomain Sum.inl d) 1 =
      MvPolynomial.monomial (Finsupp.mapDomain Sum.inl d) (MvPolynomial.coeff d f) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  calc (MvPolynomial.C (MvPolynomial.coeff d f) : MvPolynomial (Fin m ⊕ Fin n) k) *
        (MvPolynomial.monomial (Finsupp.mapDomain Sum.inl d) 1 * ∏ r : Fin D, MvPolynomial.X (Sum.inr (α r)))
      = (∏ r : Fin D, MvPolynomial.X (Sum.inr (α r))) *
        (MvPolynomial.C (MvPolynomial.coeff d f) * MvPolynomial.monomial (Finsupp.mapDomain Sum.inl d) 1) := by ring
    _ = (∏ r : Fin D, MvPolynomial.X (Sum.inr (α r))) *
        MvPolynomial.monomial (Finsupp.mapDomain Sum.inl d) (MvPolynomial.coeff d f) := by rw [hc]
    _ = _ := by rw [MvPolynomial.rename_monomial]

/-- Homogeneity of an ideal generated by homogeneous elements. -/
lemma ideal_span_isHomogeneous {σ : Type*} [DecidableEq σ] {G : Set (MvPolynomial σ k)}
    (hG : ∀ g ∈ G, ∃ D, g.IsHomogeneous D) :
    ∀ g ∈ Ideal.span G, ∀ D, MvPolynomial.homogeneousComponent D g ∈ Ideal.span G := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    intro D; obtain ⟨Dx, hDx⟩ := hG x hx
    by_cases heq : D = Dx
    · subst heq
      rw [MvPolynomial.homogeneousComponent_eq_self hDx]
      exact Ideal.subset_span hx
    · have hzero : MvPolynomial.homogeneousComponent D x = 0 := by
        ext e; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
        split_ifs with hd
        · by_contra hne
          have h1 : e.sum (fun _ c => c) = Dx := by simpa [Finsupp.weight_apply] using hDx hne
          have h2 : e.sum (fun _ c => c) = D := by simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using hd
          exact heq (h2.symm.trans h1)
        · rfl
      rw [hzero]; exact Ideal.zero_mem _
  | zero => intro D; rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ ihx ihy =>
    intro D; rw [map_add]; exact Ideal.add_mem _ (ihx D) (ihy D)
  | smul r x _ ihx =>
    intro D; rw [smul_eq_mul]
    have hmul : MvPolynomial.homogeneousComponent D (r * x) =
        Finset.sum (Finset.range (D + 1)) fun i =>
          MvPolynomial.homogeneousComponent i r * MvPolynomial.homogeneousComponent (D - i) x := by
      ext e
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
      trans (Finset.sum (Finset.range (D + 1)) fun i =>
          (Finset.HasAntidiagonal.antidiagonal e).sum fun p =>
            (if p.1.degree = i then MvPolynomial.coeff p.1 r else 0) *
            (if p.2.degree = D - i then MvPolynomial.coeff p.2 x else 0))
      swap
      · apply Finset.sum_congr rfl; intro i _
        rw [MvPolynomial.coeff_mul]
        apply Finset.sum_congr rfl; intro p _
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      rw [MvPolynomial.coeff_mul]
      split_ifs with he
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ⟨e₁, e₂⟩ hmem
        have hadd : e₁ + e₂ = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
        have hd : e₁.sum (fun _ c => c) + e₂.sum (fun _ c => c) = D := by
          have := Finsupp.sum_add_index' (f := e₁) (g := e₂) (h := fun _ c => c)
            (fun _ => rfl) (fun _ _ _ => rfl)
          rw [hadd] at this
          exact this.symm.trans (by simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using he)
        rw [Finset.sum_eq_single (e₁.sum fun _ c => c)]
        · rw [if_pos (show e₁.degree = e₁.sum (fun _ c => c) from rfl),
              if_pos (show e₂.degree = D - e₁.sum (fun _ c => c) from by change e₂.sum (fun _ c => c) = _; omega)]
        · intro i _ hi
          have hni : e₁.degree ≠ i := by simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using Ne.symm hi
          rw [if_neg hni, zero_mul]
        · intro h; simp [Finset.mem_range] at h; omega
      · symm; apply Finset.sum_eq_zero; intro i hi
        have hi' : i ≤ D := by simp [Finset.mem_range] at hi; omega
        apply Finset.sum_eq_zero; intro ⟨e₁, e₂⟩ hmem
        have hadd : e₁ + e₂ = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
        split_ifs with h1 h2
        · exfalso; apply he
          have hsum := Finsupp.sum_add_index' (f := e₁) (g := e₂) (h := fun _ c => c)
            (fun _ => rfl) (fun _ _ _ => rfl)
          rw [hadd] at hsum
          have h1' : e₁.sum (fun _ c => c) = i := by simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using h1
          have h2' : e₂.sum (fun _ c => c) = D - i := by simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using h2
          simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using (by omega : e.sum (fun _ c => c) = D)
        · simp
        · simp
        · simp
    rw [hmul]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (ihx (D - i))

lemma isBihom_rename_inl {D : ℕ} {f : MvPolynomial (Fin m) k} (hf : f.IsHomogeneous D) :
    IsBihom (MvPolynomial.rename Sum.inl f : MvPolynomial (Fin m ⊕ Fin n) k) D 0 := by
  intro d hd
  have hfeq := f.as_sum
  rw [hfeq, map_sum] at hd
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨e, he, hde⟩
  rw [MvPolynomial.rename_monomial] at hde
  have : d = Finsupp.mapDomain Sum.inl e := by
    by_contra hne; have := MvPolynomial.mem_support_iff.mp hde
    simp [MvPolynomial.coeff_monomial, Ne.symm hne] at this
  subst this
  have hdeg : e.sum (fun _ c => c) = D := by
    simpa [Finsupp.weight_apply] using hf (MvPolynomial.mem_support_iff.mp he)
  have hdeg' : e.sum (fun _ c => c) = D := hdeg
  constructor
  · exact (Finsupp.sum_mapDomain_index (f := (Sum.inl : Fin m → Fin m ⊕ Fin n)) (s := e)
      (h := fun (v : Fin m ⊕ Fin n) (c : ℕ) => match v with | Sum.inl _ => c | Sum.inr _ => 0)
      (fun v => by cases v <;> rfl) (fun v _ _ => by cases v <;> rfl)).trans hdeg'
  · exact (Finsupp.sum_mapDomain_index (f := (Sum.inl : Fin m → Fin m ⊕ Fin n)) (s := e)
      (h := fun (v : Fin m ⊕ Fin n) (c : ℕ) => match v with | Sum.inl _ => 0 | Sum.inr _ => c)
      (fun v => by cases v <;> rfl) (fun v _ _ => by cases v <;> rfl)).trans (by
        change e.sum (fun _ _ => (0 : ℕ)) = 0; simp)

private lemma prod_take_mul_drop {α : Type*} {k : Type*} [CommRing k] {m n : ℕ}
    (l : List α) (r : ℕ) (g : α → MvPolynomial (Fin m ⊕ Fin n) k) :
    ((l.take r).map g).prod * ((l.drop r).map g).prod = (l.map g).prod := by
  rw [← List.prod_append, ← List.map_append, List.take_append_drop]

private lemma mk_mul_pow_eq {R : Type*} [CommRing R] (a b : R) (D : ℕ) :
    Localization.mk a (⟨b ^ D, (Submonoid.mem_powers_iff _ _).mpr ⟨D, rfl⟩⟩ : Submonoid.powers b) *
      algebraMap R (Localization.Away b) (b ^ D) =
    algebraMap R (Localization.Away b) a := by
  change Localization.mk a ⟨b ^ D, _⟩ * Localization.mk (b ^ D) 1 = Localization.mk a 1
  rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

set_option maxHeartbeats 800000 in
/-- Main proof for `mo-30823`. -/
lemma main_aux (dI : Fin s → ℕ) (f : Fin s → MvPolynomial (Fin m) k)
    (dA : Fin t → ℕ) (A : Fin t → Fin n → MvPolynomial (Fin m) k)
    (hf : ∀ p, (f p).IsHomogeneous (dI p))
    (hA : ∀ l j, (A l j).IsHomogeneous (dA l)) :
    let K := segreIdeal dI f dA A
    let J := bihomIdeal f A
    let σ := segreMap k m n
    (∀ g ∈ K, ∀ D, MvPolynomial.homogeneousComponent D g ∈ K) ∧
    K = RingHom.ker (((Ideal.Quotient.mkₐ k J).comp σ).toRingHom) ∧
    (∀ (D : ℕ) (g : MvPolynomial (Fin m ⊕ Fin n) k), IsBihom g D D →
      ∃ F : MvPolynomial (Fin m × Fin n) k, F.IsHomogeneous D ∧ σ F = g) ∧
    (∀ (i : Fin m) (j : Fin n), ∃ e : chartB K i j ≃ₐ[k] chartR J i j,
      ∀ (D : ℕ) (g : MvPolynomial (Fin m × Fin n) k) (hg : g.IsHomogeneous D),
        (e ⟨Localization.mk (Ideal.Quotient.mk K g)
              ⟨(Ideal.Quotient.mk K (MvPolynomial.X (i, j))) ^ D, (Submonoid.mem_powers_iff _ _).mpr ⟨D, rfl⟩⟩,
            ⟨D, g, hg, rfl⟩⟩).1 =
        Localization.mk (Ideal.Quotient.mk J (σ g))
          ⟨(Ideal.Quotient.mk J (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j))) ^ D, (Submonoid.mem_powers_iff _ _).mpr ⟨D, rfl⟩⟩) := by
  intro K J σ
  -- 1. K is homogeneous.
  have hKhom : ∀ g ∈ K, ∀ D, MvPolynomial.homogeneousComponent D g ∈ K := by
    apply ideal_span_isHomogeneous
    rintro g (((⟨i₁, i₂, j₁, j₂, rfl⟩ | ⟨p, α, rfl⟩) | ⟨l, i, _, rfl⟩) | ⟨l, β, _, rfl⟩)
    · exact ⟨2, ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).sub
        ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _))⟩
    · exact ⟨dI p, zLiftX_isHomogeneous (f p) α⟩
    · refine ⟨1, ?_⟩
      simpa using MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun j _ =>
        by simpa using (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.isHomogeneous_X _ _)
    · refine ⟨dA l, ?_⟩
      exact MvPolynomial.IsHomogeneous.sum Finset.univ _ (dA l) fun j _ =>
        zLiftX_isHomogeneous (A l j) _
  -- Helper: `segreMap` of a `zLiftRel` is a `y`-multiple of the `l`-th relation.
  have hrel_bihom : ∀ l : Fin t, IsBihom
      ((Finset.univ : Finset (Fin n)).sum fun j =>
        MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)) (dA l) 1 := by
    intro l
    have hsum : ∀ (S : Finset (Fin n)),
        IsBihom (S.sum fun j => MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)) (dA l) 1 := by
      intro S; induction S using Finset.cons_induction with
      | empty => simp [isBihom_zero]
      | cons j S _ ih =>
        rw [Finset.sum_cons]
        exact isBihom_add (by simpa using isBihom_mul (isBihom_rename_inl (hA l j)) (isBihom_X_inr j)) ih
    exact hsum Finset.univ
  -- 2. K = ker (π ∘ σ).
  have hKeq : K = RingHom.ker (((Ideal.Quotient.mkₐ k J).comp σ).toRingHom) := by
    apply le_antisymm
    · rw [show K = segreIdeal dI f dA A from rfl, segreIdeal, Ideal.span_le]
      rintro g (((⟨i₁, i₂, j₁, j₂, rfl⟩ | ⟨p, α, rfl⟩) | ⟨l, i, h0, rfl⟩) | ⟨l, β, h1, rfl⟩)
      · change Ideal.Quotient.mk J (σ (segreMinor k m n i₁ i₂ j₁ j₂)) = 0
        rw [show σ (segreMinor k m n i₁ i₂ j₁ j₂) = 0 by simp [σ, segreMap, segreMinor]; ring, map_zero]
      · change Ideal.Quotient.mk J (σ (zLiftX (f p) α)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, segreMap_zLiftX (hf p) α]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨p, rfl⟩))
      · change Ideal.Quotient.mk J (σ _) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        have heq : σ ((Finset.univ : Finset (Fin n)).sum fun j =>
            MvPolynomial.C (MvPolynomial.coeff 0 (A l j)) * MvPolynomial.X (i, j)) =
            MvPolynomial.X (Sum.inl i) * ((Finset.univ : Finset (Fin n)).sum fun j =>
              MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)) := by
          rw [map_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          have hAj : A l j = MvPolynomial.C (MvPolynomial.coeff 0 (A l j)) :=
            isHomogeneous_zero_eq_C (by simpa [h0] using hA l j)
          conv_rhs => rw [hAj]
          simp only [σ, segreMap, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.rename_C]
          change MvPolynomial.C _ * _ = _; ring
        rw [heq]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨l, rfl⟩))
      · change Ideal.Quotient.mk J (σ _) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        have heq : σ ((Finset.univ : Finset (Fin n)).sum fun j =>
            zLiftX (D := dA l) (A l j) (fun r => if hr : r.1 = 0 then j else β ⟨r.1 - 1, by omega⟩)) =
            (∏ r : Fin (dA l - 1), MvPolynomial.X (Sum.inr (β r))) *
            ((Finset.univ : Finset (Fin n)).sum fun j =>
              MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)) := by
          rw [map_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          rw [segreMap_zLiftX (hA l j)]
          have hprod := prod_X_inr_split (k := k) (m := m) h1 j β
          rw [hprod]; ring
        rw [heq]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨l, rfl⟩))
    · intro F hF
      rw [← MvPolynomial.sum_homogeneousComponent F]
      apply Ideal.sum_mem; intro D _
      let FD := MvPolynomial.homogeneousComponent D F
      have hFD_hom : FD.IsHomogeneous D := MvPolynomial.homogeneousComponent_isHomogeneous D F
      have hrep : ∀ w ∈ J, ∀ a b, ∃ (cs : Fin s → MvPolynomial (Fin m ⊕ Fin n) k)
          (ds : Fin t → MvPolynomial (Fin m ⊕ Fin n) k),
          (∀ p, IsBihom (cs p) (a - dI p) b) ∧
          (∀ l, IsBihom (ds l) (a - dA l) (b - 1)) ∧
          bihomPart a b w =
            (Finset.univ : Finset (Fin s)).sum (fun p => if dI p ≤ a then cs p * MvPolynomial.rename Sum.inl (f p) else 0) +
            (Finset.univ : Finset (Fin t)).sum (fun l => if dA l ≤ a ∧ 1 ≤ b then
              ds l * ((Finset.univ : Finset (Fin n)).sum fun j =>
                MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)) else 0) := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem u hu =>
          intro a b
          rcases hu with ⟨p₀, rfl⟩ | ⟨l₀, rfl⟩
          · refine ⟨fun p => if p = p₀ then bihomPart (a - dI p₀) b 1 else 0, fun _ => 0, ?_, ?_, ?_⟩
            · intro p; dsimp only; split_ifs with hp
              · subst hp; exact isBihom_bihomPart _ _ _
              · exact isBihom_zero _ _
            · intro l; exact isBihom_zero _ _
            · have hb := bihomPart_mul_bihom (n := n) (a := a) (b := b) 1 _ (isBihom_rename_inl (hf p₀))
              rw [one_mul] at hb; rw [hb]
              have hsum2 : ((Finset.univ : Finset (Fin t)).sum fun l => if dA l ≤ a ∧ 1 ≤ b then
                  (0 : MvPolynomial (Fin m ⊕ Fin n) k) * ((Finset.univ : Finset (Fin n)).sum fun j =>
                    MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)) else 0) = 0 := by
                apply Finset.sum_eq_zero; intro l _; simp
              rw [hsum2, add_zero, Finset.sum_eq_single p₀]
              · simp
              · intro p _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ p₀) h
          · refine ⟨fun _ => 0, fun l => if l = l₀ then bihomPart (a - dA l₀) (b - 1) 1 else 0, ?_, ?_, ?_⟩
            · intro p; exact isBihom_zero _ _
            · intro l; dsimp only; split_ifs with hl
              · subst hl; exact isBihom_bihomPart _ _ _
              · exact isBihom_zero _ _
            · have hb := bihomPart_mul_bihom (a := a) (b := b) 1 _ (hrel_bihom l₀)
              rw [one_mul] at hb; rw [hb]
              have hsum1 : ((Finset.univ : Finset (Fin s)).sum fun p => if dI p ≤ a then
                  (0 : MvPolynomial (Fin m ⊕ Fin n) k) * MvPolynomial.rename Sum.inl (f p) else 0) = 0 := by
                apply Finset.sum_eq_zero; intro p _; simp
              rw [hsum1, zero_add, Finset.sum_eq_single l₀]
              · simp
              · intro l _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ l₀) h
        | zero =>
          intro a b
          refine ⟨fun _ => 0, fun _ => 0, fun _ => isBihom_zero _ _, fun _ => isBihom_zero _ _, ?_⟩
          simp
        | add u v _ _ ihu ihv =>
          intro a b
          obtain ⟨cs₁, ds₁, hcs₁, hds₁, heq₁⟩ := ihu a b
          obtain ⟨cs₂, ds₂, hcs₂, hds₂, heq₂⟩ := ihv a b
          refine ⟨fun p => cs₁ p + cs₂ p, fun l => ds₁ l + ds₂ l,
            fun p => isBihom_add (hcs₁ p) (hcs₂ p),
            fun l => isBihom_add (hds₁ l) (hds₂ l), ?_⟩
          rw [map_add, heq₁, heq₂, add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          congr 1
          · apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp [add_mul]
          · apply Finset.sum_congr rfl; intro l _; split_ifs <;> simp [add_mul]
        | smul q u _ ihu =>
          rw [smul_eq_mul]
          induction q using MvPolynomial.induction_on' with
          | add q₁ q₂ ih₁ ih₂ =>
            intro a b
            obtain ⟨cs₁, ds₁, hcs₁, hds₁, heq₁⟩ := ih₁ a b
            obtain ⟨cs₂, ds₂, hcs₂, hds₂, heq₂⟩ := ih₂ a b
            refine ⟨fun p => cs₁ p + cs₂ p, fun l => ds₁ l + ds₂ l,
              fun p => isBihom_add (hcs₁ p) (hcs₂ p),
              fun l => isBihom_add (hds₁ l) (hds₂ l), ?_⟩
            rw [add_mul, map_add, heq₁, heq₂, add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            congr 1
            · apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp [add_mul]
            · apply Finset.sum_congr rfl; intro l _; split_ifs <;> simp [add_mul]
          | monomial d c =>
            intro a b
            have hmon_bihom : IsBihom (MvPolynomial.monomial d c : MvPolynomial (Fin m ⊕ Fin n) k) (xDeg d) (yDeg d) := by
              intro e he
              have hed : e = d := by
                by_contra hne
                have := MvPolynomial.mem_support_iff.mp he
                simp [MvPolynomial.coeff_monomial, Ne.symm hne] at this
              subst hed; exact ⟨rfl, rfl⟩
            have hbm : bihomPart a b (MvPolynomial.monomial d c * u) =
                if xDeg d ≤ a ∧ yDeg d ≤ b then
                  MvPolynomial.monomial d c * bihomPart (a - xDeg d) (b - yDeg d) u
                else 0 := by
              rw [mul_comm, bihomPart_mul_bihom u (MvPolynomial.monomial d c) hmon_bihom]
              split_ifs <;> simp [mul_comm]
            rw [hbm]
            by_cases hle : xDeg d ≤ a ∧ yDeg d ≤ b
            · rw [if_pos hle]
              obtain ⟨cs, ds, hcs, hds, heq⟩ := ihu (a - xDeg d) (b - yDeg d)
              refine ⟨fun p => if dI p ≤ a - xDeg d then MvPolynomial.monomial d c * cs p else 0,
                fun l => if dA l ≤ a - xDeg d ∧ 1 ≤ b - yDeg d then MvPolynomial.monomial d c * ds l else 0,
                ?_, ?_, ?_⟩
              · intro p; dsimp only; split_ifs with hp
                · have hdeg := isBihom_mul hmon_bihom (hcs p)
                  have ha_eq : xDeg d + (a - xDeg d - dI p) = a - dI p := by omega
                  have hb_eq : yDeg d + (b - yDeg d) = b := by omega
                  rwa [ha_eq, hb_eq] at hdeg
                · exact isBihom_zero _ _
              · intro l; dsimp only; split_ifs with hl
                · have hdeg := isBihom_mul hmon_bihom (hds l)
                  have ha_eq : xDeg d + (a - xDeg d - dA l) = a - dA l := by omega
                  have hb_eq : yDeg d + (b - yDeg d - 1) = b - 1 := by omega
                  rwa [ha_eq, hb_eq] at hdeg
                · exact isBihom_zero _ _
              · rw [heq, mul_add, Finset.mul_sum, Finset.mul_sum]
                congr 1
                · apply Finset.sum_congr rfl; intro p _
                  dsimp only
                  by_cases hp : dI p ≤ a - xDeg d
                  · rw [if_pos hp, if_pos (by omega), if_pos hp, mul_assoc]
                  · rw [if_neg hp, mul_zero]; split_ifs <;> simp
                · apply Finset.sum_congr rfl; intro l _
                  dsimp only
                  by_cases hl : dA l ≤ a - xDeg d ∧ 1 ≤ b - yDeg d
                  · rw [if_pos hl, if_pos ⟨by omega, by omega⟩, if_pos hl, mul_assoc]
                  · rw [if_neg hl, mul_zero]; split_ifs <;> simp
            · rw [if_neg hle]
              refine ⟨fun _ => 0, fun _ => 0, fun _ => isBihom_zero _ _, fun _ => isBihom_zero _ _, ?_⟩
              simp
      have hσFD_J : σ FD ∈ J := by
        have hF_J : σ F ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hF
        rw [← segreMap_homogeneousComponent D F]
        obtain ⟨cs, ds, _, _, heq⟩ := hrep (σ F) hF_J D D
        rw [heq]
        apply Ideal.add_mem
        · apply Ideal.sum_mem; intro p _
          split_ifs
          · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨p, rfl⟩))
          · exact Ideal.zero_mem _
        · apply Ideal.sum_mem; intro l _
          split_ifs
          · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨l, rfl⟩))
          · exact Ideal.zero_mem _
      -- Prove `∃ G ∈ K, σ G = σ FD` by lifting each bihomogeneous summand in `hrep`.
      have hlift : ∃ G ∈ K, σ G = σ FD := by
        obtain ⟨cs, ds, hcs, hds, heq⟩ := hrep (σ FD) hσFD_J D D
        rw [bihomPart_eq_self (segreMap_isBihom hFD_hom)] at heq


        have hlift1 : ∀ p : Fin s, ∃ G ∈ K,
            σ G = if dI p ≤ D then cs p * MvPolynomial.rename Sum.inl (f p) else 0 := by
          intro p
          by_cases hp : dI p ≤ D
          · rw [if_pos hp]
            have hterm : ∀ e ∈ (cs p).support, ∃ Ge ∈ K,
                σ Ge = MvPolynomial.monomial e (MvPolynomial.coeff e (cs p)) *
                  MvPolynomial.rename Sum.inl (f p) := by
              intro e he
              obtain ⟨hx, hy⟩ := hcs p e he
              let xs := xListOf e
              let ys := yListOf e
              have hlenx : xs.length = D - dI p := (xListOf_length e).trans hx
              have hleny : ys.length = D := (yListOf_length e).trans hy
              let yHead := ys.take (dI p)
              let yTail := ys.drop (dI p)
              have hlyh : yHead.length = dI p := by simp [yHead, hleny, hp]
              have hlyt : yTail.length = D - dI p := by simp [yTail, hleny]
              let α : Fin (dI p) → Fin n := fun r => yHead.get (r.cast hlyh.symm)
              refine ⟨MvPolynomial.C (MvPolynomial.coeff e (cs p)) * zipProd xs yTail * zLiftX (f p) α,
                Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨p, α, rfl⟩)))), ?_⟩
              rw [map_mul, map_mul, segreMap_zipProd (hlenx.trans hlyt.symm), segreMap_zLiftX (hf p) α]
              have hα : (∏ r : Fin (dI p), (MvPolynomial.X (Sum.inr (α r)) : MvPolynomial (Fin m ⊕ Fin n) k)) =
                  (yHead.map fun j => MvPolynomial.X (Sum.inr j)).prod :=
                prod_of_len_eq yHead (dI p) hlyh (fun j : Fin n => (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin n) k))
              rw [hα]
              have hsplit := prod_take_mul_drop ys (dI p) (fun (j : Fin n) => (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin n) k))
              have hmon := prod_xListOf_mul_yListOf (k := k) e
              calc (σ (MvPolynomial.C (MvPolynomial.coeff e (cs p)))) *
                    ((xs.map fun i => MvPolynomial.X (Sum.inl i)).prod *
                     (yTail.map fun j => MvPolynomial.X (Sum.inr j)).prod) *
                    ((yHead.map fun j => MvPolynomial.X (Sum.inr j)).prod *
                     MvPolynomial.rename Sum.inl (f p))
                  = MvPolynomial.C (MvPolynomial.coeff e (cs p)) *
                    ((xs.map fun i => MvPolynomial.X (Sum.inl i)).prod *
                     ((yHead.map fun j => MvPolynomial.X (Sum.inr j)).prod *
                      (yTail.map fun j => MvPolynomial.X (Sum.inr j)).prod)) *
                    MvPolynomial.rename Sum.inl (f p) := by simp only [σ, segreMap, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]; ring
                _ = MvPolynomial.C (MvPolynomial.coeff e (cs p)) * MvPolynomial.monomial e 1 *
                    MvPolynomial.rename Sum.inl (f p) := by rw [hsplit, hmon]
                _ = MvPolynomial.monomial e (MvPolynomial.coeff e (cs p)) *
                    MvPolynomial.rename Sum.inl (f p) := by rw [MvPolynomial.C_mul_monomial, mul_one]
            choose Ge hGeK hσGe using hterm
            refine ⟨(cs p).support.attach.sum fun e => Ge e.1 e.2,
              Ideal.sum_mem _ fun e _ => hGeK e.1 e.2, ?_⟩
            rw [map_sum]
            conv_rhs => rw [(cs p).as_sum, Finset.sum_mul]
            rw [← Finset.sum_attach (cs p).support]
            exact Finset.sum_congr rfl fun e _ => hσGe e.1 e.2
          · rw [if_neg hp]; exact ⟨0, Ideal.zero_mem _, map_zero _⟩
        have hlift2 : ∀ l : Fin t, ∃ G ∈ K,
            σ G = if dA l ≤ D ∧ 1 ≤ D then
              ds l * ((Finset.univ : Finset (Fin n)).sum fun j =>
                MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)) else 0 := by
          intro l
          by_cases hl : dA l ≤ D ∧ 1 ≤ D
          · rw [if_pos hl]
            have hterm : ∀ e ∈ (ds l).support, ∃ Ge ∈ K,
                σ Ge = MvPolynomial.monomial e (MvPolynomial.coeff e (ds l)) *
                  ((Finset.univ : Finset (Fin n)).sum fun j =>
                    MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)) := by
              intro e he
              obtain ⟨hx, hy⟩ := hds l e he
              let xs := xListOf e
              let ys := yListOf e
              have hlenx : xs.length = D - dA l := (xListOf_length e).trans hx
              have hleny : ys.length = D - 1 := (yListOf_length e).trans hy
              by_cases h0 : dA l = 0
              · have hlenx' : xs.length = D := by omega
                cases hxs : xs with
                | nil => rw [hxs] at hlenx'; simp at hlenx'; omega
                | cons i xTail =>
                  have hlxt : xTail.length = D - 1 := by
                    have := congrArg List.length hxs; simp [hlenx'] at this; omega
                  let gen := (Finset.univ : Finset (Fin n)).sum fun j =>
                    MvPolynomial.C (MvPolynomial.coeff 0 (A l j)) * MvPolynomial.X (i, j)
                  have hgenK : gen ∈ K := Ideal.subset_span (Or.inl (Or.inr ⟨l, i, h0, rfl⟩))
                  have hσgen : σ gen = MvPolynomial.X (Sum.inl i) *
                      ((Finset.univ : Finset (Fin n)).sum fun j =>
                        MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)) := by
                    rw [map_sum, Finset.mul_sum]
                    apply Finset.sum_congr rfl; intro j _
                    have hAj : A l j = MvPolynomial.C (MvPolynomial.coeff 0 (A l j)) :=
                      isHomogeneous_zero_eq_C (by simpa [h0] using hA l j)
                    conv_rhs => rw [hAj]
                    simp only [σ, segreMap, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.rename_C]
                    change MvPolynomial.C _ * _ = _; ring
                  refine ⟨MvPolynomial.C (MvPolynomial.coeff e (ds l)) * zipProd xTail ys * gen,
                    Ideal.mul_mem_left _ _ hgenK, ?_⟩
                  rw [map_mul, map_mul, segreMap_zipProd (hlxt.trans hleny.symm), hσgen]
                  have hmon : (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin n) k) *
                      (xTail.map fun a => MvPolynomial.X (Sum.inl a)).prod *
                      (ys.map fun j => MvPolynomial.X (Sum.inr j)).prod =
                      MvPolynomial.monomial e 1 := by
                    have := prod_xListOf_mul_yListOf (k := k) e
                    change (xs.map fun a => MvPolynomial.X (Sum.inl a)).prod *
                      (ys.map fun j => MvPolynomial.X (Sum.inr j)).prod = _ at this
                    rw [hxs, List.map_cons, List.prod_cons] at this
                    exact this
                  calc (σ (MvPolynomial.C (MvPolynomial.coeff e (ds l)))) *
                        ((xTail.map fun a => MvPolynomial.X (Sum.inl a)).prod *
                         (ys.map fun j => MvPolynomial.X (Sum.inr j)).prod) *
                        (MvPolynomial.X (Sum.inl i) *
                         ((Finset.univ : Finset (Fin n)).sum fun j =>
                           MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)))
                      = MvPolynomial.C (MvPolynomial.coeff e (ds l)) *
                        (MvPolynomial.X (Sum.inl i) *
                         (xTail.map fun a => MvPolynomial.X (Sum.inl a)).prod *
                         (ys.map fun j => MvPolynomial.X (Sum.inr j)).prod) *
                        ((Finset.univ : Finset (Fin n)).sum fun j =>
                          MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)) := by
                          simp only [σ, segreMap, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]; ring
                    _ = MvPolynomial.C (MvPolynomial.coeff e (ds l)) * MvPolynomial.monomial e 1 *
                        ((Finset.univ : Finset (Fin n)).sum fun j =>
                          MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)) := by rw [hmon]
                    _ = MvPolynomial.monomial e (MvPolynomial.coeff e (ds l)) *
                        ((Finset.univ : Finset (Fin n)).sum fun j =>
                          MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)) := by
                          rw [MvPolynomial.C_mul_monomial, mul_one]
              · have h1 : 1 ≤ dA l := Nat.one_le_iff_ne_zero.mpr h0
                let yHead := ys.take (dA l - 1)
                let yTail := ys.drop (dA l - 1)
                have hlyh : yHead.length = dA l - 1 := by simp [yHead, hleny]; omega
                have hlyt : yTail.length = D - dA l := by simp [yTail, hleny]; omega
                let β : Fin (dA l - 1) → Fin n := fun r => yHead.get (r.cast hlyh.symm)
                let gen := (Finset.univ : Finset (Fin n)).sum fun j =>
                  zLiftX (D := dA l) (A l j) (fun r => if hr : r.1 = 0 then j else β ⟨r.1 - 1, by omega⟩)
                have hgenK : gen ∈ K := Ideal.subset_span (Or.inr ⟨l, β, h1, rfl⟩)
                have hσgen : σ gen = (∏ r : Fin (dA l - 1), MvPolynomial.X (Sum.inr (β r))) *
                    ((Finset.univ : Finset (Fin n)).sum fun j =>
                      MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)) := by
                  rw [map_sum, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro j _
                  rw [segreMap_zLiftX (hA l j)]
                  have hprod := prod_X_inr_split (k := k) (m := m) h1 j β
                  rw [hprod]; ring
                refine ⟨MvPolynomial.C (MvPolynomial.coeff e (ds l)) * zipProd xs yTail * gen,
                  Ideal.mul_mem_left _ _ hgenK, ?_⟩
                rw [map_mul, map_mul, segreMap_zipProd (hlenx.trans hlyt.symm), hσgen]
                have hβ : (∏ r : Fin (dA l - 1), (MvPolynomial.X (Sum.inr (β r)) : MvPolynomial (Fin m ⊕ Fin n) k)) =
                    (yHead.map fun j => MvPolynomial.X (Sum.inr j)).prod :=
                  prod_of_len_eq yHead (dA l - 1) hlyh (fun j : Fin n => (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin n) k))
                rw [hβ]
                have hsplit := prod_take_mul_drop ys (dA l - 1) (fun (j : Fin n) => (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin n) k))
                have hmon := prod_xListOf_mul_yListOf (k := k) e
                calc (σ (MvPolynomial.C (MvPolynomial.coeff e (ds l)))) *
                      ((xs.map fun i => MvPolynomial.X (Sum.inl i)).prod *
                       (yTail.map fun j => MvPolynomial.X (Sum.inr j)).prod) *
                      ((yHead.map fun j => MvPolynomial.X (Sum.inr j)).prod *
                       ((Finset.univ : Finset (Fin n)).sum fun j =>
                         MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)))
                    = MvPolynomial.C (MvPolynomial.coeff e (ds l)) *
                      ((xs.map fun i => MvPolynomial.X (Sum.inl i)).prod *
                       ((yHead.map fun j => MvPolynomial.X (Sum.inr j)).prod *
                        (yTail.map fun j => MvPolynomial.X (Sum.inr j)).prod)) *
                      ((Finset.univ : Finset (Fin n)).sum fun j =>
                        MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)) := by
                        simp only [σ, segreMap, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]; ring
                  _ = MvPolynomial.C (MvPolynomial.coeff e (ds l)) * MvPolynomial.monomial e 1 *
                      ((Finset.univ : Finset (Fin n)).sum fun j =>
                        MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)) := by rw [hsplit, hmon]
                  _ = MvPolynomial.monomial e (MvPolynomial.coeff e (ds l)) *
                      ((Finset.univ : Finset (Fin n)).sum fun j =>
                        MvPolynomial.rename Sum.inl (A l j) * MvPolynomial.X (Sum.inr j)) := by
                        rw [MvPolynomial.C_mul_monomial, mul_one]
            choose Ge hGeK hσGe using hterm
            refine ⟨(ds l).support.attach.sum fun e => Ge e.1 e.2,
              Ideal.sum_mem _ fun e _ => hGeK e.1 e.2, ?_⟩
            rw [map_sum]
            conv_rhs => rw [(ds l).as_sum, Finset.sum_mul]
            rw [← Finset.sum_attach (ds l).support]
            exact Finset.sum_congr rfl fun e _ => hσGe e.1 e.2
          · rw [if_neg hl]; exact ⟨0, Ideal.zero_mem _, map_zero _⟩
        choose G1 hG1K hσG1 using hlift1
        choose G2 hG2K hσG2 using hlift2
        refine ⟨(Finset.univ.sum G1) + (Finset.univ.sum G2),
          Ideal.add_mem _ (Ideal.sum_mem _ fun p _ => hG1K p) (Ideal.sum_mem _ fun l _ => hG2K l), ?_⟩
        rw [map_add, map_sum, map_sum, heq]
        congr 1
        · exact Finset.sum_congr rfl fun p _ => hσG1 p
        · exact Finset.sum_congr rfl fun l _ => hσG2 l
      obtain ⟨G, hGK, hσG⟩ := hlift
      have hker : FD - G ∈ minorIdeal k m n := by
        rw [← ker_segreMap_eq_minorIdeal]; change σ (FD - G) = 0; rw [map_sub, hσG, sub_self]
      have hMK : minorIdeal k m n ≤ K := Ideal.span_mono (by
        intro g hg; exact Or.inl (Or.inl (Or.inl hg)))
      have := Ideal.add_mem K (hMK hker) hGK
      simpa using this
  -- 3. Diagonal surjectivity.
  have hsurj : ∀ (D : ℕ) (g : MvPolynomial (Fin m ⊕ Fin n) k), IsBihom g D D →
      ∃ F : MvPolynomial (Fin m × Fin n) k, F.IsHomogeneous D ∧ σ F = g :=
    segreMap_surj_bihom
  -- 4. Affine chart isomorphisms.
  refine ⟨hKhom, hKeq, hsurj, fun i j => ?_⟩
  let z := Ideal.Quotient.mk K (MvPolynomial.X (i, j))
  let xy := Ideal.Quotient.mk J (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j))
  let φBR : (MvPolynomial (Fin m × Fin n) k ⧸ K) →ₐ[k] (MvPolynomial (Fin m ⊕ Fin n) k ⧸ J) :=
    Ideal.Quotient.liftₐ K ((Ideal.Quotient.mkₐ k J).comp σ) fun g hg => by
      rw [hKeq] at hg; exact hg
  have hφ_z : φBR z = xy := by
    change Ideal.Quotient.mk J (σ (MvPolynomial.X (i, j))) = xy
    simp [σ, segreMap, xy]
  let locMap : Localization.Away z →ₐ[k] Localization.Away xy :=
    IsLocalization.Away.liftAlgHom z (f := (IsScalarTower.toAlgHom k _ (Localization.Away xy)).comp φBR)
      (by simp [hφ_z]; exact IsLocalization.Away.algebraMap_isUnit xy)
  have hloc_mk : ∀ (D : ℕ) (g : MvPolynomial (Fin m × Fin n) k),
      locMap (Localization.mk (Ideal.Quotient.mk K g) ⟨z ^ D, (Submonoid.mem_powers_iff _ _).mpr ⟨D, rfl⟩⟩) =
      Localization.mk (Ideal.Quotient.mk J (σ g)) ⟨xy ^ D, (Submonoid.mem_powers_iff _ _).mpr ⟨D, rfl⟩⟩ := by
    intro D g
    have hmul := mk_mul_pow_eq (Ideal.Quotient.mk K g) z D
    have hunit : IsUnit (algebraMap _ (Localization.Away xy) (xy ^ D)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit xy).pow D
    apply hunit.mul_right_cancel
    have h1 := congrArg locMap hmul
    rw [map_mul, show locMap (algebraMap _ _ (z ^ D)) = algebraMap _ _ (xy ^ D) by
      simp [locMap, hφ_z], show locMap (algebraMap _ _ (Ideal.Quotient.mk K g)) =
      algebraMap _ _ (Ideal.Quotient.mk J (σ g)) by simp [locMap]; rfl] at h1
    exact h1.trans (mk_mul_pow_eq (Ideal.Quotient.mk J (σ g)) xy D).symm
  let toR : chartB K i j →ₐ[k] chartR J i j :=
    { toFun := fun w => ⟨locMap w.1, by
        rcases w.2 with ⟨D, g, hg, hw⟩
        refine ⟨D, σ g, segreMap_isBihom hg, ?_⟩
        rw [hw, hloc_mk D g]⟩
      map_one' := Subtype.ext (map_one locMap)
      map_mul' := fun a b => Subtype.ext (map_mul locMap a.1 b.1)
      map_zero' := Subtype.ext (map_zero locMap)
      map_add' := fun a b => Subtype.ext (map_add locMap a.1 b.1)
      commutes' := fun c => Subtype.ext (locMap.commutes c) }
  have hbij : Function.Bijective toR := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have h0 : locMap (a.1 - b.1) = 0 := by
        have := congrArg Subtype.val hab; dsimp [toR] at this; rw [map_sub, this, sub_self]
      rcases a.2 with ⟨Da, ga, hga, ha⟩
      rcases b.2 with ⟨Db, gb, hgb, hb⟩
      have hsub : a.1 - b.1 = Localization.mk
          (Ideal.Quotient.mk K (ga * MvPolynomial.X (i, j) ^ Db - gb * MvPolynomial.X (i, j) ^ Da))
          ⟨z ^ (Da + Db), (Submonoid.mem_powers_iff _ _).mpr ⟨Da + Db, rfl⟩⟩ := by
        rw [ha, hb, sub_eq_add_neg, Localization.neg_mk, Localization.add_mk]
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, Submonoid.coe_mul, one_mul, map_sub, map_mul, map_pow, pow_add, z]
        ring
      rw [hsub, hloc_mk] at h0
      have hzero : ∃ M : ℕ, xy ^ M * Ideal.Quotient.mk J (σ (ga * MvPolynomial.X (i, j) ^ Db -
          gb * MvPolynomial.X (i, j) ^ Da)) = 0 := by
        rw [← Localization.mk_zero (⟨xy ^ (Da + Db), (Submonoid.mem_powers_iff _ _).mpr ⟨Da + Db, rfl⟩⟩ : Submonoid.powers xy),
          Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h0
        rcases h0 with ⟨⟨_, M, rfl⟩, hM⟩
        refine ⟨M + (Da + Db), ?_⟩
        rw [pow_add, mul_assoc]
        simpa [map_sub, map_mul, map_pow] using hM
      rcases hzero with ⟨M, hM⟩
      have hmemK : MvPolynomial.X (i, j) ^ M *
          (ga * MvPolynomial.X (i, j) ^ Db - gb * MvPolynomial.X (i, j) ^ Da) ∈ K := by
        rw [hKeq]; change Ideal.Quotient.mk J (σ _) = 0
        rw [map_mul, map_pow, show σ (MvPolynomial.X (i, j)) = MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) by simp [σ, segreMap],
          map_mul, map_pow]; exact hM
      rw [← sub_eq_zero, hsub, ← Localization.mk_zero (⟨z ^ (Da + Db), (Submonoid.mem_powers_iff _ _).mpr ⟨Da + Db, rfl⟩⟩ : Submonoid.powers z),
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨⟨z ^ M, (Submonoid.mem_powers_iff _ _).mpr ⟨M, rfl⟩⟩, ?_⟩
      simp only [mul_zero, z]
      rw [← map_pow, mul_left_comm, ← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hmemK, mul_zero]
    · rintro ⟨w, D, g, hg, rfl⟩
      obtain ⟨F, hF, hσF⟩ := hsurj D g hg
      refine ⟨⟨Localization.mk (Ideal.Quotient.mk K F) ⟨z ^ D, (Submonoid.mem_powers_iff _ _).mpr ⟨D, rfl⟩⟩, ⟨D, F, hF, rfl⟩⟩, ?_⟩
      apply Subtype.ext; dsimp [toR]; rw [hloc_mk D F, hσF]
  exact ⟨AlgEquiv.ofBijective toR hbij, fun D g hg => hloc_mk D g⟩

end Helpers

end OMA30823

theorem OMA.solution : type_of% @OMA.S_mo_30823.main := by
  intro k _ m n s t dI f dA A hf hA
  exact OMA30823.main_aux dI f dA A hf hA
