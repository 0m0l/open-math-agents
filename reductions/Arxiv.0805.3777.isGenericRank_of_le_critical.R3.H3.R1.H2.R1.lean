import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1

/-!
Mixed three-, two-, and one-slice block gluing for critical tensor rank formats
with first dimension at least four.

Reuses the dependent-width tangent specialization and block gluing framework
from `R3` and `R3.H3.R1` to eliminate all critical formats along any axis that
decompose as `w = 3 * k₃ + 2 * k₂ + k₁` with `k₃ * m₃ + k₂ * m₂ + k₁ * m₁ ≤ r`
from:
* `H1`: general local three-slice augmented tangent surjectivity on `a × b × 3`
  tensors with `m` marked points and `r - m` exterior rank-one updates whenever
  `3 ≤ m ≤ min a (min b r)` and `3 * (a * b - r) ≤ m * (a + b - 2)`;
* `HigherPencil.local_pencil_fin` (already proved in `R3`) for two-slice blocks;
* `local_slice_fin` (explicit matrix-corner decomposition) for one-slice blocks.

This reduces `OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1.H2`
to `H1` and the strictly smaller residual family `H2`.
-/

-- Reduction Arxiv.0805.3777.isGenericRank_of_le_critical.R3.H3.R1.H2.R1 of step Arxiv.0805.3777.isGenericRank_of_le_critical.R3.H3.R1.H2
-- Credit: @zebramaster

namespace CriticalHigher.MixedTriad

open MvPolynomial

/-- Simultaneous complex specialization for a dependent-width family of
block tangent maps with optional point assignment. -/
private theorem common_dep_tangents {A B P G : Type*} {C : G → Type*}
    [Fintype A] [Fintype B] [∀ g, Fintype (C g)] [Fintype P] [Fintype G] [DecidableEq G]
    (label : P → Option G) :
    let D (g : G) (x : P → A → ℂ) (y : P → B → ℂ) (z : P → C g → ℂ) :=
      ∀ T : A → B → C g → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C g → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if label t = some g
          then u t i * (y t j * z t k) + x t i * (v t j * z t k) else 0)
          + x t i * (y t j * w t k))
    (∀ g, ∃ x y z, D g x y z) →
      ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ z : ∀ g, P → C g → ℂ, ∀ g, D g x y (z g) := by
  classical
  intro D each
  let V := (P × (A ⊕ B)) ⊕ (P × Sigma C)
  let M (g : G) : Matrix ((A × B) × C g) (P × (A ⊕ (B ⊕ C g))) (MvPolynomial V ℂ) :=
    fun row col => col.2.elim
      (fun i => if label col.1 = some g ∧ i = row.1.1
        then X (.inl (col.1, .inr row.1.2)) * X (.inr (col.1, ⟨g, row.2⟩)) else 0)
      (Sum.elim
        (fun j => if label col.1 = some g ∧ j = row.1.2
          then X (.inl (col.1, .inl row.1.1)) * X (.inr (col.1, ⟨g, row.2⟩)) else 0)
        (fun k => if k = row.2
          then X (.inl (col.1, .inl row.1.1)) * X (.inl (col.1, .inr row.1.2)) else 0))
  have action (g : G) (p : V → ℂ) (q : P × (A ⊕ (B ⊕ C g)) → ℂ) (i : A) (j : B) (k : C g) :
      ((M g).map (eval p)).mulVec q ((i, j), k) = ∑ t,
        ((if label t = some g then
            q (t, .inl i) * (p (.inl (t, .inr j)) * p (.inr (t, ⟨g, k⟩))) +
            p (.inl (t, .inl i)) * (q (t, .inr (.inl j)) * p (.inr (t, ⟨g, k⟩)))
          else 0) +
          p (.inl (t, .inl i)) * (p (.inl (t, .inr j)) * q (t, .inr (.inr k)))) := by
    change (∑ s : P × (A ⊕ (B ⊕ C g)), eval p (M g ((i, j), k) s) * q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    by_cases hit : label t = some g <;> simp [M, hit, apply_ite, ite_mul, Finset.sum_ite_eq'] <;> ring
  have localFull (g : G) : ∃ p : V → ℂ, Function.Surjective ((M g).map (eval p)).mulVec := by
    obtain ⟨x, y, z, h⟩ := each g
    let p : V → ℂ := Sum.elim
      (fun tq => tq.2.elim (x tq.1) (y tq.1))
      (fun tgc => if hEq : tgc.2.1 = g then z tgc.1 (hEq ▸ tgc.2.2) else 0)
    refine ⟨p, ?_⟩
    intro T
    obtain ⟨u, v, w, cover⟩ := h fun i j k => T ((i, j), k)
    let q : P × (A ⊕ (B ⊕ C g)) → ℂ := fun tq => tq.2.elim (u tq.1) (Sum.elim (v tq.1) (w tq.1))
    refine ⟨q, ?_⟩
    funext ⟨⟨i, j⟩, k⟩
    rw [action g p q i j k, cover i j k]
    apply Finset.sum_congr rfl
    intro t _
    simp [p, q]
  obtain ⟨p, good⟩ := CriticalHigher.Blocks.common_surjective M localFull
  refine ⟨fun t i => p (.inl (t, .inl i)), fun t j => p (.inl (t, .inr j)),
    fun g t k => p (.inr (t, ⟨g, k⟩)), ?_⟩
  intro g T
  obtain ⟨q, hq⟩ := good g fun s => T s.1.1 s.1.2 s.2
  exact ⟨fun t i => q (t, .inl i), fun t j => q (t, .inr (.inl j)), fun t k => q (t, .inr (.inr k)),
    fun i j k => (congrFun hq ((i, j), k)).symm.trans (action g p q i j k)⟩

/-- Gluing a dependent-width family of block tangent witnesses into a
spanning tangent witness on the total sigma third axis. -/
private theorem spans_of_dep_blocks {A B P G : Type*} {C : G → Type*}
    [Fintype A] [Fintype B] [∀ g, Fintype (C g)] [Fintype P] [Fintype G] [DecidableEq G]
    (label : P → Option G)
    (one : ∀ g, ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ z : P → C g → ℂ,
      ∀ T : A → B → C g → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C g → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if label t = some g
          then u t i * (y t j * z t k) + x t i * (v t j * z t k) else 0)
          + x t i * (y t j * w t k))) :
    ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ Z : P → Sigma C → ℂ,
      ∀ T : A → B → Sigma C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → Sigma C → ℂ,
        ∀ i j k, T i j k =
          ∑ t, (u t i * (y t j * Z t k) + x t i * (v t j * Z t k) + x t i * (y t j * w t k)) := by
  classical
  obtain ⟨x, y, z, good⟩ := common_dep_tangents label one
  let Z (t : P) (p : Sigma C) : ℂ := if label t = some p.1 then z p.1 t p.2 else 0
  refine ⟨x, y, Z, ?_⟩
  intro T
  choose U V W repr using fun g => good g (fun i j k => T i j ⟨g, k⟩)
  refine ⟨fun t => match label t with | some g => U g t | none => 0,
    fun t => match label t with | some g => V g t | none => 0,
    fun t p => W p.1 t p.2, ?_⟩
  rintro i j ⟨g, k⟩
  apply (repr g i j k).trans
  apply Finset.sum_congr rfl
  intro t _
  by_cases hit : label t = some g <;> simp [Z, hit]

/-- Reindex an augmented local tangent witness onto a finite point set
with active variations restricted to a marked subset. -/
private theorem restricted_tangent_of_split {A B C P M N : Type*}
    [Fintype P] [Fintype M] [Fintype N] (active : P → Prop) [DecidablePred active]
    (e : (M ⊕ N) ≃ P) (marked : ∀ t : M, active (e (.inl t)))
    (one : ∃ x : M → A → ℂ, ∃ y : M → B → ℂ, ∃ z : M → C → ℂ,
      ∃ x' : N → A → ℂ, ∃ y' : N → B → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : M → A → ℂ, ∃ v : M → B → ℂ, ∃ w : M → C → ℂ,
      ∃ w' : N → C → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k)) :
    ∃ X : P → A → ℂ, ∃ Y : P → B → ℂ, ∃ Z : P → C → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if active t then u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) else 0) +
          X t i * (Y t j * w t k)) := by
  obtain ⟨x, y, z, x', y', hit⟩ := one
  let X (p : P) := (e.symm p).elim x x'
  let Y (p : P) := (e.symm p).elim y y'
  let Z (p : P) := (e.symm p).elim z 0
  refine ⟨X, Y, Z, ?_⟩
  intro T
  obtain ⟨u, v, w, w', cover⟩ := hit T
  refine ⟨fun p => (e.symm p).elim u 0, fun p => (e.symm p).elim v 0,
    fun p => (e.symm p).elim w w', ?_⟩
  intro i j k
  rw [cover i j k, ← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    simp only [X, Y, Z, Equiv.symm_apply_apply, Sum.elim_inl, if_pos (marked t)]
  · apply Finset.sum_congr rfl
    intro t _
    simp [X, Y, Z]

/-- Build a bijection separating an injected active block from its
complement inside a finite point set of size `r`. -/
private theorem complement_equiv {P : Type*} [Fintype P] {m r : ℕ}
    (hcard : Fintype.card P = r) (f : Fin m → P) (hf : Function.Injective f) :
    ∃ e : (Fin m ⊕ Fin (r - m)) ≃ P, ∀ j : Fin m, e (.inl j) = f j := by
  classical
  let front := Equiv.ofInjective f hf
  have frontSize : Fintype.card {p : P // p ∈ Set.range f} = m := by
    rw [← Fintype.card_congr front, Fintype.card_fin]
  let rest : {p : P // p ∉ Set.range f} ≃ Fin (r - m) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, frontSize, hcard])
  let e := (Equiv.sumCongr front rest.symm).trans (Equiv.sumCompl (fun p => p ∈ Set.range f))
  exact ⟨e, fun _ => rfl⟩

/-- Explicit one-slice matrix corner decomposition with active rows and
columns plus exterior rank-one updates on the lower-right block. -/
private theorem local_slice_fin {u v m₁ r : ℕ} (hu : m₁ ≤ u) (hv : m₁ ≤ v)
    (budget : (u - m₁) * (v - m₁) + m₁ ≤ r) :
    ∃ x : Fin m₁ → Fin u → ℂ, ∃ y : Fin m₁ → Fin v → ℂ, ∃ z : Fin m₁ → Fin 1 → ℂ,
    ∃ x' : Fin (r - m₁) → Fin u → ℂ, ∃ y' : Fin (r - m₁) → Fin v → ℂ,
    ∀ T : Fin u → Fin v → Fin 1 → ℂ,
      ∃ u' : Fin m₁ → Fin u → ℂ, ∃ v' : Fin m₁ → Fin v → ℂ,
      ∃ w : Fin m₁ → Fin 1 → ℂ, ∃ w' : Fin (r - m₁) → Fin 1 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u' t i * (y t j * z t k) + x t i * (v' t j * z t k) +
          x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k) := by
  classical
  let ea : Fin m₁ ⊕ Fin (u - m₁) ≃ Fin u := finSumFinEquiv.trans (finCongr (by omega))
  let eb : Fin m₁ ⊕ Fin (v - m₁) ≃ Fin v := finSumFinEquiv.trans (finCongr (by omega))
  have hroom : Fintype.card (Fin (u - m₁) × Fin (v - m₁)) ≤ r - m₁ := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  let put : (Fin (u - m₁) × Fin (v - m₁)) ⊕ Fin ((r - m₁) - (u - m₁) * (v - m₁)) ≃ Fin (r - m₁) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
  let x (t : Fin m₁) (i : Fin u) : ℂ := if ea.symm i = .inl t then 1 else 0
  let y (t : Fin m₁) (j : Fin v) : ℂ := if eb.symm j = .inl t then 1 else 0
  let z (_ : Fin m₁) (_ : Fin 1) : ℂ := 1
  let x' (q : Fin (r - m₁)) (i : Fin u) : ℂ :=
    (put.symm q).elim (fun p => if ea.symm i = .inr p.1 then 1 else 0) (fun _ => 0)
  let y' (q : Fin (r - m₁)) (j : Fin v) : ℂ :=
    (put.symm q).elim (fun p => if eb.symm j = .inr p.2 then 1 else 0) (fun _ => 0)
  refine ⟨x, y, z, x', y', ?_⟩
  intro T
  let u' (t : Fin m₁) (i : Fin u) : ℂ :=
    match ea.symm i with
    | .inr _ => T i (eb (.inl t)) 0
    | .inl s => if s = t then 0 else T i (eb (.inl t)) 0
  let v' (t : Fin m₁) (j : Fin v) : ℂ :=
    match eb.symm j with
    | .inr _ => T (ea (.inl t)) j 0
    | .inl _ => 0
  let w (t : Fin m₁) (_ : Fin 1) : ℂ := T (ea (.inl t)) (eb (.inl t)) 0
  let w' (q : Fin (r - m₁)) (_ : Fin 1) : ℂ :=
    (put.symm q).elim (fun p => T (ea (.inr p.1)) (eb (.inr p.2)) 0) (fun _ => 0)
  refine ⟨u', v', w, w', ?_⟩
  intro i j k
  fin_cases k
  have hi_eq : ea (ea.symm i) = i := ea.apply_symm_apply i
  have hj_eq : eb (eb.symm j) = j := eb.apply_symm_apply j
  have hsum2 : (∑ q : Fin (r - m₁), x' q i * (y' q j * w' q 0)) =
      ∑ p : Fin (u - m₁) × Fin (v - m₁),
        (if ea.symm i = .inr p.1 then (1 : ℂ) else 0) *
        ((if eb.symm j = .inr p.2 then (1 : ℂ) else 0) *
          T (ea (.inr p.1)) (eb (.inr p.2)) 0) := by
    rw [← put.sum_comp, Fintype.sum_sum_type]
    simp [x', y', w']
  rw [hsum2]
  cases hai : ea.symm i with
  | inl s =>
    cases hbj : eb.symm j with
    | inl t =>
      have hi : i = ea (.inl s) := by rw [← hi_eq, hai]
      have hj : j = eb (.inl t) := by rw [← hj_eq, hbj]
      have hsec : (∑ p : Fin (u - m₁) × Fin (v - m₁),
          (if (Sum.inl s : Fin m₁ ⊕ Fin (u - m₁)) = Sum.inr p.1 then (1 : ℂ) else 0) *
          ((if (Sum.inl t : Fin m₁ ⊕ Fin (v - m₁)) = Sum.inr p.2 then (1 : ℂ) else 0) *
            T (ea (Sum.inr p.1)) (eb (Sum.inr p.2)) 0)) = 0 := by
        simp
      rw [hsec, add_zero]
      rw [Finset.sum_eq_single t]
      · by_cases hst : s = t
        · subst hst
          simp [x, y, z, u', v', w, hi, hj]
        · simp [x, y, z, u', v', w, hi, hj, hst]
      · intro r' _ hr'
        simp [x, y, z, u', v', w, hai, hbj, hr'.symm]
      · intro hmem; exact (hmem (Finset.mem_univ t)).elim
    | inr b =>
      have hi : i = ea (.inl s) := by rw [← hi_eq, hai]
      have hsec : (∑ p : Fin (u - m₁) × Fin (v - m₁),
          (if (Sum.inl s : Fin m₁ ⊕ Fin (u - m₁)) = Sum.inr p.1 then (1 : ℂ) else 0) *
          ((if (Sum.inr b : Fin m₁ ⊕ Fin (v - m₁)) = Sum.inr p.2 then (1 : ℂ) else 0) *
            T (ea (Sum.inr p.1)) (eb (Sum.inr p.2)) 0)) = 0 := by
        simp
      rw [hsec, add_zero]
      rw [Finset.sum_eq_single s]
      · simp [x, y, z, u', v', w, hbj, hi]
      · intro r' _ hr'
        simp [x, y, z, u', v', w, hai, hbj, hr'.symm]
      · intro hmem; exact (hmem (Finset.mem_univ s)).elim
  | inr a =>
    cases hbj : eb.symm j with
    | inl t =>
      have hj : j = eb (.inl t) := by rw [← hj_eq, hbj]
      have hsec : (∑ p : Fin (u - m₁) × Fin (v - m₁),
          (if (Sum.inr a : Fin m₁ ⊕ Fin (u - m₁)) = Sum.inr p.1 then (1 : ℂ) else 0) *
          ((if (Sum.inl t : Fin m₁ ⊕ Fin (v - m₁)) = Sum.inr p.2 then (1 : ℂ) else 0) *
            T (ea (Sum.inr p.1)) (eb (Sum.inr p.2)) 0)) = 0 := by
        simp
      rw [hsec, add_zero]
      rw [Finset.sum_eq_single t]
      · simp [x, y, z, u', v', w, hai, hj]
      · intro r' _ hr'
        simp [x, y, z, u', v', w, hai, hbj, hr'.symm]
      · intro hmem; exact (hmem (Finset.mem_univ t)).elim
    | inr b =>
      have hi : i = ea (.inr a) := by rw [← hi_eq, hai]
      have hj : j = eb (.inr b) := by rw [← hj_eq, hbj]
      have hfst : (∑ t : Fin m₁, (u' t i * (y t j * z t 0) + x t i * (v' t j * z t 0) +
          x t i * (y t j * w t 0))) = 0 := by
        simp [x, y, hai, hbj]
      rw [hfst, zero_add]
      rw [Finset.sum_eq_single (a, b)]
      · simp [hi, hj]
      · intro p _ hp
        have hne : a ≠ p.1 ∨ b ≠ p.2 := by
          by_contra h
          push Not at h
          exact hp (Prod.ext h.1.symm h.2.symm)
        rcases hne with ha' | hb'
        · simp [ha']
        · simp [hb']
      · intro hmem; exact (hmem (Finset.mem_univ (a, b))).elim

/-- Gluing `k₃` three-slice blocks, `k₂` two-slice blocks, and `k₁` one-slice
blocks along the third axis into a spanning tangent witness on `a × b × w`. -/
private theorem many_mixed_third (a b k₃ k₂ k₁ m₃ m₂ m₁ r : ℕ)
    (slots : k₃ * m₃ + k₂ * m₂ + k₁ * m₁ ≤ r)
    (triad : k₃ = 0 ∨
      ∃ x : Fin m₃ → Fin a → ℂ, ∃ y : Fin m₃ → Fin b → ℂ, ∃ z : Fin m₃ → Fin 3 → ℂ,
      ∃ x' : Fin (r - m₃) → Fin a → ℂ, ∃ y' : Fin (r - m₃) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin 3 → ℂ,
        ∃ u : Fin m₃ → Fin a → ℂ, ∃ v : Fin m₃ → Fin b → ℂ,
        ∃ w : Fin m₃ → Fin 3 → ℂ, ∃ w' : Fin (r - m₃) → Fin 3 → ℂ, ∀ i j k,
          T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
            x t i * (y t j * w t k))) +
            ∑ t, x' t i * (y' t j * w' t k))
    (pencil : k₂ = 0 ∨
      ∃ x : Fin m₂ → Fin a → ℂ, ∃ y : Fin m₂ → Fin b → ℂ, ∃ z : Fin m₂ → Fin 2 → ℂ,
      ∃ x' : Fin (r - m₂) → Fin a → ℂ, ∃ y' : Fin (r - m₂) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin 2 → ℂ,
        ∃ u : Fin m₂ → Fin a → ℂ, ∃ v : Fin m₂ → Fin b → ℂ,
        ∃ w : Fin m₂ → Fin 2 → ℂ, ∃ w' : Fin (r - m₂) → Fin 2 → ℂ, ∀ i j k,
          T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
            x t i * (y t j * w t k))) +
            ∑ t, x' t i * (y' t j * w' t k))
    (slice : k₁ = 0 ∨
      ∃ x : Fin m₁ → Fin a → ℂ, ∃ y : Fin m₁ → Fin b → ℂ, ∃ z : Fin m₁ → Fin 1 → ℂ,
      ∃ x' : Fin (r - m₁) → Fin a → ℂ, ∃ y' : Fin (r - m₁) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin 1 → ℂ,
        ∃ u : Fin m₁ → Fin a → ℂ, ∃ v : Fin m₁ → Fin b → ℂ,
        ∃ w : Fin m₁ → Fin 1 → ℂ, ∃ w' : Fin (r - m₁) → Fin 1 → ℂ, ∀ i j k,
          T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
            x t i * (y t j * w t k))) +
            ∑ t, x' t i * (y' t j * w' t k)) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
    ∃ z : Fin r → Fin (3 * k₃ + 2 * k₂ + k₁) → ℂ,
      ∀ T : Fin a → Fin b → Fin (3 * k₃ + 2 * k₂ + k₁) → ℂ,
        ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin (3 * k₃ + 2 * k₂ + k₁) → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
            x t i * (y t j * w t k)) := by
  classical
  let G := Fin k₃ ⊕ (Fin k₂ ⊕ Fin k₁)
  let C : G → Type := fun g => match g with
    | .inl _ => Fin 3
    | .inr (.inl _) => Fin 2
    | .inr (.inr _) => Fin 1
  let _ : ∀ g, Fintype (C g) := fun g => by cases g with
    | inl _ => exact inferInstanceAs (Fintype (Fin 3))
    | inr s => cases s with
      | inl _ => exact inferInstanceAs (Fintype (Fin 2))
      | inr _ => exact inferInstanceAs (Fintype (Fin 1))
  let R := r - (k₃ * m₃ + k₂ * m₂ + k₁ * m₁)
  let P := (Fin k₃ × Fin m₃) ⊕ ((Fin k₂ × Fin m₂) ⊕ ((Fin k₁ × Fin m₁) ⊕ Fin R))
  let label : P → Option G := fun p => match p with
    | .inl (g, _) => some (.inl g)
    | .inr (.inl (g, _)) => some (.inr (.inl g))
    | .inr (.inr (.inl (g, _))) => some (.inr (.inr g))
    | .inr (.inr (.inr _)) => none
  have hP : Fintype.card P = r := by
    simp only [P, R, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have one : ∀ g : G,
      ∃ x : P → Fin a → ℂ, ∃ y : P → Fin b → ℂ, ∃ z : P → C g → ℂ,
        ∀ T : Fin a → Fin b → C g → ℂ, ∃ u : P → Fin a → ℂ, ∃ v : P → Fin b → ℂ,
        ∃ w : P → C g → ℂ, ∀ i j k,
          T i j k = ∑ t, ((if label t = some g
            then u t i * (y t j * z t k) + x t i * (v t j * z t k) else 0) +
            x t i * (y t j * w t k)) := by
    intro g
    cases g with
    | inl g₃ =>
      rcases triad with hk | hloc
      · exact False.elim (by have := g₃.isLt; omega)
      · obtain ⟨e, he⟩ := complement_equiv hP (fun t : Fin m₃ => (Sum.inl (g₃, t) : P))
          (fun t₁ t₂ h => by injection h with h'; exact congrArg Prod.snd h')
        exact restricted_tangent_of_split (fun p => label p = some (.inl g₃)) e
          (fun t => by rw [he t]) hloc
    | inr s =>
      cases s with
      | inl g₂ =>
        rcases pencil with hk | hloc
        · exact False.elim (by have := g₂.isLt; omega)
        · obtain ⟨e, he⟩ := complement_equiv hP (fun t : Fin m₂ => (Sum.inr (.inl (g₂, t)) : P))
            (fun t₁ t₂ h => by injection h with h'; injection h' with h''; exact congrArg Prod.snd h'')
          exact restricted_tangent_of_split (fun p => label p = some (.inr (.inl g₂))) e
            (fun t => by rw [he t]) hloc
      | inr g₁ =>
        rcases slice with hk | hloc
        · exact False.elim (by have := g₁.isLt; omega)
        · obtain ⟨e, he⟩ := complement_equiv hP (fun t : Fin m₁ => (Sum.inr (.inr (.inl (g₁, t))) : P))
            (fun t₁ t₂ h => by injection h with h'; injection h' with h''; injection h'' with h'''; exact congrArg Prod.snd h''')
          exact restricted_tangent_of_split (fun p => label p = some (.inr (.inr g₁))) e
            (fun t => by rw [he t]) hloc
  obtain ⟨x, y, z, cover⟩ := spans_of_dep_blocks label one
  let ep : Fin r ≃ P := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hP])
  have hC : Fintype.card (Sigma C) = 3 * k₃ + 2 * k₂ + k₁ := by
    simp only [Fintype.card_sigma]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [C, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  let ec : Fin (3 * k₃ + 2 * k₂ + k₁) ≃ Sigma C :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hC])
  refine ⟨fun t => x (ep t), fun t => y (ep t), fun t k => z (ep t) (ec k), ?_⟩
  intro T
  obtain ⟨u, v, w, hit⟩ := cover fun i j k => T i j (ec.symm k)
  refine ⟨fun t => u (ep t), fun t => v (ep t), fun t k => w (ep t) (ec k), ?_⟩
  intro i j k
  have h := hit i j (ec k)
  simp only [Equiv.symm_apply_apply] at h
  rw [h, ← ep.sum_comp]

private theorem many_mixed_second (a b k₃ k₂ k₁ m₃ m₂ m₁ r : ℕ)
    (slots : k₃ * m₃ + k₂ * m₂ + k₁ * m₁ ≤ r)
    (triad : k₃ = 0 ∨
      ∃ x : Fin m₃ → Fin a → ℂ, ∃ y : Fin m₃ → Fin b → ℂ, ∃ z : Fin m₃ → Fin 3 → ℂ,
      ∃ x' : Fin (r - m₃) → Fin a → ℂ, ∃ y' : Fin (r - m₃) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin 3 → ℂ,
        ∃ u : Fin m₃ → Fin a → ℂ, ∃ v : Fin m₃ → Fin b → ℂ,
        ∃ w : Fin m₃ → Fin 3 → ℂ, ∃ w' : Fin (r - m₃) → Fin 3 → ℂ, ∀ i j k,
          T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
            x t i * (y t j * w t k))) +
            ∑ t, x' t i * (y' t j * w' t k))
    (pencil : k₂ = 0 ∨
      ∃ x : Fin m₂ → Fin a → ℂ, ∃ y : Fin m₂ → Fin b → ℂ, ∃ z : Fin m₂ → Fin 2 → ℂ,
      ∃ x' : Fin (r - m₂) → Fin a → ℂ, ∃ y' : Fin (r - m₂) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin 2 → ℂ,
        ∃ u : Fin m₂ → Fin a → ℂ, ∃ v : Fin m₂ → Fin b → ℂ,
        ∃ w : Fin m₂ → Fin 2 → ℂ, ∃ w' : Fin (r - m₂) → Fin 2 → ℂ, ∀ i j k,
          T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
            x t i * (y t j * w t k))) +
            ∑ t, x' t i * (y' t j * w' t k))
    (slice : k₁ = 0 ∨
      ∃ x : Fin m₁ → Fin a → ℂ, ∃ y : Fin m₁ → Fin b → ℂ, ∃ z : Fin m₁ → Fin 1 → ℂ,
      ∃ x' : Fin (r - m₁) → Fin a → ℂ, ∃ y' : Fin (r - m₁) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin 1 → ℂ,
        ∃ u : Fin m₁ → Fin a → ℂ, ∃ v : Fin m₁ → Fin b → ℂ,
        ∃ w : Fin m₁ → Fin 1 → ℂ, ∃ w' : Fin (r - m₁) → Fin 1 → ℂ, ∀ i j k,
          T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
            x t i * (y t j * w t k))) +
            ∑ t, x' t i * (y' t j * w' t k)) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin (3 * k₃ + 2 * k₂ + k₁) → ℂ,
    ∃ z : Fin r → Fin b → ℂ,
      ∀ T : Fin a → Fin (3 * k₃ + 2 * k₂ + k₁) → Fin b → ℂ,
        ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin (3 * k₃ + 2 * k₂ + k₁) → ℂ,
        ∃ w : Fin r → Fin b → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
            x t i * (y t j * w t k)) :=
  CriticalHigher.Blocks.tangent_swap_last (many_mixed_third a b k₃ k₂ k₁ m₃ m₂ m₁ r slots triad pencil slice)

private theorem many_mixed_first (a b k₃ k₂ k₁ m₃ m₂ m₁ r : ℕ)
    (slots : k₃ * m₃ + k₂ * m₂ + k₁ * m₁ ≤ r)
    (triad : k₃ = 0 ∨
      ∃ x : Fin m₃ → Fin a → ℂ, ∃ y : Fin m₃ → Fin b → ℂ, ∃ z : Fin m₃ → Fin 3 → ℂ,
      ∃ x' : Fin (r - m₃) → Fin a → ℂ, ∃ y' : Fin (r - m₃) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin 3 → ℂ,
        ∃ u : Fin m₃ → Fin a → ℂ, ∃ v : Fin m₃ → Fin b → ℂ,
        ∃ w : Fin m₃ → Fin 3 → ℂ, ∃ w' : Fin (r - m₃) → Fin 3 → ℂ, ∀ i j k,
          T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
            x t i * (y t j * w t k))) +
            ∑ t, x' t i * (y' t j * w' t k))
    (pencil : k₂ = 0 ∨
      ∃ x : Fin m₂ → Fin a → ℂ, ∃ y : Fin m₂ → Fin b → ℂ, ∃ z : Fin m₂ → Fin 2 → ℂ,
      ∃ x' : Fin (r - m₂) → Fin a → ℂ, ∃ y' : Fin (r - m₂) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin 2 → ℂ,
        ∃ u : Fin m₂ → Fin a → ℂ, ∃ v : Fin m₂ → Fin b → ℂ,
        ∃ w : Fin m₂ → Fin 2 → ℂ, ∃ w' : Fin (r - m₂) → Fin 2 → ℂ, ∀ i j k,
          T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
            x t i * (y t j * w t k))) +
            ∑ t, x' t i * (y' t j * w' t k))
    (slice : k₁ = 0 ∨
      ∃ x : Fin m₁ → Fin a → ℂ, ∃ y : Fin m₁ → Fin b → ℂ, ∃ z : Fin m₁ → Fin 1 → ℂ,
      ∃ x' : Fin (r - m₁) → Fin a → ℂ, ∃ y' : Fin (r - m₁) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin 1 → ℂ,
        ∃ u : Fin m₁ → Fin a → ℂ, ∃ v : Fin m₁ → Fin b → ℂ,
        ∃ w : Fin m₁ → Fin 1 → ℂ, ∃ w' : Fin (r - m₁) → Fin 1 → ℂ, ∀ i j k,
          T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
            x t i * (y t j * w t k))) +
            ∑ t, x' t i * (y' t j * w' t k)) :
    ∃ x : Fin r → Fin (3 * k₃ + 2 * k₂ + k₁) → ℂ, ∃ y : Fin r → Fin a → ℂ,
    ∃ z : Fin r → Fin b → ℂ,
      ∀ T : Fin (3 * k₃ + 2 * k₂ + k₁) → Fin a → Fin b → ℂ,
        ∃ u : Fin r → Fin (3 * k₃ + 2 * k₂ + k₁) → ℂ, ∃ v : Fin r → Fin a → ℂ,
        ∃ w : Fin r → Fin b → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
            x t i * (y t j * w t k)) :=
  CriticalHigher.Blocks.tangent_cycle (many_mixed_third a b k₃ k₂ k₁ m₃ m₂ m₁ r slots triad pencil slice)

end CriticalHigher.MixedTriad

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1_H2_R1

open Arxiv.«0805.3777»

/-- General local three-slice augmented tangent surjectivity on `a × b × 3`
tensors with `m` marked points and `r - m` exterior rank-one updates whenever
the three-slice dimension budget holds. -/
def H1 : Prop :=
  ∀ a b m r : ℕ, 3 ≤ m → m ≤ a → m ≤ b → m ≤ r →
    3 * (a * b - r) ≤ m * (a + b - 2) →
    ∃ x : Fin m → Fin a → ℂ, ∃ y : Fin m → Fin b → ℂ, ∃ z : Fin m → Fin 3 → ℂ,
    ∃ x' : Fin (r - m) → Fin a → ℂ, ∃ y' : Fin (r - m) → Fin b → ℂ,
    ∀ T : Fin a → Fin b → Fin 3 → ℂ,
      ∃ u : Fin m → Fin a → ℂ, ∃ v : Fin m → Fin b → ℂ,
      ∃ w : Fin m → Fin 3 → ℂ, ∃ w' : Fin (r - m) → Fin 3 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
          x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k)

/-- Remaining critical formats outside the even pencil screen, the odd pencil
screen, the four-by-three-slice screen, and the mixed three/two/one-slice screen. -/
def H2 : Prop :=
  ∀ a b r : ℕ, 4 ≤ a → a ≤ b → 0 < r → r < (a - 1) * (b - 1) →
    let N := min ((a - 1) * (b - 1)) (r * (a + b - 2) / (a * b - r))
    b ≤ N → a * b * N ⌈/⌉ (a + b + N - 2) = r →
    let pencil (u v w : ℕ) := ∃ k m : ℕ, w = 2 * k ∧ k * m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2 * (u * v - r) ≤ m * (u + v - 2)
    let oddPencil (u v w : ℕ) := ∃ k m m₁ : ℕ, w = 2 * k + 1 ∧ k * m + m₁ ≤ r ∧
      2 ≤ m ∧ m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2 * (u * v - r) ≤ m * (u + v - 2) ∧
      m₁ ≤ u ∧ m₁ ≤ v ∧ (u - m₁) * (v - m₁) + m₁ ≤ r
    let triadFour (v w : ℕ) := a = 4 ∧ ∃ k : ℕ, w = 3 * k ∧ 4 * k ≤ r ∧
      3 * (4 * v - r) ≤ 4 * (v + 2)
    let mixedTriad (u v w : ℕ) := ∃ k₃ k₂ k₁ m₃ m₂ m₁ : ℕ,
      w = 3 * k₃ + 2 * k₂ + k₁ ∧ k₃ * m₃ + k₂ * m₂ + k₁ * m₁ ≤ r ∧
      (k₃ = 0 ∨ (3 ≤ m₃ ∧ m₃ ≤ u ∧ m₃ ≤ v ∧ m₃ ≤ r ∧ 3 * (u * v - r) ≤ m₃ * (u + v - 2))) ∧
      (k₂ = 0 ∨ (2 ≤ m₂ ∧ m₂ ≤ u ∧ m₂ ≤ v ∧ m₂ ≤ r ∧ 2 * (u * v - r) ≤ m₂ * (u + v - 2))) ∧
      (k₁ = 0 ∨ (m₁ ≤ u ∧ m₁ ≤ v ∧ (u - m₁) * (v - m₁) + m₁ ≤ r))
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(oddPencil a b N ∨ oddPencil b N a ∨ oddPencil a N b) →
    ¬(triadFour b N ∨ triadFour N b) →
    ¬(mixedTriad a b N ∨ mixedTriad b N a ∨ mixedTriad a N b) →
    Arxiv.«0805.3777».IsGenericRank [a, b, N] r

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1.H2 := by
  intro h1 h2 a b r ha hab hr hlt N hbn hcount _ _ _ hpencil hodd htri
  let mixedTriad (u v w : ℕ) := ∃ k₃ k₂ k₁ m₃ m₂ m₁ : ℕ,
    w = 3 * k₃ + 2 * k₂ + k₁ ∧ k₃ * m₃ + k₂ * m₂ + k₁ * m₁ ≤ r ∧
    (k₃ = 0 ∨ (3 ≤ m₃ ∧ m₃ ≤ u ∧ m₃ ≤ v ∧ m₃ ≤ r ∧ 3 * (u * v - r) ≤ m₃ * (u + v - 2))) ∧
    (k₂ = 0 ∨ (2 ≤ m₂ ∧ m₂ ≤ u ∧ m₂ ≤ v ∧ m₂ ≤ r ∧ 2 * (u * v - r) ≤ m₂ * (u + v - 2))) ∧
    (k₁ = 0 ∨ (m₁ ≤ u ∧ m₁ ≤ v ∧ (u - m₁) * (v - m₁) + m₁ ≤ r))
  by_cases hmix : mixedTriad a b N ∨ mixedTriad b N a ∨ mixedTriad a N b
  · refine CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by omega) hab hbn hcount.symm ?_
    rcases hmix with h | h | h
    · rcases h with ⟨k₃, k₂, k₁, m₃, m₂, m₁, hw, hslots, h3, h2', h1'⟩
      rw [hw]
      exact CriticalHigher.MixedTriad.many_mixed_third a b k₃ k₂ k₁ m₃ m₂ m₁ r hslots
        (h3.imp id fun ⟨hm3, ha3, hb3, hr3, hbud⟩ => h1 a b m₃ r hm3 ha3 hb3 hr3 hbud)
        (h2'.imp id fun ⟨hm2, ha2, hb2, hr2, hbud⟩ =>
          HigherPencil.local_pencil_fin hm2 ha2 hb2 hr2 hbud)
        (h1'.imp id fun ⟨ha1, hb1, hbud⟩ =>
          CriticalHigher.MixedTriad.local_slice_fin ha1 hb1 hbud)
    · rcases h with ⟨k₃, k₂, k₁, m₃, m₂, m₁, hw, hslots, h3, h2', h1'⟩
      rw [hw]
      exact CriticalHigher.MixedTriad.many_mixed_first b N k₃ k₂ k₁ m₃ m₂ m₁ r hslots
        (h3.imp id fun ⟨hm3, ha3, hb3, hr3, hbud⟩ => h1 b N m₃ r hm3 ha3 hb3 hr3 hbud)
        (h2'.imp id fun ⟨hm2, ha2, hb2, hr2, hbud⟩ =>
          HigherPencil.local_pencil_fin hm2 ha2 hb2 hr2 hbud)
        (h1'.imp id fun ⟨ha1, hb1, hbud⟩ =>
          CriticalHigher.MixedTriad.local_slice_fin ha1 hb1 hbud)
    · rcases h with ⟨k₃, k₂, k₁, m₃, m₂, m₁, hw, hslots, h3, h2', h1'⟩
      rw [hw]
      exact CriticalHigher.MixedTriad.many_mixed_second a N k₃ k₂ k₁ m₃ m₂ m₁ r hslots
        (h3.imp id fun ⟨hm3, ha3, hb3, hr3, hbud⟩ => h1 a N m₃ r hm3 ha3 hb3 hr3 hbud)
        (h2'.imp id fun ⟨hm2, ha2, hb2, hr2, hbud⟩ =>
          HigherPencil.local_pencil_fin hm2 ha2 hb2 hr2 hbud)
        (h1'.imp id fun ⟨ha1, hb1, hbud⟩ =>
          CriticalHigher.MixedTriad.local_slice_fin ha1 hb1 hbud)
  · exact h2 a b r ha hab hr hlt hbn hcount hpencil hodd htri hmix

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1_H2_R1
