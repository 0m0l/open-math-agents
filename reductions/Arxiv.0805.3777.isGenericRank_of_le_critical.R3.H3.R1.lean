import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3

/-!
Mixed odd-axis pencil-plus-slice gluing and three-slice block lifting
for critical tensor rank formats with first dimension at least four.
-/

namespace CriticalHigher.OddBlocks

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
  by_cases hit : label t = some g
  · simp [Z, hit]
  · simp [Z, hit]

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
complement inside a finite point set of size r. -/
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
private theorem local_slice_fin {u v m₁ r : ℕ} (hu : m₁ ≤ u) (hv : m₁ ≤ v) (hr : m₁ ≤ r)
    (budget : (u - m₁) * (v - m₁) + m₁ ≤ r) :
    ∃ x : Fin m₁ → Fin u → ℂ, ∃ y : Fin m₁ → Fin v → ℂ, ∃ z : Fin m₁ → Fin 1 → ℂ,
    ∃ x' : Fin (r - m₁) → Fin u → ℂ, ∃ y' : Fin (r - m₁) → Fin v → ℂ,
    ∀ T : Fin u → Fin v → Fin 1 → ℂ,
      ∃ u' : Fin m₁ → Fin u → ℂ, ∃ v' : Fin m₁ → Fin v → ℂ,
      ∃ w : Fin m₁ → Fin 1 → ℂ, ∃ w' : Fin (r - m₁) → Fin 1 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u' t i * (y t j * z t k) + x t i * (v' t j * z t k) + x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k) := by
  classical
  let A := Fin m₁ ⊕ Fin (u - m₁)
  let B := Fin m₁ ⊕ Fin (v - m₁)
  let ea : A ≃ Fin u := finSumFinEquiv.trans (finCongr (by omega))
  let eb : B ≃ Fin v := finSumFinEquiv.trans (finCongr (by omega))
  let Q := Fin (u - m₁) × Fin (v - m₁)
  let ep : Q ⊕ Fin (r - m₁ - Fintype.card Q) ≃ Fin (r - m₁) := Fintype.equivOfCardEq (by
    simp only [Q, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega)
  let x (t : Fin m₁) (i : A) : ℂ := if i = .inl t then 1 else 0
  let y (t : Fin m₁) (j : B) : ℂ := if j = .inl t then 1 else 0
  let z (_ : Fin m₁) (_ : Fin 1) : ℂ := 1
  let xp (p : Fin (r - m₁)) (i : A) : ℂ :=
    (ep.symm p).elim (fun ab => if i = .inr ab.1 then 1 else 0) (fun _ => 0)
  let yp (p : Fin (r - m₁)) (j : B) : ℂ :=
    (ep.symm p).elim (fun ab => if j = .inr ab.2 then 1 else 0) (fun _ => 0)
  have blockSpan : ∀ T : A → B → Fin 1 → ℂ,
      ∃ u' : Fin m₁ → A → ℂ, ∃ v' : Fin m₁ → B → ℂ,
      ∃ w : Fin m₁ → Fin 1 → ℂ, ∃ w' : Fin (r - m₁) → Fin 1 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u' t i * (y t j * z t k) + x t i * (v' t j * z t k) + x t i * (y t j * w t k))) +
          ∑ t, xp t i * (yp t j * w' t k) := by
    intro T
    let u' (t : Fin m₁) (i : A) : ℂ := T i (.inl t) 0
    let v' (t : Fin m₁) (j : B) : ℂ := j.elim (fun _ => 0) (fun b => T (.inl t) (.inr b) 0)
    let w (_ : Fin m₁) (_ : Fin 1) : ℂ := 0
    let w' (p : Fin (r - m₁)) (_ : Fin 1) : ℂ :=
      (ep.symm p).elim (fun ab => T (.inr ab.1) (.inr ab.2) 0) (fun _ => 0)
    refine ⟨u', v', w, w', ?_⟩
    intro i j k
    obtain rfl : k = 0 := Fin.eq_zero k
    cases i with
    | inl a =>
      cases j with
      | inl b =>
        have h1 : (∑ t : Fin m₁, (u' t (.inl a) * (y t (.inl b) * z t 0) +
            x t (.inl a) * (v' t (.inl b) * z t 0) + x t (.inl a) * (y t (.inl b) * w t 0))) =
            T (.inl a) (.inl b) 0 := by
          simp [A, B, u', v', w, x, y, z]
        have h2 : (∑ t : Fin (r - m₁), xp t (.inl a) * (yp t (.inl b) * w' t 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          cases h : ep.symm t <;> simp [A, B, xp, yp, h]
        rw [h1, h2, add_zero]
      | inr b =>
        have h1 : (∑ t : Fin m₁, (u' t (.inl a) * (y t (.inr b) * z t 0) +
            x t (.inl a) * (v' t (.inr b) * z t 0) + x t (.inl a) * (y t (.inr b) * w t 0))) =
            T (.inl a) (.inr b) 0 := by
          simp [A, B, u', v', w, x, y, z]
        have h2 : (∑ t : Fin (r - m₁), xp t (.inl a) * (yp t (.inr b) * w' t 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          cases h : ep.symm t <;> simp [A, B, xp, yp, h]
        rw [h1, h2, add_zero]
    | inr a =>
      cases j with
      | inl b =>
        have h1 : (∑ t : Fin m₁, (u' t (.inr a) * (y t (.inl b) * z t 0) +
            x t (.inr a) * (v' t (.inl b) * z t 0) + x t (.inr a) * (y t (.inl b) * w t 0))) =
            T (.inr a) (.inl b) 0 := by
          simp [A, B, u', v', w, x, y, z]
        have h2 : (∑ t : Fin (r - m₁), xp t (.inr a) * (yp t (.inl b) * w' t 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          cases h : ep.symm t <;> simp [A, B, xp, yp, h]
        rw [h1, h2, add_zero]
      | inr b =>
        have h1 : (∑ t : Fin m₁, (u' t (.inr a) * (y t (.inr b) * z t 0) +
            x t (.inr a) * (v' t (.inr b) * z t 0) + x t (.inr a) * (y t (.inr b) * w t 0))) = 0 := by
          simp [x, y]
        have h2 : (∑ t : Fin (r - m₁), xp t (.inr a) * (yp t (.inr b) * w' t 0)) =
            T (.inr a) (.inr b) 0 := by
          rw [← ep.sum_comp, Fintype.sum_sum_type]
          simp only [xp, yp, w', Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
            mul_zero, Finset.sum_const_zero, add_zero]
          dsimp only [A, B, Q]
          rw [Fintype.sum_prod_type]
          simp
        rw [h1, h2, zero_add]
  refine ⟨fun t i => x t (ea.symm i), fun t j => y t (eb.symm j), z,
    fun t i => xp t (ea.symm i), fun t j => yp t (eb.symm j), ?_⟩
  intro T
  obtain ⟨u', v', w, w', hit⟩ := blockSpan (fun i j k => T (ea i) (eb j) k)
  refine ⟨fun t i => u' t (ea.symm i), fun t j => v' t (eb.symm j), w, w', ?_⟩
  intro i j k
  simpa only [Equiv.apply_symm_apply] using hit (ea.symm i) (eb.symm j) k

/-- Spanning tangent witness on an odd third axis by gluing k two-slice
pencils with one single-slice matrix corner block. -/
private theorem odd_pencil_third (u v k m m₁ r : ℕ) (slots : k * m + m₁ ≤ r)
    (hm : 2 ≤ m) (hu : m ≤ u) (hv : m ≤ v) (hr : m ≤ r)
    (budget : 2 * (u * v - r) ≤ m * (u + v - 2))
    (hu₁ : m₁ ≤ u) (hv₁ : m₁ ≤ v) (budget₁ : (u - m₁) * (v - m₁) + m₁ ≤ r) :
    ∃ X : Fin r → Fin u → ℂ, ∃ Y : Fin r → Fin v → ℂ, ∃ Z : Fin r → Fin (2 * k + 1) → ℂ,
      ∀ T : Fin u → Fin v → Fin (2 * k + 1) → ℂ,
        ∃ u' : Fin r → Fin u → ℂ, ∃ v' : Fin r → Fin v → ℂ, ∃ w : Fin r → Fin (2 * k + 1) → ℂ,
        ∀ i j s, T i j s =
          ∑ t, (u' t i * (Y t j * Z t s) + X t i * (v' t j * Z t s) + X t i * (Y t j * w t s)) := by
  classical
  let P := (Fin k × Fin m) ⊕ (Fin m₁ ⊕ Fin (r - (k * m + m₁)))
  let G := Fin k ⊕ Unit
  let C : G → Type := fun g => Fin (Sum.elim (fun _ => 2) (fun _ => 1) g)
  let label : P → Option G :=
    Sum.elim (fun p => some (.inl p.1)) (Sum.elim (fun _ => some (.inr ())) (fun _ => none))
  have cardP : Fintype.card P = r := by
    simp only [P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hr₁ : m₁ ≤ r := by omega
  have each (g : G) : ∃ X : P → Fin u → ℂ, ∃ Y : P → Fin v → ℂ, ∃ Z : P → C g → ℂ,
      ∀ T : Fin u → Fin v → C g → ℂ, ∃ u' : P → Fin u → ℂ, ∃ v' : P → Fin v → ℂ,
      ∃ w : P → C g → ℂ, ∀ i j s,
        T i j s = ∑ t, ((if label t = some g
          then u' t i * (Y t j * Z t s) + X t i * (v' t j * Z t s) else 0) +
          X t i * (Y t j * w t s)) := by
    cases g with
    | inl g₀ =>
      let f : Fin m → P := fun j => .inl (g₀, j)
      have hf : Function.Injective f := fun a b h => congrArg Prod.snd (Sum.inl.inj h)
      obtain ⟨e, he⟩ := complement_equiv cardP f hf
      refine restricted_tangent_of_split (fun t => label t = some (.inl g₀)) e (fun j => ?_)
        (HigherPencil.local_pencil_fin hm hu hv hr budget)
      rw [he j]
      rfl
    | inr u₀ =>
      cases u₀
      let f : Fin m₁ → P := fun j => .inr (.inl j)
      have hf : Function.Injective f := fun a b h => Sum.inl.inj (Sum.inr.inj h)
      obtain ⟨e, he⟩ := complement_equiv cardP f hf
      refine restricted_tangent_of_split (fun t => label t = some (.inr ())) e (fun j => ?_)
        (local_slice_fin hu₁ hv₁ hr₁ budget₁)
      rw [he j]
      rfl
  obtain ⟨x, y, z, span⟩ := spans_of_dep_blocks label each
  let points : P ≃ Fin r := Fintype.equivFinOfCardEq cardP
  let sigmaSplit : Sigma C ≃ (Fin k × Fin 2) ⊕ Fin 1 :=
    { toFun := fun
        | ⟨.inl g, s⟩ => .inl (g, s)
        | ⟨.inr (), s⟩ => .inr s
      invFun := fun
        | .inl (g, s) => ⟨.inl g, s⟩
        | .inr s => ⟨.inr (), s⟩
      left_inv := fun
        | ⟨.inl _, _⟩ => rfl
        | ⟨.inr (), _⟩ => rfl
      right_inv := fun
        | .inl (_, _) => rfl
        | .inr _ => rfl }
  let coords : Sigma C ≃ Fin (2 * k + 1) :=
    (sigmaSplit.trans (((Equiv.prodComm _ _).trans finProdFinEquiv).sumCongr (Equiv.refl _))).trans
      finSumFinEquiv
  refine ⟨fun t => x (points.symm t), fun t => y (points.symm t),
    fun t s => z (points.symm t) (coords.symm s), ?_⟩
  intro T
  obtain ⟨u', v', w, hcover⟩ := span fun i j s => T i j (coords s)
  refine ⟨fun t => u' (points.symm t), fun t => v' (points.symm t),
    fun t s => w (points.symm t) (coords.symm s), ?_⟩
  intro i j s
  have atRow := hcover i j (coords.symm s)
  simp only [Equiv.apply_symm_apply] at atRow
  rw [atRow, ← points.sum_comp]
  simp only [Equiv.symm_apply_apply]

/-- Spanning tangent witness whenever any axis passes the mixed
odd-axis pencil-plus-slice screen. -/
theorem tangent_of_odd_pencil_screen {a b n r : ℕ}
    (screen :
      let oddPencil (u v w : ℕ) := ∃ k m m₁ : ℕ, w = 2 * k + 1 ∧ k * m + m₁ ≤ r ∧
        2 ≤ m ∧ m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2 * (u * v - r) ≤ m * (u + v - 2) ∧
        m₁ ≤ u ∧ m₁ ≤ v ∧ (u - m₁) * (v - m₁) + m₁ ≤ r
      oddPencil a b n ∨ oddPencil b n a ∨ oddPencil a n b) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin n → ℂ,
      ∀ T : Fin a → Fin b → Fin n → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin n → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k)) := by
  rcases screen with ⟨k, m, m₁, rfl, slots, hm, ha, hb, hr, bud, ha₁, hb₁, bud₁⟩ |
    ⟨k, m, m₁, rfl, slots, hm, hb, hn, hr, bud, hb₁, hn₁, bud₁⟩ |
    ⟨k, m, m₁, rfl, slots, hm, ha, hn, hr, bud, ha₁, hn₁, bud₁⟩
  · exact odd_pencil_third a b k m m₁ r slots hm ha hb hr bud ha₁ hb₁ bud₁
  · exact CriticalHigher.Blocks.tangent_cycle
      (odd_pencil_third b n k m m₁ r slots hm hb hn hr bud hb₁ hn₁ bud₁)
  · exact CriticalHigher.Blocks.tangent_swap_last
      (odd_pencil_third a n k m m₁ r slots hm ha hn hr bud ha₁ hn₁ bud₁)

/-- Gluing k three-slice local tangent witnesses along the third axis. -/
theorem many_triad_third (a b h m r : ℕ) (slots : h * m ≤ r)
    (one : ∃ x : Fin m → Fin a → ℂ, ∃ y : Fin m → Fin b → ℂ, ∃ z : Fin m → Fin 3 → ℂ,
      ∃ x' : Fin (r - m) → Fin a → ℂ, ∃ y' : Fin (r - m) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin 3 → ℂ, ∃ u : Fin m → Fin a → ℂ, ∃ v : Fin m → Fin b → ℂ,
      ∃ w : Fin m → Fin 3 → ℂ, ∃ w' : Fin (r - m) → Fin 3 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k)) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin (3 * h) → ℂ,
      ∀ T : Fin a → Fin b → Fin (3 * h) → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin (3 * h) → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) + X t i * (Y t j * w t k)) := by
  classical
  by_cases empty : h = 0
  · subst h
    exact ⟨0, 0, 0, fun _ => ⟨0, 0, 0, fun _ _ k => Fin.elim0 k⟩⟩
  let P := (Fin h × Fin m) ⊕ Fin (r - h * m)
  have cardP : Fintype.card P = r := by
    simp only [P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  let label : P → Fin h := Sum.elim Prod.fst (fun _ => ⟨0, Nat.pos_of_ne_zero empty⟩)
  have each (g : Fin h) : ∃ X : P → Fin a → ℂ, ∃ Y : P → Fin b → ℂ, ∃ Z : P → Fin 3 → ℂ,
      ∀ T : Fin a → Fin b → Fin 3 → ℂ, ∃ u : P → Fin a → ℂ, ∃ v : P → Fin b → ℂ,
      ∃ w : P → Fin 3 → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if label t = g
          then u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) else 0) +
          X t i * (Y t j * w t k)) := by
    let f : Fin m → P := fun j => .inl (g, j)
    have hf : Function.Injective f := fun u v ev => congrArg Prod.snd (Sum.inl.inj ev)
    obtain ⟨e, he⟩ := complement_equiv cardP f hf
    apply restricted_tangent_of_split (fun t => label t = g) e _ one
    intro s
    rw [he s]
    rfl
  obtain ⟨x, y, z, span⟩ := CriticalHigher.Blocks.spans_of_blocks label each
  let points : P ≃ Fin r := Fintype.equivFinOfCardEq cardP
  let coords : (Fin h × Fin 3) ≃ Fin (3 * h) := (Equiv.prodComm _ _).trans finProdFinEquiv
  refine ⟨fun t => x (points.symm t), fun t => y (points.symm t),
    fun t k => z (points.symm t) (coords.symm k), ?_⟩
  intro T
  obtain ⟨u, v, w, hcover⟩ := span fun i j k => T i j (coords k)
  refine ⟨fun t => u (points.symm t), fun t => v (points.symm t),
    fun t k => w (points.symm t) (coords.symm k), ?_⟩
  intro i j k
  have atRow := hcover i j (coords.symm k)
  simp only [Equiv.apply_symm_apply] at atRow
  rw [atRow, ← points.sum_comp]
  simp only [Equiv.symm_apply_apply]

/-- Gluing k three-slice local tangent witnesses along the second axis. -/
theorem many_triad_second (a b h m r : ℕ) (slots : h * m ≤ r)
    (one : ∃ x : Fin m → Fin a → ℂ, ∃ y : Fin m → Fin b → ℂ, ∃ z : Fin m → Fin 3 → ℂ,
      ∃ x' : Fin (r - m) → Fin a → ℂ, ∃ y' : Fin (r - m) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin 3 → ℂ, ∃ u : Fin m → Fin a → ℂ, ∃ v : Fin m → Fin b → ℂ,
      ∃ w : Fin m → Fin 3 → ℂ, ∃ w' : Fin (r - m) → Fin 3 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k)) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin (3 * h) → ℂ, ∃ Z : Fin r → Fin b → ℂ,
      ∀ T : Fin a → Fin (3 * h) → Fin b → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin (3 * h) → ℂ, ∃ w : Fin r → Fin b → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) + X t i * (Y t j * w t k)) := by
  exact CriticalHigher.Blocks.tangent_swap_last (many_triad_third a b h m r slots one)

end CriticalHigher.OddBlocks

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1

open Arxiv.«0805.3777»

/-- Local three-slice augmented tangent surjectivity on four by v by three
tensors with four marked points and exterior rank-one updates. -/
def H1 : Prop :=
  ∀ v r : ℕ, 4 ≤ v → 4 ≤ r → 3 * (4 * v - r) ≤ 4 * (v + 2) →
    ∃ x : Fin 4 → Fin 4 → ℂ, ∃ y : Fin 4 → Fin v → ℂ, ∃ z : Fin 4 → Fin 3 → ℂ,
    ∃ x' : Fin (r - 4) → Fin 4 → ℂ, ∃ y' : Fin (r - 4) → Fin v → ℂ,
    ∀ T : Fin 4 → Fin v → Fin 3 → ℂ,
      ∃ u : Fin 4 → Fin 4 → ℂ, ∃ v' : Fin 4 → Fin v → ℂ,
      ∃ w : Fin 4 → Fin 3 → ℂ, ∃ w' : Fin (r - 4) → Fin 3 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v' t j * z t k) + x t i * (y t j * w t k))) +
          ∑ t, x' t i * (y' t j * w' t k)

/-- Remaining critical formats outside the even pencil screen, the mixed
odd-axis pencil-plus-slice screen, and the four-by-three-slice screen. -/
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
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(oddPencil a b N ∨ oddPencil b N a ∨ oddPencil a N b) →
    ¬(triadFour b N ∨ triadFour N b) →
    Arxiv.«0805.3777».IsGenericRank [a, b, N] r

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3.H3 := by
  intro h1 h2 a b r ha hab hr hlt N hbn hcount pencil hpencil
  let oddPencil (u v w : ℕ) := ∃ k m m₁ : ℕ, w = 2 * k + 1 ∧ k * m + m₁ ≤ r ∧
    2 ≤ m ∧ m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2 * (u * v - r) ≤ m * (u + v - 2) ∧
    m₁ ≤ u ∧ m₁ ≤ v ∧ (u - m₁) * (v - m₁) + m₁ ≤ r
  let triadFour (v w : ℕ) := a = 4 ∧ ∃ k : ℕ, w = 3 * k ∧ 4 * k ≤ r ∧
    3 * (4 * v - r) ≤ 4 * (v + 2)
  by_cases hodd : oddPencil a b N ∨ oddPencil b N a ∨ oddPencil a N b
  · exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by omega) hab hbn hcount.symm
      (CriticalHigher.OddBlocks.tangent_of_odd_pencil_screen hodd)
  · by_cases htri : triadFour b N ∨ triadFour N b
    · refine CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by omega) hab hbn hcount.symm ?_
      rcases htri with ⟨ha4, k, hN, h4k, hbud⟩ | ⟨ha4, k, hb3, h4k, hbud⟩
      · have hr4 : 4 ≤ r := by omega
        have hb4 : 4 ≤ b := by omega
        have hloc := h1 b r hb4 hr4 hbud
        have hwit := CriticalHigher.OddBlocks.many_triad_third 4 b k 4 r (by omega) hloc
        rw [ha4, hN]
        exact hwit
      · have hr4 : 4 ≤ r := by omega
        have hN4 : 4 ≤ N := by omega
        have hloc := h1 N r hN4 hr4 hbud
        have hwit := CriticalHigher.OddBlocks.many_triad_second 4 N k 4 r (by omega) hloc
        rw [ha4, hb3]
        exact hwit
    · exact h2 a b r ha hab hr hlt hbn hcount hpencil hodd htri

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1
