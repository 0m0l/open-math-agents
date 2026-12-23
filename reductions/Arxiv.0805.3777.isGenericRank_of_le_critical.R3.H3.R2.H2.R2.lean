import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2

/- Interior cuts on the three axes of Friedland's tensor rank problem

We keep at least two slices in each piece. A one-slice tensor is a
matrix, and dimension counting alone can overestimate its tangent span.
The common-specialization argument adapts the dependent block construction
of the odd-axis reduction R3.H3.R1. The geometric conclusions below
state their local spanning hypotheses explicitly.
-/

namespace FriedlandAxes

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

/-- Independently constructed proper pieces can use different samples. -/
theorem assemble {a b c r n m : ℕ} (nn : n ≤ c) (mm : m ≤ r)
    (one : (∃ x : Fin m → Fin a → ℂ, ∃ y : Fin m → Fin b → ℂ, ∃ z : Fin m → Fin n → ℂ,
  ∃ x' : Fin (r - m) → Fin a → ℂ, ∃ y' : Fin (r - m) → Fin b → ℂ,
  ∀ T : Fin a → Fin b → Fin n → ℂ, ∃ u : Fin m → Fin a → ℂ, ∃ v : Fin m → Fin b → ℂ,
    ∃ w : Fin m → Fin n → ℂ, ∃ w' : Fin (r - m) → Fin n → ℂ, ∀ i j k,
    T i j k = (∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))) +
      ∑ t, x' t i*(y' t j*w' t k))) (two : (∃ x : Fin (r-m) → Fin a → ℂ, ∃ y : Fin (r-m) → Fin b → ℂ, ∃ z : Fin (r-m) → Fin (c-n) → ℂ,
  ∃ x' : Fin (r - (r-m)) → Fin a → ℂ, ∃ y' : Fin (r - (r-m)) → Fin b → ℂ,
  ∀ T : Fin a → Fin b → Fin (c-n) → ℂ, ∃ u : Fin (r-m) → Fin a → ℂ, ∃ v : Fin (r-m) → Fin b → ℂ,
    ∃ w : Fin (r-m) → Fin (c-n) → ℂ, ∃ w' : Fin (r - (r-m)) → Fin (c-n) → ℂ, ∀ i j k,
    T i j k = (∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))) +
      ∑ t, x' t i*(y' t j*w' t k))) : (∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))) := by
  classical
  let P := Fin m ⊕ Fin (r-m)
  let G := Unit ⊕ Unit
  let C : G → Type := fun g => Fin (Sum.elim (fun _ => n) (fun _ => c-n) g)
  let label : P → Option G := Sum.elim (fun _ => some (.inl ())) (fun _ => some (.inr ()))
  have cardP : Fintype.card P = r := by
    simp only [P,Fintype.card_sum,Fintype.card_fin]
    omega
  have each (g : G) : ∃ X : P → Fin a → ℂ, ∃ Y : P → Fin b → ℂ, ∃ Z : P → C g → ℂ,
      ∀ T : Fin a → Fin b → C g → ℂ, ∃ u : P → Fin a → ℂ, ∃ v : P → Fin b → ℂ,
      ∃ w : P → C g → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if label t = some g
          then u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) else 0) +
          X t i * (Y t j * w t k)) := by
    rcases g with ⟨⟩|⟨⟩
    · exact restricted_tangent_of_split (fun p => label p = some (.inl ()))
        (Equiv.refl P) (fun _ => rfl) one
    · obtain ⟨e, he⟩ := complement_equiv cardP (Sum.inr : Fin (r-m) → P) Sum.inr_injective
      refine restricted_tangent_of_split (fun p => label p = some (.inr ())) e (fun j => ?_) two
      rw [he j]
      rfl
  obtain ⟨x,y,z,hit⟩ := spans_of_dep_blocks label each
  let points : P ≃ Fin r := Fintype.equivFinOfCardEq cardP
  let raw : Sigma C ≃ Fin n ⊕ Fin (c-n) :=
    { toFun := fun
        | ⟨.inl (), s⟩ => .inl s
        | ⟨.inr (), s⟩ => .inr s
      invFun := fun
        | .inl s => ⟨.inl (), s⟩
        | .inr s => ⟨.inr (), s⟩
      left_inv := fun
        | ⟨.inl (), _⟩ => rfl
        | ⟨.inr (), _⟩ => rfl
      right_inv := fun
        | .inl _ => rfl
        | .inr _ => rfl }
  let coords : Sigma C ≃ Fin c := raw.trans (finSumFinEquiv.trans (finCongr (by omega)))
  refine ⟨fun t => x (points.symm t), fun t => y (points.symm t),
    fun t s => z (points.symm t) (coords.symm s), ?_⟩
  intro T
  obtain ⟨u,v,w,hcover⟩ := hit fun i j s => T i j (coords s)
  refine ⟨fun t => u (points.symm t), fun t => v (points.symm t),
    fun t s => w (points.symm t) (coords.symm s), ?_⟩
  intro i j s
  have atRow := hcover i j (coords.symm s)
  simp only [Equiv.apply_symm_apply] at atRow
  rw [atRow, ← points.sum_comp]
  simp only [Equiv.symm_apply_apply]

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

/-- Paying for both sides of an interior cut is equivalent to clearing the
rounding cost of the first side with the available dimension surplus. -/
theorem cut_iff {a b c r : ℕ} (sp : 0<a+b-2) (dp : 0<a*b-r)
    (room : c*(a*b-r)≤r*(a+b-2)) :
    let S:=a+b-2
    let D:=a*b-r
    let L:=r*S-c*D
    (∃ n m : ℕ, 2 ≤ n ∧ n+2 ≤ c ∧ 0 < m ∧ m < r ∧ n*(a*b-r) ≤ m*(a+b-2) ∧
    (c-n)*(a*b-r) ≤ (r-m)*(a+b-2)) ↔ ∃ n : ℕ, 2≤n ∧ n+2≤c ∧ (n*D+L)%S≤L := by
  intro S D L
  change 0<S at sp
  change 0<D at dp
  change c*D ≤ r*S at room
  have funds : c*D+L=r*S := Nat.add_sub_of_le room
  constructor
  · rintro ⟨n,m,lo,hi,_,mr,left,right⟩
    refine ⟨n,lo,hi,?_⟩
    change n*D ≤ m*S at left
    change (c-n)*D ≤ (r-m)*S at right
    rw [Nat.sub_mul,Nat.sub_mul] at right
    have onlyC := Nat.mul_le_mul_right D (show n≤c by omega)
    have onlyM := Nat.mul_le_mul_right S mr.le
    have bound : m≤(n*D+L)/S := (Nat.le_div_iff_mul_le sp).mpr (by omega)
    have paid := Nat.mul_le_mul_right S bound
    have eq := Nat.div_add_mod' (n*D+L) S
    omega
  · rintro ⟨n,lo,hi,cost⟩
    let m:=(n*D+L)/S
    have eq : m*S+(n*D+L)%S=n*D+L := Nat.div_add_mod' _ _
    have nonzero := Nat.mul_pos (show 0<n by omega) dp
    have before : n*D<c*D := Nat.mul_lt_mul_of_pos_right (by omega) dp
    have pos : 0 < m := Nat.pos_of_mul_pos_right (show 0 < m*S by omega)
    have small : m<r := Nat.lt_of_mul_lt_mul_right (show m*S<r*S by omega)
    refine ⟨n,m,lo,hi,pos,small,?_,?_⟩
    · change n*D≤ m*S
      omega
    · change (c-n)*D≤(r-m)*S
      rw [Nat.sub_mul,Nat.sub_mul]
      omega

/-- Whenever the width and the number of samples share a divisor, cut off
one proportional part, or two parts if one part would have width one. -/
theorem primitive {a b c r : ℕ} (width : 4 ≤ c) (rp : 0 < r)
    (room : c*(a*b-r)≤r*(a+b-2)) (none : ¬(∃ n m : ℕ, 2 ≤ n ∧ n+2 ≤ c ∧ 0 < m ∧ m < r ∧ n*(a*b-r) ≤ m*(a+b-2) ∧
    (c-n)*(a*b-r) ≤ (r-m)*(a+b-2))) :
    r.Coprime c := by
  let g:=r.gcd c
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ rp
  change g=1
  by_contra neq
  have large : 2≤g := by omega
  obtain ⟨x,cx⟩ : g ∣ c := Nat.gcd_dvd_right _ _
  obtain ⟨y,ry⟩ : g ∣ r := Nat.gcd_dvd_left _ _
  have xp : 0<x := Nat.pos_of_mul_pos_left (show 0<g*x by omega)
  have yp : 0<y := Nat.pos_of_mul_pos_left (show 0<g*y by omega)
  have one : x*(a*b-r)≤y*(a+b-2) := by
    apply Nat.le_of_mul_le_mul_left _ gp
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← cx,← ry]
    exact room
  let t:=if x=1 then 2 else 1
  have sizes : 0<t ∧ t<g ∧ 2≤t*x ∧ t*x+2≤c := by
    by_cases tiny : x=1
    · simp only [t,tiny,if_true,Nat.mul_one] at *
      omega
    · have twice := Nat.mul_le_mul_right x large
      simp only [t,if_neg tiny,Nat.one_mul]
      omega
  have first := Nat.mul_le_mul_left t one
  have second := Nat.mul_le_mul_left (g-t) one
  have points := Nat.mul_lt_mul_of_pos_right sizes.2.1 yp
  refine none ⟨t*x,t*y,sizes.2.2.1,sizes.2.2.2,Nat.mul_pos sizes.1 yp,by omega,?_,?_⟩
  · simpa only [Nat.mul_assoc] using first
  · rw [cx,ry,← Nat.sub_mul,← Nat.sub_mul]
    simpa only [Nat.mul_assoc,ry] using second

/-- Neither a large width nor an ample surplus can survive this test. -/
theorem narrow {a b c r : ℕ} (size : 2≤a+b-2) (wp : 4 ≤ c) (dp : 0<a*b-r)
    (room : c*(a*b-r)≤r*(a+b-2)) (none : ¬(∃ n m : ℕ, 2 ≤ n ∧ n+2 ≤ c ∧ 0 < m ∧ m < r ∧ n*(a*b-r) ≤ m*(a+b-2) ∧
    (c-n)*(a*b-r) ≤ (r-m)*(a+b-2))) :
    let S:=a+b-2
    let D:=a*b-r
    let L:=r*S-c*D
    c≤S+1 ∧ L<S ∧ (∀ n : ℕ, 2≤n → n+2≤c → L<(n*D+L)%S) := by
  intro S D L
  have sp : 0<S := by omega
  have obstruction (n : ℕ) (low : 2≤n) (high : n+2≤c) : L<(n*D+L)%S := by
    exact lt_of_not_ge fun le => none ((cut_iff sp dp room).mpr ⟨n,low,high,le⟩)
  have small : L<S := (obstruction 2 le_rfl wp).trans (Nat.mod_lt _ sp)
  refine ⟨?_,small,obstruction⟩
  by_contra! big
  have atS := obstruction S size (by omega)
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt small] at atS
  omega

/-- The global parameter count has the same surplus on all three axes. -/
theorem axis_budget {a b c r : ℕ} (order : 2≤a+b) (rank : r≤a*b) :
    r*(a+b+c-2)+c*(a*b-r)=a*b*c+r*(a+b-2) := by
  rw [show a+b+c-2=(a+b-2)+c by omega]
  have price := congrArg (c*·) (Nat.sub_add_cancel rank)
  nlinarith only [price]

/-- The global residual has strictly positive surplus and the rank is
coprime to the product of the three dimensions. -/
theorem isolated {a b c r : ℕ} (ha : 4≤a) (ab : a≤b) (bc : b≤c) (rp : 1<r)
    (small : r<a*b) (room : a*b*c≤r*(a+b+c-2))
    (blocked : ¬((∃ n m : ℕ, 2 ≤ n ∧ n+2 ≤ c ∧ 0 < m ∧ m < r ∧ n*(a*b-r) ≤ m*(a+b-2) ∧
    (c-n)*(a*b-r) ≤ (r-m)*(a+b-2)) ∨ (∃ n m : ℕ, 2 ≤ n ∧ n+2 ≤ b ∧ 0 < m ∧ m < r ∧ n*(a*c-r) ≤ m*(a+c-2) ∧
    (b-n)*(a*c-r) ≤ (r-m)*(a+c-2)) ∨ (∃ n m : ℕ, 2 ≤ n ∧ n+2 ≤ a ∧ 0 < m ∧ m < r ∧ n*(b*c-r) ≤ m*(b+c-2) ∧
    (a-n)*(b*c-r) ≤ (r-m)*(b+c-2)))) :
    let S:=a+b-2
    let D:=a*b-r
    let L:=r*(a+b+c-2)-a*b*c
    r.Coprime (a*b*c) ∧ c≤a+b-1 ∧ 0<L ∧ L<S ∧
      (∀ n : ℕ, 2≤n → n+2≤c → L<(n*D+L)%S) ∧
      (∀ n : ℕ, 2≤n → n+2≤b → L<(n*(a*c-r)+L)%(a+c-2)) ∧
      (∀ n : ℕ, 2≤n → n+2≤a → L<(n*(b*c-r)+L)%(b+c-2)) := by
  intro S D L
  have ac := small.trans_le (Nat.mul_le_mul_left a bc)
  have bc' := ac.trans_le (Nat.mul_le_mul_right c ab)
  have x := axis_budget (by omega : 2≤a+b) small.le (c:=c)
  have y := axis_budget (by omega : 2≤a+c) ac.le (c:=b)
  have z := axis_budget (by omega : 2≤b+c) bc'.le (c:=a)
  rw [show a+c+b=a+b+c by omega,show a*c*b=a*b*c by ring] at y
  rw [show b+c+a=a+b+c by omega,show b*c*a=a*b*c by ring] at z
  have cx : c*(a*b-r) ≤ r*(a+b-2) := by omega
  have cy : b*(a*c-r) ≤ r*(a+c-2) := by omega
  have cz : a*(b*c-r) ≤ r*(b+c-2) := by omega
  have cx' : ¬(∃ n m : ℕ, 2 ≤ n ∧ n+2 ≤ c ∧ 0 < m ∧ m < r ∧ n*(a*b-r) ≤ m*(a+b-2) ∧
    (c-n)*(a*b-r) ≤ (r-m)*(a+b-2)) := fun w => blocked (Or.inl w)
  have cy' : ¬(∃ n m : ℕ, 2 ≤ n ∧ n+2 ≤ b ∧ 0 < m ∧ m < r ∧ n*(a*c-r) ≤ m*(a+c-2) ∧
    (b-n)*(a*c-r) ≤ (r-m)*(a+c-2)) := fun w => blocked (Or.inr (Or.inl w))
  have cz' : ¬(∃ n m : ℕ, 2 ≤ n ∧ n+2 ≤ a ∧ 0 < m ∧ m < r ∧ n*(b*c-r) ≤ m*(b+c-2) ∧
    (a-n)*(b*c-r) ≤ (r-m)*(b+c-2)) := fun w => blocked (Or.inr (Or.inr w))
  have cp : r.Coprime (a*b*c) :=
    ((primitive ha (by omega) cz cz').mul_right
      (primitive (by omega) (by omega) cy cy')).mul_right (primitive (by omega) (by omega) cx cx')
  have positive : 0<L := by
    by_contra! zero
    have div : r∣a*b*c := ⟨a+b+c-2,by dsimp only [L] at zero;omega⟩
    have := cp.eq_one_of_dvd div
    omega
  have nx := narrow (by omega) (by omega) (by omega) cx cx'
  have ny := narrow (by omega) (by omega) (by omega) cy cy'
  have nz := narrow (by omega) ha (by omega) cz cz'
  dsimp only at nx ny nz
  rw [show r*(a+b-2)-c*(a*b-r)=L by dsimp only [L];omega] at nx
  rw [show r*(a+c-2)-b*(a*c-r)=L by dsimp only [L];omega] at ny
  rw [show r*(b+c-2)-a*(b*c-r)=L by dsimp only [L];omega] at nz
  exact ⟨cp,by omega,positive,nx.2.1,nx.2.2,ny.2.2,nz.2.2⟩

theorem critical_bounds {a b c r : ℕ} (ha : 4≤a) (ab : a≤b) (bc : b≤c)
    (low : r<(a-1)*(b-1)) (count : a*b*c ⌈/⌉ (a+b+c-2)=r) :
    c≤r ∧ r<a*b ∧ a*b*c≤r*(a+b+c-2) := by
  have den : 0<a+b+c-2 := by omega
  have full := (ceilDiv_le_iff_le_mul den).mp count.le
  rw [Nat.mul_comm _ r] at full
  have bounds := Nat.mul_le_mul (Nat.sub_le a 1) (Nat.sub_le b 1)
  have sm := low.trans_le bounds
  have id : (a-1)*(b-1)+a+b=a*b+1 := by
    have ax := Nat.sub_add_cancel (by omega : 1≤a)
    have bx := Nat.sub_add_cancel (by omega : 1≤b)
    have prod := congrArg₂ (fun x y : ℕ => x*y) ax bx
    nlinarith only [ax,bx,prod]
  have dx : 0<a*b-r := by omega
  have d := axis_budget (a:=a) (b:=b) (c:=c) (r:=r) (by omega) sm.le
  have h4 := Nat.mul_le_mul_left r (show a+b-2≤a*b-r by omega)
  exact ⟨Nat.le_of_mul_le_mul_right (by omega : c*(a*b-r)≤r*(a*b-r)) dx,sm,full⟩

/-- Fixed factors and unrestricted variations in a three-factor tangent space,
encoded as a single finite matrix over the same field. -/
theorem tangent_iff_matrix {K A B C P : Type*} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [Fintype P] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (x : P → A → K) (y : P → B → K) (z : P → C → K)
    (M : Matrix ((A × B) × C) (P × (A ⊕ (B ⊕ C))) K)
    (entry : ∀ i j k t s, M ((i,j),k) (t,s) =
      s.elim (fun i' => if i'=i then y t j*z t k else 0)
        (Sum.elim (fun j' => if j'=j then x t i*z t k else 0)
          (fun k' => if k'=k then x t i*y t j else 0))) :
    (∀ T : A → B → C → K, ∃ u : P → A → K, ∃ v : P → B → K, ∃ w : P → C → K,
      ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) ↔
    Function.Surjective M.mulVec := by
  have action (q : P × (A ⊕ (B ⊕ C)) → K) (i : A) (j : B) (k : C) :
      M.mulVec q ((i,j),k) = ∑ t, (q (t,.inl i)*(y t j*z t k) +
        x t i*(q (t,.inr (.inl j))*z t k) + x t i*(y t j*q (t,.inr (.inr k)))) := by
    change (∑ s, M ((i,j),k) s*q s)=_
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [entry,ite_mul,Finset.sum_ite_eq']
    ring
  constructor
  · intro spanning T
    obtain ⟨u,v,w,hit⟩ := spanning (fun i j k => T ((i,j),k))
    let q : P × (A ⊕ (B ⊕ C)) → K := fun (t,s) => s.elim (u t) (Sum.elim (v t) (w t))
    refine ⟨q,?_⟩
    funext ⟨⟨i,j⟩,k⟩
    exact (action q i j k).trans (hit i j k).symm
  · intro onto T
    obtain ⟨q,hit⟩ := onto (fun row => T row.1.1 row.1.2 row.2)
    refine ⟨fun t i => q (t,.inl i),fun t j => q (t,.inr (.inl j)),fun t k => q (t,.inr (.inr k)),?_⟩
    intro i j k
    exact (congrFun hit ((i,j),k)).symm.trans (action q i j k)

private theorem common_two {V I J K L : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (A : Matrix I J (MvPolynomial V ℂ)) (B : Matrix K L (MvPolynomial V ℂ))
    (ha : ∃ p : V → ℂ, Function.Surjective (A.map (eval p)).mulVec)
    (hb : ∃ p : V → ℂ, Function.Surjective (B.map (eval p)).mulVec) :
    ∃ p : V → ℂ, Function.Surjective (A.map (eval p)).mulVec ∧
      Function.Surjective (B.map (eval p)).mulVec := by
  let U : Bool → Type | false => I | true => K
  let W : Bool → Type | false => J | true => L
  let fu (g : Bool) : Fintype (U g) := by cases g <;> dsimp only [U] <;> infer_instance
  let fw (g : Bool) : Fintype (W g) := by cases g <;> dsimp only [W] <;> infer_instance
  let M : ∀ g, Matrix (U g) (W g) (MvPolynomial V ℂ) | false => A | true => B
  have each (g : Bool) : ∃ p : V → ℂ,
      Function.Surjective ((M g).map (eval p)).mulVec := by
    cases g
    · exact ha
    · exact hb
  obtain ⟨p,hp⟩ := CriticalHigher.Blocks.common_surjective M each
  exact ⟨p,hp false,hp true⟩

/-- A basis of the relation space gives all the required independent rows. -/
private theorem convert_weights {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (hz : Function.Surjective (fun (v : Fin r → ℂ) (k : Fin c) => ∑ t, v t*z t k))
    (kill : ∀ F : Fin r → Fin a × Fin b → ℂ,
      (∀ t s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*F t ij = 0) →
      (∀ t i, ∑ j, y t j*F t (i,j) = 0) →
      (∀ t j, ∑ i, x t i*F t (i,j) = 0) →
      (∀ v : Fin r → ℂ, (∀ k, ∑ t, v t*z t k = 0) → ∑ t, v t • F t = 0) →
      F = 0) : (∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
    ∃ A : Matrix (Fin (r-c)) (Fin r) ℂ, Function.Surjective A.mulVec ∧
      ∀ F : Fin r → Fin a × Fin b → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j, y t j*F t (i,j)=0) →
        (∀ t j, ∑ i, x t i*F t (i,j)=0) →
        (∀ g, ∑ t, A g t • F t=0) → F=0) := by
  classical
  let Z := Fintype.linearCombination ℂ z
  have full : Function.Surjective Z := by
    intro w
    obtain ⟨v,hv⟩ := hz w
    exact ⟨v,by funext k;simpa [Z,Fintype.linearCombination_apply,Finset.sum_apply] using congrFun hv k⟩
  let N := LinearMap.ker Z
  have dim : Module.finrank ℂ N = r-c := by
    have h := Z.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr full,finrank_top] at h
    simp only [Module.finrank_fin_fun] at h
    change c+Module.finrank ℂ N=r at h
    omega
  let basis:=Module.finBasisOfFinrankEq ℂ N dim
  let A : Matrix (Fin (r-c)) (Fin r) ℂ := fun g => (basis g).val
  have lin : LinearIndependent ℂ A.row := basis.linearIndependent.map' N.subtype N.ker_subtype
  have onto : Function.Surjective A.mulVec := by
    change Function.Surjective A.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    change A.rank = _
    rw [lin.rank_matrix, Module.finrank_fintype_fun_eq_card]
  refine ⟨x,y,A,onto,?_⟩
  intro F outer row col equations
  apply kill F outer row col
  intro v relation
  have member : v∈N := by
    apply LinearMap.mem_ker.mpr
    funext k
    simpa [Z,Fintype.linearCombination_apply,Finset.sum_apply] using relation k
  let f := (Fintype.linearCombination ℂ F).comp N.subtype
  have zero : f=0 := by
    apply basis.ext
    intro g
    simpa only [f,LinearMap.comp_apply,Submodule.subtype_apply,Fintype.linearCombination_apply,
      LinearMap.zero_apply,A] using equations g
  have finish := LinearMap.congr_fun zero (⟨v,member⟩ : N)
  simpa only [f,LinearMap.comp_apply,Submodule.subtype_apply,Fintype.linearCombination_apply,
    LinearMap.zero_apply] using finish

/-- A spanning tangent and independent third-coordinate rows can be specialized
simultaneously. This supplies the reverse direction of the normal criterion. -/
theorem weighted_of_spans {a b c r : ℕ} (cr : c≤r) (spans : (∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k)))) :
    (∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
    ∃ A : Matrix (Fin (r-c)) (Fin r) ℂ, Function.Surjective A.mulVec ∧
      ∀ F : Fin r → Fin a × Fin b → ℂ,
        (∀ t s, ∑ ij : Fin a × Fin b, (x s ij.1*y s ij.2)*F t ij=0) →
        (∀ t i, ∑ j, y t j*F t (i,j)=0) →
        (∀ t j, ∑ i, x t i*F t (i,j)=0) →
        (∀ g, ∑ t, A g t • F t=0) → F=0) := by
  let V := Fin r × (Fin a ⊕ Fin b ⊕ Fin c)
  let x (p : V → ℂ) (t : Fin r) (i : Fin a) := p (t,.inl i)
  let y (p : V → ℂ) (t : Fin r) (j : Fin b) := p (t,.inr (.inl j))
  let z (p : V → ℂ) (t : Fin r) (k : Fin c) := p (t,.inr (.inr k))
  let A : Matrix ((Fin a × Fin b) × Fin c) V (MvPolynomial V ℂ) :=
    fun ijk ts => ts.2.elim
      (fun i => if i=ijk.1.1 then X (ts.1,.inr (.inl ijk.1.2))*X (ts.1,.inr (.inr ijk.2)) else 0)
      (Sum.elim
        (fun j => if j=ijk.1.2 then X (ts.1,.inl ijk.1.1)*X (ts.1,.inr (.inr ijk.2)) else 0)
        (fun k => if k=ijk.2 then X (ts.1,.inl ijk.1.1)*X (ts.1,.inr (.inl ijk.1.2)) else 0))
  let B : Matrix (Fin c) (Fin r) (MvPolynomial V ℂ) := fun k t => X (t,.inr (.inr k))
  have entry (p : V → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) (t : Fin r)
      (s : Fin a ⊕ Fin b ⊕ Fin c) :
      (A.map (eval p)) ((i,j),k) (t,s) =
        s.elim (fun u => if u=i then y p t j*z p t k else 0)
          (Sum.elim (fun v => if v=j then x p t i*z p t k else 0)
            (fun w => if w=k then x p t i*y p t j else 0)) := by
    rw [Matrix.map_apply]
    rcases s with _ | (_ | _) <;> simp [A,x,y,z,apply_ite (eval p)]
  have linear (p : V → ℂ) : (B.map (eval p)).mulVec =
      (fun (v : Fin r → ℂ) (k : Fin c) => ∑ t, v t*z p t k) := by
    funext v k
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply]
    simp [B,z,mul_comm]
  have ha : ∃ p : V → ℂ, Function.Surjective (A.map (eval p)).mulVec := by
    obtain ⟨f,g,h,hspan⟩ := spans
    let p : V → ℂ := fun ts => ts.2.elim (f ts.1) (Sum.elim (g ts.1) (h ts.1))
    exact ⟨p,(tangent_iff_matrix (x p) (y p) (z p) _ (entry p)).mp hspan⟩
  have hb : ∃ p : V → ℂ, Function.Surjective (B.map (eval p)).mulVec := by
    let e : Fin c ↪ Fin r := Fin.castLEEmb cr
    let p : V → ℂ := fun ts => ts.2.elim 0 (Sum.elim 0 (fun k => if ts.1=e k then 1 else 0))
    refine ⟨p,?_⟩
    rw [linear]
    intro w
    obtain ⟨v,hv⟩ := e.injective.surjective_comp_right w
    refine ⟨v,?_⟩
    funext k
    simpa [z,p,mul_ite,Finset.sum_ite_eq'] using congrFun hv k
  obtain ⟨p,span,indep⟩ := common_two A B ha hb
  rw [linear] at indep
  have top := (FriedlandWeightedEndpoint.LastSliceRelation.span_iff_surjective (z p)).mpr indep
  exact convert_weights (x p) (y p) (z p) indep
    ((FriedlandWeightedEndpoint.LastSliceRelation.tangent_iff_normal_relations
      (x p) (y p) (z p) top _ (entry p)).mp span)

end FriedlandAxes

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2_H2_R2

/-- The first three square families in the range of the problem. -/
def H1 : Prop :=
  ∀ a b : ℕ, 4≤a → a≤6 → a≤b →
    let r:=a*b*b ⌈/⌉ (a+b+b-2)
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin b → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin b → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/-- The next four square families in the range of the problem. -/
def H2 : Prop :=
  ∀ a b : ℕ, 7≤a → a≤10 → a≤b →
    let r:=a*b*b ⌈/⌉ (a+b+b-2)
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin b → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin b → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/-- If some axis permits an interior cut, use any compatible pair of proper
local blocks, or an unrestricted tangent if specialized blocks fail. -/
def H3 : Prop :=
  ∀ a b r : ℕ, 4 ≤ a → a ≤ b → 0 < r → r < (a-1)*(b-1) →
    let S:=a+b-2
    let c:=min ((a-1)*(b-1)) (r*S/(a*b-r))
    let h:=(a-1)*(b-1)+1-r
    b ≤ c → a*b*c ⌈/⌉ (a+b+c-2)=r →
    let pencil (u v w : ℕ) := ∃ k m : ℕ, w = 2*k ∧ k*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    ¬(pencil a b c ∨ pencil b c a ∨ pencil a c b) →
    ¬(3 ≤ h ∧ h+2 ≤ S ∧ r ≤ (r-c)*(1+S/h)) →
    ¬(a≤10 ∧ b=c) →
    let odd (i j w : ℕ) := ∃ k m l : ℕ, w=2*k+1 ∧ k*m+l≤r ∧
      2≤ m ∧ m ≤ i ∧ m ≤ j ∧ m≤r ∧ 2*(i*j-r)≤ m*(i+j-2) ∧
      l ≤ i ∧ l ≤ j ∧ (i-l)*(j-l)+l≤r
    ¬(odd a b c ∨ odd b c a ∨ odd a c b) →
    let fits (i j w n m : ℕ) := 2≤n ∧ n+2≤w ∧ 0 < m ∧ m<r ∧ n*(i*j-r)≤ m*(i+j-2) ∧
      (w-n)*(i*j-r)≤(r-m)*(i+j-2)
    let cut (i j w : ℕ) := ∃ n m : ℕ, fits i j w n m
    (cut a b c ∨ cut a c b ∨ cut b c a) →
    let piece (a b n m : ℕ) :=
      ∃ x : Fin m → Fin a → ℂ, ∃ y : Fin m → Fin b → ℂ, ∃ z : Fin m → Fin n → ℂ,
      ∃ x' : Fin (r - m) → Fin a → ℂ, ∃ y' : Fin (r - m) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin n → ℂ, ∃ u : Fin m → Fin a → ℂ, ∃ v : Fin m → Fin b → ℂ,
        ∃ w : Fin m → Fin n → ℂ, ∃ w' : Fin (r - m) → Fin n → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))) +
          ∑ t, x' t i*(y' t j*w' t k)
    let ready (i j w : ℕ) :=
      ∃ n m : ℕ, fits i j w n m ∧ piece i j n m ∧ piece i j (w-n) (r-m)
    let usable := ready a b c ∨ ready a c b ∨ ready b c a
    usable ∨
      (∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
        ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
          ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
            T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k)))

/-- The no-cut branch lies in the narrow primitive range
with positive slack and all three strict residue tests. -/
def H4 : Prop :=
  ∀ a b r : ℕ, 4 ≤ a → a ≤ b → 0 < r → r < (a-1)*(b-1) →
    let S:=a+b-2
    let c:=min ((a-1)*(b-1)) (r*S/(a*b-r))
    let h:=(a-1)*(b-1)+1-r
    b ≤ c → a*b*c ⌈/⌉ (a+b+c-2)=r →
    let pencil (u v w : ℕ) := ∃ k m : ℕ, w = 2*k ∧ k*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    ¬(pencil a b c ∨ pencil b c a ∨ pencil a c b) →
    ¬(3 ≤ h ∧ h+2 ≤ S ∧ r ≤ (r-c)*(1+S/h)) →
    ¬(a≤10 ∧ b=c) →
    let odd (i j w : ℕ) := ∃ k m l : ℕ, w=2*k+1 ∧ k*m+l≤r ∧
      2≤ m ∧ m ≤ i ∧ m ≤ j ∧ m≤r ∧ 2*(i*j-r)≤ m*(i+j-2) ∧
      l ≤ i ∧ l ≤ j ∧ (i-l)*(j-l)+l≤r
    ¬(odd a b c ∨ odd b c a ∨ odd a c b) →
    (let S:=a+b-2
    let D:=a*b-r
    let L:=r*(a+b+c-2)-a*b*c
    r.Coprime (a*b*c) ∧ c≤a+b-1 ∧ 0<L ∧ L<S ∧
      (∀ n : ℕ, 2≤n → n+2≤c → L<(n*D+L)%S) ∧
      (∀ n : ℕ, 2≤n → n+2≤b → L<(n*(a*c-r)+L)%(a+c-2)) ∧
      (∀ n : ℕ, 2≤n → n+2≤a → L<(n*(b*c-r)+L)%(b+c-2))) →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2.H2 := by
  intro first second pieces rest a b r ha ab rp low S c h bc count pencil off ordinary
  obtain ⟨cr,small,room⟩ := FriedlandAxes.critical_bounds ha ab bc low count
  apply FriedlandAxes.weighted_of_spans cr
  by_cases square : a≤10 ∧ b=c
  · obtain ⟨smallA,equal⟩ := square
    have exactRank : a*b*b ⌈/⌉ (a+b+b-2) = r := by
      rw [← equal] at count
      exact count
    rw [←equal,←exactRank]
    by_cases early : a≤6
    · exact first a b ha early ab
    · exact second a b (by omega) smallA ab
  let odd (i j w : ℕ) := ∃ k m l : ℕ, w=2*k+1 ∧ k*m+l≤r ∧
    2≤ m ∧ m ≤ i ∧ m ≤ j ∧ m≤r ∧ 2*(i*j-r)≤ m*(i+j-2) ∧
    l ≤ i ∧ l ≤ j ∧ (i-l)*(j-l)+l≤r
  by_cases mixed : odd a b c ∨ odd b c a ∨ odd a c b
  · exact FriedlandAxes.tangent_of_odd_pencil_screen mixed
  let cut (i j w : ℕ) := ∃ n m : ℕ, 2≤n ∧ n+2≤w ∧ 0 < m ∧ m<r ∧ n*(i*j-r)≤ m*(i+j-2) ∧
    (w-n)*(i*j-r)≤(r-m)*(i+j-2)
  by_cases can : cut a b c ∨ cut a c b ∨ cut b c a
  · have both := pieces a b r ha ab rp low bc count off ordinary square mixed can
    rcases both with both|whole
    case inr => exact whole
    rcases both with ⟨n,m,⟨_,width,_,points,_,_⟩,one,two⟩ |
      ⟨n,m,⟨_,width,_,points,_,_⟩,one,two⟩ | ⟨n,m,⟨_,width,_,points,_,_⟩,one,two⟩
    · exact FriedlandAxes.assemble (Nat.le_trans (Nat.le_add_right n 2) width : n≤c) points.le one two
    · exact CriticalHigher.Blocks.tangent_swap_last
        (FriedlandAxes.assemble (Nat.le_trans (Nat.le_add_right n 2) width : n≤b) points.le one two)
    · exact CriticalHigher.Blocks.tangent_cycle
        (FriedlandAxes.assemble (Nat.le_trans (Nat.le_add_right n 2) width : n≤a) points.le one two)
  · exact rest a b r ha ab rp low bc count off ordinary square mixed
      (FriedlandAxes.isolated ha ab bc (by omega) small room can)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2_H2_R2
