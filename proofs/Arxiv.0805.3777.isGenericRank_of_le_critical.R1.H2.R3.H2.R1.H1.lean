import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R1
import Mathlib

/-!
Complete proof of the critical three-slice super-diagonal line (3, b, b + 1)
for all 4 ≤ b.

Even middle dimensions b = 2k (k ≥ 2) are discharged via k identical two-slice
blocks glued along the middle axis using three-column pair gadgets.
Odd middle dimensions b = 2k + 1 (k ≥ 2) are discharged via k two-slice blocks
together with one single-slice corner block.
-/

namespace ThreeSliceSuperDiag

open MvPolynomial

/-- Separate local spanning witnesses over a dependent slice family share a
common complex specialization of the first two factors and block slices. -/
private theorem common_dep_tangents {A B P G : Type*} {C : G → Type*}
    [Fintype A] [Fintype B] [Fintype P] [Fintype G] [DecidableEq G] [∀ g, Fintype (C g)]
    (label : P → Option G) :
    let D (g : G) (x : P → A → ℂ) (y : P → B → ℂ) (z : P → Sigma C → ℂ) :=
      ∀ T : A → B → C g → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C g → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if label t = some g then u t i * (y t j * z t ⟨g, k⟩) +
          x t i * (v t j * z t ⟨g, k⟩) else 0) + x t i * (y t j * w t k))
    (∀ g, ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ z : P → C g → ℂ,
      ∀ T : A → B → C g → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C g → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if label t = some g then u t i * (y t j * z t k) +
          x t i * (v t j * z t k) else 0) + x t i * (y t j * w t k))) →
    ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ z : P → Sigma C → ℂ, ∀ g, D g x y z := by
  classical
  intro D each
  let V := (P × (A ⊕ B)) ⊕ (P × Sigma C)
  let Col (g : G) := P × (A ⊕ (B ⊕ C g))
  let M (g : G) : Matrix ((A × B) × C g) (Col g) (MvPolynomial V ℂ) := fun row col =>
    col.2.elim
      (fun i => if label col.1 = some g ∧ i = row.1.1 then
        X (.inl (col.1, .inr row.1.2)) * X (.inr (col.1, ⟨g, row.2⟩)) else 0)
      (Sum.elim
        (fun j => if label col.1 = some g ∧ j = row.1.2 then
          X (.inl (col.1, .inl row.1.1)) * X (.inr (col.1, ⟨g, row.2⟩)) else 0)
        (fun k => if k = row.2 then
          X (.inl (col.1, .inl row.1.1)) * X (.inl (col.1, .inr row.1.2)) else 0))
  have action (g : G) (p : V → ℂ) (q : Col g → ℂ) (i : A) (j : B) (k : C g) :
      ((M g).map (eval p)).mulVec q ((i, j), k) = ∑ t,
        ((if label t = some g then
            q (t, .inl i) * (p (.inl (t, .inr j)) * p (.inr (t, ⟨g, k⟩))) +
            p (.inl (t, .inl i)) * (q (t, .inr (.inl j)) * p (.inr (t, ⟨g, k⟩)))
          else 0) +
          p (.inl (t, .inl i)) * (p (.inl (t, .inr j)) * q (t, .inr (.inr k)))) := by
    change (∑ s : Col g, eval p (M g ((i, j), k) s) * q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    by_cases hit : label t = some g <;>
      simp [M, hit, apply_ite, ite_mul, Finset.sum_ite_eq'] <;> ring
  have localFull (g : G) : ∃ p : V → ℂ, Function.Surjective ((M g).map (eval p)).mulVec := by
    obtain ⟨x, y, z, h⟩ := each g
    let p : V → ℂ := fun s => match s with
      | .inl (t, .inl i) => x t i
      | .inl (t, .inr j) => y t j
      | .inr (t, ⟨g', k⟩) => if hg : g' = g then z t (hg ▸ k) else 0
    refine ⟨p, ?_⟩
    intro T
    obtain ⟨u, v, w, cover⟩ := h fun i j k => T ((i, j), k)
    let q : Col g → ℂ := fun (t, s) => s.elim (u t) (Sum.elim (v t) (w t))
    refine ⟨q, ?_⟩
    funext ⟨⟨i, j⟩, k⟩
    rw [action g p q i j k]
    simpa [p, q] using (cover i j k).symm
  obtain ⟨p, good⟩ := EvenAxisPencilEngine.common_surjective M localFull
  refine ⟨fun t i => p (.inl (t, .inl i)), fun t j => p (.inl (t, .inr j)),
    fun t s => p (.inr (t, s)), ?_⟩
  intro g T
  obtain ⟨q, hq⟩ := good g fun s => T s.1.1 s.1.2 s.2
  exact ⟨fun t i => q (t, .inl i), fun t j => q (t, .inr (.inl j)),
    fun t k => q (t, .inr (.inr k)),
    fun i j k => (congrFun hq ((i, j), k)).symm.trans (action g p q i j k)⟩

/-- Glues dependent-width local slice witnesses into a full spanning tangent
over the dependent sum of slice coordinates. -/
private theorem spans_of_dep_blocks {A B P G : Type*} {C : G → Type*}
    [Fintype A] [Fintype B] [Fintype P] [Fintype G] [DecidableEq G] [∀ g, Fintype (C g)]
    (label : P → Option G)
    (one : ∀ g, ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ z : P → C g → ℂ,
      ∀ T : A → B → C g → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C g → ℂ, ∀ i j k,
        T i j k = ∑ t, ((if label t = some g then u t i * (y t j * z t k) +
          x t i * (v t j * z t k) else 0) + x t i * (y t j * w t k))) :
    ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∃ Z : P → Sigma C → ℂ,
      ∀ T : A → B → Sigma C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → Sigma C → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * Z t k) +
          x t i * (v t j * Z t k) + x t i * (y t j * w t k)) := by
  classical
  obtain ⟨x, y, z, good⟩ := common_dep_tangents label one
  let Z (t : P) (p : Sigma C) : ℂ := if label t = some p.1 then z t p else 0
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
  cases h : label t with
  | none => simp [Z, h]
  | some g' =>
    by_cases hgg : g' = g
    · subst hgg; simp [Z, h]
    · simp [Z, h, hgg]

/-- Swaps the second and third tensor axes in a spanning tangent witness. -/
private theorem tangent_swap_last {A B C P : Type*} [Fintype P]
    (one : ∃ X : P → A → ℂ, ∃ Y : P → B → ℂ, ∃ Z : P → C → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ,
      ∃ w : P → C → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) +
          X t i * (Y t j * w t k))) :
    ∃ X : P → A → ℂ, ∃ Y : P → C → ℂ, ∃ Z : P → B → ℂ,
      ∀ T : A → C → B → ℂ, ∃ u : P → A → ℂ, ∃ v : P → C → ℂ,
      ∃ w : P → B → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i * (Y t j * Z t k) + X t i * (v t j * Z t k) +
          X t i * (Y t j * w t k)) := by
  obtain ⟨x, y, z, cover⟩ := one
  refine ⟨x, z, y, ?_⟩
  intro T
  obtain ⟨u, v, w, rep⟩ := cover (fun i j k => T i k j)
  refine ⟨u, w, v, ?_⟩
  intro i k j
  rw [rep i j k]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Any injection from Fin m into a finite type of cardinality r extends to an
equivalence with Fin m plus Fin (r - m). -/
private theorem split_of_injective {P : Type*} [Fintype P] {m r : ℕ}
    (hcard : Fintype.card P = r) (f : Fin m → P) (hf : Function.Injective f) :
    ∃ e : (Fin m ⊕ Fin (r - m)) ≃ P, ∀ s : Fin m, e (.inl s) = f s := by
  classical
  let front := Equiv.ofInjective f hf
  have frontSize : Fintype.card {p : P // p ∈ Set.range f} = m := by
    rw [← Fintype.card_congr front, Fintype.card_fin]
  let rest : {p : P // p ∉ Set.range f} ≃ Fin (r - m) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, frontSize, hcard])
  exact ⟨(Equiv.sumCongr front rest.symm).trans (Equiv.sumCompl (fun p => p ∈ Set.range f)),
    fun _ => rfl⟩

/-- Glues k identical two-slice blocks onto an even middle axis of size 2k. -/
private theorem many_two_slice_second (a c k m r : ℕ) (slots : k * m ≤ r)
    (one : ∃ x : Fin m → Fin a → ℂ, ∃ y : Fin m → Fin c → ℂ, ∃ z : Fin m → Fin 2 → ℂ,
      ∃ x' : Fin (r - m) → Fin a → ℂ, ∃ y' : Fin (r - m) → Fin c → ℂ,
      ∀ T : Fin a → Fin c → Fin 2 → ℂ, ∃ u : Fin m → Fin a → ℂ, ∃ v : Fin m → Fin c → ℂ,
      ∃ w : Fin m → Fin 2 → ℂ, ∃ w' : Fin (r - m) → Fin 2 → ℂ, ∀ i j l,
        T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
          x t i * (y t j * w t l))) + ∑ t, x' t i * (y' t j * w' t l)) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin (2 * k) → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin (2 * k) → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin (2 * k) → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j l,
        T i j l = ∑ t, (u t i * (Y t j * Z t l) + X t i * (v t j * Z t l) +
          X t i * (Y t j * w t l)) := by
  classical
  let P := (Fin k × Fin m) ⊕ Fin (r - k * m)
  let C : Fin k → Type := fun _ => Fin 2
  let label : P → Option (Fin k) := Sum.elim (fun p => some p.1) (fun _ => none)
  have hcardP : Fintype.card P = r := by
    simp only [P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have each (g : Fin k) :
      ∃ X : P → Fin a → ℂ, ∃ Y : P → Fin c → ℂ, ∃ Z : P → C g → ℂ,
        ∀ T : Fin a → Fin c → C g → ℂ, ∃ u : P → Fin a → ℂ, ∃ v : P → Fin c → ℂ,
        ∃ w : P → C g → ℂ, ∀ i j l,
          T i j l = ∑ t, ((if label t = some g then u t i * (Y t j * Z t l) +
            X t i * (v t j * Z t l) else 0) + X t i * (Y t j * w t l)) := by
    obtain ⟨e, he⟩ := split_of_injective hcardP (fun s : Fin m => (Sum.inl (g, s) : P))
      (fun _ _ h => congrArg Prod.snd (Sum.inl.inj h))
    exact EvenAxisPencilEngine.restricted_tangent_of_split
      (fun t => label t = some g) e (fun s => by rw [he s]; rfl) one
  obtain ⟨x, y, z, span⟩ := spans_of_dep_blocks label each
  let points : P ≃ Fin r := Fintype.equivFinOfCardEq hcardP
  have hcardC : Fintype.card (Sigma C) = 2 * k := by simp [C, Nat.mul_comm]
  let coords : Sigma C ≃ Fin (2 * k) := Fintype.equivFinOfCardEq hcardC
  apply tangent_swap_last
  refine ⟨fun t => x (points.symm t), fun t => y (points.symm t),
    fun t l => z (points.symm t) (coords.symm l), ?_⟩
  intro T
  obtain ⟨u, v, w, hcover⟩ := span fun i j l => T i j (coords l)
  refine ⟨fun t => u (points.symm t), fun t => v (points.symm t),
    fun t l => w (points.symm t) (coords.symm l), ?_⟩
  intro i j l
  have atRow := hcover i j (coords.symm l)
  simp only [Equiv.apply_symm_apply] at atRow
  rw [atRow, ← points.sum_comp]
  simp only [Equiv.symm_apply_apply]

/-- Glues k two-slice blocks and one single-slice block onto an odd middle axis
of size 2k + 1. -/
private theorem mixed_two_one_second (a c k m m₁ r : ℕ) (slots : k * m + m₁ ≤ r)
    (two : ∃ x : Fin m → Fin a → ℂ, ∃ y : Fin m → Fin c → ℂ, ∃ z : Fin m → Fin 2 → ℂ,
      ∃ x' : Fin (r - m) → Fin a → ℂ, ∃ y' : Fin (r - m) → Fin c → ℂ,
      ∀ T : Fin a → Fin c → Fin 2 → ℂ, ∃ u : Fin m → Fin a → ℂ, ∃ v : Fin m → Fin c → ℂ,
      ∃ w : Fin m → Fin 2 → ℂ, ∃ w' : Fin (r - m) → Fin 2 → ℂ, ∀ i j l,
        T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
          x t i * (y t j * w t l))) + ∑ t, x' t i * (y' t j * w' t l))
    (one : ∃ x : Fin m₁ → Fin a → ℂ, ∃ y : Fin m₁ → Fin c → ℂ, ∃ z : Fin m₁ → Fin 1 → ℂ,
      ∃ x' : Fin (r - m₁) → Fin a → ℂ, ∃ y' : Fin (r - m₁) → Fin c → ℂ,
      ∀ T : Fin a → Fin c → Fin 1 → ℂ, ∃ u : Fin m₁ → Fin a → ℂ, ∃ v : Fin m₁ → Fin c → ℂ,
      ∃ w : Fin m₁ → Fin 1 → ℂ, ∃ w' : Fin (r - m₁) → Fin 1 → ℂ, ∀ i j l,
        T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
          x t i * (y t j * w t l))) + ∑ t, x' t i * (y' t j * w' t l)) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin (2 * k + 1) → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin (2 * k + 1) → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin (2 * k + 1) → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j l,
        T i j l = ∑ t, (u t i * (Y t j * Z t l) + X t i * (v t j * Z t l) +
          X t i * (Y t j * w t l)) := by
  classical
  let P := (Fin k × Fin m) ⊕ (Fin m₁ ⊕ Fin (r - (k * m + m₁)))
  let G := Fin k ⊕ Unit
  let C : G → Type := Sum.elim (fun _ => Fin 2) (fun _ => Fin 1)
  let _ : ∀ g : G, Fintype (C g) := fun g => by
    rcases g with _ | _ <;> dsimp [C] <;> infer_instance
  let label : P → Option G := fun p => match p with
    | .inl (g, _) => some (.inl g)
    | .inr (.inl _) => some (.inr ())
    | .inr (.inr _) => none
  have hcardP : Fintype.card P = r := by
    simp only [P, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have each (g : G) :
      ∃ X : P → Fin a → ℂ, ∃ Y : P → Fin c → ℂ, ∃ Z : P → C g → ℂ,
        ∀ T : Fin a → Fin c → C g → ℂ, ∃ u : P → Fin a → ℂ, ∃ v : P → Fin c → ℂ,
        ∃ w : P → C g → ℂ, ∀ i j l,
          T i j l = ∑ t, ((if label t = some g then u t i * (Y t j * Z t l) +
            X t i * (v t j * Z t l) else 0) + X t i * (Y t j * w t l)) := by
    rcases g with g₀ | ⟨⟩
    · obtain ⟨e, he⟩ := split_of_injective hcardP (fun s : Fin m => (Sum.inl (g₀, s) : P))
        (fun _ _ h => congrArg Prod.snd (Sum.inl.inj h))
      exact EvenAxisPencilEngine.restricted_tangent_of_split
        (fun t => label t = some (.inl g₀)) e (fun s => by rw [he s]) two
    · obtain ⟨e, he⟩ := split_of_injective hcardP (fun s : Fin m₁ => (Sum.inr (.inl s) : P))
        (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
      exact EvenAxisPencilEngine.restricted_tangent_of_split
        (fun t => label t = some (.inr ())) e (fun s => by rw [he s]) one
  obtain ⟨x, y, z, span⟩ := spans_of_dep_blocks label each
  let points : P ≃ Fin r := Fintype.equivFinOfCardEq hcardP
  have hcardC : Fintype.card (Sigma C) = 2 * k + 1 := by
    rw [Fintype.card_sigma]
    dsimp only [G]
    rw [Fintype.sum_sum_type]
    simp [C, Nat.mul_comm]
  let coords : Sigma C ≃ Fin (2 * k + 1) := Fintype.equivFinOfCardEq hcardC
  apply tangent_swap_last
  refine ⟨fun t => x (points.symm t), fun t => y (points.symm t),
    fun t l => z (points.symm t) (coords.symm l), ?_⟩
  intro T
  obtain ⟨u, v, w, hcover⟩ := span fun i j l => T i j (coords l)
  refine ⟨fun t => u (points.symm t), fun t => v (points.symm t),
    fun t l => w (points.symm t) (coords.symm l), ?_⟩
  intro i j l
  have atRow := hcover i j (coords.symm l)
  simp only [Equiv.apply_symm_apply] at atRow
  rw [atRow, ← points.sum_comp]
  simp only [Equiv.symm_apply_apply]

/-- Three exterior rank-one equations kill a pair of two-slice columns once
each row satisfies its marked pencil relation. -/
private theorem three_pair_kill (H : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (hrow : ∀ i : Fin 3, ∀ c : Fin 2, H i c 0 + (i.val : ℂ) * H i c 1 = 0)
    (h0 : ∀ m : Fin 2, H 1 0 m + H 2 0 m = 0)
    (h1 : ∀ m : Fin 2, H 0 1 m + H 2 1 m = 0)
    (h2 : ∀ m : Fin 2, H 0 0 m + H 0 1 m + H 1 0 m + H 1 1 m = 0) :
    ∀ i c l, H i c l = 0 := by
  have hx00 : H 0 0 0 = 0 := by simpa using hrow 0 0
  have hx10 : H 1 0 0 + H 1 0 1 = 0 := by simpa using hrow 1 0
  have hx20 : H 2 0 0 + 2 * H 2 0 1 = 0 := by simpa using hrow 2 0
  have hx01 : H 0 1 0 = 0 := by simpa using hrow 0 1
  have hx11 : H 1 1 0 + H 1 1 1 = 0 := by simpa using hrow 1 1
  have hx21 : H 2 1 0 + 2 * H 2 1 1 = 0 := by simpa using hrow 2 1
  have k10_1 : H 1 0 1 = 0 := by linear_combination -(hx10 + hx20 - h0 0 - 2 * h0 1)
  have k20_1 : H 2 0 1 = 0 := by linear_combination h0 1 - k10_1
  have k10_0 : H 1 0 0 = 0 := by linear_combination hx10 - k10_1
  have k20_0 : H 2 0 0 = 0 := by linear_combination hx20 - 2 * k20_1
  have k01_1 : H 0 1 1 = 0 := by
    have htwo : 2 * H 0 1 1 = 0 := by linear_combination -(hx01 + hx21 - h1 0 - 2 * h1 1)
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  have k21_1 : H 2 1 1 = 0 := by linear_combination h1 1 - k01_1
  have k21_0 : H 2 1 0 = 0 := by linear_combination hx21 - 2 * k21_1
  have k11_0 : H 1 1 0 = 0 := by linear_combination h2 0 - hx00 - hx01 - k10_0
  have k11_1 : H 1 1 1 = 0 := by linear_combination hx11 - k11_0
  have k00_1 : H 0 0 1 = 0 := by linear_combination h2 1 - k01_1 - k10_1 - k11_1
  intro i c l
  fin_cases i <;> fin_cases c <;> fin_cases l <;> assumption

/-- Local two-slice augmented spanning witness for 3 rows and 3 + 2p columns
using 3 marked points and at least 3p exterior points via column-pair gadgets. -/
private theorem local_three_even_cols (p q : ℕ) (hq : 3 * p ≤ q) :
    ∃ x : Fin 3 → Fin 3 → ℂ, ∃ y : Fin 3 → Fin (3 + 2 * p) → ℂ, ∃ z : Fin 3 → Fin 2 → ℂ,
    ∃ x' : Fin q → Fin 3 → ℂ, ∃ y' : Fin q → Fin (3 + 2 * p) → ℂ,
    ∀ T : Fin 3 → Fin (3 + 2 * p) → Fin 2 → ℂ,
      ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v : Fin 3 → Fin (3 + 2 * p) → ℂ,
      ∃ w : Fin 3 → Fin 2 → ℂ, ∃ w' : Fin q → Fin 2 → ℂ, ∀ i j l,
        T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
          x t i * (y t j * w t l))) + ∑ t, x' t i * (y' t j * w' t l) := by
  classical
  let G := Fin p
  let B := Fin 3 ⊕ (G × Fin 2)
  let eb : B ≃ Fin (3 + 2 * p) := Fintype.equivOfCardEq (by simp [B, G]; omega)
  let eq : ((G × Fin 3) ⊕ Fin (q - 3 * p)) ≃ Fin q :=
    Fintype.equivOfCardEq (by simp [G]; omega)
  let x (t : Fin 3) (i : Fin 3) : ℂ := if i = t then 1 else 0
  let y (t : Fin 3) (j : B) : ℂ := if j = Sum.inl t then 1 else 0
  let z (t : Fin 3) : Fin 2 → ℂ := ![1, (t.val : ℂ)]
  let X (r : G × Fin 3) (i : Fin 3) : ℂ :=
    match r.2 with
    | 0 => (if i = 1 then 1 else 0) + (if i = 2 then 1 else 0)
    | 1 => (if i = 0 then 1 else 0) + (if i = 2 then 1 else 0)
    | 2 => (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0)
  let Y (r : G × Fin 3) (j : B) : ℂ :=
    match r.2 with
    | 0 => if j = Sum.inr (r.1, 0) then 1 else 0
    | 1 => if j = Sum.inr (r.1, 1) then 1 else 0
    | 2 => (if j = Sum.inr (r.1, 0) then 1 else 0) + (if j = Sum.inr (r.1, 1) then 1 else 0)
  have blockSpan :
      ∀ T : Fin 3 → B → Fin 2 → ℂ,
        ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v : Fin 3 → B → ℂ,
        ∃ w : Fin 3 → Fin 2 → ℂ, ∃ w' : (G × Fin 3) → Fin 2 → ℂ, ∀ i j l,
          T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
            x t i * (y t j * w t l))) + ∑ t, X t i * (Y t j * w' t l) := by
    refine EvenAxisPencilEngine.augmented_span_of_annihilator x y z X Y ?_
    intro H yvar xvar zvar exterior
    have eq_yvar (s i : Fin 3) : H i (.inl s) 0 + (s.val : ℂ) * H i (.inl s) 1 = 0 := by
      have hraw := yvar s i
      rw [Finset.sum_eq_single (.inl s)] at hraw
      · simpa [y, z, Fin.sum_univ_two] using hraw
      · intro j _ hj; simp [y, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have eq_xvar (t : Fin 3) (j : B) : H t j 0 + (t.val : ℂ) * H t j 1 = 0 := by
      have hraw := xvar t j
      rw [Finset.sum_eq_single t] at hraw
      · simpa [x, z, Fin.sum_univ_two] using hraw
      · intro i _ hi; simp [x, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have eq_zvar (t : Fin 3) (l : Fin 2) : H t (.inl t) l = 0 := by
      have hraw := zvar t l
      rw [Finset.sum_eq_single t, Finset.sum_eq_single (.inl t)] at hraw
      · simpa [x, y] using hraw
      · intro j _ hj; simp [y, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi; simp [x, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have kill_inl (i s : Fin 3) (l : Fin 2) : H i (.inl s) l = 0 := by
      by_cases his : i = s
      · subst his; exact eq_zvar i l
      · have hne : (s.val : ℂ) - (i.val : ℂ) ≠ 0 := fun hzero =>
          his (Fin.ext (Nat.cast_injective (sub_eq_zero.mp hzero).symm))
        have h1 : H i (.inl s) 1 = 0 := by
          have hlin : ((s.val : ℂ) - (i.val : ℂ)) * H i (.inl s) 1 = 0 := by
            linear_combination eq_yvar s i - eq_xvar i (.inl s)
          exact (mul_eq_zero.mp hlin).resolve_left hne
        have h0 : H i (.inl s) 0 = 0 := by
          linear_combination eq_yvar s i - (s.val : ℂ) * h1
        fin_cases l <;> assumption
    have kill_inr (g : G) (i : Fin 3) (c : Fin 2) (l : Fin 2) : H i (.inr (g, c)) l = 0 := by
      apply three_pair_kill (fun a b m => H a (.inr (g, b)) m)
      · intro a b; exact eq_xvar a (.inr (g, b))
      · intro m
        have hraw := exterior (g, 0) m
        have hsum : (∑ a : Fin 3, ∑ j : B, X (g, 0) a * Y (g, 0) j * H a j m) =
            H 1 (.inr (g, 0)) m + H 2 (.inr (g, 0)) m := by
          calc (∑ a : Fin 3, ∑ j : B, X (g, 0) a * Y (g, 0) j * H a j m)
              = ∑ a : Fin 3, X (g, 0) a * H a (.inr (g, 0)) m := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_eq_single (.inr (g, 0))]
                  · simp [Y]
                  · intro j _ hj; simp [Y, hj]
                  · intro h; exact absurd (Finset.mem_univ _) h
            _ = H 1 (.inr (g, 0)) m + H 2 (.inr (g, 0)) m := by
                  simp [X, Fin.sum_univ_three]
        exact hsum.symm.trans hraw
      · intro m
        have hraw := exterior (g, 1) m
        have hsum : (∑ a : Fin 3, ∑ j : B, X (g, 1) a * Y (g, 1) j * H a j m) =
            H 0 (.inr (g, 1)) m + H 2 (.inr (g, 1)) m := by
          calc (∑ a : Fin 3, ∑ j : B, X (g, 1) a * Y (g, 1) j * H a j m)
              = ∑ a : Fin 3, X (g, 1) a * H a (.inr (g, 1)) m := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_eq_single (.inr (g, 1))]
                  · simp [Y]
                  · intro j _ hj; simp [Y, hj]
                  · intro h; exact absurd (Finset.mem_univ _) h
            _ = H 0 (.inr (g, 1)) m + H 2 (.inr (g, 1)) m := by
                  simp [X, Fin.sum_univ_three]
        exact hsum.symm.trans hraw
      · intro m
        have hraw := exterior (g, 2) m
        have hsum : (∑ a : Fin 3, ∑ j : B, X (g, 2) a * Y (g, 2) j * H a j m) =
            H 0 (.inr (g, 0)) m + H 0 (.inr (g, 1)) m +
            H 1 (.inr (g, 0)) m + H 1 (.inr (g, 1)) m := by
          calc (∑ a : Fin 3, ∑ j : B, X (g, 2) a * Y (g, 2) j * H a j m)
              = ∑ a : Fin 3, (X (g, 2) a * H a (.inr (g, 0)) m +
                  X (g, 2) a * H a (.inr (g, 1)) m) := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  simp only [Y, mul_add, add_mul, Finset.sum_add_distrib]
                  congr 1
                  · rw [Finset.sum_eq_single (.inr (g, 0))]
                    · simp
                    · intro j _ hj; simp [hj]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · rw [Finset.sum_eq_single (.inr (g, 1))]
                    · simp
                    · intro j _ hj; simp [hj]
                    · intro h; exact absurd (Finset.mem_univ _) h
            _ = H 0 (.inr (g, 0)) m + H 0 (.inr (g, 1)) m +
                H 1 (.inr (g, 0)) m + H 1 (.inr (g, 1)) m := by
                  simp [X, Fin.sum_univ_three]; ring
        exact hsum.symm.trans hraw
    funext i j l
    rcases j with s | ⟨g, c⟩
    · exact kill_inl i s l
    · exact kill_inr g i c l
  refine ⟨x, fun t j => y t (eb.symm j), z,
    fun t i => (eq.symm t).elim X (fun _ _ => 0) i,
    fun t j => (eq.symm t).elim Y (fun _ _ => 0) (eb.symm j), ?_⟩
  intro T
  obtain ⟨u, v, w, w', hit⟩ := blockSpan (fun i j l => T i (eb j) l)
  refine ⟨u, fun t j => v t (eb.symm j), w,
    fun t l => (eq.symm t).elim w' (fun _ _ => 0) l, ?_⟩
  intro i j l
  have hrow := hit i (eb.symm j) l
  simp only [Equiv.apply_symm_apply] at hrow
  rw [hrow]
  congr 1
  rw [← eq.sum_comp, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, mul_zero,
    Finset.sum_const_zero, add_zero]

/-- Explicit local single-slice witness spanning a 3 by c slice with m1 marked
points on the leading diagonal and exterior points covering the remaining corner. -/
private theorem local_one_slice_corner (m₁ c r : ℕ) (hm : m₁ ≤ 3) (hc : m₁ ≤ c) (hr : m₁ ≤ r)
    (hcorner : (3 - m₁) * (c - m₁) ≤ r - m₁) :
    ∃ x : Fin m₁ → Fin 3 → ℂ, ∃ y : Fin m₁ → Fin c → ℂ, ∃ z : Fin m₁ → Fin 1 → ℂ,
    ∃ x' : Fin (r - m₁) → Fin 3 → ℂ, ∃ y' : Fin (r - m₁) → Fin c → ℂ,
    ∀ T : Fin 3 → Fin c → Fin 1 → ℂ,
      ∃ u : Fin m₁ → Fin 3 → ℂ, ∃ v : Fin m₁ → Fin c → ℂ,
      ∃ w : Fin m₁ → Fin 1 → ℂ, ∃ w' : Fin (r - m₁) → Fin 1 → ℂ, ∀ i j l,
        T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
          x t i * (y t j * w t l))) + ∑ t, x' t i * (y' t j * w' t l) := by
  classical
  let A := Fin m₁ ⊕ Fin (3 - m₁)
  let B := Fin m₁ ⊕ Fin (c - m₁)
  let Q := (Fin (3 - m₁) × Fin (c - m₁)) ⊕ Fin (r - m₁ - (3 - m₁) * (c - m₁))
  let ea : A ≃ Fin 3 := Fintype.equivOfCardEq (by simp [A]; omega)
  let eb : B ≃ Fin c := Fintype.equivOfCardEq (by simp [B]; omega)
  let eq : Q ≃ Fin (r - m₁) := Fintype.equivOfCardEq (by simp [Q]; omega)
  let x (t : Fin m₁) (i : A) : ℂ := if i = .inl t then 1 else 0
  let y (t : Fin m₁) (j : B) : ℂ := if j = .inl t then 1 else 0
  let z (_ : Fin m₁) (_ : Fin 1) : ℂ := 1
  let X (p : Q) (i : A) : ℂ := match p with
    | .inl (a, _) => if i = .inr a then 1 else 0
    | .inr _ => 0
  let Y (p : Q) (j : B) : ℂ := match p with
    | .inl (_, b) => if j = .inr b then 1 else 0
    | .inr _ => 0
  have onSum :
      ∀ T : A → B → Fin 1 → ℂ,
        ∃ u : Fin m₁ → A → ℂ, ∃ v : Fin m₁ → B → ℂ,
        ∃ w : Fin m₁ → Fin 1 → ℂ, ∃ w' : Q → Fin 1 → ℂ, ∀ i j l,
          T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
            x t i * (y t j * w t l))) + ∑ p, X p i * (Y p j * w' p l) := by
    intro T
    refine ⟨fun t i => T i (.inl t) 0,
      fun t j => match j with | .inl _ => 0 | .inr b => T (.inl t) (.inr b) 0,
      fun _ _ => 0,
      fun p _ => match p with | .inl (a, b) => T (.inr a) (.inr b) 0 | .inr _ => 0, ?_⟩
    intro i j l
    have hl : l = 0 := Subsingleton.elim l 0
    subst hl
    have hX_inl (p : Q) (s : Fin m₁) : X p (.inl s) = 0 := by
      rcases p with ⟨a, b⟩ | _ <;> simp [A, X]
    have hY_inl (p : Q) (t : Fin m₁) : Y p (.inl t) = 0 := by
      rcases p with ⟨a, b⟩ | _ <;> simp [B, Y]
    rcases i with s | a <;> rcases j with t | b
    · simp [A, B, x, y, z, hX_inl]
    · simp [A, B, x, y, z, hX_inl]
    · simp [A, B, x, y, z, hY_inl]
    · simp only [A, B, x, y, z, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, add_zero,
        Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single (.inl (a, b))]
      · simp [X, Y]
      · rintro (⟨a', b'⟩ | _) _ hne
        · by_cases ha : a = a'
          · subst ha
            have hb : b ≠ b' := fun h => hne (by subst h; rfl)
            simp [B, X, Y, hb]
          · simp [A, X, ha]
        · simp [X]
      · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨fun t i => x t (ea.symm i), fun t j => y t (eb.symm j), z,
    fun p i => X (eq.symm p) (ea.symm i), fun p j => Y (eq.symm p) (eb.symm j), ?_⟩
  intro T
  obtain ⟨u, v, w, w', hit⟩ := onSum (fun i j l => T (ea i) (eb j) l)
  refine ⟨fun t i => u t (ea.symm i), fun t j => v t (eb.symm j), w,
    fun p l => w' (eq.symm p) l, ?_⟩
  intro i j l
  have hrow := hit (ea.symm i) (eb.symm j) l
  simp only [Equiv.apply_symm_apply] at hrow
  rw [hrow]
  congr 1
  rw [← eq.sum_comp]
  simp only [Equiv.symm_apply_apply]

/-- Even three-slice super-diagonal formats (3, 2k, 2k + 1) for all k ≥ 2. -/
private theorem family_even_superdiag (k : ℕ) (hk : 2 ≤ k) :
    let b := 2 * k
    let c := 2 * k + 1
    let r := 3 * b * c ⌈/⌉ (3 + b + c - 2)
    let D := 2 * (3 * b * c) + 1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j l,
          T i j l = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t l).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t l).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t l)) := by
  dsimp only
  have hr : 3 * (2 * k) * (2 * k + 1) ⌈/⌉ (3 + 2 * k + (2 * k + 1) - 2) = 3 * k := by
    have hden : 3 + 2 * k + (2 * k + 1) - 2 = 4 * k + 2 := by omega
    rw [hden]
    let q := 3 * k - 1
    have hq : q + 1 = 3 * k := by omega
    have hlo : (4 * k + 2) * q < 3 * (2 * k) * (2 * k + 1) := by nlinarith
    have hhi : 3 * (2 * k) * (2 * k + 1) ≤ (4 * k + 2) * (q + 1) := by nlinarith
    exact (EvenAxisPencilEngine.ceiling_between (by omega) hlo hhi).trans hq
  rw [hr]
  apply CriticalReduction.bounded_of_witness
  apply many_two_slice_second 3 (2 * k + 1) k 3 (3 * k) (by omega)
  have hc : 2 * k + 1 = 3 + 2 * (k - 1) := by omega
  rw [hc]
  exact local_three_even_cols (k - 1) (3 * k - 3) (by omega)

/-- Odd three-slice super-diagonal formats (3, 2k + 1, 2k + 2) for all k ≥ 2. -/
private theorem family_odd_superdiag (k : ℕ) (hk : 2 ≤ k) :
    let b := 2 * k + 1
    let c := 2 * k + 2
    let r := 3 * b * c ⌈/⌉ (3 + b + c - 2)
    let D := 2 * (3 * b * c) + 1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j l,
          T i j l = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t l).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t l).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t l)) := by
  classical
  dsimp only
  have hr : 3 * (2 * k + 1) * (2 * k + 2) ⌈/⌉ (3 + (2 * k + 1) + (2 * k + 2) - 2) = 3 * k + 2 := by
    have hden : 3 + (2 * k + 1) + (2 * k + 2) - 2 = 4 * k + 4 := by omega
    rw [hden]
    have hlo : (4 * k + 4) * (3 * k + 1) < 3 * (2 * k + 1) * (2 * k + 2) := by nlinarith
    have hhi : 3 * (2 * k + 1) * (2 * k + 2) ≤ (4 * k + 4) * (3 * k + 1 + 1) := by nlinarith
    exact EvenAxisPencilEngine.ceiling_between (by omega) hlo hhi
  rw [hr]
  apply CriticalReduction.bounded_of_witness
  apply mixed_two_one_second 3 (2 * k + 2) k 3 2 (3 * k + 2) (by omega)
  · let G := Fin (k - 1)
    let B := Fin 3 ⊕ ((G × Fin 2) ⊕ Unit)
    let Q := (G × Fin 3) ⊕ Fin 2
    let eb : B ≃ Fin (2 * k + 2) := Fintype.equivOfCardEq (by simp [B, G]; omega)
    let eq : Q ≃ Fin (3 * k + 2 - 3) := Fintype.equivOfCardEq (by simp [Q, G]; omega)
    let x (t : Fin 3) (i : Fin 3) : ℂ := if i = t then 1 else 0
    let y (t : Fin 3) (j : B) : ℂ := if j = Sum.inl t then 1 else 0
    let z (t : Fin 3) : Fin 2 → ℂ := ![1, (t.val : ℂ)]
    let X (p : Q) (i : Fin 3) : ℂ :=
      match p with
      | .inl (_, 0) => (if i = 1 then 1 else 0) + (if i = 2 then 1 else 0)
      | .inl (_, 1) => (if i = 0 then 1 else 0) + (if i = 2 then 1 else 0)
      | .inl (_, 2) => (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0)
      | .inr 0 => (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0)
      | .inr 1 => (if i = 0 then 1 else 0) + (if i = 2 then 1 else 0)
    let Y (p : Q) (j : B) : ℂ :=
      match p with
      | .inl (g, 0) => if j = Sum.inr (Sum.inl (g, 0)) then 1 else 0
      | .inl (g, 1) => if j = Sum.inr (Sum.inl (g, 1)) then 1 else 0
      | .inl (g, 2) =>
          (if j = Sum.inr (Sum.inl (g, 0)) then 1 else 0) +
          (if j = Sum.inr (Sum.inl (g, 1)) then 1 else 0)
      | .inr _ => if j = Sum.inr (Sum.inr ()) then 1 else 0
    have blockSpan :
        ∀ T : Fin 3 → B → Fin 2 → ℂ,
          ∃ u : Fin 3 → Fin 3 → ℂ, ∃ v : Fin 3 → B → ℂ,
          ∃ w : Fin 3 → Fin 2 → ℂ, ∃ w' : Q → Fin 2 → ℂ, ∀ i j l,
            T i j l = (∑ t, (u t i * (y t j * z t l) + x t i * (v t j * z t l) +
              x t i * (y t j * w t l))) + ∑ t, X t i * (Y t j * w' t l) := by
      refine EvenAxisPencilEngine.augmented_span_of_annihilator x y z X Y ?_
      intro H yvar xvar zvar exterior
      have eq_yvar (s i : Fin 3) : H i (.inl s) 0 + (s.val : ℂ) * H i (.inl s) 1 = 0 := by
        have hraw := yvar s i
        rw [Finset.sum_eq_single (.inl s)] at hraw
        · simpa [y, z, Fin.sum_univ_two] using hraw
        · intro j _ hj; simp [y, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have eq_xvar (t : Fin 3) (j : B) : H t j 0 + (t.val : ℂ) * H t j 1 = 0 := by
        have hraw := xvar t j
        rw [Finset.sum_eq_single t] at hraw
        · simpa [x, z, Fin.sum_univ_two] using hraw
        · intro i _ hi; simp [x, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have eq_zvar (t : Fin 3) (l : Fin 2) : H t (.inl t) l = 0 := by
        have hraw := zvar t l
        rw [Finset.sum_eq_single t, Finset.sum_eq_single (.inl t)] at hraw
        · simpa [x, y] using hraw
        · intro j _ hj; simp [y, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi; simp [x, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have kill_inl (i s : Fin 3) (l : Fin 2) : H i (.inl s) l = 0 := by
        by_cases his : i = s
        · subst his; exact eq_zvar i l
        · have hne : (s.val : ℂ) - (i.val : ℂ) ≠ 0 := fun hzero =>
            his (Fin.ext (Nat.cast_injective (sub_eq_zero.mp hzero).symm))
          have h1 : H i (.inl s) 1 = 0 := by
            have hlin : ((s.val : ℂ) - (i.val : ℂ)) * H i (.inl s) 1 = 0 := by
              linear_combination eq_yvar s i - eq_xvar i (.inl s)
            exact (mul_eq_zero.mp hlin).resolve_left hne
          have h0 : H i (.inl s) 0 = 0 := by
            linear_combination eq_yvar s i - (s.val : ℂ) * h1
          fin_cases l <;> assumption
      have kill_pair (g : G) (i : Fin 3) (c : Fin 2) (l : Fin 2) :
          H i (.inr (.inl (g, c))) l = 0 := by
        apply three_pair_kill (fun a b m => H a (.inr (.inl (g, b))) m)
        · intro a b; exact eq_xvar a (.inr (.inl (g, b)))
        · intro m
          have hraw := exterior (.inl (g, 0)) m
          have hsum : (∑ a : Fin 3, ∑ j : B, X (.inl (g, 0)) a * Y (.inl (g, 0)) j * H a j m) =
              H 1 (.inr (.inl (g, 0))) m + H 2 (.inr (.inl (g, 0))) m := by
            calc (∑ a : Fin 3, ∑ j : B, X (.inl (g, 0)) a * Y (.inl (g, 0)) j * H a j m)
                = ∑ a : Fin 3, X (.inl (g, 0)) a * H a (.inr (.inl (g, 0))) m := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_eq_single (.inr (.inl (g, 0)))]
                    · simp [Y]
                    · intro j _ hj; simp [Y, hj]
                    · intro h; exact absurd (Finset.mem_univ _) h
              _ = H 1 (.inr (.inl (g, 0))) m + H 2 (.inr (.inl (g, 0))) m := by
                    simp [X, Fin.sum_univ_three]
          exact hsum.symm.trans hraw
        · intro m
          have hraw := exterior (.inl (g, 1)) m
          have hsum : (∑ a : Fin 3, ∑ j : B, X (.inl (g, 1)) a * Y (.inl (g, 1)) j * H a j m) =
              H 0 (.inr (.inl (g, 1))) m + H 2 (.inr (.inl (g, 1))) m := by
            calc (∑ a : Fin 3, ∑ j : B, X (.inl (g, 1)) a * Y (.inl (g, 1)) j * H a j m)
                = ∑ a : Fin 3, X (.inl (g, 1)) a * H a (.inr (.inl (g, 1))) m := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_eq_single (.inr (.inl (g, 1)))]
                    · simp [Y]
                    · intro j _ hj; simp [Y, hj]
                    · intro h; exact absurd (Finset.mem_univ _) h
              _ = H 0 (.inr (.inl (g, 1))) m + H 2 (.inr (.inl (g, 1))) m := by
                    simp [X, Fin.sum_univ_three]
          exact hsum.symm.trans hraw
        · intro m
          have hraw := exterior (.inl (g, 2)) m
          have hsum : (∑ a : Fin 3, ∑ j : B, X (.inl (g, 2)) a * Y (.inl (g, 2)) j * H a j m) =
              H 0 (.inr (.inl (g, 0))) m + H 0 (.inr (.inl (g, 1))) m +
              H 1 (.inr (.inl (g, 0))) m + H 1 (.inr (.inl (g, 1))) m := by
            calc (∑ a : Fin 3, ∑ j : B, X (.inl (g, 2)) a * Y (.inl (g, 2)) j * H a j m)
                = ∑ a : Fin 3, (X (.inl (g, 2)) a * H a (.inr (.inl (g, 0))) m +
                    X (.inl (g, 2)) a * H a (.inr (.inl (g, 1))) m) := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    simp only [Y, mul_add, add_mul, Finset.sum_add_distrib]
                    congr 1
                    · rw [Finset.sum_eq_single (.inr (.inl (g, 0)))]
                      · simp
                      · intro j _ hj; simp [hj]
                      · intro h; exact absurd (Finset.mem_univ _) h
                    · rw [Finset.sum_eq_single (.inr (.inl (g, 1)))]
                      · simp
                      · intro j _ hj; simp [hj]
                      · intro h; exact absurd (Finset.mem_univ _) h
              _ = H 0 (.inr (.inl (g, 0))) m + H 0 (.inr (.inl (g, 1))) m +
                  H 1 (.inr (.inl (g, 0))) m + H 1 (.inr (.inl (g, 1))) m := by
                    simp [X, Fin.sum_univ_three]; ring
          exact hsum.symm.trans hraw
      have kill_last (i : Fin 3) (l : Fin 2) : H i (.inr (.inr ())) l = 0 := by
        have h0 (m : Fin 2) : H 0 (.inr (.inr ())) m + H 1 (.inr (.inr ())) m = 0 := by
          have hraw := exterior (.inr 0) m
          have hsum : (∑ a : Fin 3, ∑ j : B, X (.inr 0) a * Y (.inr 0) j * H a j m) =
              H 0 (.inr (.inr ())) m + H 1 (.inr (.inr ())) m := by
            calc (∑ a : Fin 3, ∑ j : B, X (.inr 0) a * Y (.inr 0) j * H a j m)
                = ∑ a : Fin 3, X (.inr 0) a * H a (.inr (.inr ())) m := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_eq_single (.inr (.inr ()))]
                    · simp [Y]
                    · intro j _ hj; simp [Y, hj]
                    · intro h; exact absurd (Finset.mem_univ _) h
              _ = H 0 (.inr (.inr ())) m + H 1 (.inr (.inr ())) m := by
                    simp [X, Fin.sum_univ_three]
          exact hsum.symm.trans hraw
        have h1 (m : Fin 2) : H 0 (.inr (.inr ())) m + H 2 (.inr (.inr ())) m = 0 := by
          have hraw := exterior (.inr 1) m
          have hsum : (∑ a : Fin 3, ∑ j : B, X (.inr 1) a * Y (.inr 1) j * H a j m) =
              H 0 (.inr (.inr ())) m + H 2 (.inr (.inr ())) m := by
            calc (∑ a : Fin 3, ∑ j : B, X (.inr 1) a * Y (.inr 1) j * H a j m)
                = ∑ a : Fin 3, X (.inr 1) a * H a (.inr (.inr ())) m := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_eq_single (.inr (.inr ()))]
                    · simp [Y]
                    · intro j _ hj; simp [Y, hj]
                    · intro h; exact absurd (Finset.mem_univ _) h
              _ = H 0 (.inr (.inr ())) m + H 2 (.inr (.inr ())) m := by
                    simp [X, Fin.sum_univ_three]
          exact hsum.symm.trans hraw
        have hx0 : H 0 (.inr (.inr ())) 0 = 0 := by simpa using eq_xvar 0 (.inr (.inr ()))
        have hx1 : H 1 (.inr (.inr ())) 0 + H 1 (.inr (.inr ())) 1 = 0 := by
          simpa using eq_xvar 1 (.inr (.inr ()))
        have k10 : H 1 (.inr (.inr ())) 0 = 0 := by linear_combination h0 0 - hx0
        have k11 : H 1 (.inr (.inr ())) 1 = 0 := by linear_combination hx1 - k10
        have k01 : H 0 (.inr (.inr ())) 1 = 0 := by linear_combination h0 1 - k11
        have k20 : H 2 (.inr (.inr ())) 0 = 0 := by linear_combination h1 0 - hx0
        have k21 : H 2 (.inr (.inr ())) 1 = 0 := by linear_combination h1 1 - k01
        fin_cases i <;> fin_cases l <;> assumption
      funext i j l
      rcases j with s | (⟨g, c⟩ | ⟨⟩)
      · exact kill_inl i s l
      · exact kill_pair g i c l
      · exact kill_last i l
    refine ⟨x, fun t j => y t (eb.symm j), z,
      fun t i => X (eq.symm t) i, fun t j => Y (eq.symm t) (eb.symm j), ?_⟩
    intro T
    obtain ⟨u, v, w, w', hit⟩ := blockSpan (fun i j l => T i (eb j) l)
    refine ⟨u, fun t j => v t (eb.symm j), w, fun t l => w' (eq.symm t) l, ?_⟩
    intro i j l
    have hrow := hit i (eb.symm j) l
    simp only [Equiv.apply_symm_apply] at hrow
    rw [hrow]
    congr 1
    rw [← eq.sum_comp]
    simp only [Equiv.symm_apply_apply]
  · exact local_one_slice_corner 2 (2 * k + 2) (3 * k + 2)
      (by omega) (by omega) (by omega) (by omega)

end ThreeSliceSuperDiag

theorem OMA.solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R1.H1 := by
  intro b hb
  by_cases heven : b % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = 2 * k := ⟨b / 2, by omega⟩
    exact ThreeSliceSuperDiag.family_even_superdiag k (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    exact ThreeSliceSuperDiag.family_odd_superdiag k (by omega)
