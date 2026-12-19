import OMAReductions.R_mo_189431_R1

open OMA.S_mo_189431 MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology Classical

namespace OMA.Proof_mo_189431_R1_H2

noncomputable section

private lemma list_getElem_congr {α : Type*} {L : List α} {i j : ℕ}
    (h : i = j) (hi : i < L.length) (hj : j < L.length) : L[i] = L[j] := by
  subst h; rfl

private lemma finset_sum_union_le {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (A B : Finset α) :
    ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma finset_sum_biUnion_le {α ι : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (A : Finset ι) (g : ι → Finset α) :
    ∑ x ∈ A.biUnion g, f x ≤ ∑ i ∈ A, ∑ x ∈ g i, f x := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le hf _ _).trans (add_le_add le_rfl ih)

private lemma reflTransGen_symm {α : Type*} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (hsym _ _ hstep)).trans ih

private lemma reflTransGen_mono {α : Type*} {r s : α → α → Prop}
    (hmono : ∀ a b, r a b → s a b) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (hmono _ _ hstep)

/-! ## Section 1: Finite product weights, factorization, Chernoff, and `Measure.infinitePi` bridge -/

private noncomputable def prodWeight {α : Type*} [Fintype α] (q : ℝ) (ω : α → Bool) : ℝ :=
  ∏ x : α, if ω x then q else 1 - q

private lemma prodWeight_nonneg {α : Type*} [Fintype α] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ω : α → Bool) : 0 ≤ prodWeight q ω := by
  apply Finset.prod_nonneg
  intro x _
  split_ifs <;> linarith

private lemma sum_prodWeight_eq_one_finset {α : Type*} [DecidableEq α] (q : ℝ) (U : Finset α) :
    ∑ ω : U → Bool, prodWeight q ω = 1 := by
  induction U using Finset.induction_on with
  | empty =>
    simp [prodWeight]
  | @insert a s ha ih =>
    let e : (↥(insert a s) → Bool) ≃ Bool × (↥s → Bool) :=
      { toFun := fun ω => (ω ⟨a, mem_insert_self a s⟩, fun x => ω ⟨x.1, mem_insert_of_mem x.2⟩)
        invFun := fun p x => if h : x.1 = a then p.1 else p.2 ⟨x.1, (mem_insert.mp x.2).resolve_left h⟩
        left_inv := fun ω => by
          funext ⟨x, hx⟩
          dsimp only
          split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨b, τ⟩ => by
          ext
          · simp
          · rename_i x
            have hne : x.1 ≠ a := fun h => ha (h ▸ x.2)
            simp [hne] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hmul : ∀ b : Bool, ∀ τ : ↥s → Bool,
        prodWeight q (e.symm (b, τ)) = (if b then q else 1 - q) * prodWeight q τ := by
      intro b τ
      dsimp only [prodWeight]
      let f : ↥(insert a s) → ℝ := fun x => if e.symm (b, τ) x then q else 1 - q
      have hprod := Finset.prod_attach (insert a s) (fun x => if h : x ∈ insert a s then f ⟨x, h⟩ else 1)
      have hlhs : ∏ x : ↥(insert a s), f x =
          ∏ x ∈ insert a s, (if h : x ∈ insert a s then f ⟨x, h⟩ else 1) := by
        rw [← hprod]
        refine Finset.prod_congr rfl fun x _ => ?_
        simp
      rw [hlhs, Finset.prod_insert ha, dif_pos (mem_insert_self a s)]
      congr 1
      · simp [f, e]
      · rw [← Finset.prod_attach s (fun x => if h : x ∈ insert a s then f ⟨x, h⟩ else 1)]
        refine Finset.prod_congr rfl fun x _ => ?_
        have hne : x.1 ≠ a := fun h => ha (h ▸ x.2)
        simp [f, e, mem_insert_of_mem x.2, hne]
    simp_rw [hmul, ← Finset.mul_sum, ih, mul_one, Fintype.sum_bool]
    simp

private lemma sum_prodWeight_eq_one {α : Type*} [Fintype α] [DecidableEq α] (q : ℝ) :
    ∑ ω : α → Bool, prodWeight q ω = 1 := by
  let e : (↥(Finset.univ : Finset α) → Bool) ≃ (α → Bool) :=
    { toFun := fun ω x => ω ⟨x, mem_univ x⟩
      invFun := fun ω x => ω x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e]
  have hwt : ∀ ω : ↥(Finset.univ : Finset α) → Bool, prodWeight q (e ω) = prodWeight q ω := by
    intro ω
    dsimp only [prodWeight, e]
    let eIdx : ↥(Finset.univ : Finset α) ≃ α :=
      { toFun := Subtype.val, invFun := fun x => ⟨x, mem_univ x⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact (Fintype.prod_equiv eIdx
      (fun x : ↥(Finset.univ : Finset α) => if ω x then q else 1 - q)
      (fun x : α => if ω ⟨x, mem_univ x⟩ then q else 1 - q) (fun _ => rfl)).symm
  simp_rw [hwt]
  exact sum_prodWeight_eq_one_finset q Finset.univ

private lemma prodWeight_split {α : Type*} [DecidableEq α] (q : ℝ) {U A : Finset α} (hA : A ⊆ U)
    (ω : U → Bool) :
    prodWeight q ω =
      prodWeight q (fun x : A => ω ⟨x.1, hA x.2⟩) *
      prodWeight q (fun x : ↥(U \ A) => ω ⟨x.1, (mem_sdiff.mp x.2).1⟩) := by
  let g : α → ℝ := fun x => if h : x ∈ U then (if ω ⟨x, h⟩ then q else 1 - q) else 1
  have hU : prodWeight q ω = ∏ x ∈ U, g x := by
    dsimp only [prodWeight]
    rw [← Finset.prod_attach U g]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [g]
  have hAeq : prodWeight q (fun x : A => ω ⟨x.1, hA x.2⟩) = ∏ x ∈ A, g x := by
    dsimp only [prodWeight]
    rw [← Finset.prod_attach A g]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [g, hA x.2]
  have hBeq : prodWeight q (fun x : ↥(U \ A) => ω ⟨x.1, (mem_sdiff.mp x.2).1⟩) = ∏ x ∈ U \ A, g x := by
    dsimp only [prodWeight]
    rw [← Finset.prod_attach (U \ A) g]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [g, (mem_sdiff.mp x.2).1]
  rw [hU, hAeq, hBeq, ← Finset.prod_union (disjoint_sdiff), Finset.union_sdiff_of_subset hA]

private lemma sum_prodWeight_factor_aux {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (q : ℝ) (J : Finset ι) (S : ι → Finset α)
    (hdisj : Set.PairwiseDisjoint (J : Set ι) S)
    (U : Finset α) (hsub : ∀ j ∈ J, S j ⊆ U)
    (F : (j : ι) → (S j → Bool) → ℝ) :
    ∑ ω : U → Bool, prodWeight q ω *
        ∏ j ∈ J.attach, F j.1 (fun x => ω ⟨x.1, hsub j.1 j.2 x.2⟩) =
      ∏ j ∈ J, ∑ τ : S j → Bool, prodWeight q τ * F j τ := by
  induction J using Finset.induction_on generalizing U with
  | empty =>
    simp [sum_prodWeight_eq_one_finset]
  | @insert a J' ha ih =>
    have hSa : S a ⊆ U := hsub a (mem_insert_self a J')
    have hsub' : ∀ j ∈ J', S j ⊆ U \ S a := by
      intro j hj x hx
      refine mem_sdiff.mpr ⟨hsub j (mem_insert_of_mem hj) hx, fun hxa => ?_⟩
      have hne : j ≠ a := fun h => ha (h ▸ hj)
      exact Finset.disjoint_left.mp
        (hdisj (mem_insert_of_mem hj) (mem_insert_self a J') hne) hx hxa
    have hdisj' : Set.PairwiseDisjoint (J' : Set ι) S :=
      hdisj.subset (by intro j hj; exact mem_insert_of_mem hj)
    let e : (U → Bool) ≃ (S a → Bool) × (↥(U \ S a) → Bool) :=
      { toFun := fun ω =>
          (fun x => ω ⟨x.1, hSa x.2⟩, fun x => ω ⟨x.1, (mem_sdiff.mp x.2).1⟩)
        invFun := fun p x =>
          if h : x.1 ∈ S a then p.1 ⟨x.1, h⟩ else p.2 ⟨x.1, mem_sdiff.mpr ⟨x.2, h⟩⟩
        left_inv := fun ω => by
          funext ⟨x, hx⟩
          dsimp only
          split_ifs <;> rfl
        right_inv := fun ⟨τ, ρ⟩ => by
          ext x
          · simp [x.2]
          · simp [(mem_sdiff.mp x.2).2] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hterm : ∀ τ : S a → Bool, ∀ ρ : ↥(U \ S a) → Bool,
        prodWeight q (e.symm (τ, ρ)) *
          ∏ j ∈ (insert a J').attach, F j.1 (fun x => e.symm (τ, ρ) ⟨x.1, hsub j.1 j.2 x.2⟩) =
        (prodWeight q τ * F a τ) *
          (prodWeight q ρ * ∏ j ∈ J'.attach, F j.1 (fun x => ρ ⟨x.1, hsub' j.1 j.2 x.2⟩)) := by
      intro τ ρ
      have hpw : prodWeight q (e.symm (τ, ρ)) = prodWeight q τ * prodWeight q ρ := by
        have h1 := prodWeight_split q hSa (e.symm (τ, ρ))
        have h2 : (fun x : S a => e.symm (τ, ρ) ⟨x.1, hSa x.2⟩) = τ := by
          funext x; simp [e, x.2]
        have h3 : (fun x : ↥(U \ S a) => e.symm (τ, ρ) ⟨x.1, (mem_sdiff.mp x.2).1⟩) = ρ := by
          funext x; simp [e, (mem_sdiff.mp x.2).2]
        rw [h2, h3] at h1
        exact h1
      have hpr : ∏ j ∈ (insert a J').attach, F j.1 (fun x => e.symm (τ, ρ) ⟨x.1, hsub j.1 j.2 x.2⟩) =
          F a τ * ∏ j ∈ J'.attach, F j.1 (fun x => ρ ⟨x.1, hsub' j.1 j.2 x.2⟩) := by
        let g : ι → ℝ := fun j =>
          if h : j ∈ insert a J' then F j (fun x => e.symm (τ, ρ) ⟨x.1, hsub j h x.2⟩) else 1
        have h1 : ∏ j ∈ (insert a J').attach, F j.1 (fun x => e.symm (τ, ρ) ⟨x.1, hsub j.1 j.2 x.2⟩) =
            ∏ j ∈ insert a J', g j := by
          rw [← Finset.prod_attach (insert a J') g]
          refine Finset.prod_congr rfl fun j _ => ?_
          dsimp only [g]; rw [dif_pos j.2]
        rw [h1, Finset.prod_insert ha]
        have hga : g a = F a τ := by
          dsimp only [g]; rw [dif_pos (mem_insert_self a J')]
          congr 1; funext x; simp [e, x.2]
        rw [hga]
        congr 1
        rw [← Finset.prod_attach J' g]
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [g]
        rw [dif_pos (mem_insert_of_mem j.2)]
        congr 1; funext x
        have hnot : x.1 ∉ S a := (mem_sdiff.mp (hsub' j.1 j.2 x.2)).2
        simp [e, hnot]
      rw [hpw, hpr]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ih hdisj' (U \ S a) hsub',
      Finset.prod_insert ha]

private lemma sum_prodWeight_factor {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (q : ℝ) (J : Finset ι) (S : ι → Finset α)
    (hdisj : Set.PairwiseDisjoint (J : Set ι) S)
    (F : (j : ι) → (S j → Bool) → ℝ) :
    ∑ ω : α → Bool, prodWeight q ω * ∏ j ∈ J, F j (fun x => ω x.1) =
      ∏ j ∈ J, ∑ τ : S j → Bool, prodWeight q τ * F j τ := by
  let e : (↥(Finset.univ : Finset α) → Bool) ≃ (α → Bool) :=
    { toFun := fun ω x => ω ⟨x, mem_univ x⟩
      invFun := fun ω x => ω x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e]
  have hsub : ∀ j ∈ J, S j ⊆ (Finset.univ : Finset α) := fun _ _ _ _ => mem_univ _
  have h1 := sum_prodWeight_factor_aux q J S hdisj Finset.univ hsub F
  rw [← h1]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hpw : prodWeight q (e ω) = prodWeight q ω := by
    dsimp only [prodWeight, e]
    let eIdx : ↥(Finset.univ : Finset α) ≃ α :=
      { toFun := Subtype.val, invFun := fun x => ⟨x, mem_univ x⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact (Fintype.prod_equiv eIdx
      (fun x : ↥(Finset.univ : Finset α) => if ω x then q else 1 - q)
      (fun x : α => if ω ⟨x, mem_univ x⟩ then q else 1 - q) (fun _ => rfl)).symm
  rw [hpw]
  congr 1
  exact (Finset.prod_attach J (fun j => F j (fun x => e ω x.1))).symm

private lemma prodWeight_marginal {α : Type*} [Fintype α] [DecidableEq α]
    (q : ℝ) (S : Finset α) (P : (S → Bool) → Prop) [DecidablePred P]
    [DecidablePred (fun ω : α → Bool => P (fun x : S => ω x.1))] :
    ∑ ω ∈ Finset.univ.filter (fun ω : α → Bool => P (fun x : S => ω x.1)), prodWeight q ω =
      ∑ τ ∈ Finset.univ.filter P, prodWeight q τ := by
  have h := sum_prodWeight_factor (ι := Unit) q {()} (fun _ => S)
    (by intro a _ b _ hab; exact absurd rfl hab)
    (fun _ τ => if P τ then (1 : ℝ) else 0)
  simp only [Finset.prod_singleton, mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h
  exact h

private lemma prodWeight_all_false {α : Type*} [Fintype α] [DecidableEq α]
    (q : ℝ) (S : Finset α) :
    ∑ ω ∈ Finset.univ.filter (fun ω : α → Bool => ∀ x ∈ S, ω x = false), prodWeight q ω =
      (1 - q) ^ S.card := by
  have hfilt : Finset.univ.filter (fun ω : α → Bool => ∀ x ∈ S, ω x = false) =
      Finset.univ.filter (fun ω : α → Bool => ∀ x : S, ω x.1 = false) := by
    ext ω; simp
  have hm := prodWeight_marginal q S (fun τ : S → Bool => ∀ x : S, τ x = false)
  dsimp only at hm
  rw [hfilt, hm]
  have hsing : Finset.univ.filter (fun τ : S → Bool => ∀ x : S, τ x = false) = {fun _ => false} := by
    ext τ; simp [funext_iff]
  rw [hsing, Finset.sum_singleton]
  simp [prodWeight]

private lemma prodWeight_union_bound {α ι : Type*} [Fintype α] [DecidableEq α]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (A : Finset ι)
    (P : (α → Bool) → Prop) [DecidablePred P]
    (E : ι → (α → Bool) → Prop) [∀ i, DecidablePred (E i)]
    (himp : ∀ ω, P ω → ∃ i ∈ A, E i ω) :
    ∑ ω ∈ Finset.univ.filter P, prodWeight q ω ≤
      ∑ i ∈ A, ∑ ω ∈ Finset.univ.filter (E i), prodWeight q ω := by
  have hsub : Finset.univ.filter P ⊆
      A.biUnion (fun i => Finset.univ.filter (E i)) := by
    intro ω hω
    obtain ⟨i, hi, hEi⟩ := himp ω (mem_filter.mp hω).2
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hEi⟩⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => prodWeight_nonneg hq0 hq1 ω)).trans
    (finset_sum_biUnion_le (prodWeight_nonneg hq0 hq1) A _)

private lemma pushforward_blocks {α Q : Type*} [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q]
    (q : ℝ) (B : Q → Finset α) (K : ℕ)
    (hdisj : Set.PairwiseDisjoint (Finset.univ : Finset Q) B)
    (hcard : ∀ v : Q, (B v).card = K)
    (R : (Q → Bool) → Prop) [DecidablePred R]
    [DecidablePred (fun ω : α → Bool => R (fun v => decide (∀ x ∈ B v, ω x = true)))] :
    ∑ ω ∈ Finset.univ.filter (fun ω : α → Bool => R (fun v => decide (∀ x ∈ B v, ω x = true))),
        prodWeight q ω =
      ∑ ξ ∈ Finset.univ.filter R, prodWeight (q ^ K) ξ := by
  have hpart : ∀ ξ : Q → Bool,
      ∑ ω ∈ Finset.univ.filter (fun ω : α → Bool => (fun v => decide (∀ x ∈ B v, ω x = true)) = ξ),
        prodWeight q ω = prodWeight (q ^ K) ξ := by
    intro ξ
    have h1 := sum_prodWeight_factor q (Finset.univ : Finset Q) B hdisj
      (fun v τ => if decide (∀ x : B v, τ x = true) = ξ v then (1 : ℝ) else 0)
    have hlhs : ∑ ω : α → Bool, prodWeight q ω *
          ∏ v : Q, (if decide (∀ x : B v, ω x.1 = true) = ξ v then (1 : ℝ) else 0) =
        ∑ ω ∈ Finset.univ.filter (fun ω : α → Bool => (fun v => decide (∀ x ∈ B v, ω x = true)) = ξ),
          prodWeight q ω := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases heq : (fun v => decide (∀ x ∈ B v, ω x = true)) = ξ
      · rw [if_pos heq]
        have hall : ∀ v : Q, decide (∀ x : B v, ω x.1 = true) = ξ v := by
          intro v
          have hv := congr_fun heq v
          simpa using hv
        have hprod1 : ∏ v : Q, (if decide (∀ x : B v, ω x.1 = true) = ξ v then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun v _ => if_pos (hall v)
        rw [hprod1, mul_one]
      · rw [if_neg heq]
        have hex : ∃ v : Q, decide (∀ x : B v, ω x.1 = true) ≠ ξ v := by
          by_contra hall
          push Not at hall
          apply heq; funext v; simpa using hall v
        obtain ⟨v₀, hv₀⟩ := hex
        have hzero : ∏ v : Q, (if decide (∀ x : B v, ω x.1 = true) = ξ v then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (mem_univ v₀) (if_neg hv₀)
        rw [hzero, mul_zero]
    rw [← hlhs, h1]
    change (∏ v : Q, ∑ τ : B v → Bool, prodWeight q τ *
        (if decide (∀ x : B v, τ x = true) = ξ v then (1 : ℝ) else 0)) =
      ∏ v : Q, if ξ v then q ^ K else 1 - q ^ K
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    have halltrue : ∑ τ ∈ Finset.univ.filter (fun τ : B v → Bool => ∀ x : B v, τ x = true),
        prodWeight q τ = q ^ K := by
      have hsing : Finset.univ.filter (fun τ : B v → Bool => ∀ x : B v, τ x = true) = {fun _ => true} := by
        ext τ; simp [funext_iff]
      rw [hsing, Finset.sum_singleton]
      simp [prodWeight, hcard v]
    cases hξ : ξ v
    · have hfilt : Finset.univ.filter (fun τ : B v → Bool => decide (∀ x : B v, τ x = true) = false) =
          Finset.univ \ Finset.univ.filter (fun τ : B v → Bool => ∀ x : B v, τ x = true) := by
        ext τ; simp
      rw [hfilt]
      have hadd := Finset.sum_sdiff (f := prodWeight q)
        (filter_subset (fun τ : B v → Bool => ∀ x : B v, τ x = true) (Finset.univ : Finset (B v → Bool)))
      rw [sum_prodWeight_eq_one, halltrue] at hadd
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    · have hfilt : Finset.univ.filter (fun τ : B v → Bool => decide (∀ x : B v, τ x = true) = true) =
          Finset.univ.filter (fun τ : B v → Bool => ∀ x : B v, τ x = true) := by
        ext τ; simp
      rw [hfilt, halltrue]
      simp
  rw [← Finset.sum_congr rfl (fun ξ _ => hpart ξ)]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · intro hR; exact ⟨_, hR, rfl⟩
    · rintro ⟨ξ, hR, rfl⟩; exact hR
  · intro ξ₁ _ ξ₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ω h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)

private lemma chernoff_indep {Q ι : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq ι]
    {q' p₀ : ℝ} (hq0 : 0 ≤ q') (hq1 : q' ≤ 1) (hp₀ : p₀ ≤ 1 / 30)
    (J : Finset ι) (S : ι → Finset Q) (hdisj : Set.PairwiseDisjoint (J : Set ι) S)
    (A : (j : ι) → (S j → Bool) → Prop)
    (hprob : ∀ j ∈ J, ∑ τ ∈ Finset.univ.filter (A j), prodWeight q' τ ≤ p₀) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : Q → Bool =>
        J.card ≤ 4 * (J.filter (fun j => A j (fun x : S j => ξ x.1))).card),
      prodWeight q' ξ ≤ (3 / 4 : ℝ) ^ J.card := by
  let cnt : (Q → Bool) → ℕ := fun ξ => (J.filter (fun j => A j (fun x : S j => ξ x.1))).card
  have hmarkov : (2 : ℝ) ^ J.card *
      ∑ ξ ∈ Finset.univ.filter (fun ξ : Q → Bool => J.card ≤ 4 * cnt ξ), prodWeight q' ξ ≤
      ∑ ξ : Q → Bool, prodWeight q' ξ * ∏ j ∈ J, (if A j (fun x : S j => ξ x.1) then (16 : ℝ) else 1) := by
    rw [Finset.mul_sum]
    have hle : ∑ ξ ∈ Finset.univ.filter (fun ξ : Q → Bool => J.card ≤ 4 * cnt ξ),
        (2 : ℝ) ^ J.card * prodWeight q' ξ ≤
        ∑ ξ ∈ Finset.univ.filter (fun ξ : Q → Bool => J.card ≤ 4 * cnt ξ),
          prodWeight q' ξ * ∏ j ∈ J, (if A j (fun x : S j => ξ x.1) then (16 : ℝ) else 1) := by
      refine Finset.sum_le_sum fun ξ hξ => ?_
      have hcnt : J.card ≤ 4 * cnt ξ := (mem_filter.mp hξ).2
      have hprod16 : ∏ j ∈ J, (if A j (fun x : S j => ξ x.1) then (16 : ℝ) else 1) = (16 : ℝ) ^ cnt ξ := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rw [hprod16, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (prodWeight_nonneg hq0 hq1 ξ)
      calc (2 : ℝ) ^ J.card ≤ (2 : ℝ) ^ (4 * cnt ξ) :=
            pow_le_pow_right₀ (by norm_num) hcnt
        _ = ((2 : ℝ) ^ 4) ^ cnt ξ := by rw [pow_mul]
        _ = (16 : ℝ) ^ cnt ξ := by norm_num
    refine hle.trans (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ξ _ _ => ?_)
    refine mul_nonneg (prodWeight_nonneg hq0 hq1 ξ) (Finset.prod_nonneg fun j _ => ?_)
    split_ifs <;> norm_num
  have hfac := sum_prodWeight_factor q' J S hdisj (fun j τ => if A j τ then (16 : ℝ) else 1)
  have hrhs : ∏ j ∈ J, ∑ τ : S j → Bool, prodWeight q' τ * (if A j τ then (16 : ℝ) else 1) ≤
      (3 / 2 : ℝ) ^ J.card := by
    calc ∏ j ∈ J, ∑ τ : S j → Bool, prodWeight q' τ * (if A j τ then (16 : ℝ) else 1)
        ≤ ∏ _j ∈ J, (3 / 2 : ℝ) := by
          refine Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun τ _ =>
            mul_nonneg (prodWeight_nonneg hq0 hq1 τ) (by split_ifs <;> norm_num)) fun j hj => ?_
          have hsplit : ∑ τ : S j → Bool, prodWeight q' τ * (if A j τ then (16 : ℝ) else 1) =
              1 + 15 * ∑ τ ∈ Finset.univ.filter (A j), prodWeight q' τ := by
            have h1 : ∀ τ : S j → Bool,
                prodWeight q' τ * (if A j τ then (16 : ℝ) else 1) =
                prodWeight q' τ + 15 * (if A j τ then prodWeight q' τ else 0) := by
              intro τ; split_ifs <;> ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
              sum_prodWeight_eq_one]
          rw [hsplit]
          linarith [hprob j hj]
      _ = (3 / 2 : ℝ) ^ J.card := by rw [Finset.prod_const]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ J.card := by positivity
  rw [hfac] at hmarkov
  have hcomb : (2 : ℝ) ^ J.card *
      ∑ ξ ∈ Finset.univ.filter (fun ξ : Q → Bool => J.card ≤ 4 * cnt ξ), prodWeight q' ξ ≤
      (3 / 2 : ℝ) ^ J.card := hmarkov.trans hrhs
  calc ∑ ξ ∈ Finset.univ.filter (fun ξ : Q → Bool => J.card ≤ 4 * cnt ξ), prodWeight q' ξ
      ≤ (3 / 2 : ℝ) ^ J.card / (2 : ℝ) ^ J.card := (le_div_iff₀' h2pos).mpr hcomb
    _ = (3 / 4 : ℝ) ^ J.card := by rw [← div_pow]; norm_num

private lemma infinitePi_preimage_restrict_eq_sum {d : ℕ} (q : Set.Icc (0 : ℝ) 1)
    (I : Finset (Vertex d)) (P : (I → Bool) → Prop) [DecidablePred P] :
    Measure.infinitePi (fun _ : Vertex d => bernoulliMeasure true false q)
      {η | P (fun x : I => η x.1)} =
    ENNReal.ofReal (∑ ω ∈ Finset.univ.filter P, prodWeight q.1 ω) := by
  let S : Set (∀ _ : I, Bool) := {ω | P ω}
  have hcyl : {η : Vertex d → Bool | P (fun x : I => η x.1)} = MeasureTheory.cylinder I S := rfl
  have hcyl_eq : Measure.infinitePi (fun _ : Vertex d => bernoulliMeasure true false q)
      (MeasureTheory.cylinder I S) =
      Measure.pi (fun _ : I => bernoulliMeasure true false q) S :=
    Measure.infinitePi_cylinder (μ := fun _ : Vertex d => bernoulliMeasure true false q)
      (s := I) (S := S) (MeasurableSet.of_discrete)
  rw [hcyl, hcyl_eq]
  have hS : S = ⋃ ω ∈ Finset.univ.filter P, ({ω} : Set (I → Bool)) := by
    ext ω; simp [S]
  rw [hS, measure_biUnion_finset]
  · have hsing : ∀ ω : I → Bool,
        Measure.pi (fun _ : I => bernoulliMeasure true false q) ({ω} : Set (I → Bool)) =
        ENNReal.ofReal (prodWeight q.1 ω) := by
      intro ω
      rw [Measure.pi_singleton]
      dsimp only [prodWeight]
      rw [ENNReal.ofReal_prod_of_nonneg (fun x _ => by split_ifs <;> linarith [q.2.1, q.2.2])]
      refine Finset.prod_congr rfl fun x _ => ?_
      cases h : ω x
      · rw [bernoulliMeasure_apply_of_notMem_of_mem q (MeasurableSet.singleton false)
          (by simp) (by simp)]
        simp only [Bool.false_eq_true, ↓reduceIte, unitInterval.symm, ENNReal.ofReal]
        congr 1; ext
        simp [sub_nonneg.mpr q.2.2]
      · rw [bernoulliMeasure_apply_of_mem_of_notMem q (MeasurableSet.singleton true)
          (by simp) (by simp)]
        simp only [↓reduceIte, ENNReal.ofReal]
        congr 1; ext
        simp [q.2.1]
    simp_rw [hsing]
    rw [ENNReal.ofReal_sum_of_nonneg (fun ω _ => prodWeight_nonneg q.2.1 q.2.2 ω)]
  · intro ω₁ _ ω₂ _ hne
    exact Set.disjoint_singleton.mpr hne
  · intro ω _
    exact MeasurableSet.singleton ω

/-! ## Section 2: 2D Dual-Cycle Giant Component Lemma -/

private abbrev Pt := ℤ × ℤ
private abbrev DEdge := Bool × ℤ × ℤ
private abbrev DVert := ℤ × ℤ

private def box2 (M : ℕ) : Finset Pt :=
  Finset.Icc (0 : ℤ) (M : ℤ) ×ˢ Finset.Icc (0 : ℤ) (M : ℤ)

private def innerBox (M k : ℕ) : Finset Pt :=
  Finset.Icc (2 * (k : ℤ)) ((M : ℤ) - 2 * (k : ℤ)) ×ˢ
    Finset.Icc (2 * (k : ℤ)) ((M : ℤ) - 2 * (k : ℤ))

private def adj1 (u v : Pt) : Prop :=
  (u.1 = v.1 ∧ |u.2 - v.2| = 1) ∨ (u.2 = v.2 ∧ |u.1 - v.1| = 1)

private def adjInf (u v : Pt) : Prop :=
  u ≠ v ∧ |u.1 - v.1| ≤ 1 ∧ |u.2 - v.2| ≤ 1

private lemma adj1_symm {u v : Pt} (h : adj1 u v) : adj1 v u := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨h1.symm, by rw [abs_sub_comm]; exact h2⟩
  · right; exact ⟨h1.symm, by rw [abs_sub_comm]; exact h2⟩

private lemma adjInf_symm {u v : Pt} (h : adjInf u v) : adjInf v u :=
  ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2.1, by rw [abs_sub_comm]; exact h.2.2⟩

private def IsConn1 (S : Finset Pt) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ adj1 a b) u v

private def IsConnInf (S : Finset Pt) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ adjInf a b) u v

private lemma coord_diff_le_of_connInf {S : Finset Pt} (hS : IsConnInf S)
    {u v : Pt} (hu : u ∈ S) (hv : v ∈ S) :
    |u.1 - v.1| ≤ (S.card : ℤ) - 1 ∧ |u.2 - v.2| ≤ (S.card : ℤ) - 1 := by
  -- Shortest adjInf-path inside S has at most S.card vertices (hence at most S.card - 1 steps)
  have hpath : ∃ L : List Pt, L.Nodup ∧ (∀ p ∈ L, p ∈ S) ∧ L ≠ [] ∧
      L.head? = some u ∧ L.getLast? = some v ∧
      ∀ i : ℕ, (hi : i + 1 < L.length) → adjInf L[i] L[i + 1] := by
    have hrel := hS u hu v hv
    clear hv
    induction hrel with
    | refl =>
      exact ⟨[u], List.nodup_singleton u, by simp [hu], by simp, rfl, rfl, fun i hi => by simp at hi⟩
    | @tail b c _ hbc ih =>
      obtain ⟨L, hnd, hmem, hne, hhead, hlast, hadj⟩ := ih
      by_cases hcL : c ∈ L
      · -- Truncate L at c
        obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem hcL
        let L' := L.take (k + 1)
        have hlen : L'.length = k + 1 := List.length_take_of_le (by omega)
        refine ⟨L', hnd.sublist (List.take_sublist _ _),
          fun p hp => hmem p (List.mem_of_mem_take hp),
          by intro h0; have := congrArg List.length h0; simp only [List.length_nil] at this; omega, ?_, ?_, ?_⟩
        · cases L with
          | nil => exact absurd rfl hne
          | cons a t => simp [L'] at hhead ⊢; exact hhead
        · rw [List.getLast?_eq_getElem?]
          simp [L', hlen, hLk]
        · intro i hi
          have hi' : i + 1 < k + 1 := by omega
          have h1 : L'[i] = L[i] := List.getElem_take
          have h2 : L'[i + 1] = L[i + 1] := List.getElem_take
          rw [h1, h2]
          exact hadj i (by omega)
      · refine ⟨L ++ [c], List.nodup_append.mpr ⟨hnd, List.nodup_singleton c, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst hy; exact fun h => hcL (h ▸ hx)⟩,
          fun p hp => by
            rcases List.mem_append.mp hp with hp | hp
            · exact hmem p hp
            · simp only [List.mem_singleton] at hp; subst hp; exact hbc.2.1,
          by simp, ?_, by simp, ?_⟩
        · cases L with
          | nil => exact absurd rfl hne
          | cons a t => exact hhead
        · intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < L.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hadj i hlt
          · have hi_eq : i = L.length - 1 := by omega
            have hlast_eq : L[i] = b := by
              rw [List.getLast?_eq_getElem?] at hlast
              have hlenpos : 0 < L.length := by omega
              rw [List.getElem?_eq_getElem (by omega : L.length - 1 < L.length)] at hlast
              simp only [Option.some.injEq] at hlast
              simpa [hi_eq] using hlast
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [show i + 1 - L.length = 0 by omega, List.getElem_singleton, hlast_eq]
            exact hbc.2.2
  obtain ⟨L, hnd, hmem, hne, hhead, hlast, hadj⟩ := hpath
  have hlen_le : L.length ≤ S.card := by
    have hsub : L.toFinset ⊆ S := fun p hp => hmem p (List.mem_toFinset.mp hp)
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hwalk : ∀ m : ℕ, (hm : m < L.length) →
      |L[0].1 - L[m].1| ≤ (m : ℤ) ∧ |L[0].2 - L[m].2| ≤ (m : ℤ) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨_, ha1, ha2⟩ := hadj m hm
      constructor
      · have htri : |L[0].1 - L[m + 1].1| ≤ |L[0].1 - L[m].1| + |L[m].1 - L[m + 1].1| := by
          simpa using abs_add_le (L[0].1 - L[m].1) (L[m].1 - L[m + 1].1)
        push_cast; linarith
      · have htri : |L[0].2 - L[m + 1].2| ≤ |L[0].2 - L[m].2| + |L[m].2 - L[m + 1].2| := by
          simpa using abs_add_le (L[0].2 - L[m].2) (L[m].2 - L[m + 1].2)
        push_cast; linarith
  have hpos : 0 < L.length := List.length_pos_iff.mpr hne
  have h0 : L[0] = u := by
    cases L with
    | nil => exact absurd rfl hne
    | cons a t => simp at hhead; exact hhead
  have hlast' : L[L.length - 1] = v := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  obtain ⟨h1, h2⟩ := hwalk (L.length - 1) (by omega)
  rw [h0, hlast'] at h1 h2
  have hcast : ((L.length - 1 : ℕ) : ℤ) ≤ (S.card : ℤ) - 1 := by omega
  exact ⟨h1.trans hcast, h2.trans hcast⟩

private def dEdgePts : DEdge → Pt × Pt
  | (true, x, y) => ((x, y), (x + 1, y))
  | (false, x, y) => ((x, y), (x, y + 1))

private def dEdgeVerts : DEdge → DVert × DVert
  | (true, x, y) => ((x, y - 1), (x, y))
  | (false, x, y) => ((x - 1, y), (x, y))

private def dIncident (v : DVert) (e : DEdge) : Prop :=
  (dEdgeVerts e).1 = v ∨ (dEdgeVerts e).2 = v

private def dEdgesAt (v : DVert) : Finset DEdge :=
  {(true, v.1, v.2), (false, v.1 + 1, v.2), (true, v.1, v.2 + 1), (false, v.1, v.2)}

private lemma dIncident_iff_mem_dEdgesAt (v : DVert) (e : DEdge) :
    dIncident v e ↔ e ∈ dEdgesAt v := by
  rcases v with ⟨i, j⟩
  rcases e with ⟨b, x, y⟩
  cases b
  · simp only [dIncident, dEdgeVerts, dEdgesAt, mem_insert, mem_singleton, Prod.mk.injEq,
      Bool.false_eq_true, false_and, true_and, false_or]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact ⟨by omega, by omega⟩
      · right; exact ⟨by omega, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact ⟨by omega, by omega⟩
      · right; exact ⟨by omega, by omega⟩
  · simp only [dIncident, dEdgeVerts, dEdgesAt, mem_insert, mem_singleton, Prod.mk.injEq,
      Bool.true_eq_false, false_and, true_and, or_false, false_or]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · right; exact ⟨by omega, by omega⟩
      · left; exact ⟨by omega, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · right; exact ⟨by omega, by omega⟩
      · left; exact ⟨by omega, by omega⟩

private def isBdryEdge (K : Finset Pt) : DEdge → Bool
  | (true, x, y) => decide ((x, y) ∈ K) != decide ((x + 1, y) ∈ K)
  | (false, x, y) => decide ((x, y) ∈ K) != decide ((x, y + 1) ∈ K)

private def bdry (K : Finset Pt) : Finset DEdge :=
  (K.biUnion fun p =>
    {(false, p.1, p.2), (false, p.1, p.2 - 1), (true, p.1, p.2), (true, p.1 - 1, p.2)}).filter
    (fun e => isBdryEdge K e = true)

private lemma mem_bdry_iff (K : Finset Pt) (e : DEdge) :
    e ∈ bdry K ↔ isBdryEdge K e = true := by
  simp only [bdry, mem_filter, mem_biUnion, and_iff_right_iff_imp]
  intro h
  rcases e with ⟨b, x, y⟩
  cases b
  · dsimp only [isBdryEdge] at h
    by_cases h1 : (x, y) ∈ K
    · exact ⟨(x, y), h1, by simp⟩
    · by_cases h2 : (x, y + 1) ∈ K
      · exact ⟨(x, y + 1), h2, by simp⟩
      · simp [h1, h2] at h
  · dsimp only [isBdryEdge] at h
    by_cases h1 : (x, y) ∈ K
    · exact ⟨(x, y), h1, by simp⟩
    · by_cases h2 : (x + 1, y) ∈ K
      · exact ⟨(x + 1, y), h2, by simp⟩
      · simp [h1, h2] at h

private def outPt (K : Finset Pt) : DEdge → Pt
  | (true, x, y) => if (x, y) ∈ K then (x + 1, y) else (x, y)
  | (false, x, y) => if (x, y) ∈ K then (x, y + 1) else (x, y)

private lemma outPt_notMem (K : Finset Pt) {e : DEdge} (he : e ∈ bdry K) :
    outPt K e ∉ K := by
  rw [mem_bdry_iff] at he
  rcases e with ⟨b, x, y⟩
  cases b
  · dsimp only [isBdryEdge, outPt] at he ⊢
    by_cases h1 : (x, y) ∈ K
    · rw [if_pos h1]; intro h2; simp [h1, h2] at he
    · rw [if_neg h1]; exact h1
  · dsimp only [isBdryEdge, outPt] at he ⊢
    by_cases h1 : (x, y) ∈ K
    · rw [if_pos h1]; intro h2; simp [h1, h2] at he
    · rw [if_neg h1]; exact h1

private lemma outPt_adj1_in (K : Finset Pt) {e : DEdge} (he : e ∈ bdry K) :
    ∃ p ∈ K, adj1 p (outPt K e) := by
  rw [mem_bdry_iff] at he
  rcases e with ⟨b, x, y⟩
  cases b
  · dsimp only [isBdryEdge, outPt] at he ⊢
    by_cases h1 : (x, y) ∈ K
    · rw [if_pos h1]; exact ⟨(x, y), h1, Or.inl ⟨rfl, by norm_num⟩⟩
    · by_cases h2 : (x, y + 1) ∈ K
      · rw [if_neg h1]; exact ⟨(x, y + 1), h2, Or.inl ⟨rfl, by norm_num⟩⟩
      · simp [h1, h2] at he
  · dsimp only [isBdryEdge, outPt] at he ⊢
    by_cases h1 : (x, y) ∈ K
    · rw [if_pos h1]; exact ⟨(x, y), h1, Or.inr ⟨rfl, by norm_num⟩⟩
    · by_cases h2 : (x + 1, y) ∈ K
      · rw [if_neg h1]; exact ⟨(x + 1, y), h2, Or.inr ⟨rfl, by norm_num⟩⟩
      · simp [h1, h2] at he

private lemma outPt_near_dVert (K : Finset Pt) {v : DVert} {e : DEdge} (hv : dIncident v e) :
    (outPt K e).1 ∈ ({v.1, v.1 + 1} : Set ℤ) ∧ (outPt K e).2 ∈ ({v.2, v.2 + 1} : Set ℤ) := by
  rcases v with ⟨vx, vy⟩
  rw [dIncident_iff_mem_dEdgesAt] at hv
  simp only [dEdgesAt, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl <;>
    dsimp only [outPt] <;> split_ifs <;> simp

private lemma outPt_adjInf_of_shared_dVert (K : Finset Pt) {v : DVert} {e₁ e₂ : DEdge}
    (h1 : dIncident v e₁) (h2 : dIncident v e₂) :
    outPt K e₁ = outPt K e₂ ∨ adjInf (outPt K e₁) (outPt K e₂) := by
  by_cases heq : outPt K e₁ = outPt K e₂
  · exact Or.inl heq
  · right
    obtain ⟨hx1, hy1⟩ := outPt_near_dVert K h1
    obtain ⟨hx2, hy2⟩ := outPt_near_dVert K h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hy1 hx2 hy2
    refine ⟨heq, ?_, ?_⟩
    · rcases hx1 with h | h <;> rcases hx2 with h' | h' <;> rw [h, h'] <;> norm_num
    · rcases hy1 with h | h <;> rcases hy2 with h' | h' <;> rw [h, h'] <;> norm_num

-- Canonical fixed-point-free involution pairing boundary edges around dual vertex v = (i, j).
-- Index the 4 incident edges: 0 = S = (true, i, j), 1 = E = (false, i+1, j),
-- 2 = N = (true, i, j+1), 3 = W = (false, i, j).
private def pairIdx (a b c d : Bool) : Fin 4 → Fin 4 :=
  fun idx =>
    let s := a != b
    let e := b != c
    let n := c != d
    let w := d != a
    if s && e && n && w then
      if a then
        match idx with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
      else
        match idx with | 0 => 3 | 3 => 0 | 1 => 2 | 2 => 1
    else
      -- At most 2 active edges (always 0 or 2): swap the 2 active edges if active, else identity
      let act : Fin 4 → Bool := fun k => match k with | 0 => s | 1 => e | 2 => n | 3 => w
      if act idx then
        if idx ≠ 0 && act 0 then 0
        else if idx ≠ 1 && act 1 then 1
        else if idx ≠ 2 && act 2 then 2
        else 3
      else idx

private lemma pairIdx_spec (a b c d : Bool) :
    let act : Fin 4 → Bool := fun k =>
      match k with | 0 => a != b | 1 => b != c | 2 => c != d | 3 => d != a
    (∀ k : Fin 4, act k = true → act (pairIdx a b c d k) = true) ∧
    (∀ k : Fin 4, act k = true → pairIdx a b c d k ≠ k) ∧
    (∀ k : Fin 4, pairIdx a b c d (pairIdx a b c d k) = k) := by
  revert a b c d
  decide

private def edgeAt (v : DVert) : Fin 4 → DEdge
  | 0 => (true, v.1, v.2)
  | 1 => (false, v.1 + 1, v.2)
  | 2 => (true, v.1, v.2 + 1)
  | 3 => (false, v.1, v.2)

private lemma edgeAt_inj (v : DVert) : Function.Injective (edgeAt v) := by
  rcases v with ⟨vx, vy⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp only [edgeAt, Prod.mk.injEq] at h <;> try rfl
  all_goals rcases h with ⟨hb, hx, hy⟩; try cases hb
  all_goals omega

private def pairAt (K : Finset Pt) (v : DVert) (e : DEdge) : DEdge :=
  let a := decide (v ∈ K)
  let b := decide ((v.1 + 1, v.2) ∈ K)
  let c := decide ((v.1 + 1, v.2 + 1) ∈ K)
  let d := decide ((v.1, v.2 + 1) ∈ K)
  if e = edgeAt v 0 then edgeAt v (pairIdx a b c d 0)
  else if e = edgeAt v 1 then edgeAt v (pairIdx a b c d 1)
  else if e = edgeAt v 2 then edgeAt v (pairIdx a b c d 2)
  else if e = edgeAt v 3 then edgeAt v (pairIdx a b c d 3)
  else e

private lemma pairAt_edgeAt (K : Finset Pt) (v : DVert) (k : Fin 4) :
    pairAt K v (edgeAt v k) =
      edgeAt v (pairIdx (decide (v ∈ K)) (decide ((v.1 + 1, v.2) ∈ K))
        (decide ((v.1 + 1, v.2 + 1) ∈ K)) (decide ((v.1, v.2 + 1) ∈ K)) k) := by
  fin_cases k
  · simp [pairAt]
  · have h10 : edgeAt v 1 ≠ edgeAt v 0 := (edgeAt_inj v).ne (by decide)
    simp [pairAt, h10]
  · have h20 : edgeAt v 2 ≠ edgeAt v 0 := (edgeAt_inj v).ne (by decide)
    have h21 : edgeAt v 2 ≠ edgeAt v 1 := (edgeAt_inj v).ne (by decide)
    simp [pairAt, h20, h21]
  · have h30 : edgeAt v 3 ≠ edgeAt v 0 := (edgeAt_inj v).ne (by decide)
    have h31 : edgeAt v 3 ≠ edgeAt v 1 := (edgeAt_inj v).ne (by decide)
    have h32 : edgeAt v 3 ≠ edgeAt v 2 := (edgeAt_inj v).ne (by decide)
    simp [pairAt, h30, h31, h32]

private lemma isBdryEdge_edgeAt (K : Finset Pt) (v : DVert) (k : Fin 4) :
    isBdryEdge K (edgeAt v k) =
      match k with
      | 0 => decide (v ∈ K) != decide ((v.1 + 1, v.2) ∈ K)
      | 1 => decide ((v.1 + 1, v.2) ∈ K) != decide ((v.1 + 1, v.2 + 1) ∈ K)
      | 2 => decide ((v.1 + 1, v.2 + 1) ∈ K) != decide ((v.1, v.2 + 1) ∈ K)
      | 3 => decide ((v.1, v.2 + 1) ∈ K) != decide (v ∈ K) := by
  rcases v with ⟨i, j⟩
  fin_cases k
  · by_cases h1 : (i, j) ∈ K <;> by_cases h2 : (i + 1, j) ∈ K <;> simp [edgeAt, isBdryEdge, h1, h2]
  · by_cases h1 : (i + 1, j) ∈ K <;> by_cases h2 : (i + 1, j + 1) ∈ K <;> simp [edgeAt, isBdryEdge, h1, h2]
  · by_cases h1 : (i, j + 1) ∈ K <;> by_cases h2 : (i + 1, j + 1) ∈ K <;> simp [edgeAt, isBdryEdge, h1, h2]
  · by_cases h1 : (i, j) ∈ K <;> by_cases h2 : (i, j + 1) ∈ K <;> simp [edgeAt, isBdryEdge, h1, h2]

private lemma pairAt_props (K : Finset Pt) (v : DVert) {e : DEdge}
    (hv : dIncident v e) (he : e ∈ bdry K) :
    dIncident v (pairAt K v e) ∧ pairAt K v e ∈ bdry K ∧
      pairAt K v e ≠ e ∧ pairAt K v (pairAt K v e) = e := by
  rw [dIncident_iff_mem_dEdgesAt] at hv
  have hex : ∃ k : Fin 4, e = edgeAt v k := by
    simp only [dEdgesAt, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  obtain ⟨k, rfl⟩ := hex
  rw [mem_bdry_iff, isBdryEdge_edgeAt] at he
  obtain ⟨hact, hne, hinv⟩ := pairIdx_spec (decide (v ∈ K)) (decide ((v.1 + 1, v.2) ∈ K))
    (decide ((v.1 + 1, v.2 + 1) ∈ K)) (decide ((v.1, v.2 + 1) ∈ K))
  rw [pairAt_edgeAt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dIncident_iff_mem_dEdgesAt]
    generalize pairIdx _ _ _ _ k = k'
    fin_cases k' <;> simp [edgeAt, dEdgesAt]
  · rw [mem_bdry_iff, isBdryEdge_edgeAt]
    exact hact k he
  · exact (edgeAt_inj v).ne (hne k he)
  · rw [pairAt_edgeAt, hinv k]

private def dualStep (K : Finset Pt) (e₁ e₂ : DEdge) : Prop :=
  e₁ ∈ bdry K ∧ e₂ ∈ bdry K ∧ ∃ v : DVert, dIncident v e₁ ∧ e₂ = pairAt K v e₁

private lemma dualStep_symm (K : Finset Pt) {e₁ e₂ : DEdge} (h : dualStep K e₁ e₂) :
    dualStep K e₂ e₁ := by
  obtain ⟨h1, h2, v, hv, rfl⟩ := h
  obtain ⟨hv', _, _, hinv⟩ := pairAt_props K v hv h1
  exact ⟨h2, h1, v, hv', hinv.symm⟩

private def dualRel (K : Finset Pt) : DEdge → DEdge → Prop :=
  Relation.ReflTransGen (dualStep K)

private lemma dualRel_symm (K : Finset Pt) {e₁ e₂ : DEdge} (h : dualRel K e₁ e₂) :
    dualRel K e₂ e₁ :=
  reflTransGen_symm (fun _ _ => dualStep_symm K) h

private lemma card_even_of_fpf_invol {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S) (hne : ∀ x ∈ S, f x ≠ x) (hinv : ∀ x ∈ S, f (f x) = x) :
    Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hneS : S.Nonempty
    · obtain ⟨x, hx⟩ := hneS
      let S' := (S.erase x).erase (f x)
      have hfx : f x ∈ S.erase x := mem_erase.mpr ⟨hne x hx, hmem x hx⟩
      have hcard' : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx
        have h2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hev' : Even S'.card := by
        apply ih S'.card (by omega) S'
        · intro y hy
          have hyS : y ∈ S := mem_of_mem_erase (mem_of_mem_erase hy)
          have hy1 : y ≠ f x := (mem_erase.mp hy).1
          have hy2 : y ≠ x := (mem_erase.mp (mem_of_mem_erase hy)).1
          refine mem_erase.mpr ⟨fun h => hy2 ((hinv y hyS).symm.trans (by rw [h, hinv x hx])),
            mem_erase.mpr ⟨fun h => hy1 (by rw [← h, hinv y hyS]), hmem y hyS⟩⟩
        · intro y hy; exact hne y (mem_of_mem_erase (mem_of_mem_erase hy))
        · intro y hy; exact hinv y (mem_of_mem_erase (mem_of_mem_erase hy))
        · rfl
      rcases hev' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hneS] at hn
      subst hn
      exact ⟨0, rfl⟩

private lemma class_even_deg (K : Finset Pt) {e₀ : DEdge} (_he₀ : e₀ ∈ bdry K) (v : DVert) :
    Even (((bdry K).filter (fun e => dualRel K e₀ e)).filter (fun e => dIncident v e)).card := by
  let Γ := (bdry K).filter (fun e => dualRel K e₀ e)
  apply card_even_of_fpf_invol (Γ.filter (fun e => dIncident v e)) (pairAt K v)
  · intro e he
    have heΓ : e ∈ Γ := (mem_filter.mp he).1
    have hv : dIncident v e := (mem_filter.mp he).2
    have heb : e ∈ bdry K := (mem_filter.mp heΓ).1
    have hrel : dualRel K e₀ e := (mem_filter.mp heΓ).2
    obtain ⟨hv', hb', _, _⟩ := pairAt_props K v hv heb
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb', hrel.tail ⟨heb, hb', v, hv, rfl⟩⟩, hv'⟩
  · intro e he
    exact (pairAt_props K v (mem_filter.mp he).2 (mem_filter.mp (mem_filter.mp he).1).1).2.2.1
  · intro e he
    exact (pairAt_props K v (mem_filter.mp he).2 (mem_filter.mp (mem_filter.mp he).1).1).2.2.2

private def inParity (Γ : Finset DEdge) (p : Pt) : Bool :=
  decide ((Γ.filter (fun e => e.1 = false ∧ e.2.1 = p.1 ∧ p.2 ≤ e.2.2)).card % 2 = 1)

private lemma inParity_step_y (Γ : Finset DEdge) (x y : ℤ) :
    inParity Γ (x, y) = xor (inParity Γ (x, y + 1)) (decide ((false, x, y) ∈ Γ)) := by
  let A := Γ.filter (fun e => e.1 = false ∧ e.2.1 = x ∧ y ≤ e.2.2)
  let B := Γ.filter (fun e => e.1 = false ∧ e.2.1 = x ∧ y + 1 ≤ e.2.2)
  have hnot : (false, x, y) ∉ B := by simp [B]
  by_cases hmem : (false, x, y) ∈ Γ
  · have hA : A = insert (false, x, y) B := by
      ext ⟨b, a, c⟩
      simp only [A, B, mem_filter, mem_insert, Prod.mk.injEq]
      constructor
      · rintro ⟨hΓ, rfl, rfl, hle⟩
        by_cases hy : c = y
        · left; exact ⟨rfl, rfl, hy⟩
        · right; exact ⟨hΓ, rfl, rfl, by omega⟩
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨hΓ, rfl, rfl, hle⟩)
        · exact ⟨hmem, rfl, rfl, le_rfl⟩
        · exact ⟨hΓ, rfl, rfl, by omega⟩
    have hc : A.card = B.card + 1 := by rw [hA, Finset.card_insert_of_notMem hnot]
    simp only [inParity, hmem, decide_true]
    change decide (A.card % 2 = 1) = xor (decide (B.card % 2 = 1)) true
    rw [hc]
    rcases Nat.mod_two_eq_zero_or_one B.card with h | h <;> simp [Nat.add_mod, h]
  · have hA : A = B := by
      ext ⟨b, a, c⟩
      simp only [A, B, mem_filter]
      constructor
      · rintro ⟨hΓ, rfl, rfl, hle⟩
        refine ⟨hΓ, rfl, rfl, ?_⟩
        by_contra hlt
        have hy : c = y := by omega
        subst hy; exact hmem hΓ
      · rintro ⟨hΓ, rfl, rfl, hle⟩
        exact ⟨hΓ, rfl, rfl, by omega⟩
    simp only [inParity, hmem, decide_false, Bool.xor_false]
    exact congrArg (fun s : Finset DEdge => decide (s.card % 2 = 1)) hA

private lemma inParity_step_x (Γ : Finset DEdge) (hev : ∀ v : DVert, Even (Γ.filter (dIncident v)).card)
    (x y : ℤ) :
    inParity Γ (x, y) = xor (inParity Γ (x + 1, y)) (decide ((true, x, y) ∈ Γ)) := by
  let Ymax : ℤ := max y ((Γ.sup (fun e => Int.natAbs e.2.2) : ℕ) + 1)
  have hY : y ≤ Ymax := le_max_left _ _
  have habove : ∀ e ∈ Γ, e.2.2 < Ymax := by
    intro e he
    have hle : Int.natAbs e.2.2 ≤ Γ.sup (fun e => Int.natAbs e.2.2) :=
      Finset.le_sup (f := fun e : DEdge => Int.natAbs e.2.2) he
    have h2 : ((Γ.sup (fun e => Int.natAbs e.2.2) : ℕ) : ℤ) + 1 ≤ Ymax := le_max_right _ _
    omega
  -- Sum the even vertex degrees at (x, j) for j ∈ Icc y Ymax
  let S := Finset.Icc y Ymax
  have hsum_even : Even (∑ j ∈ S, (Γ.filter (dIncident (x, j))).card) := by
    refine Finset.even_sum _ fun j _ => hev (x, j)
  -- At each j, (Γ.filter (dIncident (x, j))).card =
  --   1_{(false,x,j)∈Γ} + 1_{(false,x+1,j)∈Γ} + 1_{(true,x,j)∈Γ} + 1_{(true,x,j+1)∈Γ}
  let ind : DEdge → ℕ := fun e => if e ∈ Γ then 1 else 0
  have hdeg : ∀ j : ℤ, (Γ.filter (dIncident (x, j))).card =
      ind (false, x, j) + ind (false, x + 1, j) + ind (true, x, j) + ind (true, x, j + 1) := by
    intro j
    have heq : Γ.filter (dIncident (x, j)) = (dEdgesAt (x, j)).filter (fun e => e ∈ Γ) := by
      ext e; simp [dIncident_iff_mem_dEdgesAt, and_comm]
    rw [heq]
    have hcard_f : ∀ (T : Finset DEdge), (T.filter (fun e => e ∈ Γ)).card = ∑ e ∈ T, ind e := by
      intro T; rw [Finset.card_filter]
    rw [hcard_f]
    dsimp only [dEdgesAt]
    have h1 : (true, x, j) ∉ ({(false, x + 1, j), (true, x, j + 1), (false, x, j)} : Finset DEdge) := by simp
    have h2 : (false, x + 1, j) ∉ ({(true, x, j + 1), (false, x, j)} : Finset DEdge) := by simp
    have h3 : (true, x, j + 1) ∉ ({(false, x, j)} : Finset DEdge) := by simp
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    omega
  simp_rw [hdeg, Finset.sum_add_distrib] at hsum_even
  -- Relate the horizontal sums to inParity
  have hH : ∀ x' : ℤ,
      ∑ j ∈ S, ind (false, x', j) = (Γ.filter (fun e => e.1 = false ∧ e.2.1 = x' ∧ y ≤ e.2.2)).card := by
    intro x'
    have h1 : ∑ j ∈ S, ind (false, x', j) = (S.filter (fun j => (false, x', j) ∈ Γ)).card := by
      rw [Finset.card_filter]
    rw [h1]
    refine Finset.card_bij (fun j _ => (false, x', j)) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjS, hmem⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hmem, rfl, rfl, (mem_Icc.mp hjS).1⟩
    · intro j₁ _ j₂ _ h; exact (Prod.mk.inj (Prod.mk.inj h).2).2
    · rintro ⟨b, a, c⟩ hc
      obtain ⟨hΓ, rfl, rfl, hle⟩ := mem_filter.mp hc
      exact ⟨c, mem_filter.mpr ⟨mem_Icc.mpr ⟨hle, (habove _ hΓ).le⟩, hΓ⟩, rfl⟩
  -- Relate the vertical sum: ∑_{j ∈ Icc y Ymax} (ind (true,x,j) + ind (true,x,j+1))
  --   = ind (true,x,y) + ind (true,x,Ymax+1) + 2 * ∑_{j ∈ Icc (y+1) Ymax} ind (true,x,j)
  have hV : ∑ j ∈ S, ind (true, x, j) + ∑ j ∈ S, ind (true, x, j + 1) =
      ind (true, x, y) + 2 * ∑ j ∈ Finset.Icc (y + 1) Ymax, ind (true, x, j) := by
    have hS1 : S = insert y (Finset.Icc (y + 1) Ymax) := by
      ext j; simp only [S, mem_Icc, mem_insert]; omega
    have hy_not : y ∉ Finset.Icc (y + 1) Ymax := by simp
    have hsum1 : ∑ j ∈ S, ind (true, x, j) =
        ind (true, x, y) + ∑ j ∈ Finset.Icc (y + 1) Ymax, ind (true, x, j) := by
      rw [hS1, Finset.sum_insert hy_not]
    have hsum2 : ∑ j ∈ S, ind (true, x, j + 1) =
        ∑ j ∈ Finset.Icc (y + 1) Ymax, ind (true, x, j) + ind (true, x, Ymax + 1) := by
      have hshift : ∑ j ∈ S, ind (true, x, j + 1) =
          ∑ j ∈ Finset.Icc (y + 1) (Ymax + 1), ind (true, x, j) := by
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [S, mem_Icc] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; omega
        · intro j hj; exact ⟨j - 1, by simp only [S, mem_Icc] at hj ⊢; omega, by omega⟩
        · intro _ _; rfl
      rw [hshift]
      have hS2 : Finset.Icc (y + 1) (Ymax + 1) = insert (Ymax + 1) (Finset.Icc (y + 1) Ymax) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      have hY_not : Ymax + 1 ∉ Finset.Icc (y + 1) Ymax := by simp
      rw [hS2, Finset.sum_insert hY_not, add_comm]
    have htop0 : ind (true, x, Ymax + 1) = 0 := by
      dsimp only [ind]
      rw [if_neg]
      intro hmem
      have hlt := habove (true, x, Ymax + 1) hmem
      dsimp only at hlt
      omega
    rw [hsum1, hsum2, htop0, add_zero]
    ring
  rw [hH x, hH (x + 1)] at hsum_even
  have hmod : ((Γ.filter (fun e => e.1 = false ∧ e.2.1 = x ∧ y ≤ e.2.2)).card +
      (Γ.filter (fun e => e.1 = false ∧ e.2.1 = x + 1 ∧ y ≤ e.2.2)).card +
      ind (true, x, y)) % 2 = 0 := by
    rcases hsum_even with ⟨t, ht⟩
    omega
  dsimp only [inParity, ind] at hmod ⊢
  by_cases hm : (true, x, y) ∈ Γ
  · rw [if_pos hm] at hmod
    simp only [hm, decide_true]
    rcases Nat.mod_two_eq_zero_or_one (Γ.filter (fun e => e.1 = false ∧ e.2.1 = x ∧ y ≤ e.2.2)).card with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (Γ.filter (fun e => e.1 = false ∧ e.2.1 = x + 1 ∧ y ≤ e.2.2)).card with h2 | h2 <;>
      simp [h1, h2] <;> omega
  · rw [if_neg hm] at hmod
    simp only [hm, decide_false, Bool.xor_false]
    rcases Nat.mod_two_eq_zero_or_one (Γ.filter (fun e => e.1 = false ∧ e.2.1 = x ∧ y ≤ e.2.2)).card with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (Γ.filter (fun e => e.1 = false ∧ e.2.1 = x + 1 ∧ y ≤ e.2.2)).card with h2 | h2 <;>
      simp [h1, h2] <;> omega

private lemma inParity_false_of_above (Γ : Finset DEdge) {x y : ℤ}
    (h : ∀ e ∈ Γ, e.2.2 < y) : inParity Γ (x, y) = false := by
  have hemp : Γ.filter (fun e => e.1 = false ∧ e.2.1 = x ∧ y ≤ e.2.2) = ∅ := by
    ext e; simp only [mem_filter, notMem_empty, iff_false, not_and]
    intro he _ _; exact not_le.mpr (h e he)
  simp [inParity, hemp]

private lemma inParity_false_of_left (Γ : Finset DEdge) {x y : ℤ}
    (h : ∀ e ∈ Γ, x < e.2.1) : inParity Γ (x, y) = false := by
  have hemp : Γ.filter (fun e => e.1 = false ∧ e.2.1 = x ∧ y ≤ e.2.2) = ∅ := by
    ext e; simp only [mem_filter, notMem_empty, iff_false, not_and]
    intro he _ hx _; exact (h e he).ne hx.symm
  simp [inParity, hemp]

private lemma inParity_false_of_below (Γ : Finset DEdge)
    (hev : ∀ v : DVert, Even (Γ.filter (dIncident v)).card) {x y : ℤ}
    (h : ∀ e ∈ Γ, y < e.2.2) : inParity Γ (x, y) = false := by
  let B : ℤ := Γ.sup (fun e => Int.natAbs e.2.1) + 1
  let x₀ : ℤ := min x (-B)
  have hx₀ : x₀ ≤ x := min_le_left _ _
  have hleft : ∀ e ∈ Γ, x₀ < e.2.1 := by
    intro e he
    have hle : Int.natAbs e.2.1 ≤ Γ.sup (fun e => Int.natAbs e.2.1) :=
      Finset.le_sup (f := fun e : DEdge => Int.natAbs e.2.1) he
    have h1 : x₀ ≤ -B := min_le_right _ _
    have h2 : -(Int.natAbs e.2.1 : ℤ) ≤ e.2.1 := neg_le_of_abs_le (by simp)
    have h3 : (Int.natAbs e.2.1 : ℤ) ≤ Γ.sup (fun e => Int.natAbs e.2.1) := by exact_mod_cast hle
    dsimp only [B] at h1
    omega
  have hind : ∀ n : ℕ, inParity Γ (x₀ + (n : ℤ), y) = false := by
    intro n
    induction n with
    | zero => simpa using inParity_false_of_left Γ hleft
    | succ n ih =>
      have hnot : (true, x₀ + (n : ℤ), y) ∉ Γ := fun hmem => (h _ hmem).ne rfl
      have hstep := inParity_step_x Γ hev (x₀ + (n : ℤ)) y
      rw [ih, decide_eq_false hnot, Bool.xor_false] at hstep
      push_cast
      rw [← add_assoc]
      exact hstep.symm
  have hdiff : x₀ + ((Int.toNat (x - x₀) : ℕ) : ℤ) = x := by omega
  rw [← hdiff]
  exact hind (Int.toNat (x - x₀))

private lemma inParity_bdry (K : Finset Pt) (p : Pt) :
    inParity (bdry K) p = decide (p ∈ K) := by
  let Ytop : ℤ := max p.2 ((K.sup (fun q => Int.natAbs q.2) : ℕ) + 2)
  have hle : p.2 ≤ Ytop := le_max_left _ _
  have hnotK : ∀ y : ℤ, Ytop ≤ y → (p.1, y) ∉ K := by
    intro y hy hmem
    have h1 : Int.natAbs y ≤ K.sup (fun q => Int.natAbs q.2) :=
      Finset.le_sup (f := fun q : Pt => Int.natAbs q.2) hmem
    have h2 : ((K.sup (fun q => Int.natAbs q.2) : ℕ) : ℤ) + 2 ≤ Ytop := le_max_right _ _
    omega
  have habove : ∀ e ∈ bdry K, e.2.2 < Ytop := by
    intro e he
    have h1 := mem_bdry_iff K e |>.mp he
    rcases e with ⟨b, x, y⟩
    have hex : (x, y) ∈ K ∨ (x, y + 1) ∈ K ∨ (x + 1, y) ∈ K := by
      cases b <;> dsimp only [isBdryEdge] at h1
      · by_cases hxy : (x, y) ∈ K
        · exact Or.inl hxy
        · by_cases hxy1 : (x, y + 1) ∈ K
          · exact Or.inr (Or.inl hxy1)
          · simp [hxy, hxy1] at h1
      · by_cases hxy : (x, y) ∈ K
        · exact Or.inl hxy
        · by_cases hx1y : (x + 1, y) ∈ K
          · exact Or.inr (Or.inr hx1y)
          · simp [hxy, hx1y] at h1
    have h2 : ((K.sup (fun q => Int.natAbs q.2) : ℕ) : ℤ) + 2 ≤ Ytop := le_max_right _ _
    rcases hex with hm | hm | hm
    · have := Finset.le_sup (f := fun q : Pt => Int.natAbs q.2) hm; dsimp only; omega
    · have := Finset.le_sup (f := fun q : Pt => Int.natAbs q.2) hm; dsimp only; omega
    · have := Finset.le_sup (f := fun q : Pt => Int.natAbs q.2) hm; dsimp only; omega
  have hind : ∀ n : ℕ, inParity (bdry K) (p.1, Ytop - (n : ℤ)) = decide ((p.1, Ytop - (n : ℤ)) ∈ K) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, sub_zero]
      rw [inParity_false_of_above (bdry K) habove, decide_eq_false (hnotK Ytop le_rfl)]
    | succ n ih =>
      have hrew : Ytop - ((n + 1 : ℕ) : ℤ) + 1 = Ytop - (n : ℤ) := by push_cast; ring
      have hstep' := inParity_step_y (bdry K) p.1 (Ytop - ((n + 1 : ℕ) : ℤ))
      rw [hrew, ih] at hstep'
      rw [hstep']
      have hb : decide ((false, p.1, Ytop - ((n + 1 : ℕ) : ℤ)) ∈ bdry K) =
          (decide ((p.1, Ytop - ((n + 1 : ℕ) : ℤ)) ∈ K) != decide ((p.1, Ytop - (n : ℤ)) ∈ K)) := by
        have hiff := mem_bdry_iff K (false, p.1, Ytop - ((n + 1 : ℕ) : ℤ))
        dsimp only [isBdryEdge] at hiff
        simp only [hrew] at hiff
        by_cases ha : (p.1, Ytop - ((n + 1 : ℕ) : ℤ)) ∈ K <;>
          by_cases hb' : (p.1, Ytop - (n : ℤ)) ∈ K <;>
          simp only [hiff, ha, hb', decide_true, decide_false, bne_self_eq_false,
            Bool.bne_false, Bool.false_bne, Bool.false_eq_true]
      rw [hb]
      cases decide ((p.1, Ytop - ((n + 1 : ℕ) : ℤ)) ∈ K) <;>
        cases decide ((p.1, Ytop - (n : ℤ)) ∈ K) <;> rfl
  have hpeq : (p.1, Ytop - ((Int.toNat (Ytop - p.2) : ℕ) : ℤ)) = p := by
    ext; rfl; dsimp only; omega
  rw [← hpeq]
  exact hind (Int.toNat (Ytop - p.2))

private lemma inParity_disjoint_union {A B : Finset DEdge} (hdisj : Disjoint A B) (p : Pt) :
    inParity (A ∪ B) p = xor (inParity A p) (inParity B p) := by
  dsimp only [inParity]
  rw [Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
  rcases Nat.mod_two_eq_zero_or_one (A.filter (fun e => e.1 = false ∧ e.2.1 = p.1 ∧ p.2 ≤ e.2.2)).card with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (B.filter (fun e => e.1 = false ∧ e.2.1 = p.1 ∧ p.2 ≤ e.2.2)).card with h2 | h2 <;>
    simp [Nat.add_mod, h1, h2]

private lemma exists_separating_class (K : Finset Pt) {u v : Pt} (hu : u ∈ K) (hv : v ∉ K) :
    ∃ e₀ ∈ bdry K,
      let Γ := (bdry K).filter (fun e => dualRel K e₀ e)
      inParity Γ u ≠ inParity Γ v := by
  have hne : inParity (bdry K) u ≠ inParity (bdry K) v := by
    rw [inParity_bdry, inParity_bdry, decide_eq_true hu, decide_eq_false hv]; decide
  -- Strong induction on S.card for any union of dualRel equivalence classes S ⊆ bdry K
  suffices hgen : ∀ (n : ℕ) (S : Finset DEdge), S.card ≤ n → S ⊆ bdry K →
      (∀ e₁ ∈ S, ∀ e₂ ∈ bdry K, dualRel K e₁ e₂ → e₂ ∈ S) →
      inParity S u ≠ inParity S v →
      ∃ e₀ ∈ bdry K, inParity ((bdry K).filter (fun e => dualRel K e₀ e)) u ≠
        inParity ((bdry K).filter (fun e => dualRel K e₀ e)) v by
    exact hgen (bdry K).card (bdry K) le_rfl subset_rfl (fun _ _ _ he2 _ => he2) hne
  intro n
  induction n with
  | zero =>
    intro S hle _ _ hneq
    have hemp : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    subst hemp; exact absurd rfl hneq
  | succ n ih =>
    intro S hle hsub hclosed hneq
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hneq
      exact hneq rfl
    obtain ⟨e₀, he₀S⟩ := hSne
    have he₀ : e₀ ∈ bdry K := hsub he₀S
    let Γ := (bdry K).filter (fun e => dualRel K e₀ e)
    have hΓsub : Γ ⊆ S := fun e he => hclosed e₀ he₀S e (mem_filter.mp he).1 (mem_filter.mp he).2
    have he₀Γ : e₀ ∈ Γ := mem_filter.mpr ⟨he₀, Relation.ReflTransGen.refl⟩
    by_cases hsep : inParity Γ u ≠ inParity Γ v
    · exact ⟨e₀, he₀, hsep⟩
    · push Not at hsep
      let S' := S \ Γ
      have hcard' : S'.card ≤ n := by
        have hlt : S'.card < S.card :=
          Finset.card_lt_card (Finset.sdiff_ssubset hΓsub ⟨e₀, he₀Γ⟩)
        omega
      have hS_eq : S = Γ ∪ S' := (Finset.union_sdiff_of_subset hΓsub).symm
      have hneq' : inParity S' u ≠ inParity S' v := by
        rw [hS_eq, inParity_disjoint_union disjoint_sdiff, inParity_disjoint_union disjoint_sdiff, hsep] at hneq
        intro heq; apply hneq; rw [heq]
      refine ih S' hcard' (sdiff_subset.trans hsub) ?_ hneq'
      intro e₁ he₁ e₂ he₂ hrel
      refine mem_sdiff.mpr ⟨hclosed e₁ (mem_sdiff.mp he₁).1 e₂ he₂ hrel, fun he₂Γ => ?_⟩
      apply (mem_sdiff.mp he₁).2
      exact mem_filter.mpr ⟨hsub (mem_sdiff.mp he₁).1, (mem_filter.mp he₂Γ).2.trans (dualRel_symm K hrel)⟩

private lemma exists_edge_on_L_path (Γ : Finset DEdge)
    (hev : ∀ v : DVert, Even (Γ.filter (dIncident v)).card)
    {u v : Pt} (hsep : inParity Γ u ≠ inParity Γ v) :
    ∃ e ∈ Γ, (dEdgePts e).1.1 ∈ Set.Icc (min u.1 v.1) (max u.1 v.1) ∧
      (dEdgePts e).2.1 ∈ Set.Icc (min u.1 v.1) (max u.1 v.1) ∧
      (dEdgePts e).1.2 ∈ Set.Icc (min u.2 v.2) (max u.2 v.2) ∧
      (dEdgePts e).2.2 ∈ Set.Icc (min u.2 v.2) (max u.2 v.2) := by
  by_cases h1 : inParity Γ u ≠ inParity Γ (v.1, u.2)
  · -- Horizontal segment between u.1 and v.1 at height u.2
    let a := min u.1 v.1
    let b := max u.1 v.1
    have hdiff : inParity Γ (a, u.2) ≠ inParity Γ (b, u.2) := by
      dsimp only [a, b]
      rcases le_total u.1 v.1 with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]; exact h1
      · rw [min_eq_right hle, max_eq_left hle]; exact h1.symm
    have hex : ∃ t : ℕ, t < Int.toNat (b - a) ∧
        inParity Γ (a + (t : ℤ), u.2) ≠ inParity Γ (a + ((t + 1 : ℕ) : ℤ), u.2) := by
      by_contra hno
      push Not at hno
      have hall : ∀ t : ℕ, t ≤ Int.toNat (b - a) → inParity Γ (a + (t : ℤ), u.2) = inParity Γ (a, u.2) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih => intro ht; rw [← hno t (by omega), ih (by omega)]
      have heq := hall (Int.toNat (b - a)) le_rfl
      have hba : a + ((Int.toNat (b - a) : ℕ) : ℤ) = b := by dsimp only [a, b]; omega
      rw [hba] at heq
      exact hdiff heq.symm
    obtain ⟨t, ht, hne⟩ := hex
    have hstep := inParity_step_x Γ hev (a + (t : ℤ)) u.2
    have hmem : (true, a + (t : ℤ), u.2) ∈ Γ := by
      by_contra hnot
      rw [decide_eq_false hnot, Bool.xor_false] at hstep
      push_cast at hne
      rw [← add_assoc] at hne
      exact hne hstep
    refine ⟨(true, a + (t : ℤ), u.2), hmem, ?_, ?_, ?_, ?_⟩ <;>
      simp only [dEdgePts, Set.mem_Icc] <;> (try dsimp only [a, b]) <;> omega
  · push Not at h1
    have h2 : inParity Γ (v.1, u.2) ≠ inParity Γ v := by rw [← h1]; exact hsep
    let a := min u.2 v.2
    let b := max u.2 v.2
    have hdiff : inParity Γ (v.1, a) ≠ inParity Γ (v.1, b) := by
      dsimp only [a, b]
      rcases le_total u.2 v.2 with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]; exact h2
      · rw [min_eq_right hle, max_eq_left hle]; exact h2.symm
    have hex : ∃ t : ℕ, t < Int.toNat (b - a) ∧
        inParity Γ (v.1, a + (t : ℤ)) ≠ inParity Γ (v.1, a + ((t + 1 : ℕ) : ℤ)) := by
      by_contra hno
      push Not at hno
      have hall : ∀ t : ℕ, t ≤ Int.toNat (b - a) → inParity Γ (v.1, a + (t : ℤ)) = inParity Γ (v.1, a) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih => intro ht; rw [← hno t (by omega), ih (by omega)]
      have heq := hall (Int.toNat (b - a)) le_rfl
      have hba : a + ((Int.toNat (b - a) : ℕ) : ℤ) = b := by dsimp only [a, b]; omega
      rw [hba] at heq
      exact hdiff heq.symm
    obtain ⟨t, ht, hne⟩ := hex
    have hstep := inParity_step_y Γ v.1 (a + (t : ℤ))
    have hmem : (false, v.1, a + (t : ℤ)) ∈ Γ := by
      by_contra hnot
      rw [decide_eq_false hnot, Bool.xor_false] at hstep
      push_cast at hne
      rw [← add_assoc] at hne
      exact hne hstep
    refine ⟨(false, v.1, a + (t : ℤ)), hmem, ?_, ?_, ?_, ?_⟩ <;>
      simp only [dEdgePts, Set.mem_Icc] <;> (try dsimp only [a, b]) <;> omega

private def NoBigBad (M k : ℕ) (ξ : box2 M → Bool) : Prop :=
  ∀ W : Finset Pt, (∀ p ∈ W, ∃ hp : p ∈ box2 M, ξ ⟨p, hp⟩ = false) → IsConnInf W → W.card < k

private def IsTrapped (M k : ℕ) (ξ : box2 M → Bool) (w : Pt) : Prop :=
  (∃ hw : w ∈ box2 M, ξ ⟨w, hw⟩ = false) ∨
  ∃ W : Finset Pt, (∀ p ∈ W, ∃ hp : p ∈ box2 M, ξ ⟨p, hp⟩ = false) ∧
    IsConnInf W ∧ 1 ≤ W.card ∧ W.card < k ∧
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ W.card ∧ (w.1, w.2 + (r : ℤ)) ∈ W

private lemma dual_untrapped_connected {M k : ℕ} (hk : 2 ≤ k) (_hM : 4 * k ≤ M)
    (ξ : box2 M → Bool) (hno : NoBigBad M k ξ)
    {u v : Pt} (huI : u ∈ innerBox M k) (hvI : v ∈ innerBox M k)
    (huU : ¬ IsTrapped M k ξ u) (hvU : ¬ IsTrapped M k ξ v) :
    Relation.ReflTransGen
      (fun a b => (∃ ha : a ∈ box2 M, ξ ⟨a, ha⟩ = true) ∧
        (∃ hb : b ∈ box2 M, ξ ⟨b, hb⟩ = true) ∧ adj1 a b) u v := by
  have hsubI : innerBox M k ⊆ box2 M := by
    intro p hp
    simp only [innerBox, box2, mem_product, mem_Icc] at hp ⊢
    omega
  have huB : u ∈ box2 M := hsubI huI
  have hvB : v ∈ box2 M := hsubI hvI
  have huGood : ξ ⟨u, huB⟩ = true := by
    cases h : ξ ⟨u, huB⟩
    · exact absurd (Or.inl ⟨huB, h⟩) huU
    · rfl
  have hvGood : ξ ⟨v, hvB⟩ = true := by
    cases h : ξ ⟨v, hvB⟩
    · exact absurd (Or.inl ⟨hvB, h⟩) hvU
    · rfl
  let goodRel : Pt → Pt → Prop := fun a b =>
    (∃ ha : a ∈ box2 M, ξ ⟨a, ha⟩ = true) ∧ (∃ hb : b ∈ box2 M, ξ ⟨b, hb⟩ = true) ∧ adj1 a b
  by_contra hnot
  let K : Finset Pt := (box2 M).filter (fun p => Relation.ReflTransGen goodRel u p)
  have huK : u ∈ K := mem_filter.mpr ⟨huB, Relation.ReflTransGen.refl⟩
  have hvK : v ∉ K := fun h => hnot (mem_filter.mp h).2
  have hKsub : K ⊆ box2 M := filter_subset _ _
  have hKgood : ∀ p ∈ K, ∃ hp : p ∈ box2 M, ξ ⟨p, hp⟩ = true := by
    intro p hp
    have hrel := (mem_filter.mp hp).2
    cases hrel with
    | refl => exact ⟨huB, huGood⟩
    | tail _ hstep => exact hstep.2.1
  -- Every boundary edge of K whose outPt lies in box2 M has outPt BAD!
  have hout_bad : ∀ e ∈ bdry K, ∀ hp : outPt K e ∈ box2 M, ξ ⟨outPt K e, hp⟩ = false := by
    intro e he hp
    cases hval : ξ ⟨outPt K e, hp⟩
    · rfl
    · exfalso
      obtain ⟨p, hpK, hadj⟩ := outPt_adj1_in K he
      have hrel : Relation.ReflTransGen goodRel u (outPt K e) :=
        (mem_filter.mp hpK).2.tail ⟨hKgood p hpK, ⟨hp, hval⟩, hadj⟩
      exact outPt_notMem K he (mem_filter.mpr ⟨hp, hrel⟩)
  obtain ⟨e₀, he₀, hsep⟩ := exists_separating_class K huK hvK
  let Γ := (bdry K).filter (fun e => dualRel K e₀ e)
  have hΓ_even : ∀ v' : DVert, Even (Γ.filter (dIncident v')).card := class_even_deg K he₀
  -- Check whether Γ has any edge whose outPt lies outside box2 M
  by_cases hbd : ∃ e_b ∈ Γ, outPt K e_b ∉ box2 M
  · -- Contradict NoBigBad: build an adjInf-chain of BAD points from innerBox M k to near ∂(box2 M)
    obtain ⟨e_b, he_bΓ, he_b_out⟩ := hbd
    obtain ⟨e_in, he_inΓ, hx1, hx2, hy1, hy2⟩ := exists_edge_on_L_path Γ hΓ_even hsep
    have he_in_in : outPt K e_in ∈ innerBox M k := by
      simp only [innerBox, mem_product, mem_Icc] at huI hvI ⊢
      rcases e_in with ⟨b, x, y⟩
      cases b <;> simp only [dEdgePts, Set.mem_Icc] at hx1 hx2 hy1 hy2 <;>
        dsimp only [outPt] <;> split_ifs <;> omega
    have hrel_in_b : dualRel K e_in e_b :=
      (dualRel_symm K (mem_filter.mp he_inΓ).2).trans (mem_filter.mp he_bΓ).2
    -- Extract the last interior edge along a dualStep chain from e_in to e_b
    have hex_chain : ∃ W : Finset Pt, (∀ p ∈ W, ∃ hp : p ∈ box2 M, ξ ⟨p, hp⟩ = false) ∧
        IsConnInf W ∧ outPt K e_in ∈ W ∧
        ∃ p_end ∈ W, ∃ q_out : Pt, q_out ∉ box2 M ∧ |p_end.1 - q_out.1| ≤ 1 ∧ |p_end.2 - q_out.2| ≤ 1 := by
      have hgen2 : ∀ e_end : DEdge, dualRel K e_in e_end →
          (∃ W : Finset Pt, (∀ p ∈ W, ∃ hp : p ∈ box2 M, ξ ⟨p, hp⟩ = false) ∧
            IsConnInf W ∧ outPt K e_in ∈ W ∧
            ∃ p_end ∈ W, ∃ q_out : Pt, q_out ∉ box2 M ∧ |p_end.1 - q_out.1| ≤ 1 ∧ |p_end.2 - q_out.2| ≤ 1) ∨
          (∃ W : Finset Pt, (∀ p ∈ W, ∃ hp : p ∈ box2 M, ξ ⟨p, hp⟩ = false) ∧
            IsConnInf W ∧ outPt K e_in ∈ W ∧ outPt K e_end ∈ W) := by
        intro e_end hrel
        induction hrel with
        | refl =>
          right
          refine ⟨{outPt K e_in}, ?_, ?_, mem_singleton_self _, mem_singleton_self _⟩
          · intro p hp
            rw [mem_singleton.mp hp]
            exact ⟨hsubI he_in_in, hout_bad e_in (mem_filter.mp he_inΓ).1 (hsubI he_in_in)⟩
          · intro a ha b hb
            rw [mem_singleton.mp ha, mem_singleton.mp hb]
        | @tail e₁ e₂ _ hstep ih =>
          rcases ih with hdone | ⟨W, hWbad, hWconn, hinW, he1W⟩
          · exact Or.inl hdone
          · obtain ⟨he1b, he2b, vd, hv1, rfl⟩ := hstep
            have hv2 : dIncident vd (pairAt K vd e₁) := (pairAt_props K vd hv1 he1b).1
            have hnear := outPt_adjInf_of_shared_dVert K hv1 hv2
            by_cases hin2 : outPt K (pairAt K vd e₁) ∈ box2 M
            · right
              refine ⟨insert (outPt K (pairAt K vd e₁)) W, ?_, ?_, mem_insert_of_mem hinW, mem_insert_self _ _⟩
              · intro p hp
                rcases mem_insert.mp hp with rfl | hpW
                · exact ⟨hin2, hout_bad _ he2b hin2⟩
                · exact hWbad p hpW
              · intro a ha b hb
                have hstep_to : ∀ x ∈ insert (outPt K (pairAt K vd e₁)) W,
                    Relation.ReflTransGen
                      (fun p q => p ∈ insert (outPt K (pairAt K vd e₁)) W ∧
                        q ∈ insert (outPt K (pairAt K vd e₁)) W ∧ adjInf p q)
                      (outPt K e₁) x := by
                  intro x hx
                  rcases mem_insert.mp hx with rfl | hxW
                  · rcases hnear with heq | hadj
                    · rw [heq]
                    · exact Relation.ReflTransGen.single ⟨mem_insert_of_mem he1W, mem_insert_self _ _, hadj⟩
                  · exact reflTransGen_mono (fun p q hpq =>
                      ⟨mem_insert_of_mem hpq.1, mem_insert_of_mem hpq.2.1, hpq.2.2⟩)
                      (hWconn _ he1W x hxW)
                have ha' := hstep_to a ha
                have hb' := hstep_to b hb
                exact (reflTransGen_symm (fun p q hpq => ⟨hpq.2.1, hpq.1, adjInf_symm hpq.2.2⟩) ha').trans hb'
            · left
              refine ⟨W, hWbad, hWconn, hinW, outPt K e₁, he1W, outPt K (pairAt K vd e₁), hin2, ?_⟩
              rcases hnear with heq | hadj
              · rw [heq]; simp
              · exact ⟨hadj.2.1, hadj.2.2⟩
      rcases hgen2 e_b hrel_in_b with hdone | ⟨W, hWbad, _, _, hebW⟩
      · exact hdone
      · exact absurd (hWbad _ hebW).1 he_b_out
    obtain ⟨W, hWbad, hWconn, hinW, p_end, hendW, q_out, hqout, hdx, hdy⟩ := hex_chain
    obtain ⟨h1, h2⟩ := coord_diff_le_of_connInf hWconn hinW hendW
    have hWlt : W.card < k := hno W hWbad hWconn
    have hqbox : q_out ∈ box2 M := by
      simp only [innerBox, mem_product, mem_Icc] at he_in_in
      simp only [box2, mem_product, mem_Icc]
      have ha1 := abs_le.mp h1
      have ha2 := abs_le.mp h2
      have hb1 := abs_le.mp hdx
      have hb2 := abs_le.mp hdy
      omega
    exact hqout hqbox
  · -- All edges of Γ have outPt in box2 M, hence BAD!
    push Not at hbd
    let W : Finset Pt := Γ.image (outPt K)
    have hWbad : ∀ p ∈ W, ∃ hp : p ∈ box2 M, ξ ⟨p, hp⟩ = false := by
      intro p hp
      obtain ⟨e, heΓ, rfl⟩ := mem_image.mp hp
      exact ⟨hbd e heΓ, hout_bad e (mem_filter.mp heΓ).1 (hbd e heΓ)⟩
    have hWconn : IsConnInf W := by
      intro p₁ hp₁ p₂ hp₂
      obtain ⟨e₁, he₁Γ, rfl⟩ := mem_image.mp hp₁
      obtain ⟨e₂, he₂Γ, rfl⟩ := mem_image.mp hp₂
      have hrel : dualRel K e₁ e₂ :=
        (dualRel_symm K (mem_filter.mp he₁Γ).2).trans (mem_filter.mp he₂Γ).2
      clear he₂Γ
      induction hrel with
      | refl => exact Relation.ReflTransGen.refl
      | @tail ea eb hea hstep ih =>
        have hebΓ : eb ∈ Γ := mem_filter.mpr ⟨hstep.2.1,
          (mem_filter.mp he₁Γ).2.trans (hea.tail hstep)⟩
        have heaΓ : ea ∈ Γ := mem_filter.mpr ⟨hstep.1, (mem_filter.mp he₁Γ).2.trans hea⟩
        obtain ⟨heab, _, vd, hva, rfl⟩ := hstep
        have hvb := (pairAt_props K vd hva heab).1
        rcases outPt_adjInf_of_shared_dVert K hva hvb with heq | hadj
        · rw [← heq]; exact ih (mem_image_of_mem _ heaΓ)
        · exact (ih (mem_image_of_mem _ heaΓ)).tail ⟨mem_image_of_mem _ heaΓ, mem_image_of_mem _ hebΓ, hadj⟩
    have hWlt : W.card < k := hno W hWbad hWconn
    -- Pick w ∈ {u, v} with inParity Γ w = true
    have hex_w : ∃ w ∈ ({u, v} : Finset Pt), inParity Γ w = true ∧ ¬ IsTrapped M k ξ w := by
      cases hu' : inParity Γ u
      · cases hv' : inParity Γ v
        · exact absurd (hu'.trans hv'.symm) hsep
        · exact ⟨v, by simp, hv', hvU⟩
      · exact ⟨u, by simp, hu', huU⟩
    obtain ⟨w, hwuv, hwin, hwU⟩ := hex_w
    have hwGood : ∃ hw : w ∈ box2 M, ξ ⟨w, hw⟩ = true := by
      simp only [mem_insert, mem_singleton] at hwuv
      rcases hwuv with rfl | rfl
      · exact ⟨huB, huGood⟩
      · exact ⟨hvB, hvGood⟩
    -- Since inParity Γ w = true, Γ has an edge e_up = (false, w.1, y_up) with w.2 ≤ y_up
    have hex_up : ∃ e_up ∈ Γ, e_up.1 = false ∧ e_up.2.1 = w.1 ∧ w.2 ≤ e_up.2.2 := by
      by_contra hno_up
      push Not at hno_up
      have hemp : Γ.filter (fun e => e.1 = false ∧ e.2.1 = w.1 ∧ w.2 ≤ e.2.2) = ∅ := by
        ext e; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro he hb hx; exact not_le.mpr (hno_up e he hb hx)
      simp [inParity, hemp] at hwin
    -- Since inParity Γ w = true, Γ also has an edge e_lo with e_lo.2.2 ≤ w.2
    have hex_lo : ∃ e_lo ∈ Γ, e_lo.2.2 ≤ w.2 := by
      by_contra hno_lo
      push Not at hno_lo
      have hf := inParity_false_of_below Γ hΓ_even (x := w.1) (y := w.2) (fun e he => hno_lo e he)
      rw [hf] at hwin; exact Bool.false_ne_true hwin
    obtain ⟨e_up, he_upΓ, hup_b, hup_x, hup_y⟩ := hex_up
    obtain ⟨e_lo, he_loΓ, hlo_y⟩ := hex_lo
    have hWne : 1 ≤ W.card := Finset.card_pos.mpr ⟨outPt K e_up, mem_image_of_mem _ he_upΓ⟩
    have hup_pt : (outPt K e_up).1 = w.1 ∧ w.2 < (outPt K e_up).2 := by
      rcases e_up with ⟨b, x, y⟩
      simp only at hup_b hup_x hup_y
      subst hup_b hup_x
      have hnotw : outPt K (false, w.1, y) ≠ w := by
        intro heq
        obtain ⟨hpB, hbad⟩ := hWbad (outPt K (false, w.1, y)) (mem_image_of_mem _ he_upΓ)
        obtain ⟨hwB, hwt⟩ := hwGood
        have hsub_eq : (⟨outPt K (false, w.1, y), hpB⟩ : box2 M) = ⟨w, hwB⟩ := Subtype.ext heq
        rw [hsub_eq, hwt] at hbad
        exact Bool.noConfusion hbad
      dsimp only [outPt] at hnotw ⊢
      by_cases hcond : (w.1, y) ∈ K
      · rw [if_pos hcond]; exact ⟨rfl, by omega⟩
      · rw [if_neg hcond] at hnotw ⊢
        refine ⟨rfl, ?_⟩
        by_contra hle
        have hy : y = w.2 := by omega
        exact hnotw (Prod.ext rfl hy)
    have hlo_pt : (outPt K e_lo).2 ≤ w.2 + 1 := by
      rcases e_lo with ⟨b, x, y⟩
      simp only at hlo_y
      cases b <;> dsimp only [outPt] <;> split_ifs <;> omega
    have hdiff := (coord_diff_le_of_connInf hWconn (mem_image_of_mem _ he_upΓ) (mem_image_of_mem _ he_loΓ)).2
    have hr_le : (outPt K e_up).2 - w.2 ≤ (W.card : ℤ) := by
      have ha := abs_le.mp hdiff
      omega
    let r : ℕ := Int.toNat ((outPt K e_up).2 - w.2)
    have hr1 : 1 ≤ r := by dsimp only [r]; omega
    have hr2 : r ≤ W.card := by dsimp only [r]; omega
    have hrmem : (w.1, w.2 + (r : ℤ)) ∈ W := by
      have heq : (w.1, w.2 + (r : ℤ)) = outPt K e_up := by
        ext
        · exact hup_pt.1.symm
        · dsimp only [r]; omega
      rw [heq]; exact mem_image_of_mem _ he_upΓ
    exact hwU (Or.inr ⟨W, hWbad, hWconn, hWne, hWlt, r, hr1, hr2, hrmem⟩)

/-! ## Section 3: 2D Euler-Tour Counting and Slice Probability Bound -/

private def stepInf : Fin 8 → Pt
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | 3 => (0, -1)
  | 4 => (1, 1)
  | 5 => (1, -1)
  | 6 => (-1, 1)
  | 7 => (-1, -1)

private lemma adjInf_iff_exists_stepInf (u v : Pt) :
    adjInf u v ↔ ∃ i : Fin 8, v = (u.1 + (stepInf i).1, u.2 + (stepInf i).2) := by
  constructor
  · rintro ⟨hne, hx, hy⟩
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    have hdx : v.1 - u.1 = -1 ∨ v.1 - u.1 = 0 ∨ v.1 - u.1 = 1 := by omega
    have hdy : v.2 - u.2 = -1 ∨ v.2 - u.2 = 0 ∨ v.2 - u.2 = 1 := by omega
    rcases hdx with h1 | h1 | h1 <;> rcases hdy with h2 | h2 | h2
    · exact ⟨7, Prod.ext (by simp [stepInf]; omega) (by simp [stepInf]; omega)⟩
    · exact ⟨1, Prod.ext (by simp [stepInf]; omega) (by simp [stepInf]; omega)⟩
    · exact ⟨6, Prod.ext (by simp [stepInf]; omega) (by simp [stepInf]; omega)⟩
    · exact ⟨3, Prod.ext (by simp [stepInf]; omega) (by simp [stepInf]; omega)⟩
    · exfalso; exact hne (Prod.ext (by omega) (by omega))
    · exact ⟨2, Prod.ext (by simp [stepInf]; omega) (by simp [stepInf]; omega)⟩
    · exact ⟨5, Prod.ext (by simp [stepInf]; omega) (by simp [stepInf]; omega)⟩
    · exact ⟨0, Prod.ext (by simp [stepInf]; omega) (by simp [stepInf]; omega)⟩
    · exact ⟨4, Prod.ext (by simp [stepInf]; omega) (by simp [stepInf]; omega)⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp only [adjInf, stepInf] <;> refine ⟨?_, by norm_num, by norm_num⟩ <;>
      intro h <;> have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;> dsimp at h1 h2 <;> omega

private def stepInfOpp : Fin 8 → Fin 8
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
  | 4 => 7 | 7 => 4 | 5 => 6 | 6 => 5

private lemma stepInf_add_opp (i : Fin 8) :
    (stepInf i).1 + (stepInf (stepInfOpp i)).1 = 0 ∧
    (stepInf i).2 + (stepInf (stepInfOpp i)).2 = 0 := by
  fin_cases i <;> decide

private def traceWalk : Pt → List (Fin 8) → List Pt
  | p, [] => [p]
  | p, i :: rest => p :: traceWalk (p.1 + (stepInf i).1, p.2 + (stepInf i).2) rest

private lemma traceWalk_ne_nil (p : Pt) (l : List (Fin 8)) : traceWalk p l ≠ [] := by
  cases l <;> simp [traceWalk]

-- General leaf-removal lemma for any finite connected graph on Pt!
private def reachIn (R : Pt → Pt → Prop) (W : Finset Pt) (r₀ : Pt) : ℕ → Pt → Prop
  | 0, x => x = r₀
  | k + 1, x => reachIn R W r₀ k x ∨ ∃ y ∈ W, reachIn R W r₀ k y ∧ R y x

private lemma exists_noncut_vertex {R : Pt → Pt → Prop} (hRsymm : ∀ a b, R a b → R b a)
    {W : Finset Pt} (hW : ∀ u ∈ W, ∀ v ∈ W, Relation.ReflTransGen (fun a b => a ∈ W ∧ b ∈ W ∧ R a b) u v)
    {r₀ : Pt} (hr₀ : r₀ ∈ W) (hcard : 2 ≤ W.card) :
    ∃ u ∈ W, u ≠ r₀ ∧
      (∀ a ∈ W.erase u, ∀ b ∈ W.erase u,
        Relation.ReflTransGen (fun x y => x ∈ W.erase u ∧ y ∈ W.erase u ∧ R x y) a b) ∧
      ∃ v ∈ W.erase u, R v u := by
  have hall_reach : ∀ x ∈ W, ∃ k : ℕ, reachIn R W r₀ k x := by
    intro x hx
    have hrel := hW r₀ hr₀ x hx
    clear hx
    induction hrel with
    | refl => exact ⟨0, rfl⟩
    | @tail y z _ hstep ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, Or.inr ⟨y, hstep.1, hk, hstep.2.2⟩⟩
  let distW : Pt → ℕ := fun x => if hx : x ∈ W then Nat.find (hall_reach x hx) else 0
  have hdist_spec : ∀ x (hx : x ∈ W), reachIn R W r₀ (distW x) x := by
    intro x hx; simp only [distW, dif_pos hx]; exact Nat.find_spec (hall_reach x hx)
  have hdist_min : ∀ x (hx : x ∈ W) k, reachIn R W r₀ k x → distW x ≤ k := by
    intro x hx k hk; simp only [distW, dif_pos hx]; exact Nat.find_min' (hall_reach x hx) hk
  have hdist_r0 : distW r₀ = 0 := Nat.eq_zero_of_le_zero (hdist_min r₀ hr₀ 0 rfl)
  obtain ⟨u, huW, humax⟩ := Finset.exists_max_image W distW ⟨r₀, hr₀⟩
  have hu_ne : u ≠ r₀ := by
    intro heq
    obtain ⟨w, hwW, hwr⟩ := Finset.exists_mem_ne hcard r₀
    have hdw_pos : 0 < distW w := by
      by_contra h0
      have hdw0 : distW w = 0 := by omega
      have hrw := hdist_spec w hwW
      rw [hdw0] at hrw
      exact hwr hrw
    have := humax w hwW
    rw [heq, hdist_r0] at this
    omega
  have hdu_pos : 0 < distW u := by
    by_contra h0
    have hdu0 : distW u = 0 := by omega
    have hru := hdist_spec u huW
    rw [hdu0] at hru
    exact hu_ne hru
  have hreach_erase : ∀ d : ℕ, ∀ x ∈ W, distW x = d → x ≠ u →
      Relation.ReflTransGen (fun a b => a ∈ W.erase u ∧ b ∈ W.erase u ∧ R a b) r₀ x := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x hxW hdx hxu
      cases d with
      | zero =>
        have hrx := hdist_spec x hxW
        rw [hdx] at hrx
        change x = r₀ at hrx
        rw [hrx]
      | succ d =>
        have hrx := hdist_spec x hxW
        rw [hdx] at hrx
        rcases hrx with hprev | ⟨y, hyW, hry, hyx⟩
        · have := hdist_min x hxW d hprev; omega
        · have hdy_le : distW y ≤ d := hdist_min y hyW d hry
          have hy_ne : y ≠ u := by
            intro hyu
            rw [hyu] at hdy_le
            have := humax x hxW
            omega
          have hy_path := ih (distW y) (by omega) y hyW rfl hy_ne
          exact hy_path.tail ⟨mem_erase.mpr ⟨hy_ne, hyW⟩, mem_erase.mpr ⟨hxu, hxW⟩, hyx⟩
  have hex_nbr : ∃ v ∈ W.erase u, R v u := by
    have hru := hdist_spec u huW
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hdu_pos.ne'
    rw [hd] at hru
    rcases hru with hprev | ⟨v, hvW, hrv, hvu⟩
    · have := hdist_min u huW d hprev; omega
    · have hdv_le : distW v ≤ d := hdist_min v hvW d hrv
      have hv_ne : v ≠ u := by intro hvu'; rw [hvu'] at hdv_le; omega
      exact ⟨v, mem_erase.mpr ⟨hv_ne, hvW⟩, hvu⟩
  refine ⟨u, huW, hu_ne, ?_, hex_nbr⟩
  intro a ha b hb
  have haW := mem_of_mem_erase ha
  have hbW := mem_of_mem_erase hb
  have ha_ne := (mem_erase.mp ha).1
  have hb_ne := (mem_erase.mp hb).1
  have hpa := hreach_erase (distW a) a haW rfl ha_ne
  have hpb := hreach_erase (distW b) b hbW rfl hb_ne
  exact (reflTransGen_symm (fun x y h => ⟨h.2.1, h.1, hRsymm x y h.2.2⟩) hpa).trans hpb

private lemma exists_connInf_subset_of_card {W : Finset Pt} (hW : IsConnInf W)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ W.card) :
    ∃ W' ⊆ W, IsConnInf W' ∧ W'.card = s := by
  induction hn : W.card - s using Nat.strong_induction_on generalizing W with
  | h diff ih =>
    by_cases heq : W.card = s
    · exact ⟨W, subset_rfl, hW, heq⟩
    · have hge2 : 2 ≤ W.card := by omega
      obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
      obtain ⟨u, huW, _, hconn', _⟩ := exists_noncut_vertex (fun _ _ => adjInf_symm) hW hr₀ hge2
      have hcard' : (W.erase u).card = W.card - 1 := Finset.card_erase_of_mem huW
      obtain ⟨W', hW'sub, hW'conn, hW'card⟩ := ih ((W.erase u).card - s) (by omega)
        hconn' (by omega) rfl
      exact ⟨W', hW'sub.trans (erase_subset u W), hW'conn, hW'card⟩

private lemma connected_finset_has_euler_walk {W : Finset Pt} (hW : IsConnInf W)
    {r₀ : Pt} (hr₀ : r₀ ∈ W) :
    ∃ l : List (Fin 8), l.length = 2 * (W.card - 1) ∧
      (∀ p ∈ traceWalk r₀ l, p ∈ W) ∧ (∀ p ∈ W, p ∈ traceWalk r₀ l) := by
  induction hn : W.card using Nat.strong_induction_on generalizing W with
  | h n ih =>
    by_cases h1 : n ≤ 1
    · have hW1 : W = {r₀} := by
        have hle : W.card ≤ 1 := by omega
        exact Finset.ext fun x =>
          ⟨fun hx => mem_singleton.mpr (Finset.card_le_one.mp hle x hx r₀ hr₀),
           fun hx => by rw [mem_singleton.mp hx]; exact hr₀⟩
      refine ⟨[], by simp only [List.length_nil]; omega, ?_, ?_⟩
      · intro p hp; simp [traceWalk] at hp; rw [hp]; exact hr₀
      · intro p hp; rw [hW1, mem_singleton] at hp; rw [hp]; simp [traceWalk]
    · have hge2 : 2 ≤ W.card := by omega
      obtain ⟨u, huW, hu_ne, hconn', v, hvW', hvu⟩ :=
        exists_noncut_vertex (fun _ _ => adjInf_symm) hW hr₀ hge2
      have hr₀' : r₀ ∈ W.erase u := mem_erase.mpr ⟨hu_ne.symm, hr₀⟩
      have hcard' : (W.erase u).card = n - 1 := by rw [Finset.card_erase_of_mem huW, hn]
      obtain ⟨l, hllen, hsub, hcov⟩ := ih (n - 1) (by omega) hconn' hr₀' hcard'
      obtain ⟨step, hstep⟩ := (adjInf_iff_exists_stepInf v u).mp hvu
      have hsplit : ∀ (p : Pt) (l : List (Fin 8)), v ∈ traceWalk p l →
          ∃ l₁ l₂ : List (Fin 8), l = l₁ ++ l₂ ∧
            (traceWalk p l₁).getLast (traceWalk_ne_nil p l₁) = v := by
        intro p l
        induction l generalizing p with
        | nil =>
          intro hv; simp [traceWalk] at hv; exact ⟨[], [], rfl, by simp [traceWalk, hv]⟩
        | cons i rest ih' =>
          intro hv
          simp only [traceWalk, List.mem_cons] at hv
          rcases hv with rfl | hv'
          · exact ⟨[], i :: rest, rfl, by simp [traceWalk]⟩
          · obtain ⟨l₁, l₂, heq, hlast⟩ := ih' _ hv'
            refine ⟨i :: l₁, l₂, by simp [heq], ?_⟩
            dsimp only [traceWalk]
            rw [List.getLast_cons (traceWalk_ne_nil _ l₁)]
            exact hlast
      obtain ⟨l₁, l₂, rfl, hlast⟩ := hsplit r₀ l (hcov v hvW')
      let l' := l₁ ++ [step, stepInfOpp step] ++ l₂
      have hwalk_eq : ∀ (a₁ : List (Fin 8)) (p q : Pt),
          (traceWalk p a₁).getLast (traceWalk_ne_nil p a₁) = q →
          ∀ x : Pt, x ∈ traceWalk p (a₁ ++ [step, stepInfOpp step] ++ l₂) ↔
            x ∈ traceWalk p (a₁ ++ l₂) ∨ x = (q.1 + (stepInf step).1, q.2 + (stepInf step).2) := by
        intro a₁
        induction a₁ with
        | nil =>
          intro p q hq x
          simp only [traceWalk, List.getLast_singleton] at hq
          subst hq
          have hopp := stepInf_add_opp step
          have hret : (p.1 + (stepInf step).1 + (stepInf (stepInfOpp step)).1,
              p.2 + (stepInf step).2 + (stepInf (stepInfOpp step)).2) = p := by
            ext <;> omega
          have hp_mem : p ∈ traceWalk p l₂ := by cases l₂ <;> simp [traceWalk]
          simp only [List.nil_append, List.cons_append, traceWalk, hret, List.mem_cons]
          constructor
          · rintro (rfl | h | h)
            · exact Or.inl hp_mem
            · exact Or.inr h
            · exact Or.inl h
          · rintro (h | h)
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
        | cons i rest ih' =>
          intro p q hq x
          dsimp only [traceWalk] at hq
          rw [List.getLast_cons (traceWalk_ne_nil _ rest)] at hq
          simp only [List.cons_append, traceWalk, List.mem_cons]
          have := ih' (p.1 + (stepInf i).1, p.2 + (stepInf i).2) q hq x
          tauto
      refine ⟨l', ?_, ?_, ?_⟩
      · simp only [l', List.length_append, List.length_cons, List.length_nil] at hllen ⊢
        omega
      · intro p hp
        rcases (hwalk_eq l₁ r₀ v hlast p).mp hp with hp' | rfl
        · exact erase_subset u W (hsub p hp')
        · rw [← hstep]; exact huW
      · intro p hp
        by_cases hpu : p = u
        · rw [hwalk_eq l₁ r₀ v hlast]; right; rw [hpu, hstep]
        · rw [hwalk_eq l₁ r₀ v hlast]; left; exact hcov p (mem_erase.mpr ⟨hpu, hp⟩)

private lemma prob_exists_connInf_bad_with_root {M : ℕ} {q' : ℝ} (hq0 : 0 ≤ q') (hq1 : q' ≤ 1)
    (r₀ : Pt) (s : ℕ) (hs : 1 ≤ s) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : box2 M → Bool =>
        ∃ W : Finset Pt, (∀ p ∈ W, ∃ hp : p ∈ box2 M, ξ ⟨p, hp⟩ = false) ∧
          IsConnInf W ∧ r₀ ∈ W ∧ W.card = s),
      prodWeight q' ξ ≤ (64 : ℝ) ^ (s - 1) * (1 - q') ^ s := by
  let Lset := (Finset.univ : Finset (Fin (2 * (s - 1)) → Fin 8))
  let Ewalk : (Fin (2 * (s - 1)) → Fin 8) → (box2 M → Bool) → Prop := fun f ξ =>
    let W := (traceWalk r₀ (List.ofFn f)).toFinset
    W.card = s ∧ ∀ p ∈ W, ∃ hp : p ∈ box2 M, ξ ⟨p, hp⟩ = false
  have himp : ∀ ξ : box2 M → Bool,
      (∃ W : Finset Pt, (∀ p ∈ W, ∃ hp : p ∈ box2 M, ξ ⟨p, hp⟩ = false) ∧
        IsConnInf W ∧ r₀ ∈ W ∧ W.card = s) →
      ∃ f ∈ Lset, Ewalk f ξ := by
    intro ξ ⟨W, hWbad, hWconn, hr₀W, hWcard⟩
    obtain ⟨l, hllen, hsubW, hcovW⟩ := connected_finset_has_euler_walk hWconn hr₀W
    let f : Fin (2 * (s - 1)) → Fin 8 := fun i => l[i.1]'(by omega)
    refine ⟨f, mem_univ _, ?_⟩
    have hl_eq : List.ofFn f = l := by
      apply List.ext_getElem
      · simp [hllen, hWcard]
      · intro i h1 h2; simp [f]
    have hWeq : (traceWalk r₀ (List.ofFn f)).toFinset = W := by
      rw [hl_eq]
      ext p; simp only [List.mem_toFinset]
      exact ⟨hsubW p, hcovW p⟩
    dsimp only [Ewalk]
    rw [hWeq]
    exact ⟨hWcard, hWbad⟩
  refine (prodWeight_union_bound hq0 hq1 Lset _ Ewalk himp).trans ?_
  have heach : ∀ f ∈ Lset,
      ∑ ξ ∈ Finset.univ.filter (Ewalk f), prodWeight q' ξ ≤ (1 - q') ^ s := by
    intro f _
    let W := (traceWalk r₀ (List.ofFn f)).toFinset
    by_cases hok : W.card = s ∧ W ⊆ box2 M
    · let S : Finset (box2 M) := Finset.univ.filter (fun x : box2 M => x.1 ∈ W)
      have hScard : S.card = s := by
        rw [← hok.1]
        refine Finset.card_bij (fun x _ => x.1) (fun x hx => (mem_filter.mp hx).2)
          (fun _ _ _ _ h => Subtype.ext h) (fun p hp => ⟨⟨p, hok.2 hp⟩, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩)
      have hsub' : Finset.univ.filter (Ewalk f) ⊆
          Finset.univ.filter (fun ξ : box2 M → Bool => ∀ x ∈ S, ξ x = false) := by
        intro ξ hξ
        refine mem_filter.mpr ⟨mem_univ _, fun x hx => ?_⟩
        obtain ⟨_, hval⟩ := (mem_filter.mp hξ).2.2 x.1 (mem_filter.mp hx).2
        exact hval
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub'
        (fun ξ _ _ => prodWeight_nonneg hq0 hq1 ξ)).trans ?_
      rw [prodWeight_all_false, hScard]
    · have hemp : Finset.univ.filter (Ewalk f) = ∅ := by
        ext ξ; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, Ewalk]
        rintro ⟨hc, hall⟩
        exact hok ⟨hc, fun p hp => (hall p hp).1⟩
      rw [hemp, Finset.sum_empty]
      exact pow_nonneg (by linarith) s
  calc ∑ f ∈ Lset, ∑ ξ ∈ Finset.univ.filter (Ewalk f), prodWeight q' ξ
      ≤ ∑ _f ∈ Lset, (1 - q') ^ s := Finset.sum_le_sum heach
    _ = (Lset.card : ℝ) * (1 - q') ^ s := by simp
    _ = (64 : ℝ) ^ (s - 1) * (1 - q') ^ s := by
      have hL : Lset.card = 8 ^ (2 * (s - 1)) := by simp [Lset]
      rw [hL, Nat.cast_pow, pow_mul]
      norm_num

private lemma prob_not_NoBigBad {M k : ℕ} (hk : 1 ≤ k) {q' : ℝ} (hq0 : 0 ≤ q') (hq1 : q' ≤ 1)
    (hq' : 1 - q' ≤ 1 / 128) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : box2 M → Bool => ¬ NoBigBad M k ξ), prodWeight q' ξ ≤
      ((M + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k := by
  let Eroot : Pt → (box2 M → Bool) → Prop := fun r₀ ξ =>
    ∃ W : Finset Pt, (∀ p ∈ W, ∃ hp : p ∈ box2 M, ξ ⟨p, hp⟩ = false) ∧
      IsConnInf W ∧ r₀ ∈ W ∧ W.card = k
  have himp : ∀ ξ : box2 M → Bool, ¬ NoBigBad M k ξ → ∃ r₀ ∈ box2 M, Eroot r₀ ξ := by
    intro ξ hnot
    unfold NoBigBad at hnot
    push Not at hnot
    obtain ⟨W, hWbad, hWconn, hWge⟩ := hnot
    obtain ⟨W', hW'sub, hW'conn, hW'card⟩ := exists_connInf_subset_of_card hWconn hk hWge
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by omega : 0 < W'.card)
    exact ⟨r₀, (hWbad r₀ (hW'sub hr₀)).1,
      W', fun p hp => hWbad p (hW'sub hp), hW'conn, hr₀, hW'card⟩
  refine (prodWeight_union_bound hq0 hq1 (box2 M) _ Eroot himp).trans ?_
  have hbox_card : ((box2 M).card : ℝ) = (M + 1 : ℝ) ^ 2 := by
    simp only [box2, Finset.card_product, Int.card_Icc]
    have h1 : Int.toNat ((M : ℤ) + 1 - 0) = M + 1 := by omega
    rw [h1]; push_cast; ring
  calc ∑ r₀ ∈ box2 M, ∑ ξ ∈ Finset.univ.filter (Eroot r₀), prodWeight q' ξ
      ≤ ∑ _r₀ ∈ box2 M, ((64 : ℝ) ^ (k - 1) * (1 - q') ^ k) :=
        Finset.sum_le_sum fun r₀ _ => prob_exists_connInf_bad_with_root hq0 hq1 r₀ k hk
    _ = ((box2 M).card : ℝ) * ((64 : ℝ) ^ (k - 1) * (1 - q') ^ k) := by simp
    _ ≤ ((M + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k := by
      rw [hbox_card]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : (64 : ℝ) ^ (k - 1) ≤ (64 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
      calc (64 : ℝ) ^ (k - 1) * (1 - q') ^ k
          ≤ (64 : ℝ) ^ k * (1 - q') ^ k := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) k)
        _ = (64 * (1 - q')) ^ k := (mul_pow _ _ _).symm
        _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k

private def localBox (M k : ℕ) (w : Pt) : Finset (box2 M) :=
  Finset.univ.filter (fun x : box2 M => |x.1.1 - w.1| ≤ 2 * (k : ℤ) ∧ |x.1.2 - w.2| ≤ 2 * (k : ℤ))

private def IsTrappedLocal (M k : ℕ) (w : Pt) (τ : localBox M k w → Bool) : Prop :=
  (∃ hw : w ∈ box2 M, ∃ hwl : (⟨w, hw⟩ : box2 M) ∈ localBox M k w, τ ⟨⟨w, hw⟩, hwl⟩ = false) ∨
  ∃ W : Finset Pt,
    (∀ p ∈ W, ∃ hp : p ∈ box2 M, ∃ hpl : (⟨p, hp⟩ : box2 M) ∈ localBox M k w, τ ⟨⟨p, hp⟩, hpl⟩ = false) ∧
    IsConnInf W ∧ 1 ≤ W.card ∧ W.card < k ∧
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ W.card ∧ (w.1, w.2 + (r : ℤ)) ∈ W

private lemma isTrapped_iff_local {M k : ℕ} (ξ : box2 M → Bool) (w : Pt) :
    IsTrapped M k ξ w ↔ IsTrappedLocal M k w (fun x : localBox M k w => ξ x.1) := by
  constructor
  · rintro (⟨hw, hval⟩ | ⟨W, hWbad, hWconn, hW1, hWk, r, hr1, hr2, hrmem⟩)
    · left
      have hwl : (⟨w, hw⟩ : box2 M) ∈ localBox M k w := by
        simp only [localBox, mem_filter, mem_univ, true_and, sub_self, abs_zero]
        omega
      exact ⟨hw, hwl, hval⟩
    · right
      refine ⟨W, fun p hp => ?_, hWconn, hW1, hWk, r, hr1, hr2, hrmem⟩
      obtain ⟨hpB, hval⟩ := hWbad p hp
      obtain ⟨h1, h2⟩ := coord_diff_le_of_connInf hWconn hp hrmem
      have hpl : (⟨p, hpB⟩ : box2 M) ∈ localBox M k w := by
        simp only [localBox, mem_filter, mem_univ, true_and]
        have ha1 := abs_le.mp h1
        have ha2 := abs_le.mp h2
        constructor <;> rw [abs_le] <;> constructor <;> omega
      exact ⟨hpB, hpl, hval⟩
  · rintro (⟨hw, _, hval⟩ | ⟨W, hWbad, hWconn, hW1, hWk, r, hr1, hr2, hrmem⟩)
    · exact Or.inl ⟨hw, hval⟩
    · exact Or.inr ⟨W, fun p hp => let ⟨hpB, _, hv⟩ := hWbad p hp; ⟨hpB, hv⟩,
        hWconn, hW1, hWk, r, hr1, hr2, hrmem⟩

private lemma prob_isTrappedLocal_le {M k : ℕ} {q' : ℝ} (hq0 : 0 ≤ q') (hq1 : q' ≤ 1)
    (hq' : 1 - q' ≤ 1 / 10000) (w : Pt) :
    ∑ τ ∈ Finset.univ.filter (IsTrappedLocal M k w), prodWeight q' τ ≤ 1 / 30 := by
  rw [← prodWeight_marginal q' (localBox M k w) (IsTrappedLocal M k w)]
  have hfilt : Finset.univ.filter (fun ξ : box2 M → Bool =>
      IsTrappedLocal M k w (fun x : localBox M k w => ξ x.1)) =
      Finset.univ.filter (fun ξ : box2 M → Bool => IsTrapped M k ξ w) := by
    ext ξ; simp [isTrapped_iff_local]
  rw [hfilt]
  -- Split into w bad (prob ≤ 1 - q') and ∃ s ∈ Ico 1 k, r ∈ Icc 1 s, W of size s containing (w.1, w.2 + r)
  let E0 : (box2 M → Bool) → Prop := fun ξ => ∃ hw : w ∈ box2 M, ξ ⟨w, hw⟩ = false
  let Esr : ℕ → ℕ → (box2 M → Bool) → Prop := fun s r ξ =>
    ∃ W : Finset Pt, (∀ p ∈ W, ∃ hp : p ∈ box2 M, ξ ⟨p, hp⟩ = false) ∧
      IsConnInf W ∧ (w.1, w.2 + (r : ℤ)) ∈ W ∧ W.card = s
  let Es : ℕ → (box2 M → Bool) → Prop := fun s ξ => ∃ r ∈ Finset.Icc 1 s, Esr s r ξ
  let E1 : (box2 M → Bool) → Prop := fun ξ => ∃ s ∈ Finset.Ico 1 k, Es s ξ
  have hsub : Finset.univ.filter (fun ξ : box2 M → Bool => IsTrapped M k ξ w) ⊆
      Finset.univ.filter E0 ∪ Finset.univ.filter E1 := by
    intro ξ hξ
    rcases (mem_filter.mp hξ).2 with h0 | ⟨W, hWbad, hWconn, hW1, hWk, r, hr1, hr2, hrmem⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h0⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, W.card, mem_Ico.mpr ⟨hW1, hWk⟩,
        r, mem_Icc.mpr ⟨hr1, hr2⟩, W, hWbad, hWconn, hrmem, rfl⟩)
  have hP0 : ∑ ξ ∈ Finset.univ.filter E0, prodWeight q' ξ ≤ 1 - q' := by
    by_cases hw : w ∈ box2 M
    · have h1 : Finset.univ.filter E0 = Finset.univ.filter (fun ξ : box2 M → Bool => ∀ x ∈ ({⟨w, hw⟩} : Finset (box2 M)), ξ x = false) := by
        ext ξ; simp [E0, hw]
      rw [h1, prodWeight_all_false]; simp
    · have hemp : Finset.univ.filter E0 = ∅ := by ext ξ; simp [E0, hw]
      rw [hemp, Finset.sum_empty]; linarith
  have hP1 : ∑ ξ ∈ Finset.univ.filter E1, prodWeight q' ξ ≤
      ∑ s ∈ Finset.Ico 1 k, (s : ℝ) * ((64 : ℝ) ^ (s - 1) * (1 - q') ^ s) := by
    refine (prodWeight_union_bound hq0 hq1 (Finset.Ico 1 k) E1 Es (fun _ h => h)).trans
      (Finset.sum_le_sum fun s hs => ?_)
    have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
    refine (prodWeight_union_bound hq0 hq1 (Finset.Icc 1 s) (Es s) (Esr s) (fun _ h => h)).trans ?_
    calc ∑ r ∈ Finset.Icc 1 s, ∑ ξ ∈ Finset.univ.filter (Esr s r), prodWeight q' ξ
        ≤ ∑ _r ∈ Finset.Icc 1 s, ((64 : ℝ) ^ (s - 1) * (1 - q') ^ s) :=
          Finset.sum_le_sum fun r _ => prob_exists_connInf_bad_with_root hq0 hq1 (w.1, w.2 + (r : ℤ)) s hs1
      _ = (s : ℝ) * ((64 : ℝ) ^ (s - 1) * (1 - q') ^ s) := by simp
  have hgeom : ∑ s ∈ Finset.Ico 1 k, (s : ℝ) * ((64 : ℝ) ^ (s - 1) * (1 - q') ^ s) ≤ 1 / 100 := by
    -- Each term s * 64^(s-1) * (1 - q')^s ≤ s * (64 / 10000)^s ≤ (1/100) * (1/2)^s
    have hterm : ∀ s ∈ Finset.Ico 1 k,
        (s : ℝ) * ((64 : ℝ) ^ (s - 1) * (1 - q') ^ s) ≤ (1 / 200 : ℝ) * (1 / 2 : ℝ) ^ (s - 1) := by
      intro s hs
      have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
      have hsr : (s : ℝ) ≤ (2 : ℝ) ^ (s - 1) := by
        have hnat : s ≤ 2 ^ (s - 1) := by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
          simp only [Nat.succ_sub_one]
          exact Nat.lt_two_pow_self
        exact_mod_cast hnat
      have h1 : (1 - q') ^ s = (1 - q') * (1 - q') ^ (s - 1) := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
      rw [h1]
      have h2 : (64 : ℝ) ^ (s - 1) * ((1 - q') * (1 - q') ^ (s - 1)) =
          (1 - q') * (64 * (1 - q')) ^ (s - 1) := by rw [mul_pow]; ring
      rw [h2]
      calc (s : ℝ) * ((1 - q') * (64 * (1 - q')) ^ (s - 1))
          = (1 - q') * ((s : ℝ) * (64 * (1 - q')) ^ (s - 1)) := by ring
        _ ≤ (1 / 10000 : ℝ) * ((2 : ℝ) ^ (s - 1) * (1 / 100 : ℝ) ^ (s - 1)) := by
            refine mul_le_mul hq' ?_ (by positivity) (by norm_num)
            refine mul_le_mul hsr (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity) (by positivity)
        _ = (1 / 10000 : ℝ) * (2 / 100 : ℝ) ^ (s - 1) := by rw [← mul_pow]; ring
        _ ≤ (1 / 200 : ℝ) * (1 / 2 : ℝ) ^ (s - 1) := by
            refine mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
              (by positivity) (by norm_num)
    calc ∑ s ∈ Finset.Ico 1 k, (s : ℝ) * ((64 : ℝ) ^ (s - 1) * (1 - q') ^ s)
        ≤ ∑ s ∈ Finset.Ico 1 k, (1 / 200 : ℝ) * (1 / 2 : ℝ) ^ (s - 1) := Finset.sum_le_sum hterm
      _ = (1 / 200 : ℝ) * ∑ s ∈ Finset.Ico 1 k, (1 / 2 : ℝ) ^ (s - 1) := by rw [← Finset.mul_sum]
      _ ≤ (1 / 200 : ℝ) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hsum_le : ∀ n : ℕ, ∑ s ∈ Finset.Ico 1 n, (1 / 2 : ℝ) ^ (s - 1) ≤ 2 := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            by_cases hn : n = 0
            · subst hn; simp
            · have hrew : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
                ext x; simp only [mem_Ico, mem_insert]; omega
              have hnot : n ∉ Finset.Ico 1 n := by simp
              -- Exact formula: ∑_{j=0}^{m-1} (1/2)^j = 2 - 2*(1/2)^m ≤ 2
              have hgeom_exact : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ m := by
                intro m
                induction m with
                | zero => simp
                | succ m ihm => rw [Finset.sum_range_succ, ihm, pow_succ]; ring
              have hbij : ∑ s ∈ Finset.Ico 1 (n + 1), (1 / 2 : ℝ) ^ (s - 1) =
                  ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j := by
                refine Finset.sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
                · intro s hs; simp only [mem_Ico, mem_range] at hs ⊢; omega
                · intro s₁ hs₁ s₂ hs₂ h; simp only [mem_Ico] at hs₁ hs₂; omega
                · intro j hj; exact ⟨j + 1, by simp only [mem_Ico, mem_range] at hj ⊢; omega, by omega⟩
                · intro _ _; rfl
              rw [hbij, hgeom_exact]
              have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ n := by positivity
              linarith
        exact hsum_le k
      _ = 1 / 100 := by norm_num
  have hunion : ∑ ξ ∈ Finset.univ.filter (fun ξ : box2 M → Bool => IsTrapped M k ξ w), prodWeight q' ξ ≤
      ∑ ξ ∈ Finset.univ.filter E0, prodWeight q' ξ + ∑ ξ ∈ Finset.univ.filter E1, prodWeight q' ξ := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ξ _ _ => prodWeight_nonneg hq0 hq1 ξ)).trans ?_
    exact finset_sum_union_le (prodWeight_nonneg hq0 hq1) _ _
  linarith

-- Define the GOOD-slice event on box2 M
private def SliceGood (M k : ℕ) (ξ : box2 M → Bool) : Prop :=
  NoBigBad M k ξ ∧
  4 * ((innerBox M k).filter (fun w => IsTrapped M k ξ w)).card < (innerBox M k).card

private lemma prob_not_SliceGood {M k : ℕ} (hk : 2 ≤ k) (hM : 16 * k + 16 ≤ M)
    {q' : ℝ} (hq0 : 0 ≤ q') (hq1 : q' ≤ 1) (hq' : 1 - q' ≤ 1 / 10000) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : box2 M → Bool => ¬ SliceGood M k ξ), prodWeight q' ξ ≤
      ((M + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k +
      ((4 * k + 1 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ ((M - 4 * k) / (4 * k + 1)) := by
  let step : ℕ := 4 * k + 1
  have hstep_pos : 0 < step := by omega
  let L : ℕ := M - 4 * k
  -- Residue class c = (c₁, c₂) ∈ Fin step × Fin step inside innerBox M k
  let cls : Fin step × Fin step → Finset Pt := fun c =>
    (innerBox M k).filter (fun w =>
      Int.toNat (w.1 - 2 * (k : ℤ)) % step = c.1.1 ∧
      Int.toNat (w.2 - 2 * (k : ℤ)) % step = c.2.1)
  have hcls_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin step × Fin step)) cls := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w h1 h2
    have h1' := (mem_filter.mp h1).2
    have h2' := (mem_filter.mp h2).2
    apply hne
    exact Prod.ext (Fin.ext (h1'.1.symm.trans h2'.1)) (Fin.ext (h1'.2.symm.trans h2'.2))
  have hcls_cover : (Finset.univ : Finset (Fin step × Fin step)).biUnion cls = innerBox M k := by
    ext w
    simp only [mem_biUnion, mem_univ, true_and, cls, mem_filter]
    constructor
    · rintro ⟨_, hw, _⟩; exact hw
    · intro hw
      refine ⟨(⟨Int.toNat (w.1 - 2 * (k : ℤ)) % step, Nat.mod_lt _ hstep_pos⟩,
        ⟨Int.toNat (w.2 - 2 * (k : ℤ)) % step, Nat.mod_lt _ hstep_pos⟩), hw, rfl, rfl⟩
  -- Each class has size ≥ (L / step)^2 ≥ L / step
  have hcls_card : ∀ c : Fin step × Fin step, L / step ≤ (cls c).card := by
    intro c
    let Q : ℕ := L / step
    have hQpos : 1 ≤ Q := Nat.div_pos (by omega) hstep_pos
    let f : Fin Q → Pt := fun t =>
      (2 * (k : ℤ) + (t.1 * step + c.1.1 : ℕ), 2 * (k : ℤ) + (c.2.1 : ℕ))
    have hf_mem : ∀ t : Fin Q, f t ∈ cls c := by
      intro t
      have h1 : t.1 * step + c.1.1 ≤ L := by
        have ht1 : t.1 + 1 ≤ Q := t.2
        have hQmul : Q * step ≤ L := Nat.div_mul_le_self L step
        nlinarith [c.1.2]
      have h2 : c.2.1 ≤ L := by
        have hQmul : 1 * step ≤ L := (Nat.mul_le_mul_right step hQpos).trans (Nat.div_mul_le_self L step)
        omega
      refine mem_filter.mpr ⟨?_, ?_, ?_⟩
      · simp only [innerBox, mem_product, mem_Icc, f]; omega
      · dsimp only [f]
        have heq : Int.toNat (2 * (k : ℤ) + ((t.1 * step + c.1.1 : ℕ) : ℤ) - 2 * (k : ℤ)) =
            t.1 * step + c.1.1 := by omega
        rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.1.2]
      · dsimp only [f]
        have heq : Int.toNat (2 * (k : ℤ) + ((c.2.1 : ℕ) : ℤ) - 2 * (k : ℤ)) = c.2.1 := by omega
        rw [heq, Nat.mod_eq_of_lt c.2.2]
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ h
      have hx := congrArg Prod.fst h
      dsimp only [f] at hx
      have hnat : t₁.1 * step + c.1.1 = t₂.1 * step + c.1.1 := by omega
      have hmul : t₁.1 * step = t₂.1 * step := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hstep_pos hmul)
    calc L / step = Fintype.card (Fin Q) := by simp [Q]
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (cls c).card := Finset.card_le_card (fun p hp => by
          obtain ⟨t, _, rfl⟩ := mem_image.mp hp; exact hf_mem t)
  -- Within each class c, the localBoxes are pairwise disjoint!
  have hlocal_disj : ∀ c : Fin step × Fin step,
      Set.PairwiseDisjoint (cls c : Set Pt) (localBox M k) := by
    intro c w₁ hw₁ w₂ hw₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := (mem_filter.mp hx₁).2
    have h2 := (mem_filter.mp hx₂).2
    have hc1 := (mem_filter.mp hw₁).2
    have hc2 := (mem_filter.mp hw₂).2
    have hi1 := (mem_filter.mp hw₁).1
    have hi2 := (mem_filter.mp hw₂).1
    simp only [innerBox, mem_product, mem_Icc] at hi1 hi2
    have hdx : |w₁.1 - w₂.1| ≤ 4 * (k : ℤ) := by
      have ha1 := abs_le.mp h1.1; have ha2 := abs_le.mp h2.1
      rw [abs_le]; constructor <;> omega
    have hdy : |w₁.2 - w₂.2| ≤ 4 * (k : ℤ) := by
      have ha1 := abs_le.mp h1.2; have ha2 := abs_le.mp h2.2
      rw [abs_le]; constructor <;> omega
    have hmodx : w₁.1 = w₂.1 := by
      let a₁ := Int.toNat (w₁.1 - 2 * (k : ℤ))
      let a₂ := Int.toNat (w₂.1 - 2 * (k : ℤ))
      have hm : a₁ % step = a₂ % step := hc1.1.trans hc2.1.symm
      have hd : |((a₁ : ℤ) - (a₂ : ℤ))| < (step : ℤ) := by
        dsimp only [a₁, a₂, step]; have := abs_le.mp hdx; rw [abs_lt]; constructor <;> omega
      have hdiv : (step : ℤ) ∣ (a₁ : ℤ) - (a₂ : ℤ) := by
        have h1' : (a₁ : ℤ) % (step : ℤ) = (a₂ : ℤ) % (step : ℤ) := by exact_mod_cast hm
        exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h1', sub_self, Int.zero_emod])
      obtain ⟨t, ht⟩ := hdiv
      have ht0 : t = 0 := by
        have := abs_lt.mp hd
        by_contra htn
        have : (step : ℤ) ≤ |(step : ℤ) * t| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast hstep_pos : (0 : ℤ) < step)]
          have : (1 : ℤ) ≤ |t| := Int.one_le_abs htn
          nlinarith
        rw [← ht] at this
        omega
      rw [ht0, mul_zero] at ht
      have haeq : a₁ = a₂ := by omega
      dsimp only [a₁, a₂] at haeq; omega
    have hmody : w₁.2 = w₂.2 := by
      let a₁ := Int.toNat (w₁.2 - 2 * (k : ℤ))
      let a₂ := Int.toNat (w₂.2 - 2 * (k : ℤ))
      have hm : a₁ % step = a₂ % step := hc1.2.trans hc2.2.symm
      have hd : |((a₁ : ℤ) - (a₂ : ℤ))| < (step : ℤ) := by
        dsimp only [a₁, a₂, step]; have := abs_le.mp hdy; rw [abs_lt]; constructor <;> omega
      have hdiv : (step : ℤ) ∣ (a₁ : ℤ) - (a₂ : ℤ) := by
        have h1' : (a₁ : ℤ) % (step : ℤ) = (a₂ : ℤ) % (step : ℤ) := by exact_mod_cast hm
        exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h1', sub_self, Int.zero_emod])
      obtain ⟨t, ht⟩ := hdiv
      have ht0 : t = 0 := by
        have := abs_lt.mp hd
        by_contra htn
        have : (step : ℤ) ≤ |(step : ℤ) * t| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast hstep_pos : (0 : ℤ) < step)]
          have : (1 : ℤ) ≤ |t| := Int.one_le_abs htn
          nlinarith
        rw [← ht] at this
        omega
      rw [ht0, mul_zero] at ht
      have haeq : a₁ = a₂ := by omega
      dsimp only [a₁, a₂] at haeq; omega
    exact hne (Prod.ext hmodx hmody)
  let Ecls : (Fin step × Fin step) → (box2 M → Bool) → Prop := fun c ξ =>
    (cls c).card ≤ 4 * ((cls c).filter (fun w => IsTrappedLocal M k w (fun x : localBox M k w => ξ x.1))).card
  have hsub : Finset.univ.filter (fun ξ : box2 M → Bool => ¬ SliceGood M k ξ) ⊆
      Finset.univ.filter (fun ξ : box2 M → Bool => ¬ NoBigBad M k ξ) ∪
      Finset.univ.filter (fun ξ : box2 M → Bool =>
        ∃ c ∈ (Finset.univ : Finset (Fin step × Fin step)), Ecls c ξ) := by
    intro ξ hξ
    have hnot := (mem_filter.mp hξ).2
    unfold SliceGood at hnot
    by_cases hnb : NoBigBad M k ξ
    · apply mem_union_right
      have hge : (innerBox M k).card ≤ 4 * ((innerBox M k).filter (fun w => IsTrapped M k ξ w)).card := by
        by_contra hlt; exact hnot ⟨hnb, by omega⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hall
      push Not at hall
      have hsum_trapped : ((innerBox M k).filter (fun w => IsTrapped M k ξ w)).card =
          ∑ c : Fin step × Fin step, ((cls c).filter (fun w => IsTrapped M k ξ w)).card := by
        conv_lhs => rw [← hcls_cover]
        rw [Finset.filter_biUnion, Finset.card_biUnion]
        intro c₁ _ c₂ _ hne
        exact (hcls_disj (mem_univ c₁) (mem_univ c₂) hne).mono (filter_subset _ _) (filter_subset _ _)
      have hsum_cls : (innerBox M k).card = ∑ c : Fin step × Fin step, (cls c).card := by
        conv_lhs => rw [← hcls_cover]
        exact Finset.card_biUnion (fun c₁ _ c₂ _ hne => hcls_disj (mem_univ c₁) (mem_univ c₂) hne)
      have hlt_all : ∀ c : Fin step × Fin step,
          4 * ((cls c).filter (fun w => IsTrapped M k ξ w)).card < (cls c).card := by
        intro c
        have hc := hall c (mem_univ c)
        dsimp only [Ecls] at hc
        have hfeq : (cls c).filter (fun w => IsTrapped M k ξ w) =
            (cls c).filter (fun w => IsTrappedLocal M k w (fun x : localBox M k w => ξ x.1)) := by
          ext w; simp [isTrapped_iff_local]
        rw [hfeq]; omega
      have hstrict : 4 * ∑ c : Fin step × Fin step, ((cls c).filter (fun w => IsTrapped M k ξ w)).card <
          ∑ c : Fin step × Fin step, (cls c).card := by
        rw [Finset.mul_sum]
        exact Finset.sum_lt_sum_of_nonempty
          ⟨(⟨0, hstep_pos⟩, ⟨0, hstep_pos⟩), mem_univ _⟩ (fun c _ => hlt_all c)
      rw [← hsum_trapped, ← hsum_cls] at hstrict
      omega
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hnb⟩)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ξ _ _ => prodWeight_nonneg hq0 hq1 ξ)).trans ?_
  refine (finset_sum_union_le (prodWeight_nonneg hq0 hq1) _ _).trans ?_
  refine add_le_add (prob_not_NoBigBad (by omega) hq0 hq1 (by linarith)) ?_
  refine (prodWeight_union_bound hq0 hq1 (Finset.univ : Finset (Fin step × Fin step)) _ Ecls (fun _ h => h)).trans ?_
  calc ∑ c : Fin step × Fin step, ∑ ξ ∈ Finset.univ.filter (Ecls c), prodWeight q' ξ
      ≤ ∑ c : Fin step × Fin step, (3 / 4 : ℝ) ^ (cls c).card := by
        refine Finset.sum_le_sum fun c _ => ?_
        have hfeq : Finset.univ.filter (Ecls c) =
            Finset.univ.filter (fun ξ : box2 M → Bool =>
              (cls c).card ≤ 4 * ((cls c).filter (fun w => IsTrappedLocal M k w (fun x : localBox M k w => ξ x.1))).card) := by
          ext ξ; simp [Ecls]
        rw [hfeq]
        exact chernoff_indep hq0 hq1 le_rfl (cls c) (localBox M k) (hlocal_disj c)
          (IsTrappedLocal M k) (fun w _ => prob_isTrappedLocal_le hq0 hq1 hq' w)
    _ ≤ ∑ _c : Fin step × Fin step, (3 / 4 : ℝ) ^ (L / step) :=
        Finset.sum_le_sum fun c _ =>
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (hcls_card c)
    _ = ((4 * k + 1 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ (L / step) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, step]
        push_cast; ring

/-! ## Section 4: 2D `2 × 2` Blow-up Cycle and Longer-Arc Extraction -/

private def block2 (v : Pt) : Finset Pt :=
  {(2 * v.1, 2 * v.2), (2 * v.1 + 1, 2 * v.2), (2 * v.1 + 1, 2 * v.2 + 1), (2 * v.1, 2 * v.2 + 1)}

private lemma block2_card (v : Pt) : (block2 v).card = 4 := by
  dsimp only [block2]
  rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]

private lemma block2_disjoint {u v : Pt} (h : u ≠ v) : Disjoint (block2 u) (block2 v) := by
  rw [Finset.disjoint_left]
  intro p hu hv
  simp only [block2, mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with h' | h' | h' | h' <;>
    exact h (Prod.ext (by have := congrArg Prod.fst h'; dsimp at this; omega)
      (by have := congrArg Prod.snd h'; dsimp at this; omega))

private def dirStep : Fin 4 → Pt
  | 0 => (0, -1)  -- South
  | 1 => (1, 0)   -- East
  | 2 => (0, 1)   -- North
  | 3 => (-1, 0)  -- West

private def dirOpp : Fin 4 → Fin 4
  | 0 => 2 | 2 => 0 | 1 => 3 | 3 => 1

private def sideEdge (v : Pt) : Fin 4 → Pt × Pt
  | 0 => ((2 * v.1, 2 * v.2), (2 * v.1 + 1, 2 * v.2))           -- South
  | 1 => ((2 * v.1 + 1, 2 * v.2), (2 * v.1 + 1, 2 * v.2 + 1))   -- East
  | 2 => ((2 * v.1 + 1, 2 * v.2 + 1), (2 * v.1, 2 * v.2 + 1))   -- North
  | 3 => ((2 * v.1, 2 * v.2 + 1), (2 * v.1, 2 * v.2))           -- West

private lemma adj1_iff_dirStep (u v : Pt) :
    adj1 u v ↔ ∃ dir : Fin 4, v = (u.1 + (dirStep dir).1, u.2 + (dirStep dir).2) := by
  constructor
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hy with h | h
      · exact ⟨0, Prod.ext (by simp [dirStep]; omega) (by simp [dirStep]; omega)⟩
      · exact ⟨2, Prod.ext (by simp [dirStep]; omega) (by simp [dirStep]; omega)⟩
    · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hx with h | h
      · exact ⟨3, Prod.ext (by simp [dirStep]; omega) (by simp [dirStep]; omega)⟩
      · exact ⟨1, Prod.ext (by simp [dirStep]; omega) (by simp [dirStep]; omega)⟩
  · rintro ⟨dir, rfl⟩
    fin_cases dir <;> simp [adj1, dirStep]

private lemma sideEdge_bridge (v : Pt) (dir : Fin 4) :
    let u : Pt := (v.1 + (dirStep dir).1, v.2 + (dirStep dir).2)
    adj1 (sideEdge v dir).1 (sideEdge u (dirOpp dir)).2 ∧
    adj1 (sideEdge v dir).2 (sideEdge u (dirOpp dir)).1 := by
  fin_cases dir <;> dsimp only [dirStep, dirOpp, sideEdge, adj1]
  · exact ⟨Or.inl ⟨by ring, by ring_nf; norm_num⟩, Or.inl ⟨by ring, by ring_nf; norm_num⟩⟩
  · exact ⟨Or.inr ⟨by ring, by ring_nf; norm_num⟩, Or.inr ⟨by ring, by ring_nf; norm_num⟩⟩
  · exact ⟨Or.inl ⟨by ring, by ring_nf; norm_num⟩, Or.inl ⟨by ring, by ring_nf; norm_num⟩⟩
  · exact ⟨Or.inr ⟨by ring, by ring_nf; norm_num⟩, Or.inr ⟨by ring, by ring_nf; norm_num⟩⟩

private def IsCyclicWalk (C : List Pt) : Prop :=
  C.Nodup ∧ 4 ≤ C.length ∧
  ∀ i : ℕ, (hi : i < C.length) → adj1 C[i] (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))

private def HasUndirEdge (C : List Pt) (a b : Pt) : Prop :=
  ∃ i : ℕ, i < C.length ∧
    ((C[i]? = some a ∧ C[(i + 1) % C.length]? = some b) ∨
     (C[i]? = some b ∧ C[(i + 1) % C.length]? = some a))

private lemma rotate_preserves_cyclic {C : List Pt} (hC : IsCyclicWalk C) (r : ℕ) :
    IsCyclicWalk (C.rotate r) ∧
      (∀ p, p ∈ C.rotate r ↔ p ∈ C) ∧
      (∀ a b, HasUndirEdge (C.rotate r) a b ↔ HasUndirEdge C a b) := by
  obtain ⟨hnd, hlen, hadj⟩ := hC
  have hpos : 0 < C.length := by omega
  have hget : ∀ i : ℕ, (hi : i < (C.rotate r).length) →
      (C.rotate r)[i] = C[(i + r) % C.length]'(Nat.mod_lt _ hpos) := by
    intro i hi
    exact List.getElem_rotate C r i hi
  have hget? : ∀ i : ℕ, i < C.length →
      (C.rotate r)[i]? = C[(i + r) % C.length]? := by
    intro i hi
    have hi' : i < (C.rotate r).length := by rw [List.length_rotate]; exact hi
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (Nat.mod_lt _ hpos), hget i hi']
  refine ⟨⟨List.nodup_rotate.mpr hnd, by simpa using hlen, ?_⟩,
    fun p => List.mem_rotate, ?_⟩
  · intro i hi
    have hi' : i < C.length := by simpa using hi
    rw [hget i hi, hget ((i + 1) % (C.rotate r).length) (Nat.mod_lt _ (by simpa using hpos))]
    have hmod : ((i + 1) % (C.rotate r).length + r) % C.length = ((i + r) % C.length + 1) % C.length := by
      rw [List.length_rotate, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((i + r) % C.length), Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    convert hadj ((i + r) % C.length) (Nat.mod_lt _ hpos) using 2
  · intro a b
    constructor
    · rintro ⟨i, hi, hpair⟩
      have hi' : i < C.length := by simpa using hi
      rw [List.length_rotate] at hpair
      rw [hget? i hi', hget? ((i + 1) % C.length) (Nat.mod_lt _ hpos)] at hpair
      have hmod : ((i + 1) % C.length + r) % C.length = ((i + r) % C.length + 1) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((i + r) % C.length), Nat.mod_mod,
          ← Nat.add_mod]
        congr 1; omega
      rw [hmod] at hpair
      exact ⟨(i + r) % C.length, Nat.mod_lt _ hpos, hpair⟩
    · rintro ⟨i, hi, hpair⟩
      let i' := (i + (C.length - r % C.length)) % C.length
      have hi' : i' < C.length := Nat.mod_lt _ hpos
      refine ⟨i', by rw [List.length_rotate]; exact hi', ?_⟩
      rw [List.length_rotate, hget? i' hi', hget? ((i' + 1) % C.length) (Nat.mod_lt _ hpos)]
      have hback : (i' + r) % C.length = i := by
        dsimp only [i']
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hle : r % C.length ≤ C.length := (Nat.mod_lt r hpos).le
        have hsum : i + (C.length - r % C.length) + r = i + C.length + (r / C.length) * C.length := by
          have hdm := Nat.div_add_mod r C.length
          rw [mul_comm] at hdm
          omega
        rw [hsum, show i + C.length + r / C.length * C.length = i + (1 + r / C.length) * C.length by ring,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      have hback1 : ((i' + 1) % C.length + r) % C.length = (i + 1) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i' + 1 + r = (i' + r) + 1 by omega, Nat.add_mod (i' + r), hback,
          Nat.add_mod i 1, Nat.mod_eq_of_lt hi]
      rw [hback, hback1]
      exact hpair

private lemma reverse_preserves_cyclic {C : List Pt} (hC : IsCyclicWalk C) :
    IsCyclicWalk C.reverse ∧
      (∀ p, p ∈ C.reverse ↔ p ∈ C) ∧
      (∀ a b, HasUndirEdge C.reverse a b ↔ HasUndirEdge C a b) := by
  obtain ⟨hnd, hlen, hadj⟩ := hC
  have hpos : 0 < C.length := by omega
  refine ⟨⟨List.nodup_reverse.mpr hnd, by simpa using hlen, ?_⟩,
    fun p => List.mem_reverse, ?_⟩
  · intro i hi
    have hi' : i < C.length := by simpa using hi
    rw [List.getElem_reverse, List.getElem_reverse]
    by_cases hlast : i + 1 < C.length
    · have hstep := hadj (C.length - 1 - (i + 1)) (by omega)
      have hsym := adj1_symm hstep
      convert hsym using 2
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [List.length_reverse]
        rw [Nat.mod_eq_of_lt hlast]
    · have hi_eq : i = C.length - 1 := by omega
      have hstep := hadj (C.length - 1) (by omega)
      have hsym := adj1_symm hstep
      convert hsym using 2
      · simp only [hi_eq]
        rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]; omega
      · simp only [List.length_reverse, hi_eq]
        rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]; omega
  · intro a b
    have hdir : ∀ (L : List Pt), 4 ≤ L.length → HasUndirEdge L a b → HasUndirEdge L.reverse a b := by
      intro L hL ⟨i, hi, hpair⟩
      have hrev? : ∀ k : ℕ, k < L.length → L.reverse[k]? = L[L.length - 1 - k]? := by
        intro k hk
        rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hk),
          List.getElem?_eq_getElem (by omega), List.getElem_reverse]
      by_cases hlast : i + 1 < L.length
      · rw [Nat.mod_eq_of_lt hlast] at hpair
        let k := L.length - 1 - (i + 1)
        have hk : k < L.length := by omega
        refine ⟨k, by rw [List.length_reverse]; exact hk, ?_⟩
        rw [List.length_reverse, hrev? k hk, hrev? ((k + 1) % L.length) (Nat.mod_lt _ (by omega))]
        rw [show (k + 1) % L.length = L.length - 1 - i by rw [Nat.mod_eq_of_lt (by omega)]; omega,
          show L.length - 1 - k = i + 1 by omega,
          show L.length - 1 - (L.length - 1 - i) = i by omega]
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      · have hi_eq : i = L.length - 1 := by omega
        have hmod : (i + 1) % L.length = 0 := by rw [hi_eq, show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
        rw [hmod, hi_eq] at hpair
        refine ⟨L.length - 1, by rw [List.length_reverse]; omega, ?_⟩
        rw [List.length_reverse, hrev? (L.length - 1) (by omega),
          hrev? ((L.length - 1 + 1) % L.length) (Nat.mod_lt _ (by omega))]
        rw [show (L.length - 1 + 1) % L.length = 0 by rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self],
          Nat.sub_self, Nat.sub_zero]
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
    exact ⟨fun h => by simpa using hdir C.reverse (by simpa using hlen) h, hdir C hlen⟩

-- Orient a cyclic walk C containing undirected edge (a, b) so that b is first and a is last!
private lemma orient_edge_wrap {C : List Pt} (hC : IsCyclicWalk C) {a b : Pt}
    (he : HasUndirEdge C a b) :
    ∃ C' : List Pt, ∃ hC' : IsCyclicWalk C', C'.length = C.length ∧
      (∀ p, p ∈ C' ↔ p ∈ C) ∧
      (∀ x y, HasUndirEdge C' x y ↔ HasUndirEdge C x y) ∧
      C'[0]'(by have := hC'.2.1; omega) = b ∧
      C'[C'.length - 1]'(by have := hC'.2.1; omega) = a := by
  obtain ⟨i, hi, hpair⟩ := he
  have hpos : 0 < C.length := by have := hC.2.1; omega
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (Nat.mod_lt _ hpos)] at hpair
  simp only [Option.some.injEq] at hpair
  rcases hpair with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · -- C[i] = a, C[(i+1)%len] = b -> rotate by (i + 1)!
    let C' := C.rotate (i + 1)
    obtain ⟨hC', hmem, hedge⟩ := rotate_preserves_cyclic hC (i + 1)
    refine ⟨C', hC', List.length_rotate C _, hmem, hedge, ?_, ?_⟩
    · rw [List.getElem_rotate]; simpa using hb
    · rw [List.getElem_rotate]
      convert ha using 2
      rw [List.length_rotate, show C.length - 1 + (i + 1) = i + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · -- C[i] = b, C[(i+1)%len] = a -> reverse first, then C.reverse has (a, b) in forward order!
    obtain ⟨hCr, hmemr, hedgr⟩ := reverse_preserves_cyclic hC
    have hfwd : ∃ j : ℕ, ∃ hj : j < C.reverse.length,
        C.reverse[j] = a ∧ C.reverse[(j + 1) % C.reverse.length]'(Nat.mod_lt _ (by simp; omega)) = b := by
      by_cases hlast : i + 1 < C.length
      · let j := C.length - 1 - (i + 1)
        refine ⟨j, by rw [List.length_reverse]; omega, ?_, ?_⟩
        · rw [List.getElem_reverse]
          convert ha using 2
          rw [Nat.mod_eq_of_lt hlast]; omega
        · rw [List.getElem_reverse]
          convert hb using 2
          rw [List.length_reverse, Nat.mod_eq_of_lt (by omega)]; omega
      · have hi_eq : i = C.length - 1 := by omega
        refine ⟨C.length - 1, by rw [List.length_reverse]; omega, ?_, ?_⟩
        · rw [List.getElem_reverse]
          convert ha using 2
          rw [hi_eq, show C.length - 1 + 1 = C.length by omega, Nat.mod_self]; omega
        · rw [List.getElem_reverse]
          convert hb using 2
          rw [List.length_reverse, show (C.length - 1 + 1) % C.length = 0 by
            rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]]; omega
    obtain ⟨j, hj, hja, hjb⟩ := hfwd
    let C' := C.reverse.rotate (j + 1)
    obtain ⟨hC', hmem', hedge'⟩ := rotate_preserves_cyclic hCr (j + 1)
    refine ⟨C', hC', by simp [C'], fun p => (hmem' p).trans (hmemr p),
      fun x y => (hedge' x y).trans (hedgr x y), ?_, ?_⟩
    · rw [List.getElem_rotate]; simpa using hjb
    · rw [List.getElem_rotate]
      convert hja using 2
      rw [List.length_rotate, show C.reverse.length - 1 + (j + 1) = j + C.reverse.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]

-- Splice two disjoint cyclic walks C₁ and C₂ across (a, b) in C₁ and (a', b') in C₂
-- where adj1 a a' and adj1 b b'!
private lemma splice_cycles {C₁ C₂ : List Pt} (hC₁ : IsCyclicWalk C₁) (hC₂ : IsCyclicWalk C₂)
    (hdisj : ∀ p, p ∈ C₁ → p ∉ C₂) {a b a' b' : Pt}
    (he₁ : HasUndirEdge C₁ a b) (he₂ : HasUndirEdge C₂ b' a')
    (hbr1 : adj1 a a') (hbr2 : adj1 b b') :
    ∃ C : List Pt, IsCyclicWalk C ∧ C.length = C₁.length + C₂.length ∧
      (∀ p, p ∈ C ↔ p ∈ C₁ ∨ p ∈ C₂) ∧
      (∀ x y, HasUndirEdge C₁ x y → ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → HasUndirEdge C x y) ∧
      (∀ x y, HasUndirEdge C₂ x y → ¬ ((x = a' ∧ y = b') ∨ (x = b' ∧ y = a')) → HasUndirEdge C x y) := by
  -- Orient C₁ so L₁ starts at b and ends at a; orient C₂ so L₂ starts at a' and ends at b'!
  obtain ⟨L₁, hL₁, hlen₁, hmem₁, hedge₁, h1first, h1last⟩ := orient_edge_wrap hC₁ he₁
  obtain ⟨L₂, hL₂, hlen₂, hmem₂, hedge₂, h2first, h2last⟩ := orient_edge_wrap hC₂ he₂
  let C := L₁ ++ L₂
  have hlenC : C.length = L₁.length + L₂.length := List.length_append
  have hL1len : 4 ≤ L₁.length := hL₁.2.1
  have hL2len : 4 ≤ L₂.length := hL₂.2.1
  have hndC : C.Nodup := List.nodup_append.mpr ⟨hL₁.1, hL₂.1, fun x hx y hy hxy =>
    hdisj x ((hmem₁ x).mp hx) (hxy ▸ (hmem₂ y).mp hy)⟩
  have hC_cyc : IsCyclicWalk C := by
    refine ⟨hndC, by omega, fun i hi => ?_⟩
    by_cases h1 : i + 1 < L₁.length
    · have hstep := hL₁.2.2 i (by omega)
      convert hstep using 1
      · exact List.getElem_append_left (by omega)
      · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        have hmod1 : (i + 1) % L₁.length = i + 1 := Nat.mod_eq_of_lt h1
        rw [list_getElem_congr hmod _ (by omega), list_getElem_congr hmod1 _ (by omega)]
        exact List.getElem_append_left h1
    · by_cases h1eq : i + 1 = L₁.length
      · have hmod : (i + 1) % C.length = L₁.length := by rw [Nat.mod_eq_of_lt (by omega)]; exact h1eq
        have hl : C[i] = a := by
          rw [List.getElem_append_left (by omega), list_getElem_congr (by omega : i = L₁.length - 1) _ (by omega)]
          exact h1last
        have hr : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = a' := by
          rw [list_getElem_congr hmod _ (by omega), List.getElem_append_right (by omega),
            list_getElem_congr (by omega : L₁.length - L₁.length = 0) _ (by omega)]
          exact h2first
        rw [hl, hr]; exact hbr1
      · by_cases h2 : i + 1 < C.length
        · have hstep := hL₂.2.2 (i - L₁.length) (by omega)
          convert hstep using 1
          · exact List.getElem_append_right (by omega)
          · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt h2
            have hmod2 : (i - L₁.length + 1) % L₂.length = i + 1 - L₁.length := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [list_getElem_congr hmod _ (by omega), list_getElem_congr hmod2 _ (by omega)]
            exact List.getElem_append_right (by omega)
        · have hi_eq : i = C.length - 1 := by omega
          have hmod : (i + 1) % C.length = 0 := by rw [hi_eq, show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
          have hl : C[i] = b' := by
            rw [List.getElem_append_right (by omega),
              list_getElem_congr (by omega : i - L₁.length = L₂.length - 1) _ (by omega)]
            exact h2last
          have hr : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = b := by
            rw [list_getElem_congr hmod _ (by omega), List.getElem_append_left (by omega)]
            exact h1first
          rw [hl, hr]; exact adj1_symm hbr2
  refine ⟨C, hC_cyc, by omega, fun p => by simp [C, hmem₁, hmem₂], ?_, ?_⟩
  · intro x y hxy hnot
    obtain ⟨i, hi, hpair⟩ := (hedge₁ x y).mpr hxy
    by_cases hlast : i + 1 < L₁.length
    · rw [Nat.mod_eq_of_lt hlast] at hpair
      refine ⟨i, by omega, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega), List.getElem?_append_left (by omega), List.getElem?_append_left hlast]
      exact hpair
    · exfalso
      have hi_eq : i = L₁.length - 1 := by omega
      have hmod : (i + 1) % L₁.length = 0 := by rw [hi_eq, show L₁.length - 1 + 1 = L₁.length by omega, Nat.mod_self]
      rw [hmod, hi_eq, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        h1last, h1first] at hpair
      simp only [Option.some.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot (Or.inl ⟨rfl, rfl⟩)
      · exact hnot (Or.inr ⟨rfl, rfl⟩)
  · intro x y hxy hnot
    obtain ⟨i, hi, hpair⟩ := (hedge₂ x y).mpr hxy
    by_cases hlast : i + 1 < L₂.length
    · rw [Nat.mod_eq_of_lt hlast] at hpair
      refine ⟨L₁.length + i, by omega, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left, show L₁.length + i + 1 - L₁.length = i + 1 by omega]
      exact hpair
    · exfalso
      have hi_eq : i = L₂.length - 1 := by omega
      have hmod : (i + 1) % L₂.length = 0 := by rw [hi_eq, show L₂.length - 1 + 1 = L₂.length by omega, Nat.mod_self]
      rw [hmod, hi_eq, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        h2last, h2first] at hpair
      simp only [Option.some.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot (Or.inr ⟨rfl, rfl⟩)
      · exact hnot (Or.inl ⟨rfl, rfl⟩)

private def blockCycle (v : Pt) : List Pt :=
  [(2 * v.1, 2 * v.2), (2 * v.1 + 1, 2 * v.2), (2 * v.1 + 1, 2 * v.2 + 1), (2 * v.1, 2 * v.2 + 1)]

private lemma blockCycle_spec (v : Pt) :
    IsCyclicWalk (blockCycle v) ∧ (blockCycle v).length = 4 ∧
      (∀ p, p ∈ blockCycle v ↔ p ∈ block2 v) ∧
      (∀ dir : Fin 4, HasUndirEdge (blockCycle v) (sideEdge v dir).1 (sideEdge v dir).2) := by
  refine ⟨⟨?_, by simp [blockCycle], ?_⟩, rfl, ?_, ?_⟩
  · simp only [blockCycle, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;>
      have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;> dsimp at h1 h2 <;> omega
  · intro i hi
    simp only [blockCycle, List.length_cons, List.length_nil] at hi ⊢
    interval_cases i <;> simp [adj1]
  · intro p; simp [blockCycle, block2]
  · intro dir
    fin_cases dir
    · exact ⟨0, by simp [blockCycle], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, by simp [blockCycle], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, by simp [blockCycle], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨3, by simp [blockCycle], Or.inl ⟨rfl, by simp [blockCycle, sideEdge]⟩⟩

private lemma sideEdge_ne_of_ne_dir (v : Pt) {d₁ d₂ : Fin 4} (h : d₁ ≠ d₂) :
    ¬ (((sideEdge v d₁).1 = (sideEdge v d₂).1 ∧ (sideEdge v d₁).2 = (sideEdge v d₂).2) ∨
       ((sideEdge v d₁).1 = (sideEdge v d₂).2 ∧ (sideEdge v d₁).2 = (sideEdge v d₂).1)) := by
  fin_cases d₁ <;> fin_cases d₂ <;> simp [sideEdge] at h ⊢

private lemma sideEdge_ne_of_ne_block {u v : Pt} (h : u ≠ v) (d₁ d₂ : Fin 4) :
    ¬ (((sideEdge u d₁).1 = (sideEdge v d₂).1 ∧ (sideEdge u d₁).2 = (sideEdge v d₂).2) ∨
       ((sideEdge u d₁).1 = (sideEdge v d₂).2 ∧ (sideEdge u d₁).2 = (sideEdge v d₂).1)) := by
  have h1 : (sideEdge u d₁).1 ∈ block2 u := by fin_cases d₁ <;> simp [sideEdge, block2]
  have h2 : (sideEdge v d₂).1 ∈ block2 v := by fin_cases d₂ <;> simp [sideEdge, block2]
  have h3 : (sideEdge v d₂).2 ∈ block2 v := by fin_cases d₂ <;> simp [sideEdge, block2]
  rintro (⟨ha, _⟩ | ⟨ha, _⟩)
  · exact Finset.disjoint_left.mp (block2_disjoint h) h1 (ha ▸ h2)
  · exact Finset.disjoint_left.mp (block2_disjoint h) h1 (ha ▸ h3)

private lemma blowup_cycle_2d {K : Finset Pt} (hKne : K.Nonempty) (hK : IsConn1 K) :
    ∃ C : List Pt, IsCyclicWalk C ∧ C.length = 4 * K.card ∧
      (∀ p, p ∈ C ↔ ∃ v ∈ K, p ∈ block2 v) ∧
      (∀ v ∈ K, ∀ dir : Fin 4,
        (v.1 + (dirStep dir).1, v.2 + (dirStep dir).2) ∉ K →
        HasUndirEdge C (sideEdge v dir).1 (sideEdge v dir).2) := by
  induction hn : K.card using Nat.strong_induction_on generalizing K with
  | h n ih =>
    obtain ⟨r₀, hr₀⟩ := hKne
    by_cases h1 : n ≤ 1
    · have hK1 : K = {r₀} := by
        have hle : K.card ≤ 1 := by omega
        exact Finset.ext fun x => ⟨fun hx => mem_singleton.mpr (Finset.card_le_one.mp hle x hx r₀ hr₀),
          fun hx => by rw [mem_singleton.mp hx]; exact hr₀⟩
      subst hK1
      obtain ⟨hbc, hlen, hmem, hedge⟩ := blockCycle_spec r₀
      refine ⟨blockCycle r₀, hbc, by rw [hlen]; simp at hn; omega, fun p => by simp [hmem], ?_⟩
      intro v hv dir _
      rw [mem_singleton.mp hv]; exact hedge dir
    · have hge2 : 2 ≤ K.card := by omega
      obtain ⟨u, huK, hu_ne, hconn', v, hvK', hvu⟩ :=
        exists_noncut_vertex (fun _ _ => adj1_symm) hK hr₀ hge2
      have hcard' : (K.erase u).card = n - 1 := by rw [Finset.card_erase_of_mem huK, hn]
      obtain ⟨C₁, hC₁, hlen₁, hmem₁, hedge₁⟩ :=
        ih (n - 1) (by omega) ⟨r₀, mem_erase.mpr ⟨hu_ne.symm, hr₀⟩⟩ hconn' hcard'
      obtain ⟨dir, hdir⟩ := (adj1_iff_dirStep v u).mp hvu
      have hnotu : (v.1 + (dirStep dir).1, v.2 + (dirStep dir).2) ∉ K.erase u := by
        rw [← hdir]; exact notMem_erase u K
      have he₁ : HasUndirEdge C₁ (sideEdge v dir).1 (sideEdge v dir).2 := hedge₁ v hvK' dir hnotu
      obtain ⟨hbc, hlen₂, hmem₂, hedge₂⟩ := blockCycle_spec u
      have he₂ : HasUndirEdge (blockCycle u) (sideEdge u (dirOpp dir)).1 (sideEdge u (dirOpp dir)).2 :=
        hedge₂ (dirOpp dir)
      have hdisj : ∀ p, p ∈ C₁ → p ∉ blockCycle u := by
        intro p hp₁ hp₂
        obtain ⟨w, hwK', hpw⟩ := (hmem₁ p).mp hp₁
        have hpu : p ∈ block2 u := (hmem₂ p).mp hp₂
        exact Finset.disjoint_left.mp (block2_disjoint (mem_erase.mp hwK').1) hpw hpu
      have hbr := sideEdge_bridge v dir
      rw [← hdir] at hbr
      obtain ⟨C, hC, hlenC, hmemC, hkeep1, hkeep2⟩ :=
        splice_cycles hC₁ hbc hdisj he₁ he₂ hbr.1 hbr.2
      refine ⟨C, hC, by omega, ?_, ?_⟩
      · intro p
        rw [hmemC, hmem₁, hmem₂]
        constructor
        · rintro (⟨w, hw, hpw⟩ | hpu)
          · exact ⟨w, mem_of_mem_erase hw, hpw⟩
          · exact ⟨u, huK, hpu⟩
        · rintro ⟨w, hw, hpw⟩
          by_cases hwu : w = u
          · right; rwa [← hwu]
          · left; exact ⟨w, mem_erase.mpr ⟨hwu, hw⟩, hpw⟩
      · intro w hwK dir' hnotK
        by_cases hwu : w = u
        · subst hwu
          apply hkeep2 _ _ (hedge₂ dir')
          have hne_dir : dir' ≠ dirOpp dir := by
            intro heq; subst heq
            have hback : (w.1 + (dirStep (dirOpp dir)).1, w.2 + (dirStep (dirOpp dir)).2) = v := by
              rw [hdir]; fin_cases dir <;> simp [dirStep, dirOpp]
            rw [hback] at hnotK
            exact hnotK (mem_of_mem_erase hvK')
          have hns := sideEdge_ne_of_ne_dir w hne_dir
          tauto
        · have hwK' : w ∈ K.erase u := mem_erase.mpr ⟨hwu, hwK⟩
          apply hkeep1 _ _ (hedge₁ w hwK' dir' (fun h => hnotK (mem_of_mem_erase h)))
          by_cases hwv : w = v
          · subst hwv
            have hne_dir : dir' ≠ dir := by
              intro heq; subst heq; rw [← hdir] at hnotK; exact hnotK huK
            exact sideEdge_ne_of_ne_dir w hne_dir
          · exact sideEdge_ne_of_ne_block hwv dir' dir

-- Longer-arc extraction from a cyclic walk between any two distinct vertices p ≠ q
private lemma cycle_long_arc {C : List Pt} (hC : IsCyclicWalk C) {p q : Pt}
    (hp : p ∈ C) (hq : q ∈ C) (hne : p ≠ q) :
    ∃ P : List Pt, P.Nodup ∧ (∀ x ∈ P, x ∈ C) ∧
      (∀ i : ℕ, (hi : i + 1 < P.length) → adj1 P[i] P[i + 1]) ∧
      P.head? = some p ∧ P.getLast? = some q ∧ C.length ≤ 2 * P.length := by
  -- Rotate C so p is at index 0
  obtain ⟨r, hr, hCr⟩ := List.getElem_of_mem hp
  obtain ⟨hC', hmem', _⟩ := rotate_preserves_cyclic hC r
  let L := C.rotate r
  change IsCyclicWalk L at hC'
  have hLlen : L.length = C.length := List.length_rotate C r
  have hL0 : L[0]'(by have := hC'.2.1; omega) = p := by
    rw [List.getElem_rotate]; simpa [Nat.mod_eq_of_lt hr] using hCr
  have hqL : q ∈ L := (hmem' q).mpr hq
  obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem hqL
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0; exact hne (hL0.symm.trans hLk)
  -- Arc 1: L.take (k + 1) (length k + 1, from L[0]=p to L[k]=q)
  let P₁ := L.take (k + 1)
  -- Arc 2: p :: (L.drop k).reverse (length (L.length - k) + 1, from p=L[0] via L[L.length-1] down to L[k]=q)
  let P₂ := p :: (L.drop k).reverse
  have hlen1 : P₁.length = k + 1 := List.length_take_of_le (by omega)
  have hlen2 : P₂.length = L.length - k + 1 := by simp [P₂, List.length_drop]
  by_cases hcmp : L.length ≤ 2 * P₁.length
  · refine ⟨P₁, hC'.1.sublist (List.take_sublist _ _),
      fun x hx => (hmem' x).mp (List.mem_of_mem_take hx), ?_, ?_, ?_, by omega⟩
    · intro i hi
      have hi' : i + 1 < k + 1 := by omega
      rw [List.getElem_take, List.getElem_take]
      have hstep := hC'.2.2 i (by omega)
      convert hstep using 2
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take, hL0]
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 1
      rw [List.getElem_take]
      convert hLk using 2
      omega
  · refine ⟨P₂, ?_, ?_, ?_, rfl, ?_, by omega⟩
    · rw [List.nodup_cons]
      refine ⟨?_, List.nodup_reverse.mpr (hC'.1.sublist (List.drop_sublist _ _))⟩
      intro hpdrop
      rw [List.mem_reverse] at hpdrop
      obtain ⟨j, hj, hLj⟩ := List.getElem_of_mem hpdrop
      rw [List.getElem_drop] at hLj
      have h0eq : (0 : ℕ) = k + j :=
        (List.Nodup.getElem_inj_iff hC'.1).mp (hL0.trans hLj.symm)
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hp
      · exact (hmem' x).mp (List.mem_of_mem_drop (List.mem_reverse.mp hx'))
    · intro i hi
      cases i with
      | zero =>
        simp only [P₂, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_reverse,
          List.length_drop, List.getElem_drop]
        have hstep := hC'.2.2 (L.length - 1) (by omega)
        have hsym := adj1_symm hstep
        convert hsym using 1
        · rw [list_getElem_congr (by rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]) _ (by omega)]
          exact hL0.symm
        · exact list_getElem_congr (by omega) _ (by omega)
      | succ i =>
        simp only [P₂, List.getElem_cons_succ, List.getElem_reverse, List.length_drop, List.getElem_drop]
        have hi' : i + 1 < L.length - k := by omega
        have hstep := hC'.2.2 (k + (L.length - k - 1 - (i + 1))) (by omega)
        have hsym := adj1_symm hstep
        convert hsym using 2
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 1
      have hidx : P₂.length - 1 = (L.length - k - 1) + 1 := by omega
      rw [list_getElem_congr hidx _ (by omega)]
      simp only [P₂, List.getElem_cons_succ, List.getElem_reverse, List.length_drop, List.getElem_drop]
      convert hLk using 2
      omega

/-! ## Section 5: `d`-Dimensional Snake Assembly and Final `Tendsto` -/

private def snake : (r m : ℕ) → List (Fin r → ℤ)
  | 0, _ => [Fin.elim0]
  | r + 1, m =>
    (List.range (m + 1)).flatMap fun (a : ℕ) =>
      let prev := if a % 2 = 0 then snake r m else (snake r m).reverse
      prev.map (Fin.cons (a : ℤ))

private def adjGrid {r : ℕ} (x y : Fin r → ℤ) : Prop :=
  ∃ i : Fin r, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1

private lemma adjGrid_symm {r : ℕ} {x y : Fin r → ℤ} (h : adjGrid x y) : adjGrid y x := by
  rcases h with ⟨i, h | h⟩
  · exact ⟨i, Or.inr h⟩
  · exact ⟨i, Or.inl h⟩

private lemma adjGrid_cons {r : ℕ} (a : ℤ) {x y : Fin r → ℤ} (h : adjGrid x y) :
    adjGrid (Fin.cons a x) (Fin.cons a y) := by
  obtain ⟨i, h | h⟩ := h
  · refine ⟨i.succ, Or.inl ?_⟩
    funext j; refine Fin.cases ?_ ?_ j
    · simp
    · intro k; simp [h, Pi.single_apply]
  · refine ⟨i.succ, Or.inr ?_⟩
    funext j; refine Fin.cases ?_ ?_ j
    · simp
    · intro k; simp [h, Pi.single_apply]

private lemma adjGrid_cons_head {r : ℕ} (a : ℤ) (x : Fin r → ℤ) :
    adjGrid (Fin.cons a x) (Fin.cons (a + 1) x) := by
  refine ⟨0, Or.inl ?_⟩
  funext j; refine Fin.cases ?_ ?_ j
  · simp
  · intro k; simp

private lemma snake_spec (r m : ℕ) :
    (snake r m).Nodup ∧ (snake r m).length = (m + 1) ^ r ∧
      (∀ z ∈ snake r m, ∀ i : Fin r, 0 ≤ z i ∧ z i ≤ (m : ℤ)) ∧
      (∀ i : ℕ, (hi : i + 1 < (snake r m).length) →
        adjGrid (snake r m)[i] (snake r m)[i + 1]) := by
  induction r with
  | zero =>
    refine ⟨List.nodup_singleton _, by simp [snake], fun z _ i => Fin.elim0 i, fun i hi => by simp [snake] at hi⟩
  | succ r ih =>
    obtain ⟨hnd, hlen, hbox, hadj⟩ := ih
    let S := snake r m
    have hSne : S ≠ [] := by
      intro h0
      have h1 := congrArg List.length h0
      rw [hlen, List.length_nil] at h1
      have hpos : 0 < (m + 1) ^ r := by positivity
      omega
    let blk : ℕ → List (Fin (r + 1) → ℤ) := fun a =>
      (if a % 2 = 0 then S else S.reverse).map (Fin.cons (a : ℤ))
    have hblk_len : ∀ a, (blk a).length = (m + 1) ^ r := by
      intro a; dsimp only [blk]; split_ifs <;> simp [S, hlen]
    have hpow_pos : 0 < (m + 1) ^ r := by positivity
    have hblk_nd : ∀ a, (blk a).Nodup := by
      intro a; dsimp only [blk]
      have hinj : Function.Injective (fun x : Fin r → ℤ => Fin.cons (α := fun _ => ℤ) (a : ℤ) x) := by
        intro x y h; funext k; have hk := congr_fun h k.succ; simpa using hk
      split_ifs
      · exact hnd.map hinj
      · exact (List.nodup_reverse.mpr hnd).map hinj
    have hblk_adj : ∀ a i, (hi : i + 1 < (blk a).length) → adjGrid (blk a)[i] (blk a)[i + 1] := by
      intro a i hi
      dsimp only [blk] at hi ⊢
      split_ifs at hi ⊢ with hev
      · simp only [List.getElem_map]
        exact adjGrid_cons (a : ℤ) (hadj i (by simpa [S] using hi))
      · simp only [List.getElem_map, List.getElem_reverse]
        have hi' : i + 1 < S.length := by simp only [List.length_map, List.length_reverse] at hi; exact hi
        have hstep := hadj (S.length - 1 - (i + 1)) (by change _ < S.length; omega)
        have hsym := adjGrid_symm hstep
        refine adjGrid_cons (a : ℤ) ?_
        convert hsym using 2
        omega
    have hblk_join : ∀ a : ℕ,
        adjGrid ((blk a)[(blk a).length - 1]'(by rw [hblk_len]; omega))
          ((blk (a + 1))[0]'(by rw [hblk_len]; omega)) := by
      intro a
      dsimp only [blk]
      by_cases hev : a % 2 = 0
      · have hodd : (a + 1) % 2 ≠ 0 := by omega
        simp only [if_pos hev, if_neg hodd, List.getElem_map, List.length_map, List.getElem_reverse,
          Nat.sub_zero]
        push_cast
        exact adjGrid_cons_head (a : ℤ) (S[S.length - 1]'(by rw [hlen]; omega))
      · have hev' : (a + 1) % 2 = 0 := by omega
        simp only [if_neg hev, if_pos hev', List.getElem_map, List.length_map, List.length_reverse,
          List.getElem_reverse, Nat.sub_self]
        push_cast
        exact adjGrid_cons_head (a : ℤ) (S[0]'(by rw [hlen]; omega))
    -- Prove properties of (List.range n).flatMap blk by induction on n!
    have hflat : ∀ n : ℕ,
        let L := (List.range n).flatMap blk
        L.Nodup ∧ L.length = n * (m + 1) ^ r ∧
        (∀ z ∈ L, (∀ i : Fin r, 0 ≤ z i.succ ∧ z i.succ ≤ (m : ℤ)) ∧ 0 ≤ z 0 ∧ z 0 < (n : ℤ)) ∧
        (∀ i : ℕ, (hi : i + 1 < L.length) → adjGrid L[i] L[i + 1]) ∧
        (0 < n → L.getLast? = some ((blk (n - 1))[(blk (n - 1)).length - 1]'(by rw [hblk_len]; omega))) := by
      intro n
      induction n with
      | zero =>
        refine ⟨List.nodup_nil, by simp, fun z hz => by simp at hz,
          fun i hi => by simp at hi, fun h => by omega⟩
      | succ n ihn =>
        obtain ⟨hndn, hlenn, hboxn, hadjn, hlastn⟩ := ihn
        have hrew : (List.range (n + 1)).flatMap blk = (List.range n).flatMap blk ++ blk n := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        dsimp only
        have hsubst : ∀ {A B : List (Fin (r + 1) → ℤ)}, A = B →
            (B.Nodup ∧ B.length = (n + 1) * (m + 1) ^ r ∧
              (∀ z ∈ B, (∀ i : Fin r, 0 ≤ z i.succ ∧ z i.succ ≤ (m : ℤ)) ∧ 0 ≤ z 0 ∧ z 0 < ((n + 1 : ℕ) : ℤ)) ∧
              (∀ i : ℕ, (hi : i + 1 < B.length) → adjGrid B[i] B[i + 1]) ∧
              (0 < n + 1 → B.getLast? = some ((blk (n + 1 - 1))[(blk (n + 1 - 1)).length - 1]'(by rw [hblk_len]; omega)))) →
            (A.Nodup ∧ A.length = (n + 1) * (m + 1) ^ r ∧
              (∀ z ∈ A, (∀ i : Fin r, 0 ≤ z i.succ ∧ z i.succ ≤ (m : ℤ)) ∧ 0 ≤ z 0 ∧ z 0 < ((n + 1 : ℕ) : ℤ)) ∧
              (∀ i : ℕ, (hi : i + 1 < A.length) → adjGrid A[i] A[i + 1]) ∧
              (0 < n + 1 → A.getLast? = some ((blk (n + 1 - 1))[(blk (n + 1 - 1)).length - 1]'(by rw [hblk_len]; omega)))) := by
          rintro _ _ rfl h; exact h
        apply hsubst hrew
        let L₁ := (List.range n).flatMap blk
        have hlen_tot : (L₁ ++ blk n).length = (n + 1) * (m + 1) ^ r := by
          rw [List.length_append, hlenn, hblk_len]; ring
        refine ⟨?_, hlen_tot, ?_, ?_, ?_⟩
        · refine List.nodup_append.mpr ⟨hndn, hblk_nd n, fun x hx y hy hxy => ?_⟩
          have hx0 := (hboxn x hx).2.2
          have hy0 : y 0 = (n : ℤ) := by
            dsimp only [blk] at hy
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
            simp
          rw [hxy, hy0] at hx0; omega
        · intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · obtain ⟨hs, h0, hlt⟩ := hboxn z hz
            exact ⟨hs, h0, by push_cast; omega⟩
          · dsimp only [blk] at hz
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
            have hwS : w ∈ S := by split_ifs at hw; exact hw; exact List.mem_reverse.mp hw
            refine ⟨fun i => by simpa using hbox w hwS i, by simp, by simp⟩
        · intro i hi
          change i + 1 < (L₁ ++ blk n).length at hi
          change adjGrid (L₁ ++ blk n)[i] (L₁ ++ blk n)[i + 1]
          by_cases h1 : i + 1 < L₁.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
            exact hadjn i h1
          · by_cases h1eq : i + 1 = L₁.length
            · have hn_pos : 0 < n := by
                by_contra h0
                have hn0 : n = 0 := by omega
                have hL10 : L₁.length = 0 := by rw [show L₁.length = n * (m + 1) ^ r from hlenn, hn0, zero_mul]
                omega
              obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
              rw [Nat.succ_eq_add_one] at hk
              subst hk
              have hl : (L₁ ++ blk (k + 1))[i] = (blk k)[(blk k).length - 1]'(by rw [hblk_len]; omega) := by
                rw [List.getElem_append_left (by omega),
                  list_getElem_congr (by omega : i = L₁.length - 1) _ (by omega)]
                have hgl := hlastn hn_pos
                rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by change L₁.length - 1 < L₁.length; omega)] at hgl
                exact Option.some.inj hgl
              have hr : (L₁ ++ blk (k + 1))[i + 1] = (blk (k + 1))[0]'(by rw [hblk_len]; omega) := by
                rw [List.getElem_append_right (by omega),
                  list_getElem_congr (by omega : i + 1 - L₁.length = 0) _ (by rw [hblk_len]; omega)]
              rw [hl, hr]
              exact hblk_join k
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hi2 : i - L₁.length + 1 < (blk n).length := by
                rw [List.length_append] at hi; omega
              have hstep := hblk_adj n (i - L₁.length) hi2
              convert hstep using 2
              omega
        · intro _
          have hblk_ne : blk n ≠ [] := by
            intro h0
            have h1 := congrArg List.length h0
            rw [hblk_len, List.length_nil] at h1
            have hpos : 0 < (m + 1) ^ r := by positivity
            omega
          rw [List.getLast?_append_of_ne_nil _ hblk_ne, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by rw [hblk_len]; omega)]
          simp only [Nat.add_sub_cancel]
    obtain ⟨hnd', hlen', hbox', hadj', _⟩ := hflat (m + 1)
    refine ⟨hnd', by change ((List.range (m + 1)).flatMap blk).length = _; rw [hlen', pow_succ'], ?_, hadj'⟩
    intro z hz j
    obtain ⟨hs, h0, hlt⟩ := hbox' z hz
    refine Fin.cases ?_ (fun k => hs k) j
    push_cast at hlt; omega

-- Embed (x, y) ∈ ℤ² and z ∈ ℤ^(d-2) into Vertex d = Fin d → ℤ
private def embed {d : ℕ} (hd : 3 ≤ d) (p : Pt) (z : Fin (d - 2) → ℤ) : Vertex d :=
  fun i =>
    if h0 : i.1 = 0 then p.1
    else if h1 : i.1 = 1 then p.2
    else z ⟨i.1 - 2, by omega⟩

private lemma embed_inj {d : ℕ} (hd : 3 ≤ d) {p₁ p₂ : Pt} {z₁ z₂ : Fin (d - 2) → ℤ}
    (h : embed hd p₁ z₁ = embed hd p₂ z₂) : p₁ = p₂ ∧ z₁ = z₂ := by
  constructor
  · ext
    · simpa [embed] using congr_fun h ⟨0, by omega⟩
    · simpa [embed] using congr_fun h ⟨1, by omega⟩
  · funext j
    have hj := congr_fun h ⟨j.1 + 2, by omega⟩
    simp only [embed, show j.1 + 2 ≠ 0 by omega, ↓reduceDIte, show j.1 + 2 ≠ 1 by omega,
      Nat.add_sub_cancel] at hj
    exact hj

private lemma embed_adj_pt {d : ℕ} (hd : 3 ≤ d) {p₁ p₂ : Pt} (h : adj1 p₁ p₂)
    (z : Fin (d - 2) → ℤ) :
    (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Adj (embed hd p₁ z) (embed hd p₂ z) := by
  rw [SimpleGraph.fromRel_adj]
  have hne : embed hd p₁ z ≠ embed hd p₂ z := by
    intro heq
    have hp := (embed_inj hd heq).1
    rcases h with ⟨_, hy⟩ | ⟨_, hx⟩ <;> rw [hp] at * <;> simp at *
  refine ⟨hne, Or.inl ?_⟩
  rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · refine ⟨⟨1, by omega⟩, ?_⟩
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hy with h1 | h1
    · right; refine ⟨rfl, ?_⟩
      funext i; simp only [embed, Pi.add_apply, Pi.single_apply]
      by_cases h0 : i.1 = 0
      · have hne1 : i ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [h0, hne1, hx]
      · by_cases h1' : i.1 = 1
        · have heq1 : i = ⟨1, by omega⟩ := Fin.ext h1'
          simp [heq1]; omega
        · have hne1 : i ≠ ⟨1, by omega⟩ := fun h => h1' (congrArg Fin.val h)
          simp [h0, h1', hne1]
    · left; refine ⟨rfl, ?_⟩
      funext i; simp only [embed, Pi.add_apply, Pi.single_apply]
      by_cases h0 : i.1 = 0
      · have hne1 : i ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [h0, hne1, hx]
      · by_cases h1' : i.1 = 1
        · have heq1 : i = ⟨1, by omega⟩ := Fin.ext h1'
          simp [heq1]; omega
        · have hne1 : i ≠ ⟨1, by omega⟩ := fun h => h1' (congrArg Fin.val h)
          simp [h0, h1', hne1]
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hx with h1 | h1
    · right; refine ⟨rfl, ?_⟩
      funext i; simp only [embed, Pi.add_apply, Pi.single_apply]
      by_cases h0 : i.1 = 0
      · have heq0 : i = ⟨0, by omega⟩ := Fin.ext h0
        simp [heq0]; omega
      · have hne0 : i ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
        by_cases h1' : i.1 = 1
        · simp [h1', hne0, hy]
        · simp [h0, h1', hne0]
    · left; refine ⟨rfl, ?_⟩
      funext i; simp only [embed, Pi.add_apply, Pi.single_apply]
      by_cases h0 : i.1 = 0
      · have heq0 : i = ⟨0, by omega⟩ := Fin.ext h0
        simp [heq0]; omega
      · have hne0 : i ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
        by_cases h1' : i.1 = 1
        · simp [h1', hne0, hy]
        · simp [h0, h1', hne0]

private lemma embed_adj_slice {d : ℕ} (hd : 3 ≤ d) (p : Pt) {z₁ z₂ : Fin (d - 2) → ℤ}
    (h : adjGrid z₁ z₂) :
    (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Adj (embed hd p z₁) (embed hd p z₂) := by
  rw [SimpleGraph.fromRel_adj]
  obtain ⟨j, hj | hj⟩ := h
  · have hne : embed hd p z₁ ≠ embed hd p z₂ := by
      intro heq
      have hz := (embed_inj hd heq).2
      rw [hz] at hj
      have := congr_fun hj j
      simp at this
    refine ⟨hne, Or.inl ⟨⟨j.1 + 2, by omega⟩, Or.inl ⟨rfl, ?_⟩⟩⟩
    funext i
    simp only [embed, Pi.add_apply, Pi.single_apply]
    by_cases h0 : i.1 = 0
    · have hnej : i ≠ ⟨j.1 + 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [h0, hnej]
    · by_cases h1 : i.1 = 1
      · have hnej : i ≠ ⟨j.1 + 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [h1, hnej]
      · simp only [dif_neg h0, dif_neg h1]
        by_cases h2 : i = ⟨j.1 + 2, by omega⟩
        · have hij : (⟨i.1 - 2, by omega⟩ : Fin (d - 2)) = j := Fin.ext (by
            have h2v := congrArg Fin.val h2; dsimp only at h2v ⊢; omega)
          rw [if_pos h2, hj, hij]; simp
        · have hij : (⟨i.1 - 2, by omega⟩ : Fin (d - 2)) ≠ j := fun h' => h2 (Fin.ext (by
            have h'v := congrArg Fin.val h'; dsimp only at h'v ⊢; omega))
          rw [if_neg h2, hj]; simp [hij]
  · have hne : embed hd p z₁ ≠ embed hd p z₂ := by
      intro heq
      have hz := (embed_inj hd heq).2
      rw [hz] at hj
      have := congr_fun hj j
      simp at this
    refine ⟨hne, Or.inl ⟨⟨j.1 + 2, by omega⟩, Or.inr ⟨rfl, ?_⟩⟩⟩
    funext i
    simp only [embed, Pi.add_apply, Pi.single_apply]
    by_cases h0 : i.1 = 0
    · have hnej : i ≠ ⟨j.1 + 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [h0, hnej]
    · by_cases h1 : i.1 = 1
      · have hnej : i ≠ ⟨j.1 + 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [h1, hnej]
      · simp only [dif_neg h0, dif_neg h1]
        by_cases h2 : i = ⟨j.1 + 2, by omega⟩
        · have hij : (⟨i.1 - 2, by omega⟩ : Fin (d - 2)) = j := Fin.ext (by
            have h2v := congrArg Fin.val h2; dsimp only at h2v ⊢; omega)
          rw [if_pos h2, hj, hij]; simp
        · have hij : (⟨i.1 - 2, by omega⟩ : Fin (d - 2)) ≠ j := fun h' => h2 (Fin.ext (by
            have h'v := congrArg Fin.val h'; dsimp only at h'v ⊢; omega))
          rw [if_neg h2, hj]; simp [hij]

private lemma list_to_isPath {V : Type*} {G : SimpleGraph V} (L : List V)
    (hne : L ≠ []) (hnd : L.Nodup)
    (hadj : ∀ i : ℕ, (hi : i + 1 < L.length) → G.Adj L[i] L[i + 1]) :
    ∃ u v : V, ∃ w : G.Walk u v, w.IsPath ∧ w.length + 1 = L.length ∧ w.support = L := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      exact ⟨a, a, .nil, .nil, rfl, rfl⟩
    | cons b t =>
      have hadj0 : G.Adj a b := hadj 0 (by simp)
      obtain ⟨hnd_a, hnd_rest⟩ := List.nodup_cons.mp hnd
      obtain ⟨u, v, w, hwp, hwlen, hwsupp⟩ := ih (by simp) hnd_rest (fun i hi =>
        hadj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega))
      have hu : u = b := by
        have h1 := congrArg List.head? hwsupp
        rw [← SimpleGraph.Walk.cons_tail_support w] at h1
        simp only [List.head?_cons, Option.some.injEq] at h1
        exact h1
      subst hu
      refine ⟨a, v, .cons hadj0 w, ?_, by simp [hwlen], by simp [hwsupp]⟩
      rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨hwp, hwsupp ▸ hnd_a⟩

-- Build a long simple path in [0, m]^d from SliceGood on every slice z ∈ [0, m]^(d-2)!
private lemma build_long_path_from_good_slices {d m M k : ℕ} (hd : 3 ≤ d)
    (h2M : 2 * M + 1 ≤ m) (hk : 2 ≤ k) (hM : 16 * k + 16 ≤ M)
    (η : Vertex d → Bool)
    (hgood : ∀ z : Fin (d - 2) → ℤ, (∀ j, 0 ≤ z j ∧ z j ≤ (m : ℤ)) →
      SliceGood M k (fun v : box2 M =>
        decide (∀ p ∈ block2 v.1, η (embed hd p z) = true))) :
    ∃ u v : Vertex d, ∃ w : (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Walk u v,
      w.IsPath ∧ (m + 1) ^ (d - 2) * (innerBox M k).card ≤ w.length + 1 ∧
      ∀ x ∈ w.support, (∀ i, 0 ≤ x i ∧ x i ≤ (m : ℤ)) ∧ η x = true := by
  let Zs := snake (d - 2) m
  obtain ⟨hZnd, hZlen, hZbox, hZadj⟩ := snake_spec (d - 2) m
  have hI_card : 4 ≤ (innerBox M k).card := by
    simp only [innerBox, Finset.card_product, Int.card_Icc]
    have h1 : 2 ≤ Int.toNat ((M : ℤ) - 2 * (k : ℤ) + 1 - 2 * (k : ℤ)) := by omega
    nlinarith
  -- For each slice z in [0, m]^(d-2), extract its giant 2x2-blown-up cycle C z and its untrapped set U z!
  have hslice_cycle : ∀ z : Fin (d - 2) → ℤ, (∀ j, 0 ≤ z j ∧ z j ≤ (m : ℤ)) →
      ∃ U : Finset Pt, U ⊆ innerBox M k ∧ 3 * (innerBox M k).card < 4 * U.card ∧
      ∃ C : List Pt, IsCyclicWalk C ∧ 4 * U.card ≤ C.length ∧
        (∀ v ∈ U, (2 * v.1, 2 * v.2) ∈ C) ∧
        (∀ p ∈ C, 0 ≤ p.1 ∧ p.1 ≤ (m : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (m : ℤ) ∧ η (embed hd p z) = true) := by
    intro z hz
    let ξ : box2 M → Bool := fun v => decide (∀ p ∈ block2 v.1, η (embed hd p z) = true)
    obtain ⟨hno, hlt⟩ := hgood z hz
    let U := (innerBox M k).filter (fun w => ¬ IsTrapped M k ξ w)
    have hUsub : U ⊆ innerBox M k := filter_subset _ _
    have hUcard : 3 * (innerBox M k).card < 4 * U.card := by
      have hpart := Finset.card_filter_add_card_filter_not (s := innerBox M k)
        (p := fun w => IsTrapped M k ξ w)
      change 4 * ((innerBox M k).filter (fun w => IsTrapped M k ξ w)).card < (innerBox M k).card at hlt
      dsimp only [U]; omega
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u₀, hu₀U⟩ := hUne
    have hsubI : innerBox M k ⊆ box2 M := by
      intro p hp; simp only [innerBox, box2, mem_product, mem_Icc] at hp ⊢; omega
    let goodRel : Pt → Pt → Prop := fun a b =>
      (∃ ha : a ∈ box2 M, ξ ⟨a, ha⟩ = true) ∧ (∃ hb : b ∈ box2 M, ξ ⟨b, hb⟩ = true) ∧ adj1 a b
    let K : Finset Pt := (box2 M).filter (fun p => Relation.ReflTransGen goodRel u₀ p)
    have hUsubK : U ⊆ K := by
      intro v hvU
      exact mem_filter.mpr ⟨hsubI (hUsub hvU),
        dual_untrapped_connected hk (by omega) ξ hno (hUsub hu₀U) (hUsub hvU)
          (mem_filter.mp hu₀U).2 (mem_filter.mp hvU).2⟩
    have hKgood : ∀ v ∈ K, ∃ hv : v ∈ box2 M, ξ ⟨v, hv⟩ = true := by
      intro v hvK
      cases (mem_filter.mp hvK).2 with
      | refl =>
        have hvB := hsubI (hUsub hu₀U)
        cases h : ξ ⟨u₀, hvB⟩
        · exact absurd (Or.inl ⟨hvB, h⟩) (mem_filter.mp hu₀U).2
        · exact ⟨hvB, h⟩
      | tail _ hstep => exact hstep.2.1
    have hKconn : IsConn1 K := by
      intro a haK b hbK
      have hto : ∀ x ∈ K, Relation.ReflTransGen (fun p q => p ∈ K ∧ q ∈ K ∧ adj1 p q) u₀ x := by
        intro x hxK
        have hrel := (mem_filter.mp hxK).2
        induction hrel with
        | refl => exact Relation.ReflTransGen.refl
        | @tail p q hp hstep ih =>
          have hpK : p ∈ K := mem_filter.mpr ⟨hstep.1.1, hp⟩
          have hqK : q ∈ K := mem_filter.mpr ⟨hstep.2.1.1, hp.tail hstep⟩
          exact (ih hpK).tail ⟨hpK, hqK, hstep.2.2⟩
      exact (reflTransGen_symm (fun p q h => ⟨h.2.1, h.1, adj1_symm h.2.2⟩)
        (hto a haK)).trans (hto b hbK)
    obtain ⟨C, hC, hClen, hCmem, _⟩ := blowup_cycle_2d ⟨u₀, hUsubK hu₀U⟩ hKconn
    refine ⟨U, hUsub, hUcard, C, hC, ?_, ?_, ?_⟩
    · have := Finset.card_le_card hUsubK; omega
    · intro v hvU
      exact (hCmem _).mpr ⟨v, hUsubK hvU, by simp [block2]⟩
    · intro p hpC
      obtain ⟨v, hvK, hpv⟩ := (hCmem p).mp hpC
      obtain ⟨hvB, hξv⟩ := hKgood v hvK
      have hopen : η (embed hd p z) = true := (decide_eq_true_eq.mp hξv) p hpv
      simp only [box2, mem_product, mem_Icc] at hvB
      simp only [block2, mem_insert, mem_singleton] at hpv
      rcases hpv with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega, hopen⟩
  -- Build the concatenated path along any nonempty prefix of Zs with a chosen entry point!
  let G := SimpleGraph.fromRel (OpenAdjacent (d := d) (fun _ => true))
  -- Build by induction on a sublist `zs` of Zs (length ≥ 1):
  -- For any `zs` (`zs ≠ []`, `zs.Nodup`, consecutive `adjGrid`, all in box), and any entry block
  -- `b_in ∈ U (zs[0])`, we produce a Nodup list `P : List (Vertex d)` starting at
  -- `embed hd (2 * b_in) zs[0]`, all vertices in `zs`-slices, open & in `[0, m]^d`,
  -- consecutively `G`-adjacent, with `zs.length * (innerBox M k).card ≤ P.length`!
  have hbuild : ∀ (zs : List (Fin (d - 2) → ℤ)) (hne : zs ≠ []),
      zs.Nodup →
      (∀ z ∈ zs, ∀ j, 0 ≤ z j ∧ z j ≤ (m : ℤ)) →
      (∀ i : ℕ, (hi : i + 1 < zs.length) → adjGrid zs[i] zs[i + 1]) →
      ∀ (b_in : Pt),
        (∀ z ∈ zs, ∃ U ⊆ innerBox M k, 3 * (innerBox M k).card < 4 * U.card ∧
          (z = zs[0]'(List.length_pos_iff.mpr hne) → b_in ∈ U) ∧
          ∃ C : List Pt, IsCyclicWalk C ∧ 4 * U.card ≤ C.length ∧
            (∀ v ∈ U, (2 * v.1, 2 * v.2) ∈ C) ∧
            (∀ p ∈ C, 0 ≤ p.1 ∧ p.1 ≤ (m : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (m : ℤ) ∧ η (embed hd p z) = true)) →
      ∃ P : List (Vertex d), P.Nodup ∧ P ≠ [] ∧
        P.head? = some (embed hd (2 * b_in.1, 2 * b_in.2) (zs[0]'(List.length_pos_iff.mpr hne))) ∧
        (∀ x ∈ P, ∃ z ∈ zs, ∃ p : Pt, x = embed hd p z ∧
          0 ≤ p.1 ∧ p.1 ≤ (m : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (m : ℤ) ∧ η x = true) ∧
        (∀ i : ℕ, (hi : i + 1 < P.length) → G.Adj P[i] P[i + 1]) ∧
        zs.length * (innerBox M k).card ≤ P.length := by
    intro zs
    induction zs with
    | nil => intro hne; exact absurd rfl hne
    | cons z₀ rest ih =>
      intro _ hnd hbox hadj b_in hinfo
      obtain ⟨U₀, hU₀sub, hU₀card, hb₀in, C₀, hC₀, hC₀len, hC₀mem, hC₀ok⟩ :=
        hinfo z₀ (List.mem_cons_self ..)
      have hb₀ : b_in ∈ U₀ := hb₀in rfl
      cases rest with
      | nil =>
        -- Pick ANY b_out ∈ U₀ with b_out ≠ b_in (since |U₀| ≥ 2)
        have hU₀2 : 2 ≤ U₀.card := by omega
        obtain ⟨b_out, hb_outU, hne_b⟩ := Finset.exists_mem_ne hU₀2 b_in
        have hpne : (2 * b_in.1, 2 * b_in.2) ≠ (2 * b_out.1, 2 * b_out.2) := by
          intro h; apply hne_b
          exact Prod.ext (by have := congrArg Prod.fst h; dsimp at this; omega)
            (by have := congrArg Prod.snd h; dsimp at this; omega)
        obtain ⟨P₀, hP₀nd, hP₀sub, hP₀adj, hP₀head, _, hP₀len⟩ :=
          cycle_long_arc hC₀ (hC₀mem b_in hb₀) (hC₀mem b_out hb_outU) hpne
        let P := P₀.map (fun p => embed hd p z₀)
        refine ⟨P, hP₀nd.map (fun p₁ p₂ h => (embed_inj hd h).1), ?_, ?_, ?_, ?_, ?_⟩
        · intro h0; simp only [P, List.map_eq_nil_iff] at h0; rw [h0] at hP₀head; simp at hP₀head
        · simp [P, hP₀head]
        · intro x hx
          obtain ⟨p, hpP, rfl⟩ := List.mem_map.mp hx
          exact ⟨z₀, List.mem_cons_self .., p, rfl, hC₀ok p (hP₀sub p hpP)⟩
        · intro i hi
          simp only [P, List.getElem_map]
          exact embed_adj_pt hd (hP₀adj i (by simpa [P] using hi)) z₀
        · simp only [P, List.length_map, List.length_singleton, one_mul]
          omega
      | cons z₁ tail =>
        -- Pick bridge b_next ∈ U₀ ∩ U₁ with b_next ≠ b_in!
        obtain ⟨U₁, hU₁sub, hU₁card, _, C₁, hC₁, hC₁len, hC₁mem, hC₁ok⟩ :=
          hinfo z₁ (List.mem_cons_of_mem z₀ (List.mem_cons_self ..))
        have hinter_ge2 : 2 ≤ (U₀ ∩ U₁).card := by
          have hunion : (U₀ ∪ U₁).card ≤ (innerBox M k).card :=
            Finset.card_le_card (Finset.union_subset hU₀sub hU₁sub)
          have hiu := Finset.card_union_add_card_inter U₀ U₁
          omega
        obtain ⟨b_next, hb_nextI, hne_b⟩ := Finset.exists_mem_ne hinter_ge2 b_in
        have hb_next0 : b_next ∈ U₀ := (mem_inter.mp hb_nextI).1
        have hb_next1 : b_next ∈ U₁ := (mem_inter.mp hb_nextI).2
        have hpne : (2 * b_in.1, 2 * b_in.2) ≠ (2 * b_next.1, 2 * b_next.2) := by
          intro h; apply hne_b
          exact Prod.ext (by have := congrArg Prod.fst h; dsimp at this; omega)
            (by have := congrArg Prod.snd h; dsimp at this; omega)
        obtain ⟨P₀, hP₀nd, hP₀sub, hP₀adj, hP₀head, hP₀last, hP₀len⟩ :=
          cycle_long_arc hC₀ (hC₀mem b_in hb₀) (hC₀mem b_next hb_next0) hpne
        let P_head := P₀.map (fun p => embed hd p z₀)
        obtain ⟨hz₀not, hnd_rest⟩ := List.nodup_cons.mp hnd
        -- Recurse on z₁ :: tail with entry b_next!
        obtain ⟨P_tail, hPtnd, hPtne, hPthead, hPtok, hPtadj, hPtlen⟩ :=
          ih (by simp) hnd_rest (fun z hz => hbox z (List.mem_cons_of_mem z₀ hz))
            (fun i hi => hadj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega))
            b_next (fun z hz => by
              by_cases hzz1 : z = z₁
              · subst hzz1
                exact ⟨U₁, hU₁sub, hU₁card, fun _ => hb_next1, C₁, hC₁, hC₁len, hC₁mem, hC₁ok⟩
              · obtain ⟨U, hUsub, hUcard, _, C, hC, hClen, hCmem, hCok⟩ :=
                  hinfo z (List.mem_cons_of_mem z₀ hz)
                exact ⟨U, hUsub, hUcard, fun heq => absurd heq hzz1, C, hC, hClen, hCmem, hCok⟩)
        have hPhne : P_head ≠ [] := by
          intro h0; simp only [P_head, List.map_eq_nil_iff] at h0; rw [h0] at hP₀head; simp at hP₀head
        have hPh_last : P_head[P_head.length - 1]'(List.length_pos_iff.mpr hPhne |> fun h => by omega) =
            embed hd (2 * b_next.1, 2 * b_next.2) z₀ := by
          simp only [P_head, List.length_map, List.getElem_map]
          congr 1
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by
            have : P₀ ≠ [] := fun h0 => by rw [h0] at hP₀head; simp at hP₀head
            have := List.length_pos_iff.mpr this; omega)] at hP₀last
          exact Option.some.inj hP₀last
        have hPt_first : P_tail[0]'(List.length_pos_iff.mpr hPtne) =
            embed hd (2 * b_next.1, 2 * b_next.2) z₁ := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_iff.mpr hPtne)] at hPthead
          exact Option.some.inj hPthead
        refine ⟨P_head ++ P_tail, ?_, by simp [hPhne], ?_, ?_, ?_, ?_⟩
        · refine List.nodup_append.mpr ⟨hP₀nd.map (fun p₁ p₂ h => (embed_inj hd h).1), hPtnd,
            fun x hx y hy hxy => ?_⟩
          obtain ⟨p₁, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨z', hz', p₂, rfl, _⟩ := hPtok y hy
          exact hz₀not ((embed_inj hd hxy).2 ▸ hz')
        · cases hPh : P_head with
          | nil => exact absurd hPh hPhne
          | cons a t =>
            simp only [List.cons_append, List.head?_cons]
            have : P_head.head? = some (embed hd (2 * b_in.1, 2 * b_in.2) z₀) := by
              simp [P_head, hP₀head]
            rw [hPh] at this; exact this
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨p, hpP, rfl⟩ := List.mem_map.mp hx
            exact ⟨z₀, List.mem_cons_self .., p, rfl, hC₀ok p (hP₀sub p hpP)⟩
          · obtain ⟨z', hz', p, hxp, hok⟩ := hPtok x hx
            exact ⟨z', List.mem_cons_of_mem z₀ hz', p, hxp, hok⟩
        · intro i hi
          by_cases h1 : i + 1 < P_head.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
            simp only [P_head, List.getElem_map]
            exact embed_adj_pt hd (hP₀adj i (by simpa [P_head] using h1)) z₀
          · by_cases h1eq : i + 1 = P_head.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                list_getElem_congr (by omega : i = P_head.length - 1) _ (by omega),
                list_getElem_congr (by omega : i + 1 - P_head.length = 0) _ (by exact List.length_pos_iff.mpr hPtne)]
              rw [hPh_last, hPt_first]
              exact embed_adj_slice hd (2 * b_next.1, 2 * b_next.2) (by simpa using hadj 0 (by simp))
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hi2 : i - P_head.length + 1 < P_tail.length := by
                rw [List.length_append] at hi; omega
              have hstep := hPtadj (i - P_head.length) hi2
              convert hstep using 2
              omega
        · rw [List.length_append]
          have hPh_len : (innerBox M k).card ≤ P_head.length := by
            simp only [P_head, List.length_map]; omega
          simp only [List.length_cons] at hPtlen ⊢
          nlinarith
  have hZne : Zs ≠ [] := by
    intro h0
    have h1 := congrArg List.length h0
    rw [hZlen, List.length_nil] at h1
    have hpos : 0 < (m + 1) ^ (d - 2) := by positivity
    omega
  let z_init := Zs[0]'(List.length_pos_iff.mpr hZne)
  obtain ⟨U_init, hUi_sub, hUi_card, C_init, hCi, hCi_len, hCi_mem, hCi_ok⟩ :=
    hslice_cycle z_init (hZbox z_init (List.getElem_mem _))
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < U_init.card)
  obtain ⟨P, hPnd, hPne, _, hPok, hPadj, hPlen⟩ :=
    hbuild Zs hZne hZnd hZbox hZadj b₀ (fun z hz => by
      by_cases hzi : z = z_init
      · rw [hzi]
        exact ⟨U_init, hUi_sub, hUi_card, fun _ => hb₀, C_init, hCi, hCi_len, hCi_mem, hCi_ok⟩
      · obtain ⟨U, hUsub, hUcard, C, hC, hClen, hCmem, hCok⟩ := hslice_cycle z (hZbox z hz)
        exact ⟨U, hUsub, hUcard, fun heq => absurd heq hzi, C, hC, hClen, hCmem, hCok⟩)
  obtain ⟨u, v, w, hwp, hwlen, hwsupp⟩ := list_to_isPath P hPne hPnd hPadj
  refine ⟨u, v, w, hwp, ?_, ?_⟩
  · rw [hwlen, ← hZlen]; exact hPlen
  · intro x hx
    rw [hwsupp] at hx
    obtain ⟨z, hz, p, rfl, hp1, hp2, hp3, hp4, hopen⟩ := hPok x hx
    refine ⟨fun i => ?_, hopen⟩
    dsimp only [embed]
    split_ifs with h0 h1
    · exact ⟨hp1, hp2⟩
    · exact ⟨hp3, hp4⟩
    · exact hZbox z hz ⟨i.1 - 2, by omega⟩

-- Assemble everything into H2!
theorem h2_proof : OMA.R_mo_189431_R1.H2 := by
  intro d hd
  -- Choose q = 1 - 1 / 100000 so q^4 ≥ 1 - 4 / 100000 > 1 - 1 / 10000!
  let q : Set.Icc (0 : ℝ) 1 := ⟨1 - 1 / 100000, by norm_num, by norm_num⟩
  have hq_lt : q.val < 1 := by norm_num [q]
  have hq4_bound : 1 - q.val ^ 4 ≤ 1 / 10000 := by norm_num [q]
  have hq4_0 : 0 ≤ q.val ^ 4 := by positivity
  have hq4_1 : q.val ^ 4 ≤ 1 := by norm_num [q]
  refine ⟨q, hq_lt, 1 / 32, by norm_num, ?_⟩
  -- Sandwich the measure between ENNReal.ofReal (1 - err m) and 1!
  let μ := Measure.infinitePi (fun _ : Vertex d => bernoulliMeasure true false q)
  let E : ℕ → Set (Vertex d → Bool) := fun m =>
    {η | ∃ u v : Vertex d,
      ∃ w : (SimpleGraph.fromRel (OpenAdjacent (fun _ => true))).Walk u v,
        w.IsPath ∧ (1 / 32 : ℝ) * (m : ℝ) ^ d ≤ (w.length : ℝ) ∧
        ∀ x ∈ w.support, (∀ i, 0 ≤ x i ∧ x i ≤ (m : ℤ)) ∧ η x = true}
  -- Error bound err m for m ≥ 10000
  let kOf : ℕ → ℕ := fun m => Nat.sqrt (Nat.sqrt (m / 2 - 1))
  let MOf : ℕ → ℕ := fun m => m / 2 - 1
  let err : ℕ → ℝ := fun m =>
    ((m + 1 : ℝ) ^ (d - 2)) *
      (((MOf m + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (kOf m) +
       ((4 * (kOf m) + 1 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ ((MOf m - 4 * kOf m) / (4 * kOf m + 1)))
  -- First show err m → 0 as m → ∞!
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    -- Both terms decay exponentially in kOf m ≥ m^(1/4) / 2 while polynomial factors are O(m^d)!
    have hpow1 : Tendsto (fun m : ℕ => ((m + 1 : ℝ) ^ d) * (1 / 2 : ℝ) ^ (kOf m)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun t : ℕ => ((t : ℝ) ^ (4 * d)) * (1 / 2 : ℝ) ^ t) atTop (𝓝 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one (4 * d) (by norm_num) (by norm_num)
      have hk_atTop : Tendsto kOf atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨2 * (b ^ 4 + 2), fun m hm => ?_⟩
        dsimp only [kOf]
        have h1 : b ^ 4 ≤ m / 2 - 1 := by omega
        have h2 : b ^ 2 ≤ Nat.sqrt (m / 2 - 1) := by
          rw [Nat.le_sqrt]; nlinarith
        rw [Nat.le_sqrt]; nlinarith
      have hcomp := (hbase.comp hk_atTop).const_mul ((64 : ℝ) ^ d)
      rw [mul_zero] at hcomp
      refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ hcomp
      filter_upwards [Filter.eventually_ge_atTop 1000] with m hm
      -- m + 1 ≤ 64 * (kOf m)^4 for m ≥ 1000
      have hk_pos : 2 ≤ kOf m := by
        dsimp only [kOf]
        have h1 : 16 ≤ m / 2 - 1 := by omega
        have h2 : 4 ≤ Nat.sqrt (m / 2 - 1) := (Nat.le_sqrt).mpr (by omega)
        exact (Nat.le_sqrt).mpr (by omega)
      have hm_le : (m + 1 : ℝ) ≤ 64 * ((kOf m : ℝ) ^ 4) := by
        have hsq1 : m / 2 - 1 < (Nat.sqrt (m / 2 - 1) + 1) ^ 2 := by
          simpa [pow_two] using Nat.lt_succ_sqrt (m / 2 - 1)
        have hsq2 : Nat.sqrt (m / 2 - 1) < (kOf m + 1) ^ 2 := by
          simpa [pow_two, kOf] using Nat.lt_succ_sqrt (Nat.sqrt (m / 2 - 1))
        have hnat : m + 1 ≤ 64 * (kOf m) ^ 4 := by
          have hk1 : kOf m + 1 ≤ 2 * kOf m := by omega
          have h3 : Nat.sqrt (m / 2 - 1) + 1 ≤ 4 * (kOf m) ^ 2 := by nlinarith
          have h4 : m / 2 - 1 < 16 * (kOf m) ^ 4 := by nlinarith
          omega
        exact_mod_cast hnat
      have hpow_le : (m + 1 : ℝ) ^ d ≤ (64 : ℝ) ^ d * ((kOf m : ℝ) ^ (4 * d)) := by
        calc (m + 1 : ℝ) ^ d ≤ (64 * (kOf m : ℝ) ^ 4) ^ d :=
              pow_le_pow_left₀ (by positivity) hm_le d
          _ = (64 : ℝ) ^ d * ((kOf m : ℝ) ^ 4) ^ d := mul_pow _ _ _
          _ = (64 : ℝ) ^ d * (kOf m : ℝ) ^ (4 * d) := by rw [← pow_mul]
      dsimp only [Function.comp_apply]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (kOf m)]
    have hpow2 : Tendsto (fun m : ℕ => ((m + 1 : ℝ) ^ d) * (3 / 4 : ℝ) ^ (kOf m)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun t : ℕ => ((t : ℝ) ^ (4 * d)) * (3 / 4 : ℝ) ^ t) atTop (𝓝 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one (4 * d) (by norm_num) (by norm_num)
      have hk_atTop : Tendsto kOf atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨2 * (b ^ 4 + 2), fun m hm => ?_⟩
        dsimp only [kOf]
        have h1 : b ^ 4 ≤ m / 2 - 1 := by omega
        have h2 : b ^ 2 ≤ Nat.sqrt (m / 2 - 1) := (Nat.le_sqrt).mpr (by nlinarith)
        exact (Nat.le_sqrt).mpr (by nlinarith)
      have hcomp := (hbase.comp hk_atTop).const_mul ((64 : ℝ) ^ d)
      rw [mul_zero] at hcomp
      refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ hcomp
      filter_upwards [Filter.eventually_ge_atTop 1000] with m hm
      have hk_pos : 2 ≤ kOf m := by
        dsimp only [kOf]
        have h1 : 16 ≤ m / 2 - 1 := by omega
        have h2 : 4 ≤ Nat.sqrt (m / 2 - 1) := (Nat.le_sqrt).mpr (by omega)
        exact (Nat.le_sqrt).mpr (by omega)
      have hm_le : (m + 1 : ℝ) ≤ 64 * ((kOf m : ℝ) ^ 4) := by
        have hsq1 : m / 2 - 1 < (Nat.sqrt (m / 2 - 1) + 1) ^ 2 := by
          simpa [pow_two] using Nat.lt_succ_sqrt (m / 2 - 1)
        have hsq2 : Nat.sqrt (m / 2 - 1) < (kOf m + 1) ^ 2 := by
          simpa [pow_two, kOf] using Nat.lt_succ_sqrt (Nat.sqrt (m / 2 - 1))
        have hnat : m + 1 ≤ 64 * (kOf m) ^ 4 := by
          have hk1 : kOf m + 1 ≤ 2 * kOf m := by omega
          have h3 : Nat.sqrt (m / 2 - 1) + 1 ≤ 4 * (kOf m) ^ 2 := by nlinarith
          have h4 : m / 2 - 1 < 16 * (kOf m) ^ 4 := by nlinarith
          omega
        exact_mod_cast hnat
      have hpow_le : (m + 1 : ℝ) ^ d ≤ (64 : ℝ) ^ d * ((kOf m : ℝ) ^ (4 * d)) := by
        calc (m + 1 : ℝ) ^ d ≤ (64 * (kOf m : ℝ) ^ 4) ^ d :=
              pow_le_pow_left₀ (by positivity) hm_le d
          _ = (64 : ℝ) ^ d * ((kOf m : ℝ) ^ 4) ^ d := mul_pow _ _ _
          _ = (64 : ℝ) ^ d * (kOf m : ℝ) ^ (4 * d) := by rw [← pow_mul]
      dsimp only [Function.comp_apply]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (kOf m)]
    have hsum : Tendsto (fun m : ℕ =>
        ((m + 1 : ℝ) ^ d) * (1 / 2 : ℝ) ^ (kOf m) +
        ((m + 1 : ℝ) ^ d) * (3 / 4 : ℝ) ^ (kOf m)) atTop (𝓝 0) := by
      simpa using hpow1.add hpow2
    refine squeeze_zero' (Eventually.of_forall fun m => by dsimp only [err]; positivity) ?_ hsum
    filter_upwards [Filter.eventually_ge_atTop 100000] with m hm
    dsimp only [err]
    have hM_ge : 40000 ≤ MOf m := by dsimp only [MOf]; omega
    have hk_le : kOf m ^ 4 ≤ MOf m := by
      have h1 : (kOf m) ^ 2 ≤ Nat.sqrt (MOf m) := by simpa [pow_two] using Nat.sqrt_le (Nat.sqrt (MOf m))
      have h2 : (Nat.sqrt (MOf m)) ^ 2 ≤ MOf m := by simpa [pow_two] using Nat.sqrt_le (MOf m)
      have h3 : (kOf m) ^ 4 = ((kOf m) ^ 2) ^ 2 := by ring
      rw [h3]; nlinarith
    have hk_ge : 10 ≤ kOf m := by
      dsimp only [kOf]
      have h1 : 10000 ≤ MOf m := by omega
      have h2 : 100 ≤ Nat.sqrt (MOf m) := (Nat.le_sqrt).mpr (by omega)
      exact (Nat.le_sqrt).mpr (by omega)
    have hk4_big : 100 * kOf m * kOf m ≤ kOf m ^ 4 := by
      have h2 : 100 ≤ kOf m ^ 2 := by nlinarith
      have h4 : kOf m ^ 4 = kOf m ^ 2 * kOf m ^ 2 := by ring
      rw [h4]; nlinarith
    have h4k_le : 4 * kOf m + 1 ≤ m + 1 := by
      have hle_m : MOf m ≤ m := by dsimp only [MOf]; omega
      nlinarith
    have hM1_le : MOf m + 1 ≤ m + 1 := by dsimp only [MOf]; omega
    have hdiv_ge : kOf m ≤ (MOf m - 4 * kOf m) / (4 * kOf m + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hsum : kOf m * (4 * kOf m + 1) + 4 * kOf m ≤ MOf m := by nlinarith
      omega
    have hpow_d : ((m + 1 : ℝ) ^ (d - 2)) * ((m + 1 : ℝ) ^ 2) = (m + 1 : ℝ) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [mul_add]
    refine add_le_add ?_ ?_
    · calc ((m + 1 : ℝ) ^ (d - 2)) * (((MOf m + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (kOf m))
          ≤ ((m + 1 : ℝ) ^ (d - 2)) * (((m + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (kOf m)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
            exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM1_le) 2
        _ = ((m + 1 : ℝ) ^ d) * (1 / 2 : ℝ) ^ (kOf m) := by rw [← mul_assoc, hpow_d]
    · calc ((m + 1 : ℝ) ^ (d - 2)) * (((4 * (kOf m) + 1 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ ((MOf m - 4 * kOf m) / (4 * kOf m + 1)))
          ≤ ((m + 1 : ℝ) ^ (d - 2)) * (((m + 1 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ (kOf m)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h4k_le) 2)
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hdiv_ge) (by positivity) (by positivity)
        _ = ((m + 1 : ℝ) ^ d) * (3 / 4 : ℝ) ^ (kOf m) := by rw [← mul_assoc, hpow_d]
  -- Lower bound μ (E m) ≥ ENNReal.ofReal (1 - err m) for all m ≥ 100000!
  have hlower : ∀ᶠ m in atTop, ENNReal.ofReal (1 - err m) ≤ μ (E m) := by
    filter_upwards [Filter.eventually_ge_atTop 100000] with m hm
    let M := MOf m
    let k := kOf m
    have h2M : 2 * M + 1 ≤ m := by dsimp only [M, MOf]; omega
    have hk_ge : 10 ≤ k := by
      dsimp only [k, kOf]
      have h1 : 10000 ≤ m / 2 - 1 := by omega
      have h2 : 100 ≤ Nat.sqrt (m / 2 - 1) := (Nat.le_sqrt).mpr (by omega)
      exact (Nat.le_sqrt).mpr (by omega)
    have hk4_le : k ^ 4 ≤ M := by
      have h1 : k ^ 2 ≤ Nat.sqrt M := by simpa [pow_two] using Nat.sqrt_le (Nat.sqrt M)
      have h2 : (Nat.sqrt M) ^ 2 ≤ M := by simpa [pow_two] using Nat.sqrt_le M
      have h3 : k ^ 4 = (k ^ 2) ^ 2 := by ring
      rw [h3]; nlinarith
    have hk4_big : 1000 * k ≤ k ^ 4 := by
      have h2 : 100 ≤ k ^ 2 := by nlinarith
      have h3 : 1000 ≤ k ^ 3 := by rw [pow_succ]; nlinarith
      rw [pow_succ]; nlinarith
    have hM_ge : 16 * k + 16 ≤ M := by omega
    -- Finite set of all fine vertices in [0, m]^d
    let Zset : Finset (Fin (d - 2) → ℤ) :=
      Fintype.piFinset (fun _ : Fin (d - 2) => Finset.Icc (0 : ℤ) (m : ℤ))
    let I : Finset (Vertex d) :=
      Fintype.piFinset (fun _ : Fin d => Finset.Icc (0 : ℤ) (m : ℤ))
    have hmem_I : ∀ p : Pt, ∀ z ∈ Zset, 0 ≤ p.1 → p.1 ≤ (m : ℤ) → 0 ≤ p.2 → p.2 ≤ (m : ℤ) →
        embed hd p z ∈ I := by
      intro p z hz hp1 hp2 hp3 hp4
      rw [Fintype.mem_piFinset]
      intro i
      dsimp only [embed]
      split_ifs with h0 h1
      · exact mem_Icc.mpr ⟨hp1, hp2⟩
      · exact mem_Icc.mpr ⟨hp3, hp4⟩
      · exact Fintype.mem_piFinset.mp hz ⟨i.1 - 2, by omega⟩
    -- Define the finite event AllSlicesGood on I → Bool
    let blockInI (z : Zset) (v : box2 M) : Finset I :=
      Finset.univ.filter (fun x : I => ∃ p ∈ block2 v.1, x.1 = embed hd p z.1)
    have hblock_card : ∀ (z : Zset) (v : box2 M), (blockInI z v).card = 4 := by
      intro z v
      symm
      rw [← block2_card v.1]
      refine Finset.card_bij
        (fun p hp => ⟨embed hd p z.1, hmem_I p z.1 z.2 (by
            have hv := v.2; simp only [box2, mem_product, mem_Icc] at hv
            simp only [block2, mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> omega)
          (by
            have hv := v.2; simp only [box2, mem_product, mem_Icc] at hv
            simp only [block2, mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> omega)
          (by
            have hv := v.2; simp only [box2, mem_product, mem_Icc] at hv
            simp only [block2, mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> omega)
          (by
            have hv := v.2; simp only [box2, mem_product, mem_Icc] at hv
            simp only [block2, mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> omega)⟩)
        ?_ ?_ ?_
      · intro p hp
        exact mem_filter.mpr ⟨mem_univ _, p, hp, rfl⟩
      · intro p₁ _ p₂ _ h
        exact (embed_inj hd (congrArg Subtype.val h)).1
      · intro x hx
        obtain ⟨p, hp, hxp⟩ := (mem_filter.mp hx).2
        exact ⟨p, hp, Subtype.ext hxp.symm⟩
    have hblock_disj : ∀ (z : Zset), Set.PairwiseDisjoint (Finset.univ : Finset (box2 M)) (blockInI z) := by
      intro z v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨p₁, hp₁, h1⟩ := (mem_filter.mp hx₁).2
      obtain ⟨p₂, hp₂, h2⟩ := (mem_filter.mp hx₂).2
      have hp : p₁ = p₂ := (embed_inj hd (h1.symm.trans h2)).1
      exact Finset.disjoint_left.mp (block2_disjoint (fun h => hne (Subtype.ext h))) hp₁ (hp ▸ hp₂)
    let AllGood : (I → Bool) → Prop := fun ω =>
      ∀ z : Zset, SliceGood M k (fun v : box2 M => decide (∀ x ∈ blockInI z v, ω x = true))
    -- 1. AllGood cylinder is contained in E m!
    have hcyl_sub : {η : Vertex d → Bool | AllGood (fun x : I => η x.1)} ⊆ E m := by
      intro η hη
      have hgood_slices : ∀ z : Fin (d - 2) → ℤ, (∀ j, 0 ≤ z j ∧ z j ≤ (m : ℤ)) →
          SliceGood M k (fun v : box2 M => decide (∀ p ∈ block2 v.1, η (embed hd p z) = true)) := by
        intro z hz
        have hzZ : z ∈ Zset := Fintype.mem_piFinset.mpr fun j => mem_Icc.mpr (hz j)
        have h1 := hη ⟨z, hzZ⟩
        have hfun : (fun v : box2 M => decide (∀ x ∈ blockInI ⟨z, hzZ⟩ v, η x.1 = true)) =
            (fun v : box2 M => decide (∀ p ∈ block2 v.1, η (embed hd p z) = true)) := by
          funext v
          congr 1
          apply propext
          constructor
          · intro hall p hp
            have hpmem : embed hd p z ∈ I := by
              have hv := v.2; simp only [box2, mem_product, mem_Icc] at hv
              simp only [block2, mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl <;> exact hmem_I _ z hzZ (by omega) (by omega) (by omega) (by omega)
            exact hall ⟨embed hd p z, hpmem⟩ (mem_filter.mpr ⟨mem_univ _, p, hp, rfl⟩)
          · intro hall x hx
            obtain ⟨p, hp, hxp⟩ := (mem_filter.mp hx).2
            rw [hxp]; exact hall p hp
        rwa [hfun] at h1
      obtain ⟨u, v, w, hwp, hwlen, hwsupp⟩ :=
        build_long_path_from_good_slices hd h2M (by omega) hM_ge η hgood_slices
      refine ⟨u, v, w, hwp, ?_, hwsupp⟩
      -- Show (1 / 32) * m^d ≤ w.length from (m + 1)^(d - 2) * (innerBox M k).card ≤ w.length + 1!
      have hI_ge : m ^ 2 / 16 ≤ (innerBox M k).card := by
        simp only [innerBox, Finset.card_product, Int.card_Icc]
        have hside2 : m / 3 ≤ Int.toNat ((M : ℤ) - 2 * (k : ℤ) + 1 - 2 * (k : ℤ)) := by
          have : 4 * k ≤ M / 10 := by omega
          dsimp only [M, MOf] at this ⊢
          omega
        have h3 : m ^ 2 / 16 ≤ (m / 3) * (m / 3) := by
          have hq3 := Nat.div_add_mod m 3
          have hm3 : m % 3 < 3 := Nat.mod_lt m (by norm_num)
          have hm3_ge : 1000 ≤ m / 3 := by omega
          have hsq : m ^ 2 ≤ 16 * ((m / 3) * (m / 3)) := by nlinarith only [hq3, hm3, hm3_ge]
          exact Nat.div_le_of_le_mul hsq
        exact h3.trans (Nat.mul_le_mul hside2 hside2)
      have hlen_nat : (m ^ 2 / 16) * m ^ (d - 2) ≤ w.length + 1 := by
        have h1 : m ^ (d - 2) ≤ (m + 1) ^ (d - 2) := Nat.pow_le_pow_left (Nat.le_succ m) _
        have h2 : (m ^ 2 / 16) * m ^ (d - 2) ≤ (m + 1) ^ (d - 2) * (innerBox M k).card := by
          rw [mul_comm]; exact Nat.mul_le_mul h1 hI_ge
        exact h2.trans hwlen
      have hlen_real : (1 / 32 : ℝ) * (m : ℝ) ^ d ≤ (w.length : ℝ) := by
        have hbig : (m ^ d : ℕ) ≤ 32 * w.length := by
          have hpow : m ^ d = m ^ 2 * m ^ (d - 2) := by
            rw [← pow_add, show 2 + (d - 2) = d by omega]
          have hmd : 100000 ≤ m ^ (d - 2) := by
            have h1 : 1 ≤ d - 2 := by omega
            calc 100000 ≤ m := hm
              _ = m ^ 1 := (pow_one m).symm
              _ ≤ m ^ (d - 2) := Nat.pow_le_pow_right (by omega) h1
          have hq16 : m ^ 2 ≤ 16 * (m ^ 2 / 16) + 16 := by
            have := Nat.div_add_mod (m ^ 2) 16
            have := Nat.mod_lt (m ^ 2) (by norm_num : 0 < 16)
            omega
          have h32 : m ^ 2 + 32 ≤ 32 * (m ^ 2 / 16) := by
            have : 100 ≤ m ^ 2 / 16 := by
              have : 1600 ≤ m ^ 2 := by nlinarith only [hm]
              omega
            omega
          rw [hpow]
          nlinarith only [hlen_nat, hmd, h32]
        have hbigR : (m : ℝ) ^ d ≤ 32 * (w.length : ℝ) := by exact_mod_cast hbig
        linarith only [hbigR]
      exact hlen_real
    -- 2. Probability of ¬ AllGood is ≤ err m!
    have hfail_le : ∑ ω ∈ Finset.univ.filter (fun ω : I → Bool => ¬ AllGood ω), prodWeight q.1 ω ≤ err m := by
      let Eslice : Zset → (I → Bool) → Prop := fun z ω =>
        ¬ SliceGood M k (fun v : box2 M => decide (∀ x ∈ blockInI z v, ω x = true))
      have himp : ∀ ω : I → Bool, ¬ AllGood ω →
          ∃ z ∈ (Finset.univ : Finset Zset), Eslice z ω := by
        intro ω hnot
        unfold AllGood at hnot
        push Not at hnot
        obtain ⟨z, hz⟩ := hnot
        exact ⟨z, mem_univ z, hz⟩
      refine (prodWeight_union_bound q.2.1 q.2.2 (Finset.univ : Finset Zset) _ Eslice himp).trans ?_
      have heach : ∀ z ∈ (Finset.univ : Finset Zset),
          ∑ ω ∈ Finset.univ.filter (Eslice z), prodWeight q.1 ω ≤
          ((M + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k +
          ((4 * k + 1 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ ((M - 4 * k) / (4 * k + 1)) := by
        intro z _
        have hfeq : Finset.univ.filter (Eslice z) =
            Finset.univ.filter (fun ω : I → Bool =>
              ¬ SliceGood M k (fun v : box2 M => decide (∀ x ∈ blockInI z v, ω x = true))) := by
          ext ω; simp [Eslice]
        rw [hfeq, pushforward_blocks q.1 (blockInI z) 4 (hblock_disj z) (hblock_card z)
          (fun ξ => ¬ SliceGood M k ξ)]
        exact prob_not_SliceGood (by omega) hM_ge hq4_0 hq4_1 hq4_bound
      have hZcard : (Fintype.card Zset : ℝ) = (m + 1 : ℝ) ^ (d - 2) := by
        rw [Fintype.card_coe]
        simp only [Zset, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        have h1 : Int.toNat ((m : ℤ) + 1 - 0) = m + 1 := by omega
        rw [h1]; push_cast; rfl
      calc ∑ z : Zset, ∑ ω ∈ Finset.univ.filter (Eslice z), prodWeight q.1 ω
          ≤ ∑ _z : Zset, (((M + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k +
              ((4 * k + 1 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ ((M - 4 * k) / (4 * k + 1))) :=
            Finset.sum_le_sum heach
        _ = (Fintype.card Zset : ℝ) * (((M + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k +
              ((4 * k + 1 : ℝ) ^ 2) * (3 / 4 : ℝ) ^ ((M - 4 * k) / (4 * k + 1))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = err m := by rw [hZcard]
    have hgood_ge : 1 - err m ≤ ∑ ω ∈ Finset.univ.filter AllGood, prodWeight q.1 ω := by
      have hcomp : Finset.univ.filter (fun ω : I → Bool => ¬ AllGood ω) =
          Finset.univ \ Finset.univ.filter AllGood := by
        ext ω; simp
      have hadd := Finset.sum_sdiff (f := prodWeight q.1) (filter_subset AllGood (Finset.univ : Finset (I → Bool)))
      rw [← hcomp, sum_prodWeight_eq_one] at hadd
      linarith only [hadd, hfail_le]
    calc ENNReal.ofReal (1 - err m)
        ≤ ENNReal.ofReal (∑ ω ∈ Finset.univ.filter AllGood, prodWeight q.1 ω) :=
          ENNReal.ofReal_le_ofReal hgood_ge
      _ = μ {η | AllGood (fun x : I => η x.1)} :=
          (infinitePi_preimage_restrict_eq_sum q I AllGood).symm
      _ ≤ μ (E m) := measure_mono hcyl_sub
  -- Upper bound μ (E m) ≤ 1 and conclude via sandwich!
  have hupper : ∀ᶠ m in atTop, μ (E m) ≤ (1 : ENNReal) :=
    Eventually.of_forall fun m => (measure_mono (Set.subset_univ (E m))).trans (by simp [μ])
  have hlim_lo : Tendsto (fun m : ℕ => ENNReal.ofReal (1 - err m)) atTop (𝓝 (1 : ENNReal)) := by
    have h1 : Tendsto (fun m : ℕ => 1 - err m) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub herr_tendsto
    have h2 := (ENNReal.continuous_ofReal.continuousAt).tendsto.comp h1
    rw [ENNReal.ofReal_one] at h2
    exact h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlower hupper

end

end OMA.Proof_mo_189431_R1_H2

theorem OMA.solution : OMA.R_mo_189431_R1.H2 :=
  OMA.Proof_mo_189431_R1_H2.h2_proof
