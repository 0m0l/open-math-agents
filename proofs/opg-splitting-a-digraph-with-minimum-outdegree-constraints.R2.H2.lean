import OMAReductions.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R2
import Mathlib

/-!
# opg-splitting-a-digraph-with-minimum-outdegree-constraints.R2.H2: `F(2,2) → ∀ d, F(d,d)`

Proves the diagonal transfer `F(2, 2) → ∀ d, F(d, d)` (the existence direction of
Christoph–Petrova–Steiner, arXiv:2310.08449) via elementary iterated neighborhood splitting:

1. **Squaring step (`F(s, s) → F(s², s²)` for `s ≥ 1`):** Given a threshold `f ≥ 1` for `F(s, s)`
   and any loopless digraph `D` on `V` with `δ⁺(D) ≥ f²`, form the bipartite subdivision digraph
   `D'` on `V ⊕ (V × Fin f)` by partitioning `f²` out-neighbors of each `v ∈ V` into `f` disjoint
   groups of size `f`, placing arcs `inl v → inr (v, j)` and `inr (v, j) → inl (enum v (j, ℓ))`.
   Then `D'` is loopless with `δ⁺(D') ≥ f`. Splitting `V(D') = A' ⊔ A'ᶜ` with `δ⁺ ≥ s` on both
   sides and projecting to `A = {v | inl v ∈ A'}` yields nonempty complementary parts with
   `δ⁺(D[A]) ≥ s²` and `δ⁺(D[Aᶜ]) ≥ s²`.
2. **Iteration & monotonicity:** Iterating `s ↦ s²` from `s = 2` yields `F(2^(2^r), 2^(2^r))` for
   all `r : ℕ`, and monotonicity (`d ≤ t → F(t, t) → F(d, d)`) gives `F(d, d)` for every `d : ℕ`.
-/

namespace OMA.Proof_opg_splitting_R2_H2

private def FProp (s t : ℕ) : Prop :=
  ∃ f : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj],
    (∀ v, ¬ D.Adj v v) → (∀ v, f ≤ (Finset.univ.filter (fun w => D.Adj v w)).card) →
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, s ≤ (A.filter (fun w => D.Adj v w)).card) ∧
      (∀ v ∈ Aᶜ, t ≤ (Aᶜ.filter (fun w => D.Adj v w)).card)

private lemma fprop_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (hf : FProp s₂ s₂) : FProp s₁ s₁ := by
  obtain ⟨f, hf⟩ := hf
  refine ⟨f, fun V _ _ _ D _ hloop hdeg => ?_⟩
  obtain ⟨A, hA1, hA2, hA3, hA4⟩ := hf V D hloop hdeg
  exact ⟨A, hA1, hA2, fun v hv => h.trans (hA3 v hv), fun v hv => h.trans (hA4 v hv)⟩

private lemma fprop_sq {s : ℕ} (hs : 1 ≤ s) (hf : FProp s s) : FProp (s * s) (s * s) := by
  classical
  obtain ⟨f₀, hf₀⟩ := hf
  let f : ℕ := max f₀ 1
  have hf_pos : 0 < f := by dsimp [f]; omega
  have hf_ge : f₀ ≤ f := le_max_left f₀ 1
  refine ⟨f * f, fun V _ _ _ D _ hloop hdeg => ?_⟩
  -- For each v : V, pick an injection Fin f × Fin f ↪ out-neighbors of v
  have hex_emb : ∀ v : V, ∃ e : Fin f × Fin f → V,
      Function.Injective e ∧ ∀ p, D.Adj v (e p) := by
    intro v
    let N := Finset.univ.filter (fun w => D.Adj v w)
    have hcard : Fintype.card (Fin f × Fin f) ≤ N.card := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact hdeg v
    have hle : Fintype.card (Fin f × Fin f) ≤ Fintype.card ↥(N : Set V) := by
      simpa [Fintype.card_coe] using hcard
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨fun p => (emb p).1, fun p₁ p₂ h => emb.injective (Subtype.ext h), fun p => ?_⟩
    exact (Finset.mem_filter.mp (emb p).2).2
  choose enum henum_inj henum_adj using hex_emb
  let V' : Type := V ⊕ (V × Fin f)
  let adj' : V' → V' → Prop := fun x y =>
    match x, y with
    | Sum.inl v, Sum.inr (v', _) => v = v'
    | Sum.inr (v, j), Sum.inl w => ∃ ℓ : Fin f, enum v (j, ℓ) = w
    | _, _ => False
  let D' : Digraph V' := ⟨adj'⟩
  have hloop' : ∀ x : V', ¬ D'.Adj x x := by
    intro x
    cases x with
    | inl v => exact id
    | inr p => exact id
  have hdeg' : ∀ x : V', f₀ ≤ (Finset.univ.filter (fun y => D'.Adj x y)).card := by
    intro x
    refine hf_ge.trans ?_
    cases x with
    | inl v =>
      have hinj : (Finset.univ : Finset (Fin f)).card ≤
          (Finset.univ.filter (fun y : V' => D'.Adj (Sum.inl v) y)).card := by
        refine Finset.card_le_card_of_injOn (fun j : Fin f => Sum.inr (v, j)) ?_ ?_
        · intro j _
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact rfl
        · intro j₁ _ j₂ _ h
          exact congrArg Prod.snd (Sum.inr.inj h)
      simpa using hinj
    | inr vj =>
      rcases vj with ⟨v, j⟩
      have hinj : (Finset.univ : Finset (Fin f)).card ≤
          (Finset.univ.filter (fun y : V' => D'.Adj (Sum.inr (v, j)) y)).card := by
        refine Finset.card_le_card_of_injOn (fun ℓ : Fin f => Sum.inl (enum v (j, ℓ))) ?_ ?_
        · intro ℓ _
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ℓ, rfl⟩
        · intro ℓ₁ _ ℓ₂ _ h
          have heq := henum_inj v (Sum.inl.inj h)
          exact congrArg Prod.snd heq
      simpa using hinj
  obtain ⟨A', hA'ne, hA'cne, hA'deg, hA'cdeg⟩ := hf₀ V' D' hloop' hdeg'
  let A : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ A')
  -- Helper that handles both A' and A'ᶜ symmetrically
  have hside : ∀ (S' : Finset V'), S'.Nonempty →
      (∀ x ∈ S', s ≤ (S'.filter (fun y => D'.Adj x y)).card) →
      let S : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ S')
      S.Nonempty ∧ ∀ v ∈ S, s * s ≤ (S.filter (fun w => D.Adj v w)).card := by
    intro S' hS'ne hS'deg S
    constructor
    · obtain ⟨x, hx⟩ := hS'ne
      cases x with
      | inl v => exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hx⟩⟩
      | inr vj =>
        have hpos : 0 < (S'.filter (fun y => D'.Adj (Sum.inr vj) y)).card :=
          lt_of_lt_of_le (by omega : 0 < s) (hS'deg _ hx)
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        obtain ⟨hyS', hyadj⟩ := Finset.mem_filter.mp hy
        cases y with
        | inl w => exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hyS'⟩⟩
        | inr _ => exact False.elim hyadj
    · intro v hv
      have hvS' : Sum.inl v ∈ S' := (Finset.mem_filter.mp hv).2
      let J : Finset (Fin f) := Finset.univ.filter (fun j => Sum.inr (v, j) ∈ S')
      have hJ_card : s ≤ J.card := by
        refine (hS'deg _ hvS').trans ?_
        have hsub : S'.filter (fun y => D'.Adj (Sum.inl v) y) ⊆
            J.image (fun j => Sum.inr (v, j)) := by
          intro y hy
          obtain ⟨hyS', hyadj⟩ := Finset.mem_filter.mp hy
          cases y with
          | inl _ => exact False.elim hyadj
          | inr vj =>
            rcases vj with ⟨v', j⟩
            change v = v' at hyadj
            subst hyadj
            exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyS'⟩, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      let L : Fin f → Finset (Fin f) := fun j =>
        Finset.univ.filter (fun ℓ => Sum.inl (enum v (j, ℓ)) ∈ S')
      have hL_card : ∀ j ∈ J, s ≤ (L j).card := by
        intro j hj
        have hjS' : Sum.inr (v, j) ∈ S' := (Finset.mem_filter.mp hj).2
        refine (hS'deg _ hjS').trans ?_
        have hsub : S'.filter (fun y => D'.Adj (Sum.inr (v, j)) y) ⊆
            (L j).image (fun ℓ => Sum.inl (enum v (j, ℓ))) := by
          intro y hy
          obtain ⟨hyS', hyadj⟩ := Finset.mem_filter.mp hy
          cases y with
          | inl w =>
            obtain ⟨ℓ, hℓ⟩ := hyadj
            subst hℓ
            exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hyS'⟩, rfl⟩
          | inr _ => exact False.elim hyadj
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hsig_le : (J.sigma L).card ≤ (S.filter (fun w => D.Adj v w)).card := by
        refine Finset.card_le_card_of_injOn (fun p : Σ _ : Fin f, Fin f => enum v (p.1, p.2)) ?_ ?_
        · rintro ⟨j, ℓ⟩ hp
          simp only [Finset.mem_coe, Finset.mem_sigma] at hp
          have hℓS' : Sum.inl (enum v (j, ℓ)) ∈ S' := (Finset.mem_filter.mp hp.2).2
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓS'⟩, henum_adj v (j, ℓ)⟩)
        · rintro ⟨j₁, ℓ₁⟩ _ ⟨j₂, ℓ₂⟩ _ h
          have heq := henum_inj v h
          have h1 : j₁ = j₂ := congrArg Prod.fst heq
          have h2 : ℓ₁ = ℓ₂ := congrArg Prod.snd heq
          subst h1; subst h2; rfl
      have hsig_ge : s * s ≤ (J.sigma L).card := by
        rw [Finset.card_sigma]
        calc s * s ≤ J.card * s := Nat.mul_le_mul_right s hJ_card
          _ = ∑ _j ∈ J, s := by simp [Finset.sum_const]
          _ ≤ ∑ j ∈ J, (L j).card := Finset.sum_le_sum hL_card
      exact hsig_ge.trans hsig_le
  have hA := hside A' hA'ne hA'deg
  have hAc := hside A'ᶜ hA'cne hA'cdeg
  have hAc_eq : Finset.univ.filter (fun v : V => Sum.inl v ∈ A'ᶜ) = Aᶜ := by
    ext v; simp [A]
  rw [hAc_eq] at hAc
  exact ⟨A, hA.1, hAc.1, hA.2, hAc.2⟩

private lemma fprop_tower (h2 : FProp 2 2) : ∀ r : ℕ, FProp (2 ^ (2 ^ r)) (2 ^ (2 ^ r))
  | 0 => by simpa using h2
  | r + 1 => by
    have ih := fprop_tower h2 r
    have hpos : 1 ≤ 2 ^ (2 ^ r) := Nat.one_le_pow _ _ (by omega)
    have hsq := fprop_sq hpos ih
    have hexp : 2 ^ (2 ^ r) * 2 ^ (2 ^ r) = 2 ^ (2 ^ (r + 1)) := by
      rw [← pow_add, pow_succ, mul_two]
    rwa [hexp] at hsq

end OMA.Proof_opg_splitting_R2_H2

theorem OMA.solution :
    OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R2.H2 := by
  intro h2 d
  have htower := OMA.Proof_opg_splitting_R2_H2.fprop_tower h2 d
  have hd_le : d ≤ 2 ^ (2 ^ d) := by
    have h1 : d ≤ 2 ^ d := Nat.le_of_lt Nat.lt_two_pow_self
    exact h1.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  exact OMA.Proof_opg_splitting_R2_H2.fprop_mono hd_le htower
