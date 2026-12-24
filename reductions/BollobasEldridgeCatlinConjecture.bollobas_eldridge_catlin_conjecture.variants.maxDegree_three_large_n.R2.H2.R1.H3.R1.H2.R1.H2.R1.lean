import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the host-side leaf by the structure of the dense half of the host.

- H1: the host has two disjoint quarters with almost no edges between them. The dense half is almost
  two disjoint cliques, so the parity of its sides matters.
- H2: no such pair. Then the dense half keeps a perfect matching after few vertices are removed.

Proved toolkit for both leaves (import this file to use it):
- `tutte_dich`: a perfect matching, or a split into odd sides without edges between them.
- `switch2`: minimum-conflict switching that moves paired vertices together.
- `label_perm`, `conj_perm`, `pairing`: bijections with labels that respect pairings.
- `finish`: an explicit placement of a small set, a pairing of the free dense half and counting
  bounds give the full embedding.
-/

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H2_R1

/-- The dense half is almost split: two disjoint quarters with almost no edges between them. -/
def H1 : Prop :=
  ∀ ε₃ : ℝ, 0 < ε₃ → ε₃ ≤ 1 / 8 →
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₃ ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj] (d : Fin n → Fin 3),
      F.maxDegree ≤ 3 →
      (∀ u v : Fin n, F.Adj u v → d u = d v → d u = 2) →
      (∀ u v w : Fin n, d u = 2 → d v = 2 → d w = 2 → F.Adj u v → F.Adj u w → v = w) →
      (Finset.univ.filter fun v => d v = 2).card = n / 2 →
      (Finset.univ.filter fun v => d v = 0).card ≤ (Finset.univ.filter fun v => d v = 1).card + 1 →
      (Finset.univ.filter fun v => d v = 1).card ≤ (Finset.univ.filter fun v => d v = 0).card + 1 →
      (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
      (∃ S : Fin 2 → Finset (Fin n), Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        ∀ i, (1 / 4 - ε) * (n : ℝ) ≤ ((S i).card : ℝ) ∧
          (((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2) →
      (¬ (∃ S : Fin 3 → Finset (Fin n), Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        ∀ i, (1 / 4 - ε₃) * (n : ℝ) ≤ ((S i).card : ℝ) ∧
          (((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε₃ * (n : ℝ) ^ 2)) →
      (∃ A B : Finset (Fin n), Disjoint A B ∧ (1 / 4 - ε) * (n : ℝ) ≤ (A.card : ℝ) ∧
        (1 / 4 - ε) * (n : ℝ) ≤ (B.card : ℝ) ∧
        (((A ×ˢ B).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2) →
      ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v)

/-- The dense half is not almost split. -/
def H2 : Prop :=
  ∀ ε₃ : ℝ, 0 < ε₃ → ε₃ ≤ 1 / 8 → ∀ ε₄ : ℝ, 0 < ε₄ → ε₄ ≤ ε₃ →
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₄ ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj] (d : Fin n → Fin 3),
      F.maxDegree ≤ 3 →
      (∀ u v : Fin n, F.Adj u v → d u = d v → d u = 2) →
      (∀ u v w : Fin n, d u = 2 → d v = 2 → d w = 2 → F.Adj u v → F.Adj u w → v = w) →
      (Finset.univ.filter fun v => d v = 2).card = n / 2 →
      (Finset.univ.filter fun v => d v = 0).card ≤ (Finset.univ.filter fun v => d v = 1).card + 1 →
      (Finset.univ.filter fun v => d v = 1).card ≤ (Finset.univ.filter fun v => d v = 0).card + 1 →
      (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
      (∃ S : Fin 2 → Finset (Fin n), Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        ∀ i, (1 / 4 - ε) * (n : ℝ) ≤ ((S i).card : ℝ) ∧
          (((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2) →
      (¬ (∃ S : Fin 3 → Finset (Fin n), Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        ∀ i, (1 / 4 - ε₃) * (n : ℝ) ≤ ((S i).card : ℝ) ∧
          (((S i ×ˢ S i).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε₃ * (n : ℝ) ^ 2)) →
      (¬ (∃ A B : Finset (Fin n), Disjoint A B ∧ (1 / 4 - ε₄) * (n : ℝ) ≤ (A.card : ℝ) ∧
        (1 / 4 - ε₄) * (n : ℝ) ≤ (B.card : ℝ) ∧
        (((A ×ˢ B).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε₄ * (n : ℝ) ^ 2)) →
      ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v)

open Finset


set_option maxHeartbeats 1600000 in
theorem tutte_dich {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V) (δ s : ℕ)
    (hev : Even (Fintype.card V)) (hδ : ∀ v, δ ≤ (K.neighborSet v).ncard)
    (hc : Fintype.card V ≤ 2 * δ + s) (hs : s + 10 ≤ δ)
    (hind : ∀ J : Finset V, (∀ u ∈ J, ∀ v ∈ J, ¬ K.Adj u v) → J.card < δ) :
    (∃ ν : V → V, (∀ v, ν (ν v) = v) ∧ ∀ v, K.Adj v (ν v)) ∨
    ∃ A : Finset V, Odd A.card ∧ ∀ u ∈ A, ∀ v, v ∉ A → ¬ K.Adj u v := by
  classical
  by_cases hM : ∃ M : K.Subgraph, M.IsPerfectMatching
  · left
    obtain ⟨M, hM⟩ := hM
    have h := SimpleGraph.Subgraph.isPerfectMatching_iff.1 hM
    choose ν h1 h2 using h
    exact ⟨ν, fun v => (h2 (ν v) v (h1 v).symm).symm, fun v => (h1 v).adj_sub⟩
  right
  rw [SimpleGraph.tutte] at hM
  push Not at hM
  obtain ⟨U, hU⟩ := hM
  unfold SimpleGraph.IsTutteViolator at hU
  set Dl := (⊤ : K.Subgraph).deleteVerts U with hDl
  set Q := Dl.coe with hQ
  have hmem : ∀ x : V, x ∈ Dl.verts ↔ x ∉ U := by
    intro x; simp [hDl]
  have hadj : ∀ a b : Dl.verts, K.Adj a.1 b.1 → Q.Adj a b := by
    intro a b h
    have ha := (hmem a.1).1 a.2
    have hb := (hmem b.1).1 b.2
    simp [hQ, hDl, ha, hb, h]
  have hcomp : ∀ a b : Dl.verts, K.Adj a.1 b.1 → Q.connectedComponentMk a = Q.connectedComponentMk b :=
    fun a b h => SimpleGraph.ConnectedComponent.sound (hadj a b h).reachable
  have hcardT : Nat.card Dl.verts + U.ncard = Fintype.card V := by
    have h1 : Dl.verts = Uᶜ := by ext x; simp [hmem]
    rw [h1, Nat.card_coe_set_eq, add_comm, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  have hpar := SimpleGraph.odd_ncard_oddComponents Q
  -- size of components
  have hsz : ∀ c : Q.ConnectedComponent, δ + 1 ≤ U.ncard + c.supp.ncard := by
    intro c
    obtain ⟨v, rfl⟩ := c.exists_rep
    change δ + 1 ≤ U.ncard + (Q.connectedComponentMk v).supp.ncard
    have hsub : insert v.1 (K.neighborSet v.1) ⊆
        U ∪ Subtype.val '' (Q.connectedComponentMk v).supp := by
      intro x hx
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      right
      refine ⟨⟨x, (hmem x).2 hxU⟩, ?_, rfl⟩
      rcases hx with rfl | hx
      · rfl
      · exact hcomp _ _ (show K.Adj x v.1 from (show K.Adj v.1 x from hx).symm)
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 := Set.ncard_union_le U (Subtype.val '' (Q.connectedComponentMk v).supp)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at h2
    rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _)] at h1
    have := hδ v.1
    omega
  let Om : Finset Q.ConnectedComponent := Q.oddComponents.toFinset
  have hOm : Om.card = Q.oddComponents.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hsum : Om.card * (δ + 1 - U.ncard) ≤ Nat.card Dl.verts := by
    calc Om.card * (δ + 1 - U.ncard) = ∑ _c ∈ Om, (δ + 1 - U.ncard) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ Om, c.supp.toFinset.card := by
          refine sum_le_sum fun c _ => ?_
          rw [← Set.ncard_eq_toFinset_card']
          have := hsz c
          omega
      _ = (Om.biUnion fun c => c.supp.toFinset).card := by
          rw [card_biUnion]
          intro c _ c' _ hne
          change Disjoint c.supp.toFinset c'.supp.toFinset
          rw [disjoint_left]
          intro x hx hx'
          rw [Set.mem_toFinset] at hx hx'
          exact hne (hx.symm.trans hx')
      _ ≤ Nat.card Dl.verts := by
          rw [Nat.card_eq_fintype_card]
          exact card_le_univ _
  by_cases hU0 : U.ncard = 0
  · have hUe : U = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 hU0
    have hpos : 0 < Q.oddComponents.ncard := by omega
    obtain ⟨c, hcO⟩ := (Set.ncard_pos (Set.toFinite _)).1 hpos
    refine ⟨(Subtype.val '' c.supp).toFinset, ?_, ?_⟩
    · rw [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ Subtype.val_injective]
      exact hcO
    · intro u hu v hv huv
      rw [Set.mem_toFinset] at hu hv
      obtain ⟨u', hu', rfl⟩ := hu
      apply hv
      have hvD : v ∈ Dl.verts := (hmem v).2 (by simp [hUe])
      exact ⟨⟨v, hvD⟩, (hcomp u' ⟨v, hvD⟩ huv).symm.trans hu', rfl⟩
  exfalso
  let J : Finset V := Om.image fun c => (Quot.out c).1
  have hout : ∀ c : Q.ConnectedComponent, Q.connectedComponentMk (Quot.out c) = c := fun c => Quot.out_eq c
  have hJc : J.card = Om.card := by
    refine card_image_of_injective _ fun c c' h => ?_
    rw [← hout c, ← hout c', Subtype.ext h]
  have hJ := hind J (by
    intro u hu v hv huv
    obtain ⟨c, _, rfl⟩ := mem_image.1 hu
    obtain ⟨c', _, rfl⟩ := mem_image.1 hv
    have h := hcomp _ _ huv
    rw [hout, hout] at h
    subst h
    exact K.irrefl huv)
  rw [Nat.odd_iff, Nat.odd_iff] at hpar
  obtain ⟨r, hr⟩ := hev
  have hq : U.ncard + 2 ≤ Om.card := by omega
  obtain ⟨m, hm⟩ : ∃ m, δ = U.ncard + m := ⟨δ - U.ncard, by omega⟩
  have h1 : (U.ncard + 2) * (m + 1) ≤ Om.card * (δ + 1 - U.ncard) :=
    Nat.mul_le_mul hq (by omega)
  have h2 : (U.ncard + 2) * (m + 1) ≤ 2 * δ + s - U.ncard := by omega
  have hm3 : 3 ≤ m := by omega
  have hk1 : 1 ≤ U.ncard := by omega
  generalize U.ncard = k at *
  have h3 : (k + 2) * (m + 1) + k ≤ 2 * δ + s := by omega
  subst hm
  nlinarith [Nat.mul_le_mul hk1 hm3, mul_nonneg (Nat.zero_le (k-1)) (Nat.zero_le (m-1)), Nat.sub_add_cancel hk1, Nat.sub_add_cancel (show 1 ≤ m by omega)]

/-- Swap a unit `{u, μ u}` with a unit `{w, μ w}`. -/
theorem exists_sw {n : ℕ} (μ : Fin n → Fin n) (hμ : ∀ u, μ (μ u) = u) (u w : Fin n) (huw : w ≠ u)
    (hw' : w ≠ μ u) (hfix : μ u = u ↔ μ w = w) :
    ∃ s : Equiv.Perm (Fin n), s u = w ∧ s w = u ∧ s (μ u) = μ w ∧ s (μ w) = μ u ∧
      (∀ x, x ≠ u → x ≠ w → x ≠ μ u → x ≠ μ w → s x = x) ∧ ∀ x, s (μ x) = μ (s x) := by
  have key : ∃ s : Equiv.Perm (Fin n), s u = w ∧ s w = u ∧ s (μ u) = μ w ∧ s (μ w) = μ u ∧
      (∀ x, x ≠ u → x ≠ w → x ≠ μ u → x ≠ μ w → s x = x) := by
    by_cases h : μ u = u
    · have h' := hfix.1 h
      refine ⟨Equiv.swap u w, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · rw [h, h']; simp
      · rw [h, h']; simp
      · intro x a b _ _; exact Equiv.swap_apply_of_ne_of_ne a b
    · have h' : μ w ≠ w := fun e => h (hfix.2 e)
      have e1 : u ≠ μ w := by rintro e; apply hw'; rw [e, hμ]
      have e2 : μ u ≠ μ w := fun e => huw (by rw [← hμ w, ← e, hμ])
      refine ⟨(Equiv.swap u w).trans (Equiv.swap (μ u) (μ w)), ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hw' h'.symm
      · simp only [Equiv.trans_apply, Equiv.swap_apply_right]
        exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h) e1
      · simp only [Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne h hw'.symm, Equiv.swap_apply_left]
      · simp only [Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne e1.symm h', Equiv.swap_apply_right]
      · intro x a b c d
        simp only [Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne a b, Equiv.swap_apply_of_ne_of_ne c d]
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := key
  refine ⟨s, h1, h2, h3, h4, h5, fun x => ?_⟩
  by_cases a : x = u
  · rw [a, h3, h1]
  by_cases b : x = w
  · rw [b, h4, h2]
  by_cases c : x = μ u
  · rw [c, hμ, h1, h3, hμ]
  by_cases d : x = μ w
  · rw [d, hμ, h2, h4, hμ]
  rw [h5 x a b c d, h5 (μ x)]
  · intro e; exact c (by rw [← e, hμ])
  · intro e; exact d (by rw [← e, hμ])
  · intro e; exact a (by rw [← hμ x, e, hμ])
  · intro e; exact b (by rw [← hμ x, e, hμ])

set_option maxHeartbeats 3200000 in
/-- Minimum-conflict switching of units. `μ` pairs guest vertices, `ν` pairs host vertices, `Z` is
fixed, `R` is the relation of classes between which free guest edges run. -/
theorem switch2 {n : ℕ} (F G : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel G.Adj]
    (c b : Fin n → Fin 4) (R : Fin 4 → Fin 4 → Prop) [DecidableRel R] (hRs : ∀ i j, R i j → R j i)
    (hRi : ∀ i, ¬ R i i) (μ ν : Fin n → Fin n)
    (Z : Finset (Fin n)) (σ₀ : Equiv.Perm (Fin n)) (e : ℕ) (a : Fin 4 → ℕ)
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3)
    (hμ : ∀ u, μ (μ u) = u) (hcμ : ∀ u, c (μ u) = c u)
    (hfix : ∀ u w, c u = c w → u ∉ Z → w ∉ Z → (μ u = u ↔ μ w = w))
    (hσμ : ∀ u, σ₀ (μ u) = ν (σ₀ u)) (hZμ : ∀ u ∈ Z, μ u ∈ Z)
    (hν : ∀ u, u ∉ Z → ¬ G.Adj (σ₀ u) (ν (σ₀ u)))
    (hcb : ∀ u, b (σ₀ u) = c u)
    (hZZ : ∀ u ∈ Z, ∀ v ∈ Z, F.Adj u v → ¬ G.Adj (σ₀ u) (σ₀ v))
    (hbi : ∀ u v, F.Adj u v → u ∉ Z → R (c u) (c v) ∨ v = μ u)
    (htyp : ∀ u, u ∉ Z → ∀ i, R i (c u) → (univ.filter fun x => G.Adj (σ₀ u) x ∧ b x = i).card ≤ e)
    (hexc : ∀ u, u ∉ Z → ∑ q ∈ Z.filter (fun q => F.Adj u q ∧ R (c u) (c q)),
      (univ.filter fun x => G.Adj (σ₀ q) x ∧ b x = c u).card ≤ a (c u))
    (hsize : ∀ u, u ∉ Z → Z.card + 1 + 2 * a (c u) + 30 * e < (univ.filter fun w => c w = c u).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ u v, F.Adj u v → ¬ G.Adj (σ u) (σ v) := by
  classical
  let Q : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun σ => (∀ u, b (σ u) = c u) ∧ (∀ u ∈ Z, σ u = σ₀ u) ∧ ∀ u, σ (μ u) = ν (σ u)
  let bad : Equiv.Perm (Fin n) → Finset (Fin n × Fin n) := fun σ =>
    univ.filter fun p => F.Adj p.1 p.2 ∧ G.Adj (σ p.1) (σ p.2)
  have hQ : Q.Nonempty := ⟨σ₀, by simp [Q, hcb, hσμ]⟩
  obtain ⟨σ, hσQ, hmin⟩ := exists_min_image Q (fun τ => (bad τ).card) hQ
  obtain ⟨hσb, hσZ, hσν⟩ := (mem_filter.1 hσQ).2
  -- images of free vertices are images of free vertices under the first placement
  have hfree : ∀ u, u ∉ Z → ∃ u', u' ∉ Z ∧ σ₀ u' = σ u ∧ c u' = c u := by
    intro u hu
    refine ⟨σ₀.symm (σ u), fun h => hu ?_, σ₀.apply_symm_apply _, ?_⟩
    · have h4 := hσZ _ h
      rw [σ₀.apply_symm_apply] at h4
      rw [← σ.injective h4]; exact h
    · rw [← hcb, σ₀.apply_symm_apply, hσb]
  have htyp' : ∀ u, u ∉ Z → ∀ i, R i (c u) → (univ.filter fun w => G.Adj (σ u) (σ w) ∧ c w = i).card ≤ e := by
    intro u hu i hi
    obtain ⟨u', h1, h2, h3⟩ := hfree u hu
    have h := htyp u' h1 i (by rw [h3]; exact hi)
    rw [h2] at h
    refine le_trans (le_of_eq ?_) h
    refine card_bij (fun w _ => σ w) ?_ (fun _ _ _ _ h => σ.injective h) ?_
    · intro w hw; simpa [hσb] using hw
    · intro y hy
      refine ⟨σ.symm y, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply] at hy ⊢
      exact ⟨hy.1, by rw [← hσb, Equiv.apply_symm_apply]; exact hy.2⟩
  have hν' : ∀ u, u ∉ Z → ¬ G.Adj (σ u) (σ (μ u)) := by
    intro u hu
    obtain ⟨u', h1, h2, -⟩ := hfree u hu
    rw [hσν, ← h2]
    exact hν u' h1
  have hμZ : ∀ u, u ∉ Z → μ u ∉ Z := fun u hu h => hu (by rw [← hμ u]; exact hZμ _ h)
  -- vertices blocked by the neighbours of `z`
  have hB1 : ∀ z, z ∉ Z → ((univ.filter fun q => F.Adj z q ∧ R (c z) (c q)).biUnion fun q =>
      univ.filter fun w => G.Adj (σ q) (σ w) ∧ c w = c z).card ≤ 3 * e + a (c z) := by
    intro z hz
    refine card_biUnion_le.trans ?_
    rw [← sum_filter_add_sum_filter_not _ (fun q => q ∈ Z), add_comm]
    refine Nat.add_le_add ?_ ?_
    · calc _ ≤ ∑ _q ∈ (univ.filter fun q => F.Adj z q ∧ R (c z) (c q)).filter (fun q => ¬ q ∈ Z), e := by
            refine sum_le_sum fun q hq => ?_
            obtain ⟨h1, h2⟩ := mem_filter.1 hq
            exact htyp' q h2 (c z) (mem_filter.1 h1).2.2
        _ ≤ 3 * e := by
            rw [sum_const, smul_eq_mul]
            refine Nat.mul_le_mul_right _ (le_trans (card_le_card ?_) (hF z))
            intro q hq
            exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 hq).1).2.1⟩
    · refine le_trans (le_of_eq ?_) (hexc z hz)
      refine sum_congr ?_ fun q hq => ?_
      · ext q; simp only [mem_filter, mem_univ, true_and]; tauto
      · rw [hσZ q (mem_filter.1 hq).1]
        refine card_bij (fun w _ => σ w) ?_ (fun _ _ _ _ h => σ.injective h) ?_
        · intro w hw; simpa [hσb] using hw
        · intro y hy
          refine ⟨σ.symm y, ?_, by simp⟩
          simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply] at hy ⊢
          exact ⟨hy.1, by rw [← hσb, Equiv.apply_symm_apply]; exact hy.2⟩
  have hB2 : ∀ z, z ∉ Z → ((univ.filter fun y => G.Adj (σ z) (σ y) ∧ R (c y) (c z)).biUnion fun y =>
      univ.filter fun w => F.Adj y w).card ≤ 12 * e := by
    intro z hz
    refine (card_biUnion_le_card_mul _ _ 3 (fun y _ => hF y)).trans ?_
    have : (univ.filter fun y => G.Adj (σ z) (σ y) ∧ R (c y) (c z)).card ≤ 4 * e := by
      have h1 : (univ.filter fun y => G.Adj (σ z) (σ y) ∧ R (c y) (c z)) ⊆
          (univ.filter fun i => R i (c z)).biUnion fun i =>
            univ.filter fun y => G.Adj (σ z) (σ y) ∧ c y = i := by
        intro y hy
        simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hy ⊢
        exact ⟨c y, hy.2, hy.1, rfl⟩
      refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ e fun i hi =>
        htyp' z hz i (mem_filter.1 hi).2).trans (Nat.mul_le_mul_right _ ?_))
      exact (card_le_univ _).trans (by simp)
    omega
  have hpre : ∀ S : Finset (Fin n), (univ.filter fun w => μ w ∈ S).card = S.card := by
    intro S
    refine card_bij (fun w _ => μ w) ?_ ?_ ?_
    · intro w hw; simpa using hw
    · intro x _ y _ h; rw [← hμ x, h, hμ]
    · intro y hy; exact ⟨μ y, by simpa [hμ] using hy, hμ y⟩
  refine ⟨σ, ?_⟩
  have key : ∀ u v, u ∉ Z → F.Adj u v → ¬ G.Adj (σ u) (σ v) := by
    intro u v huZ huv hG
    have huZ' := hμZ u huZ
    have hRuv : R (c u) (c v) := by
      rcases hbi u v huv huZ with h | h
      · exact h
      · rw [h] at hG; exact absurd hG (hν' u huZ)
    set A1 : Fin n → Finset (Fin n) := fun z => (univ.filter fun q => F.Adj z q ∧ R (c z) (c q)).biUnion fun q =>
      univ.filter fun w => G.Adj (σ q) (σ w) ∧ c w = c z with hA1
    set A2 : Fin n → Finset (Fin n) := fun z => (univ.filter fun y => G.Adj (σ z) (σ y) ∧ R (c y) (c z)).biUnion fun y =>
      univ.filter fun w => F.Adj y w with hA2
    have hex : ∃ w, c w = c u ∧ w ∉ Z ∧ w ≠ μ u ∧ w ∉ A1 u ∧ w ∉ A2 u ∧ μ w ∉ A1 (μ u) ∧ μ w ∉ A2 (μ u) := by
      by_contra hno
      push Not at hno
      have hsub : (univ.filter fun w => c w = c u) ⊆ Z ∪ ({μ u} ∪ (A1 u ∪ (A2 u ∪
          ((univ.filter fun w => μ w ∈ A1 (μ u)) ∪ (univ.filter fun w => μ w ∈ A2 (μ u)))))) := by
        intro w hw
        have hw := (mem_filter.1 hw).2
        by_contra hn
        simp only [mem_union, mem_singleton, mem_filter, mem_univ, true_and, not_or] at hn
        obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hn
        exact n6 (hno w hw n1 n2 n3 n4 n5)
      have h3 := card_le_card hsub
      have k1 := card_union_le Z ({μ u} ∪ (A1 u ∪ (A2 u ∪
          ((univ.filter fun w => μ w ∈ A1 (μ u)) ∪ (univ.filter fun w => μ w ∈ A2 (μ u))))))
      have k2 := card_union_le {μ u} (A1 u ∪ (A2 u ∪
          ((univ.filter fun w => μ w ∈ A1 (μ u)) ∪ (univ.filter fun w => μ w ∈ A2 (μ u)))))
      have k3 := card_union_le (A1 u) (A2 u ∪
          ((univ.filter fun w => μ w ∈ A1 (μ u)) ∪ (univ.filter fun w => μ w ∈ A2 (μ u))))
      have k4 := card_union_le (A2 u)
          ((univ.filter fun w => μ w ∈ A1 (μ u)) ∪ (univ.filter fun w => μ w ∈ A2 (μ u)))
      have k5 := card_union_le (univ.filter fun w => μ w ∈ A1 (μ u)) (univ.filter fun w => μ w ∈ A2 (μ u))
      rw [hpre, hpre] at k5
      have b1 := hB1 u huZ
      have b2 := hB2 u huZ
      have b3 := hB1 (μ u) huZ'
      have b4 := hB2 (μ u) huZ'
      have hcm := hcμ u
      have hs := hsize u huZ
      have c1 : ({μ u} : Finset (Fin n)).card = 1 := card_singleton _
      change (A1 u).card ≤ _ at b1
      change (A2 u).card ≤ _ at b2
      change (A1 (μ u)).card ≤ _ at b3
      change (A2 (μ u)).card ≤ _ at b4
      rw [hcm] at b3
      omega
    obtain ⟨w, hwc, hwZ, hwμ, hw1, hw2, hw3, hw4⟩ := hex
    have hwZ' := hμZ w hwZ
    have hwu : w ≠ u := by
      rintro rfl
      exact hw1 (mem_biUnion.2 ⟨v, by simp [huv, hRuv], by simpa using hG.symm⟩)
    obtain ⟨s, s1, s2, s3, s4, s5, s6⟩ := exists_sw μ hμ u w hwu hwμ (hfix u w hwc.symm huZ hwZ)
    have hsc : ∀ x, c (s x) = c x := by
      intro x
      by_cases a1 : x = u
      · rw [a1, s1, hwc]
      by_cases a2 : x = w
      · rw [a2, s2, hwc]
      by_cases a3 : x = μ u
      · rw [a3, s3, hcμ, hcμ, hwc]
      by_cases a4 : x = μ w
      · rw [a4, s4, hcμ, hcμ, hwc]
      rw [s5 x a1 a2 a3 a4]
    let τ : Equiv.Perm (Fin n) := s.trans σ
    have hτ : ∀ x, τ x = σ (s x) := fun x => rfl
    have hsR : ∀ q, R (c u) (c q) → s q = q := by
      intro q hq
      refine s5 q ?_ ?_ ?_ ?_ <;> rintro rfl
      · exact hRi _ hq
      · rw [hwc] at hq; exact hRi _ hq
      · rw [hcμ] at hq; exact hRi _ hq
      · rw [hcμ, hwc] at hq; exact hRi _ hq
    have hτQ : τ ∈ Q := by
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩
      · intro x; rw [hτ, hσb, hsc]
      · intro x hx
        rw [hτ, s5 x (fun h => huZ (h ▸ hx)) (fun h => hwZ (h ▸ hx)) (fun h => huZ' (h ▸ hx))
          (fun h => hwZ' (h ▸ hx)), hσZ x hx]
      · intro x; rw [hτ, hτ, s6, hσν]
    have good : ∀ z, (z = u ∨ z = w ∨ z = μ u ∨ z = μ w) → ∀ q, F.Adj z q → ¬ G.Adj (τ z) (τ q) := by
      intro z hz q hq hGq
      have hzZ : z ∉ Z := by rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hzc : c z = c u := by
        rcases hz with rfl | rfl | rfl | rfl
        · rfl
        · exact hwc
        · exact hcμ _
        · rw [hcμ]; exact hwc
      have hsz : s z ∉ Z := by
        rcases hz with rfl | rfl | rfl | rfl
        · rw [s1]; exact hwZ
        · rw [s2]; exact huZ
        · rw [s3]; exact hwZ'
        · rw [s4]; exact huZ'
      rcases hbi z q hq hzZ with h | h
      · rw [hzc] at h
        rw [hτ, hτ, hsR q h] at hGq
        rcases hz with rfl | rfl | rfl | rfl
        · rw [s1] at hGq
          exact hw1 (mem_biUnion.2 ⟨q, by simp [hq, h], by simp [hGq.symm, hwc]⟩)
        · rw [s2] at hGq
          exact hw2 (mem_biUnion.2 ⟨q, by simp [hGq, hRs _ _ h], by simp [hq.symm]⟩)
        · rw [s3] at hGq
          exact hw3 (mem_biUnion.2 ⟨q, by simp [hq, hcμ, h], by simp [hGq.symm, hcμ, hwc]⟩)
        · rw [s4] at hGq
          exact hw4 (mem_biUnion.2 ⟨q, by simp [hGq, hcμ, hRs _ _ h], by simp [hq.symm]⟩)
      · rw [h, hτ, hτ, s6] at hGq
        exact hν' _ hsz hGq
    have hlt : (bad τ).card < (bad σ).card := by
      refine card_lt_card ((ssubset_iff_of_subset ?_).2 ⟨(u, v), ?_, ?_⟩)
      · rintro ⟨p, q⟩ hpq
        simp only [bad, mem_filter, mem_univ, true_and] at hpq ⊢
        have hp : s p = p := by
          refine s5 p ?_ ?_ ?_ ?_ <;> intro h <;> exact good p (by tauto) q hpq.1 hpq.2
        have hq : s q = q := by
          refine s5 q ?_ ?_ ?_ ?_ <;> intro h <;> exact good q (by tauto) p hpq.1.symm hpq.2.symm
        rw [hτ, hτ, hp, hq] at hpq
        exact hpq
      · simp [bad, huv, hG]
      · intro h
        simp only [bad, mem_filter, mem_univ, true_and] at h
        exact good u (Or.inl rfl) v h.1 h.2
    exact absurd (hmin τ hτQ) (not_le.2 hlt)
  intro u v huv
  by_cases hu : u ∈ Z
  · by_cases hv : v ∈ Z
    · rw [hσZ u hu, hσZ v hv]; exact hZZ u hu v hv huv
    · exact fun h => key v u hv huv.symm h.symm
  · exact key u v hu huv

/-- A bijection that respects labels. -/
theorem label_perm {n : ℕ} {L : Type*} [DecidableEq L] (c b : Fin n → L)
    (h : ∀ i, (univ.filter fun u => c u = i).card = (univ.filter fun x => b x = i).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ u, b (σ u) = c u := by
  classical
  have he : ∀ i, Nonempty ({u // c u = i} ≃ {x // b x = i}) := fun i =>
    ⟨Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using h i)⟩
  let E := fun i => Classical.choice (he i)
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.trans ((Equiv.sigmaCongrRight E).trans
    (Equiv.sigmaFiberEquiv b)), fun u => ?_⟩
  simp only [Equiv.trans_apply, Equiv.sigmaFiberEquiv, Equiv.coe_fn_symm_mk, Equiv.sigmaCongrRight_apply,
    Equiv.coe_fn_mk]
  exact (E (c u) ⟨u, rfl⟩).2

/-- A label bijection can be corrected so that it carries the pairing `μ` to the pairing `ν`. -/
theorem conj_perm {n : ℕ} {L : Type*} [DecidableEq L] (c b : Fin n → L) (μ ν : Fin n → Fin n)
    (hμ : ∀ u, μ (μ u) = u) (hν : ∀ u, ν (ν u) = u) (hcμ : ∀ u, c (μ u) = c u) (hbν : ∀ u, b (ν u) = b u)
    (hfix : ∀ u x, c u = b x → (μ u = u ↔ ν x = x)) (σ₁ : Equiv.Perm (Fin n)) (h1 : ∀ u, b (σ₁ u) = c u) :
    ∃ σ : Equiv.Perm (Fin n), (∀ u, b (σ u) = c u) ∧ ∀ u, σ (μ u) = ν (σ u) := by
  classical
  let Q : Finset (Equiv.Perm (Fin n)) := univ.filter fun σ => ∀ u, b (σ u) = c u
  let bad : Equiv.Perm (Fin n) → Finset (Fin n) := fun σ => univ.filter fun u => σ (μ u) ≠ ν (σ u)
  obtain ⟨σ, hσQ, hmin⟩ := exists_min_image Q (fun τ => (bad τ).card) ⟨σ₁, by simp [Q, h1]⟩
  have hσb := (mem_filter.1 hσQ).2
  refine ⟨σ, hσb, fun u => ?_⟩
  by_contra hu
  let w := σ.symm (ν (σ u))
  have hw : σ w = ν (σ u) := σ.apply_symm_apply _
  have hwm : w ≠ μ u := fun h => hu (by rw [← h, hw])
  have hcw : c w = c u := by rw [← hσb, hw, hbν, hσb]
  have hmu : μ u ≠ u := by
    intro h
    apply hu
    rw [h, (hfix u (σ u) (hσb u).symm).1 h]
  have hwu : w ≠ u := by
    intro h
    rw [h] at hw
    exact hmu ((hfix u (σ u) (hσb u).symm).2 hw.symm)
  let τ : Equiv.Perm (Fin n) := (Equiv.swap (μ u) w).trans σ
  have t1 : τ (μ u) = ν (σ u) := by simp [τ, hw]
  have t2 : τ w = σ (μ u) := by simp [τ]
  have t3 : ∀ x, x ≠ μ u → x ≠ w → τ x = σ x := by
    intro x a b; simp [τ, Equiv.swap_apply_of_ne_of_ne a b]
  have tu : τ u = σ u := t3 u hmu.symm hwu.symm
  have hτQ : τ ∈ Q := by
    refine mem_filter.2 ⟨mem_univ _, fun x => ?_⟩
    by_cases a : x = μ u
    · rw [a, t1, hbν, hσb, hcμ]
    by_cases b' : x = w
    · rw [b', t2, hσb, hcμ, hcw]
    rw [t3 x a b', hσb]
  have hlt : (bad τ).card < (bad σ).card := by
    refine card_lt_card ((ssubset_iff_of_subset ?_).2 ⟨u, by simp [bad, hu], by simp [bad, t1, tu]⟩)
    intro x hx
    simp only [bad, mem_filter, mem_univ, true_and] at hx ⊢
    intro hg
    apply hx
    have x1 : x ≠ μ u := by
      rintro rfl
      apply hx
      rw [t1, hμ, hν, tu]
    have x2 : x ≠ w := by
      intro e
      rw [e, hw, hν] at hg
      exact hwm (by rw [← σ.injective hg, hμ])
    have x3 : μ x ≠ μ u := by
      intro e
      have : x = u := by rw [← hμ x, e, hμ]
      apply hx
      rw [this, t1, tu]
    have x4 : μ x ≠ w := by
      intro e
      rw [e, hw] at hg
      have h2 : σ u = σ x := by rw [← hν (σ u), hg, hν]
      exact x3 (by rw [σ.injective h2])
    rw [t3 x x1 x2, t3 _ x3 x4, hg]
  exact absurd (hmin τ hτQ) (not_le.2 hlt)

/-- An even set has a fixed-point-free pairing. -/
theorem pairing {n : ℕ} (m : ℕ) : ∀ S : Finset (Fin n), S.card = 2 * m →
    ∃ μ : Fin n → Fin n, (∀ u, μ (μ u) = u) ∧ (∀ u ∈ S, μ u ∈ S ∧ μ u ≠ u) ∧ ∀ u, u ∉ S → μ u = u := by
  induction m with
  | zero =>
    intro S hS
    have : S = ∅ := card_eq_zero.1 (by omega)
    subst this
    exact ⟨id, by simp, by simp, by simp⟩
  | succ m ih =>
    intro S hS
    obtain ⟨a, ha⟩ : S.Nonempty := card_pos.1 (by omega)
    obtain ⟨b, hb⟩ : (S.erase a).Nonempty := card_pos.1 (by rw [card_erase_of_mem ha]; omega)
    obtain ⟨hba, hbS⟩ := mem_erase.1 hb
    obtain ⟨μ, h1, h2, h3⟩ := ih ((S.erase a).erase b) (by
      rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega)
    have mem : ∀ u, u ∈ (S.erase a).erase b ↔ u ≠ b ∧ u ≠ a ∧ u ∈ S := by
      intro u; simp [mem_erase]
    let μ' : Fin n → Fin n := fun u => if u = a then b else if u = b then a else μ u
    have ea : μ' a = b := by simp [μ']
    have eb : μ' b = a := by simp [μ', hba]
    have eo : ∀ u, u ≠ a → u ≠ b → μ' u = μ u := by intro u x y; simp [μ', x, y]
    have na : ∀ u, u ≠ a → u ≠ b → μ u ≠ a ∧ μ u ≠ b := by
      intro u x y
      by_cases hu : u ∈ (S.erase a).erase b
      · have := (mem _).1 (h2 u hu).1; exact ⟨this.2.1, this.1⟩
      · rw [h3 u hu]; exact ⟨x, y⟩
    refine ⟨μ', ?_, ?_, ?_⟩
    · intro u
      by_cases x : u = a
      · rw [x, ea, eb]
      by_cases y : u = b
      · rw [y, eb, ea]
      rw [eo u x y, eo _ (na u x y).1 (na u x y).2, h1]
    · intro u hu
      by_cases x : u = a
      · rw [x, ea]; exact ⟨hbS, hba⟩
      by_cases y : u = b
      · rw [y, eb]; exact ⟨ha, hba.symm⟩
      rw [eo u x y]
      have := h2 u ((mem u).2 ⟨y, x, hu⟩)
      exact ⟨((mem _).1 this.1).2.2, this.2⟩
    · intro u hu
      rw [eo u (fun e => hu (e ▸ ha)) (fun e => hu (e ▸ hbS))]
      exact h3 u fun h => hu ((mem u).1 h).2.2

theorem even_of_inv {n : ℕ} (S : Finset (Fin n)) (f : Fin n → Fin n)
    (h : ∀ u ∈ S, f u ∈ S ∧ f (f u) = u ∧ f u ≠ u) : Even S.card := by
  have h1 : ∑ _u ∈ S, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun u _ => f u) (fun u _ => by decide) (fun u hu _ => (h u hu).2.2)
      (fun u hu => (h u hu).1) (fun u hu => (h u hu).2.1)
  rw [sum_const, nsmul_eq_mul, mul_one] at h1
  exact (ZMod.natCast_eq_zero_iff_even).1 h1

set_option maxHeartbeats 1600000 in
/-- Explicit placement of `Z`, a pairing of the free part of the host class 2 by host edges, and
the counting bounds give an embedding. -/
theorem finish {n : ℕ} (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (c b : Fin n → Fin 4) (Z : Finset (Fin n)) (φ ν : Fin n → Fin n) (e : ℕ) (a : Fin 4 → ℕ)
    (hF : ∀ u, (univ.filter (fun v => F.Adj u v)).card ≤ 3)
    (hcnt : ∀ i, (univ.filter fun u => c u = i).card = (univ.filter fun x => b x = i).card)
    (hφ : ∀ z ∈ Z, b (φ z) = c z) (hφi : ∀ z ∈ Z, ∀ z' ∈ Z, φ z = φ z' → z = z')
    (hφH : ∀ u ∈ Z, ∀ v ∈ Z, F.Adj u v → H.Adj (φ u) (φ v))
    (hc : ∀ u v, F.Adj u v → u ∉ Z → c u = c v → c u = 2 ∧ v ∉ Z)
    (hc2 : ∀ u v w, u ∉ Z → c u = 2 → c v = 2 → c w = 2 → F.Adj u v → F.Adj u w → v = w)
    (hν : ∀ x, b x = 2 → x ∉ Z.image φ → b (ν x) = 2 ∧ ν x ∉ Z.image φ ∧ ν (ν x) = x ∧ H.Adj x (ν x))
    (htyp : ∀ x, x ∉ Z.image φ → ∀ i, i ≠ b x → (univ.filter fun y => Hᶜ.Adj x y ∧ b y = i).card ≤ e)
    (hexc : ∀ u, u ∉ Z → ∑ q ∈ Z.filter (fun q => F.Adj u q ∧ c u ≠ c q),
      (univ.filter fun x => Hᶜ.Adj (φ q) x ∧ b x = c u).card ≤ a (c u))
    (hsize : ∀ u, u ∉ Z → Z.card + 1 + 2 * a (c u) + 30 * e < (univ.filter fun w => c w = c u).card) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  set Zh := Z.image φ with hZh
  let cL : Fin n → Fin 4 ⊕ Fin n := fun u => if u ∈ Z then Sum.inr (φ u) else Sum.inl (c u)
  let bL : Fin n → Fin 4 ⊕ Fin n := fun x => if x ∈ Zh then Sum.inr x else Sum.inl (b x)
  have cLi : ∀ u i, cL u = Sum.inl i ↔ u ∉ Z ∧ c u = i := by
    intro u i; by_cases h : u ∈ Z <;> simp [cL, h]
  have cLr : ∀ u x, cL u = Sum.inr x ↔ u ∈ Z ∧ φ u = x := by
    intro u i; by_cases h : u ∈ Z <;> simp [cL, h]
  have bLi : ∀ u i, bL u = Sum.inl i ↔ u ∉ Zh ∧ b u = i := by
    intro u i; by_cases h : u ∈ Zh <;> simp [bL, h]
  have bLr : ∀ u x, bL u = Sum.inr x ↔ u ∈ Zh ∧ u = x := by
    intro u i; by_cases h : u ∈ Zh <;> simp [bL, h]
  have hfree : ∀ i, (univ.filter fun u => u ∉ Z ∧ c u = i).card = (univ.filter fun x => x ∉ Zh ∧ b x = i).card := by
    intro i
    have h1 : (univ.filter fun u => c u = i).card =
        (Z.filter fun u => c u = i).card + (univ.filter fun u => u ∉ Z ∧ c u = i).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext u; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      · rw [disjoint_left]; intro u hu hu'
        exact (mem_filter.1 hu').2.1 (mem_filter.1 hu).1
    have h2 : (univ.filter fun u => b u = i).card =
        (Zh.filter fun u => b u = i).card + (univ.filter fun u => u ∉ Zh ∧ b u = i).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext u; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      · rw [disjoint_left]; intro u hu hu'
        exact (mem_filter.1 hu').2.1 (mem_filter.1 hu).1
    have h3 : (Z.filter fun u => c u = i).card = (Zh.filter fun u => b u = i).card := by
      refine card_bij (fun u _ => φ u) ?_ ?_ ?_
      · intro u hu
        obtain ⟨x, y⟩ := mem_filter.1 hu
        exact mem_filter.2 ⟨mem_image_of_mem _ x, by rw [hφ u x, y]⟩
      · intro u hu v hv h
        exact hφi u (mem_filter.1 hu).1 v (mem_filter.1 hv).1 h
      · intro x hx
        obtain ⟨x1, x2⟩ := mem_filter.1 hx
        obtain ⟨u, hu, rfl⟩ := mem_image.1 x1
        exact ⟨u, mem_filter.2 ⟨hu, by rw [← hφ u hu, x2]⟩, rfl⟩
    have := hcnt i
    omega
  obtain ⟨σ₁, hσ₁⟩ := label_perm cL bL (by
    rintro (i | y)
    · simp only [cLi, bLi]; exact hfree i
    · simp only [cLr, bLr]
      by_cases hy : y ∈ Zh
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
        have e1 : (univ.filter fun u => u ∈ Z ∧ φ u = φ z) = {z} := by
          ext u; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩; exact hφi u h1 z hz h2
          · rintro rfl; exact ⟨hz, rfl⟩
        have e2 : (univ.filter fun u => u ∈ Zh ∧ u = φ z) = {φ z} := by
          ext u; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro rfl; exact ⟨hy, rfl⟩
        rw [e1, e2, card_singleton, card_singleton]
      · have e1 : (univ.filter fun u => u ∈ Z ∧ φ u = y) = ∅ := by
          ext u; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; exact hy (mem_image_of_mem _ h1)
        have e2 : (univ.filter fun u => u ∈ Zh ∧ u = y) = ∅ := by
          ext u; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; exact hy h1
        rw [e1, e2])
  -- host pairing
  let ν' : Fin n → Fin n := fun x => if b x = 2 ∧ x ∉ Zh then ν x else x
  have ν1 : ∀ x, b x = 2 → x ∉ Zh → ν' x = ν x := fun x h1 h2 => if_pos ⟨h1, h2⟩
  have ν2 : ∀ x, ¬ (b x = 2 ∧ x ∉ Zh) → ν' x = x := fun x h => if_neg h
  have ν3 : ∀ x, ν' (ν' x) = x := by
    intro x
    by_cases h : b x = 2 ∧ x ∉ Zh
    · obtain ⟨h1, h2, h3, h4⟩ := hν x h.1 h.2
      rw [ν1 x h.1 h.2, ν1 _ h1 h2, h3]
    · rw [ν2 x h, ν2 x h]
  -- guest pairing
  let S0 : Finset (Fin n) := univ.filter fun u => u ∉ Z ∧ c u = 2
  have mS0 : ∀ u, u ∈ S0 ↔ u ∉ Z ∧ c u = 2 := by intro u; simp [S0]
  have hS0 : Even S0.card := by
    have : S0.card = (univ.filter fun x => x ∉ Zh ∧ b x = 2).card := hfree 2
    rw [this]
    refine even_of_inv _ ν fun x hx => ?_
    obtain ⟨h1, h2⟩ := (mem_filter.1 hx).2
    obtain ⟨a1, a2, a3, a4⟩ := hν x h2 h1
    exact ⟨mem_filter.2 ⟨mem_univ _, a2, a1⟩, a3, fun h => a4.ne h.symm⟩
  let T0 := S0.filter fun u => ∃ v, F.Adj u v ∧ c v = 2
  have hp : ∀ u, ∃ v, u ∈ T0 → F.Adj u v ∧ c v = 2 := by
    intro u
    by_cases h : u ∈ T0
    · obtain ⟨v, hv⟩ := (mem_filter.1 h).2; exact ⟨v, fun _ => hv⟩
    · exact ⟨u, fun h' => absurd h' h⟩
  choose p hp using hp
  have hpT : ∀ u ∈ T0, p u ∈ T0 ∧ p (p u) = u ∧ p u ≠ u := by
    intro u hu
    obtain ⟨h1, h2⟩ := (mS0 u).1 (mem_filter.1 hu).1
    obtain ⟨h3, h4⟩ := hp u hu
    have h5 := (hc u (p u) h3 h1 (h2.trans h4.symm)).2
    have h6 : p u ∈ T0 := mem_filter.2 ⟨(mS0 _).2 ⟨h5, h4⟩, u, h3.symm, h2⟩
    obtain ⟨h7, h8⟩ := hp _ h6
    exact ⟨h6, hc2 (p u) _ _ h5 h4 h8 h2 h7 h3.symm, h3.ne'⟩
  have hT0 : Even T0.card := even_of_inv T0 p hpT
  have hS1 : Even (S0 \ T0).card := by
    have h := card_sdiff_add_card_eq_card (filter_subset (fun u => ∃ v, F.Adj u v ∧ c v = 2) S0)
    change (S0 \ T0).card + T0.card = _ at h
    rw [← h] at hS0
    exact (Nat.even_add.1 hS0).2 hT0
  obtain ⟨m, hm⟩ := hS1
  obtain ⟨μ₁, m1, m2, m3⟩ := pairing m (S0 \ T0) (by omega)
  let μ : Fin n → Fin n := fun u => if u ∈ T0 then p u else μ₁ u
  have μT : ∀ u, u ∈ T0 → μ u = p u := fun u h => if_pos h
  have μN : ∀ u, u ∉ T0 → μ u = μ₁ u := fun u h => if_neg h
  have μO : ∀ u, u ∉ S0 → μ u = u := by
    intro u h
    rw [μN u fun h' => h (mem_filter.1 h').1, m3 u fun h' => h (mem_sdiff.1 h').1]
  have μS : ∀ u ∈ S0, μ u ∈ S0 ∧ μ u ≠ u := by
    intro u hu
    by_cases h : u ∈ T0
    · rw [μT u h]; exact ⟨(mem_filter.1 (hpT u h).1).1, (hpT u h).2.2⟩
    · rw [μN u h]
      have := m2 u (mem_sdiff.2 ⟨hu, h⟩)
      exact ⟨(mem_sdiff.1 this.1).1, this.2⟩
  have hμ : ∀ u, μ (μ u) = u := by
    intro u
    by_cases h : u ∈ T0
    · rw [μT u h, μT _ (hpT u h).1, (hpT u h).2.1]
    · rw [μN u h]
      have : μ₁ u ∉ T0 := by
        by_cases hu : u ∈ S0 \ T0
        · exact (mem_sdiff.1 (m2 u hu).1).2
        · rw [m3 u hu]; exact h
      rw [μN _ this, m1]
  have hfixμ : ∀ u, μ u = u ↔ u ∉ S0 := fun u => ⟨fun h h' => (μS u h').2 h, μO u⟩
  have hfixν : ∀ x, ν' x = x ↔ ¬ (b x = 2 ∧ x ∉ Zh) := by
    intro x
    refine ⟨fun h h' => ?_, ν2 x⟩
    rw [ν1 x h'.1 h'.2] at h
    exact (hν x h'.1 h'.2).2.2.2.ne h.symm
  have hcLμ : ∀ u, cL (μ u) = cL u := by
    intro u
    by_cases h : u ∈ S0
    · have h1 := (mS0 _).1 h
      have h2 := (mS0 _).1 (μS u h).1
      rw [(cLi u 2).2 h1, (cLi _ 2).2 h2]
    · rw [μO u h]
  have hbLν : ∀ x, bL (ν' x) = bL x := by
    intro x
    by_cases h : b x = 2 ∧ x ∉ Zh
    · obtain ⟨h1, h2, -, -⟩ := hν x h.1 h.2
      rw [ν1 x h.1 h.2, (bLi x 2).2 ⟨h.2, h.1⟩, (bLi _ 2).2 ⟨h2, h1⟩]
    · rw [ν2 x h]
  obtain ⟨σ₀, hσL, hσμ⟩ := conj_perm cL bL μ ν' hμ ν3 hcLμ hbLν (by
    intro u x hux
    rw [hfixμ, hfixν, mS0, not_iff_not, and_comm (a := b x = 2), ← cLi, ← bLi, hux]) σ₁ hσ₁
  have hσZ : ∀ u ∈ Z, σ₀ u = φ u := by
    intro u hu
    have h := hσL u
    rw [(cLr u (φ u)).2 ⟨hu, rfl⟩] at h
    exact ((bLr _ _).1 h).2
  have hσN : ∀ u, u ∉ Z → σ₀ u ∉ Zh ∧ b (σ₀ u) = c u := by
    intro u hu
    have h := hσL u
    rw [(cLi u (c u)).2 ⟨hu, rfl⟩] at h
    exact (bLi _ _).1 h
  have hZμ : ∀ u ∈ Z, μ u = u := fun u hu => μO u fun h => ((mS0 u).1 h).1 hu
  obtain ⟨σ, hσ⟩ := switch2 F Hᶜ c b (fun i j => i ≠ j) (fun _ _ h => h.symm) (fun _ h => h rfl) μ ν' Z σ₀ e a hF hμ
    (by
      intro u
      by_cases h : u ∈ S0
      · rw [((mS0 _).1 (μS u h).1).2, ((mS0 _).1 h).2]
      · rw [μO u h])
    (by intro u w h h1 h2; rw [hfixμ, hfixμ, mS0, mS0, h]; tauto)
    hσμ (fun u hu => by rw [hZμ u hu]; exact hu)
    (by
      intro u hu h
      obtain ⟨h1, h2⟩ := hσN u hu
      by_cases h3 : c u = 2
      · rw [ν1 _ (h2.trans h3) h1] at h
        exact ((SimpleGraph.compl_adj _ _ _).1 h).2 (hν _ (h2.trans h3) h1).2.2.2
      · rw [ν2 _ (fun h' => h3 (h2.symm.trans h'.1))] at h
        exact Hᶜ.irrefl h)
    (by
      intro u
      by_cases h : u ∈ Z
      · rw [hσZ u h, hφ u h]
      · exact (hσN u h).2)
    (by
      intro u hu v hv huv h
      rw [hσZ u hu, hσZ v hv] at h
      exact ((SimpleGraph.compl_adj _ _ _).1 h).2 (hφH u hu v hv huv))
    (by
      intro u v huv hu
      by_cases h : c u = c v
      · right
        obtain ⟨h1, h2⟩ := hc u v huv hu h
        have hT : u ∈ T0 := mem_filter.2 ⟨(mS0 u).2 ⟨hu, h1⟩, v, huv, h ▸ h1⟩
        rw [μT u hT]
        obtain ⟨h3, h4⟩ := hp u hT
        exact hc2 u v (p u) hu h1 (h ▸ h1) h4 huv h3
      · exact Or.inl h)
    (by
      intro u hu i hi
      obtain ⟨h1, h2⟩ := hσN u hu
      exact htyp _ h1 i (by rw [h2]; exact hi))
    (by
      intro u hu
      refine le_trans (le_of_eq (sum_congr rfl fun q hq => ?_)) (hexc u hu)
      rw [hσZ q (mem_filter.1 hq).1])
    hsize
  refine ⟨σ, σ.injective, fun v w hvw => ?_⟩
  by_contra hno
  exact hσ v w hvw ((SimpleGraph.compl_adj _ _ _).2 ⟨fun h => hvw.ne (σ.injective h), hno⟩)


theorem main : H1 → H2 → OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 ε₃ hp hle
  obtain ⟨ε₄, p4, le4, n₁, hn₁⟩ := h1 ε₃ hp hle
  obtain ⟨ε, p, le, n₂, hn₂⟩ := h2 ε₃ hp hle ε₄ p4 le4
  refine ⟨ε, p, le.trans le4, max n₁ n₂, ?_⟩
  intro n hn F H _ _ d hF d1 d2 d3 d4 d5 hH hS2 hS3
  by_cases hs : (∃ A B : Finset (Fin n), Disjoint A B ∧ (1 / 4 - ε₄) * (n : ℝ) ≤ (A.card : ℝ) ∧
        (1 / 4 - ε₄) * (n : ℝ) ≤ (B.card : ℝ) ∧
        (((A ×ˢ B).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε₄ * (n : ℝ) ^ 2)
  · refine hn₁ n (le_trans (le_max_left _ _) hn) F H d hF d1 d2 d3 d4 d5 hH ?_ hS3 hs
    obtain ⟨S, hS, hS'⟩ := hS2
    refine ⟨S, hS, fun i => ⟨le_trans ?_ (hS' i).1, (hS' i).2.trans ?_⟩⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    · exact mul_le_mul_of_nonneg_right le (by positivity)
  · exact hn₂ n (le_trans (le_max_right _ _) hn) F H d hF d1 d2 d3 d4 d5 hH hS2 hS3 hs

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H2_R1_H2_R1
