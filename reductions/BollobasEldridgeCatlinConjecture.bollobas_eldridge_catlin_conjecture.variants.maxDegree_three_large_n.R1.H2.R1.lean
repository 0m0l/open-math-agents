import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1

/-!
# Reduction of Csaba-Shokoufandeh-Szemeredi (2003) for maximum degree 3

We decompose `BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n.R1.H2`
(embedding any graph `F` on `Fin n` with `F.maxDegree = 3` into a host graph `H` on `Fin n` with
`∀ v, 3 * n ≤ 4 * H.degree v + 1`, for sufficiently large `n`) into three canonical graph-theoretic
steps matching the Hajnal-Szemeredi plus extremal/regularity architecture of [CSS03]:

- `H1`: Hajnal-Szemeredi theorem for maximum degree at most 3 (existence of an equitable proper
  4-coloring of `F`).
- `H2`: Extremal stability case of [CSS03] (there exists `ε > 0` such that every sufficiently large
  `ε`-extremal host `H`, possessing a subset `S` of size at least `(1 / 4 - ε) * n` with at most
  `ε * n ^ 2` ordered internal edges, embeds any equitably 4-colored `F` of maximum degree at
  most 3).
- `H3`: Non-extremal regularity/blow-up case of [CSS03] (for every `ε > 0`, every sufficiently
  large non-`ε`-extremal host `H` embeds any equitably 4-colored `F` of maximum degree at most 3).

Inside this reduction file we prove completely from scratch:
1. The Sauer-Spencer dense-host range (`∀ v, 5 * n < 6 * H.degree v + 6`): converts the host
   minimum-degree bound to `6 * Hᶜ.maxDegree < n` and invokes `sauer_spencer_from_scratch` to
   produce an injective graph homomorphism `F → H`.
2. The exact equitable 4-partite Turan-host case: whenever `F` has an equitable proper 4-coloring
   and `H` contains a spanning complete 4-partite subgraph with equitable part sizes, we construct
   an explicit permutation matching color-class sizes and assemble a bijection `Fin n → Fin n`
   embedding `F` into `H`.
-/

-- Credit: @Carson1903

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R1

/-- Hajnal-Szemeredi theorem for maximum degree at most 3: every graph `F` on `Fin n` with
maximum degree at most 3 admits an equitable proper 4-coloring. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    (∀ v : Fin n, F.degree v ≤ 3) →
    ∃ c : Fin n → Fin 4,
      (∀ u v : Fin n, F.Adj u v → c u ≠ c v) ∧
      (∀ i j : Fin 4,
        (Finset.univ.filter fun v => c v = i).card ≤
        (Finset.univ.filter fun v => c v = j).card + 1)

/-- Extremal stability case of Csaba-Shokoufandeh-Szemeredi (2003): for some `ε > 0` and all
sufficiently large `n`, every equitably 4-colored graph `F` with `Δ(F) ≤ 3` embeds into every
`ε`-extremal host `H` with `∀ v, 3 * n ≤ 4 * H.degree v + 1` that is neither in the Sauer-Spencer
dense range nor a supergraph of an equitable complete 4-partite graph. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
      (c : Fin n → Fin 4),
      (∀ v : Fin n, F.degree v ≤ 3) →
      (∀ u v : Fin n, F.Adj u v → c u ≠ c v) →
      (∀ i j : Fin 4,
        (Finset.univ.filter fun v => c v = i).card ≤
        (Finset.univ.filter fun v => c v = j).card + 1) →
      (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
      (∃ v : Fin n, 6 * H.degree v + 6 ≤ 5 * n) →
      (¬ ∃ q : Fin n → Fin 4,
        (∀ u v : Fin n, q u ≠ q v → H.Adj u v) ∧
        (∀ i j : Fin 4,
          (Finset.univ.filter fun v => q v = i).card ≤
          (Finset.univ.filter fun v => q v = j).card + 1)) →
      (∃ S : Finset (Fin n),
        (1 / 4 - ε) * (n : ℝ) ≤ (S.card : ℝ) ∧
        (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2) →
      ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v)

/-- Non-extremal case of Csaba-Shokoufandeh-Szemeredi (2003) (Regularity and Blow-up Lemma):
for every `ε > 0` and all sufficiently large `n`, every equitably 4-colored graph `F` with
`Δ(F) ≤ 3` embeds into every non-`ε`-extremal host `H` with `∀ v, 3 * n ≤ 4 * H.degree v + 1`
outside the Sauer-Spencer dense range. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
      (c : Fin n → Fin 4),
      (∀ v : Fin n, F.degree v ≤ 3) →
      (∀ u v : Fin n, F.Adj u v → c u ≠ c v) →
      (∀ i j : Fin 4,
        (Finset.univ.filter fun v => c v = i).card ≤
        (Finset.univ.filter fun v => c v = j).card + 1) →
      (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
      (∃ v : Fin n, 6 * H.degree v + 6 ≤ 5 * n) →
      (∀ S : Finset (Fin n),
        (1 / 4 - ε) * (n : ℝ) ≤ (S.card : ℝ) →
        ε * (n : ℝ) ^ 2 < (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ)) →
      ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v)

lemma degree_add_compl_degree {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj] (v : Fin n) :
    H.degree v + Hᶜ.degree v + 1 = n := by
  have hdisj : Disjoint (H.neighborFinset v) (Hᶜ.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [SimpleGraph.mem_neighborFinset] at hx1 hx2
    rw [SimpleGraph.compl_adj] at hx2
    exact hx2.2 hx1
  have hunion : H.neighborFinset v ∪ Hᶜ.neighborFinset v = Finset.univ.erase v := by
    ext x
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact (H.ne_of_adj h).symm
      · exact hne.symm
    · intro hne
      by_cases hadj : H.Adj v x
      · exact Or.inl hadj
      · exact Or.inr ⟨hne.symm, hadj⟩
  have hcard : (H.neighborFinset v).card + (Hᶜ.neighborFinset v).card =
      (Finset.univ.erase v).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
  have hv : 0 < n := Fin.pos v
  omega

lemma embed_of_sauer_spencer {n : ℕ} (hn : 1 ≤ n)
    (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (hFmax : F.maxDegree = 3)
    (hdense : ∀ v : Fin n, 5 * n < 6 * H.degree v + 6) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  have hHc_deg : ∀ v : Fin n, Hᶜ.degree v ≤ (n - 1) / 6 := by
    intro v
    have hsum := degree_add_compl_degree H v
    have hdv := hdense v
    omega
  have hHc_max : Hᶜ.maxDegree ≤ (n - 1) / 6 :=
    Hᶜ.maxDegree_le_of_forall_degree_le ((n - 1) / 6) hHc_deg
  have hss : 2 * F.maxDegree * Hᶜ.maxDegree < Fintype.card (Fin n) := by
    rw [hFmax, Fintype.card_fin]
    omega
  obtain ⟨σ, hσ⟩ :=
    OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1.sauer_spencer_from_scratch
      F Hᶜ hss
  refine ⟨σ, σ.injective, ?_⟩
  intro u v huv
  by_contra hnot
  have hne : σ u ≠ σ v := fun heq => F.ne_of_adj huv (σ.injective heq)
  exact hσ u v huv ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne, hnot⟩)

lemma equitable_fiber_sizes {n : ℕ} (p : Fin n → Fin 4)
    (heq : ∀ i j : Fin 4,
      (Finset.univ.filter fun v => p v = i).card ≤
      (Finset.univ.filter fun v => p v = j).card + 1) :
    (∀ i : Fin 4,
      (Finset.univ.filter fun v => p v = i).card = n / 4 ∨
      (Finset.univ.filter fun v => p v = i).card = n / 4 + 1) ∧
    (Finset.univ.filter fun i : Fin 4 =>
      (Finset.univ.filter fun v => p v = i).card = n / 4 + 1).card = n % 4 := by
  let a : Fin 4 → ℕ := fun i => (Finset.univ.filter fun v => p v = i).card
  have hsum : ∑ i : Fin 4, a i = n := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin 4))) (f := p) (fun _ _ => Finset.mem_univ _)
    simpa [a] using h.symm
  rw [Fin.sum_univ_four] at hsum
  have h01 := heq 0 1; have h02 := heq 0 2; have h03 := heq 0 3
  have h10 := heq 1 0; have h12 := heq 1 2; have h13 := heq 1 3
  have h20 := heq 2 0; have h21 := heq 2 1; have h23 := heq 2 3
  have h30 := heq 3 0; have h31 := heq 3 1; have h32 := heq 3 2
  change a 0 ≤ a 1 + 1 at h01; change a 0 ≤ a 2 + 1 at h02; change a 0 ≤ a 3 + 1 at h03
  change a 1 ≤ a 0 + 1 at h10; change a 1 ≤ a 2 + 1 at h12; change a 1 ≤ a 3 + 1 at h13
  change a 2 ≤ a 0 + 1 at h20; change a 2 ≤ a 1 + 1 at h21; change a 2 ≤ a 3 + 1 at h23
  change a 3 ≤ a 0 + 1 at h30; change a 3 ≤ a 1 + 1 at h31; change a 3 ≤ a 2 + 1 at h32
  have ha0 : a 0 = n / 4 ∨ a 0 = n / 4 + 1 := by omega
  have ha1 : a 1 = n / 4 ∨ a 1 = n / 4 + 1 := by omega
  have ha2 : a 2 = n / 4 ∨ a 2 = n / 4 + 1 := by omega
  have ha3 : a 3 = n / 4 ∨ a 3 = n / 4 + 1 := by omega
  constructor
  · intro i
    fin_cases i
    · exact ha0
    · exact ha1
    · exact ha2
    · exact ha3
  · have hcard : (Finset.univ.filter fun i : Fin 4 => a i = n / 4 + 1).card =
        ∑ i : Fin 4, if a i = n / 4 + 1 then 1 else 0 := by
      rw [Finset.card_filter]
    rw [hcard, Fin.sum_univ_four]
    rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1 <;>
      rcases ha2 with h2 | h2 <;> rcases ha3 with h3 | h3 <;> simp [h0, h1, h2, h3] <;> omega

lemma embed_of_equitable_turan {n : ℕ}
    (F H : SimpleGraph (Fin n))
    (c q : Fin n → Fin 4)
    (hc_adj : ∀ u v : Fin n, F.Adj u v → c u ≠ c v)
    (hc_eq : ∀ i j : Fin 4,
      (Finset.univ.filter fun v => c v = i).card ≤
      (Finset.univ.filter fun v => c v = j).card + 1)
    (hq_adj : ∀ u v : Fin n, q u ≠ q v → H.Adj u v)
    (hq_eq : ∀ i j : Fin 4,
      (Finset.univ.filter fun v => q v = i).card ≤
      (Finset.univ.filter fun v => q v = j).card + 1) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  obtain ⟨hc_vals, hc_big⟩ := equitable_fiber_sizes c hc_eq
  obtain ⟨hq_vals, hq_big⟩ := equitable_fiber_sizes q hq_eq
  let Sc : Finset (Fin 4) :=
    Finset.univ.filter fun i : Fin 4 => (Finset.univ.filter fun v => c v = i).card = n / 4 + 1
  let Sq : Finset (Fin 4) :=
    Finset.univ.filter fun i : Fin 4 => (Finset.univ.filter fun v => q v = i).card = n / 4 + 1
  have hS_card : Sc.card = Sq.card := by rw [hc_big, hq_big]
  have eBig : {i : Fin 4 // i ∈ Sc} ≃ {i : Fin 4 // i ∈ Sq} :=
    Fintype.equivOfCardEq (by simp [hS_card])
  have eSmall : {i : Fin 4 // i ∉ Sc} ≃ {i : Fin 4 // i ∉ Sq} :=
    Fintype.equivOfCardEq (by
      have h1 := Fintype.card_congr (Equiv.sumCompl (· ∈ Sc))
      have h2 := Fintype.card_congr (Equiv.sumCompl (· ∈ Sq))
      have h3 := Fintype.card_congr eBig
      rw [Fintype.card_sum] at h1 h2
      omega)
  let π : Fin 4 ≃ Fin 4 :=
    (Equiv.sumCompl (· ∈ Sc)).symm.trans ((Equiv.sumCongr eBig eSmall).trans (Equiv.sumCompl (· ∈ Sq)))
  have hπ_card : ∀ i : Fin 4,
      (Finset.univ.filter fun v => c v = i).card =
      (Finset.univ.filter fun v => q v = π i).card := by
    intro i
    by_cases hi : i ∈ Sc
    · have hπi : π i ∈ Sq := by
        dsimp [π]
        simp [Equiv.sumCompl_symm_apply_of_pos hi]
      have h1 : (Finset.univ.filter fun v => c v = i).card = n / 4 + 1 :=
        (Finset.mem_filter.mp hi).2
      have h2 : (Finset.univ.filter fun v => q v = π i).card = n / 4 + 1 :=
        (Finset.mem_filter.mp hπi).2
      rw [h1, h2]
    · have hπi : π i ∉ Sq := by
        dsimp [π]
        simp only [Equiv.sumCompl_symm_apply_of_neg hi,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
        exact (eSmall ⟨i, hi⟩).2
      have h1 : (Finset.univ.filter fun v => c v = i).card = n / 4 := by
        rcases hc_vals i with h | h
        · exact h
        · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      have h2 : (Finset.univ.filter fun v => q v = π i).card = n / 4 := by
        rcases hq_vals (π i) with h | h
        · exact h
        · exact False.elim (hπi (Finset.mem_filter.mpr ⟨Finset.mem_univ (π i), h⟩))
      rw [h1, h2]
  have he : ∀ i : Fin 4, Nonempty ({v : Fin n // c v = i} ≃ {w : Fin n // q w = π i}) := by
    intro i
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simpa [Fintype.card_subtype] using hπ_card i
  let ef : ∀ i : Fin 4, {v : Fin n // c v = i} ≃ {w : Fin n // q w = π i} :=
    fun i => Classical.choice (he i)
  let f : Fin n → Fin n := fun v => (ef (c v) ⟨v, rfl⟩).1
  have hqf : ∀ v : Fin n, q (f v) = π (c v) := fun v => (ef (c v) ⟨v, rfl⟩).2
  refine ⟨f, ?_, ?_⟩
  · intro u v huv
    have hcu : c u = c v := by
      apply π.injective
      rw [← hqf u, ← hqf v, huv]
    have heq_f : ∀ {i j : Fin 4} (h : i = j) (x : Fin n) (hx : c x = i),
        (ef j ⟨x, hx.trans h⟩).1 = (ef i ⟨x, hx⟩).1 := by
      rintro i _ rfl x hx
      rfl
    have hsub : (⟨u, hcu⟩ : {x : Fin n // c x = c v}) = ⟨v, rfl⟩ := by
      apply (ef (c v)).injective
      apply Subtype.ext
      have : (ef (c v) ⟨u, hcu⟩).1 = f u := heq_f hcu u rfl
      rw [this, huv]
    exact congrArg Subtype.val hsub
  · intro u v huv
    apply hq_adj
    rw [hqf u, hqf v]
    exact fun heq => hc_adj u v huv (π.injective heq)

theorem main : H1 → H2 → H3 →
    OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1.H2 := by
  intro h1 h2 h3
  obtain ⟨ε, hε, n₁, hn₁⟩ := h2
  obtain ⟨n₂, hn₂⟩ := h3 ε hε
  refine ⟨max 1 (max n₁ n₂), ?_⟩
  intro n hn F H _ _ hFmax hHdeg
  have hn_pos : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_ge1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_ge2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hFdeg : ∀ v : Fin n, F.degree v ≤ 3 := fun v =>
    (F.degree_le_maxDegree v).trans hFmax.le
  obtain ⟨c, hc_adj, hc_eq⟩ := h1 n F hFdeg
  by_cases hdense : ∀ v : Fin n, 5 * n < 6 * H.degree v + 6
  · exact embed_of_sauer_spencer hn_pos F H hFmax hdense
  · push Not at hdense
    by_cases hturan : ∃ q : Fin n → Fin 4,
        (∀ u v : Fin n, q u ≠ q v → H.Adj u v) ∧
        (∀ i j : Fin 4,
          (Finset.univ.filter fun v => q v = i).card ≤
          (Finset.univ.filter fun v => q v = j).card + 1)
    · obtain ⟨q, hq_adj, hq_eq⟩ := hturan
      exact embed_of_equitable_turan F H c q hc_adj hc_eq hq_adj hq_eq
    · by_cases hext : ∃ S : Finset (Fin n),
          (1 / 4 - ε) * (n : ℝ) ≤ (S.card : ℝ) ∧
          (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2
      · exact hn₁ n hn_ge1 F H c hFdeg hc_adj hc_eq hHdeg hdense hturan hext
      · push Not at hext
        exact hn₂ n hn_ge2 F H c hFdeg hc_adj hc_eq hHdeg hdense hext

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R1
