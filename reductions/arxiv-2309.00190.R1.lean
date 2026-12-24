import OMAStatements.S_arxiv_2309_00190

-- Credit: @dynamicwebpaige

/-!
# Boundary-Regime Reduction of Conjecture 1.2 (arXiv:2309.00190)

Reduction of `OMA.S_arxiv_2309_00190.main` (Isaev, McKay, Southwell and Zhukovskii,
Conjecture 1.2 on total variation distance between the edge-disjoint union of uniform
`d₁`-regular and `d₂`-regular graphs and the uniform `(d₁ + d₂)`-regular graph on `n`
vertices).

We split the conjecture along the exact zero-total-variation boundary regime:
`∀ᶠ n : ℕ in Filter.atTop, d₁ n = 0 ∨ d₂ n = 0 ∨ d₁ n + d₂ n = n - 1 ∨ d₁ n + d₂ n = n - 2`.

* `H1`: Sequences eventually lying in the zero-TV boundary regime (where `d₁ = 0`, `d₂ = 0`,
  `d₁ + d₂ = n - 1`, or `d₁ + d₂ = n - 2`, in which the symmetric group `S_n` acts
  transitively on the target regular graphs or the fiber size is identically `1`).
* `H2`: Sequences outside this boundary regime (where `1 ≤ d₁ n`, `1 ≤ d₂ n`, and
  `d₁ n + d₂ n ≤ n - 3` infinitely often — the open interior core).

We also unconditionally verify here that `unionDistance n 0 d₂ = 0` and
`unionDistance n d₁ 0 = 0` for all `n d₁ d₂ : ℕ`.
-/

namespace OMA.R_arxiv_2309_00190_R1

open Filter
open scoped Topology

private noncomputable def regularGraphs (n d : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter fun G => ∀ v, (G.neighborSet v).ncard = d

private noncomputable def unionDistance (n d₁ d₂ : ℕ) : ℝ := by
  classical
  let pairs := ((regularGraphs n d₁).product (regularGraphs n d₂)).filter
    fun pair => Disjoint pair.1 pair.2
  let targets := regularGraphs n (d₁ + d₂)
  exact (1 / 2 : ℝ) * targets.sum fun G =>
    let count := (pairs.filter fun pair => pair.1 ⊔ pair.2 = G).card
    |(count : ℝ) / pairs.card - 1 / (targets.card : ℝ)|

/-- The only `0`-regular simple graph on `Fin n` is the empty graph `⊥`. -/
lemma regularGraphs_zero (n : ℕ) : regularGraphs n 0 = {⊥} := by
  classical
  ext G
  simp only [regularGraphs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro huv
    have hfin : (G.neighborSet u).Finite := Set.toFinite _
    have hempty : G.neighborSet u = ∅ := (Set.ncard_eq_zero hfin).mp (h u)
    have hmem : v ∈ G.neighborSet u := huv
    rw [hempty] at hmem
    exact hmem
  · rintro rfl v
    have hempty : ((⊥ : SimpleGraph (Fin n)).neighborSet v) = ∅ := by
      ext w
      simp
    rw [hempty, Set.ncard_empty]

/-- Unconditional `d₁ = 0` boundary case: taking the disjoint union with the unique `0`-regular
graph `⊥` preserves the uniform distribution on `d₂`-regular graphs exactly. -/
theorem unionDistance_zero_left (n d₂ : ℕ) : unionDistance n 0 d₂ = 0 := by
  classical
  unfold unionDistance
  dsimp only
  rw [zero_add, regularGraphs_zero]
  set targets := regularGraphs n d₂
  set pairs := (({⊥} : Finset (SimpleGraph (Fin n))).product targets).filter
    fun pair => Disjoint pair.1 pair.2
  have hpairs_eq : pairs = targets.image (fun G => ((⊥ : SimpleGraph (Fin n)), G)) := by
    ext ⟨G₁, G₂⟩
    simp only [pairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, hG₂⟩, _⟩
      exact ⟨G₂, hG₂, rfl, rfl⟩
    · rintro ⟨G, hG, rfl, rfl⟩
      exact ⟨⟨rfl, hG⟩, disjoint_bot_left⟩
  have hpairs_card : pairs.card = targets.card := by
    rw [hpairs_eq]
    refine Finset.card_image_of_injective targets ?_
    intro G₁ G₂ h
    exact (Prod.mk.inj h).2
  have hsum_zero :
      targets.sum (fun G =>
        let count := (pairs.filter fun pair => pair.1 ⊔ pair.2 = G).card
        |(count : ℝ) / (pairs.card : ℝ) - 1 / (targets.card : ℝ)|) = 0 := by
    refine Finset.sum_eq_zero fun G hG => ?_
    dsimp only
    have hfiber : pairs.filter (fun pair => pair.1 ⊔ pair.2 = G) = {(⊥, G)} := by
      ext ⟨G₁, G₂⟩
      rw [hpairs_eq]
      simp only [Finset.mem_filter, Finset.mem_image, Prod.mk.injEq, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨H, _, rfl, rfl⟩, hsup⟩
        rw [bot_sup_eq] at hsup
        exact ⟨rfl, hsup⟩
      · rintro ⟨h1, h2⟩
        rw [h1, h2]
        exact ⟨⟨G, hG, rfl, rfl⟩, bot_sup_eq G⟩
    rw [hfiber, Finset.card_singleton, Nat.cast_one, hpairs_card, sub_self, abs_zero]
  rw [hsum_zero, mul_zero]

/-- Unconditional `d₂ = 0` boundary case: taking the disjoint union with the unique `0`-regular
graph `⊥` on the right preserves the uniform distribution on `d₁`-regular graphs exactly. -/
theorem unionDistance_zero_right (n d₁ : ℕ) : unionDistance n d₁ 0 = 0 := by
  classical
  unfold unionDistance
  dsimp only
  rw [add_zero, regularGraphs_zero]
  set targets := regularGraphs n d₁
  set pairs := (targets.product ({⊥} : Finset (SimpleGraph (Fin n)))).filter
    fun pair => Disjoint pair.1 pair.2
  have hpairs_eq : pairs = targets.image (fun G => (G, (⊥ : SimpleGraph (Fin n)))) := by
    ext ⟨G₁, G₂⟩
    simp only [pairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hG₁, rfl⟩, _⟩
      exact ⟨G₁, hG₁, rfl, rfl⟩
    · rintro ⟨G, hG, rfl, rfl⟩
      exact ⟨⟨hG, rfl⟩, disjoint_bot_right⟩
  have hpairs_card : pairs.card = targets.card := by
    rw [hpairs_eq]
    refine Finset.card_image_of_injective targets ?_
    intro G₁ G₂ h
    exact (Prod.mk.inj h).1
  have hsum_zero :
      targets.sum (fun G =>
        let count := (pairs.filter fun pair => pair.1 ⊔ pair.2 = G).card
        |(count : ℝ) / (pairs.card : ℝ) - 1 / (targets.card : ℝ)|) = 0 := by
    refine Finset.sum_eq_zero fun G hG => ?_
    dsimp only
    have hfiber : pairs.filter (fun pair => pair.1 ⊔ pair.2 = G) = {(G, ⊥)} := by
      ext ⟨G₁, G₂⟩
      rw [hpairs_eq]
      simp only [Finset.mem_filter, Finset.mem_image, Prod.mk.injEq, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨H, _, rfl, rfl⟩, hsup⟩
        rw [sup_bot_eq] at hsup
        exact ⟨hsup, rfl⟩
      · rintro ⟨h1, h2⟩
        rw [h1, h2]
        exact ⟨⟨G, hG, rfl, rfl⟩, sup_bot_eq G⟩
    rw [hfiber, Finset.card_singleton, Nat.cast_one, hpairs_card, sub_self, abs_zero]
  rw [hsum_zero, mul_zero]

/-- Exact zero-total-variation boundary regime: eventually `d₁ n = 0`, `d₂ n = 0`,
`d₁ n + d₂ n = n - 1`, or `d₁ n + d₂ n = n - 2`. -/
def H1 : Prop :=
  ∀ d₁ d₂ : ℕ → ℕ,
    (∀ᶠ n : ℕ in atTop,
      d₁ n = 0 ∨ d₂ n = 0 ∨ d₁ n + d₂ n = n - 1 ∨ d₁ n + d₂ n = n - 2) →
    (∀ᶠ n : ℕ in atTop,
      d₁ n + d₂ n ≤ n - 1 ∧ Even (n * d₁ n) ∧ Even (n * d₂ n)) →
    Tendsto (fun n => d₁ n + d₂ n) atTop atTop →
    Tendsto (fun n => unionDistance n (d₁ n) (d₂ n)) atTop (𝓝 0)

/-- Interior open core: degree sequences not eventually confined to the zero-TV boundary
(so `1 ≤ d₁ n`, `1 ≤ d₂ n`, and `d₁ n + d₂ n ≤ n - 3` infinitely often). -/
def H2 : Prop :=
  ∀ d₁ d₂ : ℕ → ℕ,
    ¬ (∀ᶠ n : ℕ in atTop,
      d₁ n = 0 ∨ d₂ n = 0 ∨ d₁ n + d₂ n = n - 1 ∨ d₁ n + d₂ n = n - 2) →
    (∀ᶠ n : ℕ in atTop,
      d₁ n + d₂ n ≤ n - 1 ∧ Even (n * d₁ n) ∧ Even (n * d₂ n)) →
    Tendsto (fun n => d₁ n + d₂ n) atTop atTop →
    Tendsto (fun n => unionDistance n (d₁ n) (d₂ n)) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2309_00190.main := by
  intro h1 h2 d₁ d₂ hadm hgrow
  rcases Classical.em (∀ᶠ n : ℕ in atTop,
      d₁ n = 0 ∨ d₂ n = 0 ∨ d₁ n + d₂ n = n - 1 ∨ d₁ n + d₂ n = n - 2) with hext | hnext
  · exact h1 d₁ d₂ hext hadm hgrow
  · exact h2 d₁ d₂ hnext hadm hgrow

end OMA.R_arxiv_2309_00190_R1
