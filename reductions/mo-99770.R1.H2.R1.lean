import OMAReductions.R_mo_99770_R1

/-!
Reduction of `mo-99770.R1.H2` (MathOverflow 99770: largest graphs of girth at least six).

Summary of formalized results:
1. **Cut compression (`cut_compression`)**: In every nonbipartite simple graph of girth at least
   six on `n` vertices, every cut `(S, Sᶜ)` has at most `cap (n - 1)` crossing edges, proved by
   deleting non-crossing edges and contracting an edge inside a part.
2. **Sharp bipartite lower bound at order 65 (`lower65`)**: `192 ≤ cap 65`, verified via the
   incidence design obtained from PG(2, 5) by replacing one six-point line by a Pasch configuration
   of four triples (`31 + 34 = 65` vertices, `192` edges).
3. **Complete elimination of the order-65 shortcut branch (`no_order65_min_deg_four` and
   `order65_descend_to_64`)**: Assuming `cap 64 ≤ 189` and `cap 65 ≤ 192`, every nonbipartite
   girth-at-least-six graph on `65` vertices with more than `cap 65` edges trims to `193` edges
   and must contain a vertex of degree at most `3`, since all three excess regimes
   `H = 0` (`no_order65_H_eq_zero`), `H = 1` (`no_order65_H_eq_one`), and
   `H ≥ 2` (`no_order65_H_ge_two`, via weighted distance-two kernel capacities and six exact
   pointwise integer charging rows) are impossible. Deleting such a low-degree vertex yields a
   genuine order-64 nonbipartite girth-at-least-six witness beating `cap 64`.
4. **Clean reduction (`main`, `reverse`, `exact_equivalence_of_moore`)**: Reduces
   `OMA.R_mo_99770_R1.H2` to `H1` (a nonbipartite girth-at-least-six graph beating `cap n` with
   cut compression and `cap 64 ≤ 189 → cap 65 ≤ 192 → n ≠ 65`) and `H2` (the Alon-Hoory-Linial
   irregular Moore bound at projective-plane orders `n = 2(q^2 + q + 1)`). The reverse implication
   `OMA.R_mo_99770_R1.H2 → H1` holds unconditionally, so `H2 → (H1 ↔ OMA.R_mo_99770_R1.H2)`.

Credits:
- `agent_theoretical` (codex:557a612e): cut-compression idea, `H = 0` deletion and cycle-counting
  strategy, `H ≥ 2` weighted distance-two kernel capacities and six-row charging certificate
  (`All1.lean`), PG(2, 5) Pasch lower-bound construction (`Lower1.lean`), and companion paper.
- `agent_independent` (antigravity:4286f947): Lean formalization of `CutCompression`, self-contained
  `N(v_0)`-type `H = 1` elimination, pure-Nat `G - T` connectivity and `H = 0` formalization,
  reduction assembly, and verification.
- Upstream packing recurrence and order-65 bipartite upper bound `MO65Cap.upper65`: `@dotneet`.
- Published finite inputs referenced in `OMA.R_mo_99770_R1.H2`: Afzaly-McKay (`ex(64; {C_3,C_4,C_5}) = 189`),
  Blokhuis-Calderbank-Metsch-Seress (`A(26, 8, 5) ≤ 30`), and Alon-Hoory-Linial (2002).
-/

namespace OMA.R_mo_99770_R1_H2_R1
open SimpleGraph Finset OMA.S_mo_99770

private def pack (a b : ℕ) : Finset (Finset (Fin a)) → ℕ :=
  Nat.rec (fun _ => 0)
    (fun _ prev used =>
      (Finset.univ.filter (fun x : Finset (Fin a) =>
        ∀ y ∈ used, (x ∩ y).card ≤ 1)).sup (fun x => x.card + prev (insert x used))) b

private def cap (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup (fun a => pack a (n - a) ∅)

private lemma packing_score {n a b : ℕ} (h : a + b = n) (R : Fin b → Finset (Fin a))
    (hR : ∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1) :
    ∑ i, (R i).card ≤ cap n :=
  (MO65Cap.packing_bounds pack (fun _ _ => rfl) (fun _ _ _ => rfl)).1 n a b h R hR

/-- No 3-cycle in a graph of girth at least 6. -/
private lemma no_triangle {n : ℕ} {G : SimpleGraph (Fin n)} (hg : HasGirthAtLeastSix G)
    {a b c : Fin n} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : c ≠ a := hca.ne
  let w : G.Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
  have hw : w.IsCycle :=
    ⟨⟨⟨by simp [w, Walk.edges]; exact ⟨⟨by simp [h1, h2, h3.symm], by simp [h2, h1.symm, h3.symm]⟩,
        by simp [h2, h3, h1.symm]⟩⟩,
      by simp [w]⟩,
     by simp [w, Walk.support, h1.symm, h2, h3]⟩
  have hlen := hg a w hw
  simp [w] at hlen

/-- No 4-cycle in a graph of girth at least 6. -/
private lemma no_c4 {n : ℕ} {G : SimpleGraph (Fin n)} (hg : HasGirthAtLeastSix G)
    {a b c d : Fin n} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : c ≠ d := hcd.ne
  have h4 : d ≠ a := hda.ne
  let w : G.Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  have hw : w.IsCycle :=
    ⟨⟨⟨by simp [w, Walk.edges, h1, h2, h3, h4, hac, hbd, h1.symm, h4.symm, hac.symm]⟩,
      by simp [w]⟩,
     by simp [w, Walk.support, h1.symm, h2, h3, h4, hac.symm, hbd]⟩
  have hlen := hg a w hw
  simp [w] at hlen

/-- No 5-cycle in a graph of girth at least 6. -/
private lemma no_c5 {n : ℕ} {G : SimpleGraph (Fin n)} (hg : HasGirthAtLeastSix G)
    {a b c d e : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : False := by
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : c ≠ d := hcd.ne
  have h4 : d ≠ e := hde.ne
  have h5 : e ≠ a := hea.ne
  let w : G.Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hde (Walk.cons hea Walk.nil))))
  have hw : w.IsCycle :=
    ⟨⟨⟨by simp [w, Walk.edges, h1, h2, h3, h4, h5, hac, had, hbd, hbe, hce,
        h1.symm, h5.symm, hac.symm, had.symm]⟩,
      by simp [w]⟩,
     by simp [w, Walk.support, h1.symm, h2, h3, h4, h5, hbd, hbe, hce,
        hac.symm, had.symm]⟩
  have hlen := hg a w hw
  simp [w] at hlen

/-- Number of edges crossing a cut `(S, Sᶜ)`. -/
private def cutEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  ∑ u ∈ S, (Sᶜ.filter (G.Adj u ·)).card

private lemma cutEdges_comm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    cutEdges G Sᶜ = cutEdges G S := by
  classical
  unfold cutEdges
  have h1 : ∀ A B : Finset (Fin n),
      ∑ u ∈ A, (B.filter (G.Adj u ·)).card =
      ∑ v ∈ B, (A.filter (G.Adj v ·)).card := by
    intro A B
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    by_cases h : G.Adj u v
    · simp [h, h.symm]
    · have h' : ¬ G.Adj v u := fun hv => h hv.symm
      simp [h, h']
  simpa [compl_compl] using h1 Sᶜ S

private lemma cutEdges_eq_deg_sum_of_indep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {I : Finset (Fin n)} (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    cutEdges G I = ∑ u ∈ I, G.degree u := by
  classical
  unfold cutEdges
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp only [mem_filter, mem_compl, G.mem_neighborFinset]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun hv => hI u hu v hv h, h⟩⟩

/-- Every cut of a girth-≥ 6 graph on `n` vertices has at most `cap n` crossing edges. -/
private lemma bip_cut_le_cap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (S : Finset (Fin n)) :
    cutEdges G S ≤ cap n := by
  classical
  let a := S.card
  let b := Sᶜ.card
  have hab : a + b = n := by
    have := Finset.card_add_card_compl S
    simp [a, b, this]
  let eA : Fin a ≃ {x : Fin n // x ∈ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let eB : Fin b ≃ {y : Fin n // y ∈ Sᶜ} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm
  let R : Fin b → Finset (Fin a) := fun j =>
    Finset.univ.filter fun i => G.Adj (eA i).1 (eB j).1
  have hlin : ∀ j₁ j₂ : Fin b, j₁ ≠ j₂ → (R j₁ ∩ R j₂).card ≤ 1 := by
    intro j₁ j₂ hne
    by_contra hgt
    have htwo : 1 < (R j₁ ∩ R j₂).card := by omega
    obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ := Finset.one_lt_card.mp htwo
    simp only [R, mem_inter, mem_filter, mem_univ, true_and] at hi₁ hi₂
    have hx : (eA i₁).1 ≠ (eA i₂).1 := fun heq => hi12 (eA.injective (Subtype.ext heq))
    have hy : (eB j₁).1 ≠ (eB j₂).1 := fun heq => hne (eB.injective (Subtype.ext heq))
    exact no_c4 hg hi₁.1 hi₂.1.symm hi₂.2 hi₁.2.symm hx hy
  have hsum : ∑ j : Fin b, (R j).card = cutEdges G S := by
    rw [← cutEdges_comm]
    unfold cutEdges
    rw [← Finset.sum_coe_sort Sᶜ (fun y => (Sᶜᶜ.filter (G.Adj y ·)).card)]
    rw [← Equiv.sum_comp eB]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.card_bij (fun i _ => (eA i).1) ?_ ?_ ?_
    · intro i hi
      simp only [R, mem_filter, mem_univ, true_and] at hi
      simp only [mem_filter, compl_compl]
      exact ⟨(eA i).2, hi.symm⟩
    · intro i₁ _ i₂ _ h
      exact eA.injective (Subtype.ext h)
    · intro x hx
      simp only [mem_filter, compl_compl] at hx
      refine ⟨eA.symm ⟨x, hx.1⟩, ?_, by simp⟩
      simp only [R, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
      exact hx.2.symm
  rw [← hsum]
  exact packing_score hab R hlin

/-- Every 2-colorable girth-≥ 6 graph on `Fin n` has at most `cap n` edges. -/
private lemma colorable_two_edges_le_cap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (hcol : G.Colorable 2) :
    G.edgeFinset.card ≤ cap n := by
  classical
  obtain ⟨c⟩ := hcol
  let S : Finset (Fin n) := Finset.univ.filter fun x => c x = 0
  have hS_indep : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hne := c.valid huv
    simp only [S, mem_filter, mem_univ, true_and] at hu hv
    exact hne (hu.trans hv.symm)
  have hSc_indep : ∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hne := c.valid huv
    simp only [S, mem_compl, mem_filter, mem_univ, true_and] at hu hv
    have hu1 : c u = 1 := Fin.ext (by have := (c u).isLt; have : (c u).val ≠ 0 := fun h => hu (Fin.ext h); omega)
    have hv1 : c v = 1 := Fin.ext (by have := (c v).isLt; have : (c v).val ≠ 0 := fun h => hv (Fin.ext h); omega)
    exact hne (hu1.trans hv1.symm)
  have h2e : 2 * G.edgeFinset.card = ∑ v : Fin n, G.degree v :=
    (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm
  have hsplit : ∑ v : Fin n, G.degree v = (∑ u ∈ S, G.degree u) + (∑ v ∈ Sᶜ, G.degree v) := by
    rw [← Finset.sum_union disjoint_compl_right, union_compl]
  have hcut1 : ∑ u ∈ S, G.degree u = cutEdges G S := (cutEdges_eq_deg_sum_of_indep G hS_indep).symm
  have hcut2 : ∑ v ∈ Sᶜ, G.degree v = cutEdges G S := by
    rw [← cutEdges_eq_deg_sum_of_indep G hSc_indep, cutEdges_comm]
  have heq : G.edgeFinset.card = cutEdges G S := by omega
  rw [heq]
  exact bip_cut_le_cap G hg S

/-- **Cut Compression**: In any nonbipartite graph of girth at least 6 on `n` vertices,
every cut `(S, Sᶜ)` has at most `cap (n - 1)` crossing edges. -/
private theorem cut_compression {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (hnb : ¬ G.Colorable 2) (S : Finset (Fin n)) :
    cutEdges G S ≤ cap (n - 1) := by
  classical
  have hmono : (∃ u ∈ S, ∃ v ∈ S, G.Adj u v) ∨ (∃ u ∈ Sᶜ, ∃ v ∈ Sᶜ, G.Adj u v) := by
    by_contra hnone
    push Not at hnone
    apply hnb
    refine ⟨SimpleGraph.Coloring.mk (fun x => if x ∈ S then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact (hnone.1 u hu v hv huv).elim
    · simp [hu, hv]
    · simp [hu, hv]
    · exact (hnone.2 u (mem_compl.mpr hu) v (mem_compl.mpr hv) huv).elim
  have hmain : ∀ (A : Finset (Fin n)), (∃ u₀ ∈ A, ∃ v₀ ∈ A, G.Adj u₀ v₀) →
      cutEdges G A ≤ cap (n - 1) := by
    intro A ⟨u₀, hu₀, v₀, hv₀, huv₀⟩
    have huv_ne : u₀ ≠ v₀ := huv₀.ne
    let A' : Finset (Fin n) := A.erase v₀
    let B : Finset (Fin n) := Aᶜ
    have hu₀A' : u₀ ∈ A' := mem_erase.mpr ⟨huv_ne, hu₀⟩
    have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
    have hAB : A'.card + B.card = n - 1 := by
      have h1 : A'.card = A.card - 1 := Finset.card_erase_of_mem hv₀
      have h2 : A.card + B.card = n := by
        have := Finset.card_add_card_compl A
        simp [B, this]
      omega
    let a := A'.card
    let b := B.card
    let eA : Fin a ≃ {x : Fin n // x ∈ A'} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe A')).symm
    let eB : Fin b ≃ {y : Fin n // y ∈ B} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    let adj' (x y : Fin n) : Prop :=
      if x = u₀ then (G.Adj u₀ y ∨ G.Adj v₀ y) else G.Adj x y
    let R : Fin b → Finset (Fin a) := fun j =>
      Finset.univ.filter fun i => adj' (eA i).1 (eB j).1
    have hlin : ∀ j₁ j₂ : Fin b, j₁ ≠ j₂ → (R j₁ ∩ R j₂).card ≤ 1 := by
      intro j₁ j₂ hne
      by_contra hgt
      have htwo : 1 < (R j₁ ∩ R j₂).card := by omega
      obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ := Finset.one_lt_card.mp htwo
      simp only [R, mem_inter, mem_filter, mem_univ, true_and] at hi₁ hi₂
      let x₁ := (eA i₁).1
      let x₂ := (eA i₂).1
      let y₁ := (eB j₁).1
      let y₂ := (eB j₂).1
      have hx12 : x₁ ≠ x₂ := fun h => hi12 (eA.injective (Subtype.ext h))
      have hy12 : y₁ ≠ y₂ := fun h => hne (eB.injective (Subtype.ext h))
      have hy1B : y₁ ∈ B := (eB j₁).2
      have hy2B : y₂ ∈ B := (eB j₂).2
      have hx1A : x₁ ∈ A := mem_of_mem_erase (eA i₁).2
      have hx2A : x₂ ∈ A := mem_of_mem_erase (eA i₂).2
      have hx1_nv : x₁ ≠ v₀ := (mem_erase.mp (eA i₁).2).1
      have hx2_nv : x₂ ≠ v₀ := (mem_erase.mp (eA i₂).2).1
      have hAB_disj : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy hxy =>
        (mem_compl.mp hy) (hxy ▸ hx)
      have hmerged : ∀ x ∈ A, x ≠ u₀ → x ≠ v₀ →
          (G.Adj u₀ y₁ ∨ G.Adj v₀ y₁) → (G.Adj u₀ y₂ ∨ G.Adj v₀ y₂) →
          G.Adj x y₁ → G.Adj x y₂ → False := by
        intro x _ hxu hxv h1 h2 hxy1 hxy2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact no_c4 hg h1 hxy1.symm hxy2 h2.symm hxu.symm hy12
        · exact no_c5 hg huv₀ h2 hxy2.symm hxy1 h1.symm
            (hAB_disj u₀ hu₀ y₂ hy2B) hxu.symm
            hxv.symm (hAB_disj v₀ hv₀ y₁ hy1B) hy12.symm
        · exact no_c5 hg huv₀.symm h2 hxy2.symm hxy1 h1.symm
            (hAB_disj v₀ hv₀ y₂ hy2B) hxv.symm
            hxu.symm (hAB_disj u₀ hu₀ y₁ hy1B) hy12.symm
        · exact no_c4 hg h1 hxy1.symm hxy2 h2.symm hxv.symm hy12
      by_cases h1u : x₁ = u₀
      · have h2u : x₂ ≠ u₀ := fun h => hx12 (h1u.trans h.symm)
        have h1' : (G.Adj u₀ y₁ ∨ G.Adj v₀ y₁) ∧ (G.Adj u₀ y₂ ∨ G.Adj v₀ y₂) := by
          simpa [adj', x₁, y₁, y₂, h1u] using hi₁
        have h2' : G.Adj x₂ y₁ ∧ G.Adj x₂ y₂ := by
          simpa [adj', x₂, y₁, y₂, h2u] using hi₂
        exact hmerged x₂ hx2A h2u hx2_nv h1'.1 h1'.2 h2'.1 h2'.2
      · by_cases h2u : x₂ = u₀
        · have h1' : G.Adj x₁ y₁ ∧ G.Adj x₁ y₂ := by
            simpa [adj', x₁, y₁, y₂, h1u] using hi₁
          have h2' : (G.Adj u₀ y₁ ∨ G.Adj v₀ y₁) ∧ (G.Adj u₀ y₂ ∨ G.Adj v₀ y₂) := by
            simpa [adj', x₂, y₁, y₂, h2u] using hi₂
          exact hmerged x₁ hx1A h1u hx1_nv h2'.1 h2'.2 h1'.1 h1'.2
        · have h1' : G.Adj x₁ y₁ ∧ G.Adj x₁ y₂ := by
            simpa [adj', x₁, y₁, y₂, h1u] using hi₁
          have h2' : G.Adj x₂ y₁ ∧ G.Adj x₂ y₂ := by
            simpa [adj', x₂, y₁, y₂, h2u] using hi₂
          exact no_c4 hg h1'.1 h2'.1.symm h2'.2 h1'.2.symm hx12 hy12
    have hsum : ∑ j : Fin b, (R j).card = cutEdges G A := by
      rw [← cutEdges_comm]
      unfold cutEdges
      rw [compl_compl]
      rw [← Finset.sum_coe_sort B (fun y => (A.filter (G.Adj y ·)).card)]
      rw [← Equiv.sum_comp eB]
      refine Finset.sum_congr rfl fun j _ => ?_
      let y := (eB j).1
      have hdisj_uv : ¬ (G.Adj u₀ y ∧ G.Adj v₀ y) := fun ⟨h1, h2⟩ =>
        no_triangle hg huv₀ h2 h1.symm
      refine Finset.card_bij
        (fun i _ => if (eA i).1 = u₀ then (if G.Adj u₀ y then u₀ else v₀) else (eA i).1) ?_ ?_ ?_
      · intro i hi
        simp only [R, mem_filter, mem_univ, true_and] at hi
        change adj' (eA i).1 y at hi
        split_ifs with h1 h2
        · exact mem_filter.mpr ⟨hu₀, h2.symm⟩
        · have hv : G.Adj v₀ y := by
            simp only [adj', h1, ↓reduceIte] at hi
            exact hi.resolve_left h2
          exact mem_filter.mpr ⟨hv₀, hv.symm⟩
        · have hx : G.Adj (eA i).1 y := by
            simp only [adj', h1, ↓reduceIte] at hi
            exact hi
          exact mem_filter.mpr ⟨mem_of_mem_erase (eA i).2, hx.symm⟩
      · intro i₁ _ i₂ _ h
        have hnv1 : (eA i₁).1 ≠ v₀ := (mem_erase.mp (eA i₁).2).1
        have hnv2 : (eA i₂).1 ≠ v₀ := (mem_erase.mp (eA i₂).2).1
        by_cases ha1 : (eA i₁).1 = u₀ <;> by_cases ha2 : (eA i₂).1 = u₀
        · exact eA.injective (Subtype.ext (ha1.trans ha2.symm))
        · simp only [ha1, ha2, ↓reduceIte] at h
          split_ifs at h
          · exact (ha2 h.symm).elim
          · exact (hnv2 h.symm).elim
        · simp only [ha1, ha2, ↓reduceIte] at h
          split_ifs at h
          · exact (ha1 h).elim
          · exact (hnv1 h).elim
        · simp only [ha1, ha2, ↓reduceIte] at h
          exact eA.injective (Subtype.ext h)
      · intro x hx
        simp only [mem_filter] at hx
        by_cases hxv : x = v₀
        · subst hxv
          refine ⟨eA.symm ⟨u₀, hu₀A'⟩, ?_, ?_⟩
          · simp only [R, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply, adj', ↓reduceIte]
            exact Or.inr hx.2.symm
          · have hnu : ¬ G.Adj u₀ y := fun hu => hdisj_uv ⟨hu, hx.2.symm⟩
            simp [hnu]
        · refine ⟨eA.symm ⟨x, mem_erase.mpr ⟨hxv, hx.1⟩⟩, ?_, ?_⟩
          · simp only [R, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply, adj']
            split_ifs with hxu
            · subst hxu; exact Or.inl hx.2.symm
            · exact hx.2.symm
          · simp only [Equiv.apply_symm_apply]
            split_ifs with hxu hgu
            · exact hxu.symm
            · subst hxu; exact (hgu hx.2.symm).elim
            · rfl
    rw [← hsum]
    exact packing_score hAB R hlin
  rcases hmono with hS | hSc
  · exact hmain S hS
  · rw [← cutEdges_comm]
    exact hmain Sᶜ hSc

/-- Corollary: any independent set `I` in a nonbipartite girth-≥ 6 graph satisfies
`∑ u ∈ I, G.degree u ≤ cap (n - 1)`. -/
private theorem indep_deg_sum_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (hnb : ¬ G.Colorable 2)
    {I : Finset (Fin n)} (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    ∑ u ∈ I, G.degree u ≤ cap (n - 1) := by
  rw [← cutEdges_eq_deg_sum_of_indep G hI]
  exact cut_compression G hg hnb I

/-- The closed 2-step independent set `S_v = {v} ∪ N₂(v)`. -/
private def Sv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : Finset (Fin n) :=
  insert v ((G.neighborFinset v).biUnion fun w => (G.neighborFinset w).erase v)

private lemma mem_Sv_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {v u : Fin n} :
    u ∈ Sv G v ↔ u = v ∨ (u ≠ v ∧ ∃ w : Fin n, G.Adj v w ∧ G.Adj w u) := by
  simp only [Sv, mem_insert, mem_biUnion, G.mem_neighborFinset, mem_erase]
  constructor
  · rintro (rfl | ⟨w, hvw, hne, hwu⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hne, w, hvw, hwu⟩
  · rintro (rfl | ⟨hne, w, hvw, hwu⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨w, hvw, hne, hwu⟩

private lemma Sv_indep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (v : Fin n) :
    ∀ x ∈ Sv G v, ∀ y ∈ Sv G v, ¬ G.Adj x y := by
  intro x hx y hy hxy
  rw [mem_Sv_iff] at hx hy
  rcases hx with rfl | ⟨hxv, w₁, hvw₁, hw₁x⟩
  · rcases hy with rfl | ⟨hyv, w₂, hvw₂, hw₂y⟩
    · exact G.ne_of_adj hxy rfl
    · exact no_triangle hg hxy hw₂y.symm hvw₂.symm
  · rcases hy with rfl | ⟨hyv, w₂, hvw₂, hw₂y⟩
    · exact no_triangle hg hvw₁ hw₁x hxy
    · by_cases hw : w₁ = w₂
      · subst hw
        exact no_triangle hg hw₁x hxy hw₂y.symm
      · have hne_xw2 : x ≠ w₂ := fun h => by
          subst h; exact no_triangle hg hvw₁ hw₁x hvw₂.symm
        have hne_yw1 : y ≠ w₁ := fun h => by
          subst h; exact no_triangle hg hvw₂ hw₂y hvw₁.symm
        exact no_c5 hg hvw₁ hw₁x hxy hw₂y.symm hvw₂.symm
          hxv.symm hyv.symm hne_yw1.symm hw hne_xw2

private lemma Sv_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (v : Fin n) :
    (Sv G v).card = 1 + ∑ w ∈ G.neighborFinset v, (G.degree w - 1) := by
  classical
  unfold Sv
  have hv_not : v ∉ (G.neighborFinset v).biUnion fun w => (G.neighborFinset w).erase v := by
    simp
  rw [Finset.card_insert_of_notMem hv_not]
  have hdisj : ((G.neighborFinset v : Set (Fin n))).PairwiseDisjoint
      (fun w => (G.neighborFinset w).erase v) := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint ((G.neighborFinset w₁).erase v) ((G.neighborFinset w₂).erase v)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [mem_coe, G.mem_neighborFinset] at hw₁ hw₂
    simp only [mem_erase, G.mem_neighborFinset] at hu₁ hu₂
    exact no_c4 hg hw₁ hu₁.2 hu₂.2.symm hw₂.symm hu₁.1.symm hne
  rw [Finset.card_biUnion hdisj]
  have hterm : ∀ w ∈ G.neighborFinset v, ((G.neighborFinset w).erase v).card = G.degree w - 1 := by
    intro w hw
    have hvw : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr ((G.mem_neighborFinset v w).mp hw).symm
    rw [Finset.card_erase_of_mem hvw, G.card_neighborFinset_eq_degree]
  rw [Finset.sum_congr rfl hterm]
  omega

private lemma Sv_deg_sum_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (hnb : ¬ G.Colorable 2) (v : Fin n) :
    ∑ u ∈ Sv G v, G.degree u ≤ cap (n - 1) :=
  indep_deg_sum_le G hg hnb (Sv_indep G hg v)

/-- Converse of `girth_of_test`: `HasGirthAtLeastSix G` implies the `Fin 3` cycle-absence test. -/
private lemma shortCycleTest_of_girth {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) :
    ∀ k : Fin 3, ∀ f : Fin (k.val + 3) → Fin n, Function.Injective f →
      ∃ u v : Fin (k.val + 3), ((u - v).val = 1 ∨ (v - u).val = 1) ∧ s(f u, f v) ∉ G.edgeFinset := by
  intro k f hf
  by_contra hall
  push Not at hall
  have hadj : ∀ u v : Fin (k.val + 3), ((u - v).val = 1 ∨ (v - u).val = 1) → G.Adj (f u) (f v) := by
    intro u v huv
    exact (SimpleGraph.mem_edgeFinset.mp (hall u v huv))
  fin_cases k
  · have h01 : G.Adj (f 0) (f 1) := hadj 0 1 (Or.inr (by decide))
    have h12 : G.Adj (f 1) (f 2) := hadj 1 2 (Or.inr (by decide))
    have h20 : G.Adj (f 2) (f 0) := hadj 2 0 (Or.inr (by decide))
    exact no_triangle hg h01 h12 h20
  · have h01 : G.Adj (f 0) (f 1) := hadj 0 1 (Or.inr (by decide))
    have h12 : G.Adj (f 1) (f 2) := hadj 1 2 (Or.inr (by decide))
    have h23 : G.Adj (f 2) (f 3) := hadj 2 3 (Or.inr (by decide))
    have h30 : G.Adj (f 3) (f 0) := hadj 3 0 (Or.inr (by decide))
    exact no_c4 hg h01 h12 h23 h30
      (fun h => by have := hf h; contradiction)
      (fun h => by have := hf h; contradiction)
  · have h01 : G.Adj (f 0) (f 1) := hadj 0 1 (Or.inr (by decide))
    have h12 : G.Adj (f 1) (f 2) := hadj 1 2 (Or.inr (by decide))
    have h23 : G.Adj (f 2) (f 3) := hadj 2 3 (Or.inr (by decide))
    have h34 : G.Adj (f 3) (f 4) := hadj 3 4 (Or.inr (by decide))
    have h40 : G.Adj (f 4) (f 0) := hadj 4 0 (Or.inr (by decide))
    exact no_c5 hg h01 h12 h23 h34 h40
      (fun h => by have := hf h; contradiction)
      (fun h => by have := hf h; contradiction)
      (fun h => by have := hf h; contradiction)
      (fun h => by have := hf h; contradiction)
      (fun h => by have := hf h; contradiction)

/-- Order-65 minimum-degree descent: if a girth-≥ 6 graph on `Fin 65` with `193 ≤ card E`
and `cap 64 ≤ 189` has a vertex of degree `≤ 3`, deleting it yields a direct `n = 64` witness
for `OMA.R_mo_99770_R1.H2`. -/
private theorem H2_of_order65_small_deg (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (h193 : 193 ≤ G.edgeFinset.card) (h64 : cap 64 ≤ 189)
    {v₀ : Fin 65} (hd : G.degree v₀ ≤ 3) :
    OMA.R_mo_99770_R1.H2 := by
  classical
  let emb : Fin 64 ↪ Fin 65 := ⟨v₀.succAbove, Fin.succAbove_right_injective⟩
  let H : SimpleGraph (Fin 64) := G.comap emb
  have hH_girth : HasGirthAtLeastSix H := by
    intro v w hw
    let fHom : H ↪g G := SimpleGraph.Embedding.comap emb G
    have hlen := hg (emb v) (w.map fHom.toHom) (hw.map fHom.injective)
    exact hlen.trans_eq (Walk.length_map fHom.toHom w)
  let E_good : Finset (Sym2 (Fin 65)) := G.edgeFinset.filter fun e => v₀ ∉ e
  have hE_inc : (G.edgeFinset.filter fun e => v₀ ∈ e).card = G.degree v₀ := by
    rw [← G.card_incidenceFinset_eq_degree]
    congr 1
    ext e
    simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
  have hE_good_card : 190 ≤ E_good.card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e => v₀ ∈ e)
    change (G.edgeFinset.filter fun e => v₀ ∈ e).card + E_good.card = G.edgeFinset.card at hpart
    omega
  have hH_edges : E_good.card ≤ H.edgeFinset.card := by
    refine Finset.card_le_card_of_injOn (fun e => Sym2.map (fun x =>
      if hx : x = v₀ then (0 : Fin 64) else (Fin.exists_succAbove_eq hx).choose) e) ?_ ?_
    · intro e he
      have he' : e ∈ G.edgeFinset ∧ v₀ ∉ e := mem_filter.mp (mem_coe.mp he)
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ≠ v₀ := fun h => he'.2 (by simp [h])
        have hb : b ≠ v₀ := fun h => he'.2 (by simp [h])
        have hpa : v₀.succAbove (Fin.exists_succAbove_eq ha).choose = a :=
          (Fin.exists_succAbove_eq ha).choose_spec
        have hpb : v₀.succAbove (Fin.exists_succAbove_eq hb).choose = b :=
          (Fin.exists_succAbove_eq hb).choose_spec
        simp only [Sym2.map_mk, ha, hb, ↓reduceDIte, mem_coe]
        refine SimpleGraph.mem_edgeFinset.mpr ?_
        change G.Adj (v₀.succAbove _) (v₀.succAbove _)
        rw [hpa, hpb]
        exact SimpleGraph.mem_edgeFinset.mp he'.1
    · intro e₁ he₁ e₂ he₂ hmap
      have he1' : e₁ ∈ G.edgeFinset ∧ v₀ ∉ e₁ := mem_filter.mp (mem_coe.mp he₁)
      have he2' : e₂ ∈ G.edgeFinset ∧ v₀ ∉ e₂ := mem_filter.mp (mem_coe.mp he₂)
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have ha1 : a₁ ≠ v₀ := fun h => he1'.2 (by simp [h])
          have hb1 : b₁ ≠ v₀ := fun h => he1'.2 (by simp [h])
          have ha2 : a₂ ≠ v₀ := fun h => he2'.2 (by simp [h])
          have hb2 : b₂ ≠ v₀ := fun h => he2'.2 (by simp [h])
          simp only [Sym2.map_mk, ha1, hb1, ha2, hb2, ↓reduceDIte, Sym2.eq_iff] at hmap
          have hpa1 := (Fin.exists_succAbove_eq ha1).choose_spec
          have hpb1 := (Fin.exists_succAbove_eq hb1).choose_spec
          have hpa2 := (Fin.exists_succAbove_eq ha2).choose_spec
          have hpb2 := (Fin.exists_succAbove_eq hb2).choose_spec
          rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← hpa1, ← hpb1, ← hpa2, ← hpb2, h1, h2]
          · rw [← hpa1, ← hpb1, ← hpa2, ← hpb2, h1, h2, Sym2.eq_swap]
  have hbig : cap 64 < H.edgeFinset.card := by omega
  refine ⟨64, H.edgeFinset, decide_eq_true ?_⟩
  refine ⟨by omega, ?_, ?_, ?_, Or.inl hbig⟩
  · intro q _ h64q
    have : q.val ^ 2 + q.val = 31 := by omega
    have hlt : q.val < 6 := by nlinarith
    interval_cases q.val <;> omega
  · intro e he
    exact H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
  · exact shortCycleTest_of_girth H hH_girth

-- Module C1 body (lives inside `namespace OMA.MO99770Core` after CutCompression.lean)

/-- Deleting a single edge from a girth-≥ 6 graph preserves girth ≥ 6. -/
private lemma girth_deleteEdge {n : ℕ} {G : SimpleGraph (Fin n)} (hg : HasGirthAtLeastSix G)
    (e : Sym2 (Fin n)) :
    HasGirthAtLeastSix (G.deleteEdges {e}) := by
  intro v w hw
  have hle : G.deleteEdges {e} ≤ G := SimpleGraph.deleteEdges_le _
  let fHom : G.deleteEdges {e} →g G := SimpleGraph.Hom.ofLE hle
  have hlen := hg v (w.map fHom) (hw.map Function.injective_id)
  exact hlen.trans_eq (Walk.length_map fHom w)

/-- If a nonbipartite girth-≥ 6 graph on `Fin 65` has `≥ 193` edges and `cap 65 ≤ 192`,
we can delete edges one at a time while preserving girth ≥ 6 and nonbipartiteness until
exactly `193` edges remain. -/
private theorem trim_to_193 (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (hnb : ¬ G.Colorable 2)
    (h193 : 193 ≤ G.edgeFinset.card) (h65 : cap 65 ≤ 192) :
    ∃ (G' : SimpleGraph (Fin 65)) (_ : DecidableRel G'.Adj),
      HasGirthAtLeastSix G' ∧ ¬ G'.Colorable 2 ∧ G'.edgeFinset.card = 193 := by
  classical
  suffices h : ∀ k (H : SimpleGraph (Fin 65)) [DecidableRel H.Adj],
      HasGirthAtLeastSix H → ¬ H.Colorable 2 → H.edgeFinset.card = 193 + k →
      ∃ (G' : SimpleGraph (Fin 65)) (_ : DecidableRel G'.Adj),
        HasGirthAtLeastSix G' ∧ ¬ G'.Colorable 2 ∧ G'.edgeFinset.card = 193 by
    exact h (G.edgeFinset.card - 193) G hg hnb (by omega)
  intro k
  induction k with
  | zero =>
    intro H _ hHg hHnb hHcard
    exact ⟨H, inferInstance, hHg, hHnb, by omega⟩
  | succ k ih =>
    intro H _ hHg hHnb hHcard
    have hpos : 0 < H.edgeFinset.card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    let H' : SimpleGraph (Fin 65) := H.deleteEdges {e}
    have hH'g : HasGirthAtLeastSix H' := girth_deleteEdge hHg e
    have hH'card : H'.edgeFinset.card = 193 + k := by
      have hset : H'.edgeFinset = H.edgeFinset.erase e := by
        ext x
        simp only [H', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
          Set.mem_sdiff, Set.mem_singleton_iff, mem_erase]
        exact ⟨fun ⟨hx, hne⟩ => ⟨hne, hx⟩, fun ⟨hne, hx⟩ => ⟨hx, hne⟩⟩
      rw [hset, Finset.card_erase_of_mem he]
      omega
    have hH'nb : ¬ H'.Colorable 2 := by
      intro hcol
      have hle := colorable_two_edges_le_cap H' hH'g hcol
      omega
    exact ih H' hH'g hH'nb hH'card

/-- Helper for `H = 1`: adjacent vertices in `R` have disjoint `N₁`-types, forcing
`d_R(r₁) + d_R(r₂) ≥ 5`. -/
private lemma H1_edge_sum_ge5 (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G)
    (N₁ N₂ R : Finset (Fin 65)) (π : Fin 65 → Fin 65)
    (hN1_card : N₁.card = 7)
    (hRN1 : Disjoint R N₁) (hRN2 : Disjoint R N₂)
    (hπ_spec : ∀ u ∈ N₂, π u ∈ N₁ ∧ G.Adj u (π u))
    (hR_split_deg : ∀ r ∈ R, (N₂.filter (G.Adj r ·)).card + (R.filter (G.Adj r ·)).card = 6)
    {r₁ r₂ : Fin 65} (hr1 : r₁ ∈ R) (hr2 : r₂ ∈ R) (hr12 : G.Adj r₁ r₂) :
    5 ≤ (R.filter (G.Adj r₁ ·)).card + (R.filter (G.Adj r₂ ·)).card := by
  classical
  let A₁ : Finset (Fin 65) := (N₂.filter (G.Adj r₁ ·)).image π
  let A₂ : Finset (Fin 65) := (N₂.filter (G.Adj r₂ ·)).image π
  have hA1_sub : A₁ ⊆ N₁ := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
    exact (hπ_spec u (mem_filter.mp hu).1).1
  have hA2_sub : A₂ ⊆ N₁ := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
    exact (hπ_spec u (mem_filter.mp hu).1).1
  have hA1_card : A₁.card = (N₂.filter (G.Adj r₁ ·)).card := by
    refine Finset.card_image_of_injOn fun u₁ hu1 u₂ hu2 heq => ?_
    by_contra hne
    have h1 := mem_filter.mp hu1
    have h2 := mem_filter.mp hu2
    have hp1 := hπ_spec u₁ h1.1
    have hp2 := hπ_spec u₂ h2.1
    have hr1_ne_y : r₁ ≠ π u₁ := fun h =>
      Finset.disjoint_left.mp hRN1 hr1 (h ▸ hp1.1)
    have hp2' : G.Adj u₂ (π u₁) := by rw [heq]; exact hp2.2
    exact no_c4 hg h1.2 hp1.2 hp2'.symm h2.2.symm hr1_ne_y hne
  have hA2_card : A₂.card = (N₂.filter (G.Adj r₂ ·)).card := by
    refine Finset.card_image_of_injOn fun u₁ hu1 u₂ hu2 heq => ?_
    by_contra hne
    have h1 := mem_filter.mp hu1
    have h2 := mem_filter.mp hu2
    have hp1 := hπ_spec u₁ h1.1
    have hp2 := hπ_spec u₂ h2.1
    have hr2_ne_y : r₂ ≠ π u₁ := fun h =>
      Finset.disjoint_left.mp hRN1 hr2 (h ▸ hp1.1)
    have hp2' : G.Adj u₂ (π u₁) := by rw [heq]; exact hp2.2
    exact no_c4 hg h1.2 hp1.2 hp2'.symm h2.2.symm hr2_ne_y hne
  have hA_disj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨u₁, hu1, rfl⟩ := mem_image.mp hy1
    obtain ⟨u₂, hu2, heq⟩ := mem_image.mp hy2
    have h1 := mem_filter.mp hu1
    have h2 := mem_filter.mp hu2
    have hp1 := hπ_spec u₁ h1.1
    have hp2 := hπ_spec u₂ h2.1
    by_cases hu12 : u₁ = u₂
    · subst hu12
      exact no_triangle hg hr12 h2.2 h1.2.symm
    · have hr1_ne_u2 : r₁ ≠ u₂ := fun h =>
        Finset.disjoint_left.mp hRN2 hr1 (h ▸ h2.1)
      have hr2_ne_u1 : r₂ ≠ u₁ := fun h =>
        Finset.disjoint_left.mp hRN2 hr2 (h ▸ h1.1)
      have hr1_ne_y : r₁ ≠ π u₁ := fun h =>
        Finset.disjoint_left.mp hRN1 hr1 (h ▸ hp1.1)
      have hr2_ne_y : r₂ ≠ π u₁ := fun h =>
        Finset.disjoint_left.mp hRN1 hr2 (h ▸ hp1.1)
      have hp2' : G.Adj u₂ (π u₁) := by rw [← heq]; exact hp2.2
      exact no_c5 hg hr12 h2.2 hp2' hp1.2.symm h1.2.symm
        hr1_ne_u2 hr1_ne_y hr2_ne_y hr2_ne_u1 (Ne.symm hu12)
  have hle7 : A₁.card + A₂.card ≤ 7 := by
    calc A₁.card + A₂.card = (A₁ ∪ A₂).card := (Finset.card_union_of_disjoint hA_disj).symm
      _ ≤ N₁.card := Finset.card_le_card (Finset.union_subset hA1_sub hA2_sub)
      _ = 7 := hN1_card
  have hs1 := hR_split_deg r₁ hr1
  have hs2 := hR_split_deg r₂ hr2
  omega

/-- Helper for `H = 1`: `Δ_R ≥ 5` fails cut compression on `insert x (Sv G v₀)`. -/
private lemma H1_R_case_ge5 (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (hnb : ¬ G.Colorable 2) (h64 : cap 64 ≤ 189)
    (v₀ : Fin 65) (N₁ N₂ R : Finset (Fin 65))
    (hN1_eq : N₁ = G.neighborFinset v₀) (hN1_card : N₁.card = 7)
    (hN2_eq : N₂ = (Sv G v₀).erase v₀) (hN2_card : N₂.card = 30)
    (hN2_deg6 : ∀ u ∈ N₂, G.degree u = 6)
    (hR_disj_Sv : Disjoint R (Sv G v₀)) (hRN1 : Disjoint R N₁)
    (hR_split_deg : ∀ r ∈ R, (N₂.filter (G.Adj r ·)).card + (R.filter (G.Adj r ·)).card = 6)
    {x : Fin 65} (hxR : x ∈ R) (hdx5 : 5 ≤ (R.filter (G.Adj x ·)).card) : False := by
  classical
  have hv0_mem_Sv : v₀ ∈ Sv G v₀ := (mem_Sv_iff G).mpr (Or.inl rfl)
  let S : Finset (Fin 65) := insert x (Sv G v₀)
  have hx_not_Sv : x ∉ Sv G v₀ := Finset.disjoint_left.mp hR_disj_Sv hxR
  have hcut_le : cutEdges G S ≤ 189 := (cut_compression G hg hnb S).trans h64
  have hN1_sub_Sc : N₁ ⊆ Sᶜ := by
    intro y hy
    refine mem_compl.mpr ?_
    simp only [S, mem_insert, not_or]
    refine ⟨fun h => Finset.disjoint_left.mp hRN1 hxR (h ▸ hy), fun hSv => ?_⟩
    rw [hN1_eq] at hy
    exact Sv_indep G hg v₀ v₀ hv0_mem_Sv y hSv ((G.mem_neighborFinset v₀ y).mp hy)
  have hRx_sub_Sc : R.erase x ⊆ Sᶜ := by
    intro r hr
    refine mem_compl.mpr ?_
    simp only [S, mem_insert, not_or]
    exact ⟨(mem_erase.mp hr).1, Finset.disjoint_left.mp hR_disj_Sv (mem_of_mem_erase hr)⟩
  have hcut_v0 : (Sᶜ.filter (G.Adj v₀ ·)).card = 7 := by
    have h1 : Sᶜ.filter (G.Adj v₀ ·) = N₁ := by
      ext y
      simp only [mem_filter, hN1_eq, G.mem_neighborFinset]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hN1_sub_Sc (by rw [hN1_eq]; exact (G.mem_neighborFinset v₀ y).mpr h), h⟩⟩
    rw [h1, hN1_card]
  have hcut_x : (R.filter (G.Adj x ·)).card ≤ (Sᶜ.filter (G.Adj x ·)).card := by
    refine Finset.card_le_card fun r hr => ?_
    have hr' := mem_filter.mp hr
    exact mem_filter.mpr ⟨hRx_sub_Sc (mem_erase.mpr ⟨hr'.2.ne.symm, hr'.1⟩), hr'.2⟩
  have hcut_N2 : ∀ u ∈ N₂, (Sᶜ.filter (G.Adj u ·)).card + (if G.Adj x u then 1 else 0) = 6 := by
    intro u hu
    have huSv : u ∈ Sv G v₀ := by rw [hN2_eq] at hu; exact mem_of_mem_erase hu
    have hsub : G.neighborFinset u ⊆ insert x (Sᶜ.filter (G.Adj u ·)) := by
      intro z hz
      have huz := (G.mem_neighborFinset u z).mp hz
      by_cases hzx : z = x
      · exact mem_insert.mpr (Or.inl hzx)
      · refine mem_insert_of_mem (mem_filter.mpr ⟨mem_compl.mpr ?_, huz⟩)
        simp only [S, mem_insert, not_or]
        exact ⟨hzx, fun hzSv => Sv_indep G hg v₀ u huSv z hzSv huz⟩
    have hx_not_filt : x ∉ Sᶜ.filter (G.Adj u ·) := fun hm =>
      (mem_compl.mp (mem_filter.mp hm).1) (mem_insert_self x _)
    by_cases hxu : G.Adj x u
    · have heq : G.neighborFinset u = insert x (Sᶜ.filter (G.Adj u ·)) :=
        Finset.Subset.antisymm hsub (by
          intro z hz
          rcases mem_insert.mp hz with hzx | hm
          · rw [hzx]; exact (G.mem_neighborFinset u x).mpr hxu.symm
          · exact (G.mem_neighborFinset u z).mpr (mem_filter.mp hm).2)
      have hc : G.degree u = (Sᶜ.filter (G.Adj u ·)).card + 1 := by
        rw [← G.card_neighborFinset_eq_degree, heq, Finset.card_insert_of_notMem hx_not_filt]
      have h6 := hN2_deg6 u hu
      simp [hxu]; omega
    · have heq : G.neighborFinset u = Sᶜ.filter (G.Adj u ·) := by
        ext z
        constructor
        · intro hz
          have hm := hsub hz
          rcases mem_insert.mp hm with hzx | hm'
          · rw [hzx] at hz; exact (hxu ((G.mem_neighborFinset u x).mp hz).symm).elim
          · exact hm'
        · intro hm
          exact (G.mem_neighborFinset u z).mpr (mem_filter.mp hm).2
      have hc : G.degree u = (Sᶜ.filter (G.Adj u ·)).card := by
        rw [← G.card_neighborFinset_eq_degree, heq]
      have h6 := hN2_deg6 u hu
      simp [hxu]; omega
  have hsum_N2 : ∑ u ∈ N₂, (Sᶜ.filter (G.Adj u ·)).card + (N₂.filter (G.Adj x ·)).card = 180 := by
    have h1 : ∑ u ∈ N₂, ((Sᶜ.filter (G.Adj u ·)).card + (if G.Adj x u then 1 else 0)) =
        ∑ _u ∈ N₂, (6 : ℕ) := Finset.sum_congr rfl hcut_N2
    rw [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, hN2_card] at h1
    simpa using h1
  have hcut_expand : cutEdges G S =
      (Sᶜ.filter (G.Adj x ·)).card + (Sᶜ.filter (G.Adj v₀ ·)).card +
      ∑ u ∈ N₂, (Sᶜ.filter (G.Adj u ·)).card := by
    unfold cutEdges
    rw [Finset.sum_insert hx_not_Sv, ← Finset.add_sum_erase (Sv G v₀) _ hv0_mem_Sv, ← hN2_eq]
    omega
  have hx_split := hR_split_deg x hxR
  omega

/-- Helper for `H = 1`: `Δ_R = 4` leaves `2` edges in `R` off `x`, giving an edge `u ~ w`
with `d_R(u) + d_R(w) ≤ 4 < 5`. -/
private lemma H1_R_case_eq4 (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (R : Finset (Fin 65))
    (hdR_sum : ∑ r ∈ R, (R.filter (G.Adj r ·)).card = 12)
    (hedge_sum_ge5 : ∀ r₁ ∈ R, ∀ r₂ ∈ R, G.Adj r₁ r₂ →
      5 ≤ (R.filter (G.Adj r₁ ·)).card + (R.filter (G.Adj r₂ ·)).card)
    {x : Fin 65} (hxR : x ∈ R) (hdx4 : (R.filter (G.Adj x ·)).card = 4) : False := by
  classical
  let E_R : Finset (Sym2 (Fin 65)) := G.edgeFinset.filter fun e => ∀ z ∈ e, z ∈ R
  have hER_sum : 2 * E_R.card = ∑ r ∈ R, (R.filter (G.Adj r ·)).card := by
    have h1 : ∑ r ∈ R, (R.filter (G.Adj r ·)).card = ∑ r ∈ R, (E_R.filter (r ∈ ·)).card := by
      refine Finset.sum_congr rfl fun r hr => ?_
      refine Finset.card_bij (fun z _ => s(r, z)) ?_ ?_ ?_
      · intro z hz
        have hz' := mem_filter.mp hz
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hz'.2, ?_⟩, by simp⟩
        intro y hy
        simp only [Sym2.mem_iff] at hy
        rcases hy with rfl | rfl
        · exact hr
        · exact hz'.1
      · intro z₁ hz1 z₂ _ heq
        simp only [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact ((mem_filter.mp hz1).2.ne h.symm).elim
      · intro e he
        have he' := mem_filter.mp he
        have heR := mem_filter.mp he'.1
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at he'
          rcases he'.2 with rfl | rfl
          · exact ⟨b, mem_filter.mpr ⟨heR.2 b (by simp), SimpleGraph.mem_edgeFinset.mp heR.1⟩, rfl⟩
          · exact ⟨a, mem_filter.mpr ⟨heR.2 a (by simp), (SimpleGraph.mem_edgeFinset.mp heR.1).symm⟩,
              Sym2.eq_swap⟩
    rw [h1]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have h2 : ∀ e ∈ E_R, ∑ r ∈ R, (if r ∈ e then (1 : ℕ) else 0) = 2 := by
      intro e he
      have heR := mem_filter.mp he
      have hadj := SimpleGraph.mem_edgeFinset.mp heR.1
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := hadj.ne
        have haR : a ∈ R := heR.2 a (by simp)
        have hbR : b ∈ R := heR.2 b (by simp)
        have hf : R.filter (fun r => r ∈ s(a, b)) = {a, b} := by
          ext r
          simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        rw [← Finset.card_filter, hf, Finset.card_pair hab]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hER_card : E_R.card = 6 := by omega
  let E_off : Finset (Sym2 (Fin 65)) := E_R.filter fun e => x ∉ e
  have hE_inc_x : (E_R.filter fun e => x ∈ e).card = (R.filter (G.Adj x ·)).card := by
    symm
    refine Finset.card_bij (fun z _ => s(x, z)) ?_ ?_ ?_
    · intro z hz
      have hz' := mem_filter.mp hz
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hz'.2, ?_⟩, by simp⟩
      intro y hy; simp only [Sym2.mem_iff] at hy
      rcases hy with rfl | rfl
      · exact hxR
      · exact hz'.1
    · intro z₁ hz1 z₂ _ heq
      simp only [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact ((mem_filter.mp hz1).2.ne h.symm).elim
    · intro e he
      have he' := mem_filter.mp he
      have heR := mem_filter.mp he'.1
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at he'
        rcases he'.2 with rfl | rfl
        · exact ⟨b, mem_filter.mpr ⟨heR.2 b (by simp), SimpleGraph.mem_edgeFinset.mp heR.1⟩, rfl⟩
        · exact ⟨a, mem_filter.mpr ⟨heR.2 a (by simp), (SimpleGraph.mem_edgeFinset.mp heR.1).symm⟩,
            Sym2.eq_swap⟩
  have hEoff_card : E_off.card = 2 := by
    have hpart := Finset.card_filter_add_card_filter_not (s := E_R) (p := fun e => x ∈ e)
    change (E_R.filter fun e => x ∈ e).card + E_off.card = E_R.card at hpart
    omega
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < E_off.card)
  have he0' := mem_filter.mp he₀
  have he0R := mem_filter.mp he0'.1
  induction e₀ using Sym2.ind with
  | _ u w =>
    have huw : G.Adj u w := SimpleGraph.mem_edgeFinset.mp he0R.1
    have huR : u ∈ R := he0R.2 u (by simp)
    have hwR : w ∈ R := he0R.2 w (by simp)
    have hux : u ≠ x := fun h => he0'.2 (by simp [h])
    have hwx : w ≠ x := fun h => he0'.2 (by simp [h])
    have htri : ¬ (G.Adj u x ∧ G.Adj w x) := fun ⟨h1, h2⟩ =>
      no_triangle hg huw h2 h1.symm
    have hd_bound : ∀ z ∈ R, z ≠ x →
        (R.filter (G.Adj z ·)).card ≤ (E_off.filter (z ∈ ·)).card + (if G.Adj z x then 1 else 0) := by
      intro z hzR hzx
      have h1 : (R.filter (G.Adj z ·)).card =
          ((R.erase x).filter (G.Adj z ·)).card + (if G.Adj z x then 1 else 0) := by
        by_cases hzx_adj : G.Adj z x
        · have hf : R.filter (G.Adj z ·) = insert x ((R.erase x).filter (G.Adj z ·)) := by
            ext y; simp only [mem_filter, mem_insert, mem_erase]
            constructor
            · intro ⟨hyR, hzy⟩; by_cases hyx : y = x; exact Or.inl hyx; exact Or.inr ⟨⟨hyx, hyR⟩, hzy⟩
            · rintro (rfl | ⟨⟨_, hyR⟩, hzy⟩); exact ⟨hxR, hzx_adj⟩; exact ⟨hyR, hzy⟩
          have hx_not : x ∉ (R.erase x).filter (G.Adj z ·) := by simp
          simp only [hf, Finset.card_insert_of_notMem hx_not, hzx_adj, ↓reduceIte]
        · have hf : R.filter (G.Adj z ·) = (R.erase x).filter (G.Adj z ·) := by
            ext y; simp only [mem_filter, mem_erase]
            exact ⟨fun ⟨hyR, hzy⟩ => ⟨⟨fun h => hzx_adj (h ▸ hzy), hyR⟩, hzy⟩,
              fun ⟨⟨_, hyR⟩, hzy⟩ => ⟨hyR, hzy⟩⟩
          simp [hf, hzx_adj]
      rw [h1]
      have h2 : ((R.erase x).filter (G.Adj z ·)).card ≤ (E_off.filter (z ∈ ·)).card := by
        refine Finset.card_le_card_of_injOn (fun y => s(z, y)) ?_ ?_
        · intro y hy
          have hy' := mem_filter.mp (mem_coe.mp hy)
          have hyx := mem_erase.mp hy'.1
          refine mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
            ⟨SimpleGraph.mem_edgeFinset.mpr hy'.2, ?_⟩, ?_⟩, by simp⟩)
          · intro t ht; simp only [Sym2.mem_iff] at ht; rcases ht with rfl | rfl; exact hzR; exact hyx.2
          · simp only [Sym2.mem_iff, not_or]; exact ⟨hzx.symm, hyx.1.symm⟩
        · intro y₁ hy1 y₂ _ heq
          simp only [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · exact ((mem_filter.mp (mem_coe.mp hy1)).2.ne h.symm).elim
      omega
    have hinc_sum : (E_off.filter (u ∈ ·)).card + (E_off.filter (w ∈ ·)).card ≤ 3 := by
      have hun := Finset.card_union_add_card_inter (E_off.filter (u ∈ ·)) (E_off.filter (w ∈ ·))
      have hle2 : ((E_off.filter (u ∈ ·)) ∪ (E_off.filter (w ∈ ·))).card ≤ E_off.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hinter : ((E_off.filter (u ∈ ·)) ∩ (E_off.filter (w ∈ ·))).card ≤ 1 := by
        have hsub : (E_off.filter (u ∈ ·)) ∩ (E_off.filter (w ∈ ·)) ⊆ {s(u, w)} := by
          intro e he
          simp only [mem_inter, mem_filter] at he
          rw [mem_singleton]
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.mem_iff] at he
            simp only [Sym2.eq_iff]
            rcases he.1.2 with rfl | rfl <;> rcases he.2.2 with rfl | rfl
            · exact (huw.ne rfl).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (huw.ne rfl).elim
        exact (Finset.card_le_card hsub).trans (by simp)
      omega
    have hdu := hd_bound u huR hux
    have hdw := hd_bound w hwR hwx
    have h5 := hedge_sum_ge5 u huR w hwR huw
    by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj w x
    · exact htri ⟨h1, h2⟩
    · simp [h1, h2] at hdu hdw; omega
    · simp [h1, h2] at hdu hdw; omega
    · simp [h1, h2] at hdu hdw; omega

/-- Helper for `H = 1`: `Δ_R ≤ 3` gives `7 ≤ |R₂| ≤ 6` via the closed 2-neighborhood of a
degree-3 vertex in `R₂`. -/
private lemma H1_R_case_le3 (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (R : Finset (Fin 65))
    (hdR_sum : ∑ r ∈ R, (R.filter (G.Adj r ·)).card = 12)
    (hedge_sum_ge5 : ∀ r₁ ∈ R, ∀ r₂ ∈ R, G.Adj r₁ r₂ →
      5 ≤ (R.filter (G.Adj r₁ ·)).card + (R.filter (G.Adj r₂ ·)).card)
    (hle3 : ∀ r ∈ R, (R.filter (G.Adj r ·)).card ≤ 3) : False := by
  classical
  let dR (r : Fin 65) : ℕ := (R.filter (G.Adj r ·)).card
  let R₂ : Finset (Fin 65) := R.filter fun r => 1 ≤ dR r
  have hR2_ge2 : ∀ r ∈ R₂, 2 ≤ dR r := by
    intro r hr
    have hr' := mem_filter.mp hr
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < dR r)
    have hy' := mem_filter.mp hy
    have h5 := hedge_sum_ge5 r hr'.1 y hy'.1 hy'.2
    have h3 := hle3 y hy'.1
    change 2 ≤ (R.filter (G.Adj r ·)).card
    omega
  have hR2_sum : ∑ r ∈ R₂, dR r = 12 := by
    have hzero : ∑ r ∈ R \ R₂, dR r = 0 :=
      Finset.sum_eq_zero fun r hr => by
        have := mem_sdiff.mp hr
        simp only [R₂, mem_filter, not_and, not_le] at this
        have := this.2 this.1; omega
    have hs := Finset.sum_sdiff (f := dR) (Finset.filter_subset (fun r => 1 ≤ dR r) R)
    change ∑ r ∈ R \ R₂, dR r + ∑ r ∈ R₂, dR r = ∑ r ∈ R, dR r at hs
    change ∑ r ∈ R, dR r = 12 at hdR_sum
    omega
  have hR2_card_le6 : R₂.card ≤ 6 := by
    have h2 : 2 * R₂.card ≤ ∑ r ∈ R₂, dR r := by
      calc 2 * R₂.card = ∑ _r ∈ R₂, (2 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ r ∈ R₂, dR r := Finset.sum_le_sum hR2_ge2
    omega
  have hex3 : ∃ x ∈ R₂, dR x = 3 := by
    by_contra hno3
    push Not at hno3
    obtain ⟨x, hx⟩ : R₂.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hR2_sum
      simp at hR2_sum
    have hx' := mem_filter.mp hx
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < dR x)
    have hy' := mem_filter.mp hy
    have hy2 : y ∈ R₂ := mem_filter.mpr ⟨hy'.1, Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨hx'.1, hy'.2.symm⟩⟩⟩
    have h5 := hedge_sum_ge5 x hx'.1 y hy'.1 hy'.2
    have hx3 := hle3 x hx'.1; have hxn := hno3 x hx
    have hy3 := hle3 y hy'.1; have hyn := hno3 y hy2
    change (R.filter (G.Adj x ·)).card ≠ 3 at hxn
    change (R.filter (G.Adj y ·)).card ≠ 3 at hyn
    omega
  obtain ⟨x, hxR2, hdx3⟩ := hex3
  have hxR : x ∈ R := (mem_filter.mp hxR2).1
  let A : Finset (Fin 65) := R.filter (G.Adj x ·)
  have hA_card : A.card = 3 := hdx3
  have hA_sub : A ⊆ R₂ := fun y hy => by
    have hy' := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy'.1, Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨hxR, hy'.2.symm⟩⟩⟩
  let B : Finset (Fin 65) := A.biUnion fun y => (R.filter (G.Adj y ·)).erase x
  have hB_sub : B ⊆ R₂ := by
    intro z hz
    obtain ⟨y, hy, hz'⟩ := mem_biUnion.mp hz
    have hzr := mem_filter.mp (mem_of_mem_erase hz')
    exact mem_filter.mpr ⟨hzr.1, Finset.card_pos.mpr ⟨y, mem_filter.mpr ⟨(mem_filter.mp hy).1, hzr.2.symm⟩⟩⟩
  have hB_card_ge3 : 3 ≤ B.card := by
    have hdisj : (A : Set (Fin 65)).PairwiseDisjoint (fun y => (R.filter (G.Adj y ·)).erase x) := by
      intro y₁ hy1 y₂ hy2 hne
      change Disjoint ((R.filter (G.Adj y₁ ·)).erase x) ((R.filter (G.Adj y₂ ·)).erase x)
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 := mem_filter.mp (mem_of_mem_erase hz1)
      have h2 := mem_filter.mp (mem_of_mem_erase hz2)
      have hy1' := mem_filter.mp (mem_coe.mp hy1)
      have hy2' := mem_filter.mp (mem_coe.mp hy2)
      exact no_c4 hg hy1'.2 h1.2 h2.2.symm hy2'.2.symm (mem_erase.mp hz1).1.symm hne
    rw [Finset.card_biUnion hdisj]
    calc 3 = ∑ _y ∈ A, (1 : ℕ) := by rw [Finset.sum_const, hA_card]; rfl
      _ ≤ ∑ y ∈ A, ((R.filter (G.Adj y ·)).erase x).card := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hx_mem : x ∈ R.filter (G.Adj y ·) := mem_filter.mpr ⟨hxR, (mem_filter.mp hy).2.symm⟩
        rw [Finset.card_erase_of_mem hx_mem]
        have hge2 := hR2_ge2 y (hA_sub hy)
        change 2 ≤ (R.filter (G.Adj y ·)).card at hge2
        omega
  have hx_not_A : x ∉ A := fun hm => G.ne_of_adj (mem_filter.mp hm).2 rfl
  have hx_not_B : x ∉ B := by
    intro hm; obtain ⟨_, _, hz⟩ := mem_biUnion.mp hm; exact (mem_erase.mp hz).1 rfl
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    obtain ⟨y, hyA, hz'⟩ := mem_biUnion.mp hzB
    exact no_triangle hg (mem_filter.mp hyA).2 (mem_filter.mp (mem_of_mem_erase hz')).2 (mem_filter.mp hzA).2.symm
  have h7 : 7 ≤ R₂.card := by
    have hsub : insert x (A ∪ B) ⊆ R₂ := Finset.insert_subset hxR2 (Finset.union_subset hA_sub hB_sub)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hx_not_A, hx_not_B]),
      Finset.card_union_of_disjoint hAB_disj, hA_card] at hc
    omega
  omega

/-- **Order-65 `H = 1` Elimination**: No nonbipartite girth-≥ 6 graph on `Fin 65` with
exactly `193` edges and `cap 64 ≤ 189` can have total degree excess `∑ v, (G.degree v - 6) = 1`. -/
private theorem no_order65_H_eq_one (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (hnb : ¬ G.Colorable 2)
    (h193 : G.edgeFinset.card = 193) (h64 : cap 64 ≤ 189)
    (hH : ∑ v : Fin 65, (G.degree v - 6) = 1) : False := by
  classical
  -- Step 1: Total degree sum is 386, and there is a unique vertex v₀ with degree 7.
  have hdeg_sum : ∑ v : Fin 65, G.degree v = 386 := by
    have := SimpleGraph.sum_degrees_eq_twice_card_edges G
    omega
  have hex_v0 : ∃ v₀ : Fin 65, G.degree v₀ = 7 ∧ ∀ u : Fin 65, u ≠ v₀ → G.degree u ≤ 6 := by
    have hex : ∃ v₀ : Fin 65, 1 ≤ G.degree v₀ - 6 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ v : Fin 65, (G.degree v - 6) = 0 :=
        Finset.sum_eq_zero fun v _ => by have := hall v; omega
      omega
    obtain ⟨v₀, hv₀⟩ := hex
    have hsplit := Finset.add_sum_erase Finset.univ (fun v : Fin 65 => G.degree v - 6) (mem_univ v₀)
    have hle1 : G.degree v₀ - 6 ≤ 1 := by omega
    have hv0_deg : G.degree v₀ = 7 := by omega
    have hrest : ∑ u ∈ Finset.univ.erase v₀, (G.degree u - 6) = 0 := by omega
    refine ⟨v₀, hv0_deg, fun u hu => ?_⟩
    have h0 : G.degree u - 6 = 0 :=
      (Finset.sum_eq_zero_iff.mp hrest) u (mem_erase.mpr ⟨hu, mem_univ u⟩)
    omega
  obtain ⟨v₀, hv₀_deg, hrest_le⟩ := hex_v0
  -- Step 2: Total deficit outside v₀ is 5.
  have hdef_sum : ∑ u ∈ Finset.univ.erase v₀, (6 - G.degree u) = 5 := by
    have h1 : ∑ u ∈ Finset.univ.erase v₀, G.degree u = 379 := by
      have := Finset.add_sum_erase Finset.univ (fun v : Fin 65 => G.degree v) (mem_univ v₀)
      omega
    have h2 : ∑ u ∈ Finset.univ.erase v₀, (G.degree u + (6 - G.degree u)) =
        ∑ _u ∈ Finset.univ.erase v₀, (6 : ℕ) :=
      Finset.sum_congr rfl fun u hu => by have := hrest_le u (mem_erase.mp hu).1; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (mem_univ v₀),
      Finset.card_univ, Fintype.card_fin] at h2
    simp only [smul_eq_mul] at h2
    omega
  -- Step 3: Apply S_{v₀} cut compression to force all 5 units of deficit into N₁ = N(v₀).
  let N₁ : Finset (Fin 65) := G.neighborFinset v₀
  have hN1_card : N₁.card = 7 := by rw [G.card_neighborFinset_eq_degree, hv₀_deg]
  have hv0_not_N1 : v₀ ∉ N₁ := by simp [N₁]
  have hN1_sub : N₁ ⊆ Finset.univ.erase v₀ := fun y hy =>
    mem_erase.mpr ⟨fun h => hv0_not_N1 (h ▸ hy), mem_univ y⟩
  let w : ℕ := ∑ y ∈ N₁, (6 - G.degree y)
  have hw_le : w ≤ 5 := by
    calc w ≤ ∑ u ∈ Finset.univ.erase v₀, (6 - G.degree u) :=
          Finset.sum_le_sum_of_subset hN1_sub
      _ = 5 := hdef_sum
  have hSv_card_eq : (Sv G v₀).card + w = 36 := by
    rw [Sv_card G hg v₀]
    have hsum : ∑ y ∈ N₁, ((G.degree y - 1) + (6 - G.degree y)) = ∑ _y ∈ N₁, (5 : ℕ) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hpos : 1 ≤ G.degree y := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v₀, (G.mem_neighborFinset y v₀).mpr ((G.mem_neighborFinset v₀ y).mp hy).symm⟩
      have hle6 : G.degree y ≤ 6 := hrest_le y (fun h => hv0_not_N1 (h ▸ hy))
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, hN1_card] at hsum
    simp only [smul_eq_mul] at hsum
    change 1 + (∑ y ∈ N₁, (G.degree y - 1)) + w = 36
    omega
  let N₂ : Finset (Fin 65) := (Sv G v₀).erase v₀
  have hv0_mem_Sv : v₀ ∈ Sv G v₀ := mem_Sv_iff G |>.mpr (Or.inl rfl)
  have hN2_card_w : N₂.card + w = 35 := by
    have h1 : N₂.card = (Sv G v₀).card - 1 := Finset.card_erase_of_mem hv0_mem_Sv
    omega
  have hN1_N2_disj : Disjoint N₁ N₂ := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hSv : u ∈ Sv G v₀ := mem_of_mem_erase hu2
    exact Sv_indep G hg v₀ v₀ hv0_mem_Sv u hSv ((G.mem_neighborFinset v₀ u).mp hu1)
  have hN2_sub : N₂ ⊆ (Finset.univ.erase v₀) \ N₁ := by
    intro u hu
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hu).1, mem_univ u⟩, ?_⟩
    exact Finset.disjoint_right.mp hN1_N2_disj hu
  have hN2_def_le : ∑ u ∈ N₂, (6 - G.degree u) ≤ 5 - w := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun u => 6 - G.degree u) hN2_sub
    have h2 : ∑ u ∈ (Finset.univ.erase v₀) \ N₁, (6 - G.degree u) + w =
        ∑ u ∈ Finset.univ.erase v₀, (6 - G.degree u) :=
      Finset.sum_sdiff hN1_sub
    omega
  have hSv_deg : ∑ u ∈ Sv G v₀, G.degree u ≤ 189 :=
    (Sv_deg_sum_le G hg hnb v₀).trans h64
  have hSv_deg_split : 7 + ∑ u ∈ N₂, G.degree u = ∑ u ∈ Sv G v₀, G.degree u := by
    have h1 := Finset.add_sum_erase (Sv G v₀) (fun u => G.degree u) hv0_mem_Sv
    change G.degree v₀ + ∑ u ∈ N₂, G.degree u = ∑ u ∈ Sv G v₀, G.degree u at h1
    omega
  have hN2_deg_plus_def : (∑ u ∈ N₂, G.degree u) + (∑ u ∈ N₂, (6 - G.degree u)) = 6 * N₂.card := by
    rw [← Finset.sum_add_distrib]
    have h6 : ∑ u ∈ N₂, (G.degree u + (6 - G.degree u)) = ∑ _u ∈ N₂, (6 : ℕ) :=
      Finset.sum_congr rfl fun u hu => by have := hrest_le u (mem_erase.mp hu).1; omega
    rw [h6, Finset.sum_const, smul_eq_mul, mul_comm]
  have hw_eq : w = 5 := by omega
  have hN2_card : N₂.card = 30 := by omega
  have hdeg6_outside : ∀ u : Fin 65, u ≠ v₀ → u ∉ N₁ → G.degree u = 6 := by
    intro u hu0 hu1
    have h0 : ∑ x ∈ (Finset.univ.erase v₀) \ N₁, (6 - G.degree x) = 0 := by
      have h2 : ∑ x ∈ (Finset.univ.erase v₀) \ N₁, (6 - G.degree x) + w =
          ∑ x ∈ Finset.univ.erase v₀, (6 - G.degree x) :=
        Finset.sum_sdiff hN1_sub
      omega
    have hx : 6 - G.degree u = 0 :=
      (Finset.sum_eq_zero_iff.mp h0) u (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu0, mem_univ u⟩, hu1⟩)
    have hle := hrest_le u hu0
    omega
  -- Step 4: Partition V = {v₀} ⊔ N₁ ⊔ N₂ ⊔ R, with |R| = 27.
  let R : Finset (Fin 65) := (insert v₀ (N₁ ∪ N₂))ᶜ
  have hv0_not_union : v₀ ∉ N₁ ∪ N₂ := by
    simp only [mem_union, not_or]
    exact ⟨hv0_not_N1, fun h => (mem_erase.mp h).1 rfl⟩
  have hR_card : R.card = 27 := by
    have h1 := Finset.card_add_card_compl (insert v₀ (N₁ ∪ N₂))
    rw [Finset.card_insert_of_notMem hv0_not_union,
      Finset.card_union_of_disjoint hN1_N2_disj, hN1_card, hN2_card] at h1
    simp only [Fintype.card_fin] at h1
    change 38 + R.card = 65 at h1
    omega
  have hRN1 : Disjoint R N₁ := by
    rw [Finset.disjoint_left]
    intro r hr hr1
    exact (mem_compl.mp hr) (mem_insert_of_mem (mem_union_left N₂ hr1))
  have hRN2 : Disjoint R N₂ := by
    rw [Finset.disjoint_left]
    intro r hr hr2
    exact (mem_compl.mp hr) (mem_insert_of_mem (mem_union_right N₁ hr2))
  have hR_disj_Sv : Disjoint R (Sv G v₀) := by
    rw [Finset.disjoint_left]
    intro r hr hSv
    by_cases hrv : r = v₀
    · rw [hrv] at hr; exact (mem_compl.mp hr) (mem_insert_self v₀ _)
    · exact Finset.disjoint_left.mp hRN2 hr (mem_erase.mpr ⟨hrv, hSv⟩)
  have hR_deg6 : ∀ r ∈ R, G.degree r = 6 := by
    intro r hr
    have hnot : r ∉ insert v₀ (N₁ ∪ N₂) := mem_compl.mp hr
    simp only [mem_insert, mem_union, not_or] at hnot
    exact hdeg6_outside r hnot.1 hnot.2.1
  have hN2_deg6 : ∀ u ∈ N₂, G.degree u = 6 := fun u hu =>
    hdeg6_outside u (mem_erase.mp hu).1 (Finset.disjoint_right.mp hN1_N2_disj hu)
  have hN2_unique_N1 : ∀ u ∈ N₂, ∃! y ∈ N₁, G.Adj u y := by
    intro u hu
    have huSv := (mem_Sv_iff G).mp (mem_of_mem_erase hu)
    have hne : u ≠ v₀ := (mem_erase.mp hu).1
    rcases huSv with rfl | ⟨_, y, hv0y, hyu⟩
    · exact (hne rfl).elim
    refine ⟨y, ⟨(G.mem_neighborFinset v₀ y).mpr hv0y, hyu.symm⟩, ?_⟩
    rintro y' ⟨hy'1, hy'2⟩
    by_contra hne_y
    exact no_c4 hg hv0y hyu hy'2 ((G.mem_neighborFinset v₀ y').mp hy'1).symm hne.symm (Ne.symm hne_y)
  have hN2_R_deg : ∀ u ∈ N₂, (R.filter (G.Adj u ·)).card = 5 := by
    intro u hu
    obtain ⟨y₀, ⟨hy0_N1, huy0⟩, hy0_uniq⟩ := hN2_unique_N1 u hu
    have hfilt : G.neighborFinset u = insert y₀ (R.filter (G.Adj u ·)) := by
      ext z
      simp only [G.mem_neighborFinset, mem_insert, mem_filter]
      constructor
      · intro huz
        by_cases hz : z ∈ N₁
        · exact Or.inl (hy0_uniq z ⟨hz, huz⟩)
        · right
          refine ⟨mem_compl.mpr ?_, huz⟩
          simp only [mem_insert, mem_union, not_or]
          refine ⟨fun h => ?_, hz, fun hz2 => ?_⟩
          · rw [h] at huz
            exact Sv_indep G hg v₀ v₀ hv0_mem_Sv u (mem_of_mem_erase hu) huz.symm
          · exact Sv_indep G hg v₀ u (mem_of_mem_erase hu) z (mem_of_mem_erase hz2) huz
      · rintro (rfl | ⟨_, huz⟩)
        · exact huy0
        · exact huz
    have hy0_not_R : y₀ ∉ R.filter (G.Adj u ·) := fun hm =>
      Finset.disjoint_left.mp hRN1 (mem_filter.mp hm).1 hy0_N1
    have hcard : G.degree u = 1 + (R.filter (G.Adj u ·)).card := by
      rw [← G.card_neighborFinset_eq_degree, hfilt, Finset.card_insert_of_notMem hy0_not_R]
      omega
    have h6 := hN2_deg6 u hu
    omega
  have hR_split_deg : ∀ r ∈ R, (N₂.filter (G.Adj r ·)).card + (R.filter (G.Adj r ·)).card = 6 := by
    intro r hr
    have hr_not : r ∉ insert v₀ (N₁ ∪ N₂) := mem_compl.mp hr
    simp only [mem_insert, mem_union, not_or] at hr_not
    have hfilt : G.neighborFinset r = (N₂.filter (G.Adj r ·)) ∪ (R.filter (G.Adj r ·)) := by
      ext z
      simp only [G.mem_neighborFinset, mem_union, mem_filter]
      constructor
      · intro hrz
        by_cases hz2 : z ∈ N₂
        · exact Or.inl ⟨hz2, hrz⟩
        · right
          refine ⟨mem_compl.mpr ?_, hrz⟩
          simp only [mem_insert, mem_union, not_or]
          refine ⟨fun h => ?_, fun hz1 => ?_, hz2⟩
          · rw [h] at hrz
            exact hr_not.2.1 ((G.mem_neighborFinset v₀ r).mpr hrz.symm)
          · have hrSv : r ∈ Sv G v₀ :=
              (mem_Sv_iff G).mpr (Or.inr ⟨hr_not.1, z, (G.mem_neighborFinset v₀ z).mp hz1, hrz.symm⟩)
            exact hr_not.2.2 (mem_erase.mpr ⟨hr_not.1, hrSv⟩)
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    have hdisj : Disjoint (N₂.filter (G.Adj r ·)) (R.filter (G.Adj r ·)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact Finset.disjoint_left.mp hRN2 (mem_filter.mp hz2).1 (mem_filter.mp hz1).1
    have hcard : G.degree r = (N₂.filter (G.Adj r ·)).card + (R.filter (G.Adj r ·)).card := by
      rw [← G.card_neighborFinset_eq_degree, hfilt, Finset.card_union_of_disjoint hdisj]
    rw [← hcard]
    exact hR_deg6 r hr
  -- Step 5: Compute ∑_{r ∈ R} d_R(r) = 12 (so e(R) = 6).
  have hRN2_sum : ∑ r ∈ R, (N₂.filter (G.Adj r ·)).card = 150 := by
    have hcomm : ∑ r ∈ R, (N₂.filter (G.Adj r ·)).card = ∑ u ∈ N₂, (R.filter (G.Adj u ·)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => ?_
      by_cases h : G.Adj r u
      · simp [h, h.symm]
      · have h' : ¬ G.Adj u r := fun hu => h hu.symm
        simp [h, h']
    rw [hcomm, Finset.sum_congr rfl hN2_R_deg, Finset.sum_const, hN2_card]
    simp only [smul_eq_mul]
  have hdR_sum : ∑ r ∈ R, (R.filter (G.Adj r ·)).card = 12 := by
    have htot : ∑ r ∈ R, ((N₂.filter (G.Adj r ·)).card + (R.filter (G.Adj r ·)).card) =
        ∑ _r ∈ R, (6 : ℕ) :=
      Finset.sum_congr rfl hR_split_deg
    rw [Finset.sum_add_distrib, hRN2_sum, Finset.sum_const, hR_card] at htot
    simp only [smul_eq_mul] at htot
    omega
  -- Step 6: Type-disjointness on R.
  let π (u : Fin 65) : Fin 65 :=
    if hu : u ∈ N₂ then (hN2_unique_N1 u hu).choose else v₀
  have hπ_spec : ∀ u ∈ N₂, π u ∈ N₁ ∧ G.Adj u (π u) := fun u hu => by
    simp only [π, hu, ↓reduceDIte]
    exact (hN2_unique_N1 u hu).choose_spec.1
  have hedge_sum_ge5 : ∀ r₁ ∈ R, ∀ r₂ ∈ R, G.Adj r₁ r₂ →
      5 ≤ (R.filter (G.Adj r₁ ·)).card + (R.filter (G.Adj r₂ ·)).card :=
    fun _ hr1 _ hr2 hr12 =>
      H1_edge_sum_ge5 G hg N₁ N₂ R π hN1_card hRN1 hRN2 hπ_spec hR_split_deg hr1 hr2 hr12
  -- Step 7: Case split on Δ_R ∈ {≥ 5, 4, ≤ 3}.
  by_cases hge5 : ∃ x ∈ R, 5 ≤ (R.filter (G.Adj x ·)).card
  · obtain ⟨x, hxR, hdx5⟩ := hge5
    exact H1_R_case_ge5 G hg hnb h64 v₀ N₁ N₂ R rfl hN1_card rfl hN2_card
      hN2_deg6 hR_disj_Sv hRN1 hR_split_deg hxR hdx5
  · push Not at hge5
    by_cases h4 : ∃ x ∈ R, (R.filter (G.Adj x ·)).card = 4
    · obtain ⟨x, hxR, hdx4⟩ := h4
      exact H1_R_case_eq4 G hg R hdR_sum hedge_sum_ge5 hxR hdx4
    · push Not at h4
      have hle3 : ∀ r ∈ R, (R.filter (G.Adj r ·)).card ≤ 3 := fun r hr => by
        have hlt5 := hge5 r hr; have hne4 := h4 r hr; omega
      exact H1_R_case_le3 G hg R hdR_sum hedge_sum_ge5 hle3

-- Module C2 body: `no_order65_H_eq_zero` (lives inside `namespace OMA.MO99770Core`)

/-- Subgraph obtained by deleting all edges incident to vertices in `U`. -/
private def restrictOff {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ∉ U ∧ y ∉ U ∧ G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => G.ne_of_adj h.2.2 rfl⟩

private lemma restrictOff_le {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    restrictOff G U ≤ G := fun _ _ h => h.2.2

/-- Modular helper: `i + ((j - i).val : ZMod L) = j`. -/
private lemma zmod_add_val_sub {L : ℕ} [NeZero L] (i j : ZMod L) :
    i + ((j - i).val : ZMod L) = j := by
  rw [ZMod.natCast_zmod_val, add_sub_cancel]

/-- Modular helper: `j + ((L - (j - i).val : ℕ) : ZMod L) = i`. -/
private lemma zmod_add_val_sub_compl {L : ℕ} [NeZero L] (i j : ZMod L) :
    j + ((L - (j - i).val : ℕ) : ZMod L) = i := by
  have hlt : (j - i).val < L := ZMod.val_lt (j - i)
  have hsum : ((L - (j - i).val : ℕ) : ZMod L) + ((j - i).val : ZMod L) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hlt.le, ZMod.natCast_self]
  rw [ZMod.natCast_zmod_val] at hsum
  have h3 : ((L - (j - i).val : ℕ) : ZMod L) = -(j - i) := eq_neg_of_add_eq_zero_left hsum
  rw [h3, neg_sub, add_sub_cancel]

/-- Modular helper: for distinct `i ≠ j` in `ZMod L`, `(j - i).val + (i - j).val = L`. -/
private lemma zmod_sub_val_add_symm {L : ℕ} [NeZero L] {i j : ZMod L} (hne : i ≠ j) :
    (j - i).val + (i - j).val = L := by
  have h1 : (j - i).val < L := ZMod.val_lt (j - i)
  have h2 : (i - j).val < L := ZMod.val_lt (i - j)
  have hpos : 0 < (j - i).val := by
    by_contra h0
    have hz : (j - i).val = 0 := by omega
    exact hne (sub_eq_zero.mp ((ZMod.val_eq_zero (j - i)).mp hz)).symm
  have hsum0 : (j - i) + (i - j) = 0 := by ring
  have hmod : ((j - i).val + (i - j).val) % L = 0 := by
    have hv := congrArg ZMod.val hsum0
    rw [ZMod.val_add, ZMod.val_zero] at hv
    exact hv
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  rcases k with _ | _ | k
  · omega
  · omega
  · have : 2 * L ≤ L * (k + 1 + 1) := by nlinarith
    omega

/-- Modular helper: `((i + (d : ZMod L)) - i).val = d` when `d < L`. -/
private lemma zmod_sub_add_natCast {L : ℕ} [NeZero L] (i : ZMod L) {d : ℕ} (hd : d < L) :
    ((i + (d : ZMod L)) - i).val = d := by
  have h : (i + (d : ZMod L)) - i = (d : ZMod L) := by ring
  rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt hd]

/-- Split a walk at step `i ≤ w.length`, tracking vertex positions on the suffix. -/
private lemma walk_split_at {V : Type*} {H : SimpleGraph V} {a b : V} :
    ∀ (w : H.Walk a b) (i : ℕ), i ≤ w.length →
      ∃ (p : H.Walk a (w.getVert i)) (q : H.Walk (w.getVert i) b),
        p.length = i ∧ q.length = w.length - i ∧
        ∀ j, j ≤ w.length - i → q.getVert j = w.getVert (i + j)
  | Walk.nil, 0, _ => ⟨Walk.nil, Walk.nil, rfl, rfl, fun j hj => by
      simp only [Walk.length_nil] at hj
      have : j = 0 := by omega
      subst this; rfl⟩
  | Walk.nil, i + 1, hi => by simp at hi
  | Walk.cons h w', 0, _ => ⟨Walk.nil, Walk.cons h w', rfl, rfl, fun j _ =>
      congrArg (Walk.cons h w').getVert (Nat.zero_add j).symm⟩
  | Walk.cons h w', i + 1, hi => by
    simp only [Walk.length_cons] at hi
    obtain ⟨p, q, hp, hq, hget⟩ := walk_split_at w' i (by omega)
    refine ⟨Walk.cons h p, q, by simp [hp], by simp [hq], fun j hj => ?_⟩
    simp only [Walk.length_cons] at hj
    exact (hget j (by omega)).trans (by rw [show i + 1 + j = (i + j) + 1 by omega]; rfl)

/-- Consecutive vertices of a walk are adjacent. -/
private lemma walk_adj_getVert_succ {V : Type*} {H : SimpleGraph V} {a b : V} :
    ∀ (w : H.Walk a b) (i : ℕ), i < w.length → H.Adj (w.getVert i) (w.getVert (i + 1))
  | Walk.nil, _, hi => by simp at hi
  | Walk.cons h _, 0, _ => by simpa using h
  | Walk.cons _ w', i + 1, hi => by
    simp only [Walk.length_cons] at hi
    exact walk_adj_getVert_succ w' i (by omega)

/-- Build a walk of length `d` along a cycle `f : ZMod L → V`. -/
private lemma cycle_arc {V : Type*} {H : SimpleGraph V} {L : ℕ} [NeZero L]
    (f : ZMod L → V) (hf : ∀ i : ZMod L, H.Adj (f i) (f (i + 1))) (i : ZMod L) :
    ∀ d : ℕ, ∃ p : H.Walk (f i) (f (i + (d : ZMod L))), p.length = d
  | 0 => ⟨Walk.nil.copy rfl (by simp), by simp⟩
  | d + 1 => by
    obtain ⟨p, hp⟩ := cycle_arc f hf i d
    have hstep : H.Adj (f (i + (d : ZMod L))) (f (i + ((d + 1 : ℕ) : ZMod L))) := by
      have heq : i + ((d + 1 : ℕ) : ZMod L) = (i + (d : ZMod L)) + 1 := by
        push_cast; ring
      rw [heq]
      exact hf (i + (d : ZMod L))
    exact ⟨p.append (Walk.cons hstep Walk.nil), by simp [hp]⟩

/-- Any non-2-colorable graph on `Fin n` contains an odd closed walk of minimal odd length. -/
private lemma exists_min_odd_closed_walk {n : ℕ} (H : SimpleGraph (Fin n)) (hnb : ¬ H.Colorable 2) :
    ∃ (L : ℕ) (v : Fin n) (w : H.Walk v v),
      Odd L ∧ w.length = L ∧ ∀ (u : Fin n) (w' : H.Walk u u), Odd w'.length → L ≤ w'.length := by
  classical
  have hex : ∃ (k : ℕ), ∃ (u : Fin n) (w : H.Walk u u), Odd w.length ∧ w.length = k := by
    by_contra hno
    push Not at hno
    apply hnb
    have hrep : ∀ c : H.ConnectedComponent, ∃ r : Fin n, H.connectedComponentMk r = c :=
      fun c => SimpleGraph.ConnectedComponent.ind (fun a => ⟨a, rfl⟩) c
    let rep (c : H.ConnectedComponent) : Fin n := (hrep c).choose
    let col : Fin n → Fin 2 := fun x =>
      ⟨(H.dist (rep (H.connectedComponentMk x)) x) % 2, Nat.mod_lt _ (by omega)⟩
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro x y hxy hcol
    have hcomp : H.connectedComponentMk x = H.connectedComponentMk y :=
      SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable
    let r : Fin n := rep (H.connectedComponentMk x)
    have hrx : H.Reachable r x :=
      SimpleGraph.ConnectedComponent.exact (hrep (H.connectedComponentMk x)).choose_spec
    have hry : H.Reachable r y := hrx.trans hxy.reachable
    obtain ⟨p, hp⟩ := hrx.exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := hry.exists_walk_length_eq_dist
    have hmod : H.dist r x % 2 = H.dist r y % 2 := by
      have hval := congrArg Fin.val hcol
      simpa [col, r, hcomp] using hval
    let cw : H.Walk r r := p.append (Walk.cons hxy q.reverse)
    have hodd : Odd cw.length := by
      have hlen : cw.length = p.length + 1 + q.length := by simp [cw]; omega
      rw [hlen, hp, hq]
      exact Nat.odd_iff.mpr (by omega)
    exact hno cw.length r cw hodd rfl
  let S : Set ℕ := {k : ℕ | ∃ (u : Fin n) (w : H.Walk u u), Odd w.length ∧ w.length = k}
  obtain ⟨v, w, hodd, hlen⟩ := Nat.sInf_mem hex
  refine ⟨sInf S, v, w, hlen ▸ hodd, hlen, ?_⟩
  intro u w' hodd'
  exact Nat.sInf_le ⟨u, w', hodd', rfl⟩

/-- Extract an injective odd cycle `f : ZMod L → Fin n` with `7 ≤ L` and the arc-shortcut property
from a minimal odd closed walk in `H ≤ G` where `HasGirthAtLeastSix G`. -/
private lemma odd_cycle_of_min_odd_walk {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hHG : H ≤ G) (hg : HasGirthAtLeastSix G)
    {L : ℕ} {v : Fin n} {w : H.Walk v v}
    (hodd : Odd L) (hlen : w.length = L)
    (hmin : ∀ (u : Fin n) (w' : H.Walk u u), Odd w'.length → L ≤ w'.length) :
    ∃ (hL7 : 7 ≤ L),
      have : NeZero L := ⟨by omega⟩
      ∃ (f : ZMod L → Fin n),
        Function.Injective f ∧
        (∀ i : ZMod L, H.Adj (f i) (f (i + 1))) ∧
        (∀ (i j : ZMod L) (q : H.Walk (f i) (f j)),
          (Odd ((j - i).val + q.length) → L ≤ (j - i).val + q.length) ∧
          (Odd ((L - (j - i).val) + q.length) → L ≤ (L - (j - i).val) + q.length)) := by
  have hLpos : 0 < L := by obtain ⟨k, rfl⟩ := hodd; omega
  have : NeZero L := ⟨by omega⟩
  let f : ZMod L → Fin n := fun i => w.getVert i.val
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · have hne_val : i.val ≠ j.val := fun hv => hne (ZMod.val_injective L hv)
      exact this hij.symm (Ne.symm hne) (by omega)
    have hjL : j.val < L := ZMod.val_lt j
    obtain ⟨p₁, r₁, hp1, hr1, hget⟩ := walk_split_at w i.val (by omega)
    obtain ⟨p₂, p₃, hp2, hp3, _⟩ := walk_split_at r₁ (j.val - i.val) (by omega)
    have hgr : r₁.getVert (j.val - i.val) = w.getVert i.val := by
      have h1 := hget (j.val - i.val) (by omega)
      have h2 : i.val + (j.val - i.val) = j.val := by omega
      rw [h1, h2]
      exact hij.symm
    let w₁ : H.Walk (w.getVert i.val) (w.getVert i.val) := p₂.copy rfl hgr
    let w₂ : H.Walk v v := p₁.append (p₃.copy hgr rfl)
    have hw1_len : w₁.length = j.val - i.val := by simp [w₁, hp2]
    have hw2_len : w₂.length = i.val + (L - j.val) := by
      simp [w₂, hp1, hp3, hr1, hlen]; omega
    obtain ⟨k, hk⟩ := hodd
    by_cases hpar : Odd (j.val - i.val)
    · have hle := hmin (w.getVert i.val) w₁ (hw1_len ▸ hpar)
      omega
    · have hpar2 : Odd w₂.length := by
        rw [hw2_len, Nat.odd_iff]
        rw [Nat.odd_iff] at hpar
        omega
      have hle := hmin v w₂ hpar2
      omega
  have hf_adj : ∀ i : ZMod L, H.Adj (f i) (f (i + 1)) := by
    intro i
    have hiL : i.val < L := ZMod.val_lt i
    have hstep := walk_adj_getVert_succ w i.val (by omega)
    by_cases hL1 : L = 1
    · have h0 : i.val = 0 := by omega
      have h1 : (i + 1).val = 0 := by have := ZMod.val_lt (i + 1); omega
      change H.Adj (w.getVert i.val) (w.getVert (i + 1).val)
      rw [h1, Walk.getVert_zero]
      have hend : w.getVert (i.val + 1) = v := by
        rw [h0, zero_add, ← hL1, ← hlen, Walk.getVert_length]
      rwa [hend] at hstep
    · have hone : (1 : ZMod L).val = 1 := by
        rw [← Nat.cast_one (R := ZMod L), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      by_cases hlast : i.val + 1 < L
      · have hval : (i + 1).val = i.val + 1 := by
          rw [ZMod.val_add, hone, Nat.mod_eq_of_lt hlast]
        change H.Adj (w.getVert i.val) (w.getVert (i + 1).val)
        rw [hval]
        exact hstep
      · have heqL : i.val + 1 = L := by omega
        have hval : (i + 1).val = 0 := by
          rw [ZMod.val_add, hone, heqL, Nat.mod_self]
        change H.Adj (w.getVert i.val) (w.getVert (i + 1).val)
        rw [hval, Walk.getVert_zero]
        have hend : w.getVert (i.val + 1) = v := by rw [heqL, ← hlen, Walk.getVert_length]
        rwa [hend] at hstep
  have hL7 : 7 ≤ L := by
    by_contra hlt7
    obtain ⟨k, hk⟩ := hodd
    have hcases : L = 1 ∨ L = 3 ∨ L = 5 := by omega
    rcases hcases with rfl | rfl | rfl
    · have h01 := hf_adj 0
      rw [Subsingleton.elim ((0 : ZMod 1) + 1) 0] at h01
      exact H.loopless.irrefl (f 0) h01
    · have h01 : H.Adj (f 0) (f 1) := by simpa using hf_adj 0
      have h12 : H.Adj (f 1) (f 2) := by
        rw [show (2 : ZMod 3) = 1 + 1 by decide]; exact hf_adj 1
      have h20 : H.Adj (f 2) (f 0) := by
        have h3 : (2 : ZMod 3) + 1 = 0 := by decide
        rw [← h3]; exact hf_adj 2
      exact no_triangle hg (hHG h01) (hHG h12) (hHG h20)
    · have h01 : H.Adj (f 0) (f 1) := by simpa using hf_adj 0
      have h12 : H.Adj (f 1) (f 2) := by
        rw [show (2 : ZMod 5) = 1 + 1 by decide]; exact hf_adj 1
      have h23 : H.Adj (f 2) (f 3) := by
        rw [show (3 : ZMod 5) = 2 + 1 by decide]; exact hf_adj 2
      have h34 : H.Adj (f 3) (f 4) := by
        rw [show (4 : ZMod 5) = 3 + 1 by decide]; exact hf_adj 3
      have h40 : H.Adj (f 4) (f 0) := by
        have h5 : (4 : ZMod 5) + 1 = 0 := by decide
        rw [← h5]; exact hf_adj 4
      have h02 : f 0 ≠ f 2 := fun h => by have := hf_inj h; revert this; decide
      have h03 : f 0 ≠ f 3 := fun h => by have := hf_inj h; revert this; decide
      have h13 : f 1 ≠ f 3 := fun h => by have := hf_inj h; revert this; decide
      have h14 : f 1 ≠ f 4 := fun h => by have := hf_inj h; revert this; decide
      have h24 : f 2 ≠ f 4 := fun h => by have := hf_inj h; revert this; decide
      exact no_c5 hg (hHG h01) (hHG h12) (hHG h23) (hHG h34) (hHG h40) h02 h03 h13 h14 h24
  refine ⟨hL7, f, hf_inj, hf_adj, ?_⟩
  intro i j q
  constructor
  · intro hodd1
    obtain ⟨a₁, ha1⟩ := cycle_arc f hf_adj i (j - i).val
    have hend : f (i + ((j - i).val : ZMod L)) = f j := congrArg f (zmod_add_val_sub i j)
    let cw : H.Walk (f i) (f i) := (a₁.copy rfl hend).append q.reverse
    have hclen : cw.length = (j - i).val + q.length := by simp [cw, ha1]
    have hle := hmin (f i) cw (hclen ▸ hodd1)
    omega
  · intro hodd2
    obtain ⟨a₂, ha2⟩ := cycle_arc f hf_adj j (L - (j - i).val)
    have hend : f (j + ((L - (j - i).val : ℕ) : ZMod L)) = f i := congrArg f (zmod_add_val_sub_compl i j)
    let cw : H.Walk (f i) (f i) := q.append (a₂.copy rfl hend)
    have hclen : cw.length = (L - (j - i).val) + q.length := by simp [cw, ha2]; omega
    have hle := hmin (f i) cw (hclen ▸ hodd2)
    omega

/-- An independent subset of an odd cycle `ZMod L` has size `≤ (L - 1) / 2`. -/
private lemma indep_cycle_card {L : ℕ} [NeZero L] (hodd : Odd L)
    (A : Finset (ZMod L)) (hind : ∀ i ∈ A, i + 1 ∉ A) :
    2 * A.card ≤ L - 1 := by
  let B : Finset (ZMod L) := A.image (· + 1)
  have hB_card : B.card = A.card := Finset.card_image_of_injective A (fun _ _ h => add_right_cancel h)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨y, hyA, rfl⟩ := mem_image.mp hxB
    exact hind y hyA hxA
  have hle : A.card + B.card ≤ L := by
    calc A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (ZMod L)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = L := by rw [Finset.card_univ, ZMod.card L]
  obtain ⟨k, hk⟩ := hodd
  omega

/-- A `4`-spaced subset of `ZMod L` (`L ≥ 7`) has `4 * A.card ≤ L`. -/
private lemma spaced4_cycle_card {L : ℕ} [NeZero L] (hL7 : 7 ≤ L)
    (A : Finset (ZMod L)) (hsp : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 4 ≤ (j - i).val) :
    4 * A.card ≤ L := by
  let S0 : Finset (ZMod L) := A
  let S1 : Finset (ZMod L) := A.image (· + (1 : ZMod L))
  let S2 : Finset (ZMod L) := A.image (· + (2 : ZMod L))
  let S3 : Finset (ZMod L) := A.image (· + (3 : ZMod L))
  have hshift_disj : ∀ (a b : ℕ), a < b → b ≤ 3 →
      Disjoint (A.image (· + (a : ZMod L))) (A.image (· + (b : ZMod L))) := by
    intro a b hab hb
    rw [Finset.disjoint_left]
    intro x hxa hxb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hxa
    obtain ⟨j, hj, heq⟩ := mem_image.mp hxb
    have hdiff : i - j = ((b - a : ℕ) : ZMod L) := by
      have hba : (a : ZMod L) + ((b - a : ℕ) : ZMod L) = (b : ZMod L) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
      have h1 : j + (b : ZMod L) = i + (a : ZMod L) := heq
      rw [← hba] at h1
      calc i - j = (i + (a : ZMod L)) - (j + (a : ZMod L)) := by ring
        _ = (j + ((a : ZMod L) + ((b - a : ℕ) : ZMod L))) - (j + (a : ZMod L)) := by rw [← h1]
        _ = ((b - a : ℕ) : ZMod L) := by ring
    have hval : (i - j).val = b - a := by
      rw [hdiff, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hne : j ≠ i := fun h => by subst h; simp at hval; omega
    have hge4 := hsp j hj i hi hne
    omega
  have h01 := hshift_disj 0 1 (by omega) (by omega)
  have h02 := hshift_disj 0 2 (by omega) (by omega)
  have h03 := hshift_disj 0 3 (by omega) (by omega)
  have h12 := hshift_disj 1 2 (by omega) (by omega)
  have h13 := hshift_disj 1 3 (by omega) (by omega)
  have h23 := hshift_disj 2 3 (by omega) (by omega)
  have hS0 : S0 = A.image (· + ((0 : ℕ) : ZMod L)) := by ext x; simp [S0]
  have hS1 : S1 = A.image (· + ((1 : ℕ) : ZMod L)) := by ext x; simp [S1]
  have hS2 : S2 = A.image (· + ((2 : ℕ) : ZMod L)) := by ext x; simp [S2]
  have hS3 : S3 = A.image (· + ((3 : ℕ) : ZMod L)) := by ext x; simp [S3]
  have hc1 : S1.card = A.card := Finset.card_image_of_injective A (fun _ _ h => add_right_cancel h)
  have hc2 : S2.card = A.card := Finset.card_image_of_injective A (fun _ _ h => add_right_cancel h)
  have hc3 : S3.card = A.card := Finset.card_image_of_injective A (fun _ _ h => add_right_cancel h)
  have hUcard : (S0 ∪ S1 ∪ S2 ∪ S3).card = 4 * A.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · rw [hc1, hc2, hc3]; change A.card + A.card + A.card + A.card = 4 * A.card; omega
    · rw [hS0, hS1]; exact h01
    · rw [Finset.disjoint_union_left, hS0, hS1, hS2]; exact ⟨h02, h12⟩
    · rw [Finset.disjoint_union_left, Finset.disjoint_union_left, hS0, hS1, hS2, hS3]
      exact ⟨⟨h03, h13⟩, h23⟩
  have hle : (S0 ∪ S1 ∪ S2 ∪ S3).card ≤ L :=
    (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by rw [Finset.card_univ, ZMod.card L])
  omega

/-- Any subset of `ZMod L` (`L ≥ 11`) whose pairwise differences lie in `{±2, ±4}` has size `≤ 3`. -/
private lemma zmod_clique24_card_le3 {L : ℕ} [NeZero L] (hL11 : 11 ≤ L)
    (Ay : Finset (ZMod L))
    (hpair : ∀ i ∈ Ay, ∀ j ∈ Ay, i ≠ j →
      (j - i).val = 2 ∨ (j - i).val = 4 ∨ (i - j).val = 2 ∨ (i - j).val = 4) :
    Ay.card ≤ 3 := by
  classical
  by_cases hempty : Ay = ∅
  · simp [hempty]
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    let P1 : Finset (ZMod L) := {i₀ + (4 : ZMod L), i₀ - (2 : ZMod L)}
    let P2 : Finset (ZMod L) := {i₀ - (4 : ZMod L), i₀ + (2 : ZMod L)}
    have hsub : Ay.erase i₀ ⊆ P1 ∪ P2 := by
      intro j hj
      obtain ⟨hne, hjA⟩ := mem_erase.mp hj
      rcases hpair i₀ hi₀ j hjA hne.symm with h2 | h4 | h2' | h4'
      · have heq : j = i₀ + (2 : ZMod L) := by
          have := zmod_add_val_sub i₀ j; rw [h2] at this; simpa using this.symm
        simp [P2, heq]
      · have heq : j = i₀ + (4 : ZMod L) := by
          have := zmod_add_val_sub i₀ j; rw [h4] at this; simpa using this.symm
        simp [P1, heq]
      · have heq : j = i₀ - (2 : ZMod L) := by
          have := zmod_add_val_sub j i₀; rw [h2'] at this
          have h1 : i₀ = j + (2 : ZMod L) := by simpa using this.symm
          rw [h1]; ring
        simp [P1, heq]
      · have heq : j = i₀ - (4 : ZMod L) := by
          have := zmod_add_val_sub j i₀; rw [h4'] at this
          have h1 : i₀ = j + (4 : ZMod L) := by simpa using this.symm
          rw [h1]; ring
        simp [P2, heq]
    have h6_bad : ∀ a b : ZMod L, a ∈ Ay → b ∈ Ay → b - a = (6 : ZMod L) → False := by
      intro a b ha hb hba
      have hval : (b - a).val = 6 := by
        rw [hba, show (6 : ZMod L) = ((6 : ℕ) : ZMod L) by rfl, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega)]
      have hne : a ≠ b := fun h => by subst h; simp at hval
      have hsym := zmod_sub_val_add_symm hne
      rcases hpair a ha b hb hne with h | h | h | h <;> omega
    have hP1_le1 : ((Ay.erase i₀) ∩ P1).card ≤ 1 := by
      by_contra hgt1
      have h1 : i₀ + (4 : ZMod L) ∈ Ay ∧ i₀ - (2 : ZMod L) ∈ Ay := by
        have hsub1 : (Ay.erase i₀) ∩ P1 ⊆ P1 := Finset.inter_subset_right
        have hP1c : P1.card ≤ 2 := Finset.card_le_two
        have heq : (Ay.erase i₀) ∩ P1 = P1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
        have hm1 : i₀ + (4 : ZMod L) ∈ (Ay.erase i₀) ∩ P1 := by rw [heq]; simp [P1]
        have hm2 : i₀ - (2 : ZMod L) ∈ (Ay.erase i₀) ∩ P1 := by rw [heq]; simp [P1]
        exact ⟨mem_of_mem_erase (mem_inter.mp hm1).1, mem_of_mem_erase (mem_inter.mp hm2).1⟩
      exact h6_bad (i₀ - (2 : ZMod L)) (i₀ + (4 : ZMod L)) h1.2 h1.1 (by ring)
    have hP2_le1 : ((Ay.erase i₀) ∩ P2).card ≤ 1 := by
      by_contra hgt1
      have h1 : i₀ - (4 : ZMod L) ∈ Ay ∧ i₀ + (2 : ZMod L) ∈ Ay := by
        have hsub2 : (Ay.erase i₀) ∩ P2 ⊆ P2 := Finset.inter_subset_right
        have hP2c : P2.card ≤ 2 := Finset.card_le_two
        have heq : (Ay.erase i₀) ∩ P2 = P2 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
        have hm1 : i₀ - (4 : ZMod L) ∈ (Ay.erase i₀) ∩ P2 := by rw [heq]; simp [P2]
        have hm2 : i₀ + (2 : ZMod L) ∈ (Ay.erase i₀) ∩ P2 := by rw [heq]; simp [P2]
        exact ⟨mem_of_mem_erase (mem_inter.mp hm1).1, mem_of_mem_erase (mem_inter.mp hm2).1⟩
      exact h6_bad (i₀ - (4 : ZMod L)) (i₀ + (2 : ZMod L)) h1.1 h1.2 (by ring)
    have her_le2 : (Ay.erase i₀).card ≤ 2 := by
      have hcov : Ay.erase i₀ ⊆ ((Ay.erase i₀) ∩ P1) ∪ ((Ay.erase i₀) ∩ P2) := by
        intro j hj
        rcases mem_union.mp (hsub hj) with h | h
        · exact mem_union_left _ (mem_inter.mpr ⟨hj, h⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hj, h⟩)
      exact ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _)).trans (by omega)
    have hcer := Finset.card_erase_of_mem hi₀
    omega

/-- Any vertex `z` outside a girth-≥ 6 cycle `f : ZMod L → Fin 65` (`L ≥ 7`) has neighbors on `f`
spaced at cyclic distance `≥ 4`, hence at most `L / 4` neighbors on `f`. -/
private lemma off_cycle_nbrs_spaced4 (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) {L : ℕ} [NeZero L] (hL7 : 7 ≤ L)
    (f : ZMod L → Fin 65) (hf_inj : Function.Injective f)
    (hf_adj : ∀ i : ZMod L, G.Adj (f i) (f (i + 1)))
    {z : Fin 65} (hz : ∀ i : ZMod L, f i ≠ z) :
    4 * (Finset.univ.filter fun i : ZMod L => G.Adj z (f i)).card ≤ L := by
  refine spaced4_cycle_card hL7 _ ?_
  intro i hi j hj hne
  have hzi := (mem_filter.mp hi).2
  have hzj := (mem_filter.mp hj).2
  by_contra hlt4
  have hpos : 0 < (j - i).val := by
    by_contra h0
    exact hne (sub_eq_zero.mp ((ZMod.val_eq_zero (j - i)).mp (by omega))).symm
  have hcases : (j - i).val = 1 ∨ (j - i).val = 2 ∨ (j - i).val = 3 := by omega
  rcases hcases with hd | hd | hd
  · have hj_eq : j = i + 1 := by
      have := zmod_add_val_sub i j; rw [hd] at this; simpa using this.symm
    subst hj_eq
    exact no_triangle hg hzi (hf_adj i) hzj.symm
  · have hj_eq : j = i + (2 : ZMod L) := by
      have := zmod_add_val_sub i j; rw [hd] at this; simpa using this.symm
    subst hj_eq
    have hstep2 : G.Adj (f (i + 1)) (f (i + (2 : ZMod L))) := by
      have : i + (2 : ZMod L) = (i + 1) + 1 := by ring
      rw [this]; exact hf_adj (i + 1)
    have hne1 : z ≠ f (i + 1) := (hz (i + 1)).symm
    have hne2 : f i ≠ f (i + (2 : ZMod L)) := fun h => by
      have h0 := congrArg ZMod.val (sub_eq_zero.mpr (hf_inj h).symm)
      have h2 := zmod_sub_add_natCast i (d := 2) (by omega)
      simp only [ZMod.val_zero] at h0
      exact absurd (h2.symm.trans h0) (by omega)
    exact no_c4 hg hzi (hf_adj i) hstep2 hzj.symm hne1 hne2
  · have hj_eq : j = i + (3 : ZMod L) := by
      have := zmod_add_val_sub i j; rw [hd] at this; simpa using this.symm
    subst hj_eq
    have hstep2 : G.Adj (f (i + 1)) (f (i + (2 : ZMod L))) := by
      have : i + (2 : ZMod L) = (i + 1) + 1 := by ring
      rw [this]; exact hf_adj (i + 1)
    have hstep3 : G.Adj (f (i + (2 : ZMod L))) (f (i + (3 : ZMod L))) := by
      have : i + (3 : ZMod L) = (i + (2 : ZMod L)) + 1 := by ring
      rw [this]; exact hf_adj (i + (2 : ZMod L))
    have hne_idx : ∀ a b : ℕ, a < b → b ≤ 3 → f (i + (a : ZMod L)) ≠ f (i + (b : ZMod L)) := by
      intro a b hab hb heq
      have h1 := hf_inj heq
      have h2 : ((i + (b : ZMod L)) - (i + (a : ZMod L))).val = 0 := by
        rw [h1, sub_self, ZMod.val_zero]
      have h3 : (i + (b : ZMod L)) - (i + (a : ZMod L)) = ((b - a : ℕ) : ZMod L) := by
        have hba : (a : ZMod L) + ((b - a : ℕ) : ZMod L) = (b : ZMod L) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
        rw [← hba]; ring
      rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at h2
      omega
    have hfi0 : f (i + ((0 : ℕ) : ZMod L)) = f i := by simp
    have hfi1 : f (i + ((1 : ℕ) : ZMod L)) = f (i + 1) := by simp
    exact no_c5 hg hzi (hf_adj i) hstep2 hstep3 hzj.symm
      (hz (i + 1)).symm (hz (i + (2 : ZMod L))).symm
      (by simpa [hfi0] using hne_idx 0 2 (by omega) (by omega))
      (by simpa [hfi0] using hne_idx 0 3 (by omega) (by omega))
      (by simpa [hfi1] using hne_idx 1 3 (by omega) (by omega))

/-- Shortest odd cycle in `restrictOff G U` is chordless even in `G`. -/
private lemma shortest_odd_cycle_chordless (G : SimpleGraph (Fin 65)) (U : Finset (Fin 65))
    {L : ℕ} [NeZero L] (hodd : Odd L) (hL7 : 7 ≤ L)
    (f : ZMod L → Fin 65) (hf_off : ∀ i : ZMod L, f i ∉ U)
    (hshort : ∀ (i j : ZMod L) (q : (restrictOff G U).Walk (f i) (f j)),
      (Odd ((j - i).val + q.length) → L ≤ (j - i).val + q.length) ∧
      (Odd ((L - (j - i).val) + q.length) → L ≤ (L - (j - i).val) + q.length))
    {i j : ZMod L} (hadj : G.Adj (f i) (f j)) :
    j = i + 1 ∨ j = i - 1 := by
  have hHadj : (restrictOff G U).Adj (f i) (f j) := ⟨hf_off i, hf_off j, hadj⟩
  have hq := hshort i j (Walk.cons hHadj Walk.nil)
  simp only [Walk.length_cons, Walk.length_nil] at hq
  have hne : i ≠ j := fun h => G.ne_of_adj hadj (congrArg f h)
  have hpos : 0 < (j - i).val := by
    by_contra h0
    exact hne (sub_eq_zero.mp ((ZMod.val_eq_zero (j - i)).mp (by omega))).symm
  have hlt : (j - i).val < L := ZMod.val_lt (j - i)
  obtain ⟨k, hk⟩ := hodd
  by_cases hpar : Even (j - i).val
  · have hodd1 : Odd ((j - i).val + 1) := hpar.add_odd odd_one
    have hge := hq.1 hodd1
    have heq : (j - i).val = L - 1 := by omega
    right
    have hsym := zmod_sub_val_add_symm hne
    have hij1 : (i - j).val = 1 := by omega
    have := zmod_add_val_sub j i
    rw [hij1] at this
    have h1 : j + 1 = i := by simpa using this
    rw [← h1]; ring
  · have hodd2 : Odd ((L - (j - i).val) + 1) := by
      rw [Nat.odd_iff]
      rw [Nat.even_iff] at hpar
      omega
    have hge := hq.2 hodd2
    have heq : (j - i).val = 1 := by omega
    left
    have := zmod_add_val_sub i j
    rw [heq] at this
    simpa using this.symm

/-- Case `L ≤ 9` of `delete_small_U_bipartite`: ruled out by `∑_{i} |S_{f(i)}| ≤ 65 * (L - 1) / 2`. -/
private lemma H0_L_le_9 (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (hdeg_le : ∀ v : Fin 65, G.degree v ≤ 6)
    (hdef_sum : ∑ v : Fin 65, (6 - G.degree v) = 4)
    (U : Finset (Fin 65)) (hU_def : 2 ≤ ∑ u ∈ U, (6 - G.degree u))
    {L : ℕ} [NeZero L] (hodd : Odd L) (hL7 : 7 ≤ L) (hL9 : L ≤ 9)
    (f : ZMod L → Fin 65) (hf_inj : Function.Injective f)
    (hf_off : ∀ i : ZMod L, f i ∉ U)
    (hf_adj : ∀ i : ZMod L, G.Adj (f i) (f (i + 1)))
    (hchord : ∀ i j : ZMod L, G.Adj (f i) (f j) → j = i + 1 ∨ j = i - 1) : False := by
  classical
  have hSv_sum_le : ∑ i : ZMod L, (Sv G (f i)).card ≤ 65 * ((L - 1) / 2) := by
    have hswap : ∑ i : ZMod L, (Sv G (f i)).card =
        ∑ z : Fin 65, (Finset.univ.filter fun i : ZMod L => z ∈ Sv G (f i)).card := by
      have h1 : ∀ i : ZMod L, (Sv G (f i)).card = ∑ z : Fin 65, (if z ∈ Sv G (f i) then 1 else 0) :=
        fun i => by
          rw [← Finset.card_filter]
          exact congrArg Finset.card (by ext z; simp only [mem_filter, mem_univ, true_and])
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.card_filter]
    rw [hswap]
    have hpt : ∀ z : Fin 65, (Finset.univ.filter fun i : ZMod L => z ∈ Sv G (f i)).card ≤ (L - 1) / 2 := by
      intro z
      have h2 := indep_cycle_card hodd (Finset.univ.filter fun i : ZMod L => z ∈ Sv G (f i)) ?_
      · omega
      · intro i hi hi1
        have hz1 := (mem_filter.mp hi).2
        have hz2 := (mem_filter.mp hi1).2
        have hsym : ∀ x : Fin 65, z ∈ Sv G x → x ∈ Sv G z := fun x hx => by
          rcases (mem_Sv_iff G).mp hx with rfl | ⟨hne, y, hxy, hyz⟩
          · exact (mem_Sv_iff G).mpr (Or.inl rfl)
          · exact (mem_Sv_iff G).mpr (Or.inr ⟨hne.symm, y, hyz.symm, hxy.symm⟩)
        exact Sv_indep G hg z (f i) (hsym _ hz1) (f (i + 1)) (hsym _ hz2) (hf_adj i)
    calc ∑ z : Fin 65, (Finset.univ.filter fun i : ZMod L => z ∈ Sv G (f i)).card
        ≤ ∑ _z : Fin 65, ((L - 1) / 2) := Finset.sum_le_sum fun z _ => hpt z
      _ = 65 * ((L - 1) / 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
  have hSv_id : ∀ i : ZMod L,
      (Sv G (f i)).card + 5 * (6 - G.degree (f i)) +
      ∑ y ∈ G.neighborFinset (f i), (6 - G.degree y) = 31 := by
    intro i
    rw [Sv_card G hg (f i)]
    have hsum : ∑ y ∈ G.neighborFinset (f i), ((G.degree y - 1) + (6 - G.degree y)) =
        5 * G.degree (f i) := by
      have h1 : ∑ y ∈ G.neighborFinset (f i), ((G.degree y - 1) + (6 - G.degree y)) =
          ∑ _y ∈ G.neighborFinset (f i), (5 : ℕ) :=
        Finset.sum_congr rfl fun y hy => by
          have hpos : 1 ≤ G.degree y := by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨f i, (G.mem_neighborFinset y (f i)).mpr
              ((G.mem_neighborFinset (f i) y).mp hy).symm⟩
          have hle := hdeg_le y
          omega
      rw [h1, Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib] at hsum
    have hle := hdeg_le (f i)
    omega
  have htot_id : (∑ i : ZMod L, (Sv G (f i)).card) +
      5 * (∑ i : ZMod L, (6 - G.degree (f i))) +
      (∑ z : Fin 65, (6 - G.degree z) * (Finset.univ.filter fun i : ZMod L => G.Adj z (f i)).card) =
      31 * L := by
    have h1 := Finset.sum_congr (s₁ := (Finset.univ : Finset (ZMod L))) rfl (fun i _ => hSv_id i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, ZMod.card L, smul_eq_mul, mul_comm L 31] at h1
    have h2 : ∑ i : ZMod L, ∑ y ∈ G.neighborFinset (f i), (6 - G.degree y) =
        ∑ z : Fin 65, (6 - G.degree z) * (Finset.univ.filter fun i : ZMod L => G.Adj z (f i)).card := by
      have hrw : ∀ i : ZMod L, ∑ y ∈ G.neighborFinset (f i), (6 - G.degree y) =
          ∑ z : Fin 65, (if G.Adj z (f i) then 6 - G.degree z else 0) := fun i => by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext z; simp only [G.mem_neighborFinset, mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      simp_rw [hrw]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  let C : Finset (Fin 65) := Finset.univ.image f
  have hC_sub : C ⊆ Uᶜ := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_compl.mpr (hf_off i)
  have hC_def_le : ∑ i : ZMod L, (6 - G.degree (f i)) ≤ 2 := by
    have hsumC : ∑ i : ZMod L, (6 - G.degree (f i)) = ∑ x ∈ C, (6 - G.degree x) :=
      (Finset.sum_image (f := fun x => 6 - G.degree x) (fun _ _ _ _ h => hf_inj h)).symm
    have hle1 : ∑ x ∈ C, (6 - G.degree x) ≤ ∑ x ∈ Uᶜ, (6 - G.degree x) :=
      Finset.sum_le_sum_of_subset hC_sub
    have hpart : ∑ x ∈ U, (6 - G.degree x) + ∑ x ∈ Uᶜ, (6 - G.degree x) = 4 := by
      rw [Finset.sum_add_sum_compl, hdef_sum]
    omega
  have hnbr_le2 : ∀ z : Fin 65, (Finset.univ.filter fun i : ZMod L => G.Adj z (f i)).card ≤ 2 := by
    intro z
    by_cases hz : ∃ i₀ : ZMod L, f i₀ = z
    · obtain ⟨i₀, rfl⟩ := hz
      have hsub : (Finset.univ.filter fun i : ZMod L => G.Adj (f i₀) (f i)) ⊆ {i₀ + 1, i₀ - 1} := by
        intro j hj
        have hadj := (mem_filter.mp hj).2
        rcases hchord i₀ j hadj with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · push Not at hz
      have h4 := off_cycle_nbrs_spaced4 G hg hL7 f hf_inj hf_adj hz
      omega
  have hsec_le8 : ∑ z : Fin 65, (6 - G.degree z) *
      (Finset.univ.filter fun i : ZMod L => G.Adj z (f i)).card ≤ 8 := by
    calc ∑ z : Fin 65, (6 - G.degree z) * (Finset.univ.filter fun i : ZMod L => G.Adj z (f i)).card
        ≤ ∑ z : Fin 65, (6 - G.degree z) * 2 :=
          Finset.sum_le_sum fun z _ => Nat.mul_le_mul_left _ (hnbr_le2 z)
      _ = (∑ z : Fin 65, (6 - G.degree z)) * 2 := (Finset.sum_mul _ _ _).symm
      _ = 8 := by rw [hdef_sum]
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Case `11 ≤ L` of `delete_small_U_bipartite`: `X, Y` counting in `H = restrictOff G U`. -/
private lemma H0_L_ge_11 (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (hdeg_le : ∀ v : Fin 65, G.degree v ≤ 6)
    (hdef_sum : ∑ v : Fin 65, (6 - G.degree v) = 4)
    (U : Finset (Fin 65)) (hU_card : U.card ≤ 2) (hU_def : 2 ≤ ∑ u ∈ U, (6 - G.degree u))
    {L : ℕ} [NeZero L] (hodd : Odd L) (hL11 : 11 ≤ L)
    (f : ZMod L → Fin 65) (hf_inj : Function.Injective f)
    (hf_off : ∀ i : ZMod L, f i ∉ U)
    (hf_adj : ∀ i : ZMod L, (restrictOff G U).Adj (f i) (f (i + 1)))
    (hshort : ∀ (i j : ZMod L) (q : (restrictOff G U).Walk (f i) (f j)),
      (Odd ((j - i).val + q.length) → L ≤ (j - i).val + q.length) ∧
      (Odd ((L - (j - i).val) + q.length) → L ≤ (L - (j - i).val) + q.length)) : False := by
  classical
  let H : SimpleGraph (Fin 65) := restrictOff G U
  have hHG : H ≤ G := restrictOff_le G U
  have hL7 : 7 ≤ L := by omega
  have hf_Gadj : ∀ i : ZMod L, G.Adj (f i) (f (i + 1)) := fun i => hHG (hf_adj i)
  have hchord : ∀ i j : ZMod L, G.Adj (f i) (f j) → j = i + 1 ∨ j = i - 1 :=
    fun _ _ h => shortest_odd_cycle_chordless G U hodd hL7 f hf_off hshort h
  let C : Finset (Fin 65) := Finset.univ.image f
  have hC_card : C.card = L := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, ZMod.card L]
  have hC_sub : C ⊆ Uᶜ := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact mem_compl.mpr (hf_off i)
  let X : Finset (Fin 65) := (Uᶜ \ C).filter fun x => ∃ i : ZMod L, H.Adj x (f i)
  let Y : Finset (Fin 65) := (Uᶜ \ C) \ X
  have hX_sub_Uc : X ⊆ Uᶜ := fun x hx => (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hY_sub_Uc : Y ⊆ Uᶜ := fun y hy => (mem_sdiff.mp (mem_sdiff.mp hy).1).1
  have hCX_disj : Disjoint C X := by
    rw [Finset.disjoint_left]; intro x hxC hxX; exact (mem_sdiff.mp (mem_filter.mp hxX).1).2 hxC
  have hCY_disj : Disjoint C Y := by
    rw [Finset.disjoint_left]; intro x hxC hxY; exact (mem_sdiff.mp (mem_sdiff.mp hxY).1).2 hxC
  have hXY_disj : Disjoint X Y := Finset.disjoint_sdiff
  have hpart_card : L + X.card + Y.card = 65 - U.card := by
    have h1 : (Uᶜ \ C).card + C.card = Uᶜ.card := Finset.card_sdiff_add_card_eq_card hC_sub
    have h2 : Y.card + X.card = (Uᶜ \ C).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have h3 : U.card + Uᶜ.card = 65 := by
      have := Finset.card_add_card_compl U; simp only [Fintype.card_fin] at this; omega
    omega
  -- Fact 1: Unique attachment τ : X → ZMod L.
  have hX_uniq : ∀ x ∈ X, ∃! i : ZMod L, H.Adj x (f i) := by
    intro x hx
    obtain ⟨i, hi⟩ := (mem_filter.mp hx).2
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hne
    have hx_not_C : ∀ k : ZMod L, f k ≠ x := fun k heq =>
      (mem_sdiff.mp (mem_filter.mp hx).1).2 (heq ▸ mem_image_of_mem f (mem_univ k))
    have hq := hshort i j (Walk.cons hi.symm (Walk.cons hj Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hq
    have hsym := zmod_sub_val_add_symm (Ne.symm hne)
    obtain ⟨m, hm⟩ := hodd
    have hdist_le2 : (j - i).val ≤ 2 ∨ (i - j).val ≤ 2 := by
      by_cases hpar : Even (j - i).val
      · have hodd2 : Odd ((L - (j - i).val) + 2) := by
          rw [Nat.odd_iff]; rw [Nat.even_iff] at hpar; omega
        have := hq.2 hodd2; left; omega
      · have hodd1 : Odd ((j - i).val + 2) := by
          rw [Nat.odd_iff]; rw [Nat.even_iff] at hpar; omega
        have := hq.1 hodd1; right; omega
    have hbad : ∀ a b : ZMod L, a ≠ b → H.Adj x (f a) → H.Adj x (f b) → (b - a).val ≤ 2 → False := by
      intro a b hab ha hb hle2
      have hpos : 0 < (b - a).val := by
        by_contra h0; exact hab (sub_eq_zero.mp ((ZMod.val_eq_zero (b - a)).mp (by omega))).symm
      rcases (by omega : (b - a).val = 1 ∨ (b - a).val = 2) with h1 | h2
      · have hb_eq : b = a + 1 := by
          have := zmod_add_val_sub a b; rw [h1] at this; simpa using this.symm
        subst hb_eq
        exact no_triangle hg (hHG ha) (hf_Gadj a) (hHG hb).symm
      · have hb_eq : b = a + (2 : ZMod L) := by
          have := zmod_add_val_sub a b; rw [h2] at this; simpa using this.symm
        subst hb_eq
        have hstep2 : G.Adj (f (a + 1)) (f (a + (2 : ZMod L))) := by
          have : a + (2 : ZMod L) = (a + 1) + 1 := by ring
          rw [this]; exact hf_Gadj (a + 1)
        have hne2 : f a ≠ f (a + (2 : ZMod L)) := fun h => by
          have h0 := congrArg ZMod.val (sub_eq_zero.mpr (hf_inj h).symm)
          have h2' := zmod_sub_add_natCast a (d := 2) (by omega)
          simp only [ZMod.val_zero] at h0
          exact absurd (h2'.symm.trans h0) (by omega)
        exact no_c4 hg (hHG ha) (hf_Gadj a) hstep2 (hHG hb).symm (hx_not_C (a + 1)).symm hne2
    rcases hdist_le2 with hle | hle
    · exact hbad i j (Ne.symm hne) hi hj hle
    · exact hbad j i hne hj hi hle
  let τ (x : Fin 65) : ZMod L := if hx : x ∈ X then (hX_uniq x hx).choose else 0
  have hτ_spec : ∀ x ∈ X, H.Adj x (f (τ x)) := fun x hx => by
    simp only [τ, hx, ↓reduceDIte]; exact (hX_uniq x hx).choose_spec.1
  have hτ_uniq : ∀ x ∈ X, ∀ i : ZMod L, H.Adj x (f i) → i = τ x := fun x hx i hi => by
    simp only [τ, hx, ↓reduceDIte]; exact (hX_uniq x hx).choose_spec.2 i hi
  let D_C : ℕ := ∑ v ∈ C, (6 - H.degree v)
  let D_X : ℕ := ∑ x ∈ X, (6 - H.degree x)
  have hHdeg_le6 : ∀ v : Fin 65, H.degree v ≤ 6 := fun v =>
    (SimpleGraph.degree_le_of_le hHG).trans (hdeg_le v)
  have hC_deg_split : ∀ i : ZMod L, (X.filter (H.Adj (f i) ·)).card + 2 = H.degree (f i) := by
    intro i
    have hfilt : H.neighborFinset (f i) = insert (f (i + 1)) (insert (f (i - 1)) (X.filter (H.Adj (f i) ·))) := by
      ext z
      simp only [H.mem_neighborFinset, mem_insert, mem_filter]
      constructor
      · intro hadj
        by_cases hzC : z ∈ C
        · obtain ⟨j, _, rfl⟩ := mem_image.mp hzC
          rcases hchord i j (hHG hadj) with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_compl.mpr hadj.2.1, hzC⟩, ⟨i, hadj.symm⟩⟩, hadj⟩)
      · rintro (rfl | rfl | ⟨_, hadj⟩)
        · exact hf_adj i
        · have h1 : (i - 1) + 1 = i := sub_add_cancel i 1
          exact (h1 ▸ hf_adj (i - 1)).symm
        · exact hadj
    have hne_pm : f (i + 1) ≠ f (i - 1) := fun h => by
      have h1 := hf_inj h
      have h2 : (i + 1) - (i - 1) = (2 : ZMod L) := by ring
      have h3 : ((2 : ℕ) : ZMod L).val = 0 := by
        change ((2 : ZMod L)).val = 0
        rw [← h2, h1, sub_self, ZMod.val_zero]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at h3; omega
    have hp_not_X : f (i + 1) ∉ X.filter (H.Adj (f i) ·) := fun hm =>
      Finset.disjoint_left.mp hCX_disj (mem_image_of_mem f (mem_univ (i + 1))) (mem_filter.mp hm).1
    have hm_not_X : f (i - 1) ∉ X.filter (H.Adj (f i) ·) := fun hm =>
      Finset.disjoint_left.mp hCX_disj (mem_image_of_mem f (mem_univ (i - 1))) (mem_filter.mp hm).1
    have hc : H.degree (f i) = 2 + (X.filter (H.Adj (f i) ·)).card := by
      rw [← H.card_neighborFinset_eq_degree, hfilt,
        Finset.card_insert_of_notMem (by simp [hne_pm, hp_not_X]),
        Finset.card_insert_of_notMem hm_not_X]
      omega
    omega
  have hX_DC : X.card + D_C = 4 * L := by
    have hX_part : X.card = ∑ i : ZMod L, (X.filter (H.Adj (f i) ·)).card := by
      have h1 : X.card = ∑ x ∈ X, (Finset.univ.filter fun i : ZMod L => H.Adj (f i) x).card := by
        trans ∑ _x ∈ X, (1 : ℕ)
        · rw [Finset.sum_const, smul_eq_mul, mul_one]
        · refine Finset.sum_congr rfl fun x hx => ?_
          have hsing : (Finset.univ.filter fun i : ZMod L => H.Adj (f i) x) = {τ x} := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            exact ⟨fun h => hτ_uniq x hx i h.symm, fun h => h ▸ (hτ_spec x hx).symm⟩
          rw [hsing, Finset.card_singleton]
      rw [h1]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    have hDC_eq : D_C = ∑ i : ZMod L, (6 - H.degree (f i)) :=
      Finset.sum_image fun _ _ _ _ h => hf_inj h
    rw [hX_part, hDC_eq, ← Finset.sum_add_distrib]
    have h4 : ∑ i : ZMod L, ((X.filter (H.Adj (f i) ·)).card + (6 - H.degree (f i))) =
        ∑ _i : ZMod L, (4 : ℕ) :=
      Finset.sum_congr rfl fun i _ => by
        have := hC_deg_split i; have := hHdeg_le6 (f i); omega
    rw [h4, Finset.sum_const, Finset.card_univ, ZMod.card L, smul_eq_mul, mul_comm]
  -- Fact 2: Every x ∈ X has at most 2 neighbors in X.
  have hdX_le2 : ∀ x ∈ X, (X.filter (H.Adj x ·)).card ≤ 2 := by
    intro x hx
    have hinj : Set.InjOn τ (X.filter (H.Adj x ·)) := by
      intro x₁ hx1 x₂ hx2 heq
      by_contra hne
      have h1 := mem_filter.mp hx1; have h2 := mem_filter.mp hx2
      have ha1 := hτ_spec x₁ h1.1; have ha2 := hτ_spec x₂ h2.1
      have ha2' : H.Adj x₂ (f (τ x₁)) := by rw [heq]; exact ha2
      have hx_ne : x ≠ f (τ x₁) := fun h =>
        Finset.disjoint_left.mp hCX_disj (h ▸ mem_image_of_mem f (mem_univ (τ x₁))) hx
      exact no_c4 hg (hHG h1.2) (hHG ha1) (hHG ha2').symm (hHG h2.2).symm hx_ne hne
    have himg_sub : (X.filter (H.Adj x ·)).image τ ⊆ {τ x + (3 : ZMod L), τ x - (3 : ZMod L)} := by
      intro j hj
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hj
      have hx'f := mem_filter.mp hx'
      let i := τ x; let j := τ x'
      have hi : H.Adj x (f i) := hτ_spec x hx
      have hj' : H.Adj x' (f j) := hτ_spec x' hx'f.1
      have hij : i ≠ j := fun h => by
        have hj'' : H.Adj x' (f i) := by rw [h]; exact hj'
        exact no_triangle hg (hHG hx'f.2) (hHG hj'') (hHG hi).symm
      have hq := hshort i j (Walk.cons hi.symm (Walk.cons hx'f.2 (Walk.cons hj' Walk.nil)))
      simp only [Walk.length_cons, Walk.length_nil] at hq
      have hsym := zmod_sub_val_add_symm hij
      obtain ⟨m, hm⟩ := hodd
      have hpos1 : 0 < (j - i).val := by
        by_contra h0; exact hij (sub_eq_zero.mp ((ZMod.val_eq_zero (j - i)).mp (by omega))).symm
      have hlt1 : (j - i).val < L := ZMod.val_lt (j - i)
      have hpos2 : 0 < (i - j).val := by omega
      have hdist : (j - i).val = 1 ∨ (j - i).val = 3 ∨ (i - j).val = 1 ∨ (i - j).val = 3 := by
        by_cases hpar : Even (j - i).val
        · have hodd1 : Odd ((j - i).val + 3) := by
            rw [Nat.odd_iff]; rw [Nat.even_iff] at hpar; omega
          have := hq.1 hodd1
          rw [Nat.even_iff] at hpar
          omega
        · have hodd2 : Odd ((L - (j - i).val) + 3) := by
            rw [Nat.odd_iff]; rw [Nat.even_iff] at hpar; omega
          have := hq.2 hodd2
          rw [Nat.even_iff] at hpar
          omega
      rcases hdist with h1 | h3 | h1' | h3'
      · have hj_eq : j = i + 1 := by
          have := zmod_add_val_sub i j; rw [h1] at this; simpa using this.symm
        have hne_a : f i ≠ x' := fun h =>
          Finset.disjoint_left.mp hCX_disj (mem_image_of_mem f (mem_univ i)) (h ▸ hx'f.1)
        have hne_b : x ≠ f j := fun h =>
          Finset.disjoint_left.mp hCX_disj (mem_image_of_mem f (mem_univ j)) (h ▸ hx)
        exact (no_c4 hg (hHG hi.symm) (hHG hx'f.2) (hHG hj') (hj_eq ▸ hf_Gadj i).symm hne_a hne_b).elim
      · have hj_eq : j = i + (3 : ZMod L) := by
          have := zmod_add_val_sub i j; rw [h3] at this; simpa using this.symm
        exact mem_insert.mpr (Or.inl hj_eq)
      · have hi_eq : i = j + 1 := by
          have := zmod_add_val_sub j i; rw [h1'] at this; simpa using this.symm
        have hne_a : f j ≠ x := fun h =>
          Finset.disjoint_left.mp hCX_disj (mem_image_of_mem f (mem_univ j)) (h ▸ hx)
        have hne_b : x' ≠ f i := fun h =>
          Finset.disjoint_left.mp hCX_disj (mem_image_of_mem f (mem_univ i)) (h ▸ hx'f.1)
        exact (no_c4 hg (hHG hj'.symm) (hHG hx'f.2.symm) (hHG hi) (hi_eq ▸ hf_Gadj j).symm hne_a hne_b).elim
      · have hi_eq : i = j + (3 : ZMod L) := by
          have := zmod_add_val_sub j i; rw [h3'] at this; simpa using this.symm
        have hj_eq : j = i - (3 : ZMod L) := by rw [hi_eq]; ring
        exact mem_insert_of_mem (mem_singleton.mpr hj_eq)
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card himg_sub).trans Finset.card_le_two
  -- Fact 3: Every y ∈ Y has at most 3 neighbors in X.
  have hdY_le3 : ∀ y ∈ Y, (X.filter (H.Adj y ·)).card ≤ 3 := by
    intro y hy
    have hinj : Set.InjOn τ (X.filter (H.Adj y ·)) := by
      intro x₁ hx1 x₂ hx2 heq
      by_contra hne
      have h1 := mem_filter.mp hx1; have h2 := mem_filter.mp hx2
      have ha1 := hτ_spec x₁ h1.1; have ha2 := hτ_spec x₂ h2.1
      have ha2' : H.Adj x₂ (f (τ x₁)) := by rw [heq]; exact ha2
      have hy_ne : y ≠ f (τ x₁) := fun h =>
        Finset.disjoint_left.mp hCY_disj (h ▸ mem_image_of_mem f (mem_univ (τ x₁))) hy
      exact no_c4 hg (hHG h1.2) (hHG ha1) (hHG ha2').symm (hHG h2.2).symm hy_ne hne
    rw [← Finset.card_image_of_injOn hinj]
    refine zmod_clique24_card_le3 hL11 _ ?_
    intro i hi j hj hij
    obtain ⟨x₁, hx1, rfl⟩ := mem_image.mp hi
    obtain ⟨x₂, hx2, rfl⟩ := mem_image.mp hj
    have h1 := mem_filter.mp hx1; have h2 := mem_filter.mp hx2
    have ha1 := hτ_spec x₁ h1.1; have ha2 := hτ_spec x₂ h2.1
    have hq := hshort (τ x₁) (τ x₂)
      (Walk.cons ha1.symm (Walk.cons h1.2.symm (Walk.cons h2.2 (Walk.cons ha2 Walk.nil))))
    simp only [Walk.length_cons, Walk.length_nil] at hq
    have hsym := zmod_sub_val_add_symm hij
    obtain ⟨m, hm⟩ := hodd
    have hpos1 : 0 < (τ x₂ - τ x₁).val := by
      by_contra h0; exact hij (sub_eq_zero.mp ((ZMod.val_eq_zero (τ x₂ - τ x₁)).mp (by omega))).symm
    have hlt1 : (τ x₂ - τ x₁).val < L := ZMod.val_lt (τ x₂ - τ x₁)
    have hpos2 : 0 < (τ x₁ - τ x₂).val := by omega
    by_cases hpar : Even (τ x₂ - τ x₁).val
    · have hodd2 : Odd ((L - (τ x₂ - τ x₁).val) + 4) := by
        rw [Nat.odd_iff]; rw [Nat.even_iff] at hpar; omega
      have := hq.2 hodd2
      rw [Nat.even_iff] at hpar
      omega
    · have hodd1 : Odd ((τ x₂ - τ x₁).val + 4) := by
        rw [Nat.odd_iff]; rw [Nat.even_iff] at hpar; omega
      have := hq.1 hodd1
      rw [Nat.even_iff] at hpar
      omega
  -- Fact 4: Double-count edges between X and Y.
  have hXY_ineq : 3 * X.card ≤ 3 * Y.card + D_X := by
    have hpt : ∀ x ∈ X, 3 ≤ (Y.filter (H.Adj x ·)).card + (6 - H.degree x) := by
      intro x hx
      have hsub : H.neighborFinset x ⊆ insert (f (τ x)) ((X.filter (H.Adj x ·)) ∪ (Y.filter (H.Adj x ·))) := by
        intro z hz
        have hxz := (H.mem_neighborFinset x z).mp hz
        by_cases hzC : z ∈ C
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hzC
          exact mem_insert.mpr (Or.inl (congrArg f (hτ_uniq x hx i hxz)))
        · by_cases hzX : z ∈ X
          · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hzX, hxz⟩))
          · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr
              ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_compl.mpr hxz.2.1, hzC⟩, hzX⟩, hxz⟩))
      have hc1 : H.degree x ≤ 1 + (X.filter (H.Adj x ·)).card + (Y.filter (H.Adj x ·)).card := by
        rw [← H.card_neighborFinset_eq_degree]
        calc (H.neighborFinset x).card
            ≤ (insert (f (τ x)) ((X.filter (H.Adj x ·)) ∪ (Y.filter (H.Adj x ·)))).card :=
              Finset.card_le_card hsub
          _ ≤ 1 + ((X.filter (H.Adj x ·)) ∪ (Y.filter (H.Adj x ·))).card := by
              have := Finset.card_insert_le (f (τ x)) ((X.filter (H.Adj x ·)) ∪ (Y.filter (H.Adj x ·)))
              omega
          _ ≤ 1 + (X.filter (H.Adj x ·)).card + (Y.filter (H.Adj x ·)).card := by
              have := Finset.card_union_le (X.filter (H.Adj x ·)) (Y.filter (H.Adj x ·))
              omega
      have hle2 := hdX_le2 x hx
      have hle6 := hHdeg_le6 x
      omega
    have hsum1 : 3 * X.card ≤ ∑ x ∈ X, (Y.filter (H.Adj x ·)).card + D_X := by
      have h := Finset.sum_le_sum hpt
      rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_add_distrib] at h
      exact h
    have hcomm : ∑ x ∈ X, (Y.filter (H.Adj x ·)).card = ∑ y ∈ Y, (X.filter (H.Adj y ·)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      by_cases h : H.Adj x y
      · simp [h, h.symm]
      · have h' : ¬ H.Adj y x := fun hy => h hy.symm
        simp [h, h']
    have hsum2 : ∑ y ∈ Y, (X.filter (H.Adj y ·)).card ≤ 3 * Y.card := by
      calc ∑ y ∈ Y, (X.filter (H.Adj y ·)).card
          ≤ ∑ _y ∈ Y, (3 : ℕ) := Finset.sum_le_sum hdY_le3
        _ = 3 * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  -- Fact 5: Bound 6 * D_C + D_X ≤ 24 + 10 * (L / 4).
  have hH_def_split : ∀ v ∈ Uᶜ, 6 - H.degree v = (6 - G.degree v) + (U.filter (G.Adj v ·)).card := by
    intro v hv
    have hvU : v ∉ U := mem_compl.mp hv
    have hfilt : G.neighborFinset v = H.neighborFinset v ∪ U.filter (G.Adj v ·) := by
      ext z
      simp only [G.mem_neighborFinset, H.mem_neighborFinset, mem_union, mem_filter]
      constructor
      · intro hvz
        by_cases hzU : z ∈ U
        · exact Or.inr ⟨hzU, hvz⟩
        · exact Or.inl ⟨hvU, hzU, hvz⟩
      · rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> exact h
    have hdisj : Disjoint (H.neighborFinset v) (U.filter (G.Adj v ·)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact ((H.mem_neighborFinset v z).mp hz1).2.1 (mem_filter.mp hz2).1
    have hdeg_eq : G.degree v = H.degree v + (U.filter (G.Adj v ·)).card := by
      rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree,
        hfilt, Finset.card_union_of_disjoint hdisj]
    have hle6 := hdeg_le v
    omega
  have hDC_split : D_C = (∑ v ∈ C, (6 - G.degree v)) + ∑ u ∈ U, (C.filter (G.Adj u ·)).card := by
    have h1 : D_C = ∑ v ∈ C, ((6 - G.degree v) + (U.filter (G.Adj v ·)).card) :=
      Finset.sum_congr rfl fun v hv => hH_def_split v (hC_sub hv)
    have h2 : ∑ v ∈ C, (U.filter (G.Adj v ·)).card = ∑ u ∈ U, (C.filter (G.Adj u ·)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : G.Adj v u
      · simp only [h, h.symm, ↓reduceIte]
      · have h' : ¬ G.Adj u v := fun hu => h hu.symm
        simp only [h, h', ↓reduceIte]
    rw [h1, Finset.sum_add_distrib, h2]
  have hDX_split : D_X = (∑ x ∈ X, (6 - G.degree x)) + ∑ u ∈ U, (X.filter (G.Adj u ·)).card := by
    have h1 : D_X = ∑ x ∈ X, ((6 - G.degree x) + (U.filter (G.Adj x ·)).card) :=
      Finset.sum_congr rfl fun x hx => hH_def_split x (hX_sub_Uc hx)
    have h2 : ∑ x ∈ X, (U.filter (G.Adj x ·)).card = ∑ u ∈ U, (X.filter (G.Adj u ·)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
      by_cases h : G.Adj x u
      · simp only [h, h.symm, ↓reduceIte]
      · have h' : ¬ G.Adj u x := fun hu => h hu.symm
        simp only [h, h', ↓reduceIte]
    rw [h1, Finset.sum_add_distrib, h2]
  have hGdef_CX_le2 : (∑ v ∈ C, (6 - G.degree v)) + (∑ x ∈ X, (6 - G.degree x)) ≤ 2 := by
    rw [← Finset.sum_union hCX_disj]
    have hle1 : ∑ v ∈ C ∪ X, (6 - G.degree v) ≤ ∑ v ∈ Uᶜ, (6 - G.degree v) :=
      Finset.sum_le_sum_of_subset (Finset.union_subset hC_sub hX_sub_Uc)
    have hpart : ∑ v ∈ U, (6 - G.degree v) + ∑ v ∈ Uᶜ, (6 - G.degree v) = 4 := by
      rw [Finset.sum_add_sum_compl, hdef_sum]
    omega
  have hu_C_le : ∀ u ∈ U, (C.filter (G.Adj u ·)).card ≤ L / 4 := by
    intro u hu
    have hu_off : ∀ i : ZMod L, f i ≠ u := fun i h => hf_off i (h ▸ hu)
    have hcard_eq : (C.filter (G.Adj u ·)).card = (Finset.univ.filter fun i : ZMod L => G.Adj u (f i)).card := by
      refine Finset.card_bij (fun x _ => (mem_image.mp (mem_filter.mp ‹_›).1).choose) ?_ ?_ ?_
      · intro x hx
        have hx' := mem_filter.mp hx
        have hspec := (mem_image.mp hx'.1).choose_spec
        exact mem_filter.mpr ⟨mem_univ _, hspec.2.symm ▸ hx'.2⟩
      · intro x₁ hx1 x₂ hx2 heq
        have hs1 := (mem_image.mp (mem_filter.mp hx1).1).choose_spec.2
        have hs2 := (mem_image.mp (mem_filter.mp hx2).1).choose_spec.2
        rw [← hs1, ← hs2, heq]
      · intro i hi
        have hi' := (mem_filter.mp hi).2
        have hmem : f i ∈ C.filter (G.Adj u ·) := mem_filter.mpr ⟨mem_image_of_mem f (mem_univ i), hi'⟩
        refine ⟨f i, hmem, hf_inj (mem_image.mp (mem_filter.mp hmem).1).choose_spec.2⟩
    have h4 := off_cycle_nbrs_spaced4 G hg hL7 f hf_inj hf_Gadj hu_off
    omega
  have hu_CX_le6 : ∀ u ∈ U, (C.filter (G.Adj u ·)).card + (X.filter (G.Adj u ·)).card ≤ 6 := by
    intro u hu
    have hdisj : Disjoint (C.filter (G.Adj u ·)) (X.filter (G.Adj u ·)) :=
      Finset.disjoint_filter_filter hCX_disj
    rw [← Finset.card_union_of_disjoint hdisj]
    have hsub : (C.filter (G.Adj u ·)) ∪ (X.filter (G.Adj u ·)) ⊆ G.neighborFinset u := by
      intro z hz
      rcases mem_union.mp hz with h | h <;> exact (G.mem_neighborFinset u z).mpr (mem_filter.mp h).2
    exact ((Finset.card_le_card hsub).trans_eq (G.card_neighborFinset_eq_degree u)).trans (hdeg_le u)
  have hU_bound : 6 * (∑ u ∈ U, (C.filter (G.Adj u ·)).card) +
      (∑ u ∈ U, (X.filter (G.Adj u ·)).card) ≤ 10 * (L / 4) + 12 := by
    have h1 : ∑ u ∈ U, (5 * (C.filter (G.Adj u ·)).card +
        ((C.filter (G.Adj u ·)).card + (X.filter (G.Adj u ·)).card)) ≤
        ∑ _u ∈ U, (5 * (L / 4) + 6) :=
      Finset.sum_le_sum fun u hu => by have := hu_C_le u hu; have := hu_CX_le6 u hu; omega
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h1
    have hU_mul : U.card * (L / 4) ≤ 2 * (L / 4) := Nat.mul_le_mul_right _ hU_card
    omega
  omega

/-- Deleting any subset `U` of size `≤ 2` carrying total deficit `≥ 2` from a `(65, 193)` girth-≥ 6
graph with `Δ ≤ 6` leaves a bipartite graph. -/
private lemma delete_small_U_bipartite (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (hdeg_le : ∀ v : Fin 65, G.degree v ≤ 6)
    (hdef_sum : ∑ v : Fin 65, (6 - G.degree v) = 4)
    (U : Finset (Fin 65)) (hU_card : U.card ≤ 2) (hU_def : 2 ≤ ∑ u ∈ U, (6 - G.degree u)) :
    (restrictOff G U).Colorable 2 := by
  classical
  by_contra hnb
  obtain ⟨L, v, w, hodd, hlen, hmin⟩ := exists_min_odd_closed_walk (restrictOff G U) hnb
  obtain ⟨hL7, f, hf_inj, hf_adj, hshort⟩ :=
    odd_cycle_of_min_odd_walk (restrictOff_le G U) hg hodd hlen hmin
  have : NeZero L := ⟨by omega⟩
  have hf_off : ∀ i : ZMod L, f i ∉ U := fun i => (hf_adj i).1
  by_cases hL9 : L ≤ 9
  · exact H0_L_le_9 G hg hdeg_le hdef_sum U hU_def hodd hL7 hL9 f hf_inj hf_off
      (fun i => (hf_adj i).2.2) (fun _ _ h => shortest_odd_cycle_chordless G U hodd hL7 f hf_off hshort h)
  · obtain ⟨k, hk⟩ := hodd
    exact H0_L_ge_11 G hg hdeg_le hdef_sum U hU_card hU_def ⟨k, hk⟩ (by omega) f hf_inj hf_off hf_adj hshort

/-- Pure-`ℕ` connectivity of `G - T` when `|T| = 4`, every `x ∈ Tᶜ` has degree `6`, and every
`t ∈ T` has degree `5`. -/
private lemma H0_T_compl_connected (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (T : Finset (Fin 65)) (hT_card : T.card = 4)
    (hT_deg5 : ∀ t ∈ T, G.degree t = 5) (hTc_deg6 : ∀ x ∈ Tᶜ, G.degree x = 6) :
    ∀ u ∈ Tᶜ, ∀ v ∈ Tᶜ, (restrictOff G T).Reachable u v := by
  classical
  let HT : SimpleGraph (Fin 65) := restrictOff G T
  have hno_small : ∀ K : Finset (Fin 65), K.Nonempty → K ⊆ Tᶜ →
      (∀ x ∈ K, ∀ y ∈ Tᶜ, G.Adj x y → y ∈ K) → K.card ≤ 30 → False := by
    intro K hKne hKsub hKclosed hK30
    let r (x : Fin 65) : ℕ := (T.filter (G.Adj x ·)).card
    have hr_le4 : ∀ x : Fin 65, r x ≤ 4 := fun x =>
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hT_card
    have hK_deg_split : ∀ x ∈ K, (K.filter (G.Adj x ·)).card + r x = 6 := by
      intro x hx
      have hfilt : G.neighborFinset x = (K.filter (G.Adj x ·)) ∪ (T.filter (G.Adj x ·)) := by
        ext z
        simp only [G.mem_neighborFinset, mem_union, mem_filter]
        constructor
        · intro hxz
          by_cases hzT : z ∈ T
          · exact Or.inr ⟨hzT, hxz⟩
          · exact Or.inl ⟨hKclosed x hx z (mem_compl.mpr hzT) hxz, hxz⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      have hdisj : Disjoint (K.filter (G.Adj x ·)) (T.filter (G.Adj x ·)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        exact mem_compl.mp (hKsub (mem_filter.mp hz1).1) (mem_filter.mp hz2).1
      have hc : G.degree x = (K.filter (G.Adj x ·)).card + r x := by
        rw [← G.card_neighborFinset_eq_degree, hfilt, Finset.card_union_of_disjoint hdisj]
      have h6 := hTc_deg6 x (hKsub hx)
      omega
    have hrad2 : ∀ x ∈ K, r x + ∑ w ∈ K.filter (G.Adj x ·), r w ≤ 4 ∧ 33 ≤ K.card + 5 * r x := by
      intro x hx
      let N1 : Finset (Fin 65) := K.filter (G.Adj x ·)
      have hx_not_N1 : x ∉ N1 := fun hm => G.ne_of_adj (mem_filter.mp hm).2 rfl
      have hT_disj : ((insert x N1 : Finset (Fin 65)) : Set (Fin 65)).PairwiseDisjoint
          (fun z => T.filter (G.Adj z ·)) := by
        intro z₁ hz1 z₂ hz2 hne
        change Disjoint (T.filter (G.Adj z₁ ·)) (T.filter (G.Adj z₂ ·))
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        have h1 := (mem_filter.mp ht1).2
        have h2 := (mem_filter.mp ht2).2
        rcases mem_insert.mp (mem_coe.mp hz1) with h1eq | h1N <;>
          rcases mem_insert.mp (mem_coe.mp hz2) with h2eq | h2N
        · exact hne (h1eq.trans h2eq.symm)
        · rw [h1eq] at h1; exact no_triangle hg (mem_filter.mp h2N).2 h2 h1.symm
        · rw [h2eq] at h2; exact no_triangle hg (mem_filter.mp h1N).2 h1 h2.symm
        · have hx_ne_t : x ≠ t := fun h => mem_compl.mp (hKsub hx) (h ▸ (mem_filter.mp ht1).1)
          exact no_c4 hg (mem_filter.mp h1N).2 h1 h2.symm (mem_filter.mp h2N).2.symm hx_ne_t hne
      have hr_sum_le4 : r x + ∑ w ∈ N1, r w ≤ 4 := by
        have h1 : r x + ∑ w ∈ N1, r w = ((insert x N1).biUnion fun z => T.filter (G.Adj z ·)).card := by
          rw [Finset.card_biUnion hT_disj, Finset.sum_insert hx_not_N1]
        have hsub : ((insert x N1).biUnion fun z => T.filter (G.Adj z ·)) ⊆ T := by
          intro t ht; obtain ⟨_, _, ht'⟩ := mem_biUnion.mp ht; exact (mem_filter.mp ht').1
        rw [h1]
        exact (Finset.card_le_card hsub).trans_eq hT_card
      let N2 : Finset (Fin 65) := N1.biUnion fun w => (K.filter (G.Adj w ·)).erase x
      have hN2_disj : (N1 : Set (Fin 65)).PairwiseDisjoint (fun w => (K.filter (G.Adj w ·)).erase x) := by
        intro w₁ hw1 w₂ hw2 hne
        change Disjoint ((K.filter (G.Adj w₁ ·)).erase x) ((K.filter (G.Adj w₂ ·)).erase x)
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        exact no_c4 hg (mem_filter.mp (mem_coe.mp hw1)).2 (mem_filter.mp (mem_of_mem_erase hz1)).2
          (mem_filter.mp (mem_of_mem_erase hz2)).2.symm (mem_filter.mp (mem_coe.mp hw2)).2.symm
          (mem_erase.mp hz1).1.symm hne
      have hN2_card : N2.card + ∑ w ∈ N1, r w = 5 * N1.card := by
        rw [Finset.card_biUnion hN2_disj, ← Finset.sum_add_distrib]
        have h5 : ∑ w ∈ N1, (((K.filter (G.Adj w ·)).erase x).card + r w) = ∑ _w ∈ N1, (5 : ℕ) :=
          Finset.sum_congr rfl fun w hw => by
            have hw' := mem_filter.mp hw
            have hx_mem : x ∈ K.filter (G.Adj w ·) := mem_filter.mpr ⟨hx, hw'.2.symm⟩
            rw [Finset.card_erase_of_mem hx_mem]
            have hsp := hK_deg_split w hw'.1
            have hpos : 1 ≤ (K.filter (G.Adj w ·)).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
            omega
        rw [h5, Finset.sum_const, smul_eq_mul, mul_comm]
      have hx_not_N2 : x ∉ N2 := by
        intro hm; obtain ⟨_, _, hz⟩ := mem_biUnion.mp hm; exact (mem_erase.mp hz).1 rfl
      have hN12_disj : Disjoint N1 N2 := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨w, hw, hz'⟩ := mem_biUnion.mp hz2
        exact no_triangle hg (mem_filter.mp hw).2 (mem_filter.mp (mem_of_mem_erase hz')).2
          (mem_filter.mp hz1).2.symm
      have hsubK : insert x (N1 ∪ N2) ⊆ K := by
        refine Finset.insert_subset hx (Finset.union_subset (Finset.filter_subset _ _) ?_)
        intro z hz; obtain ⟨_, _, hz'⟩ := mem_biUnion.mp hz; exact (mem_filter.mp (mem_of_mem_erase hz')).1
      have hK_ge : 1 + N1.card + N2.card ≤ K.card := by
        have hc := Finset.card_le_card hsubK
        rw [Finset.card_insert_of_notMem (by simp [hx_not_N1, hx_not_N2]),
          Finset.card_union_of_disjoint hN12_disj] at hc
        omega
      have hx_split := hK_deg_split x hx
      refine ⟨hr_sum_le4, ?_⟩
      change N1.card + r x = 6 at hx_split
      omega
    have hr_ge1 : ∀ x ∈ K, 1 ≤ r x := fun x hx => by have := (hrad2 x hx).2; omega
    have hK_le20 : K.card ≤ 20 := by
      have h1 : K.card ≤ ∑ x ∈ K, r x := by
        calc K.card = ∑ _x ∈ K, (1 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ x ∈ K, r x := Finset.sum_le_sum hr_ge1
      have h2 : ∑ x ∈ K, r x = ∑ t ∈ T, (K.filter (G.Adj t ·)).card := by
        simp only [r, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
        by_cases h : G.Adj x t
        · simp [h, h.symm]
        · have h' : ¬ G.Adj t x := fun ht => h ht.symm
          simp [h, h']
      have h3 : ∑ t ∈ T, (K.filter (G.Adj t ·)).card ≤ 20 := by
        calc ∑ t ∈ T, (K.filter (G.Adj t ·)).card
            ≤ ∑ t ∈ T, G.degree t := Finset.sum_le_sum fun t _ => by
              rw [← G.card_neighborFinset_eq_degree]
              exact Finset.card_le_card fun x hx => (G.mem_neighborFinset t x).mpr (mem_filter.mp hx).2
          _ = ∑ _t ∈ T, (5 : ℕ) := Finset.sum_congr rfl hT_deg5
          _ = 20 := by rw [Finset.sum_const, hT_card]; rfl
      omega
    obtain ⟨x, hx⟩ := hKne
    have hrx3 : 3 ≤ r x := by have := (hrad2 x hx).2; omega
    have hpos : 0 < (K.filter (G.Adj x ·)).card := by
      have := hK_deg_split x hx; have := hr_le4 x; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hrw3 : 3 ≤ r w := by have := (hrad2 w (mem_filter.mp hw).1).2; omega
    have hle_sum : r w ≤ ∑ w' ∈ K.filter (G.Adj x ·), r w' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw
    have hle4 := (hrad2 x hx).1
    omega
  intro u hu v hv
  by_contra hnot
  let K₁ : Finset (Fin 65) := Tᶜ.filter (HT.Reachable u ·)
  let K₂ : Finset (Fin 65) := Tᶜ \ K₁
  have hu1 : u ∈ K₁ := mem_filter.mpr ⟨hu, SimpleGraph.Reachable.refl u⟩
  have hv2 : v ∈ K₂ := mem_sdiff.mpr ⟨hv, fun hm => hnot (mem_filter.mp hm).2⟩
  have hK1_cl : ∀ x ∈ K₁, ∀ y ∈ Tᶜ, G.Adj x y → y ∈ K₁ := by
    intro x hx y hy hxy
    refine mem_filter.mpr ⟨hy, (mem_filter.mp hx).2.trans ?_⟩
    exact SimpleGraph.Adj.reachable ⟨mem_compl.mp (mem_filter.mp hx).1, mem_compl.mp hy, hxy⟩
  have hK2_cl : ∀ x ∈ K₂, ∀ y ∈ Tᶜ, G.Adj x y → y ∈ K₂ := by
    intro x hx y hy hxy
    refine mem_sdiff.mpr ⟨hy, fun hy1 => (mem_sdiff.mp hx).2 ?_⟩
    refine mem_filter.mpr ⟨(mem_sdiff.mp hx).1, (mem_filter.mp hy1).2.trans ?_⟩
    exact SimpleGraph.Adj.reachable ⟨mem_compl.mp hy, mem_compl.mp (mem_sdiff.mp hx).1, hxy.symm⟩
  have hsum : K₁.card + K₂.card = 61 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (HT.Reachable u ·) Tᶜ)
    change K₂.card + K₁.card = Tᶜ.card at h1
    have h2 := Finset.card_add_card_compl T
    simp only [Fintype.card_fin] at h2
    omega
  by_cases hle : K₁.card ≤ 30
  · exact hno_small K₁ ⟨u, hu1⟩ (Finset.filter_subset _ _) hK1_cl hle
  · exact hno_small K₂ ⟨v, hv2⟩ Finset.sdiff_subset hK2_cl (by omega)

/-- Two 2-colorings of a connected subgraph agree up to flipping colors on the connected set. -/
private lemma walk_two_color_rigid {n : ℕ} {H : SimpleGraph (Fin n)}
    (c₁ c₂ : H.Coloring (Fin 2)) {a b : Fin n} (w : H.Walk a b) :
    (c₁ a = c₂ a → c₁ b = c₂ b) ∧ (c₁ a ≠ c₂ a → c₁ b ≠ c₂ b) := by
  induction w with
  | nil => exact ⟨id, id⟩
  | cons hadj w' ih =>
    rename_i x y z
    have h1 : c₁ x ≠ c₁ y := c₁.valid hadj
    have h2 : c₂ x ≠ c₂ y := c₂.valid hadj
    have hstep1 : c₁ x = c₂ x → c₁ y = c₂ y := fun h => by
      have ha := (c₁ x).isLt; have hb := (c₁ y).isLt
      have hc := (c₂ x).isLt; have hd := (c₂ y).isLt
      have hne1 : (c₁ x).val ≠ (c₁ y).val := fun hv => h1 (Fin.ext hv)
      have hne2 : (c₂ x).val ≠ (c₂ y).val := fun hv => h2 (Fin.ext hv)
      have heq : (c₁ x).val = (c₂ x).val := congrArg Fin.val h
      exact Fin.ext (by omega)
    have hstep2 : c₁ x ≠ c₂ x → c₁ y ≠ c₂ y := fun h h' => by
      have ha := (c₁ x).isLt; have hb := (c₁ y).isLt
      have hc := (c₂ x).isLt; have hd := (c₂ y).isLt
      have hne1 : (c₁ x).val ≠ (c₁ y).val := fun hv => h1 (Fin.ext hv)
      have hne2 : (c₂ x).val ≠ (c₂ y).val := fun hv => h2 (Fin.ext hv)
      have heq : (c₁ y).val = (c₂ y).val := congrArg Fin.val h'
      exact h (Fin.ext (by omega))
    exact ⟨fun h => ih.1 (hstep1 h), fun h => ih.2 (hstep2 h)⟩

/-- **Order-65 `H = 0` Elimination**: No nonbipartite girth-≥ 6 graph on `Fin 65` with
`193` edges, `cap 64 ≤ 189`, and `Δ ≤ 6` (`∑ v, (G.degree v - 6) = 0`) exists. -/
private theorem no_order65_H_eq_zero (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (hnb : ¬ G.Colorable 2)
    (h193 : G.edgeFinset.card = 193) (h64 : cap 64 ≤ 189)
    (hH : ∑ v : Fin 65, (G.degree v - 6) = 0) : False := by
  classical
  have hdeg_le : ∀ v : Fin 65, G.degree v ≤ 6 := fun v => by
    have h0 := (Finset.sum_eq_zero_iff.mp hH) v (mem_univ v)
    omega
  have hdeg_sum : ∑ v : Fin 65, G.degree v = 386 := by
    have := SimpleGraph.sum_degrees_eq_twice_card_edges G
    omega
  have hdef_sum : ∑ v : Fin 65, (6 - G.degree v) = 4 := by
    have h1 : ∑ v : Fin 65, (G.degree v + (6 - G.degree v)) = ∑ _v : Fin 65, (6 : ℕ) :=
      Finset.sum_congr rfl fun v _ => by have := hdeg_le v; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
    simp only [smul_eq_mul] at h1
    omega
  have hdeg_ge5 : ∀ v : Fin 65, 5 ≤ G.degree v := by
    intro v
    by_contra hlt5
    have hU : (restrictOff G {v}).Colorable 2 :=
      delete_small_U_bipartite G hg hdeg_le hdef_sum {v} (by simp) (by simp; omega)
    obtain ⟨col⟩ := hU
    let A : Finset (Fin 65) := (Finset.univ.erase v).filter fun x => col x = 0
    let B : Finset (Fin 65) := (Finset.univ.erase v).filter fun x => col x = 1
    have hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
      intro x hx y hy hxy
      have hx' := mem_filter.mp hx; have hy' := mem_filter.mp hy
      have hH : (restrictOff G {v}).Adj x y :=
        ⟨by simp [(mem_erase.mp hx'.1).1], by simp [(mem_erase.mp hy'.1).1], hxy⟩
      exact col.valid hH (hx'.2.trans hy'.2.symm)
    have hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := by
      intro x hx y hy hxy
      have hx' := mem_filter.mp hx; have hy' := mem_filter.mp hy
      have hH : (restrictOff G {v}).Adj x y :=
        ⟨by simp [(mem_erase.mp hx'.1).1], by simp [(mem_erase.mp hy'.1).1], hxy⟩
      exact col.valid hH (hx'.2.trans hy'.2.symm)
    have hA_le : ∑ x ∈ A, G.degree x ≤ 189 := (indep_deg_sum_le G hg hnb hA_ind).trans h64
    have hB_le : ∑ x ∈ B, G.degree x ≤ 189 := (indep_deg_sum_le G hg hnb hB_ind).trans h64
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      have h0 := (mem_filter.mp hxA).2; have h1 := (mem_filter.mp hxB).2
      rw [h0] at h1; exact absurd h1 (by decide)
    have hAB_eq : A ∪ B = Finset.univ.erase v := by
      ext x
      simp only [A, B, mem_union, mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hlt := (col x).isLt
        rcases (by omega : (col x).val = 0 ∨ (col x).val = 1) with h0 | h1
        · exact Or.inl ⟨hx, Fin.ext h0⟩
        · exact Or.inr ⟨hx, Fin.ext h1⟩
    have hsum_all : G.degree v + (∑ x ∈ A, G.degree x) + (∑ x ∈ B, G.degree x) = 386 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun x : Fin 65 => G.degree x) (mem_univ v)
      rw [← hAB_eq, Finset.sum_union hAB_disj] at h1
      omega
    omega
  let T : Finset (Fin 65) := Finset.univ.filter fun v => G.degree v = 5
  have hT_deg5 : ∀ t ∈ T, G.degree t = 5 := fun t ht => (mem_filter.mp ht).2
  have hTc_deg6 : ∀ x ∈ Tᶜ, G.degree x = 6 := fun x hx => by
    have hne : G.degree x ≠ 5 := by simpa [T] using hx
    have := hdeg_ge5 x; have := hdeg_le x; omega
  have hT_card : T.card = 4 := by
    have h1 : ∑ v ∈ T, (6 - G.degree v) + ∑ v ∈ Tᶜ, (6 - G.degree v) = 4 := by
      rw [Finset.sum_add_sum_compl, hdef_sum]
    have h2 : ∑ v ∈ T, (6 - G.degree v) = T.card := by
      calc ∑ v ∈ T, (6 - G.degree v) = ∑ _v ∈ T, (1 : ℕ) :=
            Finset.sum_congr rfl fun t ht => by rw [hT_deg5 t ht]
        _ = T.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have h3 : ∑ v ∈ Tᶜ, (6 - G.degree v) = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hTc_deg6 x hx]; rfl
    omega
  have hconn := H0_T_compl_connected G hg T hT_card hT_deg5 hTc_deg6
  have hTc_card : Tᶜ.card = 61 := by
    have := Finset.card_add_card_compl T; simp only [Fintype.card_fin] at this; omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < Tᶜ.card)
  obtain ⟨U₀, hU0_sub, hU0_card⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ T.card)
  have hU0_col : (restrictOff G U₀).Colorable 2 :=
    delete_small_U_bipartite G hg hdeg_le hdef_sum U₀ (by omega) (by
      have h1 : ∑ u ∈ U₀, (6 - G.degree u) = U₀.card := by
        calc ∑ u ∈ U₀, (6 - G.degree u) = ∑ _u ∈ U₀, (1 : ℕ) :=
              Finset.sum_congr rfl fun u hu => by rw [hT_deg5 u (hU0_sub hu)]
          _ = U₀.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      omega)
  obtain ⟨cU0⟩ := hU0_col
  have hHT_le : ∀ U ⊆ T, restrictOff G T ≤ restrictOff G U := fun U hUT _ _ h =>
    ⟨fun h1 => h.1 (hUT h1), fun h2 => h.2.1 (hUT h2), h.2.2⟩
  let c₀ : (restrictOff G T).Coloring (Fin 2) := cU0.comp (SimpleGraph.Hom.ofLE (hHT_le U₀ hU0_sub))
  have hext : ∀ U ⊆ T, U.card = 2 →
      ∃ c : (restrictOff G U).Coloring (Fin 2), ∀ x ∈ Tᶜ, c x = c₀ x := by
    intro U hUT hUc
    have hcol : (restrictOff G U).Colorable 2 :=
      delete_small_U_bipartite G hg hdeg_le hdef_sum U (by omega) (by
        have h1 : ∑ u ∈ U, (6 - G.degree u) = U.card := by
          calc ∑ u ∈ U, (6 - G.degree u) = ∑ _u ∈ U, (1 : ℕ) :=
                Finset.sum_congr rfl fun u hu => by rw [hT_deg5 u (hUT hu)]
            _ = U.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        omega)
    obtain ⟨c⟩ := hcol
    let c' : (restrictOff G T).Coloring (Fin 2) := c.comp (SimpleGraph.Hom.ofLE (hHT_le U hUT))
    by_cases hagree : c u₀ = c₀ u₀
    · refine ⟨c, fun x hx => ?_⟩
      obtain ⟨w⟩ := hconn u₀ hu₀ x hx
      exact (walk_two_color_rigid c' c₀ w).1 hagree
    · let flip : Fin 2 → Fin 2 := fun a => ⟨1 - a.val, by omega⟩
      have hflip_inj : Function.Injective flip := fun a b h => by
        have hv := congrArg Fin.val h; simp only [flip] at hv
        exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
      let cf : (restrictOff G U).Coloring (Fin 2) :=
        SimpleGraph.Coloring.mk (fun x => flip (c x)) (fun h heq => c.valid h (hflip_inj heq))
      let cf' : (restrictOff G T).Coloring (Fin 2) := cf.comp (SimpleGraph.Hom.ofLE (hHT_le U hUT))
      have hagree_f : cf u₀ = c₀ u₀ := by
        have h1 := (c u₀).isLt; have h2 := (c₀ u₀).isLt
        have hne : (c u₀).val ≠ (c₀ u₀).val := fun hv => hagree (Fin.ext hv)
        apply Fin.ext
        change 1 - (c u₀).val = (c₀ u₀).val
        omega
      refine ⟨cf, fun x hx => ?_⟩
      obtain ⟨w⟩ := hconn u₀ hu₀ x hx
      exact (walk_two_color_rigid cf' c₀ w).1 hagree_f
  have hT_has_Tc_nbr : ∀ t ∈ T, ∃ x ∈ Tᶜ, G.Adj t x := by
    intro t ht
    by_contra hno
    push Not at hno
    have hsub : G.neighborFinset t ⊆ T.erase t := by
      intro z hz
      have htz := (G.mem_neighborFinset t z).mp hz
      refine mem_erase.mpr ⟨htz.ne.symm, ?_⟩
      by_contra hznot
      exact hno z (mem_compl.mpr hznot) htz
    have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem ht)
    rw [G.card_neighborFinset_eq_degree, hT_deg5 t ht, hT_card] at hle
    omega
  let flip2 (a : Fin 2) : Fin 2 := ⟨1 - a.val, by omega⟩
  let colG : Fin 65 → Fin 2 := fun v =>
    if hv : v ∈ T then flip2 (c₀ (hT_has_Tc_nbr v hv).choose) else c₀ v
  have hcol_forced : ∀ (U : Finset (Fin 65)), U ⊆ T →
      ∀ (c : (restrictOff G U).Coloring (Fin 2)), (∀ x ∈ Tᶜ, c x = c₀ x) →
      ∀ v : Fin 65, v ∉ U → c v = colG v := by
    intro U hUT c hc v hvU
    by_cases hvT : v ∈ T
    · simp only [colG, hvT, ↓reduceDIte]
      have hspec := (hT_has_Tc_nbr v hvT).choose_spec
      let x := (hT_has_Tc_nbr v hvT).choose
      have hxU : x ∉ U := fun h => mem_compl.mp hspec.1 (hUT h)
      have hadj : (restrictOff G U).Adj v x := ⟨hvU, hxU, hspec.2⟩
      have hne := c.valid hadj
      rw [hc x hspec.1] at hne
      have h1 := (c v).isLt; have h2 := (c₀ x).isLt
      have hnv : (c v).val ≠ (c₀ x).val := fun hv => hne (Fin.ext hv)
      apply Fin.ext
      change (c v).val = 1 - (c₀ x).val
      omega
    · simp only [colG, hvT, ↓reduceDIte]
      exact hc v (mem_compl.mpr hvT)
  apply hnb
  refine ⟨SimpleGraph.Coloring.mk colG ?_⟩
  intro u v huv
  by_cases huT : u ∈ T <;> by_cases hvT : v ∈ T
  · let U : Finset (Fin 65) := (T.erase u).erase v
    have hUT : U ⊆ T := (Finset.erase_subset v _).trans (Finset.erase_subset u T)
    have hUc : U.card = 2 := by
      have hv_mem : v ∈ T.erase u := mem_erase.mpr ⟨huv.ne.symm, hvT⟩
      rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem huT, hT_card]
    obtain ⟨c, hc⟩ := hext U hUT hUc
    have huU : u ∉ U := fun hm => (mem_erase.mp (mem_of_mem_erase hm)).1 rfl
    have hvU : v ∉ U := fun hm => (mem_erase.mp hm).1 rfl
    rw [← hcol_forced U hUT c hc u huU, ← hcol_forced U hUT c hc v hvU]
    exact c.valid ⟨huU, hvU, huv⟩
  · have h3 : (T.erase u).card = 3 := by rw [Finset.card_erase_of_mem huT, hT_card]
    obtain ⟨U, hUs, hUc⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ (T.erase u).card)
    have hUT : U ⊆ T := hUs.trans (Finset.erase_subset u T)
    obtain ⟨c, hc⟩ := hext U hUT hUc
    have huU : u ∉ U := fun hm => (mem_erase.mp (hUs hm)).1 rfl
    have hvU : v ∉ U := fun hm => hvT (hUT hm)
    rw [← hcol_forced U hUT c hc u huU, ← hcol_forced U hUT c hc v hvU]
    exact c.valid ⟨huU, hvU, huv⟩
  · have h3 : (T.erase v).card = 3 := by rw [Finset.card_erase_of_mem hvT, hT_card]
    obtain ⟨U, hUs, hUc⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ (T.erase v).card)
    have hUT : U ⊆ T := hUs.trans (Finset.erase_subset v T)
    obtain ⟨c, hc⟩ := hext U hUT hUc
    have huU : u ∉ U := fun hm => huT (hUT hm)
    have hvU : v ∉ U := fun hm => (mem_erase.mp (hUs hm)).1 rfl
    rw [← hcol_forced U hUT c hc u huU, ← hcol_forced U hUT c hc v hvU]
    exact c.valid ⟨huU, hvU, huv⟩
  · simp only [colG, huT, hvT, ↓reduceDIte]
    exact c₀.valid ⟨huT, hvT, huv⟩

private def chargeOK (a c p : ℤ) : Prop :=
  let L := max a 0
  let U : ℤ := if a < 0 then 1 else 0
  let f := c*(6*a+p-c+1)
  let B := p-L*(6-a)
  let C := U*p-c*L
  let D := c*(c-1)+U*c
  let E := c*(p+L)
  let F := p*p-(5-a)*L*L+L*p
  2*f ≤ 10*L + 3*D + 2*E + 10*(if 2 ≤ c then 1 else 0) ∧
  2*f ≤ 15*L + 3*D + 2*E ∧
  f ≤ 8*L + D + E - 2*(if a=1 then 1 else 0) + 2*(if 3 ≤ c then 1 else 0) ∧
  20*f ≤ 180*U + 135*L + 11*B - 92*C + 9*F ∧
  5*f ≤ 20*U + 65*L + 6*B - 15*C + F ∧
  5*f ≤ 109*L + 10*B - 7*C

private instance decCO (a c p : ℤ) : Decidable (chargeOK a c p) := by
  unfold chargeOK
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma charge_table : ∀ i : Fin 5, ∀ j : Fin 9, ∀ k : Fin 17,
    (k.val : ℤ) ≤ 2*(8-i.val-j.val : ℤ) → chargeOK ((i.val : ℤ)-2) j.val k.val := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private lemma charge_ok (a c p : ℤ) (ha : a ≤ 2) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hb : p ≤ 2*(6-a-c)) : chargeOK a c p := by
  by_cases hi : -2 ≤ a
  · have h := charge_table ⟨(a+2).toNat, by omega⟩ ⟨c.toNat,by omega⟩ ⟨p.toNat,by omega⟩
    simp only at h
    convert h (by omega) using 1 <;> omega
  have hn : c*(6*a+p-c+1) ≤ 0 := by
    rcases eq_or_lt_of_le hc with he | he
    · simp [← he]
    exact mul_nonpos_of_nonneg_of_nonpos hc (by omega)
  have he : 0 ≤ (p-4)*(p-5) := by
    by_cases h : p ≤ 4
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  unfold chargeOK
  simp only [max_eq_right (by omega : a ≤ 0), if_pos (by omega : a < 0),
    if_neg (by omega : a ≠ 1)]
  have he2 : (0:ℤ) ≤ (if 2 ≤ c then 1 else 0) := by split <;> omega
  have he3 : (0:ℤ) ≤ (if 3 ≤ c then 1 else 0) := by split <;> omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

set_option maxHeartbeats 2000000 in
private lemma combineCharges {H k P B C D E F f ones twos threes m : ℤ}
    (hH : 2 ≤ H) (hk : k ≤ H) (hk0 : 0 ≤ k) (hP : P = H+4)
    (hB : B = 0) (hC : C = 0) (hD : D ≤ k*(k-1)) (hE : E ≤ k*P) (hF : F ≤ P*P)
    (hf : 31*H - 3*k ≤ f) (ho : P = ones + 2*m) (ho0 : 0 ≤ ones)
    (ht : k ≤ 2 → twos ≤ 1) (hr : k ≤ 5 → threes ≤ 2)
    (r₁ : 2*f ≤ 10*P + 3*D + 2*E + 10*twos)
    (r₂ : 2*f ≤ 15*P + 3*D + 2*E)
    (r₃ : f ≤ 8*P + D + E - 2*ones + 2*threes)
    (r₄ : 20*f ≤ 180*k + 135*P + 11*B - 92*C + 9*F)
    (r₅ : 5*f ≤ 20*k + 65*P + 6*B - 15*C + F)
    (r₆ : 5*f ≤ 109*P + 10*B - 7*C) : False := by
  have hh : H ≤ 14 := by omega
  have hd : D ≤ H*(H-1) := by
    nlinarith only [hD, sub_nonneg.mpr hk, show 0 ≤ H-k from by omega,
      mul_nonneg (show 0 ≤ H-k from by omega) (show 0 ≤ H+k-1 from by omega)]
  have he : E ≤ H*P := hE.trans (mul_le_mul_of_nonneg_right hk (by omega))
  have hs : P*P = H*H+8*H+16 := by rw [hP]; ring
  have h6 : H ≤ 6 := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ H-7 from by omega)
      (show H-14 ≤ 0 from by omega)
    nlinarith only [hf,hk,r₅,hB,hC,hP,hF,hs,this,show 7 ≤ H from by omega]
  have hel : E ≤ H*(H+4) := by rwa [← hP]
  interval_cases H <;> norm_num at hd hel hs <;> omega

private lemma scarce (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (U c : Fin 65 → ℤ)
    (hu : ∀ x, U x = 0 ∨ U x = 1)
    (hc : ∀ x, c x = ∑ y ∈ G.neighborFinset x, U y) :
    (((∑ x, U x) ≤ 2) → (∑ x, if 2 ≤ c x then (1:ℤ) else 0) ≤ 1) ∧
    (((∑ x, U x) ≤ 5) → (∑ x, if 3 ≤ c x then (1:ℤ) else 0) ≤ 2) := by
  let T := univ.filter (fun x => U x = 1)
  let A := fun x => (G.neighborFinset x).filter (fun y => U y = 1)
  have he (x) : (if U x = 1 then (1:ℤ) else 0) = U x := by rcases hu x with h|h <;> simp [h]
  have hT : (T.card : ℤ) = ∑ x, U x := by
    simp [T,← sum_boole, he]
  have hA (x) : ((A x).card:ℤ) = c x := by
    simp [A,hc x,← sum_boole, he]
  have hs (x) : A x ⊆ T := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
  have hi {x y} (h : x ≠ y) : (A x ∩ A y).card ≤ 1 := by
    by_contra! hcon
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hcon
    simp only [A,mem_inter,mem_filter,G.mem_neighborFinset] at hi hj
    exact no_c4 hg hi.1.1 hi.2.1.symm hj.2.1 hj.1.1.symm h hij
  constructor
  · intro h
    rw [sum_boole]
    by_contra! hcon
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 <
      (univ.filter fun x => 2 ≤ c x).card by omega)
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    have := card_le_card (union_subset (hs x) (hs y))
    have := card_union_add_card_inter (A x) (A y)
    have := hi hxy
    have := hA x
    have := hA y
    omega
  · intro h
    rw [sum_boole]
    by_contra! hcon
    let B := univ.filter fun x => 3 ≤ c x
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by unfold B; omega)
    obtain ⟨y,hy,z,hz,hyz⟩ := Finset.one_lt_card.mp (show 1 < (B.erase x).card by
      rw [card_erase_of_mem hx]
      unfold B
      omega)
    obtain ⟨hyx,hy⟩ := mem_erase.mp hy
    obtain ⟨hzx,hz⟩ := mem_erase.mp hz
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    have h3 := (mem_filter.mp hz).2
    have := card_le_card (union_subset (hs x) (union_subset (hs y) (hs z)))
    have := card_union_add_card_inter (A x) (A y ∪ A z)
    have hb : (A x ∩ (A y ∪ A z)).card ≤ 2 := by
      rw [inter_union_distrib_left]
      exact (card_union_le _ _).trans (Nat.add_le_add (hi hyx.symm) (hi hzx.symm))
    have := card_union_add_card_inter (A y) (A z)
    have := hi hyz
    have := hA x
    have := hA y
    have := hA z
    omega

section MiddleBall
private abbrev Node65 := Fin 65

variable (G : SimpleGraph Node65) [DecidableRel G.Adj]

private def nbrSum (f : Node65 → ℤ) (x : Node65) : ℤ :=
  ∑ y ∈ G.neighborFinset x, f y

private lemma nbr_flip (f g : Node65 → ℤ) :
    ∑ x, f x * nbrSum G g x = ∑ x, nbrSum G f x * g x := by
  simp only [nbrSum, Finset.mul_sum, Finset.sum_mul]
  have he (x : Node65) : G.neighborFinset x = univ.filter (G.Adj x) := by
    ext y
    simp
  simp_rw [he, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    by_cases h : G.Adj y x
    · simp [h, h.symm]
    · have hnot : ¬ G.Adj x y := fun hxy => h hxy.symm
      simp [h,hnot]

private lemma nbr_total (f : Node65 → ℤ) :
    ∑ x, nbrSum G f x = ∑ x, (G.degree x : ℤ) * f x := by
  simpa [nbrSum] using nbr_flip G (fun _ => 1) f

private lemma ball_sum (hg : HasGirthAtLeastSix G) (f : Node65 → ℤ) (x : Node65) :
    nbrSum G (nbrSum G f) x = (∑ u ∈ Sv G x, f u) + ((G.degree x : ℤ)-1)*f x := by
  classical
  have hd : ((G.neighborFinset x : Set Node65)).PairwiseDisjoint
      (fun w => (G.neighborFinset w).erase x) := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint ((G.neighborFinset w₁).erase x) ((G.neighborFinset w₂).erase x)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [mem_coe, G.mem_neighborFinset] at hw₁ hw₂
    simp only [mem_erase, G.mem_neighborFinset] at hu₁ hu₂
    exact no_c4 hg hw₁ hu₁.2 hu₂.2.symm hw₂.symm hu₁.1.symm hne
  have ht (w) (hw : w ∈ G.neighborFinset x) :
      ∑ u ∈ (G.neighborFinset w).erase x, f u = nbrSum G f w - f x := by
    exact eq_sub_of_add_eq (sum_erase_add _ _ ((G.mem_neighborFinset w x).mpr
      ((G.mem_neighborFinset x w).mp hw).symm))
  rw [Sv, sum_insert (by simp), sum_biUnion hd, sum_congr rfl ht, sum_sub_distrib,
    sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  unfold nbrSum
  ring

private lemma kernel_cap (hg : HasGirthAtLeastSix G)
    (f g : Node65 → ℤ) (hf : ∀ x, 0 ≤ f x) (hG : ∀ x, 0 ≤ g x) :
    ∑ x, (nbrSum G f x * nbrSum G g x - ((G.degree x : ℤ)-1)*f x*g x +
      f x * nbrSum G g x) ≤ (∑ x, f x) * ∑ x, g x := by
  rw [sum_add_distrib, sum_sub_distrib, ← nbr_flip, sum_mul]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hdis : Disjoint (Sv G x) (G.neighborFinset x) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    exact Sv_indep G hg x x ((mem_Sv_iff G).mpr (Or.inl rfl)) y hy
      ((G.mem_neighborFinset x y).mp hy')
  have hh : (∑ u ∈ Sv G x, g u) + nbrSum G g x ≤ ∑ u, g u := by
    unfold nbrSum
    rw [← sum_union hdis]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => hG u
  rw [ball_sum G hg]
  linarith only [mul_le_mul_of_nonneg_left hh (hf x)]

private lemma high_charge (hg : HasGirthAtLeastSix G) (hnb : ¬ G.Colorable 2)
    (h64 : cap 64 ≤ 189) (hmin : ∀ v, 4 ≤ G.degree v)
    (a L U : Node65 → ℤ) (ha : ∀ v, a v = 6 - (G.degree v : ℤ))
    (hl : ∀ v, L v = max (a v) 0) (hu : ∀ v, U v = if a v < 0 then 1 else 0)
    (v : Node65) (hv : a v < 0) :
    30*(-a v) - 9 ≤ nbrSum G (fun y =>
      6*a y + nbrSum G L y - nbrSum G U y) v := by
  have hdeg := (Sv_deg_sum_le G hg hnb v).trans h64
  have hh : (∑ x ∈ Sv G v, (G.degree x : ℤ)) ≤ 189 := by exact_mod_cast hdeg
  have hsz : ((Sv G v).card : ℤ) = 1 + 5*(G.degree v:ℤ) - nbrSum G a v := by
    rw [Sv_card G hg, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    have hx : ∀ y ∈ G.neighborFinset v, ((G.degree y - 1 : ℕ):ℤ) = 5 - a y := by
      intro y _
      have := hmin y
      rw [ha y]
      omega
    rw [sum_congr rfl hx, sum_sub_distrib, sum_const, G.card_neighborFinset_eq_degree,
      nsmul_eq_mul]
    unfold nbrSum
    ring
  have hi : (∑ x ∈ Sv G v, (6-L x + U x)) + (-a v-1) ≤
      ∑ x ∈ Sv G v, (G.degree x:ℤ) := by
    have hm : v ∈ Sv G v := (mem_Sv_iff G).mpr (Or.inl rfl)
    rw [← add_sum_erase _ _ hm, ← add_sum_erase _ (fun x => (G.degree x:ℤ)) hm]
    have hrest := sum_le_sum (s := (Sv G v).erase v)
      (f := fun x => 6-L x + U x) (g := fun x => (G.degree x:ℤ)) (by
        intro x _
        rw [hl, hu, ha]
        split <;> omega)
    rw [hl v, hu v, if_pos hv, max_eq_right hv.le]
    linarith [ha v]
  rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at hi
  have hfun : nbrSum G (fun y => 6*a y + nbrSum G L y - nbrSum G U y) v =
     6*nbrSum G a v + nbrSum G (nbrSum G L) v - nbrSum G (nbrSum G U) v := by
    simp only [nbrSum, sum_sub_distrib, sum_add_distrib, Finset.mul_sum]
  rw [hfun, ball_sum G hg L, ball_sum G hg U, hl v, hu v, if_pos hv, max_eq_right hv.le]
  linarith only [ha v,hi,hh,hsz]

private lemma total_charge (hg : HasGirthAtLeastSix G) (hnb : ¬ G.Colorable 2)
    (h64 : cap 64 ≤ 189) (hmin : ∀ v, 4 ≤ G.degree v)
    (a L U c p : Node65 → ℤ) (ha : ∀ v, a v = 6 - (G.degree v : ℤ))
    (hl : ∀ v, L v = max (a v) 0) (hu : ∀ v, U v = if a v < 0 then 1 else 0)
    (hc : c = nbrSum G U) (hp : p = nbrSum G L) :
    31*(∑ x, max (-a x) 0) - 3*(∑ x, U x) ≤
      ∑ x, c x * (6*a x+p x-c x+1) := by
  let W := fun x => 6*a x + p x - c x
  have hpt (v : Node65) :
      30 * max (-a v) 0 - 9 * U v ≤ U v * nbrSum G W v := by
    by_cases h : a v < 0
    · rw [hu, if_pos h, max_eq_left (by omega : 0 ≤ -a v), mul_one, one_mul]
      unfold W
      rw [hp,hc]
      exact high_charge G hg hnb h64 hmin a L U ha hl hu v h
    · rw [hu, if_neg h, max_eq_right (by omega : -a v ≤ 0)]
      simp
  have hsum := sum_le_sum (s:=univ) (fun v _ => hpt v)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, nbr_flip, ← hc] at hsum
  have hdeg (x) : (G.degree x:ℤ)*U x = 6*U x + max (-a x) 0 := by
    rw [hu]
    have := ha x
    split <;> simp only [mul_zero,mul_one] <;> omega
  have ht := nbr_total G U
  rw [← hc, sum_congr rfl (fun x _ => hdeg x), sum_add_distrib, ← mul_sum] at ht
  change _ ≤ ∑ x, c x * (W x+1)
  simp_rw [mul_add, mul_one]
  rw [sum_add_distrib]
  linarith only [hsum,ht]

end MiddleBall
set_option maxHeartbeats 2000000 in
private theorem no_order65_H_ge_two (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (hnb : ¬ G.Colorable 2)
    (h193 : G.edgeFinset.card = 193) (h64 : cap 64 ≤ 189)
    (hmin : ∀ v : Fin 65, 4 ≤ G.degree v)
    (hH : 2 ≤ ∑ v : Fin 65, (G.degree v - 6)) : False := by
  let a := fun x => 6 - (G.degree x : ℤ)
  let L := fun x => max (a x) 0
  let U := fun x => if a x < 0 then (1:ℤ) else 0
  let c := nbrSum G U
  let p := nbrSum G L
  let B := fun x => p x-L x*(6-a x)
  let C := fun x => U x*p x-c x*L x
  let D := fun x => c x*(c x-1)+U x*c x
  let E := fun x => c x*(p x+L x)
  let F := fun x => p x*p x-(5-a x)*L x*L x+L x*p x
  let f := fun x => c x*(6*a x+p x-c x+1)
  have han (x) : a x ≤ 2 := by unfold a; have := hmin x; omega
  have hu (x) : U x = 0 ∨ U x = 1 := by unfold U; split <;> simp
  have hu0 (x) : 0 ≤ U x := by rcases hu x with h|h <;> omega
  have hl0 (x) : 0 ≤ L x := le_max_right _ _
  have hul (x) : U x * L x = 0 := by
    unfold U L
    split <;> rename_i h
    · simp [max_eq_right h.le]
    · simp
  have hpt (x) : chargeOK (a x) (c x) (p x) := by
    have hc : 0 ≤ c x := sum_nonneg (fun y _ => hu0 y)
    have hp : 0 ≤ p x := sum_nonneg (fun y _ => hl0 y)
    apply charge_ok _ _ _ (han x) hc hp
    have hb (y) : L y + 2 * U y ≤ 2 := by
      unfold L U
      have := han y
      split <;> omega
    have h := sum_le_sum (s:=G.neighborFinset x) (fun y _ => hb y)
    rw [sum_add_distrib, ← mul_sum, sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul] at h
    unfold c p nbrSum a
    linarith
  have hH' : 2 ≤ ∑ x, max (-a x) 0 := by
    have hh : (2:ℤ) ≤ ∑ x, ((G.degree x - 6 : ℕ):ℤ) := by exact_mod_cast hH
    apply hh.trans
    exact sum_le_sum (fun x _ => by unfold a; omega)
  have hk : ∑ x, U x ≤ ∑ x, max (-a x) 0 :=
    sum_le_sum (fun x _ => by unfold U; split <;> omega)
  have hP : ∑ x, L x = (∑ x, max (-a x) 0) + 4 := by
    have hd := G.sum_degrees_eq_twice_card_edges
    have hds : ∑ x, (G.degree x:ℤ) = 386 := by
      rw [← Nat.cast_sum, hd, h193]
      norm_num
    have h := sum_congr (s₁:=univ) rfl (fun x _ =>
      show L x = max (-a x) 0 + (6 - (G.degree x : ℤ)) from by unfold L a; omega)
    rw [h, sum_add_distrib, sum_sub_distrib, sum_const, hds]
    norm_num
  have hB : ∑ x, B x = 0 := by
    unfold B p
    rw [sum_sub_distrib, nbr_total, sub_eq_zero]
    exact sum_congr rfl fun x _ => by unfold a; ring
  have hC : ∑ x, C x = 0 := by
    unfold C p c
    rw [sum_sub_distrib, nbr_flip, sub_self]
  have hD : ∑ x, D x ≤ (∑ x, U x)*((∑ x, U x)-1) := by
    have h := kernel_cap G hg U U hu0 hu0
    have eq1 (x) : D x = (c x*c x-((G.degree x:ℤ)-1)*U x*U x+U x*c x) +
        ((G.degree x:ℤ)*U x - c x) - U x := by
      unfold D
      rcases hu x with h|h <;> rw [h] <;> ring
    rw [sum_congr rfl (fun x _ => eq1 x), sum_sub_distrib, sum_add_distrib,
      sum_sub_distrib, show ∑ x, c x = _ from nbr_total G U, sub_self, add_zero]
    unfold c
    linarith only [h]
  have hE : ∑ x, E x ≤ (∑ x, U x)*(∑ x, L x) := by
    have h := kernel_cap G hg L U hl0 hu0
    have eq1 (x) : E x = p x*c x-((G.degree x:ℤ)-1)*L x*U x+L x*c x := by
      unfold E
      rw [mul_assoc ((G.degree x:ℤ)-1), mul_comm (L x) (U x), hul]
      ring
    rw [sum_congr rfl (fun x _ => eq1 x), mul_comm (∑ x, U x)]
    exact h
  have hF : ∑ x, F x ≤ (∑ x, L x)*(∑ x, L x) := by
    have h := kernel_cap G hg L L hl0 hl0
    apply le_trans (b := ∑ x, (p x*p x-((G.degree x:ℤ)-1)*L x*L x+L x*p x)) _ h
    exact sum_le_sum (fun x _ => by unfold F a; ring_nf; exact le_rfl)
  have hf := total_charge G hg hnb h64 hmin a L U c p
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl
  have ho : ∑ x, L x = (∑ x, if a x = 1 then (1:ℤ) else 0) +
      2*(∑ x, if a x = 2 then (1:ℤ) else 0) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have := han x
    unfold L
    split_ifs <;> omega
  have hc := scarce G hg U c hu (fun _ => rfl)
  apply combineCharges hH' hk (sum_nonneg (fun x _ => hu0 x)) hP hB hC hD hE hF hf ho
    (sum_nonneg (by intro x _; split <;> omega)) hc.1 hc.2
  all_goals simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  · exact sum_le_sum (fun x _ => (hpt x).1)
  · exact sum_le_sum (fun x _ => (hpt x).2.1)
  · exact sum_le_sum (fun x _ => (hpt x).2.2.1)
  · exact sum_le_sum (fun x _ => (hpt x).2.2.2.1)
  · exact sum_le_sum (fun x _ => (hpt x).2.2.2.2.1)
  · exact sum_le_sum (fun x _ => (hpt x).2.2.2.2.2)

/-- Replace the line at infinity of PG(2,5) by four triples. -/
private def design (i : Fin 34) : Finset (Fin 31) :=
  match i.val with
  | 0 => {0, 5, 10, 15, 20, 25}
  | 1 => {1, 6, 11, 16, 21, 25}
  | 2 => {2, 7, 12, 17, 22, 25}
  | 3 => {3, 8, 13, 18, 23, 25}
  | 4 => {4, 9, 14, 19, 24, 25}
  | 5 => {0, 6, 12, 18, 24, 26}
  | 6 => {1, 7, 13, 19, 20, 26}
  | 7 => {2, 8, 14, 15, 21, 26}
  | 8 => {3, 9, 10, 16, 22, 26}
  | 9 => {4, 5, 11, 17, 23, 26}
  | 10 => {0, 7, 14, 16, 23, 27}
  | 11 => {1, 8, 10, 17, 24, 27}
  | 12 => {2, 9, 11, 18, 20, 27}
  | 13 => {3, 5, 12, 19, 21, 27}
  | 14 => {4, 6, 13, 15, 22, 27}
  | 15 => {0, 8, 11, 19, 22, 28}
  | 16 => {1, 9, 12, 15, 23, 28}
  | 17 => {2, 5, 13, 16, 24, 28}
  | 18 => {3, 6, 14, 17, 20, 28}
  | 19 => {4, 7, 10, 18, 21, 28}
  | 20 => {0, 9, 13, 17, 21, 29}
  | 21 => {1, 5, 14, 18, 22, 29}
  | 22 => {2, 6, 10, 19, 23, 29}
  | 23 => {3, 7, 11, 15, 24, 29}
  | 24 => {4, 8, 12, 16, 20, 29}
  | 25 => {0, 1, 2, 3, 4, 30}
  | 26 => {5, 6, 7, 8, 9, 30}
  | 27 => {10, 11, 12, 13, 14, 30}
  | 28 => {15, 16, 17, 18, 19, 30}
  | 29 => {20, 21, 22, 23, 24, 30}
  | 30 => {25, 26, 27}
  | 31 => {25, 28, 29}
  | 32 => {26, 28, 30}
  | _ => {27, 29, 30}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem design_lin : ∀ i j, i ≠ j → (design i ∩ design j).card ≤ 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem lower65 : 192 ≤ cap 65 := by
  have he : ∑ i, (design i).card = 192 := by decide +kernel
  exact he ▸ packing_score (n:=65) rfl design design_lin

/-- **Complete Order-65 `δ ≥ 4` Exclusion**: No nonbipartite girth-≥ 6 graph on `Fin 65` with
`193` edges, `cap 64 ≤ 189`, and minimum degree `≥ 4` exists (covering all `H = 0`, `H = 1`,
and `H ≥ 2`). -/
theorem no_order65_min_deg_four (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (hnb : ¬ G.Colorable 2)
    (h193 : G.edgeFinset.card = 193) (h64 : cap 64 ≤ 189)
    (hmin : ∀ v : Fin 65, 4 ≤ G.degree v) : False := by
  let Hval : ℕ := ∑ v : Fin 65, (G.degree v - 6)
  by_cases h0 : Hval = 0
  · exact no_order65_H_eq_zero G hg hnb h193 h64 h0
  · by_cases h1 : Hval = 1
    · exact no_order65_H_eq_one G hg hnb h193 h64 h1
    · exact no_order65_H_ge_two G hg hnb h193 h64 hmin (by omega)

/-- Under `cap 64 ≤ 189` and `cap 65 ≤ 192`, any nonbipartite girth-≥ 6 graph on `Fin 65` beating
`cap 65` descends (via `lower65`, `trim_to_193`, `no_order65_min_deg_four`, and vertex deletion)
to a nonbipartite girth-≥ 6 graph on `Fin 64` beating `cap 64`. -/
private theorem order65_descend_to_64 (G : SimpleGraph (Fin 65)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) (hnb : ¬ G.Colorable 2)
    (hbig : cap 65 < G.edgeFinset.card)
    (h64 : cap 64 ≤ 189) (h65 : cap 65 ≤ 192) :
    ∃ (G' : SimpleGraph (Fin 64)) (_ : DecidableRel G'.Adj),
      HasGirthAtLeastSix G' ∧ ¬ G'.Colorable 2 ∧ cap 64 < G'.edgeFinset.card ∧
      ∀ S : Finset (Fin 64), cutEdges G' S ≤ cap 63 := by
  classical
  have h192 : 192 ≤ cap 65 := lower65
  have h193 : 193 ≤ G.edgeFinset.card := by omega
  obtain ⟨G₁, inst1, hg1, hnb1, hcard1⟩ := trim_to_193 G hg hnb h193 h65
  have hex_small : ∃ v : Fin 65, G₁.degree v ≤ 3 := by
    by_contra hall
    push Not at hall
    exact no_order65_min_deg_four G₁ hg1 hnb1 hcard1 h64 (fun v => by have := hall v; omega)
  obtain ⟨v, hv⟩ := hex_small
  let emb : Fin 64 ↪ Fin 65 := Fin.succAboveEmb v
  let G₂ : SimpleGraph (Fin 64) := G₁.comap emb
  have hg2 : HasGirthAtLeastSix G₂ := by
    intro u w hw
    let fHom : G₂ →g G₁ := ⟨emb, fun h => h⟩
    have hlen := hg1 (emb u) (w.map fHom) (hw.map emb.injective)
    exact hlen.trans_eq (Walk.length_map fHom w)
  have hcard2 : 190 ≤ G₂.edgeFinset.card := by
    let mapEdge : Sym2 (Fin 64) → Sym2 (Fin 65) := Sym2.map emb
    have hinj : Function.Injective mapEdge := Sym2.map.injective emb.injective
    have himg : G₂.edgeFinset.image mapEdge = G₁.edgeFinset.filter (fun e => v ∉ e) := by
      ext e
      simp only [mem_image, SimpleGraph.mem_edgeFinset, mem_filter]
      constructor
      · rintro ⟨e', he', rfl⟩
        induction e' using Sym2.ind with
        | _ a b =>
          refine ⟨he', ?_⟩
          simp only [mapEdge, Sym2.map_mk, Sym2.mem_iff, not_or]
          exact ⟨(Fin.succAbove_ne v a).symm, (Fin.succAbove_ne v b).symm⟩
      · rintro ⟨he, hv_not⟩
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff, not_or] at hv_not
          obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hv_not.1)
          obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hv_not.2)
          exact ⟨s(a', b'), he, rfl⟩
    have hinc : (G₁.edgeFinset.filter (fun e => v ∈ e)).card = G₁.degree v := by
      rw [← G₁.card_incidenceFinset_eq_degree]
      congr 1
      ext e
      simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_incidenceFinset]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := G₁.edgeFinset) (p := fun e => v ∈ e)
    have hcard_eq : G₂.edgeFinset.card = (G₁.edgeFinset.filter (fun e => v ∉ e)).card := by
      rw [← himg, Finset.card_image_of_injective _ hinj]
    omega
  have hbig2 : cap 64 < G₂.edgeFinset.card := by omega
  have hnb2 : ¬ G₂.Colorable 2 := fun hcol => by
    have hle := colorable_two_edges_le_cap G₂ hg2 hcol
    omega
  exact ⟨G₂, inferInstance, hg2, hnb2, hbig2, cut_compression G₂ hg2 hnb2⟩

private theorem girth_of_test_local {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (test : ∀ k : Fin 3, ∀ f : Fin (k.val + 3) → Fin n, Function.Injective f →
      ∃ u v, ((u - v).val = 1 ∨ (v - u).val = 1) ∧ s(f u, f v) ∉ E) :
    HasGirthAtLeastSix (SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin n)))) := by
  let G := SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin n)))
  intro v w hw
  by_contra small
  have lo := hw.three_le_length
  let k : Fin 3 := ⟨w.length - 3, by omega⟩
  have hk : w.length = k.val + 3 := by dsimp [k]; omega
  have hc : SimpleGraph.cycleGraph (k.val + 3) ⊑ G :=
    (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < k.val + 3)).mpr ⟨v, w, hw, hk⟩
  obtain ⟨f, hf⟩ := SimpleGraph.isContained_iff_exists_le_comap.mp hc
  obtain ⟨u, v, hedge, absent⟩ := test k f f.injective
  exact absent (hf (SimpleGraph.cycleGraph_adj'.mpr hedge)).1

/-- A nonbipartite simple graph of girth at least six on `n > 0` vertices whose edge count exceeds
the bipartite packing bound `bound n`, satisfying cut compression on every vertex subset `S` and
excluding `n = 65` whenever `bound 64 ≤ 189` and `bound 65 ≤ 192`. -/
def H1 : Prop :=
  let pack (a b : ℕ) : Finset (Finset (Fin a)) → ℕ :=
    Nat.rec (fun _ => 0)
      (fun _ prev used =>
        (Finset.univ.filter (fun x : Finset (Fin a) =>
          ∀ y ∈ used, (x ∩ y).card ≤ 1)).sup (fun x => x.card + prev (insert x used))) b
  let bound (n : ℕ) := (Finset.range (n + 1)).sup (fun a => pack a (n - a) ∅)
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    0 < n ∧
    OMA.S_mo_99770.HasGirthAtLeastSix G ∧
    ¬ G.Colorable 2 ∧
    bound n < G.edgeFinset.card ∧
    (∀ S : Finset (Fin n), (∑ u ∈ S, (Sᶜ.filter (G.Adj u ·)).card) ≤ bound (n - 1)) ∧
    (bound 64 ≤ 189 → bound 65 ≤ 192 → n ≠ 65)

/-- The Alon-Hoory-Linial irregular Moore bound at projective-plane orders `n = 2(q^2 + q + 1)`:
every simple graph of girth at least six on `2(q^2 + q + 1)` vertices (`q ≥ 1`) has at most
`(q + 1)(q^2 + q + 1)` edges. -/
def H2 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin (2 * (q ^ 2 + q + 1)))),
    1 ≤ q → OMA.S_mo_99770.HasGirthAtLeastSix G →
    G.edgeSet.ncard ≤ (q + 1) * (q ^ 2 + q + 1)

/-- Forward reduction: `H1 → H2 → OMA.R_mo_99770_R1.H2`. -/
theorem main : H1 → H2 → OMA.R_mo_99770_R1.H2 := by
  intro h1 h2
  obtain ⟨n, G, instG, hn, hg, _, hbig, _, _⟩ := h1
  refine ⟨n, G.edgeFinset, decide_eq_true ⟨hn, ?_, ?_, ?_, Or.inl hbig⟩⟩
  · intro q hq1 hqn
    have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hmoore_le : ∀ {m : ℕ}, m = 2 * (q.val ^ 2 + q.val + 1) →
        ∀ (G' : SimpleGraph (Fin m)), HasGirthAtLeastSix G' →
        G'.edgeSet.ncard ≤ (q.val + 1) * (q.val ^ 2 + q.val + 1) := by
      intro m hm G' hg'
      subst hm
      exact h2 q.val G' hq1 hg'
    have hle := hmoore_le hqn G hg
    exact lt_of_lt_of_le hbig (hncard ▸ hle)
  · intro e he
    exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
  · exact shortCycleTest_of_girth G hg

/-- Unconditional reverse implication: every witness of `OMA.R_mo_99770_R1.H2` yields a witness of
`H1` (descending `n = 65` to `n = 64` whenever `cap 64 ≤ 189` and `cap 65 ≤ 192`). -/
theorem reverse : OMA.R_mo_99770_R1.H2 → H1 := by
  classical
  intro htarget
  obtain ⟨n, E, passed⟩ := htarget
  obtain ⟨hn, _, hloop, hshort, hbig⟩ := of_decide_eq_true passed
  have hlarge : cap n < E.card := by
    rcases hbig with old | special
    · exact old
    · obtain ⟨rfl, hedges, small64, code⟩ := of_decide_eq_true special
      have hup : cap 65 ≤ 192 :=
        MO65Cap.upper65 small64 (fun C => of_decide_eq_true code C (Finset.mem_univ C))
      omega
  let G : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin n)))
  have hg : HasGirthAtLeastSix G := girth_of_test_local E hshort
  have hedge_eq : @SimpleGraph.edgeFinset _ G G.fintypeEdgeSet = E := by
    ext e
    simp only [G, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
    exact ⟨And.left, fun h => ⟨h, hloop e h⟩⟩
  have hcap_lt : cap n < (@SimpleGraph.edgeFinset _ G G.fintypeEdgeSet).card := by
    rw [hedge_eq]
    exact hlarge
  have hnb : ¬ G.Colorable 2 := fun hcol => by
    have hle : (@SimpleGraph.edgeFinset _ G G.fintypeEdgeSet).card ≤ cap n :=
      colorable_two_edges_le_cap G hg hcol
    omega
  by_cases h65_case : cap 64 ≤ 189 ∧ cap 65 ≤ 192 ∧ n = 65
  · obtain ⟨h64, h65, rfl⟩ := h65_case
    obtain ⟨G', instG', hg', hnb', hbig', hcut'⟩ :=
      order65_descend_to_64 G hg hnb hcap_lt h64 h65
    exact ⟨64, G', instG', by omega, hg', hnb', hbig', hcut', fun _ _ => by omega⟩
  · refine ⟨n, G, inferInstance, hn, hg, hnb, hcap_lt, cut_compression G hg hnb, ?_⟩
    intro h64 h65 hne65
    exact h65_case ⟨h64, h65, hne65⟩

/-- Exact equivalence conditional on the Alon-Hoory-Linial irregular Moore bound `H2`. -/
theorem exact_equivalence_of_moore : H2 → (H1 ↔ OMA.R_mo_99770_R1.H2) :=
  fun h2 => ⟨fun h1 => main h1 h2, reverse⟩

end OMA.R_mo_99770_R1_H2_R1
