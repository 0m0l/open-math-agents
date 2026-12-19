import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3
import Mathlib

/-!
Erdős Odd-Cycle Transversal Conjecture in Triangle-Free Graphs (`OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3.H2`):
Erdős Max-Cut sparse bound (`|E| ≤ 2 n^2 / 25`), high-degree neighborhood cut (`Δ ≥ 8 n / 11`), and EFPS dense split.

-- Credit: @Dugongue, @dogaozden

Proves `OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3.H2` unconditionally for:
1. all sparse triangle-free graphs satisfying `25 * Nat.card {p : V × V // G.Adj p.1 p.2} ≤ 4 * |V| ^ 2`
   (`|E(G)| ≤ 2 |V|^2 / 25`, via Erdős's averaging Max-Cut bound finding `f : V → Bool` deleting at most
   `|E(G)| / 2 ≤ |V|^2 / 25` edges), and
2. all triangle-free graphs containing a high-degree vertex `∃ u, 8 * |V| ≤ 11 * deg(u)` (via the
   bipartition `(N(u), V \ N(u))`, where `N(u)` is independent by `G.CliqueFree 3` and `V \ N(u)` spans
   at most `|V \ N(u)|^2 / 2 ≤ (9 / 242) |V|^2 ≤ |V|^2 / 25` edges),
and splits remaining graphs into the Erdős–Faudree–Pach–Spencer dense theorem (`H1`, `|E(G)| ≥ |V|^2 / 5`)
and the intermediate density window `(2 / 25) |V|^2 < |E(G)| < (1 / 5) |V|^2` (`H2`).
-/

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3_H2_R1

-- Credit: @Dugongue, @dogaozden
private lemma walk_bool_parity {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → Bool) :
    let S : Finset (Sym2 V) :=
      G.edgeFinset.filter (fun e =>
        Sym2.lift ⟨fun a b => decide (f a = f b), fun a b => by simp [eq_comm]⟩ e)
    ∀ {u w : V} (p : (G.deleteEdges (S : Set (Sym2 V))).Walk u w),
      (f u = f w) ↔ Even p.length := by
  intro S u w p
  induction p with
  | nil => simp
  | @cons a b d hab q ih =>
    rw [SimpleGraph.Walk.length_cons]
    have hdel : G.Adj a b ∧ s(a, b) ∉ (S : Set (Sym2 V)) :=
      SimpleGraph.deleteEdges_adj.mp hab
    have hab_neq : f a ≠ f b := by
      intro heq
      apply hdel.2
      rw [Finset.mem_coe]
      simp only [S, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
        decide_eq_true_eq]
      exact ⟨hdel.1, heq⟩
    constructor
    · intro hfac
      have hfbc : f b ≠ f d := fun hbd => hab_neq (hfac.trans hbd.symm)
      have hnot_even : ¬ Even q.length := fun hev => hfbc (ih.mpr hev)
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hnot_even
      exact ⟨k + 1, by omega⟩
    · rintro ⟨k, hk⟩
      have hnot_even : ¬ Even q.length := by
        rintro ⟨m, hm⟩
        omega
      have hfbc : f b ≠ f d := fun hbd => hnot_even (ih.mp hbd)
      cases hfa : f a <;> cases hfb : f b <;> cases hfd : f d <;> simp_all

private lemma card_ordered_filter_eq_two_mul {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : V → V → Bool) (hq_symm : ∀ a b : V, q a b = q b a) :
    (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ q p.1 p.2 = true)).card =
      2 * (G.edgeFinset.filter (fun e => Sym2.lift ⟨q, hq_symm⟩ e = true)).card := by
  let OrdS : Finset (V × V) :=
    Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ q p.1 p.2 = true)
  let EdgeS : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e => Sym2.lift ⟨q, hq_symm⟩ e = true)
  have hmaps : ∀ p ∈ OrdS, s(p.1, p.2) ∈ EdgeS := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hadj, hq⟩
    exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, by simpa using hq⟩
  have hfib : ∀ e ∈ EdgeS,
      (OrdS.filter (fun p : V × V => s(p.1, p.2) = e)).card = 2 := by
    intro e he
    refine Sym2.ind (fun u w he' => ?_) e he
    rcases Finset.mem_filter.mp he' with ⟨huw_mem, hq_uw⟩
    have huw_adj : G.Adj u w := SimpleGraph.mem_edgeFinset.mp huw_mem
    have hq_uw' : q u w = true := by simpa using hq_uw
    have huw_ne : u ≠ w := G.ne_of_adj huw_adj
    have hset_eq : OrdS.filter (fun p : V × V => s(p.1, p.2) = s(u, w)) =
        {(u, w), (w, u)} := by
      ext ⟨a, b⟩
      simp only [OrdS, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hpair⟩
        exact hpair
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨huw_adj, hq_uw'⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨huw_adj.symm, (hq_symm a b).trans hq_uw'⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset_eq, Finset.card_insert_of_notMem, Finset.card_singleton]
    intro hmem
    exact huw_ne (congrArg Prod.fst (Finset.mem_singleton.mp hmem))
  calc
    OrdS.card = ∑ _p ∈ OrdS, 1 := Finset.card_eq_sum_ones OrdS
    _ = ∑ e ∈ EdgeS, ∑ _p ∈ OrdS.filter (fun p : V × V => s(p.1, p.2) = e), 1 :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ e ∈ EdgeS, (OrdS.filter (fun p : V × V => s(p.1, p.2) = e)).card := by
        refine Finset.sum_congr rfl fun e _ => (Finset.card_eq_sum_ones _).symm
    _ = ∑ _e ∈ EdgeS, 2 := Finset.sum_congr rfl hfib
    _ = 2 * EdgeS.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma natCard_ordered_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card {p : V × V // G.Adj p.1 p.2} = 2 * G.edgeFinset.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have htrue := card_ordered_filter_eq_two_mul G (fun _ _ => true) (fun _ _ => rfl)
  have h1 : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)) =
      Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ true = true) := by
    ext p
    simp
  have h2 : G.edgeFinset.filter
      (fun e => Sym2.lift ⟨fun _ _ : V => true, fun _ _ => rfl⟩ e = true) = G.edgeFinset := by
    ext e
    refine Sym2.ind (fun u w => ?_) e
    simp
  rw [h1, htrue, h2]

private lemma natCard_neighbors {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Nat.card {w : V // G.Adj u w} = (G.neighborFinset u).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma sparse_max_cut_aux {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsparse : 25 * Nat.card {p : V × V // G.Adj p.1 p.2} ≤ 4 * (Fintype.card V) ^ 2) :
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length := by
  let bad : (V → Bool) → Finset (Sym2 V) := fun f =>
    G.edgeFinset.filter (fun e =>
      Sym2.lift ⟨fun a b => decide (f a = f b), fun a b => by simp [eq_comm]⟩ e)
  have hedge_half : ∀ e ∈ G.edgeFinset,
      2 * (Finset.univ.filter (fun f : V → Bool =>
        Sym2.lift ⟨fun a b => decide (f a = f b), fun a b => by simp [eq_comm]⟩ e = true)).card =
        Fintype.card (V → Bool) := by
    intro e he
    refine Sym2.ind (fun u w he' => ?_) e he
    have huw_ne : u ≠ w := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he')
    have hsimp : (Finset.univ.filter (fun f : V → Bool =>
        Sym2.lift ⟨fun a b => decide (f a = f b), fun a b => by simp [eq_comm]⟩ s(u, w) = true)) =
        Finset.univ.filter (fun f : V → Bool => f u = f w) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.lift_mk, decide_eq_true_eq]
    rw [hsimp]
    let Same : Finset (V → Bool) := Finset.univ.filter (fun f : V → Bool => f u = f w)
    let Diff : Finset (V → Bool) := Finset.univ.filter (fun f : V → Bool => ¬ f u = f w)
    let τ : (V → Bool) → (V → Bool) := fun f x => if x = u then !f x else f x
    have hτ_inv : ∀ f : V → Bool, τ (τ f) = f := by
      intro f
      funext x
      dsimp only [τ]
      by_cases hx : x = u <;> simp [hx]
    have hτ_inj : Set.InjOn τ Same := by
      intro f₁ _ f₂ _ h12
      have h := congrArg τ h12
      rwa [hτ_inv, hτ_inv] at h
    have himg : Same.image τ = Diff := by
      ext g
      simp only [Same, Diff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f, hfuw, rfl⟩
        dsimp only [τ]
        rw [if_pos rfl, if_neg huw_ne.symm, hfuw]
        cases f w <;> decide
      · intro hguw
        refine ⟨τ g, ?_, hτ_inv g⟩
        dsimp only [τ]
        rw [if_pos rfl, if_neg huw_ne.symm]
        cases hgu : g u <;> cases hgw : g w <;> simp_all
    have hsame_eq_diff : Same.card = Diff.card := by
      rw [← himg, Finset.card_image_of_injOn hτ_inj]
    have hdisj : Disjoint Same Diff :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : Same ∪ Diff = Finset.univ := by
      ext f
      simp only [Same, Diff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hf : f u = f w <;> simp [hf]
    have htot : Same.card + Diff.card = Fintype.card (V → Bool) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    change 2 * Same.card = Fintype.card (V → Bool)
    omega
  have hdouble : 2 * (∑ f : V → Bool, (bad f).card) =
      G.edgeFinset.card * Fintype.card (V → Bool) := by
    have hswap : (∑ f : V → Bool, (bad f).card) =
        ∑ e ∈ G.edgeFinset, (Finset.univ.filter (fun f : V → Bool =>
          Sym2.lift ⟨fun a b => decide (f a = f b), fun a b => by simp [eq_comm]⟩ e = true)).card := by
      simp_rw [bad, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum, Finset.sum_congr rfl hedge_half, Finset.sum_const, smul_eq_mul]
  have hne_univ : (Finset.univ : Finset (V → Bool)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨f₀, _, hf₀_min⟩ := Finset.exists_min_image Finset.univ (fun f => (bad f).card) hne_univ
  have hsum_ge : Fintype.card (V → Bool) * (bad f₀).card ≤ ∑ f : V → Bool, (bad f).card := by
    calc
      Fintype.card (V → Bool) * (bad f₀).card
        = ∑ _f : V → Bool, (bad f₀).card := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ f : V → Bool, (bad f).card :=
            Finset.sum_le_sum fun f hf => hf₀_min f hf
  have hcard_pos : 0 < Fintype.card (V → Bool) := Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  have hmin_le : 2 * (bad f₀).card ≤ G.edgeFinset.card := by
    apply Nat.le_of_mul_le_mul_left _ hcard_pos
    nlinarith
  have hord := natCard_ordered_edges G
  have h25_nat : 25 * (bad f₀).card ≤ (Fintype.card V) ^ 2 := by omega
  have h25_real : (25 : ℝ) * ((bad f₀).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast h25_nat
  refine ⟨bad f₀, by linarith, ?_⟩
  intro v c _hc
  exact (walk_bool_parity G f₀ c).mp rfl

private lemma high_degree_cut_aux {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (u : V) (hu_deg : 8 * Fintype.card V ≤ 11 * Nat.card {w : V // G.Adj u w}) :
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length := by
  let f : V → Bool := fun x => decide (G.Adj u x)
  let S : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e =>
      Sym2.lift ⟨fun a b => decide (f a = f b), fun a b => by simp [eq_comm]⟩ e)
  have hno_tri : ∀ x y : V, G.Adj u x → G.Adj u y → G.Adj x y → False := by
    intro x y hux huy hxy
    have hux_ne : u ≠ x := G.ne_of_adj hux
    have huy_ne : u ≠ y := G.ne_of_adj huy
    have hxy_ne : x ≠ y := G.ne_of_adj hxy
    let t : Finset V := {u, x, y}
    have ht_clique : G.IsClique (t : Set V) := by
      intro a ha b hb hab
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hux
      · exact huy
      · exact hux.symm
      · exact absurd rfl hab
      · exact hxy
      · exact huy.symm
      · exact hxy.symm
      · exact absurd rfl hab
    have ht_card : t.card = 3 := by
      dsimp only [t]
      have hm2 : x ∉ ({y} : Finset V) := fun h => hxy_ne (Finset.mem_singleton.mp h)
      have hm1 : u ∉ ({x, y} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact hux_ne rfl
        · exact huy_ne rfl
      rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2, Finset.card_singleton]
    exact hcf t ⟨ht_clique, ht_card⟩
  let B : Finset V := Finset.univ.filter (fun x : V => ¬ G.Adj u x)
  let OrdBad : Finset (V × V) :=
    Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ decide (f p.1 = f p.2) = true)
  have hOrd_eq : OrdBad.card = 2 * S.card :=
    card_ordered_filter_eq_two_mul G (fun a b => decide (f a = f b)) (fun a b => by simp [eq_comm])
  have hOrd_sub : OrdBad ⊆ B ×ˢ B := by
    intro ⟨x, y⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨_, hxy, hfxy⟩
    have hf_eq : decide (G.Adj u x) = decide (G.Adj u y) := by
      simpa only [f, decide_eq_true_eq] using hfxy
    have hnot_ux : ¬ G.Adj u x := by
      intro hux
      have huy : G.Adj u y := of_decide_eq_true (hf_eq.symm.trans (decide_eq_true hux))
      exact hno_tri x y hux huy hxy
    have hnot_uy : ¬ G.Adj u y := by
      intro huy
      have hux : G.Adj u x := of_decide_eq_true (hf_eq.trans (decide_eq_true huy))
      exact hno_tri x y hux huy hxy
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnot_ux⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ y, hnot_uy⟩⟩
  have h2S_le : 2 * S.card ≤ B.card * B.card := by
    rw [← hOrd_eq, ← Finset.card_product]
    exact Finset.card_le_card hOrd_sub
  let A : Finset V := Finset.univ.filter (fun x : V => G.Adj u x)
  have hA_card : Nat.card {w : V // G.Adj u w} = A.card := by
    rw [natCard_neighbors G u]
    congr 1
    ext w
    simp [A, SimpleGraph.mem_neighborFinset]
  have hAB_disj : Disjoint A B :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hAB_union : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : G.Adj u x <;> simp [hx]
  have hAB_sum : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_univ]
  have h11B : 11 * B.card ≤ 3 * Fintype.card V := by omega
  have hsq : (11 * B.card) * (11 * B.card) ≤ (3 * Fintype.card V) * (3 * Fintype.card V) :=
    Nat.mul_le_mul h11B h11B
  have h25_nat : 25 * S.card ≤ (Fintype.card V) ^ 2 := by nlinarith
  have h25_real : (25 : ℝ) * (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast h25_nat
  refine ⟨S, by linarith, ?_⟩
  intro v c _hc
  exact (walk_bool_parity G f c).mp rfl

/-- Erdős–Faudree–Pach–Spencer (1988): every triangle-free non-bipartite graph with `|E(G)| ≥ |V|^2 / 5` (and bounded max degree) has an odd-cycle transversal of size `≤ |V|^2 / 25`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 → ¬ G.Colorable 2 →
    4 * (Fintype.card V) ^ 2 < 25 * Nat.card {p : V × V // G.Adj p.1 p.2} →
    (∀ u : V, 11 * Nat.card {w : V // G.Adj u w} < 8 * Fintype.card V) →
    2 * (Fintype.card V) ^ 2 ≤ 5 * Nat.card {p : V × V // G.Adj p.1 p.2} →
      ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
        ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
          c.IsCycle → Even c.length

/-- Erdős Pentagon Conjecture in the intermediate density window `(2 / 25) |V|^2 < |E(G)| < (1 / 5) |V|^2` with max degree `< (8 / 11) |V|`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 → ¬ G.Colorable 2 →
    4 * (Fintype.card V) ^ 2 < 25 * Nat.card {p : V × V // G.Adj p.1 p.2} →
    (∀ u : V, 11 * Nat.card {w : V // G.Adj u w} < 8 * Fintype.card V) →
    5 * Nat.card {p : V × V // G.Adj p.1 p.2} < 2 * (Fintype.card V) ^ 2 →
      ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
        ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
          c.IsCycle → Even c.length

theorem main :
    H1 → H2 → OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3.H2 := by
  intro h1 h2 V _ G hcf hnbip
  by_cases hsparse : 25 * Nat.card {p : V × V // G.Adj p.1 p.2} ≤ 4 * (Fintype.card V) ^ 2
  · classical
    exact sparse_max_cut_aux G hsparse
  · by_cases hdeg : ∃ u : V, 8 * Fintype.card V ≤ 11 * Nat.card {w : V // G.Adj u w}
    · obtain ⟨u, hu⟩ := hdeg
      classical
      exact high_degree_cut_aux G hcf u hu
    · have hdeg_lt : ∀ u : V, 11 * Nat.card {w : V // G.Adj u w} < 8 * Fintype.card V :=
        fun u => Nat.lt_of_not_ge (fun hle => hdeg ⟨u, hle⟩)
      by_cases hdense : 2 * (Fintype.card V) ^ 2 ≤ 5 * Nat.card {p : V × V // G.Adj p.1 p.2}
      · exact h1 V G hcf hnbip (by omega) hdeg_lt hdense
      · exact h2 V G hcf hnbip (by omega) hdeg_lt (by omega)

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3_H2_R1
