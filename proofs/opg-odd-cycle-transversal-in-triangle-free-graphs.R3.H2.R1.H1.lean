-- Credit: @longvvy
import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3_H2_R1
import Mathlib

/-!
# Dense triangle-free graphs: odd-cycle transversal `≤ |V|^2 / 25`

Step `opg-odd-cycle-transversal-in-triangle-free-graphs.R3.H2.R1.H1`.

Let `G` be triangle-free on `n` vertices with `e` edges, `M = 2e` ordered adjacent pairs, and
degrees `d(x)`. For a vertex `v`, colour `x` by whether `x ∈ N(v)`. Since `N(v)` is independent
(no triangles), the monochromatic edges are exactly the edges inside `V \ N(v)`, and every other
edge has exactly one endpoint in `N(v)`. Hence the number of deleted edges is
`e - T(v)` with `T(v) = ∑_{x ∈ N(v)} d(x)`.

Averaging (Erdős–Faudree–Pach–Spencer): `∑_v T(v) = ∑_x d(x)^2 ≥ (2e)^2 / n` by Cauchy–Schwarz,
so some `v` has `n^2 T(v) ≥ M^2`, giving at most `e - 4e^2/n^2` deleted edges. Finally
`n^2 (e - 4 e^2 / n^2) ≤ n^4 / 25` follows from `(5M - 2n^2)(10M - n^2) ≥ 0`, valid since
`5M ≥ 2n^2`. Deleting the monochromatic edges of a `Bool` colouring makes all cycles even.
-/

namespace OMA.OCTDenseH1Proof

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

/-- Cardinality of a filter of ordered pairs as a double indicator sum. -/
private lemma card_filter_pairs {V : Type} [Fintype V] (P : V → V → Prop)
    [DecidablePred (fun p : V × V => P p.1 p.2)] [∀ x y, Decidable (P x y)] :
    (Finset.univ.filter (fun p : V × V => P p.1 p.2)).card =
      ∑ x, ∑ y, (if P x y then 1 else 0) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]

end OMA.OCTDenseH1Proof

open OMA.OCTDenseH1Proof in
theorem OMA.solution :
    OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3_H2_R1.H1 := by
  intro V _ G hcf _hnbip hsparse _hdeg hdense
  classical
  have hno_tri : ∀ x y z : V, G.Adj x y → G.Adj x z → G.Adj y z → False := by
    intro x y z hxy hxz hyz
    exact hcf {x, y, z} ((SimpleGraph.is3Clique_triple_iff).mpr ⟨hxy, hxz, hyz⟩)
  -- adjacency indicator, degrees, neighbourhood degree sums
  let a : V → V → ℕ := fun x y => if G.Adj x y then 1 else 0
  have ha_symm : ∀ x y, a x y = a y x := by
    intro x y
    simp only [a, G.adj_comm]
  let d : V → ℕ := fun x => ∑ y, a x y
  let T : V → ℕ := fun v => ∑ x, a v x * d x
  have hMsum : Nat.card {p : V × V // G.Adj p.1 p.2} = ∑ x, d x := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_filter_pairs (fun x y => G.Adj x y)
  have hTsum : ∑ v, T v = ∑ x, d x ^ 2 := by
    calc ∑ v, T v = ∑ v, ∑ x, a v x * d x := rfl
      _ = ∑ x, ∑ v, a v x * d x := Finset.sum_comm
      _ = ∑ x, (∑ v, a v x) * d x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ x, d x ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have : ∑ v, a v x = d x := Finset.sum_congr rfl fun v _ => ha_symm v x
          rw [this, sq]
  have hCS : (∑ x, d x) ^ 2 ≤ Fintype.card V * ∑ x, d x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := d)
    simpa [Finset.card_univ] using this
  rcases isEmpty_or_nonempty V with hV | hV
  · exfalso
    have h0 : Nat.card {p : V × V // G.Adj p.1 p.2} = 0 := by
      rw [hMsum]; simp
    rw [h0] at hsparse
    omega
  obtain ⟨v0, -, hv0⟩ := Finset.exists_max_image Finset.univ T Finset.univ_nonempty
  have hsumT : ∑ v, T v ≤ Fintype.card V * T v0 := by
    calc ∑ v, T v ≤ ∑ _v : V, T v0 := Finset.sum_le_sum fun v _ => hv0 v (Finset.mem_univ v)
      _ = Fintype.card V * T v0 := by simp [Finset.sum_const, Finset.card_univ]
  -- the colouring by membership in `N(v0)`
  let f : V → Bool := fun x => decide (G.Adj v0 x)
  let S : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e =>
      Sym2.lift ⟨fun a b => decide (f a = f b), fun a b => by simp [eq_comm]⟩ e)
  have hS2 : (Finset.univ.filter
      (fun p : V × V => G.Adj p.1 p.2 ∧ decide (f p.1 = f p.2) = true)).card = 2 * S.card :=
    card_ordered_filter_eq_two_mul G (fun a b => decide (f a = f b))
      (fun a b => by simp [eq_comm])
  have hBad : (Finset.univ.filter
      (fun p : V × V => G.Adj p.1 p.2 ∧ decide (f p.1 = f p.2) = true)).card =
      ∑ x, ∑ y, (if G.Adj x y ∧ decide (f x = f y) = true then 1 else 0) :=
    card_filter_pairs (fun x y => G.Adj x y ∧ decide (f x = f y) = true)
  have hpt : ∀ x y : V, a x y =
      (if G.Adj x y ∧ decide (f x = f y) = true then 1 else 0) + a x y * a v0 x +
        a x y * a v0 y := by
    intro x y
    by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj v0 x <;> by_cases h3 : G.Adj v0 y <;>
      first
      | exact (hno_tri v0 x y h2 h3 h1).elim
      | simp [a, f, h1, h2, h3]
  have hX : ∑ x, ∑ y, a x y * a v0 x = T v0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, mul_comm]
  have hY : ∑ x, ∑ y, a x y * a v0 y = T v0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun x _ => ha_symm x y
  have hsplit : ∑ x, d x = 2 * S.card + 2 * T v0 := by
    have : ∑ x, d x = ∑ x, ∑ y,
        ((if G.Adj x y ∧ decide (f x = f y) = true then 1 else 0) + a x y * a v0 x +
          a x y * a v0 y) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hpt x y
    rw [this]
    simp only [Finset.sum_add_distrib]
    rw [hX, hY, ← hBad, hS2]
    ring
  -- arithmetic
  set n := Fintype.card V with hn
  set M := Nat.card {p : V × V // G.Adj p.1 p.2} with hM
  set s := S.card with hs
  set t := T v0 with ht
  have hMeq : M = 2 * s + 2 * t := by rw [hMsum, hsplit]
  have hkey : M ^ 2 ≤ n ^ 2 * t := by
    have h1 : M ^ 2 ≤ n * ∑ x, d x ^ 2 := by rw [hMsum]; exact hCS
    rw [← hTsum] at h1
    calc M ^ 2 ≤ n * (n * t) := h1.trans (Nat.mul_le_mul_left n hsumT)
      _ = n ^ 2 * t := by ring
  have hnpos : 0 < n := Fintype.card_pos
  have hzM : (M : ℤ) = 2 * s + 2 * t := by exact_mod_cast hMeq
  have hzkey : (M : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 * t := by exact_mod_cast hkey
  have hzdense : 2 * (n : ℤ) ^ 2 ≤ 5 * M := by exact_mod_cast hdense
  have hprod : 0 ≤ (5 * (M : ℤ) - 2 * n ^ 2) * (10 * M - n ^ 2) := by
    apply mul_nonneg <;> nlinarith
  have hz : (n : ℤ) ^ 2 * (25 * s) ≤ (n : ℤ) ^ 2 * n ^ 2 := by
    nlinarith
  have hz' : (25 * s : ℤ) ≤ (n : ℤ) ^ 2 :=
    le_of_mul_le_mul_left hz (by positivity)
  have hnat : 25 * s ≤ n ^ 2 := by exact_mod_cast hz'
  refine ⟨S, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 25)]
    have : ((25 * s : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this
    linarith
  · intro v c _hc
    exact (walk_bool_parity G f c).mp rfl
