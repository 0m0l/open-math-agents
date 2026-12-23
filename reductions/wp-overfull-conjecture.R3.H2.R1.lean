import OMAReductions.R_wp_overfull_conjecture_R3

/-!
The forward Overfull Conjecture for `n < 2 ^ 99` (step `R3.H2`) reduced to its base level
`Δ = ⌊n/3⌋ + 1`, assuming Edmonds' matching polytope theorem.

* `H1`: Edmonds' theorem at the point `1_E/Δ` (a known theorem, not formalised in Mathlib): if
  every odd set `S` has `2 e(S) ≤ Δ (|S| - 1)`, then `G` has a fractional edge colouring by
  matchings with every edge of weight `1/Δ`.
* `H2`: the forward Overfull Conjecture at the single level `Δ = ⌊n/3⌋ + 1` (open).
* `main`: `H1 → H2 → R3.H2`, proved here. The proof is Theorem P (the Peeling Property) and its
  Corollary P1: if `n ≤ 3Δ - 4` and every odd set has non-negative slack
  `t(S) = Δ (|S| - 1)/2 - e(S)`, a matching drawn from the Edmonds distribution peels `G` with
  positive probability (`P(not peel) < C_Δ / Δ ≤ 1`, `C_Δ ∈ {3, 5, 6}`): it covers every vertex of
  degree `Δ` and `G - M` has maximum degree `Δ - 1` and non-negative slacks at level `Δ - 1`.
  Peeling down from `Δ` to `⌊n/3⌋ + 1` shows that OC at level `⌊n/3⌋ + 1` implies OC at every
  level `Δ > n/3`. The site's notions are bridged both ways: `Δ`-edge-colourings are matchings
  covering the edges (colourings of the line graph), and an overfull subgraph `S` with
  `Δ(S) = Δ(G)` is the same as an odd vertex set of negative slack (`S` has odd order by the
  handshake lemma; conversely the subgraph induced on such a set is overfull with `Δ(S) = Δ`).
  Vizing's theorem is not used: `H2` is stated as: not `Δ`-edge-colourable implies a
  `Δ`-overfull subgraph.

The definitions of the proof are local `let`s of `main` (a reduction declares only `H1`, `H2`).
The proof does not use `H1` beyond producing the distribution on matchings, and does not use
the hypothesis `n < 2 ^ 99`.
-/

namespace OMA.R_wp_overfull_conjecture_R3_H2_R1

open Classical in
/-- **Edmonds' matching polytope theorem at the point `1_E / Δ`** (a known theorem: Edmonds 1965;
Schrijver, *Combinatorial Optimization*, Cor. 25.1a). If `Δ(G) ≥ 1` and every odd vertex set `S`
spans at most `Δ (|S| - 1) / 2` edges (counted below as ordered pairs: `2 e(S) ≤ Δ (|S| - 1)`),
then `G` has a fractional edge colouring by matchings in which every edge has total weight `1/Δ`:
finitely many matchings `M i` of `G` (subgraphs in which every vertex has at most one neighbour)
with weights `w i ≥ 0` summing to `1`, every edge `uv` of `G` lying in matchings of total weight
`1/Δ`. (The point `x = 1_E/Δ` satisfies the degree and odd-set constraints, so it lies in the
matching polytope, whose vertices are integral; `x` is rational, so the convex coefficients can
be taken rational.) -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], 0 < G.maxDegree →
    (∀ S : Finset V, Odd S.card →
      ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card ≤ G.maxDegree * (S.card - 1)) →
    ∃ (k : ℕ) (M : Fin k → SimpleGraph V) (w : Fin k → ℚ),
      (∀ i, M i ≤ G ∧ ∀ u v v', (M i).Adj u v → (M i).Adj u v' → v = v') ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ u v, G.Adj u v →
        ∑ i ∈ Finset.univ.filter (fun i => (M i).Adj u v), w i = 1 / (G.maxDegree : ℚ)

/-- **The Overfull Conjecture at the base level `Δ = ⌊n/3⌋ + 1`** (open), for `n < 2^99`: a graph
on `n` vertices with `Δ(G) = ⌊n/3⌋ + 1` that is not `Δ`-edge-colourable (its line graph is not
`Δ`-colourable) has an overfull subgraph `S` with `Δ(S) = Δ(G)`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V < 2 ^ 99 →
    G.maxDegree = Fintype.card V / 3 + 1 →
    ¬ G.lineGraph.Colorable G.maxDegree →
    ∃ S : G.Subgraph, OMA.S_wp_overfull_conjecture.IsOverfull S ∧
      OMA.S_wp_overfull_conjecture.subMaxDegree S = G.maxDegree

open Finset

set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → OMA.R_wp_overfull_conjecture_R3.H2 := by
  intro h1 h2 V _ G₀ inst₀ hn₀ hdeg₀ hc₀
  classical
  obtain rfl : inst₀ = fun a b => Classical.propDecidable (G₀.Adj a b) := Subsingleton.elim _ _
  -- ### Definitions (DRAFT-ROUTE2 §1, DRAFT-GAPC §2.7), as local `let`s
  -- `nb H v X = d_H(v, X)`
  let nb : SimpleGraph V → V → Finset V → ℕ := fun H v X => (X.filter (H.Adj v)).card
  -- `ecross H X Y = Σ_{v ∈ X} d_H(v, Y)`
  let ecross : SimpleGraph V → Finset V → Finset V → ℕ := fun H X Y => ∑ v ∈ X, nb H v Y
  -- the edges of `H` with both ends in `X`
  let restr : SimpleGraph V → Finset V → SimpleGraph V := fun H X =>
    { Adj := fun v w => H.Adj v w ∧ v ∈ X ∧ w ∈ X
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩ }
  -- `eIn H X = e_H(X)`
  let eIn : SimpleGraph V → Finset V → ℕ := fun H X => (restr H X).edgeFinset.card
  -- odd-set slack at level `k`: `k (|S| - 1)/2 - e_H(S)`
  let slackAt : SimpleGraph V → ℕ → Finset V → ℤ := fun H k S =>
    (k : ℤ) * ((S.card - 1) / 2 : ℕ) - (eIn H S : ℤ)
  -- `t(S) = Δ (|S| - 1)/2 - e(S)`
  let slack : SimpleGraph V → Finset V → ℤ := fun G S => slackAt G G.maxDegree S
  let deficiency : SimpleGraph V → V → ℕ := fun G v => G.maxDegree - G.degree v
  let IsMatchingIn : SimpleGraph V → SimpleGraph V → Prop := fun G M =>
    M ≤ G ∧ ∀ v, M.degree v ≤ 1
  let Covers : SimpleGraph V → SimpleGraph V → Prop := fun G M =>
    ∀ v, G.degree v = G.maxDegree → M.degree v = 1
  -- the excess `ex_M(S) = (|S| - 1)/2 - |M ∩ E(S)|`
  let exc : SimpleGraph V → Finset V → ℤ := fun M S => ((S.card - 1) / 2 : ℕ) - (eIn M S : ℤ)
  let Fails : SimpleGraph V → SimpleGraph V → Finset V → Prop := fun G M S =>
    Odd S.card ∧ slack G S < exc M S
  -- `M` peels `G`
  let Peels : SimpleGraph V → SimpleGraph V → Prop := fun G M =>
    IsMatchingIn G M ∧ Covers G M ∧ ∀ S : Finset V, Odd S.card → exc M S ≤ slack G S
  let Good : SimpleGraph V → SimpleGraph V → Prop := fun G M => IsMatchingIn G M ∧ Covers G M
  -- `ρ_M(S; X)`
  let rho : SimpleGraph V → SimpleGraph V → Finset V → Finset V → ℤ := fun G M S X =>
    ∑ v ∈ X, ((G.maxDegree : ℤ) - 1 - ((nb G v S : ℤ) - nb M v S))
  let fj : ℤ → ℤ → ℤ := fun D j => max 0 (j * (D - 1 - j))
  -- the linear consequences of Lemma P3 (Lemma P4 (a), (b))
  let PairOK : ℕ → ℕ → ℕ → ℕ → Prop := fun D a b c =>
    ¬ (1 ≤ a ∧ a + 2 ≤ D ∧ 1 ≤ b ∧ b + 2 ≤ D) ∧ ¬ (3 ≤ a ∧ a + 4 ≤ D) ∧
      ¬ (3 ≤ b ∧ b + 4 ≤ D) ∧ ¬ (3 ≤ c ∧ c + 4 ≤ D)
  let Close : Finset V → Finset V → Prop := fun S T => (S \ T).card + (T \ S).card ≤ 2
  -- the packing constant `C_Δ`
  let packC : ℕ → ℕ := fun D => if D ≤ 4 then 3 else if D ≤ 6 then 5 else 6
  let PackPair : ℕ → Finset V → Finset V → Prop := fun D S T =>
    PairOK D (S \ T).card (T \ S).card (S ∩ T).card ∧ ¬ Close S T
  -- a probability distribution on matchings of `G` with every edge marginal `1/Δ`
  let IsFracColouring : ∀ {ι : Type} [Fintype ι], SimpleGraph V → (ι → SimpleGraph V) →
      (ι → ℚ) → Prop := fun {ι} _ G M w =>
    (∀ i, IsMatchingIn G (M i)) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ u v, G.Adj u v → ∑ i ∈ univ.filter (fun i => (M i).Adj u v), w i = 1 / (G.maxDegree : ℚ)
  let prob : ∀ {ι : Type} [Fintype ι], (ι → ℚ) → (ι → Prop) → ℚ := fun {ι} _ w p =>
    ∑ i ∈ univ.filter p, w i
  -- the family `𝓕(μ)` of odd sets failing for some matching in the support
  let failFam : ∀ {ι : Type} [Fintype ι], SimpleGraph V → (ι → SimpleGraph V) → (ι → ℚ) →
      Finset (Finset V) := fun {ι} _ G M w =>
    univ.filter fun S => ∃ i, 0 < w i ∧ Fails G (M i) S
  -- the event `E_S`
  let EvS : ∀ {ι : Type} [Fintype ι], SimpleGraph V → (ι → SimpleGraph V) → (ι → ℚ) →
      Finset V → ι → Prop := fun {ι} _ G M w S i =>
    ∃ T ∈ failFam G M w, Close S T ∧ Fails G (M i) T
  -- `G` is `k`-edge-colourable: `k` matchings of `G` cover its edges
  let EdgeColourable : SimpleGraph V → ℕ → Prop := fun G k =>
    ∃ C : Fin k → SimpleGraph V, (∀ i, IsMatchingIn G (C i)) ∧ ∀ u v, G.Adj u v → ∃ i, (C i).Adj u v
  -- OC at level `k` on the vertex set `V`
  let OCLevel : ℕ → Prop := fun k => ∀ G : SimpleGraph V, G.maxDegree = k →
    EdgeColourable G k ∨ ∃ S : Finset V, Odd S.card ∧ slack G S < 0
  have nb_le_card : ∀ (H : SimpleGraph V) (v : V) (X : Finset V), nb H v X ≤ X.card := by
    intro H v X
    exact card_filter_le _ _
  have nb_le_card_sub_one : ∀ (H : SimpleGraph V) {v : V} {X : Finset V} (hv : v ∈ X), nb H v X ≤ X.card - 1 := by
    intro H v X hv
    unfold nb
    have : X.filter (H.Adj v) ⊆ X.erase v := by
      intro w hw
      rw [mem_filter] at hw
      exact mem_erase.2 ⟨fun h => H.loopless.irrefl v (h ▸ hw.2), hw.1⟩
    have := card_le_card this
    rw [card_erase_of_mem hv] at this
    exact this
  have nb_univ : ∀ (H : SimpleGraph V) (v : V), nb H v univ = H.degree v := by
    intro H v
    unfold nb
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have nb_union : ∀ (H : SimpleGraph V) (v : V) {X Y : Finset V} (h : Disjoint X Y), nb H v (X ∪ Y) = nb H v X + nb H v Y := by
    intro H v X Y h
    unfold nb
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]
  have nb_mono : ∀ (H : SimpleGraph V) (v : V) {X Y : Finset V} (h : X ⊆ Y), nb H v X ≤ nb H v Y := by
    intro H v X Y h
    exact card_le_card (filter_subset_filter _ h)
  have nb_add_nb_compl : ∀ (H : SimpleGraph V) (v : V) (X : Finset V), nb H v X + nb H v Xᶜ = H.degree v := by
    intro H v X
    rw [← nb_union H v disjoint_compl_right, union_compl, nb_univ]
  have nb_le_degree : ∀ (H : SimpleGraph V) (v : V) (X : Finset V), nb H v X ≤ H.degree v := by
    intro H v X
    rw [← nb_univ]; exact nb_mono H v (subset_univ _)
  have nb_union_add_inter : ∀ (H : SimpleGraph V) (v : V) (X Y : Finset V), nb H v (X ∪ Y) + nb H v (X ∩ Y) = nb H v X + nb H v Y := by
    intro H v X Y
    unfold nb
    rw [filter_union, filter_inter_distrib, card_union_add_card_inter]
  have nb_mono_graph : ∀ {G M : SimpleGraph V} (hMG : M ≤ G) (v : V) (X : Finset V), nb M v X ≤ nb G v X := by
    intro G M hMG v X
    exact card_le_card fun w hw => by
          simp only [mem_filter] at hw ⊢; exact ⟨hw.1, hMG hw.2⟩
  have nb_eq_sum : ∀ (H : SimpleGraph V) (v : V) (X : Finset V), nb H v X = ∑ w ∈ X, if H.Adj v w then 1 else 0 := by
    intro H v X
    unfold nb; rw [card_filter]
  have ecross_comm : ∀ (H : SimpleGraph V) (X Y : Finset V), ecross H X Y = ecross H Y X := by
    intro H X Y
    unfold ecross
    simp only [nb_eq_sum]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
    by_cases h : H.Adj v w
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  have ecross_union_left : ∀ (H : SimpleGraph V) {X Y : Finset V} (h : Disjoint X Y) (Z : Finset V), ecross H (X ∪ Y) Z = ecross H X Z + ecross H Y Z := by
    intro H X Y h Z
    unfold ecross; rw [sum_union h]
  have ecross_union_right : ∀ (H : SimpleGraph V) (X : Finset V) {Y Z : Finset V} (h : Disjoint Y Z), ecross H X (Y ∪ Z) = ecross H X Y + ecross H X Z := by
    intro H X Y Z h
    unfold ecross; rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => nb_union H v h
  have ecross_le_card_mul : ∀ (H : SimpleGraph V) (X Y : Finset V), ecross H X Y ≤ X.card * Y.card := by
    intro H X Y
    unfold ecross
    calc ∑ v ∈ X, nb H v Y ≤ ∑ _v ∈ X, Y.card := sum_le_sum fun v _ => nb_le_card H v Y
      _ = X.card * Y.card := by rw [sum_const, smul_eq_mul]
  have ecross_self_le : ∀ (H : SimpleGraph V) (X : Finset V), ecross H X X ≤ X.card * (X.card - 1) := by
    intro H X
    unfold ecross
    calc ∑ v ∈ X, nb H v X ≤ ∑ _v ∈ X, (X.card - 1) :=
          sum_le_sum fun v hv => nb_le_card_sub_one H hv
      _ = X.card * (X.card - 1) := by rw [sum_const, smul_eq_mul]
  have ecross_le_sum_degree : ∀ (H : SimpleGraph V) (X Y : Finset V), ecross H X Y ≤ ∑ v ∈ X, H.degree v := by
    intro H X Y
    exact sum_le_sum fun v _ => nb_le_degree H v Y
  have ecross_matching_le : ∀ (G M : SimpleGraph V) (hM : IsMatchingIn G M) (X Y : Finset V), ecross M X Y ≤ X.card := by
    intro G M hM X Y
    calc ecross M X Y ≤ ∑ v ∈ X, M.degree v := ecross_le_sum_degree M X Y
      _ ≤ ∑ _v ∈ X, 1 := sum_le_sum fun v _ => hM.2 v
      _ = X.card := by simp
  have sum_degree_eq : ∀ (H : SimpleGraph V) (X : Finset V), ∑ v ∈ X, H.degree v = ecross H X X + ecross H X Xᶜ := by
    intro H X
    unfold ecross; rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => (nb_add_nb_compl H v X).symm
  have degree_restr : ∀ (H : SimpleGraph V) (X : Finset V) (v : V), (restr H X).degree v = if v ∈ X then nb H v X else 0 := by
    intro H X v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hv
    · unfold nb
      congr 1
      ext w
      simp [SimpleGraph.mem_neighborFinset, restr, hv, and_comm]
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro w h
      rw [SimpleGraph.mem_neighborFinset] at h
      exact hv h.2.1
  have two_mul_eIn : ∀ (H : SimpleGraph V) (X : Finset V), 2 * eIn H X = ecross H X X := by
    intro H X
    unfold eIn
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp only [degree_restr]
    rw [← sum_filter]
    unfold ecross
    congr 1
    ext v; simp
  have even_ecross_self : ∀ (H : SimpleGraph V) (X : Finset V), Even (ecross H X X) := by
    intro H X
    exact ⟨eIn H X, by rw [← two_mul_eIn]; ring⟩
  have two_mul_half_of_odd : ∀ {s : ℕ} (h : Odd s), 2 * ((s - 1) / 2) = s - 1 := by
    intro s h
    obtain ⟨m, rfl⟩ := h
    omega
  have two_mul_slackAt : ∀ (H : SimpleGraph V) (k : ℕ) {S : Finset V} (hS : Odd S.card), 2 * slackAt H k S = (k : ℤ) * ((S.card : ℤ) - 1) - (ecross H S S : ℤ) := by
    intro H k S hS
    unfold slackAt
    have h1 := two_mul_half_of_odd hS
    have h2 := two_mul_eIn H S
    have hpos : 1 ≤ S.card := hS.pos
    have h3 : (((S.card - 1) / 2 : ℕ) : ℤ) * 2 = (S.card : ℤ) - 1 := by omega
    have h4 : ((2 * eIn H S : ℕ) : ℤ) = (ecross H S S : ℤ) := by rw [h2]
    push_cast at h4
    linear_combination (k : ℤ) * h3 - h4
  have two_mul_slack : ∀ (G : SimpleGraph V) {S : Finset V} (hS : Odd S.card), 2 * slack G S = (G.maxDegree : ℤ) * ((S.card : ℤ) - 1) - (ecross G S S : ℤ) := by
    intro G S hS
    exact two_mul_slackAt G _ hS
  have two_mul_exc : ∀ (M : SimpleGraph V) {S : Finset V} (hS : Odd S.card), 2 * exc M S = ((S.card : ℤ) - 1) - (ecross M S S : ℤ) := by
    intro M S hS
    have := two_mul_slackAt M 1 hS
    unfold slackAt at this
    unfold exc
    simpa using this
  have slack_identity : ∀ (G : SimpleGraph V) {S : Finset V} (hS : Odd S.card), (ecross G S Sᶜ : ℤ) + ∑ v ∈ S, (deficiency G v : ℤ) = G.maxDegree + 2 * slack G S := by
    intro G S hS
    rw [two_mul_slack G hS]
    have hdef : ∑ v ∈ S, (deficiency G v : ℤ) =
        ∑ v ∈ S, ((G.maxDegree : ℤ) - G.degree v) := by
      refine sum_congr rfl fun v _ => ?_
      unfold deficiency
      rw [Nat.cast_sub (G.degree_le_maxDegree v)]
    rw [hdef, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have := sum_degree_eq G S
    have h' : (∑ v ∈ S, (G.degree v : ℤ)) = (ecross G S S : ℤ) + ecross G S Sᶜ := by
      exact_mod_cast this
    rw [h']
    ring
  have two_mul_exc_add_one : ∀ (G M : SimpleGraph V) (hM : IsMatchingIn G M) {S : Finset V} (hS : Odd S.card), 2 * exc M S + 1 = (ecross M S Sᶜ : ℤ) + ((S.filter (fun v => M.degree v = 0)).card : ℤ) := by
    intro G M hM S hS
    rw [two_mul_exc M hS]
    have key : ∀ v ∈ S, nb M v S + nb M v Sᶜ + (if M.degree v = 0 then 1 else 0) = 1 := by
      intro v _
      rw [nb_add_nb_compl]
      have := hM.2 v
      split_ifs with h <;> omega
    have hsum : ∑ v ∈ S, (nb M v S + nb M v Sᶜ + (if M.degree v = 0 then 1 else 0)) = S.card := by
      rw [sum_congr rfl key]; simp
    rw [sum_add_distrib, sum_add_distrib, ← card_filter] at hsum
    unfold ecross
    have : ((∑ x ∈ S, nb M x S : ℕ) : ℤ) + ((∑ x ∈ S, nb M x Sᶜ : ℕ) : ℤ) +
        ((S.filter (fun v => M.degree v = 0)).card : ℤ) = S.card := by exact_mod_cast hsum
    linarith
  have exc_nonneg : ∀ (G M : SimpleGraph V) (hM : IsMatchingIn G M) {S : Finset V} (hS : Odd S.card), 0 ≤ exc M S := by
    intro G M hM S hS
    have h := two_mul_exc_add_one G M hM hS
    have : (0 : ℤ) ≤ (ecross M S Sᶜ : ℤ) + ((S.filter (fun v => M.degree v = 0)).card : ℤ) :=
      add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    -- 2 ex + 1 ≥ 0 gives ex ≥ 0 since ex is an integer
    have h2 : 0 ≤ 2 * exc M S + 1 := by rw [h]; exact this
    generalize exc M S = e at h2 ⊢
    omega
  have ecross_self_le_int : ∀ (H : SimpleGraph V) (X : Finset V), (ecross H X X : ℤ) ≤ (X.card : ℤ) * ((X.card : ℤ) - 1) := by
    intro H X
    have h := ecross_self_le H X
    rcases Nat.eq_zero_or_pos X.card with h0 | hpos
    · rw [h0] at h ⊢; simp at h; simp [h]
    · have : ((X.card * (X.card - 1) : ℕ) : ℤ) = (X.card : ℤ) * ((X.card : ℤ) - 1) := by
        push_cast [Nat.cast_sub hpos]; ring
      rw [← this]; exact_mod_cast h
  have resid_degree_le : ∀ {G : SimpleGraph V} {M : SimpleGraph V} (hM : Good G M) (v : V), (G.degree v : ℤ) - M.degree v ≤ (G.maxDegree : ℤ) - 1 := by
    intro G M hM v
    have h1 := G.degree_le_maxDegree v
    by_cases h : G.degree v = G.maxDegree
    · have := hM.2 v h
      rw [this, h]; simp
    · have : G.degree v + 1 ≤ G.maxDegree := by omega
      have : (G.degree v : ℤ) + 1 ≤ G.maxDegree := by exact_mod_cast this
      have : (0 : ℤ) ≤ M.degree v := Nat.cast_nonneg _
      linarith
  have rho_union : ∀ (G M : SimpleGraph V) (S : Finset V) {X Y : Finset V} (h : Disjoint X Y), rho G M S (X ∪ Y) = rho G M S X + rho G M S Y := by
    intro G M S X Y h
    unfold rho; rw [sum_union h]
  have rho_term_ge : ∀ {G : SimpleGraph V} {M : SimpleGraph V} (hM : Good G M) (S : Finset V) {Y : Finset V} (hY : Disjoint Y S) (v : V), ((nb G v Y : ℤ) - nb M v Y) ≤ (G.maxDegree : ℤ) - 1 - ((nb G v S : ℤ) - nb M v S) := by
    intro G M hM S Y hY v
    have hYc : Y ⊆ Sᶜ := fun w hw => mem_compl.2 fun h => disjoint_left.1 hY hw h
    have hsplit : Sᶜ = Y ∪ (Sᶜ \ Y) := (union_sdiff_of_subset hYc).symm
    have hd : Disjoint Y (Sᶜ \ Y) := disjoint_sdiff
    have e1 := nb_add_nb_compl G v S
    have e2 := nb_add_nb_compl M v S
    rw [hsplit, nb_union _ _ hd] at e1 e2
    have m1 := nb_mono_graph hM.1.1 v (Sᶜ \ Y)
    have r := resid_degree_le hM v
    have m1' : (nb M v (Sᶜ \ Y) : ℤ) ≤ nb G v (Sᶜ \ Y) := by exact_mod_cast m1
    have e1' : (nb G v S : ℤ) + (nb G v Y + nb G v (Sᶜ \ Y)) = G.degree v := by exact_mod_cast e1
    have e2' : (nb M v S : ℤ) + (nb M v Y + nb M v (Sᶜ \ Y)) = M.degree v := by exact_mod_cast e2
    linarith
  have rho_term_nonneg : ∀ {G : SimpleGraph V} {M : SimpleGraph V} (hM : Good G M) (S : Finset V) (v : V), 0 ≤ (G.maxDegree : ℤ) - 1 - ((nb G v S : ℤ) - nb M v S) := by
    intro G M hM S v
    have := rho_term_ge hM S (disjoint_empty_left S) v
    simpa [nb] using this
  have rho_nonneg : ∀ {G : SimpleGraph V} {M : SimpleGraph V} (hM : Good G M) (S X : Finset V), 0 ≤ rho G M S X := by
    intro G M hM S X
    exact sum_nonneg fun v _ => rho_term_nonneg hM S v
  have rho_mono : ∀ {G : SimpleGraph V} {M : SimpleGraph V} (hM : Good G M) (S : Finset V) {X Y : Finset V} (h : X ⊆ Y), rho G M S X ≤ rho G M S Y := by
    intro G M hM S X Y h
    exact sum_le_sum_of_subset_of_nonneg h fun v _ _ => rho_term_nonneg hM S v
  have rho_ge_cross : ∀ {G : SimpleGraph V} {M : SimpleGraph V} (hM : Good G M) (S X : Finset V) {Y : Finset V} (hY : Disjoint Y S), (ecross G X Y : ℤ) - ecross M X Y ≤ rho G M S X := by
    intro G M hM S X Y hY
    unfold rho ecross
    push_cast
    rw [← sum_sub_distrib]
    exact sum_le_sum fun v _ => rho_term_ge hM S hY v
  have rho_self : ∀ (G M : SimpleGraph V) {S : Finset V} (hS : Odd S.card), rho G M S S = (G.maxDegree : ℤ) - 1 + 2 * (slack G S - exc M S) := by
    intro G M S hS
    have h1 := two_mul_slack G hS
    have h2 := two_mul_exc M hS
    unfold rho
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_sub_distrib]
    unfold ecross at h1 h2
    push_cast at h1 h2
    linear_combination h2 - h1
  have rho_fail : ∀ {G : SimpleGraph V} {M : SimpleGraph V} {S : Finset V} (hS : Fails G M S), rho G M S S ≤ (G.maxDegree : ℤ) - 3 := by
    intro G M S hS
    rw [rho_self G M hS.1]
    have := hS.2
    linarith
  have rho_part_ge : ∀ {G : SimpleGraph V} {M : SimpleGraph V} (hM : Good G M) {A C : Finset V} (hAC : Disjoint A C), ((G.maxDegree : ℤ) - 1) * A.card - (A.card : ℤ) * ((A.card : ℤ) - 1) - ecross G A C ≤ rho G M (A ∪ C) A := by
    intro G M hM A C hAC
    have hself := ecross_self_le_int G A
    have key : ∀ v ∈ A, (G.maxDegree : ℤ) - 1 - nb G v A - nb G v C ≤
        (G.maxDegree : ℤ) - 1 - ((nb G v (A ∪ C) : ℤ) - nb M v (A ∪ C)) := by
      intro v _
      rw [nb_union G v hAC]
      push_cast
      have : (0 : ℤ) ≤ nb M v (A ∪ C) := Nat.cast_nonneg _
      linarith
    have hs := sum_le_sum key
    unfold rho
    refine le_trans ?_ hs
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold ecross at hself ⊢
    push_cast at hself ⊢
    linarith
  have rho_cross_ge : ∀ {G : SimpleGraph V} {N : SimpleGraph V} (hN : Good G N) {A C T : Finset V} (hAT : Disjoint A T), (ecross G A C : ℤ) - A.card ≤ rho G N T C := by
    intro G N hN A C T hAT
    have h1 := rho_ge_cross hN T C hAT
    have h2 : ecross N C A ≤ A.card := by
      rw [ecross_comm]; exact ecross_matching_le G N hN.1 A C
    rw [ecross_comm G C A] at h1
    have : (ecross N C A : ℤ) ≤ A.card := by exact_mod_cast h2
    linarith
  have rho_inter_ge : ∀ {G : SimpleGraph V} {M : SimpleGraph V} {N : SimpleGraph V} (hM : Good G M) (hN : Good G N) (S T : Finset V), ((S ∩ T).card : ℤ) * ((G.maxDegree : ℤ) - 1 - (S ∩ T).card) ≤ rho G M S (S ∩ T) + rho G N T (S ∩ T) := by
    intro G M N hM hN S T
    set C := S ∩ T
    have hself := ecross_self_le_int G C
    have key : ∀ v ∈ C, (G.maxDegree : ℤ) - 2 - nb G v C ≤
        ((G.maxDegree : ℤ) - 1 - ((nb G v S : ℤ) - nb M v S)) +
        ((G.maxDegree : ℤ) - 1 - ((nb G v T : ℤ) - nb N v T)) := by
      intro v _
      have e := nb_union_add_inter G v S T
      have d := nb_le_degree G v (S ∪ T)
      have d2 := G.degree_le_maxDegree v
      have e' : (nb G v (S ∪ T) : ℤ) + nb G v C = nb G v S + nb G v T := by exact_mod_cast e
      have d' : (nb G v (S ∪ T) : ℤ) ≤ G.maxDegree := by exact_mod_cast d.trans d2
      have p1 : (0 : ℤ) ≤ nb M v S := Nat.cast_nonneg _
      have p2 : (0 : ℤ) ≤ nb N v T := Nat.cast_nonneg _
      linarith
    have hs := sum_le_sum key
    unfold rho
    rw [← sum_add_distrib]
    refine le_trans ?_ hs
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold ecross at hself
    push_cast at hself ⊢
    linarith
  have two_matching : ∀ {G : SimpleGraph V} {M : SimpleGraph V} {N : SimpleGraph V} (hM : Good G M) (hN : Good G N) {S T : Finset V} (hS : Fails G M S) (hT : Fails G N T), fj G.maxDegree (S \ T).card + fj G.maxDegree (T \ S).card ≤ 2 * (G.maxDegree : ℤ) - 6 ∧ fj G.maxDegree (S ∩ T).card ≤ 2 * (G.maxDegree : ℤ) - 6 := by
    intro G M N hM hN S T hS hT
    set D : ℤ := (G.maxDegree : ℤ)
    have r1 := rho_fail hS
    have r2 := rho_fail hT
    -- decompositions S = A ⊔ C and T = B ⊔ C
    have hSdec : S = (S \ T) ∪ (S ∩ T) := (sdiff_union_inter S T).symm
    have hTdec : T = (T \ S) ∪ (S ∩ T) := by rw [inter_comm]; exact (sdiff_union_inter T S).symm
    have dA : Disjoint (S \ T) (S ∩ T) := disjoint_sdiff_inter S T
    have dB : Disjoint (T \ S) (S ∩ T) := by rw [inter_comm]; exact disjoint_sdiff_inter T S
    have sS : rho G M S S = rho G M S (S \ T) + rho G M S (S ∩ T) := by
      rw [← rho_union G M S dA, ← hSdec]
    have sT : rho G N T T = rho G N T (T \ S) + rho G N T (S ∩ T) := by
      rw [← rho_union G N T dB, ← hTdec]
    -- part (i) for A and for B
    have iA : (D - 1) * (S \ T).card - ((S \ T).card : ℤ) * (((S \ T).card : ℤ) - 1) -
        ecross G (S \ T) (S ∩ T) ≤ rho G M S (S \ T) := by
      have := rho_part_ge hM dA
      rwa [← hSdec] at this
    have iB : (D - 1) * (T \ S).card - ((T \ S).card : ℤ) * (((T \ S).card : ℤ) - 1) -
        ecross G (T \ S) (S ∩ T) ≤ rho G N T (T \ S) := by
      have := rho_part_ge hN dB
      rwa [← hTdec] at this
    -- part (ii)
    have iiA : (ecross G (S \ T) (S ∩ T) : ℤ) - (S \ T).card ≤ rho G N T (S ∩ T) :=
      rho_cross_ge hN sdiff_disjoint
    have iiB : (ecross G (T \ S) (S ∩ T) : ℤ) - (T \ S).card ≤ rho G M S (S ∩ T) :=
      rho_cross_ge hM sdiff_disjoint
    have n1 := rho_nonneg hM S (S \ T)
    have n2 := rho_nonneg hM S (S ∩ T)
    have n3 := rho_nonneg hN T (T \ S)
    have n4 := rho_nonneg hN T (S ∩ T)
    have inter := rho_inter_ge hM hN S T
    constructor
    · have fa : fj D (S \ T).card ≤ rho G M S (S \ T) + rho G N T (S ∩ T) := by
        unfold fj; apply max_le (by linarith); nlinarith
      have fb : fj D (T \ S).card ≤ rho G N T (T \ S) + rho G M S (S ∩ T) := by
        unfold fj; apply max_le (by linarith); nlinarith
      linarith
    · unfold fj; apply max_le (by linarith); linarith
  have f_ge_of_mem : ∀ (D j : ℤ) (h1 : 1 ≤ j) (h2 : j ≤ D - 2), D - 2 ≤ fj D j := by
    intro D j h1 h2
    unfold fj; apply le_max_of_le_right; nlinarith
  have f_ge_of_mem' : ∀ (D j : ℤ) (h1 : 3 ≤ j) (h2 : j ≤ D - 4), 3 * (D - 4) ≤ fj D j := by
    intro D j h1 h2
    unfold fj; apply le_max_of_le_right; nlinarith
  have f_nonneg : ∀ (D j : ℤ), 0 ≤ fj D j := by
    intro D j
    exact le_max_left _ _
  have pairOK_of_f : ∀ {D a b c : ℕ} (h1 : fj D a + fj D b ≤ 2 * (D : ℤ) - 6) (h2 : fj D c ≤ 2 * (D : ℤ) - 6), PairOK D a b c := by
    intro D a b c h1 h2
    have fa := f_nonneg D a
    have fb := f_nonneg D b
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨x1, x2, x3, x4⟩
      have := f_ge_of_mem D a (by exact_mod_cast x1) (by omega)
      have := f_ge_of_mem D b (by exact_mod_cast x3) (by omega)
      linarith
    · rintro ⟨x1, x2⟩
      have := f_ge_of_mem' D a (by exact_mod_cast x1) (by omega)
      have : (7 : ℤ) ≤ D := by omega
      linarith
    · rintro ⟨x1, x2⟩
      have := f_ge_of_mem' D b (by exact_mod_cast x1) (by omega)
      have : (7 : ℤ) ≤ D := by omega
      linarith
    · rintro ⟨x1, x2⟩
      have := f_ge_of_mem' D c (by exact_mod_cast x1) (by omega)
      have : (7 : ℤ) ≤ D := by omega
      linarith
  have pairOK_of_fails : ∀ {G : SimpleGraph V} {M : SimpleGraph V} {N : SimpleGraph V} (hM : Good G M) (hN : Good G N) {S T : Finset V} (hS : Fails G M S) (hT : Fails G N T), PairOK G.maxDegree (S \ T).card (T \ S).card (S ∩ T).card := by
    intro G M N hM hN S T hS hT
    obtain ⟨h1, h2⟩ := two_matching hM hN hS hT
    exact pairOK_of_f h1 h2
  have close_comm : ∀ {S T : Finset V}, Close S T ↔ Close T S := by
    intro S T
    unfold Close; omega
  have close_refl : ∀ (S : Finset V), Close S S := by
    intro S
    simp [Close]
  have card_facts : ∀ (S T : Finset V), S.card = (S \ T).card + (S ∩ T).card ∧ T.card = (T \ S).card + (S ∩ T).card ∧ (S ∪ T).card = (S \ T).card + (T \ S).card + (S ∩ T).card := by
    intro S T
    have h1 := card_sdiff_add_card_inter S T
    have h2 := card_sdiff_add_card_inter T S
    have h3 := card_union_add_card_inter S T
    rw [inter_comm T S] at h2
    refine ⟨h1.symm, h2.symm, ?_⟩
    omega
  have close_nested : ∀ {G : SimpleGraph V} {M : SimpleGraph V} {N : SimpleGraph V} (hD : 3 ≤ G.maxDegree) (hM : Good G M) (hN : Good G N) {S T : Finset V} (hS : Fails G M S) (hT : Fails G N T) (hne : S ≠ T) (hc : Close S T), (S ⊆ T ∧ (T \ S).card = 2) ∨ (T ⊆ S ∧ (S \ T).card = 2) := by
    intro G M N hD hM hN S T hS hT hne hc
    have P := pairOK_of_fails hM hN hS hT
    obtain ⟨c1, c2, -⟩ := card_facts S T
    obtain ⟨k1, hk1⟩ := hS.1
    obtain ⟨k2, hk2⟩ := hT.1
    unfold Close at hc
    have hab : (S \ T).card + (T \ S).card ≠ 0 := by
      intro h0
      apply hne
      have a0 : S \ T = ∅ := card_eq_zero.1 (by omega)
      have b0 : T \ S = ∅ := card_eq_zero.1 (by omega)
      exact Subset.antisymm (sdiff_eq_empty_iff_subset.1 a0) (sdiff_eq_empty_iff_subset.1 b0)
    have l1 := P.1
    rcases Nat.lt_or_ge 0 (S \ T).card with ha | ha
    · -- a ≥ 1: then a = 2, b = 0
      have hb0 : (T \ S).card = 0 := by omega
      right
      exact ⟨sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hb0), by omega⟩
    · left
      exact ⟨sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by omega)), by omega⟩
  have ecross_union_union : ∀ (H : SimpleGraph V) {S B : Finset V} (h : Disjoint S B), ecross H (S ∪ B) (S ∪ B) = ecross H S S + 2 * ecross H S B + ecross H B B := by
    intro H S B h
    rw [ecross_union_left H h, ecross_union_right H S h, ecross_union_right H B h,
      ecross_comm H B S]
    ring
  have close_equal : ∀ {G : SimpleGraph V} {M : SimpleGraph V} {N : SimpleGraph V} (hM : Good G M) (hN : Good G N) {S B : Finset V} (hSB : Disjoint S B) (hB : B.card = 2) (hS : Fails G M S) (hT : Fails G N (S ∪ B)), ecross G S B = G.maxDegree - 1 ∧ ecross G B B = 2 ∧ slack G (S ∪ B) = slack G S ∧ ∀ L : SimpleGraph V, IsMatchingIn G L → exc L S ≤ exc L (S ∪ B) + 1 ∧ exc L (S ∪ B) ≤ exc L S + 1 := by
    intro G M N hM hN S B hSB hB hS hT
    set D : ℤ := (G.maxDegree : ℤ)
    have hBS : Disjoint B S := hSB.symm
    -- Step 1: q ≤ Δ - 1
    have s1 := rho_ge_cross hM S S hBS
    have s1' := rho_fail hS
    have mM : ecross M S B ≤ 2 := by
      rw [ecross_comm, ← hB]; exact ecross_matching_le G M hM.1 B S
    have mM' : (ecross M S B : ℤ) ≤ 2 := by exact_mod_cast mM
    have q_le : (ecross G S B : ℤ) ≤ D - 1 := by linarith
    -- Step 2: q + e2(B) ≥ Δ + 1
    have hBT : B ⊆ S ∪ B := subset_union_right
    have s2 := rho_mono hN (S ∪ B) hBT
    have s2' := rho_fail hT
    have s3 : 2 * (D - 1) - ecross G B (S ∪ B) ≤ rho G N (S ∪ B) B := by
      unfold rho ecross
      have : ∀ u ∈ B, D - 1 - (nb G u (S ∪ B) : ℤ) ≤
          D - 1 - ((nb G u (S ∪ B) : ℤ) - nb N u (S ∪ B)) := by
        intro u _
        have : (0 : ℤ) ≤ nb N u (S ∪ B) := Nat.cast_nonneg _
        linarith
      refine le_trans ?_ (sum_le_sum this)
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hB]
      push_cast
      linarith
    have eBT : ecross G B (S ∪ B) = ecross G B S + ecross G B B := ecross_union_right G B hSB
    rw [ecross_comm G B S] at eBT
    have eBB := ecross_self_le_int G B
    rw [hB] at eBB
    have eBT' : (ecross G B (S ∪ B) : ℤ) = ecross G S B + ecross G B B := by exact_mod_cast eBT
    norm_num at eBB
    have hq : (ecross G S B : ℤ) = D - 1 := by linarith
    have he : (ecross G B B : ℤ) = 2 := by linarith
    have hD1 : 1 ≤ G.maxDegree := by
      by_contra h0
      have : D = 0 := by simp [D]; omega
      have : (0 : ℤ) ≤ ecross G S B := Nat.cast_nonneg _
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : ((G.maxDegree - 1 : ℕ) : ℤ) = D - 1 := by push_cast [Nat.cast_sub hD1]; rfl
      exact_mod_cast hq.trans this.symm
    · exact_mod_cast he
    · -- slack equality
      have hT1 := hT.1
      have h1 := two_mul_slack G hT1
      have h2 := two_mul_slack G hS.1
      have hc : (S ∪ B).card = S.card + 2 := by rw [card_union_of_disjoint hSB, hB]
      have hu := ecross_union_union G hSB
      have hu' : (ecross G (S ∪ B) (S ∪ B) : ℤ) =
          ecross G S S + 2 * ecross G S B + ecross G B B := by exact_mod_cast hu
      rw [hc] at h1
      push_cast at h1
      have : 2 * slack G (S ∪ B) = 2 * slack G S := by
        rw [h1, h2, hu', hq, he]; ring
      linarith
    · intro L hL
      have h1 := two_mul_exc L hT.1
      have h2 := two_mul_exc L hS.1
      have hc : (S ∪ B).card = S.card + 2 := by rw [card_union_of_disjoint hSB, hB]
      rw [hc] at h1
      push_cast at h1
      have hu := ecross_union_union L hSB
      have hu' : (ecross L (S ∪ B) (S ∪ B) : ℤ) =
          ecross L S S + 2 * ecross L S B + ecross L B B := by exact_mod_cast hu
      have hm : ecross L B (S ∪ B) ≤ 2 := by rw [← hB]; exact ecross_matching_le G L hL B _
      have eLT : ecross L B (S ∪ B) = ecross L B S + ecross L B B := ecross_union_right L B hSB
      rw [ecross_comm L B S] at eLT
      have hm' : (ecross L S B : ℤ) + ecross L B B ≤ 2 := by
        have : ecross L S B + ecross L B B ≤ 2 := eLT ▸ hm
        exact_mod_cast this
      have p1 : (0 : ℤ) ≤ ecross L S B := Nat.cast_nonneg _
      have p2 : (0 : ℤ) ≤ ecross L B B := Nat.cast_nonneg _
      constructor <;> linarith
  have packC_le : ∀ (D : ℕ) (hD : 3 ≤ D), packC D ≤ D := by
    intro D hD
    unfold packC; split_ifs <;> omega
  have card_three_le : ∀ (A B C : Finset V), A.card + B.card + C.card ≤ (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card := by
    intro A B C
    have h1 := card_union_add_card_inter (A ∪ B) C
    have h2 := card_union_add_card_inter A B
    have h3 : ((A ∪ B) ∩ C).card ≤ (A ∩ C).card + (B ∩ C).card := by
      rw [union_inter_distrib_right]; exact card_union_le _ _
    omega
  have card_union3_le : ∀ (A B C : Finset V), (A ∪ B ∪ C).card ≤ Fintype.card V := by
    intro A B C
    exact card_le_univ _
  have pair_nums : ∀ {D : ℕ} {S T : Finset V} (h : PackPair D S T), ∃ a b : ℕ, S.card = a + (S ∩ T).card ∧ T.card = b + (S ∩ T).card ∧ a + b + (S ∩ T).card ≤ Fintype.card V ∧ 3 ≤ a + b ∧ ¬ (1 ≤ a ∧ a + 2 ≤ D ∧ 1 ≤ b ∧ b + 2 ≤ D) ∧ ¬ (3 ≤ a ∧ a + 4 ≤ D) ∧ ¬ (3 ≤ b ∧ b + 4 ≤ D) ∧ ¬ (3 ≤ (S ∩ T).card ∧ (S ∩ T).card + 4 ≤ D) := by
    intro D S T h
    obtain ⟨P, hc⟩ := h
    obtain ⟨c1, c2, c3⟩ := card_facts S T
    have hu : (S ∪ T).card ≤ Fintype.card V := card_le_univ _
    unfold Close at hc
    exact ⟨_, _, c1, c2, c3 ▸ hu, by omega, P.1, P.2.1, P.2.2.1, P.2.2.2⟩
  have card_le_two_of : ∀ {Q : Finset (Finset V)} (h : ∀ S₁ ∈ Q, ∀ S₂ ∈ Q, ∀ S₃ ∈ Q, S₁ ≠ S₂ → S₁ ≠ S₃ → S₂ ≠ S₃ → False), Q.card ≤ 2 := by
    intro Q h
    by_contra hc
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 (by omega : 2 < Q.card)
    exact h a ha b hb c hc hab hac hbc
  have card_le_one_of : ∀ {Q : Finset (Finset V)} (h : ∀ S ∈ Q, ∀ T ∈ Q, S ≠ T → False), Q.card ≤ 1 := by
    intro Q h
    by_contra hc
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < Q.card)
    exact h a ha b hb hab
  have P1_pair : ∀ {D : ℕ} {S T : Finset V} (h : PackPair D S T) (hS : Odd S.card ∧ D ≤ S.card) (hT : Odd T.card ∧ D ≤ T.card) (hS1 : S.card + 5 ≤ 2 * D) (hT1 : T.card + 5 ≤ 2 * D), (S ∩ T).card ≤ 2 ∧ (S.card = D → T.card = D → (S ∩ T).card ≤ 1) := by
    intro D S T h hS hT hS1 hT1
    obtain ⟨a, b, e1, e2, -, h3, l1, la, lb, lc⟩ := pair_nums h
    obtain ⟨k1, hk1⟩ := hS.1
    obtain ⟨k2, hk2⟩ := hT.1
    have := hS.2
    have := hT.2
    constructor
    · omega
    · intro _ _; omega
  have P2_pair : ∀ {D : ℕ} {S T : Finset V} (h : PackPair D S T) (hS1 : S.card + 3 = 2 * D) (hT1 : T.card + 3 = 2 * D), (S ∩ T).card + 2 ≤ D := by
    intro D S T h hS1 hT1
    obtain ⟨a, b, e1, e2, -, h3, l1, la, lb, lc⟩ := pair_nums h
    omega
  have P34_pair : ∀ {D : ℕ} (hn : Fintype.card V + 4 ≤ 3 * D) {S T : Finset V} (h : PackPair D S T) (hS : Odd S.card) (hT : Odd T.card) (hS1 : 2 * D ≤ S.card + 1) (hT1 : 2 * D ≤ T.card + 1), ¬ (S.card + 1 = 2 * D ∧ T.card + 1 = 2 * D) ∧ ¬ (2 * D + 1 ≤ S.card ∧ 2 * D + 1 ≤ T.card) ∧ 7 ≤ D := by
    intro D hn S T h hS hT hS1 hT1
    obtain ⟨a, b, e1, e2, e3, h3, l1, la, lb, lc⟩ := pair_nums h
    obtain ⟨k1, hk1⟩ := hS
    obtain ⟨k2, hk2⟩ := hT
    refine ⟨?_, ?_, ?_⟩
    · omega
    · omega
    · omega
  have packing : ∀ {D : ℕ} {P : Finset (Finset V)} (hn : Fintype.card V + 4 ≤ 3 * D) (hsize : ∀ S ∈ P, Odd S.card ∧ D ≤ S.card) (hpair : ∀ S ∈ P, ∀ T ∈ P, S ≠ T → PackPair D S T), P.card ≤ packC D := by
    intro D P hn hsize hpair
    set P1 := P.filter (fun S => S.card + 5 ≤ 2 * D)
    set P2 := P.filter (fun S => S.card + 3 = 2 * D)
    set P34 := P.filter (fun S => 2 * D ≤ S.card + 1)
    have hcov : P ⊆ P1 ∪ P2 ∪ P34 := by
      intro S hS
      obtain ⟨⟨k, hk⟩, hD⟩ := hsize S hS
      simp only [P1, P2, P34, mem_union, mem_filter, hS, true_and]
      omega
    have hcard : P.card ≤ P1.card + P2.card + P34.card :=
      (card_le_card hcov).trans ((card_union_le _ _).trans (by
        have := card_union_le P1 P2; omega))
    -- 𝓟₁
    have b1 : P1.card ≤ 2 := by
      apply card_le_two_of
      intro A hA B hB C hC hAB hAC hBC
      simp only [P1, mem_filter] at hA hB hC
      have sA := hsize A hA.1
      have sB := hsize B hB.1
      have sC := hsize C hC.1
      have pAB := P1_pair (hpair A hA.1 B hB.1 hAB) sA sB hA.2 hB.2
      have pAC := P1_pair (hpair A hA.1 C hC.1 hAC) sA sC hA.2 hC.2
      have pBC := P1_pair (hpair B hB.1 C hC.1 hBC) sB sC hB.2 hC.2
      have bon := card_three_le A B C
      have un := card_union3_le A B C
      obtain ⟨⟨k1, hk1⟩, d1⟩ := sA
      obtain ⟨⟨k2, hk2⟩, d2⟩ := sB
      obtain ⟨⟨k3, hk3⟩, d3⟩ := sC
      omega
    have b1' : D ≤ 4 → P1.card = 0 := by
      intro hD
      rw [card_eq_zero, filter_eq_empty_iff]
      intro S hS h
      have := (hsize S hS).2
      omega
    -- 𝓟₂
    have b2 : P2.card ≤ 2 := by
      apply card_le_two_of
      intro A hA B hB C hC hAB hAC hBC
      simp only [P2, mem_filter] at hA hB hC
      have pAB := P2_pair (hpair A hA.1 B hB.1 hAB) hA.2 hB.2
      have pAC := P2_pair (hpair A hA.1 C hC.1 hAC) hA.2 hC.2
      have pBC := P2_pair (hpair B hB.1 C hC.1 hBC) hB.2 hC.2
      have bon := card_three_le A B C
      have un := card_union3_le A B C
      omega
    -- 𝓟₃ ∪ 𝓟₄
    have b34 : P34.card ≤ 2 := by
      apply card_le_two_of
      intro A hA B hB C hC hAB hAC hBC
      simp only [P34, mem_filter] at hA hB hC
      have oA := (hsize A hA.1).1
      have oB := (hsize B hB.1).1
      have oC := (hsize C hC.1).1
      have pAB := P34_pair hn (hpair A hA.1 B hB.1 hAB) oA oB hA.2 hB.2
      have pAC := P34_pair hn (hpair A hA.1 C hC.1 hAC) oA oC hA.2 hC.2
      have pBC := P34_pair hn (hpair B hB.1 C hC.1 hBC) oB oC hB.2 hC.2
      obtain ⟨k1, hk1⟩ := oA
      obtain ⟨k2, hk2⟩ := oB
      obtain ⟨k3, hk3⟩ := oC
      omega
    have b34' : D ≤ 6 → P34.card ≤ 1 := by
      intro hD
      apply card_le_one_of
      intro A hA B hB hAB
      simp only [P34, mem_filter] at hA hB
      have := P34_pair hn (hpair A hA.1 B hB.1 hAB) (hsize A hA.1).1 (hsize B hB.1).1 hA.2 hB.2
      omega
    unfold packC
    split_ifs with h4 h6
    · have := b1' h4; have := b34' (by omega); omega
    · have := b34' h6; omega
    · omega
  have mem_filter' : ∀ {α : Type} {s : Finset α} {p : α → Prop} (inst : DecidablePred p) {a : α},
      a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := fun _ => Finset.mem_filter
  have prob_nonneg : ∀ {ι : Type} [Fintype ι] {w : ι → ℚ} (hw : ∀ i, 0 ≤ w i) (p : ι → Prop), 0 ≤ prob w p := by
    intro ι _ w hw p
    exact sum_nonneg fun i _ => hw i
  have expect_adj : ∀ {G : SimpleGraph V} {ι : Type} [Fintype ι] {M : ι → SimpleGraph V} {w : ι → ℚ} (hfc : IsFracColouring G M w) (u v : V), ∑ i, w i * (if (M i).Adj u v then (1 : ℚ) else 0) = if G.Adj u v then 1 / (G.maxDegree : ℚ) else 0 := by
    intro G ι _ M w hfc u v
    have : ∑ i, w i * (if (M i).Adj u v then (1 : ℚ) else 0) =
        ∑ i ∈ univ.filter (fun i => (M i).Adj u v), w i := by
      rw [sum_filter]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [this]
    split_ifs with h
    · exact hfc.2.2.2 u v h
    · rw [sum_eq_zero]
      intro i hi
      rw [mem_filter] at hi
      exact absurd ((hfc.1 i).1 hi.2) h
  have nb_cast : ∀ (H : SimpleGraph V) (v : V) (X : Finset V), (nb H v X : ℚ) = ∑ u ∈ X, if H.Adj v u then (1 : ℚ) else 0 := by
    intro H v X
    rw [nb_eq_sum]; push_cast; rfl
  have expect_nb : ∀ {G : SimpleGraph V} {ι : Type} [Fintype ι] {M : ι → SimpleGraph V} {w : ι → ℚ} (hfc : IsFracColouring G M w) (v : V) (X : Finset V), ∑ i, w i * (nb (M i) v X : ℚ) = (nb G v X : ℚ) / G.maxDegree := by
    intro G ι _ M w hfc v X
    simp only [nb_cast, mul_sum]
    rw [sum_comm]
    simp only [expect_adj hfc, sum_div]
    exact sum_congr rfl fun u _ => by split_ifs <;> simp
  have expect_ecross : ∀ {G : SimpleGraph V} {ι : Type} [Fintype ι] {M : ι → SimpleGraph V} {w : ι → ℚ} (hfc : IsFracColouring G M w) (X Y : Finset V), ∑ i, w i * (ecross (M i) X Y : ℚ) = (ecross G X Y : ℚ) / G.maxDegree := by
    intro G ι _ M w hfc X Y
    unfold ecross
    push_cast
    simp only [mul_sum]
    rw [sum_comm, sum_div]
    exact sum_congr rfl fun v _ => expect_nb hfc v Y
  have expect_exc : ∀ {G : SimpleGraph V} {ι : Type} [Fintype ι] {M : ι → SimpleGraph V} {w : ι → ℚ} (hfc : IsFracColouring G M w) (hD : 0 < G.maxDegree) {S : Finset V} (hS : Odd S.card), ∑ i, w i * (exc (M i) S : ℚ) = (slack G S : ℚ) / G.maxDegree := by
    intro G ι _ M w hfc hD S hS
    have hD' : (G.maxDegree : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have h1 : ∀ i, (exc (M i) S : ℚ) = (((S.card : ℚ) - 1) - ecross (M i) S S) / 2 := by
      intro i
      have := two_mul_exc (M i) hS
      have : (2 * exc (M i) S : ℚ) = ((S.card : ℚ) - 1) - ecross (M i) S S := by exact_mod_cast this
      linarith
    have h2 : (slack G S : ℚ) = ((G.maxDegree : ℚ) * ((S.card : ℚ) - 1) - ecross G S S) / 2 := by
      have := two_mul_slack G hS
      have : (2 * slack G S : ℚ) = (G.maxDegree : ℚ) * ((S.card : ℚ) - 1) - ecross G S S := by
        exact_mod_cast this
      linarith
    simp only [h1]
    have e := expect_ecross hfc S S
    have hs := hfc.2.2.1
    have : ∑ i, w i * ((((S.card : ℚ) - 1) - ecross (M i) S S) / 2) =
        (((S.card : ℚ) - 1) * ∑ i, w i - ∑ i, w i * (ecross (M i) S S : ℚ)) / 2 := by
      rw [mul_sum, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun i _ => by ring
    rw [this, e, hs, h2]
    field_simp
  have covers_of_pos : ∀ {G : SimpleGraph V} {ι : Type} [Fintype ι] {M : ι → SimpleGraph V} {w : ι → ℚ} (hfc : IsFracColouring G M w) (hD : 0 < G.maxDegree) {i : ι} (hi : 0 < w i), Covers G (M i) := by
    intro G ι _ M w hfc hD i hi
    intro v hv
    have hD' : (G.maxDegree : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have e := expect_nb hfc v univ
    rw [nb_univ, hv, div_self hD'] at e
    simp only [nb_univ] at e
    have hle : ∀ j, (M j).degree v ≤ 1 := fun j => (hfc.1 j).2 v
    have hz : ∑ j, w j * (1 - ((M j).degree v : ℚ)) = 0 := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hfc.2.2.1, e, sub_self]
    rw [sum_eq_zero_iff_of_nonneg] at hz
    · have := hz i (mem_univ _)
      have h1 := hle i
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hi.ne'
      · have : ((M i).degree v : ℚ) = 1 := by linarith
        exact_mod_cast this
    · intro j _
      apply mul_nonneg (hfc.2.1 j)
      have : ((M j).degree v : ℚ) ≤ 1 := by exact_mod_cast hle j
      linarith
  have good_of_pos : ∀ {G : SimpleGraph V} {ι : Type} [Fintype ι] {M : ι → SimpleGraph V} {w : ι → ℚ} (hfc : IsFracColouring G M w) (hD : 0 < G.maxDegree) {i : ι} (hi : 0 < w i), Good G (M i) := by
    intro G ι _ M w hfc hD i hi
    exact ⟨hfc.1 i, covers_of_pos hfc hD hi⟩
  have fails_large : ∀ {G : SimpleGraph V} {M : SimpleGraph V} (hM : Good G M) {S : Finset V} (hS : Fails G M S), G.maxDegree ≤ S.card := by
    intro G M hM S hS
    by_contra hlt
    push Not at hlt
    have h1 := two_mul_slack G hS.1
    have h2 := two_mul_exc M hS.1
    have h3 := ecross_self_le_int G S
    have h4 : (0 : ℤ) ≤ ecross M S S := Nat.cast_nonneg _
    have hpos : (1 : ℤ) ≤ S.card := by exact_mod_cast hS.1.pos
    have hlt' : (S.card : ℤ) + 1 ≤ G.maxDegree := by exact_mod_cast hlt
    have h5 := hS.2
    nlinarith
  have slack_nonneg_of_frac : ∀ {G : SimpleGraph V} {ι : Type} [Fintype ι] {M : ι → SimpleGraph V} {w : ι → ℚ} (hfc : IsFracColouring G M w) (hD : 0 < G.maxDegree) {S : Finset V} (hS : Odd S.card), 0 ≤ slack G S := by
    intro G ι _ M w hfc hD S hS
    have e := expect_exc hfc hD hS
    have : 0 ≤ ∑ i, w i * (exc (M i) S : ℚ) := sum_nonneg fun i _ =>
      mul_nonneg (hfc.2.1 i) (by exact_mod_cast exc_nonneg G (M i) (hfc.1 i) hS)
    rw [e] at this
    have hD' : (0 : ℚ) < G.maxDegree := by exact_mod_cast hD
    have : (0 : ℚ) ≤ slack G S := by
      by_contra h; push Not at h
      have : (slack G S : ℚ) / G.maxDegree < 0 := div_neg_of_neg_of_pos h hD'
      linarith
    exact_mod_cast this
  have pointwise_charge : ∀ {G : SimpleGraph V} {ι : Type} [Fintype ι] {M : ι → SimpleGraph V} {w : ι → ℚ} (hfc : IsFracColouring G M w) (hD : 3 ≤ G.maxDegree) {S : Finset V} (hSF : S ∈ failFam G M w) (i : ι) (hi : 0 < w i), (slack G S : ℚ) * (if EvS G M w S i then 1 else 0) + (if Fails G (M i) S then 1 else 0) ≤ (exc (M i) S : ℚ) := by
    intro G ι _ M w hfc hD S hSF i hi
    have hD0 : 0 < G.maxDegree := by omega
    have hGi := good_of_pos hfc hD0 hi
    obtain ⟨j, hj, hSj⟩ := ((mem_filter' _).1 hSF).2
    have hGj := good_of_pos hfc hD0 hj
    by_cases hF : Fails G (M i) S
    · have hE : EvS G M w S i := ⟨S, hSF, close_refl S, hF⟩
      rw [if_pos hE, if_pos hF]
      have : slack G S + 1 ≤ exc (M i) S := hF.2
      have : (slack G S : ℚ) + 1 ≤ exc (M i) S := by exact_mod_cast this
      linarith
    · rw [if_neg hF]
      by_cases hE : EvS G M w S i
      · rw [if_pos hE]
        obtain ⟨T, _, hc, hT⟩ := hE
        have hne : S ≠ T := fun h => hF (h ▸ hT)
        have key : slack G S ≤ exc (M i) S := by
          rcases close_nested hD hGj hGi hSj hT hne hc with ⟨hsub, hcard⟩ | ⟨hsub, hcard⟩
          · have hTeq : T = S ∪ (T \ S) := (union_sdiff_of_subset hsub).symm
            have hT' : Fails G (M i) (S ∪ (T \ S)) := hTeq ▸ hT
            obtain ⟨-, -, hsl, hex⟩ := close_equal hGj hGi disjoint_sdiff hcard hSj hT'
            have := (hex (M i) (hfc.1 i)).2
            have hTf := hT'.2
            rw [hsl] at hTf
            omega
          · have hSeq : S = T ∪ (S \ T) := (union_sdiff_of_subset hsub).symm
            have hS' : Fails G (M j) (T ∪ (S \ T)) := hSeq ▸ hSj
            obtain ⟨-, -, hsl, hex⟩ := close_equal hGi hGj disjoint_sdiff hcard hT hS'
            have := (hex (M i) (hfc.1 i)).1
            have hTf := hT.2
            rw [← hSeq] at hsl this
            rw [← hsl] at hTf
            omega
        have : (slack G S : ℚ) ≤ exc (M i) S := by exact_mod_cast key
        linarith
      · rw [if_neg hE]
        have := exc_nonneg G (M i) (hfc.1 i) ((mem_filter' _).1 hSF).2.choose_spec.2.1
        have : (0 : ℚ) ≤ exc (M i) S := by exact_mod_cast this
        linarith
  have neighbourhood_prob : ∀ {G : SimpleGraph V} {ι : Type} [Fintype ι] {M : ι → SimpleGraph V} {w : ι → ℚ} (hfc : IsFracColouring G M w) (hD : 3 ≤ G.maxDegree) {S : Finset V} (hSF : S ∈ failFam G M w), prob w (EvS G M w S) < 1 / (G.maxDegree : ℚ) := by
    intro G ι _ M w hfc hD S hSF
    have hD0 : 0 < G.maxDegree := by omega
    have hDq : (0 : ℚ) < G.maxDegree := by exact_mod_cast hD0
    obtain ⟨j, hj, hSj⟩ := ((mem_filter' _).1 hSF).2
    have hodd := hSj.1
    set t : ℚ := (slack G S : ℚ)
    have ht0 : 0 ≤ t := by
      have := slack_nonneg_of_frac hfc hD0 hodd
      simp only [t]; exact_mod_cast this
    -- Σ w_i (t·1_E + 1_F) ≤ Σ w_i ex_i = t/Δ
    have hpt : ∀ i, w i * (t * (if EvS G M w S i then 1 else 0) +
        (if Fails G (M i) S then 1 else 0)) ≤ w i * (exc (M i) S : ℚ) := by
      intro i
      rcases (hfc.2.1 i).lt_or_eq with hi | hi
      · exact mul_le_mul_of_nonneg_left (pointwise_charge hfc hD hSF i hi) hi.le
      · rw [← hi]; simp
    have hsum := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => hpt i
    rw [expect_exc hfc hD0 hodd] at hsum
    have hsplit : ∑ i, w i * (t * (if EvS G M w S i then 1 else 0) +
        (if Fails G (M i) S then 1 else 0)) =
        t * prob w (EvS G M w S) + prob w (fun i => Fails G (M i) S) := by
      unfold prob
      rw [sum_filter, sum_filter, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hsplit] at hsum
    -- P(F_S) > 0
    have hF : w j ≤ prob w (fun i => Fails G (M i) S) := by
      unfold prob
      exact single_le_sum (fun i _ => hfc.2.1 i) ((mem_filter' _).2 ⟨mem_univ _, hSj⟩)
    have hlt : t * prob w (EvS G M w S) < t / G.maxDegree := by linarith
    have htpos : 0 < t := by
      rcases ht0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hlt; simp at hlt
    rw [div_eq_mul_one_div] at hlt
    exact lt_of_mul_lt_mul_left hlt htpos.le
  have three_le_maxDegree : ∀ {G : SimpleGraph V} (hn : Fintype.card V + 4 ≤ 3 * G.maxDegree), 3 ≤ G.maxDegree := by
    intro G hn
    rcases isEmpty_or_nonempty V with hV | hV
    · have : G.maxDegree ≤ 0 := G.maxDegree_le_of_forall_degree_le 0 fun v => isEmptyElim v
      omega
    · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      have := G.degree_lt_card_verts v
      omega
  have theorem_P : ∀ {G : SimpleGraph V} {ι : Type} [Fintype ι] {M : ι → SimpleGraph V} {w : ι → ℚ} (hn : Fintype.card V + 4 ≤ 3 * G.maxDegree) (hfc : IsFracColouring G M w), (∀ i, 0 < w i → Covers G (M i)) ∧ prob w (fun i => ¬ Peels G (M i)) < (packC G.maxDegree : ℚ) / G.maxDegree := by
    intro G ι _ M w hn hfc
    have hD := three_le_maxDegree hn
    have hD0 : 0 < G.maxDegree := by omega
    have hDq : (0 : ℚ) < G.maxDegree := by exact_mod_cast hD0
    refine ⟨fun i hi => covers_of_pos hfc hD0 hi, ?_⟩
    set F := failFam G M w
    -- a maximal packing
    set Adm := F.powerset.filter (fun P => ∀ S ∈ P, ∀ T ∈ P, S ≠ T → ¬ Close S T)
    have hAdm : (∅ : Finset (Finset V)) ∈ Adm := by simp [Adm]
    obtain ⟨P, hPmax⟩ := exists_maximal (s := Adm) ⟨_, hAdm⟩
    have hPA := hPmax.1
    have hPF : P ⊆ F := mem_powerset.1 ((mem_filter' _).1 hPA).1
    have hPsep := ((mem_filter' _).1 hPA).2
    -- every member of 𝓕 is close to a member of 𝓟
    have hcover : ∀ T ∈ F, ∃ S ∈ P, Close S T := by
      intro T hT
      by_contra hno
      push Not at hno
      have hins : insert T P ∈ Adm := by
        refine (mem_filter' _).2 ⟨mem_powerset.2 (insert_subset hT hPF), ?_⟩
        intro A hA B hB hAB
        rcases mem_insert.1 hA with hA' | hA' <;> rcases mem_insert.1 hB with hB' | hB'
        · exact absurd (hA'.trans hB'.symm) hAB
        · subst hA'; exact fun h => hno B hB' (close_comm.1 h)
        · subst hB'; exact hno A hA'
        · exact hPsep A hA' B hB' hAB
      have := hPmax.2 hins (subset_insert T P)
      have hTP : T ∈ P := this (mem_insert_self T P)
      exact hno T hTP (close_refl T)
    -- the union bound
    have hunion : prob w (fun i => ¬ Peels G (M i)) ≤ ∑ S ∈ P, prob w (EvS G M w S) := by
      have hnn : ∀ i S, 0 ≤ (if EvS G M w S i then w i else 0) := fun i S => by
        split_ifs <;> simp [hfc.2.1 i]
      unfold prob
      rw [sum_filter]
      calc _ ≤ ∑ i, ∑ S ∈ P, (if EvS G M w S i then w i else 0) := by
            refine sum_le_sum fun i _ => ?_
            split_ifs with hbad
            · exact sum_nonneg fun S _ => hnn i S
            rcases (hfc.2.1 i).lt_or_eq with hpos | hzero
            · have hfail : ∃ S', Fails G (M i) S' := by
                by_contra hno
                push Not at hno
                apply hbad
                refine ⟨hfc.1 i, covers_of_pos hfc hD0 hpos, fun S hS => ?_⟩
                by_contra h
                exact hno S ⟨hS, lt_of_not_ge h⟩
              obtain ⟨S', hS'⟩ := hfail
              have hS'F : S' ∈ F := (mem_filter' _).2 ⟨mem_univ _, i, hpos, hS'⟩
              obtain ⟨S, hSP, hc⟩ := hcover S' hS'F
              have hE : EvS G M w S i := ⟨S', hS'F, hc, hS'⟩
              have := single_le_sum (f := fun S => if EvS G M w S i then w i else 0)
                (fun S _ => hnn i S) hSP
              simp only [if_pos hE] at this
              exact this
            · rw [← hzero]; simp
        _ = ∑ S ∈ P, prob w (EvS G M w S) := by
            rw [sum_comm]; exact sum_congr rfl fun S _ => by unfold prob; rw [sum_filter]; congr!
    -- the packing bound
    have hpack : P.card ≤ packC G.maxDegree := by
      apply packing hn
      · intro S hS
        obtain ⟨i, hi, hSi⟩ := ((mem_filter' _).1 (hPF hS)).2
        exact ⟨hSi.1, fails_large (good_of_pos hfc hD0 hi) hSi⟩
      · intro S hS T hT hST
        obtain ⟨i, hi, hSi⟩ := ((mem_filter' _).1 (hPF hS)).2
        obtain ⟨j, hj, hTj⟩ := ((mem_filter' _).1 (hPF hT)).2
        exact ⟨pairOK_of_fails (good_of_pos hfc hD0 hi) (good_of_pos hfc hD0 hj) hSi hTj,
          hPsep S hS T hT hST⟩
    have hpackq : (P.card : ℚ) ≤ packC G.maxDegree := by exact_mod_cast hpack
    have hCpos : (0 : ℚ) < packC G.maxDegree := by
      have : 0 < packC G.maxDegree := by unfold packC; split_ifs <;> omega
      exact_mod_cast this
    rcases P.eq_empty_or_nonempty with hPe | hPne
    · rw [hPe, sum_empty] at hunion
      have : (0 : ℚ) < (packC G.maxDegree : ℚ) / G.maxDegree := div_pos hCpos hDq
      linarith
    · have hlt : ∑ S ∈ P, prob w (EvS G M w S) < ∑ _S ∈ P, 1 / (G.maxDegree : ℚ) :=
        sum_lt_sum_of_nonempty hPne fun S hS => neighbourhood_prob hfc hD (hPF hS)
      rw [sum_const, nsmul_eq_mul] at hlt
      have : (P.card : ℚ) * (1 / G.maxDegree) ≤ (packC G.maxDegree : ℚ) / G.maxDegree := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hpackq hDq.le
      linarith
  have exists_peeling : ∀ {G : SimpleGraph V} {ι : Type} [Fintype ι] {M : ι → SimpleGraph V} {w : ι → ℚ} (hn : Fintype.card V + 4 ≤ 3 * G.maxDegree) (hfc : IsFracColouring G M w), ∃ i, 0 < w i ∧ Peels G (M i) := by
    intro G ι _ M w hn hfc
    have hD := three_le_maxDegree hn
    have hDq : (0 : ℚ) < G.maxDegree := by exact_mod_cast (show 0 < G.maxDegree by omega)
    obtain ⟨-, hlt⟩ := theorem_P hn hfc
    have hle : (packC G.maxDegree : ℚ) / G.maxDegree ≤ 1 := by
      rw [div_le_one hDq]; exact_mod_cast packC_le _ hD
    have hsplit : prob w (fun i => ¬ Peels G (M i)) + prob w (fun i => Peels G (M i)) = 1 := by
      unfold prob
      rw [sum_filter, sum_filter, ← sum_add_distrib, ← hfc.2.2.1]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : Peels G (M i) <;> simp [h]
    by_contra hno
    push Not at hno
    have : prob w (fun i => Peels G (M i)) ≤ 0 := by
      unfold prob
      exact sum_nonpos fun i hi => by
        have := hno i
        have hp := ((mem_filter' _).1 hi).2
        by_contra h; push Not at h; exact this h hp
    linarith
  have nb_resid : ∀ {G : SimpleGraph V} {M : SimpleGraph V} (hMG : M ≤ G) {H : SimpleGraph V} (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ ¬ M.Adj u v) (v : V) (X : Finset V), nb H v X + nb M v X = nb G v X := by
    intro G M hMG H hH v X
    rw [nb_eq_sum, nb_eq_sum, nb_eq_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    have h := hH v u
    by_cases h1 : G.Adj v u <;> by_cases h2 : M.Adj v u
    · have : ¬ H.Adj v u := fun h' => (h.1 h').2 h2
      simp [h1, h2, this]
    · have : H.Adj v u := h.2 ⟨h1, h2⟩
      simp [h1, h2, this]
    · exact absurd (hMG h2) h1
    · have : ¬ H.Adj v u := fun h' => h1 (h.1 h').1
      simp [h1, h2, this]
  have degree_le_of_le : ∀ {G : SimpleGraph V} {M : SimpleGraph V} (hMG : M ≤ G) (v : V), M.degree v ≤ G.degree v := by
    intro G M hMG v
    rw [← nb_univ, ← nb_univ]; exact nb_mono_graph hMG v univ
  have one_le_maxDegree_of_covers : ∀ {G : SimpleGraph V} {M : SimpleGraph V} (hM : IsMatchingIn G M) (hC : Covers G M) (v : V), 1 ≤ G.maxDegree := by
    intro G M hM hC v
    by_contra h
    have h0 : G.maxDegree = 0 := by omega
    have hv : G.degree v = G.maxDegree := by
      have := G.degree_le_maxDegree v; omega
    have := hC v hv
    have := degree_le_of_le hM.1 v
    omega
  have residual_slack : ∀ {G : SimpleGraph V} {M : SimpleGraph V} (hP : Peels G M) (H : SimpleGraph V) (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ ¬ M.Adj u v), H.maxDegree = G.maxDegree - 1 ∧ ∀ S : Finset V, Odd S.card → slackAt H (G.maxDegree - 1) S = slack G S - exc M S ∧ 0 ≤ slackAt H (G.maxDegree - 1) S := by
    intro G M hP H hH
    obtain ⟨hM, hC, hex⟩ := hP
    have hdeg : ∀ v, H.degree v + M.degree v = G.degree v := by
      intro v; rw [← nb_univ, ← nb_univ, ← nb_univ]; exact nb_resid hM.1 hH v univ
    constructor
    · rcases isEmpty_or_nonempty V with hV | hV
      · have h1 : H.maxDegree ≤ 0 := H.maxDegree_le_of_forall_degree_le 0 fun v => isEmptyElim v
        have h2 : G.maxDegree ≤ 0 := G.maxDegree_le_of_forall_degree_le 0 fun v => isEmptyElim v
        omega
      · apply le_antisymm
        · apply H.maxDegree_le_of_forall_degree_le
          intro v
          have := hdeg v
          have := G.degree_le_maxDegree v
          by_cases hv : G.degree v = G.maxDegree
          · have := hC v hv; omega
          · omega
        · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
          have := hC v hv.symm
          have := hdeg v
          have := H.degree_le_maxDegree v
          omega
    · intro S hS
      obtain ⟨v, -⟩ := card_pos.1 hS.pos
      have hD1 := one_le_maxDegree_of_covers hM hC v
      have e1 := two_mul_slackAt H (G.maxDegree - 1) hS
      have e2 := two_mul_slack G hS
      have e3 := two_mul_exc M hS
      have hsum : ecross H S S + ecross M S S = ecross G S S := by
        unfold ecross; rw [← sum_add_distrib]
        exact sum_congr rfl fun v _ => nb_resid hM.1 hH v S
      have hsum' : (ecross H S S : ℤ) + ecross M S S = ecross G S S := by exact_mod_cast hsum
      have hcast : ((G.maxDegree - 1 : ℕ) : ℤ) = (G.maxDegree : ℤ) - 1 := by
        push_cast [Nat.cast_sub hD1]; rfl
      rw [hcast] at e1
      have key : slackAt H (G.maxDegree - 1) S = slack G S - exc M S := by
        have : 2 * slackAt H (G.maxDegree - 1) S = 2 * (slack G S - exc M S) := by
          linear_combination e1 - e2 + e3 - hsum'
        linarith
      exact ⟨key, by rw [key]; linarith [hex S hS]⟩
  have residual_slack_sdiff : ∀ {G : SimpleGraph V} {M : SimpleGraph V} (hP : Peels G M), ∀ S : Finset V, Odd S.card → 0 ≤ slackAt (G \ M) (G.maxDegree - 1) S := by
    intro G M hP
    exact fun S hS => ((residual_slack hP (G \ M) fun u v => SimpleGraph.sdiff_adj ..).2 S hS).2
  have overfull_of_neg_slack : ∀ {G : SimpleGraph V} {S : Finset V} (hS : Odd S.card) (hneg : slack G S < 0), G.maxDegree * (S.card / 2) < eIn G S ∧ (restr G S).maxDegree = G.maxDegree := by
    intro G S hS hneg
    have hhalf : S.card / 2 = (S.card - 1) / 2 := by obtain ⟨m, hm⟩ := hS; omega
    constructor
    · unfold slack slackAt at hneg
      rw [hhalf]
      exact_mod_cast (show ((G.maxDegree * ((S.card - 1) / 2) : ℕ) : ℤ) < eIn G S by
        rw [Nat.cast_mul]; linarith)
    · apply le_antisymm
      · apply SimpleGraph.maxDegree_le_of_forall_degree_le
        intro v
        rw [degree_restr]
        split_ifs
        · exact (nb_le_degree G v S).trans (G.degree_le_maxDegree v)
        · exact Nat.zero_le _
      · by_contra hlt
        push Not at hlt
        have hall : ∀ v ∈ S, nb G v S + 1 ≤ G.maxDegree := by
          intro v hv
          have := (restr G S).degree_le_maxDegree v
          rw [degree_restr, if_pos hv] at this
          omega
        have h1 : ecross G S S ≤ S.card * (G.maxDegree - 1) := by
          unfold ecross
          calc ∑ v ∈ S, nb G v S ≤ ∑ _v ∈ S, (G.maxDegree - 1) :=
                sum_le_sum fun v hv => by have := hall v hv; omega
            _ = S.card * (G.maxDegree - 1) := by rw [sum_const, smul_eq_mul]
        have hD1 : 1 ≤ G.maxDegree := by
          obtain ⟨v, hv⟩ := card_pos.1 hS.pos
          have := hall v hv; omega
        have h1' : (ecross G S S : ℤ) ≤ S.card * ((G.maxDegree : ℤ) - 1) := by
          have : ((S.card * (G.maxDegree - 1) : ℕ) : ℤ) = S.card * ((G.maxDegree : ℤ) - 1) := by
            push_cast [Nat.cast_sub hD1]; ring
          rw [← this]; exact_mod_cast h1
        have h2 := ecross_self_le_int G S
        have h3 := two_mul_slack G hS
        have hs1 : (1 : ℤ) ≤ S.card := by exact_mod_cast hS.pos
        nlinarith
  -- ### Edmonds' theorem (H1) in the form used by Corollary P1
  have pairs_eq : ∀ (G : SimpleGraph V) (S : Finset V),
      ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card = ecross G S S := by
    intro G S
    rw [card_filter, sum_product]
    exact sum_congr rfl fun v _ => (nb_eq_sum G v S).symm
  have hE : ∀ G : SimpleGraph V, 0 < G.maxDegree →
      (∀ S : Finset V, Odd S.card → 0 ≤ slack G S) →
      ∃ (k : ℕ) (M : Fin k → SimpleGraph V) (w : Fin k → ℚ), IsFracColouring G M w := by
    intro G hD hs
    obtain ⟨k, M, w, hm, hw, hsum, hmarg⟩ := h1 V G hD (fun S hS => by
      rw [pairs_eq]
      have h2 := two_mul_slack G hS
      have h3 := hs S hS
      have hpos : 1 ≤ S.card := hS.pos
      have h4 : (ecross G S S : ℤ) ≤ (G.maxDegree : ℤ) * ((S.card : ℤ) - 1) := by linarith
      have e : ((G.maxDegree * (S.card - 1) : ℕ) : ℤ) = (G.maxDegree : ℤ) * ((S.card : ℤ) - 1) := by
        push_cast [Nat.cast_sub hpos]; ring
      exact_mod_cast h4.trans e.symm.le)
    refine ⟨k, M, w, fun i => ⟨(hm i).1, fun v => ?_⟩, hw, hsum, hmarg⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact card_le_one.2 fun a ha b hb => (hm i).2 v a b
      ((SimpleGraph.mem_neighborFinset _ _ _).1 ha) ((SimpleGraph.mem_neighborFinset _ _ _).1 hb)
  -- ### Corollary P1 (conditional on Edmonds, which is now `hE`)
  have exists_peeling_of_edmonds : ∀ (G : SimpleGraph V), Fintype.card V + 4 ≤ 3 * G.maxDegree →
      (∀ S : Finset V, Odd S.card → 0 ≤ slack G S) → ∃ M, Peels G M := by
    intro G hn hslack
    have hD := three_le_maxDegree hn
    obtain ⟨k, M, w, hfc⟩ := hE G (by omega) hslack
    obtain ⟨i, -, hi⟩ := exists_peeling hn hfc
    exact ⟨M i, hi⟩
  have peel_step : ∀ (G : SimpleGraph V), Fintype.card V + 4 ≤ 3 * G.maxDegree →
      (∀ S : Finset V, Odd S.card → 0 ≤ slack G S) →
      (∀ H : SimpleGraph V, H.maxDegree = G.maxDegree - 1 →
        (∀ S : Finset V, Odd S.card → 0 ≤ slackAt H (G.maxDegree - 1) S) →
          EdgeColourable H (G.maxDegree - 1)) →
      EdgeColourable G G.maxDegree := by
    intro G hn hslack hlow
    have hD := three_le_maxDegree hn
    obtain ⟨M, hP⟩ := exists_peeling_of_edmonds G hn hslack
    set H : SimpleGraph V := G \ M
    have hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ ¬ M.Adj u v := fun u v => SimpleGraph.sdiff_adj ..
    obtain ⟨hdeg, hsl⟩ := residual_slack hP H hH
    obtain ⟨C, hCm, hCc⟩ := hlow H hdeg fun S hS => (hsl S hS).2
    refine ⟨fun i => if h : i.val = 0 then M else C ⟨i.val - 1, by omega⟩, ?_, ?_⟩
    · intro i
      by_cases h : i.val = 0
      · simp only [h, dite_true]; exact hP.1
      · simp only [h, dite_false]
        exact ⟨(hCm _).1.trans sdiff_le, (hCm _).2⟩
    · intro u v huv
      by_cases hMuv : M.Adj u v
      · exact ⟨⟨0, by omega⟩, by simpa using hMuv⟩
      · obtain ⟨j, hj⟩ := hCc u v ((hH u v).2 ⟨huv, hMuv⟩)
        refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
        simp only [Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel]
        exact hj
  have oc_reduction : (∀ H : SimpleGraph V, H.maxDegree = Fintype.card V / 3 + 1 →
      (∀ S : Finset V, Odd S.card → 0 ≤ slack H S) → EdgeColourable H H.maxDegree) →
      ∀ G : SimpleGraph V, Fintype.card V / 3 + 1 ≤ G.maxDegree →
        (∀ S : Finset V, Odd S.card → 0 ≤ slack G S) → EdgeColourable G G.maxDegree := by
    intro hbase
    suffices h : ∀ d : ℕ, ∀ G : SimpleGraph V, G.maxDegree = Fintype.card V / 3 + 1 + d →
        (∀ S : Finset V, Odd S.card → 0 ≤ slack G S) → EdgeColourable G G.maxDegree by
      intro G hG hs
      exact h (G.maxDegree - (Fintype.card V / 3 + 1)) G (by omega) hs
    intro d
    induction d with
    | zero => intro G hG hs; exact hbase G hG hs
    | succ d ih =>
      intro G hG hs
      refine peel_step G (by omega) hs fun H hH hHs => ?_
      have hH' : H.maxDegree = Fintype.card V / 3 + 1 + d := by omega
      have := ih H hH' fun S hS => by
        have := hHs S hS; unfold slack; rwa [hH]
      rwa [hH] at this
  have corollary_P1 : OCLevel (Fintype.card V / 3 + 1) →
      ∀ k, Fintype.card V / 3 + 1 ≤ k → OCLevel k := by
    intro hbase k hk G hG
    by_cases hneg : ∃ S : Finset V, Odd S.card ∧ slack G S < 0
    · exact Or.inr hneg
    · left
      push Not at hneg
      have := oc_reduction (fun H hH hs => by
        rcases hbase H hH with h | ⟨S, hS, hlt⟩
        · rwa [hH]
        · exact absurd hlt (not_lt.2 (hs S hS))) G (hG ▸ hk) hneg
      rwa [hG] at this
  -- ### Edge colourings: matchings covering the edges ↔ colourings of the line graph
  have ec_of_colorable : ∀ (G : SimpleGraph V) (k : ℕ), G.lineGraph.Colorable k →
      EdgeColourable G k := by
    intro G k hcol
    obtain ⟨c⟩ := hcol
    refine ⟨fun i => SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = i},
      fun i => ⟨?_, fun v => ?_⟩, ?_⟩
    · intro a b hab
      rw [SimpleGraph.fromEdgeSet_adj] at hab
      obtain ⟨⟨h, -⟩, -⟩ := hab
      exact (SimpleGraph.mem_edgeSet G).1 h
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine card_le_one.2 fun a ha b hb => ?_
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.fromEdgeSet_adj] at ha hb
      obtain ⟨⟨h1, e1⟩, -⟩ := ha
      obtain ⟨⟨h2, e2⟩, -⟩ := hb
      by_contra hab
      have hne : (⟨s(v, a), h1⟩ : G.edgeSet) ≠ ⟨s(v, b), h2⟩ := by
        intro h
        exact hab (Sym2.congr_right.1 (congrArg Subtype.val h))
      have hadj : G.lineGraph.Adj ⟨s(v, a), h1⟩ ⟨s(v, b), h2⟩ := by
        rw [SimpleGraph.lineGraph_adj_iff_exists]
        exact ⟨hne, v, Sym2.mem_mk_left v a, Sym2.mem_mk_left v b⟩
      exact c.valid hadj (e1.trans e2.symm)
    · intro u v huv
      refine ⟨c ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩, ?_⟩
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨(SimpleGraph.mem_edgeSet G).2 huv, rfl⟩, huv.ne⟩
  have colorable_of_ec : ∀ (G : SimpleGraph V) (k : ℕ), EdgeColourable G k →
      G.lineGraph.Colorable k := by
    intro G k hk
    obtain ⟨C, hC, hcov⟩ := hk
    have hex : ∀ e : G.edgeSet, ∃ i, (e : Sym2 V) ∈ (C i).edgeSet := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h u v => exact hcov u v he
    refine ⟨SimpleGraph.Coloring.mk (fun e => (hex e).choose) ?_⟩
    intro e₁ e₂ hadj heq
    have heq' : (hex e₁).choose = (hex e₂).choose := heq
    have m1 := (hex e₁).choose_spec
    have m2 := (hex e₂).choose_spec
    rw [heq'] at m1
    obtain ⟨i, hi⟩ : ∃ i, (hex e₂).choose = i := ⟨_, rfl⟩
    rw [hi] at m1 m2
    rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
    obtain ⟨hne, x, hx1, hx2⟩ := hadj
    obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.1 hx1
    obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.1 hx2
    rw [ha, SimpleGraph.mem_edgeSet] at m1
    rw [hb, SimpleGraph.mem_edgeSet] at m2
    have hdeg := (hC i).2 x
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    have hab : a = b := card_le_one.1 hdeg a ((SimpleGraph.mem_neighborFinset _ _ _).2 m1) b
      ((SimpleGraph.mem_neighborFinset _ _ _).2 m2)
    exact hne (Subtype.ext (by rw [ha, hb, hab]))
  -- ### Overfull subgraphs ↔ odd sets of negative slack
  have sub_max : ∀ (G : SimpleGraph V) (X : G.Subgraph),
      OMA.S_wp_overfull_conjecture.subMaxDegree X = X.spanningCoe.maxDegree := by
    intro G X
    unfold OMA.S_wp_overfull_conjecture.subMaxDegree
    have hdeg : ∀ v (hv : v ∈ X.verts), X.coe.degree ⟨v, hv⟩ = X.spanningCoe.degree v := by
      intro v hv
      rw [SimpleGraph.Subgraph.coe_degree, SimpleGraph.Subgraph.degree_spanningCoe]
    apply le_antisymm
    · apply SimpleGraph.maxDegree_le_of_forall_degree_le
      rintro ⟨v, hv⟩
      convert X.spanningCoe.degree_le_maxDegree v using 1
      convert hdeg v hv
    · apply SimpleGraph.maxDegree_le_of_forall_degree_le
      intro v
      by_cases hv : v ∈ X.verts
      · convert X.coe.degree_le_maxDegree ⟨v, hv⟩ using 1
        convert (hdeg v hv).symm
      · rw [SimpleGraph.Subgraph.degree_spanningCoe,
          SimpleGraph.Subgraph.degree_of_notMem_verts hv]
        exact Nat.zero_le _
  have edges_ncard : ∀ (G : SimpleGraph V) (X : G.Subgraph),
      X.edgeSet.ncard = X.spanningCoe.edgeFinset.card := by
    intro G X
    rw [← SimpleGraph.Subgraph.edgeSet_spanningCoe, ← SimpleGraph.coe_edgeFinset,
      Set.ncard_coe_finset]
  have neg_slack_of_overfull : ∀ (G : SimpleGraph V) (X : G.Subgraph),
      OMA.S_wp_overfull_conjecture.IsOverfull X →
      OMA.S_wp_overfull_conjecture.subMaxDegree X = G.maxDegree →
      ∃ S : Finset V, Odd S.card ∧ slack G S < 0 := by
    intro G X hov hmax
    unfold OMA.S_wp_overfull_conjecture.IsOverfull at hov
    rw [sub_max] at hov hmax
    set d := X.spanningCoe.maxDegree
    set S := X.verts.toFinset
    have hV : X.verts.ncard = S.card := Set.ncard_eq_toFinset_card' _
    rw [hV, edges_ncard] at hov
    have hdeg : ∀ v, X.spanningCoe.degree v ≤ if v ∈ S then d else 0 := by
      intro v
      split_ifs with hv
      · exact X.spanningCoe.degree_le_maxDegree v
      · rw [Set.mem_toFinset] at hv
        rw [SimpleGraph.Subgraph.degree_spanningCoe,
          SimpleGraph.Subgraph.degree_of_notMem_verts hv]
    have hsum : 2 * X.spanningCoe.edgeFinset.card ≤ S.card * d := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
      calc ∑ v, X.spanningCoe.degree v ≤ ∑ v, (if v ∈ S then d else 0) :=
            sum_le_sum fun v _ => hdeg v
        _ = S.card * d := by rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
            smul_eq_mul]
    have hodd : Odd S.card := by
      rcases Nat.even_or_odd S.card with ⟨m, hm⟩ | h
      · exfalso
        rw [hm] at hov hsum
        have : (m + m) / 2 = m := by omega
        rw [this] at hov
        nlinarith
      · exact h
    have hsub : X.spanningCoe ≤ restr G S := by
      intro v w h
      refine ⟨X.adj_sub h, ?_, ?_⟩
      · rw [Set.mem_toFinset]; exact X.edge_vert h
      · rw [Set.mem_toFinset]; exact X.edge_vert h.symm
    have hle : X.spanningCoe.edgeFinset.card ≤ eIn G S :=
      card_le_card ((SimpleGraph.edgeFinset_subset_edgeFinset).2 hsub)
    refine ⟨S, hodd, ?_⟩
    have hhalf : S.card / 2 = (S.card - 1) / 2 := by obtain ⟨m, hm⟩ := hodd; omega
    rw [hhalf, hmax] at hov
    show (G.maxDegree : ℤ) * ((S.card - 1) / 2 : ℕ) - (eIn G S : ℤ) < 0
    have : G.maxDegree * ((S.card - 1) / 2) < eIn G S := lt_of_lt_of_le hov hle
    have : ((G.maxDegree * ((S.card - 1) / 2) : ℕ) : ℤ) < (eIn G S : ℤ) := by exact_mod_cast this
    rw [Nat.cast_mul] at this
    linarith
  have overfull_of_neg : ∀ (G : SimpleGraph V) (S : Finset V), Odd S.card → slack G S < 0 →
      ∃ X : G.Subgraph, OMA.S_wp_overfull_conjecture.IsOverfull X ∧
        OMA.S_wp_overfull_conjecture.subMaxDegree X = G.maxDegree := by
    intro G S hS hneg
    obtain ⟨h1, h2⟩ := overfull_of_neg_slack hS hneg
    set X : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V)
    have hX : X.spanningCoe = restr G S := by
      ext v w
      show (v ∈ (S : Set V) ∧ w ∈ (S : Set V) ∧ G.Adj v w) ↔ (G.Adj v w ∧ v ∈ S ∧ w ∈ S)
      simp only [mem_coe]
      tauto
    have hmax : X.spanningCoe.maxDegree = G.maxDegree := by
      rw [← h2]
      congr!
    have hE : X.edgeSet.ncard = eIn G S := by
      rw [edges_ncard]
      show _ = (restr G S).edgeFinset.card
      congr!
    have hV : X.verts.ncard = S.card := Set.ncard_coe_finset S
    refine ⟨X, ?_, ?_⟩
    · unfold OMA.S_wp_overfull_conjecture.IsOverfull
      rw [sub_max, hmax, hE, hV]
      exact h1
    · rw [sub_max, hmax]
  -- ### The reduction
  have hdeg₁ : Fintype.card V / 3 + 1 ≤ G₀.maxDegree := by
    by_contra h
    have h3 : 3 * G₀.maxDegree ≤ Fintype.card V := by omega
    have h3' : (3 * G₀.maxDegree : ℝ) ≤ Fintype.card V := by exact_mod_cast h3
    linarith
  have hbase : OCLevel (Fintype.card V / 3 + 1) := by
    intro H hH
    by_cases hcol : H.lineGraph.Colorable H.maxDegree
    · left
      rw [← hH]
      exact ec_of_colorable H _ hcol
    · right
      obtain ⟨X, hX, hXd⟩ := h2 V H hn₀ hH hcol
      exact neg_slack_of_overfull H X hX hXd
  rcases corollary_P1 hbase G₀.maxDegree hdeg₁ G₀ rfl with hec | ⟨S, hS, hneg⟩
  · exfalso
    have hle := (colorable_of_ec G₀ _ hec).chromaticNumber_le
    unfold OMA.S_wp_overfull_conjecture.IsClassTwo at hc₀
    rw [hc₀] at hle
    exact absurd (ENat.natCast_le_natCast.1 hle) (by omega)
  · exact overfull_of_neg G₀ S hS hneg

end OMA.R_wp_overfull_conjecture_R3_H2_R1
