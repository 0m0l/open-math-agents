import OMAStatements.S_mo_178545

/-!
# Proof for MathOverflow 178545

Proves `OMA.S_mo_178545.main`: for every `k : ℕ`, taking `P = pathGraph (k + 2)` and
`S = starGraph (0 : Fin (k + 2))`,
1. Both `P` and `S` are trees on `k + 2` vertices, so each has a unique spanning tree and
   `criticalOrder = 1`.
2. On `S`, the center `0` has degree `k + 1 > k`, so it can never fire with `k` total chips; every
   firing occurs at a leaf of degree `1` and decreases the chip count off `0` by `1`, giving
   maximum duration `k`.
3. On `P`, an edge-chip invariant for legal firing sequences implies that at least one vertex never
   fires and bounds each contiguous active block `[a, b]` containing `m` initial chips by
   `(m + 2).choose 3`; superadditivity yields the global upper bound `(k + 2).choose 3`.
   Inductively shifting all `k` chips from vertex `0` to `{1, ..., k}` achieves `(k + 2).choose 3`.
-/

namespace OMA.P_mo_178545

open Finset OMA.S_mo_178545
open scoped Classical

section GeneralGraph

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma fire_nonneg (G : SimpleGraph V) {x : V → ℤ}
    (hx : ∀ i, 0 ≤ x i) {v : V} (hv : (G.degree v : ℤ) ≤ x v) : ∀ u, 0 ≤ fire G x v u := by
  intro u
  dsimp [fire]
  by_cases huv : u = v
  · subst huv
    have hnot : ¬ G.Adj u u := G.loopless.irrefl u
    simp only [↓reduceIte, hnot]
    linarith [hx u]
  · simp only [huv, ↓reduceIte]
    have h1 : (0 : ℤ) ≤ if G.Adj v u then 1 else 0 := by split_ifs <;> norm_num
    linarith [hx u]

private lemma sum_fire (G : SimpleGraph V) (x : V → ℤ) (v : V) :
    ∑ u, fire G x v u = ∑ u, x u := by
  simp only [fire, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  have hadj : ∑ u : V, (if G.Adj v u then (1 : ℤ) else 0) = (G.degree v : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  rw [hadj]
  ring

private inductive ListPlays (G : SimpleGraph V) : (V → ℤ) → List V → (V → ℤ) → Prop
  | nil (x) : ListPlays G x [] x
  | cons {x y vs} (v : V) (legal : (G.degree v : ℤ) ≤ x v)
      (tail : ListPlays G (fire G x v) vs y) : ListPlays G x (v :: vs) y

private lemma listPlays_of_plays (G : SimpleGraph V) {x y : V → ℤ} {l : ℕ}
    (h : Plays G x l y) : ∃ vs : List V, vs.length = l ∧ ListPlays G x vs y := by
  induction h with
  | nil x => exact ⟨[], rfl, ListPlays.nil x⟩
  | cons v legal _ ih =>
    rcases ih with ⟨vs, hlen, hlp⟩
    exact ⟨v :: vs, by simp [hlen], ListPlays.cons v legal hlp⟩

private lemma listPlays_nonneg (G : SimpleGraph V) {x y : V → ℤ} {vs : List V}
    (hx : ∀ i, 0 ≤ x i) (h : ListPlays G x vs y) : ∀ i, 0 ≤ y i := by
  induction h with
  | nil _ => exact hx
  | cons _ legal _ ih => exact ih (fire_nonneg G hx legal)

private lemma listPlays_sum (G : SimpleGraph V) {x y : V → ℤ} {vs : List V}
    (h : ListPlays G x vs y) : ∑ i, y i = ∑ i, x i := by
  induction h with
  | nil _ => rfl
  | cons v _ _ ih => rw [ih, sum_fire]

private lemma listPlays_balance (G : SimpleGraph V) {x y : V → ℤ}
    {vs : List V} (h : ListPlays G x vs y) (i : V) :
    y i = x i - (G.degree i : ℤ) * (vs.count i : ℤ) +
      ∑ j ∈ G.neighborFinset i, (vs.count j : ℤ) := by
  induction h with
  | nil _ => simp
  | @cons x y vs v _ _ ih =>
    rw [ih]
    have hcnt_self : ((v :: vs).count i : ℤ) = (vs.count i : ℤ) + if i = v then 1 else 0 := by
      rw [List.count_cons]
      by_cases hiv : i = v
      · subst hiv; simp
      · simp [Ne.symm hiv, hiv]
    have hcnt_nbr : ∑ j ∈ G.neighborFinset i, ((v :: vs).count j : ℤ) =
        (∑ j ∈ G.neighborFinset i, (vs.count j : ℤ)) + if G.Adj v i then 1 else 0 := by
      have hterm : ∀ j, ((v :: vs).count j : ℤ) =
          (vs.count j : ℤ) + if j = v then 1 else 0 := by
        intro j
        rw [List.count_cons]
        by_cases hjv : j = v
        · subst hjv; simp
        · simp [Ne.symm hjv, hjv]
      simp_rw [hterm, sum_add_distrib, sum_ite_eq', SimpleGraph.mem_neighborFinset, G.adj_comm]
    dsimp [fire]
    rw [hcnt_self, hcnt_nbr]
    by_cases hiv : i = v
    · subst hiv; simp; ring
    · by_cases hadj : G.Adj v i <;> simp [hiv, hadj]; ring

private lemma card_edgeFinset_insert (G : SimpleGraph V)
    (a : V) (T₀ : Finset V) (ha : a ∉ T₀) :
    (G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ insert a T₀)).card =
      (G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T₀)).card +
        ((G.neighborFinset a).filter (· ∈ T₀)).card := by
  let S := G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ insert a T₀)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun e => a ∈ e)
  rw [← hsplit, add_comm]
  congr 1
  · congr 1
    ext e
    simp only [S, mem_filter, mem_insert]
    constructor
    · rintro ⟨⟨heG, hw⟩, hna⟩
      exact ⟨heG, fun w hwe => (hw w hwe).resolve_left fun h => hna (h ▸ hwe)⟩
    · rintro ⟨heG, hw⟩
      exact ⟨⟨heG, fun w hwe => Or.inr (hw w hwe)⟩, fun hae => ha (hw a hae)⟩
  · symm
    refine Finset.card_bij (fun j _ => s(a, j)) ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hj
      simp only [S, mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_iff]
      refine ⟨⟨hj.1, ?_⟩, Or.inl trivial⟩
      intro w hw
      rcases hw with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem hj.2
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hj₁ hj₂
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h hj₂.1.ne
    · intro e he
      simp only [S, mem_filter, SimpleGraph.mem_edgeFinset] at he
      rcases he with ⟨⟨heG, heT⟩, hae⟩
      induction e with
      | h u v =>
        simp only [Sym2.mem_iff] at hae
        rcases hae with rfl | rfl
        · refine ⟨v, ?_, rfl⟩
          simp only [mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨heG, (mem_insert.mp (heT v (by simp))).resolve_left heG.ne.symm⟩
        · refine ⟨u, ?_, Sym2.eq_swap⟩
          simp only [mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨heG.symm, (mem_insert.mp (heT u (by simp))).resolve_left heG.ne⟩

private lemma listPlays_edge_lower (G : SimpleGraph V) {x y : V → ℤ}
    {vs : List V} (hx : ∀ i, 0 ≤ x i) (h : ListPlays G x vs y) :
    ∀ T : Finset V, (∀ v ∈ T, v ∈ vs) →
      ((G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T)).card : ℤ) ≤ ∑ v ∈ T, y v := by
  induction h with
  | nil _ =>
    intro T hT
    have hTe : T = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by simpa using hT v hv
    subst hTe
    have hempty : G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ (∅ : Finset V)) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun e he => ?_
      rw [mem_filter] at he
      induction e with
      | h u _ => exact absurd (he.2 u (by simp)) (Finset.notMem_empty u)
    rw [hempty]
    simp
  | @cons x y vs a legal tail ih =>
    intro T hT
    have hx' : ∀ i, 0 ≤ fire G x a i := fire_nonneg G hx legal
    by_cases ha_vs : a ∈ vs
    · refine ih hx' T fun v hv => ?_
      rcases List.mem_cons.mp (hT v hv) with rfl | hmem
      · exact ha_vs
      · exact hmem
    · by_cases ha_T : a ∈ T
      · let T₀ := T.erase a
        have hT₀ : ∀ v ∈ T₀, v ∈ vs := by
          intro v hv
          exact (List.mem_cons.mp (hT v (mem_of_mem_erase hv))).resolve_left (ne_of_mem_erase hv)
        have ih_sub := ih hx' T₀ hT₀
        have hbal := listPlays_balance G tail a
        have hcnt_a : vs.count a = 0 := List.count_eq_zero.mpr ha_vs
        have hya_ge : (((G.neighborFinset a).filter (· ∈ T₀)).card : ℤ) ≤ y a := by
          rw [hbal, hcnt_a, Nat.cast_zero, mul_zero, sub_zero]
          have ha_nonneg : 0 ≤ fire G x a a := hx' a
          have hcard_eq : (((G.neighborFinset a).filter (· ∈ T₀)).card : ℤ) =
              ∑ _j ∈ (G.neighborFinset a).filter (· ∈ T₀), (1 : ℤ) := by simp
          have hsum_ge : (((G.neighborFinset a).filter (· ∈ T₀)).card : ℤ) ≤
              ∑ j ∈ G.neighborFinset a, (vs.count j : ℤ) := by
            rw [hcard_eq]
            refine (Finset.sum_le_sum fun j hj => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by omega)
            have hpos : 1 ≤ vs.count j := List.count_pos_iff.mpr (hT₀ j (mem_filter.mp hj).2)
            omega
          linarith
        have hcard := card_edgeFinset_insert G a T₀ (notMem_erase a T)
        rw [insert_erase ha_T] at hcard
        rw [hcard, Nat.cast_add, ← add_sum_erase T y ha_T]
        linarith
      · refine ih hx' T fun v hv => ?_
        rcases List.mem_cons.mp (hT v hv) with rfl | hmem
        · exact absurd hv ha_T
        · exact hmem

omit [Fintype V] [DecidableEq V] in
private lemma criticalOrder_eq_one_of_isTree {G : SimpleGraph V} (hG : G.IsTree) :
    criticalOrder G = 1 := by
  have hmin : Minimal SimpleGraph.Connected G := SimpleGraph.isTree_iff_minimal_connected.mp hG
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b =>
      Subtype.ext ((le_antisymm a.2.1 (hmin.2 a.2.2.connected a.2.1)).trans
        (le_antisymm b.2.1 (hmin.2 b.2.2.connected b.2.1)).symm)⟩,
     ⟨⟨G, le_rfl, hG⟩⟩⟩

private lemma plays_trans {G : SimpleGraph V} {x y z : V → ℤ} {l₁ l₂ : ℕ}
    (h₁ : Plays G x l₁ y) (h₂ : Plays G y l₂ z) : Plays G x (l₁ + l₂) z := by
  induction h₁ with
  | nil _ => simpa using h₂
  | cons v legal _ ih =>
    rw [Nat.succ_add]
    exact Plays.cons v legal (ih h₂)

private lemma plays_add_const_nonneg {G : SimpleGraph V} {x y δ : V → ℤ} {l : ℕ}
    (hδ : ∀ i, 0 ≤ δ i) (h : Plays G x l y) :
    Plays G (fun i => x i + δ i) l (fun i => y i + δ i) := by
  induction h with
  | nil _ => exact Plays.nil _
  | @cons x y l v legal tail ih =>
    have hfire : fire G (fun i => x i + δ i) v = fun i => fire G x v i + δ i := by
      ext u; dsimp [fire]; ring
    refine Plays.cons v ?_ ?_
    · linarith [hδ v]
    · rw [hfire]; exact ih

end GeneralGraph

section StarPart

private lemma starGraph_degree_zero (k : ℕ)
    {inst : Fintype ((SimpleGraph.starGraph (0 : Fin (k + 2))).neighborSet 0)} :
    @SimpleGraph.degree _ (SimpleGraph.starGraph (0 : Fin (k + 2))) 0 inst = k + 1 := by
  have h0 : @SimpleGraph.degree _ (SimpleGraph.starGraph (0 : Fin (k + 2))) 0 inst =
      (SimpleGraph.starGraph (0 : Fin (k + 2))).degree 0 :=
    congrArg (fun f : Fintype ((SimpleGraph.starGraph (0 : Fin (k + 2))).neighborSet 0) =>
      @SimpleGraph.degree _ (SimpleGraph.starGraph (0 : Fin (k + 2))) 0 f) (Subsingleton.elim _ _)
  rw [h0, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hnbr : (SimpleGraph.starGraph (0 : Fin (k + 2))).neighborFinset 0 = univ.erase 0 := by
    ext j
    simp [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, ne_comm]
  rw [hnbr, card_erase_of_mem (mem_univ 0), card_fin]
  omega

private lemma starGraph_degree_ne (k : ℕ) {v : Fin (k + 2)} (hv : v ≠ 0)
    {inst : Fintype ((SimpleGraph.starGraph (0 : Fin (k + 2))).neighborSet v)} :
    @SimpleGraph.degree _ (SimpleGraph.starGraph (0 : Fin (k + 2))) v inst = 1 := by
  have h0 : @SimpleGraph.degree _ (SimpleGraph.starGraph (0 : Fin (k + 2))) v inst =
      (SimpleGraph.starGraph (0 : Fin (k + 2))).degree v :=
    congrArg (fun f : Fintype ((SimpleGraph.starGraph (0 : Fin (k + 2))).neighborSet v) =>
      @SimpleGraph.degree _ (SimpleGraph.starGraph (0 : Fin (k + 2))) v f) (Subsingleton.elim _ _)
  rw [h0, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hnbr : (SimpleGraph.starGraph (0 : Fin (k + 2))).neighborFinset v = {0} := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact absurd rfl hv
      · rfl
    · rintro rfl
      exact ⟨hv, Or.inr rfl⟩
  rw [hnbr, card_singleton]

private lemma starGraph_plays_bound (k : ℕ) {x y : Fin (k + 2) → ℤ} {l : ℕ}
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = (k : ℤ))
    (hp : Plays (SimpleGraph.starGraph (0 : Fin (k + 2))) x l y) : l ≤ k := by
  let S := SimpleGraph.starGraph (0 : Fin (k + 2))
  have hinv : ∀ {x y : Fin (k + 2) → ℤ} {l : ℕ},
      (∀ i, 0 ≤ x i) → (∑ i, x i) = (k : ℤ) → Plays S x l y →
      (∑ i ∈ univ.erase 0, y i) + (l : ℤ) = ∑ i ∈ univ.erase 0, x i := by
    intro x y l hx hsum h
    induction h with
    | nil _ => simp
    | @cons x y l v legal tail ih =>
      have hne0 : v ≠ 0 := by
        rintro rfl
        have hdeg : ∀ {inst : Fintype (S.neighborSet 0)},
            @SimpleGraph.degree _ S 0 inst = k + 1 := fun {inst} => starGraph_degree_zero k
        have hle : x 0 ≤ ∑ i, x i := single_le_sum (fun i _ => hx i) (mem_univ 0)
        rw [hdeg] at legal
        omega
      have hx' : ∀ i, 0 ≤ fire S x v i := fire_nonneg S hx legal
      have hsum' : ∑ i, fire S x v i = (k : ℤ) := by rw [sum_fire, hsum]
      have ih' := ih hx' hsum'
      have hdegv : S.degree v = 1 := starGraph_degree_ne k hne0
      have hstep : ∑ i ∈ univ.erase 0, fire S x v i = (∑ i ∈ univ.erase 0, x i) - 1 := by
        have hfire_eq : ∀ i ∈ univ.erase 0, fire S x v i =
            x i - (if i = v then (1 : ℤ) else 0) := by
          intro i hi
          have hi0 : i ≠ 0 := ne_of_mem_erase hi
          have hnot_adj : ¬ S.Adj v i := by
            rw [SimpleGraph.starGraph_adj]
            rintro ⟨_, rfl | rfl⟩ <;> contradiction
          have hdegv' : ∀ {inst : Fintype (S.neighborSet v)},
              @SimpleGraph.degree _ S v inst = 1 := fun {inst} => starGraph_degree_ne k hne0
          dsimp [fire]
          rw [if_neg hnot_adj, hdegv']
          simp
        rw [sum_congr rfl hfire_eq, sum_sub_distrib, sum_ite_eq']
        simp [hne0]
      rw [hstep] at ih'
      push_cast
      linarith
  have heq := hinv hx hsum hp
  have hy_nonneg : ∀ i, 0 ≤ y i := by
    rcases listPlays_of_plays S hp with ⟨vs, _, hlp⟩
    exact listPlays_nonneg S hx hlp
  have hsum_er_y : 0 ≤ ∑ i ∈ univ.erase 0, y i := sum_nonneg fun i _ => hy_nonneg i
  have hsum_er_x : ∑ i ∈ univ.erase 0, x i ≤ (k : ℤ) := by
    rw [← hsum]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ => hx i
  omega

private lemma starGraph_plays_achieve (k : ℕ) :
    k ∈ lengths (SimpleGraph.starGraph (0 : Fin (k + 2))) k := by
  let S := SimpleGraph.starGraph (0 : Fin (k + 2))
  let v₁ : Fin (k + 2) := ⟨1, by omega⟩
  have hv₁0 : v₁ ≠ 0 := by simp [v₁]
  have hdegv₁ : ∀ {inst : Fintype (S.neighborSet v₁)},
      @SimpleGraph.degree _ S v₁ inst = 1 := fun {inst} => starGraph_degree_ne k hv₁0
  let cfg : ℕ → Fin (k + 2) → ℤ := fun m i =>
    if i = v₁ then (m : ℤ) else if i = 0 then (k - m : ℤ) else 0
  have hcfg : ∀ m, m ≤ k → Plays S (cfg m) m (cfg 0) := by
    intro m hm
    induction m with
    | zero => exact Plays.nil _
    | succ m ih =>
      have hleg : ∀ {inst : Fintype (S.neighborSet v₁)},
          (@SimpleGraph.degree _ S v₁ inst : ℤ) ≤ cfg (m + 1) v₁ := by
        intro inst
        have hv_eq : cfg (m + 1) v₁ = ((m + 1 : ℕ) : ℤ) := by simp [cfg]
        rw [hv_eq, hdegv₁]
        omega
      have hfire : fire S (cfg (m + 1)) v₁ = cfg m := by
        ext u
        dsimp [fire, cfg]
        rw [hdegv₁]
        by_cases hu₁ : u = v₁
        · subst hu₁
          simp
        · by_cases hu₀ : u = 0
          · subst hu₀
            have hadj : S.Adj v₁ 0 := by simp [S, SimpleGraph.starGraph_adj, hv₁0]
            simp [hu₁, hadj]; ring
          · have hnot : ¬ S.Adj v₁ u := by
              simp [S, SimpleGraph.starGraph_adj]
              intro _; exact ⟨hv₁0, hu₀⟩
            simp [hu₁, hu₀, hnot]
      refine Plays.cons v₁ hleg ?_
      rw [hfire]
      exact ih (by omega)
  refine ⟨cfg k, cfg 0, ?_, ?_, hcfg k le_rfl⟩
  · intro i; dsimp [cfg]; split_ifs <;> omega
  · have hsingle : ∀ i : Fin (k + 2), cfg k i = if i = v₁ then (k : ℤ) else 0 := by
      intro i; dsimp [cfg]; split_ifs with h1 h2 <;> simp_all
    simp_rw [hsingle, Finset.sum_ite_eq', mem_univ]
    simp

end StarPart

section PathTreeAndBounds

private lemma pathGraph_isTree (n : ℕ) : (SimpleGraph.pathGraph (n + 1)).IsTree := by
  apply SimpleGraph.isTree_of_minimal_connected
  refine ⟨SimpleGraph.pathGraph_connected n, fun T hT hle => ?_⟩
  have hdir : ∀ a b : Fin (n + 1), (SimpleGraph.pathGraph (n + 1)).Adj a b → a.val < b.val →
      T.Adj a b := by
    intro u v hadj huv
    have hstep : u.val + 1 = v.val := by
      rcases SimpleGraph.pathGraph_adj.mp hadj with h | h
      · exact h
      · omega
    have claim : ∀ {a b : Fin (n + 1)} (w : T.Walk a b),
        a.val ≤ u.val → u.val < b.val → T.Adj u v := by
      intro a b w ha hb
      induction w with
      | nil => omega
      | @cons a c b hadj' w' ih =>
        by_cases hc : c.val ≤ u.val
        · exact ih hc hb
        · have hpac : (SimpleGraph.pathGraph (n + 1)).Adj a c := hle hadj'
          have hac : a.val + 1 = c.val := by
            rcases SimpleGraph.pathGraph_adj.mp hpac with h | h
            · exact h
            · omega
          have hau : a = u := Fin.ext (by omega)
          have hcv : c = v := Fin.ext (by omega)
          subst hau hcv
          exact hadj'
    exact claim (hT u v).some le_rfl huv
  intro u v hadj
  rcases lt_trichotomy u.val v.val with huv | heq | hvu
  · exact hdir u v hadj huv
  · exact absurd (Fin.ext heq) hadj.ne
  · exact (hdir v u hadj.symm hvu).symm

private lemma pathGraph_neighborFinset_zero {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
  ext j
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, mem_singleton, Fin.ext_iff]
  omega

private lemma pathGraph_neighborFinset_mid {n i : ℕ} (hi0 : 0 < i) (hin : i + 1 < n) :
    (SimpleGraph.pathGraph n).neighborFinset ⟨i, by omega⟩ =
      {⟨i - 1, by omega⟩, ⟨i + 1, by omega⟩} := by
  ext j
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, mem_insert, mem_singleton,
    Fin.ext_iff]
  omega

private lemma pathGraph_degree_zero {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, pathGraph_neighborFinset_zero hn,
    card_singleton]

private lemma pathGraph_degree_mid {n i : ℕ} (hi0 : 0 < i) (hin : i + 1 < n) :
    (SimpleGraph.pathGraph n).degree ⟨i, by omega⟩ = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, pathGraph_neighborFinset_mid hi0 hin,
    card_pair]
  simp [Fin.ext_iff]

private lemma sum_one_to (m : ℕ) : ∑ r ∈ Finset.range m, (r + 1) = (m + 1).choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]
    ring

private lemma sum_Ico_one (m : ℕ) :
    1 + ∑ i ∈ Finset.Ico 1 (m + 1), (i + 1) = (m + 2).choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ← add_assoc, ih,
      show m + 1 + 1 = m + 2 by omega, Nat.choose_succ_succ (m + 2) 1, Nat.choose_one_right]
    ring

private lemma sum_triangular_prod (m : ℕ) :
    ∑ r ∈ Finset.range m, (r + 1) * (m - r) = (m + 2).choose 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, show m + 1 - m = 1 by omega, mul_one]
    have hsplit : ∀ r ∈ Finset.range m,
        (r + 1) * (m + 1 - r) = (r + 1) * (m - r) + (r + 1) := by
      intro r hr
      rw [Finset.mem_range] at hr
      rw [show m + 1 - r = (m - r) + 1 by omega, mul_add, mul_one]
    rw [sum_congr rfl hsplit, sum_add_distrib, ih, sum_one_to]
    have h2 : (m + 1).choose 2 + (m + 1) = (m + 2).choose 2 := by
      rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]; ring
    rw [add_assoc, h2, add_comm, show m + 1 + 2 = (m + 2) + 1 by omega,
      Nat.choose_succ_succ (m + 2) 2]

private lemma choose3_superadd (a b : ℕ) :
    (a + 2).choose 3 + (b + 2).choose 3 ≤ (a + b + 2).choose 3 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : (b + 1 + 2).choose 3 = (b + 2).choose 3 + (b + 2).choose 2 := by
      rw [show b + 1 + 2 = (b + 2) + 1 by omega, Nat.choose_succ_succ (b + 2) 2]
      dsimp; ring
    have h2 : (a + (b + 1) + 2).choose 3 = (a + b + 2).choose 3 + (a + b + 2).choose 2 := by
      rw [show a + (b + 1) + 2 = (a + b + 2) + 1 by omega, Nat.choose_succ_succ (a + b + 2) 2]
      dsimp; ring
    have hle : (b + 2).choose 2 ≤ (a + b + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
    omega

private lemma weighted_sum_sub (f : ℕ → ℤ) (a b : ℕ) (hab : a ≤ b) :
    ∑ r ∈ Finset.Icc a b, ((r - a + 1 : ℕ) : ℤ) * (f r - f (r + 1)) =
      (∑ r ∈ Finset.Icc a b, f r) - ((b - a + 1 : ℕ) : ℤ) * f (b + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]
    have hc : ((b + 1 - a + 1 : ℕ) : ℤ) = ((b - a + 1 : ℕ) : ℤ) + 1 := by
      rw [show b + 1 - a + 1 = (b - a + 1) + 1 by omega]
      push_cast; ring
    rw [hc]; ring

private lemma sum_Icc_eq_sum_range_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ)
    (hab : a ≤ b) : ∑ r ∈ Finset.Icc a b, f r = ∑ s ∈ Finset.range (b - a + 1), f (a + s) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    conv_rhs => rw [show b + 1 - a + 1 = (b - a + 1) + 1 by omega, Finset.sum_range_succ,
      show a + (b - a + 1) = b + 1 by omega]

private lemma pathGraph_left_block_bound (k : ℕ)
    {x y : Fin (k + 2) → ℤ} {u : Fin (k + 2) → ℕ}
    (hx : ∀ i, 0 ≤ x i)
    (hbal : ∀ i, y i = x i - ((SimpleGraph.pathGraph (k + 2)).degree i : ℤ) * (u i : ℤ) +
      ∑ j ∈ (SimpleGraph.pathGraph (k + 2)).neighborFinset i, (u j : ℤ))
    (hedge : ∀ T : Finset (Fin (k + 2)), (∀ v ∈ T, 0 < u v) →
      (((SimpleGraph.pathGraph (k + 2)).edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T)).card : ℤ) ≤
        ∑ v ∈ T, y v)
    (a b : ℕ) (hab : a ≤ b) (hb : b + 1 < k + 2)
    (hpos : ∀ i, a ≤ i → ∀ hi : i ≤ b, 0 < u ⟨i, by omega⟩)
    (hleft : a = 0 ∨ ∀ h : 0 < a, u ⟨a - 1, by omega⟩ = 0)
    (hright : u ⟨b + 1, hb⟩ = 0) :
    (∑ i ∈ Finset.Icc a b, if h : i < k + 2 then u ⟨i, h⟩ else 0) ≤
      ((∑ i ∈ Finset.Icc a b,
          if h : i < k + 2 then (x ⟨i, h⟩).toNat else 0) + 2).choose 3 := by
  let n := k + 2
  let P := SimpleGraph.pathGraph n
  let uu : ℕ → ℕ := fun i => if h : i < n then u ⟨i, h⟩ else 0
  let xx : ℕ → ℤ := fun i => if h : i < n then x ⟨i, h⟩ else 0
  let yy : ℕ → ℤ := fun i => if h : i < n then y ⟨i, h⟩ else 0
  let K : ℕ := ∑ i ∈ Finset.Icc a b, if h : i < n then (x ⟨i, h⟩).toNat else 0
  have hK_eq : (K : ℤ) = ∑ i ∈ Finset.Icc a b, xx i := by
    dsimp [K, xx]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · exact Int.toNat_of_nonneg (hx ⟨i, h⟩)
    · rfl
  have hdiff_step : ∀ j, j + 1 < n →
      (j = 0 → xx 0 - yy 0 = (uu 0 : ℤ) - (uu 1 : ℤ)) ∧
      (0 < j → xx j - yy j = 2 * (uu j : ℤ) - (uu (j - 1) : ℤ) - (uu (j + 1) : ℤ)) := by
    intro j hj
    refine ⟨?_, ?_⟩
    · rintro rfl
      have h0n : (0 : ℕ) < n := by omega
      have h1n : (1 : ℕ) < n := by omega
      have hb0 := hbal ⟨0, h0n⟩
      rw [pathGraph_degree_zero (by omega), pathGraph_neighborFinset_zero (by omega),
        sum_singleton] at hb0
      simp only [xx, yy, uu, h0n, h1n, ↓reduceDIte]
      have h0_eq : (⟨0, h0n⟩ : Fin n) = 0 := rfl
      have h1_eq : (⟨1, h1n⟩ : Fin n) = ⟨1, by omega⟩ := rfl
      rw [Nat.cast_one, one_mul] at hb0
      linarith
    · intro hj0
      have hjn : j < n := by omega
      have hj1n : j - 1 < n := by omega
      have hbj := hbal ⟨j, hjn⟩
      rw [pathGraph_degree_mid hj0 hj, pathGraph_neighborFinset_mid hj0 hj, sum_pair] at hbj
      · simp only [xx, yy, uu, hjn, hj1n, hj, ↓reduceDIte]
        norm_num at hbj
        linarith
      · simp [Fin.ext_iff]
  have hteles : ∀ r, a ≤ r → r ≤ b →
      ∑ j ∈ Finset.Icc a r, (xx j - yy j) =
        (if a = 0 then 0 else (uu a : ℤ)) + (uu r : ℤ) - (uu (r + 1) : ℤ) := by
    intro r har hrb
    induction r, har using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton]
      by_cases ha0 : a = 0
      · subst ha0
        simp [(hdiff_step 0 (by omega)).1 rfl]
      · have ha1n : a - 1 < n := by omega
        have ha_prev : uu (a - 1) = 0 := by
          rcases hleft with rfl | hprev
          · contradiction
          · simp only [uu, dif_pos ha1n, hprev (Nat.pos_of_ne_zero ha0)]
        have hstep := (hdiff_step a (by omega)).2 (Nat.pos_of_ne_zero ha0)
        simp [ha0, hstep, ha_prev]
        ring
    | succ r har ih =>
      have ih' := ih (by omega)
      rw [Finset.sum_Icc_succ_top (by omega), ih']
      have hstep := (hdiff_step (r + 1) (by omega)).2 (Nat.succ_pos r)
      simp only [Nat.add_sub_cancel] at hstep
      rw [hstep]
      ring
  have hedg_Icc : ∀ r, a ≤ r → r ≤ b → (r - a : ℤ) ≤ ∑ j ∈ Finset.Icc a r, yy j := by
    intro r har hrb
    let T : Finset (Fin n) := Finset.univ.filter fun v : Fin n => a ≤ v.val ∧ v.val ≤ r
    have hT_pos : ∀ v ∈ T, 0 < u v := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, hav, hvr⟩
      exact hpos v.val hav (by omega)
    have hsum_y : ∑ v ∈ T, y v = ∑ j ∈ Finset.Icc a r, yy j := by
      refine Finset.sum_bij (fun v _ => v.val) ?_ ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨_, hav, hvr⟩
        exact Finset.mem_Icc.mpr ⟨hav, hvr⟩
      · intro v₁ _ v₂ _ h; exact Fin.ext h
      · intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨haj, hjr⟩
        have hjn : j < n := by omega
        refine ⟨⟨j, hjn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj, hjr⟩, rfl⟩
      · intro v _
        simp only [yy, dif_pos v.isLt, Fin.eta]
    have hcard_le : r - a ≤ (P.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T)).card := by
      let f : Fin (r - a) → Sym2 (Fin n) := fun t =>
        s(⟨a + t.1, by have := t.isLt; omega⟩, ⟨a + t.1 + 1, by have := t.isLt; omega⟩)
      have hf_inj : Function.Injective f := by
        intro t₁ t₂ heq
        have ht₁ := t₁.isLt; have ht₂ := t₂.isLt
        rcases Sym2.eq_iff.mp heq with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
        · exact Fin.ext (by simp [Fin.ext_iff] at h₁; omega)
        · simp [Fin.ext_iff] at h₁ h₂; omega
      have hf_mem : ∀ t : Fin (r - a),
          f t ∈ P.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T) := by
        intro t
        have ht := t.isLt
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, P, f]
        refine ⟨by simp [SimpleGraph.pathGraph_adj], ?_⟩
        intro w hw
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
      rw [← Fintype.card_coe (P.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T))]
      calc
        r - a = Fintype.card (Fin (r - a)) := (Fintype.card_fin _).symm
        _ ≤ Fintype.card {e // e ∈ P.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T)} :=
          Fintype.card_le_of_injective (fun t => ⟨f t, hf_mem t⟩)
            (fun t₁ t₂ h => hf_inj (congrArg Subtype.val h))
    have hT_bound := hedge T hT_pos
    rw [hsum_y] at hT_bound
    have hcard_le' : ((r - a : ℕ) : ℤ) ≤
        ((P.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T)).card : ℤ) := Int.ofNat_le.mpr hcard_le
    have hcast : ((r - a : ℕ) : ℤ) = (r : ℤ) - (a : ℤ) := Nat.cast_sub har
    linarith
  have hstep_bound : ∀ r, a ≤ r → r ≤ b →
      (uu r : ℤ) - (uu (r + 1) : ℤ) ≤ (K : ℤ) - ((r : ℤ) - (a : ℤ)) := by
    intro r har hrb
    have h1 := hteles r har hrb
    have h2 := hedg_Icc r har hrb
    have hsum_x : ∑ j ∈ Finset.Icc a r, xx j ≤ (K : ℤ) := by
      rw [hK_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hrb) fun j _ _ => ?_
      dsimp [xx]
      split_ifs with hj
      · exact hx ⟨j, hj⟩
      · exact le_rfl
    have hsub_sum : ∑ j ∈ Finset.Icc a r, (xx j - yy j) =
        (∑ j ∈ Finset.Icc a r, xx j) - (∑ j ∈ Finset.Icc a r, yy j) := by
      rw [Finset.sum_sub_distrib]
    have hzero_le : 0 ≤ if a = 0 then 0 else (uu a : ℤ) := by split_ifs <;> omega
    linarith
  have hu_b1 : uu (b + 1) = 0 := by
    have hb' : b + 1 < n := hb
    dsimp [uu]; rw [dif_pos hb']; exact hright
  have hba_lt : b - a < K := by
    have hb_step := hstep_bound b hab le_rfl
    have hbn : b < n := by omega
    have hu_b : 1 ≤ uu b := by
      simp only [uu, dif_pos hbn]; exact hpos b hab le_rfl
    rw [hu_b1] at hb_step
    have hcast : ((b - a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := Nat.cast_sub hab
    omega
  have hweight := weighted_sum_sub (fun r => (uu r : ℤ)) a b hab
  rw [hu_b1, Nat.cast_zero, mul_zero, sub_zero] at hweight
  have hle1 : (∑ r ∈ Finset.Icc a b, (uu r : ℤ)) ≤
      ∑ r ∈ Finset.Icc a b, ((r - a + 1 : ℕ) : ℤ) * ((K : ℤ) - ((r : ℤ) - (a : ℤ))) := by
    rw [← hweight]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' := Finset.mem_Icc.mp hr
    exact mul_le_mul_of_nonneg_left (hstep_bound r hr'.1 hr'.2) (by positivity)
  have hle2 : ∑ r ∈ Finset.Icc a b, ((r - a + 1 : ℕ) : ℤ) * ((K : ℤ) - ((r : ℤ) - (a : ℤ))) =
      ((∑ s ∈ Finset.range (b - a + 1), (s + 1) * (K - s) : ℕ) : ℤ) := by
    push_cast
    rw [sum_Icc_eq_sum_range_shift _ a b hab]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    have hle_sK : s ≤ K := by omega
    rw [show a + s - a = s by omega, show ((a + s : ℕ) : ℤ) - (a : ℤ) = (s : ℤ) by push_cast; ring,
      Nat.cast_sub hle_sK]
  have hle3 : ∑ s ∈ Finset.range (b - a + 1), (s + 1) * (K - s) ≤
      ∑ s ∈ Finset.range K, (s + 1) * (K - s) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => Nat.zero_le _
  rw [sum_triangular_prod] at hle3
  have hnat : ∑ r ∈ Finset.Icc a b, uu r ≤ (K + 2).choose 3 := by
    have hz : ((∑ r ∈ Finset.Icc a b, uu r : ℕ) : ℤ) ≤ ((K + 2).choose 3 : ℤ) := by
      push_cast
      calc
        ∑ r ∈ Finset.Icc a b, (uu r : ℤ) ≤
            ((∑ s ∈ Finset.range (b - a + 1), (s + 1) * (K - s) : ℕ) : ℤ) := hle1.trans_eq hle2
        _ ≤ ((K + 2).choose 3 : ℤ) := Int.ofNat_le.mpr hle3
    exact Int.ofNat_le.mp hz
  exact hnat

private lemma pathGraph_right_block_bound (k : ℕ)
    {x y : Fin (k + 2) → ℤ} {u : Fin (k + 2) → ℕ}
    (hx : ∀ i, 0 ≤ x i)
    (hbal : ∀ i, y i = x i - ((SimpleGraph.pathGraph (k + 2)).degree i : ℤ) * (u i : ℤ) +
      ∑ j ∈ (SimpleGraph.pathGraph (k + 2)).neighborFinset i, (u j : ℤ))
    (hedge : ∀ T : Finset (Fin (k + 2)), (∀ v ∈ T, 0 < u v) →
      (((SimpleGraph.pathGraph (k + 2)).edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T)).card : ℤ) ≤
        ∑ v ∈ T, y v)
    (a : ℕ) (ha0 : 0 < a) (han : a ≤ k + 1)
    (hpos : ∀ i, a ≤ i → ∀ hi : i ≤ k + 1, 0 < u ⟨i, by omega⟩)
    (hleft : u ⟨a - 1, by omega⟩ = 0) :
    (∑ i ∈ Finset.Icc a (k + 1), if h : i < k + 2 then u ⟨i, h⟩ else 0) ≤
      ((∑ i ∈ Finset.Icc a (k + 1),
          if h : i < k + 2 then (x ⟨i, h⟩).toNat else 0) + 2).choose 3 := by
  let n := k + 2
  let P := SimpleGraph.pathGraph n
  let rev : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨n - 1 - i.1, by have := i.isLt; omega⟩
      invFun := fun i => ⟨n - 1 - i.1, by have := i.isLt; omega⟩
      left_inv := fun i => Fin.ext (by dsimp; have := i.isLt; omega)
      right_inv := fun i => Fin.ext (by dsimp; have := i.isLt; omega) }
  have hrev_inv : ∀ i : Fin n, rev (rev i) = i := fun i => rev.left_inv i
  have hrev_adj : ∀ i j : Fin n, P.Adj (rev i) (rev j) ↔ P.Adj i j := by
    intro i j
    dsimp [rev]
    simp only [P, SimpleGraph.pathGraph_adj]
    have := i.isLt; have := j.isLt; omega
  let Piso : P ≃g P := ⟨rev, fun {i j} => hrev_adj i j⟩
  have hbal' : ∀ i, y (rev i) = x (rev i) - (P.degree i : ℤ) * (u (rev i) : ℤ) +
      ∑ j ∈ P.neighborFinset i, (u (rev j) : ℤ) := by
    intro i
    have hb := hbal (rev i)
    have hdeg : P.degree (rev i) = P.degree i := Piso.degree_eq i
    have hnbr : ∑ j ∈ P.neighborFinset (rev i), (u j : ℤ) =
        ∑ j ∈ P.neighborFinset i, (u (rev j) : ℤ) := by
      refine Finset.sum_bij (fun j _ => rev j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [SimpleGraph.mem_neighborFinset] at hj ⊢
        rw [← hrev_adj i (rev j), hrev_inv j]
        exact hj
      · intro j₁ _ j₂ _ h; exact rev.injective h
      · intro j hj
        refine ⟨rev j, ?_, hrev_inv j⟩
        rw [SimpleGraph.mem_neighborFinset] at hj ⊢
        exact (hrev_adj i j).mpr hj
      · intro j _; rw [hrev_inv j]
    rw [hdeg, hnbr] at hb
    exact hb
  have hedge' : ∀ T : Finset (Fin n), (∀ v ∈ T, 0 < u (rev v)) →
      ((P.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T)).card : ℤ) ≤ ∑ v ∈ T, y (rev v) := by
    intro T hT
    let T' := T.map rev.toEmbedding
    have hT' : ∀ v ∈ T', 0 < u v := by
      intro v hv
      rcases Finset.mem_map.mp hv with ⟨w, hw, rfl⟩
      exact hT w hw
    have hb := hedge T' hT'
    have hsum' : ∑ v ∈ T', y v = ∑ v ∈ T, y (rev v) := by
      rw [Finset.sum_map]; rfl
    have hcard' : (P.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T)).card =
        (P.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T')).card := by
      refine Finset.card_bij (fun e _ => e.map rev) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he ⊢
        induction e with
        | h u v =>
          refine ⟨(hrev_adj u v).mpr he.1, ?_⟩
          intro w hw
          simp only [Sym2.map_mk, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_map.mpr ⟨u, he.2 u (by simp), rfl⟩
          · exact Finset.mem_map.mpr ⟨v, he.2 v (by simp), rfl⟩
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective rev.injective heq
      · intro e he
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        refine ⟨e.map rev, ?_, ?_⟩
        · simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          induction e with
          | h u v =>
            refine ⟨(hrev_adj u v).mpr he.1, ?_⟩
            intro w hw
            simp only [Sym2.map_mk, Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · obtain ⟨z, hz, hzw⟩ := Finset.mem_map.mp (he.2 u (by simp))
              dsimp at hzw
              have : rev u = z := by rw [← hzw, hrev_inv]
              rwa [this]
            · obtain ⟨z, hz, hzw⟩ := Finset.mem_map.mp (he.2 v (by simp))
              dsimp at hzw
              have : rev v = z := by rw [← hzw, hrev_inv]
              rwa [this]
        · induction e with
          | h u v => simp [Sym2.map_mk, hrev_inv]
    have hcard_eq : ((P.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T)).card : ℤ) =
        (((SimpleGraph.pathGraph (k + 2)).edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T')).card : ℤ) := by
      dsimp [P] at hcard' ⊢
      exact congrArg (Nat.cast : ℕ → ℤ) hcard'
    have hsum_eq : ∑ v ∈ T', y v = ∑ v ∈ T, y (rev v) := hsum'
    have hb_le : (((SimpleGraph.pathGraph (k + 2)).edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T')).card : ℤ) ≤
        ∑ v ∈ T', y v := hb
    linarith
  let b' := k + 1 - a
  have hb'_lt : b' + 1 < k + 2 := by omega
  have hbound := pathGraph_left_block_bound k (fun i => hx (rev i)) hbal' hedge'
    0 b' (Nat.zero_le _) hb'_lt
    (fun i _ hib => hpos (n - 1 - i) (by omega) (by omega))
    (Or.inl rfl)
    (by
      have heq : rev ⟨b' + 1, hb'_lt⟩ = ⟨a - 1, by omega⟩ :=
        Fin.ext (by simp [rev, n, b']; omega)
      rw [heq]
      exact hleft)
  have hsum_u : ∑ i ∈ Finset.Icc a (k + 1), (if h : i < n then u ⟨i, h⟩ else 0) =
      ∑ i ∈ Finset.Icc 0 b', if h : i < n then u (rev ⟨i, h⟩) else 0 := by
    refine Finset.sum_bij (fun i _ => n - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; have := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ h
      have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega
    · intro j hj
      have := Finset.mem_Icc.mp hj
      exact ⟨n - 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have := Finset.mem_Icc.mp hi
      have heq : rev ⟨n - 1 - i, by omega⟩ = ⟨i, by omega⟩ := Fin.ext (by simp [rev]; omega)
      rw [dif_pos (by omega), dif_pos (by omega), heq]
  have hsum_x : ∑ i ∈ Finset.Icc a (k + 1), (if h : i < n then (x ⟨i, h⟩).toNat else 0) =
      ∑ i ∈ Finset.Icc 0 b', if h : i < n then (x (rev ⟨i, h⟩)).toNat else 0 := by
    refine Finset.sum_bij (fun i _ => n - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; have := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ h
      have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega
    · intro j hj
      have := Finset.mem_Icc.mp hj
      exact ⟨n - 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have := Finset.mem_Icc.mp hi
      have heq : rev ⟨n - 1 - i, by omega⟩ = ⟨i, by omega⟩ := Fin.ext (by simp [rev]; omega)
      rw [dif_pos (by omega), dif_pos (by omega), heq]
  rw [hsum_u, hsum_x]
  exact hbound

private lemma pathGraph_plays_bound (k : ℕ) {x y : Fin (k + 2) → ℤ} {l : ℕ}
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = (k : ℤ))
    (hp : Plays (SimpleGraph.pathGraph (k + 2)) x l y) : l ≤ (k + 2).choose 3 := by
  let n := k + 2
  let P := SimpleGraph.pathGraph n
  rcases listPlays_of_plays P hp with ⟨vs, hlen, hlp⟩
  let u : Fin n → ℕ := fun v => vs.count v
  have hl_eq : l = ∑ v : Fin n, u v := by
    rw [← hlen]
    clear hlen hp hlp hx hsum
    induction vs with
    | nil => simp [u]
    | cons a t ih =>
      have hterm : ∀ v : Fin n, (a :: t).count v = t.count v + if v = a then 1 else 0 := by
        intro v
        rw [List.count_cons]
        by_cases hva : v = a
        · subst hva; simp
        · simp [Ne.symm hva, hva]
      have hstep : ∑ v : Fin n, (a :: t).count v = (∑ v : Fin n, t.count v) + 1 := by
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp
      dsimp [u] at ih ⊢
      rw [hstep, ih]
  have hy_sum : ∑ v, y v = (k : ℤ) := by rw [listPlays_sum P hlp, hsum]
  have hbal : ∀ i, y i = x i - (P.degree i : ℤ) * (u i : ℤ) +
      ∑ j ∈ P.neighborFinset i, (u j : ℤ) := fun i => listPlays_balance P hlp i
  have hedge : ∀ T : Finset (Fin n), (∀ v ∈ T, 0 < u v) →
      ((P.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T)).card : ℤ) ≤ ∑ v ∈ T, y v := by
    intro T hT
    convert listPlays_edge_lower P hx hlp T fun v hv => List.count_pos_iff.mp (hT v hv)
  have hzero : ∃ z : Fin n, u z = 0 := by
    by_contra hall
    push Not at hall
    have hall_pos : ∀ v : Fin n, 0 < u v := fun v => Nat.pos_of_ne_zero (hall v)
    have hT := hedge Finset.univ fun v _ => hall_pos v
    have hcard_edges : k + 1 ≤ (P.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ Finset.univ)).card := by
      let f : Fin (k + 1) → Sym2 (Fin n) := fun t =>
        s(⟨t.1, by have := t.isLt; omega⟩, ⟨t.1 + 1, by have := t.isLt; omega⟩)
      have hf_inj : Function.Injective f := by
        intro t₁ t₂ heq
        have ht₁ := t₁.isLt; have ht₂ := t₂.isLt
        rcases Sym2.eq_iff.mp heq with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
        · exact Fin.ext (by simp [Fin.ext_iff] at h₁; omega)
        · simp [Fin.ext_iff] at h₁ h₂; omega
      have hf_mem : ∀ t : Fin (k + 1),
          f t ∈ P.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ Finset.univ) := by
        intro t
        have := t.isLt
        simp [P, f, SimpleGraph.pathGraph_adj]
      calc
        k + 1 = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
        _ ≤ (P.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ Finset.univ)).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr fun t _ => hf_mem t)
    rw [hy_sum] at hT
    omega
  let uu : ℕ → ℕ := fun i => if h : i < n then u ⟨i, h⟩ else 0
  let xxn : ℕ → ℕ := fun i => if h : i < n then (x ⟨i, h⟩).toNat else 0
  have hseg : ∀ (m a : ℕ), n - a = m → a ≤ n →
      (a = 0 ∨ ∀ h : 0 < a, uu (a - 1) = 0) →
      ∑ i ∈ Finset.Ico a n, uu i ≤ ((∑ i ∈ Finset.Ico a n, xxn i) + 2).choose 3 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a hm han hleft
      by_cases han_eq : a = n
      · subst han_eq; simp
      · by_cases hua : uu a = 0
        · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), hua, zero_add]
          have hleft' : a + 1 = 0 ∨ ∀ h : 0 < a + 1, uu (a + 1 - 1) = 0 :=
            Or.inr fun _ => by simpa using hua
          have hih := ih (n - (a + 1)) (by omega) (a + 1) rfl (by omega) hleft'
          refine hih.trans (Nat.choose_le_choose 3 (by
            have : ∑ i ∈ Finset.Ico (a + 1) n, xxn i ≤ ∑ i ∈ Finset.Ico a n, xxn i :=
              Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (by omega))
            omega))
        · have hua_pos : 0 < uu a := Nat.pos_of_ne_zero hua
          have hex_zero : ∃ z, a < z ∧ z ≤ n ∧ uu z = 0 := ⟨n, by omega, le_rfl, by simp [uu]⟩
          let b' := Nat.find hex_zero
          have hb'_spec := Nat.find_spec hex_zero
          have hb'_min : ∀ j, a < j → j < b' → uu j ≠ 0 := by
            intro j hj1 hj2 h0
            exact Nat.find_min hex_zero hj2 ⟨hj1, by have := hb'_spec.2.1; omega, h0⟩
          let b := b' - 1
          have hab : a ≤ b := by have := hb'_spec.1; omega
          have hb_lt_n : b < n := by have := hb'_spec.1; have := hb'_spec.2.1; omega
          have hpos : ∀ i, a ≤ i → ∀ hi : i ≤ b, 0 < u ⟨i, by omega⟩ := by
            intro i hai hib
            by_cases hia : i = a
            · subst i
              have han_lt : a < n := by omega
              dsimp [uu] at hua_pos
              rwa [dif_pos han_lt] at hua_pos
            · have hin : i < n := by omega
              have hne : uu i ≠ 0 := hb'_min i (by omega) (by have := hb'_spec.1; omega)
              dsimp [uu] at hne
              rw [dif_pos hin] at hne
              exact Nat.pos_of_ne_zero hne
          have hsplit_u : ∑ i ∈ Finset.Ico a n, uu i =
              (∑ i ∈ Finset.Icc a b, uu i) + ∑ i ∈ Finset.Ico (b + 1) n, uu i := by
            rw [← Finset.sum_Ico_consecutive uu (by omega : a ≤ b + 1) (by omega : b + 1 ≤ n)]
            congr 1
          have hsplit_x : ∑ i ∈ Finset.Ico a n, xxn i =
              (∑ i ∈ Finset.Icc a b, xxn i) + ∑ i ∈ Finset.Ico (b + 1) n, xxn i := by
            rw [← Finset.sum_Ico_consecutive xxn (by omega : a ≤ b + 1) (by omega : b + 1 ≤ n)]
            congr 1
          have hblock : ∑ i ∈ Finset.Icc a b, uu i ≤
              ((∑ i ∈ Finset.Icc a b, xxn i) + 2).choose 3 := by
            by_cases hb1 : b + 1 < n
            · refine pathGraph_left_block_bound k hx hbal hedge a b hab hb1 hpos ?_ ?_
              · rcases hleft with rfl | hprev
                · exact Or.inl rfl
                · refine Or.inr fun ha0 => ?_
                  have ha1n : a - 1 < n := by omega
                  have hprev0 := hprev ha0
                  dsimp [uu] at hprev0
                  rwa [dif_pos ha1n] at hprev0
              · have hb'eq : b + 1 = b' := by have := hb'_spec.1; omega
                have hu0 := hb'_spec.2.2
                change uu b' = 0 at hu0
                rw [← hb'eq] at hu0
                dsimp [uu] at hu0
                rwa [dif_pos hb1] at hu0
            · have hb_val : b = k + 1 := by omega
              have ha0 : 0 < a := by
                rcases hleft with rfl | hprev
                · exfalso
                  rcases hzero with ⟨z, hz⟩
                  have hzp : 0 < u z := by
                    simpa [Fin.eta] using hpos z.1 (Nat.zero_le _) (by have := z.isLt; omega)
                  omega
                · by_contra ha_le
                  have ha0' : a = 0 := by omega
                  subst ha0'
                  rcases hzero with ⟨z, hz⟩
                  have hzp : 0 < u z := by
                    simpa [Fin.eta] using hpos z.1 (Nat.zero_le _) (by have := z.isLt; omega)
                  omega
              have hleft_a : u ⟨a - 1, by omega⟩ = 0 := by
                rcases hleft with rfl | hprev
                · omega
                · have ha1n : a - 1 < n := by omega
                  have hprev0 := hprev ha0
                  dsimp [uu] at hprev0
                  rwa [dif_pos ha1n] at hprev0
              rw [hb_val]
              exact pathGraph_right_block_bound k hx hbal hedge a ha0 (by omega)
                (fun i hai hi => hpos i hai (by omega)) hleft_a
          have htail : ∑ i ∈ Finset.Ico (b + 1) n, uu i ≤
              ((∑ i ∈ Finset.Ico (b + 1) n, xxn i) + 2).choose 3 := by
            by_cases hb1 : b + 1 = n
            · simp [hb1]
            · have hb1_lt : b + 1 < n := by omega
              have hb'eq : b + 1 = b' := by have := hb'_spec.1; omega
              have hu_b1 : uu (b + 1) = 0 := by
                rw [hb'eq]; exact hb'_spec.2.2
              rw [Finset.sum_eq_sum_Ico_succ_bot hb1_lt, hu_b1, zero_add]
              have hleft' : b + 2 = 0 ∨ ∀ h : 0 < b + 2, uu (b + 2 - 1) = 0 :=
                Or.inr fun _ => by simpa using hu_b1
              have hih := ih (n - (b + 2)) (by omega) (b + 2) rfl (by omega) hleft'
              refine hih.trans (Nat.choose_le_choose 3 (by
                have : ∑ i ∈ Finset.Ico (b + 2) n, xxn i ≤
                    ∑ i ∈ Finset.Ico (b + 1) n, xxn i :=
                  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (by omega))
                omega))
          calc
            ∑ i ∈ Finset.Ico a n, uu i =
                (∑ i ∈ Finset.Icc a b, uu i) + ∑ i ∈ Finset.Ico (b + 1) n, uu i := hsplit_u
            _ ≤ ((∑ i ∈ Finset.Icc a b, xxn i) + 2).choose 3 +
                  ((∑ i ∈ Finset.Ico (b + 1) n, xxn i) + 2).choose 3 := Nat.add_le_add hblock htail
            _ ≤ ((∑ i ∈ Finset.Icc a b, xxn i) +
                  (∑ i ∈ Finset.Ico (b + 1) n, xxn i) + 2).choose 3 := choose3_superadd _ _
            _ = ((∑ i ∈ Finset.Ico a n, xxn i) + 2).choose 3 := by rw [← hsplit_x]
  have hmain := hseg n 0 rfl (Nat.zero_le n) (Or.inl rfl)
  have hsum_u_eq : ∑ i ∈ Finset.Ico 0 n, uu i = l := by
    rw [hl_eq, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [uu, dif_pos i.isLt]
  have hsum_x_eq : ∑ i ∈ Finset.Ico 0 n, xxn i = k := by
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    have hx_int : ((∑ i : Fin n, xxn i.1 : ℕ) : ℤ) = (k : ℤ) := by
      rw [← hsum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [xxn, i.isLt, Int.toNat_of_nonneg (hx i)]
    exact Int.ofNat.inj hx_int
  rw [hsum_u_eq, hsum_x_eq] at hmain
  exact hmain

private lemma pathGraph_plays_achieve (k : ℕ) :
    ((k + 2).choose 3) ∈ lengths (SimpleGraph.pathGraph (k + 2)) k := by
  let n := k + 2
  let P := SimpleGraph.pathGraph n
  let startCfg : ℕ → Fin n → ℤ := fun m i => if i.val = 0 then (m : ℤ) else 0
  let endCfg : ℕ → Fin n → ℤ := fun m i => if 1 ≤ i.val ∧ i.val ≤ m then 1 else 0
  let bumpCfg : ℕ → ℕ → Fin n → ℤ := fun m r i =>
    if i.val = r then 2 else if 1 ≤ i.val ∧ i.val ≤ m then 1 else 0
  have h0n : 0 < n := by omega
  have hdeg0 : P.degree (0 : Fin n) = 1 := pathGraph_degree_zero (by omega)
  have hn0_adj : ∀ u : Fin n, P.Adj (0 : Fin n) u ↔ u.val = 1 := by
    intro u; simp only [P, SimpleGraph.pathGraph_adj, Fin.val_zero]; omega
  have hdeg_mid : ∀ r, 1 ≤ r → ∀ hrn : r + 1 < n, P.degree ⟨r, by omega⟩ = 2 :=
    fun r hr1 hr2 => pathGraph_degree_mid (by omega) hr2
  have hmid_adj : ∀ r, 1 ≤ r → ∀ hrn : r + 1 < n, ∀ u : Fin n,
      P.Adj ⟨r, by omega⟩ u ↔ u.val = r - 1 ∨ u.val = r + 1 := by
    intro r hr1 hr2 u; simp only [P, SimpleGraph.pathGraph_adj]; omega
  have hsweep_step : ∀ m r, 1 ≤ m → m + 1 ≤ k → 1 ≤ r → r ≤ m →
      Plays P (bumpCfg m r) (r + 1) (if r < m then bumpCfg m (r + 1) else endCfg (m + 1)) := by
    intro m r hm1 hmk hr1 hrm
    have hrn : r < n := by omega
    have hr1n : r + 1 < n := by omega
    let target : Fin n → ℤ := if r < m then bumpCfg m (r + 1) else endCfg (m + 1)
    let sweep : ℕ → Fin n → ℤ := fun j i =>
      target i + (if i.val = j then 1 else 0) - (if i.val = j + 1 then 1 else 0)
    have htarget_val : (target (0 : Fin n) = 0) ∧
        (∀ t, 1 ≤ t → ∀ htn : t < n, t ≤ r → target ⟨t, htn⟩ = 1) := by
      refine ⟨?_, ?_⟩
      · dsimp [target, bumpCfg, endCfg]
        split_ifs <;> simp
      · intro t ht1 htn htr
        dsimp [target, bumpCfg, endCfg]
        split_ifs with hlt
        · have ht_ne : t ≠ r + 1 := by omega
          have htm : 1 ≤ t ∧ t ≤ m := ⟨ht1, by omega⟩
          simp [ht_ne, htm]
        · have htm : 1 ≤ t ∧ t ≤ m + 1 := ⟨ht1, by omega⟩
          simp [htm]
    have hfirst : Plays P (bumpCfg m r) 1 (sweep (r - 1)) := by
      have hleg : (P.degree ⟨r, hrn⟩ : ℤ) ≤ bumpCfg m r ⟨r, hrn⟩ := by
        rw [hdeg_mid r hr1 hr1n]
        simp [bumpCfg]
      have hfire : fire P (bumpCfg m r) ⟨r, hrn⟩ = sweep (r - 1) := by
        ext u
        dsimp [fire, sweep]
        rw [hdeg_mid r hr1 hr1n, hmid_adj r hr1 hr1n, Nat.sub_add_cancel hr1]
        by_cases hur : u.val = r
        · have hu_eq : u = ⟨r, hrn⟩ := Fin.ext hur
          have hne_adj : ¬ (u.val = r - 1 ∨ u.val = r + 1) := by omega
          have hne_m1 : u.val ≠ r - 1 := by omega
          have htar : target u = 1 := hu_eq ▸ htarget_val.2 r hr1 hrn le_rfl
          dsimp [bumpCfg]
          rw [if_pos hu_eq, if_pos hur, if_neg hne_adj, htar, if_neg hne_m1, if_pos hur]
          norm_num
        · have hne_u : u ≠ ⟨r, hrn⟩ := fun h => hur (congrArg Fin.val h)
          rw [if_neg hne_u]
          by_cases hrm_lt : r < m <;>
            simp only [target, hrm_lt, ↓reduceIte, bumpCfg, endCfg] <;>
            split_ifs <;> (try simp only [not_or] at *) <;> omega
      exact Plays.cons ⟨r, hrn⟩ hleg (hfire ▸ Plays.nil _)
    have hback : ∀ j, j ≤ r - 1 → Plays P (sweep j) (j + 1) target := by
      intro j hj
      induction j with
      | zero =>
        have hleg : (P.degree (0 : Fin n) : ℤ) ≤ sweep 0 (0 : Fin n) := by
          rw [hdeg0]
          dsimp [sweep]
          rw [htarget_val.1]
          omega
        have hfire : fire P (sweep 0) (0 : Fin n) = target := by
          ext u
          dsimp [fire, sweep]
          rw [hdeg0, hn0_adj]
          by_cases hu0 : u.val = 0
          · have hu_eq : u = (0 : Fin n) := Fin.ext hu0
            have hu1 : u.val ≠ 1 := by omega
            rw [if_pos hu_eq, if_pos hu0, if_neg hu1, if_neg hu1]
            norm_num
          · have hne0 : u ≠ (0 : Fin n) := fun h => hu0 (congrArg Fin.val h)
            rw [if_neg hne0, if_neg hu0]
            by_cases hu1 : u.val = 1
            · rw [if_pos hu1, if_pos hu1]; ring
            · rw [if_neg hu1, if_neg hu1]; ring
        exact Plays.cons (0 : Fin n) hleg (hfire ▸ Plays.nil _)
      | succ j ih =>
        have hj1n : j + 1 < n := by omega
        have hj2n : j + 2 < n := by omega
        have hleg : (P.degree ⟨j + 1, hj1n⟩ : ℤ) ≤ sweep (j + 1) ⟨j + 1, hj1n⟩ := by
          rw [hdeg_mid (j + 1) (by omega) hj2n]
          dsimp [sweep]
          rw [htarget_val.2 (j + 1) (by omega) hj1n (by omega)]
          simp
        have hfire : fire P (sweep (j + 1)) ⟨j + 1, hj1n⟩ = sweep j := by
          ext u
          dsimp [fire, sweep]
          rw [hdeg_mid (j + 1) (by omega) hj2n, hmid_adj (j + 1) (by omega) hj2n]
          rw [show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega]
          by_cases huj1 : u.val = j + 1
          · have hu_eq : u = ⟨j + 1, hj1n⟩ := Fin.ext huj1
            subst hu_eq
            rw [if_pos rfl]
            simp only
            split_ifs <;> (try simp only [not_or] at *) <;> omega
          · have hne_u : u ≠ ⟨j + 1, hj1n⟩ := fun h => huj1 (congrArg Fin.val h)
            rw [if_neg hne_u]
            split_ifs <;> (try simp only [not_or] at *) <;> omega
        exact Plays.cons ⟨j + 1, hj1n⟩ hleg (hfire ▸ ih (by omega))
    have htotal := plays_trans hfirst (hback (r - 1) le_rfl)
    rwa [show 1 + (r - 1 + 1) = r + 1 by omega] at htotal
  have hbuild : ∀ m, m ≤ k → Plays P (startCfg m) ((m + 2).choose 3) (endCfg m) := by
    intro m hm
    induction m with
    | zero =>
      have h0eq : startCfg 0 = endCfg 0 := by
        ext i; dsimp [startCfg, endCfg]; split_ifs <;> omega
      rw [h0eq]
      exact Plays.nil _
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        have hleg : (P.degree (0 : Fin n) : ℤ) ≤ startCfg 1 (0 : Fin n) := by
          rw [hdeg0]; simp [startCfg]
        have hfire : fire P (startCfg 1) (0 : Fin n) = endCfg 1 := by
          ext u
          dsimp [fire, startCfg, endCfg]
          rw [hdeg0, hn0_adj]
          by_cases hu0 : u.val = 0
          · have hu_eq : u = (0 : Fin n) := Fin.ext hu0
            have hu1 : u.val ≠ 1 := by omega
            have hne1 : ¬ (1 ≤ u.val ∧ u.val ≤ 1) := by omega
            rw [if_pos hu0, if_pos hu_eq, if_neg hu1, if_neg hne1]
            norm_num
          · have hne_u : u ≠ (0 : Fin n) := fun h => hu0 (congrArg Fin.val h)
            rw [if_neg hu0, if_neg hne_u]
            by_cases hu1 : u.val = 1
            · have he1 : 1 ≤ u.val ∧ u.val ≤ 1 := ⟨by omega, by omega⟩
              rw [if_pos hu1, if_pos he1]; norm_num
            · have hne1 : ¬ (1 ≤ u.val ∧ u.val ≤ 1) := by omega
              rw [if_neg hu1, if_neg hne1]; norm_num
        have h1 : Plays P (startCfg 1) 1 (endCfg 1) :=
          Plays.cons (0 : Fin n) hleg (hfire ▸ Plays.nil _)
        simpa using h1
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        let e0 : Fin n → ℤ := fun i => if i.val = 0 then 1 else 0
        have he0_nonneg : ∀ i, 0 ≤ e0 i := fun i => by dsimp [e0]; split_ifs <;> norm_num
        have hstart_eq : startCfg (m + 1) = fun i => startCfg m i + e0 i := by
          ext i; dsimp [startCfg, e0]; split_ifs <;> push_cast <;> ring
        have hpart1 : Plays P (startCfg (m + 1)) ((m + 2).choose 3) (fun i => endCfg m i + e0 i) := by
          rw [hstart_eq]
          exact plays_add_const_nonneg he0_nonneg (ih (by omega))
        have hstep0 : Plays P (fun i => endCfg m i + e0 i) 1 (bumpCfg m 1) := by
          have hleg : (P.degree (0 : Fin n) : ℤ) ≤ endCfg m (0 : Fin n) + e0 (0 : Fin n) := by
            rw [hdeg0]; simp [endCfg, e0]
          have hfire : fire P (fun i => endCfg m i + e0 i) (0 : Fin n) = bumpCfg m 1 := by
            ext u
            dsimp [fire, endCfg, e0, bumpCfg]
            rw [hdeg0, hn0_adj]
            by_cases hu0 : u.val = 0
            · have hu_eq : u = (0 : Fin n) := Fin.ext hu0
              have hu1 : u.val ≠ 1 := by omega
              have hne1 : ¬ (1 ≤ u.val ∧ u.val ≤ m) := by omega
              rw [if_neg hne1, if_pos hu0, if_pos hu_eq, if_neg hu1, if_neg hu1]
              norm_num
            · have hne_u : u ≠ (0 : Fin n) := fun h => hu0 (congrArg Fin.val h)
              rw [if_neg hu0, if_neg hne_u]
              by_cases hu1 : u.val = 1
              · have he1 : 1 ≤ u.val ∧ u.val ≤ m := ⟨by omega, by omega⟩
                rw [if_pos he1, if_pos hu1, if_pos hu1]; norm_num
              · rw [if_neg hu1, if_neg hu1]; ring
          exact Plays.cons (0 : Fin n) hleg (hfire ▸ Plays.nil _)
        have hchain : ∀ r, 1 ≤ r → r ≤ m + 1 →
            Plays P (bumpCfg m 1) (∑ i ∈ Finset.Ico 1 r, (i + 1))
              (if r ≤ m then bumpCfg m r else endCfg (m + 1)) := by
          intro r hr1 hrm
          induction r, hr1 using Nat.le_induction with
          | base =>
            rw [Finset.Ico_self, Finset.sum_empty, if_pos hm1]
            exact Plays.nil _
          | succ r hr1 ih_r =>
            have hrm' : r ≤ m := by omega
            have ih_r' := ih_r (by omega)
            simp only [hrm', ↓reduceIte] at ih_r'
            have hstep := hsweep_step m r hm1 hm hr1 hrm'
            have hcomb := plays_trans ih_r' hstep
            rw [← Finset.sum_Ico_succ_top hr1] at hcomb
            by_cases hr_lt : r < m
            · have hr1_le : r + 1 ≤ m := hr_lt
              simpa [hr_lt, hr1_le] using hcomb
            · have hr_not_le : ¬ r + 1 ≤ m := by omega
              simpa [hr_lt, hr_not_le] using hcomb
        have hfin := hchain (m + 1) (by omega) le_rfl
        simp only [show ¬ m + 1 ≤ m by omega, ↓reduceIte] at hfin
        have hstep_all := plays_trans (plays_trans hpart1 hstep0) hfin
        have hlen_sum : (m + 2).choose 3 + 1 + ∑ i ∈ Finset.Ico 1 (m + 1), (i + 1) =
            (m + 1 + 2).choose 3 := by
          rw [add_assoc, sum_Ico_one, show m + 1 + 2 = (m + 2) + 1 by omega,
            Nat.choose_succ_succ (m + 2) 2, add_comm]
        rwa [hlen_sum] at hstep_all
  refine ⟨startCfg k, endCfg k, ?_, ?_, hbuild k le_rfl⟩
  · intro i; dsimp [startCfg]; split_ifs <;> omega
  · have hsingle : ∀ i : Fin n, startCfg k i = if i = (0 : Fin n) then (k : ℤ) else 0 := by
      intro i
      dsimp [startCfg]
      by_cases hi0 : i.val = 0
      · have hfin : i = (0 : Fin n) := Fin.ext hi0
        rw [if_pos hi0, if_pos hfin]
      · have hfin : i ≠ (0 : Fin n) := fun h => hi0 (congrArg Fin.val h)
        rw [if_neg hi0, if_neg hfin]
    simp_rw [hsingle, Finset.sum_ite_eq', mem_univ]
    simp

end PathTreeAndBounds

/-- Combined proof for `OMA.S_mo_178545.main`. -/
theorem path_and_star_chip_firing (k : ℕ) :
    let P := SimpleGraph.pathGraph (k + 2)
    let S := SimpleGraph.starGraph (0 : Fin (k + 2))
    criticalOrder P = 1 ∧ criticalOrder S = 1 ∧
      IsGreatest (lengths P k) ((k + 2).choose 3) ∧ IsGreatest (lengths S k) k := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact criticalOrder_eq_one_of_isTree (pathGraph_isTree (k + 1))
  · exact criticalOrder_eq_one_of_isTree (SimpleGraph.isTree_starGraph 0)
  · refine ⟨pathGraph_plays_achieve k, ?_⟩
    rintro l ⟨x, y, hx, hsum, hp⟩
    exact pathGraph_plays_bound k hx hsum hp
  · refine ⟨starGraph_plays_achieve k, ?_⟩
    rintro l ⟨x, y, hx, hsum, hp⟩
    exact starGraph_plays_bound k hx hsum hp

end OMA.P_mo_178545

/-- Proves `OMA.S_mo_178545.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_178545.main :=
  OMA.P_mo_178545.path_and_star_chip_firing
