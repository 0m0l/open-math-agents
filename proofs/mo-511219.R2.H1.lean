import OMAReductions.R_mo_511219_R2

/- Credit: @bigdegenenergy. -/

namespace OMA.AssocSmall

open OMA.S_mo_511219

private instance (n : ℕ) (d : Fin n × Fin n) : Decidable (IsDiag n d) := by
  unfold IsDiag
  infer_instance

private instance {n : ℕ} (d e : Fin n × Fin n) : Decidable (Crosses d e) := by
  unfold Crosses
  infer_instance

/-- On a sublist of the diagonals, test both noncrossing and maximality. -/
private def good {n : ℕ} (ds t : List (Fin n × Fin n)) : Bool :=
  (t.all fun d => t.all fun e => decide (¬ Crosses d e)) &&
  (ds.all fun d => decide (d ∈ t) || t.any (fun e => decide (Crosses d e)))

private lemma good_iff {n : ℕ} {ds t : List (Fin n × Fin n)}
    (hd : ∀ d, IsDiag n d ↔ d ∈ ds) (ht : t.Sublist ds) :
    good ds t = true ↔ IsTriangulation n t.toFinset := by
  simp only [good, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hn, hm⟩
    refine ⟨fun d h => (hd d).2 (ht.subset (List.mem_toFinset.mp h)), ?_, ?_⟩
    · simpa only [List.mem_toFinset] using hn
    · intro d hdi hno
      rcases hm d ((hd d).1 hdi) with h | ⟨e, he, hc⟩
      · exact (hno (List.mem_toFinset.mpr h)).elim
      · exact ⟨e, List.mem_toFinset.mpr he, hc⟩
  · rintro ⟨_, hn, hm⟩
    refine ⟨?_, ?_⟩
    · simpa only [List.mem_toFinset] using hn
    · intro d hdi
      by_cases h : d ∈ t
      · exact Or.inl h
      · have hc := hm d ((hd d).2 hdi) (fun he => h (List.mem_toFinset.mp he))
        exact Or.inr (by simpa only [List.mem_toFinset] using hc)

private def enumerate {n : ℕ} (ds : List (Fin n × Fin n)) :
    List (Finset (Fin n × Fin n)) :=
  (ds.sublists'.filter (good ds)).map List.toFinset

private lemma mem_enumerate {n : ℕ} {ds : List (Fin n × Fin n)}
    (hd : ∀ d, IsDiag n d ↔ d ∈ ds) (T : Finset (Fin n × Fin n)) :
    T ∈ enumerate ds ↔ IsTriangulation n T := by
  simp only [enumerate, List.mem_map, List.mem_filter, List.mem_sublists']
  constructor
  · rintro ⟨t, ⟨ht, hg⟩, rfl⟩
    exact (good_iff hd ht).mp hg
  · intro h
    let t := ds.filter fun d => decide (d ∈ T)
    have ht : t.Sublist ds := List.filter_sublist
    have hT : t.toFinset = T := by
      ext d
      simp only [t, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hm => ⟨(hd d).mp (h.1 d hm), hm⟩⟩
    exact ⟨t, ⟨ht, (good_iff hd ht).mpr (hT.symm ▸ h)⟩, hT⟩

/-- A labeling with one zero, edge increments at most one, and a descending
neighbor at every nonzero vertex is the shortest-walk distance. -/
private lemma label_distance {V : Type*} {G : SimpleGraph V} (v : V) (d : V → ℕ)
    (hz : ∀ u, d u = 0 ↔ u = v)
    (he : ∀ {a b}, G.Adj a b → d b ≤ d a + 1)
    (hs : ∀ u, u ≠ v → ∃ w, G.Adj w u ∧ d w + 1 = d u) (u : V) :
    G.Reachable v u ∧ G.dist v u = d u := by
  have hw : ∀ t w, d w = t → ∃ p : G.Walk v w, p.length = t := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro w htw
      by_cases hv : w = v
      · subst w
        exact ⟨.nil, ((hz v).2 rfl).symm.trans htw⟩
      · obtain ⟨z, hzw, hd⟩ := hs w hv
        obtain ⟨p, hp⟩ := ih (d z) (by omega) z rfl
        exact ⟨p.concat hzw, by rw [SimpleGraph.Walk.length_concat, hp, hd, htw]⟩
  have lower {a b : V} (p : G.Walk a b) : d b ≤ d a + p.length := by
    induction p with
    | nil => simp
    | cons h p ih =>
      have hh := he h
      rw [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨p, hp⟩ := hw (d u) u rfl
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have hle := G.dist_le p
  have hge := lower q
  rw [(hz v).2 rfl, Nat.zero_add, hq] at hge
  exact ⟨p.reachable, le_antisymm (hp ▸ hle) hge⟩

private abbrev flip {n : ℕ} (a b : Finset (Fin n × Fin n)) : Prop :=
  a ≠ b ∧ ((a \ b).card = 1 ∨ (b \ a).card = 1)

private def counts {m : ℕ} (r : Fin m → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun j => r j = k).card

private abbrev rowOK {n m : ℕ} (tab : Fin m → Finset (Fin n × Fin n))
    (ps : List (List ℕ)) (i : Fin m) (r : Fin m → ℕ) : Prop :=
  (∀ j, (r j = 0 ↔ j = i) ∧ r j < 5) ∧
  (∀ j l, flip (tab j) (tab l) → r l ≤ r j + 1) ∧
  (∀ j, j ≠ i → ∃ l, flip (tab l) (tab j) ∧ r l + 1 = r j) ∧
  ps.any (fun p => decide (∀ k : Fin 5, counts r k = p.getD k 0)) = true

/-- Transfer checked finite tables to the graph defined in the statement. -/
private lemma certify {n m : ℕ} {ds : List (Fin n × Fin n)}
    {tab : Fin m → Finset (Fin n × Fin n)} {ps : List (List ℕ)}
    {mat : Fin m → Fin m → ℕ}
    (hd : ∀ d, IsDiag n d ↔ d ∈ ds) (ht : enumerate ds = List.ofFn tab)
    (hi : ∀ i j, tab i = tab j → i = j) (hlen : ∀ p ∈ ps, List.length p ≤ 5)
    (hc : ∀ i, rowOK tab ps i (mat i)) (T : Tri n) :
    ∃ p ∈ ps, ∀ k, s n T k = p.getD k 0 := by
  have ht' (U : Finset (Fin n × Fin n)) : U ∈ List.ofFn tab ↔ IsTriangulation n U :=
    ht ▸ mem_enumerate hd U
  let v (i : Fin m) : Tri n := ⟨tab i, (ht' _).mp (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
  have hv : Function.Bijective v := by
    refine ⟨fun i j h => hi i j (congrArg Subtype.val h), ?_⟩
    intro U
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp ((ht' U.val).mpr U.property)
    exact ⟨j, Subtype.ext hj⟩
  let e := Equiv.ofBijective v hv
  have ha (i j : Fin m) : (assoc n).Adj (e i) (e j) ↔ flip (tab i) (tab j) := by
    have heq : e i = e j ↔ tab i = tab j :=
      ⟨congrArg (fun t : Tri n => t.1), fun h => Subtype.ext h⟩
    rw [assoc, SimpleGraph.fromRel_adj, Ne, heq]
    rfl
  obtain ⟨i, rfl⟩ := e.surjective T
  obtain ⟨hz, he, hs, hp⟩ := hc i
  obtain ⟨p, hps, hp⟩ := List.any_eq_true.mp hp
  have hpc := decide_eq_true_eq.mp hp
  let d (U : Tri n) := mat i (e.symm U)
  have hdist : ∀ U, (assoc n).Reachable (e i) U ∧ (assoc n).dist (e i) U = d U := by
    apply label_distance
    · intro U
      obtain ⟨j, rfl⟩ := e.surjective U
      simpa [d] using (hz j).1
    · intro U W hUW
      obtain ⟨j, rfl⟩ := e.surjective U
      obtain ⟨l, rfl⟩ := e.surjective W
      simpa [d] using he j l ((ha j l).mp hUW)
    · intro U hU
      obtain ⟨j, rfl⟩ := e.surjective U
      obtain ⟨l, hl, hl'⟩ := hs j (fun h => hU (congrArg e h))
      exact ⟨e l, (ha l j).mpr hl, by simpa [d] using hl'⟩
  refine ⟨p, hps, fun k => ?_⟩
  let F := Finset.univ.filter fun j : Fin m => mat i j = k
  have hF (j : Fin m) : j ∈ F ↔ mat i j = k := by simp [F]
  have hset : {U : Tri n | (assoc n).Reachable (e i) U ∧ (assoc n).dist (e i) U = k} =
      e '' (F : Set (Fin m)) := by
    ext U
    obtain ⟨j, rfl⟩ := e.surjective U
    have h := hdist (e j)
    constructor
    · intro h'
      exact ⟨j, (hF j).mpr (by simpa [d] using h.2.symm.trans h'.2), rfl⟩
    · rintro ⟨l, hl, hlj⟩
      have hj : j ∈ F := e.injective hlj ▸ hl
      exact ⟨h.1, h.2.trans (by simpa [d] using (hF j).mp hj)⟩
  rw [s, hset, e.injective.injOn.ncard_image, Set.ncard_coe_finset]
  change counts (mat i) k = p.getD k 0
  by_cases hk : k < 5
  · exact hpc ⟨k, hk⟩
  · rw [List.getD_eq_default _ _ (by have := hlen p hps; omega)]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun j hj => hk ((hF j).mp hj ▸ (hz j).2)

private def tab3 : Fin 1 → Finset (Fin 3 × Fin 3) := ![∅]
private def mat3 : Fin 1 → Fin 1 → ℕ := ![![0]]

private lemma small3 (T : Tri 3) : ∀ k, s 3 T k = ([1] : List ℕ).getD k 0 := by
  have h := certify (ds := []) (tab := tab3) (ps := [[1]]) (mat := mat3)
    (by decide) (by decide) (by decide) (by simp) (by decide) T
  obtain ⟨p, hp, h⟩ := h
  have : p = [1] := by simpa using hp
  simpa only [this] using h

private def ds4 : List (Fin 4 × Fin 4) := [(0, 2), (1, 3)]
private def tab4 : Fin 2 → Finset (Fin 4 × Fin 4) := ![{(1, 3)}, {(0, 2)}]
private def mat4 : Fin 2 → Fin 2 → ℕ := ![![0, 1], ![1, 0]]

private lemma small4 (T : Tri 4) : ∀ k, s 4 T k = ([1, 1] : List ℕ).getD k 0 := by
  have h := certify (ds := ds4) (tab := tab4) (ps := [[1, 1]]) (mat := mat4)
    (by decide) (by decide) (by decide) (by simp) (by decide) T
  obtain ⟨p, hp, h⟩ := h
  have : p = [1, 1] := by simpa using hp
  simpa only [this] using h

private def ds5 : List (Fin 5 × Fin 5) := [(0, 2), (0, 3), (1, 3), (1, 4), (2, 4)]
private def tab5 : Fin 5 → Finset (Fin 5 × Fin 5) :=
  ![{(1, 4), (2, 4)}, {(1, 3), (1, 4)}, {(0, 3), (1, 3)}, {(0, 2), (2, 4)}, {(0, 2), (0, 3)}]
private def mat5 : Fin 5 → Fin 5 → ℕ := ![
  ![0, 1, 2, 1, 2], ![1, 0, 1, 2, 2], ![2, 1, 0, 2, 1], ![1, 2, 2, 0, 1], ![2, 2, 1, 1, 0]]

private lemma small5 (T : Tri 5) : ∀ k, s 5 T k = ([1, 2, 2] : List ℕ).getD k 0 := by
  have h := certify (ds := ds5) (tab := tab5) (ps := [[1, 2, 2]]) (mat := mat5)
    (by decide) (by decide) (by decide) (by simp) (by decide) T
  obtain ⟨p, hp, h⟩ := h
  have : p = [1, 2, 2] := by simpa using hp
  simpa only [this] using h

private def ds6 : List (Fin 6 × Fin 6) :=
  [(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 5)]
private def tab6 : Fin 14 → Finset (Fin 6 × Fin 6) := ![
  {(1, 5), (2, 5), (3, 5)}, {(1, 5), (2, 4), (2, 5)}, {(1, 4), (1, 5), (2, 4)},
  {(1, 3), (1, 5), (3, 5)}, {(1, 3), (1, 4), (1, 5)}, {(0, 4), (1, 4), (2, 4)},
  {(0, 4), (1, 3), (1, 4)}, {(0, 3), (1, 3), (3, 5)}, {(0, 3), (0, 4), (1, 3)},
  {(0, 2), (2, 5), (3, 5)}, {(0, 2), (2, 4), (2, 5)}, {(0, 2), (0, 4), (2, 4)},
  {(0, 2), (0, 3), (3, 5)}, {(0, 2), (0, 3), (0, 4)}]
private def mat6 : Fin 14 → Fin 14 → ℕ := ![
  ![0, 1, 2, 1, 2, 3, 3, 2, 3, 1, 2, 3, 2, 3],
  ![1, 0, 1, 2, 2, 2, 3, 3, 4, 2, 1, 2, 3, 3],
  ![2, 1, 0, 2, 1, 1, 2, 3, 3, 3, 2, 2, 4, 3],
  ![1, 2, 2, 0, 1, 3, 2, 1, 2, 2, 3, 4, 2, 3],
  ![2, 2, 1, 1, 0, 2, 1, 2, 2, 3, 3, 3, 3, 3],
  ![3, 2, 1, 3, 2, 0, 1, 3, 2, 3, 2, 1, 3, 2],
  ![3, 3, 2, 2, 1, 1, 0, 2, 1, 4, 3, 2, 3, 2],
  ![2, 3, 3, 1, 2, 3, 2, 0, 1, 2, 3, 3, 1, 2],
  ![3, 4, 3, 2, 2, 2, 1, 1, 0, 3, 3, 2, 2, 1],
  ![1, 2, 3, 2, 3, 3, 4, 2, 3, 0, 1, 2, 1, 2],
  ![2, 1, 2, 3, 3, 2, 3, 3, 3, 1, 0, 1, 2, 2],
  ![3, 2, 2, 4, 3, 1, 2, 3, 2, 2, 1, 0, 2, 1],
  ![2, 3, 4, 2, 3, 3, 3, 1, 2, 1, 2, 2, 0, 1],
  ![3, 3, 3, 3, 3, 2, 2, 2, 1, 2, 2, 1, 1, 0]]
private def ps6 : List (List ℕ) := [[1, 3, 5, 5], [1, 3, 5, 4, 1], [1, 3, 6, 3, 1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private lemma small6 (T : Tri 6) : ∃ p ∈ ps6, ∀ k, s 6 T k = p.getD k 0 := by
  apply certify (ds := ds6) (tab := tab6) (mat := mat6)
  · decide
  · decide
  · decide
  · simp [ps6]
  · intro i
    fin_cases i <;> decide

end OMA.AssocSmall

open OMA.S_mo_511219 OMA.AssocSmall in
theorem OMA.solution : OMA.R_mo_511219_R2.H1 := by
  intro n hlo hhi T
  interval_cases n
  · exact ⟨[1], Or.inl ⟨rfl, rfl⟩, small3 T⟩
  · exact ⟨[1, 1], Or.inr (Or.inl ⟨rfl, rfl⟩), small4 T⟩
  · exact ⟨[1, 2, 2], Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), small5 T⟩
  · obtain ⟨p, hp, h⟩ := small6 T
    refine ⟨p, Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩)), h⟩
    simpa [ps6] using hp
