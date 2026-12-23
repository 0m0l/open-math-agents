import OMAStatements.S_arxiv_2204_07928

/-!
Disproof of the List Colouring Reconfiguration Conjecture of arXiv:2204.07928.

The counterexample is the graph G_5 of W. Cames van Batenburg, Large diameter for
(Δ+2)-colouring reconfiguration, arXiv:2611.17022, Theorem 3, for t = 5: vertices x_i
(i < 5) and y_ij (i ≠ j), where y_ij is adjacent to x_i and x_j. It has 25 vertices, maximum
degree 8 and matching number 5 (every edge meets X = {x_i}). All lists are {0, ..., 9}, which
has 10 >= d(v) + 2 colours at every vertex. With a_i = i and b_i = 5 + i, the colourings
α(x_i) = a_i, α(y_ij) = b_i and β(x_i) = b_i, β(y_ij) = a_j are at distance at least 31 > 25 + 5.

The argument follows the proof of Theorem 3 there: every vertex is recoloured at least once;
a vertex x_i recoloured exactly twice has a repeated neighbour y_ij or y_ji (Claim 1); two
vertices x_i, x_j recoloured exactly once force y_ij or y_ji to be repeated (Claim 2); and a
finite count finishes the bound. A walk in the reconfiguration graph is read as the sequence of
colourings along it.
-/

namespace OMA.P_arxiv_2204_07928

open OMA.S_arxiv_2204_07928

/-- The vertices of `G_5`: `x_i = inl i`, and `inr (i, r)` is `y_ij` with `j = skip i r`. -/
abbrev V := Fin 5 ⊕ (Fin 5 × Fin 4)

/-- The second index `j ≠ i` of the vertex `inr (i, r)`. -/
def skip (i : Fin 5) (r : Fin 4) : ℕ := if r.val < i.val then r.val else r.val + 1

/-- Adjacency of `G_5`: `x_k` is adjacent to `y_ij` exactly when `k = i` or `k = j`. -/
def adj : V → V → Prop
  | Sum.inl k, Sum.inr (i, r) => k.val = i.val ∨ k.val = skip i r
  | Sum.inr (i, r), Sum.inl k => k.val = i.val ∨ k.val = skip i r
  | _, _ => False

instance : DecidableRel adj := fun u v => by
  rcases u with u | ⟨i, r⟩ <;> rcases v with v | ⟨j, s⟩ <;> unfold adj <;> infer_instance

/-- The graph `G_5` of arXiv:2611.17022, Theorem 3. -/
def G : SimpleGraph V where
  Adj := adj
  symm := ⟨fun u v h => by
    rcases u with u | ⟨i, r⟩ <;> rcases v with v | ⟨j, s⟩ <;> simp_all [adj]⟩
  loopless := ⟨fun u h => by
    rcases u with u | ⟨i, r⟩ <;> simp_all [adj]⟩

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel adj)

/-- All lists are the ten colours `0, ..., 9` (`a_i = i`, `b_i = 5 + i`). -/
def L : V → Finset ℕ := fun _ => Finset.range 10

/-- The colouring `α`: `α(x_i) = a_i`, `α(y_ij) = b_i`. -/
def α : V → ℕ
  | Sum.inl i => i.val
  | Sum.inr (i, _) => 5 + i.val

/-- The colouring `β`: `β(x_i) = b_i`, `β(y_ij) = a_j`. -/
def β : V → ℕ
  | Sum.inl i => 5 + i.val
  | Sum.inr (i, r) => skip i r

theorem α_col : IsLColouring G L α := by
  refine ⟨fun v => ?_, ?_⟩
  · simp only [L, Finset.mem_range]
    rcases v with v | ⟨i, r⟩ <;> simp [α] <;> omega
  · decide

theorem β_col : IsLColouring G L β := by
  refine ⟨fun v => ?_, ?_⟩
  · simp only [L, Finset.mem_range]
    rcases v with v | ⟨i, r⟩ <;> simp only [β, skip] <;> (try split) <;> omega
  · decide

theorem α_ne_β : ∀ v, α v ≠ β v := by decide

theorem α_x (i : Fin 5) : α (Sum.inl i) = i.val := rfl
theorem β_x (i : Fin 5) : β (Sum.inl i) = 5 + i.val := rfl

/-- The position code of `j` among the indices different from `i`. -/
def code (i j : Fin 5) : Fin 4 :=
  ⟨if j.val < i.val then j.val else j.val - 1, by split <;> omega⟩

/-- The vertex `y_ij`. -/
def yv (i j : Fin 5) : V := Sum.inr (i, code i j)

theorem adj_x_y1 : ∀ i j : Fin 5, i ≠ j → G.Adj (Sum.inl i) (yv i j) := by decide
theorem adj_x_y2 : ∀ i j : Fin 5, i ≠ j → G.Adj (Sum.inl j) (yv i j) := by decide
theorem α_y : ∀ i j : Fin 5, α (yv i j) = 5 + i.val := by decide
theorem β_y : ∀ i j : Fin 5, i ≠ j → β (yv i j) = j.val := by decide
theorem x_ne_y : ∀ i j k : Fin 5, (Sum.inl k : V) ≠ yv i j := by decide


section Core

variable (m : ℕ) (f : ℕ → V → ℕ)
  (hp : ∀ k u v, G.Adj u v → f k u ≠ f k v)
  (hc : ∀ k v, f k v < 10)
  (hs : ∀ k < m, ∃ v, f k v ≠ f (k + 1) v ∧ ∀ u, u ≠ v → f k u = f (k + 1) u)
  (h0 : f 0 = α) (hm : f m = β)

/-- The steps at which the vertex `v` is recoloured. -/
def S (v : V) : Finset ℕ := (Finset.range m).filter (fun k => f k v ≠ f (k + 1) v)

/-- The number of recolourings of `v`. -/
def cnt (v : V) : ℕ := (S m f v).card

include hs in
theorem uniq {k : ℕ} (hk : k < m) {u v : V} (hu : f k u ≠ f (k + 1) u)
    (hv : f k v ≠ f (k + 1) v) : u = v := by
  obtain ⟨w, -, hw⟩ := hs k hk
  by_contra huv
  by_cases h : u = w
  · subst h
    exact hv (hw v (Ne.symm huv))
  · exact hu (hw u h)

theorem stable (v : V) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → f j v = f (j + 1) v) : f a v = f b v := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [ih (fun j h1 h2 => h j h1 (by omega))]
    exact h n hn (by omega)

theorem notin {v : V} {j : ℕ} (hj : j < m) (h : j ∉ S m f v) : f j v = f (j + 1) v := by
  simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_not] at h
  exact h hj

include hs in
theorem sum_cnt : ∑ v, cnt m f v = m := by
  simp only [cnt, S, Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ k ∈ Finset.range m, (∑ v : V, if f k v ≠ f (k + 1) v then 1 else 0) = 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Finset.card_filter]
    obtain ⟨w, hw, -⟩ := hs k hk
    rw [Finset.card_eq_one]
    refine ⟨w, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hu
      exact uniq m f hs hk hu hw
    · rintro rfl
      exact hw
  rw [Finset.sum_congr rfl this]
  simp

include h0 hm in
theorem cnt_pos (v : V) : 1 ≤ cnt m f v := by
  by_contra h
  have h' : S m f v = ∅ := by
    rw [← Finset.card_eq_zero]
    simp only [cnt] at h
    omega
  have := stable f v (Nat.zero_le m) (fun j _ hj => notin m f hj (by rw [h']; simp))
  rw [h0, hm] at this
  exact α_ne_β v this

theorem once {v : V} (h : cnt m f v = 1) : ∃ p < m, f p v ≠ f (p + 1) v ∧
    (∀ k ≤ p, f k v = f 0 v) ∧ (∀ k, p < k → k ≤ m → f k v = f m v) := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  have hmem : p ∈ S m f v := by rw [hp]; simp
  simp only [S, Finset.mem_filter, Finset.mem_range] at hmem
  have hno : ∀ j, j < m → j ≠ p → f j v = f (j + 1) v := fun j hj hjp =>
    notin m f hj (by rw [hp]; simpa using hjp)
  refine ⟨p, hmem.1, hmem.2, fun k hk => ?_, fun k hk hkm => ?_⟩
  · exact (stable f v (Nat.zero_le k) (fun j _ hj => hno j (by omega) (by omega))).symm
  · exact stable f v hkm (fun j hj hj' => hno j hj' (by omega))

theorem twice {v : V} (h : cnt m f v = 2) : ∃ p q, p < q ∧ q < m ∧
    f p v ≠ f (p + 1) v ∧ f q v ≠ f (q + 1) v ∧
    (∀ k ≤ p, f k v = f 0 v) ∧ (∀ k, p < k → k ≤ q → f k v = f (p + 1) v) ∧
    (∀ k, q < k → k ≤ m → f k v = f m v) := by
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp h
  have key : ∀ p q, p < q → S m f v = {p, q} → ∃ p q, p < q ∧ q < m ∧
      f p v ≠ f (p + 1) v ∧ f q v ≠ f (q + 1) v ∧
      (∀ k ≤ p, f k v = f 0 v) ∧ (∀ k, p < k → k ≤ q → f k v = f (p + 1) v) ∧
      (∀ k, q < k → k ≤ m → f k v = f m v) := by
    intro p q hpq hS
    have hp : p ∈ S m f v := by rw [hS]; simp
    have hq : q ∈ S m f v := by rw [hS]; simp
    simp only [S, Finset.mem_filter, Finset.mem_range] at hp hq
    have hno : ∀ j, j < m → j ≠ p → j ≠ q → f j v = f (j + 1) v := fun j hj h1 h2 =>
      notin m f hj (by rw [hS]; simp [h1, h2])
    refine ⟨p, q, hpq, hq.1, hp.2, hq.2, fun k hk => ?_, fun k hk hkq => ?_,
      fun k hk hkm => ?_⟩
    · exact (stable f v (Nat.zero_le k) (fun j _ hj => hno j (by omega) (by omega)
        (by omega))).symm
    · exact (stable f v (show p + 1 ≤ k by omega) (fun j hj hj' => hno j (by omega)
        (by omega) (by omega))).symm
    · exact stable f v hkm (fun j hj hj' => hno j hj' (by omega) (by omega))
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1
  · exact key a b h1 hS
  · exact key b a h1 (by rw [hS, Finset.pair_comm])

include hp hs h0 hm in
/-- Claim 2 of arXiv:2611.17022: two once-recoloured `x_i, x_j` force a repeated `y`. -/
theorem claim2 (i j : Fin 5) (hij : i ≠ j) (hi : cnt m f (Sum.inl i) = 1)
    (hj : cnt m f (Sum.inl j) = 1) :
    3 ≤ cnt m f (yv i j) + cnt m f (yv j i) := by
  have p1 := cnt_pos m f h0 hm (yv i j)
  have p2 := cnt_pos m f h0 hm (yv j i)
  by_contra hcon
  have e1 : cnt m f (yv i j) = 1 := by omega
  have e2 : cnt m f (yv j i) = 1 := by omega
  obtain ⟨pi, hpim, hpi, hpi1, hpi2⟩ := once m f hi
  obtain ⟨pj, hpjm, hpj, hpj1, hpj2⟩ := once m f hj
  obtain ⟨q, hqm, hq, hq1, hq2⟩ := once m f e1
  obtain ⟨q', hqm', hq', hq1', hq2'⟩ := once m f e2
  simp only [h0, hm, α_x, β_x] at hpi1 hpi2 hpj1 hpj2
  simp only [h0, hm, α_y, β_y _ _ hij, β_y _ _ (Ne.symm hij)] at hq1 hq2 hq1' hq2'
  have hji : j.val ≠ i.val := fun h => hij (Fin.ext h).symm
  -- p_j ≤ q
  have a1 : pj ≤ q := by
    by_contra hh
    have := hp (q + 1) _ _ (adj_x_y2 i j hij)
    rw [hpj1 (q + 1) (by omega), hq2 (q + 1) (by omega) (by omega)] at this
    exact this rfl
  -- q ≤ p_i
  have a2 : q ≤ pi := by
    by_contra hh
    have := hp (pi + 1) _ _ (adj_x_y1 i j hij)
    rw [hpi2 (pi + 1) (by omega) (by omega), hq1 (pi + 1) (by omega)] at this
    exact this rfl
  have a3 : pi ≤ q' := by
    by_contra hh
    have := hp (q' + 1) _ _ (adj_x_y2 j i (Ne.symm hij))
    rw [hpi1 (q' + 1) (by omega), hq2' (q' + 1) (by omega) (by omega)] at this
    exact this rfl
  have a4 : q' ≤ pj := by
    by_contra hh
    have := hp (pj + 1) _ _ (adj_x_y1 j i (Ne.symm hij))
    rw [hpj2 (pj + 1) (by omega) (by omega), hq1' (pj + 1) (by omega)] at this
    exact this rfl
  have heq : pi = pj := by omega
  subst heq
  exact hij (Sum.inl_injective (uniq m f hs hpim hpi hpj))

include hp hs h0 hm in
theorem claim3 (i j : Fin 5) (hij : i ≠ j) :
    5 ≤ cnt m f (yv i j) + cnt m f (yv j i) + cnt m f (Sum.inl i) + cnt m f (Sum.inl j) := by
  have := cnt_pos m f h0 hm (yv i j)
  have := cnt_pos m f h0 hm (yv j i)
  have := cnt_pos m f h0 hm (Sum.inl i)
  have := cnt_pos m f h0 hm (Sum.inl j)
  by_cases h1 : cnt m f (Sum.inl i) = 1 <;> by_cases h2 : cnt m f (Sum.inl j) = 1
  · have := claim2 m f hp hs h0 hm i j hij h1 h2; omega
  all_goals omega

include hp hc hs h0 hm in
/-- Claim 1 of arXiv:2611.17022: a twice-recoloured `x_i` has a repeated neighbour. -/
theorem claim1 (i : Fin 5) (hi : cnt m f (Sum.inl i) = 2) :
    ∃ j, j ≠ i ∧ 3 ≤ cnt m f (yv i j) + cnt m f (yv j i) := by
  obtain ⟨p, q, hpq, hqm, hp', hq', h1, h2, h3⟩ := twice m f hi
  simp only [h0, hm, α_x, β_x] at h1 h3
  set c := f (p + 1) (Sum.inl i) with hcdef
  have hc10 : c < 10 := hc _ _
  have hci : c ≠ i.val := by
    intro h; apply hp'; rw [h1 p le_rfl]; exact h.symm
  have hci' : c ≠ 5 + i.val := by
    intro h; apply hq'; rw [h2 q hpq le_rfl, h3 (q + 1) (by omega) (by omega)]; exact h
  by_cases hc5 : c < 5
  · -- c = a_j: the vertex y_ij is repeated
    set j : Fin 5 := ⟨c, hc5⟩
    have hji : j ≠ i := fun h => hci (by rw [← h])
    refine ⟨j, hji, ?_⟩
    have p1 := cnt_pos m f h0 hm (yv i j)
    have p2 := cnt_pos m f h0 hm (yv j i)
    by_contra hcon
    have e1 : cnt m f (yv i j) = 1 := by omega
    obtain ⟨r, hrm, hr, hr1, hr2⟩ := once m f e1
    simp only [h0, hm, α_y, β_y _ _ (Ne.symm hji)] at hr1 hr2
    have b1 : p + 1 ≤ r := by
      by_contra hh
      have := hp (p + 1) _ _ (adj_x_y1 i j (Ne.symm hji))
      rw [hr2 (p + 1) (by omega) (by omega)] at this
      exact this rfl
    have b2 : q ≤ r := by
      by_contra hh
      have := hp (r + 1) _ _ (adj_x_y1 i j (Ne.symm hji))
      rw [h2 (r + 1) (by omega) (by omega), hr2 (r + 1) (by omega) (by omega)] at this
      exact this rfl
    have b3 : r ≤ q := by
      by_contra hh
      have := hp (q + 1) _ _ (adj_x_y1 i j (Ne.symm hji))
      rw [h3 (q + 1) (by omega) (by omega), hr1 (q + 1) (by omega)] at this
      exact this rfl
    have hrq : r = q := by omega
    subst hrq
    exact x_ne_y i j i (uniq m f hs hqm hq' hr)
  · -- c = b_j: the vertex y_ji is repeated
    set j : Fin 5 := ⟨c - 5, by omega⟩
    have hji : j ≠ i := fun h => hci' (by
      have : (j : ℕ) = i.val := by rw [h]
      simp only [j] at this
      omega)
    refine ⟨j, hji, ?_⟩
    have p1 := cnt_pos m f h0 hm (yv i j)
    have p2 := cnt_pos m f h0 hm (yv j i)
    by_contra hcon
    have e2 : cnt m f (yv j i) = 1 := by omega
    obtain ⟨r, hrm, hr, hr1, hr2⟩ := once m f e2
    simp only [h0, hm, α_y, β_y _ _ hji] at hr1 hr2
    have hjc : 5 + j.val = c := by simp only [j]; omega
    have b1 : r ≤ p := by
      by_contra hh
      have := hp (p + 1) _ _ (adj_x_y2 j i hji)
      rw [hr1 (p + 1) (by omega), hjc] at this
      exact this rfl
    have b2 : p ≤ r := by
      by_contra hh
      have := hp (r + 1) _ _ (adj_x_y2 j i hji)
      rw [h1 (r + 1) (by omega), hr2 (r + 1) (by omega) (by omega)] at this
      exact this rfl
    have hrp : r = p := by omega
    subst hrp
    exact x_ne_y j i i (uniq m f hs (by omega) hp' hr)

set_option maxHeartbeats 4000000 in
include hp hc hs h0 hm in
/-- The recolouring sequence from `α` to `β` has at least `31` steps. -/
theorem bound : 31 ≤ m := by
  have hsum := sum_cnt m f hs
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_five,
    Fin.sum_univ_four] at hsum
  have c := claim3 m f hp hs h0 hm
  have d := claim1 m f hp hc hs h0 hm
  have hy : ∀ i r, 1 ≤ cnt m f (Sum.inr (i, r)) ∧ 1 ≤ cnt m f (Sum.inl i) :=
    fun i r => ⟨cnt_pos m f h0 hm _, cnt_pos m f h0 hm _⟩
  simp [Fin.forall_fin_succ, Fin.exists_fin_succ, yv, code] at c d hy
  omega

end Core

/-- The `X`-endpoint of an edge of `G_5`. -/
def xend : V × V → Fin 5
  | (Sum.inl i, _) => i
  | (_, Sum.inl i) => i
  | _ => 0

theorem matching_le : matchingNumber G ≤ 5 := by
  unfold matchingNumber
  apply csSup_le'
  rintro k ⟨e, he, hd⟩
  have hinj : Function.Injective (fun t => xend (e t)) := by
    intro s t hst
    by_contra hne
    obtain ⟨d1, d2, d3, d4⟩ := hd s t hne
    have hs := he s
    have ht := he t
    simp only at hst
    revert hst d1 d2 d3 d4 hs ht
    generalize e s = P
    generalize e t = Q
    rcases P with ⟨a | a, b | b⟩ <;> rcases Q with ⟨c | c, d | d⟩ <;>
      simp [xend, G, adj]
    all_goals tauto
  simpa using Fintype.card_le_of_injective _ hinj

theorem deg8 : ∀ v : V, (Finset.univ.filter (fun u => adj v u)).card ≤ 8 := by decide

theorem dist_ge {a b : {c : V → ℕ // IsLColouring G L c}} (w : (recolGraph G L).Walk a b)
    (ha : a.1 = α) (hb : b.1 = β) : 31 ≤ w.length :=
  bound w.length (fun k => (w.getVert k).1) (fun k u v huv => (w.getVert k).2.2 u v huv)
    (fun k v => by simpa [L] using (w.getVert k).2.1 v) (fun k hk => w.adj_getVert_succ hk)
    (by show (w.getVert 0).1 = α; rw [w.getVert_zero]; exact ha)
    (by show (w.getVert w.length).1 = β; rw [w.getVert_length]; exact hb)

theorem main_proof : ¬ ListColouringReconfigurationConjecture := by
  intro h
  have h1 := h V G L (by
    intro v
    refine le_trans (Nat.add_le_add_right
      (Finset.card_le_card (t := Finset.univ.filter (fun u => adj v u)) ?_) 2) ?_
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    · have h2 := deg8 v
      simp only [L, Finset.card_range]
      omega)
  let a : {c : V → ℕ // IsLColouring G L c} := ⟨α, α_col⟩
  let b : {c : V → ℕ // IsLColouring G L c} := ⟨β, β_col⟩
  have hd : (31 : ℕ∞) ≤ (recolGraph G L).edist a b :=
    le_iInf fun w => by exact_mod_cast dist_ge w rfl rfl
  have h2 : (recolGraph G L).edist a b ≤ (recolGraph G L).ediam := SimpleGraph.edist_le_ediam
  have h3 : (31 : ℕ∞) ≤ ((Fintype.card V + matchingNumber G : ℕ) : ℕ∞) := hd.trans (h2.trans h1)
  have h4 : 31 ≤ Fintype.card V + matchingNumber G := by exact_mod_cast h3
  have h5 := matching_le
  have h6 : Fintype.card V = 25 := by simp
  omega

end OMA.P_arxiv_2204_07928

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_07928.main :=
  OMA.P_arxiv_2204_07928.main_proof
