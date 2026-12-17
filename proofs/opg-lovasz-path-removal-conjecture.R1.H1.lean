import OMAReductions.R_opg_lovasz_path_removal_conjecture_R1

-- Step opg-lovasz-path-removal-conjecture.R1.H1: hypothesis H1 of reduction opg-lovasz-path-removal-conjecture.R1
-- Credit: @zebramaster

namespace OMA.LovaszH1

open OMA.S_opg_lovasz_path_removal_conjecture
open scoped Classical

/-! ### Section 1: Walk-lists, induced-path lists, and bridge to `SimpleGraph.Walk` -/

section WalkList

variable {V : Type}

/-- A nonempty list of vertices where consecutive vertices are adjacent in `G`. -/
def IsWalkList (G : SimpleGraph V) (L : List V) : Prop :=
  L ≠ [] ∧ ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]

/-- A list of vertices forming an induced path from `x` to `y` in `G`. -/
def IsInducedList (G : SimpleGraph V) (x y : V) (L : List V) : Prop :=
  L.Nodup ∧ ∃ (hne : L ≠ []), L.head hne = x ∧ L.getLast hne = y ∧
    ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      G.Adj L[i] L[j] ↔ i + 1 = j ∨ j + 1 = i

lemma isWalkList_of_isInducedList {G : SimpleGraph V} {x y : V} {L : List V}
    (h : IsInducedList G x y L) : IsWalkList G L := by
  rcases h with ⟨_, hne, _, _, hadj⟩
  exact ⟨hne, fun i hi => (hadj i (i + 1) (by omega) hi).mpr (Or.inl rfl)⟩

lemma head_eq_getElem_zero {α : Type*} {L : List α} (hne : L ≠ []) :
    L.head hne = L[0]'(List.length_pos_of_ne_nil hne) := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a t => rfl

lemma getLast_eq_getElem_sub {α : Type*} {L : List α} (hne : L ≠ []) :
    L.getLast hne = L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) :=
  List.getLast_eq_getElem hne

lemma mem_of_isInducedList_start {G : SimpleGraph V} {x y : V} {L : List V}
    (h : IsInducedList G x y L) : x ∈ L := by
  rcases h with ⟨_, hne, hx, _, _⟩
  rw [← hx]
  exact List.head_mem hne

lemma mem_of_isInducedList_end {G : SimpleGraph V} {x y : V} {L : List V}
    (h : IsInducedList G x y L) : y ∈ L := by
  rcases h with ⟨_, hne, _, hy, _⟩
  rw [← hy]
  exact List.getLast_mem hne

lemma isWalkList_of_walk {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y),
      IsWalkList G p.support ∧
      p.support.head p.support_ne_nil = x ∧
      p.support.getLast p.support_ne_nil = y
  | x, _, .nil => ⟨⟨by simp, fun _ hi => by simp at hi⟩, rfl, rfl⟩
  | x, y, .cons hadj p' => by
    obtain ⟨⟨hne', hstep'⟩, hhead', hlast'⟩ := isWalkList_of_walk p'
    refine ⟨⟨by simp, fun i hi => ?_⟩, rfl, ?_⟩
    · cases i with
      | zero =>
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [← head_eq_getElem_zero hne', hhead']
        exact hadj
      | succ k =>
        simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
        simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hi
        exact hstep' k (by omega)
    · simp only [SimpleGraph.Walk.support_cons]
      rw [List.getLast_cons hne']
      exact hlast'

lemma mem_edges_of_consec {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y) (i : ℕ) (hi : i + 1 < p.support.length),
      s(p.support[i]'(by omega), p.support[i + 1]'hi) ∈ p.edges
  | _, _, .nil, _, hi => by simp at hi
  | x, y, .cons hadj p', i, hi => by
    cases i with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons,
        List.getElem_cons_zero, List.getElem_cons_succ, List.mem_cons]
      left
      have h0 : p'.support[0]'(List.length_pos_of_ne_nil p'.support_ne_nil) =
          p'.support.head p'.support_ne_nil := (head_eq_getElem_zero p'.support_ne_nil).symm
      rw [h0, (isWalkList_of_walk p').2.1]
    | succ k =>
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons,
        List.getElem_cons_succ, List.mem_cons]
      right
      simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hi
      exact mem_edges_of_consec p' k (by omega)

lemma walk_of_isWalkList {G : SimpleGraph V} :
    ∀ (L : List V) (hL : IsWalkList G L),
      ∃ p : G.Walk (L.head hL.1) (L.getLast hL.1), p.support = L
  | [], hL => absurd rfl hL.1
  | [a], _ => ⟨.nil, rfl⟩
  | a :: b :: rest, hL => by
    have hrest : IsWalkList G (b :: rest) := by
      refine ⟨by simp, fun i hi => ?_⟩
      have := hL.2 (i + 1) (by simpa using hi)
      simpa using this
    obtain ⟨p', hp'⟩ := walk_of_isWalkList (b :: rest) hrest
    have hab : G.Adj a b := by
      have := hL.2 0 (by simp)
      simpa using this
    have hlast_eq : (b :: rest).getLast hrest.1 = (a :: b :: rest).getLast hL.1 := by
      simp [List.getLast_cons]
    have hhead_eq : a = (a :: b :: rest).head hL.1 := rfl
    have hhead_b : (b :: rest).head hrest.1 = b := rfl
    let q' : G.Walk b ((a :: b :: rest).getLast hL.1) := p'.copy hhead_b hlast_eq
    have hq'_supp : q'.support = b :: rest :=
      (SimpleGraph.Walk.support_copy p' hhead_b hlast_eq).trans hp'
    let p : G.Walk a ((a :: b :: rest).getLast hL.1) := .cons hab q'
    refine ⟨p.copy hhead_eq rfl, ?_⟩
    exact (SimpleGraph.Walk.support_copy p hhead_eq rfl).trans
      ((SimpleGraph.Walk.support_cons hab q').trans (congrArg (a :: ·) hq'_supp))

lemma exists_isInducedPath_of_isInducedList {G : SimpleGraph V} {x y : V} {L : List V}
    (hL : IsInducedList G x y L) :
    ∃ p : G.Walk x y, IsInducedPath p ∧ p.support = L := by
  have hw := isWalkList_of_isInducedList hL
  obtain ⟨hnd, hne, hhead, hlast, hadj⟩ := hL
  obtain ⟨p₀, hp₀⟩ := walk_of_isWalkList L hw
  let p : G.Walk x y := p₀.copy hhead hlast
  have hsupp : p.support = L := by
    dsimp [p]
    rw [SimpleGraph.Walk.support_copy, hp₀]
  refine ⟨p, ⟨?_, ?_⟩, hsupp⟩
  · exact SimpleGraph.Walk.IsPath.mk' (by rw [hsupp]; exact hnd)
  · intro u hu v hv huv
    rw [hsupp] at hu hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hij := (hadj i j hi hj).mp huv
    rcases hij with rfl | rfl
    · have hm := mem_edges_of_consec p i (by rw [hsupp]; exact hj)
      simpa [hsupp] using hm
    · have hm := mem_edges_of_consec p j (by rw [hsupp]; exact hi)
      rw [Sym2.eq_swap]
      simpa [hsupp] using hm

lemma reachable_induce_of_isWalkList {G : SimpleGraph V} {S : Set V} {L : List V}
    (hL : IsWalkList G L) (hsub : ∀ v ∈ L, v ∈ S)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    (G.induce S).Reachable ⟨L[i], hsub _ (List.getElem_mem hi)⟩
      ⟨L[j], hsub _ (List.getElem_mem hj)⟩ := by
  have hstep_fwd : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a ≤ b →
      (G.induce S).Reachable ⟨L[a], hsub _ (List.getElem_mem ha)⟩
        ⟨L[b], hsub _ (List.getElem_mem hb)⟩ := by
    intro a b ha hb hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this
      exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      by_cases hak : a ≤ k
      · exact (ih (by omega) hak).trans (SimpleGraph.Adj.reachable (hL.2 k hb))
      · have : a = k + 1 := by omega
        subst this
        exact SimpleGraph.Reachable.refl _
  rcases le_total i j with hij | hji
  · exact hstep_fwd i j hi hj hij
  · exact (hstep_fwd j i hj hi hji).symm

lemma connected_induce_of_isWalkList {G : SimpleGraph V} {S : Set V} {L : List V}
    (hL : IsWalkList G L) (heq : ∀ v, v ∈ S ↔ v ∈ L) :
    (G.induce S).Connected := by
  have hsub : ∀ v ∈ L, v ∈ S := fun v hv => (heq v).mpr hv
  have hpos := List.length_pos_of_ne_nil hL.1
  have : Nonempty S := ⟨⟨L[0], hsub _ (List.getElem_mem hpos)⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  obtain ⟨i, hi, hui⟩ := List.getElem_of_mem ((heq u.1).mp u.2)
  obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem ((heq v.1).mp v.2)
  have hreach := reachable_induce_of_isWalkList hL hsub hi hj
  convert hreach using 1
  · exact Subtype.ext hui.symm
  · exact Subtype.ext hvj.symm

lemma exists_walkList_of_reachable_induce {G : SimpleGraph V} {S : Set V}
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hreach : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ L : List V, IsWalkList G L ∧
      ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v ∧ ∀ w ∈ L, w ∈ S := by
  obtain ⟨p⟩ := hreach
  let q := p.map (SimpleGraph.Embedding.induce S).toHom
  obtain ⟨hqw, hqh, hql⟩ := isWalkList_of_walk q
  refine ⟨q.support, hqw, q.support_ne_nil, hqh, hql, fun w hw => ?_⟩
  have hmap : q.support = p.support.map (fun z : S => z.1) := SimpleGraph.Walk.support_map _ p
  rw [hmap, List.mem_map] at hw
  rcases hw with ⟨z, _, rfl⟩
  exact z.2

/-- Splicing out a repeated vertex or chord in a walk-list produces a strictly shorter walk-list
with the same endpoints and subset of vertices. -/
lemma walkList_shortcut {G : SimpleGraph V} {L : List V} (hLw : IsWalkList G L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hlt : i < j)
    (hstep : G.Adj L[i] L[j]) :
    let L' := L.take (i + 1) ++ L.drop j
    IsWalkList G L' ∧ L'.length = L.length - (j - i - 1) ∧
    (∀ v ∈ L', v ∈ L) ∧
    (∀ hne' : L' ≠ [], L'.head hne' = L.head hLw.1 ∧ L'.getLast hne' = L.getLast hLw.1) := by
  intro L'
  have hne' : L' ≠ [] := by
    intro h0
    simp only [L', List.append_eq_nil_iff, List.take_eq_nil_iff, hLw.1, or_false] at h0
    omega
  have hlen1 : (L.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
  have hlen2 : (L.drop j).length = L.length - j := List.length_drop
  have hlen' : L'.length = L.length - (j - i - 1) := by
    simp only [L', List.length_append, hlen1, hlen2]; omega
  refine ⟨⟨hne', fun k hk => ?_⟩, hlen', ?_, fun hne'' => ⟨?_, ?_⟩⟩
  · by_cases hk1 : k + 1 < i + 1
    · simp only [L', List.getElem_append_left (by omega : k < (L.take (i + 1)).length),
        List.getElem_append_left (by omega : k + 1 < (L.take (i + 1)).length),
        List.getElem_take]
      exact hLw.2 k (by omega)
    · by_cases hk2 : k = i
      · subst k
        rw [List.getElem_append_left (by omega : i < (L.take (i + 1)).length)]
        rw [List.getElem_append_right (by omega : (L.take (i + 1)).length ≤ i + 1)]
        simp only [List.getElem_take, List.getElem_drop, hlen1, Nat.sub_self, Nat.add_zero]
        exact hstep
      · rw [List.getElem_append_right (by omega : (L.take (i + 1)).length ≤ k)]
        rw [List.getElem_append_right (by omega : (L.take (i + 1)).length ≤ k + 1)]
        simp only [List.getElem_drop, hlen1]
        have hadj := hLw.2 (j + (k - (i + 1))) (by omega)
        convert hadj using 2; omega
  · intro v hv
    simp only [L', List.mem_append] at hv
    rcases hv with hv | hv
    · exact List.mem_of_mem_take hv
    · exact List.mem_of_mem_drop hv
  · rw [head_eq_getElem_zero hne'', head_eq_getElem_zero hLw.1]
    rw [List.getElem_append_left (by omega : 0 < (L.take (i + 1)).length)]
    simp
  · rw [getLast_eq_getElem_sub hne'', getLast_eq_getElem_sub hLw.1]
    rw [List.getElem_append_right (by omega : (L.take (i + 1)).length ≤ L'.length - 1)]
    simp only [List.getElem_drop, hlen1]
    congr 1; omega

/-- Removing a loop `L[i] = L[j]` (`i < j`) from a walk-list produces a strictly shorter walk-list
with the same endpoints and subset of vertices. -/
lemma walkList_deloop {G : SimpleGraph V} {L : List V} (hLw : IsWalkList G L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hlt : i < j)
    (heq : L[i] = L[j]) :
    let L' := L.take (i + 1) ++ L.drop (j + 1)
    IsWalkList G L' ∧ L'.length = L.length - (j - i) ∧
    (∀ v ∈ L', v ∈ L) ∧
    (∀ hne' : L' ≠ [], L'.head hne' = L.head hLw.1 ∧ L'.getLast hne' = L.getLast hLw.1) := by
  intro L'
  have hne' : L' ≠ [] := by
    intro h0
    simp only [L', List.append_eq_nil_iff, List.take_eq_nil_iff, hLw.1, or_false] at h0
    omega
  have hlen1 : (L.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
  have hlen2 : (L.drop (j + 1)).length = L.length - (j + 1) := List.length_drop
  have hlen' : L'.length = L.length - (j - i) := by
    simp only [L', List.length_append, hlen1, hlen2]; omega
  refine ⟨⟨hne', fun k hk => ?_⟩, hlen', ?_, fun hne'' => ⟨?_, ?_⟩⟩
  · by_cases hk1 : k + 1 < i + 1
    · simp only [L', List.getElem_append_left (by omega : k < (L.take (i + 1)).length),
        List.getElem_append_left (by omega : k + 1 < (L.take (i + 1)).length),
        List.getElem_take]
      exact hLw.2 k (by omega)
    · by_cases hk2 : k = i
      · subst k
        rw [List.getElem_append_left (by omega : i < (L.take (i + 1)).length)]
        rw [List.getElem_append_right (by omega : (L.take (i + 1)).length ≤ i + 1)]
        simp only [List.getElem_take, List.getElem_drop, hlen1, Nat.sub_self, Nat.add_zero]
        rw [heq]
        exact hLw.2 j (by omega)
      · rw [List.getElem_append_right (by omega : (L.take (i + 1)).length ≤ k)]
        rw [List.getElem_append_right (by omega : (L.take (i + 1)).length ≤ k + 1)]
        simp only [List.getElem_drop, hlen1]
        have hadj := hLw.2 (j + 1 + (k - (i + 1))) (by omega)
        convert hadj using 2; omega
  · intro v hv
    simp only [L', List.mem_append] at hv
    rcases hv with hv | hv
    · exact List.mem_of_mem_take hv
    · exact List.mem_of_mem_drop hv
  · rw [head_eq_getElem_zero hne'', head_eq_getElem_zero hLw.1]
    rw [List.getElem_append_left (by omega : 0 < (L.take (i + 1)).length)]
    simp
  · rw [getLast_eq_getElem_sub hne'', getLast_eq_getElem_sub hLw.1]
    by_cases hdrop : j + 1 < L.length
    · rw [List.getElem_append_right (by omega : (L.take (i + 1)).length ≤ L'.length - 1)]
      simp only [List.getElem_drop, hlen1]
      congr 1; omega
    · have hjlast : j = L.length - 1 := by omega
      have hlen_eq : L'.length = i + 1 := by omega
      rw [List.getElem_append_left (by omega : L'.length - 1 < (L.take (i + 1)).length)]
      simp only [List.getElem_take]
      have : L[L'.length - 1]'(by omega) = L[i] := by congr 1; omega
      rw [this, heq]
      congr 1

/-- A shortest walk-list in `S` from `U` to `W` is an induced list, minimal in length,
with only its first vertex in `U` and only its last vertex in `W`. -/
lemma exists_shortest_walkList_between {G : SimpleGraph V} {S U W : Set V}
    (hex : ∃ L : List V, IsWalkList G L ∧ (∀ v ∈ L, v ∈ S) ∧
      ∃ hne : L ≠ [], L.head hne ∈ U ∧ L.getLast hne ∈ W) :
    ∃ L : List V, ∃ hne : L ≠ [],
      IsInducedList G (L.head hne) (L.getLast hne) L ∧
      (∀ v ∈ L, v ∈ S) ∧
      L.head hne ∈ U ∧ L.getLast hne ∈ W ∧
      (∀ (i : ℕ) (hi : i < L.length), L[i] ∈ U → i = 0) ∧
      (∀ (i : ℕ) (hi : i < L.length), L[i] ∈ W → i = L.length - 1) ∧
      (∀ L' : List V, IsWalkList G L' → (∀ v ∈ L', v ∈ S) →
        ∀ hne' : L' ≠ [], L'.head hne' ∈ U → L'.getLast hne' ∈ W → L.length ≤ L'.length) := by
  have hexn : ∃ n : ℕ, ∃ L : List V, L.length = n ∧ IsWalkList G L ∧ (∀ v ∈ L, v ∈ S) ∧
      ∃ hne : L ≠ [], L.head hne ∈ U ∧ L.getLast hne ∈ W := by
    rcases hex with ⟨L, hLw, hLS, hne, hLU, hLW⟩
    exact ⟨L.length, L, rfl, hLw, hLS, hne, hLU, hLW⟩
  obtain ⟨L, hLlen, hLw, hLS, hne, hLU, hLW⟩ := Nat.find_spec hexn
  have hmin : ∀ L' : List V, IsWalkList G L' → (∀ v ∈ L', v ∈ S) →
      ∀ hne' : L' ≠ [], L'.head hne' ∈ U → L'.getLast hne' ∈ W → L.length ≤ L'.length := by
    intro L' hLw' hLS' hne' hU' hW'
    rw [hLlen]
    exact Nat.find_min' hexn ⟨L', rfl, hLw', hLS', hne', hU', hW'⟩
  have hno_U : ∀ (i : ℕ) (hi : i < L.length), L[i] ∈ U → i = 0 := by
    intro i hi hiU
    by_contra hi0
    let L' := L.drop i
    have hne' : L' ≠ [] := by simp only [L', ne_eq, List.drop_eq_nil_iff]; omega
    have hlen' : L'.length = L.length - i := List.length_drop
    have hLw' : IsWalkList G L' := by
      refine ⟨hne', fun k hk => ?_⟩
      simp only [L', List.getElem_drop]
      have hidx : i + (k + 1) = i + k + 1 := by omega
      have hstep := hLw.2 (i + k) (by omega)
      simpa [hidx] using hstep
    have hU' : L'.head hne' ∈ U := by rw [head_eq_getElem_zero hne']; simpa [L'] using hiU
    have hW' : L'.getLast hne' ∈ W := by
      rw [getLast_eq_getElem_sub hne']
      rw [getLast_eq_getElem_sub hne] at hLW
      simp only [L', List.getElem_drop]
      have hEq : L[i + (L'.length - 1)]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
      rw [hEq]; exact hLW
    have hle := hmin L' hLw' (fun v hv => hLS v (List.mem_of_mem_drop hv)) hne' hU' hW'
    omega
  have hno_W : ∀ (i : ℕ) (hi : i < L.length), L[i] ∈ W → i = L.length - 1 := by
    intro i hi hiW
    by_contra hilast
    let L' := L.take (i + 1)
    have hne' : L' ≠ [] := by simp only [L', ne_eq, List.take_eq_nil_iff, hne, or_false]; omega
    have hlen' : L'.length = i + 1 := List.length_take_of_le (by omega)
    have hLw' : IsWalkList G L' := ⟨hne', fun k hk => by
      simp only [L', List.getElem_take]; exact hLw.2 k (by omega)⟩
    have hU' : L'.head hne' ∈ U := by
      rw [head_eq_getElem_zero hne']; rw [head_eq_getElem_zero hne] at hLU; simpa [L'] using hLU
    have hW' : L'.getLast hne' ∈ W := by
      rw [getLast_eq_getElem_sub hne']
      have : L'[L'.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne') Nat.one_pos) = L[i] := by
        simp only [L', List.getElem_take, hlen', Nat.add_sub_cancel]
      rwa [this]
    have hle := hmin L' hLw' (fun v hv => hLS v (List.mem_of_mem_take hv)) hne' hU' hW'
    omega
  have hnd : L.Nodup := by
    have hlt_imp : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a < b → L[a] = L[b] → False := by
      intro a b ha hb hlt heq
      obtain ⟨hLw', hlen', hsub', hends'⟩ := walkList_deloop hLw ha hb hlt heq
      obtain ⟨hh', hl'⟩ := hends' hLw'.1
      have hle := hmin _ hLw' (fun v hv => hLS v (hsub' v hv)) hLw'.1 (by rwa [hh']) (by rwa [hl'])
      omega
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    ext; dsimp at heq ⊢
    by_contra hne_ij
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · exact hlt_imp i j hi hj hlt heq
    · exact hlt_imp j i hj hi hgt heq.symm
  have hadj : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      G.Adj L[i] L[j] ↔ i + 1 = j ∨ j + 1 = i := by
    intro i j hi hj
    constructor
    · intro huv
      by_contra hnot
      have hne_ij : i ≠ j := fun h => by subst h; exact G.loopless.irrefl _ huv
      wlog hlt : i < j generalizing i j hi hj
      · exact this j i hj hi huv.symm (by omega) (Ne.symm hne_ij) (by omega)
      have hgap : i + 2 ≤ j := by omega
      obtain ⟨hLw', hlen', hsub', hends'⟩ := walkList_shortcut hLw hi hj hlt huv
      obtain ⟨hh', hl'⟩ := hends' hLw'.1
      have hle := hmin _ hLw' (fun v hv => hLS v (hsub' v hv)) hLw'.1 (by rwa [hh']) (by rwa [hl'])
      omega
    · rintro (rfl | rfl)
      · exact hLw.2 i hj
      · exact (hLw.2 j hi).symm
  exact ⟨L, hne, ⟨hnd, hne, rfl, rfl, hadj⟩, hLS, hLU, hLW, hno_U, hno_W, hmin⟩

end WalkList

/-! ### Section 2: Connectivity, separators, and minimum degree -/

section Connectivity

variable {V : Type} [Fintype V]

lemma isKConnected_mono' {U : Type} {H : SimpleGraph U} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : IsKConnected H k₂) : IsKConnected H k₁ :=
  ⟨lt_of_le_of_lt hle h.1, fun S hS => h.2 S (lt_of_lt_of_le hS hle)⟩

lemma isKConnected_one_iff' {U : Type} (H : SimpleGraph U) :
    IsKConnected H 1 ↔ 1 < Nat.card U ∧ H.Connected := by
  let isoUniv : SimpleGraph.Iso (H.induce (∅ : Set U)ᶜ) H := {
    toEquiv := {
      toFun := fun u => u.1
      invFun := fun v => ⟨v, by simp⟩
      left_inv := fun u => Subtype.ext rfl
      right_inv := fun _ => rfl
    }
    map_rel_iff' := by intro _ _; rfl
  }
  constructor
  · rintro ⟨hcard, hdel⟩
    refine ⟨hcard, ?_⟩
    have hconn := hdel ∅ (by simp)
    rw [Finset.coe_empty] at hconn
    exact isoUniv.connected_iff.mp hconn
  · rintro ⟨hcard, hconn⟩
    refine ⟨hcard, fun S hS => ?_⟩
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    rw [Finset.coe_empty]
    exact isoUniv.connected_iff.mpr hconn

lemma isKConnected_imp_iso' {U₁ U₂ : Type} {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    (e : SimpleGraph.Iso H₁ H₂) {k : ℕ} (h : IsKConnected H₁ k) : IsKConnected H₂ k := by
  refine ⟨by rw [← Nat.card_congr e.toEquiv]; exact h.1, fun S₂ hS₂ => ?_⟩
  let S₁ : Finset U₁ := S₂.map e.symm.toEquiv.toEmbedding
  have hS₁ : S₁.card < k := by simpa only [S₁, Finset.card_map] using hS₂
  have hmem_iff : ∀ u : U₁, u ∈ (↑S₁ : Set U₁)ᶜ ↔ e u ∈ (↑S₂ : Set U₂)ᶜ := by
    intro u
    simp only [S₁, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hnot hw; exact hnot ⟨e u, hw, e.symm_apply_apply u⟩
    · rintro hnot ⟨w, hw, hwu⟩
      apply hnot
      have hew : e u = w := by rw [← hwu]; exact e.apply_symm_apply w
      rwa [hew]
  let isoSub : SimpleGraph.Iso (H₁.induce (↑S₁ : Set U₁)ᶜ) (H₂.induce (↑S₂ : Set U₂)ᶜ) := {
    toEquiv := {
      toFun := fun u => ⟨e u.1, (hmem_iff u.1).mp u.2⟩
      invFun := fun w => ⟨e.symm w.1, by rw [hmem_iff, e.apply_symm_apply]; exact w.2⟩
      left_inv := fun u => Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun w => Subtype.ext (e.apply_symm_apply w.1)
    }
    map_rel_iff' := by intro u v; exact e.map_adj_iff
  }
  exact isoSub.connected_iff.mp (h.2 S₁ hS₁)

omit [Fintype V] in
/-- Universal separator lower bound: if `S` separates a nonempty set `X` from a vertex `y₀ ∉ X ∪ S`
in a `k`-connected graph `G`, then `k ≤ S.card`. -/
lemma separator_card_ge_of_isKConnected {G : SimpleGraph V} {k : ℕ}
    (hG : IsKConnected G k) {X S : Finset V} {x₀ y₀ : V}
    (hx₀ : x₀ ∈ X) (hx₀S : x₀ ∉ S) (hy₀X : y₀ ∉ X) (hy₀S : y₀ ∉ S)
    (hsep : ∀ u ∈ X, ∀ v : V, G.Adj u v → v ∈ X ∪ S) :
    k ≤ S.card := by
  by_contra hlt
  push Not at hlt
  have hconn := hG.2 S hlt
  have hx' : x₀ ∈ (↑S : Set V)ᶜ := by simpa using hx₀S
  have hy' : y₀ ∈ (↑S : Set V)ᶜ := by simpa using hy₀S
  obtain ⟨L, hLw, hne, hhead, hlast, hLS⟩ :=
    exists_walkList_of_reachable_induce hx' hy' (hconn.preconnected ⟨x₀, hx'⟩ ⟨y₀, hy'⟩)
  have hstay : ∀ (i : ℕ) (hi : i < L.length), L[i] ∈ X := by
    intro i hi
    induction i with
    | zero =>
      rw [← head_eq_getElem_zero hne, hhead]
      exact hx₀
    | succ m ih =>
      have hmX := ih (by omega)
      have hadj := hLw.2 m hi
      have hmem := hsep L[m] hmX L[m + 1] hadj
      rw [Finset.mem_union] at hmem
      rcases hmem with hX | hS
      · exact hX
      · exfalso
        exact (hLS L[m + 1] (List.getElem_mem hi)) hS
  have hlen := List.length_pos_of_ne_nil hne
  have hlastX : L.getLast hne ∈ X := by
    rw [getLast_eq_getElem_sub hne]
    exact hstay (L.length - 1) (Nat.sub_lt hlen Nat.one_pos)
  rw [hlast] at hlastX
  exact hy₀X hlastX

lemma min_deg_of_isKConnected {G : SimpleGraph V} {k : ℕ}
    (hG : IsKConnected G k) (v : V) :
    k ≤ (Finset.univ.filter (G.Adj v)).card := by
  set S : Finset V := Finset.univ.filter (G.Adj v)
  by_contra hlt
  push Not at hlt
  have hcardV : k < Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using hG.1
  have hlt_univ : (insert v S).card < (Finset.univ : Finset V).card := by
    have hle : (insert v S).card ≤ S.card + 1 := Finset.card_insert_le v S
    rw [Finset.card_univ]
    omega
  have hnsub : ¬ (Finset.univ : Finset V) ⊆ insert v S := fun hs => by
    have := Finset.card_le_card hs; omega
  obtain ⟨y₀, -, hy₀⟩ := Finset.not_subset.mp hnsub
  rw [Finset.mem_insert] at hy₀
  have hge := separator_card_ge_of_isKConnected hG (X := {v}) (S := S) (x₀ := v) (y₀ := y₀)
    (by simp) (by simp [S])
    (by simp; exact fun h => hy₀ (Or.inl h))
    (fun h => hy₀ (Or.inr h))
    (fun u hu w huw => by
      simp only [Finset.mem_singleton] at hu
      subst hu
      exact Finset.mem_union_right _ (by simp [S, huw]))
  omega

/-! ### Section 3: Shortest `x`-`y` path and initial `k`-connected `B` -/

omit [Fintype V] in
lemma min_length_neighbors_le_three {G : SimpleGraph V} {x y : V} {L : List V}
    (hInd : IsInducedList G x y L)
    (hmin : ∀ L' : List V, IsWalkList G L' → ∀ hne' : L' ≠ [],
      L'.head hne' = x → L'.getLast hne' = y → L.length ≤ L'.length)
    {z : V} :
    (L.toFinset.filter (G.Adj z)).card ≤ 3 := by
  have hLw := isWalkList_of_isInducedList hInd
  rcases hInd with ⟨hnd, hne, hhead, hlast, _⟩
  set N : Finset V := L.toFinset.filter (G.Adj z)
  by_contra hgt
  push Not at hgt
  set I : Finset ℕ := (Finset.range L.length).filter (fun i => ∃ hi : i < L.length, G.Adj z L[i])
  have hcard_eq : I.card = N.card := by
    refine Finset.card_bij (fun i hi => L[i]'(by
        simp only [I, Finset.mem_filter, Finset.mem_range] at hi; exact hi.1))
      (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_) (fun v hv => ?_)
    · simp only [I, Finset.mem_filter, Finset.mem_range] at hi
      rcases hi with ⟨hi_lt, _, hadj⟩
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hi_lt), hadj⟩
    · exact (List.Nodup.getElem_inj_iff hnd).mp heq
    · simp only [N, Finset.mem_filter, List.mem_toFinset] at hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv.1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hv.2⟩, rfl⟩
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  set a := I.min' hI_ne
  set b := I.max' hI_ne
  obtain ⟨ha_lt, haz⟩ := (Finset.mem_filter.mp (Finset.min'_mem I hI_ne)).2
  obtain ⟨hb_lt, hbz⟩ := (Finset.mem_filter.mp (Finset.max'_mem I hI_ne)).2
  have hIsub : I ⊆ Finset.Icc a b := fun i hi =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le I i hi, Finset.le_max' I i hi⟩
  have hcard_Icc : I.card ≤ b + 1 - a := by
    have := Finset.card_le_card hIsub
    simpa [Nat.card_Icc] using this
  have hab_le : a ≤ b := Finset.min'_le I b (Finset.max'_mem I hI_ne)
  have hgap : a + 3 ≤ b := by omega
  let L' := L.take (a + 1) ++ [z] ++ L.drop b
  have hne' : L' ≠ [] := by simp [L']
  have hlen1 : (L.take (a + 1)).length = a + 1 := List.length_take_of_le (by omega)
  have hlen12 : (L.take (a + 1) ++ [z]).length = a + 2 := by simp [hlen1]
  have hlen' : L'.length = a + 2 + (L.length - b) := by
    simp [L', List.length_append, List.length_drop, hlen1]; omega
  have hLw' : IsWalkList G L' := by
    refine ⟨hne', fun k hk => ?_⟩
    by_cases hk1 : k + 1 < a + 1
    · rw [List.getElem_append_left (by omega : k < (L.take (a + 1) ++ [z]).length),
        List.getElem_append_left (by omega : k + 1 < (L.take (a + 1) ++ [z]).length),
        List.getElem_append_left (by omega : k < (L.take (a + 1)).length),
        List.getElem_append_left (by omega : k + 1 < (L.take (a + 1)).length)]
      simp only [List.getElem_take]
      exact hLw.2 k (by omega)
    · by_cases hk2 : k = a
      · subst k
        rw [List.getElem_append_left (by omega : a < (L.take (a + 1) ++ [z]).length),
          List.getElem_append_left (by omega : a + 1 < (L.take (a + 1) ++ [z]).length),
          List.getElem_append_left (by omega : a < (L.take (a + 1)).length),
          List.getElem_append_right (by omega : (L.take (a + 1)).length ≤ a + 1)]
        simp only [List.getElem_take, List.getElem_singleton, hlen1, Nat.sub_self]
        exact haz.symm
      · by_cases hk3 : k = a + 1
        · subst k
          rw [List.getElem_append_left (by omega : a + 1 < (L.take (a + 1) ++ [z]).length),
            List.getElem_append_right (by omega : (L.take (a + 1) ++ [z]).length ≤ a + 1 + 1),
            List.getElem_append_right (by omega : (L.take (a + 1)).length ≤ a + 1)]
          simp only [List.getElem_singleton, List.getElem_drop, hlen1, hlen12, Nat.sub_self, Nat.add_zero]
          exact hbz
        · rw [List.getElem_append_right (by omega : (L.take (a + 1) ++ [z]).length ≤ k),
            List.getElem_append_right (by omega : (L.take (a + 1) ++ [z]).length ≤ k + 1)]
          simp only [List.getElem_drop, hlen12]
          have hstep := hLw.2 (b + (k - (a + 2))) (by omega)
          convert hstep using 2; omega
  have hhead' : L'.head hne' = x := by
    rw [head_eq_getElem_zero hne']
    rw [List.getElem_append_left (by omega : 0 < (L.take (a + 1) ++ [z]).length),
      List.getElem_append_left (by omega : 0 < (L.take (a + 1)).length)]
    rw [head_eq_getElem_zero hne] at hhead
    simpa using hhead
  have hlast' : L'.getLast hne' = y := by
    rw [getLast_eq_getElem_sub hne']
    rw [List.getElem_append_right (by omega : (L.take (a + 1) ++ [z]).length ≤ L'.length - 1)]
    simp only [List.getElem_drop, hlen12]
    rw [← hlast, getLast_eq_getElem_sub hne]
    congr 1; omega
  have hle := hmin L' hLw' hne' hhead' hlast'
  omega

omit [Fintype V] in
lemma exists_shortest_xy_list {G : SimpleGraph V} (hconn : G.Connected) (x y : V) :
    ∃ L : List V, IsInducedList G x y L ∧
      ∀ z : V, (L.toFinset.filter (G.Adj z)).card ≤ 3 := by
  obtain ⟨p⟩ := hconn.preconnected x y
  obtain ⟨hw, hh, hl⟩ := isWalkList_of_walk p
  obtain ⟨L, hne, hInd, -, hx, hy, -, -, hmin⟩ :=
    exists_shortest_walkList_between (G := G) (S := Set.univ) (U := {x}) (W := {y})
      ⟨p.support, hw, fun _ _ => trivial, p.support_ne_nil, by simp [hh], by simp [hl]⟩
  have hx' : L.head hne = x := by simpa using hx
  have hy' : L.getLast hne = y := by simpa using hy
  have hInd' : IsInducedList G x y L := by
    rcases hInd with ⟨hnd, hne', hh', hl', hadj⟩
    exact ⟨hnd, hne', hh'.trans hx', hl'.trans hy', hadj⟩
  refine ⟨L, hInd', fun z => min_length_neighbors_le_three hInd' (fun L' hLw' hne' hh' hl' =>
    hmin L' hLw' (fun _ _ => trivial) hne' (by simp [hh']) (by simp [hl']))⟩

omit [Fintype V] in
/-- A cycle of length `≥ 3` (given as a `Nodup` list with wrap-around edge) is `2`-connected. -/
lemma isKConnected_two_of_cycle {G : SimpleGraph V} {C : List V}
    (hCnd : C.Nodup) (hClen : 3 ≤ C.length)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < C.length), G.Adj C[i] C[i + 1])
    (hwrap : G.Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega))) :
    IsKConnected (G.induce (C.toFinset : Set V)) 2 := by
  set B : Finset V := C.toFinset
  have hBcard : B.card = C.length := List.toFinset_card_of_nodup hCnd
  refine ⟨by rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; omega, fun S hS => ?_⟩
  let T : Set (B : Set V) := (↑S : Set (B : Set V))ᶜ
  let SV : Finset V := S.image Subtype.val
  have hSV_card : SV.card < 2 := (Finset.card_image_le).trans_lt hS
  have hmemT : ∀ u : (B : Set V), u ∈ T ↔ u.1 ∉ SV := by
    intro u
    simp only [T, SV, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro h ⟨x, hxS, hxu⟩; exact h (by rwa [Subtype.ext hxu] at hxS)
    · intro h hu; exact h ⟨u, hu, rfl⟩
  -- Helper: any walk-list in V covering exactly {v ∈ B | v ∉ SV} makes (G.induce B).induce T connected
  have hconn_of_list : ∀ R : List V, IsWalkList G R →
      (∀ v, (v ∈ B ∧ v ∉ SV) ↔ v ∈ R) →
      ((G.induce (B : Set V)).induce T).Connected := by
    intro R hRw hReq
    have hRpos := List.length_pos_of_ne_nil hRw.1
    have hRmem : ∀ (i : ℕ) (hi : i < R.length), R[i] ∈ B ∧ R[i] ∉ SV := fun i hi =>
      (hReq R[i]).mpr (List.getElem_mem hi)
    have : Nonempty T :=
      ⟨⟨⟨R[0], (hRmem 0 hRpos).1⟩, (hmemT _).mpr (hRmem 0 hRpos).2⟩⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    have huR : u.1.1 ∈ R := (hReq u.1.1).mp ⟨u.1.2, (hmemT u.1).mp u.2⟩
    have hvR : v.1.1 ∈ R := (hReq v.1.1).mp ⟨v.1.2, (hmemT v.1).mp v.2⟩
    obtain ⟨i, hi, hui⟩ := List.getElem_of_mem huR
    obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hvR
    have hfwd : ∀ (a b : ℕ) (ha : a < R.length) (hb : b < R.length), a ≤ b →
        ((G.induce (B : Set V)).induce T).Reachable
          ⟨⟨R[a], (hRmem a ha).1⟩, (hmemT _).mpr (hRmem a ha).2⟩
          ⟨⟨R[b], (hRmem b hb).1⟩, (hmemT _).mpr (hRmem b hb).2⟩ := by
      intro a b ha hb hab
      induction b with
      | zero =>
        have : a = 0 := by omega
        subst this; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        by_cases hak : a ≤ k
        · exact (ih (by omega) hak).trans (SimpleGraph.Adj.reachable (hRw.2 k hb))
        · have : a = k + 1 := by omega
          subst this; exact SimpleGraph.Reachable.refl _
    have hreach : ((G.induce (B : Set V)).induce T).Reachable
        ⟨⟨R[i], (hRmem i hi).1⟩, (hmemT _).mpr (hRmem i hi).2⟩
        ⟨⟨R[j], (hRmem j hj).1⟩, (hmemT _).mpr (hRmem j hj).2⟩ := by
      rcases le_total i j with hij | hji
      · exact hfwd i j hi hj hij
      · exact (hfwd j i hj hi hji).symm
    convert hreach using 1
    · exact Subtype.ext (Subtype.ext hui.symm)
    · exact Subtype.ext (Subtype.ext hvj.symm)
  by_cases hSV0 : SV = ∅
  · refine hconn_of_list C ⟨by intro h; simp [h] at hClen, hstep⟩ fun v => ?_
    simp [B, hSV0]
  · obtain ⟨z, hzSV⟩ := Finset.nonempty_iff_ne_empty.mpr hSV0
    have hSV_eq : SV = {z} := by
      have hsub : ({z} : Finset V) ⊆ SV := Finset.singleton_subset_iff.mpr hzSV
      exact (Finset.eq_of_subset_of_card_le hsub (by simp; omega)).symm
    have hzB : z ∈ C := by
      rcases Finset.mem_image.mp hzSV with ⟨x, _, rfl⟩
      exact List.mem_toFinset.mp x.2
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hzB
    let R := C.drop (j + 1) ++ C.take j
    have hlen1 : (C.drop (j + 1)).length = C.length - (j + 1) := List.length_drop
    have hlen2 : (C.take j).length = j := List.length_take_of_le (by omega)
    have hRlen : R.length = C.length - 1 := by
      simp only [R, List.length_append, hlen1, hlen2]; omega
    have hRw : IsWalkList G R := by
      refine ⟨by intro h0; rw [h0] at hRlen; simp at hRlen; omega, fun k hk => ?_⟩
      by_cases hk1 : k + 1 < C.length - (j + 1)
      · rw [List.getElem_append_left (by omega : k < (C.drop (j + 1)).length),
          List.getElem_append_left (by omega : k + 1 < (C.drop (j + 1)).length)]
        simp only [List.getElem_drop]
        have hidx : j + 1 + (k + 1) = j + 1 + k + 1 := by omega
        have := hstep (j + 1 + k) (by omega)
        simpa [hidx] using this
      · by_cases hk2 : k + 1 = C.length - (j + 1)
        · rw [List.getElem_append_left (by omega : k < (C.drop (j + 1)).length),
            List.getElem_append_right (by omega : (C.drop (j + 1)).length ≤ k + 1)]
          simp only [List.getElem_drop, List.getElem_take, hlen1]
          have h1 : j + 1 + k = C.length - 1 := by omega
          have h2 : k + 1 - (C.length - (j + 1)) = 0 := by omega
          simpa [h1, h2] using hwrap
        · rw [List.getElem_append_right (by omega : (C.drop (j + 1)).length ≤ k),
            List.getElem_append_right (by omega : (C.drop (j + 1)).length ≤ k + 1)]
          simp only [List.getElem_take, hlen1]
          have hidx : k + 1 - (C.length - (j + 1)) = (k - (C.length - (j + 1))) + 1 := by omega
          have := hstep (k - (C.length - (j + 1))) (by omega)
          simpa [hidx] using this
    refine hconn_of_list R hRw fun v => ?_
    rw [hSV_eq, Finset.mem_singleton]
    simp only [B, R, List.mem_toFinset, List.mem_append]
    constructor
    · rintro ⟨hvC, hvne⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvC
      have hij : i ≠ j := fun h => hvne (by subst h; rfl)
      by_cases hlt : i < j
      · right
        rw [List.mem_iff_getElem]
        exact ⟨i, by omega, by simp⟩
      · left
        rw [List.mem_iff_getElem]
        exact ⟨i - (j + 1), by omega, by simp; congr 1; omega⟩
    · rintro (hv | hv)
      · refine ⟨List.mem_of_mem_drop hv, fun heq => ?_⟩
        obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv
        simp only [List.getElem_drop] at hvk
        rw [heq] at hvk
        have := (List.Nodup.getElem_inj_iff hCnd).mp hvk
        omega
      · refine ⟨List.mem_of_mem_take hv, fun heq => ?_⟩
        obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv
        simp only [List.getElem_take] at hvk
        rw [heq] at hvk
        have := (List.Nodup.getElem_inj_iff hCnd).mp hvk
        simp only [List.length_take] at hk
        omega

/-- Initial `k`-connected `B` disjoint from a shortest `x`-`y` induced path `L`
for `k = 1` (`IsKConnected G 4`) and `k = 2` (`IsKConnected G 5`). -/
lemma exists_initial_B {G : SimpleGraph V} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hG : IsKConnected G (k + 3)) {x y : V} (_hxy : x ≠ y) :
    ∃ (L : List V) (B : Finset V),
      IsInducedList G x y L ∧ Disjoint B L.toFinset ∧ IsKConnected (G.induce (B : Set V)) k := by
  have hG1 : IsKConnected G 1 := isKConnected_mono' (by omega) hG
  have hconn : G.Connected := ((isKConnected_one_iff' G).mp hG1).2
  obtain ⟨L, hInd, hle3⟩ := exists_shortest_xy_list hconn x y
  set R : Finset V := Finset.univ \ L.toFinset
  have hR_ne : R.Nonempty := by
    have hdegx := min_deg_of_isKConnected hG x
    have hNx_on_L : (L.toFinset.filter (G.Adj x)).card ≤ 1 := by
      rcases hInd with ⟨_, hne, hhead, _, hadj⟩
      by_cases h1 : 1 < L.length
      · have hsub : L.toFinset.filter (G.Adj x) ⊆ {L[1]} := by
          intro v hv
          simp only [Finset.mem_filter, List.mem_toFinset] at hv
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv.1
          have hx0 : L[0]'(List.length_pos_of_ne_nil hne) = x := by
            rw [← head_eq_getElem_zero hne, hhead]
          have h0j : G.Adj (L[0]'(List.length_pos_of_ne_nil hne)) L[j] := by rw [hx0]; exact hv.2
          have hj1 : j = 1 := by
            have := (hadj 0 j (List.length_pos_of_ne_nil hne) hj).mp h0j; omega
          subst hj1; simp
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hsub : L.toFinset.filter (G.Adj x) = ∅ := by
          ext v; simp only [Finset.mem_filter, List.mem_toFinset, Finset.notMem_empty, iff_false]
          rintro ⟨hvL, hxv⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvL
          have hj0 : j = 0 := by omega
          subst hj0
          rw [← head_eq_getElem_zero hne, hhead] at hxv
          exact G.loopless.irrefl x hxv
        simp [hsub]
    have hcard_diff : (Finset.univ.filter (G.Adj x) \ L.toFinset).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : Finset.univ.filter (G.Adj x) ⊆ L.toFinset.filter (G.Adj x) := by
        intro v hv
        have hv' : v ∈ L.toFinset := by
          by_contra hnot
          have : v ∈ Finset.univ.filter (G.Adj x) \ L.toFinset := Finset.mem_sdiff.mpr ⟨hv, hnot⟩
          rw [hemp] at this; exact Finset.notMem_empty v this
        exact Finset.mem_filter.mpr ⟨hv', (Finset.mem_filter.mp hv).2⟩
      have := Finset.card_le_card hsub
      omega
    obtain ⟨w, hw⟩ := hcard_diff
    rw [Finset.mem_sdiff] at hw
    exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw.2⟩⟩
  have hdegR : ∀ z ∈ R, k ≤ (R.filter (G.Adj z)).card := by
    intro z _hz
    have hdeg := min_deg_of_isKConnected hG z
    have h3 := hle3 z
    have hsub : Finset.univ.filter (G.Adj z) ⊆ R.filter (G.Adj z) ∪ L.toFinset.filter (G.Adj z) := by
      intro w hw
      have hadj := (Finset.mem_filter.mp hw).2
      by_cases hwL : w ∈ L.toFinset
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwL, hadj⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwL⟩, hadj⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · obtain ⟨u, hu⟩ := hR_ne
    have hdu := hdegR u hu
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (R.filter (G.Adj u)).card)
    rw [Finset.mem_filter] at hv
    let B : Finset V := {u, v}
    have huv : u ≠ v := G.ne_of_adj hv.2
    refine ⟨L, B, hInd, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro w hw
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (Finset.mem_sdiff.mp hu).2
      · exact (Finset.mem_sdiff.mp hv.1).2
    · rw [isKConnected_one_iff']
      refine ⟨?_, ?_⟩
      · rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; simp [B, huv]
      · exact connected_induce_of_isWalkList (L := [u, v])
          ⟨by simp, fun i hi => by
            have : i = 0 := by simp at hi; omega
            subst this; simpa using hv.2⟩
          (fun w => by simp [B])
  · let valid (Q : List V) : Prop := IsWalkList G Q ∧ Q.Nodup ∧ ∀ v ∈ Q, v ∈ R
    have hexQ : ∃ Q : List V, valid Q := by
      obtain ⟨u, hu⟩ := hR_ne
      exact ⟨[u], ⟨by simp, fun _ hi => by simp at hi⟩, List.nodup_singleton u,
        fun v hv => by simp at hv; rwa [hv]⟩
    have hlen_le : ∀ Q : List V, Q.Nodup → Q.length ≤ Fintype.card V := by
      intro Q hQ
      rw [← List.toFinset_card_of_nodup hQ]
      exact Finset.card_le_univ _
    have hex_max : ∃ Q : List V, valid Q ∧ ∀ Q' : List V, valid Q' → Q'.length ≤ Q.length := by
      let S_len : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter (fun m =>
        ∃ Q : List V, valid Q ∧ Q.length = m)
      have hS_ne : S_len.Nonempty := by
        obtain ⟨Q, hQ⟩ := hexQ
        exact ⟨Q.length, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le Q hQ.2.1)), Q, hQ, rfl⟩⟩
      obtain ⟨Q, hQ, hQM⟩ := (Finset.mem_filter.mp (Finset.max'_mem S_len hS_ne)).2
      refine ⟨Q, hQ, fun Q' hQ' => ?_⟩
      rw [hQM]
      exact Finset.le_max' S_len Q'.length (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le Q' hQ'.2.1)), Q', hQ', rfl⟩)
    obtain ⟨Q, ⟨hQw, hQnd, hQR⟩, hQmax⟩ := hex_max
    have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQw.1
    set u₀ := Q[0]
    have hu₀R : u₀ ∈ R := hQR u₀ (List.getElem_mem hQpos)
    have hNu₀ : ∀ w ∈ R, G.Adj u₀ w → w ∈ Q := by
      intro w hwR hadj
      by_contra hwQ
      have hvalid' : valid (w :: Q) := by
        refine ⟨⟨by simp, fun i hi => ?_⟩, List.nodup_cons.mpr ⟨hwQ, hQnd⟩, fun v hv => ?_⟩
        · cases i with
          | zero => simpa [u₀] using hadj.symm
          | succ k =>
            simp only [List.getElem_cons_succ]
            exact hQw.2 k (by simpa using hi)
        · simp only [List.mem_cons] at hv
          rcases hv with rfl | hv'
          · exact hwR
          · exact hQR v hv'
      have := hQmax (w :: Q) hvalid'
      simp at this
    have hex_r : ∃ (r : ℕ) (hr : r < Q.length), 2 ≤ r ∧ G.Adj u₀ Q[r] := by
      have hdeg2 := hdegR u₀ hu₀R
      by_cases h1 : 1 < Q.length
      · have hnsub : ¬ R.filter (G.Adj u₀) ⊆ {Q[1]} := fun hs => by
          have := (Finset.card_le_card hs).trans (by simp : ({Q[1]} : Finset V).card ≤ 1)
          omega
        obtain ⟨w, hw, hw_not⟩ := Finset.not_subset.mp hnsub
        rw [Finset.mem_filter] at hw
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (hNu₀ w hw.1 hw.2)
        have hr0 : r ≠ 0 := fun h0 => by subst h0; exact G.loopless.irrefl _ hw.2
        have hr1 : r ≠ 1 := fun h1' => by subst h1'; exact hw_not (by simp)
        exact ⟨r, hr, by omega, hw.2⟩
      · exfalso
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (R.filter (G.Adj u₀)).card)
        rw [Finset.mem_filter] at hw
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (hNu₀ w hw.1 hw.2)
        have : r = 0 := by omega
        subst this
        exact G.loopless.irrefl _ hw.2
    obtain ⟨r, hr, hr2, hu₀r⟩ := hex_r
    let Clist := Q.take (r + 1)
    have hClen : Clist.length = r + 1 := List.length_take_of_le (by omega)
    have hCnd : Clist.Nodup := hQnd.take
    refine ⟨L, Clist.toFinset, hInd, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro w hw
      have hwR := hQR w (List.mem_of_mem_take (List.mem_toFinset.mp hw))
      exact (Finset.mem_sdiff.mp hwR).2
    · refine isKConnected_two_of_cycle hCnd (by omega) (fun i hi => ?_) ?_
      · simp only [Clist, List.getElem_take]
        exact hQw.2 i (by omega)
      · simp only [Clist, List.getElem_take, hClen, Nat.add_sub_cancel]
        exact hu₀r.symm

/-! ### Section 4: Miracle property (extending `1`-connected and `2`-connected `B`) -/

omit [Fintype V] in
lemma isKConnected_one_union_connected {G : SimpleGraph V} {B C : Finset V}
    (hB : IsKConnected (G.induce (B : Set V)) 1)
    (hC : (G.induce (C : Set V)).Connected)
    {b c : V} (hb : b ∈ B) (hc : c ∈ C) (hbc : G.Adj b c) :
    IsKConnected (G.induce ((B ∪ C : Finset V) : Set V)) 1 := by
  rw [isKConnected_one_iff'] at hB ⊢
  refine ⟨?_, ?_⟩
  · have hle : B.card ≤ (B ∪ C).card := Finset.card_le_card Finset.subset_union_left
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at hB ⊢
    omega
  · have : Nonempty ((B ∪ C : Finset V) : Set V) := ⟨⟨b, by simp [hb]⟩⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hreach_b : ∀ z : ((B ∪ C : Finset V) : Set V),
        (G.induce ((B ∪ C : Finset V) : Set V)).Reachable z ⟨b, by simp [hb]⟩ := by
      intro ⟨z, hz⟩
      have hz' : z ∈ B ∨ z ∈ C := by simpa using hz
      rcases hz' with hzB | hzC
      · obtain ⟨p⟩ := hB.2.preconnected ⟨z, hzB⟩ ⟨b, hb⟩
        let f : G.induce (B : Set V) →g G.induce ((B ∪ C : Finset V) : Set V) :=
          ⟨fun w => ⟨w.1, by simp [w.2]⟩, fun h => h⟩
        exact ⟨p.map f⟩
      · obtain ⟨p⟩ := hC.preconnected ⟨z, hzC⟩ ⟨c, hc⟩
        let f : G.induce (C : Set V) →g G.induce ((B ∪ C : Finset V) : Set V) :=
          ⟨fun w => ⟨w.1, by simp [w.2]⟩, fun h => h⟩
        have h1 : (G.induce ((B ∪ C : Finset V) : Set V)).Reachable ⟨z, hz⟩ ⟨c, by simp [hc]⟩ :=
          ⟨p.map f⟩
        exact h1.trans (SimpleGraph.Adj.reachable hbc.symm)
    exact (hreach_b u).trans (hreach_b v).symm

omit [Fintype V] in
lemma isKConnected_two_union_ear {G : SimpleGraph V} {B : Finset V} {R : List V}
    (hB : IsKConnected (G.induce (B : Set V)) 2)
    (hRw : IsWalkList G R) (hRnd : R.Nodup) (hdisj : Disjoint R.toFinset B)
    {b₁ b₂ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hbne : b₁ ≠ b₂)
    (hadj₁ : G.Adj b₁ (R.head hRw.1)) (hadj₂ : G.Adj b₂ (R.getLast hRw.1)) :
    IsKConnected (G.induce ((B ∪ R.toFinset : Finset V) : Set V)) 2 := by
  set B' : Finset V := B ∪ R.toFinset
  have hBcard : 2 < B.card := by
    have := hB.1
    rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset] at this
  refine ⟨?_, fun S hS => ?_⟩
  · rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have : B.card ≤ B'.card := Finset.card_le_card Finset.subset_union_left
    omega
  · let T : Set (B' : Set V) := (↑S : Set (B' : Set V))ᶜ
    let SV : Finset V := S.image Subtype.val
    have hSV_card : SV.card < 2 := (Finset.card_image_le).trans_lt hS
    have hmemT : ∀ (u : (B' : Set V)), u ∈ T ↔ u.1 ∉ SV := by
      intro u
      simp only [T, SV, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro h ⟨x, hxS, hxu⟩; exact h (by rwa [Subtype.ext hxu] at hxS)
      · intro h hu; exact h ⟨u, hu, rfl⟩
    let SB : Finset (B : Set V) := Finset.univ.filter (fun x => x.1 ∈ SV)
    have hSB_card : SB.card < 2 := by
      have hinj : ∀ x ∈ SB, ∀ y ∈ SB, x.1 = y.1 → x = y := fun _ _ _ _ h => Subtype.ext h
      have hcard_eq := Finset.card_image_of_injOn (f := Subtype.val) hinj
      have hsub : SB.image Subtype.val ⊆ SV := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2
      have := Finset.card_le_card hsub
      omega
    have hB_conn := hB.2 SB hSB_card
    have hb12 : b₁ ∉ SV ∨ b₂ ∉ SV := by
      by_contra hboth
      push Not at hboth
      have hsub : ({b₁, b₂} : Finset V) ⊆ SV := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> tauto
      have hcard2 : ({b₁, b₂} : Finset V).card = 2 := Finset.card_pair hbne
      have := Finset.card_le_card hsub
      omega
    have hreach_B : ∀ (u v : T), u.1.1 ∈ B → v.1.1 ∈ B →
        ((G.induce (B' : Set V)).induce T).Reachable u v := by
      intro u v huB hvB
      have huSB : (⟨u.1.1, huB⟩ : (B : Set V)) ∈ (↑SB : Set (B : Set V))ᶜ := by
        simp only [SB, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hmemT u.1).mp u.2
      have hvSB : (⟨v.1.1, hvB⟩ : (B : Set V)) ∈ (↑SB : Set (B : Set V))ᶜ := by
        simp only [SB, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hmemT v.1).mp v.2
      obtain ⟨p⟩ := hB_conn.preconnected ⟨⟨u.1.1, huB⟩, huSB⟩ ⟨⟨v.1.1, hvB⟩, hvSB⟩
      let f : (G.induce (B : Set V)).induce (↑SB : Set (B : Set V))ᶜ →g
          (G.induce (B' : Set V)).induce T :=
        ⟨fun w => ⟨⟨w.1.1, Finset.mem_union_left _ w.1.2⟩, by
            rw [hmemT]; have hw := w.2; simpa [SB] using hw⟩,
          fun h => h⟩
      exact ⟨p.map f⟩
    -- Helper: walk along R suffix from i to last, then edge to b₂
    have hreach_suffix : ∀ (i : ℕ) (hi : i < R.length) (hb2 : b₂ ∉ SV)
        (hsuf : ∀ (m : ℕ) (hm : m < R.length), i ≤ m → R[m] ∉ SV),
        ((G.induce (B' : Set V)).induce T).Reachable
          ⟨⟨R[i], Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem hi))⟩,
            (hmemT _).mpr (hsuf i hi le_rfl)⟩
          ⟨⟨b₂, Finset.mem_union_left _ hb₂⟩, (hmemT _).mpr hb2⟩ := by
      intro i hi hb2 hsuf
      let b2v : T := ⟨⟨b₂, Finset.mem_union_left _ hb₂⟩, (hmemT _).mpr hb2⟩
      have hwalk : ∀ d (hd : i + d < R.length),
          ((G.induce (B' : Set V)).induce T).Reachable
            ⟨⟨R[i], Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem hi))⟩,
              (hmemT _).mpr (hsuf i hi le_rfl)⟩
            ⟨⟨R[i + d], Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem hd))⟩,
              (hmemT _).mpr (hsuf (i + d) hd (by omega))⟩ := by
        intro d hd
        induction d with
        | zero => exact SimpleGraph.Reachable.refl _
        | succ t ih =>
          exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (hRw.2 (i + t) (by omega)))
      have hto_last := hwalk (R.length - 1 - i) (by omega)
      have hlast_edge : ((G.induce (B' : Set V)).induce T).Adj
          ⟨⟨R[i + (R.length - 1 - i)]'(by omega),
            Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem (by omega)))⟩,
            (hmemT _).mpr (hsuf _ (by omega) (by omega))⟩ b2v := by
        change G.Adj (R[i + (R.length - 1 - i)]'(by omega)) b₂
        have hEq : R[i + (R.length - 1 - i)]'(by omega) = R.getLast hRw.1 := by
          rw [getLast_eq_getElem_sub hRw.1]; congr 1; omega
        rw [hEq]; exact hadj₂.symm
      exact hto_last.trans (SimpleGraph.Adj.reachable hlast_edge)
    have hreach_to_B : ∀ (u : T),
        ∃ (b : T), b.1.1 ∈ B ∧ ((G.induce (B' : Set V)).induce T).Reachable u b := by
      intro u
      by_cases huB : u.1.1 ∈ B
      · exact ⟨u, huB, SimpleGraph.Reachable.refl u⟩
      · have huR : u.1.1 ∈ R := by
          have hmem : u.1.1 ∈ B ∪ R.toFinset := u.1.2
          rw [Finset.mem_union, List.mem_toFinset] at hmem
          exact hmem.resolve_left huB
        obtain ⟨i, hi, hui⟩ := List.getElem_of_mem huR
        have hu_not_SV : u.1.1 ∉ SV := (hmemT u.1).mp u.2
        by_cases hpre : ∀ (k : ℕ) (hk : k ≤ i), R[k]'(by omega) ∉ SV
        · by_cases hb1 : b₁ ∉ SV
          · let b1v : T := ⟨⟨b₁, Finset.mem_union_left _ hb₁⟩, (hmemT _).mpr hb1⟩
            refine ⟨b1v, hb₁, ?_⟩
            have hwalk : ∀ m (hm : m ≤ i),
                ((G.induce (B' : Set V)).induce T).Reachable
                  ⟨⟨R[m]'(by omega), Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem (by omega)))⟩,
                    (hmemT _).mpr (hpre m hm)⟩ b1v := by
              intro m hm
              induction m with
              | zero =>
                refine SimpleGraph.Adj.reachable ?_
                change G.Adj (R[0]'(by omega)) b₁
                rw [← head_eq_getElem_zero hRw.1]; exact hadj₁.symm
              | succ k ih =>
                have hadj_step : ((G.induce (B' : Set V)).induce T).Adj
                    ⟨⟨R[k + 1]'(by omega), Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem (by omega)))⟩,
                      (hmemT _).mpr (hpre (k + 1) hm)⟩
                    ⟨⟨R[k]'(by omega), Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem (by omega)))⟩,
                      (hmemT _).mpr (hpre k (by omega))⟩ := (hRw.2 k (by omega)).symm
                exact (SimpleGraph.Adj.reachable hadj_step).trans (ih (by omega))
            have h0 := hwalk i le_rfl
            convert h0 using 1
            exact Subtype.ext (Subtype.ext hui.symm)
          · push Not at hb1
            have hSV_eq : SV = {b₁} :=
              (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hb1) (by simp; omega)).symm
            have hb2 : b₂ ∉ SV := by rw [hSV_eq]; simp [hbne.symm]
            have hsuf : ∀ (m : ℕ) (hm : m < R.length), i ≤ m → R[m] ∉ SV := by
              intro m hm _ hmem
              rw [hSV_eq, Finset.mem_singleton] at hmem
              have hmemR : b₁ ∈ R.toFinset := by rw [← hmem]; exact List.mem_toFinset.mpr (List.getElem_mem hm)
              exact Finset.disjoint_left.mp hdisj hmemR hb₁
            refine ⟨⟨⟨b₂, Finset.mem_union_left _ hb₂⟩, (hmemT _).mpr hb2⟩, hb₂, ?_⟩
            have h0 := hreach_suffix i hi hb2 hsuf
            convert h0 using 1
            exact Subtype.ext (Subtype.ext hui.symm)
        · push Not at hpre
          obtain ⟨k, hki, hkSV⟩ := hpre
          have hki_lt : k < i := by
            rcases eq_or_lt_of_le hki with rfl | hlt
            · rw [hui] at hkSV; exact absurd hkSV hu_not_SV
            · exact hlt
          have hSV_eq : SV = {R[k]'(by omega)} :=
            (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hkSV) (by simp; omega)).symm
          have hb2 : b₂ ∉ SV := by
            rw [hSV_eq, Finset.mem_singleton]
            intro heq
            have hmemR : b₂ ∈ R.toFinset := by rw [heq]; exact List.mem_toFinset.mpr (List.getElem_mem (by omega))
            exact Finset.disjoint_left.mp hdisj hmemR hb₂
          have hsuf : ∀ (m : ℕ) (hm : m < R.length), i ≤ m → R[m] ∉ SV := by
            intro m hm him hmem
            rw [hSV_eq, Finset.mem_singleton] at hmem
            have := (List.Nodup.getElem_inj_iff hRnd).mp hmem
            omega
          refine ⟨⟨⟨b₂, Finset.mem_union_left _ hb₂⟩, (hmemT _).mpr hb2⟩, hb₂, ?_⟩
          have h0 := hreach_suffix i hi hb2 hsuf
          convert h0 using 1
          exact Subtype.ext (Subtype.ext hui.symm)
    have : Nonempty T := by
      rcases hb12 with hb1 | hb2
      · exact ⟨⟨⟨b₁, Finset.mem_union_left _ hb₁⟩, (hmemT _).mpr hb1⟩⟩
      · exact ⟨⟨⟨b₂, Finset.mem_union_left _ hb₂⟩, (hmemT _).mpr hb2⟩⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    obtain ⟨bu, hbuB, hru⟩ := hreach_to_B u
    obtain ⟨bv, hbvB, hrv⟩ := hreach_to_B v
    exact hru.trans ((hreach_B bu bv hbuB hbvB).trans hrv.symm)

/-! ### Section 5: Connected components, list surgery, and unified strong induction -/

/-- `C` is a connected component of `G[S]`. -/
def IsComponent (G : SimpleGraph V) (S C : Finset V) : Prop :=
  C.Nonempty ∧ C ⊆ S ∧ (G.induce (C : Set V)).Connected ∧
    ∀ u ∈ C, ∀ v ∈ S, G.Adj u v → v ∈ C

omit [Fintype V] in
lemma exists_component_of_mem {G : SimpleGraph V} {S : Finset V} {v : V} (hv : v ∈ S) :
    ∃ C : Finset V, IsComponent G S C ∧ v ∈ C := by
  let C : Finset V := S.filter (fun w => ∃ hw : w ∈ S, (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩)
  have hvC : v ∈ C := Finset.mem_filter.mpr ⟨hv, hv, SimpleGraph.Reachable.refl _⟩
  have hCS : C ⊆ S := Finset.filter_subset _ S
  have hclosed : ∀ u ∈ C, ∀ w ∈ S, G.Adj u w → w ∈ C := by
    intro u hu w hw huw
    obtain ⟨_, huS, hru⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hw, hw, hru.trans (SimpleGraph.Adj.reachable huw)⟩
  have hconn : (G.induce (C : Set V)).Connected := by
    have : Nonempty (C : Set V) := ⟨⟨v, hvC⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hto_v : ∀ z : (C : Set V), (G.induce (C : Set V)).Reachable ⟨v, hvC⟩ z := by
      intro ⟨z, hz⟩
      obtain ⟨_, hzS, hrz⟩ := Finset.mem_filter.mp hz
      obtain ⟨L, hLw, hne, hhead, hlast, hLS⟩ := exists_walkList_of_reachable_induce hv hzS hrz
      have hLC : ∀ (i : ℕ) (hi : i < L.length), L[i] ∈ C := by
        intro i hi
        induction i with
        | zero => rw [← head_eq_getElem_zero hne, hhead]; exact hvC
        | succ m ih => exact hclosed L[m] (ih (by omega)) L[m + 1] (hLS _ (List.getElem_mem hi)) (hLw.2 m hi)
      have hsubC : ∀ w ∈ L, w ∈ (C : Set V) := by
        intro w hw
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        exact hLC i hi
      have hpos := List.length_pos_of_ne_nil hne
      have hr := reachable_induce_of_isWalkList hLw hsubC hpos (Nat.sub_lt hpos Nat.one_pos)
      convert hr using 1
      · exact Subtype.ext (by dsimp; rw [← head_eq_getElem_zero hne, hhead])
      · exact Subtype.ext (by dsimp; rw [← getLast_eq_getElem_sub hne, hlast])
    exact (hto_v a).symm.trans (hto_v b)
  exact ⟨C, ⟨⟨v, hvC⟩, hCS, hconn, hclosed⟩, hvC⟩

omit [Fintype V] in
lemma exists_component_superset {G : SimpleGraph V} {S E : Finset V}
    (hEne : E.Nonempty) (hES : E ⊆ S) (hEc : (G.induce (E : Set V)).Connected) :
    ∃ C : Finset V, IsComponent G S C ∧ E ⊆ C := by
  obtain ⟨v, hvE⟩ := hEne
  obtain ⟨C, hC, hvC⟩ := exists_component_of_mem (G := G) (hES hvE)
  refine ⟨C, hC, fun w hwE => ?_⟩
  obtain ⟨L, hLw, hne, hhead, hlast, hLE⟩ :=
    exists_walkList_of_reachable_induce hvE hwE (hEc.preconnected ⟨v, hvE⟩ ⟨w, hwE⟩)
  have hstay : ∀ (i : ℕ) (hi : i < L.length), L[i] ∈ C := by
    intro i hi
    induction i with
    | zero => rw [← head_eq_getElem_zero hne, hhead]; exact hvC
    | succ m ih => exact hC.2.2.2 L[m] (ih (by omega)) L[m + 1] (hES (hLE _ (List.getElem_mem hi))) (hLw.2 m hi)
  have hpos := List.length_pos_of_ne_nil hne
  have := hstay (L.length - 1) (Nat.sub_lt hpos Nat.one_pos)
  rwa [← getLast_eq_getElem_sub hne, hlast] at this

omit [Fintype V] in
lemma component_eq_or_disjoint {G : SimpleGraph V} {S C₁ C₂ : Finset V}
    (h₁ : IsComponent G S C₁) (h₂ : IsComponent G S C₂) :
    C₁ = C₂ ∨ Disjoint C₁ C₂ := by
  by_cases hdisj : Disjoint C₁ C₂
  · exact Or.inr hdisj
  · left
    rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨z, hz₁, hz₂⟩ := hdisj
    have hsub : ∀ {A B : Finset V}, IsComponent G S A → IsComponent G S B → z ∈ A → z ∈ B → A ⊆ B := by
      intro A B hA hB hzA hzB w hwA
      obtain ⟨L, hLw, hne, hhead, hlast, hLA⟩ :=
        exists_walkList_of_reachable_induce hzA hwA (hA.2.2.1.preconnected ⟨z, hzA⟩ ⟨w, hwA⟩)
      have hstay : ∀ (i : ℕ) (hi : i < L.length), L[i] ∈ B := by
        intro i hi
        induction i with
        | zero => rw [← head_eq_getElem_zero hne, hhead]; exact hzB
        | succ m ih => exact hB.2.2.2 L[m] (ih (by omega)) L[m + 1] (hA.2.1 (hLA _ (List.getElem_mem hi))) (hLw.2 m hi)
      have hpos := List.length_pos_of_ne_nil hne
      have := hstay (L.length - 1) (Nat.sub_lt hpos Nat.one_pos)
      rwa [← getLast_eq_getElem_sub hne, hlast] at this
    exact Finset.Subset.antisymm (hsub h₁ h₂ hz₁ hz₂) (hsub h₂ h₁ hz₂ hz₁)

omit [Fintype V] in
/-- Rerouting an induced `x`-`y` path `L` through a component `D ⊆ A \ L` between its first
neighbor `L[a]` and last neighbor `L[b]` (`a + 2 ≤ b`). -/
lemma reroute_induced_list {G : SimpleGraph V} {x y : V} {L : List V} {A D : Finset V}
    (hL : IsInducedList G x y L) (hD : IsComponent G (A \ L.toFinset) D)
    {a b : ℕ} (ha_lt : a < L.length) (hb_lt : b < L.length) (hgap : a + 2 ≤ b)
    (ha_adj : ∃ d ∈ D, G.Adj L[a] d) (hb_adj : ∃ d ∈ D, G.Adj L[b] d)
    (hfirst : ∀ (k : ℕ) (hk : k < L.length), (∃ d ∈ D, G.Adj L[k] d) → a ≤ k)
    (hlast : ∀ (k : ℕ) (hk : k < L.length), (∃ d ∈ D, G.Adj L[k] d) → k ≤ b) :
    ∃ L' : List V, IsInducedList G x y L' ∧
      L'.toFinset ⊆ L.toFinset ∪ D ∧
      ∀ (k : ℕ) (hk : k < L.length), a < k → k < b → L[k] ∉ L' := by
  rcases hL with ⟨hLnd, hLne, hLx, hLy, hLadj⟩
  obtain ⟨da, hdaD, hda_adj⟩ := ha_adj
  obtain ⟨db, hdbD, hdb_adj⟩ := hb_adj
  let U : Set V := {d : V | d ∈ D ∧ G.Adj L[a] d}
  let W : Set V := {d : V | d ∈ D ∧ G.Adj L[b] d}
  obtain ⟨R₀, hR₀w, hR₀ne, hR₀h, hR₀l, hR₀D⟩ :=
    exists_walkList_of_reachable_induce hdaD hdbD (hD.2.2.1.preconnected ⟨da, hdaD⟩ ⟨db, hdbD⟩)
  obtain ⟨R, hRne, hRind, hRD, hRhU, hRlW, hnoU, hnoW, -⟩ :=
    exists_shortest_walkList_between (G := G) (S := (D : Set V)) (U := U) (W := W)
      ⟨R₀, hR₀w, hR₀D, hR₀ne, by rw [hR₀h]; exact ⟨hdaD, hda_adj⟩, by rw [hR₀l]; exact ⟨hdbD, hdb_adj⟩⟩
  rcases hRind with ⟨hRnd, _, _, _, hRadj⟩
  have hRpos : 0 < R.length := List.length_pos_of_ne_nil hRne
  have hDdisjL : ∀ d ∈ D, d ∉ L := fun d hd => by
    have := (Finset.mem_sdiff.mp (hD.2.1 hd)).2
    simpa using this
  let P1 := L.take (a + 1)
  let P3 := L.drop b
  let L' := P1 ++ R ++ P3
  have hlen1 : P1.length = a + 1 := List.length_take_of_le (by omega)
  have hlen3 : P3.length = L.length - b := List.length_drop
  have hlen12 : (P1 ++ R).length = a + 1 + R.length := by simp [hlen1]
  have hlen' : L'.length = a + 1 + R.length + (L.length - b) := by
    simp [L', List.length_append, P1, P3]; omega
  have hne' : L' ≠ [] := by intro h0; rw [h0] at hlen'; simp at hlen'; omega
  -- Helper for indexing into L'
  have hget1 : ∀ (i : ℕ) (hi : i < a + 1), L'[i]'(by omega) = L[i]'(by omega) := by
    intro i hi
    rw [List.getElem_append_left (by omega : i < (P1 ++ R).length),
      List.getElem_append_left (by omega : i < P1.length)]
    simp [P1]
  have hget2 : ∀ (i : ℕ) (hi1 : a + 1 ≤ i) (hi2 : i < a + 1 + R.length),
      L'[i]'(by omega) = R[i - (a + 1)]'(by omega) := by
    intro i hi1 hi2
    rw [List.getElem_append_left (by omega : i < (P1 ++ R).length),
      List.getElem_append_right (by omega : P1.length ≤ i)]
    simp [hlen1]
  have hget3 : ∀ (i : ℕ) (hi1 : a + 1 + R.length ≤ i) (hi2 : i < L'.length),
      L'[i]'(by omega) = L[b + (i - (a + 1 + R.length))]'(by omega) := by
    intro i hi1 hi2
    rw [List.getElem_append_right (by omega : (P1 ++ R).length ≤ i)]
    simp [P3, hlen12]
  have hnd' : L'.Nodup := by
    have hlt_imp : ∀ (i j : ℕ) (hi : i < L'.length) (hj : j < L'.length),
        i < j → L'[i] = L'[j] → False := by
      intro i j hi hj hlt heq
      by_cases hi1 : i < a + 1
      · rw [hget1 i hi1] at heq
        by_cases hj1 : j < a + 1
        · rw [hget1 j hj1] at heq
          have := (List.Nodup.getElem_inj_iff hLnd).mp heq; omega
        · by_cases hj2 : j < a + 1 + R.length
          · rw [hget2 j (by omega) hj2] at heq
            exact hDdisjL (R[j - (a + 1)]'(by omega)) (hRD _ (List.getElem_mem (by omega)))
              (by rw [← heq]; exact List.getElem_mem _)
          · rw [hget3 j (by omega) hj] at heq
            have := (List.Nodup.getElem_inj_iff hLnd).mp heq; omega
      · by_cases hi2 : i < a + 1 + R.length
        · rw [hget2 i (by omega) hi2] at heq
          by_cases hj2 : j < a + 1 + R.length
          · rw [hget2 j (by omega) hj2] at heq
            have := (List.Nodup.getElem_inj_iff hRnd).mp heq; omega
          · rw [hget3 j (by omega) hj] at heq
            exact hDdisjL (R[i - (a + 1)]'(by omega)) (hRD _ (List.getElem_mem (by omega)))
              (by rw [heq]; exact List.getElem_mem _)
        · rw [hget3 i (by omega) hi, hget3 j (by omega) hj] at heq
          have := (List.Nodup.getElem_inj_iff hLnd).mp heq; omega
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    ext; dsimp at heq ⊢
    by_contra hne_ij
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · exact hlt_imp i j hi hj hlt heq
    · exact hlt_imp j i hj hi hgt heq.symm
  have hhead' : L'.head hne' = x := by
    rw [head_eq_getElem_zero hne', hget1 0 (by omega), ← head_eq_getElem_zero hLne, hLx]
  have hlast' : L'.getLast hne' = y := by
    rw [getLast_eq_getElem_sub hne', hget3 (L'.length - 1) (by omega) (by omega),
      ← hLy, getLast_eq_getElem_sub hLne]
    congr 1; omega
  have hadj' : ∀ (i j : ℕ) (hi : i < L'.length) (hj : j < L'.length),
      G.Adj L'[i] L'[j] ↔ i + 1 = j ∨ j + 1 = i := by
    intro i j hi hj
    by_cases heq_ij : i = j
    · subst heq_ij; simp
    wlog hlt : i < j generalizing i j hi hj
    · have := this j i hj hi (Ne.symm heq_ij) (by omega)
      rw [SimpleGraph.adj_comm, or_comm]; exact this
    suffices h : G.Adj L'[i] L'[j] ↔ i + 1 = j by
      rw [h]; exact ⟨Or.inl, fun h' => h'.elim id (fun _ => by omega)⟩
    by_cases hi1 : i < a + 1
    · rw [hget1 i hi1]
      by_cases hj1 : j < a + 1
      · rw [hget1 j hj1, hLadj i j (by omega) (by omega)]; omega
      · by_cases hj2 : j < a + 1 + R.length
        · rw [hget2 j (by omega) hj2]
          by_cases hia : i = a
          · subst i
            constructor
            · intro hadj
              have h0 := hnoU (j - (a + 1)) (by omega) ⟨hRD _ (List.getElem_mem _), hadj⟩
              omega
            · intro hj_eq
              have h0 : R[j - (a + 1)]'(by omega) = R[0]'(by omega) := by congr 1; omega
              rw [h0, ← head_eq_getElem_zero hRne]
              exact hRhU.2
          · constructor
            · intro hadj
              have := hfirst i (by omega) ⟨R[j - (a + 1)]'(by omega), hRD _ (List.getElem_mem _), hadj⟩
              omega
            · intro; omega
        · rw [hget3 j (by omega) hj, hLadj i (b + (j - (a + 1 + R.length))) (by omega) (by omega)]
          omega
    · by_cases hi2 : i < a + 1 + R.length
      · rw [hget2 i (by omega) hi2]
        by_cases hj2 : j < a + 1 + R.length
        · rw [hget2 j (by omega) hj2, hRadj (i - (a + 1)) (j - (a + 1)) (by omega) (by omega)]; omega
        · rw [hget3 j (by omega) hj]
          by_cases hjb : j = a + 1 + R.length
          · subst j
            simp only [Nat.sub_self, Nat.add_zero]
            constructor
            · intro hadj
              have h0 := hnoW (i - (a + 1)) (by omega) ⟨hRD _ (List.getElem_mem _), hadj.symm⟩
              omega
            · intro hi_eq
              have h0 : R[i - (a + 1)]'(by omega) = R[R.length - 1]'(by omega) := by congr 1; omega
              rw [h0, ← getLast_eq_getElem_sub hRne]
              exact hRlW.2.symm
          · constructor
            · intro hadj
              have := hlast (b + (j - (a + 1 + R.length))) (by omega)
                ⟨R[i - (a + 1)]'(by omega), hRD _ (List.getElem_mem _), hadj.symm⟩
              omega
            · intro; omega
      · rw [hget3 i (by omega) hi, hget3 j (by omega) hj,
          hLadj (b + (i - (a + 1 + R.length))) (b + (j - (a + 1 + R.length))) (by omega) (by omega)]
        omega
  refine ⟨L', ⟨hnd', hne', hhead', hlast', hadj'⟩, ?_, ?_⟩
  · intro v hv
    simp only [L', List.mem_toFinset, List.mem_append, Finset.mem_union] at hv ⊢
    rcases hv with (hv | hv) | hv
    · exact Or.inl (List.mem_of_mem_take hv)
    · exact Or.inr (hRD v hv)
    · exact Or.inl (List.mem_of_mem_drop hv)
  · intro k hk hak hkb hmem
    simp only [L', List.mem_append] at hmem
    rcases hmem with (h1 | h2) | h3
    · obtain ⟨t, ht, htk⟩ := List.getElem_of_mem h1
      simp only [P1, List.getElem_take] at htk
      have := (List.Nodup.getElem_inj_iff hLnd).mp htk
      simp only [P1, List.length_take] at ht
      omega
    · exact hDdisjL L[k] (hRD _ h2) (List.getElem_mem hk)
    · obtain ⟨t, ht, htk⟩ := List.getElem_of_mem h3
      simp only [P3, List.getElem_drop] at htk
      have := (List.Nodup.getElem_inj_iff hLnd).mp htk
      omega

omit [Fintype V] in
/-- Splicing an induced path `M` from `L[a]` to `L[b]` inside `A'` into an induced path `L`. -/
lemma splice_induced_list {G : SimpleGraph V} {x y : V} {L M : List V} {A' B : Finset V}
    (hL : IsInducedList G x y L)
    {a b : ℕ} (ha_lt : a < L.length) (hb_lt : b < L.length) (hgap : a + 2 ≤ b)
    (hM : IsInducedList G L[a] L[b] M) (hMA' : M.toFinset ⊆ A')
    (hA'_out : ∀ (k : ℕ) (hk : k < L.length), (k < a ∨ b < k) → L[k] ∉ A' ∧ L[k] ∉ B)
    (hbound' : ∀ v ∈ A', v ≠ L[a] → v ≠ L[b] → ∀ w, G.Adj v w → w ∈ A' ∪ B) :
    let L' := L.take a ++ M ++ L.drop (b + 1)
    IsInducedList G x y L' ∧
    ∀ v : V, v ∈ L' ↔ (∃ (k : ℕ) (hk : k < L.length), (k < a ∨ b < k) ∧ L[k] = v) ∨ v ∈ M := by
  intro L'
  rcases hL with ⟨hLnd, hLne, hLx, hLy, hLadj⟩
  rcases hM with ⟨hMnd, hMne, hMa, hMb, hMadj⟩
  have hMlen2 : 2 ≤ M.length := by
    have hpos := List.length_pos_of_ne_nil hMne
    by_contra hlt
    have h1 : M.length = 1 := by omega
    have heq : M.head hMne = M.getLast hMne := by
      rw [head_eq_getElem_zero hMne, getLast_eq_getElem_sub hMne]; congr 1; omega
    rw [hMa, hMb] at heq
    have := (List.Nodup.getElem_inj_iff hLnd).mp heq; omega
  let P1 := L.take a
  let P3 := L.drop (b + 1)
  have hlen1 : P1.length = a := List.length_take_of_le (by omega)
  have hlen3 : P3.length = L.length - (b + 1) := List.length_drop
  have hlen12 : (P1 ++ M).length = a + M.length := by simp [hlen1]
  have hlen' : L'.length = a + M.length + (L.length - (b + 1)) := by
    simp [L', List.length_append]; omega
  have hne' : L' ≠ [] := by intro h0; rw [h0] at hlen'; simp at hlen'; omega
  have hget1 : ∀ (i : ℕ) (hi : i < a), L'[i]'(by omega) = L[i]'(by omega) := by
    intro i hi
    rw [List.getElem_append_left (by omega : i < (P1 ++ M).length),
      List.getElem_append_left (by omega : i < P1.length)]
    simp [P1]
  have hget2 : ∀ (i : ℕ) (hi1 : a ≤ i) (hi2 : i < a + M.length),
      L'[i]'(by omega) = M[i - a]'(by omega) := by
    intro i hi1 hi2
    rw [List.getElem_append_left (by omega : i < (P1 ++ M).length),
      List.getElem_append_right (by omega : P1.length ≤ i)]
    simp [hlen1]
  have hget3 : ∀ (i : ℕ) (hi1 : a + M.length ≤ i) (hi2 : i < L'.length),
      L'[i]'(by omega) = L[b + 1 + (i - (a + M.length))]'(by omega) := by
    intro i hi1 hi2
    rw [List.getElem_append_right (by omega : (P1 ++ M).length ≤ i)]
    simp [hlen12]
  have hM0 : M[0]'(by omega) = L[a] := by rw [← head_eq_getElem_zero hMne, hMa]
  have hMl : M[M.length - 1]'(by omega) = L[b] := by rw [← getLast_eq_getElem_sub hMne, hMb]
  have hnd' : L'.Nodup := by
    have hlt_imp : ∀ (i j : ℕ) (hi : i < L'.length) (hj : j < L'.length),
        i < j → L'[i] = L'[j] → False := by
      intro i j hi hj hlt heq
      by_cases hi1 : i < a
      · rw [hget1 i hi1] at heq
        by_cases hj1 : j < a
        · rw [hget1 j hj1] at heq
          have := (List.Nodup.getElem_inj_iff hLnd).mp heq; omega
        · by_cases hj2 : j < a + M.length
          · rw [hget2 j (by omega) hj2] at heq
            have hmemA' : L[i]'(by omega) ∈ A' := by
              rw [heq]; exact hMA' (List.mem_toFinset.mpr (List.getElem_mem _))
            exact (hA'_out i (by omega) (Or.inl hi1)).1 hmemA'
          · rw [hget3 j (by omega) hj] at heq
            have := (List.Nodup.getElem_inj_iff hLnd).mp heq; omega
      · by_cases hi2 : i < a + M.length
        · rw [hget2 i (by omega) hi2] at heq
          by_cases hj2 : j < a + M.length
          · rw [hget2 j (by omega) hj2] at heq
            have := (List.Nodup.getElem_inj_iff hMnd).mp heq; omega
          · rw [hget3 j (by omega) hj] at heq
            have hmemA' : L[b + 1 + (j - (a + M.length))]'(by omega) ∈ A' := by
              rw [← heq]; exact hMA' (List.mem_toFinset.mpr (List.getElem_mem _))
            exact (hA'_out (b + 1 + (j - (a + M.length))) (by omega) (Or.inr (by omega))).1 hmemA'
        · rw [hget3 i (by omega) hi, hget3 j (by omega) hj] at heq
          have := (List.Nodup.getElem_inj_iff hLnd).mp heq; omega
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    ext; dsimp at heq ⊢
    by_contra hne_ij
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · exact hlt_imp i j hi hj hlt heq
    · exact hlt_imp j i hj hi hgt heq.symm
  have hhead' : L'.head hne' = x := by
    rw [head_eq_getElem_zero hne']
    by_cases ha0 : a = 0
    · rw [hget2 0 (by omega) (by omega)]
      simp only [ha0, Nat.sub_zero, hM0, ← head_eq_getElem_zero hLne, hLx]
    · rw [hget1 0 (by omega), ← head_eq_getElem_zero hLne, hLx]
  have hlast' : L'.getLast hne' = y := by
    rw [getLast_eq_getElem_sub hne']
    by_cases hb_end : b + 1 = L.length
    · rw [hget2 (L'.length - 1) (by omega) (by omega)]
      have : L'.length - 1 - a = M.length - 1 := by omega
      simp only [this, hMl, ← hLy, getLast_eq_getElem_sub hLne]
      congr 1; omega
    · rw [hget3 (L'.length - 1) (by omega) (by omega), ← hLy, getLast_eq_getElem_sub hLne]
      congr 1; omega
  have hadj' : ∀ (i j : ℕ) (hi : i < L'.length) (hj : j < L'.length),
      G.Adj L'[i] L'[j] ↔ i + 1 = j ∨ j + 1 = i := by
    intro i j hi hj
    by_cases heq_ij : i = j
    · subst heq_ij; simp
    wlog hlt : i < j generalizing i j hi hj
    · have := this j i hj hi (Ne.symm heq_ij) (by omega)
      rw [SimpleGraph.adj_comm, or_comm]; exact this
    suffices h : G.Adj L'[i] L'[j] ↔ i + 1 = j by
      rw [h]; exact ⟨Or.inl, fun h' => h'.elim id (fun _ => by omega)⟩
    by_cases hi1 : i < a
    · rw [hget1 i hi1]
      by_cases hj1 : j < a
      · rw [hget1 j hj1, hLadj i j (by omega) (by omega)]; omega
      · by_cases hj2 : j < a + M.length
        · rw [hget2 j (by omega) hj2]
          by_cases hj0 : j = a
          · subst j
            simp only [Nat.sub_self, hM0, hLadj i a (by omega) ha_lt]; omega
          · by_cases hjl : j - a = M.length - 1
            · simp only [hjl, hMl, hLadj i b (by omega) hb_lt]; omega
            · constructor
              · intro hadj
                have hne_a : M[j - a]'(by omega) ≠ L[a] := by
                  rw [← hM0]; intro h; have := (List.Nodup.getElem_inj_iff hMnd).mp h; omega
                have hne_b : M[j - a]'(by omega) ≠ L[b] := by
                  rw [← hMl]; intro h; have := (List.Nodup.getElem_inj_iff hMnd).mp h; omega
                have hmem := hbound' _ (hMA' (List.mem_toFinset.mpr (List.getElem_mem _)))
                  hne_a hne_b _ hadj.symm
                rw [Finset.mem_union] at hmem
                have hout := hA'_out i (by omega) (Or.inl hi1)
                rcases hmem with h1 | h2
                · exact absurd h1 hout.1
                · exact absurd h2 hout.2
              · intro; omega
        · rw [hget3 j (by omega) hj, hLadj i (b + 1 + (j - (a + M.length))) (by omega) (by omega)]
          omega
    · by_cases hi2 : i < a + M.length
      · rw [hget2 i (by omega) hi2]
        by_cases hj2 : j < a + M.length
        · rw [hget2 j (by omega) hj2, hMadj (i - a) (j - a) (by omega) (by omega)]; omega
        · rw [hget3 j (by omega) hj]
          by_cases hil : i - a = M.length - 1
          · simp only [hil, hMl, hLadj b (b + 1 + (j - (a + M.length))) hb_lt (by omega)]
            omega
          · by_cases hi0 : i - a = 0
            · simp only [hi0, hM0, hLadj a (b + 1 + (j - (a + M.length))) ha_lt (by omega)]
              omega
            · constructor
              · intro hadj
                have hne_a : M[i - a]'(by omega) ≠ L[a] := by
                  rw [← hM0]; intro h; have := (List.Nodup.getElem_inj_iff hMnd).mp h; omega
                have hne_b : M[i - a]'(by omega) ≠ L[b] := by
                  rw [← hMl]; intro h; have := (List.Nodup.getElem_inj_iff hMnd).mp h; omega
                have hmem := hbound' _ (hMA' (List.mem_toFinset.mpr (List.getElem_mem _)))
                  hne_a hne_b _ hadj
                rw [Finset.mem_union] at hmem
                have hout := hA'_out (b + 1 + (j - (a + M.length))) (by omega) (Or.inr (by omega))
                rcases hmem with h1 | h2
                · exact absurd h1 hout.1
                · exact absurd h2 hout.2
              · intro; omega
      · rw [hget3 i (by omega) hi, hget3 j (by omega) hj,
          hLadj (b + 1 + (i - (a + M.length))) (b + 1 + (j - (a + M.length))) (by omega) (by omega)]
        omega
  refine ⟨⟨hnd', hne', hhead', hlast', hadj'⟩, fun v => ?_⟩
  simp only [L', List.mem_append]
  constructor
  · rintro ((h1 | h2) | h3)
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h1
      simp only [List.length_take] at hk
      simp only [List.getElem_take]
      exact Or.inl ⟨k, by omega, Or.inl (by omega), rfl⟩
    · exact Or.inr h2
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h3
      simp only [List.length_drop] at hk
      simp only [List.getElem_drop]
      exact Or.inl ⟨b + 1 + k, by omega, Or.inr (by omega), rfl⟩
  · rintro (⟨k, hk, hka | hkb, rfl⟩ | hM_mem)
    · left; left
      rw [List.mem_iff_getElem]
      exact ⟨k, by simp; omega, by simp⟩
    · right
      rw [List.mem_iff_getElem]
      exact ⟨k - (b + 1), by simp; omega, by simp; congr 1; omega⟩
    · left; right; exact hM_mem

/-- Unified strong-induction theorem: under the Miracle property with parameter `m`,
there is a spanning induced `x`-`y` path covering all of `A`. -/
lemma exists_spanning_induced_list {G : SimpleGraph V} {m : ℕ} {B : Finset V}
    (hG : IsKConnected G (2 * m + 3)) (hBcard : 2 * m + 1 ≤ B.card) :
    ∀ (s : ℕ) (A : Finset V), A.card ≤ s →
      Disjoint A B →
      ∀ (x y : V), x ∈ A → y ∈ A → x ≠ y →
      (∀ v ∈ A, v ≠ x → v ≠ y → ∀ w : V, G.Adj v w → w ∈ A ∪ B) →
      (∀ (L : List V), IsInducedList G x y L → L.toFinset ⊆ A →
        ∀ C : Finset V, C.Nonempty → C ⊆ A → Disjoint C L.toFinset →
        (G.induce (C : Set V)).Connected →
        (B.filter (fun b => ∃ c ∈ C, G.Adj b c)).card ≤ m) →
      (∃ L : List V, IsInducedList G x y L ∧ L.toFinset ⊆ A) →
      ∃ L : List V, IsInducedList G x y L ∧ L.toFinset = A := by
  intro s
  induction s with
  | zero =>
    intro A hA _ x _ hx
    have h0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst h0; exact absurd hx (Finset.notMem_empty x)
  | succ s ih =>
    intro A hAcard hAB x y hx hy hxy hbound hmiracle hex
    by_contra hno_span
    -- Every induced x-y path L in A leaves A \ L nonempty, hence has a component C
    let Good (L : List V) (C : Finset V) : Prop :=
      IsInducedList G x y L ∧ L.toFinset ⊆ A ∧ IsComponent G (A \ L.toFinset) C
    have hex_good : ∃ L C, Good L C := by
      obtain ⟨L, hL, hLA⟩ := hex
      have hne_diff : (A \ L.toFinset).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hno_span
        refine ⟨L, hL, Finset.Subset.antisymm hLA fun v hvA => ?_⟩
        by_contra hvL
        have : v ∈ A \ L.toFinset := Finset.mem_sdiff.mpr ⟨hvA, hvL⟩
        rw [hemp] at this; exact Finset.notMem_empty v this
      obtain ⟨v, hv⟩ := hne_diff
      obtain ⟨C, hC, _⟩ := exists_component_of_mem (G := G) hv
      exact ⟨L, C, hL, hLA, hC⟩
    -- Score function for lexicographic maximization of (C.card, L.toFinset.card)
    let Mval := Fintype.card V + 1
    let score (L : List V) (C : Finset V) : ℕ := C.card * Mval + L.toFinset.card
    have hscore_le : ∀ L C, score L C ≤ Fintype.card V * Mval + Fintype.card V := by
      intro L C
      have h1 : C.card ≤ Fintype.card V := Finset.card_le_univ C
      have h2 : L.toFinset.card ≤ Fintype.card V := Finset.card_le_univ L.toFinset
      exact Nat.add_le_add (Nat.mul_le_mul_right Mval h1) h2
    let Scores : Finset ℕ := (Finset.range (Fintype.card V * Mval + Fintype.card V + 1)).filter
      (fun t => ∃ L C, Good L C ∧ score L C = t)
    have hScores_ne : Scores.Nonempty := by
      obtain ⟨L, C, hG_LC⟩ := hex_good
      exact ⟨score L C, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hscore_le L C)), L, C, hG_LC, rfl⟩⟩
    obtain ⟨L, C, ⟨hL, hLA, hC⟩, hscore_max_eq⟩ :=
      (Finset.mem_filter.mp (Finset.max'_mem Scores hScores_ne)).2
    have hmax : ∀ L' C', Good L' C' → score L' C' ≤ score L C := by
      intro L' C' hG'
      rw [hscore_max_eq]
      exact Finset.le_max' Scores (score L' C') (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hscore_le L' C')), L', C', hG', rfl⟩)
    -- Every component D of A \ L has >= m + 3 >= 3 neighbors on L!
    have hD_nbrs : ∀ D : Finset V, IsComponent G (A \ L.toFinset) D →
        m + 3 ≤ (L.toFinset.filter (fun u => ∃ d ∈ D, G.Adj u d)).card := by
      intro D hD
      set NL : Finset V := L.toFinset.filter (fun u => ∃ d ∈ D, G.Adj u d)
      set NB : Finset V := B.filter (fun b => ∃ d ∈ D, G.Adj b d)
      have hDA : D ⊆ A := hD.2.1.trans Finset.sdiff_subset
      have hDdisjL : Disjoint D L.toFinset := Finset.disjoint_of_subset_left hD.2.1 disjoint_sdiff_self_left
      have hNB_le : NB.card ≤ m := hmiracle L hL hLA D hD.1 hDA hDdisjL hD.2.2.1
      have hB_diff : (B \ NB).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : B ⊆ NB := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      obtain ⟨b₀, hb₀⟩ := hB_diff
      rw [Finset.mem_sdiff] at hb₀
      obtain ⟨d₀, hd₀⟩ := hD.1
      have hd₀S : d₀ ∉ NL ∪ NB := by
        rw [Finset.mem_union]; rintro (h1 | h2)
        · exact Finset.disjoint_left.mp hDdisjL hd₀ (Finset.mem_filter.mp h1).1
        · exact Finset.disjoint_left.mp hAB (hDA hd₀) (Finset.mem_filter.mp h2).1
      have hb₀D : b₀ ∉ D := fun h => Finset.disjoint_left.mp hAB (hDA h) hb₀.1
      have hb₀S : b₀ ∉ NL ∪ NB := by
        rw [Finset.mem_union]; rintro (h1 | h2)
        · exact Finset.disjoint_left.mp hAB (hLA (Finset.mem_filter.mp h1).1) hb₀.1
        · exact hb₀.2 h2
      have hsep : ∀ u ∈ D, ∀ v : V, G.Adj u v → v ∈ D ∪ (NL ∪ NB) := by
        intro u huD v huv
        have huA : u ∈ A := hDA huD
        have hux : u ≠ x := fun h => by
          subst h; exact Finset.disjoint_left.mp hDdisjL huD (List.mem_toFinset.mpr (mem_of_isInducedList_start hL))
        have huy : u ≠ y := fun h => by
          subst h; exact Finset.disjoint_left.mp hDdisjL huD (List.mem_toFinset.mpr (mem_of_isInducedList_end hL))
        have hvAB := hbound u huA hux huy v huv
        rw [Finset.mem_union] at hvAB
        rcases hvAB with hvA | hvB
        · by_cases hvL : v ∈ L.toFinset
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvL, u, huD, huv.symm⟩))
          · exact Finset.mem_union_left _ (hD.2.2.2 u huD v (Finset.mem_sdiff.mpr ⟨hvA, hvL⟩) huv)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvB, u, huD, huv.symm⟩))
      have hge := separator_card_ge_of_isKConnected hG hd₀ hd₀S hb₀D hb₀S hsep
      have hle := Finset.card_union_le NL NB
      omega
    -- Index set of neighbors of a component D along L
    have hD_idx : ∀ D : Finset V, IsComponent G (A \ L.toFinset) D →
        ∃ (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
          a + 2 ≤ b ∧
          (∃ d ∈ D, G.Adj L[a] d) ∧ (∃ d ∈ D, G.Adj L[b] d) ∧
          (∀ (k : ℕ) (hk : k < L.length), (∃ d ∈ D, G.Adj L[k] d) → a ≤ k) ∧
          (∀ (k : ℕ) (hk : k < L.length), (∃ d ∈ D, G.Adj L[k] d) → k ≤ b) := by
      intro D hD
      have hcard3 := hD_nbrs D hD
      set ID : Finset ℕ := (Finset.range L.length).filter (fun i =>
        ∃ hi : i < L.length, ∃ d ∈ D, G.Adj L[i] d)
      have hID_card : ID.card = (L.toFinset.filter (fun u => ∃ d ∈ D, G.Adj u d)).card := by
        refine Finset.card_bij (fun i hi => L[i]'(by
            simp only [ID, Finset.mem_filter, Finset.mem_range] at hi; exact hi.1))
          (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => (List.Nodup.getElem_inj_iff hL.1).mp heq) (fun v hv => ?_)
        · simp only [ID, Finset.mem_filter, Finset.mem_range] at hi
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hi.1), hi.2.2⟩
        · simp only [Finset.mem_filter, List.mem_toFinset] at hv
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv.1
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hv.2⟩, rfl⟩
      have hID_ne : ID.Nonempty := Finset.card_pos.mp (by omega)
      set a := ID.min' hID_ne
      set b := ID.max' hID_ne
      obtain ⟨ha, hadj_a⟩ := (Finset.mem_filter.mp (Finset.min'_mem ID hID_ne)).2
      obtain ⟨hb, hadj_b⟩ := (Finset.mem_filter.mp (Finset.max'_mem ID hID_ne)).2
      have hIsub : ID ⊆ Finset.Icc a b := fun i hi =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le ID i hi, Finset.le_max' ID i hi⟩
      have hle_Icc : ID.card ≤ b + 1 - a := by simpa [Nat.card_Icc] using Finset.card_le_card hIsub
      have hab_le : a ≤ b := Finset.min'_le ID b (Finset.max'_mem ID hID_ne)
      refine ⟨a, b, ha, hb, by omega, hadj_a, hadj_b, fun k hk hkd => ?_, fun k hk hkd => ?_⟩
      · exact Finset.min'_le ID k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hk, hkd⟩)
      · exact Finset.le_max' ID k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hk, hkd⟩)
    -- Case split: is A \ L = C, or is there another component D ≠ C?
    by_cases hcase1 : A \ L.toFinset = C
    · -- CASE 1: A \ L = C
      obtain ⟨a, b, ha, hb, hgap, ha_adj, hb_adj, hfirst, hlast⟩ := hD_idx C hC
      obtain ⟨L', hL', hL'sub, hL'disj⟩ :=
        reroute_induced_list hL hC ha hb hgap ha_adj hb_adj hfirst hlast
      have hL'A : L'.toFinset ⊆ A := hL'sub.trans (Finset.union_subset hLA (hC.2.1.trans Finset.sdiff_subset))
      -- Open subpath M = L(a, b) = (L.take b).drop (a + 1)
      let Mlist := (L.take b).drop (a + 1)
      have hMlen : Mlist.length = b - (a + 1) := by
        simp [Mlist, List.length_drop, List.length_take_of_le (by omega : b ≤ L.length)]
      have hMne : Mlist ≠ [] := by intro h0; rw [h0] at hMlen; simp at hMlen; omega
      have hMw : IsWalkList G Mlist := by
        refine ⟨hMne, fun k hk => ?_⟩
        simp only [Mlist, List.getElem_drop, List.getElem_take]
        have hidx : a + 1 + (k + 1) = a + 1 + k + 1 := by omega
        have := (isWalkList_of_isInducedList hL).2 (a + 1 + k) (by omega)
        simpa [hidx] using this
      let M : Finset V := Mlist.toFinset
      have hM_mem : ∀ v : V, v ∈ M ↔ ∃ (k : ℕ) (hk : k < L.length), a < k ∧ k < b ∧ L[k] = v := by
        intro v
        simp only [M, Mlist, List.mem_toFinset]
        constructor
        · intro hv
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
          simp only [List.length_drop, List.length_take_of_le (by omega : b ≤ L.length)] at ht
          simp only [List.getElem_drop, List.getElem_take]
          exact ⟨a + 1 + t, by omega, by omega, by omega, rfl⟩
        · rintro ⟨k, hk, hak, hkb, rfl⟩
          rw [List.mem_iff_getElem]
          exact ⟨k - (a + 1), by simp [List.length_drop, List.length_take_of_le (by omega : b ≤ L.length)]; omega,
            by simp [List.getElem_drop, List.getElem_take]; congr 1; omega⟩
      have hM_ne : M.Nonempty := by
        refine ⟨L[a + 1]'(by omega), (hM_mem _).mpr ⟨a + 1, by omega, by omega, by omega, rfl⟩⟩
      have hMA : M ⊆ A := fun v hv => by
        obtain ⟨k, hk, _, _, rfl⟩ := (hM_mem v).mp hv
        exact hLA (List.mem_toFinset.mpr (List.getElem_mem hk))
      have hMdisjL' : Disjoint M L'.toFinset := by
        rw [Finset.disjoint_left]
        intro v hvM hvL'
        obtain ⟨k, hk, hak, hkb, rfl⟩ := (hM_mem v).mp hvM
        exact hL'disj k hk hak hkb (List.mem_toFinset.mp hvL')
      have hMconn : (G.induce (M : Set V)).Connected :=
        connected_induce_of_isWalkList hMw (fun v => by simp [M])
      let NB_C : Finset V := B.filter (fun b' => ∃ c ∈ C, G.Adj b' c)
      let NB_M : Finset V := B.filter (fun b' => ∃ c ∈ M, G.Adj b' c)
      have hNBC_le : NB_C.card ≤ m :=
        hmiracle L hL hLA C hC.1 (hC.2.1.trans Finset.sdiff_subset)
          (Finset.disjoint_of_subset_left hC.2.1 disjoint_sdiff_self_left) hC.2.2.1
      have hNBM_le : NB_M.card ≤ m := hmiracle L' hL' hL'A M hM_ne hMA hMdisjL' hMconn
      -- Separator S = {L[a], L[b]} ∪ NB_C ∪ NB_M for X = C ∪ M
      let X : Finset V := C ∪ M
      let S : Finset V := ({L[a], L[b]} : Finset V) ∪ (NB_C ∪ NB_M)
      have hS_card : S.card ≤ 2 * m + 2 := by
        have h1 : S.card ≤ ({L[a], L[b]} : Finset V).card + (NB_C ∪ NB_M).card := Finset.card_union_le _ _
        have h2 : ({L[a], L[b]} : Finset V).card ≤ 2 := Finset.card_le_two
        have h3 : (NB_C ∪ NB_M).card ≤ NB_C.card + NB_M.card := Finset.card_union_le _ _
        omega
      have hB_diff : (B \ (NB_C ∪ NB_M)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : B ⊆ NB_C ∪ NB_M := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le NB_C NB_M)
        omega
      obtain ⟨b₀, hb₀⟩ := hB_diff
      rw [Finset.mem_sdiff] at hb₀
      obtain ⟨c₀, hc₀⟩ := hC.1
      have hXA : X ⊆ A := Finset.union_subset (hC.2.1.trans Finset.sdiff_subset) hMA
      have hc₀S : c₀ ∉ S := by
        simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        rintro ((rfl | rfl) | (h1 | h2))
        · exact (Finset.mem_sdiff.mp (hC.2.1 hc₀)).2 (List.mem_toFinset.mpr (List.getElem_mem ha))
        · exact (Finset.mem_sdiff.mp (hC.2.1 hc₀)).2 (List.mem_toFinset.mpr (List.getElem_mem hb))
        · exact Finset.disjoint_left.mp hAB (hXA (Finset.mem_union_left _ hc₀)) (Finset.mem_filter.mp h1).1
        · exact Finset.disjoint_left.mp hAB (hXA (Finset.mem_union_left _ hc₀)) (Finset.mem_filter.mp h2).1
      have hb₀X : b₀ ∉ X := fun h => Finset.disjoint_left.mp hAB (hXA h) hb₀.1
      have hb₀S : b₀ ∉ S := by
        simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        rintro ((rfl | rfl) | h12)
        · exact Finset.disjoint_left.mp hAB (hLA (List.mem_toFinset.mpr (List.getElem_mem ha))) hb₀.1
        · exact Finset.disjoint_left.mp hAB (hLA (List.mem_toFinset.mpr (List.getElem_mem hb))) hb₀.1
        · exact hb₀.2 (Finset.mem_union.mpr h12)
      have hsep : ∀ u ∈ X, ∀ v : V, G.Adj u v → v ∈ X ∪ S := by
        intro u huX v huv
        rw [Finset.mem_union] at huX
        rcases huX with huC | huM
        · have hux : u ≠ x := fun h => by
            subst h; exact (Finset.mem_sdiff.mp (hC.2.1 huC)).2 (List.mem_toFinset.mpr (mem_of_isInducedList_start hL))
          have huy : u ≠ y := fun h => by
            subst h; exact (Finset.mem_sdiff.mp (hC.2.1 huC)).2 (List.mem_toFinset.mpr (mem_of_isInducedList_end hL))
          have hvAB := hbound u (hC.2.1.trans Finset.sdiff_subset huC) hux huy v huv
          rw [Finset.mem_union] at hvAB
          rcases hvAB with hvA | hvB
          · by_cases hvL : v ∈ L.toFinset
            · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hvL)
              have hka := hfirst k hk ⟨u, huC, huv.symm⟩
              have hkb := hlast k hk ⟨u, huC, huv.symm⟩
              by_cases hk_eq_a : k = a
              · subst hk_eq_a; exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
              · by_cases hk_eq_b : k = b
                · subst hk_eq_b; exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    ((hM_mem _).mpr ⟨k, hk, by omega, by omega, rfl⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (hC.2.2.2 u huC v (Finset.mem_sdiff.mpr ⟨hvA, hvL⟩) huv))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvB, u, huC, huv.symm⟩)))
        · obtain ⟨k, hk, hak, hkb, rfl⟩ := (hM_mem u).mp huM
          rcases hL with ⟨hLnd, hLne, hLx, hLy, hLadj⟩
          have hux : L[k] ≠ x := by
            rw [← hLx, head_eq_getElem_zero hLne]
            intro h; have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
          have huy : L[k] ≠ y := by
            rw [← hLy, getLast_eq_getElem_sub hLne]
            intro h; have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
          have hvAB := hbound L[k] (hMA huM) hux huy v huv
          rw [Finset.mem_union] at hvAB
          rcases hvAB with hvA | hvB
          · by_cases hvL : v ∈ L.toFinset
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hvL)
              have hkj := (hLadj k j hk hj).mp huv
              by_cases hja : j = a
              · subst hja; exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
              · by_cases hjb : j = b
                · subst hjb; exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    ((hM_mem _).mpr ⟨j, hj, by omega, by omega, rfl⟩))
            · have hvC : v ∈ C := by rw [← hcase1]; exact Finset.mem_sdiff.mpr ⟨hvA, hvL⟩
              exact Finset.mem_union_left _ (Finset.mem_union_left _ hvC)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvB, L[k], huM, huv.symm⟩)))
      have hge := separator_card_ge_of_isKConnected hG (Finset.mem_union_left _ hc₀) hc₀S hb₀X hb₀S hsep
      omega
    · -- CASE 2: There exists another component D₀ ≠ C of A \ L
      have hother : ∃ D₀ : Finset V, IsComponent G (A \ L.toFinset) D₀ ∧ D₀ ≠ C := by
        have hnsub : ¬ (A \ L.toFinset) ⊆ C := fun hs => hcase1 (Finset.Subset.antisymm hs hC.2.1)
        obtain ⟨z, hz, hzC⟩ := Finset.not_subset.mp hnsub
        obtain ⟨D₀, hD₀, hzD₀⟩ := exists_component_of_mem (G := G) hz
        exact ⟨D₀, hD₀, fun h => hzC (h ▸ hzD₀)⟩
      -- Subcase 2a: some component D ≠ C straddles a neighbor of C on L
      by_cases h2a : ∃ D : Finset V, IsComponent G (A \ L.toFinset) D ∧ D ≠ C ∧
          ∃ (a b c : ℕ) (ha : a < L.length) (hb : b < L.length) (hc : c < L.length),
            a < c ∧ c < b ∧
            (∃ d ∈ D, G.Adj L[a] d) ∧ (∃ d ∈ D, G.Adj L[b] d) ∧
            (∃ u ∈ C, G.Adj L[c] u)
      · obtain ⟨D, hD, hDC, a₀, b₀, c, ha₀, hb₀, hc, ha₀c, hcb₀, ha₀D, hb₀D, hcC⟩ := h2a
        obtain ⟨a, b, ha, hb, hgap, ha_adj, hb_adj, hfirst, hlast⟩ := hD_idx D hD
        have ha_le : a ≤ a₀ := hfirst a₀ ha₀ ha₀D
        have hb_ge : b₀ ≤ b := hlast b₀ hb₀ hb₀D
        obtain ⟨L', hL', hL'sub, hL'disj⟩ :=
          reroute_induced_list hL hD ha hb hgap ha_adj hb_adj hfirst hlast
        have hL'A : L'.toFinset ⊆ A := hL'sub.trans (Finset.union_subset hLA (hD.2.1.trans Finset.sdiff_subset))
        have hdisj_DC : Disjoint D C := (component_eq_or_disjoint hD hC).resolve_left hDC
        -- C ∪ {L[c]} is connected and contained in A \ L'
        let E : Finset V := insert L[c] C
        have hEsub : E ⊆ A \ L'.toFinset := by
          intro v hv
          rw [Finset.mem_insert] at hv
          rcases hv with rfl | hvC
          · refine Finset.mem_sdiff.mpr ⟨hLA (List.mem_toFinset.mpr (List.getElem_mem hc)), ?_⟩
            rw [List.mem_toFinset]
            exact hL'disj c hc (by omega) (by omega)
          · refine Finset.mem_sdiff.mpr ⟨(hC.2.1.trans Finset.sdiff_subset) hvC, ?_⟩
            intro hvL'
            have hvLD := hL'sub hvL'
            rw [Finset.mem_union] at hvLD
            rcases hvLD with hvL | hvD
            · exact (Finset.mem_sdiff.mp (hC.2.1 hvC)).2 hvL
            · exact Finset.disjoint_left.mp hdisj_DC hvD hvC
        have hEconn : (G.induce (E : Set V)).Connected := by
          obtain ⟨u₀, hu₀C, hu₀_adj⟩ := hcC
          have : Nonempty (E : Set V) := ⟨⟨u₀, by simp [E, hu₀C]⟩⟩
          refine SimpleGraph.Connected.mk fun u v => ?_
          have hto : ∀ z : (E : Set V), (G.induce (E : Set V)).Reachable z ⟨u₀, by simp [E, hu₀C]⟩ := by
            intro ⟨z, hz⟩
            have hz' : z = L[c] ∨ z ∈ C := by simpa [E] using hz
            rcases hz' with rfl | hzC
            · exact SimpleGraph.Adj.reachable hu₀_adj
            · obtain ⟨p⟩ := hC.2.2.1.preconnected ⟨z, hzC⟩ ⟨u₀, hu₀C⟩
              let f : G.induce (C : Set V) →g G.induce (E : Set V) :=
                ⟨fun w => ⟨w.1, by simp [E, w.2]⟩, fun h => h⟩
              exact ⟨p.map f⟩
          exact (hto u).trans (hto v).symm
        obtain ⟨C', hC', hEC'⟩ := exists_component_superset (Finset.insert_nonempty _ _) hEsub hEconn
        have hLc_not_C : L[c] ∉ C := fun h =>
          (Finset.mem_sdiff.mp (hC.2.1 h)).2 (List.mem_toFinset.mpr (List.getElem_mem hc))
        have hcard_lt : C.card < C'.card := by
          have h1 : E.card = C.card + 1 := Finset.card_insert_of_notMem hLc_not_C
          have h2 : E.card ≤ C'.card := Finset.card_le_card hEC'
          omega
        have hle := hmax L' C' ⟨hL', hL'A, hC'⟩
        have hLcard_lt : L.toFinset.card < Mval := by
          have := Finset.card_le_univ L.toFinset; omega
        have hscore_gt : score L C < score L' C' := by
          dsimp [score]
          have : (C.card + 1) * Mval ≤ C'.card * Mval := Nat.mul_le_mul_right Mval hcard_lt
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        omega
      · -- Subcase 2b: no component D ≠ C straddles any neighbor of C on L!
        push Not at h2a
        obtain ⟨D₀, hD₀, hD₀C⟩ := hother
        obtain ⟨a₀, b₀, ha₀, hb₀, hgap₀, ha₀_adj, hb₀_adj, hfirst₀, hlast₀⟩ := hD_idx D₀ hD₀
        -- W = indices on L that are 0, L.length - 1, or a neighbor of C
        let W : Finset ℕ := (Finset.range L.length).filter (fun i =>
          i = 0 ∨ i = L.length - 1 ∨ ∃ hi : i < L.length, ∃ u ∈ C, G.Adj L[i] u)
        let W_left : Finset ℕ := W.filter (fun i => i ≤ a₀)
        let W_right : Finset ℕ := W.filter (fun i => b₀ ≤ i)
        have hWL_ne : W_left.Nonempty := ⟨0, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩, Nat.zero_le a₀⟩⟩
        have hWR_ne : W_right.Nonempty := ⟨L.length - 1, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inr (Or.inl rfl)⟩, by omega⟩⟩
        set w₁ := W_left.max' hWL_ne
        set w₂ := W_right.min' hWR_ne
        have hw₁_mem := Finset.mem_filter.mp (Finset.max'_mem W_left hWL_ne)
        have hw₂_mem := Finset.mem_filter.mp (Finset.min'_mem W_right hWR_ne)
        have hw₁_lt : w₁ < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hw₁_mem.1).1
        have hw₂_lt : w₂ < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hw₂_mem.1).1
        have hw₁_le : w₁ ≤ a₀ := hw₁_mem.2
        have hw₂_ge : b₀ ≤ w₂ := hw₂_mem.2
        have hw_gap : w₁ + 2 ≤ w₂ := by omega
        -- No element of W lies strictly between w₁ and w₂
        have hnoW_between : ∀ k, w₁ < k → k < w₂ → k ∉ W := by
          intro k h1 h2 hkW
          by_cases hka : k ≤ a₀
          · have := Finset.le_max' W_left k (Finset.mem_filter.mpr ⟨hkW, hka⟩); omega
          · by_cases hkb : b₀ ≤ k
            · have := Finset.min'_le W_right k (Finset.mem_filter.mpr ⟨hkW, hkb⟩); omega
            · have hk_spec := (Finset.mem_filter.mp hkW).2
              rcases hk_spec with rfl | rfl | ⟨hk_lt, hkC⟩
              · omega
              · omega
              · obtain ⟨u, huC, hu_adj⟩ := hkC
                exact h2a D₀ hD₀ hD₀C a₀ b₀ k ha₀ hb₀ hk_lt (by omega) (by omega) ha₀_adj hb₀_adj u huC hu_adj
        -- If w₁ > 0 then L[w₁] is adjacent to C; if w₂ < L.length - 1 then L[w₂] is adjacent to C
        have hw₁_adjC : 0 < w₁ → ∃ u ∈ C, G.Adj L[w₁] u := by
          intro hpos
          rcases (Finset.mem_filter.mp hw₁_mem.1).2 with h0 | hlast_w | ⟨_, hCadj⟩
          · omega
          · omega
          · exact hCadj
        have hw₂_adjC : w₂ < L.length - 1 → ∃ u ∈ C, G.Adj L[w₂] u := by
          intro hlt
          rcases (Finset.mem_filter.mp hw₂_mem.1).2 with h0 | hlast_w | ⟨_, hCadj⟩
          · omega
          · omega
          · exact hCadj
        -- Define I_closed = {L[k] | w₁ ≤ k ≤ w₂}, I_open = {L[k] | w₁ < k < w₂}
        let I_closed : Finset V := L.toFinset.filter (fun v =>
          ∃ (k : ℕ) (hk : k < L.length), w₁ ≤ k ∧ k ≤ w₂ ∧ L[k] = v)
        -- Define D_all = union of components D of A \ L whose neighbors on L all lie in I_closed
        let D_all : Finset V := (A \ L.toFinset).filter (fun v =>
          ∃ D : Finset V, IsComponent G (A \ L.toFinset) D ∧ v ∈ D ∧
            ∀ (k : ℕ) (hk : k < L.length), (∃ d ∈ D, G.Adj L[k] d) → w₁ ≤ k ∧ k ≤ w₂)
        -- Key property: C is disjoint from D_all (since C has ≥ 3 neighbors on L, while W ∩ [w₁, w₂] = {w₁, w₂})
        have hC_not_Dall : ∀ c ∈ C, c ∉ D_all := by
          intro c hcC hcDall
          obtain ⟨_, D, hD, hcD, hD_in⟩ := Finset.mem_filter.mp hcDall
          have hDC : D = C := by
            rcases component_eq_or_disjoint hD hC with h | hdisj
            · exact h
            · exact absurd hcC (Finset.disjoint_left.mp hdisj hcD)
          subst D
          have hC3 := hD_nbrs C hC
          have hsub : L.toFinset.filter (fun u => ∃ d ∈ C, G.Adj u d) ⊆ {L[w₁], L[w₂]} := by
            intro v hv
            simp only [Finset.mem_filter, List.mem_toFinset] at hv
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv.1
            obtain ⟨h1, h2⟩ := hD_in k hk hv.2
            have hkW : k ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, Or.inr (Or.inr ⟨hk, hv.2⟩)⟩
            have hcases : k = w₁ ∨ k = w₂ := by
              by_contra hnot
              exact hnoW_between k (by omega) (by omega) hkW
            rcases hcases with rfl | rfl <;> simp
          have := (Finset.card_le_card hsub).trans Finset.card_le_two
          omega
        -- D₀ ⊆ D_all
        have hD₀_sub : D₀ ⊆ D_all := fun v hv =>
          Finset.mem_filter.mpr ⟨hD₀.2.1 hv, D₀, hD₀, hv, fun k hk hkd =>
            ⟨le_trans hw₁_le (hfirst₀ k hk hkd), le_trans (hlast₀ k hk hkd) hw₂_ge⟩⟩
        -- Define A' = I_closed ∪ D_all
        let A' : Finset V := I_closed ∪ D_all
        have hA'_sub : A' ⊆ A := Finset.union_subset
          ((Finset.filter_subset _ _).trans hLA)
          ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
        have hA'_card : A'.card ≤ s := by
          obtain ⟨c₀, hc₀C⟩ := hC.1
          have hc₀A : c₀ ∈ A := (hC.2.1.trans Finset.sdiff_subset) hc₀C
          have hc₀A' : c₀ ∉ A' := by
            rw [Finset.mem_union]; rintro (h1 | h2)
            · exact (Finset.mem_sdiff.mp (hC.2.1 hc₀C)).2 (Finset.mem_filter.mp h1).1
            · exact hC_not_Dall c₀ hc₀C h2
          have hlt : A'.card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hA'_sub, fun h => hc₀A' (h ▸ hc₀A)⟩)
          omega
        have hA'_disj_B : Disjoint A' B := Finset.disjoint_of_subset_left hA'_sub hAB
        have hw₁_A' : L[w₁] ∈ A' := Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.getElem_mem hw₁_lt), w₁, hw₁_lt, le_rfl, by omega, rfl⟩)
        have hw₂_A' : L[w₂] ∈ A' := Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.getElem_mem hw₂_lt), w₂, hw₂_lt, by omega, le_rfl, rfl⟩)
        have hw₁_ne_w₂ : L[w₁] ≠ L[w₂] := fun h => by
          have := (List.Nodup.getElem_inj_iff hL.1).mp h; omega
        -- Outside vertices of L (k < w₁ or w₂ < k) are disjoint from A' and B
        have hA'_out : ∀ (k : ℕ) (hk : k < L.length), (k < w₁ ∨ w₂ < k) → L[k] ∉ A' ∧ L[k] ∉ B := by
          intro k hk hknot
          refine ⟨?_, fun hB => Finset.disjoint_left.mp hAB (hLA (List.mem_toFinset.mpr (List.getElem_mem hk))) hB⟩
          rw [Finset.mem_union]; rintro (h1 | h2)
          · obtain ⟨_, t, ht, ht1, ht2, htk⟩ := Finset.mem_filter.mp h1
            have := (List.Nodup.getElem_inj_iff hL.1).mp htk; omega
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (List.mem_toFinset.mpr (List.getElem_mem hk))
        -- Boundary containment for (A', L[w₁], L[w₂])
        have hbound' : ∀ v ∈ A', v ≠ L[w₁] → v ≠ L[w₂] → ∀ w : V, G.Adj v w → w ∈ A' ∪ B := by
          intro v hvA' hv1 hv2 w hvw
          rw [Finset.mem_union] at hvA'
          rcases hvA' with hvI | hvD
          · obtain ⟨_, k, hk, hk1, hk2, rfl⟩ := Finset.mem_filter.mp hvI
            have hk_strict1 : w₁ < k := by
              rcases eq_or_lt_of_le hk1 with h | h
              · exact absurd (by congr 1; exact h.symm) hv1
              · exact h
            have hk_strict2 : k < w₂ := by
              rcases eq_or_lt_of_le hk2 with h | h
              · exact absurd (by congr 1) hv2
              · exact h
            rcases hL with ⟨hLnd, hLne, hLx, hLy, hLadj⟩
            have hkx : L[k] ≠ x := by
              rw [← hLx, head_eq_getElem_zero hLne]; intro h
              have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
            have hky : L[k] ≠ y := by
              rw [← hLy, getLast_eq_getElem_sub hLne]; intro h
              have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
            have hwAB := hbound L[k] (hLA (List.mem_toFinset.mpr (List.getElem_mem hk))) hkx hky w hvw
            rw [Finset.mem_union] at hwAB
            rcases hwAB with hwA | hwB
            · by_cases hwL : w ∈ L.toFinset
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hwL)
                have hkj := (hLadj k j hk hj).mp hvw
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
                  ⟨hwL, j, hj, by omega, by omega, rfl⟩))
              · -- w ∈ A \ L is adjacent to L[k] (w₁ < k < w₂); its component D' cannot be C and must lie in D_all!
                obtain ⟨D', hD', hwD'⟩ := exists_component_of_mem (G := G) (Finset.mem_sdiff.mpr ⟨hwA, hwL⟩)
                have hD'neC : D' ≠ C := by
                  intro hEq; subst hEq
                  have hkW : k ∈ W := Finset.mem_filter.mpr
                    ⟨Finset.mem_range.mpr hk, Or.inr (Or.inr ⟨hk, w, hwD', hvw⟩)⟩
                  exact hnoW_between k hk_strict1 hk_strict2 hkW
                have hD'in : ∀ (j : ℕ) (hj : j < L.length), (∃ d ∈ D', G.Adj L[j] d) → w₁ ≤ j ∧ j ≤ w₂ := by
                  intro j hj hjd
                  constructor
                  · by_contra hlt; push Not at hlt
                    obtain ⟨u, huC, hu_adj⟩ := hw₁_adjC (by omega)
                    exact h2a D' hD' hD'neC j k w₁ hj hk hw₁_lt hlt hk_strict1 hjd ⟨w, hwD', hvw⟩ u huC hu_adj
                  · by_contra hgt; push Not at hgt
                    obtain ⟨u, huC, hu_adj⟩ := hw₂_adjC (by omega)
                    exact h2a D' hD' hD'neC k j w₂ hk hj hw₂_lt hk_strict2 hgt ⟨w, hwD', hvw⟩ hjd u huC hu_adj
                exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwA, hwL⟩, D', hD', hwD', hD'in⟩))
            · exact Finset.mem_union_right _ hwB
          · obtain ⟨hvAL, D', hD', hvD', hD'in⟩ := Finset.mem_filter.mp hvD
            have hvA : v ∈ A := (Finset.mem_sdiff.mp hvAL).1
            have hvx : v ≠ x := fun h => by
              subst h; exact (Finset.mem_sdiff.mp hvAL).2 (List.mem_toFinset.mpr (mem_of_isInducedList_start hL))
            have hvy : v ≠ y := fun h => by
              subst h; exact (Finset.mem_sdiff.mp hvAL).2 (List.mem_toFinset.mpr (mem_of_isInducedList_end hL))
            have hwAB := hbound v hvA hvx hvy w hvw
            rw [Finset.mem_union] at hwAB
            rcases hwAB with hwA | hwB
            · by_cases hwL : w ∈ L.toFinset
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hwL)
                obtain ⟨h1, h2⟩ := hD'in j hj ⟨v, hvD', hvw.symm⟩
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
                  ⟨hwL, j, hj, h1, h2, rfl⟩))
              · have hwD' : w ∈ D' := hD'.2.2.2 v hvD' w (Finset.mem_sdiff.mpr ⟨hwA, hwL⟩) hvw
                exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwA, hwL⟩, D', hD', hwD', hD'in⟩))
            · exact Finset.mem_union_right _ hwB
        -- Miracle property for (A', L[w₁], L[w₂]) via splicing!
        have hmiracle' : ∀ (M : List V), IsInducedList G L[w₁] L[w₂] M → M.toFinset ⊆ A' →
            ∀ E : Finset V, E.Nonempty → E ⊆ A' → Disjoint E M.toFinset →
            (G.induce (E : Set V)).Connected →
            (B.filter (fun b => ∃ e ∈ E, G.Adj b e)).card ≤ m := by
          intro M hM hMA' E hEne hEA' hEM hEc
          obtain ⟨hPM, hPM_mem⟩ := splice_induced_list hL hw₁_lt hw₂_lt hw_gap hM hMA' hA'_out hbound'
          let P_M := L.take w₁ ++ M ++ L.drop (w₂ + 1)
          have hPM_A : P_M.toFinset ⊆ A := by
            intro v hv
            rcases (hPM_mem v).mp (List.mem_toFinset.mp hv) with ⟨k, hk, _, rfl⟩ | hvM
            · exact hLA (List.mem_toFinset.mpr (List.getElem_mem hk))
            · exact hA'_sub (hMA' (List.mem_toFinset.mpr hvM))
          have hE_disj_PM : Disjoint E P_M.toFinset := by
            rw [Finset.disjoint_left]
            intro v hvE hvPM
            rcases (hPM_mem v).mp (List.mem_toFinset.mp hvPM) with ⟨k, hk, hknot, rfl⟩ | hvM
            · exact (hA'_out k hk hknot).1 (hEA' hvE)
            · exact Finset.disjoint_left.mp hEM hvE (List.mem_toFinset.mpr hvM)
          exact hmiracle P_M hPM hPM_A E hEne (hEA'.trans hA'_sub) hE_disj_PM hEc
        -- Existence of an induced L[w₁]-L[w₂] path in A': the subpath L[w₁..w₂]!
        have hex' : ∃ M : List V, IsInducedList G L[w₁] L[w₂] M ∧ M.toFinset ⊆ A' := by
          let M₀ := (L.take (w₂ + 1)).drop w₁
          have hM₀len : M₀.length = w₂ + 1 - w₁ := by
            simp [M₀, List.length_drop, List.length_take_of_le (by omega : w₂ + 1 ≤ L.length)]
          have hM₀ne : M₀ ≠ [] := by intro h0; rw [h0] at hM₀len; simp at hM₀len; omega
          have hM₀get : ∀ (t : ℕ) (ht : t < M₀.length), M₀[t] = L[w₁ + t]'(by omega) := by
            intro t ht; simp [M₀, List.getElem_drop, List.getElem_take]
          refine ⟨M₀, ⟨?_, hM₀ne, ?_, ?_, ?_⟩, ?_⟩
          · rw [List.nodup_iff_injective_getElem]
            intro ⟨i, hi⟩ ⟨j, hj⟩ heq
            ext; dsimp at heq ⊢
            rw [hM₀get i hi, hM₀get j hj] at heq
            have := (List.Nodup.getElem_inj_iff hL.1).mp heq; omega
          · rw [head_eq_getElem_zero hM₀ne, hM₀get 0 (by omega)]; simp
          · rw [getLast_eq_getElem_sub hM₀ne, hM₀get (M₀.length - 1) (by omega)]; congr 1; omega
          · intro i j hi hj
            rw [hM₀get i hi, hM₀get j hj, hL.2.2.2.2 (w₁ + i) (w₁ + j) (by omega) (by omega)]; omega
          · intro v hv
            obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
            rw [hM₀get t ht]
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (List.getElem_mem (by omega)), w₁ + t, by omega, by omega, by omega, rfl⟩)
        -- Apply strong IH to (A', L[w₁], L[w₂])!
        obtain ⟨Qstar, hQstar, hQstar_eq⟩ :=
          ih A' hA'_card hA'_disj_B L[w₁] L[w₂] hw₁_A' hw₂_A' hw₁_ne_w₂ hbound' hmiracle' hex'
        -- Splice Qstar into L to get Pstar!
        obtain ⟨hPstar, hPstar_mem⟩ :=
          splice_induced_list hL hw₁_lt hw₂_lt hw_gap hQstar (by rw [hQstar_eq]) hA'_out hbound'
        let Pstar := L.take w₁ ++ Qstar ++ L.drop (w₂ + 1)
        have hPstar_A : Pstar.toFinset ⊆ A := by
          intro v hv
          rcases (hPstar_mem v).mp (List.mem_toFinset.mp hv) with ⟨k, hk, _, rfl⟩ | hvQ
          · exact hLA (List.mem_toFinset.mpr (List.getElem_mem hk))
          · exact hA'_sub (hQstar_eq ▸ List.mem_toFinset.mpr hvQ)
        -- Notice L.toFinset ⊆ Pstar.toFinset and D₀ ⊆ Pstar.toFinset!
        have hL_sub_Pstar : L.toFinset ⊆ Pstar.toFinset := by
          intro v hv
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
          rw [List.mem_toFinset, hPstar_mem]
          by_cases hk1 : k < w₁
          · exact Or.inl ⟨k, hk, Or.inl hk1, rfl⟩
          · by_cases hk2 : w₂ < k
            · exact Or.inl ⟨k, hk, Or.inr hk2, rfl⟩
            · right
              rw [← List.mem_toFinset, hQstar_eq]
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, k, hk, by omega, by omega, rfl⟩)
        have hPstar_card_gt : L.toFinset.card < Pstar.toFinset.card := by
          obtain ⟨d₀, hd₀⟩ := hD₀.1
          have hd₀_P : d₀ ∈ Pstar.toFinset := by
            rw [List.mem_toFinset, hPstar_mem]
            right; rw [← List.mem_toFinset, hQstar_eq]
            exact Finset.mem_union_right _ (hD₀_sub hd₀)
          have hd₀_notL : d₀ ∉ L.toFinset := (Finset.mem_sdiff.mp (hD₀.2.1 hd₀)).2
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hL_sub_Pstar, fun h => hd₀_notL (h ▸ hd₀_P)⟩)
        -- And C is still completely disjoint from Pstar!
        have hC_sub_diff : C ⊆ A \ Pstar.toFinset := by
          intro c hcC
          refine Finset.mem_sdiff.mpr ⟨(hC.2.1.trans Finset.sdiff_subset) hcC, fun hcP => ?_⟩
          rcases (hPstar_mem c).mp (List.mem_toFinset.mp hcP) with ⟨k, hk, _, rfl⟩ | hcQ
          · exact (Finset.mem_sdiff.mp (hC.2.1 hcC)).2 (List.mem_toFinset.mpr (List.getElem_mem hk))
          · have hcA' : c ∈ A' := hQstar_eq ▸ List.mem_toFinset.mpr hcQ
            rw [Finset.mem_union] at hcA'
            rcases hcA' with hcI | hcD
            · exact (Finset.mem_sdiff.mp (hC.2.1 hcC)).2 (Finset.mem_filter.mp hcI).1
            · exact hC_not_Dall c hcC hcD
        obtain ⟨Cstar, hCstar, hC_sub_Cstar⟩ := exists_component_superset hC.1 hC_sub_diff hC.2.2.1
        have hCcard_le : C.card ≤ Cstar.card := Finset.card_le_card hC_sub_Cstar
        have hle := hmax Pstar Cstar ⟨hPstar, hPstar_A, hCstar⟩
        have hscore_gt : score L C < score Pstar Cstar := by
          dsimp [score]
          have : C.card * Mval ≤ Cstar.card * Mval := Nat.mul_le_mul_right Mval hCcard_le
          omega
        omega

/-! ### Section 6: Assemble `H1` for `k = 1` (`f₁ 1 = 4`) and `k = 2` (`f₁ 2 = 5`) -/

lemma lovasz_low_connectivity {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    {G : SimpleGraph V} (hG : IsKConnected G (k + 3)) {x y : V} (hxy : x ≠ y) :
    ∃ p : G.Walk x y, IsInducedPath p ∧ IsKConnected (G.induce {v | v ∉ p.support}) k := by
  let Valid (B : Finset V) : Prop :=
    IsKConnected (G.induce (B : Set V)) k ∧
    ∃ L : List V, IsInducedList G x y L ∧ Disjoint B L.toFinset
  have hex0 : ∃ B : Finset V, Valid B := by
    obtain ⟨L₀, B₀, hL₀, hdisj₀, hB₀⟩ := exists_initial_B hk1 hk2 hG hxy
    exact ⟨B₀, hB₀, L₀, hL₀, hdisj₀⟩
  let Cards : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun c => ∃ B : Finset V, Valid B ∧ B.card = c)
  have hCards_ne : Cards.Nonempty := by
    obtain ⟨B₀, hB₀⟩ := hex0
    exact ⟨B₀.card, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ B₀)), B₀, hB₀, rfl⟩⟩
  obtain ⟨B, ⟨hBk, L₀, hL₀, hdisj₀⟩, hBcard_eq⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem Cards hCards_ne)).2
  have hBmax : ∀ B' : Finset V, Valid B' → B'.card ≤ B.card := by
    intro B' hB'
    rw [hBcard_eq]
    exact Finset.le_max' Cards B'.card (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ B')), B', hB', rfl⟩)
  let m : ℕ := k - 1
  have hG_m : IsKConnected G (2 * m + 3) := isKConnected_mono' (by omega) hG
  have hB_card_ge : 2 * m + 1 ≤ B.card := by
    have hklt : k < B.card := by
      have := hBk.1; rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset] at this
    omega
  let A : Finset V := Finset.univ \ B
  have hAB : Disjoint A B := disjoint_sdiff_self_left
  have hL₀A : L₀.toFinset ⊆ A := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvB => Finset.disjoint_left.mp hdisj₀ hvB hv⟩
  have hxA : x ∈ A := hL₀A (List.mem_toFinset.mpr (mem_of_isInducedList_start hL₀))
  have hyA : y ∈ A := hL₀A (List.mem_toFinset.mpr (mem_of_isInducedList_end hL₀))
  have hbound : ∀ v ∈ A, v ≠ x → v ≠ y → ∀ w : V, G.Adj v w → w ∈ A ∪ B := by
    intro _ _ _ _ w _
    by_cases hwB : w ∈ B
    · exact Finset.mem_union_right _ hwB
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwB⟩)
  -- Miracle property for (A, B, m)
  have hmiracle : ∀ (L : List V), IsInducedList G x y L → L.toFinset ⊆ A →
      ∀ C : Finset V, C.Nonempty → C ⊆ A → Disjoint C L.toFinset →
      (G.induce (C : Set V)).Connected →
      (B.filter (fun b => ∃ c ∈ C, G.Adj b c)).card ≤ m := by
    intro L hL hLA C hCne hCA hCL hCconn
    have hCB : Disjoint C B := Finset.disjoint_of_subset_left hCA hAB
    have hBL : Disjoint B L.toFinset := Finset.disjoint_of_subset_right hLA hAB.symm
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · -- k = 1, m = 0
      by_contra hgt
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (B.filter (fun b => ∃ c ∈ C, G.Adj b c)).card)
      obtain ⟨hbB, c, hcC, hbc⟩ := Finset.mem_filter.mp hb
      have hBC_conn := isKConnected_one_union_connected hBk hCconn hbB hcC hbc
      have hdisj' : Disjoint (B ∪ C) L.toFinset := Finset.disjoint_union_left.mpr ⟨hBL, hCL⟩
      have hle := hBmax (B ∪ C) ⟨hBC_conn, L, hL, hdisj'⟩
      have hgt_card : B.card < (B ∪ C).card := by
        rw [Finset.card_union_of_disjoint hCB.symm]
        have := Finset.card_pos.mpr hCne
        omega
      omega
    · -- k = 2, m = 1
      by_contra hgt
      have h2 : 1 < (B.filter (fun b => ∃ c ∈ C, G.Adj b c)).card := by omega
      obtain ⟨b₁, hb₁, b₂, hb₂, hbne⟩ := Finset.one_lt_card.mp h2
      obtain ⟨hb₁B, c₁, hc₁C, hbc₁⟩ := Finset.mem_filter.mp hb₁
      obtain ⟨hb₂B, c₂, hc₂C, hbc₂⟩ := Finset.mem_filter.mp hb₂
      obtain ⟨R₀, hR₀w, hR₀ne, hR₀h, hR₀l, hR₀C⟩ :=
        exists_walkList_of_reachable_induce hc₁C hc₂C (hCconn.preconnected ⟨c₁, hc₁C⟩ ⟨c₂, hc₂C⟩)
      obtain ⟨R, hRne, hRind, hRC, hRh, hRl, -, -, -⟩ :=
        exists_shortest_walkList_between (G := G) (S := (C : Set V)) (U := {c₁}) (W := {c₂})
          ⟨R₀, hR₀w, hR₀C, hR₀ne, by simpa using hR₀h, by simpa using hR₀l⟩
      have hRw := isWalkList_of_isInducedList hRind
      have hRsubC : R.toFinset ⊆ C := fun v hv => hRC v (List.mem_toFinset.mp hv)
      have hRdisjB : Disjoint R.toFinset B := Finset.disjoint_of_subset_left hRsubC hCB
      have hRdisjL : Disjoint R.toFinset L.toFinset := Finset.disjoint_of_subset_left hRsubC hCL
      have hRh' : R.head hRne = c₁ := by simpa using hRh
      have hRl' : R.getLast hRne = c₂ := by simpa using hRl
      have hBR_conn := isKConnected_two_union_ear hBk hRw hRind.1 hRdisjB hb₁B hb₂B hbne
        (by rw [hRh']; exact hbc₁) (by rw [hRl']; exact hbc₂)
      have hdisj' : Disjoint (B ∪ R.toFinset) L.toFinset :=
        Finset.disjoint_union_left.mpr ⟨hBL, hRdisjL⟩
      have hle := hBmax (B ∪ R.toFinset) ⟨hBR_conn, L, hL, hdisj'⟩
      have hRne_fin : R.toFinset.Nonempty := ⟨R.head hRne, List.mem_toFinset.mpr (List.head_mem hRne)⟩
      have hgt_card : B.card < (B ∪ R.toFinset).card := by
        rw [Finset.card_union_of_disjoint hRdisjB.symm]
        have := Finset.card_pos.mpr hRne_fin
        omega
      omega
  obtain ⟨Lstar, hLstar, hLstar_eq⟩ :=
    exists_spanning_induced_list hG_m hB_card_ge A.card A le_rfl hAB x y hxA hyA hxy
      hbound hmiracle ⟨L₀, hL₀, hL₀A⟩
  obtain ⟨p, hp_ind, hp_supp⟩ := exists_isInducedPath_of_isInducedList hLstar
  refine ⟨p, hp_ind, ?_⟩
  have hset_eq : ∀ v : V, v ∈ (B : Set V) ↔ v ∉ p.support := by
    intro v
    rw [hp_supp, ← List.mem_toFinset, hLstar_eq]
    simp [A]
  let iso : SimpleGraph.Iso (G.induce (B : Set V)) (G.induce {v : V | v ∉ p.support}) := {
    toEquiv := {
      toFun := fun u => ⟨u.1, (hset_eq u.1).mp u.2⟩
      invFun := fun u => ⟨u.1, (hset_eq u.1).mpr u.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
    }
    map_rel_iff' := by intro _ _; rfl
  }
  exact isKConnected_imp_iso' iso hBk

end Connectivity

end OMA.LovaszH1

theorem OMA.solution : OMA.R_opg_lovasz_path_removal_conjecture_R1.H1 :=
  ⟨fun k => k + 3, fun _k hk1 hk2 _n _G hG _x _y hxy =>
    OMA.LovaszH1.lovasz_low_connectivity hk1 hk2 hG hxy⟩
