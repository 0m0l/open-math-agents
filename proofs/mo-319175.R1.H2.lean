import OMAReductions.R_mo_319175_R1
import Mathlib

/-!
# Planar grid duality between nearest-neighbour paths and infinite king-move clusters

This file proves `OMA.R_mo_319175_R1.H2`. If every simple 4-neighbour path of length `l ≥ l₀`
inside `[-l, l]²` intersects `G ⊆ ℤ × ℤ`, then `G` contains an infinite 8-connected component,
and König's infinity lemma extracts an infinite injective king-move path inside `G`.
To establish the existence of an infinite 8-connected component, we assume every 8-component of
`G` near the origin is finite, form the finite 8-connected hull `V` whose complement `W` is
4-connected, and show via a directed boundary-arc bijection and discrete winding sum that the
outer 8-boundary `∂₈ V ⊆ Gᶜ` connects all four extreme points of `∂₈ V`, yielding a simple
4-neighbour path in `Gᶜ` violating the hypothesis.
-/

namespace OMA.P_mo_319175_R1_H2

private abbrev Pt := ℤ × ℤ

private def Adj4 (p q : Pt) : Prop :=
  |q.1 - p.1| + |q.2 - p.2| = 1

private def Adj8 (p q : Pt) : Prop :=
  |q.1 - p.1| ≤ 1 ∧ |q.2 - p.2| ≤ 1 ∧ p ≠ q

private lemma adj4_symm {p q : Pt} (h : Adj4 p q) : Adj4 q p := by
  unfold Adj4 at h ⊢
  rw [← abs_neg (p.1 - q.1), neg_sub, ← abs_neg (p.2 - q.2), neg_sub]
  exact h

private lemma adj8_symm {p q : Pt} (h : Adj8 p q) : Adj8 q p := by
  refine ⟨?_, ?_, h.2.2.symm⟩
  · rw [← abs_neg (p.1 - q.1), neg_sub]; exact h.1
  · rw [← abs_neg (p.2 - q.2), neg_sub]; exact h.2.1

private lemma adj4_imp_adj8 {p q : Pt} (h : Adj4 p q) : Adj8 p q := by
  unfold Adj4 at h
  have h1 : 0 ≤ |q.1 - p.1| := abs_nonneg _
  have h2 : 0 ≤ |q.2 - p.2| := abs_nonneg _
  refine ⟨by linarith, by linarith, ?_⟩
  intro heq
  subst heq
  simp at h

private def Reach4 (S : Set Pt) (p q : Pt) : Prop :=
  p ∈ S ∧ Relation.ReflTransGen (fun a b => b ∈ S ∧ Adj4 a b) p q

private def Reach8 (S : Set Pt) (p q : Pt) : Prop :=
  p ∈ S ∧ Relation.ReflTransGen (fun a b => b ∈ S ∧ Adj8 a b) p q

private lemma reach4_refl {S : Set Pt} {p : Pt} (hp : p ∈ S) : Reach4 S p p :=
  ⟨hp, Relation.ReflTransGen.refl⟩

private lemma reach4_mem_right {S : Set Pt} {p q : Pt} (h : Reach4 S p q) : q ∈ S := by
  rcases h with ⟨hp, hr⟩
  induction hr with
  | refl => exact hp
  | tail _ hstep _ => exact hstep.1

private lemma reach4_trans {S : Set Pt} {p q r : Pt}
    (h1 : Reach4 S p q) (h2 : Reach4 S q r) : Reach4 S p r :=
  ⟨h1.1, h1.2.trans h2.2⟩

private lemma reach4_symm {S : Set Pt} {p q : Pt} (h : Reach4 S p q) : Reach4 S q p := by
  rcases h with ⟨hp, hr⟩
  induction hr with
  | refl => exact ⟨hp, Relation.ReflTransGen.refl⟩
  | @tail b c hpb hbc ih =>
    have hb : b ∈ S := reach4_mem_right ⟨hp, hpb⟩
    exact ⟨hbc.1, Relation.ReflTransGen.head ⟨hb, adj4_symm hbc.2⟩ ih.2⟩

private lemma reach4_mono {S T : Set Pt} (hST : S ⊆ T) {p q : Pt}
    (h : Reach4 S p q) : Reach4 T p q := by
  rcases h with ⟨hp, hr⟩
  refine ⟨hST hp, ?_⟩
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail ⟨hST hab.1, hab.2⟩

private lemma reach8_refl {S : Set Pt} {p : Pt} (hp : p ∈ S) : Reach8 S p p :=
  ⟨hp, Relation.ReflTransGen.refl⟩

private lemma reach8_mem_right {S : Set Pt} {p q : Pt} (h : Reach8 S p q) : q ∈ S := by
  rcases h with ⟨hp, hr⟩
  induction hr with
  | refl => exact hp
  | tail _ hstep _ => exact hstep.1

private lemma reach8_trans {S : Set Pt} {p q r : Pt}
    (h1 : Reach8 S p q) (h2 : Reach8 S q r) : Reach8 S p r :=
  ⟨h1.1, h1.2.trans h2.2⟩

private lemma reach8_symm {S : Set Pt} {p q : Pt} (h : Reach8 S p q) : Reach8 S q p := by
  rcases h with ⟨hp, hr⟩
  induction hr with
  | refl => exact ⟨hp, Relation.ReflTransGen.refl⟩
  | @tail b c hpb hbc ih =>
    have hb : b ∈ S := reach8_mem_right ⟨hp, hpb⟩
    exact ⟨hbc.1, Relation.ReflTransGen.head ⟨hb, adj8_symm hbc.2⟩ ih.2⟩

private lemma reach4_imp_reach8 {S : Set Pt} {p q : Pt} (h : Reach4 S p q) : Reach8 S p q := by
  rcases h with ⟨hp, hr⟩
  refine ⟨hp, ?_⟩
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail ⟨hab.1, adj4_imp_adj8 hab.2⟩

private lemma reach8_mono {S T : Set Pt} (hST : S ⊆ T) {p q : Pt}
    (h : Reach8 S p q) : Reach8 T p q := by
  rcases h with ⟨hp, hr⟩
  refine ⟨hST hp, ?_⟩
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail ⟨hST hab.1, hab.2⟩

private def neighbors8 (p : Pt) : Finset Pt :=
  ({(-1 : ℤ), 0, 1} ×ˢ ({(-1 : ℤ), 0, 1} : Finset ℤ)).image (fun d => (p.1 + d.1, p.2 + d.2))

private lemma mem_neighbors8_of_adj8 {p q : Pt} (h : Adj8 p q) : q ∈ neighbors8 p := by
  unfold neighbors8
  rw [Finset.mem_image]
  refine ⟨(q.1 - p.1, q.2 - p.2), ?_, by ext <;> simp⟩
  rw [Finset.mem_product]
  rcases h with ⟨h1, h2, _⟩
  rw [abs_le] at h1 h2
  constructor <;> (simp only [Finset.mem_insert, Finset.mem_singleton]; omega)

-- ============================================================================
-- PART 1: König's Infinity Lemma for an infinite 8-connected component
-- ============================================================================

private lemma reach8_avoid_start {S : Set Pt} {v q : Pt}
    (hr : Reach8 S v q) (hqv : q ≠ v) :
    ∃ w ∈ neighbors8 v, Adj8 v w ∧ Reach8 (S \ {v}) w q := by
  rcases hr with ⟨_, hrt⟩
  induction hrt with
  | refl => exact absurd rfl hqv
  | @tail b c hvb hbc ih =>
    by_cases hbv : b = v
    · subst hbv
      exact ⟨c, mem_neighbors8_of_adj8 hbc.2, hbc.2, reach8_refl ⟨hbc.1, hqv⟩⟩
    · obtain ⟨w, hw_mem, hvw, hwc⟩ := ih hbv
      refine ⟨w, hw_mem, hvw, reach8_trans hwc ⟨reach8_mem_right hwc, ?_⟩⟩
      exact Relation.ReflTransGen.single ⟨⟨hbc.1, hqv⟩, hbc.2⟩

private lemma exists_inf_king_path {G : Set Pt} {v₀ : Pt}
    (hinf : ({ q : Pt | Reach8 G v₀ q }).Infinite) :
    ∃ c : ℕ → Pt, Function.Injective c ∧ (∀ n, c n ∈ G) ∧
      ∀ n, |(c (n + 1)).1 - (c n).1| ≤ 1 ∧ |(c (n + 1)).2 - (c n).2| ≤ 1 := by
  let Good (avoid : Finset Pt) (v : Pt) : Prop :=
    v ∈ G ∧ v ∉ avoid ∧ ({ q : Pt | Reach8 (G \ (avoid : Set Pt)) v q }).Infinite
  have hstep : ∀ avoid v, Good avoid v →
      ∃ w, Adj8 v w ∧ Good (insert v avoid) w := by
    intro avoid v ⟨hvG, hvA, hvInf⟩
    let S : Set Pt := G \ (avoid : Set Pt)
    let S' : Set Pt := G \ ((insert v avoid : Finset Pt) : Set Pt)
    have hS'eq : S' = S \ {v} := by
      ext x
      simp [S, S']
      tauto
    have hsub : { q : Pt | Reach8 S v q } ⊆
        {v} ∪ ⋃ w ∈ (neighbors8 v : Set Pt), { q : Pt | Adj8 v w ∧ Reach8 S' w q } := by
      intro q hq
      by_cases hqv : q = v
      · exact Or.inl hqv
      · right
        obtain ⟨w, hw_mem, hvw, hwc⟩ := reach8_avoid_start hq hqv
        rw [← hS'eq] at hwc
        exact Set.mem_biUnion hw_mem ⟨hvw, hwc⟩
    have hunion_inf : (⋃ w ∈ (neighbors8 v : Set Pt), { q : Pt | Adj8 v w ∧ Reach8 S' w q }).Infinite := by
      intro hfin
      exact hvInf ((Set.finite_singleton v).union hfin |>.subset hsub)
    have hex : ∃ w ∈ (neighbors8 v : Set Pt), ({ q : Pt | Adj8 v w ∧ Reach8 S' w q }).Infinite := by
      by_contra hall
      push Not at hall
      exact hunion_inf ((neighbors8 v).finite_toSet.biUnion fun w hw => hall w hw)
    obtain ⟨w, _, hwInf⟩ := hex
    obtain ⟨q₀, hvw, hreach⟩ := hwInf.nonempty
    have hwS' : w ∈ S' := hreach.1
    refine ⟨w, hvw, hwS'.1, ?_, ?_⟩
    · simpa [S'] using hwS'.2
    · exact hwInf.mono (fun _ h => h.2)
  have h0 : Good ∅ v₀ := by
    have hv₀ : v₀ ∈ G := (hinf.nonempty.choose_spec).1
    refine ⟨hv₀, by simp, ?_⟩
    simpa using hinf
  let build : ℕ → { p : Finset Pt × Pt // Good p.1 p.2 } :=
    Nat.rec ⟨(∅, v₀), h0⟩ fun _ prev =>
      let h := hstep prev.1.1 prev.1.2 prev.2
      ⟨(insert prev.1.2 prev.1.1, Classical.choose h), (Classical.choose_spec h).2⟩
  let c : ℕ → Pt := fun n => (build n).1.2
  have hmem_avoid : ∀ n m, m < n → c m ∈ (build n).1.1 := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      intro m hm
      show c m ∈ insert (c n) (build n).1.1
      rw [Finset.mem_insert]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact Or.inr (ih m hlt)
      · exact Or.inl rfl
  refine ⟨c, ?_, fun n => (build n).2.1, ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : c j ∈ (build j).1.1 := hij ▸ hmem_avoid j i hlt
      exact (build j).2.2.1 hm
    · have hm : c i ∈ (build i).1.1 := hij.symm ▸ hmem_avoid i j hgt
      exact (build i).2.2.1 hm
  · intro n
    have hadj : Adj8 (c n) (c (n + 1)) :=
      (Classical.choose_spec (hstep (build n).1.1 (build n).1.2 (build n).2)).1
    exact ⟨hadj.1, hadj.2.1⟩

-- ============================================================================
-- PART 2: Shortest (injective) 4-neighbour path extraction
-- ============================================================================

private def IsPath4 (S : Set Pt) (L : List Pt) (p q : Pt) : Prop :=
  ∃ hne : L ≠ [], L.head hne = p ∧ L.getLast hne = q ∧
    (∀ x ∈ L, x ∈ S) ∧
    ∀ i : ℕ, (hi : i + 1 < L.length) → Adj4 (L[i]'(by omega)) (L[i + 1]'hi)

private lemma exists_path4_of_reach4 {S : Set Pt} {p q : Pt} (h : Reach4 S p q) :
    ∃ L : List Pt, IsPath4 S L p q := by
  rcases h with ⟨hp, hr⟩
  induction hr with
  | refl =>
    refine ⟨[p], List.cons_ne_nil _ _, rfl, rfl, by simpa using hp, ?_⟩
    intro i hi; simp at hi
  | @tail b c hpb hbc ih =>
    obtain ⟨L, hne, hhead, hlast, hmem, hadj⟩ := ih
    refine ⟨L ++ [c], by simp, ?_, ?_, ?_, ?_⟩
    · rw [List.head_append_of_ne_nil hne]; exact hhead
    · simp
    · intro x hx
      rcases List.mem_append.mp hx with hxL | hxc
      · exact hmem x hxL
      · simp at hxc; subst hxc; exact hbc.1
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < L.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact hadj i hlt
      · have hi_eq : i + 1 = L.length := by omega
        have hi_lt : i < L.length := by omega
        rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)]
        have hlast_eq : L[i]'hi_lt = L.getLast hne := by
          rw [List.getLast_eq_getElem]
          congr 1; omega
        rw [hlast_eq, hlast]
        have hidx : i + 1 - L.length = 0 := by omega
        simp only [hidx, List.getElem_cons_zero]
        exact hbc.2

private lemma exists_simple_path4_of_reach4 {S : Set Pt} {p q : Pt} (h : Reach4 S p q) :
    ∃ (l : ℕ) (b : ℕ → Pt),
      1 ≤ l ∧ b 0 = p ∧ b (l - 1) = q ∧
      Set.InjOn b (Set.Iio l) ∧
      (∀ j < l, b j ∈ S) ∧
      (∀ j, j + 1 < l → Adj4 (b j) (b (j + 1))) := by
  classical
  have hex : ∃ n : ℕ, ∃ L : List Pt, L.length = n ∧ IsPath4 S L p q := by
    obtain ⟨L, hL⟩ := exists_path4_of_reach4 h
    exact ⟨L.length, L, rfl, hL⟩
  let nmin := Nat.find hex
  obtain ⟨L, hLlen, hne, hhead, hlast, hmem, hadj⟩ := Nat.find_spec hex
  have hmin : ∀ L' : List Pt, IsPath4 S L' p q → L.length ≤ L'.length := by
    intro L' hL'
    rw [hLlen]
    exact Nat.find_min' hex ⟨L', rfl, hL'⟩
  have hnodup : ∀ i j : ℕ, (hi : i < L.length) → (hj : j < L.length) →
      L[i]'hi = L[j]'hj → i = j := by
    intro i j hi hj heq
    by_contra hne_ij
    wlog hlt : i < j generalizing i j hi hj heq hne_ij
    · exact this j i hj hi heq.symm (Ne.symm hne_ij) (by omega)
    let L' := L.take i ++ L.drop j
    have hL'len : L'.length = i + (L.length - j) := by
      simp [L', List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_of_lt hi)]
    have hL'lt : L'.length < L.length := by omega
    have hL'ne : L' ≠ [] := by
      intro h0
      have : L'.length = 0 := by simp [h0]
      omega
    have hL'head : L'.head hL'ne = p := by
      rw [List.head_eq_getElem]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [L', List.take_zero, List.nil_append, List.getElem_drop, Nat.add_zero]
        rw [← heq, ← List.head_eq_getElem hne, hhead]
      · simp only [L']
        rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
        rw [← List.head_eq_getElem hne, hhead]
    have hL'last : L'.getLast hL'ne = q := by
      have hdrop_ne : L.drop j ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp at this
        omega
      have h1 : L'.getLast hL'ne = (L.drop j).getLast hdrop_ne :=
        List.getLast_append_of_ne_nil _ hdrop_ne
      rw [h1, List.getLast_drop hdrop_ne]
      exact hlast
    have hL'mem : ∀ x ∈ L', x ∈ S := by
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hmem x (List.mem_of_mem_take hx1)
      · exact hmem x (List.mem_of_mem_drop hx2)
    have hL'adj : ∀ k : ℕ, (hk : k + 1 < L'.length) → Adj4 (L'[k]'(by omega)) (L'[k + 1]'hk) := by
      intro k hk
      have htake_len : (L.take i).length = i := by
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
      simp only [L']
      by_cases hk1 : k + 1 < i
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_take, List.getElem_take]
        exact hadj k (by omega)
      · by_cases hk2 : k < i
        · have hkeq : k + 1 = i := by omega
          rw [List.getElem_append_left (by omega), List.getElem_take,
              List.getElem_append_right (by omega), List.getElem_drop]
          have hidx : k + 1 - (L.take i).length = 0 := by omega
          simp only [hidx, Nat.add_zero]
          rw [← heq]
          have hget : L[i]'hi = L[k + 1]'(by omega) := by congr 1; exact hkeq.symm
          rw [hget]
          exact hadj k (by omega)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_drop, List.getElem_drop]
          have hidx1 : j + (k + 1 - (L.take i).length) = (j + (k - (L.take i).length)) + 1 := by omega
          simp only [hidx1]
          exact hadj (j + (k - (L.take i).length)) (by omega)
    have hle := hmin L' ⟨hL'ne, hL'head, hL'last, hL'mem, hL'adj⟩
    omega
  let b : ℕ → Pt := fun j => if h : j < L.length then L[j]'h else q
  have hLpos : 1 ≤ L.length := List.length_pos_iff.mpr hne
  refine ⟨L.length, b, hLpos, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [b, dif_pos (show 0 < L.length by omega)]
    rw [← List.head_eq_getElem hne, hhead]
  · simp only [b, dif_pos (show L.length - 1 < L.length by omega)]
    rw [← List.getLast_eq_getElem hne, hlast]
  · intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    simp only [b, dif_pos hi, dif_pos hj] at hij
    exact hnodup i j hi hj hij
  · intro j hj
    simp only [b, dif_pos hj]
    exact hmem _ (List.getElem_mem hj)
  · intro j hj
    simp only [b, dif_pos (show j < L.length by omega), dif_pos hj]
    exact hadj j hj

private lemma path4_coord_dist {b : ℕ → Pt} {l : ℕ}
    (hadj : ∀ j, j + 1 < l → Adj4 (b j) (b (j + 1))) :
    ∀ k < l, |(b k).1 - (b 0).1| ≤ k ∧ |(b k).2 - (b 0).2| ≤ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hstep := hadj k hk
    unfold Adj4 at hstep
    have ha1 : |(b (k + 1)).1 - (b k).1| ≤ 1 := by linarith [abs_nonneg ((b (k + 1)).2 - (b k).2)]
    have ha2 : |(b (k + 1)).2 - (b k).2| ≤ 1 := by linarith [abs_nonneg ((b (k + 1)).1 - (b k).1)]
    have ht1 : |(b (k + 1)).1 - (b 0).1| ≤ |(b (k + 1)).1 - (b k).1| + |(b k).1 - (b 0).1| := by
      have := abs_add_le ((b (k + 1)).1 - (b k).1) ((b k).1 - (b 0).1)
      simpa [sub_add_sub_cancel] using this
    have ht2 : |(b (k + 1)).2 - (b 0).2| ≤ |(b (k + 1)).2 - (b k).2| + |(b k).2 - (b 0).2| := by
      have := abs_add_le ((b (k + 1)).2 - (b k).2) ((b k).2 - (b 0).2)
      simpa [sub_add_sub_cancel] using this
    push_cast
    exact ⟨by linarith, by linarith⟩

-- ============================================================================
-- PART 3: Directed boundary arcs, bijection, discrete winding, single orbit
-- ============================================================================

private abbrev Dir := Fin 4

private def dirVec : Dir → Pt
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (-1, 0)
  | ⟨3, _⟩ => (0, -1)

private def stepPt (p : Pt) (d : Dir) : Pt :=
  (p.1 + (dirVec d).1, p.2 + (dirVec d).2)

private def rotL : Dir → Dir
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨0, by omega⟩

private def rotR : Dir → Dir
  | ⟨0, _⟩ => ⟨3, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩

private def oppDir : Dir → Dir
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨3, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩
  | ⟨3, _⟩ => ⟨1, by omega⟩

private def tailCorner (p : Pt) : Dir → Pt
  | ⟨0, _⟩ => (p.1 + 1, p.2)
  | ⟨1, _⟩ => (p.1 + 1, p.2 + 1)
  | ⟨2, _⟩ => (p.1, p.2 + 1)
  | ⟨3, _⟩ => (p.1, p.2)

private def headCorner (p : Pt) : Dir → Pt
  | ⟨0, _⟩ => (p.1 + 1, p.2 + 1)
  | ⟨1, _⟩ => (p.1, p.2 + 1)
  | ⟨2, _⟩ => (p.1, p.2)
  | ⟨3, _⟩ => (p.1 + 1, p.2)

private lemma stepPt_adj4 (p : Pt) (d : Dir) : Adj4 p (stepPt p d) := by
  fin_cases d <;> simp [Adj4, stepPt, dirVec]

private lemma stepPt_oppDir (p : Pt) (d : Dir) : stepPt (stepPt p d) (oppDir d) = p := by
  fin_cases d <;> ext <;> simp [stepPt, dirVec, oppDir]

private def nextArc (V : Finset Pt) (e : Pt × Dir) : Pt × Dir :=
  let a := stepPt e.1 (rotL e.2)
  let b := stepPt a e.2
  if b ∈ V then (b, rotR e.2)
  else if a ∈ V then (a, e.2)
  else (e.1, rotL e.2)

private def prevArc (V : Finset Pt) (e : Pt × Dir) : Pt × Dir :=
  let a := stepPt e.1 (rotR e.2)
  let b := stepPt a e.2
  if b ∈ V then (b, rotL e.2)
  else if a ∈ V then (a, e.2)
  else (e.1, rotR e.2)

private def arcSet (V : Finset Pt) : Finset (Pt × Dir) :=
  (V ×ˢ (Finset.univ : Finset Dir)).filter (fun e => stepPt e.1 e.2 ∉ V)

private lemma mem_arcSet {V : Finset Pt} {e : Pt × Dir} :
    e ∈ arcSet V ↔ e.1 ∈ V ∧ stepPt e.1 e.2 ∉ V := by
  simp [arcSet]

private lemma nextArc_mem {V : Finset Pt} {e : Pt × Dir} (he : e ∈ arcSet V) :
    nextArc V e ∈ arcSet V := by
  rcases e with ⟨v, d⟩
  rw [mem_arcSet] at he ⊢
  rcases he with ⟨hv, hw⟩
  unfold nextArc
  dsimp only
  split_ifs with hb ha
  · refine ⟨hb, ?_⟩
    have heq : stepPt (stepPt (stepPt v (rotL d)) d) (rotR d) = stepPt v d := by
      fin_cases d <;> ext <;> simp [stepPt, dirVec, rotL, rotR]
    rw [heq]; exact hw
  · exact ⟨ha, hb⟩
  · exact ⟨hv, ha⟩

private lemma prevArc_mem {V : Finset Pt} {e : Pt × Dir} (he : e ∈ arcSet V) :
    prevArc V e ∈ arcSet V := by
  rcases e with ⟨v, d⟩
  rw [mem_arcSet] at he ⊢
  rcases he with ⟨hv, hw⟩
  unfold prevArc
  dsimp only
  split_ifs with hb ha
  · refine ⟨hb, ?_⟩
    have heq : stepPt (stepPt (stepPt v (rotR d)) d) (rotL d) = stepPt v d := by
      fin_cases d <;> ext <;> simp [stepPt, dirVec, rotL, rotR]
    rw [heq]; exact hw
  · exact ⟨ha, hb⟩
  · exact ⟨hv, ha⟩

private lemma prevArc_nextArc {V : Finset Pt} {e : Pt × Dir} (he : e ∈ arcSet V) :
    prevArc V (nextArc V e) = e := by
  rcases e with ⟨⟨vx, vy⟩, d⟩
  rw [mem_arcSet] at he
  rcases he with ⟨hv, hw⟩
  unfold nextArc
  dsimp only
  split_ifs with hb ha
  · unfold prevArc
    fin_cases d <;> simp [stepPt, dirVec, rotL, rotR, add_assoc] at hv hw hb ⊢ <;>
      simp [hv]
  · unfold prevArc
    fin_cases d <;> simp [stepPt, dirVec, rotL, rotR, add_assoc] at hv hw hb ha ⊢ <;>
      simp [hv, hw]
  · unfold prevArc
    fin_cases d <;> simp [stepPt, dirVec, rotL, rotR] at hv hw hb ha ⊢ <;>
      simp [hw, hb]

private lemma nextArc_prevArc {V : Finset Pt} {e : Pt × Dir} (he : e ∈ arcSet V) :
    nextArc V (prevArc V e) = e := by
  rcases e with ⟨⟨vx, vy⟩, d⟩
  rw [mem_arcSet] at he
  rcases he with ⟨hv, hw⟩
  unfold prevArc
  dsimp only
  split_ifs with hb ha
  · unfold nextArc
    fin_cases d <;> simp [stepPt, dirVec, rotL, rotR, add_assoc] at hv hw hb ⊢ <;>
      simp [hv]
  · unfold nextArc
    fin_cases d <;> simp [stepPt, dirVec, rotL, rotR, add_assoc] at hv hw hb ha ⊢ <;>
      simp [hv, hw]
  · unfold nextArc
    fin_cases d <;> simp [stepPt, dirVec, rotL, rotR] at hv hw hb ha ⊢ <;>
      simp [hw, hb]

private lemma tailCorner_nextArc (V : Finset Pt) (e : Pt × Dir) :
    tailCorner (nextArc V e).1 (nextArc V e).2 = headCorner e.1 e.2 := by
  rcases e with ⟨v, d⟩
  unfold nextArc
  dsimp only
  split_ifs <;> (fin_cases d <;> ext <;> simp [tailCorner, headCorner, stepPt, dirVec, rotL, rotR])

private def rayContrib (x y : ℤ) (e : Pt × Dir) : ℤ :=
  if e.2 = ⟨0, by omega⟩ ∧ e.1.2 = y ∧ x ≤ e.1.1 then 1
  else if e.2 = ⟨2, by omega⟩ ∧ e.1.2 = y ∧ x < e.1.1 then -1
  else 0

private def inRayCorner (x y : ℤ) (c : Pt) : ℤ :=
  if c.2 = y + 1 ∧ x + 1 ≤ c.1 then 1 else 0

private def wind (O : Finset (Pt × Dir)) (x y : ℤ) : ℤ :=
  ∑ e ∈ O, rayContrib x y e

private lemma corner_diff_eq (x y : ℤ) (e : Pt × Dir) :
    inRayCorner x y (headCorner e.1 e.2) - inRayCorner x y (tailCorner e.1 e.2) =
      rayContrib x y e - rayContrib x (y + 1) e -
        (if e = ((x, y), ⟨1, by omega⟩) then 1 else 0) +
        (if e = ((x, y + 1), ⟨3, by omega⟩) then 1 else 0) := by
  rcases e with ⟨⟨u, v⟩, d⟩
  fin_cases d <;>
    simp [inRayCorner, headCorner, tailCorner, rayContrib] <;>
    split_ifs <;> omega

private lemma ray_horiz_diff (x y : ℤ) (e : Pt × Dir) :
    rayContrib x y e - rayContrib (x + 1) y e =
      (if e = ((x, y), ⟨0, by omega⟩) then 1 else 0) -
        (if e = ((x + 1, y), ⟨2, by omega⟩) then 1 else 0) := by
  rcases e with ⟨⟨u, v⟩, d⟩
  fin_cases d <;>
    simp [rayContrib] <;>
    split_ifs <;> omega

private lemma wind_horiz_step (O : Finset (Pt × Dir)) (x y : ℤ) :
    wind O x y - wind O (x + 1) y =
      (if ((x, y), ⟨0, by omega⟩) ∈ O then 1 else 0) -
        (if ((x + 1, y), ⟨2, by omega⟩) ∈ O then 1 else 0) := by
  unfold wind
  rw [← Finset.sum_sub_distrib]
  have h1 : ∑ e ∈ O, (rayContrib x y e - rayContrib (x + 1) y e) =
      ∑ e ∈ O, ((if e = ((x, y), ⟨0, by omega⟩) then (1 : ℤ) else 0) -
        (if e = ((x + 1, y), ⟨2, by omega⟩) then 1 else 0)) :=
    Finset.sum_congr rfl fun e _ => ray_horiz_diff x y e
  rw [h1, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq']

private lemma wind_vert_step {V : Finset Pt} {O : Finset (Pt × Dir)}
    (hOsub : O ⊆ arcSet V) (hOclosed : ∀ e ∈ O, nextArc V e ∈ O) (x y : ℤ) :
    wind O x y - wind O x (y + 1) =
      (if ((x, y), ⟨1, by omega⟩) ∈ O then 1 else 0) -
        (if ((x, y + 1), ⟨3, by omega⟩) ∈ O then 1 else 0) := by
  have hbij : ∑ e ∈ O, inRayCorner x y (headCorner e.1 e.2) =
      ∑ e ∈ O, inRayCorner x y (tailCorner e.1 e.2) := by
    apply Finset.sum_bij (fun e _ => nextArc V e)
    · intro e he; exact hOclosed e he
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := prevArc_nextArc (hOsub he₁)
      have h2 := prevArc_nextArc (hOsub he₂)
      rw [← h1, ← h2, heq]
    · intro e he
      have hinj : Function.Injective (fun a : O => (⟨nextArc V a.1, hOclosed a.1 a.2⟩ : O)) := by
        intro a b hab
        ext1
        have h1 := prevArc_nextArc (hOsub a.2)
        have h2 := prevArc_nextArc (hOsub b.2)
        have heq : nextArc V a.1 = nextArc V b.1 := congrArg Subtype.val hab
        rw [← h1, ← h2, heq]
      have hsurj := Finite.injective_iff_surjective.mp hinj
      obtain ⟨⟨a, ha⟩, haeq⟩ := hsurj ⟨e, he⟩
      exact ⟨a, ha, congrArg Subtype.val haeq⟩
    · intro e _
      rw [tailCorner_nextArc]
  have hsum0 : ∑ e ∈ O, (inRayCorner x y (headCorner e.1 e.2) -
      inRayCorner x y (tailCorner e.1 e.2)) = 0 := by
    rw [Finset.sum_sub_distrib, hbij, sub_self]
  have hsum1 : ∑ e ∈ O, (inRayCorner x y (headCorner e.1 e.2) -
      inRayCorner x y (tailCorner e.1 e.2)) =
      wind O x y - wind O x (y + 1) -
        (if ((x, y), ⟨1, by omega⟩) ∈ O then 1 else 0) +
        (if ((x, y + 1), ⟨3, by omega⟩) ∈ O then 1 else 0) := by
    trans ∑ e ∈ O, (rayContrib x y e - rayContrib x (y + 1) e -
        (if e = ((x, y), ⟨1, by omega⟩) then 1 else 0) +
        (if e = ((x, y + 1), ⟨3, by omega⟩) then 1 else 0))
    · exact Finset.sum_congr rfl fun e _ => corner_diff_eq x y e
    · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', wind]
  linarith

private lemma wind_stepPt {V : Finset Pt} {O : Finset (Pt × Dir)}
    (hOsub : O ⊆ arcSet V) (hOclosed : ∀ e ∈ O, nextArc V e ∈ O) (p : Pt) (d : Dir) :
    wind O p.1 p.2 - wind O (stepPt p d).1 (stepPt p d).2 =
      (if (p, d) ∈ O then 1 else 0) - (if (stepPt p d, oppDir d) ∈ O then 1 else 0) := by
  rcases p with ⟨x, y⟩
  fin_cases d
  · simpa [stepPt, dirVec, oppDir] using wind_horiz_step O x y
  · simpa [stepPt, dirVec, oppDir] using wind_vert_step hOsub hOclosed x y
  · have h := wind_horiz_step O (x - 1) y
    have hx : x - 1 + 1 = x := by omega
    have hxm : x + -1 = x - 1 := by omega
    rw [hx] at h
    simp only [stepPt, dirVec, oppDir, add_zero, hxm]
    linarith
  · have h := wind_vert_step hOsub hOclosed x (y - 1)
    have hy : y - 1 + 1 = y := by omega
    have hym : y + -1 = y - 1 := by omega
    rw [hy] at h
    simp only [stepPt, dirVec, oppDir, add_zero, hym]
    linarith

private lemma adj4_iff_exists_dir (p q : Pt) :
    Adj4 p q ↔ ∃ d : Dir, q = stepPt p d := by
  constructor
  · intro h
    unfold Adj4 at h
    rcases p with ⟨px, py⟩
    rcases q with ⟨qx, qy⟩
    have hcases : (qx = px + 1 ∧ qy = py) ∨ (qx = px ∧ qy = py + 1) ∨
        (qx = px - 1 ∧ qy = py) ∨ (qx = px ∧ qy = py - 1) := by
      rcases abs_cases (qx - px) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases abs_cases (qy - py) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        (rw [h1, h3] at h; omega)
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨0, by omega⟩, by ext <;> simp [stepPt, dirVec]⟩
    · exact ⟨⟨1, by omega⟩, by ext <;> simp [stepPt, dirVec]⟩
    · exact ⟨⟨2, by omega⟩, by ext <;> simp [stepPt, dirVec] <;> omega⟩
    · exact ⟨⟨3, by omega⟩, by ext <;> simp [stepPt, dirVec] <;> omega⟩
  · rintro ⟨d, rfl⟩
    exact stepPt_adj4 p d

private lemma orbit_eq_arcSet {V : Finset Pt}
    (hV8 : ∀ p ∈ V, ∀ q ∈ V, Reach8 (V : Set Pt) p q)
    (hW4 : ∀ p ∉ V, ∀ q ∉ V, Reach4 (V : Set Pt)ᶜ p q)
    {e₀ : Pt × Dir} (he₀ : e₀ ∈ arcSet V) :
    let O := (Finset.range (arcSet V).card).image (fun t => (nextArc V)^[t] e₀)
    O = arcSet V := by
  intro O
  have hiter_mem : ∀ t : ℕ, (nextArc V)^[t] e₀ ∈ arcSet V := by
    intro t
    induction t with
    | zero => simpa using he₀
    | succ t ih => rw [Function.iterate_succ_apply']; exact nextArc_mem ih
  have hOsub : O ⊆ arcSet V := by
    intro e he
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
    exact hiter_mem t
  have hOclosed : ∀ e ∈ O, nextArc V e ∈ O := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    have htlt : t < (arcSet V).card := Finset.mem_range.mp ht
    rw [← Function.iterate_succ_apply' (nextArc V) t e₀]
    by_cases hlt : t + 1 < (arcSet V).card
    · exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr hlt, rfl⟩
    · have hmaps : ∀ i ∈ Finset.range ((arcSet V).card + 1),
          (nextArc V)^[i] e₀ ∈ arcSet V := fun i _ => hiter_mem i
      have hcard : (arcSet V).card < (Finset.range ((arcSet V).card + 1)).card := by simp
      obtain ⟨i, hi, j, hj, hij, heq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
      have hdiff : ∀ a b : ℕ, a < b → (nextArc V)^[a] e₀ = (nextArc V)^[b] e₀ →
          (nextArc V)^[b - a] e₀ = e₀ := by
        intro a
        induction a with
        | zero => intro b _ heq'; simpa using heq'.symm
        | succ a iha =>
          intro b hab heq'
          have h1 : (nextArc V)^[a] e₀ = (nextArc V)^[b - 1] e₀ := by
            have hpa := prevArc_nextArc (hiter_mem a)
            have hpb := prevArc_nextArc (hiter_mem (b - 1))
            rw [← hpa, ← hpb]
            congr 1
            have hb1 : (b - 1).succ = b := by omega
            rw [← Function.iterate_succ_apply' (nextArc V) a e₀,
                ← Function.iterate_succ_apply' (nextArc V) (b - 1) e₀, hb1]
            exact heq'
          have hsub : b - (a + 1) = (b - 1) - a := by omega
          rw [hsub]
          exact iha (b - 1) (by omega) h1
      have hper : ∃ p : ℕ, 0 < p ∧ p ≤ (arcSet V).card ∧ (nextArc V)^[p] e₀ = e₀ := by
        rcases lt_or_gt_of_ne hij with hlt' | hgt'
        · exact ⟨j - i, by omega, by simp at hi hj; omega, hdiff i j hlt' heq⟩
        · exact ⟨i - j, by omega, by simp at hi hj; omega, hdiff j i hgt' heq.symm⟩
      obtain ⟨p, hp0, hple, hpEq⟩ := hper
      have hmod : ∀ m : ℕ, (nextArc V)^[m] e₀ = (nextArc V)^[m % p] e₀ := by
        intro m
        have hmul : ∀ q : ℕ, (nextArc V)^[p * q] e₀ = e₀ := by
          intro q
          induction q with
          | zero => simp
          | succ q ihq => rw [Nat.mul_succ, Function.iterate_add_apply, hpEq, ihq]
        conv_lhs => rw [← Nat.div_add_mod m p, Nat.add_comm, Function.iterate_add_apply, hmul]
      rw [hmod (t + 1)]
      exact Finset.mem_image.mpr ⟨(t + 1) % p,
        Finset.mem_range.mpr (lt_of_lt_of_le (Nat.mod_lt _ hp0) hple), rfl⟩
  have he₀_O : e₀ ∈ O := by
    have hpos : 0 < (arcSet V).card := Finset.card_pos.mpr ⟨e₀, he₀⟩
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hpos, rfl⟩
  -- 1. wind O is 0 far to the right, and constant on W = Vᶜ
  have hM : ∃ M : ℤ, ∀ e ∈ O, e.1.1 < M := by
    by_cases hne : O.Nonempty
    · refine ⟨(O.image fun e => e.1.1).max' (hne.image _) + 1, fun e he => ?_⟩
      have := Finset.le_max' _ _ (Finset.mem_image_of_mem (fun e : Pt × Dir => e.1.1) he)
      omega
    · exact ⟨0, fun e he => absurd ⟨e, he⟩ hne⟩
  obtain ⟨M, hM⟩ := hM
  have hM' : ∃ M' : ℤ, M ≤ M' ∧ ∀ v ∈ V, v.1 < M' := by
    have hne : V.Nonempty := ⟨e₀.1, (mem_arcSet.mp he₀).1⟩
    let mx := (V.image Prod.fst).max' (hne.image _)
    refine ⟨max M (mx + 1), le_max_left _ _, fun v hv => ?_⟩
    have := Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst hv)
    omega
  obtain ⟨M', hMM', hVM'⟩ := hM'
  have hM'_notV : (M', 0) ∉ V := fun hv => (lt_irrefl M') (hVM' _ hv)
  have hwind_M' : wind O M' 0 = 0 := by
    unfold wind
    apply Finset.sum_eq_zero
    intro e he
    have hlt := lt_of_lt_of_le (hM e he) hMM'
    unfold rayContrib
    split_ifs <;> omega
  have hwind_W : ∀ w ∉ V, wind O w.1 w.2 = 0 := by
    intro w hw
    have hr := hW4 (M', 0) hM'_notV w hw
    rcases hr with ⟨_, hrt⟩
    have hconst : ∀ q, Relation.ReflTransGen (fun a b => b ∈ (V : Set Pt)ᶜ ∧ Adj4 a b) (M', 0) q →
        wind O q.1 q.2 = 0 := by
      intro q hq
      induction hq with
      | refl => exact hwind_M'
      | @tail a b hMa hab ih =>
        have haW : a ∉ V := by
          have := reach4_mem_right ⟨hM'_notV, hMa⟩
          exact this
        have hbW : b ∉ V := hab.1
        obtain ⟨d, rfl⟩ := (adj4_iff_exists_dir a b).mp hab.2
        have hstep := wind_stepPt hOsub hOclosed a d
        have h1 : (a, d) ∉ O := fun h => haW (mem_arcSet.mp (hOsub h)).1
        have h2 : (stepPt a d, oppDir d) ∉ O := fun h => hbW (mem_arcSet.mp (hOsub h)).1
        simp only [if_neg h1, if_neg h2, sub_self] at hstep
        linarith
    exact hconst w hrt
  -- 2. wind O is constant on V (using 8-connectedness of V)
  have hwind_adj8_V : ∀ u ∈ V, ∀ v ∈ V, Adj8 u v → wind O u.1 u.2 = wind O v.1 v.2 := by
    intro u hu v hv huv
    have h4 : ∀ a ∈ V, ∀ b ∈ V, Adj4 a b → wind O a.1 a.2 = wind O b.1 b.2 := by
      intro a ha b hb hab
      obtain ⟨d, rfl⟩ := (adj4_iff_exists_dir a b).mp hab
      have hstep := wind_stepPt hOsub hOclosed a d
      have h1 : (a, d) ∉ O := fun h => (mem_arcSet.mp (hOsub h)).2 hb
      have h2 : (stepPt a d, oppDir d) ∉ O := fun h => by
        have hnot := (mem_arcSet.mp (hOsub h)).2
        rw [stepPt_oppDir] at hnot
        exact hnot ha
      simp only [if_neg h1, if_neg h2, sub_self] at hstep
      linarith
    have hOprev : ∀ e ∈ O, prevArc V e ∈ O := by
      intro e he
      have hinj : Function.Injective (fun a : O => (⟨nextArc V a.1, hOclosed a.1 a.2⟩ : O)) := by
        intro a b hab; ext1
        have ha := prevArc_nextArc (hOsub a.2)
        have hb := prevArc_nextArc (hOsub b.2)
        have heq : nextArc V a.1 = nextArc V b.1 := congrArg Subtype.val hab
        rw [← ha, ← hb, heq]
      obtain ⟨⟨a, ha⟩, haeq⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨e, he⟩
      have haeq' : nextArc V a = e := congrArg Subtype.val haeq
      rw [← haeq', prevArc_nextArc (hOsub ha)]
      exact ha
    have hdiag : ∀ (a : Pt) (d : Dir), a ∈ V →
        stepPt (stepPt a (rotL d)) d ∈ V →
        wind O a.1 a.2 = wind O (stepPt (stepPt a (rotL d)) d).1 (stepPt (stepPt a (rotL d)) d).2 := by
      intro a d haV hbV
      let w := stepPt a d
      let b := stepPt (stepPt a (rotL d)) d
      have hbw : stepPt b (rotR d) = w := by
        fin_cases d <;> ext <;> simp [b, w, stepPt, dirVec, rotL, rotR]
      by_cases hwV : w ∈ V
      · have h1 : Adj4 a w := stepPt_adj4 a d
        have h2 : Adj4 w b := by
          rw [← hbw]; exact adj4_symm (stepPt_adj4 b (rotR d))
        exact (h4 a haV w hwV h1).trans (h4 w hwV b hbV h2)
      · have he1 : (a, d) ∈ arcSet V := mem_arcSet.mpr ⟨haV, hwV⟩
        have hnext : nextArc V (a, d) = (b, rotR d) := by
          unfold nextArc; dsimp only; exact if_pos hbV
        have hiff : (a, d) ∈ O ↔ (b, rotR d) ∈ O := by
          constructor
          · intro h; rw [← hnext]; exact hOclosed _ h
          · intro h
            have hprev := prevArc_nextArc he1
            rw [hnext] at hprev
            rw [← hprev]
            exact hOprev _ h
        have hs1 := wind_stepPt hOsub hOclosed a d
        have hs2 := wind_stepPt hOsub hOclosed b (rotR d)
        have h1not : (stepPt a d, oppDir d) ∉ O := fun h => hwV (mem_arcSet.mp (hOsub h)).1
        have h2not : (stepPt b (rotR d), oppDir (rotR d)) ∉ O := fun h => by
          have := (mem_arcSet.mp (hOsub h)).1
          rw [hbw] at this
          exact hwV this
        rw [if_neg h1not, sub_zero] at hs1
        rw [if_neg h2not, sub_zero, hbw] at hs2
        have hite : (if (a, d) ∈ O then (1 : ℤ) else 0) = if (b, rotR d) ∈ O then 1 else 0 := by
          by_cases h : (a, d) ∈ O
          · simp [h, hiff.mp h]
          · simp [h, mt hiff.mpr h]
        linarith
    rcases u with ⟨ux, uy⟩
    rcases v with ⟨vx, vy⟩
    rcases huv with ⟨h1, h2, hne⟩
    rw [abs_le] at h1 h2
    have hdx : vx = ux - 1 ∨ vx = ux ∨ vx = ux + 1 := by omega
    have hdy : vy = uy - 1 ∨ vy = uy ∨ vy = uy + 1 := by omega
    rcases hdx with rfl | rfl | rfl <;> rcases hdy with rfl | rfl | rfl
    · have heq : stepPt (stepPt (ux, uy) (rotL ⟨2, by omega⟩)) ⟨2, by omega⟩ = (ux - 1, uy - 1) := by
        ext <;> simp [stepPt, dirVec, rotL] <;> omega
      have h := hdiag (ux, uy) ⟨2, by omega⟩ hu (heq.symm ▸ hv)
      rw [heq] at h; exact h
    · exact h4 _ hu _ hv (by simp [Adj4])
    · have heq : stepPt (stepPt (ux, uy) (rotL ⟨1, by omega⟩)) ⟨1, by omega⟩ = (ux - 1, uy + 1) := by
        ext <;> simp [stepPt, dirVec, rotL] <;> omega
      have h := hdiag (ux, uy) ⟨1, by omega⟩ hu (heq.symm ▸ hv)
      rw [heq] at h; exact h
    · exact h4 _ hu _ hv (by simp [Adj4])
    · exact absurd rfl hne
    · exact h4 _ hu _ hv (by simp [Adj4])
    · have heq : stepPt (stepPt (ux, uy) (rotL ⟨3, by omega⟩)) ⟨3, by omega⟩ = (ux + 1, uy - 1) := by
        ext <;> simp [stepPt, dirVec, rotL] <;> omega
      have h := hdiag (ux, uy) ⟨3, by omega⟩ hu (heq.symm ▸ hv)
      rw [heq] at h; exact h
    · exact h4 _ hu _ hv (by simp [Adj4])
    · have heq : stepPt (stepPt (ux, uy) (rotL ⟨0, by omega⟩)) ⟨0, by omega⟩ = (ux + 1, uy + 1) := by
        ext <;> simp [stepPt, dirVec, rotL] <;> omega
      have h := hdiag (ux, uy) ⟨0, by omega⟩ hu (heq.symm ▸ hv)
      rw [heq] at h; exact h
  have hwind_e0 : wind O e₀.1.1 e₀.1.2 = 1 := by
    have hs := wind_stepPt hOsub hOclosed e₀.1 e₀.2
    have hw0 : wind O (stepPt e₀.1 e₀.2).1 (stepPt e₀.1 e₀.2).2 = 0 :=
      hwind_W _ (mem_arcSet.mp he₀).2
    have hnot : (stepPt e₀.1 e₀.2, oppDir e₀.2) ∉ O := fun h =>
      (mem_arcSet.mp he₀).2 (mem_arcSet.mp (hOsub h)).1
    rw [hw0, sub_zero, if_pos he₀_O, if_neg hnot, sub_zero] at hs
    exact hs
  have hwind_V : ∀ v ∈ V, wind O v.1 v.2 = 1 := by
    intro v hv
    have hr := hV8 e₀.1 (mem_arcSet.mp he₀).1 v hv
    rcases hr with ⟨_, hrt⟩
    clear hv
    induction hrt with
    | refl => exact hwind_e0
    | @tail a b hea hab ih =>
      have haV : a ∈ V := reach8_mem_right ⟨(mem_arcSet.mp he₀).1, hea⟩
      rw [← hwind_adj8_V a haV b hab.1 hab.2]
      exact ih
  apply Finset.Subset.antisymm hOsub
  intro e he
  rcases e with ⟨v, d⟩
  have hv : v ∈ V := (mem_arcSet.mp he).1
  have hw : stepPt v d ∉ V := (mem_arcSet.mp he).2
  have hs := wind_stepPt hOsub hOclosed v d
  have h1 : wind O v.1 v.2 = 1 := hwind_V v hv
  have h2 : wind O (stepPt v d).1 (stepPt v d).2 = 0 := hwind_W _ hw
  have hnot : (stepPt v d, oppDir d) ∉ O := fun h => hw (mem_arcSet.mp (hOsub h)).1
  rw [h1, h2, sub_zero, if_neg hnot, sub_zero] at hs
  by_contra hno
  rw [if_neg hno] at hs
  omega

private def bdry8 (V : Finset Pt) : Set Pt :=
  { p : Pt | p ∉ V ∧ ∃ q ∈ V, Adj8 p q }

private lemma nextArc_bdry8_reach4 {V : Finset Pt} {e : Pt × Dir} (he : e ∈ arcSet V) :
    Reach4 (bdry8 V) (stepPt e.1 e.2) (stepPt (nextArc V e).1 (nextArc V e).2) := by
  rcases e with ⟨v, d⟩
  have hv : v ∈ V := (mem_arcSet.mp he).1
  have hw : stepPt v d ∉ V := (mem_arcSet.mp he).2
  have hwB : stepPt v d ∈ bdry8 V := ⟨hw, v, hv, adj8_symm (adj4_imp_adj8 (stepPt_adj4 v d))⟩
  unfold nextArc
  dsimp only
  split_ifs with hb ha
  · have heq : stepPt (stepPt (stepPt v (rotL d)) d) (rotR d) = stepPt v d := by
      fin_cases d <;> ext <;> simp [stepPt, dirVec, rotL, rotR]
    rw [heq]
    exact reach4_refl hwB
  · have hbB : stepPt (stepPt v (rotL d)) d ∈ bdry8 V :=
      ⟨hb, stepPt v (rotL d), ha, adj8_symm (adj4_imp_adj8 (stepPt_adj4 _ d))⟩
    have hadj : Adj4 (stepPt v d) (stepPt (stepPt v (rotL d)) d) := by
      fin_cases d <;> simp [Adj4, stepPt, dirVec, rotL]
    exact ⟨hwB, Relation.ReflTransGen.single ⟨hbB, hadj⟩⟩
  · have haB : stepPt v (rotL d) ∈ bdry8 V :=
      ⟨ha, v, hv, adj8_symm (adj4_imp_adj8 (stepPt_adj4 v (rotL d)))⟩
    have hbB : stepPt (stepPt v (rotL d)) d ∈ bdry8 V := by
      refine ⟨hb, v, hv, ?_⟩
      fin_cases d <;> (simp [Adj8, stepPt, dirVec, rotL]; intro h; have := congrArg Prod.fst h; omega)
    have hadj1 : Adj4 (stepPt v d) (stepPt (stepPt v (rotL d)) d) := by
      fin_cases d <;> simp [Adj4, stepPt, dirVec, rotL]
    have hadj2 : Adj4 (stepPt (stepPt v (rotL d)) d) (stepPt v (rotL d)) := by
      fin_cases d <;> simp [Adj4, stepPt, dirVec, rotL]
    exact ⟨hwB, (Relation.ReflTransGen.single ⟨hbB, hadj1⟩).tail ⟨haB, hadj2⟩⟩

private lemma arcSet_bdry8_reach4 {V : Finset Pt}
    (hV8 : ∀ p ∈ V, ∀ q ∈ V, Reach8 (V : Set Pt) p q)
    (hW4 : ∀ p ∉ V, ∀ q ∉ V, Reach4 (V : Set Pt)ᶜ p q)
    {e₁ e₂ : Pt × Dir} (he₁ : e₁ ∈ arcSet V) (he₂ : e₂ ∈ arcSet V) :
    Reach4 (bdry8 V) (stepPt e₁.1 e₁.2) (stepPt e₂.1 e₂.2) := by
  have horb := orbit_eq_arcSet hV8 hW4 he₁
  have hmem : e₂ ∈ (Finset.range (arcSet V).card).image (fun t => (nextArc V)^[t] e₁) := by
    rw [horb]; exact he₂
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hmem
  clear horb hmem he₂ ht
  induction t with
  | zero =>
    simp only [Function.iterate_zero_apply]
    exact reach4_refl ⟨(mem_arcSet.mp he₁).2, e₁.1, (mem_arcSet.mp he₁).1,
      adj8_symm (adj4_imp_adj8 (stepPt_adj4 e₁.1 e₁.2))⟩
  | succ t ih =>
    have hiter : (nextArc V)^[t] e₁ ∈ arcSet V := by
      clear ih
      induction t with
      | zero => simpa using he₁
      | succ k ihk => rw [Function.iterate_succ_apply']; exact nextArc_mem ihk
    rw [Function.iterate_succ_apply']
    exact reach4_trans ih (nextArc_bdry8_reach4 hiter)

-- ============================================================================
-- PART 4: Straight-line 4-paths in outer box + main theorem
-- ============================================================================

private lemma straight_horiz_reach4 {S : Set Pt} {y x₁ x₂ : ℤ} (hx : x₁ ≤ x₂)
    (hS : ∀ x : ℤ, x₁ ≤ x → x ≤ x₂ → (x, y) ∈ S) :
    Reach4 S (x₁, y) (x₂, y) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hx)
  have hx2 : x₂ = x₁ + (k : ℤ) := by omega
  subst hx2
  clear hx hk
  induction k with
  | zero => simpa using reach4_refl (hS x₁ le_rfl (by omega))
  | succ k ih =>
    have h1 := ih (fun x h1 h2 => hS x h1 (by omega))
    have hmem : (x₁ + (k + 1 : ℕ), y) ∈ S := hS _ (by omega) le_rfl
    have hadj : Adj4 (x₁ + (k : ℤ), y) (x₁ + (k + 1 : ℕ), y) := by
      unfold Adj4; push_cast; simp
    exact ⟨h1.1, h1.2.tail ⟨hmem, hadj⟩⟩

private lemma straight_vert_reach4 {S : Set Pt} {x y₁ y₂ : ℤ} (hy : y₁ ≤ y₂)
    (hS : ∀ y : ℤ, y₁ ≤ y → y ≤ y₂ → (x, y) ∈ S) :
    Reach4 S (x, y₁) (x, y₂) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hy)
  have hy2 : y₂ = y₁ + (k : ℤ) := by omega
  subst hy2
  clear hy hk
  induction k with
  | zero => simpa using reach4_refl (hS y₁ le_rfl (by omega))
  | succ k ih =>
    have h1 := ih (fun y h1 h2 => hS y h1 (by omega))
    have hmem : (x, y₁ + (k + 1 : ℕ)) ∈ S := hS _ (by omega) le_rfl
    have hadj : Adj4 (x, y₁ + (k : ℤ)) (x, y₁ + (k + 1 : ℕ)) := by
      unfold Adj4; push_cast; simp
    exact ⟨h1.1, h1.2.tail ⟨hmem, hadj⟩⟩

private lemma outside_box_reach4 {K : Set Pt} {M : ℤ} (hM : 0 ≤ M)
    (hK : ∀ p ∈ K, |p.1| ≤ M ∧ |p.2| ≤ M) {p : Pt} (hp : M < |p.1| ∨ M < |p.2|) :
    Reach4 Kᶜ (M + 1, 0) p := by
  have hout : ∀ q : Pt, M < |q.1| ∨ M < |q.2| → q ∈ Kᶜ := by
    intro q hq hqK
    obtain ⟨h1, h2⟩ := hK q hqK
    rcases hq with h | h <;> omega
  have hsegH : ∀ x₁ x₂ y : ℤ, M < |y| → Reach4 Kᶜ (x₁, y) (x₂, y) := by
    intro x₁ x₂ y hy
    rcases le_total x₁ x₂ with hle | hle
    · exact straight_horiz_reach4 hle fun x _ _ => hout (x, y) (Or.inr hy)
    · exact reach4_symm (straight_horiz_reach4 hle fun x _ _ => hout (x, y) (Or.inr hy))
  have hsegV : ∀ x y₁ y₂ : ℤ, M < |x| → Reach4 Kᶜ (x, y₁) (x, y₂) := by
    intro x y₁ y₂ hx
    rcases le_total y₁ y₂ with hle | hle
    · exact straight_vert_reach4 hle fun y _ _ => hout (x, y) (Or.inl hx)
    · exact reach4_symm (straight_vert_reach4 hle fun y _ _ => hout (x, y) (Or.inl hx))
  have hM1 : M < |M + 1| := by rw [abs_of_nonneg (by omega)]; omega
  rcases p with ⟨x, y⟩
  rcases hp with hx | hy
  · rcases lt_or_ge x 0 with hxneg | hxpos
    · have hxn : M < |x| := hx
      have h1 := hsegV (M + 1) 0 (M + 1) hM1
      have h2 := hsegH (M + 1) x (M + 1) hM1
      have h3 := hsegV x (M + 1) y hxn
      exact reach4_trans (reach4_trans h1 h2) h3
    · have h1 := hsegH (M + 1) x (M + 1) hM1
      have h0 := hsegV (M + 1) 0 (M + 1) hM1
      have h2 := hsegV x (M + 1) y hx
      exact reach4_trans (reach4_trans h0 h1) h2
  · have h1 := hsegV (M + 1) 0 y hM1
    have h2 := hsegH (M + 1) x y hy
    exact reach4_trans h1 h2

private theorem H2_proof : OMA.R_mo_319175_R1.H2 := by
  classical
  intro G ⟨l₀, hl₀⟩
  let R : ℤ := (l₀ : ℤ) + 1
  let box (r : ℤ) : Finset Pt :=
    (Finset.Icc (-r) r) ×ˢ (Finset.Icc (-r) r)
  have hmem_box : ∀ r p, p ∈ box r ↔ |p.1| ≤ r ∧ |p.2| ≤ r := by
    intro r p
    simp only [box, Finset.mem_product, Finset.mem_Icc, abs_le]
  -- Claim: some point of G in box (R + 1) has an infinite 8-connected component in G
  have hex_inf : ∃ v₀ ∈ G, ({ q : Pt | Reach8 G v₀ q }).Infinite := by
    by_contra hno_inf
    push Not at hno_inf
    let K : Set Pt :=
      { p : Pt | |p.1| ≤ R ∧ |p.2| ≤ R } ∪
        ⋃ q ∈ (box (R + 1) : Set Pt), if q ∈ G then { p : Pt | Reach8 G q p } else ∅
    have hK_fin : K.Finite := by
      apply Set.Finite.union
      · have : { p : Pt | |p.1| ≤ R ∧ |p.2| ≤ R } = (box R : Set Pt) := by
          ext p; simp [hmem_box]
        rw [this]; exact (box R).finite_toSet
      · apply (box (R + 1)).finite_toSet.biUnion
        intro q _
        split_ifs with hqG
        · exact hno_inf q hqG
        · exact Set.finite_empty
    -- No point outside K that is 8-adjacent to K belongs to G
    have hK_G_closed : ∀ p ∉ K, ∀ q ∈ K, Adj8 p q → p ∉ G := by
      intro p hpK q hqK hpq hpG
      apply hpK
      rcases hqK with hqBox | hqU
      · right
        have hpBox : p ∈ (box (R + 1) : Set Pt) := by
          rw [Finset.mem_coe, hmem_box]
          rcases hpq with ⟨h1, h2, _⟩
          rcases hqBox with ⟨h3, h4⟩
          rw [abs_le] at h1 h2 h3 h4 ⊢
          rw [abs_le]
          omega
        refine Set.mem_biUnion hpBox ?_
        rw [if_pos hpG]
        exact reach8_refl hpG
      · rw [Set.mem_iUnion₂] at hqU
        rcases hqU with ⟨q₀, hq₀Box, hq₀⟩
        split_ifs at hq₀ with hq₀G
        · right
          refine Set.mem_biUnion hq₀Box ?_
          rw [if_pos hq₀G]
          exact reach8_trans hq₀ ⟨reach8_mem_right hq₀, Relation.ReflTransGen.single ⟨hpG, adj8_symm hpq⟩⟩
        · exact False.elim hq₀
    -- K is 8-connected (every point of K reaches (0, 0) in K)
    have h0K : (0, 0) ∈ K := Or.inl ⟨by simp [R]; omega, by simp [R]; omega⟩
    have hboxR_K : ∀ p : Pt, |p.1| ≤ R → |p.2| ≤ R → p ∈ K := fun p h1 h2 => Or.inl ⟨h1, h2⟩
    have hbox_reach8 : ∀ p : Pt, |p.1| ≤ R → |p.2| ≤ R → Reach8 K (0, 0) p := by
      intro p h1 h2
      rcases p with ⟨x, y⟩
      have hseg1 : Reach4 K (0, 0) (x, 0) := by
        rw [abs_le] at h1
        rcases le_total 0 x with hle | hle
        · exact straight_horiz_reach4 hle fun t ht1 ht2 =>
            hboxR_K (t, 0) (abs_le.mpr ⟨by omega, by omega⟩) (by simp [R]; omega)
        · exact reach4_symm (straight_horiz_reach4 hle fun t ht1 ht2 =>
            hboxR_K (t, 0) (abs_le.mpr ⟨by omega, by omega⟩) (by simp [R]; omega))
      have hseg2 : Reach4 K (x, 0) (x, y) := by
        rw [abs_le] at h2
        rcases le_total 0 y with hle | hle
        · exact straight_vert_reach4 hle fun t ht1 ht2 =>
            hboxR_K (x, t) h1 (abs_le.mpr ⟨by omega, by omega⟩)
        · exact reach4_symm (straight_vert_reach4 hle fun t ht1 ht2 =>
            hboxR_K (x, t) h1 (abs_le.mpr ⟨by omega, by omega⟩))
      exact reach4_imp_reach8 (reach4_trans hseg1 hseg2)
    have hK_conn8 : ∀ p ∈ K, Reach8 K (0, 0) p := by
      intro p hp
      rcases hp with ⟨h1, h2⟩ | hU
      · exact hbox_reach8 p h1 h2
      · rw [Set.mem_iUnion₂] at hU
        rcases hU with ⟨q₀, hq₀Box, hq₀⟩
        split_ifs at hq₀ with hq₀G
        · have hq₀_in : |q₀.1| ≤ R + 1 ∧ |q₀.2| ≤ R + 1 := (hmem_box (R + 1) q₀).mp hq₀Box
          -- Nearest point in box R to q₀
          let c₁ : ℤ := max (-R) (min R q₀.1)
          let c₂ : ℤ := max (-R) (min R q₀.2)
          have hc_box : |c₁| ≤ R ∧ |c₂| ≤ R := by
            rw [abs_le, abs_le]; dsimp [c₁, c₂, R]; omega
          have hq₀K : q₀ ∈ K := Or.inr (Set.mem_biUnion hq₀Box (by rw [if_pos hq₀G]; exact reach8_refl hq₀G))
          have hreach_q₀ : Reach8 K (0, 0) q₀ := by
            have h0c := hbox_reach8 (c₁, c₂) hc_box.1 hc_box.2
            by_cases heq : (c₁, c₂) = q₀
            · rw [← heq]; exact h0c
            · have hadj : Adj8 (c₁, c₂) q₀ := by
                rw [abs_le, abs_le] at hq₀_in
                refine ⟨abs_le.mpr ?_, abs_le.mpr ?_, heq⟩ <;> (dsimp [c₁, c₂, R]; omega)
              exact ⟨h0c.1, h0c.2.tail ⟨hq₀K, hadj⟩⟩
          have hsub : ∀ x, Reach8 G q₀ x → x ∈ K := fun x hx =>
            Or.inr (Set.mem_biUnion hq₀Box (by rw [if_pos hq₀G]; exact hx))
          have hq₀p : Reach8 K q₀ p := by
            rcases hq₀ with ⟨_, hrt⟩
            refine ⟨hq₀K, ?_⟩
            induction hrt with
            | refl => exact Relation.ReflTransGen.refl
            | @tail a b hqa hab ih =>
              exact ih.tail ⟨hsub b ⟨hq₀G, hqa.tail hab⟩, hab.2⟩
          exact reach8_trans hreach_q₀ hq₀p
        · exact False.elim hq₀
    -- Bounding box M for K
    let Kf : Finset Pt := hK_fin.toFinset
    have hKf_ne : Kf.Nonempty := ⟨(0, 0), hK_fin.mem_toFinset.mpr h0K⟩
    let M : ℤ := max (R + 2) ((Kf.image (fun p => max |p.1| |p.2|)).max' (hKf_ne.image _))
    have hM_nonneg : 0 ≤ M := by
      have : R + 2 ≤ M := le_max_left _ _
      dsimp [R] at this; omega
    have hK_bd : ∀ p ∈ K, |p.1| ≤ M ∧ |p.2| ≤ M := by
      intro p hp
      have hp' : p ∈ Kf := hK_fin.mem_toFinset.mpr hp
      have hle := Finset.le_max' _ _ (Finset.mem_image_of_mem (fun q : Pt => max |q.1| |q.2|) hp')
      have hle2 : max |p.1| |p.2| ≤ M := le_trans hle (le_max_right _ _)
      exact ⟨le_trans (le_max_left _ _) hle2, le_trans (le_max_right _ _) hle2⟩
    -- W = unbounded 4-component of Kᶜ, V = Wᶜ
    let W : Set Pt := { p : Pt | Reach4 Kᶜ (M + 1, 0) p }
    have hout_W : ∀ p : Pt, M < |p.1| ∨ M < |p.2| → p ∈ W :=
      fun p hp => outside_box_reach4 hM_nonneg hK_bd hp
    have hV_sub_box : Wᶜ ⊆ (box M : Set Pt) := by
      intro p hp
      rw [Finset.mem_coe, hmem_box]
      by_contra hnot
      push Not at hnot
      have hgt : M < |p.1| ∨ M < |p.2| := by omega
      exact hp (hout_W p hgt)
    let Vf : Finset Pt := (box M).filter (fun p => p ∉ W)
    have hmem_Vf : ∀ p, p ∈ Vf ↔ p ∉ W := by
      intro p
      simp only [Vf, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hV_sub_box h, h⟩⟩
    have hK_sub_V : ∀ p ∈ K, p ∈ Vf := by
      intro p hp
      rw [hmem_Vf]
      intro hpW
      exact (reach4_mem_right hpW) hp
    -- W = (Vf : Set Pt)ᶜ is 4-connected
    have hW_conn4 : ∀ p ∉ Vf, ∀ q ∉ Vf, Reach4 (Vf : Set Pt)ᶜ p q := by
      intro p hp q hq
      have hpW : p ∈ W := by simpa [hmem_Vf] using hp
      have hqW : q ∈ W := by simpa [hmem_Vf] using hq
      have hW_sub : W ⊆ (Vf : Set Pt)ᶜ := fun x hx => by simp [hmem_Vf, hx]
      have hto : ∀ r, Reach4 Kᶜ (M + 1, 0) r → Reach4 (Vf : Set Pt)ᶜ (M + 1, 0) r := by
        intro r hr
        rcases hr with ⟨hstart, hrt⟩
        refine ⟨hW_sub (reach4_refl hstart), ?_⟩
        induction hrt with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b hMa hab ih =>
          exact ih.tail ⟨hW_sub ⟨hstart, hMa.tail hab⟩, hab.2⟩
      exact reach4_trans (reach4_symm (hto p hpW)) (hto q hqW)
    -- Vf is 8-connected
    have hV_to_0 : ∀ p ∈ Vf, Reach8 (Vf : Set Pt) (0, 0) p := by
      intro p hp
      by_cases hpK : p ∈ K
      · exact reach8_mono (fun x hx => hK_sub_V x hx) (hK_conn8 p hpK)
      · -- Walk right from p until first hit in K
        have hex_hit : ∃ d : ℕ, (p.1 + (d : ℤ), p.2) ∈ K := by
          by_contra hno
          push Not at hno
          have hle_x : p.1 ≤ M + 1 := by
            have := hV_sub_box (by simpa [hmem_Vf] using hp)
            rw [Finset.mem_coe, hmem_box, abs_le, abs_le] at this
            omega
          have hseg : Reach4 Kᶜ p (M + 1, p.2) :=
            straight_horiz_reach4 hle_x fun x hx1 _ => by
              obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hx1)
              have hxe : x = p.1 + (d : ℤ) := by omega
              rw [hxe]
              exact hno d
          have hM1p : (M + 1, p.2) ∈ W :=
            hout_W (M + 1, p.2) (Or.inl (by rw [abs_of_nonneg (by omega)]; omega))
          have hpW : p ∈ W := reach4_trans hM1p (reach4_symm hseg)
          exact (hmem_Vf p).mp hp hpW
        let d₀ := Nat.find hex_hit
        have hd₀K : (p.1 + (d₀ : ℤ), p.2) ∈ K := Nat.find_spec hex_hit
        have hsegV : ∀ t : ℕ, t ≤ d₀ → (p.1 + (t : ℤ), p.2) ∈ Vf := by
          intro t ht
          rcases eq_or_lt_of_le ht with rfl | hlt
          · exact hK_sub_V _ hd₀K
          · rw [hmem_Vf]
            intro htW
            have hseg : Reach4 Kᶜ p (p.1 + (t : ℤ), p.2) :=
              straight_horiz_reach4 (by omega) fun x hx1 hx2 => by
                obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hx1)
                have hxe : x = p.1 + (s : ℤ) := by omega
                rw [hxe]
                exact Nat.find_min hex_hit (by omega)
            have hpW : p ∈ W := reach4_trans htW (reach4_symm hseg)
            exact (hmem_Vf p).mp hp hpW
        have hpath : Reach4 (Vf : Set Pt) p (p.1 + (d₀ : ℤ), p.2) :=
          straight_horiz_reach4 (by omega) fun x hx1 hx2 => by
            obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hx1)
            have hxe : x = p.1 + (s : ℤ) := by omega
            rw [hxe]
            exact hsegV s (by omega)
        have h0d := reach8_mono (fun x hx => hK_sub_V x hx) (hK_conn8 _ hd₀K)
        exact reach8_trans h0d (reach8_symm (reach4_imp_reach8 hpath))
    have hV_conn8 : ∀ p ∈ Vf, ∀ q ∈ Vf, Reach8 (Vf : Set Pt) p q := fun p hp q hq =>
      reach8_trans (reach8_symm (hV_to_0 p hp)) (hV_to_0 q hq)
    -- Every point of bdry8 Vf is outside G!
    have hbdry_notG : ∀ p ∈ bdry8 Vf, p ∉ G := by
      intro p ⟨hpV, q, hqV, hpq⟩
      have hpW : p ∈ W := by by_contra h; exact hpV ((hmem_Vf p).mpr h)
      have hpK : p ∉ K := fun h => hpV (hK_sub_V p h)
      have h4_to_K : ∀ a ∈ W, ∀ b ∈ Vf, Adj4 a b → b ∈ K := by
        intro a haW b hbV hab
        by_contra hbK
        have hbW : b ∈ W := ⟨haW.1, haW.2.tail ⟨hbK, hab⟩⟩
        exact (hmem_Vf b).mp hbV hbW
      by_cases h4 : Adj4 p q
      · exact hK_G_closed p hpK q (h4_to_K p hpW q hqV h4) hpq
      · -- p and q are diagonally adjacent
        have h1 : |q.1 - p.1| = 1 ∧ |q.2 - p.2| = 1 := by
          rcases hpq with ⟨ha, hb, hne⟩
          unfold Adj4 at h4
          have h0a : 0 ≤ |q.1 - p.1| := abs_nonneg _
          have h0b : 0 ≤ |q.2 - p.2| := abs_nonneg _
          have hnz : ¬ (q.1 - p.1 = 0 ∧ q.2 - p.2 = 0) := fun ⟨e1, e2⟩ =>
            hne (Prod.ext (by omega) (by omega))
          have h12 : |q.1 - p.1| ≠ 0 ∨ |q.2 - p.2| ≠ 0 := by
            by_contra hall; push Not at hall
            exact hnz ⟨abs_eq_zero.mp hall.1, abs_eq_zero.mp hall.2⟩
          omega
        let r₁ : Pt := (q.1, p.2)
        have hpr1 : Adj4 p r₁ := by unfold Adj4; dsimp [r₁]; simp [h1.1]
        have hr1q : Adj4 r₁ q := by unfold Adj4; dsimp [r₁]; simp [h1.2]
        by_cases hr1V : r₁ ∈ Vf
        · exact hK_G_closed p hpK r₁ (h4_to_K p hpW r₁ hr1V hpr1) (adj4_imp_adj8 hpr1)
        · have hr1W : r₁ ∈ W := by by_contra h; exact hr1V ((hmem_Vf r₁).mpr h)
          exact hK_G_closed p hpK q (h4_to_K r₁ hr1W q hqV hr1q) hpq
    -- Four extreme arcs of Vf
    have hVf_ne : Vf.Nonempty := ⟨(0, 0), hK_sub_V (0, 0) h0K⟩
    let xmax := (Vf.image Prod.fst).max' (hVf_ne.image _)
    let xmin := (Vf.image Prod.fst).min' (hVf_ne.image _)
    let ymax := (Vf.image Prod.snd).max' (hVf_ne.image _)
    let ymin := (Vf.image Prod.snd).min' (hVf_ne.image _)
    obtain ⟨vE, hvE, hvEx⟩ := Finset.mem_image.mp (Finset.max'_mem (Vf.image Prod.fst) (hVf_ne.image Prod.fst))
    obtain ⟨vW, hvW, hvWx⟩ := Finset.mem_image.mp (Finset.min'_mem (Vf.image Prod.fst) (hVf_ne.image Prod.fst))
    obtain ⟨vN, hvN, hvNy⟩ := Finset.mem_image.mp (Finset.max'_mem (Vf.image Prod.snd) (hVf_ne.image Prod.snd))
    obtain ⟨vS, hvS, hvSy⟩ := Finset.mem_image.mp (Finset.min'_mem (Vf.image Prod.snd) (hVf_ne.image Prod.snd))
    have hxmax_ge : R ≤ xmax := by
      have hmem : (R, 0) ∈ Vf := hK_sub_V (R, 0) (hboxR_K (R, 0) (by rw [abs_of_nonneg (by dsimp [R]; omega)]) (by simp [R]; omega))
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst hmem)
    have hxmin_le : xmin ≤ -R := by
      have hmem : (-R, 0) ∈ Vf := hK_sub_V (-R, 0) (hboxR_K (-R, 0) (by rw [abs_neg, abs_of_nonneg (by dsimp [R]; omega)]) (by simp [R]; omega))
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hmem)
    have hymax_ge : R ≤ ymax := by
      have hmem : (0, R) ∈ Vf := hK_sub_V (0, R) (hboxR_K (0, R) (by simp [R]; omega) (by rw [abs_of_nonneg (by dsimp [R]; omega)]))
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.snd hmem)
    have hymin_le : ymin ≤ -R := by
      have hmem : (0, -R) ∈ Vf := hK_sub_V (0, -R) (hboxR_K (0, -R) (by simp [R]; omega) (by rw [abs_neg, abs_of_nonneg (by dsimp [R]; omega)]))
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hmem)
    have heE : (vE, ⟨0, by omega⟩) ∈ arcSet Vf := by
      rw [mem_arcSet]; refine ⟨hvE, fun h => ?_⟩
      have hle : (stepPt vE ⟨0, by omega⟩).1 ≤ xmax :=
        Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst h)
      simp only [stepPt, dirVec] at hle; omega
    have heW : (vW, ⟨2, by omega⟩) ∈ arcSet Vf := by
      rw [mem_arcSet]; refine ⟨hvW, fun h => ?_⟩
      have hle : xmin ≤ (stepPt vW ⟨2, by omega⟩).1 :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst h)
      simp only [stepPt, dirVec] at hle; omega
    have heN : (vN, ⟨1, by omega⟩) ∈ arcSet Vf := by
      rw [mem_arcSet]; refine ⟨hvN, fun h => ?_⟩
      have hle : (stepPt vN ⟨1, by omega⟩).2 ≤ ymax :=
        Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.snd h)
      simp only [stepPt, dirVec] at hle; omega
    have heS : (vS, ⟨3, by omega⟩) ∈ arcSet Vf := by
      rw [mem_arcSet]; refine ⟨hvS, fun h => ?_⟩
      have hle : ymin ≤ (stepPt vS ⟨3, by omega⟩).2 :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd h)
      simp only [stepPt, dirVec] at hle; omega
    -- Bounding box B of bdry8 Vf
    let B : ℤ := max (max (xmax + 1) (-(xmin - 1))) (max (ymax + 1) (-(ymin - 1)))
    have hbdry_bound : ∀ p ∈ bdry8 Vf, |p.1| ≤ B ∧ |p.2| ≤ B := by
      intro p ⟨_, q, hqV, hpq⟩
      have hqx1 : xmin ≤ q.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hqV)
      have hqx2 : q.1 ≤ xmax := Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst hqV)
      have hqy1 : ymin ≤ q.2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hqV)
      have hqy2 : q.2 ≤ ymax := Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.snd hqV)
      rcases hpq with ⟨h1, h2, _⟩
      rw [abs_le] at h1 h2
      rw [abs_le, abs_le]
      have hB1 : xmax + 1 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
      have hB2 : -(xmin - 1) ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
      have hB3 : ymax + 1 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
      have hB4 : -(ymin - 1) ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    -- Choose the axis with larger max coordinate and extract a simple 4-path in bdry8 Vf
    have hcontra : ∀ (p q : Pt), Reach4 (bdry8 Vf) p q →
        (B ≤ |q.1 - p.1| ∨ B ≤ |q.2 - p.2|) → False := by
      intro p q hr hspan
      obtain ⟨l, b, hl1, hb0, hbl, hinj, hmem, hadj⟩ := exists_simple_path4_of_reach4 hr
      have hdist := path4_coord_dist hadj (l - 1) (by omega)
      rw [hb0, hbl] at hdist
      have hBl : B ≤ (l : ℤ) := by
        rcases hspan with hs | hs <;> omega
      have hR_le_B : R + 1 ≤ B := le_trans (by omega) (le_trans (le_max_left _ _) (le_max_left _ _))
      have hl_ge : l₀ ≤ l := by dsimp [R] at hR_le_B; omega
      obtain ⟨j, hjlt, hjG⟩ := hl₀ l hl_ge b hinj hadj (fun j hj => by
        obtain ⟨hb1, hb2⟩ := hbdry_bound (b j) (hmem j hj)
        exact ⟨le_trans hb1 hBl, le_trans hb2 hBl⟩)
      exact hbdry_notG (b j) (hmem j hjlt) hjG
    by_cases haxis : max (ymax + 1) (-(ymin - 1)) ≤ max (xmax + 1) (-(xmin - 1))
    · have hBeq : B = max (xmax + 1) (-(xmin - 1)) := max_eq_left haxis
      have hrWE := arcSet_bdry8_reach4 hV_conn8 hW_conn4 heW heE
      apply hcontra _ _ hrWE
      left
      simp only [stepPt, dirVec]
      have hpos : 0 ≤ vE.1 + 1 - (vW.1 + -1) := by dsimp [R] at hxmax_ge hxmin_le; omega
      rw [abs_of_nonneg hpos]
      dsimp [R] at hxmax_ge hxmin_le
      omega
    · have hBeq : B = max (ymax + 1) (-(ymin - 1)) := max_eq_right (le_of_not_ge haxis)
      have hrSN := arcSet_bdry8_reach4 hV_conn8 hW_conn4 heS heN
      apply hcontra _ _ hrSN
      right
      simp only [stepPt, dirVec]
      have hpos : 0 ≤ vN.2 + 1 - (vS.2 + -1) := by dsimp [R] at hymax_ge hymin_le; omega
      rw [abs_of_nonneg hpos]
      dsimp [R] at hymax_ge hymin_le
      omega
  obtain ⟨v₀, _, hinf⟩ := hex_inf
  exact exists_inf_king_path hinf

end OMA.P_mo_319175_R1_H2

theorem OMA.solution : OMA.R_mo_319175_R1.H2 :=
  OMA.P_mo_319175_R1_H2.H2_proof
