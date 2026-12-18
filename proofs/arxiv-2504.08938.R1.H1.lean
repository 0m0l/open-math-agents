import OMAReductions.R_arxiv_2504_08938_R1

-- Adapted from the Apache-2.0 open batch PR #187476 by claudevsmith-coder.

/-!
Proof of the third-order mixed passage-time difference bound `|∂_S f(ω)| ≤ b - a`
(Matić, Radoičić, and Stefanica, arXiv:2504.08938, Section 2 and Section 5:
Theorem 5.1 for the upper bound, Propositions 5.2-5.7 and Theorem 5.8 for the lower bound).
-/

namespace FPPThirdOrder

open scoped BigOperators

/-! ### 1. Transparent copy of the box first-passage percolation model -/

private abbrev Box (d n : ℕ) :=
  {x : Fin d → ℤ // ∀ i, (x i).natAbs ≤ 2 * n}

private abbrev Edge (d n : ℕ) := Sym2 (Box d n)

private def adjacent {d n : ℕ} (x y : Box d n) : Prop :=
  (∑ i : Fin d, (x.val i - y.val i).natAbs) = 1

private def isGridEdge {d n : ℕ} (e : Edge d n) : Prop :=
  ∃ x y : Box d n, adjacent x y ∧ e = s(x, y)

private noncomputable def passageTime {d n : ℕ} (a b : ℝ)
    (ω : Edge d n → Bool) (x y : Box d n) : ℝ :=
  sInf {t : ℝ | ∃ p : List (Box d n), p.head? = some x ∧ p.getLast? = some y ∧
    p.Nodup ∧ p.IsChain adjacent ∧
    t = ((p.zip p.tail).map fun uv => if ω (s(uv.1, uv.2)) then b else a).sum}

private noncomputable def mixedDifference {d n : ℕ} (a b : ℝ)
    (x y : Box d n) (S : Finset (Edge d n)) (ω : Edge d n → Bool) : ℝ := by
  classical
  exact ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
    passageTime a b (fun e => if e ∈ S then decide (e ∈ T) else ω e) x y

private def normalizedValues (d k : ℕ) (a b : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (x y : Box d n) (S : Finset (Edge d n)) (ω : Edge d n → Bool),
    0 < n ∧ x ≠ y ∧ S.card = k ∧ (∀ e ∈ S, isGridEdge e) ∧
      r = mixedDifference a b x y S ω / (b - a)}

private theorem h1_bridge
    (h : ∀ d : ℕ, 3 ≤ d → ∀ a b : ℝ, 0 < a → a < b →
      ∀ r ∈ normalizedValues d 3 a b, |r| ≤ 1) :
    OMA.R_arxiv_2504_08938_R1.H1 := h

/-! ### 2. Walks, simple paths, edge weights, and geodesics -/

private def Walk {d n : ℕ} (x y : Box d n) (w : List (Box d n)) : Prop :=
  w.head? = some x ∧ w.getLast? = some y ∧ w.IsChain adjacent

private def goodPath {d n : ℕ} (x y : Box d n) (p : List (Box d n)) : Prop :=
  p.head? = some x ∧ p.getLast? = some y ∧ p.Nodup ∧ p.IsChain adjacent

private def walkEdges {d n : ℕ} (w : List (Box d n)) : List (Edge d n) :=
  (w.zip w.tail).map fun uv => s(uv.1, uv.2)

private def edgeWeight {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool) (e : Edge d n) : ℝ :=
  if ω e then b else a

private noncomputable def cost {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool)
    (w : List (Box d n)) : ℝ :=
  ((walkEdges w).map (edgeWeight a b ω)).sum

private lemma cost_eq_raw {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool) (w : List (Box d n)) :
    cost a b ω w = ((w.zip w.tail).map fun uv => if ω (s(uv.1, uv.2)) then b else a).sum := by
  simp [cost, walkEdges, edgeWeight, List.map_map, Function.comp_def]

private def setEdge {E : Type*} [DecidableEq E] (ω : E → Bool) (e : E)
    (value : Bool) (v : E) : Bool :=
  if v = e then value else ω v

private def IsGeodesic {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool)
    (x y : Box d n) (p : List (Box d n)) : Prop :=
  goodPath x y p ∧ cost a b ω p = passageTime a b ω x y

private def Ess {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool)
    (x y : Box d n) (e : Edge d n) : Prop :=
  ∀ p, IsGeodesic a b ω x y p → e ∈ walkEdges p

private def SemiEss {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool)
    (x y : Box d n) (e : Edge d n) : Prop :=
  ∃ p, IsGeodesic a b ω x y p ∧ e ∈ walkEdges p

private def Traverses {d n : ℕ} (p : List (Box d n)) (u v : Box d n) : Prop :=
  ∃ pre suf, p = pre ++ u :: v :: suf

private def Before {d n : ℕ} (p : List (Box d n)) (e₁ e₂ : Edge d n) : Prop :=
  ∃ pre suf u v, p = pre ++ u :: v :: suf ∧ s(u, v) = e₁ ∧ e₂ ∈ walkEdges (v :: suf)

/-! ### 3. Finiteness and geodesic attainment -/

private theorem finite_box (d n : ℕ) : Finite (Box d n) := by
  let rep (x : Box d n) (i : Fin d) : Fin (4 * n + 1) :=
    ⟨(x.val i + 2 * (n : ℤ)).toNat, by
      have hx := x.property i
      omega⟩
  refine Finite.of_injective rep ?_
  intro x y hx
  apply Subtype.ext
  funext i
  have he := congrArg Fin.val (congrFun hx i)
  have h1 := x.property i
  have h2 := y.property i
  dsimp [rep] at he
  omega

private theorem finite_nodup_lists (A : Type*) [Finite A] :
    Set.Finite {p : List A | p.Nodup} := by
  classical
  let _ := Fintype.ofFinite A
  let F := Σ l : Fin (Fintype.card A + 1), Fin l.val → A
  let enc (p : {p : List A // p.Nodup}) : F :=
    ⟨⟨p.val.length, Nat.lt_succ_of_le p.property.length_le_card⟩, p.val.get⟩
  have henc : Function.Injective enc := by
    intro p q he
    let decode (z : F) : List A := List.ofFn z.2
    have h := congrArg decode he
    apply Subtype.ext
    change List.ofFn p.val.get = List.ofFn q.val.get at h
    simpa only [List.ofFn_get] using h
  exact Finite.of_injective enc henc

private theorem goodPath_finite {d n : ℕ} {x y : Box d n} :
    Set.Finite {p | goodPath x y p} := by
  let _ := finite_box d n
  exact (finite_nodup_lists _).subset (fun _ h => h.2.2.1)

private theorem passageTime_eq_sInf {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool)
    (x y : Box d n) :
    passageTime a b ω x y = sInf {t | ∃ p, goodPath x y p ∧ t = cost a b ω p} := by
  unfold passageTime
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, goodPath, cost_eq_raw]
  constructor
  · rintro ⟨p, hs, ht, hnd, hc, he⟩
    exact ⟨p, ⟨hs, ht, hnd, hc⟩, he⟩
  · rintro ⟨p, ⟨hs, ht, hnd, hc⟩, he⟩
    exact ⟨p, hs, ht, hnd, hc, he⟩

private theorem passageTime_no_path {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool)
    {x y : Box d n} (hP : ¬ ∃ p, goodPath x y p) :
    passageTime a b ω x y = 0 := by
  rw [passageTime_eq_sInf]
  have hempty : {t : ℝ | ∃ p, goodPath x y p ∧ t = cost a b ω p} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨p, hp, _⟩
    exact hP ⟨p, hp⟩
  rw [hempty, Real.sInf_empty]

private theorem exists_geodesic {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool)
    {x y : Box d n} (hP : ∃ p, goodPath x y p) :
    ∃ p, IsGeodesic a b ω x y p := by
  classical
  let P := (goodPath_finite (x := x) (y := y)).toFinset
  have hm : ∀ p, p ∈ P ↔ goodPath x y p := fun _ => Set.Finite.mem_toFinset _
  have hP' : P.Nonempty := by
    obtain ⟨p, hp⟩ := hP
    exact ⟨p, (hm p).mpr hp⟩
  let vals := P.image (cost a b ω)
  have hvals : vals.Nonempty := hP'.image _
  have hset : {t | ∃ p, goodPath x y p ∧ t = cost a b ω p} = (vals : Set ℝ) := by
    ext t
    change (∃ p, goodPath x y p ∧ t = cost a b ω p) ↔ t ∈ vals
    simp only [vals, Finset.mem_image, hm, eq_comm]
  have hpt : passageTime a b ω x y = vals.min' hvals := by
    rw [passageTime_eq_sInf, hset, hvals.csInf_eq_min']
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals)
  exact ⟨p, (hm p).mp hp, he.trans hpt.symm⟩

private theorem passageTime_le_cost {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool)
    {x y : Box d n} {p : List (Box d n)} (hp : goodPath x y p) :
    passageTime a b ω x y ≤ cost a b ω p := by
  classical
  let P := (goodPath_finite (x := x) (y := y)).toFinset
  let vals := P.image (cost a b ω)
  have hset : {t | ∃ p, goodPath x y p ∧ t = cost a b ω p} = (vals : Set ℝ) := by
    ext t
    change (∃ p, goodPath x y p ∧ t = cost a b ω p) ↔ t ∈ vals
    simp only [P, vals, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, eq_comm]
  rw [passageTime_eq_sInf, hset]
  exact csInf_le vals.bddBelow
    (Finset.mem_image.mpr ⟨p, (Set.Finite.mem_toFinset _).mpr hp, rfl⟩)

private theorem unordered_edges_nodup {d n : ℕ} (p : List (Box d n)) (hp : p.Nodup) :
    (walkEdges p).Nodup := by
  induction p with
  | nil => simp [walkEdges]
  | cons u tail ih =>
    cases tail with
    | nil => simp [walkEdges]
    | cons v rest =>
      change (s(u, v) :: walkEdges (v :: rest)).Nodup
      rw [List.nodup_cons] at hp ⊢
      refine ⟨?_, ih hp.2⟩
      intro h
      obtain ⟨⟨w₁, w₂⟩, hw, he⟩ := List.mem_map.mp h
      have hm : u ∈ s(w₁, w₂) := by rw [he]; exact Sym2.mem_iff.mpr (Or.inl rfl)
      obtain ⟨h1, h2⟩ := List.of_mem_zip hw
      rcases Sym2.mem_iff.mp hm with rfl | rfl
      · exact hp.1 h1
      · exact hp.1 (List.mem_cons_of_mem v h2)

/-! ### 4. Walk edges, cost algebra, and loop erasure -/

private lemma walkEdges_cons_cons {d n : ℕ} (u v : Box d n) (t : List (Box d n)) :
    walkEdges (u :: v :: t) = s(u, v) :: walkEdges (v :: t) := rfl

private lemma walkEdges_append_cons {d n : ℕ} (l₁ : List (Box d n)) (u : Box d n)
    (l₂ : List (Box d n)) :
    walkEdges (l₁ ++ u :: l₂) = walkEdges (l₁ ++ [u]) ++ walkEdges (u :: l₂) := by
  induction l₁ with
  | nil => simp [walkEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [walkEdges]
    | cons b t' =>
      simpa only [List.cons_append, walkEdges_cons_cons] using congrArg (s(a, b) :: ·) ih

private lemma cost_append_cons {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool)
    (l₁ : List (Box d n)) (u : Box d n) (l₂ : List (Box d n)) :
    cost a b ω (l₁ ++ u :: l₂) = cost a b ω (l₁ ++ [u]) + cost a b ω (u :: l₂) := by
  unfold cost
  rw [walkEdges_append_cons, List.map_append, List.sum_append]

private lemma cost_cons_cons {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool)
    (u v : Box d n) (t : List (Box d n)) :
    cost a b ω (u :: v :: t) = edgeWeight a b ω s(u, v) + cost a b ω (v :: t) := by
  simp [cost, walkEdges_cons_cons]

private lemma edgeWeight_pos {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ω : Edge d n → Bool) (e : Edge d n) :
    0 < edgeWeight a b ω e := by
  unfold edgeWeight
  split_ifs <;> linarith

private lemma cost_nonneg {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ω : Edge d n → Bool) (w : List (Box d n)) :
    0 ≤ cost a b ω w := by
  unfold cost
  exact List.sum_nonneg (fun r hr => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
    exact (edgeWeight_pos ha hab ω e).le)

private lemma cost_congr {d n : ℕ} (a b : ℝ) {ω₁ ω₂ : Edge d n → Bool}
    {w : List (Box d n)} (h : ∀ e ∈ walkEdges w, ω₁ e = ω₂ e) :
    cost a b ω₁ w = cost a b ω₂ w := by
  unfold cost
  congr 1
  apply List.map_congr_left
  intro e he
  simp [edgeWeight, h e he]

private lemma cost_setEdge_of_not_mem {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool)
    {e : Edge d n} (val : Bool) {w : List (Box d n)}
    (he : e ∉ walkEdges w) :
    cost a b (setEdge ω e val) w = cost a b ω w := by
  apply cost_congr
  intro v hv
  have hne : v ≠ e := fun h => he (h ▸ hv)
  simp [setEdge, hne]

private lemma list_sum_setEdge_diff {E : Type*} [DecidableEq E] (a b : ℝ)
    (ω : E → Bool) (e : E) {l : List E} (hnd : l.Nodup) :
    (l.map fun v => if setEdge ω e true v then b else a).sum -
      (l.map fun v => if setEdge ω e false v then b else a).sum =
      if e ∈ l then b - a else 0 := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    have hih := ih hnd.2
    by_cases hxe : x = e
    · subst hxe
      have hnt : x ∉ t := hnd.1
      have hsame : (t.map fun v => if setEdge ω x true v then b else a) =
          (t.map fun v => if setEdge ω x false v then b else a) := by
        apply List.map_congr_left
        intro v hv
        have hne : v ≠ x := fun h => hnt (h ▸ hv)
        simp [setEdge, hne]
      simp only [List.map_cons, List.sum_cons, List.mem_cons, true_or, ↓reduceIte, hsame]
      have ht : setEdge ω x true x = true := by simp [setEdge]
      have hf : setEdge ω x false x = false := by simp [setEdge]
      rw [ht, hf]
      simp
    · have hne : e ≠ x := Ne.symm hxe
      have ht : setEdge ω e true x = ω x := by simp [setEdge, hxe]
      have hf : setEdge ω e false x = ω x := by simp [setEdge, hxe]
      simp only [List.map_cons, List.sum_cons, List.mem_cons, hne, false_or, ht, hf]
      linarith

private lemma cost_setEdge_diff {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool)
    (e : Edge d n) {w : List (Box d n)}
    (hnd : (walkEdges w).Nodup) :
    cost a b (setEdge ω e true) w - cost a b (setEdge ω e false) w =
      if e ∈ walkEdges w then b - a else 0 := by
  unfold cost edgeWeight
  exact list_sum_setEdge_diff a b ω e hnd

private lemma sum_map_sublist_le {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hf a]
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith

private lemma cost_sublist_le {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ω : Edge d n → Bool) {p w : List (Box d n)}
    (h : (walkEdges p).Sublist (walkEdges w)) :
    cost a b ω p ≤ cost a b ω w :=
  sum_map_sublist_le (fun e => (edgeWeight_pos ha hab ω e).le) h

private lemma isChain_of_append_left {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α} (h : (l₁ ++ l₂).IsChain R) : l₁.IsChain R := by
  induction l₁ with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y t' =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h
      rw [List.isChain_cons_cons]
      exact ⟨h.1, ih h.2⟩

private lemma isChain_of_append_right {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α} (h : (l₁ ++ l₂).IsChain R) : l₂.IsChain R := by
  induction l₁ with
  | nil => simpa using h
  | cons x t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons y t' =>
        rw [List.cons_append, List.nil_append, List.isChain_cons_cons] at h
        exact h.2
    | cons y t' =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h
      exact ih h.2

private lemma isChain_splice {α : Type*} {R : α → α → Prop}
    {l₁ l₂ : List α} {u : α}
    (h₁ : (l₁ ++ [u]).IsChain R) (h₂ : (u :: l₂).IsChain R) :
    (l₁ ++ u :: l₂).IsChain R := by
  induction l₁ with
  | nil => simpa using h₂
  | cons x t ih =>
    cases t with
    | nil =>
      rw [List.cons_append, List.nil_append, List.isChain_cons_cons] at h₁
      rw [List.cons_append, List.nil_append, List.isChain_cons_cons]
      exact ⟨h₁.1, h₂⟩
    | cons y t' =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h₁
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
      exact ⟨h₁.1, ih h₁.2⟩

private lemma not_nodup_split {α : Type*} {l : List α} (h : ¬ l.Nodup) :
    ∃ l₁ u l₂ l₃, l = l₁ ++ u :: l₂ ++ u :: l₃ := by
  induction l with
  | nil => exact absurd List.nodup_nil h
  | cons a t ih =>
    rw [List.nodup_cons] at h
    by_cases ha : a ∈ t
    · obtain ⟨l₂, l₃, rfl⟩ := List.mem_iff_append.mp ha
      exact ⟨[], a, l₂, l₃, by simp⟩
    · have ht : ¬ t.Nodup := fun hnd => h ⟨ha, hnd⟩
      obtain ⟨l₁, u, l₂, l₃, rfl⟩ := ih ht
      exact ⟨a :: l₁, u, l₂, l₃, by simp⟩

private lemma list_eq_append_singleton_of_getLast? {α : Type*} {l : List α} {u : α}
    (h : l.getLast? = some u) : ∃ pre, l = pre ++ [u] := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil =>
      simp at h
      exact ⟨[], by simp [h]⟩
    | cons b t' =>
      have ht : (b :: t').getLast? = some u := by simpa using h
      obtain ⟨pre, hpre⟩ := ih ht
      exact ⟨a :: pre, by simp [hpre]⟩

private lemma list_eq_cons_of_head? {α : Type*} {l : List α} {u : α}
    (h : l.head? = some u) : ∃ suf, l = u :: suf := by
  cases l with
  | nil => simp at h
  | cons a t =>
    simp at h
    exact ⟨t, by simp [h]⟩

private lemma exists_goodPath_of_walk {d n : ℕ} {x y : Box d n} :
    ∀ {k : ℕ} {w : List (Box d n)}, w.length ≤ k → Walk x y w →
      ∃ p, goodPath x y p ∧ (walkEdges p).Sublist (walkEdges w) := by
  intro k
  induction k with
  | zero =>
    intro w hlen hw
    have : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst this
    simp [Walk] at hw
  | succ k ih =>
    intro w hlen hw
    by_cases hnd : w.Nodup
    · exact ⟨w, ⟨hw.1, hw.2.1, hnd, hw.2.2⟩, List.Sublist.refl _⟩
    · obtain ⟨l₁, u, l₂, l₃, rfl⟩ := not_nodup_split hnd
      let w' := l₁ ++ u :: l₃
      have hlen' : w'.length ≤ k := by
        have hlenw : (l₁ ++ u :: l₂ ++ u :: l₃).length =
            l₁.length + l₂.length + l₃.length + 2 := by
          simp [List.length_append]
          omega
        have hlenw' : w'.length = l₁.length + l₃.length + 1 := by
          simp [w', List.length_append]
          omega
        omega
      have hhead' : w'.head? = some x := by
        cases l₁ with
        | nil => simpa [w'] using hw.1
        | cons a t => simpa [w'] using hw.1
      have hlast' : w'.getLast? = some y := by
        have h1 : (l₁ ++ u :: l₂ ++ u :: l₃).getLast? = (u :: l₃).getLast? := by
          rw [show l₁ ++ u :: l₂ ++ u :: l₃ = (l₁ ++ u :: l₂) ++ (u :: l₃) by simp]
          exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u l₃)
        have h2 : w'.getLast? = (u :: l₃).getLast? :=
          List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil u l₃)
        rw [h2, ← h1]
        exact hw.2.1
      have hchain' : w'.IsChain adjacent := by
        have hc1 : (l₁ ++ [u]).IsChain adjacent := by
          have : l₁ ++ u :: l₂ ++ u :: l₃ = (l₁ ++ [u]) ++ (l₂ ++ u :: l₃) := by simp
          rw [this] at hw
          exact isChain_of_append_left hw.2.2
        have hc2 : (u :: l₃).IsChain adjacent := by
          have : l₁ ++ u :: l₂ ++ u :: l₃ = (l₁ ++ u :: l₂) ++ (u :: l₃) := by simp
          rw [this] at hw
          exact isChain_of_append_right hw.2.2
        exact isChain_splice hc1 hc2
      obtain ⟨p, hp, hsub⟩ := ih hlen' ⟨hhead', hlast', hchain'⟩
      refine ⟨p, hp, hsub.trans ?_⟩
      have he1 : walkEdges w' = walkEdges (l₁ ++ [u]) ++ walkEdges (u :: l₃) :=
        walkEdges_append_cons l₁ u l₃
      have he2 : walkEdges (l₁ ++ u :: l₂ ++ u :: l₃) =
          walkEdges (l₁ ++ [u]) ++ (walkEdges (u :: l₂ ++ [u]) ++ walkEdges (u :: l₃)) := by
        rw [show l₁ ++ u :: l₂ ++ u :: l₃ = l₁ ++ u :: (l₂ ++ u :: l₃) by simp]
        rw [walkEdges_append_cons]
        congr 1
        have : u :: (l₂ ++ u :: l₃) = (u :: l₂) ++ u :: l₃ := rfl
        rw [this, walkEdges_append_cons]
      rw [he1, he2]
      exact (List.Sublist.refl _).append (List.sublist_append_right _ _)

private lemma passageTime_le_walk_cost {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ω : Edge d n → Bool) {x y : Box d n} {w : List (Box d n)} (hw : Walk x y w) :
    passageTime a b ω x y ≤ cost a b ω w := by
  obtain ⟨p, hp, hsub⟩ := exists_goodPath_of_walk le_rfl hw
  exact (passageTime_le_cost a b ω hp).trans (cost_sublist_le ha hab ω hsub)

private lemma passageTime_le_splice {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ω : Edge d n → Bool) {x u y : Box d n} {w₁ w₂ : List (Box d n)}
    (h₁ : Walk x u w₁) (h₂ : Walk u y w₂) :
    passageTime a b ω x y ≤ cost a b ω w₁ + cost a b ω w₂ := by
  obtain ⟨pre, rfl⟩ := list_eq_append_singleton_of_getLast? h₁.2.1
  obtain ⟨suf, rfl⟩ := list_eq_cons_of_head? h₂.1
  have hhead : (pre ++ u :: suf).head? = some x := by
    cases pre with
    | nil => simpa using h₁.1
    | cons c t => simpa using h₁.1
  have hlast : (pre ++ u :: suf).getLast? = some y := by
    rw [List.getLast?_append_of_ne_nil pre (List.cons_ne_nil u suf)]
    exact h₂.2.1
  have hw : Walk x y (pre ++ u :: suf) := ⟨hhead, hlast, isChain_splice h₁.2.2 h₂.2.2⟩
  have hle := passageTime_le_walk_cost ha hab ω hw
  rw [cost_append_cons] at hle
  exact hle

private lemma walk_joinEdge {d n : ℕ} {x u v y : Box d n} {w₁ w₂ : List (Box d n)}
    (h₁ : Walk x u w₁) (huv : adjacent u v) (h₂ : Walk v y w₂) :
    Walk x y (w₁ ++ w₂) ∧
      walkEdges (w₁ ++ w₂) = walkEdges w₁ ++ [s(u, v)] ++ walkEdges w₂ := by
  obtain ⟨pre, rfl⟩ := list_eq_append_singleton_of_getLast? h₁.2.1
  obtain ⟨suf, rfl⟩ := list_eq_cons_of_head? h₂.1
  have hcat : (pre ++ [u]) ++ (v :: suf) = pre ++ u :: v :: suf := by simp
  have hhead : (pre ++ u :: v :: suf).head? = some x := by
    cases pre with
    | nil => simpa using h₁.1
    | cons c t => simpa using h₁.1
  have hlast : (pre ++ u :: v :: suf).getLast? = some y := by
    rw [show pre ++ u :: v :: suf = (pre ++ [u]) ++ (v :: suf) by simp]
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v suf)]
    exact h₂.2.1
  have hchain : (pre ++ u :: v :: suf).IsChain adjacent :=
    isChain_splice h₁.2.2 (List.isChain_cons_cons.mpr ⟨huv, h₂.2.2⟩)
  have hedges : walkEdges (pre ++ u :: v :: suf) =
      walkEdges (pre ++ [u]) ++ [s(u, v)] ++ walkEdges (v :: suf) := by
    rw [walkEdges_append_cons, walkEdges_cons_cons]
    simp
  rw [hcat]
  exact ⟨⟨hhead, hlast, hchain⟩, hedges⟩

private lemma cost_joinEdge {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool)
    {x u v y : Box d n} {w₁ w₂ : List (Box d n)}
    (h₁ : Walk x u w₁) (huv : adjacent u v) (h₂ : Walk v y w₂) :
    cost a b ω (w₁ ++ w₂) = cost a b ω w₁ + edgeWeight a b ω s(u, v) + cost a b ω w₂ := by
  have hedges := (walk_joinEdge h₁ huv h₂).2
  simp [cost, hedges, List.map_append, List.sum_append]
  ring

private lemma passageTime_le_joinEdge {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ω : Edge d n → Bool) {x u v y : Box d n} {w₁ w₂ : List (Box d n)}
    (h₁ : Walk x u w₁) (huv : adjacent u v) (h₂ : Walk v y w₂) :
    passageTime a b ω x y ≤ cost a b ω w₁ + edgeWeight a b ω s(u, v) + cost a b ω w₂ := by
  have hle := passageTime_le_walk_cost ha hab ω (walk_joinEdge h₁ huv h₂).1
  rwa [cost_joinEdge a b ω h₁ huv h₂] at hle

/-! ### 5. Splitting paths at edges and edge ordering -/

private lemma split_at_edge_raw {d n : ℕ} {p : List (Box d n)} {e : Edge d n}
    (he : e ∈ walkEdges p) :
    ∃ pre suf u v, p = pre ++ u :: v :: suf ∧ s(u, v) = e := by
  induction p with
  | nil => simp [walkEdges] at he
  | cons a t ih =>
    cases t with
    | nil => simp [walkEdges] at he
    | cons c r =>
      rw [walkEdges_cons_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨[], r, a, c, rfl, rfl⟩
      · obtain ⟨pre, suf, u, v, hp, huv⟩ := ih he'
        exact ⟨a :: pre, suf, u, v, by simp [hp], huv⟩

private lemma traverses_of_mem_walkEdges {d n : ℕ} {p : List (Box d n)} {u v : Box d n}
    (he : s(u, v) ∈ walkEdges p) :
    Traverses p u v ∨ Traverses p v u := by
  obtain ⟨pre, suf, u', v', hp, huv⟩ := split_at_edge_raw he
  rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨pre, suf, hp⟩
  · exact Or.inr ⟨pre, suf, hp⟩

private lemma not_traverses_rev {d n : ℕ} {p : List (Box d n)} (hnd : p.Nodup)
    {u v : Box d n} (h1 : Traverses p u v) (h2 : Traverses p v u) : False := by
  obtain ⟨pre₁, suf₁, rfl⟩ := h1
  obtain ⟨pre₂, suf₂, heq⟩ := h2
  have hnd1 : (u :: v :: suf₁).Nodup := (List.nodup_append.mp hnd).2.1
  have hne : u ≠ v := fun h => (List.nodup_cons.mp hnd1).1 (h ▸ List.mem_cons_self)
  rcases List.append_eq_append_iff.mp heq with ⟨l, _, htail⟩ | ⟨l, _, htail⟩
  · cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at htail
      exact hne htail.1
    | cons a l' =>
      simp only [List.cons_append, List.cons.injEq] at htail
      have hu_in : u ∈ v :: suf₁ := by
        rw [htail.2]
        simp
      exact (List.nodup_cons.mp hnd1).1 hu_in
  · have hnd2 : (v :: u :: suf₂).Nodup := by
      rw [heq] at hnd
      exact (List.nodup_append.mp hnd).2.1
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at htail
      exact hne htail.1.symm
    | cons a l' =>
      simp only [List.cons_append, List.cons.injEq] at htail
      have hv_in : v ∈ u :: suf₂ := by
        rw [htail.2]
        simp
      exact (List.nodup_cons.mp hnd2).1 hv_in

private lemma traverses_eq_of_nodup {d n : ℕ} {p : List (Box d n)} (hnd : p.Nodup)
    {u v u' v' : Box d n} (h1 : Traverses p u v) (h2 : Traverses p u' v')
    (hsym : s(u, v) = s(u', v')) : u = u' ∧ v = v' := by
  rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd h2 (not_traverses_rev hnd h1)

private lemma walk_of_append_cons_cons {d n : ℕ} {x y u v : Box d n}
    {pre suf : List (Box d n)} (hw : Walk x y (pre ++ u :: v :: suf)) :
    Walk x u (pre ++ [u]) ∧ Walk v y (v :: suf) ∧ adjacent u v ∧
      walkEdges (pre ++ u :: v :: suf) =
        walkEdges (pre ++ [u]) ++ [s(u, v)] ++ walkEdges (v :: suf) ∧
      (∀ (a b : ℝ) (ω : Edge d n → Bool),
        cost a b ω (pre ++ u :: v :: suf) =
          cost a b ω (pre ++ [u]) + edgeWeight a b ω s(u, v) + cost a b ω (v :: suf)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, by simp, ?_⟩
    · cases pre with
      | nil => simpa using hw.1
      | cons c t => simpa using hw.1
    · have hcat : pre ++ u :: v :: suf = (pre ++ [u]) ++ (v :: suf) := by simp
      rw [hcat] at hw
      exact isChain_of_append_left hw.2.2
  · refine ⟨rfl, ?_, ?_⟩
    · have hcat : pre ++ u :: v :: suf = (pre ++ [u]) ++ (v :: suf) := by simp
      have hgl := hw.2.1
      rw [hcat, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v suf)] at hgl
      exact hgl
    · have hcat : pre ++ u :: v :: suf = (pre ++ [u]) ++ (v :: suf) := by simp
      rw [hcat] at hw
      exact isChain_of_append_right hw.2.2
  · have hc : (u :: v :: suf).IsChain adjacent := isChain_of_append_right hw.2.2
    exact (List.isChain_cons_cons.mp hc).1
  · rw [walkEdges_append_cons, walkEdges_cons_cons]
    simp
  · intro a b ω
    rw [cost_append_cons, cost_cons_cons]
    ring

private lemma split_walk_at_traverses {d n : ℕ} {x y u v : Box d n}
    {p : List (Box d n)} (hw : Walk x y p) (ht : Traverses p u v) :
    ∃ pL pR, Walk x u pL ∧ Walk v y pR ∧ adjacent u v ∧
      walkEdges p = walkEdges pL ++ [s(u, v)] ++ walkEdges pR ∧
      (∀ (a b : ℝ) (ω : Edge d n → Bool),
        cost a b ω p = cost a b ω pL + edgeWeight a b ω s(u, v) + cost a b ω pR) := by
  obtain ⟨pre, suf, rfl⟩ := ht
  exact ⟨pre ++ [u], v :: suf, walk_of_append_cons_cons hw⟩

private lemma nodup_split_edges {α : Type*} {l₁ l₂ : List α} {e : α}
    (hnd : (l₁ ++ [e] ++ l₂).Nodup) :
    l₁.Nodup ∧ l₂.Nodup ∧ e ∉ l₁ ∧ e ∉ l₂ ∧ ∀ x, x ∈ l₁ → x ∉ l₂ := by
  have hnd' : (l₁ ++ e :: l₂).Nodup := by simpa [List.append_assoc] using hnd
  obtain ⟨h1, h2, hdisj⟩ := List.nodup_append.mp hnd'
  obtain ⟨he2, h2'⟩ := List.nodup_cons.mp h2
  refine ⟨h1, h2', ?_, he2, ?_⟩
  · intro he1
    exact hdisj e he1 e List.mem_cons_self rfl
  · intro x hx1 hx2
    exact hdisj x hx1 x (List.mem_cons_of_mem e hx2) rfl

private lemma before_total {d n : ℕ} {p : List (Box d n)} {e₁ e₂ : Edge d n}
    (h1 : e₁ ∈ walkEdges p) (h2 : e₂ ∈ walkEdges p) (hne : e₁ ≠ e₂) :
    Before p e₁ e₂ ∨ Before p e₂ e₁ := by
  obtain ⟨pre, suf, u, v, rfl, huv⟩ := split_at_edge_raw h1
  have hedges : walkEdges (pre ++ u :: v :: suf) =
      walkEdges (pre ++ [u]) ++ [e₁] ++ walkEdges (v :: suf) := by
    rw [walkEdges_append_cons, walkEdges_cons_cons, huv]
    simp
  rw [hedges] at h2
  simp only [List.mem_append, List.mem_singleton] at h2
  rcases h2 with (h2L | h2eq) | h2R
  · right
    obtain ⟨pre₂, suf₂, u₂, v₂, hsplit, huv₂⟩ := split_at_edge_raw h2L
    have hp : pre ++ u :: v :: suf = pre₂ ++ u₂ :: v₂ :: (suf₂ ++ v :: suf) := by
      have h1' : pre ++ u :: v :: suf = (pre ++ [u]) ++ (v :: suf) := by simp
      rw [h1', hsplit]
      simp
    have hlast : (v₂ :: suf₂).getLast? = some u := by
      have hgl : (pre ++ [u]).getLast? = some u := by simp
      rw [hsplit, show pre₂ ++ u₂ :: v₂ :: suf₂ = (pre₂ ++ [u₂]) ++ (v₂ :: suf₂) by simp,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v₂ suf₂)] at hgl
      exact hgl
    obtain ⟨mid, hmid⟩ := list_eq_append_singleton_of_getLast? hlast
    have he1mem : e₁ ∈ walkEdges (v₂ :: (suf₂ ++ v :: suf)) := by
      have hcat : v₂ :: (suf₂ ++ v :: suf) = (v₂ :: suf₂) ++ (v :: suf) := rfl
      rw [hcat, hmid, show (mid ++ [u]) ++ (v :: suf) = mid ++ u :: v :: suf by simp,
        walkEdges_append_cons, walkEdges_cons_cons, huv]
      simp
    exact ⟨pre₂, suf₂ ++ v :: suf, u₂, v₂, hp, huv₂, he1mem⟩
  · exact absurd h2eq.symm hne
  · left
    exact ⟨pre, suf, u, v, rfl, huv, h2R⟩

private lemma split_at_two_before {d n : ℕ} {x y : Box d n} {p : List (Box d n)}
    (hp : goodPath x y p) {e₁ e₂ : Edge d n} (hb : Before p e₁ e₂) :
    ∃ u₁ v₁ u₂ v₂ pL pM pR,
      s(u₁, v₁) = e₁ ∧ s(u₂, v₂) = e₂ ∧
      Traverses p u₁ v₁ ∧ Traverses p u₂ v₂ ∧
      Walk x u₁ pL ∧ Walk v₁ u₂ pM ∧ Walk v₂ y pR ∧
      adjacent u₁ v₁ ∧ adjacent u₂ v₂ ∧
      walkEdges p = walkEdges pL ++ [e₁] ++ walkEdges pM ++ [e₂] ++ walkEdges pR ∧
      (∀ (a b : ℝ) (ω : Edge d n → Bool),
        cost a b ω p = cost a b ω pL + edgeWeight a b ω e₁ +
          cost a b ω pM + edgeWeight a b ω e₂ + cost a b ω pR) := by
  obtain ⟨pre₁, suf₁, u₁, v₁, hp1, he₁, he₂R⟩ := hb
  have hw1 : Walk x y (pre₁ ++ u₁ :: v₁ :: suf₁) := hp1 ▸ ⟨hp.1, hp.2.1, hp.2.2.2⟩
  obtain ⟨hL, hR₁, hadj₁, hedges₁, hcost₁⟩ := walk_of_append_cons_cons hw1
  obtain ⟨pre₂, suf₂, u₂, v₂, hp2, he₂⟩ := split_at_edge_raw he₂R
  have hw2 : Walk v₁ y (pre₂ ++ u₂ :: v₂ :: suf₂) := hp2 ▸ hR₁
  obtain ⟨hM, hR, hadj₂, hedges₂, hcost₂⟩ := walk_of_append_cons_cons hw2
  have htr₂ : Traverses p u₂ v₂ :=
    ⟨pre₁ ++ u₁ :: pre₂, suf₂, by rw [hp1, hp2]; simp⟩
  refine ⟨u₁, v₁, u₂, v₂, pre₁ ++ [u₁], pre₂ ++ [u₂], v₂ :: suf₂,
    he₁, he₂, ⟨pre₁, suf₁, hp1⟩, htr₂, hL, hM, hR, hadj₁, hadj₂, ?_, ?_⟩
  · rw [hp1, hedges₁, hp2, hedges₂, he₁, he₂]
    simp [List.append_assoc]
  · intro a b ω
    rw [hp1, hcost₁, hp2, hcost₂, he₁, he₂]
    ring

private lemma exists_middle_of_before {d n : ℕ} {p : List (Box d n)}
    {a₁ a₂ a₃ : Edge d n} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hb : Before p a₁ a₂) (h3 : a₃ ∈ walkEdges p) :
    ∃ e₁ e₂ e₃, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      ({e₁, e₂, e₃} : Finset (Edge d n)) = {a₁, a₂, a₃} ∧
      ∃ pre suf u v, p = pre ++ u :: v :: suf ∧ s(u, v) = e₂ ∧
        e₁ ∈ walkEdges (pre ++ [u]) ∧ e₃ ∈ walkEdges (v :: suf) := by
  obtain ⟨pre₁, suf₁, u₁, v₁, hp1, ha1, ha2R⟩ := hb
  have hedges1 : walkEdges p = walkEdges (pre₁ ++ [u₁]) ++ [a₁] ++ walkEdges (v₁ :: suf₁) := by
    rw [hp1, walkEdges_append_cons, walkEdges_cons_cons, ha1]
    simp
  rw [hedges1] at h3
  simp only [List.mem_append, List.mem_singleton] at h3
  rcases h3 with (h3L | h3eq) | h3R
  · refine ⟨a₃, a₁, a₂, h13.symm, h23.symm, h12, ?_,
      pre₁, suf₁, u₁, v₁, hp1, ha1, h3L, ha2R⟩
    ext e; simp; tauto
  · exact absurd h3eq.symm h13
  · obtain ⟨pre₂, suf₂, u₂, v₂, hp2, ha2⟩ := split_at_edge_raw ha2R
    have hedges2 : walkEdges (v₁ :: suf₁) =
        walkEdges (pre₂ ++ [u₂]) ++ [a₂] ++ walkEdges (v₂ :: suf₂) := by
      rw [hp2, walkEdges_append_cons, walkEdges_cons_cons, ha2]
      simp
    rw [hedges2] at h3R
    simp only [List.mem_append, List.mem_singleton] at h3R
    rcases h3R with (h3M | h3eq) | h3RR
    · obtain ⟨pre₃, suf₃, u₃, v₃, hp3, ha3⟩ := split_at_edge_raw h3M
      have hhead2 : (pre₂ ++ [u₂]).head? = some v₁ := by
        have hcat : pre₂ ++ u₂ :: v₂ :: suf₂ = (pre₂ ++ [u₂]) ++ (v₂ :: suf₂) := by simp
        have h := congrArg List.head? hp2
        rw [hcat, List.head?_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (by simp))] at h
        exact h.symm
      have hhead3 : (pre₃ ++ [u₃]).head? = some v₁ := by
        have hcat : pre₃ ++ u₃ :: v₃ :: suf₃ = (pre₃ ++ [u₃]) ++ (v₃ :: suf₃) := by simp
        have h := congrArg List.head? hp3
        rw [hhead2, hcat,
          List.head?_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (by simp))] at h
        exact h.symm
      obtain ⟨midL, hmidL⟩ := list_eq_cons_of_head? hhead3
      have ha1mem : a₁ ∈ walkEdges ((pre₁ ++ u₁ :: pre₃) ++ [u₃]) := by
        have hcat : (pre₁ ++ u₁ :: pre₃) ++ [u₃] = pre₁ ++ u₁ :: (pre₃ ++ [u₃]) := by simp
        rw [hcat, hmidL, walkEdges_append_cons, walkEdges_cons_cons, ha1]
        simp
      have hlast3 : (v₃ :: suf₃).getLast? = some u₂ := by
        have hgl : (pre₂ ++ [u₂]).getLast? = some u₂ := by simp
        rw [hp3, show pre₃ ++ u₃ :: v₃ :: suf₃ = (pre₃ ++ [u₃]) ++ (v₃ :: suf₃) by simp,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v₃ suf₃)] at hgl
        exact hgl
      obtain ⟨midR, hmidR⟩ := list_eq_append_singleton_of_getLast? hlast3
      have ha2mem : a₂ ∈ walkEdges (v₃ :: (suf₃ ++ v₂ :: suf₂)) := by
        have hcat : v₃ :: (suf₃ ++ v₂ :: suf₂) = (v₃ :: suf₃) ++ (v₂ :: suf₂) := rfl
        rw [hcat, hmidR, show (midR ++ [u₂]) ++ (v₂ :: suf₂) = midR ++ u₂ :: v₂ :: suf₂ by simp,
          walkEdges_append_cons, walkEdges_cons_cons, ha2]
        simp
      have hp_eq : p = (pre₁ ++ u₁ :: pre₃) ++ u₃ :: v₃ :: (suf₃ ++ v₂ :: suf₂) := by
        have h2' : pre₂ ++ u₂ :: v₂ :: suf₂ = (pre₂ ++ [u₂]) ++ (v₂ :: suf₂) := by simp
        rw [hp1, hp2, h2', hp3]
        simp
      refine ⟨a₁, a₃, a₂, h13, h12, h23.symm, ?_,
        pre₁ ++ u₁ :: pre₃, suf₃ ++ v₂ :: suf₂, u₃, v₃, hp_eq, ha3, ha1mem, ha2mem⟩
      ext e; simp; tauto
    · exact absurd h3eq.symm h23
    · have hhead2 : (pre₂ ++ [u₂]).head? = some v₁ := by
        have hcat : pre₂ ++ u₂ :: v₂ :: suf₂ = (pre₂ ++ [u₂]) ++ (v₂ :: suf₂) := by simp
        have h := congrArg List.head? hp2
        rw [hcat, List.head?_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (by simp))] at h
        exact h.symm
      obtain ⟨midL, hmidL⟩ := list_eq_cons_of_head? hhead2
      have ha1mem : a₁ ∈ walkEdges ((pre₁ ++ u₁ :: pre₂) ++ [u₂]) := by
        have hcat : (pre₁ ++ u₁ :: pre₂) ++ [u₂] = pre₁ ++ u₁ :: (pre₂ ++ [u₂]) := by simp
        rw [hcat, hmidL, walkEdges_append_cons, walkEdges_cons_cons, ha1]
        simp
      have hp_eq : p = (pre₁ ++ u₁ :: pre₂) ++ u₂ :: v₂ :: suf₂ := by
        rw [hp1, hp2]; simp
      refine ⟨a₁, a₂, a₃, h12, h13, h23, rfl,
        pre₁ ++ u₁ :: pre₂, suf₂, u₂, v₂, hp_eq, ha2, ha1mem, h3RR⟩

private lemma exists_middle_of_three {d n : ℕ} {p : List (Box d n)}
    {k l m : Edge d n} (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
    (hk : k ∈ walkEdges p) (hl : l ∈ walkEdges p) (hm : m ∈ walkEdges p) :
    ∃ e₁ e₂ e₃, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      ({e₁, e₂, e₃} : Finset (Edge d n)) = {k, l, m} ∧
      ∃ pre suf u v, p = pre ++ u :: v :: suf ∧ s(u, v) = e₂ ∧
        e₁ ∈ walkEdges (pre ++ [u]) ∧ e₃ ∈ walkEdges (v :: suf) := by
  rcases before_total hk hl hkl with hkl' | hlk'
  · exact exists_middle_of_before hkl hkm hlm hkl' hm
  · obtain ⟨e₁, e₂, e₃, h12, h13, h23, hset, hrest⟩ :=
      exists_middle_of_before hkl.symm hlm hkm hlk' hm
    refine ⟨e₁, e₂, e₃, h12, h13, h23, ?_, hrest⟩
    rw [hset]; ext e; simp; tauto

/-! ### 6. First-order differences and Proposition 2.3 -/

private lemma first_diff_bounds {d n : ℕ}
    {a b : ℝ} (hab : a < b) {x y : Box d n} (hP : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) (e : Edge d n) :
    0 ≤ passageTime a b (setEdge ω e true) x y - passageTime a b (setEdge ω e false) x y ∧
      passageTime a b (setEdge ω e true) x y - passageTime a b (setEdge ω e false) x y ≤ b - a := by
  obtain ⟨pl, hpl, hcl⟩ := exists_geodesic a b (setEdge ω e false) hP
  obtain ⟨ph, hph, hch⟩ := exists_geodesic a b (setEdge ω e true) hP
  have hle_l := passageTime_le_cost a b (setEdge ω e false) hph
  have hle_h := passageTime_le_cost a b (setEdge ω e true) hpl
  have dh := cost_setEdge_diff a b ω e (unordered_edges_nodup ph hph.2.2.1)
  have dl := cost_setEdge_diff a b ω e (unordered_edges_nodup pl hpl.2.2.1)
  have dha : 0 ≤ cost a b (setEdge ω e true) ph - cost a b (setEdge ω e false) ph := by
    rw [dh]; split_ifs <;> linarith
  have dla : cost a b (setEdge ω e true) pl - cost a b (setEdge ω e false) pl ≤ b - a := by
    rw [dl]; split_ifs <;> linarith
  constructor <;> linarith

private lemma first_diff_eq_zero_of_not_ess {d n : ℕ}
    {a b : ℝ} (hab : a < b) {x y : Box d n} (hP : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) (e : Edge d n)
    (h : ¬ Ess a b (setEdge ω e false) x y e) :
    passageTime a b (setEdge ω e true) x y = passageTime a b (setEdge ω e false) x y := by
  have hmono := (first_diff_bounds hab hP ω e).1
  unfold Ess at h
  push Not at h
  obtain ⟨p, ⟨hp, hcp⟩, hnotmem⟩ := h
  have hle := passageTime_le_cost a b (setEdge ω e true) hp
  have hsame : cost a b (setEdge ω e true) p = cost a b (setEdge ω e false) p := by
    have hd := cost_setEdge_diff a b ω e (unordered_edges_nodup p hp.2.2.1)
    simp [hnotmem] at hd
    linarith
  linarith

private lemma first_diff_eq_sub_of_semiEss {d n : ℕ}
    {a b : ℝ} (hab : a < b) {x y : Box d n} (hP : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) (e : Edge d n)
    (h : SemiEss a b (setEdge ω e true) x y e) :
    passageTime a b (setEdge ω e true) x y - passageTime a b (setEdge ω e false) x y = b - a := by
  have hub := (first_diff_bounds hab hP ω e).2
  obtain ⟨p, ⟨hp, hcp⟩, hmem⟩ := h
  have hle := passageTime_le_cost a b (setEdge ω e false) hp
  have hdiff := cost_setEdge_diff a b ω e (unordered_edges_nodup p hp.2.2.1)
  simp [hmem] at hdiff
  linarith

private lemma geodesic_of_not_mem_false {d n : ℕ}
    {a b : ℝ} (hab : a < b) {x y : Box d n} (hP : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) (e : Edge d n) {p : List (Box d n)}
    (hg : IsGeodesic a b (setEdge ω e false) x y p) (hnot : e ∉ walkEdges p) :
    IsGeodesic a b (setEdge ω e true) x y p := by
  have hmono := (first_diff_bounds hab hP ω e).1
  have hle := passageTime_le_cost a b (setEdge ω e true) hg.1
  have hdiff := cost_setEdge_diff a b ω e (unordered_edges_nodup p hg.1.2.2.1)
  simp [hnot] at hdiff
  exact ⟨hg.1, by linarith [hg.2]⟩

private lemma geodesic_of_mem_true {d n : ℕ}
    {a b : ℝ} (hab : a < b) {x y : Box d n} (hP : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) (e : Edge d n) {p : List (Box d n)}
    (hg : IsGeodesic a b (setEdge ω e true) x y p) (hmem : e ∈ walkEdges p) :
    IsGeodesic a b (setEdge ω e false) x y p := by
  have hub := (first_diff_bounds hab hP ω e).2
  have hle := passageTime_le_cost a b (setEdge ω e false) hg.1
  have hdiff := cost_setEdge_diff a b ω e (unordered_edges_nodup p hg.1.2.2.1)
  simp [hmem] at hdiff
  exact ⟨hg.1, by linarith [hg.2]⟩

/-! ### 7. Three-edge environment and mixed-difference expansion -/

private def env3 {d n : ℕ}
    (ω : Edge d n → Bool) (k l m : Edge d n) (c₁ c₂ c₃ : Bool) : Edge d n → Bool :=
  setEdge (setEdge (setEdge ω k c₁) l c₂) m c₃

private lemma env3_k {d n : ℕ}
    (ω : Edge d n → Bool) {k l m : Edge d n} (hkl : k ≠ l) (hkm : k ≠ m)
    (c₁ c₂ c₃ : Bool) : env3 ω k l m c₁ c₂ c₃ k = c₁ := by
  simp [env3, setEdge, hkl, hkm]

private lemma env3_l {d n : ℕ}
    (ω : Edge d n → Bool) {k l m : Edge d n} (hlm : l ≠ m)
    (c₁ c₂ c₃ : Bool) : env3 ω k l m c₁ c₂ c₃ l = c₂ := by
  simp [env3, setEdge, hlm]

private lemma env3_m {d n : ℕ}
    (ω : Edge d n → Bool) (k l m : Edge d n)
    (c₁ c₂ c₃ : Bool) : env3 ω k l m c₁ c₂ c₃ m = c₃ := by
  simp [env3, setEdge]

private lemma setEdge_env3_k {d n : ℕ}
    (ω : Edge d n → Bool) {k l m : Edge d n} (hkl : k ≠ l) (hkm : k ≠ m)
    (c₁ c₂ c₃ c₁' : Bool) :
    setEdge (env3 ω k l m c₁ c₂ c₃) k c₁' = env3 ω k l m c₁' c₂ c₃ := by
  funext e
  by_cases hk : e = k
  · subst hk; simp [env3, setEdge, hkl, hkm]
  · simp [env3, setEdge, hk]

private lemma setEdge_env3_l {d n : ℕ}
    (ω : Edge d n → Bool) {k l m : Edge d n} (hlm : l ≠ m)
    (c₁ c₂ c₃ c₂' : Bool) :
    setEdge (env3 ω k l m c₁ c₂ c₃) l c₂' = env3 ω k l m c₁ c₂' c₃ := by
  funext e
  by_cases hl : e = l
  · subst hl; simp [env3, setEdge, hlm]
  · simp [env3, setEdge, hl]

private lemma setEdge_env3_m {d n : ℕ}
    (ω : Edge d n → Bool) (k l m : Edge d n)
    (c₁ c₂ c₃ c₃' : Bool) :
    setEdge (env3 ω k l m c₁ c₂ c₃) m c₃' = env3 ω k l m c₁ c₂ c₃' := by
  funext e
  by_cases hm : e = m
  · subst hm; simp [env3, setEdge]
  · simp [env3, setEdge, hm]

private lemma cost_env3_congr {d n : ℕ}
    (a b : ℝ) (ω : Edge d n → Bool) {k l m : Edge d n}
    (c₁ c₂ c₃ c₁' c₂' c₃' : Bool) {w : List (Box d n)}
    (hk : k ∈ walkEdges w → c₁ = c₁')
    (hl : l ∈ walkEdges w → c₂ = c₂')
    (hm : m ∈ walkEdges w → c₃ = c₃') :
    cost a b (env3 ω k l m c₁ c₂ c₃) w = cost a b (env3 ω k l m c₁' c₂' c₃') w := by
  apply cost_congr
  intro e he
  by_cases em : e = m
  · subst em; simp [env3, setEdge, hm he]
  · by_cases el : e = l
    · subst el; simp [env3, setEdge, em, hl he]
    · by_cases ek : e = k
      · subst ek; simp [env3, setEdge, em, el, hk he]
      · simp [env3, setEdge, em, el, ek]

private lemma mixed_insert {d n : ℕ} (a b : ℝ) (x y : Box d n)
    (S : Finset (Edge d n)) (ω : Edge d n → Bool) (e : Edge d n) (hn : e ∉ S) :
    mixedDifference a b x y (insert e S) ω =
      mixedDifference a b x y S (setEdge ω e true) -
      mixedDifference a b x y S (setEdge ω e false) := by
  classical
  unfold mixedDifference
  rw [Finset.sum_powerset_insert hn]
  have hneg (T : Finset (Edge d n)) (hT : T ∈ S.powerset) :
      (-1 : ℝ) ^ ((insert e S).card - T.card) *
        passageTime a b (fun v => if v ∈ insert e S then decide (v ∈ T) else ω v) x y =
        -((-1 : ℝ) ^ (S.card - T.card) *
          passageTime a b (fun v => if v ∈ S then decide (v ∈ T) else setEdge ω e false v) x y) := by
    have sub := Finset.mem_powerset.mp hT
    have hcard : T.card ≤ S.card := Finset.card_le_card sub
    have hTn : e ∉ T := fun h => hn (sub h)
    have hpow : (insert e S).card - T.card = (S.card - T.card) + 1 := by
      rw [Finset.card_insert_of_notMem hn]
      omega
    have hE : (fun v => if v ∈ insert e S then decide (v ∈ T) else ω v) =
        (fun v => if v ∈ S then decide (v ∈ T) else setEdge ω e false v) := by
      funext v
      by_cases hv : v = e
      · subst v; simp [hn, hTn, setEdge]
      · simp [Finset.mem_insert, hv, setEdge]
    rw [hpow, pow_succ, hE]
    ring
  have hpos (T : Finset (Edge d n)) (hT : T ∈ S.powerset) :
      (-1 : ℝ) ^ ((insert e S).card - (insert e T).card) *
        passageTime a b (fun v => if v ∈ insert e S then decide (v ∈ insert e T) else ω v) x y =
        (-1 : ℝ) ^ (S.card - T.card) *
          passageTime a b (fun v => if v ∈ S then decide (v ∈ T) else setEdge ω e true v) x y := by
    have sub := Finset.mem_powerset.mp hT
    have hTn : e ∉ T := fun h => hn (sub h)
    have hpow : (insert e S).card - (insert e T).card = S.card - T.card := by
      rw [Finset.card_insert_of_notMem hn, Finset.card_insert_of_notMem hTn]
      omega
    have hE : (fun v => if v ∈ insert e S then decide (v ∈ insert e T) else ω v) =
        (fun v => if v ∈ S then decide (v ∈ T) else setEdge ω e true v) := by
      funext v
      by_cases hv : v = e
      · subst v; simp [hn, setEdge]
      · simp [Finset.mem_insert, hv, setEdge]
    rw [hpow, hE]
  rw [Finset.sum_congr rfl hneg, Finset.sum_congr rfl hpos, Finset.sum_neg_distrib]
  ring

private lemma mixed_empty {d n : ℕ} (a b : ℝ) (x y : Box d n) (ω : Edge d n → Bool) :
    mixedDifference a b x y ∅ ω = passageTime a b ω x y := by
  classical
  simp [mixedDifference]

private noncomputable def diff3 {d n : ℕ}
    (a b : ℝ) (x y : Box d n) (ω : Edge d n → Bool) (k l m : Edge d n) : ℝ :=
  let f c₁ c₂ c₃ := passageTime a b (env3 ω k l m c₁ c₂ c₃) x y
  f true true true - f true true false - f true false true + f true false false -
    f false true true + f false true false + f false false true - f false false false

private lemma mixedDifference_triple {d n : ℕ}
    (a b : ℝ) (x y : Box d n) (ω : Edge d n → Bool) {k l m : Edge d n}
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    mixedDifference a b x y {k, l, m} ω = diff3 a b x y ω k l m := by
  have hk_not : k ∉ insert l (insert m (∅ : Finset (Edge d n))) := by simp [hkl, hkm]
  have hl_not : l ∉ insert m (∅ : Finset (Edge d n)) := by simp [hlm]
  have hm_not : m ∉ (∅ : Finset (Edge d n)) := by simp
  change mixedDifference a b x y (insert k (insert l (insert m ∅))) ω = diff3 a b x y ω k l m
  rw [mixed_insert a b x y _ ω k hk_not]
  rw [mixed_insert a b x y _ _ l hl_not, mixed_insert a b x y _ _ l hl_not]
  rw [mixed_insert a b x y _ _ m hm_not, mixed_insert a b x y _ _ m hm_not,
    mixed_insert a b x y _ _ m hm_not, mixed_insert a b x y _ _ m hm_not]
  simp only [mixed_empty, diff3, env3]
  ring

private lemma diff3_perm {d n : ℕ}
    (a b : ℝ) (x y : Box d n) (ω : Edge d n → Bool)
    {k l m k' l' m' : Edge d n}
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
    (hkl' : k' ≠ l') (hkm' : k' ≠ m') (hlm' : l' ≠ m')
    (hset : ({k, l, m} : Finset (Edge d n)) = {k', l', m'}) :
    diff3 a b x y ω k l m = diff3 a b x y ω k' l' m' := by
  rw [← mixedDifference_triple a b x y ω hkl hkm hlm, hset,
    mixedDifference_triple a b x y ω hkl' hkm' hlm']

/-! ### 8. Upper bound: Theorem 5.1 -/

private lemma theorem_5_1_ordered {d n : ℕ}
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {x y : Box d n} (hP : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) {k l m : Edge d n}
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
    {γ : List (Box d n)} (hγ : IsGeodesic a b (env3 ω k l m false false false) x y γ)
    {pre suf : List (Box d n)} {u v : Box d n}
    (hγ_eq : γ = pre ++ u :: v :: suf) (huv : s(u, v) = l)
    (hkL : k ∈ walkEdges (pre ++ [u])) (hmR : m ∈ walkEdges (v :: suf)) :
    diff3 a b x y ω k l m ≤ b - a := by
  let f c₁ c₂ c₃ := passageTime a b (env3 ω k l m c₁ c₂ c₃) x y
  have hbk (c₂ c₃ : Bool) : 0 ≤ f true c₂ c₃ - f false c₂ c₃ ∧ f true c₂ c₃ - f false c₂ c₃ ≤ b - a := by
    have h := first_diff_bounds hab hP (env3 ω k l m false c₂ c₃) k
    simpa [f, setEdge_env3_k ω hkl hkm] using h
  have hbl (c₁ c₃ : Bool) : 0 ≤ f c₁ true c₃ - f c₁ false c₃ ∧ f c₁ true c₃ - f c₁ false c₃ ≤ b - a := by
    have h := first_diff_bounds hab hP (env3 ω k l m c₁ false c₃) l
    simpa [f, setEdge_env3_l ω hlm] using h
  have hbm (c₁ c₂ : Bool) : 0 ≤ f c₁ c₂ true - f c₁ c₂ false ∧ f c₁ c₂ true - f c₁ c₂ false ≤ b - a := by
    have h := first_diff_bounds hab hP (env3 ω k l m c₁ c₂ false) m
    simpa [f, setEdge_env3_m ω k l m] using h
  by_cases hEl : Ess a b (env3 ω k l m true false true) x y l
  · by_cases hSk : SemiEss a b (env3 ω k l m true false true) x y k
    · have hdk : f true false true - f false false true = b - a := by
        have h := first_diff_eq_sub_of_semiEss hab hP (env3 ω k l m true false true) k
        rw [setEdge_env3_k ω hkl hkm] at h
        have h' := h hSk
        simpa [f, setEdge_env3_k ω hkl hkm] using h'
      change f true true true - f true true false - f true false true + f true false false -
        f false true true + f false true false + f false false true - f false false false ≤ b - a
      linarith [(hbk true true).2, (hbk true false).1, (hbk false false).2]
    · by_cases hSm : SemiEss a b (env3 ω k l m true false true) x y m
      · have hdm : f true false true - f true false false = b - a := by
          have h := first_diff_eq_sub_of_semiEss hab hP (env3 ω k l m true false true) m
          rw [setEdge_env3_m ω k l m] at h
          have h' := h hSm
          simpa [f, setEdge_env3_m ω k l m] using h'
        change f true true true - f true true false - f true false true + f true false false -
          f false true true + f false true false + f false false true - f false false false ≤ b - a
        linarith [(hbm true true).2, (hbm false true).1, (hbm false false).2]
      · obtain ⟨γ₂, hγ₂⟩ := exists_geodesic a b (env3 ω k l m true false true) hP
        have hl2 : l ∈ walkEdges γ₂ := hEl γ₂ hγ₂
        have hk2 : k ∉ walkEdges γ₂ := fun h => hSk ⟨γ₂, hγ₂, h⟩
        have hm2 : m ∉ walkEdges γ₂ := fun h => hSm ⟨γ₂, hγ₂, h⟩
        have hw1 : Walk x y (pre ++ u :: v :: suf) := hγ_eq ▸ ⟨hγ.1.1, hγ.1.2.1, hγ.1.2.2.2⟩
        obtain ⟨hL1, hR1, hadj1, hedges1, hcost1⟩ := walk_of_append_cons_cons hw1
        have hnd1 : (walkEdges (pre ++ [u]) ++ [l] ++ walkEdges (v :: suf)).Nodup := by
          have hnd := unordered_edges_nodup γ hγ.1.2.2.1
          rwa [hγ_eq, hedges1, huv] at hnd
        obtain ⟨_, _, hl_notL1, hl_notR1, hdisj1⟩ := nodup_split_edges hnd1
        have hm_notL1 : m ∉ walkEdges (pre ++ [u]) := fun h => hdisj1 m h hmR
        have hk_notR1 : k ∉ walkEdges (v :: suf) := hdisj1 k hkL
        obtain ⟨pre₂, suf₂, u₂, v₂, hγ₂_eq, huv₂⟩ := split_at_edge_raw hl2
        have hw2 : Walk x y (pre₂ ++ u₂ :: v₂ :: suf₂) :=
          hγ₂_eq ▸ ⟨hγ₂.1.1, hγ₂.1.2.1, hγ₂.1.2.2.2⟩
        obtain ⟨hL2, hR2, _, hedges2, hcost2⟩ := walk_of_append_cons_cons hw2
        have hnd2 : (walkEdges (pre₂ ++ [u₂]) ++ [l] ++ walkEdges (v₂ :: suf₂)).Nodup := by
          have hnd := unordered_edges_nodup γ₂ hγ₂.1.2.2.1
          rwa [hγ₂_eq, hedges2, huv₂] at hnd
        obtain ⟨_, _, hl_notL2, hl_notR2, _⟩ := nodup_split_edges hnd2
        have hk_notL2 : k ∉ walkEdges (pre₂ ++ [u₂]) := fun h =>
          hk2 (by rw [hγ₂_eq, hedges2]; simp [h])
        have hk_notR2 : k ∉ walkEdges (v₂ :: suf₂) := fun h =>
          hk2 (by rw [hγ₂_eq, hedges2]; simp [h])
        have hm_notL2 : m ∉ walkEdges (pre₂ ++ [u₂]) := fun h =>
          hm2 (by rw [hγ₂_eq, hedges2]; simp [h])
        have hm_notR2 : m ∉ walkEdges (v₂ :: suf₂) := fun h =>
          hm2 (by rw [hγ₂_eq, hedges2]; simp [h])
        have hf_fff : f false false false =
            cost a b (env3 ω k l m false false false) (pre ++ [u]) + a +
              cost a b (env3 ω k l m false false false) (v :: suf) := by
          have h1 := hγ.2
          rw [hγ_eq, hcost1, huv] at h1
          have hwl : edgeWeight a b (env3 ω k l m false false false) l = a := by
            simp [edgeWeight, env3_l ω hlm]
          linarith
        have hf_tft : f true false true =
            cost a b (env3 ω k l m true false true) (pre₂ ++ [u₂]) + a +
              cost a b (env3 ω k l m true false true) (v₂ :: suf₂) := by
          have h2 := hγ₂.2
          rw [hγ₂_eq, hcost2, huv₂] at h2
          have hwl : edgeWeight a b (env3 ω k l m true false true) l = a := by
            simp [edgeWeight, env3_l ω hlm]
          linarith
        have hsplice : f false false true + f true false false ≤
            f false false false + f true false true := by
          have hcL1 : cost a b (env3 ω k l m false false true) (pre ++ [u]) =
              cost a b (env3 ω k l m false false false) (pre ++ [u]) :=
            cost_env3_congr a b ω _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)
              (fun h => absurd h hm_notL1)
          have hcR1 : cost a b (env3 ω k l m true false false) (v :: suf) =
              cost a b (env3 ω k l m false false false) (v :: suf) :=
            cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notR1)
              (fun _ => rfl) (fun _ => rfl)
          have hcL2 : cost a b (env3 ω k l m true false false) (pre₂ ++ [u₂]) =
              cost a b (env3 ω k l m true false true) (pre₂ ++ [u₂]) :=
            cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notL2)
              (fun h => absurd h hl_notL2) (fun h => absurd h hm_notL2)
          have hcR2 : cost a b (env3 ω k l m false false true) (v₂ :: suf₂) =
              cost a b (env3 ω k l m true false true) (v₂ :: suf₂) :=
            cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notR2)
              (fun h => absurd h hl_notR2) (fun h => absurd h hm_notR2)
          rcases Sym2.eq_iff.mp (huv₂.trans huv.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h1 := passageTime_le_joinEdge ha hab (env3 ω k l m false false true) hL1 hadj1 hR2
            have h2 := passageTime_le_joinEdge ha hab (env3 ω k l m true false false) hL2 hadj1 hR1
            have hw1' : edgeWeight a b (env3 ω k l m false false true) s(u₂, v₂) = a := by
              rw [huv]; simp [edgeWeight, env3_l ω hlm]
            have hw2' : edgeWeight a b (env3 ω k l m true false false) s(u₂, v₂) = a := by
              rw [huv]; simp [edgeWeight, env3_l ω hlm]
            change f false false true ≤ _ at h1
            change f true false false ≤ _ at h2
            linarith
          · have h1 := passageTime_le_splice ha hab (env3 ω k l m false false true) hL1 hR2
            have h2 := passageTime_le_splice ha hab (env3 ω k l m true false false) hL2 hR1
            change f false false true ≤ _ at h1
            change f true false false ≤ _ at h2
            linarith
        change f true true true - f true true false - f true false true + f true false false -
          f false true true + f false true false + f false false true - f false false false ≤ b - a
        linarith [(hbk true true).2, (hbk true false).1]
  · have hdl : f true true true = f true false true := by
      have h := first_diff_eq_zero_of_not_ess hab hP (env3 ω k l m true false true) l
      rw [setEdge_env3_l ω hlm] at h
      have h' := h hEl
      simpa [f, setEdge_env3_l ω hlm] using h'
    change f true true true - f true true false - f true false true + f true false false -
      f false true true + f false true false + f false false true - f false false false ≤ b - a
    linarith [(hbl false true).1, (hbl true false).1, (hbl false false).2]

private lemma theorem_5_1 {d n : ℕ}
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {x y : Box d n} (hP : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) {k l m : Edge d n}
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    diff3 a b x y ω k l m ≤ b - a := by
  let f c₁ c₂ c₃ := passageTime a b (env3 ω k l m c₁ c₂ c₃) x y
  have hbk (c₂ c₃ : Bool) : 0 ≤ f true c₂ c₃ - f false c₂ c₃ ∧ f true c₂ c₃ - f false c₂ c₃ ≤ b - a := by
    have h := first_diff_bounds hab hP (env3 ω k l m false c₂ c₃) k
    simpa [f, setEdge_env3_k ω hkl hkm] using h
  have hbl (c₁ c₃ : Bool) : 0 ≤ f c₁ true c₃ - f c₁ false c₃ ∧ f c₁ true c₃ - f c₁ false c₃ ≤ b - a := by
    have h := first_diff_bounds hab hP (env3 ω k l m c₁ false c₃) l
    simpa [f, setEdge_env3_l ω hlm] using h
  have hbm (c₁ c₂ : Bool) : 0 ≤ f c₁ c₂ true - f c₁ c₂ false ∧ f c₁ c₂ true - f c₁ c₂ false ≤ b - a := by
    have h := first_diff_bounds hab hP (env3 ω k l m c₁ c₂ false) m
    simpa [f, setEdge_env3_m ω k l m] using h
  by_cases hEk : Ess a b (env3 ω k l m false false false) x y k
  · by_cases hEl : Ess a b (env3 ω k l m false false false) x y l
    · by_cases hEm : Ess a b (env3 ω k l m false false false) x y m
      · obtain ⟨γ, hγ⟩ := exists_geodesic a b (env3 ω k l m false false false) hP
        obtain ⟨e₁, e₂, e₃, h12, h13, h23, hset, pre, suf, u, v, hγ_eq, huv, h1L, h3R⟩ :=
          exists_middle_of_three hkl hkm hlm (hEk γ hγ) (hEl γ hγ) (hEm γ hγ)
        rw [diff3_perm a b x y ω hkl hkm hlm h12 h13 h23 hset.symm]
        have henv : env3 ω e₁ e₂ e₃ false false false = env3 ω k l m false false false := by
          funext e
          have hmem : (e ∈ ({e₁, e₂, e₃} : Finset (Edge d n))) ↔
              e ∈ ({k, l, m} : Finset (Edge d n)) := by rw [hset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          by_cases h : e = k ∨ e = l ∨ e = m
          · have h' := hmem.mpr h
            rcases h with rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl <;>
              simp [env3, setEdge]
          · have h' : ¬ (e = e₁ ∨ e = e₂ ∨ e = e₃) := fun hx => h (hmem.mp hx)
            push Not at h h'
            simp [env3, setEdge, h.1, h.2.1, h.2.2, h'.1, h'.2.1, h'.2.2]
        rw [← henv] at hγ
        exact theorem_5_1_ordered ha hab hP ω h12 h13 h23 hγ hγ_eq huv h1L h3R
      · have hdm : f false false true = f false false false := by
          have h := first_diff_eq_zero_of_not_ess hab hP (env3 ω k l m false false false) m
          rw [setEdge_env3_m ω k l m] at h
          have h' := h hEm
          simpa [f, setEdge_env3_m ω k l m] using h'
        change f true true true - f true true false - f true false true + f true false false -
          f false true true + f false true false + f false false true - f false false false ≤ b - a
        linarith [(hbm true true).2, (hbm true false).1, (hbm false true).1]
    · have hdl : f false true false = f false false false := by
        have h := first_diff_eq_zero_of_not_ess hab hP (env3 ω k l m false false false) l
        rw [setEdge_env3_l ω hlm] at h
        have h' := h hEl
        simpa [f, setEdge_env3_l ω hlm] using h'
      change f true true true - f true true false - f true false true + f true false false -
        f false true true + f false true false + f false false true - f false false false ≤ b - a
      linarith [(hbl true true).2, (hbl true false).1, (hbl false true).1]
  · have hdk : f true false false = f false false false := by
      have h := first_diff_eq_zero_of_not_ess hab hP (env3 ω k l m false false false) k
      rw [setEdge_env3_k ω hkl hkm] at h
      have h' := h hEk
      simpa [f, setEdge_env3_k ω hkl hkm] using h'
    change f true true true - f true true false - f true false true + f true false false -
      f false true true + f false true false + f false false true - f false false false ≤ b - a
    linarith [(hbk true true).2, (hbk true false).1, (hbk false true).1]

/-! ### 9. Direction switching: Propositions 5.2, 5.3, 5.5, and 5.7 -/

private lemma prop_5_2 {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {x y u v : Box d n} (τ : Edge d n → Bool) {μ₁ μ₂ : List (Box d n)}
    (h1 : IsGeodesic a b τ x y μ₁) (h2 : IsGeodesic a b τ x y μ₂)
    (ht1 : Traverses μ₁ u v) (ht2 : Traverses μ₂ v u) : False := by
  obtain ⟨L1, R1, hL1, hR1, _, _, hc1⟩ :=
    split_walk_at_traverses ⟨h1.1.1, h1.1.2.1, h1.1.2.2.2⟩ ht1
  obtain ⟨L2, R2, hL2, hR2, _, _, hc2⟩ :=
    split_walk_at_traverses ⟨h2.1.1, h2.1.2.1, h2.1.2.2.2⟩ ht2
  have hs1 := passageTime_le_splice ha hab τ hL1 hR2
  have hs2 := passageTime_le_splice ha hab τ hL2 hR1
  have h1c := h1.2
  have h2c := h2.2
  rw [hc1] at h1c
  rw [hc2, Sym2.eq_swap] at h2c
  have hpos := edgeWeight_pos ha hab τ s(u, v)
  linarith

private lemma prop_5_3 {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {x y u v : Box d n} (hP : ∃ p, goodPath x y p)
    (τ : Edge d n → Bool) (z : Edge d n) {pa pb : List (Box d n)}
    (ha_g : IsGeodesic a b (setEdge τ z false) x y pa)
    (hb_g : IsGeodesic a b (setEdge τ z true) x y pb)
    (hta : Traverses pa u v) (htb : Traverses pb v u) : False := by
  obtain ⟨La, Ra, hLa, hRa, _, hea, hca⟩ :=
    split_walk_at_traverses ⟨ha_g.1.1, ha_g.1.2.1, ha_g.1.2.2.2⟩ hta
  obtain ⟨Lb, Rb, hLb, hRb, _, heb, hcb⟩ :=
    split_walk_at_traverses ⟨hb_g.1.1, hb_g.1.2.1, hb_g.1.2.2.2⟩ htb
  have hnda := unordered_edges_nodup pa ha_g.1.2.2.1
  rw [hea] at hnda
  obtain ⟨_, _, he_notLa, he_notRa, hdisja⟩ := nodup_split_edges hnda
  have hndb := unordered_edges_nodup pb hb_g.1.2.2.1
  rw [heb, Sym2.eq_swap] at hndb
  obtain ⟨_, _, he_notLb, he_notRb, _⟩ := nodup_split_edges hndb
  by_cases hze : z = s(u, v)
  · subst hze
    have hs1 := passageTime_le_splice ha hab (setEdge τ s(u, v) false) hLa hRb
    have hs2 := passageTime_le_splice ha hab (setEdge τ s(u, v) true) hLb hRa
    have hc1 := ha_g.2
    have hc2 := hb_g.2
    have hswap : s(v, u) = s(u, v) := Sym2.eq_swap
    rw [hca] at hc1
    rw [hcb, hswap] at hc2
    have hwa : edgeWeight a b (setEdge τ s(u, v) false) s(u, v) = a := by
      simp [edgeWeight, setEdge]
    have hwb : edgeWeight a b (setEdge τ s(u, v) true) s(u, v) = b := by
      simp [edgeWeight, setEdge]
    have hRa_eq : cost a b (setEdge τ s(u, v) true) Ra =
        cost a b (setEdge τ s(u, v) false) Ra := by
      rw [cost_setEdge_of_not_mem _ _ _ _ he_notRa, cost_setEdge_of_not_mem _ _ _ _ he_notRa]
    have hRb_eq : cost a b (setEdge τ s(u, v) false) Rb =
        cost a b (setEdge τ s(u, v) true) Rb := by
      rw [cost_setEdge_of_not_mem _ _ _ _ he_notRb, cost_setEdge_of_not_mem _ _ _ _ he_notRb]
    linarith
  · have hz_not_b : z ∉ walkEdges pb := by
      intro hmem
      exact prop_5_2 ha hab (setEdge τ z false) ha_g
        (geodesic_of_mem_true hab hP τ z hb_g hmem) hta htb
    have hz_in_a : z ∈ walkEdges pa := by
      by_contra hnot
      exact prop_5_2 ha hab (setEdge τ z true)
        (geodesic_of_not_mem_false hab hP τ z ha_g hnot) hb_g hta htb
    have hz_notLb : z ∉ walkEdges Lb := fun h => hz_not_b (by rw [heb]; simp [h])
    have hz_notRb : z ∉ walkEdges Rb := fun h => hz_not_b (by rw [heb]; simp [h])
    rw [hea] at hz_in_a
    simp only [List.mem_append, List.mem_singleton] at hz_in_a
    rcases hz_in_a with (hzLa | hzeq) | hzRa
    · have hz_notRa : z ∉ walkEdges Ra := hdisja z hzLa
      have hs1 := passageTime_le_splice ha hab (setEdge τ z false) hLa hRb
      have hs2 := passageTime_le_splice ha hab (setEdge τ z true) hLb hRa
      have hc1 := ha_g.2
      have hc2 := hb_g.2
      rw [hca] at hc1
      rw [hcb, Sym2.eq_swap] at hc2
      have hRa_eq : cost a b (setEdge τ z true) Ra = cost a b (setEdge τ z false) Ra := by
        rw [cost_setEdge_of_not_mem _ _ _ _ hz_notRa, cost_setEdge_of_not_mem _ _ _ _ hz_notRa]
      have hRb_eq : cost a b (setEdge τ z false) Rb = cost a b (setEdge τ z true) Rb := by
        rw [cost_setEdge_of_not_mem _ _ _ _ hz_notRb, cost_setEdge_of_not_mem _ _ _ _ hz_notRb]
      have hpos1 := edgeWeight_pos ha hab (setEdge τ z false) s(u, v)
      have hpos2 := edgeWeight_pos ha hab (setEdge τ z true) s(u, v)
      linarith
    · exact absurd hzeq hze
    · have hz_notLa : z ∉ walkEdges La := fun h => hdisja z h hzRa
      have hs1 := passageTime_le_splice ha hab (setEdge τ z false) hLb hRa
      have hs2 := passageTime_le_splice ha hab (setEdge τ z true) hLa hRb
      have hc1 := ha_g.2
      have hc2 := hb_g.2
      rw [hca] at hc1
      rw [hcb, Sym2.eq_swap] at hc2
      have hLa_eq : cost a b (setEdge τ z true) La = cost a b (setEdge τ z false) La := by
        rw [cost_setEdge_of_not_mem _ _ _ _ hz_notLa, cost_setEdge_of_not_mem _ _ _ _ hz_notLa]
      have hLb_eq : cost a b (setEdge τ z false) Lb = cost a b (setEdge τ z true) Lb := by
        rw [cost_setEdge_of_not_mem _ _ _ _ hz_notLb, cost_setEdge_of_not_mem _ _ _ _ hz_notLb]
      have hpos1 := edgeWeight_pos ha hab (setEdge τ z false) s(u, v)
      have hpos2 := edgeWeight_pos ha hab (setEdge τ z true) s(u, v)
      linarith

private lemma prop_5_7 {d n : ℕ}
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {x y u v : Box d n} (hP : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) {k l m : Edge d n}
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) (huv : s(u, v) = k)
    {lp μp : List (Box d n)}
    (hlp : IsGeodesic a b (env3 ω k l m false false true) x y lp)
    (hμ : IsGeodesic a b (env3 ω k l m false true false) x y μp)
    (htlp : Traverses lp u v) (htμ : Traverses μp v u) :
    -(b - a) ≤ diff3 a b x y ω k l m := by
  have hl_in_lp : l ∈ walkEdges lp := by
    by_contra hnot
    have hlp_ftt : IsGeodesic a b (env3 ω k l m false true true) x y lp := by
      have h := geodesic_of_not_mem_false hab hP (env3 ω k l m false false true) l (p := lp)
      rw [setEdge_env3_l ω hlm, setEdge_env3_l ω hlm] at h
      exact h hlp hnot
    have hμ' : IsGeodesic a b (setEdge (env3 ω k l m false true false) m false) x y μp := by
      rwa [setEdge_env3_m ω k l m]
    have hlp' : IsGeodesic a b (setEdge (env3 ω k l m false true false) m true) x y lp := by
      rwa [setEdge_env3_m ω k l m]
    exact prop_5_3 ha hab hP (env3 ω k l m false true false) m hμ' hlp' htμ htlp
  have hm_in_μ : m ∈ walkEdges μp := by
    by_contra hnot
    have hμ_ftt : IsGeodesic a b (env3 ω k l m false true true) x y μp := by
      have h := geodesic_of_not_mem_false hab hP (env3 ω k l m false true false) m (p := μp)
      rw [setEdge_env3_m ω k l m, setEdge_env3_m ω k l m] at h
      exact h hμ hnot
    have hlp' : IsGeodesic a b (setEdge (env3 ω k l m false false true) l false) x y lp := by
      rwa [setEdge_env3_l ω hlm]
    have hμ' : IsGeodesic a b (setEdge (env3 ω k l m false false true) l true) x y μp := by
      rwa [setEdge_env3_l ω hlm]
    exact prop_5_3 ha hab hP (env3 ω k l m false false true) l hlp' hμ' htlp htμ
  have hm_not_lp : m ∉ walkEdges lp := by
    intro hmem
    have hlp_fff : IsGeodesic a b (env3 ω k l m false false false) x y lp := by
      have h := geodesic_of_mem_true hab hP (env3 ω k l m false false true) m (p := lp)
      rw [setEdge_env3_m ω k l m, setEdge_env3_m ω k l m] at h
      exact h hlp hmem
    have hlp' : IsGeodesic a b (setEdge (env3 ω k l m false false false) l false) x y lp := by
      rwa [setEdge_env3_l ω hlm]
    have hμ' : IsGeodesic a b (setEdge (env3 ω k l m false false false) l true) x y μp := by
      rwa [setEdge_env3_l ω hlm]
    exact prop_5_3 ha hab hP (env3 ω k l m false false false) l hlp' hμ' htlp htμ
  have hl_not_μ : l ∉ walkEdges μp := by
    intro hmem
    have hμ_fff : IsGeodesic a b (env3 ω k l m false false false) x y μp := by
      have h := geodesic_of_mem_true hab hP (env3 ω k l m false true false) l (p := μp)
      rw [setEdge_env3_l ω hlm, setEdge_env3_l ω hlm] at h
      exact h hμ hmem
    have hμ' : IsGeodesic a b (setEdge (env3 ω k l m false false false) m false) x y μp := by
      rwa [setEdge_env3_m ω k l m]
    have hlp' : IsGeodesic a b (setEdge (env3 ω k l m false false false) m true) x y lp := by
      rwa [setEdge_env3_m ω k l m]
    exact prop_5_3 ha hab hP (env3 ω k l m false false false) m hμ' hlp' htμ htlp
  obtain ⟨lL, lR, hwlL, hwlR, _, help, hclp⟩ :=
    split_walk_at_traverses ⟨hlp.1.1, hlp.1.2.1, hlp.1.2.2.2⟩ htlp
  obtain ⟨μL, μR, hμL, hμR, _, heμ, hcμ⟩ :=
    split_walk_at_traverses ⟨hμ.1.1, hμ.1.2.1, hμ.1.2.2.2⟩ htμ
  have hndl : (walkEdges lL ++ [k] ++ walkEdges lR).Nodup := by
    have h := unordered_edges_nodup lp hlp.1.2.2.1
    rwa [help, huv] at h
  have hndμ : (walkEdges μL ++ [k] ++ walkEdges μR).Nodup := by
    have h := unordered_edges_nodup μp hμ.1.2.2.1
    rwa [heμ, Sym2.eq_swap, huv] at h
  obtain ⟨hndlL, hndlR, hk_notlL, hk_notlR, hdisjl⟩ := nodup_split_edges hndl
  obtain ⟨hndμL, hndμR, hk_notμL, hk_notμR, hdisjμ⟩ := nodup_split_edges hndμ
  have hm_notlL : m ∉ walkEdges lL := fun h => hm_not_lp (by rw [help]; simp [h])
  have hm_notlR : m ∉ walkEdges lR := fun h => hm_not_lp (by rw [help]; simp [h])
  have hl_notμL : l ∉ walkEdges μL := fun h => hl_not_μ (by rw [heμ]; simp [h])
  have hl_notμR : l ∉ walkEdges μR := fun h => hl_not_μ (by rw [heμ]; simp [h])
  let f c₁ c₂ c₃ := passageTime a b (env3 ω k l m c₁ c₂ c₃) x y
  have hmono1 : f false true true ≤ f true true true := by
    have h := (first_diff_bounds hab hP (env3 ω k l m false true true) k).1
    simpa [f, setEdge_env3_k ω hkl hkm] using h
  have hmono2 : f false false false ≤ f true false false := by
    have h := (first_diff_bounds hab hP (env3 ω k l m false false false) k).1
    simpa [f, setEdge_env3_k ω hkl hkm] using h
  have hf_fft : f false false true =
      cost a b (env3 ω k l m false false false) lL + a +
        cost a b (env3 ω k l m false false false) lR := by
    have h1 := hlp.2
    rw [hclp, huv] at h1
    have hwk : edgeWeight a b (env3 ω k l m false false true) k = a := by
      simp [edgeWeight, env3_k ω hkl hkm]
    have hL : cost a b (env3 ω k l m false false true) lL =
        cost a b (env3 ω k l m false false false) lL :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notlL) (fun _ => rfl)
        (fun h => absurd h hm_notlL)
    have hR : cost a b (env3 ω k l m false false true) lR =
        cost a b (env3 ω k l m false false false) lR :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notlR) (fun _ => rfl)
        (fun h => absurd h hm_notlR)
    linarith
  have hf_ftf : f false true false =
      cost a b (env3 ω k l m false false false) μL + a +
        cost a b (env3 ω k l m false false false) μR := by
    have h2 := hμ.2
    rw [hcμ, Sym2.eq_swap, huv] at h2
    have hwk : edgeWeight a b (env3 ω k l m false true false) k = a := by
      simp [edgeWeight, env3_k ω hkl hkm]
    have hL : cost a b (env3 ω k l m false true false) μL =
        cost a b (env3 ω k l m false false false) μL :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notμL)
        (fun h => absurd h hl_notμL) (fun _ => rfl)
    have hR : cost a b (env3 ω k l m false true false) μR =
        cost a b (env3 ω k l m false false false) μR :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notμR)
        (fun h => absurd h hl_notμR) (fun _ => rfl)
    linarith
  have hl_split : l ∈ walkEdges lL ∨ l ∈ walkEdges lR := by
    rw [help, huv] at hl_in_lp
    simp only [List.mem_append, List.mem_singleton] at hl_in_lp
    rcases hl_in_lp with (h | heq) | h
    · exact Or.inl h
    · exact absurd heq.symm hkl
    · exact Or.inr h
  have hm_split : m ∈ walkEdges μL ∨ m ∈ walkEdges μR := by
    rw [heμ, Sym2.eq_swap, huv] at hm_in_μ
    simp only [List.mem_append, List.mem_singleton] at hm_in_μ
    rcases hm_in_μ with (h | heq) | h
    · exact Or.inl h
    · exact absurd heq.symm hkm
    · exact Or.inr h
  rcases hl_split with hlL | hlR <;> rcases hm_split with hmL | hmR
  · exfalso
    have hl_notlR : l ∉ walkEdges lR := hdisjl l hlL
    have hm_notμR : m ∉ walkEdges μR := hdisjμ m hmL
    have hs1 := passageTime_le_splice ha hab (env3 ω k l m false false true) hwlL hμR
    have hs2 := passageTime_le_splice ha hab (env3 ω k l m false true false) hμL hwlR
    have h1 : cost a b (env3 ω k l m false false true) lL =
        cost a b (env3 ω k l m false false false) lL :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notlL) (fun _ => rfl)
        (fun h => absurd h hm_notlL)
    have h2 : cost a b (env3 ω k l m false false true) μR =
        cost a b (env3 ω k l m false false false) μR :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notμR)
        (fun h => absurd h hl_notμR) (fun h => absurd h hm_notμR)
    have h3 : cost a b (env3 ω k l m false true false) μL =
        cost a b (env3 ω k l m false false false) μL :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notμL)
        (fun h => absurd h hl_notμL) (fun _ => rfl)
    have h4 : cost a b (env3 ω k l m false true false) lR =
        cost a b (env3 ω k l m false false false) lR :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notlR)
        (fun h => absurd h hl_notlR) (fun h => absurd h hm_notlR)
    change f false false true ≤ _ at hs1
    change f false true false ≤ _ at hs2
    linarith
  · have hl_notlR : l ∉ walkEdges lR := hdisjl l hlL
    have hm_notμL : m ∉ walkEdges μL := fun h => hdisjμ m h hmR
    have hlL_tft : cost a b (env3 ω k l m true false true) lL =
        cost a b (env3 ω k l m false false false) lL :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notlL) (fun _ => rfl)
        (fun h => absurd h hm_notlL)
    have hlL_ttf : cost a b (env3 ω k l m true true false) lL =
        cost a b (env3 ω k l m false false false) lL + (b - a) := by
      have hd := cost_setEdge_diff a b (env3 ω k l m false false false) l hndlL
      rw [setEdge_env3_l ω hlm, setEdge_env3_l ω hlm] at hd
      simp only [hlL, ↓reduceIte] at hd
      have hsame : cost a b (env3 ω k l m true true false) lL =
          cost a b (env3 ω k l m false true false) lL :=
        cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notlL) (fun _ => rfl) (fun _ => rfl)
      linarith
    have hμR_ttf : cost a b (env3 ω k l m true true false) μR =
        cost a b (env3 ω k l m false false false) μR :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notμR)
        (fun h => absurd h hl_notμR) (fun _ => rfl)
    have hμR_tft : cost a b (env3 ω k l m true false true) μR =
        cost a b (env3 ω k l m false false false) μR + (b - a) := by
      have hd := cost_setEdge_diff a b (env3 ω k l m false false false) m hndμR
      rw [setEdge_env3_m ω k l m, setEdge_env3_m ω k l m] at hd
      simp only [hmR, ↓reduceIte] at hd
      have hsame : cost a b (env3 ω k l m true false true) μR =
          cost a b (env3 ω k l m false false true) μR :=
        cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notμR) (fun _ => rfl) (fun _ => rfl)
      linarith
    have hμL_tft : cost a b (env3 ω k l m true false true) μL =
        cost a b (env3 ω k l m false false false) μL :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notμL)
        (fun h => absurd h hl_notμL) (fun h => absurd h hm_notμL)
    have hμL_ttf : cost a b (env3 ω k l m true true false) μL =
        cost a b (env3 ω k l m false false false) μL :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notμL)
        (fun h => absurd h hl_notμL) (fun h => absurd h hm_notμL)
    have hlR_tft : cost a b (env3 ω k l m true false true) lR =
        cost a b (env3 ω k l m false false false) lR :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notlR)
        (fun h => absurd h hl_notlR) (fun h => absurd h hm_notlR)
    have hlR_ttf : cost a b (env3 ω k l m true true false) lR =
        cost a b (env3 ω k l m false false false) lR :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notlR)
        (fun h => absurd h hl_notlR) (fun h => absurd h hm_notlR)
    have htft1 := passageTime_le_splice ha hab (env3 ω k l m true false true) hwlL hμR
    have httf1 := passageTime_le_splice ha hab (env3 ω k l m true true false) hwlL hμR
    have htft2 := passageTime_le_splice ha hab (env3 ω k l m true false true) hμL hwlR
    have httf2 := passageTime_le_splice ha hab (env3 ω k l m true true false) hμL hwlR
    change f true false true ≤ _ at htft1 htft2
    change f true true false ≤ _ at httf1 httf2
    change -(b - a) ≤ f true true true - f true true false - f true false true +
      f true false false - f false true true + f false true false + f false false true -
      f false false false
    by_cases hcmp : cost a b (env3 ω k l m false false false) lL +
        cost a b (env3 ω k l m false false false) μR + (b - a) ≤
        cost a b (env3 ω k l m false false false) μL +
        cost a b (env3 ω k l m false false false) lR <;> linarith
  · have hl_notlL : l ∉ walkEdges lL := fun h => hdisjl l h hlR
    have hm_notμR : m ∉ walkEdges μR := hdisjμ m hmL
    have hlR_tft : cost a b (env3 ω k l m true false true) lR =
        cost a b (env3 ω k l m false false false) lR :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notlR) (fun _ => rfl)
        (fun h => absurd h hm_notlR)
    have hlR_ttf : cost a b (env3 ω k l m true true false) lR =
        cost a b (env3 ω k l m false false false) lR + (b - a) := by
      have hd := cost_setEdge_diff a b (env3 ω k l m false false false) l hndlR
      rw [setEdge_env3_l ω hlm, setEdge_env3_l ω hlm] at hd
      simp only [hlR, ↓reduceIte] at hd
      have hsame : cost a b (env3 ω k l m true true false) lR =
          cost a b (env3 ω k l m false true false) lR :=
        cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notlR) (fun _ => rfl) (fun _ => rfl)
      linarith
    have hμL_ttf : cost a b (env3 ω k l m true true false) μL =
        cost a b (env3 ω k l m false false false) μL :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notμL)
        (fun h => absurd h hl_notμL) (fun _ => rfl)
    have hμL_tft : cost a b (env3 ω k l m true false true) μL =
        cost a b (env3 ω k l m false false false) μL + (b - a) := by
      have hd := cost_setEdge_diff a b (env3 ω k l m false false false) m hndμL
      rw [setEdge_env3_m ω k l m, setEdge_env3_m ω k l m] at hd
      simp only [hmL, ↓reduceIte] at hd
      have hsame : cost a b (env3 ω k l m true false true) μL =
          cost a b (env3 ω k l m false false true) μL :=
        cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notμL) (fun _ => rfl) (fun _ => rfl)
      linarith
    have hlL_tft : cost a b (env3 ω k l m true false true) lL =
        cost a b (env3 ω k l m false false false) lL :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notlL)
        (fun h => absurd h hl_notlL) (fun h => absurd h hm_notlL)
    have hlL_ttf : cost a b (env3 ω k l m true true false) lL =
        cost a b (env3 ω k l m false false false) lL :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notlL)
        (fun h => absurd h hl_notlL) (fun h => absurd h hm_notlL)
    have hμR_tft : cost a b (env3 ω k l m true false true) μR =
        cost a b (env3 ω k l m false false false) μR :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notμR)
        (fun h => absurd h hl_notμR) (fun h => absurd h hm_notμR)
    have hμR_ttf : cost a b (env3 ω k l m true true false) μR =
        cost a b (env3 ω k l m false false false) μR :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notμR)
        (fun h => absurd h hl_notμR) (fun h => absurd h hm_notμR)
    have htft1 := passageTime_le_splice ha hab (env3 ω k l m true false true) hμL hwlR
    have httf1 := passageTime_le_splice ha hab (env3 ω k l m true true false) hμL hwlR
    have htft2 := passageTime_le_splice ha hab (env3 ω k l m true false true) hwlL hμR
    have httf2 := passageTime_le_splice ha hab (env3 ω k l m true true false) hwlL hμR
    change f true false true ≤ _ at htft1 htft2
    change f true true false ≤ _ at httf1 httf2
    change -(b - a) ≤ f true true true - f true true false - f true false true +
      f true false false - f false true true + f false true false + f false false true -
      f false false false
    by_cases hcmp : cost a b (env3 ω k l m false false false) μL +
        cost a b (env3 ω k l m false false false) lR + (b - a) ≤
        cost a b (env3 ω k l m false false false) lL +
        cost a b (env3 ω k l m false false false) μR <;> linarith
  · exfalso
    have hl_notlL : l ∉ walkEdges lL := fun h => hdisjl l h hlR
    have hm_notμL : m ∉ walkEdges μL := fun h => hdisjμ m h hmR
    have hs1 := passageTime_le_splice ha hab (env3 ω k l m false false true) hμL hwlR
    have hs2 := passageTime_le_splice ha hab (env3 ω k l m false true false) hwlL hμR
    have h1 : cost a b (env3 ω k l m false false true) μL =
        cost a b (env3 ω k l m false false false) μL :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notμL)
        (fun h => absurd h hl_notμL) (fun h => absurd h hm_notμL)
    have h2 : cost a b (env3 ω k l m false false true) lR =
        cost a b (env3 ω k l m false false false) lR :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notlR) (fun _ => rfl)
        (fun h => absurd h hm_notlR)
    have h3 : cost a b (env3 ω k l m false true false) lL =
        cost a b (env3 ω k l m false false false) lL :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notlL)
        (fun h => absurd h hl_notlL) (fun h => absurd h hm_notlL)
    have h4 : cost a b (env3 ω k l m false true false) μR =
        cost a b (env3 ω k l m false false false) μR :=
      cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk_notμR)
        (fun h => absurd h hl_notμR) (fun _ => rfl)
    change f false false true ≤ _ at hs1
    change f false true false ≤ _ at hs2
    linarith

/-! ### 10. Lower bound: Theorem 5.8 (Case 1 cyclic, Case 2 linear) -/

private lemma nodup_three_sublists {α : Type*} {l₁ l₂ l₃ : List α} {e₁ e₂ : α}
    (hnd : (l₁ ++ [e₁] ++ l₂ ++ [e₂] ++ l₃).Nodup) :
    e₁ ∉ l₁ ∧ e₁ ∉ l₂ ∧ e₁ ∉ l₃ ∧ e₂ ∉ l₁ ∧ e₂ ∉ l₂ ∧ e₂ ∉ l₃ := by
  have h1 : (l₁ ++ [e₁] ++ (l₂ ++ [e₂] ++ l₃)).Nodup := by simpa [List.append_assoc] using hnd
  obtain ⟨_, hndR, he1L, he1R, _⟩ := nodup_split_edges h1
  obtain ⟨_, _, he2M, he2R, _⟩ := nodup_split_edges hndR
  have h2 : ((l₁ ++ [e₁] ++ l₂) ++ [e₂] ++ l₃).Nodup := by simpa [List.append_assoc] using hnd
  obtain ⟨_, _, he2LM, _, _⟩ := nodup_split_edges h2
  refine ⟨he1L, ?_, ?_, ?_, he2M, he2R⟩
  · intro h; exact he1R (by simp [h])
  · intro h; exact he1R (by simp [h])
  · intro h; exact he2LM (by simp [h])

private lemma case1_cycle {d n : ℕ}
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {x y : Box d n} (hP : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) {k l m : Edge d n}
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
    {uk vk ul vl um vm : Box d n}
    (hk_eq : s(uk, vk) = k) (hl_eq : s(ul, vl) = l) (hm_eq : s(um, vm) = m)
    {γkl γkm γlm : List (Box d n)}
    (hγkl : IsGeodesic a b (env3 ω k l m false false true) x y γkl)
    (hγkm : IsGeodesic a b (env3 ω k l m false true false) x y γkm)
    (hγlm : IsGeodesic a b (env3 ω k l m true false false) x y γlm)
    (hm_not_kl : m ∉ walkEdges γkl) (hl_not_km : l ∉ walkEdges γkm) (hk_not_lm : k ∉ walkEdges γlm)
    (htk_kl : Traverses γkl uk vk) (htl_kl : Traverses γkl ul vl)
    (htk_km : Traverses γkm uk vk) (htm_km : Traverses γkm um vm)
    (htl_lm : Traverses γlm ul vl) (htm_lm : Traverses γlm um vm)
    (hkl_b : Before γkl k l) (hlm_b : Before γlm l m) (hmk_b : Before γkm m k) :
    -(b - a) ≤ diff3 a b x y ω k l m := by
  obtain ⟨u1, v1, u2, v2, pLk, pEkl, pRl, hu1, hu2, htr1, htr2,
    hLk, hEkl, hRl, hadj_k, hadj_l, he_kl, hc_kl⟩ := split_at_two_before hγkl.1 hkl_b
  obtain ⟨rfl, rfl⟩ := traverses_eq_of_nodup hγkl.1.2.2.1 htr1 htk_kl (hu1.trans hk_eq.symm)
  obtain ⟨rfl, rfl⟩ := traverses_eq_of_nodup hγkl.1.2.2.1 htr2 htl_kl (hu2.trans hl_eq.symm)
  obtain ⟨u3, v3, u4, v4, pLl, pElm, pRm, hu3, hu4, htr3, htr4,
    hLl, hElm, hRm, _, hadj_m, he_lm, hc_lm⟩ := split_at_two_before hγlm.1 hlm_b
  obtain ⟨rfl, rfl⟩ := traverses_eq_of_nodup hγlm.1.2.2.1 htr3 htl_lm (hu3.trans hl_eq.symm)
  obtain ⟨rfl, rfl⟩ := traverses_eq_of_nodup hγlm.1.2.2.1 htr4 htm_lm (hu4.trans hm_eq.symm)
  obtain ⟨u5, v5, u6, v6, pLm, pEmk, pRk, hu5, hu6, htr5, htr6,
    hLm, hEmk, hRk, _, _, he_km, hc_km⟩ := split_at_two_before hγkm.1 hmk_b
  obtain ⟨rfl, rfl⟩ := traverses_eq_of_nodup hγkm.1.2.2.1 htr5 htm_km (hu5.trans hm_eq.symm)
  obtain ⟨rfl, rfl⟩ := traverses_eq_of_nodup hγkm.1.2.2.1 htr6 htk_km (hu6.trans hk_eq.symm)
  have hnd_kl := unordered_edges_nodup γkl hγkl.1.2.2.1; rw [he_kl] at hnd_kl
  have hnd_lm := unordered_edges_nodup γlm hγlm.1.2.2.1; rw [he_lm] at hnd_lm
  have hnd_km := unordered_edges_nodup γkm hγkm.1.2.2.1; rw [he_km] at hnd_km
  obtain ⟨hk_Lk, hk_Ekl, hk_Rl, hl_Lk, hl_Ekl, hl_Rl⟩ := nodup_three_sublists hnd_kl
  obtain ⟨hl_Ll, hl_Elm, hl_Rm, hm_Ll, hm_Elm, hm_Rm⟩ := nodup_three_sublists hnd_lm
  obtain ⟨hm_Lm, hm_Emk, hm_Rk, hk_Lm, hk_Emk, hk_Rk⟩ := nodup_three_sublists hnd_km
  have hm_Lk : m ∉ walkEdges pLk := fun h => hm_not_kl (by rw [he_kl]; simp [h])
  have hm_Ekl : m ∉ walkEdges pEkl := fun h => hm_not_kl (by rw [he_kl]; simp [h])
  have hm_Rl : m ∉ walkEdges pRl := fun h => hm_not_kl (by rw [he_kl]; simp [h])
  have hk_Ll : k ∉ walkEdges pLl := fun h => hk_not_lm (by rw [he_lm]; simp [h])
  have hk_Elm : k ∉ walkEdges pElm := fun h => hk_not_lm (by rw [he_lm]; simp [h])
  have hk_Rm : k ∉ walkEdges pRm := fun h => hk_not_lm (by rw [he_lm]; simp [h])
  have hl_Lm : l ∉ walkEdges pLm := fun h => hl_not_km (by rw [he_km]; simp [h])
  have hl_Emk : l ∉ walkEdges pEmk := fun h => hl_not_km (by rw [he_km]; simp [h])
  have hl_Rk : l ∉ walkEdges pRk := fun h => hl_not_km (by rw [he_km]; simp [h])
  have hindep (w : List (Box d n)) (hk' : k ∉ walkEdges w) (hl' : l ∉ walkEdges w)
      (hm' : m ∉ walkEdges w) (c₁ c₂ c₃ : Bool) :
      cost a b (env3 ω k l m c₁ c₂ c₃) w = cost a b (env3 ω k l m false false false) w :=
    cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk') (fun h => absurd h hl')
      (fun h => absurd h hm')
  let f c₁ c₂ c₃ := passageTime a b (env3 ω k l m c₁ c₂ c₃) x y
  let c0 := cost a b (env3 ω k l m false false false)
  have h98 : f false false true = c0 pLk + c0 pEkl + c0 pRl + 2 * a := by
    have h := hγkl.2; rw [hc_kl] at h
    rw [hindep pLk hk_Lk hl_Lk hm_Lk, hindep pEkl hk_Ekl hl_Ekl hm_Ekl,
      hindep pRl hk_Rl hl_Rl hm_Rl] at h
    have wk : edgeWeight a b (env3 ω k l m false false true) k = a := by
      simp [edgeWeight, env3_k ω hkl hkm]
    have wl : edgeWeight a b (env3 ω k l m false false true) l = a := by
      simp [edgeWeight, env3_l ω hlm]
    linarith
  have h99 : f false true false = c0 pLm + c0 pEmk + c0 pRk + 2 * a := by
    have h := hγkm.2; rw [hc_km] at h
    rw [hindep pLm hk_Lm hl_Lm hm_Lm, hindep pEmk hk_Emk hl_Emk hm_Emk,
      hindep pRk hk_Rk hl_Rk hm_Rk] at h
    have wm : edgeWeight a b (env3 ω k l m false true false) m = a := by
      simp [edgeWeight, env3_m]
    have wk : edgeWeight a b (env3 ω k l m false true false) k = a := by
      simp [edgeWeight, env3_k ω hkl hkm]
    linarith
  have hlm_eq_f : f true false false = c0 pLl + c0 pElm + c0 pRm + 2 * a := by
    have h := hγlm.2; rw [hc_lm] at h
    rw [hindep pLl hk_Ll hl_Ll hm_Ll, hindep pElm hk_Elm hl_Elm hm_Elm,
      hindep pRm hk_Rm hl_Rm hm_Rm] at h
    have wl : edgeWeight a b (env3 ω k l m true false false) l = a := by
      simp [edgeWeight, env3_l ω hlm]
    have wm : edgeWeight a b (env3 ω k l m true false false) m = a := by
      simp [edgeWeight, env3_m]
    linarith
  have h100 : f false false false ≤ f true false false := by
    have h := (first_diff_bounds hab hP (env3 ω k l m false false false) k).1
    simpa [f, setEdge_env3_k ω hkl hkm] using h
  have h101 : f true true false ≤ f true true true := by
    have h := (first_diff_bounds hab hP (env3 ω k l m true true false) m).1
    simpa [f, setEdge_env3_m ω k l m] using h
  have h102 : f true false true ≤ c0 pLl + a + c0 pRl := by
    have h := passageTime_le_joinEdge ha hab (env3 ω k l m true false true) hLl hadj_l hRl
    rw [hl_eq, hindep pLl hk_Ll hl_Ll hm_Ll, hindep pRl hk_Rl hl_Rl hm_Rl] at h
    have wl : edgeWeight a b (env3 ω k l m true false true) l = a := by
      simp [edgeWeight, env3_l ω hlm]
    change f true false true ≤ _ at h
    linarith
  have h103 : f false true true ≤ c0 pLk + a + c0 pRk := by
    have h := passageTime_le_joinEdge ha hab (env3 ω k l m false true true) hLk hadj_k hRk
    rw [hk_eq, hindep pLk hk_Lk hl_Lk hm_Lk, hindep pRk hk_Rk hl_Rk hm_Rk] at h
    have wk : edgeWeight a b (env3 ω k l m false true true) k = a := by
      simp [edgeWeight, env3_k ω hkl hkm]
    change f false true true ≤ _ at h
    linarith
  have h105 : f true false false ≤ c0 pLm + a + c0 pRm := by
    have h := passageTime_le_joinEdge ha hab (env3 ω k l m true false false) hLm hadj_m hRm
    rw [hm_eq, hindep pLm hk_Lm hl_Lm hm_Lm, hindep pRm hk_Rm hl_Rm hm_Rm] at h
    have wm : edgeWeight a b (env3 ω k l m true false false) m = a := by
      simp [edgeWeight, env3_m]
    change f true false false ≤ _ at h
    linarith
  have hnn1 : 0 ≤ c0 pEkl := cost_nonneg ha hab _ pEkl
  have hnn2 : 0 ≤ c0 pEmk := cost_nonneg ha hab _ pEmk
  have hnn3 : 0 ≤ c0 pElm := cost_nonneg ha hab _ pElm
  change -(b - a) ≤ f true true true - f true true false - f true false true +
    f true false false - f false true true + f false true false + f false false true -
    f false false false
  linarith

private lemma case2_linear {d n : ℕ}
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {x y : Box d n} (hP : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) {k l m : Edge d n}
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
    {uk vk ul vl um vm : Box d n}
    (hk_eq : s(uk, vk) = k) (hl_eq : s(ul, vl) = l) (hm_eq : s(um, vm) = m)
    {γkl γkm γlm : List (Box d n)}
    (hγkl : IsGeodesic a b (env3 ω k l m false false true) x y γkl)
    (hγkm : IsGeodesic a b (env3 ω k l m false true false) x y γkm)
    (hγlm : IsGeodesic a b (env3 ω k l m true false false) x y γlm)
    (hm_not_kl : m ∉ walkEdges γkl) (hl_not_km : l ∉ walkEdges γkm) (hk_not_lm : k ∉ walkEdges γlm)
    (htk_kl : Traverses γkl uk vk) (htl_kl : Traverses γkl ul vl)
    (htk_km : Traverses γkm uk vk) (htm_km : Traverses γkm um vm)
    (htl_lm : Traverses γlm ul vl) (htm_lm : Traverses γlm um vm)
    (hkl_b : Before γkl k l) (hkm_b : Before γkm k m) (hlm_b : Before γlm l m) :
    -(b - a) ≤ diff3 a b x y ω k l m := by
  obtain ⟨u1, v1, u2, v2, pLk1, pEkl, pRl, hu1, hu2, htr1, htr2,
    hLk1, hEkl, hRl, hadj_k, hadj_l, he_kl, hc_kl⟩ := split_at_two_before hγkl.1 hkl_b
  obtain ⟨rfl, rfl⟩ := traverses_eq_of_nodup hγkl.1.2.2.1 htr1 htk_kl (hu1.trans hk_eq.symm)
  obtain ⟨rfl, rfl⟩ := traverses_eq_of_nodup hγkl.1.2.2.1 htr2 htl_kl (hu2.trans hl_eq.symm)
  obtain ⟨u3, v3, u4, v4, pLk2, pEkm, pRm2, hu3, hu4, htr3, htr4,
    hLk2, hEkm, hRm2, _, hadj_m, he_km, hc_km⟩ := split_at_two_before hγkm.1 hkm_b
  obtain ⟨rfl, rfl⟩ := traverses_eq_of_nodup hγkm.1.2.2.1 htr3 htk_km (hu3.trans hk_eq.symm)
  obtain ⟨rfl, rfl⟩ := traverses_eq_of_nodup hγkm.1.2.2.1 htr4 htm_km (hu4.trans hm_eq.symm)
  obtain ⟨u5, v5, u6, v6, pLl, pElm, pRm3, hu5, hu6, htr5, htr6,
    hLl, hElm, hRm3, _, _, he_lm, hc_lm⟩ := split_at_two_before hγlm.1 hlm_b
  obtain ⟨rfl, rfl⟩ := traverses_eq_of_nodup hγlm.1.2.2.1 htr5 htl_lm (hu5.trans hl_eq.symm)
  obtain ⟨rfl, rfl⟩ := traverses_eq_of_nodup hγlm.1.2.2.1 htr6 htm_lm (hu6.trans hm_eq.symm)
  have hnd_kl := unordered_edges_nodup γkl hγkl.1.2.2.1; rw [he_kl] at hnd_kl
  have hnd_km := unordered_edges_nodup γkm hγkm.1.2.2.1; rw [he_km] at hnd_km
  have hnd_lm := unordered_edges_nodup γlm hγlm.1.2.2.1; rw [he_lm] at hnd_lm
  obtain ⟨hk_Lk1, hk_Ekl, hk_Rl, hl_Lk1, hl_Ekl, hl_Rl⟩ := nodup_three_sublists hnd_kl
  obtain ⟨hk_Lk2, hk_Ekm, hk_Rm2, hm_Lk2, hm_Ekm, hm_Rm2⟩ := nodup_three_sublists hnd_km
  obtain ⟨hl_Ll, hl_Elm, hl_Rm3, hm_Ll, hm_Elm, hm_Rm3⟩ := nodup_three_sublists hnd_lm
  have hm_Lk1 : m ∉ walkEdges pLk1 := fun h => hm_not_kl (by rw [he_kl]; simp [h])
  have hm_Ekl : m ∉ walkEdges pEkl := fun h => hm_not_kl (by rw [he_kl]; simp [h])
  have hm_Rl : m ∉ walkEdges pRl := fun h => hm_not_kl (by rw [he_kl]; simp [h])
  have hl_Lk2 : l ∉ walkEdges pLk2 := fun h => hl_not_km (by rw [he_km]; simp [h])
  have hl_Ekm : l ∉ walkEdges pEkm := fun h => hl_not_km (by rw [he_km]; simp [h])
  have hl_Rm2 : l ∉ walkEdges pRm2 := fun h => hl_not_km (by rw [he_km]; simp [h])
  have hk_Ll : k ∉ walkEdges pLl := fun h => hk_not_lm (by rw [he_lm]; simp [h])
  have hk_Elm : k ∉ walkEdges pElm := fun h => hk_not_lm (by rw [he_lm]; simp [h])
  have hk_Rm3 : k ∉ walkEdges pRm3 := fun h => hk_not_lm (by rw [he_lm]; simp [h])
  have hindep (w : List (Box d n)) (hk' : k ∉ walkEdges w) (hl' : l ∉ walkEdges w)
      (hm' : m ∉ walkEdges w) (c₁ c₂ c₃ : Bool) :
      cost a b (env3 ω k l m c₁ c₂ c₃) w = cost a b (env3 ω k l m false false false) w :=
    cost_env3_congr a b ω _ _ _ _ _ _ (fun h => absurd h hk') (fun h => absurd h hl')
      (fun h => absurd h hm')
  let f c₁ c₂ c₃ := passageTime a b (env3 ω k l m c₁ c₂ c₃) x y
  let c0 := cost a b (env3 ω k l m false false false)
  have hf_fft : f false false true = c0 pLk1 + c0 pEkl + c0 pRl + 2 * a := by
    have h := hγkl.2; rw [hc_kl] at h
    rw [hindep pLk1 hk_Lk1 hl_Lk1 hm_Lk1, hindep pEkl hk_Ekl hl_Ekl hm_Ekl,
      hindep pRl hk_Rl hl_Rl hm_Rl] at h
    have wk : edgeWeight a b (env3 ω k l m false false true) k = a := by
      simp [edgeWeight, env3_k ω hkl hkm]
    have wl : edgeWeight a b (env3 ω k l m false false true) l = a := by
      simp [edgeWeight, env3_l ω hlm]
    linarith
  have hf_ftf : f false true false = c0 pLk2 + c0 pEkm + c0 pRm2 + 2 * a := by
    have h := hγkm.2; rw [hc_km] at h
    rw [hindep pLk2 hk_Lk2 hl_Lk2 hm_Lk2, hindep pEkm hk_Ekm hl_Ekm hm_Ekm,
      hindep pRm2 hk_Rm2 hl_Rm2 hm_Rm2] at h
    have wk : edgeWeight a b (env3 ω k l m false true false) k = a := by
      simp [edgeWeight, env3_k ω hkl hkm]
    have wm : edgeWeight a b (env3 ω k l m false true false) m = a := by
      simp [edgeWeight, env3_m]
    linarith
  have hf_tff : f true false false = c0 pLl + c0 pElm + c0 pRm3 + 2 * a := by
    have h := hγlm.2; rw [hc_lm] at h
    rw [hindep pLl hk_Ll hl_Ll hm_Ll, hindep pElm hk_Elm hl_Elm hm_Elm,
      hindep pRm3 hk_Rm3 hl_Rm3 hm_Rm3] at h
    have wl : edgeWeight a b (env3 ω k l m true false false) l = a := by
      simp [edgeWeight, env3_l ω hlm]
    have wm : edgeWeight a b (env3 ω k l m true false false) m = a := by
      simp [edgeWeight, env3_m]
    linarith
  have hLk_eq : c0 pLk1 = c0 pLk2 := by
    have hEkl_Rl := walk_joinEdge hEkl hadj_l hRl
    have h1 := passageTime_le_joinEdge ha hab (env3 ω k l m false false true) hLk2 hadj_k hEkl_Rl.1
    rw [cost_joinEdge a b _ hEkl hadj_l hRl, hk_eq, hl_eq,
      hindep pLk2 hk_Lk2 hl_Lk2 hm_Lk2, hindep pEkl hk_Ekl hl_Ekl hm_Ekl,
      hindep pRl hk_Rl hl_Rl hm_Rl] at h1
    have wk1 : edgeWeight a b (env3 ω k l m false false true) k = a := by
      simp [edgeWeight, env3_k ω hkl hkm]
    have wl1 : edgeWeight a b (env3 ω k l m false false true) l = a := by
      simp [edgeWeight, env3_l ω hlm]
    have hEkm_Rm2 := walk_joinEdge hEkm hadj_m hRm2
    have h2 := passageTime_le_joinEdge ha hab (env3 ω k l m false true false) hLk1 hadj_k hEkm_Rm2.1
    rw [cost_joinEdge a b _ hEkm hadj_m hRm2, hk_eq, hm_eq,
      hindep pLk1 hk_Lk1 hl_Lk1 hm_Lk1, hindep pEkm hk_Ekm hl_Ekm hm_Ekm,
      hindep pRm2 hk_Rm2 hl_Rm2 hm_Rm2] at h2
    have wk2 : edgeWeight a b (env3 ω k l m false true false) k = a := by
      simp [edgeWeight, env3_k ω hkl hkm]
    have wm2 : edgeWeight a b (env3 ω k l m false true false) m = a := by
      simp [edgeWeight, env3_m]
    change f false false true ≤ _ at h1
    change f false true false ≤ _ at h2
    linarith
  have hRm_eq : c0 pRm2 = c0 pRm3 := by
    have hLk2_Ekm := walk_joinEdge hLk2 hadj_k hEkm
    have h1 := passageTime_le_joinEdge ha hab (env3 ω k l m false true false) hLk2_Ekm.1 hadj_m hRm3
    rw [cost_joinEdge a b _ hLk2 hadj_k hEkm, hk_eq, hm_eq,
      hindep pLk2 hk_Lk2 hl_Lk2 hm_Lk2, hindep pEkm hk_Ekm hl_Ekm hm_Ekm,
      hindep pRm3 hk_Rm3 hl_Rm3 hm_Rm3] at h1
    have wk1 : edgeWeight a b (env3 ω k l m false true false) k = a := by
      simp [edgeWeight, env3_k ω hkl hkm]
    have wm1 : edgeWeight a b (env3 ω k l m false true false) m = a := by
      simp [edgeWeight, env3_m]
    have hLl_Elm := walk_joinEdge hLl hadj_l hElm
    have h2 := passageTime_le_joinEdge ha hab (env3 ω k l m true false false) hLl_Elm.1 hadj_m hRm2
    rw [cost_joinEdge a b _ hLl hadj_l hElm, hl_eq, hm_eq,
      hindep pLl hk_Ll hl_Ll hm_Ll, hindep pElm hk_Elm hl_Elm hm_Elm,
      hindep pRm2 hk_Rm2 hl_Rm2 hm_Rm2] at h2
    have wl2 : edgeWeight a b (env3 ω k l m true false false) l = a := by
      simp [edgeWeight, env3_l ω hlm]
    have wm2 : edgeWeight a b (env3 ω k l m true false false) m = a := by
      simp [edgeWeight, env3_m]
    change f false true false ≤ _ at h1
    change f true false false ≤ _ at h2
    linarith
  have hθL_nonneg : c0 pLk1 + c0 pEkl + a ≤ c0 pLl := by
    have h := passageTime_le_joinEdge ha hab (env3 ω k l m false false true) hLl hadj_l hRl
    rw [hl_eq, hindep pLl hk_Ll hl_Ll hm_Ll, hindep pRl hk_Rl hl_Rl hm_Rl] at h
    have wl : edgeWeight a b (env3 ω k l m false false true) l = a := by
      simp [edgeWeight, env3_l ω hlm]
    change f false false true ≤ _ at h
    linarith
  have h113 : f false true true ≤ f true true true := by
    have h := (first_diff_bounds hab hP (env3 ω k l m false true true) k).1
    simpa [f, setEdge_env3_k ω hkl hkm] using h
  have h114 : f true false true ≤ c0 pLl + a + c0 pRl := by
    have h := passageTime_le_joinEdge ha hab (env3 ω k l m true false true) hLl hadj_l hRl
    rw [hl_eq, hindep pLl hk_Ll hl_Ll hm_Ll, hindep pRl hk_Rl hl_Rl hm_Rl] at h
    have wl : edgeWeight a b (env3 ω k l m true false true) l = a := by
      simp [edgeWeight, env3_l ω hlm]
    change f true false true ≤ _ at h
    linarith
  have h115a : f true true false ≤ c0 pLl + b + c0 pElm + a + c0 pRm3 := by
    have h := passageTime_le_cost a b (env3 ω k l m true true false) hγlm.1
    rw [hc_lm, hindep pLl hk_Ll hl_Ll hm_Ll, hindep pElm hk_Elm hl_Elm hm_Elm,
      hindep pRm3 hk_Rm3 hl_Rm3 hm_Rm3] at h
    have wl : edgeWeight a b (env3 ω k l m true true false) l = b := by
      simp [edgeWeight, env3_l ω hlm]
    have wm : edgeWeight a b (env3 ω k l m true true false) m = a := by
      simp [edgeWeight, env3_m]
    change f true true false ≤ _ at h
    linarith
  have h115b : f true true false ≤ c0 pLk2 + b + c0 pEkm + a + c0 pRm2 := by
    have h := passageTime_le_cost a b (env3 ω k l m true true false) hγkm.1
    rw [hc_km, hindep pLk2 hk_Lk2 hl_Lk2 hm_Lk2, hindep pEkm hk_Ekm hl_Ekm hm_Ekm,
      hindep pRm2 hk_Rm2 hl_Rm2 hm_Rm2] at h
    have wk : edgeWeight a b (env3 ω k l m true true false) k = b := by
      simp [edgeWeight, env3_k ω hkl hkm]
    have wm : edgeWeight a b (env3 ω k l m true true false) m = a := by
      simp [edgeWeight, env3_m]
    change f true true false ≤ _ at h
    linarith
  have h116 : f false false false ≤ c0 pLk2 + a + c0 pEkm + a + c0 pRm2 := by
    have h := passageTime_le_cost a b (env3 ω k l m false false false) hγkm.1
    rw [hc_km] at h
    have wk : edgeWeight a b (env3 ω k l m false false false) k = a := by
      simp [edgeWeight, env3_k ω hkl hkm]
    have wm : edgeWeight a b (env3 ω k l m false false false) m = a := by
      simp [edgeWeight, env3_m]
    change f false false false ≤ _ at h
    linarith
  have h117 : f false false false ≤ c0 pLk1 + c0 pEkl + c0 pElm + c0 pRm3 + 3 * a := by
    have hw1 := walk_joinEdge hLk1 hadj_k hEkl
    have hw2 := walk_joinEdge hw1.1 hadj_l hElm
    have h := passageTime_le_joinEdge ha hab (env3 ω k l m false false false) hw2.1 hadj_m hRm3
    rw [cost_joinEdge a b _ hw1.1 hadj_l hElm, cost_joinEdge a b _ hLk1 hadj_k hEkl,
      hk_eq, hl_eq, hm_eq] at h
    have wk : edgeWeight a b (env3 ω k l m false false false) k = a := by
      simp [edgeWeight, env3_k ω hkl hkm]
    have wl : edgeWeight a b (env3 ω k l m false false false) l = a := by
      simp [edgeWeight, env3_l ω hlm]
    have wm : edgeWeight a b (env3 ω k l m false false false) m = a := by
      simp [edgeWeight, env3_m]
    change f false false false ≤ _ at h
    linarith
  change -(b - a) ≤ f true true true - f true true false - f true false true +
    f true false false - f false true true + f false true false + f false false true -
    f false false false
  by_cases hθ : 0 ≤ c0 pEkm - c0 pEkl - c0 pElm - a
  · linarith
  · linarith

private lemma lower_of_bad_fft {d n : ℕ}
    {a b : ℝ} (hab : a < b) {x y : Box d n} (hP : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) {k l m : Edge d n}
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
    (h : ¬ (Ess a b (env3 ω k l m false false true) x y k ∧
            Ess a b (env3 ω k l m false false true) x y l ∧
            ¬ SemiEss a b (env3 ω k l m false false true) x y m)) :
    -(b - a) ≤ diff3 a b x y ω k l m := by
  let f c₁ c₂ c₃ := passageTime a b (env3 ω k l m c₁ c₂ c₃) x y
  have hbk (c₂ c₃ : Bool) : 0 ≤ f true c₂ c₃ - f false c₂ c₃ ∧ f true c₂ c₃ - f false c₂ c₃ ≤ b - a := by
    have h' := first_diff_bounds hab hP (env3 ω k l m false c₂ c₃) k
    simpa [f, setEdge_env3_k ω hkl hkm] using h'
  have hbl (c₁ c₃ : Bool) : 0 ≤ f c₁ true c₃ - f c₁ false c₃ ∧ f c₁ true c₃ - f c₁ false c₃ ≤ b - a := by
    have h' := first_diff_bounds hab hP (env3 ω k l m c₁ false c₃) l
    simpa [f, setEdge_env3_l ω hlm] using h'
  have hbm (c₁ c₂ : Bool) : 0 ≤ f c₁ c₂ true - f c₁ c₂ false ∧ f c₁ c₂ true - f c₁ c₂ false ≤ b - a := by
    have h' := first_diff_bounds hab hP (env3 ω k l m c₁ c₂ false) m
    simpa [f, setEdge_env3_m ω k l m] using h'
  by_cases hEk : Ess a b (env3 ω k l m false false true) x y k
  · by_cases hEl : Ess a b (env3 ω k l m false false true) x y l
    · have hSm : SemiEss a b (env3 ω k l m false false true) x y m := by
        by_contra hnot; exact h ⟨hEk, hEl, hnot⟩
      have hdm : f false false true - f false false false = b - a := by
        have h' := first_diff_eq_sub_of_semiEss hab hP (env3 ω k l m false false true) m
        rw [setEdge_env3_m ω k l m] at h'
        have h'' := h' hSm
        simpa [f, setEdge_env3_m ω k l m] using h''
      change -(b - a) ≤ f true true true - f true true false - f true false true +
        f true false false - f false true true + f false true false + f false false true -
        f false false false
      linarith [(hbm true true).1, (hbm true false).2, (hbm false true).2]
    · have hdl : f false true true = f false false true := by
        have h' := first_diff_eq_zero_of_not_ess hab hP (env3 ω k l m false false true) l
        rw [setEdge_env3_l ω hlm] at h'
        have h'' := h' hEl
        simpa [f, setEdge_env3_l ω hlm] using h''
      change -(b - a) ≤ f true true true - f true true false - f true false true +
        f true false false - f false true true + f false true false + f false false true -
        f false false false
      linarith [(hbm true true).1, (hbl false false).1, (hbm true false).2]
  · have hdk : f true false true = f false false true := by
      have h' := first_diff_eq_zero_of_not_ess hab hP (env3 ω k l m false false true) k
      rw [setEdge_env3_k ω hkl hkm] at h'
      have h'' := h' hEk
      simpa [f, setEdge_env3_k ω hkl hkm] using h''
    change -(b - a) ≤ f true true true - f true true false - f true false true +
      f true false false - f false true true + f false true false + f false false true -
      f false false false
    linarith [(hbm true true).1, (hbk false false).1, (hbm false true).2]

private lemma env3_perm_eq {d n : ℕ}
    (ω : Edge d n → Bool) {k l m k' l' m' : Edge d n}
    (hkl' : k' ≠ l') (hkm' : k' ≠ m') (hlm' : l' ≠ m')
    (c₁ c₂ c₃ c₁' c₂' c₃' : Bool)
    (hset : ({k, l, m} : Finset (Edge d n)) = {k', l', m'})
    (hk' : env3 ω k l m c₁ c₂ c₃ k' = c₁')
    (hl' : env3 ω k l m c₁ c₂ c₃ l' = c₂')
    (hm' : env3 ω k l m c₁ c₂ c₃ m' = c₃') :
    env3 ω k l m c₁ c₂ c₃ = env3 ω k' l' m' c₁' c₂' c₃' := by
  funext e
  by_cases e1 : e = k'
  · subst e1; rw [hk', env3_k ω hkl' hkm']
  · by_cases e2 : e = l'
    · subst e2; rw [hl', env3_l ω hlm']
    · by_cases e3 : e = m'
      · subst e3; rw [hm', env3_m]
      · have hnot : e ∉ ({k', l', m'} : Finset (Edge d n)) := by simp [e1, e2, e3]
        rw [← hset] at hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [env3, setEdge, e1, e2, e3, hnot.1, hnot.2.1, hnot.2.2]

private lemma theorem_5_8_k_lt_l {d n : ℕ}
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {x y : Box d n} (hP : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) {k l m : Edge d n}
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
    {uk vk ul vl um vm : Box d n}
    (hk_eq : s(uk, vk) = k) (hl_eq : s(ul, vl) = l) (hm_eq : s(um, vm) = m)
    {γkl γkm γlm : List (Box d n)}
    (hγkl : IsGeodesic a b (env3 ω k l m false false true) x y γkl)
    (hγkm : IsGeodesic a b (env3 ω k l m false true false) x y γkm)
    (hγlm : IsGeodesic a b (env3 ω k l m true false false) x y γlm)
    (hk_km : k ∈ walkEdges γkm) (hm_km : m ∈ walkEdges γkm)
    (hl_lm : l ∈ walkEdges γlm) (hm_lm : m ∈ walkEdges γlm)
    (hm_not_kl : m ∉ walkEdges γkl) (hl_not_km : l ∉ walkEdges γkm) (hk_not_lm : k ∉ walkEdges γlm)
    (htk_kl : Traverses γkl uk vk) (htl_kl : Traverses γkl ul vl)
    (htk_km : Traverses γkm uk vk) (htm_km : Traverses γkm um vm)
    (htl_lm : Traverses γlm ul vl) (htm_lm : Traverses γlm um vm)
    (hkl_b : Before γkl k l) :
    -(b - a) ≤ diff3 a b x y ω k l m := by
  rcases before_total hl_lm hm_lm hlm with hlm_b | hml_b <;>
  rcases before_total hk_km hm_km hkm with hkm_b | hmk_b
  · exact case2_linear ha hab hP ω hkl hkm hlm hk_eq hl_eq hm_eq hγkl hγkm hγlm
      hm_not_kl hl_not_km hk_not_lm htk_kl htl_kl htk_km htm_km htl_lm htm_lm
      hkl_b hkm_b hlm_b
  · exact case1_cycle ha hab hP ω hkl hkm hlm hk_eq hl_eq hm_eq hγkl hγkm hγlm
      hm_not_kl hl_not_km hk_not_lm htk_kl htl_kl htk_km htm_km htl_lm htm_lm
      hkl_b hlm_b hmk_b
  · have hset : ({k, l, m} : Finset (Edge d n)) = {k, m, l} := by ext e; simp; tauto
    rw [diff3_perm a b x y ω hkl hkm hlm hkm hkl hlm.symm hset]
    have e1 : env3 ω k l m false true false = env3 ω k m l false false true :=
      env3_perm_eq ω hkm hkl hlm.symm false true false false false true hset
        (env3_k ω hkl hkm _ _ _) (env3_m ω k l m _ _ _) (env3_l ω hlm _ _ _)
    have e2 : env3 ω k l m false false true = env3 ω k m l false true false :=
      env3_perm_eq ω hkm hkl hlm.symm false false true false true false hset
        (env3_k ω hkl hkm _ _ _) (env3_m ω k l m _ _ _) (env3_l ω hlm _ _ _)
    have e3 : env3 ω k l m true false false = env3 ω k m l true false false :=
      env3_perm_eq ω hkm hkl hlm.symm true false false true false false hset
        (env3_k ω hkl hkm _ _ _) (env3_m ω k l m _ _ _) (env3_l ω hlm _ _ _)
    rw [e1] at hγkm; rw [e2] at hγkl; rw [e3] at hγlm
    exact case2_linear ha hab hP ω hkm hkl hlm.symm hk_eq hm_eq hl_eq hγkm hγkl hγlm
      hl_not_km hm_not_kl hk_not_lm htk_km htm_km htk_kl htl_kl htm_lm htl_lm
      hkm_b hkl_b hml_b
  · have hset : ({k, l, m} : Finset (Edge d n)) = {m, k, l} := by ext e; simp; tauto
    rw [diff3_perm a b x y ω hkl hkm hlm hkm.symm hlm.symm hkl hset]
    have e1 : env3 ω k l m false true false = env3 ω m k l false false true :=
      env3_perm_eq ω hkm.symm hlm.symm hkl false true false false false true hset
        (env3_m ω k l m _ _ _) (env3_k ω hkl hkm _ _ _) (env3_l ω hlm _ _ _)
    have e2 : env3 ω k l m true false false = env3 ω m k l false true false :=
      env3_perm_eq ω hkm.symm hlm.symm hkl true false false false true false hset
        (env3_m ω k l m _ _ _) (env3_k ω hkl hkm _ _ _) (env3_l ω hlm _ _ _)
    have e3 : env3 ω k l m false false true = env3 ω m k l true false false :=
      env3_perm_eq ω hkm.symm hlm.symm hkl false false true true false false hset
        (env3_m ω k l m _ _ _) (env3_k ω hkl hkm _ _ _) (env3_l ω hlm _ _ _)
    rw [e1] at hγkm; rw [e2] at hγlm; rw [e3] at hγkl
    exact case2_linear ha hab hP ω hkm.symm hlm.symm hkl hm_eq hk_eq hl_eq hγkm hγlm hγkl
      hl_not_km hk_not_lm hm_not_kl htm_km htk_km htm_lm htl_lm htk_kl htl_kl
      hmk_b hml_b hkl_b

private lemma theorem_5_8 {d n : ℕ}
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {x y : Box d n} (hP : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) {k l m : Edge d n}
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    -(b - a) ≤ diff3 a b x y ω k l m := by
  by_cases h95 : Ess a b (env3 ω k l m false false true) x y k ∧
      Ess a b (env3 ω k l m false false true) x y l ∧
      ¬ SemiEss a b (env3 ω k l m false false true) x y m
  swap
  · exact lower_of_bad_fft hab hP ω hkl hkm hlm h95
  by_cases h96 : Ess a b (env3 ω k l m false true false) x y k ∧
      Ess a b (env3 ω k l m false true false) x y m ∧
      ¬ SemiEss a b (env3 ω k l m false true false) x y l
  swap
  · have hset : ({k, l, m} : Finset (Edge d n)) = {k, m, l} := by ext e; simp; tauto
    rw [diff3_perm a b x y ω hkl hkm hlm hkm hkl hlm.symm hset]
    have henv : env3 ω k l m false true false = env3 ω k m l false false true :=
      env3_perm_eq ω hkm hkl hlm.symm _ _ _ _ _ _ hset
        (env3_k ω hkl hkm _ _ _) (env3_m ω k l m _ _ _) (env3_l ω hlm _ _ _)
    rw [henv] at h96
    exact lower_of_bad_fft hab hP ω hkm hkl hlm.symm h96
  by_cases h97 : Ess a b (env3 ω k l m true false false) x y l ∧
      Ess a b (env3 ω k l m true false false) x y m ∧
      ¬ SemiEss a b (env3 ω k l m true false false) x y k
  swap
  · have hset : ({k, l, m} : Finset (Edge d n)) = {l, m, k} := by ext e; simp; tauto
    rw [diff3_perm a b x y ω hkl hkm hlm hlm hkl.symm hkm.symm hset]
    have henv : env3 ω k l m true false false = env3 ω l m k false false true :=
      env3_perm_eq ω hlm hkl.symm hkm.symm _ _ _ _ _ _ hset
        (env3_l ω hlm _ _ _) (env3_m ω k l m _ _ _) (env3_k ω hkl hkm _ _ _)
    rw [henv] at h97
    exact lower_of_bad_fft hab hP ω hlm hkl.symm hkm.symm h97
  obtain ⟨γkl, hγkl⟩ := exists_geodesic a b (env3 ω k l m false false true) hP
  obtain ⟨γkm, hγkm⟩ := exists_geodesic a b (env3 ω k l m false true false) hP
  obtain ⟨γlm, hγlm⟩ := exists_geodesic a b (env3 ω k l m true false false) hP
  have hk_kl : k ∈ walkEdges γkl := h95.1 γkl hγkl
  have hl_kl : l ∈ walkEdges γkl := h95.2.1 γkl hγkl
  have hm_not_kl : m ∉ walkEdges γkl := fun h => h95.2.2 ⟨γkl, hγkl, h⟩
  have hk_km : k ∈ walkEdges γkm := h96.1 γkm hγkm
  have hm_km : m ∈ walkEdges γkm := h96.2.1 γkm hγkm
  have hl_not_km : l ∉ walkEdges γkm := fun h => h96.2.2 ⟨γkm, hγkm, h⟩
  have hl_lm : l ∈ walkEdges γlm := h97.1 γlm hγlm
  have hm_lm : m ∈ walkEdges γlm := h97.2.1 γlm hγlm
  have hk_not_lm : k ∉ walkEdges γlm := fun h => h97.2.2 ⟨γlm, hγlm, h⟩
  obtain ⟨_, _, uk, vk, htr_k_kl_raw, hk_eq⟩ := split_at_edge_raw hk_kl
  have htk_kl : Traverses γkl uk vk := ⟨_, _, htr_k_kl_raw⟩
  rcases traverses_of_mem_walkEdges (hk_eq.symm ▸ hk_km) with htk_km | htk_km_rev
  swap
  · exact prop_5_7 ha hab hP ω hkl hkm hlm hk_eq hγkl hγkm htk_kl htk_km_rev
  obtain ⟨_, _, ul, vl, htr_l_kl_raw, hl_eq⟩ := split_at_edge_raw hl_kl
  have htl_kl : Traverses γkl ul vl := ⟨_, _, htr_l_kl_raw⟩
  rcases traverses_of_mem_walkEdges (hl_eq.symm ▸ hl_lm) with htl_lm | htl_lm_rev
  swap
  · have hset : ({k, l, m} : Finset (Edge d n)) = {l, k, m} := by ext e; simp; tauto
    rw [diff3_perm a b x y ω hkl hkm hlm hkl.symm hlm hkm hset]
    have e1 : env3 ω k l m false false true = env3 ω l k m false false true :=
      env3_perm_eq ω hkl.symm hlm hkm _ _ _ _ _ _ hset
        (env3_l ω hlm _ _ _) (env3_k ω hkl hkm _ _ _) (env3_m ω k l m _ _ _)
    have e2 : env3 ω k l m true false false = env3 ω l k m false true false :=
      env3_perm_eq ω hkl.symm hlm hkm _ _ _ _ _ _ hset
        (env3_l ω hlm _ _ _) (env3_k ω hkl hkm _ _ _) (env3_m ω k l m _ _ _)
    rw [e1] at hγkl; rw [e2] at hγlm
    exact prop_5_7 ha hab hP ω hkl.symm hlm hkm hl_eq hγkl hγlm htl_kl htl_lm_rev
  obtain ⟨_, _, um, vm, htr_m_km_raw, hm_eq⟩ := split_at_edge_raw hm_km
  have htm_km : Traverses γkm um vm := ⟨_, _, htr_m_km_raw⟩
  rcases traverses_of_mem_walkEdges (hm_eq.symm ▸ hm_lm) with htm_lm | htm_lm_rev
  swap
  · have hset : ({k, l, m} : Finset (Edge d n)) = {m, k, l} := by ext e; simp; tauto
    rw [diff3_perm a b x y ω hkl hkm hlm hkm.symm hlm.symm hkl hset]
    have e1 : env3 ω k l m false true false = env3 ω m k l false false true :=
      env3_perm_eq ω hkm.symm hlm.symm hkl _ _ _ _ _ _ hset
        (env3_m ω k l m _ _ _) (env3_k ω hkl hkm _ _ _) (env3_l ω hlm _ _ _)
    have e2 : env3 ω k l m true false false = env3 ω m k l false true false :=
      env3_perm_eq ω hkm.symm hlm.symm hkl _ _ _ _ _ _ hset
        (env3_m ω k l m _ _ _) (env3_k ω hkl hkm _ _ _) (env3_l ω hlm _ _ _)
    rw [e1] at hγkm; rw [e2] at hγlm
    exact prop_5_7 ha hab hP ω hkm.symm hlm.symm hkl hm_eq hγkm hγlm htm_km htm_lm_rev
  rcases before_total hk_kl hl_kl hkl with hkl_b | hlk_b
  · exact theorem_5_8_k_lt_l ha hab hP ω hkl hkm hlm hk_eq hl_eq hm_eq hγkl hγkm hγlm
      hk_km hm_km hl_lm hm_lm hm_not_kl hl_not_km hk_not_lm
      htk_kl htl_kl htk_km htm_km htl_lm htm_lm hkl_b
  · have hset : ({k, l, m} : Finset (Edge d n)) = {l, k, m} := by ext e; simp; tauto
    rw [diff3_perm a b x y ω hkl hkm hlm hkl.symm hlm hkm hset]
    have e1 : env3 ω k l m false false true = env3 ω l k m false false true :=
      env3_perm_eq ω hkl.symm hlm hkm false false true false false true hset
        (env3_l ω hlm _ _ _) (env3_k ω hkl hkm _ _ _) (env3_m ω k l m _ _ _)
    have e2 : env3 ω k l m true false false = env3 ω l k m false true false :=
      env3_perm_eq ω hkl.symm hlm hkm true false false false true false hset
        (env3_l ω hlm _ _ _) (env3_k ω hkl hkm _ _ _) (env3_m ω k l m _ _ _)
    have e3 : env3 ω k l m false true false = env3 ω l k m true false false :=
      env3_perm_eq ω hkl.symm hlm hkm false true false true false false hset
        (env3_l ω hlm _ _ _) (env3_k ω hkl hkm _ _ _) (env3_m ω k l m _ _ _)
    rw [e1] at hγkl; rw [e2] at hγlm; rw [e3] at hγkm
    exact theorem_5_8_k_lt_l ha hab hP ω hkl.symm hlm hkm hl_eq hk_eq hm_eq hγkl hγlm hγkm
      hl_lm hm_lm hk_km hm_km hm_not_kl hk_not_lm hl_not_km
      htl_kl htk_kl htl_lm htm_lm htk_km htm_km hlk_b

/-! ### 11. Main theorem assembly -/

private theorem third_order_bound :
    ∀ d : ℕ, 3 ≤ d → ∀ a b : ℝ, 0 < a → a < b →
      ∀ r ∈ normalizedValues d 3 a b, |r| ≤ 1 := by
  intro d _ a b ha hab r hr
  obtain ⟨n, x, y, S, ω, _, _, hS, _, rfl⟩ := hr
  by_cases hP : ∃ p, goodPath x y p
  · obtain ⟨k, l, m, hkl, hkm, hlm, rfl⟩ := Finset.card_eq_three.mp hS
    rw [mixedDifference_triple a b x y ω hkl hkm hlm]
    have hub := theorem_5_1 ha hab hP ω hkl hkm hlm
    have hlb := theorem_5_8 ha hab hP ω hkl hkm hlm
    have hpos : 0 < b - a := sub_pos.mpr hab
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hpos]; linarith
    · rw [div_le_iff₀ hpos]; linarith
  · have hzero : mixedDifference a b x y S ω = 0 := by
      unfold mixedDifference
      simp [passageTime_no_path a b _ hP]
    simp [hzero]

end FPPThirdOrder

theorem OMA.solution : OMA.R_arxiv_2504_08938_R1.H1 :=
  FPPThirdOrder.h1_bridge FPPThirdOrder.third_order_bound
