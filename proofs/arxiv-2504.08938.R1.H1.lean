import OMAReductions.R_arxiv_2504_08938_R1

-- Step arxiv-2504.08938.R1.H1: hypothesis H1 of reduction arxiv-2504.08938.R1
-- Credit: @pankajarm

namespace OMA_arxiv_2504_08938_R1_H1

open scoped BigOperators

private abbrev Box (d n : ℕ) :=
  {x : Fin d → ℤ // ∀ i, (x i).natAbs ≤ 2 * n}

private abbrev Edge (d n : ℕ) := Sym2 (Box d n)

private def adjacent {d n : ℕ} (x y : Box d n) : Prop :=
  (∑ i : Fin d, (x.val i - y.val i).natAbs) = 1

private def goodPath {d n : ℕ} (x y : Box d n) (p : List (Box d n)) : Prop :=
  p.head? = some x ∧ p.getLast? = some y ∧ p.Nodup ∧ p.IsChain adjacent

private def edges {V : Type*} (p : List V) : List (Sym2 V) :=
  (p.zip p.tail).map fun uv => s(uv.1, uv.2)

private noncomputable def wcost {V : Type*} (a b : ℝ) (ω : Sym2 V → Bool) (p : List V) : ℝ :=
  ((p.zip p.tail).map fun uv => if ω (s(uv.1, uv.2)) then b else a).sum

private noncomputable def pt {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool) (x y : Box d n) : ℝ :=
  sInf {t : ℝ | ∃ p : List (Box d n), p.head? = some x ∧ p.getLast? = some y ∧
    p.Nodup ∧ p.IsChain adjacent ∧ t = wcost a b ω p}

private noncomputable def mdiff {d n : ℕ} (a b : ℝ) (x y : Box d n)
    (S : Finset (Edge d n)) (ω : Edge d n → Bool) : ℝ := by
  classical
  exact ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
    pt a b (fun e => if e ∈ S then decide (e ∈ T) else ω e) x y

private lemma finite_box (d n : ℕ) : Finite (Box d n) := by
  let rep (x : Box d n) (i : Fin d) : Fin (4 * n + 1) :=
    ⟨(x.val i + 2 * (n : ℤ)).toNat, by have hx := x.property i; omega⟩
  refine Finite.of_injective rep ?_
  intro x y hx
  apply Subtype.ext
  funext i
  have he := congrArg Fin.val (congrFun hx i)
  have h1 := x.property i
  have h2 := y.property i
  dsimp [rep] at he
  omega

private lemma finite_nodup_lists {V : Type*} [Finite V] :
    Set.Finite {p : List V | p.Nodup} := by
  classical
  letI := Fintype.ofFinite V
  let F := Σ l : Fin (Fintype.card V + 1), Fin l.val → V
  let enc (p : {p : List V // p.Nodup}) : F :=
    ⟨⟨p.val.length, Nat.lt_succ_of_le p.property.length_le_card⟩, p.val.get⟩
  have henc : Function.Injective enc := by
    intro p q he
    have h := congrArg (fun z : F => List.ofFn z.2) he
    apply Subtype.ext
    simpa only [enc, List.ofFn_get] using h
  exact Finite.of_injective enc henc

private lemma goodPath_finite {d n : ℕ} {x y : Box d n} :
    Set.Finite {p | goodPath x y p} := by
  letI := finite_box d n
  exact finite_nodup_lists.subset fun _ h => h.2.2.1

private lemma pt_le_wcost {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool)
    {x y : Box d n} {p : List (Box d n)} (hp : goodPath x y p) :
    pt a b ω x y ≤ wcost a b ω p := by
  classical
  let P := (goodPath_finite (x := x) (y := y)).toFinset
  let vals := P.image (wcost a b ω)
  have hset : {t : ℝ | ∃ q : List (Box d n), q.head? = some x ∧ q.getLast? = some y ∧
      q.Nodup ∧ q.IsChain adjacent ∧ t = wcost a b ω q} = (vals : Set ℝ) := by
    ext t
    simp only [P, vals, Finset.mem_coe, Finset.mem_image, Set.Finite.mem_toFinset,
      Set.mem_setOf_eq, goodPath, eq_comm]
    constructor
    · rintro ⟨q, h1, h2, h3, h4, h5⟩; exact ⟨q, ⟨h1, h2, h3, h4⟩, h5⟩
    · rintro ⟨q, ⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨q, h1, h2, h3, h4, h5⟩
  unfold pt
  rw [hset]
  exact csInf_le vals.bddBelow (Finset.mem_image.mpr ⟨p, (Set.Finite.mem_toFinset _).mpr hp, rfl⟩)

private lemma pt_witness {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool) {x y : Box d n}
    (hex : ∃ p, goodPath x y p) :
    ∃ p, goodPath x y p ∧ pt a b ω x y = wcost a b ω p := by
  classical
  let P := (goodPath_finite (x := x) (y := y)).toFinset
  have hP : P.Nonempty := by
    obtain ⟨p, hp⟩ := hex
    exact ⟨p, (Set.Finite.mem_toFinset _).mpr hp⟩
  let vals := P.image (wcost a b ω)
  have hvals : vals.Nonempty := hP.image _
  have hset : {t : ℝ | ∃ q : List (Box d n), q.head? = some x ∧ q.getLast? = some y ∧
      q.Nodup ∧ q.IsChain adjacent ∧ t = wcost a b ω q} = (vals : Set ℝ) := by
    ext t
    simp only [P, vals, Finset.mem_coe, Finset.mem_image, Set.Finite.mem_toFinset,
      Set.mem_setOf_eq, goodPath, eq_comm]
    constructor
    · rintro ⟨q, h1, h2, h3, h4, h5⟩; exact ⟨q, ⟨h1, h2, h3, h4⟩, h5⟩
    · rintro ⟨q, ⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨q, h1, h2, h3, h4, h5⟩
  unfold pt
  rw [hset, hvals.csInf_eq_min']
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals)
  exact ⟨p, (Set.Finite.mem_toFinset (goodPath_finite (x := x) (y := y))).mp hp, he.symm⟩

private lemma pt_eq_zero_of_no_path {d n : ℕ} (a b : ℝ) (ω : Edge d n → Bool) {x y : Box d n}
    (hno : ¬ ∃ p, goodPath x y p) : pt a b ω x y = 0 := by
  unfold pt
  have hem : {t : ℝ | ∃ p : List (Box d n), p.head? = some x ∧ p.getLast? = some y ∧
      p.Nodup ∧ p.IsChain adjacent ∧ t = wcost a b ω p} = ∅ := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨p, h1, h2, h3, h4, _⟩
    exact hno ⟨p, h1, h2, h3, h4⟩
  rw [hem, Real.sInf_empty]

private lemma wcost_eq_edges {V : Type*} (a b : ℝ) (ω : Sym2 V → Bool) (p : List V) :
    wcost a b ω p = ((edges p).map fun e => if ω e then b else a).sum := by
  simp [wcost, edges, List.map_map, Function.comp_def]

private lemma edges_nodup {V : Type*} (p : List V) (hp : p.Nodup) : (edges p).Nodup := by
  induction p with
  | nil => simp [edges]
  | cons u tail ih =>
    cases tail with
    | nil => simp [edges]
    | cons v rest =>
      change (s(u, v) :: edges (v :: rest)).Nodup
      rw [List.nodup_cons] at hp ⊢
      refine ⟨?_, ih hp.2⟩
      intro h
      obtain ⟨⟨p1, p2⟩, hp12, he⟩ := List.mem_map.mp h
      have hu : u ∈ s(p1, p2) := by rw [he]; exact Sym2.mem_iff.mpr (Or.inl rfl)
      obtain ⟨h1, h2⟩ := List.of_mem_zip hp12
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact hp.1 h1
      · exact hp.1 (List.mem_cons_of_mem v h2)

private lemma edges_append_cons {V : Type*} (l₁ l₂ : List V) (u : V) :
    edges (l₁ ++ u :: l₂) = edges (l₁ ++ [u]) ++ edges (u :: l₂) := by
  induction l₁ with
  | nil => simp [edges]
  | cons a t ih =>
    cases t with
    | nil => simp [edges]
    | cons b t' =>
      change s(a, b) :: edges ((b :: t') ++ u :: l₂) =
        s(a, b) :: (edges ((b :: t') ++ [u]) ++ edges (u :: l₂))
      exact congrArg (s(a, b) :: ·) ih

private lemma isChain_append_cons {V : Type*} {R : V → V → Prop} (l₁ l₂ : List V) (u : V) :
    (l₁ ++ u :: l₂).IsChain R ↔ (l₁ ++ [u]).IsChain R ∧ (u :: l₂).IsChain R := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.isChain_cons_cons, List.isChain_singleton,
        and_true]
    | cons b t' =>
      change (a :: ((b :: t') ++ u :: l₂)).IsChain R ↔
        (a :: ((b :: t') ++ [u])).IsChain R ∧ (u :: l₂).IsChain R
      simp only [List.cons_append, List.isChain_cons_cons, and_assoc]
      have h1 : b :: (t' ++ u :: l₂) = (b :: t') ++ u :: l₂ := rfl
      have h2 : b :: (t' ++ [u]) = (b :: t') ++ [u] := rfl
      rw [h1, h2, ih]

private lemma head?_append_cons {V : Type*} (l₁ l₂ : List V) (u : V) :
    (l₁ ++ u :: l₂).head? = (l₁ ++ [u]).head? := by
  cases l₁ <;> rfl

private lemma getLast?_append_cons {V : Type*} (l₁ l₂ : List V) (u : V) :
    (l₁ ++ u :: l₂).getLast? = (u :: l₂).getLast? := by
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u l₂)]

private lemma exists_dup {V : Type*} : ∀ l : List V, ¬ l.Nodup →
    ∃ u l₁ l₂ l₃, l = l₁ ++ u :: l₂ ++ u :: l₃
  | [], h => absurd List.nodup_nil h
  | a :: t, h => by
    rw [List.nodup_cons] at h
    by_cases ha : a ∈ t
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem ha
      exact ⟨a, [], l₂, l₃, by simp⟩
    · have ht : ¬ t.Nodup := fun hnd => h ⟨ha, hnd⟩
      obtain ⟨u, l₁, l₂, l₃, rfl⟩ := exists_dup t ht
      exact ⟨u, a :: l₁, l₂, l₃, by simp⟩

private lemma loop_erase {d n : ℕ} {x y : Box d n} :
    ∀ k : ℕ, ∀ w : List (Box d n), w.length ≤ k →
      w.head? = some x → w.getLast? = some y → w.IsChain adjacent →
      ∃ p : List (Box d n), goodPath x y p ∧ (edges p).Sublist (edges w)
  | 0, w, hlen, hhead, _, _ => by
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp at hhead
  | k + 1, w, hlen, hhead, hlast, hchain => by
    by_cases hnd : w.Nodup
    · exact ⟨w, ⟨hhead, hlast, hnd, hchain⟩, List.Sublist.refl _⟩
    · obtain ⟨u, l₁, l₂, l₃, rfl⟩ := exists_dup w hnd
      let w' := l₁ ++ u :: l₃
      have hlen' : w'.length ≤ k := by
        simp only [w', List.length_append, List.length_cons] at hlen ⊢
        omega
      have hhead' : w'.head? = some x := by
        have h1 : (l₁ ++ u :: (l₂ ++ u :: l₃)).head? = (l₁ ++ [u]).head? :=
          head?_append_cons l₁ (l₂ ++ u :: l₃) u
        have h2 : w'.head? = (l₁ ++ [u]).head? := head?_append_cons l₁ l₃ u
        simpa only [List.append_assoc, List.cons_append] using h2.trans (h1.symm.trans (by
          simpa only [List.append_assoc, List.cons_append] using hhead))
      have hlast' : w'.getLast? = some y := by
        have h1 : ((l₁ ++ u :: l₂) ++ u :: l₃).getLast? = (u :: l₃).getLast? :=
          getLast?_append_cons (l₁ ++ u :: l₂) l₃ u
        have h2 : w'.getLast? = (u :: l₃).getLast? := getLast?_append_cons l₁ l₃ u
        exact h2.trans (h1.symm.trans hlast)
      have hchain' : w'.IsChain adjacent := by
        have hc1 : (l₁ ++ [u]).IsChain adjacent := by
          have hc := (isChain_append_cons l₁ (l₂ ++ u :: l₃) u).mp (by
            simpa only [List.append_assoc, List.cons_append] using hchain)
          exact hc.1
        have hc2 : (u :: l₃).IsChain adjacent :=
          ((isChain_append_cons (l₁ ++ u :: l₂) l₃ u).mp hchain).2
        exact (isChain_append_cons l₁ l₃ u).mpr ⟨hc1, hc2⟩
      obtain ⟨p, hp, hsub⟩ := loop_erase k w' hlen' hhead' hlast' hchain'
      have hsub' : (edges w').Sublist (edges (l₁ ++ u :: l₂ ++ u :: l₃)) := by
        have he1 : edges w' = edges (l₁ ++ [u]) ++ edges (u :: l₃) := edges_append_cons l₁ l₃ u
        have he2 : edges (l₁ ++ u :: l₂ ++ u :: l₃) =
            edges (l₁ ++ [u]) ++ (edges (u :: l₂ ++ [u]) ++ edges (u :: l₃)) := by
          have ha : edges ((l₁ ++ u :: l₂) ++ u :: l₃) =
              edges ((l₁ ++ u :: l₂) ++ [u]) ++ edges (u :: l₃) :=
            edges_append_cons (l₁ ++ u :: l₂) l₃ u
          have hb : edges (l₁ ++ u :: (l₂ ++ [u])) =
              edges (l₁ ++ [u]) ++ edges (u :: (l₂ ++ [u])) :=
            edges_append_cons l₁ (l₂ ++ [u]) u
          rw [ha]
          have hrew : (l₁ ++ u :: l₂) ++ [u] = l₁ ++ u :: (l₂ ++ [u]) := by
            simp [List.append_assoc]
          rw [hrew, hb, List.append_assoc]
          rfl
        rw [he1, he2]
        exact (List.sublist_append_right _ _).append_left _
      exact ⟨p, hp, hsub.trans hsub'⟩

private lemma list_sum_le_of_sublist {V : Type*} {f : V → ℝ} (hf : ∀ v, 0 ≤ f v)
    {l₁ l₂ : List V} (h : l₁.Sublist l₂) : (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith [hf a]
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith

private lemma list_sum_le_of_pointwise {V : Type*} (a b : ℝ) (hab : a < b)
    (ω₁ ω₂ : Sym2 V → Bool) (l : List (Sym2 V))
    (h : ∀ e ∈ l, ω₁ e = true → ω₂ e = true) :
    (l.map fun e => if ω₁ e then b else a).sum ≤ (l.map fun e => if ω₂ e then b else a).sum := by
  induction l with
  | nil => simp
  | cons e t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : (if ω₁ e then b else a) ≤ (if ω₂ e then b else a) := by
      cases hω₁ : ω₁ e
      · cases ω₂ e <;> simp [hab.le]
      · simp [h e (List.mem_cons_self ..) hω₁]
    have h2 := ih fun f hf => h f (List.mem_cons_of_mem e hf)
    linarith

private lemma split_at_edge {V : Type*} : ∀ (p : List V) (e : Sym2 V), e ∈ edges p →
    ∃ pL pR u v, p = pL ++ u :: v :: pR ∧ s(u, v) = e
  | [], _, h => by simp [edges] at h
  | [_], _, h => by simp [edges] at h
  | x :: y :: t, e, h => by
    change e ∈ s(x, y) :: edges (y :: t) at h
    rcases List.mem_cons.mp h with rfl | ht
    · exact ⟨[], t, x, y, rfl, rfl⟩
    · obtain ⟨pL, pR, u, v, hp, he⟩ := split_at_edge (y :: t) e ht
      exact ⟨x :: pL, pR, u, v, by simpa using congrArg (x :: ·) hp, he⟩

private lemma edges_split_pair {V : Type*} (pL pR : List V) (u v : V) :
    edges (pL ++ u :: v :: pR) = edges (pL ++ [u]) ++ s(u, v) :: edges (v :: pR) := by
  rw [edges_append_cons pL (v :: pR) u]
  rfl

private lemma splice_paths {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) {x y : Box d n}
    {p q : List (Box d n)} (hp : goodPath x y p) (hq : goodPath x y q)
    {pL pR qL qR : List (Box d n)} {u v u' v' : Box d n} {e : Edge d n}
    (hp_eq : p = pL ++ u :: v :: pR) (he_p : s(u, v) = e)
    (hq_eq : q = qL ++ u' :: v' :: qR) (he_q : s(u', v') = e)
    (ω₁ ω₂ ωp ωq : Edge d n → Bool)
    (h1L : ∀ f ∈ edges (pL ++ [u]), ω₁ f = true → ωp f = true)
    (h1R : ∀ f ∈ edges (v' :: qR), ω₁ f = true → ωq f = true)
    (h2L : ∀ f ∈ edges (qL ++ [u']), ω₂ f = true → ωq f = true)
    (h2R : ∀ f ∈ edges (v :: pR), ω₂ f = true → ωp f = true)
    (he1 : ω₁ e = false) (he2 : ω₂ e = false) :
    pt a b ω₁ x y + pt a b ω₂ x y ≤ wcost a b ωp p + wcost a b ωq q := by
  have hwt_nonneg (ω : Edge d n → Bool) (f : Edge d n) : 0 ≤ if ω f then b else a := by
    cases ω f <;> simp <;> linarith
  have hwt_e (ω : Edge d n → Bool) : a ≤ if ω e then b else a := by
    cases ω e <;> simp [hab.le]
  have hp_chain := hp.2.2.2
  have hq_chain := hq.2.2.2
  rw [hp_eq] at hp_chain
  rw [hq_eq] at hq_chain
  have hp_cL : (pL ++ [u]).IsChain adjacent := ((isChain_append_cons pL (v :: pR) u).mp hp_chain).1
  have hp_cR : (u :: v :: pR).IsChain adjacent := ((isChain_append_cons pL (v :: pR) u).mp hp_chain).2
  have hp_cR' : (v :: pR).IsChain adjacent := (List.isChain_cons_cons.mp hp_cR).2
  have hq_cL : (qL ++ [u']).IsChain adjacent := ((isChain_append_cons qL (v' :: qR) u').mp hq_chain).1
  have hq_cR : (u' :: v' :: qR).IsChain adjacent := ((isChain_append_cons qL (v' :: qR) u').mp hq_chain).2
  have hq_cR' : (v' :: qR).IsChain adjacent := (List.isChain_cons_cons.mp hq_cR).2
  have hp_head : (pL ++ [u]).head? = some x := by
    rw [← head?_append_cons pL (v :: pR) u, ← hp_eq]; exact hp.1
  have hq_head : (qL ++ [u']).head? = some x := by
    rw [← head?_append_cons qL (v' :: qR) u', ← hq_eq]; exact hq.1
  have hp_last : (v :: pR).getLast? = some y := by
    have := getLast?_append_cons (pL ++ [u]) pR v
    have hrew : (pL ++ [u]) ++ v :: pR = p := by rw [hp_eq]; simp [List.append_assoc]
    rw [hrew] at this; exact this.symm.trans hp.2.1
  have hq_last : (v' :: qR).getLast? = some y := by
    have := getLast?_append_cons (qL ++ [u']) qR v'
    have hrew : (qL ++ [u']) ++ v' :: qR = q := by rw [hq_eq]; simp [List.append_assoc]
    rw [hrew] at this; exact this.symm.trans hq.2.1
  have hcost_p : wcost a b ωp p =
      ((edges (pL ++ [u])).map fun f => if ωp f then b else a).sum +
      (if ωp e then b else a) +
      ((edges (v :: pR)).map fun f => if ωp f then b else a).sum := by
    rw [wcost_eq_edges, hp_eq, edges_split_pair, he_p, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons]
    ring
  have hcost_q : wcost a b ωq q =
      ((edges (qL ++ [u'])).map fun f => if ωq f then b else a).sum +
      (if ωq e then b else a) +
      ((edges (v' :: qR)).map fun f => if ωq f then b else a).sum := by
    rw [wcost_eq_edges, hq_eq, edges_split_pair, he_q, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons]
    ring
  have hsym : (u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u) := Sym2.eq_iff.mp (he_q.trans he_p.symm)
  rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Same orientation: w1 = pL ++ u' :: v' :: qR, w2 = qL ++ u' :: v' :: pR
    let w₁ := pL ++ u' :: v' :: qR
    let w₂ := qL ++ u' :: v' :: pR
    have hw1_h : w₁.head? = some x := (head?_append_cons pL (v' :: qR) u').trans hp_head
    have hw2_h : w₂.head? = some x := (head?_append_cons qL (v' :: pR) u').trans hq_head
    have hw1_l : w₁.getLast? = some y := by
      have hrew : w₁ = (pL ++ [u']) ++ v' :: qR := by simp [w₁, List.append_assoc]
      rw [hrew, getLast?_append_cons]; exact hq_last
    have hw2_l : w₂.getLast? = some y := by
      have hrew : w₂ = (qL ++ [u']) ++ v' :: pR := by simp [w₂, List.append_assoc]
      rw [hrew, getLast?_append_cons]; exact hp_last
    have hw1_c : w₁.IsChain adjacent := (isChain_append_cons pL (v' :: qR) u').mpr ⟨hp_cL, hq_cR⟩
    have hw2_c : w₂.IsChain adjacent := (isChain_append_cons qL (v' :: pR) u').mpr ⟨hq_cL, hp_cR⟩
    obtain ⟨p₁, hp₁, hs₁⟩ := loop_erase w₁.length w₁ le_rfl hw1_h hw1_l hw1_c
    obtain ⟨p₂, hp₂, hs₂⟩ := loop_erase w₂.length w₂ le_rfl hw2_h hw2_l hw2_c
    have hpt1 : pt a b ω₁ x y ≤ wcost a b ω₁ w₁ :=
      (pt_le_wcost a b ω₁ hp₁).trans (by
        rw [wcost_eq_edges, wcost_eq_edges]; exact list_sum_le_of_sublist (hwt_nonneg ω₁) hs₁)
    have hpt2 : pt a b ω₂ x y ≤ wcost a b ω₂ w₂ :=
      (pt_le_wcost a b ω₂ hp₂).trans (by
        rw [wcost_eq_edges, wcost_eq_edges]; exact list_sum_le_of_sublist (hwt_nonneg ω₂) hs₂)
    have hcw1 : wcost a b ω₁ w₁ =
        ((edges (pL ++ [u'])).map fun f => if ω₁ f then b else a).sum +
        a + ((edges (v' :: qR)).map fun f => if ω₁ f then b else a).sum := by
      rw [wcost_eq_edges, show w₁ = pL ++ u' :: v' :: qR from rfl, edges_split_pair, he_p,
        List.map_append, List.sum_append, List.map_cons, List.sum_cons, he1]
      simp only [Bool.false_eq_true, ↓reduceIte]; ring
    have hcw2 : wcost a b ω₂ w₂ =
        ((edges (qL ++ [u'])).map fun f => if ω₂ f then b else a).sum +
        a + ((edges (v' :: pR)).map fun f => if ω₂ f then b else a).sum := by
      rw [wcost_eq_edges, show w₂ = qL ++ u' :: v' :: pR from rfl, edges_split_pair, he_p,
        List.map_append, List.sum_append, List.map_cons, List.sum_cons, he2]
      simp only [Bool.false_eq_true, ↓reduceIte]; ring
    have hb1 := list_sum_le_of_pointwise a b hab ω₁ ωp _ h1L
    have hb2 := list_sum_le_of_pointwise a b hab ω₁ ωq _ h1R
    have hb3 := list_sum_le_of_pointwise a b hab ω₂ ωq _ h2L
    have hb4 := list_sum_le_of_pointwise a b hab ω₂ ωp _ h2R
    linarith [hwt_e ωp, hwt_e ωq]
  · -- Opposite orientation: w1 = pL ++ v' :: qR, w2 = qL ++ u' :: pR
    let w₁ := pL ++ v' :: qR
    let w₂ := qL ++ u' :: pR
    have hw1_h : w₁.head? = some x := (head?_append_cons pL qR v').trans hp_head
    have hw2_h : w₂.head? = some x := (head?_append_cons qL pR u').trans hq_head
    have hw1_l : w₁.getLast? = some y := (getLast?_append_cons pL qR v').trans hq_last
    have hw2_l : w₂.getLast? = some y := (getLast?_append_cons qL pR u').trans hp_last
    have hw1_c : w₁.IsChain adjacent := (isChain_append_cons pL qR v').mpr ⟨hp_cL, hq_cR'⟩
    have hw2_c : w₂.IsChain adjacent := (isChain_append_cons qL pR u').mpr ⟨hq_cL, hp_cR'⟩
    obtain ⟨p₁, hp₁, hs₁⟩ := loop_erase w₁.length w₁ le_rfl hw1_h hw1_l hw1_c
    obtain ⟨p₂, hp₂, hs₂⟩ := loop_erase w₂.length w₂ le_rfl hw2_h hw2_l hw2_c
    have hpt1 : pt a b ω₁ x y ≤ wcost a b ω₁ w₁ :=
      (pt_le_wcost a b ω₁ hp₁).trans (by
        rw [wcost_eq_edges, wcost_eq_edges]; exact list_sum_le_of_sublist (hwt_nonneg ω₁) hs₁)
    have hpt2 : pt a b ω₂ x y ≤ wcost a b ω₂ w₂ :=
      (pt_le_wcost a b ω₂ hp₂).trans (by
        rw [wcost_eq_edges, wcost_eq_edges]; exact list_sum_le_of_sublist (hwt_nonneg ω₂) hs₂)
    have hcw1 : wcost a b ω₁ w₁ =
        ((edges (pL ++ [v'])).map fun f => if ω₁ f then b else a).sum +
        ((edges (v' :: qR)).map fun f => if ω₁ f then b else a).sum := by
      rw [wcost_eq_edges, show w₁ = pL ++ v' :: qR from rfl, edges_append_cons,
        List.map_append, List.sum_append]
    have hcw2 : wcost a b ω₂ w₂ =
        ((edges (qL ++ [u'])).map fun f => if ω₂ f then b else a).sum +
        ((edges (u' :: pR)).map fun f => if ω₂ f then b else a).sum := by
      rw [wcost_eq_edges, show w₂ = qL ++ u' :: pR from rfl, edges_append_cons,
        List.map_append, List.sum_append]
    have hb1 := list_sum_le_of_pointwise a b hab ω₁ ωp _ h1L
    have hb2 := list_sum_le_of_pointwise a b hab ω₁ ωq _ h1R
    have hb3 := list_sum_le_of_pointwise a b hab ω₂ ωq _ h2L
    have hb4 := list_sum_le_of_pointwise a b hab ω₂ ωp _ h2R
    calc pt a b ω₁ x y + pt a b ω₂ x y
        ≤ wcost a b ω₁ w₁ + wcost a b ω₂ w₂ := add_le_add hpt1 hpt2
      _ = (((edges (pL ++ [v'])).map fun f => if ω₁ f then b else a).sum +
           ((edges (v' :: qR)).map fun f => if ω₁ f then b else a).sum) +
          (((edges (qL ++ [u'])).map fun f => if ω₂ f then b else a).sum +
           ((edges (u' :: pR)).map fun f => if ω₂ f then b else a).sum) := by rw [hcw1, hcw2]
      _ ≤ (((edges (pL ++ [v'])).map fun f => if ωp f then b else a).sum +
           ((edges (v' :: qR)).map fun f => if ωq f then b else a).sum) +
          (((edges (qL ++ [u'])).map fun f => if ωq f then b else a).sum +
           ((edges (u' :: pR)).map fun f => if ωp f then b else a).sum) :=
        add_le_add (add_le_add hb1 hb2) (add_le_add hb3 hb4)
      _ ≤ (((edges (pL ++ [v'])).map fun f => if ωp f then b else a).sum +
           (if ωp e then b else a) +
           ((edges (u' :: pR)).map fun f => if ωp f then b else a).sum) +
          (((edges (qL ++ [u'])).map fun f => if ωq f then b else a).sum +
           (if ωq e then b else a) +
           ((edges (v' :: qR)).map fun f => if ωq f then b else a).sum) := by
        linarith [hwt_nonneg ωp e, hwt_nonneg ωq e]
      _ = wcost a b ωp p + wcost a b ωq q := by rw [hcost_p, hcost_q]

private lemma wcost_single_flip {V : Type*} [DecidableEq (Sym2 V)] (a b : ℝ)
    (ω₁ ω₂ : Sym2 V → Bool) (e : Sym2 V) {p : List V} (hnd : p.Nodup)
    (he1 : ω₁ e = false) (he2 : ω₂ e = true) (hrest : ∀ f, f ≠ e → ω₁ f = ω₂ f) :
    wcost a b ω₂ p - wcost a b ω₁ p = if e ∈ edges p then b - a else 0 := by
  rw [wcost_eq_edges, wcost_eq_edges]
  have hed := edges_nodup p hnd
  generalize edges p = l at hed ⊢
  induction l with
  | nil => simp
  | cons f t ih =>
    rw [List.nodup_cons] at hed
    have hih := ih hed.2
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    by_cases hfe : f = e
    · subst f
      have hne : e ∉ t := hed.1
      simp only [hne, if_false] at hih
      simp only [he1, he2, if_true, true_or, Bool.false_eq_true, if_false]
      linarith
    · have hne' : ¬ e = f := Ne.symm hfe
      simp only [hne', false_or, hrest f hfe]
      linarith

private lemma pt_flip_bounds {d n : ℕ} [DecidableEq (Edge d n)] {a b : ℝ} (hab : a < b)
    {x y : Box d n} (hex : ∃ p, goodPath x y p)
    (ω₁ ω₂ : Edge d n → Bool) (e : Edge d n)
    (he1 : ω₁ e = false) (he2 : ω₂ e = true) (hrest : ∀ f, f ≠ e → ω₁ f = ω₂ f) :
    0 ≤ pt a b ω₂ x y - pt a b ω₁ x y ∧ pt a b ω₂ x y - pt a b ω₁ x y ≤ b - a := by
  obtain ⟨p₁, hp₁, h1⟩ := pt_witness a b ω₁ hex
  obtain ⟨p₂, hp₂, h2⟩ := pt_witness a b ω₂ hex
  have hle1 := pt_le_wcost a b ω₁ hp₂
  have hle2 := pt_le_wcost a b ω₂ hp₁
  have hd1 := wcost_single_flip a b ω₁ ω₂ e hp₁.2.2.1 he1 he2 hrest
  have hd2 := wcost_single_flip a b ω₁ ω₂ e hp₂.2.2.1 he1 he2 hrest
  constructor
  · split_ifs at hd2 <;> linarith
  · split_ifs at hd1 <;> linarith

private lemma pt_eq_of_notMem {d n : ℕ} [DecidableEq (Edge d n)] {a b : ℝ} (hab : a < b)
    {x y : Box d n} (hex : ∃ p, goodPath x y p)
    (ω₁ ω₂ : Edge d n → Bool) (e : Edge d n)
    (he1 : ω₁ e = false) (he2 : ω₂ e = true) (hrest : ∀ f, f ≠ e → ω₁ f = ω₂ f)
    {p : List (Box d n)} (hp : goodPath x y p) (hopt : pt a b ω₁ x y = wcost a b ω₁ p)
    (hnmem : e ∉ edges p) : pt a b ω₂ x y = pt a b ω₁ x y := by
  have hb := (pt_flip_bounds hab hex ω₁ ω₂ e he1 he2 hrest).1
  have hle := pt_le_wcost a b ω₂ hp
  have hd := wcost_single_flip a b ω₁ ω₂ e hp.2.2.1 he1 he2 hrest
  simp only [hnmem, if_false] at hd
  linarith

private lemma pt_diff_eq_of_mem {d n : ℕ} [DecidableEq (Edge d n)] {a b : ℝ} (hab : a < b)
    {x y : Box d n} (hex : ∃ p, goodPath x y p)
    (ω₁ ω₂ : Edge d n → Bool) (e : Edge d n)
    (he1 : ω₁ e = false) (he2 : ω₂ e = true) (hrest : ∀ f, f ≠ e → ω₁ f = ω₂ f)
    {p : List (Box d n)} (hp : goodPath x y p) (hopt : pt a b ω₂ x y = wcost a b ω₂ p)
    (hmem : e ∈ edges p) : pt a b ω₂ x y - pt a b ω₁ x y = b - a := by
  have hb := (pt_flip_bounds hab hex ω₁ ω₂ e he1 he2 hrest).2
  have hle := pt_le_wcost a b ω₁ hp
  have hd := wcost_single_flip a b ω₁ ω₂ e hp.2.2.1 he1 he2 hrest
  simp only [hmem, if_true] at hd
  linarith

private lemma mem_edges_split_iff {V : Type*} {pL pR : List V} {u v : V}
    (hnd : (edges (pL ++ u :: v :: pR)).Nodup) {f : Sym2 V} (hfe : f ≠ s(u, v)) :
    (f ∈ edges (pL ++ [u]) → f ∉ edges (v :: pR)) ∧
    (f ∈ edges (v :: pR) → f ∉ edges (pL ++ [u])) ∧
    (f ∈ edges (pL ++ u :: v :: pR) → f ∈ edges (pL ++ [u]) ∨ f ∈ edges (v :: pR)) := by
  rw [edges_split_pair] at hnd ⊢
  have hdis := (List.nodup_append.mp hnd).2.2
  refine ⟨fun hL hR => hdis f hL f (List.mem_cons_of_mem _ hR) rfl,
          fun hR hL => hdis f hL f (List.mem_cons_of_mem _ hR) rfl, ?_⟩
  intro hm
  rcases List.mem_append.mp hm with hL | hR
  · exact Or.inl hL
  · rcases List.mem_cons.mp hR with h | hR'
    · exact absurd h hfe
    · exact Or.inr hR'

private lemma notMem_split_self {V : Type*} {pL pR : List V} {u v : V}
    (hnd : (edges (pL ++ u :: v :: pR)).Nodup) :
    s(u, v) ∉ edges (pL ++ [u]) ∧ s(u, v) ∉ edges (v :: pR) := by
  rw [edges_split_pair] at hnd
  have h1 := (List.nodup_append.mp hnd).2.2
  have h2 := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  exact ⟨fun h => h1 _ h _ (List.mem_cons_self ..) rfl, h2⟩

private lemma exists_middle_split {V : Type*} (p : List V) (hnd : p.Nodup)
    (e₁ e₂ e₃ : Sym2 V) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (m1 : e₁ ∈ edges p) (m2 : e₂ ∈ edges p) (m3 : e₃ ∈ edges p) :
    (∃ pL pR u v, p = pL ++ u :: v :: pR ∧ s(u, v) = e₂ ∧
      ((e₁ ∈ edges (pL ++ [u]) ∧ e₃ ∈ edges (v :: pR)) ∨
       (e₃ ∈ edges (pL ++ [u]) ∧ e₁ ∈ edges (v :: pR)))) ∨
    (∃ pL pR u v, p = pL ++ u :: v :: pR ∧ s(u, v) = e₁ ∧
      ((e₂ ∈ edges (pL ++ [u]) ∧ e₃ ∈ edges (v :: pR)) ∨
       (e₃ ∈ edges (pL ++ [u]) ∧ e₂ ∈ edges (v :: pR)))) ∨
    (∃ pL pR u v, p = pL ++ u :: v :: pR ∧ s(u, v) = e₃ ∧
      ((e₁ ∈ edges (pL ++ [u]) ∧ e₂ ∈ edges (v :: pR)) ∨
       (e₂ ∈ edges (pL ++ [u]) ∧ e₁ ∈ edges (v :: pR)))) := by
  have hed := edges_nodup p hnd
  obtain ⟨L1, R1, u1, v1, hp1, he1⟩ := split_at_edge p e₁ m1
  obtain ⟨L2, R2, u2, v2, hp2, he2⟩ := split_at_edge p e₂ m2
  obtain ⟨L3, R3, u3, v3, hp3, he3⟩ := split_at_edge p e₃ m3
  -- Compare positions via List.idxOf
  classical
  have pos_lt : ∀ (pL pR : List V) (u v : V) (f : Sym2 V),
      p = pL ++ u :: v :: pR → f ≠ s(u, v) → f ∈ edges p →
      (f ∈ edges (pL ++ [u]) ↔ (edges p).idxOf f < (edges p).idxOf s(u, v)) := by
    intro pL pR u v f hpeq hne hfm
    have heds : edges p = edges (pL ++ [u]) ++ s(u, v) :: edges (v :: pR) := by
      rw [hpeq, edges_split_pair]
    have hnd' : (edges (pL ++ [u]) ++ s(u, v) :: edges (v :: pR)).Nodup := heds ▸ hed
    have hlen : (edges p).idxOf s(u, v) = (edges (pL ++ [u])).length := by
      rw [heds, List.idxOf_append_of_notMem (by
        have hdis := (List.nodup_append.mp hnd').2.2
        exact fun h => hdis _ h _ (List.mem_cons_self ..) rfl), List.idxOf_cons_self]
      omega
    rw [hlen]
    constructor
    · intro hfL
      rw [heds, List.idxOf_append_of_mem hfL]
      exact List.idxOf_lt_length_of_mem hfL
    · intro hlt
      by_contra hfL
      rw [heds, List.idxOf_append_of_notMem hfL] at hlt
      omega
  have hi12 : (edges p).idxOf e₁ ≠ (edges p).idxOf e₂ := fun h => h12 ((List.idxOf_inj m1).mp h)
  have hi13 : (edges p).idxOf e₁ ≠ (edges p).idxOf e₃ := fun h => h13 ((List.idxOf_inj m1).mp h)
  have hi23 : (edges p).idxOf e₂ ≠ (edges p).idxOf e₃ := fun h => h23 ((List.idxOf_inj m2).mp h)
  set i1 := (edges p).idxOf e₁
  set i2 := (edges p).idxOf e₂
  set i3 := (edges p).idxOf e₃
  have h12' : e₁ ∈ edges (L2 ++ [u2]) ↔ i1 < i2 := by
    simpa only [he2] using pos_lt L2 R2 u2 v2 e₁ hp2 (he2.symm ▸ h12) m1
  have h32' : e₃ ∈ edges (L2 ++ [u2]) ↔ i3 < i2 := by
    simpa only [he2] using pos_lt L2 R2 u2 v2 e₃ hp2 (he2.symm ▸ h23.symm) m3
  have h21' : e₂ ∈ edges (L1 ++ [u1]) ↔ i2 < i1 := by
    simpa only [he1] using pos_lt L1 R1 u1 v1 e₂ hp1 (he1.symm ▸ h12.symm) m2
  have h31' : e₃ ∈ edges (L1 ++ [u1]) ↔ i3 < i1 := by
    simpa only [he1] using pos_lt L1 R1 u1 v1 e₃ hp1 (he1.symm ▸ h13.symm) m3
  have h13' : e₁ ∈ edges (L3 ++ [u3]) ↔ i1 < i3 := by
    simpa only [he3] using pos_lt L3 R3 u3 v3 e₁ hp3 (he3.symm ▸ h13) m1
  have h23' : e₂ ∈ edges (L3 ++ [u3]) ↔ i2 < i3 := by
    simpa only [he3] using pos_lt L3 R3 u3 v3 e₂ hp3 (he3.symm ▸ h23) m2
  have hsp1 := fun f (hf : f ≠ e₁) (hm : f ∈ edges p) =>
    (mem_edges_split_iff (hp1 ▸ hed) (he1.symm ▸ hf)).2.2 (hp1 ▸ hm)
  have hsp2 := fun f (hf : f ≠ e₂) (hm : f ∈ edges p) =>
    (mem_edges_split_iff (hp2 ▸ hed) (he2.symm ▸ hf)).2.2 (hp2 ▸ hm)
  have hsp3 := fun f (hf : f ≠ e₃) (hm : f ∈ edges p) =>
    (mem_edges_split_iff (hp3 ▸ hed) (he3.symm ▸ hf)).2.2 (hp3 ▸ hm)
  by_cases c1 : i1 < i2 ∧ i2 < i3
  · exact Or.inl ⟨L2, R2, u2, v2, hp2, he2, Or.inl ⟨h12'.mpr c1.1,
      (hsp2 e₃ h23.symm m3).resolve_left (fun h => by have := h32'.mp h; omega)⟩⟩
  by_cases c2 : i3 < i2 ∧ i2 < i1
  · exact Or.inl ⟨L2, R2, u2, v2, hp2, he2, Or.inr ⟨h32'.mpr c2.1,
      (hsp2 e₁ h12 m1).resolve_left (fun h => by have := h12'.mp h; omega)⟩⟩
  by_cases c3 : i2 < i1 ∧ i1 < i3
  · exact Or.inr (Or.inl ⟨L1, R1, u1, v1, hp1, he1, Or.inl ⟨h21'.mpr c3.1,
      (hsp1 e₃ h13.symm m3).resolve_left (fun h => by have := h31'.mp h; omega)⟩⟩)
  by_cases c4 : i3 < i1 ∧ i1 < i2
  · exact Or.inr (Or.inl ⟨L1, R1, u1, v1, hp1, he1, Or.inr ⟨h31'.mpr c4.1,
      (hsp1 e₂ h12.symm m2).resolve_left (fun h => by have := h21'.mp h; omega)⟩⟩)
  by_cases c5 : i1 < i3 ∧ i3 < i2
  · exact Or.inr (Or.inr ⟨L3, R3, u3, v3, hp3, he3, Or.inl ⟨h13'.mpr c5.1,
      (hsp3 e₂ h23 m2).resolve_left (fun h => by have := h23'.mp h; omega)⟩⟩)
  · have c6 : i2 < i3 ∧ i3 < i1 := by omega
    exact Or.inr (Or.inr ⟨L3, R3, u3, v3, hp3, he3, Or.inr ⟨h23'.mpr c6.1,
      (hsp3 e₁ h13 m1).resolve_left (fun h => by have := h13'.mp h; omega)⟩⟩)

private def cfg3 {E : Type*} [DecidableEq E] (ω : E → Bool) (e₁ e₂ e₃ : E)
    (b₁ b₂ b₃ : Bool) (e : E) : Bool :=
  if e = e₁ then b₁ else if e = e₂ then b₂ else if e = e₃ then b₃ else ω e

private lemma mdiff_empty {d n : ℕ} (a b : ℝ) (x y : Box d n) (ω : Edge d n → Bool) :
    mdiff a b x y ∅ ω = pt a b ω x y := by
  classical
  simp [mdiff]

private lemma mdiff_insert {d n : ℕ} [DecidableEq (Edge d n)] (a b : ℝ) (x y : Box d n)
    (S : Finset (Edge d n)) (ω : Edge d n → Bool) (e : Edge d n) (hn : e ∉ S) :
    mdiff a b x y (insert e S) ω =
      mdiff a b x y S (fun v => if v = e then true else ω v) -
      mdiff a b x y S (fun v => if v = e then false else ω v) := by
  classical
  unfold mdiff
  rw [Finset.sum_powerset_insert hn, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun T hT => ?_
    have hsub := Finset.mem_powerset.mp hT
    have hTn : e ∉ T := fun h => hn (hsub h)
    have hcard : (insert e S).card - (insert e T).card = S.card - T.card := by
      rw [Finset.card_insert_of_notMem hn, Finset.card_insert_of_notMem hTn]; omega
    rw [hcard]
    congr 2
    funext v
    by_cases hv : v = e
    · subst v; simp [hn]
    · by_cases hvS : v ∈ S <;> by_cases hvT : v ∈ T <;> simp [Finset.mem_insert, hv, hvS, hvT]
  · refine Finset.sum_congr rfl fun T hT => ?_
    have hsub := Finset.mem_powerset.mp hT
    have hTn : e ∉ T := fun h => hn (hsub h)
    have hle : T.card ≤ S.card := Finset.card_le_card hsub
    have hcard : (insert e S).card - T.card = (S.card - T.card) + 1 := by
      rw [Finset.card_insert_of_notMem hn]; omega
    rw [hcard, show (-1 : ℝ) ^ (S.card - T.card + 1) = -((-1 : ℝ) ^ (S.card - T.card)) by
      rw [pow_succ]; ring, neg_mul]
    congr 1
    congr 2
    funext v
    by_cases hv : v = e
    · subst v; simp [hn, hTn]
    · by_cases hvS : v ∈ S <;> by_cases hvT : v ∈ T <;> simp [Finset.mem_insert, hv, hvS, hvT]

private lemma mdiff_three {d n : ℕ} [DecidableEq (Edge d n)] (a b : ℝ) (x y : Box d n)
    (ω : Edge d n → Bool) (e₁ e₂ e₃ : Edge d n)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    let T := fun b₁ b₂ b₃ => pt a b (cfg3 ω e₁ e₂ e₃ b₁ b₂ b₃) x y
    mdiff a b x y ({e₁, e₂, e₃} : Finset (Edge d n)) ω =
      T true true true - T true true false - T true false true - T false true true +
      T true false false + T false true false + T false false true - T false false false := by
  dsimp only
  have h1 : e₁ ∉ ({e₂, e₃} : Finset (Edge d n)) := by simp [h12, h13]
  have h2 : e₂ ∉ ({e₃} : Finset (Edge d n)) := by simp [h23]
  rw [mdiff_insert a b x y {e₂, e₃} ω e₁ h1]
  rw [mdiff_insert a b x y {e₃} _ e₂ h2, mdiff_insert a b x y {e₃} _ e₂ h2]
  have hsing : ({e₃} : Finset (Edge d n)) = insert e₃ ∅ := rfl
  rw [hsing]
  rw [mdiff_insert a b x y ∅ _ e₃ (Finset.notMem_empty e₃),
      mdiff_insert a b x y ∅ _ e₃ (Finset.notMem_empty e₃),
      mdiff_insert a b x y ∅ _ e₃ (Finset.notMem_empty e₃),
      mdiff_insert a b x y ∅ _ e₃ (Finset.notMem_empty e₃)]
  simp only [mdiff_empty]
  have heq : ∀ (b₁ b₂ b₃ : Bool),
      (fun v => if v = e₃ then b₃ else if v = e₂ then b₂ else if v = e₁ then b₁ else ω v) =
      cfg3 ω e₁ e₂ e₃ b₁ b₂ b₃ := by
    intro b₁ b₂ b₃; funext v; unfold cfg3
    by_cases hv1 : v = e₁
    · subst v; simp [h12, h13]
    · by_cases hv2 : v = e₂
      · subst v; simp [hv1, h23]
      · simp [hv1, hv2]
  simp only [heq]
  ring

private lemma cfg3_flip1 {E : Type*} [DecidableEq E] (ω : E → Bool) (e₁ e₂ e₃ : E)
    (b₂ b₃ : Bool) :
    cfg3 ω e₁ e₂ e₃ false b₂ b₃ e₁ = false ∧
    cfg3 ω e₁ e₂ e₃ true b₂ b₃ e₁ = true ∧
    ∀ f, f ≠ e₁ → cfg3 ω e₁ e₂ e₃ false b₂ b₃ f = cfg3 ω e₁ e₂ e₃ true b₂ b₃ f := by
  refine ⟨by simp [cfg3], by simp [cfg3], fun f hf => by simp [cfg3, hf]⟩

private lemma cfg3_flip2 {E : Type*} [DecidableEq E] (ω : E → Bool) (e₁ e₂ e₃ : E)
    (h12 : e₁ ≠ e₂) (b₁ b₃ : Bool) :
    cfg3 ω e₁ e₂ e₃ b₁ false b₃ e₂ = false ∧
    cfg3 ω e₁ e₂ e₃ b₁ true b₃ e₂ = true ∧
    ∀ f, f ≠ e₂ → cfg3 ω e₁ e₂ e₃ b₁ false b₃ f = cfg3 ω e₁ e₂ e₃ b₁ true b₃ f := by
  refine ⟨by simp [cfg3, h12.symm], by simp [cfg3, h12.symm], fun f hf => by simp [cfg3, hf]⟩

private lemma cfg3_flip3 {E : Type*} [DecidableEq E] (ω : E → Bool) (e₁ e₂ e₃ : E)
    (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (b₁ b₂ : Bool) :
    cfg3 ω e₁ e₂ e₃ b₁ b₂ false e₃ = false ∧
    cfg3 ω e₁ e₂ e₃ b₁ b₂ true e₃ = true ∧
    ∀ f, f ≠ e₃ → cfg3 ω e₁ e₂ e₃ b₁ b₂ false f = cfg3 ω e₁ e₂ e₃ b₁ b₂ true f := by
  refine ⟨by simp [cfg3, h13.symm, h23.symm], by simp [cfg3, h13.symm, h23.symm],
    fun f hf => by simp [cfg3, hf]⟩

private lemma upper_of_middle {d n : ℕ} [DecidableEq (Edge d n)] {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {x y : Box d n} (hex : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) (e₁ e₂ e₃ : Edge d n)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    {p₀ : List (Box d n)} (hp₀ : goodPath x y p₀)
    (hopt₀ : pt a b (cfg3 ω e₁ e₂ e₃ false false false) x y =
      wcost a b (cfg3 ω e₁ e₂ e₃ false false false) p₀)
    {pL pR : List (Box d n)} {u v : Box d n}
    (hpeq : p₀ = pL ++ u :: v :: pR) (he2 : s(u, v) = e₂)
    (hm1 : e₁ ∈ edges (pL ++ [u])) (hm3 : e₃ ∈ edges (v :: pR)) :
    let T := fun b₁ b₂ b₃ => pt a b (cfg3 ω e₁ e₂ e₃ b₁ b₂ b₃) x y
    T true true true - T true true false - T true false true - T false true true +
      T true false false + T false true false + T false false true - T false false false ≤ b - a := by
  intro T
  have f1 (b₂ b₃) := pt_flip_bounds hab hex _ _ e₁
    (cfg3_flip1 ω e₁ e₂ e₃ b₂ b₃).1 (cfg3_flip1 ω e₁ e₂ e₃ b₂ b₃).2.1
    (cfg3_flip1 ω e₁ e₂ e₃ b₂ b₃).2.2
  have f2 (b₁ b₃) := pt_flip_bounds hab hex _ _ e₂
    (cfg3_flip2 ω e₁ e₂ e₃ h12 b₁ b₃).1 (cfg3_flip2 ω e₁ e₂ e₃ h12 b₁ b₃).2.1
    (cfg3_flip2 ω e₁ e₂ e₃ h12 b₁ b₃).2.2
  have f3 (b₁ b₂) := pt_flip_bounds hab hex _ _ e₃
    (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 b₁ b₂).1 (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 b₁ b₂).2.1
    (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 b₁ b₂).2.2
  obtain ⟨q, hq, hoptq⟩ := pt_witness a b (cfg3 ω e₁ e₂ e₃ true false true) hex
  by_cases hq2 : e₂ ∈ edges q
  · obtain ⟨qL, qR, u', v', hqeq, he2'⟩ := split_at_edge q e₂ hq2
    have hnd := edges_nodup p₀ hp₀.2.2.1
    rw [hpeq] at hnd
    have hself := notMem_split_self hnd
    rw [he2] at hself
    have hm1R : e₁ ∉ edges (v :: pR) :=
      (mem_edges_split_iff hnd (he2.symm ▸ h12)).1 hm1
    have hm3L : e₃ ∉ edges (pL ++ [u]) :=
      (mem_edges_split_iff hnd (he2.symm ▸ h23.symm)).2.1 hm3
    have hsp := splice_paths ha hab hp₀ hq hpeq he2 hqeq he2'
      (cfg3 ω e₁ e₂ e₃ false false true) (cfg3 ω e₁ e₂ e₃ true false false)
      (cfg3 ω e₁ e₂ e₃ false false false) (cfg3 ω e₁ e₂ e₃ true false true)
      (fun f hf h => by
        unfold cfg3 at h ⊢
        have hfe2 : f ≠ e₂ := fun heq => hself.1 (heq ▸ hf)
        have hfe3 : f ≠ e₃ := fun heq => hm3L (heq ▸ hf)
        simpa [hfe2, hfe3] using h)
      (fun f _ h => by
        unfold cfg3 at h ⊢
        split_ifs at h ⊢ <;> simp_all)
      (fun f _ h => by
        unfold cfg3 at h ⊢
        split_ifs at h ⊢ <;> simp_all)
      (fun f hf h => by
        unfold cfg3 at h ⊢
        have hfe1 : f ≠ e₁ := fun heq => hm1R (heq ▸ hf)
        have hfe2 : f ≠ e₂ := fun heq => hself.2 (heq ▸ hf)
        simpa [hfe1, hfe2] using h)
      (by simp [cfg3, h12.symm]) (by simp [cfg3, h12.symm])
    rw [← hopt₀, ← hoptq] at hsp
    have h3a := (f3 true true).2
    have h3b := (f3 false true).1
    dsimp only [T] at *
    linarith
  · have heq := pt_eq_of_notMem hab hex _ _ e₂
      (cfg3_flip2 ω e₁ e₂ e₃ h12 true true).1 (cfg3_flip2 ω e₁ e₂ e₃ h12 true true).2.1
      (cfg3_flip2 ω e₁ e₂ e₃ h12 true true).2.2 hq hoptq hq2
    have h2a := (f2 true false).1
    have h3b := (f3 false true).1
    have h3c := (f3 false false).2
    dsimp only [T] at *
    linarith

private lemma lower_of_splice {d n : ℕ} [DecidableEq (Edge d n)] {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {x y : Box d n} (hex : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) (e₁ e₂ e₃ : Edge d n)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    {p₁ p₂ : List (Box d n)} (hp₁ : goodPath x y p₁) (hp₂ : goodPath x y p₂)
    (hopt₁ : pt a b (cfg3 ω e₁ e₂ e₃ true false false) x y =
      wcost a b (cfg3 ω e₁ e₂ e₃ true false false) p₁)
    (hopt₂ : pt a b (cfg3 ω e₁ e₂ e₃ false true false) x y =
      wcost a b (cfg3 ω e₁ e₂ e₃ false true false) p₂)
    {pL pR qL qR : List (Box d n)} {u v u' v' : Box d n}
    (hp1eq : p₁ = pL ++ u :: v :: pR) (he3p : s(u, v) = e₃) (hm2L : e₂ ∈ edges (pL ++ [u]))
    (hp2eq : p₂ = qL ++ u' :: v' :: qR) (he3q : s(u', v') = e₃) (hm1R : e₁ ∈ edges (v' :: qR)) :
    let T := fun b₁ b₂ b₃ => pt a b (cfg3 ω e₁ e₂ e₃ b₁ b₂ b₃) x y;
    -(T true true true - T true true false - T true false true - T false true true +
      T true false false + T false true false + T false false true - T false false false) ≤ b - a := by
  intro T
  have f2 (b₁ b₃) := pt_flip_bounds hab hex _ _ e₂
    (cfg3_flip2 ω e₁ e₂ e₃ h12 b₁ b₃).1 (cfg3_flip2 ω e₁ e₂ e₃ h12 b₁ b₃).2.1
    (cfg3_flip2 ω e₁ e₂ e₃ h12 b₁ b₃).2.2
  have hnd1 := edges_nodup p₁ hp₁.2.2.1
  rw [hp1eq] at hnd1
  have hself1 := notMem_split_self hnd1
  rw [he3p] at hself1
  have hm2R : e₂ ∉ edges (v :: pR) := (mem_edges_split_iff hnd1 (he3p.symm ▸ h23)).1 hm2L
  have hnd2 := edges_nodup p₂ hp₂.2.2.1
  rw [hp2eq] at hnd2
  have hself2 := notMem_split_self hnd2
  rw [he3q] at hself2
  have hm1L : e₁ ∉ edges (qL ++ [u']) := (mem_edges_split_iff hnd2 (he3q.symm ▸ h13)).2.1 hm1R
  have hsp := splice_paths ha hab hp₁ hp₂ hp1eq he3p hp2eq he3q
    (cfg3 ω e₁ e₂ e₃ false false false) (cfg3 ω e₁ e₂ e₃ true true false)
    (cfg3 ω e₁ e₂ e₃ true false false) (cfg3 ω e₁ e₂ e₃ false true false)
    (fun f _ h => by unfold cfg3 at h ⊢; split_ifs at h ⊢ <;> simp_all)
    (fun f _ h => by unfold cfg3 at h ⊢; split_ifs at h ⊢ <;> simp_all)
    (fun f hf h => by
      unfold cfg3 at h ⊢
      have hfe1 : f ≠ e₁ := fun heq => hm1L (heq ▸ hf)
      have hfe3 : f ≠ e₃ := fun heq => hself2.1 (heq ▸ hf)
      simpa [hfe1, hfe3] using h)
    (fun f hf h => by
      unfold cfg3 at h ⊢
      have hfe2 : f ≠ e₂ := fun heq => hm2R (heq ▸ hf)
      have hfe3 : f ≠ e₃ := fun heq => hself1.2 (heq ▸ hf)
      simpa [hfe2, hfe3] using h)
    (by simp [cfg3, h13.symm, h23.symm]) (by simp [cfg3, h13.symm, h23.symm])
  rw [← hopt₁, ← hopt₂] at hsp
  have h2a := (f2 true true).1
  have h2b := (f2 false true).2
  dsimp only [T] at *
  linarith

private lemma cfg3_perm13 {E : Type*} [DecidableEq E] (ω : E → Bool) (e₁ e₂ e₃ : E)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (b₁ b₂ b₃ : Bool) :
    cfg3 ω e₃ e₂ e₁ b₃ b₂ b₁ = cfg3 ω e₁ e₂ e₃ b₁ b₂ b₃ := by
  funext v; unfold cfg3
  by_cases h1 : v = e₁
  · subst v; simp [h12, h13]
  · by_cases h2 : v = e₂
    · subst v; simp [h1, h23]
    · by_cases h3 : v = e₃
      · subst v; simp [h1, h2]
      · simp [h1, h2, h3]

private lemma cfg3_perm12 {E : Type*} [DecidableEq E] (ω : E → Bool) (e₁ e₂ e₃ : E)
    (h12 : e₁ ≠ e₂) (b₁ b₂ b₃ : Bool) :
    cfg3 ω e₂ e₁ e₃ b₂ b₁ b₃ = cfg3 ω e₁ e₂ e₃ b₁ b₂ b₃ := by
  funext v; unfold cfg3
  by_cases h1 : v = e₁
  · subst v; simp [h12]
  · by_cases h2 : v = e₂
    · subst v; simp [h1]
    · simp [h1, h2]

private lemma cfg3_perm23 {E : Type*} [DecidableEq E] (ω : E → Bool) (e₁ e₂ e₃ : E)
    (h23 : e₂ ≠ e₃) (b₁ b₂ b₃ : Bool) :
    cfg3 ω e₁ e₃ e₂ b₁ b₃ b₂ = cfg3 ω e₁ e₂ e₃ b₁ b₂ b₃ := by
  funext v; unfold cfg3
  by_cases h1 : v = e₁
  · subst v; simp
  · by_cases h2 : v = e₂
    · subst v; simp [h1, h23]
    · simp [h1, h2]

private lemma cfg3_perm312 {E : Type*} [DecidableEq E] (ω : E → Bool) (e₁ e₂ e₃ : E)
    (_h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) (b₁ b₂ b₃ : Bool) :
    cfg3 ω e₃ e₁ e₂ b₃ b₁ b₂ = cfg3 ω e₁ e₂ e₃ b₁ b₂ b₃ := by
  funext v; unfold cfg3
  by_cases h1 : v = e₁
  · subst v; simp [h13]
  · by_cases h2 : v = e₂
    · subst v; simp [h1, h23]
    · by_cases h3 : v = e₃
      · subst v; simp [h1, h2]
      · simp [h1, h2, h3]

private lemma cfg3_perm231 {E : Type*} [DecidableEq E] (ω : E → Bool) (e₁ e₂ e₃ : E)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (_h23 : e₂ ≠ e₃) (b₁ b₂ b₃ : Bool) :
    cfg3 ω e₂ e₃ e₁ b₂ b₃ b₁ = cfg3 ω e₁ e₂ e₃ b₁ b₂ b₃ := by
  funext v; unfold cfg3
  by_cases h1 : v = e₁
  · subst v; simp [h12, h13]
  · by_cases h2 : v = e₂
    · subst v; simp [h1]
    · by_cases h3 : v = e₃
      · subst v; simp [h1, h2]
      · simp [h1, h2, h3]

private lemma order_pair {V : Type*} [DecidableEq (Sym2 V)] (p : List V) (hnd : p.Nodup)
    (a' b' : Sym2 V) (hab' : a' ≠ b') (ha' : a' ∈ edges p) (hb' : b' ∈ edges p)
    {La Ra Lb Rb : List V} {u v u' v' : V}
    (hpa : p = La ++ u :: v :: Ra) (hea : s(u, v) = a')
    (hpb : p = Lb ++ u' :: v' :: Rb) (heb : s(u', v') = b') :
    a' ∈ edges (Lb ++ [u']) ↔ b' ∈ edges (v :: Ra) := by
  have hed := edges_nodup p hnd
  have idx_lt : ∀ (L R : List V) (x0 y0 : V) (f : Sym2 V),
      p = L ++ x0 :: y0 :: R → f ≠ s(x0, y0) → f ∈ edges p →
      (f ∈ edges (L ++ [x0]) ↔ (edges p).idxOf f < (edges p).idxOf s(x0, y0)) := by
    intro L R x0 y0 f hpeq hne hfm
    have heds : edges p = edges (L ++ [x0]) ++ s(x0, y0) :: edges (y0 :: R) := by
      rw [hpeq, edges_split_pair]
    have hnd' : (edges (L ++ [x0]) ++ s(x0, y0) :: edges (y0 :: R)).Nodup := heds ▸ hed
    have hlen : (edges p).idxOf s(x0, y0) = (edges (L ++ [x0])).length := by
      rw [heds, List.idxOf_append_of_notMem (by
        have hdis := (List.nodup_append.mp hnd').2.2
        exact fun h => hdis _ h _ (List.mem_cons_self ..) rfl), List.idxOf_cons_self]
      omega
    rw [hlen]
    constructor
    · intro hfL
      rw [heds, List.idxOf_append_of_mem hfL]
      exact List.idxOf_lt_length_of_mem hfL
    · intro hlt
      by_contra hfL
      rw [heds, List.idxOf_append_of_notMem hfL] at hlt
      omega
  have h1 : a' ∈ edges (Lb ++ [u']) ↔ (edges p).idxOf a' < (edges p).idxOf b' := by
    simpa only [heb] using idx_lt Lb Rb u' v' a' hpb (heb.symm ▸ hab') ha'
  have h2 : b' ∈ edges (La ++ [u]) ↔ (edges p).idxOf b' < (edges p).idxOf a' := by
    simpa only [hea] using idx_lt La Ra u v b' hpa (hea.symm ▸ hab'.symm) hb'
  have hne_idx : (edges p).idxOf a' ≠ (edges p).idxOf b' := fun h =>
    hab' ((List.idxOf_inj ha').mp h)
  have hdis := mem_edges_split_iff (hpa ▸ hed) (hea.symm ▸ hab'.symm)
  constructor
  · intro haL
    have hlt := h1.mp haL
    exact (hdis.2.2 (hpa ▸ hb')).resolve_left (fun hbL => by have := h2.mp hbL; omega)
  · intro hbR
    have hnotL := hdis.2.1 hbR
    exact h1.mpr (by
      have : ¬ (edges p).idxOf b' < (edges p).idxOf a' := fun h => hnotL (h2.mpr h)
      omega)

private lemma mdiff_three_lower {d n : ℕ} [DecidableEq (Edge d n)] {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {x y : Box d n} (hex : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) (e₁ e₂ e₃ : Edge d n)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    let T := fun b₁ b₂ b₃ => pt a b (cfg3 ω e₁ e₂ e₃ b₁ b₂ b₃) x y;
    -(T true true true - T true true false - T true false true - T false true true +
      T true false false + T false true false + T false false true - T false false false) ≤ b - a := by
  intro T
  have f1 (b₂ b₃) := pt_flip_bounds hab hex _ _ e₁
    (cfg3_flip1 ω e₁ e₂ e₃ b₂ b₃).1 (cfg3_flip1 ω e₁ e₂ e₃ b₂ b₃).2.1
    (cfg3_flip1 ω e₁ e₂ e₃ b₂ b₃).2.2
  have f2 (b₁ b₃) := pt_flip_bounds hab hex _ _ e₂
    (cfg3_flip2 ω e₁ e₂ e₃ h12 b₁ b₃).1 (cfg3_flip2 ω e₁ e₂ e₃ h12 b₁ b₃).2.1
    (cfg3_flip2 ω e₁ e₂ e₃ h12 b₁ b₃).2.2
  have f3 (b₁ b₂) := pt_flip_bounds hab hex _ _ e₃
    (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 b₁ b₂).1 (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 b₁ b₂).2.1
    (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 b₁ b₂).2.2
  obtain ⟨p₁, hp₁, hopt₁⟩ := pt_witness a b (cfg3 ω e₁ e₂ e₃ true false false) hex
  obtain ⟨p₂, hp₂, hopt₂⟩ := pt_witness a b (cfg3 ω e₁ e₂ e₃ false true false) hex
  obtain ⟨p₃, hp₃, hopt₃⟩ := pt_witness a b (cfg3 ω e₁ e₂ e₃ false false true) hex
  by_cases h1_1 : e₁ ∈ edges p₁
  · have hd := pt_diff_eq_of_mem hab hex _ _ e₁
      (cfg3_flip1 ω e₁ e₂ e₃ false false).1 (cfg3_flip1 ω e₁ e₂ e₃ false false).2.1
      (cfg3_flip1 ω e₁ e₂ e₃ false false).2.2 hp₁ hopt₁ h1_1
    dsimp only [T]; linarith [(f1 true true).1, (f1 true false).2, (f1 false true).2]
  by_cases h2_2 : e₂ ∈ edges p₂
  · have hd := pt_diff_eq_of_mem hab hex _ _ e₂
      (cfg3_flip2 ω e₁ e₂ e₃ h12 false false).1 (cfg3_flip2 ω e₁ e₂ e₃ h12 false false).2.1
      (cfg3_flip2 ω e₁ e₂ e₃ h12 false false).2.2 hp₂ hopt₂ h2_2
    dsimp only [T]; linarith [(f2 true true).1, (f2 true false).2, (f2 false true).2]
  by_cases h3_3 : e₃ ∈ edges p₃
  · have hd := pt_diff_eq_of_mem hab hex _ _ e₃
      (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 false false).1 (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 false false).2.1
      (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 false false).2.2 hp₃ hopt₃ h3_3
    dsimp only [T]; linarith [(f3 true true).1, (f3 true false).2, (f3 false true).2]
  by_cases h1_2 : e₂ ∈ edges p₁
  swap
  · have heq := pt_eq_of_notMem hab hex _ _ e₂
      (cfg3_flip2 ω e₁ e₂ e₃ h12 true false).1 (cfg3_flip2 ω e₁ e₂ e₃ h12 true false).2.1
      (cfg3_flip2 ω e₁ e₂ e₃ h12 true false).2.2 hp₁ hopt₁ h1_2
    dsimp only [T]; linarith [(f2 true true).1, (f2 false true).2, (f2 false false).1]
  by_cases h1_3 : e₃ ∈ edges p₁
  swap
  · have heq := pt_eq_of_notMem hab hex _ _ e₃
      (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 true false).1 (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 true false).2.1
      (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 true false).2.2 hp₁ hopt₁ h1_3
    dsimp only [T]; linarith [(f3 true true).1, (f3 false true).2, (f3 false false).1]
  by_cases h2_1 : e₁ ∈ edges p₂
  swap
  · have heq := pt_eq_of_notMem hab hex _ _ e₁
      (cfg3_flip1 ω e₁ e₂ e₃ true false).1 (cfg3_flip1 ω e₁ e₂ e₃ true false).2.1
      (cfg3_flip1 ω e₁ e₂ e₃ true false).2.2 hp₂ hopt₂ h2_1
    dsimp only [T]; linarith [(f1 true true).1, (f1 false true).2, (f1 false false).1]
  by_cases h2_3 : e₃ ∈ edges p₂
  swap
  · have heq := pt_eq_of_notMem hab hex _ _ e₃
      (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 false true).1 (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 false true).2.1
      (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 false true).2.2 hp₂ hopt₂ h2_3
    dsimp only [T]; linarith [(f3 true true).1, (f3 true false).2, (f3 false false).1]
  by_cases h3_1 : e₁ ∈ edges p₃
  swap
  · have heq := pt_eq_of_notMem hab hex _ _ e₁
      (cfg3_flip1 ω e₁ e₂ e₃ false true).1 (cfg3_flip1 ω e₁ e₂ e₃ false true).2.1
      (cfg3_flip1 ω e₁ e₂ e₃ false true).2.2 hp₃ hopt₃ h3_1
    dsimp only [T]; linarith [(f1 true true).1, (f1 true false).2, (f1 false false).1]
  by_cases h3_2 : e₂ ∈ edges p₃
  swap
  · have heq := pt_eq_of_notMem hab hex _ _ e₂
      (cfg3_flip2 ω e₁ e₂ e₃ h12 false true).1 (cfg3_flip2 ω e₁ e₂ e₃ h12 false true).2.1
      (cfg3_flip2 ω e₁ e₂ e₃ h12 false true).2.2 hp₃ hopt₃ h3_2
    dsimp only [T]; linarith [(f2 true true).1, (f2 true false).2, (f2 false false).1]
  obtain ⟨L13, R13, u13, v13, hp1_3, he13⟩ := split_at_edge p₁ e₃ h1_3
  obtain ⟨L23, R23, u23, v23, hp2_3, he23⟩ := split_at_edge p₂ e₃ h2_3
  obtain ⟨L12, R12, u12, v12, hp1_2, he12⟩ := split_at_edge p₁ e₂ h1_2
  obtain ⟨L32, R32, u32, v32, hp3_2, he32⟩ := split_at_edge p₃ e₂ h3_2
  obtain ⟨L21, R21, u21, v21, hp2_1, he21⟩ := split_at_edge p₂ e₁ h2_1
  obtain ⟨L31, R31, u31, v31, hp3_1, he31⟩ := split_at_edge p₃ e₁ h3_1
  have hnd1 := edges_nodup p₁ hp₁.2.2.1
  have hnd2 := edges_nodup p₂ hp₂.2.2.1
  have hnd3 := edges_nodup p₃ hp₃.2.2.1
  have op1 := order_pair p₁ hp₁.2.2.1 e₂ e₃ h23 h1_2 h1_3 hp1_2 he12 hp1_3 he13
  have op2 := order_pair p₂ hp₂.2.2.1 e₁ e₃ h13 h2_1 h2_3 hp2_1 he21 hp2_3 he23
  have op3 := order_pair p₃ hp₃.2.2.1 e₁ e₂ h12 h3_1 h3_2 hp3_1 he31 hp3_2 he32
  have sp13 := (mem_edges_split_iff (hp1_3 ▸ hnd1) (he13.symm ▸ h23)).2.2 (hp1_3 ▸ h1_2)
  have sp23 := (mem_edges_split_iff (hp2_3 ▸ hnd2) (he23.symm ▸ h13)).2.2 (hp2_3 ▸ h2_1)
  have sp12 := (mem_edges_split_iff (hp1_2 ▸ hnd1) (he12.symm ▸ h23.symm)).2.2 (hp1_2 ▸ h1_3)
  have sp32 := (mem_edges_split_iff (hp3_2 ▸ hnd3) (he32.symm ▸ h12)).2.2 (hp3_2 ▸ h3_1)
  have sp21 := (mem_edges_split_iff (hp2_1 ▸ hnd2) (he21.symm ▸ h13.symm)).2.2 (hp2_1 ▸ h2_3)
  have sp31 := (mem_edges_split_iff (hp3_1 ▸ hnd3) (he31.symm ▸ h12.symm)).2.2 (hp3_1 ▸ h3_2)
  by_cases hx : e₂ ∈ edges (L13 ++ [u13])
  · by_cases hy : e₁ ∈ edges (v23 :: R23)
    · exact lower_of_splice ha hab hex ω e₁ e₂ e₃ h12 h13 h23 hp₁ hp₂ hopt₁ hopt₂
        hp1_3 he13 hx hp2_3 he23 hy
    · have hyL : e₁ ∈ edges (L23 ++ [u23]) := sp23.resolve_right hy
      have h1R : e₃ ∈ edges (v12 :: R12) := op1.mp hx
      have h2R : e₃ ∈ edges (v21 :: R21) := op2.mp hyL
      by_cases hz : e₁ ∈ edges (L32 ++ [u32])
      · have hstep := lower_of_splice ha hab hex ω e₃ e₁ e₂ h13.symm h23.symm h12
          hp₃ hp₁
          (by simpa only [cfg3_perm312 ω e₁ e₂ e₃ h12 h13 h23] using hopt₃)
          (by simpa only [cfg3_perm312 ω e₁ e₂ e₃ h12 h13 h23] using hopt₁)
          hp3_2 he32 hz hp1_2 he12 h1R
        dsimp only at hstep
        simp only [cfg3_perm312 ω e₁ e₂ e₃ h12 h13 h23] at hstep
        dsimp only [T]; linarith
      · have h3L : e₂ ∈ edges (L31 ++ [u31]) := by
          by_contra hnot
          exact hz (op3.mpr (sp31.resolve_left hnot))
        have hstep := lower_of_splice ha hab hex ω e₃ e₂ e₁ h23.symm h13.symm h12.symm
          hp₃ hp₂
          (by simpa only [cfg3_perm13 ω e₁ e₂ e₃ h12 h13 h23] using hopt₃)
          (by simpa only [cfg3_perm13 ω e₁ e₂ e₃ h12 h13 h23] using hopt₂)
          hp3_1 he31 h3L hp2_1 he21 h2R
        dsimp only at hstep
        simp only [cfg3_perm13 ω e₁ e₂ e₃ h12 h13 h23] at hstep
        dsimp only [T]; linarith
  · have hxR : e₂ ∈ edges (v13 :: R13) := sp13.resolve_left hx
    by_cases hy : e₁ ∈ edges (L23 ++ [u23])
    · have hstep := lower_of_splice ha hab hex ω e₂ e₁ e₃ h12.symm h23 h13
        hp₂ hp₁
        (by simpa only [cfg3_perm12 ω e₁ e₂ e₃ h12] using hopt₂)
        (by simpa only [cfg3_perm12 ω e₁ e₂ e₃ h12] using hopt₁)
        hp2_3 he23 hy hp1_3 he13 hxR
      dsimp only at hstep
      simp only [cfg3_perm12 ω e₁ e₂ e₃ h12] at hstep
      dsimp only [T]; linarith
    · have h1L : e₃ ∈ edges (L12 ++ [u12]) := by
        by_contra hnot
        exact hx (op1.mpr (sp12.resolve_left hnot))
      have h2L : e₃ ∈ edges (L21 ++ [u21]) := by
        by_contra hnot
        exact hy (op2.mpr (sp21.resolve_left hnot))
      by_cases hz : e₁ ∈ edges (v32 :: R32)
      · have hstep := lower_of_splice ha hab hex ω e₁ e₃ e₂ h13 h12 h23.symm
          hp₁ hp₃
          (by simpa only [cfg3_perm23 ω e₁ e₂ e₃ h23] using hopt₁)
          (by simpa only [cfg3_perm23 ω e₁ e₂ e₃ h23] using hopt₃)
          hp1_2 he12 h1L hp3_2 he32 hz
        dsimp only at hstep
        simp only [cfg3_perm23 ω e₁ e₂ e₃ h23] at hstep
        dsimp only [T]; linarith
      · have hzL : e₁ ∈ edges (L32 ++ [u32]) := sp32.resolve_right hz
        have h3R : e₂ ∈ edges (v31 :: R31) := op3.mp hzL
        have hstep := lower_of_splice ha hab hex ω e₂ e₃ e₁ h23 h12.symm h13.symm
          hp₂ hp₃
          (by simpa only [cfg3_perm231 ω e₁ e₂ e₃ h12 h13 h23] using hopt₂)
          (by simpa only [cfg3_perm231 ω e₁ e₂ e₃ h12 h13 h23] using hopt₃)
          hp2_1 he21 h2L hp3_1 he31 h3R
        dsimp only at hstep
        simp only [cfg3_perm231 ω e₁ e₂ e₃ h12 h13 h23] at hstep
        dsimp only [T]; linarith

private lemma mdiff_three_upper {d n : ℕ} [DecidableEq (Edge d n)] {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {x y : Box d n} (hex : ∃ p, goodPath x y p)
    (ω : Edge d n → Bool) (e₁ e₂ e₃ : Edge d n)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    let T := fun b₁ b₂ b₃ => pt a b (cfg3 ω e₁ e₂ e₃ b₁ b₂ b₃) x y
    T true true true - T true true false - T true false true - T false true true +
      T true false false + T false true false + T false false true - T false false false ≤ b - a := by
  intro T
  have f1 (b₂ b₃) := pt_flip_bounds hab hex _ _ e₁
    (cfg3_flip1 ω e₁ e₂ e₃ b₂ b₃).1 (cfg3_flip1 ω e₁ e₂ e₃ b₂ b₃).2.1
    (cfg3_flip1 ω e₁ e₂ e₃ b₂ b₃).2.2
  have f2 (b₁ b₃) := pt_flip_bounds hab hex _ _ e₂
    (cfg3_flip2 ω e₁ e₂ e₃ h12 b₁ b₃).1 (cfg3_flip2 ω e₁ e₂ e₃ h12 b₁ b₃).2.1
    (cfg3_flip2 ω e₁ e₂ e₃ h12 b₁ b₃).2.2
  have f3 (b₁ b₂) := pt_flip_bounds hab hex _ _ e₃
    (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 b₁ b₂).1 (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 b₁ b₂).2.1
    (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 b₁ b₂).2.2
  obtain ⟨p₀, hp₀, hopt₀⟩ := pt_witness a b (cfg3 ω e₁ e₂ e₃ false false false) hex
  by_cases m1 : e₁ ∈ edges p₀
  swap
  · have heq := pt_eq_of_notMem hab hex _ _ e₁
      (cfg3_flip1 ω e₁ e₂ e₃ false false).1 (cfg3_flip1 ω e₁ e₂ e₃ false false).2.1
      (cfg3_flip1 ω e₁ e₂ e₃ false false).2.2 hp₀ hopt₀ m1
    dsimp only [T]; linarith [(f1 true true).2, (f1 true false).1, (f1 false true).1]
  by_cases m2 : e₂ ∈ edges p₀
  swap
  · have heq := pt_eq_of_notMem hab hex _ _ e₂
      (cfg3_flip2 ω e₁ e₂ e₃ h12 false false).1 (cfg3_flip2 ω e₁ e₂ e₃ h12 false false).2.1
      (cfg3_flip2 ω e₁ e₂ e₃ h12 false false).2.2 hp₀ hopt₀ m2
    dsimp only [T]; linarith [(f2 true true).2, (f2 true false).1, (f2 false true).1]
  by_cases m3 : e₃ ∈ edges p₀
  swap
  · have heq := pt_eq_of_notMem hab hex _ _ e₃
      (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 false false).1 (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 false false).2.1
      (cfg3_flip3 ω e₁ e₂ e₃ h13 h23 false false).2.2 hp₀ hopt₀ m3
    dsimp only [T]; linarith [(f3 true true).2, (f3 true false).1, (f3 false true).1]
  rcases exists_middle_split p₀ hp₀.2.2.1 e₁ e₂ e₃ h12 h13 h23 m1 m2 m3 with
    ⟨pL, pR, u, v, hpeq, he2, hord⟩ | ⟨pL, pR, u, v, hpeq, he1, hord⟩ | ⟨pL, pR, u, v, hpeq, he3, hord⟩
  · rcases hord with ⟨hm1, hm3⟩ | ⟨hm3, hm1⟩
    · exact upper_of_middle ha hab hex ω e₁ e₂ e₃ h12 h13 h23 hp₀ hopt₀ hpeq he2 hm1 hm3
    · have hstep := upper_of_middle ha hab hex ω e₃ e₂ e₁ h23.symm h13.symm h12.symm hp₀
        (by simpa only [cfg3_perm13 ω e₁ e₂ e₃ h12 h13 h23] using hopt₀) hpeq he2 hm3 hm1
      dsimp only at hstep; simp only [cfg3_perm13 ω e₁ e₂ e₃ h12 h13 h23] at hstep
      dsimp only [T]; linarith
  · rcases hord with ⟨hm2, hm3⟩ | ⟨hm3, hm2⟩
    · have hstep := upper_of_middle ha hab hex ω e₂ e₁ e₃ h12.symm h23 h13 hp₀
        (by simpa only [cfg3_perm12 ω e₁ e₂ e₃ h12] using hopt₀) hpeq he1 hm2 hm3
      dsimp only at hstep; simp only [cfg3_perm12 ω e₁ e₂ e₃ h12] at hstep
      dsimp only [T]; linarith
    · have hstep := upper_of_middle ha hab hex ω e₃ e₁ e₂ h13.symm h23.symm h12 hp₀
        (by simpa only [cfg3_perm312 ω e₁ e₂ e₃ h12 h13 h23] using hopt₀) hpeq he1 hm3 hm2
      dsimp only at hstep; simp only [cfg3_perm312 ω e₁ e₂ e₃ h12 h13 h23] at hstep
      dsimp only [T]; linarith
  · rcases hord with ⟨hm1, hm2⟩ | ⟨hm2, hm1⟩
    · have hstep := upper_of_middle ha hab hex ω e₁ e₃ e₂ h13 h12 h23.symm hp₀
        (by simpa only [cfg3_perm23 ω e₁ e₂ e₃ h23] using hopt₀) hpeq he3 hm1 hm2
      dsimp only at hstep; simp only [cfg3_perm23 ω e₁ e₂ e₃ h23] at hstep
      dsimp only [T]; linarith
    · have hstep := upper_of_middle ha hab hex ω e₂ e₃ e₁ h23 h12.symm h13.symm hp₀
        (by simpa only [cfg3_perm231 ω e₁ e₂ e₃ h12 h13 h23] using hopt₀) hpeq he3 hm2 hm1
      dsimp only at hstep; simp only [cfg3_perm231 ω e₁ e₂ e₃ h12 h13 h23] at hstep
      dsimp only [T]; linarith

private lemma mdiff_three_bound {d n : ℕ} [DecidableEq (Edge d n)] {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (x y : Box d n) (ω : Edge d n → Bool)
    (e₁ e₂ e₃ : Edge d n) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    |mdiff a b x y ({e₁, e₂, e₃} : Finset (Edge d n)) ω| ≤ b - a := by
  rw [mdiff_three a b x y ω e₁ e₂ e₃ h12 h13 h23]
  by_cases hex : ∃ p, goodPath x y p
  · rw [abs_le]
    refine ⟨?_, mdiff_three_upper ha hab hex ω e₁ e₂ e₃ h12 h13 h23⟩
    have hlo := mdiff_three_lower ha hab hex ω e₁ e₂ e₃ h12 h13 h23
    dsimp only at hlo ⊢
    linarith
  · simp only [pt_eq_zero_of_no_path a b _ hex]
    norm_num
    linarith

private lemma main_bound :
    ∀ d : ℕ, 3 ≤ d → ∀ a b : ℝ, 0 < a → a < b →
      ∀ (n : ℕ) (x y : Box d n) (S : Finset (Edge d n)) (ω : Edge d n → Bool),
        S.card = 3 → |mdiff a b x y S ω / (b - a)| ≤ 1 := by
  classical
  intro d _ a b ha hab n x y S ω hS
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hS
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [abs_div, abs_of_pos hba, div_le_one hba]
  exact mdiff_three_bound ha hab x y ω e₁ e₂ e₃ h12 h13 h23

end OMA_arxiv_2504_08938_R1_H1

theorem OMA.solution : OMA.R_arxiv_2504_08938_R1.H1 := by
  intro d hd a b ha hab r hr
  obtain ⟨n, x, y, S, ω, _, _, hS, _, rfl⟩ := hr
  exact OMA_arxiv_2504_08938_R1_H1.main_bound d hd a b ha hab n x y S ω hS
