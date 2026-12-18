import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R3

/-! A longest-path proof of the regular case of Jackson's semidegree theorem.
    Bill Jackson, Long paths and cycles in oriented graphs (1981). -/

namespace Jackson

private theorem max_list_length {V : Type} (P : List V → Prop) (bound : ℕ)
    (bound_ok : ∀ l, P l → l.length ≤ bound) (witness : ∃ l, P l) :
    ∃ p, P p ∧ ∀ l, P l → l.length ≤ p.length := by
  classical
  let attainable (n : ℕ) := ∃ l, P l ∧ l.length = n
  obtain ⟨l, hl⟩ := witness
  obtain ⟨p, hp, len⟩ := Nat.findGreatest_spec (P := attainable) (bound_ok l hl) ⟨l, hl, rfl⟩
  refine ⟨p, hp, fun z hz => ?_⟩
  rw [len]
  exact Nat.le_findGreatest (P := attainable) (bound_ok z hz) ⟨z, hz, rfl⟩

/-- Choose a longest path ending at t and a longest chain outside it feeding t. -/
private theorem setup_paths {V : Type} [Fintype V] [Nonempty V] (R : V → V → Prop) [DecidableRel R]
    (k : ℕ) (ori : ∀ x y, R x y → ¬ R y x)
    (outD : ∀ x, (Finset.univ.filter (R x)).card = k)
    (inD : ∀ x, (Finset.univ.filter (fun v => R v x)).card = k)
    (short : ∀ z : List V, z.Nodup → z.IsChain R → z.length ≤ 2 * k) :
    ∃ (p q : List V) (t a : V), p.Nodup ∧ q.Nodup ∧ p.Disjoint q ∧ p.IsChain R ∧
      (q ++ [t]).IsChain R ∧ p.getLast? = some t ∧ q.head? = some a ∧
      (∀ z : List V, z.Nodup → z.IsChain R → z.length ≤ p.length) ∧
      (∀ v, R t v → v ∈ p) ∧ (∀ v, R v a → v ∈ p ∨ v ∈ q) := by
  classical
  obtain ⟨w⟩ := ‹Nonempty V›
  obtain ⟨p, ⟨pn, pc⟩, pm⟩ := max_list_length (fun z : List V => z.Nodup ∧ z.IsChain R)
    (2 * k) (fun z hz => short z hz.1 hz.2) ⟨[w], by simp⟩
  have pmax (z : List V) (nz : z.Nodup) (cz : z.IsChain R) : z.length ≤ p.length :=
    pm z ⟨nz,cz⟩
  have pne : p ≠ [] := by
    intro he
    have h := pmax [w] (by simp) (by simp)
    simp [he] at h
  let t := p.getLast pne
  have tlast : p.getLast? = some t := List.getLast?_eq_some_getLast pne
  have hout (v : V) (hv : R t v) : v ∈ p := by
    by_contra h
    have ext : (p ++ [v]).IsChain R := List.isChain_append.mpr
      ⟨pc, by simp, by simpa [tlast] using hv⟩
    have hm := pmax (p ++ [v]) (by simpa using pn.concat h) ext
    simp at hm
  have tin : t ∈ p := List.getLast_mem pne
  have incoming : ∃ v, R v t ∧ v ∉ p := by
    by_contra! hh
    let O := Finset.univ.filter (R t)
    let I := Finset.univ.filter (fun v => R v t)
    have dis : Disjoint O I := Finset.disjoint_left.mpr (by
      intro x ox ix
      exact ori t x (Finset.mem_filter.mp ox).2 (Finset.mem_filter.mp ix).2)
    have sub : O ∪ I ⊆ p.toFinset.erase t := by
      intro x hx
      rcases Finset.mem_union.mp hx with ox | ix
      · have a := (Finset.mem_filter.mp ox).2
        exact Finset.mem_erase.mpr ⟨fun eq => by subst x; exact ori t t a a,
          List.mem_toFinset.mpr (hout x a)⟩
      · have a := (Finset.mem_filter.mp ix).2
        exact Finset.mem_erase.mpr ⟨fun eq => by subst x; exact ori t t a a,
          List.mem_toFinset.mpr (hh x a)⟩
    have h := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis, show O.card = k from outD t,
      show I.card = k from inD t] at h
    have hc := Finset.card_erase_add_one (List.mem_toFinset.mpr tin)
    have plen := List.toFinset_card_of_nodup pn
    have ps := short p pn pc
    omega
  obtain ⟨v, vst, vp⟩ := incoming
  let Q (z : List V) := z.Nodup ∧ p.Disjoint z ∧ (z ++ [t]).IsChain R
  have qlen (z : List V) (hz : Q z) : z.length ≤ 2 * k :=
    short z hz.1 hz.2.2.left_of_append
  have qone : Q [v] := ⟨by simp, by simpa using vp, by simpa using vst⟩
  obtain ⟨q, hq, qm⟩ := max_list_length Q (2 * k) qlen ⟨[v], qone⟩
  have qne : q ≠ [] := by
    intro he
    have h := qm [v] qone
    simp [he] at h
  let a := q.head qne
  have ahead : q.head? = some a := List.head?_eq_some_head qne
  refine ⟨p,q,t,a,pn,hq.1,hq.2.1,pc,hq.2.2,tlast,ahead,pmax,hout,?_⟩
  intro x xa
  by_contra! hh
  have push : Q (x :: q) := by
    refine ⟨List.nodup_cons.mpr ⟨hh.2,hq.1⟩, ?_, ?_⟩
    · exact List.disjoint_cons_right.mpr ⟨hh.1,hq.2.1⟩
    · obtain ⟨tail, eq⟩ := List.head?_eq_some_iff.mp ahead
      have old := hq.2.2
      rw [eq] at old ⊢
      exact List.isChain_cons_cons.mpr ⟨xa, old⟩
  have h := qm _ push
  simp at h


/-- Splice the outside chain between two segments of the longest path.
    Its maximality excludes an interval preceding every out-neighbour of t. -/
private theorem splice_bounds {V : Type} {R : V → V → Prop} (p q : List V) (t a : V)
    (hp : p.Nodup) (hq : q.Nodup) (hd : p.Disjoint q)
    (cp : p.IsChain R) (cq : (q ++ [t]).IsChain R)
    (ht : p.getLast? = some t) (ha : q.head? = some a)
    (maxP : ∀ z : List V, z.Nodup → z.IsChain R → z.length ≤ p.length)
    (i : Fin p.length) (hi : R t p[i]) (hne : i.val + 1 < p.length) :
    q.length ≤ i.val ∧ ∀ j : Fin p.length, R p[j] a → j.val < i.val →
      i.val ≤ j.val + q.length → False := by
  let mid := p.dropLast.drop i.val
  let z := (q ++ [t]) ++ mid
  have hlast := List.dropLast_append_getLast? (l := p) t (by simp [ht])
  have hnt : (p.dropLast ++ [t]).Nodup := by rwa [hlast]
  have hdt : p.dropLast.Disjoint [t] := hnt.disjoint
  have tmem : t ∈ p := hlast ▸ (by simp)
  have hms : mid ⊆ p.dropLast := List.drop_subset _ _
  have hmp : mid ⊆ p := fun _ h => List.dropLast_subset p (hms h)
  have hmq : q.Disjoint mid := fun _ hh h => hd (hmp h) hh
  have hmt : [t].Disjoint mid := fun _ hh h => hdt (hms h) hh
  have zn : z.Nodup :=
    (hq.append (by simp) (by simpa using hd tmem)).append
      (hnt.of_append_left.sublist (List.drop_sublist _ _))
      (List.disjoint_append_left.mpr ⟨hmq, hmt⟩)
  have hmhead : mid.head? = some p[i] := by
    simp [mid, List.dropLast_eq_take, List.getElem?_take_of_lt (by omega : i.val < p.length - 1)]
  have zc : z.IsChain R := by
    apply cq.append (cp.dropLast.drop i.val)
    change ∀ x ∈ (q ++ [t]).getLast?, ∀ y ∈ mid.head?, R x y
    rw [hmhead]
    simpa using hi
  have zlen : z.length = q.length + 1 + (p.length - 1 - i.val) := by simp [z, mid]; omega
  constructor
  · have := maxP z zn zc
    omega
  · intro j hj hji hclose
    let pre := p.take (j.val + 1)
    have prelast : pre.getLast? = some p[j] := by
      simp [pre, List.getLast?_take]
    have zhead : z.head? = some a := by simp [z, ha]
    have pres : pre ⊆ p := List.take_subset _ _
    have pre₀ : pre.Disjoint (p.drop i.val) := List.disjoint_take_drop hp hji
    have midsub : mid ⊆ p.drop i.val := by
      simp only [mid, List.dropLast_eq_take, List.drop_take]
      apply List.take_subset
    have prent : pre.Disjoint [t] := by
      have hpre : pre ⊆ p.dropLast := by
        rw [List.dropLast_eq_take]
        apply List.take_subset_take_left
        omega
      exact fun _ h => hdt (hpre h)
    have pren : (pre ++ z).Nodup :=
      (hp.sublist (List.take_sublist _ _)).append zn
        (List.disjoint_append_right.mpr
          ⟨List.disjoint_append_right.mpr ⟨fun _ h => hd (pres h), prent⟩,
           fun _ h h' => pre₀ h (midsub h')⟩)
    have prec : (pre ++ z).IsChain R := by
      apply (cp.take (j.val + 1)).append zc
      change ∀ x ∈ pre.getLast?, ∀ y ∈ z.head?, R x y
      rw [prelast, zhead]
      simpa using hj
    have plen : pre.length = j.val + 1 := by simp [pre]
    have h := maxP (pre ++ z) pren prec
    rw [List.length_append, plen, zlen] at h
    omega


/-- Count forbidden predecessors using shifted indices and one interval at the largest index. -/
private theorem count_indices (I J : Finset ℕ) {m l : ℕ} (hI : I.Nonempty)
    (hIm : ∀ i ∈ I, i < m) (hJm : ∀ j ∈ J, j < m)
    (hl : 0 < l) (hlI : ∀ i ∈ I, l ≤ i) (hend : m - 1 ∉ J)
    (hgap : ∀ j ∈ J, ∀ i ∈ I, j < i → i ≤ j + l → False) :
    J.card + l + I.card ≤ m := by
  classical
  let a := I.max' hI
  have ha : a ∈ I := I.max'_mem hI
  have hla := hlI a ha
  have ham := hIm a ha
  let S := I.image (fun i => i - l)
  let T := Finset.Ico (a - l + 1) a
  have hs (j : ℕ) : j ∈ S ↔ ∃ i ∈ I, i - l = j := Finset.mem_image
  have ht (j : ℕ) : j ∈ T ↔ a - l + 1 ≤ j ∧ j < a := Finset.mem_Ico
  have cs : S.card = I.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := hlI x hx
    have hy' := hlI y hy
    dsimp at hxy
    omega
  have ct : T.card = l - 1 := by
    simp only [T, Nat.card_Ico]
    omega
  have dst : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj h
    obtain ⟨i, hi, rfl⟩ := (hs j).mp hj
    have hm : i ≤ a := I.le_max' i hi
    have := (ht (i-l)).mp h
    omega
  have djs : Disjoint J (S ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i, hi, rfl⟩ := (hs j).mp h
      have := hlI i hi
      exact hgap _ hj i hi (by omega) (by omega)
    · obtain ⟨hlo, hhi⟩ := (ht j).mp h
      exact hgap j hj a ha hhi (by omega)
  have hsub : J ∪ (S ∪ T) ⊆ Finset.range (m-1) := by
    intro j hj
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp hj with hj | hj
    · have := hJm j hj
      have hne : j ≠ m-1 := fun h => hend (h ▸ hj)
      omega
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨i, hi, rfl⟩ := (hs j).mp hj
      have := hIm i hi
      have := hlI i hi
      omega
    · have := (ht j).mp hj
      omega
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint djs, Finset.card_union_of_disjoint dst, Finset.card_range,
    cs, ct] at h
  omega


/-- Count the in-neighbours of the first vertex of the outside chain. -/
private theorem degree_contradiction {V : Type} [Fintype V] {R : V → V → Prop}
    [DecidableRel R] {k : ℕ} (hk : 0 < k) (ori : ∀ x y, R x y → ¬ R y x)
    (outD : ∀ x, (Finset.univ.filter (R x)).card = k)
    (inD : ∀ x, (Finset.univ.filter (fun v => R v x)).card = k)
    (p q : List V) (t a : V) (hd : p.Disjoint q)
    (ht : p.getLast? = some t) (ha : q.head? = some a)
    (outP : ∀ v, R t v → v ∈ p) (inPQ : ∀ v, R v a → v ∈ p ∨ v ∈ q)
    (short : p.length ≤ 2 * k)
    (bounds : ∀ (i : Fin p.length), R t p[i] → i.val + 1 < p.length →
      q.length ≤ i.val ∧ ∀ j : Fin p.length, R p[j] a →
        j.val < i.val → i.val ≤ j.val + q.length → False) : False := by
  classical
  let U := Finset.univ.filter (R t)
  let W := Finset.univ.filter (fun v => R v a ∧ v ∈ p)
  let I := U.image (fun x => p.idxOf x)
  let J := W.image (fun x => p.idxOf x)
  have hU : ∀ x ∈ U, R t x := fun x hx => (Finset.mem_filter.mp hx).2
  have hW : ∀ x ∈ W, R x a ∧ x ∈ p := fun x hx => (Finset.mem_filter.mp hx).2
  have cardI : I.card = k := by
    calc
      I.card = U.card := Finset.card_image_of_injOn (fun x hx _ _ =>
        (List.idxOf_inj (outP x (hU x hx))).mp)
      _ = k := outD t
  have cardJ : J.card = W.card := Finset.card_image_of_injOn
    (fun x hx _ _ => (List.idxOf_inj (hW x hx).2).mp)
  have hiM : ∀ i ∈ I, i < p.length := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    exact List.idxOf_lt_length_of_mem (outP x (hU x hx))
  have hjM : ∀ j ∈ J, j < p.length := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    exact List.idxOf_lt_length_of_mem (hW x hx).2
  have arcI (i : ℕ) (hi : i ∈ I) : R t (p[i]'(hiM i hi)) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    simpa using hU x hx
  have arcJ (j : ℕ) (hj : j ∈ J) : R (p[j]'(hjM j hj)) a := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    simpa using (hW x hx).1
  have lastVal (j : ℕ) (h : j < p.length) (he : j = p.length - 1) : p[j] = t := by
    subst j
    rw [List.getLast?_eq_getElem?, getElem?_pos p _ h] at ht
    exact Option.some.inj ht
  have earlier (i : ℕ) (hi : i ∈ I) : i + 1 < p.length := by
    have lt := hiM i hi
    by_contra hn
    have h := arcI i hi
    rw [lastVal i lt (by omega)] at h
    exact ori _ _ h h
  have endJ : p.length - 1 ∉ J := by
    intro hj
    have h := arcJ _ hj
    rw [lastVal _ _ rfl] at h
    exact hd (outP a h) (List.mem_of_head? ha)
  have bnd (i : ℕ) (hi : i ∈ I) := bounds ⟨i, hiM i hi⟩ (arcI i hi) (earlier i hi)
  obtain ⟨qs, eq⟩ := List.head?_eq_some_iff.mp ha
  have low : k ≤ W.card + qs.length := by
    let B := Finset.univ.filter (fun v => R v a)
    have sub : B ⊆ W ∪ qs.toFinset := by
      intro x hx
      have arc : R x a := (Finset.mem_filter.mp hx).2
      rcases inPQ x arc with hp | hq
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, arc, hp⟩)
      · rw [eq, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact (ori _ _ arc arc).elim
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hq)
    calc
      k = B.card := (inD a).symm
      _ ≤ (W ∪ qs.toFinset).card := Finset.card_le_card sub
      _ ≤ W.card + qs.toFinset.card := Finset.card_union_le _ _
      _ ≤ W.card + qs.length := Nat.add_le_add_left (List.toFinset_card_le _) _
  have len : q.length = qs.length + 1 := by simp [eq]
  have ne : I.Nonempty := Finset.card_pos.mp (by omega)
  have c := count_indices I J ne hiM hjM (show 0 < q.length by omega)
    (fun i hi => (bnd i hi).1) endJ
    (fun j hj i hi => (bnd i hi).2 ⟨j, hjM j hj⟩ (arcJ j hj))
  omega

end Jackson

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree
theorem OMA.solution : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R3.H1 := by
  intro V _ _ G _ k hk ori _ outD inD
  by_contra noPath
  have short (z : List V) (nd : z.Nodup) (ch : z.IsChain G.Adj) : z.length ≤ 2 * k := by
    by_contra! longer
    apply noPath
    let f (i : Fin (2 * k + 1)) := z[i.val]'(by have := i.isLt; omega)
    refine ⟨f, ?_, ?_⟩
    · intro i j eq
      exact Fin.ext ((List.Nodup.getElem_inj_iff nd).mp eq)
    · intro i
      exact (List.isChain_iff_getElem.mp ch) i.val (by have := i.isLt; omega)
  obtain ⟨p, q, t, a, hp, hq, hd, cp, cq, ht, ha, maxP, outP, inPQ⟩ :=
    Jackson.setup_paths G.Adj k ori outD inD short
  exact Jackson.degree_contradiction (by omega : 0 < k) ori outD inD
    p q t a hd ht ha outP inPQ (short p hp cp)
    (Jackson.splice_bounds p q t a hp hq hd cp cq ht ha maxP)
