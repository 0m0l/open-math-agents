import OMAReductions.R_mo_261273_R1

namespace MO261273Double
open SimpleGraph

variable {V : Type} (G : SimpleGraph V) (u v : V)

private def double : SimpleGraph (Bool × V) where
  Adj x y := (x.1 = y.1 ∧ G.Adj x.2 y.2) ∨
    (x.1 ≠ y.1 ∧ x.2 = y.2 ∧ (x.2 = u ∨ x.2 = v))
  symm.symm := by
    rintro x y (⟨h, ha⟩ | ⟨h, he, hu⟩)
    · exact Or.inl ⟨h.symm, ha.symm⟩
    · exact Or.inr ⟨Ne.symm h, he.symm, he ▸ hu⟩
  loopless.irrefl := by
    intro x h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact G.loopless.irrefl x.2 h
    · exact h rfl

private abbrev side (b : Bool) : G →g double G u v where
  toFun x := (b,x)
  map_rel' h := Or.inl ⟨rfl,h⟩

private theorem gate (b : Bool) (x : V) (h : x = u ∨ x = v) :
    (double G u v).Adj (b,x) (!b,x) := Or.inr ⟨show b ≠ (!b) from by cases b <;> decide, rfl, h⟩

private inductive WalkSplit (b : Bool) (a : V) :
    {z : Bool × V} → (double G u v).Walk (b,a) z → Prop
  | stay {c : V} (p : G.Walk a c) : WalkSplit b a (p.map (side G u v b))
  | cross {c : V} {z : Bool × V} (hc : c = u ∨ c = v)
      (p : G.Walk a c) (q : (double G u v).Walk (!b,c) z) :
      WalkSplit b a ((p.map (side G u v b)).append (.cons (gate G u v b c hc) q))

private theorem splitWalk {x y : Bool × V} (w : (double G u v).Walk x y) :
    WalkSplit G u v x.1 x.2 w := by
  induction w with
  | @nil x =>
    rcases x with ⟨b,a⟩
    exact .stay .nil
  | @cons x z y hadj q ih =>
    rcases x with ⟨b,a⟩
    rcases z with ⟨c,d⟩
    change (b = c ∧ G.Adj a d) ∨ (b ≠ c ∧ a = d ∧ (a = u ∨ a = v)) at hadj
    rcases hadj with ⟨e, h⟩ | ⟨e, e', h⟩
    · subst c
      cases ih with
      | stay p => exact .stay (.cons h p)
      | cross hk p r => exact .cross hk (.cons h p) r
    · subst d
      have hc : c = !b := by cases b <;> cases c <;> simp_all
      subst c
      exact .cross h .nil q

private noncomputable def neighbors (b : Bool) (a : V) :
    (double G u v).neighborSet (b,a) ≃ G.neighborSet a ⊕ {_i : Unit // a = u ∨ a = v} := by
  classical
  refine Equiv.ofBijective (fun z => ?_) ⟨?_, ?_⟩
  · if h : z.val.1 = b then
      apply Sum.inl
      refine ⟨z.val.2, ?_⟩
      rcases z.property with ⟨_, ha⟩ | ⟨hn, _⟩
      · exact ha
      · exact (hn h.symm).elim
    else
      apply Sum.inr
      refine ⟨(), ?_⟩
      rcases z.property with ⟨he, _⟩ | ⟨_, _, hu⟩
      · exact (h he.symm).elim
      · exact hu
  · intro s t e
    apply Subtype.ext
    dsimp at e
    split at e <;> split at e
    next hs ht =>
      exact Prod.ext (hs.trans ht.symm) (congrArg Subtype.val (Sum.inl.inj e))
    next => contradiction
    next => contradiction
    next hs ht =>
      have sb : s.val.1 = !b := by cases b <;> cases hs' : s.val.1 <;> simp_all
      have tb : t.val.1 = !b := by cases b <;> cases ht' : t.val.1 <;> simp_all
      have sa : a = s.val.2 := by
        rcases s.property with ⟨hh, _⟩ | ⟨_, hh, _⟩
        · exact (hs hh.symm).elim
        · exact hh
      have ta : a = t.val.2 := by
        rcases t.property with ⟨hh, _⟩ | ⟨_, hh, _⟩
        · exact (ht hh.symm).elim
        · exact hh
      exact Prod.ext (sb.trans tb.symm) (sa.symm.trans ta)
  · intro s
    cases s with
    | inl z =>
      refine ⟨⟨(b,z.val), Or.inl ⟨rfl,z.property⟩⟩, ?_⟩
      simp
    | inr z =>
      refine ⟨⟨(!b,a), gate G u v b a z.property⟩, ?_⟩
      have hn : (!b) ≠ b := by cases b <;> decide
      dsimp only
      split
      next h => exact (hn h).elim
      next => exact congrArg Sum.inr (Subtype.ext (Subsingleton.elim () z.val))

private theorem double_connected (hG : G.Connected) : (double G u v).Connected := by
  have reach : ∀ y, (double G u v).Reachable (false,u) y := by
    rintro ⟨b,x⟩
    obtain ⟨p⟩ := hG u x
    cases b
    · exact ⟨p.map (side G u v false)⟩
    · exact ⟨.cons (gate G u v false u (Or.inl rfl)) (p.map (side G u v true))⟩
  let : Nonempty (Bool × V) := ⟨(false,u)⟩
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

private theorem double_card (b : Bool) (x : V) [Finite V] [DecidableEq V] :
    Nat.card ((double G u v).neighborSet (b,x)) = Nat.card (G.neighborSet x) +
      (if x = u ∨ x = v then 1 else 0) := by
  classical
  rw [Nat.card_congr (neighbors G u v b x), Nat.card_sum]
  congr 1
  by_cases hx : x = u ∨ x = v
  · have e : {i : Unit // x = u ∨ x = v} ≃ Unit :=
      ⟨Subtype.val, fun i => ⟨i,hx⟩, fun _ => rfl, fun _ => rfl⟩
    rw [if_pos hx, Nat.card_congr e, Nat.card_unique]
  · have : IsEmpty {i : Unit // x = u ∨ x = v} := ⟨fun i => hx i.property⟩
    simp [hx]

variable {G u v}

private def crossing (b : Bool) (x : V) : Sym2 (Bool × V) := s((b,x),(!b,x))

private theorem crossing_flip (b : Bool) (x : V) : crossing (!b) x = crossing b x := by
  cases b <;> exact Sym2.eq_swap

private theorem crossing_inj (b : Bool) : Function.Injective (crossing (V := V) b) := by
  intro a c h
  have hm : (b,a) ∈ crossing b c := h ▸ Sym2.mem_mk_left _ _
  rcases Sym2.mem_iff.mp hm with hm | hm <;> exact congrArg Prod.snd hm

private theorem crossing_ne (c d : V) (w : List (Sym2 (Bool × V)))
    (l : List (Sym2 (Bool × V))) (b : Bool)
    (hn : (crossing b c :: (w ++ crossing (!b) d :: l)).Nodup) : c ≠ d := by
  intro h
  subst d
  exact (List.nodup_cons.mp hn).1 (List.mem_append_right _ (by simp [crossing_flip]))

private def close (b : Bool) {a c : V} (ha : a = u ∨ a = v) (hc : c = u ∨ c = v)
    (p : G.Walk a c) (r : G.Walk c a) : (double G u v).Walk (b,a) (b,a) :=
  (p.map (side G u v b)).append (.cons (gate G u v b c hc)
    ((r.map (side G u v (!b))).append (.cons (gate G u v b a ha).symm .nil)))

private theorem side_count [DecidableEq V] (b d : Bool) (x : V) (l : List V) :
    (l.map (fun y => (b,y))).count (d,x) = if d = b then l.count x else 0 := by
  by_cases he : d = b
  · subst d
    rw [if_pos rfl, List.count_map_of_injective _ _ (fun _ _ h => congrArg Prod.snd h)]
  · rw [if_neg he, List.count_eq_zero_of_not_mem]
    intro hm
    obtain ⟨y, _, h⟩ := List.mem_map.mp hm
    exact he (congrArg Prod.fst h).symm

private theorem close_support (b : Bool) {a c : V} (ha : a = u ∨ a = v) (hc : c = u ∨ c = v)
    (p : G.Walk a c) (r : G.Walk c a) :
    (close b ha hc p r).support.tail = p.support.tail.map (fun y => (b,y)) ++
      r.support.map (fun y => (!b,y)) ++ [(b,a)] := by
  have tailMap (l : List V) : (l.map (fun y => (b,y))).tail = l.tail.map (fun y => (b,y)) := by
    cases l <;> rfl
  unfold close
  rw [Walk.tail_support_append (p.map (side G u v b))]
  simp only [Walk.support_cons, List.tail_cons]
  rw [Walk.support_append (r.map (side G u v (!b))), Walk.support_map, Walk.support_map]
  change (p.support.map (fun y => (b,y))).tail ++ _ = _
  rw [tailMap, List.append_assoc]
  rfl

private theorem close_counts [DecidableEq V] (b d : Bool) {a c : V}
    (ha : a = u ∨ a = v) (hc : c = u ∨ c = v) (p : G.Walk a c) (r : G.Walk c a) (x : V) :
    (close b ha hc p r).support.tail.count (d,x) =
      if d = b then p.support.count x else r.support.count x := by
  rw [close_support, List.count_append, List.count_append, side_count, side_count]
  obtain ⟨l, hl⟩ : ∃ l, p.support = a :: l := ⟨p.support.tail, p.cons_tail_support.symm⟩
  cases b <;> cases d <;> simp [hl, List.count_cons]

private theorem close_counts_iff [DecidableEq V] (b : Bool) {a c : V}
    (ha : a = u ∨ a = v) (hc : c = u ∨ c = v) (p : G.Walk a c) (r : G.Walk c a) :
    (∀ x, (close b ha hc p r).support.tail.count x = 1) ↔ p.IsHamiltonian ∧ r.IsHamiltonian := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have h' := h (b,x)
      rw [close_counts, if_pos rfl] at h'
      exact h'
    · have ne : (!b) ≠ b := by cases b <;> decide
      have h' := h (!b,x)
      rw [close_counts, if_neg ne] at h'
      exact h'
  · rintro ⟨hp,hr⟩ ⟨d,x⟩
    rw [close_counts, hp x, hr x, ite_self]

private theorem edge_on_side (b : Bool) {a c : V} (p : G.Walk a c)
    {e : Sym2 (Bool × V)} (he : e ∈ (p.map (side G u v b)).edges) {z : Bool × V}
    (hz : z ∈ e) : z.1 = b := by
  rw [Walk.edges_map] at he
  obtain ⟨e', _, rfl⟩ := List.mem_map.mp he
  obtain ⟨z', _, rfl⟩ := Sym2.mem_map.mp hz
  rfl

private theorem crossing_not_side (b d : Bool) (x : V) {a c : V} (p : G.Walk a c) :
    crossing d x ∉ (p.map (side G u v b)).edges := by
  intro h
  have h₁ : d = b := edge_on_side b p h (Sym2.mem_mk_left _ _)
  have h₂ : (!d) = b := edge_on_side b p h (Sym2.mem_mk_right _ _)
  cases d <;> cases b <;> simp_all

private theorem side_edges_disjoint (b : Bool) {a c x y : V} (p : G.Walk a c) (r : G.Walk x y) :
    List.Disjoint (p.map (side G u v b)).edges (r.map (side G u v (!b))).edges := by
  intro e he hr
  have h₁ := edge_on_side b p he (Sym2.out_fst_mem e)
  have h₂ := edge_on_side (!b) r hr (Sym2.out_fst_mem e)
  cases b <;> simp_all

private theorem close_isTrail (b : Bool) {a c : V} (hne : a ≠ c)
    (ha : a = u ∨ a = v) (hc : c = u ∨ c = v) (p : G.Walk a c) (r : G.Walk c a)
    (hp : p.IsPath) (hr : r.IsPath) : (close b ha hc p r).IsTrail := by
  have hinj (d : Bool) : Function.Injective (side G u v d) := fun _ _ h => congrArg Prod.snd h
  have hp' := (hp.map (hinj b)).1.edges_nodup
  have hr' := (hr.map (hinj (!b))).1.edges_nodup
  have hcross : crossing b c ≠ crossing (!b) a := by
    rw [crossing_flip]
    exact fun h => hne ((crossing_inj b h).symm)
  rw [Walk.isTrail_def, close, Walk.edges_append]
  simp only [Walk.edges_cons, Walk.edges_append, Walk.edges_nil]
  have he : s((!b,a),(b,a)) = crossing (!b) a := by cases b <;> rfl
  change ((p.map (side G u v b)).edges ++ crossing b c ::
    ((r.map (side G u v (!b))).edges ++ [s((!b,a),(b,a))])).Nodup
  rw [he]
  refine hp'.append (List.nodup_cons.mpr ⟨?_, hr'.append (by simp) ?_⟩) ?_
  · intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact crossing_not_side _ _ _ _ hm
    · exact hcross (List.mem_singleton.mp hm)
  · intro e he h
    have heq : e = crossing (!b) a := by simpa using h
    subst e
    exact crossing_not_side _ _ _ _ he
  · intro e he h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · exact crossing_not_side _ _ _ _ he
    · exact side_edges_disjoint b p r he h
    · exact crossing_not_side _ _ _ _ he

private theorem close_hamiltonian [DecidableEq V] (b : Bool) {a c : V} (hne : a ≠ c)
    (ha : a = u ∨ a = v) (hc : c = u ∨ c = v) (p : G.Walk a c) (r : G.Walk c a)
    (hp : p.IsHamiltonian) (hr : r.IsHamiltonian) : (close b ha hc p r).IsHamiltonianCycle := by
  have hcount := (close_counts_iff b ha hc p r).2 ⟨hp,hr⟩
  have hne' : close b ha hc p r ≠ .nil := by
    intro h
    simpa [h] using hcount (b,a)
  have hcycle : (close b ha hc p r).IsCycle :=
    ⟨⟨close_isTrail b hne ha hc p r hp.isPath hr.isPath, hne'⟩,
      List.nodup_iff_count_le_one.mpr (fun x => (hcount x).le)⟩
  refine ⟨hcycle, hcycle.isPath_tail.isHamiltonian_of_mem ?_⟩
  intro x
  rw [Walk.support_tail_of_not_nil _ hcycle.not_nil]
  exact List.count_pos_iff.mp (by rw [hcount]; decide)

private theorem keepGate {E : Type} (a : E) (l r : List E) {L : List E}
    (h : L.Sublist r) : (a :: L).Sublist (l ++ a :: r) :=
  (h.cons_cons a).trans (List.sublist_append_right l _)

private theorem two_crossings [DecidableEq V] (w : (double G u v).Walk (false,u) (false,u))
    (hw : w.IsHamiltonianCycle) :
    ∃ (c d : V) (hc : c = u ∨ c = v) (hd : d = u ∨ d = v)
      (p : G.Walk u c) (r : G.Walk c d) (s : G.Walk d u), c ≠ d ∧
      w = (p.map (side G u v false)).append (.cons (gate G u v false c hc)
        ((r.map (side G u v true)).append (.cons (gate G u v true d hd)
          (s.map (side G u v false))))) := by
  cases splitWalk G u v w with
  | stay p =>
    have hm := hw.mem_support (true,u)
    rw [Walk.support_map] at hm
    obtain ⟨x, _, h⟩ := List.mem_map.mp hm
    have hb : false = true := congrArg Prod.fst h
    contradiction
  | @cross c _ hc p q =>
    cases splitWalk G u v q with
    | @cross d _ hd r t =>
      cases splitWalk G u v t with
      | stay s =>
        refine ⟨c,d,hc,hd,p,r,s,?_,rfl⟩
        have hn := hw.isCycle.1.1.edges_nodup
        simp only [Walk.edges_append, Walk.edges_cons] at hn
        exact crossing_ne c d _ _ false hn.of_append_right
      | @cross e _ he s k =>
        exfalso
        have hn := hw.isCycle.1.1.edges_nodup
        simp only [Walk.edges_append, Walk.edges_cons] at hn
        have hh := keepGate (crossing false c) (p.map (side G u v false)).edges _
          (keepGate (crossing true d) (r.map (side G u v true)).edges _
            (keepGate (crossing false e) (s.map (side G u v false)).edges k.edges
              (List.nil_sublist k.edges)))
        have hnd := hn.sublist hh
        have hf : crossing true d = crossing false d := Sym2.eq_swap
        rw [hf] at hnd
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, (crossing_inj false).eq_iff, List.nodup_nil, and_true] at hnd
        rcases hc with h | h <;> rcases hd with h' | h' <;> rcases he with h'' | h'' <;> aesop

private theorem hamiltonian_reverse [DecidableEq V] {a c : V} {p : G.Walk a c}
    (hp : p.IsHamiltonian) : p.reverse.IsHamiltonian := by
  refine ((p.isPath_reverse_iff).mpr hp.isPath).isHamiltonian_of_mem (fun x => ?_)
  simpa only [Walk.support_reverse, List.mem_reverse] using hp.mem_support x

private def otherOrientation (p : G.Walk u v) : (double G u v).Walk (false,u) (false,u) :=
  .cons (gate G u v false u (Or.inl rfl)) ((p.map (side G u v true)).append
    (.cons (gate G u v true v (Or.inr rfl)) (p.reverse.map (side G u v false))))

private theorem reverse_canonical (p : G.Walk u v) :
    (close false (Or.inl rfl) (Or.inr rfl) p p.reverse).reverse = otherOrientation p := by
  simp only [close, otherOrientation, Walk.reverse_append, Walk.reverse_cons, Walk.reverse_nil,
    Walk.nil_append, Walk.reverse_map, Walk.reverse_reverse, ← Walk.append_assoc,
    Walk.cons_nil_append]
  rfl

private theorem canonical_unique [DecidableEq V] (_huv : u ≠ v)
    (p : G.Walk u v) (hu : ∀ q : G.Walk u v, q.IsHamiltonian → q = p)
    (w : (double G u v).Walk (false,u) (false,u)) (hw : w.IsHamiltonianCycle) :
    w = close false (Or.inl rfl) (Or.inr rfl) p p.reverse ∨
    w = (close false (Or.inl rfl) (Or.inr rfl) p p.reverse).reverse := by
  obtain ⟨c,d,hc,hd,q,r,s,hcd,h⟩ := two_crossings w hw
  subst w
  have hwc := hw.isCycle
  have support_counts {z : (double G u v).Walk (false,u) (false,u)}
      (hz : z.IsHamiltonianCycle) : ∀ x, List.count x z.support.tail = 1 := by
    intro x
    rw [← Walk.support_tail_of_not_nil _ hz.isCycle.not_nil]
    exact List.count_eq_one_of_mem hz.isHamiltonian_tail.isPath.support_nodup
      (hz.isHamiltonian_tail.mem_support x)
  rcases hc with h | h <;> rcases hd with h' | h'
  · exact (hcd (h.trans h'.symm)).elim
  · subst c; subst d
    have hq := hwc.isPath_of_append_left (by simp)
    have heq : q = .nil := ((Walk.nil_map_iff (side G u v false)).mp (Walk.isPath_iff_nil.mp hq)).eq_nil
    subst q
    have hcount := support_counts hw
    simp only [Walk.map_nil, Walk.nil_append, Walk.support_cons, List.tail_cons,
      Walk.support_append, Walk.support_map] at hcount
    change ∀ x, List.count x (r.support.map (fun y => (true,y)) ++
      s.support.map (fun y => (false,y))) = 1 at hcount
    have hr : r.IsHamiltonian := by
      intro x
      simpa [List.count_append, side_count] using hcount (true,x)
    have hs : s.IsHamiltonian := by
      intro x
      simpa [List.count_append, side_count] using hcount (false,x)
    have hr' := hu r hr
    have hs' := hu s.reverse (hamiltonian_reverse hs)
    have hs'' : s = p.reverse := by simpa using congrArg Walk.reverse hs'
    right
    subst r; subst s
    rw [reverse_canonical]
    rfl
  · subst c; subst d
    let t := (q.map (side G u v false)).append (.cons (gate G u v false v (Or.inr rfl))
      ((r.map (side G u v true)).append (.cons (gate G u v true u (Or.inl rfl)) .nil)))
    have hh : (t.append (s.map (side G u v false))).IsCycle := by
      simpa only [t, ← Walk.append_assoc, Walk.cons_append, Walk.nil_append] using hwc
    have ht : ¬ t.Nil := by simp [t, Walk.nil_append_iff]
    have hs := hh.isPath_of_append_right ht
    have heq : s = .nil := ((Walk.nil_map_iff (side G u v false)).mp (Walk.isPath_iff_nil.mp hs)).eq_nil
    subst s
    have hqr := (close_counts_iff false (Or.inl rfl) (Or.inr rfl) q r).mp (support_counts hw)
    have hq' := hu q hqr.1
    have hr' := hu r.reverse (hamiltonian_reverse hqr.2)
    have hr'' : r = p.reverse := by simpa using congrArg Walk.reverse hr'
    left
    subst q; subst r
    rfl
  · exact (hcd (h.trans h'.symm)).elim

private theorem transport_cycle {A B : Type} [DecidableEq A] [DecidableEq B]
    {K : SimpleGraph A} {L : SimpleGraph B} (e : K ≃g L) (a : A)
    (p : K.Walk a a) (hp : p.IsHamiltonianCycle)
    (hu : ∀ q : K.Walk a a, q.IsHamiltonianCycle → q = p ∨ q = p.reverse) :
    ∃ r : L.Walk (e a) (e a), r.IsHamiltonianCycle ∧
      ∀ q : L.Walk (e a) (e a), q.IsHamiltonianCycle → q = r ∨ q = r.reverse := by
  refine ⟨p.map e.toHom, hp.map e.toEquiv.bijective, fun q hq => ?_⟩
  have he : e.symm (e a) = a := e.symm_apply_apply a
  let w := (q.map e.symm.toHom).copy he he
  have hw : w.IsHamiltonianCycle := by
    have hh := hq.map (f := e.symm.toHom) e.symm.toEquiv.bijective
    have transport {x y : A} (h : x = y) (r : K.Walk x x) (hr : r.IsHamiltonianCycle) :
        (r.copy h h).IsHamiltonianCycle := by subst y; exact hr
    exact transport he _ hh
  have hback : w.map e.toHom = q := by
    apply Walk.ext_support
    simp only [w, Walk.support_map, Walk.support_copy, List.map_map]
    change q.support.map (fun x => e (e.symm x)) = q.support
    simp [e.apply_symm_apply]
  rcases hu w hw with h | h
  · left
    rw [← hback, h]
  · right
    rw [← hback, h, Walk.reverse_map]

end MO261273Double

/-- The two copies have exactly two connecting edges. A Hamiltonian cycle must use both, so its
orientation is determined by the unique Hamiltonian path in each copy. -/
theorem OMA.solution : OMA.R_mo_261273_R1.H1 := by
  intro n G u v hG huv hdu hdv hd huniq
  obtain ⟨p,hp,hu⟩ := huniq
  let K := MO261273Double.double G u v
  let m := Fintype.card (Bool × Fin n)
  let e := K.overFinIso (n := m) rfl
  refine ⟨m, _, e (false,u), e.connected_iff.mp (MO261273Double.double_connected G u v hG), ?_, ?_⟩
  · intro w
    obtain ⟨b,x⟩ := e.toEquiv.surjective w
    change e b = w at x
    subst w
    rw [← Nat.card_congr (e.mapNeighborSet b)]
    obtain ⟨t,z⟩ := b
    change Nat.card ((MO261273Double.double G u v).neighborSet (t,z)) = 4
    rw [MO261273Double.double_card G u v]
    by_cases h₁ : z = u
    · subst z; simp [hdu]
    by_cases h₂ : z = v
    · subst z; simp [hdv]
    simp [h₁, h₂, hd z h₁ h₂]
  · let r := MO261273Double.close false (Or.inl rfl) (Or.inr rfl) p p.reverse
    have hr : r.IsHamiltonianCycle := MO261273Double.close_hamiltonian false huv _ _ p p.reverse hp
      (MO261273Double.hamiltonian_reverse hp)
    exact MO261273Double.transport_cycle e (false,u) r hr (MO261273Double.canonical_unique huv p hu)
