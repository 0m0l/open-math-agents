import OMAReductions.R_Erdos556_erdos_556_R1_H2_R1
import Mathlib

/-!
A graph on 29 vertices with no 8-cycle has at most 135 edges. Successive
shortest cycles of length at least eight constrain the chords and the edges
between their vertex sets. The remaining graph is bounded using the
Erdős–Gallai terminal-cycle lemmas from `opg-forcing-a-2-regular-minor.R1.H1`.
A colour class of the complete graph contains at least 136 edges.
-/

namespace Erdos556C8

open SimpleGraph Finset
open scoped SimpleGraph

universe u

/-- Hamilton paths on exactly the vertices listed by `c`, with specified ends. -/
def HamiltonEnds {V : Type*} (G : SimpleGraph V) (c : List V) (a b : V) : Prop :=
  ∃ p : List V, p.Perm c ∧ p.IsChain G.Adj ∧
    p.head? = some a ∧ p.getLast? = some b

def LongestChain {V : Type*} (G : SimpleGraph V) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧
    ∀ q : List V, q.Nodup → q.IsChain G.Adj → q.length ≤ p.length

structure TerminalCycle {V : Type*} (G : SimpleGraph V) (stem cycle : List V) : Prop where
  nodup : (stem ++ cycle).Nodup
  chain : (stem ++ cycle).IsChain G.Adj
  three_le : 3 ≤ cycle.length
  close : ∀ a ∈ cycle.getLast?, ∀ b ∈ cycle.head?, G.Adj a b

/-- An auxiliary count for the two arcs obtained by cutting a Hamilton cycle.
Consecutive positions cannot simultaneously satisfy `q` then `p`.
Only the first position can contribute an unmatched `p`. -/
lemma countP_add_countP_le {V : Type*} (p q : V → Bool) :
    ∀ l : List V, l.IsChain (fun x y => ¬ (q x = true ∧ p y = true)) →
      l.countP p + l.countP q ≤ l.length +
        (if l.head?.any p then 1 else 0) := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    cases l with
    | nil =>
      cases hp : p a <;> cases hq : q a <;> simp [hp, hq]
    | cons b l =>
      have hab : ¬ (q a = true ∧ p b = true) := h.rel
      have ht := ih h.tail
      have ht' : (b :: l).countP p + (b :: l).countP q ≤
          (b :: l).length + (if p b then 1 else 0) := ht
      have hflags : (if p b then 1 else 0) + (if q a then 1 else 0) ≤ (1 : ℕ) := by
        cases hqa : q a <;> cases hpb : p b <;> simp_all
      rw [List.countP_cons (p := p) (a := a) (l := b :: l),
        List.countP_cons (p := q) (a := a) (l := b :: l)]
      change (b :: l).countP p + (if p a then 1 else 0) +
        ((b :: l).countP q + (if q a then 1 else 0)) ≤
        (b :: l).length + 1 + (if p a then 1 else 0)
      omega

variable {V : Type*} {G : SimpleGraph V}

lemma chain_reverse {p : List V} (h : p.IsChain G.Adj) : p.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp (fun _ _ h => h.symm))

lemma chain_append {p q : List V} {a b : V}
    (hp : p.IsChain G.Adj) (hq : q.IsChain G.Adj)
    (ha : p.getLast? = some a) (hb : q.head? = some b) (hab : G.Adj a b) :
    (p ++ q).IsChain G.Adj := by
  apply hp.append hq
  intro x hx y hy
  rw [ha] at hx
  rw [hb] at hy
  have hx' : x = a := by simpa using hx.symm
  have hy' : y = b := by simpa using hy.symm
  simpa [hx', hy'] using hab

/-- The first of the two path reconnections used in the successor degree-sum argument. -/
lemma reconnect_first {L R Q : List V} {a b x y u v : V}
    (hL : L.IsChain G.Adj) (hR : R.IsChain G.Adj) (hQ : Q.IsChain G.Adj)
    (hLx : L.head? = some x) (hLu : L.getLast? = some u)
    (hRv : R.head? = some v) (hRb : R.getLast? = some b)
    (hQy : Q.head? = some y) (hQa : Q.getLast? = some a)
    (hyu : G.Adj y u) (hxv : G.Adj x v) :
    HamiltonEnds G ((L ++ R) ++ Q) a b := by
  have hQn : Q.reverse ≠ [] := by
    intro h
    have : Q = [] := List.reverse_eq_nil_iff.mp h
    simp [this] at hQa
  have hRn : R ≠ [] := by intro h; simp [h] at hRv
  have hLn : L.reverse ≠ [] := by
    intro h
    have : L = [] := List.reverse_eq_nil_iff.mp h
    simp [this] at hLx
  refine ⟨(Q.reverse ++ L.reverse) ++ R, ?_, ?_, ?_, ?_⟩
  · have h₁ : ((Q.reverse ++ L.reverse) ++ R).Perm ((Q ++ L) ++ R) :=
      ((List.reverse_perm Q).append (List.reverse_perm L)).append_right R
    have h₂ : ((Q ++ L) ++ R).Perm ((L ++ R) ++ Q) := by
      rw [List.append_assoc]
      exact List.perm_append_comm
    exact h₁.trans h₂
  · apply chain_append (chain_append (chain_reverse hQ) (chain_reverse hL)
      (by simpa using hQy) (by simpa using hLu) hyu) hR
      (by simpa [List.getLast?_append_of_ne_nil _ hLn] using hLx) hRv hxv
  · simp only [List.head?_append_of_ne_nil _ (List.append_ne_nil_of_left_ne_nil hQn _),
      List.head?_append_of_ne_nil _ hQn, List.head?_reverse, hQa]
  · simpa only [List.getLast?_append_of_ne_nil _ hRn] using hRb

/-- The other reconnection, cutting the second arc of a Hamilton cycle. -/
lemma reconnect_second {P L R : List V} {a b x y u v : V}
    (hP : P.IsChain G.Adj) (hL : L.IsChain G.Adj) (hR : R.IsChain G.Adj)
    (hPx : P.head? = some x) (hPb : P.getLast? = some b)
    (hLy : L.head? = some y) (hLu : L.getLast? = some u)
    (hRv : R.head? = some v) (hRa : R.getLast? = some a)
    (hxu : G.Adj x u) (hyv : G.Adj y v) :
    HamiltonEnds G (P ++ (L ++ R)) a b := by
  have hPn : P ≠ [] := by intro h; simp [h] at hPx
  have hLn : L ≠ [] := by intro h; simp [h] at hLy
  have hRn : R.reverse ≠ [] := by
    intro h
    have : R = [] := List.reverse_eq_nil_iff.mp h
    simp [this] at hRa
  refine ⟨(R.reverse ++ L) ++ P, ?_, ?_, ?_, ?_⟩
  · have h₁ : ((R.reverse ++ L) ++ P).Perm ((R ++ L) ++ P) :=
      ((List.reverse_perm R).append_right L).append_right P
    have h₂ : ((R ++ L) ++ P).Perm (P ++ (L ++ R)) :=
      List.perm_append_comm.trans (List.Perm.append_left P List.perm_append_comm)
    exact h₁.trans h₂
  · apply chain_append (chain_append (chain_reverse hR) hL
      (by simpa using hRv) hLy hyv.symm) hP
      (by simpa only [List.getLast?_append_of_ne_nil _ hLn] using hLu) hPx hxu.symm
  · simp only [List.head?_append_of_ne_nil _ (List.append_ne_nil_of_left_ne_nil hRn _),
      List.head?_append_of_ne_nil _ hRn, List.head?_reverse, hRa]
  · simpa only [List.getLast?_append_of_ne_nil _ hPn] using hPb

/-- If the ends of two arcs cannot be joined by a Hamilton path, the two
opposite starting vertices have at most one neighbor per position on average. -/
lemma arc_neighbor_count_le [DecidableRel G.Adj] {P Q : List V} {a b x y : V}
    (hP : P.IsChain G.Adj) (hQ : Q.IsChain G.Adj)
    (hPx : P.head? = some x) (hPb : P.getLast? = some b)
    (hQy : Q.head? = some y) (hQa : Q.getLast? = some a)
    (hno : ¬ HamiltonEnds G (P ++ Q) a b) :
    (P ++ Q).countP (fun z => decide (G.Adj x z)) +
      (P ++ Q).countP (fun z => decide (G.Adj y z)) ≤ (P ++ Q).length := by
  have hpairs : P.IsChain (fun u v =>
      ¬ (decide (G.Adj y u) = true ∧ decide (G.Adj x v) = true)) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro u v L R he hh
    have hsplit : P = (L ++ [u]) ++ (v :: R) := by simpa using he
    have hL := (List.isChain_append.mp (hsplit ▸ hP)).1
    have hR := (List.isChain_append.mp (hsplit ▸ hP)).2.1
    have hLx : (L ++ [u]).head? = some x := by
      rw [hsplit, List.head?_append_of_ne_nil _ (by simp)] at hPx
      exact hPx
    have hRb : (v :: R).getLast? = some b := by
      rw [hsplit, List.getLast?_append_of_ne_nil _ (by simp)] at hPb
      exact hPb
    apply hno
    rw [hsplit]
    exact reconnect_first hL hR hQ hLx (by simp) (by rfl) hRb hQy hQa
      (of_decide_eq_true hh.1) (of_decide_eq_true hh.2)
  have hqpairs : Q.IsChain (fun u v =>
      ¬ (decide (G.Adj x u) = true ∧ decide (G.Adj y v) = true)) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro u v L R he hh
    have hsplit : Q = (L ++ [u]) ++ (v :: R) := by simpa using he
    have hL := (List.isChain_append.mp (hsplit ▸ hQ)).1
    have hR := (List.isChain_append.mp (hsplit ▸ hQ)).2.1
    have hLy : (L ++ [u]).head? = some y := by
      rw [hsplit, List.head?_append_of_ne_nil _ (by simp)] at hQy
      exact hQy
    have hRa : (v :: R).getLast? = some a := by
      rw [hsplit, List.getLast?_append_of_ne_nil _ (by simp)] at hQa
      exact hQa
    apply hno
    rw [hsplit]
    exact reconnect_second hP hL hR hPx hPb hLy (by simp) (by rfl) hRa
      (of_decide_eq_true hh.1) (of_decide_eq_true hh.2)
  have hfirst := countP_add_countP_le
    (fun z => decide (G.Adj x z)) (fun z => decide (G.Adj y z)) P hpairs
  have hsecond := countP_add_countP_le
    (fun z => decide (G.Adj y z)) (fun z => decide (G.Adj x z)) Q hqpairs
  simp [hPx, hQy] at hfirst hsecond
  simp only [List.countP_append, List.length_append]
  omega

lemma countP_neighbors_eq_degree [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {c : List V} (hc : c.Nodup) (x : V)
    (hs : ∀ z, G.Adj x z → z ∈ c) :
    c.countP (fun z => decide (G.Adj x z)) = G.degree x := by
  have hset : G.neighborFinset x = c.toFinset.filter (G.Adj x) := by
    ext z
    simp only [mem_neighborFinset, Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun hz => ⟨hs z hz, hz⟩, fun hz => hz.2⟩
  rw [← card_neighborFinset_eq_degree, hset, hc.card_eq_countP]

/-- The successor-degree lemma of the Erdős–Gallai cycle argument.
The lists are the two arcs, starting immediately after the specified ends. -/
lemma hamiltonEnds_of_degree_sum [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {P Q : List V} {a b x y : V}
    (hnd : (P ++ Q).Nodup) (hP : P.IsChain G.Adj) (hQ : Q.IsChain G.Adj)
    (hPx : P.head? = some x) (hPb : P.getLast? = some b)
    (hQy : Q.head? = some y) (hQa : Q.getLast? = some a)
    (hx : ∀ z, G.Adj x z → z ∈ P ++ Q)
    (hy : ∀ z, G.Adj y z → z ∈ P ++ Q)
    (hdeg : (P ++ Q).length < G.degree x + G.degree y) :
    HamiltonEnds G (P ++ Q) a b := by
  by_contra hno
  have h := arc_neighbor_count_le hP hQ hPx hPb hQy hQa hno
  rw [countP_neighbors_eq_degree hnd x hx, countP_neighbors_eq_degree hnd y hy] at h
  omega

lemma all_of_chain_imp {α : Type*} (R : α → Prop) :
    ∀ l : List α, l.IsChain (fun x y => R x → R y) →
      (∀ x ∈ l.head?, R x) → ∀ x ∈ l, R x := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro hc ha x hx
    have hRa : R a := ha a rfl
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hRa
    · exact ih hc.tail (fun b hb => hc.rel_head? hb hRa) x hx

/-- A terminal cycle with large degrees has a Hamilton path from its attachment
vertex to every other vertex, provided all existing Hamilton endpoints have no
neighbors outside the cycle. This is the propagation step in the lollipop proof. -/
lemma all_cycle_ends [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {D : List V} {b x : V}
    (hD : D.head? = some x)
    (hnd : (D ++ [b]).Nodup) (hch : (D ++ [b]).IsChain G.Adj)
    (hclose : G.Adj b x)
    (hdeg : ∀ z ∈ D ++ [b], (D ++ [b]).length < 2 * G.degree z)
    (hclosed : ∀ z, HamiltonEnds G (D ++ [b]) b z →
      ∀ w, G.Adj z w → w ∈ D ++ [b]) :
    ∀ z ∈ D, HamiltonEnds G (D ++ [b]) b z := by
  let C := D ++ [b]
  let Good := fun z => HamiltonEnds G C b z
  change C.Nodup at hnd
  change C.IsChain G.Adj at hch
  have hDn : D ≠ [] := by intro h; simp [h] at hD
  have hx : Good x := by
    refine ⟨C.reverse, List.reverse_perm C, chain_reverse hch, ?_, ?_⟩
    · simp [C]
    · simp only [List.getLast?_reverse, C, List.head?_append_of_ne_nil _ hDn, hD]
  have hback : D.IsChain (fun u v => Good v → Good u) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro u v L R he hv
    have heC : C = (L ++ [u]) ++ ((v :: R) ++ [b]) := by simp [C, he]
    have hP := (List.isChain_append.mp (heC ▸ hch)).1
    have hQ := (List.isChain_append.mp (heC ▸ hch)).2.1
    have hPx : (L ++ [u]).head? = some x := by
      have hh : C.head? = some x := by
        simpa only [C, List.head?_append_of_ne_nil _ hDn] using hD
      rw [heC, List.head?_append_of_ne_nil _ (by simp)] at hh
      exact hh
    have hux : ∀ w, G.Adj x w → w ∈ (L ++ [u]) ++ ((v :: R) ++ [b]) := by
      simpa only [← heC] using hclosed x hx
    have hvx : ∀ w, G.Adj v w → w ∈ (L ++ [u]) ++ ((v :: R) ++ [b]) := by
      simpa only [← heC] using hclosed v hv
    have hxm : x ∈ C := by
      have hxD : x ∈ D := List.mem_of_mem_head? hD
      exact List.mem_append_left [b] hxD
    have hvm : v ∈ C := by simp [C, he]
    have hd := hdeg x hxm
    have hdv := hdeg v hvm
    have hsum : ((L ++ [u]) ++ ((v :: R) ++ [b])).length <
        G.degree x + G.degree v := by
      rw [← heC]
      change C.length < 2 * G.degree x at hd
      change C.length < 2 * G.degree v at hdv
      omega
    change HamiltonEnds G C b u
    rw [heC]
    exact hamiltonEnds_of_degree_sum (heC ▸ hnd) hP hQ hPx (by simp)
      (by simp) (by
        rw [List.getLast?_append_of_ne_nil _ (by simp)]
        rfl) hux hvx hsum
  have hstart : ∀ z ∈ D.reverse.head?, Good z := by
    intro z hz
    have hz' : D.getLast? = some z := by simpa using hz
    refine ⟨b :: D, ?_, ?_, by rfl, ?_⟩
    · exact List.perm_append_comm (l₁ := [b]) (l₂ := D)
    · apply (List.isChain_append.mp hch).1.cons
      intro v hv
      rw [hD] at hv
      have hv' : v = x := by simpa using hv.symm
      simpa [hv'] using hclose
    · simpa [List.getLast?_cons_of_ne_nil hDn] using hz'
  have hr : D.reverse.IsChain (fun u v => Good u → Good v) :=
    List.isChain_reverse.mpr hback
  intro z hz
  exact all_of_chain_imp Good D.reverse hr hstart z (List.mem_reverse.mpr hz)

lemma last_neighbors_mem {p : List V} (hp : LongestChain G p) {v : V}
    (hv : p.getLast? = some v) : ∀ w, G.Adj v w → w ∈ p := by
  intro w hw
  by_contra hwm
  have hnd : (p ++ [w]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hp.1, by simp, ?_⟩
    intro a ha b hb
    have hb' : b = w := by simpa using hb
    subst b
    intro haw
    exact hwm (haw ▸ ha)
  have hch := chain_append hp.2.1 (List.isChain_singleton w) hv (by rfl) hw
  have hh := hp.2.2 (p ++ [w]) hnd hch
  simp only [List.length_append, List.length_singleton] at hh
  omega

/-- Replacing the cycle part by a Hamilton path preserves maximal path length.
Maximality of the terminal cycle then forces all endpoint neighbors into it. -/
lemma terminal_end_closed {stem C : List V} {b z : V}
    (ht : TerminalCycle G stem C) (hl : LongestChain G (stem ++ C))
    (hb : C.head? = some b)
    (hm : ∀ s c, TerminalCycle G s c →
      (s ++ c).length = (stem ++ C).length → c.length ≤ C.length)
    (hz : HamiltonEnds G C b z) :
    ∀ w, G.Adj z w → w ∈ C := by
  obtain ⟨p, hp, hpch, hpb, hpz⟩ := hz
  have hpn : p ≠ [] := by intro h; simp [h] at hpz
  have hperm : (stem ++ p).Perm (stem ++ C) := List.Perm.append_left stem hp
  have hnd : (stem ++ p).Nodup := hperm.nodup_iff.mpr ht.nodup
  have hch : (stem ++ p).IsChain G.Adj := by
    apply (List.isChain_append.mp ht.chain).1.append hpch
    intro a ha v hv
    have hv' : v = b := by rw [hpb] at hv; simpa using hv.symm
    subst v
    exact (List.isChain_append.mp ht.chain).2.2 a ha b hb
  have hlong : LongestChain G (stem ++ p) := by
    refine ⟨hnd, hch, ?_⟩
    intro q hq hqch
    rw [hperm.length_eq]
    exact hl.2.2 q hq hqch
  have hend : (stem ++ p).getLast? = some z := by
    simpa only [List.getLast?_append_of_ne_nil _ hpn] using hpz
  intro w hw
  have hmem := last_neighbors_mem hlong hend w hw
  rcases List.mem_append.mp hmem with hws | hwp
  · by_contra hwc
    obtain ⟨A, B, hstem⟩ := List.append_of_mem hws
    have heq : stem ++ p = A ++ ((w :: B) ++ p) := by simp [hstem]
    have hnew : TerminalCycle G A ((w :: B) ++ p) := by
      refine ⟨heq ▸ hnd, heq ▸ hch, ?_, ?_⟩
      · have hpLen := hp.length_eq
        have hc3 := ht.three_le
        simp only [List.length_append, List.length_cons]
        omega
      · intro a ha v hv
        rw [List.getLast?_append_of_ne_nil _ hpn, hpz] at ha
        have ha' : a = z := by simpa using ha.symm
        have hv' : v = w := by simpa using hv.symm
        simpa [ha', hv'] using hw
    have hlen : (A ++ ((w :: B) ++ p)).length = (stem ++ C).length := by
      rw [← heq]
      exact hperm.length_eq
    have hh := hm A ((w :: B) ++ p) hnew hlen
    simp only [List.length_append, List.length_cons, hp.length_eq] at hh
    omega
  · exact hp.mem_iff.mp hwp

lemma exists_longest_chain [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ p : List V, LongestChain G p := by
  classical
  let v : V := Classical.choice inferInstance
  let PP : ℕ → Prop := fun n => ∃ p : List V,
    p.Nodup ∧ p.IsChain G.Adj ∧ p.length = n
  have h1 : PP 1 := ⟨[v], by simp, List.isChain_singleton v, by rfl⟩
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨p, hnd, hch, he⟩ := Nat.findGreatest_spec hn h1
  refine ⟨p, hnd, hch, ?_⟩
  intro q hq hqc
  rw [he]
  exact Nat.le_findGreatest hq.length_le_card ⟨q, hq, hqc, rfl⟩

lemma getD_last (p : List V) (hp : p ≠ []) (v : V) :
    p.getD (p.length - 1) v = p.getLast hp := by
  rw [List.getLast_eq_getElem, List.getD_eq_getElem]

lemma longest_chain_terminal [Fintype V] [DecidableEq V] [Nonempty V]
    [DecidableRel G.Adj] (hdeg : ∀ v, 2 ≤ G.degree v) :
    ∃ s c, TerminalCycle G s c ∧ LongestChain G (s ++ c) := by
  obtain ⟨p, hp⟩ := exists_longest_chain G
  have hpn : p ≠ [] := by
    intro h
    let v : V := Classical.choice inferInstance
    have hh := hp.2.2 [v] (by simp) (List.isChain_singleton v)
    simp [h] at hh
  let v := p.getLast hpn
  have hv : p.getLast? = some v := List.getLast?_eq_some_getLast hpn
  have hcard : 1 < (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    exact hdeg v
  obtain ⟨w, hw, hwp⟩ := Finset.exists_mem_ne hcard (p.getD (p.length - 2) v)
  have haw := (mem_neighborFinset G v w).mp hw
  have hwm := last_neighbors_mem hp hv w haw
  obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem hwm
  have hiD : p.getD i v = w := by rw [List.getD_eq_getElem _ _ hi]; exact hiw
  have hilast : i ≠ p.length - 1 := by
    intro he
    have hew : w = v := by rw [← hiD, he, getD_last]
    exact haw.ne hew.symm
  have hiprev : i ≠ p.length - 2 := by
    intro he
    exact hwp (by rw [← hiD, he])
  have hib : i + 3 ≤ p.length := by omega
  refine ⟨p.take i, p.drop i, ?_, ?_⟩
  · refine ⟨by simpa using hp.1, by simpa using hp.2.1, ?_, ?_⟩
    · simp only [List.length_drop]
      omega
    · intro a ha b hb
      have hdlast : (p.drop i).getLast? = some v := by
        rw [List.getLast?_drop, if_neg (by omega)]
        exact hv
      have hdhead : (p.drop i).head? = some w := by
        rw [List.head?_drop, List.getElem?_eq_getElem hi, hiw]
      rw [hdlast] at ha
      rw [hdhead] at hb
      have ha' : a = v := by simpa using ha.symm
      have hb' : b = w := by simpa using hb.symm
      simpa [ha', hb'] using haw
  · simpa using hp

/-- Choose a longest path whose terminal cycle is as long as possible. -/
lemma exists_maximal_terminal [Fintype V] [DecidableEq V] [Nonempty V]
    [DecidableRel G.Adj] (hdeg : ∀ v, 2 ≤ G.degree v) :
    ∃ s c, TerminalCycle G s c ∧ LongestChain G (s ++ c) ∧
      ∀ s' c', TerminalCycle G s' c' →
        (s' ++ c').length = (s ++ c).length → c'.length ≤ c.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ s c : List V,
    TerminalCycle G s c ∧ LongestChain G (s ++ c) ∧ c.length = n
  obtain ⟨s₀, c₀, ht₀, hl₀⟩ := longest_chain_terminal hdeg
  have hb₀ : c₀.length ≤ Fintype.card V := by
    have hh := ht₀.nodup.length_le_card
    simp only [List.length_append] at hh
    omega
  have hp₀ : P c₀.length := ⟨s₀, c₀, ht₀, hl₀, rfl⟩
  obtain ⟨s, c, ht, hl, he⟩ := Nat.findGreatest_spec hb₀ hp₀
  refine ⟨s, c, ht, hl, ?_⟩
  intro s' c' ht' hlen
  have hl' : LongestChain G (s' ++ c') := by
    refine ⟨ht'.nodup, ht'.chain, ?_⟩
    intro q hq hqc
    rw [hlen]
    exact hl.2.2 q hq hqc
  have hb' : c'.length ≤ Fintype.card V := by
    have hh := ht'.nodup.length_le_card
    simp only [List.length_append] at hh
    omega
  rw [he]
  exact Nat.le_findGreatest hb' ⟨s', c', ht', hl', rfl⟩

lemma cycle_of_list {C : List V} (hnd : C.Nodup) (hch : C.IsChain G.Adj)
    (h3 : 3 ≤ C.length)
    (hclose : ∀ a ∈ C.getLast?, ∀ b ∈ C.head?, G.Adj a b) :
    ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = C.length := by
  have hne : C ≠ [] := by intro h; simp [h] at h3
  let p := Walk.ofSupport C hne hch
  have hplen : p.length = C.length - 1 := Walk.length_ofSupport hne hch
  have hp : p.IsPath := Walk.IsPath.mk' (by
    rw [Walk.support_ofSupport]
    exact hnd)
  have hadj : G.Adj (C.getLast hne) (C.head hne) :=
    hclose _ (List.getLast?_eq_some_getLast hne) _ (List.head?_eq_some_head hne)
  refine ⟨C.getLast hne, Walk.cons hadj p, ?_, ?_⟩
  · apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨by simpa using hp, ?_⟩
    simp only [Walk.length_cons, hplen]
    omega
  · simp only [Walk.length_cons, hplen]
    omega

/-- The structural step: high minimum degree forces either a sufficiently long
cycle or a small vertex set attached to the remaining graph through one vertex. -/
lemma high_degree_long_cycle_or_block [Fintype V] [DecidableEq V] [Nonempty V]
    [DecidableRel G.Adj] (k : ℕ) (hk : 3 ≤ k)
    (hdeg : ∀ v, k - 1 < 2 * G.degree v) :
    (∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ k ≤ p.length) ∨
      ∃ (b : V) (D : List V), (b :: D).Nodup ∧ 2 ≤ D.length ∧ D.length + 1 < k ∧
        D.IsChain G.Adj ∧ ∀ z ∈ D, ∀ w, G.Adj z w → w ∈ b :: D := by
  have hd2 : ∀ v, 2 ≤ G.degree v := by
    intro v
    have hh := hdeg v
    omega
  obtain ⟨s, C, ht, hl, hm⟩ := exists_maximal_terminal hd2
  have hnd := (List.nodup_append.mp ht.nodup).2.1
  have hch := (List.isChain_append.mp ht.chain).2.1
  by_cases hc : k ≤ C.length
  · obtain ⟨v, p, hp, he⟩ := cycle_of_list hnd hch ht.three_le ht.close
    exact Or.inl ⟨v, p, hp, by omega⟩
  right
  cases C with
  | nil => have hh := ht.three_le; simp at hh
  | cons b D =>
    have hD2 : 2 ≤ D.length := by have hh := ht.three_le; simpa using hh
    have hDn : D ≠ [] := by intro h; simp [h] at hD2
    let x := D.getLast hDn
    have hDx : D.reverse.head? = some x := by
      rw [List.head?_reverse]
      exact List.getLast?_eq_some_getLast hDn
    have hp : (D.reverse ++ [b]).Perm (b :: D) := by
      simpa using List.reverse_perm (b :: D)
    have hrev : (D.reverse ++ [b]).IsChain G.Adj := by
      simpa using chain_reverse hch
    have hclose : G.Adj b x := by
      have hlast : (b :: D).getLast? = some x := by
        simpa [List.getLast?_cons_of_ne_nil hDn] using List.getLast?_eq_some_getLast hDn
      exact (ht.close x hlast b rfl).symm
    have hrd : ∀ z ∈ D.reverse ++ [b], (D.reverse ++ [b]).length < 2 * G.degree z := by
      intro z hz
      have hd := hdeg z
      rw [hp.length_eq]
      omega
    have hclosed : ∀ z, HamiltonEnds G (D.reverse ++ [b]) b z →
        ∀ w, G.Adj z w → w ∈ D.reverse ++ [b] := by
      intro z hz w hw
      obtain ⟨p, hpp, hpc, hph, hpl⟩ := hz
      have hz' : HamiltonEnds G (b :: D) b z := ⟨p, hpp.trans hp, hpc, hph, hpl⟩
      exact hp.mem_iff.mpr (terminal_end_closed ht hl rfl hm hz' w hw)
    have hall := all_cycle_ends hDx (hp.nodup_iff.mpr hnd) hrev hclose hrd hclosed
    refine ⟨b, D, hnd, hD2, by simpa only [List.length_cons] using Nat.lt_of_not_ge hc, hch.tail, ?_⟩
    intro z hz w hw
    exact hp.mem_iff.mp (hclosed z (hall z (List.mem_reverse.mpr hz)) w hw)

lemma edge_bound_of_attached_set [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (b : V)
    (hclosed : ∀ z ∈ S, ∀ w, G.Adj z w → w ∈ insert b S) :
    G.edgeFinset.card ≤ (G.induce (↑(Sᶜ) : Set V)).edgeFinset.card +
      (insert b S).card.choose 2 := by
  let T := Sᶜ
  let C := insert b S
  have hcover : G.edgeFinset ⊆
      (G.edgeFinset.filter fun e => e.toFinset ⊆ T) ∪
      (G.edgeFinset.filter fun e => e.toFinset ⊆ C) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have ha : G.Adj u v := by simpa using he
      by_cases hu : u ∈ S
      · apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        refine ⟨he, ?_⟩
        simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨Finset.mem_insert_of_mem hu, hclosed u hu v ha⟩
      · by_cases hv : v ∈ S
        · apply Finset.mem_union_right
          apply Finset.mem_filter.mpr
          refine ⟨he, ?_⟩
          simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hclosed v hv u ha.symm, Finset.mem_insert_of_mem hv⟩
        · apply Finset.mem_union_left
          apply Finset.mem_filter.mpr
          refine ⟨he, ?_⟩
          simp [T, Sym2.toFinset_mk_eq, Finset.insert_subset_iff, hu, hv]
  have hcount := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  rw [G.card_filter_edgeFinset_toFinset_subset T,
    G.card_filter_edgeFinset_toFinset_subset C] at hcount
  have hcomplete : (G.induce (C : Set V)).edgeFinset.card ≤ C.card.choose 2 := by
    simpa using (G.induce (C : Set V)).card_edgeFinset_le_card_choose_two
  have hh := hcount.trans (Nat.add_le_add_left hcomplete _)
  exact hh

lemma two_mul_choose_two_le (n : ℕ) : 2 * n.choose 2 ≤ n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

private def NoLong (G : SimpleGraph V) : Prop :=
  ∀ k ≥ 8, ¬ cycleGraph k ⊑ G

private def Shortest (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ k ≥ 8, k < n → ¬ cycleGraph k ⊑ G

private theorem noLong_mono {W : Type*} {H : SimpleGraph W} (f : H.Copy G)
    (h : NoLong G) : NoLong H :=
  fun _ hk hc => h _ hk ⟨f.comp hc.some⟩

private def induceCopy (G : SimpleGraph V) (S : Set V) : (G.induce S).Copy G :=
  ⟨⟨Subtype.val, fun h => h⟩, Subtype.val_injective⟩

private def cutCount [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : ℕ := ((S ×ˢ T).filter fun p => G.Adj p.1 p.2).card

private theorem cutCount_eq_sum [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) :
    cutCount G S T = ∑ t ∈ T, (S.filter fun s => G.Adj s t).card := by
  unfold cutCount
  simp only [card_eq_sum_ones, sum_filter, sum_product]
  rw [sum_comm]

private theorem noLong_edges (n : ℕ) :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → NoLong G →
        2 * G.edgeFinset.card ≤ 7 * (n - 1) ∧ (n ≤ 10 → G.edgeFinset.card ≤ 3*n) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G _ hn hfree
    by_cases hsmall : n ≤ 1
    · have h := G.card_edgeFinset_le_card_choose_two
      rw [hn] at h
      have hz : G.edgeFinset.card = 0 := by
        have hn0 : n.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        omega
      simp [hz]
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    by_cases hlow : ∃ v, G.degree v ≤ 3
    · obtain ⟨v,hv⟩ := hlow
      let S : Set V := ({v} : Set V)ᶜ
      let H := G.induce S
      have hcard : Fintype.card S + 1 = n := by
        dsimp [S]
        rw [Fintype.card_compl_set, show Fintype.card ({v} : Set V) = 1 from Fintype.card_unique]
        omega
      have hb := ih (Fintype.card S) (by omega) S H rfl (noLong_mono (induceCopy G S) hfree)
      have hd : H.edgeFinset.card + G.degree v = G.edgeFinset.card := by
        dsimp [H,S]
        rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet,
          Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)]
      refine ⟨by have := hb.1; omega, fun h10 => ?_⟩
      have := hb.2 (by omega)
      omega
    · have hm : ∀ v, 8 - 1 < 2 * G.degree v := by
        intro v
        have := not_exists.mp hlow v
        omega
      rcases high_degree_long_cycle_or_block 8 (by decide) hm with
        ⟨v,p,hp,hpl⟩ | ⟨b,D,hnd,hD,hD8,_,hclosed⟩
      · exact (hfree p.length hpl ((cycleGraph_isContained_iff (by omega)).2 ⟨v,p,hp,rfl⟩)).elim
      let S := D.toFinset
      let W : Set V := ↑Sᶜ
      have hb : b ∉ S := by simpa [S] using (List.nodup_cons.mp hnd).1
      have hs : S.card = D.length := List.toFinset_card_of_nodup (List.nodup_cons.mp hnd).2
      have hw : Fintype.card W = (Sᶜ).card := Fintype.card_coe _
      have hcard : Fintype.card W + S.card = n := by rw [hw, card_compl_add_card, hn]
      have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨⟨b,by simpa [W]⟩⟩
      have hi := ih (Fintype.card W) (by omega) W (G.induce W) rfl
        (noLong_mono (induceCopy G W) hfree)
      have he := edge_bound_of_attached_set (G := G) S b (by simpa [S] using hclosed)
      rw [card_insert_of_notMem hb] at he
      have ht := two_mul_choose_two_le (S.card + 1)
      have hu := Nat.mul_le_mul_right S.card (show S.card + 1 ≤ 7 by omega)
      rw [Nat.add_sub_cancel] at ht
      change _ ≤ (G.induce W).edgeFinset.card + _ at he
      refine ⟨by have := hi.1; omega, fun h10 => ?_⟩
      have hDle : S.card ≤ 6 := by omega
      by_cases hD6 : S.card = 6
      · have hwle : Fintype.card W ≤ 4 := by omega
        have hcW := (G.induce W).card_edgeFinset_le_card_choose_two
        have hcsmall : (Fintype.card W).choose 2 + 3 ≤ 3*Fintype.card W := by
          interval_cases Fintype.card W <;> decide
        rw [hD6] at he
        change _ ≤ _ + 21 at he
        omega
      · have ht' := hi.2 (by omega)
        have hD5 : S.card ≤ 5 := by omega
        have hcap : (S.card+1).choose 2 ≤ 3*S.card := by
          interval_cases S.card <;> decide
        omega

private def imageVerts [DecidableEq V] {n : ℕ} (f : Fin n ↪ V) : Finset V :=
  Finset.univ.map f

private theorem mem_imageVerts [DecidableEq V] {n : ℕ} (f : Fin n ↪ V) (x : V) :
    x ∈ imageVerts f ↔ ∃ i, f i = x := by simp [imageVerts]

private theorem size_imageVerts [DecidableEq V] {n : ℕ} (f : Fin n ↪ V) :
    (imageVerts f).card = n := by simp [imageVerts]

private def arcIndices {n : ℕ} (i : Fin n) (d : ℕ) : Fin (d + 1) → Fin n :=
  fun j => ⟨(i.val + j.val) % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

private theorem arc_injective {n : ℕ} (i : Fin n) {d : ℕ} (hd : d < n) :
    Function.Injective (arcIndices i d) := by
  intro j k h
  have he := congrArg Fin.val h
  change (i.val + j.val) % n = (i.val + k.val) % n at he
  have hj : j.val ≤ d := by omega
  have hk : k.val ≤ d := by omega
  have hi := i.isLt
  have mod2 (a : ℕ) (ha : a < n + n) :
      a % n = if a < n then a else a - n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega : a ≥ n), Nat.mod_eq_of_lt (by omega)]
  rw [mod2 _ (by omega), mod2 _ (by omega)] at he
  split_ifs at he <;> apply Fin.ext <;> omega

private theorem arc_adj {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (d : ℕ)
    (j : ℕ) (hj : j+1 < d+1) :
    (cycleGraph n).Adj (arcIndices i d ⟨j, by omega⟩) (arcIndices i d ⟨j+1,hj⟩) := by
  apply cycleGraph_adj'.mpr
  right
  simp only [Fin.val_sub, arcIndices]
  have h0 := Nat.mod_lt (i.val + j) (by omega : 0 < n)
  have hs : (i.val + (j + 1)) % n = ((i.val+j)%n + 1)%n := by
    rw [← Nat.add_assoc]
    simpa only [Nat.mod_eq_of_lt (by omega : 1 < n)] using Nat.add_mod (i.val+j) 1 n
  rw [hs]
  by_cases he : (i.val + j) % n + 1 < n
  · rw [Nat.mod_eq_of_lt he, show n - (i.val + j) % n +
        ((i.val + j) % n + 1) = n + 1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : 1 < n)]
  · rw [show (i.val + j) % n + 1 = n by omega, Nat.mod_self]
    exact Nat.mod_eq_of_lt (by omega) |>.trans (by omega)

private def arc {n : ℕ} (f : (cycleGraph n).Copy G) (i : Fin n) (d : ℕ) : List V :=
  List.ofFn (fun j => f (arcIndices i d j))

@[simp] private theorem arc_length {n : ℕ} (f : (cycleGraph n).Copy G) (i : Fin n) (d : ℕ) :
    (arc f i d).length = d + 1 := List.length_ofFn

private theorem arc_head {n : ℕ} (f : (cycleGraph n).Copy G) (i : Fin n) (d : ℕ) :
    (arc f i d).head? = some (f i) := by
  unfold arc
  rw [List.ofFn_succ]
  simp [arcIndices, Nat.mod_eq_of_lt i.isLt]

private theorem arc_last {n : ℕ} (f : (cycleGraph n).Copy G) (i : Fin n) (d : ℕ) :
    (arc f i d).getLast? = some (f ⟨(i.val+d)%n,Nat.mod_lt _ (by have := i.isLt; omega)⟩) := by
  have hn : arc f i d ≠ [] := by simp [arc]
  rw [List.getLast?_eq_some_getLast hn]
  exact congrArg some (List.getLast_ofFn_succ _)

private theorem arc_last_sub {n : ℕ} (f : (cycleGraph n).Copy G) (i j : Fin n) :
    (arc f i (j-i).val).getLast? = some (f j) := by
  rw [arc_last]
  congr 2
  apply Fin.ext
  change (i.val+(j-i).val)%n = j.val
  rw [Fin.val_sub, Nat.add_mod_mod, show i.val + (n-i.val+j.val) = n+j.val by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

private theorem arc_chain {n : ℕ} (hn : 2 ≤ n) (f : (cycleGraph n).Copy G) (i : Fin n) (d : ℕ) :
    (arc f i d).IsChain G.Adj :=
  List.isChain_ofFn.mpr fun j hj => f.toHom.map_rel' (arc_adj hn i d j hj)

private theorem arc_nodup {n : ℕ} (f : (cycleGraph n).Copy G) (i : Fin n) {d : ℕ} (hd : d < n) :
    (arc f i d).Nodup := List.nodup_ofFn_ofInjective (f.injective.comp (arc_injective i hd))

private theorem arc_mem {n : ℕ} (f : (cycleGraph n).Copy G) {i : Fin n} {d : ℕ}
    {x : V} (hx : x ∈ arc f i d) : ∃ j, f j = x := by
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hx
  exact ⟨arcIndices i d j,hj⟩

private theorem cycle_of_two_paths {P Q : List V} {a b c d : V}
    (hP : P.Nodup) (hQ : Q.Nodup) (hPQ : P.Disjoint Q)
    (p : P.IsChain G.Adj) (q : Q.IsChain G.Adj)
    (ha : P.head? = some a) (hb : P.getLast? = some b)
    (hc : Q.head? = some c) (hd : Q.getLast? = some d)
    (hbC : G.Adj b c) (hdA : G.Adj d a) (hlen : 3 ≤ P.length + Q.length) :
    cycleGraph (P.length + Q.length) ⊑ G := by
  have hneP : P ≠ [] := by intro e; simp [e] at ha
  have hneQ : Q ≠ [] := by intro e; simp [e] at hc
  have hpq := chain_append p q hb hc hbC
  have hnd := List.nodup_append.mpr ⟨hP,hQ,fun a ha b hb he => hPQ ha (he.symm ▸ hb)⟩
  have close : ∀ x ∈ (P ++ Q).getLast?, ∀ y ∈ (P ++ Q).head?, G.Adj x y := by
    intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ hneQ, hd] at hx
    rw [List.head?_append_of_ne_nil P hneP, ha] at hy
    have ex : d = x := by simpa using hx
    have ey : a = y := by simpa using hy
    exact ex ▸ ey ▸ hdA
  rcases cycle_of_list hnd hpq (by simpa using hlen) close with ⟨v,w,hw,hwl⟩
  exact (cycleGraph_isContained_iff (by omega)).2 ⟨v,w,hw,by simpa using hwl⟩

private theorem outside_pair_bound {n : ℕ} (hn : 9 ≤ n) (hmin : Shortest G n)
    (f : (cycleGraph n).Copy G) {x : V} (hx : ∀ i, f i ≠ x)
    {i j : Fin n} (hi : G.Adj (f i) x) (hj : G.Adj (f j) x)
    (hk : 6 ≤ (j-i).val) (hkn : (j-i).val + 2 < n) : False := by
  apply hmin _ (by omega) hkn
  have h : cycleGraph ((arc f i (j-i).val).length + [x].length) ⊑ G :=
    cycle_of_two_paths (arc_nodup f i (j-i).isLt) (by simp : [x].Nodup)
    (fun z hz hzx => by
      obtain ⟨t,ht⟩ := arc_mem f hz
      exact hx t (ht.trans (by simpa using hzx)))
    (arc_chain (by omega) f i _) (List.isChain_singleton x)
    (arc_head f i _) (arc_last_sub f i j) rfl rfl hj hi.symm
    (by simp only [arc_length, List.length_singleton]; omega)
  rw [arc_length, List.length_singleton, Nat.add_assoc] at h
  exact h


private def cycleVerts [DecidableEq V] {n : ℕ} (f : (cycleGraph n).Copy G) : Finset V :=
  imageVerts ⟨f, f.injective⟩

private theorem mem_cycleVerts [DecidableEq V] {n : ℕ} (f : (cycleGraph n).Copy G) (x : V) :
    x ∈ cycleVerts f ↔ ∃ i, f i = x := mem_imageVerts _ x

private theorem card_cycleVerts [DecidableEq V] {n : ℕ} (f : (cycleGraph n).Copy G) :
    (cycleVerts f).card = n := size_imageVerts _

private def CycleOn [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (n : ℕ) :=
  ∃ f : (cycleGraph n).Copy G, cycleVerts f ⊆ S

private def ShortestOn [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (n : ℕ) :=
  ∀ k, 8 ≤ k → k < n → ¬ CycleOn G S k

private theorem cycleOn_iff [DecidableEq V] {S : Finset V} {n : ℕ} :
    CycleOn G S n ↔ cycleGraph n ⊑ G.induce (↑S : Set V) := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨⟨⟨fun i => ⟨f i, hf ((mem_cycleVerts f _).mpr ⟨i,rfl⟩)⟩,
      fun h => f.toHom.map_rel' h⟩, fun _ _ h => f.injective (congrArg Subtype.val h)⟩⟩
  · rintro ⟨f⟩
    refine ⟨(induceCopy G (↑S : Set V)).comp f, ?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := (mem_cycleVerts _ x).mp hx
    exact (f i).property

private theorem shortest_cycle_or_none [DecidableEq V] (S : Finset V)
    (hfree : ¬ cycleGraph 8 ⊑ G) :
    (NoLong (G.induce (↑S : Set V))) ∨
      ∃ (n : ℕ) (f : (cycleGraph n).Copy G),
        9 ≤ n ∧ cycleVerts f ⊆ S ∧ ShortestOn G S n := by
  classical
  by_cases hex : ∃ n, 8 ≤ n ∧ CycleOn G S n
  · let n := Nat.find hex
    have hm := Nat.find_spec hex
    obtain ⟨f,hf⟩ := hm.2
    have hne : n ≠ 8 := fun h => hfree ⟨h ▸ f⟩
    refine Or.inr ⟨n,f,by have := hm.1; omega,hf,?_⟩
    intro k hk hkn hc
    exact (not_lt_of_ge (Nat.find_min' hex ⟨hk,hc⟩)) hkn
  · exact Or.inl (fun k hk hc => hex ⟨k,hk,cycleOn_iff.mpr hc⟩)

private def inside [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ := (G.induce (↑S : Set V)).edgeFinset.card

private theorem inside_univ [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : inside G univ = G.edgeFinset.card := by
  rw [inside, ← G.card_filter_edgeFinset_toFinset_subset]
  simp

private theorem split_inside [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S A : Finset V) (_hAS : A ⊆ S) :
    inside G S ≤ inside G A + inside G (S \ A) + cutCount G A (S \ A) := by
  let T := S \ A
  let P := (A ×ˢ T).filter fun p => G.Adj p.1 p.2
  let f : V × V → Sym2 V := fun p => s(p.1,p.2)
  have hc : (G.edgeFinset.filter fun e => e.toFinset ⊆ S) ⊆
      ((G.edgeFinset.filter fun e => e.toFinset ⊆ A) ∪
       (G.edgeFinset.filter fun e => e.toFinset ⊆ T)) ∪ P.image f := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨he,hs⟩ := mem_filter.mp he
      simp only [Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff] at hs
      have hab : G.Adj a b := by simpa using he
      by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he, by
          simpa only [Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff]
            using And.intro ha hb⟩))
      · apply mem_union_right
        exact mem_image.mpr ⟨(a,b), by simp [P,T,ha,hb,hs.2,hab], rfl⟩
      · apply mem_union_right
        exact mem_image.mpr ⟨(b,a), by simp [P,T,ha,hb,hs.1,hab.symm], Sym2.eq_swap⟩
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he, by
          simp [T, Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff, ha, hb, hs]⟩))
  have h := (card_le_card hc).trans (card_union_le _ _)
  have h1 := card_union_le (G.edgeFinset.filter fun e => e.toFinset ⊆ A)
    (G.edgeFinset.filter fun e => e.toFinset ⊆ T)
  have h2 := card_image_le (s := P) (f := f)
  rw [G.card_filter_edgeFinset_toFinset_subset S] at h
  rw [G.card_filter_edgeFinset_toFinset_subset A,
    G.card_filter_edgeFinset_toFinset_subset T] at h1
  change _ ≤ cutCount G A T at h2
  change _ ≤ _ + (G.induce (↑T : Set V)).edgeFinset.card + cutCount G A T
  unfold inside
  omega

private theorem split_cut [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A S B : Finset V) (hBS : B ⊆ S) :
    cutCount G A S = cutCount G A B + cutCount G A (S \ B) := by
  simp only [cutCount_eq_sum]
  rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hBS]

private def cycleLimit (a : ℕ) : ℕ :=
  if a = 9 then 16 else if a = 10 then 15 else if a = 11 then 14
  else if a = 12 then 14 else a

private def pairLimit (a b : ℕ) : ℕ :=
  if a = 9 ∧ b = 9 then 9
  else if a = 9 ∧ b = 10 then 22
  else if a = 9 ∧ b = 11 then 24
  else if a = 9 ∧ b = 12 then 32
  else if a = 10 ∧ b = 10 then 21
  else 3 * b

private def exteriorLimit (a b r : ℕ) : ℕ :=
  if a = 9 ∧ b = 9 then 5 * r + 1
  else if a = 9 ∧ b = 10 then 5 * r + 2
  else 6 * r

private def fitsCycle {n : ℕ} (X : Finset (Fin n)) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, ¬ (6 ≤ (j-i).val ∧ (j-i).val + 2 < n)

private instance {n : ℕ} (X : Finset (Fin n)) : Decidable (fitsCycle X) :=
  inferInstanceAs (Decidable (∀ i ∈ X, ∀ j ∈ X, ¬ (6 ≤ (j-i).val ∧ (j-i).val + 2 < n)))

private theorem small_fits_nine : ∀ X : Finset (Fin 9), fitsCycle X → X.card ≤ 3 := by
  decide +kernel

private theorem small_fits_ten : ∀ X : Finset (Fin 10), fitsCycle X → X.card ≤ 3 := by
  decide +kernel

private theorem pair_gap {n : ℕ} (hn : 11 ≤ n) {X : Finset (Fin n)} (hX : fitsCycle X)
    {i j : Fin n} (hi : i ∈ X) (hj : j ∈ X) (hij : i.val < j.val) :
    j.val ≤ i.val+2 ∨ n+i.val ≤ j.val+2 := by
  have hp := hX i hi j hj
  have hq := hX j hj i hi
  rw [Fin.val_sub, show n - i.val + j.val = n + (j.val-i.val) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hp
  rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)] at hq
  omega

private theorem fits_le_three {n : ℕ} (hn : 9 ≤ n) {X : Finset (Fin n)}
    (hX : fitsCycle X) : X.card ≤ 3 := by
  by_cases e9 : n = 9
  · subst n
    exact small_fits_nine X hX
  by_cases e10 : n = 10
  · subst n
    exact small_fits_ten X hX
  have hn' : 11 ≤ n := by omega
  by_contra! h
  let L := X.sort
  have hl : 4 ≤ L.length := by
    have he : L.length = X.card := by simp [L]
    omega
  have hsorted : L.Pairwise (· ≤ ·) := X.pairwise_sort (· ≤ ·)
  have hnd : L.Pairwise (· ≠ ·) := X.sort_nodup _
  let a := L[0]'(by omega)
  let b := L[1]'(by omega)
  let c := L[2]'(by omega)
  let d := L[3]'(by omega)
  have mem (i : ℕ) (hi : i < L.length) : L[i] ∈ X := by
    exact (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem (l := L) hi)
  have lt (i j : ℕ) (hij : i < j) (hj : j < L.length) :
      L[i]'(by omega) < L[j] :=
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp hsorted i j (by omega) hj hij)
      (List.pairwise_iff_getElem.mp hnd i j (by omega) hj hij)
  have hab : a.val < b.val := lt 0 1 (by decide) (by omega)
  have hbc : b.val < c.val := lt 1 2 (by decide) (by omega)
  have hcd : c.val < d.val := lt 2 3 (by decide) (by omega)
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have gap (i j : ℕ) (hij : i < j) (hj : j < L.length) :=
    pair_gap hn' hX (mem i (by omega)) (mem j hj) (lt i j hij hj)
  have h01 : b.val ≤ a.val+2 ∨ n+a.val ≤ b.val+2 := gap 0 1 (by decide) (by omega)
  have h02 : c.val ≤ a.val+2 ∨ n+a.val ≤ c.val+2 := gap 0 2 (by decide) (by omega)
  have h03 : d.val ≤ a.val+2 ∨ n+a.val ≤ d.val+2 := gap 0 3 (by decide) (by omega)
  have h12 : c.val ≤ b.val+2 ∨ n+b.val ≤ c.val+2 := gap 1 2 (by decide) (by omega)
  have h13 : d.val ≤ b.val+2 ∨ n+b.val ≤ d.val+2 := gap 1 3 (by decide) (by omega)
  have h23 : d.val ≤ c.val+2 ∨ n+c.val ≤ d.val+2 := gap 2 3 (by decide) (by omega)
  omega

private def liftCycle [DecidableEq V] {n : ℕ} {S : Finset V}
    (f : (cycleGraph n).Copy G) (hf : cycleVerts f ⊆ S) :
    (cycleGraph n).Copy (G.induce (↑S : Set V)) :=
  ⟨⟨fun i => ⟨f i, hf ((mem_cycleVerts f _).mpr ⟨i,rfl⟩)⟩,
      fun h => f.toHom.map_rel' h⟩, fun _ _ h => f.injective (congrArg Subtype.val h)⟩

private theorem neighbor_fits [DecidableEq V] [DecidableRel G.Adj]
    {S : Finset V} {n : ℕ} (hn : 9 ≤ n) (f : (cycleGraph n).Copy G)
    (hf : cycleVerts f ⊆ S) (hS : ShortestOn G S n) {x : V} (hx : x ∈ S \ cycleVerts f) :
    fitsCycle (univ.filter fun i => G.Adj (f i) x) := by
  have hshort : Shortest (G.induce (↑S : Set V)) n :=
    fun k hk hkn hc => hS k hk hkn (cycleOn_iff.mpr hc)
  let f' := liftCycle f hf
  let x' : (↑S : Set V) := ⟨x, (mem_sdiff.mp hx).1⟩
  have hne (i : Fin n) : f' i ≠ x' := by
    intro he
    exact (mem_sdiff.mp hx).2 ((mem_cycleVerts f x).mpr ⟨i,congrArg Subtype.val he⟩)
  intro i hi j hj h
  exact outside_pair_bound hn hshort f' hne (mem_filter.mp hi).2 (mem_filter.mp hj).2 h.1 h.2

private theorem neighbor_count_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {n : ℕ} (f : (cycleGraph n).Copy G) (x : V) :
    ((cycleVerts f).filter fun z => G.Adj z x).card =
      (univ.filter fun i => G.Adj (f i) x).card := by
  rw [← card_map (s := univ.filter fun i => G.Adj (f i) x) ⟨f,f.injective⟩]
  congr 1
  ext z
  simp only [mem_filter, mem_cycleVerts, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨⟨i,rfl⟩,hi⟩
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,he⟩
    change f i = z at he
    exact ⟨⟨i,he⟩,he ▸ hi⟩


private theorem cycle_cut_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S T : Finset V} {a : ℕ} (ha : 9 ≤ a)
    (f : (cycleGraph a).Copy G) (hf : cycleVerts f ⊆ S) (hS : ShortestOn G S a)
    (ht : T ⊆ S \ cycleVerts f) : cutCount G (cycleVerts f) T ≤ 3 * T.card := by
  rw [cutCount_eq_sum]
  calc
    _ ≤ ∑ _x ∈ T, (3 : ℕ) := sum_le_sum (fun x hx => by
      rw [neighbor_count_eq]
      exact fits_le_three ha (neighbor_fits ha f hf hS (ht hx)))
    _ = _ := by simp [Nat.mul_comm]

private theorem ring_path {n : ℕ} (hn : 2 ≤ n) (f : (cycleGraph n).Copy G)
    (i j : Fin n) (d : ℕ) (hd : d = (j-i).val ∨ d = (i-j).val) :
    ∃ P : List V, P.Nodup ∧ P.IsChain G.Adj ∧ P.head? = some (f i) ∧
      P.getLast? = some (f j) ∧ P.length = d+1 ∧ ∀ x ∈ P, ∃ t, f t = x := by
  rcases hd with hd | hd <;> subst d
  · exact ⟨_,arc_nodup f i (j-i).isLt,arc_chain hn f i _,arc_head f i _,arc_last_sub f i j,
      arc_length f i _,fun _ hx => arc_mem f hx⟩
  · refine ⟨(arc f j (i-j).val).reverse,List.nodup_reverse.mpr (arc_nodup f j (i-j).isLt),
      chain_reverse (arc_chain hn f j _), ?_, ?_, by simp, ?_⟩
    · rw [List.head?_reverse, arc_last_sub]
    · rw [List.getLast?_reverse, arc_head]
    · exact fun _ hx => arc_mem f (List.mem_reverse.mp hx)

private theorem link_two_cycles {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (f : (cycleGraph n).Copy G) (g : (cycleGraph m).Copy G)
    (hdisj : ∀ i j, f i ≠ g j) {i i' : Fin n} {j j' : Fin m}
    (h1 : G.Adj (f i) (g j)) (h2 : G.Adj (f i') (g j'))
    {s t : ℕ} (hs : s = (i'-i).val ∨ s = (i-i').val)
    (ht : t = (j'-j).val ∨ t = (j-j').val) (hsize : 3 ≤ s+t+2) :
    cycleGraph (s+t+2) ⊑ G := by
  obtain ⟨P,hP,hpc,hph,hpl,hpn,hPv⟩ := ring_path hn f i i' s hs
  obtain ⟨Q,hQ,hqc,hqh,hql,hqn,hQv⟩ := ring_path hm g j' j t ht.symm
  have hd : P.Disjoint Q := by
    intro x hx hy
    obtain ⟨a,ha⟩ := hPv x hx
    obtain ⟨b,hb⟩ := hQv x hy
    exact hdisj a b (ha.trans hb.symm)
  have hc := cycle_of_two_paths hP hQ hd hpc hqc hph hpl hqh hql h2 h1.symm
    (by omega)
  rwa [hpn,hqn,show s+1+(t+1) = s+t+2 by omega] at hc

private theorem complementary_arcs {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    (i-j).val + (j-i).val = n := by
  have hi := i.isLt
  have hj := j.isLt
  have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
  rw [Fin.val_sub,Fin.val_sub]
  rcases Nat.lt_or_gt_of_ne hne with e | e
  · rw [Nat.mod_eq_of_lt (by omega : n-j.val+i.val<n),
      show n-i.val+j.val = n+(j.val-i.val) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : j.val-i.val<n)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : n-i.val+j.val<n),
      show n-j.val+i.val = n+(i.val-j.val) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : i.val-j.val<n)]
    omega

private theorem cycle_edges_le (a : ℕ) (ha : 2 ≤ a) :
    (cycleGraph a).edgeFinset.card ≤ a := by
  obtain ⟨k,rfl⟩ : ∃ k, a = k+2 := ⟨a-2,by omega⟩
  have hh := (cycleGraph (k+2)).sum_degrees_eq_twice_card_edges
  have hs : ∑ v : Fin (k+2), (cycleGraph (k+2)).degree v ≤
      ∑ _v : Fin (k+2), (2 : ℕ) :=
    sum_le_sum (fun _ _ => by rw [cycleGraph_degree_two_le]; exact card_le_two)
  simp at hs
  omega

private theorem short_chord_arc {a : ℕ} (H : SimpleGraph (Fin a))
    (hbase : cycleGraph a ≤ H) (hshort : Shortest H a) (u v : Fin a) (huv : H.Adj v u)
    (hs : 7 ≤ (v-u).val) (hs' : (v-u).val + 1 < a) : False := by
  let f : (cycleGraph a).Copy H := ⟨⟨id, fun hadj => hbase hadj⟩,fun _ _ h => h⟩
  let P := arc f u (v-u).val
  have hcl : ∀ x ∈ P.getLast?, ∀ y ∈ P.head?, H.Adj x y := by
    intro x hx y hy
    change x ∈ (arc f u (v-u).val).getLast? at hx
    change y ∈ (arc f u (v-u).val).head? at hy
    rw [arc_last_sub] at hx
    rw [arc_head] at hy
    have ex : v = x := Option.some.inj hx
    have ey : u = y := Option.some.inj hy
    exact ex ▸ ey ▸ huv
  have hv := (v-u).isLt
  obtain ⟨x,p,hp,hpl⟩ := cycle_of_list (arc_nodup f u hv)
    (arc_chain (by omega) f u _) (by simp only [arc_length]; omega) hcl
  apply hshort ((v-u).val+1) (by omega) hs'
  exact (cycleGraph_isContained_iff (by omega)).2 ⟨x,p,hp,hpl.trans (arc_length f u _)⟩

private theorem chord_lengths {a : ℕ} (H : SimpleGraph (Fin a))
    (hbase : cycleGraph a ≤ H) (hshort : Shortest H a) {u v : Fin a}
    (he : H.Adj u v) (hc : ¬ (cycleGraph a).Adj u v) :
    (u-v).val ≤ 6 ∧ (v-u).val ≤ 6 := by
  have hsum := complementary_arcs (H.ne_of_adj he)
  have huv := (u-v).isLt
  have hvu := (v-u).isLt
  have hne : (u-v).val ≠ 1 ∧ (v-u).val ≠ 1 := by
    simpa only [cycleGraph_adj', not_or] using hc
  constructor
  · by_contra! h
    exact short_chord_arc H hbase hshort v u he h (by omega)
  · by_contra! h
    exact short_chord_arc H hbase hshort u v he.symm h (by omega)

private theorem chord_forbidden {a : ℕ} (ha : 13 ≤ a)
    (H : SimpleGraph (Fin a)) (hbase : cycleGraph a ≤ H) (hshort : Shortest H a) :
    H ≤ cycleGraph a := by
  intro i j hij
  by_contra hb
  have hs := complementary_arcs (H.ne_of_adj hij)
  obtain ⟨h₁,h₂⟩ := chord_lengths H hbase hshort hij hb
  omega

private def chordCandidates (a : ℕ) : List (Fin a × Fin a) :=
  ((List.finRange a).flatMap fun i => (List.finRange a).map fun j => (i,j)).filter
    fun (i,j) => decide (i.val < j.val ∧ a-6 ≤ j.val-i.val ∧ j.val-i.val ≤ 6)

private theorem mem_chordCandidates {a : ℕ} (i j : Fin a) :
    (i,j) ∈ chordCandidates a ↔ i.val < j.val ∧ a-6 ≤ j.val-i.val ∧ j.val-i.val ≤ 6 := by
  simp [chordCandidates]

private theorem edge_is_chord {a : ℕ} (H : SimpleGraph (Fin a))
    (hbase : cycleGraph a ≤ H) (hshort : Shortest H a) {i j : Fin a}
    (hij : i < j) (he : H.Adj i j) (hc : ¬ (cycleGraph a).Adj i j) :
    (i,j) ∈ chordCandidates a := by
  have hsum := complementary_arcs (H.ne_of_adj he)
  have h₁ := i.isLt
  have h₂ := j.isLt
  change i.val < j.val at hij
  obtain ⟨hi,hj⟩ := chord_lengths H hbase hshort he hc
  have hsub : (j-i).val = j.val-i.val := by
    rw [Fin.val_sub, show a-i.val+j.val = a+(j.val-i.val) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  exact (mem_chordCandidates i j).mpr ⟨hij, by omega, by omega⟩

private def listBits {α : Type*} (p : α → Bool) : (l : List α) → BitVec l.length
  | [] => 0#0
  | x :: xs => (listBits p xs).concat (p x)

private theorem listBits_get {α : Type*} (p : α → Bool) (l : List α)
    {i : ℕ} (hi : i < l.length) : (listBits p l).getLsbD i = p l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [listBits]
    | succ i =>
      simpa [listBits, BitVec.getLsbD_concat] using ih (by simpa using hi)

private theorem listBits_count {α : Type*} (p : α → Bool) (l : List α) :
    (listBits p l).cpop.toNat = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [listBits, BitVec.toNat_cpop_concat, ih]
    cases h : p x <;> simp [h, Bool.toNat, Nat.add_comm]

private def chordProfile {a : ℕ} (H : SimpleGraph (Fin a)) [DecidableRel H.Adj] :
    BitVec (chordCandidates a).length :=
  listBits (fun (i,j) => decide (H.Adj i j)) (chordCandidates a)

private theorem edges_le_chord_count {a : ℕ} (ha : 2 ≤ a) (H : SimpleGraph (Fin a))
    [DecidableRel H.Adj] (hbase : cycleGraph a ≤ H) (hshort : Shortest H a) :
    H.edgeFinset.card ≤ a + (chordProfile H).cpop.toNat := by
  let C := (chordCandidates a).filter (fun (i,j) => decide (H.Adj i j))
  let E := C.toFinset.image (fun (i,j) => s(i,j))
  have hE : E.card ≤ C.length := (card_image_le).trans (List.toFinset_card_le _)
  have hcover : H.edgeFinset ⊆ (cycleGraph a).edgeFinset ∪ E := by
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      have hadj : H.Adj i j := by simpa using he
      by_cases hc : (cycleGraph a).Adj i j
      · exact mem_union_left _ (by simpa using hc)
      apply mem_union_right
      rcases lt_or_gt_of_ne (H.ne_of_adj hadj) with hij | hij
      · exact mem_image.mpr ⟨(i,j), by
          simp [C, edge_is_chord H hbase hshort hij hadj hc, hadj], rfl⟩
      · exact mem_image.mpr ⟨(j,i), by
          have hc' : ¬ (cycleGraph a).Adj j i := fun h => hc h.symm
          simp [C, edge_is_chord H hbase hshort hij hadj.symm hc', hadj.symm], Sym2.eq_swap⟩
  change _ ≤ a + (listBits _ _).cpop.toNat
  rw [listBits_count]
  exact (card_le_card hcover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (cycle_edges_le a ha) hE))

private def pathEdges {α : Type*} : List α → List (α × α)
  | x :: y :: xs => (x,y) :: pathEdges (y :: xs)
  | _ => []

private theorem chain_of_pathEdges {α : Type*} {R : α → α → Prop} (l : List α)
    (h : ∀ e ∈ pathEdges l, R e.1 e.2) : l.IsChain R := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      exact List.isChain_cons_cons.mpr ⟨h (x,y) (by simp [pathEdges]),
        ih (fun e he => h e (by simp [pathEdges, he]))⟩

private def closedEdges {α : Type*} (l : List α) : List (α × α) :=
  pathEdges l ++ (match l.getLast?, l.head? with
    | some x, some y => [(x,y)]
    | _, _ => [])

private def chordMask {a : ℕ} (l : List (Fin a)) : BitVec (chordCandidates a).length :=
  listBits (fun p => (closedEdges l).contains p || (closedEdges l).contains p.swap)
    (chordCandidates a)

private theorem cycle_pattern_excluded {a : ℕ} (H : SimpleGraph (Fin a)) [DecidableRel H.Adj]
    (hbase : cycleGraph a ≤ H) (hshort : Shortest H a) (l : List (Fin a))
    (hnd : l.Nodup) (h₁ : 8 ≤ l.length) (h₂ : l.length < a)
    (hE : ∀ e ∈ closedEdges l, (cycleGraph a).Adj e.1 e.2 ∨
      e ∈ chordCandidates a ∨ e.swap ∈ chordCandidates a) :
    (chordProfile H &&& chordMask l) ≠ chordMask l := by
  intro heq
  have hchord (e : Fin a × Fin a) (he : e ∈ chordCandidates a)
      (hm : ((closedEdges l).contains e || (closedEdges l).contains e.swap) = true) :
      H.Adj e.1 e.2 := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem he
    have hbit := congrArg (fun x : BitVec (chordCandidates a).length => x.getLsbD i) heq
    simp only [BitVec.getLsbD_and, chordProfile, chordMask, listBits_get _ _ hi, hm,
      Bool.and_true] at hbit
    exact of_decide_eq_true hbit
  have hAdj (e : Fin a × Fin a) (he : e ∈ closedEdges l) : H.Adj e.1 e.2 := by
    rcases hE e he with hb | hc | hc
    · exact hbase hb
    · exact hchord e hc (by simp [he])
    · exact (hchord e.swap hc (by simp [he])).symm
  have hlink : ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, H.Adj x y := by
    intro x hx y hy
    have ex : l.getLast? = some x := hx
    have ey : l.head? = some y := hy
    exact hAdj (x,y) (by simp [closedEdges, ex, ey])
  obtain ⟨x,p,hp,hpl⟩ := cycle_of_list hnd
    (chain_of_pathEdges l (fun e he => hAdj e (List.mem_append_left _ he))) (by omega) hlink
  exact hshort l.length h₁ h₂ ((cycleGraph_isContained_iff (by omega)).2 ⟨x,p,hp,hpl⟩)

private def rotatePatterns {a : ℕ} [NeZero a] (patterns : List (List (Fin a))) :
    List (List (Fin a)) := patterns.flatMap fun p => (List.finRange a).map fun i =>
      p.map (fun v => v + i)

/-- Each cyclic shift of a listed pattern gives a shorter cycle if all its chords occur. -/
private def patternsNine : List (List (Fin 9)) := rotatePatterns
  [[0,3,4,5,2,1,7,8], [0,3,2,1,5,6,7,8], [0,1,2,7,6,5,4,3], [0,4,3,2,1,6,7,8]]

private def patternsTen : List (List (Fin 10)) := rotatePatterns
  [[0,4,3,2,1,6,7,8,9], [0,4,3,2,1,7,8,9], [0,4,3,2,6,7,8,9],
   [0,1,2,3,8,7,6,5,4], [0,5,4,3,2,7,8,9], [0,4,3,2,7,6,5,9]]

private def patternsEleven : List (List (Fin 11)) := rotatePatterns
  [[0,5,4,3,2,1,7,8,9,10], [0,5,4,3,2,7,8,9,10], [0,5,4,3,2,8,9,10]]

private def patternsTwelve : List (List (Fin 12)) := rotatePatterns
  [[0,6,5,4,3,2,8,9,10,11], [0,6,5,4,3,9,10,11]]

private theorem patterns_excluded {a : ℕ} (H : SimpleGraph (Fin a)) [DecidableRel H.Adj]
    (hbase : cycleGraph a ≤ H) (hshort : Shortest H a) (L : List (List (Fin a)))
    (hL : ∀ l ∈ L, l.Nodup ∧ 8 ≤ l.length ∧ l.length < a ∧
      ∀ e ∈ closedEdges l, (cycleGraph a).Adj e.1 e.2 ∨
        e ∈ chordCandidates a ∨ e.swap ∈ chordCandidates a) :
    (L.map chordMask).all (fun m => (chordProfile H &&& m) != m) = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hnd,h₁,h₂,hE⟩ := hL l hl
  simpa using cycle_pattern_excluded H hbase hshort l hnd h₁ h₂ hE

/-- A chord set avoids the masks if it does not contain any entire mask. -/
private def avoidsMasks {w : ℕ} (masks : List (BitVec w)) (x : BitVec w) : Bool :=
  masks.all (fun m => (x &&& m) != m)

/-- Search over the remaining low bits, pruning a branch once it contains a forbidden mask. -/
private def chordSearch {w : ℕ} (masks : List (BitVec w)) (bound : ℕ)
    (p : BitVec w) : ℕ → Bool
  | 0 => if avoidsMasks masks p then decide (p.cpop.toNat ≤ bound) else true
  | r+1 => if avoidsMasks masks p then
      chordSearch masks bound p r &&
        chordSearch masks bound (p ||| BitVec.twoPow w r) r
    else true

private theorem avoidsMasks_of_prefix {w : ℕ} {masks : List (BitVec w)} {p x : BitVec w}
    {r : ℕ} (hx : avoidsMasks masks x = true)
    (hp : ∀ i < w, p.getLsbD i = if r ≤ i then x.getLsbD i else false) :
    avoidsMasks masks p = true := by
  simp only [avoidsMasks, List.all_eq_true, bne_iff_ne] at hx ⊢
  intro m hm hmp
  apply hx m hm
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have hbit := congrArg (fun z : BitVec w => z.getLsbD i) hmp
  rw [BitVec.getLsbD_and, hp i hi] at hbit
  rw [BitVec.getLsbD_and]
  cases hb : m.getLsbD i
  · simp
  · simp only [hb, Bool.and_true] at hbit ⊢
    split at hbit <;> simp_all

private theorem chordSearch_sound {w : ℕ} (masks : List (BitVec w)) (bound : ℕ)
    (x : BitVec w) (hx : avoidsMasks masks x = true) :
    ∀ r ≤ w, ∀ p : BitVec w,
      (∀ i < w, p.getLsbD i = if r ≤ i then x.getLsbD i else false) →
      chordSearch masks bound p r = true → x.cpop.toNat ≤ bound := by
  intro r
  induction r with
  | zero =>
    intro _ p hp hs
    have he : p = x := BitVec.eq_of_getLsbD_eq_iff.mpr (fun i hi => by simpa using hp i hi)
    subst p
    simpa [chordSearch, hx] using hs
  | succ r ih =>
    intro hr p hp hs
    have hg := avoidsMasks_of_prefix hx hp
    simp only [chordSearch, hg, if_true, Bool.and_eq_true] at hs
    have hrw : r < w := by omega
    cases hxbit : x.getLsbD r with
    | false =>
      apply ih (by omega) p ?_ hs.1
      intro i hi
      by_cases he : i = r
      · subst i
        simp [hp r hrw, hxbit]
      · simp only [hp i hi, show r+1 ≤ i ↔ r ≤ i by omega]
    | true =>
      apply ih (by omega) (p ||| BitVec.twoPow w r) ?_ hs.2
      intro i hi
      rw [BitVec.getLsbD_or, BitVec.getLsbD_twoPow, hp i hi]
      by_cases he : i = r
      · subst i
        simp [hrw, hxbit]
      · simp [show r+1 ≤ i ↔ r ≤ i by omega, Ne.symm he]

private theorem chord_count_of_search {w : ℕ} (masks : List (BitVec w)) (bound : ℕ)
    (hs : chordSearch masks bound 0 w = true) (x : BitVec w) (hx : avoidsMasks masks x = true) :
    x.cpop.toNat ≤ bound :=
  chordSearch_sound masks bound x hx w le_rfl 0 (fun i hi => by simp [Nat.not_le_of_lt hi]) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem search_nine : chordSearch (patternsNine.map chordMask) 7 0
    (chordCandidates 9).length = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem search_ten : chordSearch (patternsTen.map chordMask) 5 0
    (chordCandidates 10).length = true := by decide +kernel

private theorem search_eleven : chordSearch (patternsEleven.map chordMask) 3 0
    (chordCandidates 11).length = true := by decide +kernel

private theorem search_twelve : chordSearch (patternsTwelve.map chordMask) 2 0
    (chordCandidates 12).length = true := by decide +kernel

private theorem small_cycle_edges {a : ℕ} (ha : 9 ≤ a) (ha' : a ≤ 12)
    (H : SimpleGraph (Fin a)) [DecidableRel H.Adj]
    (hbase : cycleGraph a ≤ H) (hshort : Shortest H a) :
    H.edgeFinset.card ≤ cycleLimit a := by
  have h := edges_le_chord_count (by omega) H hbase hshort
  interval_cases a
  · have hc := chord_count_of_search _ 7 search_nine (chordProfile H)
      (patterns_excluded H hbase hshort patternsNine (by decide +kernel))
    change H.edgeFinset.card ≤ 16
    omega
  · have hc := chord_count_of_search _ 5 search_ten (chordProfile H)
      (patterns_excluded H hbase hshort patternsTen (by decide +kernel))
    change H.edgeFinset.card ≤ 15
    omega
  · have hc := chord_count_of_search _ 3 search_eleven (chordProfile H)
      (patterns_excluded H hbase hshort patternsEleven (by decide +kernel))
    change H.edgeFinset.card ≤ 14
    omega
  · have hc := chord_count_of_search _ 2 search_twelve (chordProfile H)
      (patterns_excluded H hbase hshort patternsTwelve (by decide +kernel))
    change H.edgeFinset.card ≤ 14
    omega

private theorem cycle_inside_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {a : ℕ} (ha : 9 ≤ a)
    (f : (cycleGraph a).Copy G) (hf : cycleVerts f ⊆ S) (hS : ShortestOn G S a) :
    inside G (cycleVerts f) ≤ cycleLimit a := by
  classical
  let H := G.comap f
  let f' := liftCycle f (S := cycleVerts f) Subset.rfl
  have hsurj : Function.Surjective f' := by
    intro x
    obtain ⟨i,hi⟩ := (mem_cycleVerts f x.val).mp x.property
    exact ⟨i, Subtype.ext hi⟩
  let e : H ≃g G.induce (↑(cycleVerts f) : Set V) :=
    ⟨Equiv.ofBijective f' ⟨f'.injective,hsurj⟩, Iff.rfl⟩
  have he : H.edgeFinset.card = inside G (cycleVerts f) := e.card_edgeFinset_eq
  rw [← he]
  have hbase : cycleGraph a ≤ H := fun _ _ h => f.toHom.map_rel' h
  have hshort : Shortest H a := by
    intro k hk hka hc
    let hcopy : H.Copy (G.induce (↑S : Set V)) := ⟨⟨liftCycle f hf, fun h => h⟩, (liftCycle f hf).injective⟩
    exact hS k hk hka (cycleOn_iff.mpr ⟨hcopy.comp hc.some⟩)
  by_cases hs : a ≤ 12
  · exact small_cycle_edges ha hs H hbase hshort
  · have hh := chord_forbidden (by omega) H hbase hshort
    have he : H.edgeFinset.card ≤ (cycleGraph a).edgeFinset.card :=
      card_le_card (edgeFinset_mono hh)
    exact he.trans (by
      simpa [cycleLimit, show a ≠ 9 by omega, show a ≠ 10 by omega,
        show a ≠ 11 by omega, show a ≠ 12 by omega] using cycle_edges_le a (by omega))


private def cycleMatrix [DecidableRel G.Adj] {a b : ℕ}
    (f : (cycleGraph a).Copy G) (g : (cycleGraph b).Copy G) : Finset (Fin a × Fin b) :=
  univ.filter (fun p => G.Adj (f p.1) (g p.2))

private theorem cut_eq_matrix [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {a b : ℕ} (f : (cycleGraph a).Copy G) (g : (cycleGraph b).Copy G) :
    cutCount G (cycleVerts f) (cycleVerts g) = (cycleMatrix f g).card := by
  unfold cutCount cycleMatrix
  symm
  apply card_bij (fun p _ => (f p.1,g p.2))
  · intro p hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_cycleVerts f _).mpr ⟨p.1,rfl⟩,
      (mem_cycleVerts g _).mpr ⟨p.2,rfl⟩⟩,(mem_filter.mp hp).2⟩
  · intro p hp q hq h
    exact Prod.ext (f.injective (congrArg Prod.fst h)) (g.injective (congrArg Prod.snd h))
  · rintro ⟨u,v⟩ hp
    obtain ⟨huv,hedge⟩ := mem_filter.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨i,rfl⟩ := (mem_cycleVerts f u).mp hu
    obtain ⟨j,rfl⟩ := (mem_cycleVerts g v).mp hv
    exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hedge⟩,rfl⟩

private def apart {a b : ℕ} (X : Finset (Fin a × Fin b)) : Prop :=
  ∀ p ∈ X, ∀ q ∈ X, ∀ s t : ℕ,
    (s = (p.1-q.1).val ∨ s = (q.1-p.1).val) →
    (t = (p.2-q.2).val ∨ t = (q.2-p.2).val) →
    6 ≤ s+t → s+t+2 < a → False

private theorem matrix_apart [DecidableEq V] [DecidableRel G.Adj]
    {S : Finset V} {a b : ℕ} (ha : 9 ≤ a) (hab : a ≤ b)
    (f : (cycleGraph a).Copy G) (g : (cycleGraph b).Copy G)
    (hf : cycleVerts f ⊆ S) (hg : cycleVerts g ⊆ S \ cycleVerts f) (hS : ShortestOn G S a) :
    apart (cycleMatrix f g) := by
  let f' := liftCycle f hf
  let g' := liftCycle g (hg.trans sdiff_subset)
  have hd : ∀ i j, f' i ≠ g' j := by
    intro i j h
    have hh := (mem_sdiff.mp (hg ((mem_cycleVerts g _).mpr ⟨j,rfl⟩))).2
    exact hh ((mem_cycleVerts f _).mpr ⟨i,congrArg Subtype.val h⟩)
  intro p hp q hq s t hs ht hst hshort
  exact hS _ (by omega) hshort (cycleOn_iff.mpr (link_two_cycles (by omega) (by omega)
    f' g' hd (mem_filter.mp hp).2 (mem_filter.mp hq).2 hs.symm ht.symm (by omega)))

private theorem residues_nine :
    ∀ p q : Fin 9 × Fin 9,
      p.1.val % 3 = q.1.val % 3 → p.2.val % 3 = q.2.val % 3 → p ≠ q →
      ∃ s t : Fin 9,
        (s = p.1-q.1 ∨ s = q.1-p.1) ∧ (t = p.2-q.2 ∨ t = q.2-p.2) ∧
        s.val+t.val = 6 := by
  decide +kernel

private theorem nine_nine_matrix (X : Finset (Fin 9 × Fin 9)) (hX : apart X) :
    X.card ≤ 9 := by
  let r (p : Fin 9 × Fin 9) : Fin 3 × Fin 3 :=
    (⟨p.1.val % 3,Nat.mod_lt _ (by decide)⟩,⟨p.2.val % 3,Nat.mod_lt _ (by decide)⟩)
  have h : X.card ≤ (univ : Finset (Fin 3 × Fin 3)).card := by
    apply card_le_card_of_injOn r (fun _ _ => mem_univ _)
    intro p hp q hq he
    by_contra hn
    obtain ⟨s,t,hs,ht,hst⟩ := residues_nine p q
      (congrArg (fun z : Fin 3 × Fin 3 => z.1.val) he)
      (congrArg (fun z : Fin 3 × Fin 3 => z.2.val) he) hn
    exact hX p hp q hq s.val t.val (by simpa only [Fin.ext_iff] using hs)
      (by simpa only [Fin.ext_iff] using ht) (by omega) (by omega)
  simpa using h

private def clashes {a b : ℕ} (p q : Fin a × Fin b) : Prop :=
  ∃ s : Fin a, ∃ t : Fin b,
    (s = p.1-q.1 ∨ s = q.1-p.1) ∧ (t = p.2-q.2 ∨ t = q.2-p.2) ∧
    6 ≤ s.val+t.val ∧ s.val+t.val+2 < a

private instance {a b : ℕ} (p q : Fin a × Fin b) : Decidable (clashes p q) :=
  inferInstanceAs (Decidable (∃ (s : Fin a) (t : Fin b),
    (s = p.1-q.1 ∨ s = q.1-p.1) ∧ (t = p.2-q.2 ∨ t = q.2-p.2) ∧
    6 ≤ s.val+t.val ∧ s.val+t.val+2 < a))

private theorem translates_bound {a b : ℕ} [NeZero a] [NeZero b]
    (X Q : Finset (Fin a × Fin b)) (hX : apart X)
    (hQ : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → clashes p q) :
    X.card * Q.card ≤ a*b := by
  have hh : (X ×ˢ Q).card ≤ (univ : Finset (Fin a × Fin b)).card := by
    refine card_le_card_of_injOn (fun p => p.1-p.2) (fun _ _ => mem_univ _) ?_
    intro u hu v hv he
    change u.1 - u.2 = v.1 - v.2 at he
    obtain ⟨huX,huQ⟩ := mem_product.mp hu
    obtain ⟨hvX,hvQ⟩ := mem_product.mp hv
    have hh : u.1 - v.1 = u.2 - v.2 := by
      calc
        u.1 - v.1 = (u.1 - u.2) + u.2 - v.1 := by abel
        _ = (v.1 - v.2) + u.2 - v.1 := by rw [he]
        _ = u.2 - v.2 := by abel
    have hf := congrArg Prod.fst hh
    have hg := congrArg Prod.snd hh
    have hh' : v.1 - u.1 = v.2 - u.2 := by simpa only [neg_sub] using congrArg Neg.neg hh
    have hf' := congrArg Prod.fst hh'
    have hg' := congrArg Prod.snd hh'
    simp only [Prod.fst_sub, Prod.snd_sub] at hf hg
    simp only [Prod.fst_sub, Prod.snd_sub] at hf' hg'
    by_cases h : u.2 = v.2
    · refine Prod.ext ?_ h
      have he' : u.1 - v.2 = v.1 - v.2 := by simpa only [h] using he
      simpa only [sub_add_cancel] using congrArg (fun x => x + v.2) he'
    · obtain ⟨s,t,hs,ht,hst,hsa⟩ := hQ _ huQ _ hvQ h
      have hs' : s = u.1.1-v.1.1 ∨ s = v.1.1-u.1.1 := by rw [hf,hf']; exact hs
      have ht' : t = u.1.2-v.1.2 ∨ t = v.1.2-u.1.2 := by rw [hg,hg']; exact ht
      exact (hX _ huX _ hvX s.val t.val
        (hs'.imp (congrArg Fin.val) (congrArg Fin.val))
        (ht'.imp (congrArg Fin.val) (congrArg Fin.val)) hst hsa).elim
  simpa using hh

private def boxNineTen : Finset (Fin 9 × Fin 10) := {(0,0),(0,4),(3,7),(4,2)}
private def boxNineEleven : Finset (Fin 9 × Fin 11) := {(0,0),(0,5),(3,8),(6,8)}
private def boxNineTwelve : Finset (Fin 9 × Fin 12) := {(0,0),(0,6),(3,3),(3,9)}
private def boxTenTen : Finset (Fin 10 × Fin 10) := {(0,0),(0,3),(0,6),(3,0),(3,3)}

private theorem exceptional_matrices {a b : ℕ}
    (X : Finset (Fin a × Fin b)) (hX : apart X)
    (hcases : (a = 9 ∧ (b = 10 ∨ b = 11 ∨ b = 12)) ∨ (a = 10 ∧ b = 10)) :
    X.card ≤ pairLimit a b := by
  rcases hcases with ⟨rfl,rfl | rfl | rfl⟩ | ⟨rfl,rfl⟩
  · have hh := translates_bound X boxNineTen hX (by decide +kernel)
    change X.card ≤ 22
    have hc : boxNineTen.card = 4 := by decide
    rw [hc] at hh
    omega
  · have hh := translates_bound X boxNineEleven hX (by decide +kernel)
    change X.card ≤ 24
    have hc : boxNineEleven.card = 4 := by decide
    rw [hc] at hh
    omega
  · have hh := translates_bound X boxNineTwelve hX (by decide +kernel)
    change X.card ≤ 32
    have hc : boxNineTwelve.card = 4 := by decide
    rw [hc] at hh
    omega
  · have hh := translates_bound X boxTenTen hX (by decide +kernel)
    change X.card ≤ 21
    have hc : boxTenTen.card = 5 := by decide
    rw [hc] at hh
    omega


private theorem pair_cut_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {a b : ℕ} (ha : 9 ≤ a) (hab : a ≤ b)
    (f : (cycleGraph a).Copy G) (g : (cycleGraph b).Copy G)
    (hf : cycleVerts f ⊆ S) (hg : cycleVerts g ⊆ S \ cycleVerts f)
    (hS : ShortestOn G S a) :
    cutCount G (cycleVerts f) (cycleVerts g) ≤ pairLimit a b := by
  by_cases hn : a = 9 ∧ b = 9
  · obtain ⟨rfl,rfl⟩ := hn
    rw [cut_eq_matrix]
    change (cycleMatrix f g).card ≤ 9
    exact nine_nine_matrix _ (matrix_apart ha hab f g hf hg hS)
  by_cases hc : (a = 9 ∧ (b = 10 ∨ b = 11 ∨ b = 12)) ∨ (a = 10 ∧ b = 10)
  · rw [cut_eq_matrix]
    exact exceptional_matrices _ (matrix_apart ha hab f g hf hg hS) hc
  · have hh := cycle_cut_bound G ha f hf hS hg
    rw [card_cycleVerts] at hh
    simpa [pairLimit, hn, show ¬ (a = 9 ∧ b = 10) by tauto,
      show ¬ (a = 9 ∧ b = 11) by tauto, show ¬ (a = 9 ∧ b = 12) by tauto,
      show ¬ (a = 10 ∧ b = 10) by tauto] using hh

private def closeSet {n : ℕ} (X Y : Finset (Fin n)) : Finset (Fin 5) :=
  univ.filter (fun d => ∃ i ∈ X, ∃ j ∈ Y, d.val = (i-j).val ∨ d.val = (j-i).val)

private def triplesNine : Fin 27 → Finset (Fin 9) :=
  ![{0, 1, 2},
    {0, 1, 5},
    {0, 1, 8},
    {0, 2, 4},
    {0, 2, 7},
    {0, 4, 5},
    {0, 4, 8},
    {0, 5, 7},
    {0, 7, 8},
    {1, 2, 3},
    {1, 2, 6},
    {1, 3, 5},
    {1, 3, 8},
    {1, 5, 6},
    {1, 6, 8},
    {2, 3, 4},
    {2, 3, 7},
    {2, 4, 6},
    {2, 6, 7},
    {3, 4, 5},
    {3, 4, 8},
    {3, 5, 7},
    {3, 7, 8},
    {4, 5, 6},
    {4, 6, 8},
    {5, 6, 7},
    {6, 7, 8}]

private theorem nine_triple_class :
    ∀ X : Finset (Fin 9), X.card = 3 → fitsCycle X → ∃ j, X = triplesNine j := by
  decide +kernel

private theorem close_nine_table :
    ∀ i j : Fin 27, 3 ≤ (closeSet (triplesNine i) (triplesNine j)).card := by
  decide +kernel

private def tripleTen (i : Fin 10) : Finset (Fin 10) := {i, i+1, i+2}

private theorem ten_triple_class :
    ∀ X : Finset (Fin 10), X.card = 3 → fitsCycle X → ∃ j, X = tripleTen j := by
  decide +kernel

private theorem close_ten_table :
    ∀ i j : Fin 10, j ≠ i+5 → 3 ≤ (closeSet (tripleTen i) (tripleTen j)).card := by
  decide +kernel

private theorem ten_profiles {n : ℕ} (hn : n = 10) (X Y Z : Finset (Fin n))
    (hx : X.card = 3) (hy : Y.card = 3) (hz : Z.card = 3)
    (hX : fitsCycle X) (hY : fitsCycle Y) (hZ : fitsCycle Z) :
    ∃ i j k : Fin 10, (j ≠ i+5 → 3 ≤ (closeSet X Y).card) ∧
      (k ≠ i+5 → 3 ≤ (closeSet X Z).card) ∧
      (k ≠ j+5 → 3 ≤ (closeSet Y Z).card) := by
  subst n
  obtain ⟨i,rfl⟩ := ten_triple_class X hx hX
  obtain ⟨j,rfl⟩ := ten_triple_class Y hy hY
  obtain ⟨k,rfl⟩ := ten_triple_class Z hz hZ
  exact ⟨i,j,k,close_ten_table i j,close_ten_table i k,close_ten_table j k⟩

private theorem close_nine {X Y : Finset (Fin 9)} (hx3 : X.card = 3) (hy3 : Y.card = 3)
    (hx : fitsCycle X) (hy : fitsCycle Y) : 3 ≤ (closeSet X Y).card := by
  obtain ⟨i,rfl⟩ := nine_triple_class X hx3 hx
  obtain ⟨j,rfl⟩ := nine_triple_class Y hy3 hy
  exact close_nine_table i j

private theorem complementary_offsets {X Y : Finset (Fin 5)}
    (hx : 3 ≤ X.card) (hy : 3 ≤ Y.card) :
    ∃ i ∈ X, ∃ j ∈ Y, i.val + j.val = 4 := by
  let e : Fin 5 ↪ Fin 5 := ⟨fun j => ⟨4-j.val,by omega⟩, by
    intro i j h
    have hh := congrArg Fin.val h
    change 4-i.val = 4-j.val at hh
    exact Fin.ext (by omega)⟩
  let Z := Y.map e
  have hc : Z.card = Y.card := card_map _
  have hb : (X ∪ Z).card ≤ 5 := by simpa using card_le_univ (X ∪ Z)
  have he := card_union_add_card_inter X Z
  have hh : 0 < (X ∩ Z).card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp hh
  obtain ⟨hiX,hiZ⟩ := mem_inter.mp hi
  obtain ⟨j,hj,hij⟩ := mem_map.mp hiZ
  refine ⟨i,hiX,j,hj,?_⟩
  have h : i.val = 4 - j.val := by rw [← hij]; rfl
  omega

private theorem joined_arcs {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (f : (cycleGraph a).Copy G) (g : (cycleGraph b).Copy G)
    (hfg : ∀ i j, f i ≠ g j) {x y : V} (hxy : x ≠ y)
    (hfx : ∀ i, f i ≠ x) (hfy : ∀ i, f i ≠ y)
    (hgx : ∀ j, g j ≠ x) (hgy : ∀ j, g j ≠ y)
    {i i' : Fin a} {j j' : Fin b}
    (hix : G.Adj (f i) x) (hiy : G.Adj (f i') y)
    (hjx : G.Adj (g j) x) (hjy : G.Adj (g j') y)
    {s t : ℕ} (hs : s = (i'-i).val ∨ s = (i-i').val)
    (ht : t = (j'-j).val ∨ t = (j-j').val) (hst : s+t = 4) :
    cycleGraph 8 ⊑ G := by
  obtain ⟨P,hP,hpc,hph,hpl,hpn,hPv⟩ := ring_path ha f i i' s hs
  obtain ⟨Q,hQ,hqc,hqh,hql,hqn,hQv⟩ := ring_path hb g j' j t ht.symm
  have hnP : (P ++ [y]).Nodup := by
    refine List.nodup_append.mpr ⟨hP,by simp,?_⟩
    intro u hu v hv
    have e : v = y := by simpa using hv
    subst v
    obtain ⟨k,hk⟩ := hPv u hu
    exact fun h => hfy k (hk.trans h)
  have hnQ : (Q ++ [x]).Nodup := by
    refine List.nodup_append.mpr ⟨hQ,by simp,?_⟩
    intro u hu v hv
    have e : v = x := by simpa using hv
    subst v
    obtain ⟨k,hk⟩ := hQv u hu
    exact fun h => hgx k (hk.trans h)
  have hd : (P ++ [y]).Disjoint (Q ++ [x]) := by
    intro z hz hz'
    rcases List.mem_append.mp hz with hp | hp <;> rcases List.mem_append.mp hz' with hq | hq
    · obtain ⟨u,hu⟩ := hPv z hp
      obtain ⟨v,hv⟩ := hQv z hq
      exact hfg u v (hu.trans hv.symm)
    · have e : z = x := by simpa using hq
      obtain ⟨u,hu⟩ := hPv z hp
      exact hfx u (hu.trans e)
    · have e : z = y := by simpa using hp
      obtain ⟨v,hv⟩ := hQv z hq
      exact hgy v (hv.trans e)
    · exact hxy ((by simpa using hq : z = x).symm.trans (by simpa using hp))
  have hpc' := chain_append hpc (List.isChain_singleton y) hpl rfl hiy
  have hqc' := chain_append hqc (List.isChain_singleton x) hql rfl hjx
  have hneP : P ≠ [] := by intro e; simp [e] at hph
  have hneQ : Q ≠ [] := by intro e; simp [e] at hqh
  have hph' : (P ++ [y]).head? = some (f i) := by
    rw [List.head?_append_of_ne_nil P hneP, hph]
  have hqh' : (Q ++ [x]).head? = some (g j') := by
    rw [List.head?_append_of_ne_nil Q hneQ, hqh]
  have hh : (P ++ [y]).length + (Q ++ [x]).length = 8 := by
    simp only [List.length_append, List.length_singleton]
    omega
  have hc := cycle_of_two_paths hnP hnQ hd hpc' hqc' hph'
    (by simp : (P ++ [y]).getLast? = some y) hqh'
    (by simp : (Q ++ [x]).getLast? = some x) hjy.symm hix.symm (by omega)
  rwa [hh] at hc

private theorem attachments_incompatible [DecidableEq V] [DecidableRel G.Adj] {a b : ℕ}
    (ha : 9 ≤ a) (hb : 9 ≤ b) (f : (cycleGraph a).Copy G) (g : (cycleGraph b).Copy G)
    (hfg : Disjoint (cycleVerts f) (cycleVerts g)) (hfree : ¬ cycleGraph 8 ⊑ G)
    {x y : V} (hxy : x ≠ y)
    (hfx : x ∉ cycleVerts f) (hfy : y ∉ cycleVerts f)
    (hgx : x ∉ cycleVerts g) (hgy : y ∉ cycleVerts g)
    (hx : 3 ≤ (closeSet (univ.filter fun i => G.Adj (f i) x)
      (univ.filter fun i => G.Adj (f i) y)).card)
    (hy : 3 ≤ (closeSet (univ.filter fun i => G.Adj (g i) x)
      (univ.filter fun i => G.Adj (g i) y)).card) : False := by
  obtain ⟨s,hs,t,ht,hst⟩ := complementary_offsets hx hy
  obtain ⟨i,hi,i',hi',hss⟩ := (mem_filter.mp hs).2
  obtain ⟨j,hj,j',hj',htt⟩ := (mem_filter.mp ht).2
  exact hfree (joined_arcs (by omega) (by omega) f g
    (fun u v he => (disjoint_left.mp hfg) ((mem_cycleVerts f _).mpr ⟨u,rfl⟩)
      ((mem_cycleVerts g _).mpr ⟨v,he.symm⟩)) hxy
    (fun u e => hfx ((mem_cycleVerts f _).mpr ⟨u,e⟩))
    (fun u e => hfy ((mem_cycleVerts f _).mpr ⟨u,e⟩))
    (fun u e => hgx ((mem_cycleVerts g _).mpr ⟨u,e⟩))
    (fun u e => hgy ((mem_cycleVerts g _).mpr ⟨u,e⟩))
    (mem_filter.mp hi).2 (mem_filter.mp hi').2 (mem_filter.mp hj).2 (mem_filter.mp hj').2
    hss.symm htt.symm hst)


private theorem double_cut_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S T : Finset V} {a b : ℕ} (ha : 9 ≤ a) (hab : a ≤ b)
    (f : (cycleGraph a).Copy G) (g : (cycleGraph b).Copy G)
    (hf : cycleVerts f ⊆ S) (hg : cycleVerts g ⊆ S \ cycleVerts f)
    (hS : ShortestOn G S a) (hS' : ShortestOn G (S \ cycleVerts f) b)
    (ht : T ⊆ (S \ cycleVerts f) \ cycleVerts g) (hfree : ¬ cycleGraph 8 ⊑ G) :
    cutCount G (cycleVerts f) T + cutCount G (cycleVerts g) T ≤
      exteriorLimit a b T.card := by
  classical
  let F (x : V) := (univ.filter fun i => G.Adj (f i) x)
  let J (x : V) := (univ.filter fun i => G.Adj (g i) x)
  let D := T.filter fun x => (F x).card = 3 ∧ (J x).card = 3
  have hfR {x : V} (hx : x ∈ T) : x ∈ S \ cycleVerts f := sdiff_subset (ht hx)
  have hgR {x : V} (hx : x ∈ T) : x ∈ (S \ cycleVerts f) \ cycleVerts g := ht hx
  have hdis : Disjoint (cycleVerts f) (cycleVerts g) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hg hy)).2 hx
  have ffit {x : V} (hx : x ∈ T) : fitsCycle (F x) := neighbor_fits ha f hf hS (hfR hx)
  have jfit {x : V} (hx : x ∈ T) : fitsCycle (J x) :=
    neighbor_fits (ha.trans hab) g hg hS' (hgR hx)
  have hsum : cutCount G (cycleVerts f) T + cutCount G (cycleVerts g) T =
      ∑ x ∈ T, ((F x).card + (J x).card) := by
    simp only [cutCount_eq_sum, sum_add_distrib, neighbor_count_eq, F, J]
  have hsmall : cutCount G (cycleVerts f) T + cutCount G (cycleVerts g) T ≤
      5 * T.card + D.card := by
    rw [hsum]
    calc
      _ ≤ ∑ x ∈ T, (5 + if (F x).card = 3 ∧ (J x).card = 3 then 1 else 0) := by
        apply sum_le_sum
        intro x hx
        have h1 := fits_le_three ha (ffit hx)
        have h2 := fits_le_three (ha.trans hab) (jfit hx)
        split_ifs with h
        · omega
        · simp only [not_and_or] at h
          omega
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp [D, Nat.mul_comm]
  have incompatible {x y : V} (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y)
      (hx' : 3 ≤ (closeSet (F x) (F y)).card)
      (hy' : 3 ≤ (closeSet (J x) (J y)).card) : False :=
    attachments_incompatible ha (ha.trans hab) f g hdis hfree hne
      (mem_sdiff.mp (hfR hx)).2 (mem_sdiff.mp (hfR hy)).2
      (mem_sdiff.mp (hgR hx)).2 (mem_sdiff.mp (hgR hy)).2 hx' hy'
  by_cases hn : a = 9 ∧ b = 9
  · have hbnd : D.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      by_contra hne
      obtain ⟨hxT,hxF,hxJ⟩ := mem_filter.mp hx
      obtain ⟨hyT,hyF,hyJ⟩ := mem_filter.mp hy
      have c₁ : 3 ≤ (closeSet (F x) (F y)).card := by
        cases hn.1
        exact close_nine hxF hyF (ffit hxT) (ffit hyT)
      have c₂ : 3 ≤ (closeSet (J x) (J y)).card := by
        cases hn.2
        exact close_nine hxJ hyJ (jfit hxT) (jfit hyT)
      exact incompatible hxT hyT hne c₁ c₂
    simpa [exteriorLimit, hn] using (show
      cutCount G (cycleVerts f) T + cutCount G (cycleVerts g) T ≤ 5*T.card+1 by omega)
  by_cases htens : a = 9 ∧ b = 10
  · have hbnd : D.card ≤ 2 := by
      by_cases he : D.Nonempty
      · obtain ⟨x,hx⟩ := he
        have hc : (D.erase x).card ≤ 1 := by
          apply card_le_one.mpr
          intro y hy z hz
          by_contra hyz
          obtain ⟨hyx,hyD⟩ := mem_erase.mp hy
          obtain ⟨hzx,hzD⟩ := mem_erase.mp hz
          obtain ⟨hxT,hxF,hxJ⟩ := mem_filter.mp hx
          obtain ⟨hyT,hyF,hyJ⟩ := mem_filter.mp hyD
          obtain ⟨hzT,hzF,hzJ⟩ := mem_filter.mp hzD
          have redProfile : ∀ u ∈ D, ∀ v ∈ D, 3 ≤ (closeSet (F u) (F v)).card := by
            intro u hu v hv
            cases htens.1
            exact close_nine (mem_filter.mp hu).2.1 (mem_filter.mp hv).2.1
              (ffit (mem_filter.mp hu).1) (ffit (mem_filter.mp hv).1)
          have hprofXY := redProfile x hx y hyD
          have hprofXZ := redProfile x hx z hzD
          have hprofYZ := redProfile y hyD z hzD
          obtain ⟨i,j,k,hij,hik,hjk⟩ := ten_profiles htens.2 (J x) (J y) (J z)
            hxJ hyJ hzJ (jfit hxT) (jfit hyT) (jfit hzT)
          have ej : j = i + 5 := by
            by_contra hn
            exact incompatible hxT hyT hyx.symm hprofXY (hij hn)
          have ek : k = i + 5 := by
            by_contra hn
            exact incompatible hxT hzT hzx.symm hprofXZ (hik hn)
          apply incompatible hyT hzT hyz hprofYZ
          exact hjk (by rw [ej,ek]; exact (by decide : ∀ i : Fin 10, i ≠ i+5) _)
        have hs := card_erase_add_one hx
        omega
      · simp [not_nonempty_iff_eq_empty.mp he]
    simpa [exteriorLimit, hn, htens] using (show
      cutCount G (cycleVerts f) T + cutCount G (cycleVerts g) T ≤ 5*T.card+2 by omega)
  · have h1 := cycle_cut_bound G ha f hf hS (T := T) (fun _ hx => hfR hx)
    have h2 := cycle_cut_bound G (ha.trans hab) g hg hS' ht
    simpa [exteriorLimit, hn, htens] using (show
      cutCount G (cycleVerts f) T + cutCount G (cycleVerts g) T ≤ 6*T.card by omega)


private theorem cut_singleton_degree [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (T : Finset V) (x : (↑T : Set V)) :
    cutCount G {x.val} (T \ {x.val}) ≤ (G.induce (↑T : Set V)).degree x := by
  let H := G.induce (↑T : Set V)
  let e : (↑T : Set V) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let Y := (H.neighborFinset x).map e
  have hc : Y.card = H.degree x := by simp [Y,card_neighborFinset_eq_degree]
  rw [cutCount_eq_sum]
  have hsum : ∑ t ∈ T \ {x.val}, (if G.Adj x.val t then 1 else 0) ≤ H.degree x := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← hc]
    apply card_le_card
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_filter.mp hy
    refine mem_map.mpr ⟨⟨y,sdiff_subset hy⟩,?_,rfl⟩
    exact (mem_neighborFinset H x _).mpr hxy
  have he : ∀ t ∈ T \ {x.val}, (({x.val} : Finset V).filter fun s => G.Adj s t).card =
      (if G.Adj x.val t then 1 else 0) := by
    intro t _
    by_cases h : G.Adj x.val t <;> simp [Finset.filter_singleton, h]
  rw [sum_congr rfl he]
  exact hsum

private theorem retain_attached [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (T D : Finset V) (b : V) (hc : ∀ z ∈ D, ∀ w ∈ T, G.Adj z w → w ∈ insert b D) :
    inside G T ≤ inside G (T \ D) + inside G (insert b D) := by
  unfold inside
  rw [← G.card_filter_edgeFinset_toFinset_subset, ← G.card_filter_edgeFinset_toFinset_subset,
    ← G.card_filter_edgeFinset_toFinset_subset]
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨hedge,hm⟩ := mem_filter.mp he
    have hvv : G.Adj u v := by simpa using hedge
    simp only [Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff] at hm
    by_cases hu : u ∈ D
    · exact mem_union_right _ (mem_filter.mpr ⟨hedge,by
        simp only [Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff]
        exact ⟨mem_insert_of_mem hu,hc u hu v hm.2 hvv⟩⟩)
    by_cases hv : v ∈ D
    · exact mem_union_right _ (mem_filter.mpr ⟨hedge,by
        simp only [Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff]
        exact ⟨hc v hv u hm.1 hvv.symm,mem_insert_of_mem hv⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hedge,by
        simp only [Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff]
        exact ⟨mem_sdiff.mpr ⟨hm.1,hu⟩,mem_sdiff.mpr ⟨hm.2,hv⟩⟩⟩)

private def avoidsOffset (d : ℕ) (X Y : Finset (Fin 9)) : Prop :=
  ∀ i ∈ X, ∀ j ∈ Y, (j-i).val ≠ d ∧ (i-j).val ≠ d

private instance (d : ℕ) (X Y : Finset (Fin 9)) : Decidable (avoidsOffset d X Y) :=
  inferInstanceAs (Decidable (∀ i ∈ X, ∀ j ∈ Y, (j-i).val ≠ d ∧ (i-j).val ≠ d))

private theorem avoidsOffset_symm {d : ℕ} {X Y : Finset (Fin 9)}
    (h : avoidsOffset d X Y) : avoidsOffset d Y X :=
  fun j hj i hi => (h i hi j hj).symm

private theorem triples_at_offset_three :
    ∀ i j : Fin 27, avoidsOffset 3 (triplesNine i) (triplesNine j) → i = j := by
  decide +kernel

private theorem triples_at_offsets_two_five :
    ∀ i j : Fin 27, avoidsOffset 2 (triplesNine i) (triplesNine j) →
      ¬ avoidsOffset 5 (triplesNine i) (triplesNine j) := by
  decide +kernel

/-- Two full profiles at distance three coincide. A third full profile cannot
avoid both offsets two and five from their common profile. -/
private theorem three_profiles_cost (X Y Z : Finset (Fin 9))
    (hX : fitsCycle X) (hY : fitsCycle Y) (hZ : fitsCycle Z)
    (hXY : avoidsOffset 3 X Y) (hXZ : avoidsOffset 2 X Z) (hYZ : avoidsOffset 5 Y Z) :
    X.card + Y.card + Z.card ≤ 8 := by
  have hx := small_fits_nine X hX
  have hy := small_fits_nine Y hY
  have hz := small_fits_nine Z hZ
  by_contra! h
  obtain ⟨i,rfl⟩ := nine_triple_class X (by omega) hX
  obtain ⟨j,rfl⟩ := nine_triple_class Y (by omega) hY
  obtain ⟨k,rfl⟩ := nine_triple_class Z (by omega) hZ
  have he := triples_at_offset_three i j hXY
  subst j
  exact triples_at_offsets_two_five i k hXZ hYZ

private theorem path_segment {n : ℕ} (w : Fin n ↪ V)
    (hstep : ∀ t : ℕ, ∀ ht : t+1 < n,
      G.Adj (w ⟨t,by omega⟩) (w ⟨t+1,ht⟩))
    (i j : Fin n) (hij : i.val ≤ j.val) :
    ∃ P : List V, P.Nodup ∧ P.IsChain G.Adj ∧ P.head? = some (w i) ∧
      P.getLast? = some (w j) ∧ P.length = j.val-i.val+1 ∧ ∀ x ∈ P, ∃ k, w k = x := by
  have hj := j.isLt
  let r (k : Fin (j.val-i.val+1)) : Fin n := ⟨i.val+k.val, by have := k.isLt; omega⟩
  let P := List.ofFn (fun k => w (r k))
  have hinj : Function.Injective r := by
    intro a b h
    have he := congrArg Fin.val h
    change i.val+a.val = i.val+b.val at he
    exact Fin.ext (by omega)
  have hnon : P ≠ [] := by simp [P]
  refine ⟨P, List.nodup_ofFn_ofInjective (w.injective.comp hinj), ?_, ?_, ?_,
    List.length_ofFn, ?_⟩
  · apply List.isChain_ofFn.mpr
    intro t ht
    exact hstep (i.val+t) (by omega)
  · unfold P
    rw [List.ofFn_succ]
    simp [r]
  · rw [List.getLast?_eq_some_getLast hnon]
    refine congrArg some ((List.getLast_ofFn_succ _).trans ?_)
    congr 1
    exact Fin.ext (by change i.val+(j.val-i.val) = j.val; omega)
  · intro x hx
    obtain ⟨k,hk⟩ := List.mem_ofFn.mp hx
    exact ⟨r k,hk⟩

private theorem ring_and_path_conflict {P : List V} (f : (cycleGraph 9).Copy G)
    (hfree : ¬ cycleGraph 8 ⊑ G) (hP : P.Nodup) (hch : P.IsChain G.Adj)
    (hdisj : ∀ a ∈ P, ∀ t, f t ≠ a) {x y : V}
    (hx : P.head? = some x) (hy : P.getLast? = some y)
    {i j : Fin 9} (hi : G.Adj (f i) x) (hj : G.Adj (f j) y)
    {d : ℕ} (hd : d = (j-i).val ∨ d = (i-j).val) (hlen : P.length + (d+1) = 8) : False := by
  obtain ⟨Q,hQ,hqc,hqh,hql,hQlen,hmem⟩ := ring_path (by decide : 2 ≤ 9) f j i d hd.symm
  have hPQ : P.Disjoint Q := by
    intro a ha hb
    obtain ⟨t,ht⟩ := hmem a hb
    exact hdisj a ha t ht
  have he : P.length + Q.length = 8 := by omega
  exact hfree (he ▸ cycle_of_two_paths hP hQ hPQ hch hqc hx hy hqh hql hj.symm hi (by omega))

private theorem inside_le_choose_two [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : Finset V) : inside G C ≤ C.card.choose 2 := by
  have h := (G.induce (↑C : Set V)).card_edgeFinset_le_card_choose_two
  simpa only [inside, Fintype.card_eq_nat_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] using h

private theorem complete_of_inside_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : Finset V) (h : inside G C = C.card.choose 2) :
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y := by
  let H := G.induce (↑C : Set V)
  have ht := card_edgeFinset_top_eq_card_choose_two (V := (↑C : Set V))
  simp only [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at ht
  have heq : H.edgeFinset = (⊤ : SimpleGraph (↑C : Set V)).edgeFinset :=
    eq_of_subset_of_card_le (edgeFinset_mono le_top) (by rw [ht]; exact h.ge)
  have hle : (⊤ : SimpleGraph (↑C : Set V)) ≤ H := edgeFinset_subset_edgeFinset.mp heq.ge
  intro x hx y hy hxy
  have hadj : (⊤ : SimpleGraph (↑C : Set V)).Adj ⟨x,hx⟩ ⟨y,hy⟩ :=
    (top_adj _ _).mpr (fun he => hxy (congrArg Subtype.val he))
  exact hle hadj

private theorem clique_path [DecidableEq V] (C : Finset V)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) (m : ℕ) (hm : m+2 ≤ C.card) :
    ∃ P : List V, P.Nodup ∧ P.IsChain G.Adj ∧ P.head? = some x ∧ P.getLast? = some y ∧
      P.length = m+2 ∧ ∀ z ∈ P, z ∈ C := by
  have hye : y ∈ C.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
  have hc : ((C.erase x).erase y).card + 2 = C.card := by
    have h₁ := card_erase_add_one hx
    have h₂ := card_erase_add_one hye
    omega
  obtain ⟨D,hD,hDc⟩ := exists_subset_card_eq (s := (C.erase x).erase y) (n := m) (by omega)
  have hxD : x ∉ D := fun h => notMem_erase _ _ (mem_of_mem_erase (hD h))
  have hyD : y ∉ D := fun h => notMem_erase _ _ (hD h)
  let P := x :: (D.toList ++ [y])
  have hP : P.Nodup := by
    simp [P, List.nodup_append, hxy, hxD, hyD, Finset.nodup_toList]
  have hPC : ∀ z ∈ P, z ∈ C := by
    intro z hz
    simp only [P, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, mem_toList] at hz
    rcases hz with rfl | hz | rfl
    · exact hx
    · exact mem_of_mem_erase (mem_of_mem_erase (hD hz))
    · exact hy
  have hchain : P.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    exact hC _ (hPC _ (List.getElem_mem (by omega))) _ (hPC _ (List.getElem_mem hi))
      (fun he => by have := hP.getElem_inj_iff.mp he; omega)
  refine ⟨P,hP,hchain,rfl,?_,?_,hPC⟩
  · simp [P, List.getLast?_cons_of_ne_nil]
  · simp [P, hDc]

private theorem six_vertex_attachment_cost [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {S : Finset V} (f : (cycleGraph 9).Copy G) (hf : cycleVerts f ⊆ S)
    (hS : ShortestOn G S 9) (hfree : ¬ cycleGraph 8 ⊑ G) {L : List V} (hL : L.Nodup)
    (hchain : L.IsChain G.Adj) (hsize : L.length = 6)
    (hsub : L.toFinset ⊆ S \ cycleVerts f)
    {b : V} (hb : b ∈ S \ cycleVerts f) (hbn : b ∉ L.toFinset) :
    inside G (insert b L.toFinset) + cutCount G (cycleVerts f) L.toFinset ≤ 36 := by
  classical
  let w : Fin 6 ↪ V := ⟨fun i => L.get (Fin.cast hsize.symm i),
    hL.injective_get.comp (Fin.cast_injective _)⟩
  have hw (i : Fin 6) : w i ∈ L.toFinset := List.mem_toFinset.mpr (List.get_mem _ _)
  have hstep : ∀ t : ℕ, ∀ ht : t+1 < 6,
      G.Adj (w ⟨t,by omega⟩) (w ⟨t+1,ht⟩) := by
    intro t ht
    exact List.isChain_iff_getElem.mp hchain t (by omega)
  have he : L.toFinset = imageVerts w := by
    apply eq_of_subset_of_card_le _ (by rw [size_imageVerts, List.toFinset_card_of_nodup hL, hsize])
    intro x hx
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
    exact (mem_imageVerts w x).mpr ⟨Fin.cast hsize k, by simpa [w] using hk⟩
  let F (i : Fin 6) := univ.filter (fun t => G.Adj (f t) (w i))
  have hFit (i : Fin 6) : fitsCycle (F i) := neighbor_fits (by decide) f hf hS (hsub (hw i))
  have havoid (i j : Fin 6) (hij : i.val ≤ j.val) :
      avoidsOffset (6-(j.val-i.val)) (F i) (F j) := by
    obtain ⟨P,hP,hch,hhead,hlast,hlen,hmem⟩ := path_segment w hstep i j hij
    have hdis : ∀ a ∈ P, ∀ t, f t ≠ a := by
      intro a ha t ht
      obtain ⟨k,rfl⟩ := hmem a ha
      exact (mem_sdiff.mp (hsub (hw k))).2 ((mem_cycleVerts f _).mpr ⟨t,ht⟩)
    intro x hx y hy
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    have hlen' : P.length + ((6-(j.val-i.val))+1) = 8 := by omega
    exact ⟨fun h => ring_and_path_conflict f hfree hP hch hdis hhead hlast hx' hy'
      (Or.inl h.symm) hlen', fun h => ring_and_path_conflict f hfree hP hch hdis hhead hlast hx' hy'
      (Or.inr h.symm) hlen'⟩
  have hfirst := three_profiles_cost (F 0) (F 3) (F 4) (hFit 0) (hFit 3) (hFit 4)
    (havoid 0 3 (by decide)) (havoid 0 4 (by decide)) (havoid 3 4 (by decide))
  have hsecond := three_profiles_cost (F 5) (F 2) (F 1) (hFit 5) (hFit 2) (hFit 1)
    (avoidsOffset_symm (havoid 2 5 (by decide))) (avoidsOffset_symm (havoid 1 5 (by decide)))
    (avoidsOffset_symm (havoid 1 2 (by decide)))
  have hsum : cutCount G (cycleVerts f) L.toFinset =
      (F 0).card + (F 1).card + (F 2).card + (F 3).card + (F 4).card + (F 5).card := by
    rw [cutCount_eq_sum, he]
    simp only [imageVerts, sum_map, neighbor_count_eq]
    change (∑ i : Fin 6, (F i).card) = _
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (F 0).card + ((F 1).card + ((F 2).card + ((F 3).card + ((F 4).card + (F 5).card)))) = _
    omega
  let C := insert b L.toFinset
  have hCc : C.card = 7 := by
    simp [C, card_insert_of_notMem hbn, List.toFinset_card_of_nodup hL, hsize]
  have hCs : C ⊆ S \ cycleVerts f := insert_subset hb hsub
  have hc := inside_le_choose_two (G := G) C
  rw [hCc] at hc
  change inside G C ≤ 21 at hc
  change inside G C + _ ≤ 36
  by_cases h21 : inside G C = 21
  · have hcomp := complete_of_inside_eq (G := G) C (by rw [hCc]; exact h21)
    have hbound (i : Fin 6) := small_fits_nine (F i) (hFit i)
    by_contra! hbad
    have hsum01 : 3 < (F 0).card + (F 1).card := by
      have := hbound 2
      have := hbound 3
      have := hbound 4
      have := hbound 5
      omega
    have hne0 : (F 0).Nonempty := card_pos.mp (by have := hbound 1; omega)
    have hne1 : (F 1).Nonempty := card_pos.mp (by have := hbound 0; omega)
    obtain ⟨i,hi,j,hj,hij⟩ : ∃ i ∈ F 0, ∃ j ∈ F 1, i ≠ j := by
      by_contra! h
      obtain ⟨x,hx⟩ := hne0
      obtain ⟨y,hy⟩ := hne1
      have he0 : (F 0).card ≤ 1 := card_le_one.mpr (fun a ha c hc =>
        (h a ha y hy).trans (h c hc y hy).symm)
      have he1 : (F 1).card ≤ 1 := card_le_one.mpr (fun a ha c hc =>
        (h x hx a ha).symm.trans (h x hx c hc))
      omega
    have hs := complementary_arcs hij
    have hl := (j-i).isLt
    have hr := (i-j).isLt
    obtain ⟨d,hlo,hhi,hd⟩ : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 5 ∧
        (d = (j-i).val ∨ d = (i-j).val) := by
      by_cases h : (j-i).val ≤ 5
      · exact ⟨_, by omega, h, Or.inl rfl⟩
      · exact ⟨_, by omega, by omega, Or.inr rfl⟩
    obtain ⟨P,hP,hpc,hph,hpl,hplen,hmem⟩ := clique_path C hcomp
      (mem_insert_of_mem (hw 0)) (mem_insert_of_mem (hw 1))
      (w.injective.ne (by decide : (0 : Fin 6) ≠ 1)) (5-d) (by omega)
    have hdis : ∀ a ∈ P, ∀ k, f k ≠ a := by
      intro a ha k hk
      exact (mem_sdiff.mp (hCs (hmem a ha))).2 ((mem_cycleVerts f _).mpr ⟨k,hk⟩)
    exact ring_and_path_conflict f hfree hP hpc hdis hph hpl (mem_filter.mp hi).2
      (mem_filter.mp hj).2 hd (by omega)
  · omega

private theorem weighted_remainder [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {S : Finset V} (f : (cycleGraph 9).Copy G) (hf : cycleVerts f ⊆ S)
    (hS : ShortestOn G S 9) (hfree : ¬ cycleGraph 8 ⊑ G) (n : ℕ) :
    ∀ T : Finset V, T ⊆ S \ cycleVerts f → T.Nonempty → T.card = n →
      NoLong (G.induce (↑T : Set V)) →
      inside G T + cutCount G (cycleVerts f) T ≤ 6 * n - 3 := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hT hn hcard hlong
    have hpos : 0 < T.card := card_pos.mpr hn
    let H := G.induce (↑T : Set V)
    have hdir (X : Finset V) (hX : X ⊆ T) :
        NoLong (G.induce (↑X : Set V)) :=
      noLong_mono ⟨⟨fun x => ⟨x.val,hX x.property⟩,fun h => h⟩,
        fun _ _ h => Subtype.ext (congrArg (fun v : (↑T : Set V) => v.val) h)⟩ hlong
    have : Nonempty (↑T : Set V) := by
      obtain ⟨x,hx⟩ := hn
      exact ⟨⟨x,hx⟩⟩
    by_cases hsmall : n = 1
    · have he := H.card_edgeFinset_le_card_choose_two
      simp only [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        hcard, hsmall] at he
      simp only [Nat.choose_eq_zero_of_lt (by decide : 1 < 2)] at he
      have hcut := cycle_cut_bound G (by decide) f hf hS hT
      change inside G T ≤ 0 at he
      omega
    by_cases hlow : ∃ v, H.degree v ≤ 3
    · obtain ⟨x,hx⟩ := hlow
      let D : Finset V := {x.val}
      let U := T \ D
      have hd : D ⊆ T := singleton_subset_iff.mpr x.property
      have hu : U ⊆ T := sdiff_subset
      have hcardU : U.card = n-1 := by rw [card_sdiff_of_subset hd,hcard,card_singleton]
      have hnon : U.Nonempty := card_pos.mp (by omega)
      have hnext := ih U.card (by omega) U (hu.trans hT) hnon rfl (hdir U hu)
      have hsplit := split_inside G T D hd
      have hc := split_cut G (cycleVerts f) T D hd
      have he := cut_singleton_degree (G := G) T x
      have hD : inside G D = 0 := by
        apply Nat.eq_zero_of_le_zero
        have hcap := (G.induce (↑D : Set V)).card_edgeFinset_le_card_choose_two
        simp only [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hcap
        change inside G D ≤ D.card.choose 2 at hcap
        rw [show D.card = 1 from card_singleton _] at hcap
        exact hcap
      have hcut := cycle_cut_bound G (by decide) f hf hS (hd.trans hT)
      change cutCount G (cycleVerts f) D ≤ 3 * D.card at hcut
      have hds : D.card = 1 := card_singleton _
      change cutCount G D U ≤ H.degree x at he
      change inside G T ≤ inside G D + inside G U + cutCount G D U at hsplit
      change cutCount G (cycleVerts f) T =
        cutCount G (cycleVerts f) D + cutCount G (cycleVerts f) U at hc
      omega
    · have hm : ∀ v, 8 - 1 < 2 * H.degree v := by
        intro v
        have := not_exists.mp hlow v
        omega
      rcases high_degree_long_cycle_or_block 8 (by decide) hm with
        ⟨v,p,hp,hpl⟩ | ⟨b,L,hnd,hL,hL8,hchain,hclosed⟩
      · exact (hlong p.length hpl ((cycleGraph_isContained_iff (by omega)).2 ⟨v,p,hp,rfl⟩)).elim
      let e : (↑T : Set V) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
      let D := L.toFinset.map e
      let U := T \ D
      have hd : D ⊆ T := by
        intro y hy
        obtain ⟨z,_,rfl⟩ := mem_map.mp hy
        exact z.property
      have hds : D.card = L.length := by
        rw [card_map,List.toFinset_card_of_nodup (List.nodup_cons.mp hnd).2]
      have hb : b.val ∉ D := by
        intro he
        obtain ⟨z,hz,hze⟩ := mem_map.mp he
        have he : z = b := Subtype.ext hze
        exact (List.nodup_cons.mp hnd).1 (he ▸ (List.mem_toFinset.mp hz))
      have hu : U ⊆ T := sdiff_subset
      have hbu : b.val ∈ U := mem_sdiff.mpr ⟨b.property,hb⟩
      have hcardU : U.card = n-D.card := by rw [card_sdiff_of_subset hd,hcard]
      have hnon : U.Nonempty := ⟨_,hbu⟩
      have hnext := ih U.card (by omega) U (hu.trans hT) hnon rfl (hdir U hu)
      have he := retain_attached T D b.val (by
        intro y hy z hz hyz
        obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
        rcases List.mem_cons.mp (hclosed v (List.mem_toFinset.mp hv) ⟨z,hz⟩ hyz) with h | h
        · exact mem_insert.mpr (Or.inl (congrArg Subtype.val h))
        · exact mem_insert_of_mem (mem_map.mpr ⟨_,List.mem_toFinset.mpr h,rfl⟩))
      have hc := split_cut G (cycleVerts f) T D hd
      change cutCount G (cycleVerts f) T =
        cutCount G (cycleVerts f) D + cutCount G (cycleVerts f) U at hc
      have hcost : inside G (insert b.val D) + cutCount G (cycleVerts f) D ≤ 6 * D.card := by
        by_cases h6 : D.card = 6
        · let L' := L.map e
          have hnd' : L'.Nodup := (List.nodup_cons.mp hnd).2.map e.injective
          have hch' : L'.IsChain G.Adj := by
            exact (List.isChain_map e).mpr hchain
          have hsize : L'.length = 6 := by simp [L']; omega
          have hmap : L'.toFinset = D := by
            ext y
            simp only [L', D, List.mem_toFinset, List.mem_map, mem_map]
          have h := six_vertex_attachment_cost f hf hS hfree hnd' hch' hsize
            (by rw [hmap]; exact hd.trans hT) (hT b.property) (by rwa [hmap])
          rw [hmap] at h
          omega
        · have hbnd := (G.induce (↑(insert b.val D) : Set V)).card_edgeFinset_le_card_choose_two
          simp only [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
            card_insert_of_notMem hb] at hbnd
          have hcut := cycle_cut_bound G (by decide) f hf hS (hd.trans hT)
          change inside G (insert b.val D) ≤ _ at hbnd
          change cutCount G (cycleVerts f) D ≤ 3 * D.card at hcut
          have hle : D.card ≤ 5 := by omega
          have ht : (D.card+1).choose 2 ≤ 3*D.card := by
            interval_cases D.card <;> decide
          omega
      change inside G T ≤ inside G U + _ at he
      have hDle : D.card ≤ n := hcard ▸ card_le_card hd
      have hUpos : 0 < U.card := card_pos.mpr hnon
      calc
        inside G T + cutCount G (cycleVerts f) T ≤
            (inside G U + cutCount G (cycleVerts f) U) +
              (inside G (insert b.val D) + cutCount G (cycleVerts f) D) := by
                rw [hc]
                omega
        _ ≤ (6 * U.card - 3) + 6 * D.card := Nat.add_le_add hnext hcost
        _ = 6 * n - 3 := by omega


private theorem nine_with_remainder [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} (f : (cycleGraph 9).Copy G)
    (hf : cycleVerts f ⊆ S) (hS : ShortestOn G S 9) (hfree : ¬ cycleGraph 8 ⊑ G)
    (hR : NoLong (G.induce (↑(S \ cycleVerts f) : Set V)))
    (hr : (S \ cycleVerts f).card = 20) :
    inside G (S \ cycleVerts f) + cutCount G (cycleVerts f) (S \ cycleVerts f) ≤ 119 := by
  have h : (S \ cycleVerts f).Nonempty := card_pos.mp (by omega)
  have he := weighted_remainder f hf hS hfree 20 (S \ cycleVerts f) Subset.rfl h hr hR
  omega

private theorem one_cycle_arithmetic :
    ∀ a : Fin 30, 10 ≤ a.val →
      cycleLimit a.val + 3 * (29 - a.val) + 7 * ((29 - a.val) - 1) / 2 ≤ 135 := by
  decide +kernel

private theorem two_cycle_arithmetic :
    ∀ a b : Fin 30, 9 ≤ a.val → a.val ≤ b.val → a.val + b.val ≤ 29 →
      let r := 29 - a.val - b.val
      cycleLimit a.val + cycleLimit b.val + pairLimit a.val b.val +
        exteriorLimit a.val b.val r + min (7 * (r - 1) / 2) (if r ≤ 10 then 3*r else 100) ≤ 135 := by
  decide +kernel

private theorem three_cycle_arithmetic :
    ∀ a b d : Fin 30, 9 ≤ a.val → a.val ≤ b.val → b.val ≤ d.val →
      a.val + b.val + d.val ≤ 29 →
      let r := 29 - a.val - b.val - d.val
      cycleLimit a.val + cycleLimit b.val + cycleLimit d.val +
        pairLimit a.val b.val + pairLimit a.val d.val + pairLimit b.val d.val +
        9 * r + 7 * (r - 1) / 2 ≤ 135 := by
  decide +kernel

private theorem cycle_length_order [DecidableEq V] {S T : Finset V} (hTS : T ⊆ S)
    {a b : ℕ} (hS : ShortestOn G S a) (hb : 8 ≤ b) (g : (cycleGraph b).Copy G)
    (hg : cycleVerts g ⊆ T) : a ≤ b := by
  by_contra! h
  exact hS b hb h ⟨g,hg.trans hTS⟩

private theorem edges_if_no_c8 (G : SimpleGraph (Fin 29)) [DecidableRel G.Adj]
    (hfree : ¬ cycleGraph 8 ⊑ G) : G.edgeFinset.card ≤ 135 := by
  classical
  let S : Finset (Fin 29) := univ
  have nS : S.card = 29 := by simp [S]
  rw [← inside_univ G]
  change inside G S ≤ _
  rcases shortest_cycle_or_none S hfree with h0 | ⟨a,f,ha,hAS,hminA⟩
  · have h := noLong_edges S.card _ (G.induce (↑S : Set _)) (Fintype.card_coe S) h0 |>.1
    change 2 * inside G S ≤ _ at h
    omega
  have lone_nine (he : a = 9)
      (h0 : NoLong (G.induce (↑(S \ cycleVerts f) : Set (Fin 29)))) :
      inside G S ≤ 135 := by
    subst a
    have hr : (S \ cycleVerts f).card = 20 := by
      rw [card_sdiff_of_subset hAS, nS, card_cycleVerts]
    have hb := cycle_inside_bound G (by decide : 9 ≤ 9) f hAS hminA
    have hw := nine_with_remainder G f hAS hminA hfree h0 hr
    have hs := split_inside G S (cycleVerts f) hAS
    simp [cycleLimit] at hb
    omega
  let A := cycleVerts f
  let U := S \ A
  have hUS : U ⊆ S := sdiff_subset
  have nA : A.card = a := card_cycleVerts f
  have nU : U.card = 29 - a := by rw [card_sdiff_of_subset hAS, nA, nS]
  have la : a ≤ 29 := by
    have h : A.card ≤ S.card := card_le_card hAS
    omega
  have splitA := split_inside G S A hAS
  have inA := cycle_inside_bound G ha f hAS hminA
  rcases shortest_cycle_or_none U hfree with h0 | ⟨b,g,hb,hBU,hminB⟩
  · by_cases he : a = 9
    · exact lone_nine he h0
    · have hcut := cycle_cut_bound G ha f hAS hminA (T := U) (by exact Subset.rfl)
      have hr := noLong_edges U.card _ (G.induce (↑U : Set _)) (Fintype.card_coe U) h0 |>.1
      change 2 * inside G U ≤ _ at hr
      have hn := one_cycle_arithmetic ⟨a,by omega⟩ (show 10 ≤ a by omega)
      change cycleLimit a + 3 * (29 - a) + 7 * (29 - a - 1) / 2 ≤ 135 at hn
      change inside G A ≤ cycleLimit a at inA
      change cutCount G A U ≤ _ at hcut
      change inside G S ≤ inside G A + inside G U + cutCount G A U at splitA
      omega
  let B := cycleVerts g
  let W := U \ B
  have hWU : W ⊆ U := sdiff_subset
  have nB : B.card = b := card_cycleVerts g
  have lab := card_le_card hBU
  change B.card ≤ U.card at lab
  have nW : W.card = 29 - a - b := by rw [card_sdiff_of_subset hBU, nU, nB]
  have hab := cycle_length_order hUS hminA (by omega) g hBU
  have splitB := split_inside G U B hBU
  have cutA := split_cut G A U B hBU
  have inB := cycle_inside_bound G hb g hBU hminB
  have crossAB := pair_cut_bound G ha hab f g hAS hBU hminA
  change inside G A ≤ cycleLimit a at inA
  change inside G B ≤ cycleLimit b at inB
  change cutCount G A B ≤ pairLimit a b at crossAB
  change inside G U ≤ inside G B + inside G W + cutCount G B W at splitB
  change cutCount G A U = cutCount G A B + cutCount G A W at cutA
  change inside G S ≤ inside G A + inside G U + cutCount G A U at splitA
  rcases shortest_cycle_or_none W hfree with h0 | ⟨d,k,hd,hCW,hminC⟩
  · have hcut := double_cut_bound G ha hab f g hAS hBU hminA hminB (T := W) Subset.rfl hfree
    change cutCount G A W + cutCount G B W ≤ _ at hcut
    have hr' := noLong_edges W.card _ (G.induce (↑W : Set _)) (Fintype.card_coe W) h0
    have hr : inside G W ≤ min (7*(W.card-1)/2) (if W.card ≤ 10 then 3*W.card else 100) := by
      apply le_min
      · have h : 2 * inside G W ≤ _ := hr'.1
        omega
      · split
        · exact hr'.2 (by assumption)
        · have h : 2 * inside G W ≤ 7*(W.card-1) := hr'.1
          omega
    have hn := two_cycle_arithmetic ⟨a,by omega⟩ ⟨b,by omega⟩
      (by exact ha) (by exact hab) (by dsimp; omega)
    dsimp at hn
    rw [nW] at hcut hr
    omega
  let C := cycleVerts k
  let R := W \ C
  have hRW : R ⊆ W := sdiff_subset
  have nC : C.card = d := card_cycleVerts k
  have lbc := card_le_card hCW
  change C.card ≤ W.card at lbc
  have nR : R.card = 29 - a - b - d := by rw [card_sdiff_of_subset hCW, nW, nC]
  have hbd := cycle_length_order hWU hminB (by omega) k hCW
  have hR : NoLong (G.induce (↑R : Set _)) := by
    intro j hj hjR
    obtain ⟨l,hl⟩ := cycleOn_iff.mpr hjR
    have hz := card_le_card hl
    rw [card_cycleVerts] at hz
    omega
  have inC := cycle_inside_bound G hd k hCW hminC
  have splitC := split_inside G W C hCW
  have cutAC := split_cut G A W C hCW
  have cutBC := split_cut G B W C hCW
  have crossAC := pair_cut_bound G ha (hab.trans hbd) f k hAS (hCW.trans hWU) hminA
  have crossBC := pair_cut_bound G hb hbd g k hBU hCW hminB
  have outA := cycle_cut_bound G ha f hAS hminA (T := R) (hRW.trans hWU)
  have outB := cycle_cut_bound G hb g hBU hminB (T := R) hRW
  have outC := cycle_cut_bound G hd k hCW hminC (T := R) Subset.rfl
  change inside G C ≤ cycleLimit d at inC
  change inside G W ≤ inside G C + inside G R + cutCount G C R at splitC
  change cutCount G A W = cutCount G A C + cutCount G A R at cutAC
  change cutCount G B W = cutCount G B C + cutCount G B R at cutBC
  change cutCount G A C ≤ pairLimit a d at crossAC
  change cutCount G B C ≤ pairLimit b d at crossBC
  change cutCount G A R ≤ _ at outA
  change cutCount G B R ≤ _ at outB
  change cutCount G C R ≤ _ at outC
  have hr := noLong_edges R.card _ (G.induce (↑R : Set _)) (Fintype.card_coe R) hR |>.1
  change 2 * inside G R ≤ _ at hr
  have hn := three_cycle_arithmetic ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨d,by omega⟩
    (by exact ha) (by exact hab) (by exact hbd) (by dsimp; omega)
  dsimp at hn
  rw [nR] at hr outA outB outC
  omega


private theorem denseColor (c : Fin 3 → SimpleGraph (Fin 29))
    [∀ i, DecidableRel (c i).Adj]
    (hc : (⊤ : SimpleGraph (Fin 29)).IsEdgeColouring c) :
    ∃ i, 136 ≤ (c i).edgeFinset.card := by
  classical
  have hh : (⊤ : SimpleGraph (Fin 29)).edgeFinset ⊆
      univ.biUnion (fun i => (c i).edgeFinset) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have h : (⊤ : SimpleGraph (Fin 29)).Adj a b := by simpa using he
      rw [hc.1, SimpleGraph.iSup_adj] at h
      obtain ⟨i,hi⟩ := h
      exact mem_biUnion.mpr ⟨i, mem_univ _, by simpa using hi⟩
  have ht := (card_le_card hh).trans (card_biUnion_le (s := (univ : Finset (Fin 3)))
    (t := fun i => (c i).edgeFinset))
  rw [card_edgeFinset_top_eq_card_choose_two] at ht
  have h406 : (Fintype.card (Fin 29)).choose 2 = 406 := by decide
  rw [h406] at ht
  by_contra! h
  have hb : ∑ i : Fin 3, (c i).edgeFinset.card ≤ ∑ _i : Fin 3, 135 :=
    sum_le_sum (fun i _ => by have := h i; omega)
  rw [show (∑ _i : Fin 3, 135) = 405 from by decide] at hb
  omega

end Erdos556C8

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H2_R1.H3 := by
  classical
  intro c hc
  obtain ⟨i,hi⟩ := Erdos556C8.denseColor c hc
  refine ⟨i, ?_⟩
  by_contra h
  have := Erdos556C8.edges_if_no_c8 (c i) h
  omega
