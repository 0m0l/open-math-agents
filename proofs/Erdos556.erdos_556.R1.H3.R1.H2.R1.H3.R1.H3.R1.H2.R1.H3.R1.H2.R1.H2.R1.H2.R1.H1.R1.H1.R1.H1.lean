import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1:
-- Dirac's theorem, Bondy's lemma on a cycle one shorter, and Dirac's long cycle theorem.

/-!
Three classical theorems on cycles in a graph on `Fin m`.

* Dirac (1952): minimum degree at least `m / 2` gives a Hamiltonian cycle.
* Bondy (1971): a non-bipartite Hamiltonian graph with no cycle of length `m - 1` has fewer than
  `m² / 4` edges.
* Dirac (1952): a graph with no cut vertex and minimum degree `d` has a cycle of length at least
  `min m (2 d)`.

The two theorems of Dirac come from one lemma (`core`): take a longest path; both ends have all
their neighbours on it. If a neighbour of the first vertex comes after a neighbour of the last,
the closest such pair gives a cycle that spans the path or is as long as the two degrees
together; if not, bridges over the path (Pósa's argument) are chained into a cycle through both
ends and all their neighbours. Bondy's lemma counts, along the Hamiltonian cycle, the chords
`j ~ k` and `j + 1 ~ k + 2`, which cannot both be present; in the extremal case adjacency
depends only on the parity of the distance, so the graph is bipartite.
-/

open Finset SimpleGraph

namespace EG

section

variable {V : Type} {G : SimpleGraph V}

/-- `l` is a path of `G` from `x` to `y`. -/
def IsPth (G : SimpleGraph V) (l : List V) (x y : V) : Prop :=
  l.head? = some x ∧ l.getLast? = some y ∧ l.IsChain G.Adj ∧ l.Nodup

lemma IsPth.single (x : V) : IsPth G [x] x x :=
  ⟨rfl, rfl, List.isChain_singleton _, List.nodup_singleton _⟩

lemma IsPth.app {l₁ l₂ : List V} {x y y' z : V} (h₁ : IsPth G l₁ x y) (h₂ : IsPth G l₂ y' z)
    (ha : G.Adj y y') (hd : ∀ a ∈ l₂, a ∉ l₁) : IsPth G (l₁ ++ l₂) x z := by
  obtain ⟨a1, b1, c1, d1⟩ := h₁
  obtain ⟨a2, b2, c2, d2⟩ := h₂
  refine ⟨by simp [a1], by simp [b2], List.isChain_append.2 ⟨c1, c2, ?_⟩,
    List.nodup_append.2 ⟨d1, d2, fun a h1 b h2 e => hd b h2 (e ▸ h1)⟩⟩
  intro a h1 b h2
  rw [b1] at h1; rw [a2] at h2
  cases h1; cases h2; exact ha

lemma IsPth.rev {l : List V} {x y : V} (h : IsPth G l x y) : IsPth G l.reverse y x :=
  ⟨by simp [h.2.1], by simp [h.1],
    List.isChain_reverse.2 (h.2.2.1.imp fun _ _ e => e.symm), List.nodup_reverse.2 h.2.2.2⟩

lemma IsPth.hd {l : List V} {x y : V} (h : IsPth G l x y) : x ∈ l :=
  List.mem_of_mem_head? (h.1 ▸ rfl)

lemma IsPth.lst {l : List V} {x y : V} (h : IsPth G l x y) : y ∈ l :=
  List.mem_of_getLast? h.2.1

lemma exists_walk : ∀ (l : List V) (x y : V), (x :: l).IsChain G.Adj →
    (x :: l).getLast? = some y → ∃ w : G.Walk x y, w.support = x :: l
  | [], x, y, _, h => by
    simp at h; subst h; exact ⟨.nil, rfl⟩
  | a :: l, x, y, hc, h => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨w, hw⟩ := exists_walk l a y hc.2 (by simpa using h)
    exact ⟨.cons hc.1 w, by simp [hw]⟩

/-- A closed path with at least three vertices is a cycle of `G`. -/
lemma cyc_mem {l : List V} {x y : V} (h : IsPth G l x y) (ha : G.Adj y x) (h3 : 3 ≤ l.length) :
    l.length ∈ G.cycleLengths := by
  obtain ⟨h1, h2, hc, hn⟩ := h
  cases l with
  | nil => simp at h3
  | cons x' l' =>
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    obtain ⟨w, hw⟩ := exists_walk l' _ y hc h2
    have hl : w.length = l'.length := by
      have := w.length_support; rw [hw] at this; simpa using this.symm
    refine ⟨y, .cons ha w, ?_, by simp [hl]⟩
    rw [Walk.cons_isCycle_iff]
    refine ⟨(Walk.isPath_def _).2 (hw ▸ hn), fun he => ?_⟩
    cases w with
    | nil => simp at hl; simp [← hl] at h3
    | cons hxa w' =>
      rw [Walk.support_cons] at hw
      rw [← hw] at hn
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with he | he
      · have e := (Sym2.eq_iff.1 he).resolve_left (fun e => ha.ne e.1)
        cases w' with
        | nil => simp at hl; simp [← hl] at h3
        | cons h' w'' => simp at hn; exact hn.2.1 (e.1 ▸ w''.end_mem_support)
      · exact (List.nodup_cons.1 hn).1 (Walk.snd_mem_support_of_mem_edges _ he)

end

section

variable {V : Type} {G : SimpleGraph V}

/-- `v 0, …, v m` is a path. -/
structure PA (G : SimpleGraph V) (v : ℕ → V) (m : ℕ) : Prop where
  adj : ∀ i < m, G.Adj (v i) (v (i + 1))
  inj : ∀ i j, i ≤ m → j ≤ m → v i = v j → i = j

/-- `v 0, …, v m` is a longest path inside `S`. -/
structure LP (G : SimpleGraph V) (S : Finset V) (v : ℕ → V) (m : ℕ) : Prop extends PA G v m where
  mem : ∀ i ≤ m, v i ∈ S
  max : ∀ l : List V, l.Nodup → l.IsChain G.Adj → (∀ x ∈ l, x ∈ S) → l.length ≤ m + 1

/-- The vertices `v (p+1), …, v q`. -/
def seg (v : ℕ → V) (p q : ℕ) : List V := (List.range' (p + 1) (q - p)).map v

lemma mem_seg {v : ℕ → V} {p q : ℕ} {x : V} :
    x ∈ seg v p q ↔ ∃ i, p < i ∧ i ≤ q ∧ v i = x := by
  simp only [seg, List.mem_map, List.mem_range'_1]
  exact ⟨fun ⟨i, h, e⟩ => ⟨i, by omega, by omega, e⟩, fun ⟨i, h1, h2, e⟩ => ⟨i, by omega, e⟩⟩

variable {S : Finset V} {v : ℕ → V} {m : ℕ}

lemma ext_seg (h : PA G v m) {l : List V} {x : V} {p q : ℕ} (hl : IsPth G l x (v p))
    (hpq : p ≤ q) (hq : q ≤ m) (hf : ∀ i, p < i → i ≤ q → v i ∉ l) :
    IsPth G (l ++ seg v p q) x (v q) := by
  induction q, hpq using Nat.le_induction with
  | base => simpa [seg] using hl
  | succ q hpq ih =>
    have e : seg v p (q + 1) = seg v p q ++ [v (q + 1)] := by
      simp [seg, show q + 1 - p = (q - p) + 1 by omega, List.range'_1_concat,
        show p + 1 + (q - p) = q + 1 by omega]
    rw [e, ← List.append_assoc]
    refine (ih (by omega) fun i h1 h2 => hf i h1 (by omega)).app (IsPth.single _)
      (h.adj q (by omega)) fun a ha => ?_
    rw [List.mem_singleton] at ha
    subst ha
    simp only [List.mem_append, mem_seg, not_or, not_exists, not_and]
    exact ⟨hf _ (by omega) le_rfl, fun i h1 h2 h3 => by
      have := h.inj _ _ (by omega) hq h3; omega⟩

/-- The path `v p, …, v q`. -/
lemma segp (h : PA G v m) {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ m) :
    IsPth G ([v p] ++ seg v p q) (v p) (v q) :=
  ext_seg h (IsPth.single _) hpq hq fun i h1 h2 => by
    rw [List.mem_singleton]
    exact fun e => by have := h.inj _ _ (by omega) (by omega) e; omega

lemma mem_segp {p q : ℕ} {x : V} (hpq : p ≤ q) :
    x ∈ [v p] ++ seg v p q ↔ ∃ i, p ≤ i ∧ i ≤ q ∧ v i = x := by
  simp only [List.mem_append, List.mem_singleton, mem_seg]
  constructor
  · rintro (rfl | ⟨i, h1, h2, e⟩)
    · exact ⟨p, le_rfl, hpq, rfl⟩
    · exact ⟨i, h1.le, h2, e⟩
  · rintro ⟨i, h1, h2, e⟩
    rcases h1.eq_or_lt with rfl | h1
    · exact Or.inl e.symm
    · exact Or.inr ⟨i, h1, h2, e⟩

lemma len_seg {p q : ℕ} : (seg v p q).length = q - p := by simp [seg]

/-- A neighbour in `S` of the first vertex of a longest path lies on the path. -/
lemma nbr0 (h : LP G S v m) {x : V} (hx : x ∈ S) (ha : G.Adj (v 0) x) : ∃ i ≤ m, v i = x := by
  by_contra hne
  push Not at hne
  have h2 := ((IsPth.single x).app (segp h.toPA (Nat.zero_le m) le_rfl) ha.symm) fun a ha' e => by
    rw [List.mem_singleton] at e
    obtain ⟨i, -, hi, rfl⟩ := (mem_segp (Nat.zero_le m)).1 ha'
    exact hne i hi e
  have := h.max _ h2.2.2.2 h2.2.2.1 fun y hy => by
    rw [List.mem_append, List.mem_singleton] at hy
    rcases hy with rfl | hy
    · exact hx
    · obtain ⟨i, -, hi, rfl⟩ := (mem_segp (Nat.zero_le m)).1 hy
      exact h.mem i hi
  simp [len_seg] at this

/-- A neighbour in `S` of the last vertex of a longest path lies on the path. -/
lemma nbrm (h : LP G S v m) {x : V} (hx : x ∈ S) (ha : G.Adj (v m) x) : ∃ i ≤ m, v i = x := by
  by_contra hne
  push Not at hne
  have h2 := ((segp h.toPA (Nat.zero_le m) le_rfl).app (IsPth.single x) ha) fun a ha' e => by
    rw [List.mem_singleton] at ha'
    obtain ⟨i, -, hi, rfl⟩ := (mem_segp (Nat.zero_le m)).1 e
    exact hne i hi ha'
  have := h.max _ h2.2.2.2 h2.2.2.1 fun y hy => by
    rw [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · obtain ⟨i, -, hi, rfl⟩ := (mem_segp (Nat.zero_le m)).1 hy
      exact h.mem i hi
    · exact hx
  simp [len_seg] at this

/-- Rotating a closed path. -/
lemma rot {s t : List V} {u x y : V} (h : IsPth G (s ++ u :: t) x y) (ha : G.Adj y x) :
    ((u :: t) ++ s).IsChain G.Adj ∧ ((u :: t) ++ s).Nodup := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨List.isChain_append.2 ⟨h3.right_of_append, h3.left_of_append, fun a ha' b hb => ?_⟩,
    List.nodup_append_comm.1 h4⟩
  cases s with
  | nil => simp at hb
  | cons c s' =>
    have e1 : c = x := by simpa using h1
    have e2 : (u :: t).getLast? = some y := by
      rw [List.getLast?_append] at h2
      cases h : (u :: t).getLast? with
      | none => simp at h
      | some z => rw [h] at h2; simpa using h2
    rw [e2] at ha'
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb ha'
    subst hb ha' e1
    exact ha

lemma exists_lp [Fintype V] (hS : S.Nonempty) : ∃ v m, LP G S v m := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  let P : ℕ → Prop := fun n =>
    ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ (∀ x ∈ l, x ∈ S) ∧ l.length = n
  have h1 : P 1 := ⟨[x₀], by simp, by simp, by simpa using hx₀, rfl⟩
  have hle : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨x₀⟩
  obtain ⟨l, hn, hch, hs, hlen⟩ := Nat.findGreatest_spec hle h1
  have hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → (∀ x ∈ l', x ∈ S) →
      l'.length ≤ l.length := fun l' a b c => by
    rw [hlen]; exact Nat.le_findGreatest a.length_le_card ⟨l', a, b, c, rfl⟩
  have hpos : 0 < l.length := by
    have := hmax [x₀] (by simp) (by simp) (by simpa using hx₀); simp at this; omega
  refine ⟨fun i => l.getD i x₀, l.length - 1, ⟨fun i hi => ?_, fun i j hi hj e => ?_⟩,
    fun i hi => ?_, fun l' a b c => by have := hmax l' a b c; omega⟩
  · have := List.isChain_iff_getElem.1 hch i (by omega)
    show G.Adj (l.getD i x₀) (l.getD (i + 1) x₀)
    rwa [List.getD_eq_getElem _ _ (show i < l.length by omega),
      List.getD_eq_getElem _ _ (show i + 1 < l.length by omega)]
  · change l.getD i x₀ = l.getD j x₀ at e
    rw [List.getD_eq_getElem _ _ (show i < l.length by omega),
      List.getD_eq_getElem _ _ (show j < l.length by omega)] at e
    exact (hn.getElem_inj_iff).1 e
  · show l.getD i x₀ ∈ S
    rw [List.getD_eq_getElem _ _ (show i < l.length by omega)]
    exact hs _ (List.getElem_mem _)

end

section

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {v : ℕ → V} {m : ℕ}

/-- `x` lies in `S` off the path. -/
def Off (S : Finset V) (v : ℕ → V) (m : ℕ) (x : V) : Prop := x ∈ S ∧ ∀ i ≤ m, v i ≠ x

/-- `G` restricted to the vertices of `S` off the path. -/
def Hg (G : SimpleGraph V) (S : Finset V) (v : ℕ → V) (m : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ Off S v m x ∧ Off S v m y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- A bridge from `v s` to `v t` whose interior avoids the path. -/
def Br (G : SimpleGraph V) (S : Finset V) (v : ℕ → V) (m s t : ℕ) : Prop :=
  G.Adj (v s) (v t) ∨
    ∃ x y, Off S v m x ∧ G.Adj (v s) x ∧ (Hg G S v m).Reachable x y ∧ G.Adj y (v t)

/-- `x` is off the path and attached to it below `u`. -/
def Low (G : SimpleGraph V) (S : Finset V) (v : ℕ → V) (m u : ℕ) (x : V) : Prop :=
  ∃ s < u, ∃ x₀, Off S v m x₀ ∧ G.Adj (v s) x₀ ∧ (Hg G S v m).Reachable x₀ x

lemma off_reach {x y : V} (hx : Off S v m x) (h : (Hg G S v m).Reachable x y) :
    Off S v m y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hx
  | cons h _ ih => exact ih h.2.2

lemma Low.off {u : ℕ} {x : V} (h : Low G S v m u x) : Off S v m x :=
  let ⟨_, _, _, h1, _, h2⟩ := h; off_reach h1 h2

lemma br_ext [DecidableEq V] {s t : ℕ} (ht : t ≤ m) (h : Br G S v m s t) :
    ∃ B : List V,
      (∀ y ∈ B, (∃ x₀, Off S v m x₀ ∧ G.Adj (v s) x₀ ∧ (Hg G S v m).Reachable x₀ y) ∧
        ∃ y₁, (Hg G S v m).Reachable y y₁ ∧ G.Adj y₁ (v t)) ∧
      ∀ l x, IsPth G l x (v s) → (∀ y ∈ B, y ∉ l) → v t ∉ l →
        IsPth G (l ++ (B ++ [v t])) x (v t) := by
  rcases h with h | ⟨x, y, hx, hsx, ⟨w⟩, hyt⟩
  · exact ⟨[], by simp, fun l x hl _ hn => hl.app (IsPth.single _) h (by simpa using hn)⟩
  · obtain ⟨p, hp⟩ := w.toPath
    refine ⟨p.support, fun z hz => ⟨⟨x, hx, hsx, (p.takeUntil z hz).reachable⟩, y,
      (p.dropUntil z hz).reachable, hyt⟩, fun l x' hl hd hn => ?_⟩
    have hB : IsPth G p.support x y :=
      ⟨by rw [← Walk.cons_tail_support]; rfl,
        by rw [List.getLast?_eq_some_getLast p.support_ne_nil, Walk.getLast_support],
        p.isChain_adj_support.imp fun _ _ e => e.1, hp.support_nodup⟩
    refine hl.app (hB.app (IsPth.single _) hyt fun a ha e => ?_) hsx fun a ha => ?_
    · rw [List.mem_singleton] at ha
      subst ha
      exact (off_reach hx (p.takeUntil _ e).reachable).2 t ht rfl
    · rw [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hd a ha
      · exact hn

/-- Without a cut vertex, some bridge jumps over each interior vertex of the path. -/
lemma br_exists (h : LP G S v m)
    (hcl : ∀ z ∈ S, ∀ A : Finset V, A ⊆ S → z ∉ A → A.Nonempty → (∃ w ∈ S, w ∉ A ∧ w ≠ z) →
      ∃ u ∈ A, ∃ w ∈ S, w ∉ A ∧ w ≠ z ∧ G.Adj u w)
    {t : ℕ} (h0 : 0 < t) (htm : t < m) : ∃ s < t, ∃ t', t < t' ∧ t' ≤ m ∧ Br G S v m s t' := by
  classical
  have hA : ∀ {x}, x ∈ S.filter (fun x => (∃ s < t, x = v s) ∨ Low G S v m t x) ↔
      x ∈ S ∧ ((∃ s < t, x = v s) ∨ Low G S v m t x) := mem_filter
  have hnot : ∀ i, t ≤ i → i ≤ m → v i ∉ S.filter (fun x => (∃ s < t, x = v s) ∨ Low G S v m t x) :=
    fun i h1 h2 hi => by
      rcases (hA.1 hi).2 with ⟨s, hs, e⟩ | hl
      · have := h.inj _ _ h2 (by omega) e; omega
      · exact hl.off.2 i h2 rfl
  obtain ⟨u, hu, w, hwS, hwA, hwz, huw⟩ := hcl (v t) (h.mem t htm.le) _ (filter_subset _ _)
    (hnot t le_rfl htm.le) ⟨v 0, hA.2 ⟨h.mem 0 (Nat.zero_le _), Or.inl ⟨0, h0, rfl⟩⟩⟩
    ⟨v m, h.mem m le_rfl, hnot m htm.le le_rfl, fun e => by
      have := h.inj _ _ le_rfl htm.le e; omega⟩
  by_cases hwP : ∃ t' ≤ m, v t' = w
  · obtain ⟨t', ht', rfl⟩ := hwP
    have htt : t < t' := by
      rcases Nat.lt_trichotomy t' t with h1 | h1 | h1
      · exact absurd (hA.2 ⟨hwS, Or.inl ⟨t', h1, rfl⟩⟩) hwA
      · exact absurd (h1 ▸ rfl) hwz
      · exact h1
    rcases (hA.1 hu).2 with ⟨s, hs, rfl⟩ | ⟨s, hs, x₀, hx₀, hsx, hr⟩
    · exact ⟨s, hs, t', htt, ht', Or.inl huw⟩
    · exact ⟨s, hs, t', htt, ht', Or.inr ⟨x₀, u, hx₀, hsx, hr, huw⟩⟩
  · have hoff : Off S v m w := ⟨hwS, fun i hi e => hwP ⟨i, hi, e⟩⟩
    refine absurd (hA.2 ⟨hwS, Or.inr ?_⟩) hwA
    rcases (hA.1 hu).2 with ⟨s, hs, rfl⟩ | ⟨s, hs, x₀, hx₀, hsx, hr⟩
    · exact ⟨s, hs, w, hoff, huw, .rfl⟩
    · exact ⟨s, hs, x₀, hx₀, hsx, hr.trans (Adj.reachable ⟨huw, off_reach hx₀ hr, hoff⟩)⟩

/-- The invariant of the zigzag construction: `W` is a path from `v u` to `v t` through `v 0`. -/
structure Inv (G : SimpleGraph V) (S : Finset V) (v : ℕ → V) (m b : ℕ) (W : List V)
    (u t : ℕ) : Prop where
  pth : IsPth G W (v u) (v t)
  ut : u < t
  tm : t ≤ m
  ub : u ≤ b
  cls : ∀ x ∈ W, (∃ p ≤ u, x = v p) ∨ x = v t ∨ Low G S v m u x
  mx : ∀ s < u, ∀ t' ≤ m, Br G S v m s t' → t' ≤ t
  z : v 0 ∈ W
  cov : ∀ p ≤ m, G.Adj (v 0) (v p) → v p ∈ W

lemma Inv.free (h : LP G S v m) {b u t : ℕ} {W : List V} (hI : Inv G S v m b W u t) {i : ℕ}
    (hi : i ≤ m) (h1 : u < i) (h2 : i ≠ t) : v i ∉ W := fun hx => by
  have := hI.ut
  have := hI.tm
  rcases hI.cls _ hx with ⟨p, hp, e⟩ | e | hl
  · have := h.inj _ _ hi (by omega) e; omega
  · exact h2 (h.inj _ _ hi hI.tm e)
  · exact hl.off.2 i hi rfl

/-- The zigzag: from the invariant, a cycle through both ends of the path and all their
neighbours. -/
lemma zig (h : LP G S v m)
    (hbr : ∀ t, 0 < t → t < m → ∃ s < t, ∃ t', t < t' ∧ t' ≤ m ∧ Br G S v m s t')
    {b : ℕ} (hbm : b < m) (hb : G.Adj (v m) (v b)) (hbmin : ∀ p ≤ m, G.Adj (v m) (v p) → b ≤ p)
    {W : List V} {u t : ℕ} (hI : Inv G S v m b W u t) :
    ∃ C x y, IsPth G C x y ∧ G.Adj y x ∧ v 0 ∈ C ∧ v m ∈ C ∧
      (∀ p ≤ m, G.Adj (v 0) (v p) → v p ∈ C) ∧ ∀ p ≤ m, G.Adj (v m) (v p) → v p ∈ C := by
  classical
  induction' hn : m - t using Nat.strong_induction_on with n ih generalizing W u t
  have hut := hI.ut
  have htm := hI.tm
  have hub := hI.ub
  by_cases htb : b < t
  · obtain ⟨j, hj, hjmax⟩ := ((range t).filter fun p => G.Adj (v m) (v p)).exists_max_image id
      ⟨b, by simp [htb, hb]⟩
    simp only [mem_filter, mem_range, id] at hj hjmax
    have hbj : b ≤ j := hjmax b ⟨htb, hb⟩
    have h1 := ext_seg h.toPA hI.pth.rev (show u ≤ j by omega) (by omega) fun i a c => by
      rw [List.mem_reverse]; exact hI.free h (by omega) a (by omega)
    have h2 := ext_seg h.toPA h1.rev htm le_rfl fun i a c => by
      simp only [List.mem_reverse, List.mem_append, mem_seg, not_or, not_exists, not_and]
      exact ⟨hI.free h c (by omega) (by omega), fun i' a' c' e => by
        have := h.inj _ _ (by omega) c e; omega⟩
    refine ⟨_, _, _, h2, hj.2, ?_, ?_, fun p hp hpa => ?_, fun p hp hpa => ?_⟩ <;>
      simp only [List.mem_reverse, List.mem_append, mem_seg]
    · exact Or.inl (Or.inl hI.z)
    · rcases htm.eq_or_lt with rfl | hlt
      · exact Or.inl (Or.inl hI.pth.lst)
      · exact Or.inr ⟨m, hlt, le_rfl, rfl⟩
    · exact Or.inl (Or.inl (hI.cov p hp hpa))
    · have hbp := hbmin p hp hpa
      by_cases hpu : p = u
      · subst hpu; exact Or.inl (Or.inl hI.pth.hd)
      by_cases hpj : p ≤ j
      · exact Or.inl (Or.inr ⟨p, by omega, hpj, rfl⟩)
      by_cases hpt : p = t
      · subst hpt; exact Or.inl (Or.inl hI.pth.lst)
      · have : ¬ p < t := fun hlt => hpj (hjmax p ⟨hlt, hpa⟩)
        exact Or.inr ⟨p, by omega, hp, rfl⟩
  · obtain ⟨s₀, hs₀, t₀, ht₀, ht₀m, hbr₀⟩ := hbr t (by omega) (by omega)
    obtain ⟨t', ht', hmax⟩ :=
      ((range (m + 1)).filter fun t' => ∃ s < t, Br G S v m s t').exists_max_image id
        ⟨t₀, by simp only [mem_filter, mem_range]; exact ⟨by omega, s₀, hs₀, hbr₀⟩⟩
    simp only [mem_filter, mem_range, id] at ht' hmax
    obtain ⟨ht'm, s, hs, hbs⟩ := ht'
    have htt' : t < t' := lt_of_lt_of_le ht₀ (hmax t₀ ⟨by omega, s₀, hs₀, hbr₀⟩)
    have hus : u ≤ s := by
      by_contra hlt
      have := hI.mx s (by omega) t' (by omega) hbs; omega
    obtain ⟨B, hB, hext⟩ := br_ext (show t' ≤ m by omega) hbs
    have h1 := ext_seg h.toPA hI.pth.rev hus (by omega) fun i a c => by
      rw [List.mem_reverse]; exact hI.free h (by omega) a (by omega)
    have hBW : ∀ y ∈ B, y ∉ W := fun y hy hyW => by
      obtain ⟨⟨x₀, hx₀, hsx, hr⟩, y₁, hr₁, hy₁⟩ := hB y hy
      rcases hI.cls _ hyW with ⟨p, hp, e⟩ | e | ⟨s', hs', x', hx', hsx', hr'⟩
      · exact (off_reach hx₀ hr).2 p (by omega) e.symm
      · exact (off_reach hx₀ hr).2 t htm e.symm
      · have := hI.mx s' hs' t' (by omega) (Or.inr ⟨x', y₁, hx', hsx', hr'.trans hr₁, hy₁⟩)
        omega
    have h2 := hext _ _ h1 (fun y hy => by
        simp only [List.mem_append, List.mem_reverse, mem_seg, not_or, not_exists, not_and]
        obtain ⟨⟨x₀, hx₀, hsx, hr⟩, -⟩ := hB y hy
        exact ⟨hBW y hy, fun i _ c e => (off_reach hx₀ hr).2 i (by omega) e⟩) (by
        simp only [List.mem_append, List.mem_reverse, mem_seg, not_or, not_exists, not_and]
        exact ⟨hI.free h (by omega) (by omega) (by omega), fun i _ c e => by
          have := h.inj _ _ (by omega) (by omega) e; omega⟩)
    refine ih (m - t') (by omega) ⟨h2, htt', by omega, by omega, fun x hx => ?_,
      fun s' hs' t'' ht'' hb' => hmax t'' ⟨by omega, s', hs', hb'⟩, ?_, fun p hp hpa => ?_⟩ rfl
    · simp only [List.mem_append, List.mem_reverse, mem_seg, List.mem_singleton] at hx
      rcases hx with (hx | ⟨i, _, c, rfl⟩) | hx | rfl
      · rcases hI.cls _ hx with ⟨p, hp, e⟩ | e | ⟨s', hs', r⟩
        · exact Or.inl ⟨p, by omega, e⟩
        · exact Or.inl ⟨t, le_rfl, e⟩
        · exact Or.inr (Or.inr ⟨s', by omega, r⟩)
      · exact Or.inl ⟨i, by omega, rfl⟩
      · obtain ⟨⟨x₀, r⟩, -⟩ := hB x hx
        exact Or.inr (Or.inr ⟨s, hs, x₀, r⟩)
      · exact Or.inr (Or.inl rfl)
    · simp only [List.mem_append, List.mem_reverse]; exact Or.inl (Or.inl hI.z)
    · simp only [List.mem_append, List.mem_reverse]; exact Or.inl (Or.inl (hI.cov p hp hpa))

end

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Degree of `x` inside `S`. -/
def deg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : ℕ :=
  (S.filter (G.Adj x)).card

/-- The core case: minimum degree above `k / 2` and no cut vertex force `S` to be small,
since otherwise a longest path yields a cycle longer than `k`. -/
lemma core {k : ℕ} (hk : 2 ≤ k)
    (hc : ∀ l x y, IsPth G l x y → G.Adj y x → 3 ≤ l.length → l.length ≤ k)
    {S : Finset V} (hS : S.Nonempty) (hdeg : ∀ x ∈ S, k < 2 * deg G S x)
    (hcl : ∀ z ∈ S, ∀ A : Finset V, A ⊆ S → z ∉ A → A.Nonempty → (∃ w ∈ S, w ∉ A ∧ w ≠ z) →
      ∃ u ∈ A, ∃ w ∈ S, w ∉ A ∧ w ≠ z ∧ G.Adj u w) : S.card ≤ k := by
  classical
  obtain ⟨v, m, h⟩ := exists_lp (G := G) hS
  obtain ⟨N0, m0⟩ : ∃ N : Finset ℕ, ∀ i, i ∈ N ↔ i ≤ m ∧ G.Adj (v 0) (v i) :=
    ⟨(range (m + 1)).filter fun i => G.Adj (v 0) (v i), fun i => by
      rw [mem_filter, mem_range, Nat.lt_succ_iff]⟩
  obtain ⟨Nm, mm⟩ : ∃ N : Finset ℕ, ∀ i, i ∈ N ↔ i ≤ m ∧ G.Adj (v m) (v i) :=
    ⟨(range (m + 1)).filter fun i => G.Adj (v m) (v i), fun i => by
      rw [mem_filter, mem_range, Nat.lt_succ_iff]⟩
  have hd0 : deg G S (v 0) ≤ N0.card := (card_le_card (t := N0.image v) fun x hx => by
    rw [mem_filter] at hx
    obtain ⟨i, hi, rfl⟩ := nbr0 h hx.1 hx.2
    exact mem_image.2 ⟨i, (m0 i).2 ⟨hi, hx.2⟩, rfl⟩).trans card_image_le
  have hdm : deg G S (v m) ≤ Nm.card := (card_le_card (t := Nm.image v) fun x hx => by
    rw [mem_filter] at hx
    obtain ⟨i, hi, rfl⟩ := nbrm h hx.1 hx.2
    exact mem_image.2 ⟨i, (mm i).2 ⟨hi, hx.2⟩, rfl⟩).trans card_image_le
  have h0 := hdeg _ (h.mem 0 (Nat.zero_le m))
  have hm := hdeg _ (h.mem m le_rfl)
  have n0 : (0 : ℕ) ∉ N0 := fun e => G.loopless.irrefl _ ((m0 0).1 e).2
  have nm : m ∉ Nm := fun e => G.loopless.irrefl _ ((mm m).1 e).2
  by_cases hov : ∃ g i j, i ≤ m ∧ G.Adj (v 0) (v i) ∧ G.Adj (v m) (v j) ∧ i = j + g + 1
  · -- the neighbourhoods of the two ends overlap: take the closest such pair
    have hmin := fun g' (hg : g' < Nat.find hov) => Nat.find_min hov hg
    obtain ⟨i, j, him, hi, hj, rfl⟩ := Nat.find_spec hov
    generalize Nat.find hov = g at hmin him hi
    have hC := (segp h.toPA (Nat.zero_le j) (by omega)).app (segp h.toPA him le_rfl).rev
      hj.symm fun a ha e => by
        rw [List.mem_reverse] at ha
        obtain ⟨p, hp1, hp2, rfl⟩ := (mem_segp him).1 ha
        obtain ⟨q, -, hq2, e'⟩ := (mem_segp (Nat.zero_le j)).1 e
        have := h.inj _ _ (by omega) hp2 e'; omega
    have hlen : (([v 0] ++ seg v 0 j) ++ ([v (j + g + 1)] ++ seg v (j + g + 1) m).reverse).length
        = j + 1 + (m - (j + g)) := by
      simp [len_seg]; omega
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · -- a cycle through the whole path
      have hm2 : 2 ≤ m := by
        have : N0 ⊆ (range (m + 1)).erase 0 := fun p hp =>
          mem_erase.2 ⟨fun e => n0 (e ▸ hp), mem_range.2 (by have := ((m0 p).1 hp).1; omega)⟩
        have := card_le_card this
        rw [card_erase_of_mem (mem_range.2 (by omega)), card_range] at this
        omega
      have hmk := hc _ _ _ hC hi.symm (by rw [hlen]; omega)
      rw [hlen] at hmk
      have hCm : ∀ p ≤ m, v p ∈ ([v 0] ++ seg v 0 j) ++
          ([v (j + 0 + 1)] ++ seg v (j + 0 + 1) m).reverse := fun p hp => by
        rw [List.mem_append, List.mem_reverse, mem_segp (Nat.zero_le j), mem_segp him]
        by_cases hpj : p ≤ j
        · exact Or.inl ⟨p, Nat.zero_le _, hpj, rfl⟩
        · exact Or.inr ⟨p, by omega, hp, rfl⟩
      have hsub : S ⊆ (range (m + 1)).image v := by
        by_contra hns
        obtain ⟨w₀, hw₀S, hw₀⟩ := not_subset.1 hns
        have hv : ∀ p ≤ m, v p ∈ (range (m + 1)).image v := fun p hp =>
          mem_image.2 ⟨p, mem_range.2 (by omega), rfl⟩
        obtain ⟨u, hu, w, hwS, hwA, hwz, huw⟩ := hcl (v 0) (h.mem 0 (Nat.zero_le m))
          (((range (m + 1)).image v).erase (v 0))
          (fun x hx => by
            obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_of_mem_erase hx)
            exact h.mem p (by have := mem_range.1 hp; omega))
          (notMem_erase _ _)
          ⟨v 1, mem_erase.2 ⟨fun e => by have := h.inj 1 0 (by omega) (by omega) e; omega,
            hv 1 (by omega)⟩⟩
          ⟨w₀, hw₀S, fun e => hw₀ (mem_of_mem_erase e), fun e => hw₀ (e ▸ hv 0 (Nat.zero_le m))⟩
        obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_of_mem_erase hu)
        have hp := Nat.lt_succ_iff.1 (mem_range.1 hp)
        have hwP : w ∉ (range (m + 1)).image v := fun e => hwA (mem_erase.2 ⟨hwz, e⟩)
        obtain ⟨s, t, hst⟩ := List.append_of_mem (hCm p hp)
        have hr := rot (hst ▸ hC) hi.symm
        have hin : ∀ x ∈ (v p :: t) ++ s, x ∈ (range (m + 1)).image v := fun x hx => by
          have : x ∈ ([v 0] ++ seg v 0 j) ++ ([v (j + 0 + 1)] ++ seg v (j + 0 + 1) m).reverse := by
            rw [hst]; simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
          rw [List.mem_append, List.mem_reverse, mem_segp (Nat.zero_le j), mem_segp him] at this
          rcases this with ⟨q, -, hq, rfl⟩ | ⟨q, -, hq, rfl⟩
          · exact hv q (by omega)
          · exact hv q hq
        have := h.max (w :: ((v p :: t) ++ s))
          (List.nodup_cons.2 ⟨fun e => hwP (hin w e), hr.2⟩)
          (hr.1.cons (by simp; exact huw.symm))
          (fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hx
            · exact hwS
            · obtain ⟨q, hq, rfl⟩ := mem_image.1 (hin x hx)
              exact h.mem q (by have := mem_range.1 hq; omega))
        have e : ((v p :: t) ++ s).length = j + 1 + (m - (j + 0)) := by
          rw [← hlen, hst]; simp; omega
        simp only [List.length_cons, e] at this
        omega
      have := (card_le_card hsub).trans card_image_le
      rw [card_range] at this
      omega
    · -- no crossing pair: the short cycle is at least as long as the two degrees
      exfalso
      have c1 : ∀ p, p + 1 ∈ N0 → p ∈ Nm → False := fun p h1 h2 =>
        hmin 0 hg ⟨p + 1, p, ((m0 _).1 h1).1, ((m0 _).1 h1).2, ((mm _).1 h2).2, rfl⟩
      have c2 : ∀ p ∈ N0, p ≤ j ∨ j + g + 1 ≤ p := fun p hp => by
        by_contra hlt
        exact hmin (p - j - 1) (by omega)
          ⟨p, j, ((m0 _).1 hp).1, ((m0 _).1 hp).2, hj, by omega⟩
      have c3 : ∀ q ∈ Nm, q ≤ j ∨ j + g + 1 ≤ q := fun q hq => by
        by_contra hlt
        exact hmin (j + g - q) (by omega)
          ⟨j + g + 1, q, him, hi, ((mm _).1 hq).2, by omega⟩
      have hA : (N0.image fun p => p - 1).card = N0.card :=
        card_image_of_injOn fun p hp q hq (e : p - 1 = q - 1) => by
          have : p ≠ 0 := fun e => n0 (e ▸ hp)
          have : q ≠ 0 := fun e => n0 (e ▸ hq)
          omega
      have hdis : Disjoint (N0.image fun p => p - 1) Nm := disjoint_left.2 fun x hx hx' => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        have : p ≠ 0 := fun e => n0 (e ▸ hp)
        exact c1 (p - 1) (by rwa [Nat.sub_add_cancel (by omega)]) hx'
      have hsub : (N0.image fun p => p - 1) ∪ Nm ⊆ range (j + 1) ∪ Ico (j + g) m := fun x hx => by
        rw [mem_union, mem_range, mem_Ico]
        rcases mem_union.1 hx with hx | hx
        · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
          have : p ≠ 0 := fun e => n0 (e ▸ hp)
          have := ((m0 _).1 hp).1
          rcases c2 p hp with h1 | h1 <;> omega
        · have : x ≠ m := fun e => nm (e ▸ hx)
          have := ((mm _).1 hx).1
          rcases c3 x hx with h1 | h1 <;> omega
      have := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_union_of_disjoint hdis, hA, card_range, Nat.card_Ico] at this
      have := hc _ _ _ hC hi.symm (by rw [hlen]; omega)
      rw [hlen] at this
      omega
  · -- the neighbourhoods are separated: zigzag over bridges
    exfalso
    have hsep : ∀ i j, i ∈ N0 → j ∈ Nm → i ≤ j := fun i j hi hj => by
      by_contra hlt
      exact hov ⟨i - j - 1, i, j, ((m0 _).1 hi).1, ((m0 _).1 hi).2, ((mm _).1 hj).2, by omega⟩
    obtain ⟨a, ha, hamax⟩ := N0.exists_max_image id (card_pos.1 (by omega))
    obtain ⟨b, hb, hbmin⟩ := Nm.exists_min_image id (card_pos.1 (by omega))
    simp only [id] at hamax hbmin
    have hab := hsep a b ha hb
    have ha0 : a ≠ 0 := fun e => n0 (e ▸ ha)
    have hbm : b < m := lt_of_le_of_ne ((mm _).1 hb).1 fun e => nm (e ▸ hb)
    have hbr := fun t => br_exists h hcl (t := t)
    obtain ⟨s₀, hs₀, t₀, ht₀, ht₀m, hbr₀⟩ := hbr a (by omega) (by omega)
    obtain ⟨t₁, ht₁, hmax⟩ :=
      ((range (m + 1)).filter fun t' => ∃ s < a, Br G S v m s t').exists_max_image id
        ⟨t₀, by simp only [mem_filter, mem_range]; exact ⟨by omega, s₀, hs₀, hbr₀⟩⟩
    simp only [mem_filter, mem_range, id] at ht₁ hmax
    obtain ⟨ht₁m, s₁, hs₁, hbs⟩ := ht₁
    have hat : a < t₁ := lt_of_lt_of_le ht₀ (hmax t₀ ⟨by omega, s₀, hs₀, hbr₀⟩)
    obtain ⟨i, hi, himin⟩ :=
      ((range (m + 1)).filter fun p => s₁ < p ∧ G.Adj (v 0) (v p)).exists_min_image id
        ⟨a, by simp only [mem_filter, mem_range]; exact ⟨by omega, hs₁, ((m0 _).1 ha).2⟩⟩
    simp only [mem_filter, mem_range, id] at hi himin
    have hia : i ≤ a := himin a ⟨by omega, hs₁, ((m0 _).1 ha).2⟩
    obtain ⟨B, hB, hext⟩ := br_ext (show t₁ ≤ m by omega) hbs
    have hX := (segp h.toPA hia (by omega)).rev.app (segp h.toPA (Nat.zero_le s₁) (by omega))
      hi.2.2.symm fun x hx e => by
        rw [List.mem_reverse] at e
        obtain ⟨p, hp1, hp2, rfl⟩ := (mem_segp hia).1 e
        obtain ⟨q, -, hq2, e'⟩ := (mem_segp (Nat.zero_le s₁)).1 hx
        have := h.inj _ _ (by omega) (by omega) e'; omega
    have hXm : ∀ x ∈ ([v i] ++ seg v i a).reverse ++ ([v 0] ++ seg v 0 s₁),
        ∃ p ≤ a, x = v p := fun x hx => by
      rw [List.mem_append, List.mem_reverse, mem_segp hia, mem_segp (Nat.zero_le s₁)] at hx
      rcases hx with ⟨p, -, hp, rfl⟩ | ⟨p, -, hp, rfl⟩
      · exact ⟨p, hp, rfl⟩
      · exact ⟨p, by omega, rfl⟩
    have hW := hext _ _ hX (fun y hy hyX => by
        obtain ⟨⟨x₀, hx₀, -, hr⟩, -⟩ := hB y hy
        obtain ⟨p, hp, rfl⟩ := hXm y hyX
        exact (off_reach hx₀ hr).2 p (by omega) rfl) (fun e => by
        obtain ⟨p, hp, e'⟩ := hXm _ e
        have := h.inj _ _ (by omega) (by omega) e'; omega)
    have hInv : Inv G S v m b _ a t₁ := ⟨hW, hat, by omega, hab, fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact Or.inl (hXm x hx)
        · rcases List.mem_append.1 hx with hx | hx
          · obtain ⟨⟨x₀, r⟩, -⟩ := hB x hx
            exact Or.inr (Or.inr ⟨s₁, hs₁, x₀, r⟩)
          · exact Or.inr (Or.inl (List.mem_singleton.1 hx)),
      fun s hs t' ht' hb' => hmax t' ⟨by omega, s, hs, hb'⟩,
      by
        rw [List.mem_append, List.mem_append, mem_segp (Nat.zero_le s₁)]
        exact Or.inl (Or.inr ⟨0, le_rfl, Nat.zero_le _, rfl⟩),
      fun p hp hpa => by
        rw [List.mem_append, List.mem_append, List.mem_reverse, mem_segp hia,
          mem_segp (Nat.zero_le s₁)]
        have := hamax p ((m0 p).2 ⟨hp, hpa⟩)
        by_cases hps : p ≤ s₁
        · exact Or.inl (Or.inr ⟨p, Nat.zero_le _, hps, rfl⟩)
        · exact Or.inl (Or.inl ⟨p, himin p ⟨by omega, by omega, hpa⟩, this, rfl⟩)⟩
    obtain ⟨C, x, y, hC, hyx, c0, cm, cov0, covm⟩ := zig h hbr hbm ((mm _).1 hb).2
      (fun p hp hpa => hbmin p ((mm p).2 ⟨hp, hpa⟩)) hInv
    have hsub : (insert 0 N0 ∪ insert m Nm).image v ⊆ C.toFinset := fun x hx => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      rw [List.mem_toFinset]
      simp only [mem_union, mem_insert] at hp
      rcases hp with (rfl | hp) | (rfl | hp)
      · exact c0
      · exact cov0 p ((m0 p).1 hp).1 ((m0 p).1 hp).2
      · exact cm
      · exact covm p ((mm p).1 hp).1 ((mm p).1 hp).2
    have hinj : Set.InjOn v ↑(insert 0 N0 ∪ insert m Nm) := fun p hp q hq e => by
      simp only [coe_union, coe_insert, Set.mem_union, Set.mem_insert_iff, mem_coe] at hp hq
      exact h.inj p q (by rcases hp with (rfl | hp) | (rfl | hp) <;>
          first | omega | exact ((m0 _).1 hp).1 | exact ((mm _).1 hp).1)
        (by rcases hq with (rfl | hq) | (rfl | hq) <;>
          first | omega | exact ((m0 _).1 hq).1 | exact ((mm _).1 hq).1) e
    have h1 := card_le_card hsub
    rw [card_image_of_injOn hinj, List.toFinset_card_of_nodup hC.2.2.2] at h1
    have h2 := card_union_add_card_inter (insert 0 N0) (insert m Nm)
    have h3 : (insert 0 N0 ∩ insert m Nm).card ≤ 1 := card_le_one.2 fun p hp q hq => by
      simp only [mem_inter, mem_insert] at hp hq
      have p1 : p ≤ a := by rcases hp.1 with rfl | e; exacts [Nat.zero_le _, hamax p e]
      have p2 : b ≤ p := by rcases hp.2 with rfl | e; exacts [hbm.le, hbmin p e]
      have q1 : q ≤ a := by rcases hq.1 with rfl | e; exacts [Nat.zero_le _, hamax q e]
      have q2 : b ≤ q := by rcases hq.2 with rfl | e; exacts [hbm.le, hbmin q e]
      omega
    rw [card_insert_of_notMem n0, card_insert_of_notMem nm] at h2
    have := hc _ _ _ hC hyx (by omega)
    omega

end

section

section

variable {V : Type} {G : SimpleGraph V}

/-- From a path `v 0, …, v M` closing up to a cycle, a chord pattern
`v 0 ~ v s`, `v 1 ~ v (s + 2)` gives a cycle that misses exactly `v (s + 1)`. -/
lemma short_cyc {v : ℕ → V} {M s : ℕ} (h : PA G v M) (hM : 3 ≤ M) (hs1 : 1 ≤ s) (hs2 : s + 1 ≤ M)
    (h1 : G.Adj (v 0) (v s)) (h2 : s + 2 ≤ M → G.Adj (v 1) (v (s + 2)))
    (hcl : G.Adj (v M) (v 0)) : M ∈ G.cycleLengths := by
  have hA := (IsPth.single (G := G) (v 0)).app (segp h hs1 (by omega)).rev h1 fun a ha e => by
    rw [List.mem_reverse] at ha
    obtain ⟨i, hi1, hi2, rfl⟩ := (mem_segp hs1).1 ha
    rw [List.mem_singleton] at e
    have := h.inj _ _ (by omega) (Nat.zero_le _) e; omega
  rcases Nat.lt_or_ge (s + 1) M with hlt | hge
  · have hC := hA.app (segp h (show s + 2 ≤ M by omega) le_rfl) (h2 (by omega)) fun a ha e => by
      obtain ⟨i, hi1, hi2, rfl⟩ := (mem_segp (show s + 2 ≤ M by omega)).1 ha
      rw [List.mem_append, List.mem_singleton, List.mem_reverse, mem_segp hs1] at e
      rcases e with e | ⟨i', hi'1, hi'2, e⟩
      · have := h.inj _ _ hi2 (Nat.zero_le _) e; omega
      · have := h.inj _ _ (by omega) hi2 e; omega
    have hlen : ([v 0] ++ ([v 1] ++ seg v 1 s).reverse ++ ([v (s + 2)] ++ seg v (s + 2) M)).length
        = M := by
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
        len_seg]
      omega
    have := cyc_mem hC hcl (by rw [hlen]; exact hM)
    rwa [hlen] at this
  · have hlen : ([v 0] ++ ([v 1] ++ seg v 1 s).reverse).length = M := by
      simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
        len_seg]
      omega
    have := cyc_mem hA (h.adj 0 (by omega)).symm (by rw [hlen]; exact hM)
    rwa [hlen] at this

end

open Fin.NatCast Fin.CommRing in
/-- Bondy's lemma: a non-bipartite Hamiltonian graph without a cycle one shorter has fewer
than `m² / 4` edges. -/
theorem bondy {n : ℕ} (G : SimpleGraph (Fin (n + 4))) [DecidableRel G.Adj]
    (hnb : ¬ G.IsBipartite) (hH : cycleGraph (n + 4) ⊑ G) (hno : ¬ cycleGraph (n + 3) ⊑ G) :
    4 * G.edgeFinset.card < (n + 4) * (n + 4) := by
  classical
  obtain ⟨f⟩ := hH
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.1 f.injective
  have hadj : ∀ a : Fin (n + 4), G.Adj (f a) (f (a + 1)) := fun a =>
    f.toHom.map_adj (cycleGraph_adj'.2 (Or.inr (by simp)))
  have hcast : ((n : ℕ) : Fin (n + 4)) + 4 = 0 := by
    have : ((n + 4 : ℕ) : Fin (n + 4)) = 0 := by simp
    push_cast at this
    exact this
  -- the two chords `j ~ k`, `j + 1 ~ k + 2` never occur together
  have hnone : ∀ j k : Fin (n + 4), G.Adj (f j) (f k) → G.Adj (f (j + 1)) (f (k + 2)) → False := by
    intro j k h1 h2
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℕ, s < n + 4 ∧ k = j + (s : Fin (n + 4)) :=
      ⟨(k - j).val, (k - j).isLt, by simp⟩
    have hP : PA G (fun i : ℕ => f (j + (i : Fin (n + 4)))) (n + 3) :=
      ⟨fun i _ => by simpa [add_assoc] using hadj (j + (i : Fin (n + 4))),
        fun i i' hi hi' e => by
          have := congrArg Fin.val (add_left_cancel (hbij.1 e))
          simpa [Nat.mod_eq_of_lt (show i < n + 4 by omega),
            Nat.mod_eq_of_lt (show i' < n + 4 by omega)] using this⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp at h1
    rcases Nat.lt_or_ge s (n + 3) with hs3 | hs3
    · refine hno ((cycleGraph_isContained_iff (by omega)).2
        (short_cyc hP (by omega) hs0 (by omega) (by simpa using h1)
          (fun _ => by simpa [add_assoc] using h2) ?_))
      have := hadj (j + ((n + 3 : ℕ) : Fin (n + 4)))
      have e : j + ((n + 3 : ℕ) : Fin (n + 4)) + 1 = j := by
        push_cast; linear_combination hcast
      rw [e] at this
      simpa using this
    · obtain rfl : s = n + 3 := by omega
      have e : j + ((n + 3 : ℕ) : Fin (n + 4)) + 2 = j + 1 := by
        push_cast; linear_combination hcast
      rw [e] at h2
      exact G.loopless.irrefl _ h2
  -- degrees of consecutive vertices of the cycle
  have hAB : ∀ j : Fin (n + 4), G.degree (f j) + G.degree (f (j + 1)) =
      ((univ.filter fun k => G.Adj (f j) (f k)) ∪
        (univ.filter fun k => G.Adj (f (j + 1)) (f (k + 2)))).card := by
    intro j
    have hA : G.degree (f j) = (univ.filter fun k => G.Adj (f j) (f k)).card := by
      rw [← G.card_neighborFinset_eq_degree,
        ← card_image_of_injective (univ.filter fun k => G.Adj (f j) (f k)) hbij.1]
      congr 1; ext x
      simp only [mem_neighborFinset, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · intro h; obtain ⟨k, rfl⟩ := hbij.2 x; exact ⟨k, h, rfl⟩
      · rintro ⟨k, h, rfl⟩; exact h
    have hB : G.degree (f (j + 1)) =
        (univ.filter fun k => G.Adj (f (j + 1)) (f (k + 2))).card := by
      rw [← G.card_neighborFinset_eq_degree,
        ← card_image_of_injective (univ.filter fun k => G.Adj (f (j + 1)) (f (k + 2)))
          (hbij.1.comp (add_left_injective (2 : Fin (n + 4))))]
      congr 1; ext x
      simp only [mem_neighborFinset, mem_image, mem_filter, mem_univ, true_and, Function.comp]
      constructor
      · intro h; obtain ⟨k, rfl⟩ := hbij.2 x; exact ⟨k - 2, by simpa using h, by simp⟩
      · rintro ⟨k, h, rfl⟩; exact h
    rw [hA, hB, ← card_union_of_disjoint (disjoint_filter.2 fun k _ h1 h2 => hnone j k h1 h2)]
  have hdeg : ∀ j : Fin (n + 4), G.degree (f j) + G.degree (f (j + 1)) ≤ n + 4 := fun j => by
    rw [hAB j]; exact (card_le_univ _).trans (by simp)
  have hsum : ∑ j : Fin (n + 4), (G.degree (f j) + G.degree (f (j + 1))) =
      4 * G.edgeFinset.card := by
    rw [sum_add_distrib]
    have e1 : ∑ j, G.degree (f j) = 2 * G.edgeFinset.card := by
      rw [← G.sum_degrees_eq_twice_card_edges]; exact hbij.sum_comp fun v => G.degree v
    have e2 : ∑ j : Fin (n + 4), G.degree (f (j + 1)) = 2 * G.edgeFinset.card := by
      rw [← e1]; exact Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 4))) fun j => G.degree (f j)
    omega
  by_contra hge
  have heq : ∀ j, G.degree (f j) + G.degree (f (j + 1)) = n + 4 := by
    by_contra hne
    push Not at hne
    obtain ⟨j₀, hj₀⟩ := hne
    have := sum_lt_sum (fun j _ => hdeg j) ⟨j₀, mem_univ _, lt_of_le_of_ne (hdeg j₀) hj₀⟩
    rw [hsum] at this
    simp at this
    omega
  have hall : ∀ j k, G.Adj (f j) (f k) ∨ G.Adj (f (j + 1)) (f (k + 2)) := fun j k => by
    have := eq_univ_of_card _ (by rw [← hAB j, heq j]; simp)
    have hk := mem_univ k
    rw [← this] at hk
    simpa using hk
  -- so adjacency along the cycle depends only on the parity of the distance
  have hpar : ∀ t : ℕ, ∀ a : Fin (n + 4),
      G.Adj (f a) (f (a + ((t + 1 : ℕ) : Fin (n + 4)))) ↔ Even t := by
    intro t
    induction t with
    | zero => intro a; simpa using hadj a
    | succ t ih =>
      intro a
      have h1 := hall (a - 1) (a - 1 + ((t + 1 : ℕ) : Fin (n + 4)))
      have h2 := hnone (a - 1) (a - 1 + ((t + 1 : ℕ) : Fin (n + 4)))
      have e2 : a - 1 + ((t + 1 : ℕ) : Fin (n + 4)) + 2 = a + ((t + 1 + 1 : ℕ) : Fin (n + 4)) := by
        push_cast; ring
      rw [sub_add_cancel, e2] at h1 h2
      rw [Nat.even_add_one, ← ih (a - 1)]
      tauto
  have hev : Even (n + 4) := by
    have := hpar (n + 3) 0
    rw [show ((n + 3 + 1 : ℕ) : Fin (n + 4)) = 0 by simp] at this
    have h3 : ¬ Even (n + 3) := fun h => G.loopless.irrefl (f 0) (by simpa using this.2 h)
    rw [show n + 4 = n + 3 + 1 by rfl, Nat.even_add_one]
    exact h3
  refine hnb ⟨Coloring.mk (fun x => (⟨((Equiv.ofBijective f hbij).symm x).val % 2,
    Nat.mod_lt _ two_pos⟩ : Fin 2)) ?_⟩
  intro x y hxy hc
  obtain ⟨a, rfl⟩ := hbij.2 x
  obtain ⟨b, rfl⟩ := hbij.2 y
  have hc' : a.val % 2 = b.val % 2 := by
    have := congrArg Fin.val hc
    simpa [Equiv.ofBijective_symm_apply_apply] using this
  have hb : b = a + (((b - a).val : ℕ) : Fin (n + 4)) := by simp
  rcases Nat.eq_zero_or_pos (b - a).val with h0 | hpos
  · rw [h0] at hb
    simp at hb
    exact G.loopless.irrefl _ (hb ▸ hxy)
  · obtain ⟨t, ht⟩ : ∃ t, (b - a).val = t + 1 := ⟨(b - a).val - 1, by omega⟩
    have ht4 : t + 1 < n + 4 := ht ▸ (b - a).isLt
    have hodd := (hpar t a).1 (by rw [← ht, ← hb]; exact hxy)
    have hv : b.val = (a.val + (t + 1)) % (n + 4) := by
      conv_lhs => rw [hb, ht]
      simp [Fin.val_add, Nat.mod_eq_of_lt ht4]
    obtain ⟨q, hq⟩ := hev
    obtain ⟨r, hr⟩ := hodd
    have ha := a.isLt
    rcases Nat.lt_or_ge (a.val + (t + 1)) (n + 4) with h | h
    · rw [Nat.mod_eq_of_lt h] at hv; omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hv; omega

end

section

/-- High degrees and no cut vertex give a cycle longer than `k`. -/
lemma long_cyc {m k : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hk : 2 ≤ k) (hkm : k < m)
    (hdeg : ∀ v, k < 2 * G.degree v)
    (hcl : ∀ z, ∀ A : Finset (Fin m), z ∉ A → A.Nonempty → (∃ w, w ∉ A ∧ w ≠ z) →
      ∃ u ∈ A, ∃ w, w ∉ A ∧ w ≠ z ∧ G.Adj u w) : ∃ c, k < c ∧ cycleGraph c ⊑ G := by
  by_contra hno
  have : NeZero m := ⟨by omega⟩
  have := core (G := G) hk (fun l x y h ha h3 => by
      by_contra hlt
      exact hno ⟨l.length, by omega, (cycleGraph_isContained_iff h3).2 (cyc_mem h ha h3)⟩)
    (S := univ) ⟨0, mem_univ _⟩
    (fun x _ => by
      have := hdeg x
      rwa [← card_neighborFinset_eq_degree, neighborFinset_eq_filter] at this)
    (fun z _ A _ hz hA hw => by
      obtain ⟨w, -, a, b⟩ := hw
      obtain ⟨u, hu, w, h1, h2, h3⟩ := hcl z A hz hA ⟨w, a, b⟩
      exact ⟨u, hu, w, mem_univ _, h1, h2, h3⟩)
  rw [card_univ, Fintype.card_fin] at this
  omega

/-- Dirac's theorem, Bondy's lemma and Dirac's long cycle theorem. -/
theorem backbone :
    (∀ m : ℕ, 3 ≤ m → ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ v : Fin m, m ≤ 2 * G.degree v) → cycleGraph m ⊑ G) ∧
    (∀ m : ℕ, 4 ≤ m → ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      ¬ G.IsBipartite → cycleGraph m ⊑ G → ¬ (cycleGraph (m - 1) ⊑ G) →
      4 * G.edgeFinset.card < m * m) ∧
    (∀ m d : ℕ, 2 ≤ d → 3 ≤ m → ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ v : Fin m, (G.induce {u | u ≠ v}).Connected) →
      (∀ v : Fin m, d ≤ G.degree v) →
      ∃ c : ℕ, min m (2 * d) ≤ c ∧ cycleGraph c ⊑ G) := by
  refine ⟨fun m hm G _ hD => ?_, fun m hm G _ hnb hH hno => ?_, fun m d hd hm G _ hconn hD => ?_⟩
  · obtain ⟨c, hc, ⟨f⟩⟩ := long_cyc G (k := m - 1) (by omega) (by omega)
      (fun v => by have := hD v; omega) (fun z A hz hA hw => by
        obtain ⟨a, ha⟩ := hA
        obtain ⟨w, hwA, hwz⟩ := hw
        by_cases haw : G.Adj a w
        · exact ⟨a, ha, w, hwA, hwz, haw⟩
        have hne : a ≠ w := fun e => hwA (e ▸ ha)
        have h1 := card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset w)
        have h2 : (G.neighborFinset a ∪ G.neighborFinset w).card ≤ m - 2 := by
          have hs : G.neighborFinset a ∪ G.neighborFinset w ⊆ (univ.erase a).erase w :=
            fun x hx => by
              simp only [mem_union, mem_neighborFinset] at hx
              simp only [mem_erase, mem_univ, and_true]
              rcases hx with hx | hx
              · exact ⟨fun e => haw (e ▸ hx), hx.ne'⟩
              · exact ⟨hx.ne', fun e => haw (e ▸ hx.symm)⟩
          have := card_le_card hs
          rw [card_erase_of_mem (mem_erase.2 ⟨hne.symm, mem_univ _⟩),
            card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
          omega
        have := hD a
        have := hD w
        simp only [card_neighborFinset_eq_degree] at h1
        obtain ⟨c, hc, hcz⟩ := exists_mem_ne
          (show 1 < (G.neighborFinset a ∩ G.neighborFinset w).card by omega) z
        rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hc
        by_cases hcA : c ∈ A
        · exact ⟨c, hcA, w, hwA, hwz, hc.2.symm⟩
        · exact ⟨a, ha, c, hcA, hcz, hc.1⟩)
    have := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at this
    obtain rfl : c = m := by omega
    exact ⟨f⟩
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
    exact bondy G hnb hH hno
  · obtain ⟨c, hc, hG⟩ := long_cyc G (k := min m (2 * d) - 1) (by omega) (by omega)
      (fun v => by have := hD v; omega) (fun z A hz hA hw => by
        obtain ⟨a, ha⟩ := hA
        obtain ⟨w, hwA, hwz⟩ := hw
        have haz : a ≠ z := fun e => hz (e ▸ ha)
        obtain ⟨p⟩ := (hconn z).preconnected ⟨a, haz⟩ ⟨w, hwz⟩
        obtain ⟨e, -, h1, h2⟩ := p.exists_boundary_dart {x | x.1 ∈ A} ha hwA
        exact ⟨e.fst.1, h1, e.snd.1, h2, e.snd.2, e.adj⟩)
    exact ⟨c, by omega, hG⟩

end

end EG

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 :=
  EG.backbone
