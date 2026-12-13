import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1

/-!
A maximal edge incidence forces a unique turn at each vertex, so the nine-cycles
partition the graph. Their external edges form a matching. A pair of polygons
cannot be linked three times by the girth bound, and vertex transitivity and
the odd polygon size then exclude double links.

In the resulting simple quotient, extend a path by turns of cyclic distances
one, three, one, four in order, choosing either sign. A return to a polygon at
least four steps back gives a power of two among the possible lifted lengths.
If both signs return nearer, they must return two and three steps back.
The resulting two triangles and quadrilateral cannot all avoid the forbidden lengths.
-/

-- Uses cycle_of_ring from reductions/Erdos64.erdos_64.R4.lean (Apache-2.0).
open SimpleGraph

private lemma uniform_continuation {V : Type} {G : SimpleGraph V}
    (h : ∀ c d : (cycleGraph 9).Copy G, c 0 = d 0 → c 1 = d 1 →
      c 2 = d 2 ∨ c 8 = d 8) (a b : V) :
    (∀ c d : (cycleGraph 9).Copy G, c 0 = a → c 1 = b → d 0 = a → d 1 = b →
      c 2 = d 2) ∨
    (∀ c d : (cycleGraph 9).Copy G, c 0 = a → c 1 = b → d 0 = a → d 1 = b →
      c 8 = d 8) := by
  by_cases f : ∀ c d : (cycleGraph 9).Copy G, c 0 = a → c 1 = b → d 0 = a → d 1 = b →
      c 2 = d 2
  · exact Or.inl f
  · push Not at f
    obtain ⟨p, q, p₀, p₁, q₀, q₁, hpq⟩ := f
    right
    intro c d c₀ c₁ d₀ d₁
    have fixed (z : (cycleGraph 9).Copy G) (z₀ : z 0 = a) (z₁ : z 1 = b) :
        z 8 = p 8 := by
      have hp := h z p (z₀.trans p₀.symm) (z₁.trans p₁.symm)
      have hq := h z q (z₀.trans q₀.symm) (z₁.trans q₁.symm)
      have hr := h p q (p₀.trans q₀.symm) (p₁.trans q₁.symm)
      grind
    exact (fixed c c₀ c₁).trans (fixed d d₀ d₁).symm

private abbrev Nine {V : Type} (G : SimpleGraph V) := (cycleGraph 9).Copy G

private def edgeOn {V : Type} {G : SimpleGraph V} (c : Nine G) (a b : V) : Prop :=
  ∃ i : Fin 9, (c i = a ∧ c (i + 1) = b) ∨ (c i = b ∧ c (i + 1) = a)

private lemma edgeOn_swap {V : Type} {G : SimpleGraph V} {c : Nine G} {a b : V} :
    edgeOn c a b ↔ edgeOn c b a := by
  simp only [edgeOn, or_comm]

private def rotateNine {V : Type} {G : SimpleGraph V} (c : Nine G) (i : Fin 9) : Nine G where
  toHom := ⟨fun j ↦ c (i+j), fun {j k} h ↦ c.toHom.map_rel' <|
    (show ∀ i j k : Fin 9, (cycleGraph 9).Adj j k → (cycleGraph 9).Adj (i+j) (i+k) by decide) i j k h⟩
  injective' := fun _ _ h ↦ add_left_cancel (c.injective h)

private def flipNine {V : Type} {G : SimpleGraph V} (c : Nine G) : Nine G where
  toHom := ⟨fun j ↦ c (1-j), fun {j k} h ↦ c.toHom.map_rel' <|
    (show ∀ j k : Fin 9, (cycleGraph 9).Adj j k → (cycleGraph 9).Adj (1-j) (1-k) by decide) j k h⟩
  injective' := fun _ _ h ↦ sub_right_inj.mp (c.injective h)

private lemma normalizeNine {V : Type} {G : SimpleGraph V} {c : Nine G} {a b : V}
    (h : edgeOn c a b) :
    ∃ d : Nine G, d 0 = a ∧ d 1 = b ∧ edgeOn c a (d 8) ∧ edgeOn c b (d 2) := by
  obtain ⟨i, hi | hi⟩ := h
  · refine ⟨rotateNine c i, ?_, hi.2, ⟨i+8, Or.inr ⟨rfl, ?_⟩⟩, i+1, Or.inl ⟨hi.2, ?_⟩⟩
    · change c (i+0) = a
      simpa using hi.1
    · rw [show i+8+1=i from (show ∀ i : Fin 9, i+8+1=i by decide) i]
      exact hi.1
    · change c (i+1+1) = c (i+2)
      rw [add_assoc]
      rfl
  · refine ⟨flipNine (rotateNine c i), ?_, ?_, ⟨i+1, Or.inl ⟨hi.2, ?_⟩⟩,
      i+8, Or.inr ⟨?_, ?_⟩⟩
    · change c (i+(1-0)) = a
      simpa using hi.2
    · change c (i+(1-1)) = b
      simpa using hi.1
    · change c (i+1+1) = c (i+(1-8))
      rw [add_assoc]
      rfl
    · rfl
    · rw [show i+8+1=i from (show ∀ i : Fin 9, i+8+1=i by decide) i]
      exact hi.1

private noncomputable def edgeCopies {V : Type} [Fintype V] {G : SimpleGraph V}
    (a b : V) : Finset (Nine G) := by
  classical exact Finset.univ.filter (fun c ↦ edgeOn c a b)

private lemma mem_edgeCopies {V : Type} [Fintype V] {G : SimpleGraph V}
    {c : Nine G} {a b : V} : c ∈ edgeCopies a b ↔ edgeOn c a b := by
  classical simp [edgeCopies]

private lemma saturatedTurn {V : Type} [Fintype V] {G : SimpleGraph V}
    (exists9 : cycleGraph 9 ⊑ G)
    (shared : ∀ c d : Nine G, c 0 = d 0 → c 1 = d 1 → c 2 = d 2 ∨ c 8 = d 8) :
    ∃ x a b : V, a ≠ b ∧ G.Adj x a ∧ G.Adj x b ∧
      (∀ c : Nine G, edgeOn c x a ↔ edgeOn c x b) := by
  classical
  obtain ⟨base⟩ := exists9
  let : Nonempty V := ⟨base 0⟩
  obtain ⟨⟨a,b⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (V × V))
    (fun p ↦ (edgeCopies (G := G) p.1 p.2).card) Finset.univ_nonempty
  have bound (x y : V) : (edgeCopies (G := G) x y).card ≤ (edgeCopies (G := G) a b).card :=
    hmax (x,y) (Finset.mem_univ _)
  have pos : (edgeCopies (G := G) (base 0) (base 1)).Nonempty :=
    ⟨base, mem_edgeCopies.mpr ⟨0, Or.inl ⟨rfl,rfl⟩⟩⟩
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr pos) (bound _ _))
  obtain ⟨d, d₀, d₁, _, _⟩ := normalizeNine (mem_edgeCopies.mp hc)
  have adj (i j : Fin 9) (h : (cycleGraph 9).Adj i j) : G.Adj (d i) (d j) := d.toHom.map_rel' h
  have eq_of_subset (x y : V)
      (h : ∀ z : Nine G, edgeOn z a b → edgeOn z x y) :
      edgeCopies (G := G) a b = edgeCopies (G := G) x y :=
    Finset.eq_of_subset_of_card_le (fun z hz ↦ mem_edgeCopies.mpr (h z (mem_edgeCopies.mp hz)))
      (bound _ _)
  rcases uniform_continuation shared a b with hf | hf
  · have eq := eq_of_subset b (d 2) (by
      intro z hz
      obtain ⟨e,e₀,e₁,_,he⟩ := normalizeNine hz
      rwa [hf e d e₀ e₁ d₀ d₁] at he)
    refine ⟨b,a,d 2, d₀ ▸ (d.injective.ne (by decide)), d₁ ▸ d₀ ▸ adj 1 0 (by decide),
      d₁ ▸ adj 1 2 (by decide), fun z ↦ ?_⟩
    rw [edgeOn_swap (a := b) (b := a), ← mem_edgeCopies, ← mem_edgeCopies, eq]
  · have eq := eq_of_subset a (d 8) (by
      intro z hz
      obtain ⟨e,e₀,e₁,he,_⟩ := normalizeNine hz
      rwa [hf e d e₀ e₁ d₀ d₁] at he)
    refine ⟨a,b,d 8, d₁ ▸ (d.injective.ne (by decide)), d₀ ▸ d₁ ▸ adj 0 1 (by decide),
      d₀ ▸ adj 0 8 (by decide), fun z ↦ ?_⟩
    rw [← mem_edgeCopies, ← mem_edgeCopies, eq]

private lemma everyTurn {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (deg : ∀ x, G.degree x = 3)
    (vt : ∀ x y, ∃ g : G ≃g G, g x = y) (exists9 : cycleGraph 9 ⊑ G)
    (shared : ∀ c d : Nine G, c 0 = d 0 → c 1 = d 1 → c 2 = d 2 ∨ c 8 = d 8) :
    ∀ x : V, ∃ a b : V, a ≠ b ∧
      ∀ (c : Nine G) (i : Fin 9), c i = x →
        (c (i+1) = a ∧ c (i+8) = b) ∨ (c (i+1) = b ∧ c (i+8) = a) := by
  classical
  obtain ⟨v,a,b,hab,ha,hb,hsat⟩ := saturatedTurn exists9 shared
  have touch (c : Nine G) (i : Fin 9) (hi : c i = v) :
      edgeOn c v (c (i+1)) ∧ edgeOn c v (c (i+8)) := by
    refine ⟨⟨i, Or.inl ⟨hi,rfl⟩⟩, i+8, Or.inr ⟨rfl, ?_⟩⟩
    rwa [show i+8+1=i from (show ∀ i : Fin 9, i+8+1=i by decide) i]
  have only (c : Nine G) (i : Fin 9) (hi : c i = v) (y : V) (hy : edgeOn c v y) :
      y = c (i+1) ∨ y = c (i+8) := by
    obtain ⟨j,hj | hj⟩ := hy
    · have hji := c.injective (hj.1.trans hi.symm)
      simpa [hji] using Or.inl (b := y = c (j+8)) hj.2.symm
    · have hji := c.injective (hj.2.trans hi.symm)
      have jeq : j = i+8 := (show ∀ i j : Fin 9, j+1=i → j=i+8 by decide) i j hji
      exact Or.inr (hj.1.symm.trans (congrArg c jeq))
  have localTurn (c : Nine G) (i : Fin 9) (hi : c i = v) :
      (c (i+1) = a ∧ c (i+8) = b) ∨ (c (i+1) = b ∧ c (i+8) = a) := by
    have hne : c (i+1) ≠ c (i+8) := c.injective.ne ((show ∀ i : Fin 9, i+1 ≠ i+8 by decide) i)
    have hfirst : G.Adj v (c (i+1)) := hi ▸ c.toHom.map_rel' ((show ∀ i : Fin 9,
      (cycleGraph 9).Adj i (i+1) by decide) i)
    have hsecond : G.Adj v (c (i+8)) := hi ▸ c.toHom.map_rel' ((show ∀ i : Fin 9,
      (cycleGraph 9).Adj i (i+8) by decide) i)
    have hit : edgeOn c v a ∨ edgeOn c v b := by
      by_contra! h
      have ht := touch c i hi
      have h₁ : c (i+1) ≠ a := fun he ↦ h.1 (he ▸ ht.1)
      have h₂ : c (i+1) ≠ b := fun he ↦ h.2 (he ▸ ht.1)
      have h₃ : c (i+8) ≠ a := fun he ↦ h.1 (he ▸ ht.2)
      have h₄ : c (i+8) ≠ b := fun he ↦ h.2 (he ▸ ht.2)
      have sub : ({c (i+1), c (i+8), a, b} : Finset V) ⊆ G.neighborFinset v := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> simp [*]
      have bound := Finset.card_le_card sub
      rw [SimpleGraph.card_neighborFinset_eq_degree, deg] at bound
      simp [hne,h₁,h₂,h₃,h₄,hab] at bound
    have e₁ : edgeOn c v a := hit.elim id (hsat c).mpr
    have e₂ := (hsat c).mp e₁
    have o₁ := only c i hi a e₁
    have o₂ := only c i hi b e₂
    grind
  intro x
  obtain ⟨g,hg⟩ := vt v x
  refine ⟨g a,g b,g.injective.ne hab,fun c i hi ↦ ?_⟩
  have hv : (g.symm.toCopy.comp c) i = v := by
    change g.symm (c i) = v
    rw [hi, ← hg, g.symm_apply_apply]
  have hl := localTurn (g.symm.toCopy.comp c) i hv
  change (g.symm (c (i+1)) = a ∧ g.symm (c (i+8)) = b) ∨
    (g.symm (c (i+1)) = b ∧ g.symm (c (i+8)) = a) at hl
  simpa only [← RelIso.symm_apply_eq] using hl

private def FixedNine {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ x : V, ∃ a b : V, a ≠ b ∧
    ∀ (c : Nine G) (i : Fin 9), c i = x →
      (c (i+1) = a ∧ c (i+8) = b) ∨ (c (i+1) = b ∧ c (i+8) = a)

open Fin.NatCast in
private lemma rangeNine {V : Type} {G : SimpleGraph V} (fixed : FixedNine G) (c d : Nine G)
    {i j : Fin 9} (meet : c i = d j) : Set.range c = Set.range d := by
  suffices sub : ∀ (c d : Nine G) (i j : Fin 9), c i = d j → Set.range c ⊆ Set.range d from
    Set.Subset.antisymm (sub c d i j meet) (sub d c j i meet.symm)
  intro c d i j h
  have step (k : Fin 9) (hit : c k ∈ Set.range d) : c (k+1) ∈ Set.range d := by
    obtain ⟨l,hl⟩ := hit
    obtain ⟨a,b,_,turn⟩ := fixed (c k)
    have hc := turn c k rfl
    have hd := turn d l hl
    rcases hc with hc|hc <;> rcases hd with hd|hd
    · exact ⟨l+1,hd.1.trans hc.1.symm⟩
    · exact ⟨l+8,hd.2.trans hc.1.symm⟩
    · exact ⟨l+8,hd.2.trans hc.1.symm⟩
    · exact ⟨l+1,hd.1.trans hc.1.symm⟩
  have allSteps (n : ℕ) : c (i + (n : Fin 9)) ∈ Set.range d := by
    induction n with
    | zero => simpa using (show c i ∈ Set.range d from ⟨j,h.symm⟩)
    | succ n ih => simpa [Nat.cast_succ,add_assoc] using step _ ih
  rintro _ ⟨k,rfl⟩
  simpa using allSteps (k-i).val

private def feasibleNine : List ℕ → ℕ → Bool
  | [], k => k == 0
  | d::ds, k => (decide (d+1 ≤ k) && feasibleNine ds (k-(d+1))) ||
      (decide (10-d ≤ k) && feasibleNine ds (k-(10-d)))

private lemma feasible_left (d : ℕ) (ds : List ℕ) (k : ℕ) (h : feasibleNine ds k) :
    feasibleNine (d::ds) (k+(d+1)) := by
  simp [feasibleNine,h]

private lemma feasible_right (d : ℕ) (ds : List ℕ) (k : ℕ) (h : feasibleNine ds k) :
    feasibleNine (d::ds) (k+(10-d)) := by
  simp [feasibleNine,h]

private def turnNine (p : Fin 4) : ℕ := ![1,3,1,4] p

private def turnSeq (p : Fin 4) : ℕ → List ℕ
  | 0 => []
  | n+1 => turnNine p :: turnSeq (p-1) n

private lemma four_more (p : Fin 4) (n : ℕ) (x k : ℕ) (h : feasibleNine (turnSeq p n ++ [x]) k) :
    feasibleNine (turnSeq p (n+4) ++ [x]) (k+13) ∧
    feasibleNine (turnSeq p (n+4) ++ [x]) (k+31) := by
  have ph : p-1-1-1-1 = p := (show ∀ p : Fin 4, p-1-1-1-1=p by decide) p
  have hlo : 1 + turnNine (p-1-1-1) + (turnNine (p-1-1)+1) + (turnNine (p-1)+1) +
      (turnNine p+1) = 13 :=
    (show ∀ p : Fin 4, 1 + turnNine (p-1-1-1) + (turnNine (p-1-1)+1) + (turnNine (p-1)+1) +
      (turnNine p+1) = 13 by decide) p
  have hhi : (10-turnNine (p-1-1-1)) + (10-turnNine (p-1-1)) + (10-turnNine (p-1)) +
      (10-turnNine p) = 31 :=
    (show ∀ p : Fin 4, (10-turnNine (p-1-1-1)) + (10-turnNine (p-1-1)) + (10-turnNine (p-1)) +
      (10-turnNine p) = 31 by decide) p
  simp only [turnSeq, List.cons_append, ph]
  constructor
  · rw [show k+13 = k+(turnNine (p-1-1-1)+1)+(turnNine (p-1-1)+1)+(turnNine (p-1)+1)+(turnNine p+1) by omega]
    exact feasible_left _ _ _ (feasible_left _ _ _ (feasible_left _ _ _ (feasible_left _ _ _ h)))
  · rw [show k+31 = k+(10-turnNine (p-1-1-1))+(10-turnNine (p-1-1))+(10-turnNine (p-1))+(10-turnNine p) by omega]
    exact feasible_right _ _ _ (feasible_right _ _ _ (feasible_right _ _ _ (feasible_right _ _ _ h)))

private def nineMask : List ℕ → ℕ
  | [] => 1
  | d::ds => let s := nineMask ds; (s <<< (d+1)) ||| (s <<< (10-d))

private lemma mask_feasible (ds : List ℕ) (k : ℕ) : (nineMask ds).testBit k = feasibleNine ds k := by
  induction ds generalizing k with
  | nil => cases k <;> simp [nineMask,feasibleNine,Nat.testBit_succ]
  | cons d ds ih => simp only [nineMask,Nat.testBit_or,Nat.testBit_shiftLeft,ih,feasibleNine,ge_iff_le]

private def baseLow (r : Fin 4) : ℕ := ![31,36,38,42] r

set_option maxHeartbeats 2000000 in
private lemma base_interval_dec : ∀ p r x : Fin 4, ∀ t : Fin 43, t.val ≤ baseLow r →
    (nineMask (turnSeq p (8+r.val) ++ [x.val+1])).testBit (baseLow r+t.val) := by decide

private lemma long_interval (p : Fin 4) (n x : ℕ) (hn : 8 ≤ n) (hx : 1 ≤ x) (hx' : x ≤ 4) :
    ∃ a : ℕ, 18 ≤ a ∧ ∀ k, a ≤ k → k ≤ 2*a → feasibleNine (turnSeq p n ++ [x]) k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 12
    · let r : Fin 4 := ⟨n-8,by omega⟩
      let y : Fin 4 := ⟨x-1,by omega⟩
      have hr : 8+r.val = n := by dsimp [r]; omega
      have hy : y.val+1=x := by dsimp [y]; omega
      have ha := (show ∀ r : Fin 4, 18 ≤ baseLow r ∧ baseLow r ≤ 42 by decide) r
      refine ⟨baseLow r,ha.1,fun k lo hi ↦ ?_⟩
      let t : Fin 43 := ⟨k-baseLow r,by omega⟩
      have ht : t.val ≤ baseLow r := by dsimp [t]; omega
      have h := base_interval_dec p r y t ht
      rwa [mask_feasible,hr,hy,show baseLow r+t.val=k by dsimp [t]; omega] at h
    · obtain ⟨a,ha,h⟩ := ih (n-4) (by omega) (by omega)
      refine ⟨a+13,by omega,fun k hk hk' ↦ ?_⟩
      have hn4 : n-4+4=n := by omega
      by_cases low : k ≤ 2*a+13
      · have e := (four_more p (n-4) x (k-13) (h _ (by omega) (by omega))).1
        rwa [hn4,show k-13+13=k by omega] at e
      · have e := (four_more p (n-4) x (k-31) (h _ (by omega) (by omega))).2
        rwa [hn4,show k-31+31=k by omega] at e

private lemma dyadic_in_interval {a : ℕ} (ha : 4 ≤ a) : ∃ k : ℕ, 2 ≤ k ∧ a ≤ 2^k ∧ 2^k ≤ 2*a := by
  let k := Nat.clog 2 a
  have lo : a ≤ 2^k := Nat.le_pow_clog (by decide) a
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at lo <;> omega
  have hsmall : k-1 < k := by omega
  have hb := (Nat.lt_clog_iff_pow_lt (b := 2) (by decide)).mp hsmall
  refine ⟨k,hk,lo,?_⟩
  calc
    2^k = 2^(k-1+1) := by congr 1; omega
    _ ≤ 2*a := by rw [pow_succ]; omega

private lemma periodic_power (p : Fin 4) (n x : ℕ) (hn : 4 ≤ n) (hx : 1 ≤ x) (hx' : x ≤ 4) :
    ∃ k : ℕ, 2 ≤ k ∧ feasibleNine (turnSeq p n ++ [x]) (2^k) := by
  by_cases big : 8 ≤ n
  · obtain ⟨a,ha,h⟩ := long_interval p n x big hx hx'
    obtain ⟨k,hk,lo,hi⟩ := dyadic_in_interval (by omega : 4 ≤ a)
    exact ⟨k,hk,h _ lo hi⟩
  · let r : Fin 4 := ⟨n-4,by omega⟩
    let y : Fin 4 := ⟨x-1,by omega⟩
    have small : ∀ p r y : Fin 4, ∃ j : Fin 5,
        (nineMask (turnSeq p (4+r.val) ++ [y.val+1])).testBit (2^(j.val+2)) := by decide
    obtain ⟨j,h⟩ := small p r y
    rw [mask_feasible,show 4+r.val=n by dsimp [r]; omega,show y.val+1=x by dsimp [y]; omega] at h
    exact ⟨j.val+2,by omega,h⟩

private def distNine (i j : Fin 9) : ℕ := min (j-i).val (i-j).val

private def arcListNine (i j : Fin 9) (long : Bool) : List (Fin 9) :=
  if decide ((j-i).val ≤ (i-j).val) != long then
    (List.range ((j-i).val+1)).map (fun k ↦ i + Fin.ofNat 9 k)
  else
    (List.range ((i-j).val+1)).map (fun k ↦ i - Fin.ofNat 9 k)

private lemma nine_arcs : ∀ (i j : Fin 9) (long : Bool), i ≠ j →
    let l := arcListNine i j long
    l.Nodup ∧ l.IsChain (cycleGraph 9).Adj ∧ l.head? = some i ∧ l.getLast? = some j ∧
      l.length = (if long then 10-distNine i j else distNine i j+1) := by decide

private structure NineLeg {V : Type} (G : SimpleGraph V) where
  c : Nine G
  start : Fin 9
  stop : Fin 9

private def NineLeg.dist {V : Type} {G : SimpleGraph V} (u : NineLeg G) : ℕ :=
  distNine u.start u.stop

private def NineLeg.link {V : Type} {G : SimpleGraph V} (u v : NineLeg G) : Prop :=
  G.Adj (u.c u.stop) (v.c v.start)

private def NineLeg.apart {V : Type} {G : SimpleGraph V} (u v : NineLeg G) : Prop :=
  Disjoint (Set.range u.c) (Set.range v.c)

private def SegmentNine {V : Type} (G : SimpleGraph V) (P : List V) (x y : V) (k : ℕ) : Prop :=
  P.length = k ∧ P.Nodup ∧ P.IsChain G.Adj ∧ P.head? = some x ∧ P.getLast? = some y

private lemma nine_piece {V : Type} {G : SimpleGraph V} (u : NineLeg G) (h : u.start ≠ u.stop)
    (long : Bool) : ∃ P : List V, SegmentNine G P (u.c u.start) (u.c u.stop)
      (if long then 10-u.dist else u.dist+1) ∧ ∀ x ∈ P, x ∈ Set.range u.c := by
  let l := arcListNine u.start u.stop long
  obtain ⟨hd,hc,hh,hl,hlen⟩ := nine_arcs _ _ long h
  refine ⟨l.map u.c, ⟨by simpa [l,NineLeg.dist] using hlen,hd.map u.c.injective,?_,?_,?_⟩,?_⟩
  · exact List.isChain_map_of_isChain u.c (fun i j h ↦ u.c.toHom.map_rel' h) hc
  · simp only [List.head?_map,l,hh,Option.map_some]
  · simp only [List.getLast?_map,l,hl,Option.map_some]
  · intro x hx
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hx
    exact ⟨j,hj⟩

private lemma joinNine {V : Type} {G : SimpleGraph V} {P Q : List V} {a b c d : V}
    {n k : ℕ} (hP : SegmentNine G P a b n) (hQ : SegmentNine G Q c d k)
    (apart : List.Disjoint P Q) (adj : G.Adj b c) : SegmentNine G (P++Q) a d (n+k) := by
  obtain ⟨p₁,p₂,p₃,p₄,p₅⟩ := hP
  obtain ⟨q₁,q₂,q₃,q₄,q₅⟩ := hQ
  have pne : P ≠ [] := by rintro rfl; simp at p₄
  have qne : Q ≠ [] := by rintro rfl; simp at q₄
  refine ⟨by simp [p₁,q₁],List.nodup_append'.mpr ⟨p₂,q₂,apart⟩,p₃.append q₃ ?_,?_,?_⟩
  · simpa [p₅,q₄] using adj
  · simpa [pne] using p₄
  · simpa [List.getLast?_append_of_ne_nil _ qne] using q₅

private lemma realizeNine {V : Type} {G : SimpleGraph V} (u : NineLeg G) (us : List (NineLeg G))
    (simple : (u::us).Pairwise NineLeg.apart)
    (nontriv : ∀ v ∈ u::us, v.start ≠ v.stop) (chain : (u::us).IsChain NineLeg.link)
    (k : ℕ) (ok : feasibleNine ((u::us).map NineLeg.dist) k) :
    ∃ P : List V, SegmentNine G P (u.c u.start)
      (((u::us).getLast (by simp)).c ((u::us).getLast (by simp)).stop) k ∧
      ∀ x ∈ P, ∃ v ∈ u::us, x ∈ Set.range v.c := by
  induction us generalizing u k with
  | nil =>
    simp only [List.map_cons,List.map_nil,feasibleNine,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,beq_iff_eq] at ok
    have h : k = u.dist+1 ∨ k = 10-u.dist := by rcases ok with h|h <;> omega
    rcases h with rfl|rfl
    · obtain ⟨P,hP,hv⟩ := nine_piece u (nontriv u (by simp)) false
      exact ⟨P,hP,fun x hx ↦ ⟨u,by simp,hv x hx⟩⟩
    · obtain ⟨P,hP,hv⟩ := nine_piece u (nontriv u (by simp)) true
      exact ⟨P,hP,fun x hx ↦ ⟨u,by simp,hv x hx⟩⟩
  | cons v vs ih =>
    have aux (long : Bool) (sz : ℕ) (hs : sz = if long then 10-u.dist else u.dist+1)
        (le : sz ≤ k) (ok' : feasibleNine ((v::vs).map NineLeg.dist) (k-sz)) :
        ∃ P : List V, SegmentNine G P (u.c u.start)
          (((v::vs).getLast (by simp)).c ((v::vs).getLast (by simp)).stop) k ∧
          ∀ x ∈ P, ∃ w ∈ u::v::vs, x ∈ Set.range w.c := by
      obtain ⟨P,hP,hpu⟩ := nine_piece u (nontriv _ (by simp)) long
      obtain ⟨Q,hQ,hqv⟩ := ih v simple.tail (fun z hz ↦ nontriv z (List.mem_cons_of_mem _ hz))
        chain.tail _ ok'
      have apart : List.Disjoint P Q := by
        apply List.disjoint_left.mpr
        intro x hx hy
        obtain ⟨w,hw,hwx⟩ := hqv x hy
        exact Set.disjoint_left.mp (List.pairwise_cons.mp simple |>.1 w hw) (hpu x hx) hwx
      rw [← hs] at hP
      have hpq := joinNine hP hQ apart (List.isChain_cons_cons.mp chain).1
      rw [Nat.add_sub_of_le le] at hpq
      refine ⟨P++Q,hpq,?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨u,by simp,hpu x hx⟩
      · obtain ⟨w,hw,hx⟩ := hqv x hx
        exact ⟨w,List.mem_cons_of_mem _ hw,hx⟩
    change feasibleNine (u.dist :: (v::vs).map NineLeg.dist) k = true at ok
    simp only [feasibleNine,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.elim (fun h ↦ aux false _ rfl h.1 h.2) (fun h ↦ aux true _ rfl h.1 h.2)

private lemma ringNine {V : Type} {G : SimpleGraph V} (u : NineLeg G) (us : List (NineLeg G))
    (simple : (u::us).Pairwise NineLeg.apart)
    (nontriv : ∀ v ∈ u::us, v.start ≠ v.stop) (chain : (u::us).IsChain NineLeg.link)
    (close : ((u::us).getLast (by simp)).link u)
    (k : ℕ) (hk : 3 ≤ k) (ok : feasibleNine ((u::us).map NineLeg.dist) k) : cycleGraph k ⊑ G := by
  obtain ⟨P,⟨len,dup,ch,head,last⟩,_⟩ := realizeNine u us simple nontriv chain k ok
  rw [← len] at hk ⊢
  apply OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G P hk dup ch
  intro h
  rwa [List.head_of_head?_eq_some head,List.getLast_of_getLast?_eq_some last]

private lemma sepNine {V : Type} {G : SimpleGraph V} (fixed : FixedNine G) (c d : Nine G)
    (ne : Set.range c ≠ Set.range d) : Disjoint (Set.range c) (Set.range d) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,h⟩
  exact ne (rangeNine fixed c d h.symm)

private lemma distNine_limits : ∀ i j : Fin 9, i ≠ j → 1 ≤ distNine i j ∧ distNine i j ≤ 4 := by
  decide

private lemma twoLinks {V : Type} {G : SimpleGraph V}
    (girth : ∀ n : ℕ, 3 ≤ n → n ≤ 8 → ¬cycleGraph n ⊑ G)
    (c d : Nine G) (sep : Disjoint (Set.range c) (Set.range d))
    {i j a b : Fin 9} (ij : i ≠ j) (ab : a ≠ b)
    (ha : G.Adj (c i) (d a)) (hb : G.Adj (c j) (d b)) :
    7 ≤ distNine i j + distNine b a := by
  let u : NineLeg G := ⟨c,i,j⟩
  let v : NineLeg G := ⟨d,b,a⟩
  by_contra! h
  have distI := distNine_limits i j ij
  have distII := distNine_limits b a ab.symm
  let k := (distNine b a+1)+(distNine i j+1)
  apply girth k (by dsimp [k]; omega) (by dsimp [k]; omega)
  apply ringNine u [v] (by simpa [u,v,NineLeg.apart] using sep)
    (by simp [u,v,ij,ab.symm]) (by simpa [u,v,NineLeg.link] using hb)
    (by simpa [u,v,NineLeg.link] using ha.symm) k (by dsimp [k]; omega)
  exact feasible_left _ _ _ (by simpa [v,NineLeg.dist] using feasible_left (distNine b a) [] 0 (by decide))

private lemma noThreeLinks {V : Type} {G : SimpleGraph V}
    (girth : ∀ n : ℕ, 3 ≤ n → n ≤ 8 → ¬cycleGraph n ⊑ G)
    (c d : Nine G) (sep : Disjoint (Set.range c) (Set.range d))
    {i j k a b e : Fin 9} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ab : a ≠ b) (ae : a ≠ e) (be : b ≠ e)
    (ha : G.Adj (c i) (d a)) (hb : G.Adj (c j) (d b)) (he : G.Adj (c k) (d e)) : False := by
  have h₁ := twoLinks girth c d sep ij ab ha hb
  have h₂ := twoLinks girth c d sep ik ae ha he
  have h₃ := twoLinks girth c d sep jk be hb he
  have h₄ := distNine_limits i j ij
  have h₅ := distNine_limits i k ik
  have h₆ := distNine_limits j k jk
  have h₇ := distNine_limits b a ab.symm
  have h₈ := distNine_limits e a ae.symm
  have h₉ := distNine_limits e b be.symm
  have triple : ∀ i j k : Fin 9, 3 ≤ distNine i j → 3 ≤ distNine i k → 3 ≤ distNine j k →
      distNine i j = 3 ∧ distNine j k = 3 := by decide
  have h₁₀ := triple i j k (by omega) (by omega) (by omega)
  have h₁₁ := triple e b a (by omega) (by omega) (by omega)
  omega

private lemma oddNineFiber {A : Type} (f : Fin 9 → A)
    (noTriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f i = f j → f i = f k → False) :
    ∃ i : Fin 9, ∀ j, f i = f j → i = j := by
  classical
  by_contra! allPaired
  have two (a : A) (ha : a ∈ Finset.univ.image f) : (Finset.univ.filter (fun j ↦ f j = a)).card = 2 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,hn⟩ := allPaired i
    have eq : (Finset.univ.filter (fun k ↦ f k = f i)) = {i,j} := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro hk
        by_contra! h
        exact noTriple i j k hn h.1.symm h.2.symm hj hk.symm
      · rintro (rfl|rfl)
        · rfl
        · exact hj.symm
    simp [eq,hn]
  have card := Finset.card_eq_sum_card_image f (Finset.univ : Finset (Fin 9))
  rw [Finset.sum_congr rfl two] at card
  simp at card
  omega

private noncomputable def homeNine {V : Type} {G : SimpleGraph V}
    (cov : ∀ x, ∃ c : Nine G, c 0 = x) (v : V) : Set V := Set.range (cov v).choose

private lemma homeNine_of {V : Type} {G : SimpleGraph V} (fixed : FixedNine G)
    (cov : ∀ x, ∃ c : Nine G, c 0 = x) (c : Nine G) (i : Fin 9) :
    homeNine cov (c i) = Set.range c := rangeNine fixed _ _ (cov (c i)).choose_spec

private lemma extNeighborUnique {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v = 3) (c : Nine G) (i : Fin 9) {x y : V}
    (hx : x ∉ Set.range c) (hy : y ∉ Set.range c) (ax : G.Adj (c i) x) (ay : G.Adj (c i) y) :
    x = y := by
  classical
  by_contra ne
  have a : G.Adj (c i) (c (i+1)) := c.toHom.map_rel' ((show ∀ i : Fin 9, (cycleGraph 9).Adj i (i+1) by decide) i)
  have b : G.Adj (c i) (c (i+8)) := c.toHom.map_rel' ((show ∀ i : Fin 9, (cycleGraph 9).Adj i (i+8) by decide) i)
  have sub : ({x,y,c (i+1),c (i+8)} : Finset V) ⊆ G.neighborFinset (c i) := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [*]
  have h := Finset.card_le_card sub
  rw [SimpleGraph.card_neighborFinset_eq_degree,deg] at h
  have hxy (j : Fin 9) : x ≠ c j ∧ y ≠ c j := ⟨fun he ↦ hx ⟨j,he.symm⟩,fun he ↦ hy ⟨j,he.symm⟩⟩
  have hij : c (i+1) ≠ c (i+8) := c.injective.ne ((show ∀ i : Fin 9, i+1 ≠ i+8 by decide) i)
  simp [ne,(hxy _).1,(hxy _).2,hij] at h

private abbrev Coverage {V : Type} (G : SimpleGraph V) := ∀ v : V, ∃ c : Nine G, c 0 = v

private lemma home_self {V : Type} {G : SimpleGraph V} (cov : Coverage G) (v : V) :
    v ∈ homeNine cov v := ⟨0,(cov v).choose_spec⟩

private lemma exterior_matching {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v = 3) (fixed : FixedNine G) (cov : Coverage G)
    (ext : ∀ (c : Nine G) i, ∃ y, G.Adj (c i) y ∧ y ∉ Set.range c) :
    ∃ f : V → V, (∀ x, G.Adj x (f x)) ∧ (∀ x, homeNine cov x ≠ homeNine cov (f x)) ∧
      (∀ x y, G.Adj x y → homeNine cov x ≠ homeNine cov y → f x = y) ∧
      (∀ x, f (f x) = x) := by
  have uniq (x : V) : ∃! y : V, G.Adj x y ∧ homeNine cov x ≠ homeNine cov y := by
    obtain ⟨c,hc⟩ := cov x
    obtain ⟨y,hy,ho⟩ := ext c 0
    have hh : homeNine cov x = Set.range c := hc ▸ homeNine_of fixed cov c 0
    have sep : homeNine cov x ≠ homeNine cov y := by
      intro he
      have := home_self cov y
      rw [← he,hh] at this
      exact ho this
    refine ⟨y,⟨hc ▸ hy,sep⟩,fun z hz ↦ ?_⟩
    apply extNeighborUnique deg c 0 _ ho (hc.symm ▸ hz.1) hy
    rintro ⟨k,rfl⟩
    exact hz.2 (hh.trans (homeNine_of fixed cov c k).symm)
  let f := fun x ↦ (uniq x).choose
  have hf (x : V) := (uniq x).choose_spec
  refine ⟨f,fun x ↦ (hf x).1.1,fun x ↦ (hf x).1.2,?_,?_⟩
  · exact fun x y hxy hsep ↦ ((hf x).2 y ⟨hxy,hsep⟩).symm
  · exact fun x ↦ ((hf (f x)).2 x ⟨(hf x).1.1.symm, (hf x).1.2.symm⟩).symm

private lemma home_map {V : Type} {G : SimpleGraph V} (fixed : FixedNine G) (cov : Coverage G)
    (g : G ≃g G) (x : V) : homeNine cov (g x) = g '' homeNine cov x := by
  obtain ⟨c,rfl⟩ := cov x
  rw [homeNine_of fixed cov c]
  have h := homeNine_of fixed cov (g.toCopy.comp c) 0
  change homeNine cov (g (c 0)) = Set.range (g ∘ c) at h
  rwa [Set.range_comp] at h

private lemma noParallelNine {V : Type} {G : SimpleGraph V}
    (fixed : FixedNine G) (cov : Coverage G) (vt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (girth : ∀ n : ℕ, 3 ≤ n → n ≤ 8 → ¬cycleGraph n ⊑ G)
    (f : V → V) (adj : ∀ x, G.Adj x (f x)) (ext : ∀ x, homeNine cov x ≠ homeNine cov (f x))
    (uniq : ∀ x y, G.Adj x y → homeNine cov x ≠ homeNine cov y → f x = y)
    (inv : ∀ x, f (f x) = x) (c : Nine G) :
    Function.Injective (fun i ↦ homeNine cov (f (c i))) := by
  have finj : Function.Injective f := Function.LeftInverse.injective inv
  let dest := fun i ↦ homeNine cov (f (c i))
  have tr (i j k : Fin 9) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (hj : dest i = dest j) (hk : dest i = dest k) : False := by
    obtain ⟨d,hd⟩ := cov (f (c i))
    have he : dest i = Set.range d := by
      change homeNine cov (f (c i)) = Set.range d
      rw [← hd,homeNine_of fixed cov d]
    have hsep : Set.range c ≠ Set.range d := by
      rw [← homeNine_of fixed cov c i,← he]
      exact ext _
    have hj' := home_self cov (f (c j))
    change f (c j) ∈ dest j at hj'
    rw [← hj,he] at hj'
    obtain ⟨b,hb⟩ := hj'
    have hk' := home_self cov (f (c k))
    change f (c k) ∈ dest k at hk'
    rw [← hk,he] at hk'
    obtain ⟨e,he'⟩ := hk'
    apply noThreeLinks girth c d (sepNine fixed c d hsep) ij ik jk (a := 0) (b := b) (e := e)
    · intro h
      exact ij (c.injective (finj (hd.symm.trans ((congrArg d h).trans hb))))
    · intro h
      exact ik (c.injective (finj (hd.symm.trans ((congrArg d h).trans he'))))
    · intro h
      exact jk (c.injective (finj (hb.symm.trans ((congrArg d h).trans he'))))
    · simpa only [hd] using adj (c i)
    · simpa only [hb] using adj (c j)
    · simpa only [he'] using adj (c k)
  obtain ⟨u,hu⟩ := oddNineFiber dest tr
  intro i j h
  change homeNine cov (f (c i)) = homeNine cov (f (c j)) at h
  obtain ⟨g,hg⟩ := vt (c i) (c u)
  have mapf (v : V) : f (g v) = g (f v) := by
    apply uniq _ _ (g.map_rel_iff.mpr (adj v))
    rw [home_map fixed cov,home_map fixed cov]
    exact (Set.image_injective.mpr g.injective).ne (ext v)
  have same := rangeNine fixed (g.toCopy.comp c) c (i := i) (j := u) hg
  obtain ⟨w,hw⟩ : g (c j) ∈ Set.range c := same ▸ Set.mem_range_self j
  have hmap : homeNine cov (f (g (c i))) = homeNine cov (f (g (c j))) := by
    rw [mapf,mapf,home_map fixed cov,home_map fixed cov,h]
  rw [hg,← hw] at hmap
  have he := hu w hmap
  exact c.injective (g.injective (hg.trans ((congrArg c he).trans hw)))

private structure NineWorld {V : Type} (G : SimpleGraph V) where
  fixed : FixedNine G
  cover : Coverage G
  mate : V → V
  adj : ∀ x, G.Adj x (mate x)
  outside : ∀ x, homeNine cover x ≠ homeNine cover (mate x)
  twice : ∀ x, mate (mate x) = x
  separate : ∀ c : Nine G, Function.Injective (fun i ↦ homeNine cover (mate (c i)))
  girth : ∀ n : ℕ, 3 ≤ n → n ≤ 8 → ¬cycleGraph n ⊑ G
  avoid : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G

private def smallHit (ds : List ℕ) : Bool :=
  [3,4,5,6,7,8,16,32].any (nineMask ds).testBit

private lemma noSmallRing {V : Type} {G : SimpleGraph V} (W : NineWorld G)
    (u : NineLeg G) (us : List (NineLeg G)) (simple : (u::us).Pairwise NineLeg.apart)
    (nontriv : ∀ v ∈ u::us, v.start ≠ v.stop) (chain : (u::us).IsChain NineLeg.link)
    (close : ((u::us).getLast (by simp)).link u) : ¬ smallHit ((u::us).map NineLeg.dist) := by
  intro hg
  obtain ⟨k,hk,hbit⟩ := List.any_eq_true.mp hg
  rw [mask_feasible] at hbit
  have bad := ringNine u us simple nontriv chain close k
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact W.girth _ (by decide) (by decide) (bad (by decide) hbit)
    | exact W.avoid 4 (by decide) (bad (by decide) hbit)
    | exact W.avoid 5 (by decide) (bad (by decide) hbit)

private def phaseNine (p : Fin 4) (i : ℕ) : Fin 4 := p-Fin.ofNat 4 i

open Fin.NatCast in
private lemma phase_succ (p : Fin 4) (i : ℕ) : phaseNine (p+1) (i+1) = phaseNine p i := by
  simp [phaseNine, Nat.cast_add]

private def portNine (p : Fin 4) : Fin 9 := Fin.ofNat 9 (turnNine p)

private structure NineTrail {V : Type} {G : SimpleGraph V} (W : NineWorld G) (p : Fin 4) (n : ℕ) where
  c : ℕ → Nine G
  t : ℕ → Fin 9
  sep : ∀ i j, i < j → j ≤ n → Disjoint (Set.range (c i)) (Set.range (c j))
  bond : ∀ j, j < n → W.mate (c j 0) = c (j+1) (t (j+1))
  turn : ∀ j, j < n → distNine (t (j+1)) 0 = turnNine (phaseNine p (j+1))

private def extendNine {V : Type} {G : SimpleGraph V} {W : NineWorld G} {p : Fin 4} {n : ℕ}
    (T : NineTrail W p n) (s : Fin 9) (hs : distNine s 0 = turnNine p)
    (d : Nine G) (hd : d 0 = W.mate (T.c 0 s))
    (fresh : ∀ i, i ≤ n → Disjoint (Set.range d) (Set.range (T.c i))) : NineTrail W (p+1) (n+1) where
  c := fun | 0 => d | i+1 => T.c i
  t := fun | 0 => 0 | 1 => s | i+2 => T.t (i+1)
  sep := by
    intro i j hij hj
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => exact fresh j (by omega)
      | succ i => exact T.sep i j (by omega) (by omega)
  bond := by
    intro j hj
    cases j with
    | zero => change W.mate (d 0) = T.c 0 s; rw [hd,W.twice]
    | succ j => exact T.bond j (by omega)
  turn := by
    intro j hj
    cases j with
    | zero => change distNine s 0 = turnNine (phaseNine (p+1) (0+1)); rw [phase_succ]; simpa [phaseNine] using hs
    | succ j => simpa only [phase_succ] using T.turn j (by omega)

private lemma turn_pos : ∀ p : Fin 4, 1 ≤ turnNine p ∧ turnNine p ≤ 4 := by decide

private lemma trail_port_ne {V : Type} {G : SimpleGraph V} {W : NineWorld G} {p : Fin 4} {n : ℕ}
    (T : NineTrail W p n) {i : ℕ} (hi : 0 < i) (hb : i ≤ n) : T.t i ≠ 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  intro h
  have ht := T.turn j (by omega)
  rw [h,show distNine 0 0=0 by decide] at ht
  have := turn_pos (phaseNine p (j+1))
  omega

private lemma turnSeq_len (p : Fin 4) (n : ℕ) : (turnSeq p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [turnSeq,ih]

private lemma turnSeq_index (p : Fin 4) (n i : ℕ) (h : i < (turnSeq p n).length) :
    (turnSeq p n)[i] = turnNine (phaseNine p i) := by
  induction n generalizing p i with
  | zero => simp [turnSeq] at h
  | succ n ih =>
    cases i with
    | zero => simp [turnSeq,phaseNine]
    | succ i =>
      have hi : i < (turnSeq (p-1) n).length := by simpa [turnSeq] using h
      have ph := phase_succ (p-1) i
      simpa [turnSeq,sub_add_cancel] using (ih (p-1) i hi).trans (congrArg turnNine ph.symm)

private lemma ringNine_list {V : Type} {G : SimpleGraph V} (L : List (NineLeg G)) (ne : L ≠ [])
    (sep : L.Pairwise NineLeg.apart) (parts : ∀ l ∈ L, l.start ≠ l.stop) (chain : L.IsChain NineLeg.link)
    (close : (L.getLast ne).link (L.head ne)) (k : ℕ) (hk : 3 ≤ k)
    (ok : feasibleNine (L.map NineLeg.dist) k) : cycleGraph k ⊑ G := by
  cases L with
  | nil => contradiction
  | cons u us => exact ringNine u us sep parts chain close k hk ok

private lemma longChord {V : Type} {G : SimpleGraph V} {W : NineWorld G} {p : Fin 4} {n : ℕ}
    (T : NineTrail W p n) (k : ℕ) (hk : 4 ≤ k) (kn : k ≤ n) (s b : Fin 9)
    (hs : distNine s 0 = turnNine p) (hb : T.t k ≠ b) (edge : W.mate (T.c 0 s) = T.c k b) :
    False := by
  let seg (j : Fin (k+1)) : NineLeg G :=
    ⟨T.c j.val,if j.val=0 then s else T.t j.val,if j.val=k then b else 0⟩
  let L := List.ofFn seg
  have sep : L.Pairwise NineLeg.apart :=
    List.pairwise_ofFn.mpr fun {i j} hij ↦ T.sep i.val j.val hij (by have := j.isLt; omega)
  have sn : s ≠ 0 := by
    rintro rfl
    have := turn_pos p
    rw [show distNine 0 0=0 by decide] at hs
    omega
  have parts : ∀ l ∈ L, l.start ≠ l.stop := by
    intro l hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    by_cases h₀ : i.val = 0
    · simpa [seg,h₀,show 0 ≠ k by omega] using sn
    by_cases he : i.val = k
    · simpa [seg,he,show k ≠ 0 by omega] using hb
    · simpa [seg,h₀,he] using trail_port_ne T (i := i.val) (by omega) (by have := i.isLt; omega)
  have chain : L.IsChain NineLeg.link := by
    apply List.isChain_ofFn.mpr
    intro i hi
    have adj := W.adj (T.c i 0)
    rw [T.bond i (by omega)] at adj
    simpa [NineLeg.link,seg,show i ≠ k by omega] using adj
  have ne : L ≠ [] := by simp [L]
  have close : (L.getLast ne).link (L.head ne) := by
    have adj := (W.adj (T.c 0 s)).symm
    rw [edge] at adj
    dsimp only [L]
    rw [List.getLast_ofFn,List.head_ofFn]
    simpa [seg,NineLeg.link] using adj
  have ds : L.map NineLeg.dist = turnSeq p k ++ [distNine (T.t k) b] := by
    apply List.ext_getElem
    · simp [L,turnSeq_len]
    · intro i hi hj
      have ik : i ≤ k := by simpa [L] using hi
      by_cases he : i = k
      · subst i
        rw [List.getElem_append_right (by simp [turnSeq_len])]
        simp only [L,List.getElem_map,List.getElem_ofFn,seg,NineLeg.dist]
        simp [turnSeq_len,show k ≠ 0 by omega]
      · rw [List.getElem_append_left (by rw [turnSeq_len]; omega),turnSeq_index]
        simp only [L,List.getElem_map,List.getElem_ofFn,seg,NineLeg.dist,if_neg he]
        by_cases z : i = 0
        · simpa [z,phaseNine] using hs
        · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
          simpa using T.turn j (by omega)
  have lim := distNine_limits (T.t k) b hb
  obtain ⟨e,he,hpower⟩ := periodic_power p k _ hk lim.1 lim.2
  rw [← ds] at hpower
  have big : 3 ≤ 2^e := by calc
    3 ≤ 2^2 := by decide
    _ ≤ 2^e := Nat.pow_le_pow_right (by decide) he
  exact W.avoid e he (ringNine_list L ne sep parts chain close _ big hpower)

private lemma distinct_blocks {V : Type} {G : SimpleGraph V} {W : NineWorld G} {p : Fin 4} {n : ℕ}
    (T : NineTrail W p n) {i j : ℕ} (h : i < j) (hj : j ≤ n) (a b : Fin 9) : T.c i a ≠ T.c j b :=
  fun eq ↦ Set.disjoint_left.mp (T.sep i j h hj) ⟨a,rfl⟩ ⟨b,eq.symm⟩

private lemma classify_hit {V : Type} {G : SimpleGraph V} {W : NineWorld G} {p : Fin 4} {n : ℕ}
    (T : NineTrail W p n) (k : ℕ) (kn : k ≤ n) {s b : Fin 9}
    (hs : distNine s 0 = turnNine p) (edge : W.mate (T.c 0 s) = T.c k b) :
    (k=2 ∨ k=3) ∧ T.t k ≠ b ∧ (k<n → b ≠ 0) := by
  have sn : s ≠ 0 := by
    rintro rfl
    have := turn_pos p
    rw [show distNine 0 0=0 by decide] at hs
    omega
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply W.outside (T.c 0 s)
    rw [edge,homeNine_of W.fixed W.cover,homeNine_of W.fixed W.cover]
  have hk1 : k ≠ 1 := by
    rintro rfl
    apply sn
    apply W.separate (T.c 0)
    change homeNine W.cover (W.mate (T.c 0 s)) = homeNine W.cover (W.mate (T.c 0 0))
    rw [edge,T.bond 0 (by omega),homeNine_of W.fixed W.cover,homeNine_of W.fixed W.cover]
  have hb : T.t k ≠ b := by
    intro he
    have hbond := T.bond (k-1) (by omega)
    rw [show k-1+1=k by omega,he,← edge] at hbond
    have hinj : Function.Injective W.mate := Function.LeftInverse.injective W.twice
    exact distinct_blocks T (i := 0) (j := k-1) (by omega) (by omega) s 0 (hinj hbond).symm
  have small : k < 4 := by
    by_contra! h
    exact longChord T k h kn s b hs hb edge
  refine ⟨by omega,hb,?_⟩
  intro lt hzero
  have hbond := T.bond k lt
  rw [← hzero,← edge,W.twice] at hbond
  exact distinct_blocks T (i := 0) (j := k+1) (by omega) (by omega) _ _ hbond

set_option maxHeartbeats 1500000 in
private lemma short_table : ∀ (p : Fin 4) (s r a : Fin 9) (x : Fin 4),
    distNine s 0 = turnNine p → distNine r 0 = turnNine (phaseNine p 2) → a ≠ 0 → r ≠ a →
    smallHit [turnNine p,turnNine (phaseNine p 1),distNine r a] ∨
    smallHit [turnNine p,turnNine (phaseNine p 1),turnNine (phaseNine p 2),x.val+1] ∨
    smallHit [distNine (-s) s,distNine a 0,x.val+1] := by decide

private lemma nearChords {V : Type} {G : SimpleGraph V} {W : NineWorld G} {p : Fin 4} {n : ℕ}
    (T : NineTrail W p n) (hn : 3 ≤ n) (s a b : Fin 9) (hs : distNine s 0 = turnNine p)
    (e₂ : W.mate (T.c 0 s) = T.c 2 a) (e₃ : W.mate (T.c 0 (-s)) = T.c 3 b)
    (ha : T.t 2 ≠ a) (ha₀ : a ≠ 0) (hb : T.t 3 ≠ b) : False := by
  let u (i : ℕ) (x y : Fin 9) : NineLeg G := ⟨T.c i,x,y⟩
  have sn : s ≠ 0 := by
    rintro rfl
    have := turn_pos p
    rw [show distNine 0 0=0 by decide] at hs
    omega
  have ns := (show ∀ s : Fin 9, s ≠ 0 → -s ≠ s by decide) s sn
  have sn' : -s ≠ 0 := neg_ne_zero.mpr sn
  have dd : distNine (-s) 0 = turnNine p :=
    ((show ∀ s : Fin 9, distNine (-s) 0=distNine s 0 by decide) s).trans hs
  have h₁ := T.turn 0 (by omega)
  have h₂ := T.turn 1 (by omega)
  have hn₁ := trail_port_ne T (i := 1) (by decide) (by omega)
  have hn₂ := trail_port_ne T (i := 2) (by decide) (by omega)
  have d01 := T.sep 0 1 (by decide) (by omega)
  have d02 := T.sep 0 2 (by decide) (by omega)
  have d03 := T.sep 0 3 (by decide) (by omega)
  have d12 := T.sep 1 2 (by decide) (by omega)
  have d13 := T.sep 1 3 (by decide) (by omega)
  have d23 := T.sep 2 3 (by decide) (by omega)
  have a01 : G.Adj (T.c 0 0) (T.c 1 (T.t 1)) :=
    T.bond 0 (by omega) ▸ W.adj (T.c 0 0)
  have a12 : G.Adj (T.c 1 0) (T.c 2 (T.t 2)) :=
    T.bond 1 (by omega) ▸ W.adj (T.c 1 0)
  have a23 : G.Adj (T.c 2 0) (T.c 3 (T.t 3)) :=
    T.bond 2 (by omega) ▸ W.adj (T.c 2 0)
  have a02 : G.Adj (T.c 0 s) (T.c 2 a) := e₂ ▸ W.adj _
  have a03 : G.Adj (T.c 0 (-s)) (T.c 3 b) := e₃ ▸ W.adj _
  have one := noSmallRing W (u 0 s 0) [u 1 (T.t 1) 0,u 2 (T.t 2) a]
    (by simp [u,NineLeg.apart,d01,d02,d12]) (by simp [u,sn,hn₁,ha])
    (by simp [u,NineLeg.link,a01,a12]) (by simpa [u,NineLeg.link] using a02.symm)
  have two := noSmallRing W (u 0 (-s) 0) [u 1 (T.t 1) 0,u 2 (T.t 2) 0,u 3 (T.t 3) b]
    (by simp [u,NineLeg.apart,d01,d02,d03,d12,d13,d23]) (by simp [u,sn',hn₁,hn₂,hb])
    (by simp [u,NineLeg.link,a01,a12,a23]) (by simpa [u,NineLeg.link] using a03.symm)
  have three := noSmallRing W (u 0 (-s) s) [u 2 a 0,u 3 (T.t 3) b]
    (by simp [u,NineLeg.apart,d02,d03,d23]) (by simp [u,ns,ha₀,hb])
    (by simp [u,NineLeg.link,a02,a23]) (by simpa [u,NineLeg.link] using a03.symm)
  have lim := distNine_limits (T.t 3) b hb
  let x : Fin 4 := ⟨distNine (T.t 3) b-1,by omega⟩
  have hx : x.val+1=distNine (T.t 3) b := by dsimp [x]; omega
  have ht := short_table p s (T.t 2) a x hs h₂ ha₀ ha
  rw [hx] at ht
  simp only [List.map_cons,List.map_nil,u,NineLeg.dist,hs,dd,h₁,h₂] at one two three
  exact ht.elim one (Or.elim · two three)

private lemma longerNine {V : Type} {G : SimpleGraph V} {W : NineWorld G} {p : Fin 4} {n : ℕ}
    (T : NineTrail W p n) : Nonempty (NineTrail W (p+1) (n+1)) := by
  let s := portNine p
  have hs : distNine s 0 = turnNine p := (show ∀ p : Fin 4, distNine (portNine p) 0=turnNine p by decide) p
  have hs' : distNine (-s) 0 = turnNine p :=
    (show ∀ p : Fin 4, distNine (-(portNine p)) 0=turnNine p by decide) p
  have hne : s ≠ -s := (show ∀ p : Fin 4, portNine p ≠ -(portNine p) by decide) p
  let fresh (v : Fin 9) := ∀ i, i ≤ n → homeNine W.cover (W.mate (T.c 0 v)) ≠ Set.range (T.c i)
  have extend (v : Fin 9) (hv : distNine v 0 = turnNine p) (hf : fresh v) :
      Nonempty (NineTrail W (p+1) (n+1)) := by
    obtain ⟨d,hd⟩ := W.cover (W.mate (T.c 0 v))
    refine ⟨extendNine T v hv d hd (fun i hi ↦ sepNine W.fixed d _ ?_)⟩
    rw [← homeNine_of W.fixed W.cover d 0,hd]
    exact hf i hi
  by_cases f₁ : fresh s
  · exact extend s hs f₁
  by_cases f₂ : fresh (-s)
  · exact extend (-s) hs' f₂
  have collision (v : Fin 9) (hf : ¬ fresh v) :
      ∃ k ≤ n, ∃ b : Fin 9, W.mate (T.c 0 v) = T.c k b := by
    dsimp [fresh] at hf
    push Not at hf
    obtain ⟨k,hk,e⟩ := hf
    have hm := home_self W.cover (W.mate (T.c 0 v))
    rw [e] at hm
    obtain ⟨b,hb⟩ := hm
    exact ⟨k,hk,b,hb.symm⟩
  obtain ⟨k,hk,a,ea⟩ := collision s f₁
  obtain ⟨l,hl,b,eb⟩ := collision (-s) f₂
  have diff : k ≠ l := by
    rintro rfl
    apply hne
    apply W.separate (T.c 0)
    change homeNine W.cover (W.mate (T.c 0 s)) = homeNine W.cover (W.mate (T.c 0 (-s)))
    rw [ea,eb,homeNine_of W.fixed W.cover,homeNine_of W.fixed W.cover]
  obtain ⟨sizeA,qa,za⟩ := classify_hit T k hk hs ea
  obtain ⟨sizeB,qb,zb⟩ := classify_hit T l hl hs' eb
  exfalso
  rcases sizeA with rfl|rfl
  · obtain rfl : l = 3 := by omega
    exact nearChords T hl s a b hs ea eb qa (za (by omega)) qb
  · obtain rfl : l = 2 := by omega
    exact nearChords T hk (-s) b a hs' eb (by simpa using ea) qb (zb (by omega)) qa

private lemma nineWorld_impossible {V : Type} [Fintype V] {G : SimpleGraph V}
    (W : NineWorld G) (base : Nine G) : False := by
  have allPaths (n : ℕ) : ∃ p : Fin 4, Nonempty (NineTrail W p n) := by
    induction n with
    | zero =>
      exact ⟨0,⟨⟨fun _ ↦ base,fun _ ↦ 0,by intros; omega,by intros; omega,by intros; omega⟩⟩⟩
    | succ n ih =>
      obtain ⟨p,⟨T⟩⟩ := ih
      exact ⟨p+1,longerNine T⟩
  obtain ⟨p,⟨T⟩⟩ := allPaths (Fintype.card V)
  let f (i : Fin (Fintype.card V + 1)) := T.c i.val 0
  have fi : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy i.val j.val with hij|hij|hij
    · exact False.elim (distinct_blocks T hij (by have := j.isLt; omega) 0 0 h)
    · exact Fin.ext hij
    · exact False.elim (distinct_blocks T hij (by have := i.isLt; omega) 0 0 h.symm)
  have bound := Fintype.card_le_of_injective f fi
  simp at bound

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1.H2 := by
  intro V G _ _ _conn _bridge deg vt _nb tf h4 h5 h6 h7 h8 c9 _h16 cover collar shared
    _even _lb _pow _prime _invol
  by_contra! avoid
  have fixed := everyTurn deg vt c9 shared
  have ext : ∀ (c : Nine G) i, ∃ y, G.Adj (c i) y ∧ y ∉ Set.range c := by
    intro c i
    obtain ⟨w,hdis,hw,_⟩ := collar c
    exact ⟨w i,hw i,fun ⟨j,hj⟩ ↦ hdis j i hj⟩
  have girth : ∀ n : ℕ, 3 ≤ n → n ≤ 8 → ¬cycleGraph n ⊑ G := by
    intro n lo hi
    interval_cases n
    · rintro ⟨c⟩
      exact tf (c 0) (c 1) (c 2) (c.toHom.map_rel' (by decide)) (c.toHom.map_rel' (by decide))
        (c.toHom.map_rel' (by decide))
    all_goals assumption
  obtain ⟨f,adj,outside,uniq,inv⟩ := exterior_matching deg fixed cover ext
  have sep := noParallelNine fixed cover vt girth f adj outside uniq inv
  exact nineWorld_impossible ⟨fixed,cover,f,adj,outside,inv,sep,girth,fun k hk ⟨c⟩ ↦ (avoid k hk).false c⟩ c9.some
