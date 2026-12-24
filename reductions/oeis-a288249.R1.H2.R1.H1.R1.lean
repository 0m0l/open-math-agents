import OMAReductions.R_oeis_a288249_R1_H2_R1

-- Reduction oeis-a288249.R1.H2.R1.H1.R1 of step oeis-a288249.R1.H2.R1.H1
-- Credit: @winsid96
-- The frame and wedge come from @Deldor14 and @minimumnz.
-- Small witnesses use unit triangle growth, following Tom Sirgedas
-- (https://dxdy.ru/topic113868-75.html).

namespace OMA.R_oeis_a288249_R1_H2_R1_H1_R1
open OMA.S_oeis_a288249
open OMA.R_oeis_a288249_R1_H2_R1 (bij_checks)

/-- A path through m unused coordinate ranks in the upper half-plane
of the chord. Its signed shoelace sum loses at most one unit per new
vertex. The two excluded slopes are those of the short exterior edges. -/
def H1 : Prop :=
  ∀ m : ℕ, 26 ≤ m →
    let a : ℤ × ℤ := (2,3)
    let b : ℤ × ℤ := (4,4)
    let allowed (p q : ℤ × ℤ) :=
      q.2-p.2 ≠ 2*(q.1-p.1) ∧ q.2-p.2 ≠ -(q.1-p.1)
    let turn (p q r : ℤ × ℤ) := cr (q.1-p.1) (q.2-p.2) (r.1-p.1) (r.2-p.2)
    let good (p q r s : ℤ × ℤ) :=
      cr (q.1-p.1) (q.2-p.2) (s.1-r.1) (s.2-r.2) ≠ 0 ∧
      (q ≠ r → s ≠ p →
        ¬ (turn p q r * turn p q s ≤ 0 ∧ turn r s p * turn r s q ≤ 0))
    ∃ u : List (ℤ × ℤ),
      u.length = m ∧
      (u.map (fun p => p.1.toNat)).toFinset = Finset.Icc 5 (m+4) ∧
      (u.map (fun p => p.2.toNat)).toFinset = Finset.Icc 5 (m+4) ∧
      (∀ p ∈ u, p.1 + 4 < 2*p.2) ∧
      let L := (a::u).zip (u++[b])
      (-4 : ℤ) - m ≤ (L.map (fun t => t.1.1*t.2.2 - t.2.1*t.1.2)).sum ∧
      (∀ t ∈ L, allowed t.1 t.2) ∧
      (∀ t ∈ L, ∀ v ∈ L, t.1 ≠ v.1 → good t.1 t.2 v.1 v.2)

/-- A local statement about one frame edge and one other segment.
There is no assumption about a polygon, its area or its coordinates
forming permutations. -/
def H2 : Prop :=
  ∀ k : ℤ, 33 ≤ k →
    let a : ℤ × ℤ := (2,3)
    let b : ℤ × ℤ := (4,4)
    let c : ℤ × ℤ := (3,2)
    let d : ℤ × ℤ := (k-1,1)
    let e : ℤ × ℤ := (k,k-2)
    let f : ℤ × ℤ := (k-2,k)
    let g : ℤ × ℤ := (1,k-1)
    let F := [(b,c),(c,d),(d,e),(e,f),(f,g),(g,a)]
    let inside (p : ℤ × ℤ) :=
      5 ≤ p.1 ∧ p.1 ≤ k-3 ∧ 5 ≤ p.2 ∧ p.2 ≤ k-3 ∧ p.1 + 4 < 2*p.2
    let allowed (p q : ℤ × ℤ) :=
      q.2-p.2 ≠ 2*(q.1-p.1) ∧ q.2-p.2 ≠ -(q.1-p.1)
    let turn (p q r : ℤ × ℤ) := cr (q.1-p.1) (q.2-p.2) (r.1-p.1) (r.2-p.2)
    let good (p q r s : ℤ × ℤ) :=
      cr (q.1-p.1) (q.2-p.2) (s.1-r.1) (s.2-r.2) ≠ 0 ∧
      (q ≠ r → s ≠ p →
        ¬ (turn p q r * turn p q s ≤ 0 ∧ turn r s p * turn r s q ≤ 0))
    ∀ p q r s, (r,s) ∈ F → p ≠ r →
      ((p,q) ∈ F ∨ ((p = a ∨ inside p) ∧ (q = b ∨ inside q) ∧
        allowed p q)) → good p q r s

lemma project_path {α : Type} (l : List α) (a : α) (f : α → ℕ)
    {n : ℕ} (len : l.length = n) :
    (Finset.range n).image (fun i => f (l[i]?.getD a)) = (l.map f).toFinset := by
  subst n
  ext y
  simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨l[i], List.getElem_mem hi, by simp [hi]⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i,hi,by simp [hi]⟩

lemma close_path {α : Type} (a : α) (t : List α) (p : ℕ → α)
    {n : ℕ} (len : (a :: t).length = n)
    (hp : ∀ i (hi : i < (a :: t).length), p i = (a :: t)[i]) :
    (List.range n).map (fun i => (p i,p ((i+1)%n))) = (a :: t).zip (t++[a]) := by
  subst n
  apply List.ext_getElem
  · simp
  intro i hi hj
  have hi' : i < (a :: t).length := by simpa using hi
  rw [List.getElem_map, List.getElem_range, List.getElem_zip, hp i hi']
  by_cases h : i < t.length
  · have hh : i+1 < (a :: t).length := by simpa using h
    rw [Nat.mod_eq_of_lt hh, hp (i+1) hh, List.getElem_append_left h]
    rfl
  · have eq : i = t.length := by
      simp at hi'
      omega
    subst i
    simp [hp 0 (by simp)]

lemma valid_of_cycle (n : ℕ) (x y : ℕ → ℕ)
    (hx : Set.BijOn x (Set.Iio n) (Set.Icc 1 n))
    (hy : Set.BijOn y (Set.Iio n) (Set.Icc 1 n)) :
    let p (i : ℕ) : ℤ × ℤ := (x i,y i)
    let E := (List.range n).map fun i => (p i, p ((i+1)%n))
    let turn (p q r : ℤ × ℤ) := cr (q.1-p.1) (q.2-p.2) (r.1-p.1) (r.2-p.2)
    let good (p q r s : ℤ × ℤ) :=
      cr (q.1-p.1) (q.2-p.2) (s.1-r.1) (s.2-r.2) ≠ 0 ∧
      (q ≠ r → s ≠ p →
        ¬ (turn p q r * turn p q s ≤ 0 ∧ turn r s p * turn r s q ≤ 0))
    (∀ t ∈ E, ∀ v ∈ E, t.1 ≠ v.1 → good t.1 t.2 v.1 v.2) → Valid n x y := by
  intro p E turn good h
  have inject : ∀ i < n, ∀ j < n, i ≠ j → p i ≠ p j := by
    intro i hi j hj ne he
    have e : (x i : ℤ) = x j := congrArg Prod.fst he
    exact ne (hx.injOn (show i ∈ Set.Iio n from hi)
      (show j ∈ Set.Iio n from hj) (by omega))
  have mem (i : ℕ) (hi : i < n) : (p i, p ((i+1)%n)) ∈ E :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  refine ⟨hx,hy,?_,?_⟩
  · intro i hi j hj ne
    exact (h _ (mem i hi) _ (mem j hj) (inject i hi j hj ne)).1
  · intro i hi j hj ne nij nji
    have hn : 0 < n := by omega
    exact (h _ (mem i hi) _ (mem j hj) (inject i hi j hj ne)).2
      (inject _ (Nat.mod_lt _ hn) j hj nij) (inject _ (Nat.mod_lt _ hn) i hi nji)

lemma good_swap (p q r s : ℤ × ℤ) :
    let turn (p q r : ℤ × ℤ) := cr (q.1-p.1) (q.2-p.2) (r.1-p.1) (r.2-p.2)
    let good (p q r s : ℤ × ℤ) :=
      cr (q.1-p.1) (q.2-p.2) (s.1-r.1) (s.2-r.2) ≠ 0 ∧
      (q ≠ r → s ≠ p →
        ¬ (turn p q r * turn p q s ≤ 0 ∧ turn r s p * turn r s q ≤ 0))
    good p q r s → good r s p q := by
  intro turn good h
  constructor
  · intro e
    exact h.1 (by unfold cr at e ⊢
                  linarith)
  · intro hs hq bad
    exact h.2 hq hs ⟨bad.2,bad.1⟩

lemma framed_pairs (frame : H2) (k : ℤ) (hk : 33 ≤ k) (u : List (ℤ × ℤ)) :
    let a : ℤ × ℤ := (2,3)
    let b : ℤ × ℤ := (4,4)
    let c : ℤ × ℤ := (3,2)
    let d : ℤ × ℤ := (k-1,1)
    let e : ℤ × ℤ := (k,k-2)
    let f : ℤ × ℤ := (k-2,k)
    let g : ℤ × ℤ := (1,k-1)
    let F := [(b,c),(c,d),(d,e),(e,f),(f,g),(g,a)]
    let L := (a::u).zip (u++[b])
    let inside (p : ℤ × ℤ) :=
      5 ≤ p.1 ∧ p.1 ≤ k-3 ∧ 5 ≤ p.2 ∧ p.2 ≤ k-3 ∧ p.1 + 4 < 2*p.2
    let allowed (p q : ℤ × ℤ) :=
      q.2-p.2 ≠ 2*(q.1-p.1) ∧ q.2-p.2 ≠ -(q.1-p.1)
    let turn (p q r : ℤ × ℤ) := cr (q.1-p.1) (q.2-p.2) (r.1-p.1) (r.2-p.2)
    let good (p q r s : ℤ × ℤ) :=
      cr (q.1-p.1) (q.2-p.2) (s.1-r.1) (s.2-r.2) ≠ 0 ∧
      (q ≠ r → s ≠ p →
        ¬ (turn p q r * turn p q s ≤ 0 ∧ turn r s p * turn r s q ≤ 0))
    (∀ p ∈ u, inside p) →
    (∀ t ∈ L, allowed t.1 t.2) →
    (∀ t ∈ L, ∀ v ∈ L, t.1 ≠ v.1 → good t.1 t.2 v.1 v.2) →
    (∀ t ∈ L++F, ∀ v ∈ L++F, t.1 ≠ v.1 → good t.1 t.2 v.1 v.2) := by
  intro a b c d e f g F L inside allowed turn good hu hal pair
  have along : ∀ t ∈ L++F, ∀ v ∈ F, t.1 ≠ v.1 → good t.1 t.2 v.1 v.2 := by
    rintro ⟨p,q⟩ ht ⟨r,s⟩ hv ne
    apply frame k hk p q r s hv ne
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨hp,hq⟩ := List.of_mem_zip ht
      refine Or.inr ⟨?_,?_,hal _ ht⟩
      · exact (List.mem_cons.mp hp).imp_right (hu _)
      · rcases List.mem_append.mp hq with hq | hq
        · exact Or.inr (hu q hq)
        · exact Or.inl (List.mem_singleton.mp hq)
    · exact Or.inl ht
  intro t ht v hv ne
  rcases List.mem_append.mp hv with vl | vf
  · rcases List.mem_append.mp ht with tl | tf
    · exact pair _ tl _ vl ne
    · exact good_swap _ _ _ _ (along _ hv _ tf (Ne.symm ne))
  · exact along _ ht _ vf ne

set_option maxHeartbeats 1800000 in
lemma large (core : H1) (frame : H2) (n : ℕ) (hn : 33 ≤ n) :
    let k : ℤ := n
    let a : ℤ × ℤ := (2,3)
    let b : ℤ × ℤ := (4,4)
    let c : ℤ × ℤ := (3,2)
    let d : ℤ × ℤ := (k-1,1)
    let e : ℤ × ℤ := (k,k-2)
    let f : ℤ × ℤ := (k-2,k)
    let g : ℤ × ℤ := (1,k-1)
    let w (s t : ℤ × ℤ) := s.1*t.2-t.1*s.2
    let arc (s t : ℤ × ℤ) (m : List (ℤ × ℤ)) := (s::m).zip (m++[t])
    ∃ (x y : ℕ → ℕ) (u v : List (ℤ × ℤ)), Valid n x y ∧
      (∀ r ∈ u, 0 < w a b-w a r-w r b) ∧ (∀ r ∈ v, 0 < w b c-w b r-w r c) ∧
      let p (i : ℕ) : ℤ × ℤ := (x i,y i)
      let E := (List.range n).map fun i => (p i,p ((i+1)%n))
      E = arc a b u ++ arc b c v ++ [(c,d),(d,e),(e,f),(f,g),(g,a)] ∧
      2*k^2-9*(k-1) ≤ (E.map (fun h => w h.1 h.2)).sum := by
  intro k a b c d e f g w arc
  obtain ⟨u,len,hx,hy,hside,harea,hd,hpair⟩ := core (n-7) (by omega)
  have hk : 33 ≤ k := by
    unfold k
    omega
  have box (p : ℤ × ℤ) (hp : p ∈ u) :
      5 ≤ p.1 ∧ p.1 ≤ k-3 ∧ 5 ≤ p.2 ∧ p.2 ≤ k-3 ∧ p.1 + 4 < 2*p.2 := by
    have rx : p.1.toNat ∈ Finset.Icc 5 (n-7+4) := by
      rw [← hx]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hp)
    have ry : p.2.toNat ∈ Finset.Icc 5 (n-7+4) := by
      rw [← hy]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hp)
    simp only [Finset.mem_Icc] at rx ry
    have hs := hside p hp
    unfold k
    omega
  let l := a :: (u ++ [b,c,d,e,f,g])
  have hl : l.length = n := by
    simp [l, len]
    omega
  let x (i : ℕ) := (l[i]?.getD a).1.toNat
  let y (i : ℕ) := (l[i]?.getD a).2.toNat
  have bx : Set.BijOn x (Set.Iio n) (Set.Icc 1 n) := by
    apply bij_checks
    change (Finset.range n).image (fun i => (l[i]?.getD a).1.toNat) = _
    rw [project_path l a (fun z => z.1.toNat) hl]
    ext z
    simp only [l, List.map_cons, List.map_append, List.toFinset_cons,
      List.toFinset_append, hx, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    simp [a,b,c,d,e,f,g,k]
    omega
  have byy : Set.BijOn y (Set.Iio n) (Set.Icc 1 n) := by
    apply bij_checks
    change (Finset.range n).image (fun i => (l[i]?.getD a).2.toNat) = _
    rw [project_path l a (fun z => z.2.toNat) hl]
    ext z
    simp only [l, List.map_cons, List.map_append, List.toFinset_cons,
      List.toFinset_append, hy, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    simp [a,b,c,d,e,f,g,k]
    omega
  let p (i : ℕ) : ℤ × ℤ := (x i,y i)
  have hp (i : ℕ) (hi : i < l.length) : p i = l[i] := by
    have nn : ∀ z ∈ l, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
      intro z hz
      simp only [l, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | h | rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · have q := box z h
        omega
      all_goals simp [b,c,d,e,f,g] <;> omega
    obtain ⟨h1,h2⟩ := nn _ (List.getElem_mem hi)
    simp [p,x,y,hi,max_eq_left h1,max_eq_left h2]
  let F := [(b,c),(c,d),(d,e),(e,f),(f,g),(g,a)]
  have cycle : (List.range n).map (fun i => (p i,p ((i+1)%n))) =
      arc a b u ++ F := by
    rw [close_path a (u ++ [b,c,d,e,f,g]) p hl hp]
    change ((a::u) ++ [b,c,d,e,f,g]).zip ((u ++ [b,c,d,e,f,g])++[a]) = _
    rw [List.append_assoc]
    change ((a::u) ++ [b,c,d,e,f,g]).zip (u ++ ([b] ++ [c,d,e,f,g,a])) = _
    rw [← List.append_assoc u [b], List.zip_append (by simp)]
    rfl
  refine ⟨x,y,u,[],?_,?_,?_,?_,?_⟩
  · apply valid_of_cycle n x y bx byy
    have he := cycle
    unfold p at he
    rw [he]
    exact framed_pairs frame k hk u box hd hpair
  · intro z hz
    have hs := hside z hz
    dsimp [w,a,b]
    linarith
  · simp
  · change (List.range n).map (fun i => (p i,p ((i+1)%n))) = _
    rw [cycle, List.append_assoc]
    rfl
  · change 2*k^2-9*(k-1) ≤
      (((List.range n).map (fun i => (p i,p ((i+1)%n)))).map
        (fun t => w t.1 t.2)).sum
    rw [cycle, List.map_append, List.sum_append]
    have ha : (-4 : ℤ) - (n-7 : ℕ) ≤
        ((arc a b u).map (fun t => w t.1 t.2)).sum := harea
    have area : (F.map (fun t => w t.1 t.2)).sum = 2*k^2-8*k+6 := by
      simp [F,w,a,b,c,d,e,f,g]
      ring
    rw [area]
    have cast : ((n-7 : ℕ) : ℤ) = k-7 := by
      unfold k
      omega
    linarith


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma small (n : ℕ) (hn : 25 ≤ n) (hs : n ≤ 32) :
    let k : ℤ := n
    let a : ℤ × ℤ := (2,3)
    let b : ℤ × ℤ := (4,4)
    let c : ℤ × ℤ := (3,2)
    let d : ℤ × ℤ := (k-1,1)
    let e : ℤ × ℤ := (k,k-2)
    let f : ℤ × ℤ := (k-2,k)
    let g : ℤ × ℤ := (1,k-1)
    let w (s t : ℤ × ℤ) := s.1*t.2-t.1*s.2
    let arc (s t : ℤ × ℤ) (m : List (ℤ × ℤ)) := (s::m).zip (m++[t])
    ∃ (x y : ℕ → ℕ) (u v : List (ℤ × ℤ)), Valid n x y ∧
      (∀ r ∈ u, 0 < w a b-w a r-w r b) ∧ (∀ r ∈ v, 0 < w b c-w b r-w r c) ∧
      let p (i : ℕ) : ℤ × ℤ := (x i,y i)
      let E := (List.range n).map fun i => (p i,p ((i+1)%n))
      E = arc a b u ++ arc b c v ++ [(c,d),(d,e),(e,f),(f,g),(g,a)] ∧
      2*k^2-9*(k-1) ≤ (E.map (fun h => w h.1 h.2)).sum := by
  interval_cases n
  · intro k a b c d e f g w arc
    let u : List (ℤ × ℤ) :=
      [(6,6), (8,9), (12,18), (9,11), (15,22), (7,7), (21,20),
       (10,10), (22,21), (18,16), (19,17), (11,8), (16,14), (14,13),
       (17,15), (20,19), (5,5), (13,12)]
    let path := [a] ++ u ++ [b,c,d,e,f,g]
    let x (i : ℕ) := (path[i]?.getD (0,0)).1.toNat
    let y (i : ℕ) := (path[i]?.getD (0,0)).2.toNat
    refine ⟨x,y,u,[],⟨bij_checks _ _ (by decide +kernel),
      bij_checks _ _ (by decide +kernel),?_,?_⟩,?_,?_,?_⟩
    · decide +kernel
    · simp only [Nat.forall_lt_iff_fin]
      decide +kernel
    · decide +kernel
    · simp
    · decide +kernel
  · intro k a b c d e f g w arc
    let u : List (ℤ × ℤ) :=
      [(5,5), (18,20), (14,17), (19,21), (12,13), (7,7), (15,16),
       (9,9), (22,23), (11,11), (10,10), (23,22), (8,8), (16,15),
       (6,6), (21,19), (17,14), (20,18), (13,12)]
    let path := [a] ++ u ++ [b,c,d,e,f,g]
    let x (i : ℕ) := (path[i]?.getD (0,0)).1.toNat
    let y (i : ℕ) := (path[i]?.getD (0,0)).2.toNat
    refine ⟨x,y,u,[],⟨bij_checks _ _ (by decide +kernel),
      bij_checks _ _ (by decide +kernel),?_,?_⟩,?_,?_,?_⟩
    · decide +kernel
    · simp only [Nat.forall_lt_iff_fin]
      decide +kernel
    · decide +kernel
    · simp
    · decide +kernel
  · intro k a b c d e f g w arc
    let u : List (ℤ × ℤ) :=
      [(9,8), (16,16), (21,22), (6,6), (20,21), (7,13), (15,18),
       (13,17), (18,20), (22,23), (11,10), (24,24), (12,11), (17,15),
       (10,9), (23,19), (14,12), (8,7), (19,14), (5,5)]
    let path := [a] ++ u ++ [b,c,d,e,f,g]
    let x (i : ℕ) := (path[i]?.getD (0,0)).1.toNat
    let y (i : ℕ) := (path[i]?.getD (0,0)).2.toNat
    refine ⟨x,y,u,[],⟨bij_checks _ _ (by decide +kernel),
      bij_checks _ _ (by decide +kernel),?_,?_⟩,?_,?_,?_⟩
    · decide +kernel
    · simp only [Nat.forall_lt_iff_fin]
      decide +kernel
    · decide +kernel
    · simp
    · decide +kernel
  · intro k a b c d e f g w arc
    let u : List (ℤ × ℤ) :=
      [(6,6), (9,8), (15,15), (10,9), (22,22), (7,14), (18,20),
       (13,18), (20,21), (25,25), (17,16), (24,24), (14,13), (23,23),
       (12,11), (21,19), (11,10), (19,17), (8,7), (16,12), (5,5)]
    let path := [a] ++ u ++ [b,c,d,e,f,g]
    let x (i : ℕ) := (path[i]?.getD (0,0)).1.toNat
    let y (i : ℕ) := (path[i]?.getD (0,0)).2.toNat
    refine ⟨x,y,u,[],⟨bij_checks _ _ (by decide +kernel),
      bij_checks _ _ (by decide +kernel),?_,?_⟩,?_,?_,?_⟩
    · decide +kernel
    · simp only [Nat.forall_lt_iff_fin]
      decide +kernel
    · decide +kernel
    · simp
    · decide +kernel
  · intro k a b c d e f g w arc
    let u : List (ℤ × ℤ) :=
      [(9,8), (14,14), (10,9), (23,24), (13,13), (22,23), (18,20),
       (12,15), (19,21), (6,11), (20,22), (15,18), (24,25), (25,26),
       (17,17), (11,10), (21,19), (8,7), (16,12), (5,5), (26,16),
       (7,6)]
    let path := [a] ++ u ++ [b,c,d,e,f,g]
    let x (i : ℕ) := (path[i]?.getD (0,0)).1.toNat
    let y (i : ℕ) := (path[i]?.getD (0,0)).2.toNat
    refine ⟨x,y,u,[],⟨bij_checks _ _ (by decide +kernel),
      bij_checks _ _ (by decide +kernel),?_,?_⟩,?_,?_,?_⟩
    · decide +kernel
    · simp only [Nat.forall_lt_iff_fin]
      decide +kernel
    · decide +kernel
    · simp
    · decide +kernel
  · intro k a b c d e f g w arc
    let u : List (ℤ × ℤ) :=
      [(8,8), (16,17), (19,21), (12,15), (20,22), (24,27), (17,18),
       (10,10), (23,24), (11,11), (27,26), (9,9), (26,25), (7,7),
       (21,20), (6,6), (25,23), (15,14), (22,19), (13,12), (18,16),
       (14,13), (5,5)]
    let path := [a] ++ u ++ [b,c,d,e,f,g]
    let x (i : ℕ) := (path[i]?.getD (0,0)).1.toNat
    let y (i : ℕ) := (path[i]?.getD (0,0)).2.toNat
    refine ⟨x,y,u,[],⟨bij_checks _ _ (by decide +kernel),
      bij_checks _ _ (by decide +kernel),?_,?_⟩,?_,?_,?_⟩
    · decide +kernel
    · simp only [Nat.forall_lt_iff_fin]
      decide +kernel
    · decide +kernel
    · simp
    · decide +kernel
  · intro k a b c d e f g w arc
    let u : List (ℤ × ℤ) :=
      [(6,6), (9,8), (14,14), (21,23), (11,10), (26,27), (17,22),
       (24,26), (7,17), (22,25), (27,28), (20,20), (16,15), (19,19),
       (13,12), (23,21), (12,11), (18,16), (10,9), (15,13), (28,24),
       (8,7), (25,18), (5,5)]
    let path := [a] ++ u ++ [b,c,d,e,f,g]
    let x (i : ℕ) := (path[i]?.getD (0,0)).1.toNat
    let y (i : ℕ) := (path[i]?.getD (0,0)).2.toNat
    refine ⟨x,y,u,[],⟨bij_checks _ _ (by decide +kernel),
      bij_checks _ _ (by decide +kernel),?_,?_⟩,?_,?_,?_⟩
    · decide +kernel
    · simp only [Nat.forall_lt_iff_fin]
      decide +kernel
    · decide +kernel
    · simp
    · decide +kernel
  · intro k a b c d e f g w arc
    let u : List (ℤ × ℤ) :=
      [(6,6), (11,9), (13,12), (19,19), (14,13), (26,26), (7,16),
       (20,23), (9,18), (22,24), (24,25), (29,29), (21,20), (28,28),
       (18,17), (27,27), (16,15), (23,21), (15,14), (12,10), (25,22),
       (10,8), (17,11), (8,7), (5,5)]
    let path := [a] ++ u ++ [b,c,d,e,f,g]
    let x (i : ℕ) := (path[i]?.getD (0,0)).1.toNat
    let y (i : ℕ) := (path[i]?.getD (0,0)).2.toNat
    refine ⟨x,y,u,[],⟨bij_checks _ _ (by decide +kernel),
      bij_checks _ _ (by decide +kernel),?_,?_⟩,?_,?_,?_⟩
    · decide +kernel
    · simp only [Nat.forall_lt_iff_fin]
      decide +kernel
    · decide +kernel
    · simp
    · decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a288249_R1_H2_R1.H1 := by
  intro core frame n hn
  by_cases hs : n ≤ 32
  · exact small n hn hs
  · exact large core frame n (by omega)

end OMA.R_oeis_a288249_R1_H2_R1_H1_R1
