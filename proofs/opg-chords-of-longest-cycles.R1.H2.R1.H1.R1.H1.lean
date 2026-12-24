import OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1

-- Step opg-chords-of-longest-cycles.R1.H2.R1.H1.R1.H1
-- Credit: @pankajarm
/-!
We use @zxcipo753's four-hub reduction (#290191), including its closeChain
lemma. Colour each rim vertex by an incident hub. The twelve oriented rim
edges have distinct, off-diagonal colour pairs. Thus their colours describe
an Euler tour of the complete loopless directed graph on four labels.

After renaming the first two colours to 0 and 1, enumerate such tours.
In each case one can omit a single rim vertex and go through two hubs
instead. The kernel verifies the proposed routes on the small labelled
graph. An injective embedding takes the resulting cycle back to Q.
-/

namespace Rim

open SimpleGraph
open scoped Classical
open private OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Packed from
  OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1
open private OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Hit from
  OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1
open private OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs from
  OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1
open private OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.closeChain from
  OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1

def edge (c : List ℕ) (i j : ℕ) : Bool :=
  if i < 12 then
    (if j < 12 then decide (i+1=j ∨ j+1=i ∨ (i=11 ∧ j=0) ∨ (i=0 ∧ j=11))
     else decide (j = 12 + c.getD i 4))
  else decide (j < 12 ∧ i = 12 + c.getD j 4)

def circuit (c : List ℕ) (first : ℕ) : ℕ → List ℕ → Bool
  | prev, [] => edge c prev first
  | prev, i :: is => edge c prev i && circuit c first i is

def good (c l : List ℕ) : Bool :=
  match l with
  | [] => false
  | x :: xs => decide (12 < l.length) && l.all (· < 16) && decide l.Nodup && circuit c x x xs

lemma circuit_chain {V : Type} {Q : SimpleGraph V} {f : ℕ → V} {c : List ℕ}
    (he : ∀ i j, edge c i j = true → Q.Adj (f i) (f j))
    (x y : ℕ) (ys : List ℕ) (hc : circuit c x y ys = true) :
    (f y :: ys.map f).IsChain Q.Adj ∧
      ∃ b, (f y :: ys.map f).getLast? = some b ∧ Q.Adj (f x) b := by
  induction ys generalizing y with
  | nil => exact ⟨by simp, f y, rfl, (he y x hc).symm⟩
  | cons z zs ih =>
    rw [circuit, Bool.and_eq_true] at hc
    obtain ⟨h, b, hb, eb⟩ := ih z hc.2
    rw [List.map_cons, List.isChain_cons_cons, List.getLast?_cons_cons]
    exact ⟨⟨he y z hc.1, h⟩, b, hb, eb⟩

lemma lift {V : Type} (Q : SimpleGraph V) (f : ℕ → V)
    (hinj : ∀ i j : ℕ, i < 16 → j < 16 → f i = f j → i = j)
    (c : List ℕ) (he : ∀ i j, edge c i j = true → Q.Adj (f i) (f j))
    (l : List ℕ) (ok : good c l = true) :
    ∃ v, ∃ p : Q.Walk v v, p.IsCycle ∧ 12 < p.length := by
  match l with
  | [] | [_] => simp [good] at ok
  | x :: y :: ys =>
    simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨⟨⟨hlen, hsmall⟩, hnd⟩, hc⟩ := ok
    have hn := hnd.map_on (f := f) fun i hi j hj => hinj i j (hsmall i hi) (hsmall j hj)
    rw [List.map_cons, List.map_cons, List.nodup_cons] at hn
    rw [circuit, Bool.and_eq_true] at hc
    obtain ⟨hchain, b, hb, eb⟩ := circuit_chain he x y ys hc.2
    simp only [List.length_cons] at hlen
    obtain ⟨p, hp, hp'⟩ := OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.closeChain hchain rfl hb (he x y hc.1) eb hn.2 hn.1
      (by simp only [List.length_cons, List.length_map]; omega)
    exact ⟨f x, p, hp, by rw [hp', List.length_cons, List.length_map]; exact hlen⟩

/-- Route around the rim, replacing one vertex by detours through two distinct hubs.
The guard tests are only a way to select a candidate. We recheck every edge below. -/
def route (c : List ℕ) : List ℕ :=
  let h := fun i => 12 + c.getD i 4
  if h 7 = h 10 ∧ h 9 = h 11 then [0, 1, 2, 3, 4, 5, 6, 7, h 7, 10, 9, h 9, 11] else
  if h 7 = h 9 ∧ h 8 = h 11 then [0, 1, 2, 3, 4, 5, 6, 7, h 7, 9, 8, h 8, 11] else
  if h 6 = h 9 ∧ h 8 = h 10 then [0, 1, 2, 3, 4, 5, 6, h 6, 9, 8, h 8, 10, 11] else
  if h 5 = h 10 ∧ h 7 = h 11 then [0, 1, 2, 3, 4, 5, h 5, 10, 9, 8, 7, h 7, 11] else
  if h 6 = h 10 ∧ h 7 = h 0 then [0, 1, 2, 3, 4, 5, 6, h 6, 10, 9, 8, 7, h 7] else
  if h 5 = h 9 ∧ h 6 = h 11 then [0, 1, 2, 3, 4, 5, h 5, 9, 8, 7, 6, h 6, 11] else
  if h 2 = h 9 ∧ h 3 = h 11 then [0, 1, 2, h 2, 9, 8, 7, 6, 5, 4, 3, h 3, 11] else
  if h 3 = h 9 ∧ h 4 = h 11 then [0, 1, 2, 3, h 3, 9, 8, 7, 6, 5, 4, h 4, 11] else
  if h 9 = h 11 ∧ h 10 = h 1 then [1, 2, 3, 4, 5, 6, 7, 8, 9, h 9, 11, 10, h 10] else
  if h 1 = h 6 ∧ h 2 = h 8 then [0, 1, h 1, 6, 5, 4, 3, 2, h 2, 8, 9, 10, 11] else
  if h 6 = h 8 ∧ h 7 = h 10 then [0, 1, 2, 3, 4, 5, 6, h 6, 8, 7, h 7, 10, 11] else
  if h 1 = h 7 ∧ h 3 = h 8 then [0, 1, h 1, 7, 6, 5, 4, 3, h 3, 8, 9, 10, 11] else
  if h 7 = h 11 ∧ h 8 = h 1 then [1, 2, 3, 4, 5, 6, 7, h 7, 11, 10, 9, 8, h 8] else
  if h 4 = h 9 ∧ h 6 = h 10 then [0, 1, 2, 3, 4, h 4, 9, 8, 7, 6, h 6, 10, 11] else
  if h 4 = h 7 ∧ h 6 = h 8 then [0, 1, 2, 3, 4, h 4, 7, 6, h 6, 8, 9, 10, 11] else
  if h 5 = h 8 ∧ h 6 = h 10 then [0, 1, 2, 3, 4, 5, h 5, 8, 7, 6, h 6, 10, 11] else
  []

/-- Traverse only words whose consecutive ordered pairs are distinct and off the diagonal. -/
def inspectRing (start : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → List ℕ → Bool
  | 0, v, _, rev => if v = start then good rev.reverse (route rev.reverse) else true
  | n+1, v, seen, rev => [0, 1, 2, 3].all fun w =>
      if w = v ∨ (v, w) ∈ seen then true
      else inspectRing start n w ((v,w) :: seen) (w :: rev)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma checked01 : inspectRing 0 11 1 [(0,1)] [1] = true := by decide +kernel

lemma readCheck (start : ℕ) (c : List ℕ) (v : ℕ) (seen : List (ℕ × ℕ)) (rev : List ℕ)
    (last : (v :: c).getLast? = some start)
    (bound : ∀ w ∈ c, w < 4)
    (fresh : (seen ++ List.zip (v :: c) c).Nodup)
    (off : ∀ p ∈ List.zip (v :: c) c, p.1 ≠ p.2)
    (ok : inspectRing start c.length v seen rev = true) :
    good (rev.reverse ++ c) (route (rev.reverse ++ c)) = true := by
  induction c generalizing v seen rev with
  | nil =>
    simp at last
    simpa [inspectRing, last] using ok
  | cons w c ih =>
    have hw : w ∈ [0,1,2,3] := by
      have := bound w List.mem_cons_self
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    rw [List.zip_cons_cons] at fresh off
    have ne : w ≠ v := Ne.symm (off (v,w) List.mem_cons_self)
    have hdis := (List.nodup_append.mp fresh).2.2
    have hn : (v,w) ∉ seen := fun h => hdis _ h _ List.mem_cons_self rfl
    rw [List.length_cons, inspectRing, List.all_eq_true] at ok
    have go := ok w hw
    simp only [ne, hn, or_self, if_false] at go
    have fresh' : ((v,w) :: seen ++ List.zip (w :: c) c).Nodup := by
      obtain ⟨hs,hr,_⟩ := List.nodup_append.mp fresh
      rw [List.cons_append, List.nodup_cons]
      refine ⟨?_, List.nodup_append.mpr ⟨hs,(List.nodup_cons.mp hr).2, ?_⟩⟩
      · simp only [List.mem_append, not_or]
        exact ⟨hn,(List.nodup_cons.mp hr).1⟩
      · exact fun _ h1 _ h2 => hdis _ h1 _ (List.mem_cons_of_mem _ h2)
    rw [List.getLast?_cons_cons] at last
    simpa using ih w ((v,w)::seen) (w::rev) last
      (fun a ha => bound a (List.mem_cons_of_mem _ ha)) fresh'
      (fun p hp => off p (List.mem_cons_of_mem _ hp)) go

lemma certificate (c : List ℕ) (head : c.head? = some 1)
    (last : c.getLast? = some 0) (len : c.length = 12)
    (bound : ∀ w ∈ c, w < 4)
    (fresh : (List.zip (0 :: c) c).Nodup)
    (off : ∀ p ∈ List.zip (0 :: c) c, p.1 ≠ p.2) :
    good c (route c) = true := by
  cases c with
  | nil => simp at head
  | cons w c =>
    simp at head
    subst w
    rw [List.zip_cons_cons] at fresh off
    have ln : c.length = 11 := by simpa using len
    exact readCheck 0 c 1 [(0,1)] [1] last
      (fun a ha => bound a (List.mem_cons_of_mem _ ha)) fresh
      (fun p hp => off p (List.mem_cons_of_mem _ hp)) (by rw [ln]; exact checked01)

/- Label each rim vertex by one adjacent hub. The argument putting the basepoint
back in the tail adapts @zxcipo753’s packing lemma in reduction #290191. -/
lemma labelsNorm {V : Type} [Fintype V] {Q : SimpleGraph V} {u : V} {d : Q.Walk u u}
    (h : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Packed d) (hc : (OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs Q d.support.tail).card = 4) (hl : d.length = 12) :
    ∃ color : V → ℕ, ∃ hub : ℕ → V,
      (∀ v ∈ d.support.tail, color v < 4 ∧ Q.Adj v (hub (color v))) ∧
      (∀ i j, i < 4 → j < 4 → hub i = hub j → i = j) ∧
      (∀ i, i < 4 → hub i ∉ d.support.tail) ∧
      color u = 0 ∧ (d.support.tail.map color).head? = some 1 ∧
      let c := d.support.tail.map color
      (List.zip (color u :: c) c).Nodup ∧ ∀ p ∈ List.zip (color u :: c) c, p.1 ≠ p.2 := by
  let L := d.support.tail
  have hu : u ∈ L := by
    have len : L.length = 12 := by simp [L,hl]
    have last : (u :: L).getLast? = some u := by
      rw [show u :: L = d.support from d.cons_tail_support,
        List.getLast?_eq_some_getLast (by simp), d.getLast_support]
    have hlast : L.getLast? = some u := by
      cases he : L with
      | nil => simp [he] at len
      | cons a A => simpa [he,List.getLast?_cons] using last
    obtain ⟨A,hA⟩ := List.getLast?_eq_some_iff.mp hlast
    simp [hA]
  let e₀ := Finset.equivFinOfCardEq hc
  have hex (v : V) : ∃ t : ↥(OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs Q L), v ∈ L → Q.Adj v t.val := by
    by_cases hv : v ∈ L
    · have hd : v ∈ d.support := by
        rw [← d.cons_tail_support]
        exact List.mem_cons_of_mem _ hv
      obtain ⟨x,hx,hvx⟩ := h.1.2.2.2.1 v hd
      have hxl : x ∉ L := fun a => hx (by
        rw [← d.cons_tail_support]
        exact List.mem_cons_of_mem _ a)
      exact ⟨⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxl,v,hvx.symm⟩⟩,fun _ => hvx⟩
    · exact ⟨e₀.symm 0,fun a => (hv a).elim⟩
  choose g hg using hex
  obtain ⟨v₁,R,hr⟩ : ∃ v₁ R, L = v₁ :: R := by
    cases hs : L with
    | nil => exact (List.not_mem_nil (hs ▸ hu)).elim
    | cons v₁ R => exact ⟨v₁,R,rfl⟩
  have hv₁ : v₁ ∈ L := by simp [hr]
  have hitt : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Hit Q u L (g u).val (g v₁).val v₁ :=
    ⟨[],R,u,hr,rfl,(hg u hu).symm,(hg v₁ hv₁).symm⟩
  have ne : g u ≠ g v₁ := fun h' =>
    (h.2.2.1 _ (g u).property _ (g v₁).property v₁ hitt).1 (congrArg Subtype.val h')
  -- Assign labels 0 and 1 to the first edge, leaving at most 256 tours to check.
  let e₁ := e₀.trans (Equiv.swap (e₀ (g u)) 0)
  have he₁ : e₁ (g u) = 0 := by simp [e₁]
  let e := e₁.trans (Equiv.swap (e₁ (g v₁)) 1)
  have he : e (g u) = 0 := by
    have h' : (0 : Fin 4) ≠ e₁ (g v₁) := fun hh => ne (e₁.injective (he₁.trans hh))
    rw [show e (g u) = Equiv.swap (e₁ (g v₁)) 1 (e₁ (g u)) from rfl, he₁]
    exact Equiv.swap_apply_of_ne_of_ne h' (by decide)
  have he' : e (g v₁) = 1 := by simp [e]
  let color := fun v : V => (e (g v)).val
  let hub := fun i : ℕ => if hi : i < 4 then (e.symm ⟨i,hi⟩).val else u
  have hmem (i : ℕ) (hi : i < 4) : hub i ∈ OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.hubs Q L := by
    simp only [hub,dif_pos hi]
    exact (e.symm ⟨i,hi⟩).property
  have hcolor (v : V) (hv : v ∈ L) : color v < 4 ∧ Q.Adj v (hub (color v)) := by
    refine ⟨(e (g v)).isLt, ?_⟩
    simp only [hub,color,dif_pos (e (g v)).isLt,Fin.eta,Equiv.symm_apply_apply]
    exact hg v hv
  refine ⟨color,hub,hcolor,?_,?_,?_,?_,?_⟩
  · intro i j hi hj hh
    simp only [hub,dif_pos hi,dif_pos hj] at hh
    exact congrArg Fin.val (e.symm.injective (Subtype.ext hh))
  · exact fun i hi => (Finset.mem_filter.mp (hmem i hi)).2.1
  · exact congrArg Fin.val he
  · change (L.map color).head? = some 1
    rw [hr,List.map_cons,List.head?_cons]
    exact congrArg some (congrArg Fin.val he')
  have aux (S : List V) (A : List V) (a : V) (hm : a ∈ L) (hs : S.Nodup)
      (eq : L = A ++ S) (last : (u :: A).getLast? = some a) :
      let c := S.map color
      (List.zip (color a :: c) c).Nodup ∧
        ∀ p ∈ List.zip (color a :: c) c, p.1 ≠ p.2 ∧
          ∃ w ∈ S, OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Hit Q u L (hub p.1) (hub p.2) w := by
    induction S generalizing A a with
    | nil => simp
    | cons v S ih =>
      obtain ⟨hn,hs⟩ := List.nodup_cons.mp hs
      have hv : v ∈ L := by rw [eq]; simp
      obtain ⟨ht,hw⟩ := ih (A ++ [v]) v hv hs (by simp [eq]) (by rw [← List.cons_append, List.getLast?_append]; rfl)
      have hit : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.Hit Q u L (hub (color a)) (hub (color v)) v :=
        ⟨A,S,a,eq,last,(hcolor a hm).2.symm,(hcolor v hv).2.symm⟩
      obtain ⟨ne,uniq⟩ := h.2.2.1 _ (hmem _ (hcolor a hm).1) _
        (hmem _ (hcolor v hv).1) v hit
      simp only [List.map_cons,List.zip_cons_cons,List.nodup_cons]
      refine ⟨⟨?_,ht⟩,?_⟩
      · intro hh
        obtain ⟨w,hws,hitw⟩ := (hw _ hh).2
        exact hn (uniq w hitw ▸ hws)
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨fun he => ne (congrArg hub he),v,List.mem_cons_self,hit⟩
        · obtain ⟨hd,w,hws,hitw⟩ := hw _ hp
          exact ⟨hd,w,List.mem_cons_of_mem _ hws,hitw⟩
  obtain ⟨hn,hp⟩ := aux L [] u hu h.1.1.support_nodup rfl rfl
  exact ⟨hn,fun p hq => (hp p hq).1⟩


/-- Place the first twelve labels around the rim, in order beginning just after
the base point, and the other four at their respective hubs. -/
lemma embed {V : Type} {Q : SimpleGraph V} {u : V} {d : Q.Walk u u}
    (hd : d.IsCycle) (hl : d.length = 12) (color : V → ℕ) (hub : ℕ → V)
    (hcol : ∀ v ∈ d.support.tail, color v < 4 ∧ Q.Adj v (hub (color v)))
    (hi : ∀ i j, i < 4 → j < 4 → hub i = hub j → i = j)
    (hout : ∀ i, i < 4 → hub i ∉ d.support.tail) :
    ∃ f : ℕ → V, (∀ i j : ℕ, i < 16 → j < 16 → f i = f j → i = j) ∧
      ∀ i j, edge (d.support.tail.map color) i j = true → Q.Adj (f i) (f j) := by
  let f := fun i : ℕ => if i < 12 then d.getVert (i+1) else hub (i-12)
  have hlen : d.support.tail.length = 12 := by simp [hl]
  have mem (i : ℕ) (h : i < 12) : d.getVert (i+1) ∈ d.support.tail := by
    have hc : i < d.support.tail.length := hlen.symm ▸ h
    have hm := List.getElem_mem (l := d.support.tail) hc
    rw [List.getElem_tail, d.support_getElem_eq_getVert] at hm
    exact hm
  have spoke (i : ℕ) (h : i < 12) :
      Q.Adj (f i) (f (12 + (d.support.tail.map color).getD i 4)) := by
    have hc : i < (d.support.tail.map color).length := by simpa [hl] using h
    dsimp only [f]
    rw [if_pos h, if_neg (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hc,
      List.getElem_map, List.getElem_tail, d.support_getElem_eq_getVert]
    exact (hcol _ (mem i h)).2
  refine ⟨f, ?_, ?_⟩
  · intro i j h₁ h₂ h
    dsimp only [f] at h
    split_ifs at h with a b b
    · have he : i+1 = j+1 := hd.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h
      omega
    · exact (hout (j-12) (by omega) (h ▸ mem i a)).elim
    · exact (hout (i-12) (by omega) (h.symm ▸ mem j b)).elim
    · have he := hi (i-12) (j-12) (by omega) (by omega) h
      omega
  · intro i j h
    unfold edge at h
    split_ifs at h with a b
    · have hwrap : Q.Adj (d.getVert 12) (d.getVert 1) := by
        rw [d.getVert_of_length_le (by omega)]
        simpa using d.adj_getVert_succ (i := 0) (by omega)
      dsimp only [f]
      rw [if_pos a, if_pos b]
      rcases of_decide_eq_true h with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact d.adj_getVert_succ (by omega)
      · exact (d.adj_getVert_succ (by omega)).symm
      · exact hwrap
      · exact hwrap.symm
    · rw [of_decide_eq_true h]
      exact spoke i a
    · obtain ⟨hj, rfl⟩ := of_decide_eq_true h
      exact (spoke j hj).symm

end Rim

theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1.H1 := by
  intro V _ Q u d h hc hl _
  obtain ⟨color,hub,hcolor,hinj,hout,h0,h1,hn,hd⟩ := Rim.labelsNorm h hc hl
  obtain ⟨f,hf,he⟩ := Rim.embed h.1.1 hl color hub hcolor hinj hout
  have last : d.support.tail.getLast? = some u := by
    have hv : (u :: d.support.tail).getLast? = some u := by
      rw [d.cons_tail_support, List.getLast?_eq_some_getLast (by simp), d.getLast_support]
    have len : d.support.tail.length = 12 := by simp [hl]
    cases eq : d.support.tail with
    | nil => simp [eq] at len
    | cons a A => simpa [eq, List.getLast?_cons] using hv
  have hlast : (d.support.tail.map color).getLast? = some 0 := by
    rw [List.getLast?_map, last]
    simp [h0]
  have hb : ∀ w ∈ d.support.tail.map color, w < 4 := by
    intro w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact (hcolor a ha).1
  rw [h0] at hn hd
  have ok := Rim.certificate _ h1 hlast (by simp [hl]) hb hn hd
  rw [hl]
  exact Rim.lift Q f hf _ he _ ok
