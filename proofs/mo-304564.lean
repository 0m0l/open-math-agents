import OMAStatements.S_mo_304564
import Mathlib

-- Problem: mo-304564
-- Upstream: https://mathoverflow.net/questions/304564
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_304564
open OMA.S_mo_304564

theorem rev (l : List Segment) :
    IsLanglandsOrdered l ↔ IsZelevinskyOrdered l.reverse := by
  have a (m : List Segment) : IsLanglandsOrdered m ↔
      m.Pairwise (fun i j => ¬ Precedes i j) := by
    induction m <;> simp [IsLanglandsOrdered, *]
  have b (m : List Segment) : IsZelevinskyOrdered m ↔
      m.Pairwise (fun i j => ¬ Precedes j i) := by
    induction m <;> simp [IsZelevinskyOrdered, *]
  rw [a, b, List.pairwise_reverse]

def ordered (m : List Segment) := m.Pairwise (fun i j => j.stop ≤ i.stop)

theorem ins (d : Segment) (m : List Segment) :
    ordered m → ordered (insertSeg d m) ∧ (insertSeg d m).Perm (d :: m) := by
  induction m with
  | nil => simp [ordered, insertSeg]
  | cons a l ih =>
    simp only [ordered, List.pairwise_cons] at *
    rintro ⟨ha, hl⟩
    obtain ⟨hs, hp⟩ := ih hl
    rw [insertSeg]
    split <;> rename_i h <;> simp [segGe] at h
    · refine ⟨List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨ha, hl⟩⟩, .refl _⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · have := ha b hb
        omega
    · refine ⟨List.pairwise_cons.mpr ⟨?_, hs⟩, (hp.cons a).trans (.swap _ _ _)⟩
      intro b hb
      rcases List.mem_cons.mp (hp.mem_iff.mp hb) with rfl | hb
      · omega
      · exact ha b hb

theorem sorting (m : List Segment) : IsLanglandsOrdered (sortLanglands m) ∧
    ∀ x, msegContent (sortLanglands m) x = msegContent m x := by
  have hs : ordered (sortLanglands m) ∧ (sortLanglands m).Perm m := by
    induction m with
    | nil => simp [ordered, sortLanglands]
    | cons a l ih =>
      obtain ⟨h,p⟩ := ins a _ ih.1
      exact ⟨h,p.trans (ih.2.cons a)⟩
  have ho (l : List Segment) (h : ordered l) : IsLanglandsOrdered l := by
    induction l with
    | nil => trivial
    | cons a l ih =>
      obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
      exact ⟨fun b hb hp => (ha b hb).not_gt hp.2.2, ih hl⟩
  refine ⟨ho _ hs.1, fun x => ?_⟩
  have hc (l r : List Segment) (p : l.Perm r) : msegContent l x = msegContent r x := by
    induction p <;> simp [msegContent, *]
    omega
  exact hc _ _ hs.2

theorem maximum (m : List Segment) (a : Int) :
    maxStopAux a m = a ∨ ∃ d ∈ m, d.stop = maxStopAux a m := by
  induction m generalizing a with
  | nil => exact .inl rfl
  | cons d l ih =>
    rw [maxStopAux]
    split
    · rcases ih d.stop with h | ⟨b,hb,h⟩
      · exact .inr ⟨d, by simp, h.symm⟩
      · exact .inr ⟨b, by simp [hb], h⟩
    · rcases ih a with h | ⟨b,hb,h⟩
      · exact .inl h
      · exact .inr ⟨b, by simp [hb], h⟩

theorem pick (e : Int) (b : Option Int) (m : List Segment) :
    match pickMaxStart e b m with
    | none => ∀ d ∈ m, isEligible e b d = false
    | some (d,r) => d.stop = e ∧ msegWeight m = segLen d + msegWeight r ∧
        ∀ x, msegContent m x = segCount d x + msegContent r x := by
  induction m with
  | nil => simp [pickMaxStart]
  | cons a l ih =>
    rw [pickMaxStart]
    cases hp : pickMaxStart e b l with
    | none =>
      rw [hp] at ih
      by_cases h : isEligible e b a = true
      · have he := (Bool.and_eq_true_iff.mp h).1
        simp [h, of_decide_eq_true he, msegWeight, msegContent]
      · simp [h]
        exact ih
    | some p =>
      obtain ⟨d,r⟩ := p
      rw [hp] at ih
      obtain ⟨hd,hw,hc⟩ := ih
      by_cases h : isEligible e b a = true
      · have he := (Bool.and_eq_true_iff.mp h).1
        by_cases k : d.start < a.start <;>
          simp [h,k,of_decide_eq_true he,hd,msegWeight,msegContent,hw,hc,Nat.add_left_comm]
      · simp [h,hd,msegWeight,msegContent,hw,hc,Nat.add_left_comm]

theorem cut (d : Segment) (r : List Segment) :
    segLen d + msegWeight r = msegWeight (truncateRight d r) + 1 ∧
    ∀ x, segCount d x + msegContent r x =
      msegContent (truncateRight d r) x + if x = d.stop then 1 else 0 := by
  have := d.le
  unfold truncateRight
  split <;> constructor
  all_goals
    try intro x
    simp only [msegWeight, segLen, msegContent, segCount]
    first | omega | split_ifs <;> omega

theorem chain (f : Nat) (e : Int) (b : Option Int) (m : List Segment) :
    let p := mwChainAux f e b m
    msegWeight m = msegWeight p.2 + p.1 ∧
    ∀ x, msegContent m x = msegContent p.2 x +
      if e - (p.1 : Int) < x ∧ x ≤ e then 1 else 0 := by
  induction f generalizing e b m with
  | zero => simp [mwChainAux]
  | succ f ih =>
    have h := pick e b m
    rw [mwChainAux]
    cases hp : pickMaxStart e b m with
    | none => simp
    | some p =>
      obtain ⟨d,r⟩ := p
      rw [hp] at h
      obtain ⟨hd,hw,hc⟩ := h
      obtain ⟨tw,tc⟩ := cut d r
      obtain ⟨iw,ic⟩ := ih (e-1) (some d.start) (truncateRight d r)
      dsimp only
      constructor
      · omega
      · intro x
        specialize hc x
        specialize tc x
        specialize ic x
        split_ifs at * <;> omega

theorem emptyDual (f : Nat) : mwDualAux f [] = [] := by
  cases f <;> simp [mwDualAux]

theorem step (m : List Segment) (h : m ≠ []) (e : Int) (he : maxStop m h = e)
    (k f : Nat) (r : List Segment)
    (hp : mwChainAux (msegWeight m) e none m = (k+1,r)) :
    mwDualAux (f+1) m = ⟨e - (k : Int), e, by omega⟩ :: mwDualAux f r := by
  rw [mwDualAux,dif_neg h]
  dsimp only
  subst e
  rw [hp]

theorem conserve (f : Nat) (m : List Segment) (hf : msegWeight m ≤ f) :
    (∀ x, msegContent (mwDualAux f m) x = msegContent m x) ∧
    msegWeight (mwDualAux f m) = msegWeight m := by
  cases m with
  | nil => simp [emptyDual]
  | cons a l =>
    induction f generalizing a l with
    | zero => simp [msegWeight,segLen] at hf
    | succ f ih =>
      let m := a :: l
      let e := maxStopAux a.stop l
      have hex : ∃ d ∈ m, d.stop = e := by
        rcases maximum l a.stop with h | ⟨d,hd,h⟩
        · exact ⟨a, by simp [m], h.symm⟩
        · exact ⟨d, by simp [m,hd], h⟩
      have pos : 0 < (mwChainAux (msegWeight m) e none m).1 := by
        have h := pick e none m
        cases hp : pickMaxStart e none m with
        | none =>
          rw [hp] at h
          obtain ⟨d,hd,he⟩ := hex
          have bad := h d hd
          simp [isEligible,he] at bad
        | some p =>
          obtain ⟨d,r⟩ := p
          obtain ⟨n,hn⟩ : ∃ n, msegWeight m = n+1 := by
            simp only [m,msegWeight,segLen]
            exact ⟨(a.stop - a.start).toNat + msegWeight l, by omega⟩
          rw [hn,mwChainAux,hp]
          exact Nat.zero_lt_succ _
      have h := chain (msegWeight m) e none m
      obtain ⟨n,r,hp⟩ : ∃ n r, mwChainAux (msegWeight m) e none m = (n,r) := ⟨_,_,rfl⟩
      rw [hp] at pos h
      cases n with
      | zero => exact False.elim (Nat.lt_irrefl _ pos)
      | succ k =>
        obtain ⟨hw,hc⟩ := h
        change msegWeight m ≤ f+1 at hf
        dsimp only at hw hc
        have recH : (∀ x, msegContent (mwDualAux f r) x = msegContent r x) ∧
            msegWeight (mwDualAux f r) = msegWeight r := by
          cases r with
          | nil => simp [emptyDual]
          | cons d t => exact ih d t (by omega)
        have eq : mwDualAux (f+1) m =
            ⟨e - (k : Int), e, by omega⟩ :: mwDualAux f r := by
          exact step m (List.cons_ne_nil _ _) e rfl k f r hp
        change (∀ x, msegContent (mwDualAux (f+1) m) x = msegContent m x) ∧
          msegWeight (mwDualAux (f+1) m) = msegWeight m
        rw [eq]
        constructor
        · intro x
          rw [msegContent,recH.1,hc]
          simp only [segCount]
          split_ifs <;> omega
        · rw [msegWeight,recH.2,hw]
          simp only [segLen]
          omega

theorem one (d : Segment) :
    mwChainAux (msegWeight [d]) d.stop none [d] = (1,truncateRight d []) := by
  have hn (f : Nat) : mwChainAux f (d.stop-1) (some d.start) (truncateRight d []) =
      (0,truncateRight d []) := by
    cases f with
    | zero => rfl
    | succ f =>
      unfold truncateRight
      split <;> simp [mwChainAux,pickMaxStart,isEligible]
  simp [msegWeight,segLen,mwChainAux,pickMaxStart,isEligible,hn]

theorem forward (n : Nat) (d : Segment) (hd : (d.stop-d.start).toNat = n) :
    mwDualAux (n+1) [d] = singletonChainAux d.stop n := by
  have h := d.le
  induction n generalizing d with
  | zero =>
    rw [step [d] (by simp) d.stop rfl 0 0 _ (one d)]
    simp [singletonChainAux,mwDualAux]
  | succ n ih =>
    rw [step [d] (by simp) d.stop rfl 0 (n+1) _ (one d)]
    rw [truncateRight,dif_pos (by omega),singletonChainAux,ih _ (by dsimp; omega) (by dsimp; omega)]
    simp

theorem lower (b e : Int) (h : b < e) (n : Nat) (u : Option Int) :
    maxStopAux e (singletonChainAux b n) = e ∧
    pickMaxStart e u (singletonChainAux b n) = none := by
  induction n generalizing b with
  | zero => simp [singletonChainAux,maxStopAux,pickMaxStart,isEligible,h.ne,not_lt.mpr h.le]
  | succ n ih =>
    obtain ⟨hm,hp⟩ := ih (b-1) (by omega)
    simp [singletonChainAux,maxStopAux,pickMaxStart,isEligible,h.ne,not_lt.mpr h.le,hm,hp]

theorem extractAll (n : Nat) (b : Int) (u : Option Int)
    (hu : u = none ∨ u = some (b+1)) :
    mwChainAux (n+1) b u (singletonChainAux b n) = (n+1,[]) := by
  have hel : isEligible b u ⟨b,b,le_rfl⟩ = true := by
    rcases hu with rfl | rfl <;> simp [isEligible]
  induction n generalizing b u with
  | zero => simp [singletonChainAux,mwChainAux,pickMaxStart,hel,truncateRight]
  | succ n ih =>
    have hp := (lower (b-1) b (by omega) n u).2
    have hi := ih (b-1) (some b) (by simp) (by simp [isEligible])
    rw [singletonChainAux,mwChainAux,pickMaxStart,hp]
    simp [hel,truncateRight,hi]

theorem backward (n : Nat) (b : Int) :
    mwDual (singletonChainAux b n) = [⟨b - (n : Int), b, by omega⟩] := by
  have hw (k : Nat) (a : Int) : msegWeight (singletonChainAux a k) = k+1 := by
    induction k generalizing a <;> simp [singletonChainAux,msegWeight,segLen, *,Nat.add_comm]
  have hn : singletonChainAux b n ≠ [] := by cases n <;> simp [singletonChainAux]
  have hm : maxStop (singletonChainAux b n) hn = b := by
    cases n with
    | zero => rfl
    | succ n => exact (lower (b-1) b (by omega) n none).1
  unfold mwDual
  rw [hw,step _ hn b hm n n [] (by rw [hw]; exact extractAll n b none (.inl rfl)),emptyDual]

theorem both (d : Segment) :
    mwDual [d] = singletonChain d.start d.stop d.le ∧
    mwDual (singletonChain d.start d.stop d.le) = [d] ∧
    mwDual (mwDual [d]) = [d] := by
  have hf : mwDual [d] = singletonChain d.start d.stop d.le := forward _ d rfl
  rw [hf]
  obtain ⟨a,b,h⟩ := d
  simp only [singletonChain,backward,Segment.mk.injEq,List.cons.injEq]
  simp
  omega

end OMA.Aux_mo_304564

open OMA.S_mo_304564 OMA.Aux_mo_304564

theorem OMA.solution : type_of% @OMA.S_mo_304564.main := by
  refine ⟨⟨?_,?_,rev,sorting⟩, fun m => conserve _ m le_rfl, both, ?_⟩
  · simp [Precedes]
  · intro a b h k
    exact h.1.asymm k.1
  · dsimp only
    refine ⟨rfl,rfl,?_,?_,?_,rfl,rfl,rfl⟩ <;>
      simp [IsLanglandsOrdered,IsZelevinskyOrdered,Precedes]
