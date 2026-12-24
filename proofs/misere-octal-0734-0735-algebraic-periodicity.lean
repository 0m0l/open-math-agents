import OMAStatements.S_misere_octal_0734_0735_algebraic_periodicity

-- Problem: Algebraic periodicity of misère octal games 0.734 and 0.735
-- Credit: @rongou
-- Inspired by the three regions on p. 27 of Kai Liang, A Finite Automaton
-- Approach to Combinatorial Games, https://arxiv.org/pdf/2608.13273v2.
-- The boundary here is different. In particular (2,2) loses and (3,1) wins.
-- We prove the outcome criterion by constructing replies, for both games.

open OMA.S_misere_octal_0734_0735_algebraic_periodicity

namespace Octal734

/- We count disjoint pairs within heaps. The excess to use here involves the
   sum of the integer halves, so heaps of size one do not affect it. -/
def pairs : List ℕ → ℕ
  | [] => 0
  | h :: r => h / 2 + pairs r

def peak : List ℕ → ℕ
  | [] => 0
  | h :: r => max h (peak r)

def Good (a m : ℕ) : Prop :=
  (m ≤ a + 2 ∧ a % 2 = 0) ∨ (a + 2 < m ∧ m % 2 = a % 2)

def Criterion (s a m : ℕ) : Prop :=
  (a = 0 ∧ s % 2 = 1) ∨ (0 < a ∧ s % 2 = 0 ∧ Good a m)

def P (u : List ℕ) : Prop := Criterion u.sum (pairs u) (peak u)

theorem stats {u v : List ℕ} (p : u.Perm v) :
    u.sum = v.sum ∧ pairs u = pairs v ∧ peak u = peak v := by
  induction p with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x _ ih => simp only [List.sum_cons, pairs, peak, ih.1, ih.2.1, ih.2.2, and_self]
  | swap x y r =>
    simp only [List.sum_cons, pairs, peak]
    omega
  | trans _ _ p q => exact ⟨p.1.trans q.1, p.2.1.trans q.2.1, p.2.2.trans q.2.2⟩

theorem permP {u v : List ℕ} (p : u.Perm v) : P u ↔ P v := by
  obtain ⟨a,b,c⟩ := stats p
  unfold P
  rw [a,b,c]

theorem bounds (r : List ℕ) :
    peak r ≤ 2 * pairs r + 1 ∧ 2 * pairs r ≤ r.sum ∧
    (peak r ≤ 1 → pairs r = 0) ∧ (peak r = 0 → r.sum = 0) := by
  induction r with
  | nil => simp [pairs, peak]
  | cons h r ih =>
    simp only [pairs, peak, List.sum_cons]
    omega

theorem mem_peak (r : List ℕ) (h : 0 < peak r) : peak r ∈ r := by
  induction r with
  | nil => simp [peak] at h
  | cons x r ih =>
    simp only [peak] at h ⊢
    rcases Nat.le_total x (peak r) with h'|h'
    · rw [Nat.max_eq_right h']
      exact List.mem_cons_of_mem x (ih (by omega))
    · rw [Nat.max_eq_left h']
      exact List.mem_cons_self

theorem le_peak {r : List ℕ} {h : ℕ} (hh : h ∈ r) : h ≤ peak r := by
  induction r with
  | nil => simp at hh
  | cons x r ih =>
    simp only [peak]
    rcases List.mem_cons.mp hh with rfl|hr
    · omega
    · have := ih hr
      omega

theorem peak_le {r : List ℕ} {m : ℕ} (h : ∀ x ∈ r, x ≤ m) : peak r ≤ m := by
  by_cases z : 0 < peak r
  · exact h _ (mem_peak r z)
  · omega

theorem extract {u : List ℕ} {h : ℕ} (hh : h ∈ u) :
    ∃ r, u.Perm (h :: r) := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hh
  exact ⟨s ++ t, List.perm_middle⟩

theorem odd_mem {u : List ℕ} (hs : u.sum % 2 = 1) : ∃ h ∈ u, h % 2 = 1 := by
  induction u with
  | nil => simp at hs
  | cons h u ih =>
    by_cases a : h % 2 = 1
    · exact ⟨h, List.mem_cons_self,a⟩
    · rw [List.sum_cons] at hs
      obtain ⟨x,hx,h'⟩ := ih (by omega)
      exact ⟨x,List.mem_cons_of_mem _ hx,h'⟩

section

theorem switch (s t r : List ℕ) :
    (s ++ t ++ r).Perm (t ++ (s ++ r)) := by
  rw [List.append_assoc]
  exact List.perm_append_comm_assoc s t r

def Can (g : Bool) (u : List ℕ) : Prop := ∃ v, Move g u v ∧ P v

variable {g : Bool} {u r : List ℕ} {h : ℕ}

theorem play {t : List ℕ} (e : u.Perm (h :: r))
    (a : HeapMove g h t) (hp : P (t ++ r)) : Can g u := by
  have hm := e.mem_iff.mpr (List.mem_cons_self (a := h))
  obtain ⟨s,v,rfl⟩ := List.mem_iff_append.mp hm
  have p : (s ++ v).Perm r := (List.perm_middle.symm.trans e).cons_inv
  exact ⟨s ++ t ++ v, ⟨s,v,t,h,rfl,rfl,a⟩,
    (permP ((switch s t v).trans (p.append_left t))).mpr hp⟩

theorem zeroP : P (0 :: r) ↔ P r := by
  simp [P, pairs, peak]

theorem one (e : u.Perm (h :: r)) (hh : 1 ≤ h)
    (hp : P ((h-1) :: r)) : Can g u := by
  by_cases a : h = 1
  · subst h
    exact play e (.takeOne g) (zeroP.mp hp)
  · have step : HeapMove g h [h-1] := by
      simpa only [show h - 1 + 1 = h by omega] using HeapMove.keepAfterOne g (h-1) (by omega)
    exact play e step hp

theorem two (e : u.Perm (h :: r)) (hh : 2 ≤ h)
    (hp : P ((h-2) :: r)) : Can g u := by
  by_cases a : h = 2
  · subst h
    exact play e (.takeTwo g) (zeroP.mp hp)
  · have step : HeapMove g h [h-2] := by
      simpa only [show h - 2 + 2 = h by omega] using HeapMove.keepAfterTwo g (h-2) (by omega)
    exact play e step hp

theorem split1 (e : u.Perm (h :: r)) (x y : ℕ)
    (hx : 0 < x) (hy : 0 < y) (eq : x + y + 1 = h)
    (hp : P (x :: y :: r)) : Can g u := by
  subst h
  exact play e (.splitOne g x y hx hy) hp

theorem split3 (e : u.Perm (h :: r)) (x y : ℕ)
    (hx : 0 < x) (hy : 0 < y) (eq : x + y + 3 = h)
    (hp : P (x :: y :: r)) : Can g u := by
  subst h
  exact play e (.splitThree g x y hx hy) hp

theorem move_sum {v : List ℕ} (step : Move g u v) : v.sum < u.sum := by
  obtain ⟨s,t,b,x,rfl,rfl,hx⟩ := step
  cases hx <;> simp only [List.sum_append, List.sum_cons, List.sum_nil] <;> omega

theorem has_move (g : Bool) (h : 0 < u.sum) : ∃ v, Move g u v := by
  have a := bounds u
  have hm : peak u ∈ u := mem_peak _ (by omega)
  generalize me : peak u = m at hm
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hm
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero => exact ⟨_,s,t,[],1,rfl,rfl,.takeOne g⟩
    | succ k => exact ⟨_,s,t,[k+1],k+1+1,rfl,rfl,.keepAfterOne g _ (by omega)⟩

end

/- A move removing two tokens takes away one pair. If the largest
   heap is much bigger than the rest, its size either stays or drops
   by two. Near a tie we are in the first branch of Good. -/
theorem minusTwo (h c b : ℕ) (hb : b ≤ 2*c + 1)
    (h₁ : Good ((h+2)/2+c) (max (h+2) b)) :
    ¬ Good (h/2+c) (max h b) := by
  unfold Good at *
  omega

theorem no_target {g : Bool} {h : ℕ} {r w : List ℕ} (step : HeapMove g h w)
    (h₁ : P (h :: r)) (h₂ : P (w ++ r)) : False := by
  have b := (bounds r).1
  cases step with
  | keepAfterTwo g a ha =>
    simp only [P, List.cons_append, List.nil_append, List.sum_cons, pairs, peak, Criterion]
      at h₁ h₂
    have h₃ := minusTwo a _ _ b
    unfold Good at h₁ h₂ h₃
    omega
  | _ =>
    simp only [P, List.cons_append, List.nil_append, List.sum_cons, pairs, peak,
      Criterion, Good] at h₁ h₂
    omega

theorem separate {g : Bool} {u v : List ℕ} (step : Move g u v)
    (hu : P u) (hv : P v) : False := by
  obtain ⟨s,r,w,h,rfl,rfl,a⟩ := step
  exact no_target a ((permP List.perm_middle).mp hu) ((permP (switch s w r)).mp hv)

section

theorem inner {u : List ℕ} (hs : u.sum % 2 = 0) (ha : 0 < pairs u)
    (he : pairs u % 2 = 0) (hm : peak u ≤ pairs u + 2) : P u :=
  Or.inr ⟨ha,hs,Or.inl ⟨hm,he⟩⟩

variable {u r : List ℕ} {m : ℕ} {g : Bool}

/- Split a large heap nearly equally. For an even heap the two options
   remove one or two pairs. For an odd heap the options remove zero
   or one pair, according to the parity of the two remnants. -/
theorem odd_large (p : u.Perm (m :: r)) (hb : peak r ≤ m) (hm : 5 ≤ m)
    (hs : (m + r.sum) % 2 = 1) : Can g u := by
  have b := (bounds r).1
  let k := m / 2
  by_cases e : m % 2 = 0
  · by_cases a : (m/2 + pairs r) % 2 = 0
    · apply split3 p (k-1) (k-2) (by omega) (by omega) (by omega)
      apply inner <;> simp only [List.sum_cons, pairs, peak] <;> omega
    · apply split1 p k (k-1) (by omega) (by omega) (by omega)
      apply inner <;> simp only [List.sum_cons, pairs, peak] <;> omega
  · by_cases a : (k/2 + k/2 + pairs r) % 2 = 0
    · apply split1 p k k (by omega) (by omega) (by omega)
      apply inner <;> simp only [List.sum_cons, pairs, peak] <;> omega
    · apply split1 p (k-1) (k+1) (by omega) (by omega) (by omega)
      apply inner <;> simp only [List.sum_cons, pairs, peak] <;> omega

theorem odd_reply (p : u.Perm (m :: r)) (hb : peak r ≤ m) (hm : 2 ≤ m)
    (hs : (m + r.sum) % 2 = 1) : Can g u := by
  by_cases big : 5 ≤ m
  · exact odd_large p hb big hs
  by_cases small : m / 2 + pairs r = 1
  · apply two p hm
    apply Or.inl
    simp only [List.sum_cons, pairs]
    omega
  by_cases even : (m/2 + pairs r) % 2 = 0
  · have su := stats p
    simp only [List.sum_cons, pairs, peak] at su
    obtain ⟨h,hh,odd⟩ := odd_mem (u := u) (by omega)
    obtain ⟨s,ps⟩ := extract hh
    have st := stats ps
    simp only [List.sum_cons, pairs, peak] at st
    apply one ps (by omega)
    apply inner <;> simp only [List.sum_cons, pairs, peak] <;> omega
  by_cases a : m = 3
  · apply split1 p 1 1 (by omega) (by omega) (by omega)
    apply inner <;> simp only [List.sum_cons, pairs, peak] <;> omega
  · apply one p (by omega)
    apply inner <;> simp only [List.sum_cons, pairs, peak] <;> omega

end

section

variable {u r : List ℕ} {m : ℕ} {g : Bool}

/- At the transition m = A + 3, lowering the largest heap can
   switch branches. Lower any other heap with a pair, if there is
   one. Otherwise the exceptional heap is 5. -/
theorem edge (p : u.Perm (m :: r)) (hb : peak r ≤ m)
    (hs : (m + r.sum) % 2 = 0) (eq : m = m/2 + pairs r + 3) : Can g u := by
  by_cases z : pairs r = 0
  · have : m = 5 ∨ m = 6 := by omega
    rcases this with h|h
    · apply split3 p 1 1 (by omega) (by omega) (by omega)
      exact Or.inl (by simp only [List.sum_cons, pairs]; omega)
    · apply two p (by omega)
      have b := (bounds r).1
      simp only [P,Criterion,Good,List.sum_cons,pairs,peak]
      omega
  · have b := (bounds r).2.2.1
    obtain ⟨s,ps⟩ := extract (mem_peak r (by omega))
    have st := stats ps
    simp only [List.sum_cons, pairs, peak] at st
    have q := (p.trans (ps.cons m)).trans (List.Perm.swap (peak r) m s)
    apply two q (by omega)
    apply Or.inr
    refine ⟨?_,?_,Or.inr ?_⟩ <;> simp only [List.sum_cons, pairs, peak] <;> omega

theorem even_reply (p : u.Perm (m :: r)) (hb : peak r ≤ m) (hm : 0 < m)
    (hs : (m + r.sum) % 2 = 0) (hn : ¬ P (m :: r)) : Can g u := by
  have b := (bounds r).1
  have b' := (bounds r).2.2.1
  by_cases z : m/2 + pairs r ≤ 1
  · by_cases three : m = 3
    · apply split1 p 1 1 (by omega) (by omega) (by omega)
      apply Or.inl
      simp only [List.sum_cons,pairs]
      omega
    · apply one p hm
      apply Or.inl
      simp only [List.sum_cons,pairs]
      omega
  by_cases eq : m = m/2 + pairs r + 3
  · exact edge p hb hs eq
  apply two p (by omega)
  have mx : max m (peak r) = m := by omega
  simp only [P, Criterion, Good, List.sum_cons, pairs, peak, mx] at hn ⊢
  omega

end

theorem reply {g : Bool} {u : List ℕ} (hu : 0 < u.sum) (hn : ¬ P u) : Can g u := by
  have a := bounds u
  have z : 0 < peak u := by omega
  obtain ⟨r,p⟩ := extract (mem_peak _ z)
  have h := stats p
  simp only [List.sum_cons, pairs, peak] at h
  have hb : peak r ≤ peak u := by omega
  have hp : ¬ P (peak u :: r) := fun e => hn ((permP p).mpr e)
  by_cases s : u.sum % 2 = 0
  · exact even_reply p hb z (by omega) hp
  · have hm : 2 ≤ peak u := by
      unfold P Criterion at hn
      omega
    exact odd_reply p hb hm (by omega)

theorem outcomes (g : Bool) (u : List ℕ) :
    (Losing g u ↔ P u) ∧ (Winning g u ↔ ¬ P u) := by
  induction d : u.sum using Nat.strongRecOn generalizing u with
  | ind n ih =>
    have nxt {v : List ℕ} (e : Move g u v) := ih v.sum
      (by have := move_sum e; omega) v rfl
    have pos (p : P u) : 0 < u.sum := by
      have a := (bounds u).2.1
      unfold P Criterion at p
      omega
    constructor
    · constructor
      · intro l
        cases l with
        | ofAll _ hm hw =>
          obtain ⟨w,step⟩ := hm
          have h := move_sum step
          apply Classical.byContradiction
          intro hn
          obtain ⟨v,e,p⟩ := reply (g := g) (by omega) hn
          exact (nxt e).2.mp (hw v e) p
      · intro p
        refine .ofAll _ (has_move g (pos p)) ?_
        intro v e
        exact (nxt e).2.mpr (separate e p)
    · constructor
      · intro w p
        cases w with
        | terminal _ no =>
          obtain ⟨v,e⟩ := has_move g (pos p)
          exact no v e
        | ofMove _ v e l => exact separate e p ((nxt e).1.mp l)
      · intro hn
        by_cases h : 0 < u.sum
        · obtain ⟨v,e,p⟩ := reply (g := g) h hn
          exact .ofMove _ v e ((nxt e).1.mpr p)
        · apply Winning.terminal
          intro v e
          have := move_sum e
          omega

theorem removeZeros (u : List ℕ) :
    let v := u.filter (fun x => decide (0 < x))
    v.sum = u.sum ∧ pairs v = pairs u ∧ peak v = peak u := by
  induction u with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons h t ih =>
    dsimp only at ih
    cases h with
    | zero => simp [peak, pairs, ih.1, ih.2.1, ih.2.2]
    | succ k => simp [peak, pairs, ih.1, ih.2.1, ih.2.2]

theorem clean (u : List ℕ) : P (reduce u) ↔ P (reduceRaw u) := by
  unfold reduce
  rw [permP (List.mergeSort_perm _ _)]
  obtain ⟨a,b,c⟩ := removeZeros (reduceRaw u)
  unfold P
  rw [a,b,c]

theorem one_heap (m : ℕ) (r : List ℕ) (hm : 8 ≤ m) (hr : peak r ≤ 1) :
    P (m :: r) ↔ P ((m-4) :: r) := by
  have a := (bounds r).2.2.1 hr
  simp only [P,Criterion,Good,List.sum_cons,pairs,peak]
  omega

/- Removing two from each of the first two heaps decreases A by
   two. If a third heap becomes largest, both positions are already
   in the first branch, by the lower bound on its pair count. -/
theorem two_heaps (m b : ℕ) (r : List ℕ) (hm : 8 ≤ m) (hb : 2 ≤ b)
    (hmb : b ≤ m) (hr : peak r ≤ b) :
    P (m :: b :: r) ↔ P ((m-2) :: (b-2) :: r) := by
  have a := (bounds r).1
  have hi : max m (max b (peak r)) = m := by omega
  have lo : max (m-2) (max (b-2) (peak r)) = max (m-2) (peak r) := by omega
  have hgood : Good (m / 2 + (b / 2 + pairs r)) m ↔
      Good ((m-2) / 2 + ((b-2) / 2 + pairs r)) (max (m-2) (peak r)) := by
    by_cases c : peak r ≤ m-2
    · rw [Nat.max_eq_left c]
      unfold Good
      omega
    · rw [Nat.max_eq_right (by omega : m-2 ≤ peak r)]
      unfold Good
      omega
  simp only [P,List.sum_cons,pairs,peak]
  rw [hi,lo]
  unfold Criterion
  have ht : (m + (b + r.sum)) % 2 = (m-2 + (b-2 + r.sum)) % 2 := by omega
  have h₁ : 0 < m/2 + (b/2 + pairs r) := by omega
  have h₂ : 0 < (m-2)/2 + ((b-2)/2 + pairs r) := by omega
  rw [ht,hgood]
  simp only [h₁,h₂,Nat.ne_of_gt h₁,Nat.ne_of_gt h₂,false_and,false_or,true_and]

theorem periodic (g : Bool) (a : ℕ) (tail : List ℕ) (ha : 8 ≤ a)
    (hs : (a :: tail).Pairwise (fun x y => y ≤ x)) :
    Losing g (a :: tail) ↔ Losing g (reduce (a :: tail)) := by
  rw [(outcomes g _).1, (outcomes g _).1, clean]
  cases tail with
  | nil => exact one_heap a [] ha (by simp [peak])
  | cons b r =>
    obtain ⟨ht,hb⟩ := List.pairwise_cons.mp hs
    have hr : peak r ≤ b := peak_le (List.pairwise_cons.mp hb).1
    rw [reduceRaw]
    by_cases h : b < 2
    · rw [if_pos h]
      exact one_heap a (b :: r) ha (by rw [peak]; omega)
    · rw [if_neg h]
      exact two_heaps a b r ha (by omega) (ht _ List.mem_cons_self) hr

end Octal734

theorem OMA.solution : type_of% @OMA.S_misere_octal_0734_0735_algebraic_periodicity.main := by
  intro g a tail ha _ hs
  exact Octal734.periodic g a tail ha hs
