import OMAStatements.S_mo_486415
import Mathlib

-- Problem: mo-486415
-- Upstream: https://mathoverflow.net/questions/486415
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_486415
open OMA.S_mo_486415
abbrev L := List Bool

lemma lp {s t : L} : IsPrefix s t → s <+: t := fun ⟨a,h⟩ => ⟨a,h.symm⟩
lemma op {s t : L} : s <+: t → IsPrefix s t := fun ⟨a,h⟩ => ⟨a,h.symm⟩

lemma down {T : BinTree} {s t : L} (h : s <+: t) (ht : T.mem t) : T.mem s := by
  obtain ⟨u, rfl⟩ := h
  induction u using List.reverseRecOn with
  | nil => simpa using ht
  | append_singleton u b ih =>
    rw [← List.append_assoc] at ht
    exact ih (T.prefix_closed _ _ ht)

lemma da (s t : L) : dupPad (s ++ t) = dupPad s ++ dupPad t := by
  induction s <;> simp_all [dupPad]

lemma dm : IsMonotoneTreeMap dupPad := by
  rintro s _ ⟨u, rfl⟩
  exact ⟨_, da s u⟩

lemma di : PreservesIncomp dupPad := by
  intro s
  simp [Incomparable, IsPrefix, da, dupPad]

lemma splitAt (R : BinTree) (w a b : L) (ha : R.mem (w ++ a)) (hb : R.mem (w ++ b))
    (h : Incomparable (w ++ a) (w ++ b)) :
    ∃ t, w <+: t ∧ R.mem (t ++ [false]) ∧ R.mem (t ++ [true]) := by
  induction a generalizing w b with
  | nil => exact False.elim (h.1 ⟨b, by simp⟩)
  | cons x a ih =>
    cases b with
    | nil => exact False.elim (h.2 ⟨x :: a, by simp⟩)
    | cons y b =>
      by_cases e : x = y
      · subst y
        obtain ⟨t, ht, hm⟩ := ih (w ++ [x]) b (by simpa using ha)
          (by simpa using hb) (by simpa using h)
        exact ⟨t, (List.prefix_append w [x]).trans ht, hm⟩
      have ax : R.mem (w ++ [x]) := down ⟨a, by simp⟩ ha
      have ay : R.mem (w ++ [y]) := down ⟨b, by simp⟩ hb
      refine ⟨w, ⟨[], by simp⟩, ?_⟩
      cases x <;> cases y <;> simp_all

lemma images (f : L → L) (m : IsMonotoneTreeMap f) (i : PreservesIncomp f)
    (T : BinTree) (p : IsPerfect T) : IsPerfect (imageTree f T) := by
  rintro u ⟨s, hs, hu⟩
  obtain ⟨t, h, h₀, h₁⟩ := p s hs
  have step (b : Bool) : u <+: f (t ++ [b]) :=
    (lp hu).trans (lp (m _ _ (op ((lp h).trans (List.prefix_append t [b])))))
  have mem (b : Bool) : (imageTree f T).mem (f (t ++ [b])) :=
    ⟨t ++ [b], by cases b <;> assumption, ⟨[], by simp⟩⟩
  obtain ⟨a, ea⟩ := step false
  obtain ⟨b, eb⟩ := step true
  obtain ⟨v,hv,hv₁⟩ := splitAt (imageTree f T) u a b (by rw [ea]; exact mem false) (by rw [eb]; exact mem true) (by rw [ea, eb]; exact i t)
  exact ⟨v, op hv, hv₁⟩

lemma decode {t a b : L} (h : (t ++ [false]) <+: dupPad a)
    (g : (t ++ [true]) <+: dupPad b) : ∃ s, t = dupPad s := by
  induction a generalizing t b with
  | nil => have := h.length_le; simp [dupPad] at this
  | cons x a ih =>
    cases t with
    | nil => exact ⟨[], rfl⟩
    | cons y t =>
      cases b with
      | nil => have := g.length_le; simp [dupPad] at this
      | cons z b =>
        cases t with
        | nil => simp [dupPad] at h g; grind
        | cons v t =>
          simp [dupPad] at h g
          obtain ⟨s, hs⟩ := ih h.2.2 g.2.2
          exact ⟨y :: s, by simp [dupPad, hs, h.1, h.2.1]⟩

lemma reflectBit {s t : L} {b : Bool} (h : (dupPad s ++ [b]) <+: dupPad t) :
    (s ++ [b]) <+: t := by
  induction s generalizing t with
  | nil => cases t <;> simp [dupPad] at *; tauto
  | cons x s ih =>
    cases t with
    | nil => simp [dupPad] at h
    | cons y t =>
      simp [dupPad] at h
      simp [h.1, ih h.2]

lemma reflectDup {s t : L} (h : dupPad s <+: dupPad t) : s <+: t := by
  induction s generalizing t with
  | nil => simp
  | cons x s ih =>
    cases t with
    | nil => simp [dupPad] at h
    | cons y t =>
      simp [dupPad] at h
      simp [h.1, ih h.2]

def inverseTree (R : BinTree) : BinTree where
  mem s := R.mem (dupPad s)
  root_mem := R.root_mem
  prefix_closed s b h := down (lp (dm s (s ++ [b]) ⟨[b], rfl⟩)) h

lemma sacks : DupPadDensePullback IsPerfect := by
  intro T p D d
  obtain ⟨R,r,sub,dr⟩ := d _ (images _ dm di T p)
  have extend (u : L) (hu : R.mem u) :
      ∃ s, u <+: dupPad s ∧ R.mem (dupPad s ++ [false]) ∧ R.mem (dupPad s ++ [true]) := by
    obtain ⟨t, ht, a, b⟩ := r u hu
    obtain ⟨_, _, ha⟩ := sub _ a
    obtain ⟨_, _, hb⟩ := sub _ b
    obtain ⟨s, rfl⟩ := decode (lp ha) (lp hb)
    exact ⟨s, lp ht, a, b⟩
  have child (s : L) (b : Bool) (h : R.mem (dupPad s ++ [b])) :
      R.mem (dupPad (s ++ [b])) := by
    obtain ⟨t, ht, a, _⟩ := extend _ h
    exact down (lp (dm _ _ (op (reflectBit ht)))) (R.prefix_closed _ _ a)
  refine ⟨inverseTree R, R, ?_, ?_, r, dr, ?_⟩
  · intro u hu
    obtain ⟨s, hs, a, b⟩ := extend (dupPad u) hu
    exact ⟨s, op (reflectDup hs), child _ _ a, child _ _ b⟩
  · intro u hu
    obtain ⟨s, hs, h⟩ := sub (dupPad u) hu
    exact down (reflectDup (lp h)) hs
  · rintro u ⟨s, hs, h⟩
    exact down (lp h) hs

lemma pairs (s : L) (k : Nat) :
    (dupPad s).getD (2*k) false = (dupPad s).getD (2*k+1) false := by
  induction s generalizing k with
  | nil => simp [dupPad]
  | cons x s ih =>
    cases k with
    | zero => rfl
    | succ k => rw [Nat.mul_succ]; exact ih k

lemma obstruction (P : BinTree → Prop) (ne : ∃ T, P T)
    (perf : ∀ T, P T → IsPerfect T) (pb : DupPadDensePullback P)
    (D : BinTree → Prop) (d : IsTreeDense P D) :
    ¬ (∀ R, P R → D R → ForcesPairMismatch R) := by
  intro bad
  obtain ⟨T, ht⟩ := ne
  obtain ⟨Q,R,q,_,r,dr,sub⟩ := pb T ht D d
  obtain ⟨k,h⟩ := bad R r dr
  have big (n : Nat) : ∃ s, Q.mem s ∧ n ≤ (dupPad s).length := by
    induction n with
    | zero => exact ⟨[], Q.root_mem, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨s,hs,l⟩ := ih
      obtain ⟨t,ht,a,_⟩ := perf Q q s hs
      have := (lp (dm _ _ ht)).length_le
      exact ⟨_, a, by simp only [da, List.length_append, dupPad, List.length_cons, List.length_nil]; omega⟩
  obtain ⟨s,hs,l⟩ := big (2*k+2)
  exact h _ (sub _ ⟨s,hs,⟨[],(List.append_nil _).symm⟩⟩) l (pairs s k)

lemma failure {A : Type} (tree : A → BinTree) (a : A) (rel : A → A → Prop)
    (diff : A → Prop) (perf : ∀ p, IsPerfect (tree p))
    (mono : ∀ p q, rel q p → SubTree (tree q) (tree p))
    (dense : ∀ p, ∃ q, rel q p ∧ diff q)
    (bad : ∀ p, diff p → ForcesPairMismatch (tree p)) :
    ¬ DupPadDensePullback (fun T => ∃ p, T = tree p) := by
  intro pb
  refine obstruction _ ⟨tree a, a, rfl⟩ ?perf pb (fun T => ∃ p, T = tree p ∧ diff p) ?dense ?bad
  case bad =>
    rintro _ _ ⟨p,rfl,h⟩
    exact bad p h
  case dense =>
    rintro _ ⟨p,rfl⟩
    obtain ⟨q,h,d⟩ := dense p
    exact ⟨_,⟨q,rfl⟩,mono p q h,q,rfl,d⟩
  · rintro _ ⟨p,rfl⟩
    exact perf p

lemma leftGet (s t : L) (i : Nat) (hi : i < s.length) :
    (s ++ t).getD i false = s.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma silverPerf (p : SilverCond) : IsPerfect (silverTree p) := by
  intro s hs
  have step (t : L) (ht : (silverTree p).mem t) (b : Bool)
      (hb : ∀ c, p.val t.length = some c → b = c) : (silverTree p).mem (t ++ [b]) := by
    intro i c hi hc
    by_cases h : i < t.length
    · rw [leftGet _ _ _ h]
      exact ht i c h hc
    simp at hi
    have e : i = t.length := by omega
    subst i
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right] using hb c hc
  have extend (n : Nat) : ∃ t, IsPrefix s t ∧ (silverTree p).mem t ∧ t.length = s.length + n := by
    induction n with
    | zero => exact ⟨s,⟨[],by simp⟩,hs,rfl⟩
    | succ n ih =>
      obtain ⟨t,h,ht,l⟩ := ih
      let b := (p.val t.length).getD false
      exact ⟨t ++ [b],op ((lp h).trans (List.prefix_append _ _)),
        step t ht b (by intro c hc; simp [b,hc]),by simp [l,Nat.add_assoc]⟩
  obtain ⟨m,hm,v⟩ := p.coinf s.length
  obtain ⟨t,h,ht,l⟩ := extend (m-s.length)
  have e : t.length = m := by omega
  exact ⟨t,h,step t ht false (by simp [e,v]),step t ht true (by simp [e,v])⟩

lemma silverDense : IsSilverDense SilverDiffPair := by
  intro p
  obtain ⟨m,_,hm⟩ := p.coinf 0
  let k := m / 2
  have free : p.val (2*k) = none ∨ p.val (2*k+1) = none := by
    have : m = 2*k ∨ m = 2*k+1 := by unfold k; omega
    grind
  have choice : ∃ a b : Bool, a ≠ b ∧ (∀ c, p.val (2*k) = some c → a = c) ∧
      (∀ c, p.val (2*k+1) = some c → b = c) := by
    rcases free with h|h
    · let b := (p.val (2*k+1)).getD false
      exact ⟨!b,b,by simp,by simp [h],by intro c hc; simp [b,hc]⟩
    · let a := (p.val (2*k)).getD false
      exact ⟨a,!a,by simp,by intro c hc; simp [a,hc],by simp [h]⟩
  obtain ⟨a,b,ne,ha,hb⟩ := choice
  let q : SilverCond := {
    val := fun i => if i = 2*k then some a else if i = 2*k+1 then some b else p.val i
    coinf := by
      intro n
      obtain ⟨i,hi,v⟩ := p.coinf (n+2*k+2)
      exact ⟨i,by omega,by rw [if_neg (by omega),if_neg (by omega),v]⟩ }
  refine ⟨q,?_,k,a,b,ne,by simp [q],by simp [q]⟩
  intro i c hc
  simp only [q]
  split <;> grind

lemma silverBad (p : SilverCond) (h : SilverDiffPair p) : ForcesPairMismatch (silverTree p) := by
  obtain ⟨k,a,b,n,ha,hb⟩ := h
  refine ⟨k,?_⟩
  intro u hu l
  rw [hu _ _ (by omega : 2*k < u.length) ha,hu _ _ l hb]
  exact n

lemma silverInv (m : Nat → Bool) (p : SilverCond) : silverFlip m (silverFlip m p) = p := by
  cases p with
  | mk v h =>
    unfold silverFlip
    congr 1
    funext i
    dsimp only
    cases v i with
    | none => rfl
    | some b => cases b <;> cases m i <;> rfl

lemma silverOrd (m : Nat → Bool) (p q : SilverCond) (h : SilverLe p q) :
    SilverLe (silverFlip m p) (silverFlip m q) := by
  intro i b hb
  simp only [silverFlip] at *
  cases e : q.val i with
  | none => simp [e] at hb
  | some c => rw [h i c e, ← e]; exact hb

lemma cohenPerf (p : L) : IsPerfect (cohenTree p) := by
  intro s h
  obtain ⟨t,a,b⟩ : ∃ t, IsPrefix s t ∧ IsPrefix p t := by
    rcases h with h|h
    · exact ⟨p,h,⟨[],by simp⟩⟩
    · exact ⟨s,⟨[],by simp⟩,h⟩
  exact ⟨t,a,Or.inr (op ((lp b).trans (List.prefix_append _ _))),
    Or.inr (op ((lp b).trans (List.prefix_append _ _)))⟩

lemma cohenDense : IsCohenDense CohenDiffPair := by
  intro p
  let t := p ++ p
  have l : t.length = 2*p.length := by simp [t,two_mul]
  refine ⟨t ++ [false,true],⟨p ++ [false,true],by simp [t]⟩,p.length,by simp [l],?_⟩
  rw [← l, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
  simp

lemma cohenBad (p : L) (h : CohenDiffPair p) : ForcesPairMismatch (cohenTree p) := by
  obtain ⟨k,l,n⟩ := h
  refine ⟨k,?_⟩
  intro u hu lu
  rcases hu with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [leftGet _ _ _ (by omega),leftGet _ _ _ lu] at n
    exact n
  · rw [leftGet _ _ _ (by omega),leftGet _ _ _ l]
    exact n

lemma cohenInv (m : Nat → Bool) (p : L) : cohenFlip m (cohenFlip m p) = p := by
  suffices ∀ i, cohenFlipAux m i (cohenFlipAux m i p) = p from this 0
  induction p with
  | nil => intro i; rfl
  | cons b p ih =>
    intro i
    simp only [cohenFlipAux,ih]
    cases b <;> cases m i <;> rfl

lemma cohenOrd (m : Nat → Bool) (p q : L) (h : CohenLe p q) :
    CohenLe (cohenFlip m p) (cohenFlip m q) := by
  obtain ⟨u,rfl⟩ := h
  suffices ∀ i, IsPrefix (cohenFlipAux m i q) (cohenFlipAux m i (q ++ u)) from this 0
  induction q with
  | nil => intro i; exact ⟨_,rfl⟩
  | cons b q ih =>
    intro i
    obtain ⟨v,hv⟩ := ih (i+1)
    exact ⟨v,by simp [cohenFlipAux,hv]⟩

end OMA.Aux_mo_486415

open OMA.S_mo_486415 OMA.Aux_mo_486415 in
theorem OMA.solution : type_of% @OMA.S_mo_486415.main := by
  refine ⟨obstruction,⟨?_,images,sacks⟩,⟨silverPerf,?_,silverDense,silverBad,?_⟩,
    cohenPerf,?_,cohenDense,cohenBad,?_⟩
  · intro s _
    exact ⟨s,⟨[],by simp⟩,trivial,trivial⟩
  · intro m p q
    refine ⟨silverInv m p,silverOrd m p q,fun h => ?_⟩
    simpa only [silverInv] using silverOrd m _ _ h
  · refine failure silverTree ⟨fun _ => none,fun n => ⟨n,le_rfl,rfl⟩⟩ SilverLe
      SilverDiffPair silverPerf ?_ silverDense silverBad
    intro p q h s hs i b l v
    exact hs i b l (h i b v)
  · intro m p q
    refine ⟨cohenInv m p,cohenOrd m p q,fun h => ?_⟩
    simpa only [cohenInv] using cohenOrd m _ _ h
  · refine failure cohenTree [] CohenLe CohenDiffPair cohenPerf ?_ cohenDense cohenBad
    intro p q h s hs
    rcases hs with a|a
    · exact down (lp a) (show (cohenTree p).mem q from Or.inr h)
    · exact Or.inr (op ((lp h).trans (lp a)))
