import OMAReductions.R_arxiv_2504_16205_R1_H2_R1_H1_R2
import Mathlib

-- Step arxiv-2504.16205.R1.H2.R1.H1.R2.H1
-- Credit: @magnusbjorklof

/-!
Cutting and reassembling cyclic rows. A segment certificate records a walk,
the number of vertices counted with multiplicity, and a set it visits.
Coverage and the final count together imply simplicity.
-/
namespace TwistedRows
open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {a b c d : V} {n m : ℕ} {P Q : Set V}

def Span (G : SimpleGraph V) (a b : V) (n : ℕ) (P : Set V) : Prop :=
  ∃ w : G.Walk a b, w.length + 1 = n ∧ ∀ v ∈ P, v ∈ w.support

theorem Span.point (a : V) : Span G a a 1 {a} :=
  ⟨Walk.nil, rfl, by simp⟩

theorem Span.rev (h : Span G a b n P) : Span G b a n P := by
  obtain ⟨w, hw, hs⟩ := h
  exact ⟨w.reverse, by simpa using hw, fun v hv => by simpa using hs v hv⟩

theorem Span.link (p : Span G a b n P) (e : G.Adj b c) (q : Span G c d m Q) :
    Span G a d (n + m) (P ∪ Q) := by
  obtain ⟨u, hu, hs⟩ := p
  obtain ⟨v, hv, ht⟩ := q
  refine ⟨u.append (Walk.cons e v), ?_, ?_⟩
  · rw [Walk.length_append, Walk.length_cons]
    omega
  intro z hz
  rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]
  exact Or.imp (hs z) (fun h => Or.inr (ht z h)) hz

theorem Span.restrict (h : Span G a b n P) (he : n = m) (sub : Q ⊆ P) :
    Span G a b m Q := by
  obtain ⟨w, hw, hs⟩ := h
  exact ⟨w, hw.trans he, fun v hv => hs v (sub hv)⟩

theorem Span.finish [Fintype V] (h : Span G a b n P) (hn : n = Fintype.card V)
    (all : ∀ v, v ∈ P) : ∃ w : G.Walk a b, w.IsPath ∧ ∀ v, v ∈ w.support := by
  classical
  obtain ⟨w, hw, hs⟩ := h
  have full : ∀ v, v ∈ w.support := fun v => hs v (all v)
  refine ⟨w, ?_, full⟩
  have eq : w.support.toFinset = Finset.univ := by ext; simp [full]
  rw [Walk.isPath_def]
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (w.support : Multiset V))).mp
  change w.support.toFinset.card = w.support.length
  rw [eq, Finset.card_univ,
    Walk.length_support, hw, hn]

variable {r k : ℕ} [NeZero r]

def row (L R : ZMod r → V) : Set V := Set.range L ∪ Set.range R

section Cycle
variable {A B : ZMod r → V} (ab : ∀ x, G.Adj (A x) (B (x+1)))
    (ba : ∀ x, G.Adj (B x) (A x))
include ab ba
omit [NeZero r]

/-- The first n pairs of the alternating cycle starting at A(x). -/
theorem pairs (x : ZMod r) (n : ℕ) (hn : 0 < n) :
    ∃ P : Set V, Span G (A x) (B (x+n)) (2*n) P ∧
      ∀ i : ℕ, i < n → A (x+i) ∈ P ∧ B (x+i+1) ∈ P := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      refine ⟨{A x} ∪ {B (x+1)}, ?_, ?_⟩
      · simpa using (Span.point _).link (ab x) (Span.point _)
      intro i hi
      have : i = 0 := by omega
      simp [this]
    obtain ⟨P, p, hp⟩ := ih (by omega)
    have t := (Span.point _).link (ab (x+n)) (Span.point _)
    have u := p.link (ba _) t
    rw [Nat.cast_succ, ← add_assoc]
    refine ⟨_, u.restrict (by omega) (Set.Subset.refl _), ?_⟩
    intro i hi
    by_cases hi' : i < n
    · exact ⟨Or.inl (hp i hi').1, Or.inl (hp i hi').2⟩
    have : i = n := by omega
    subst i
    exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩

/-- One additional A vertex. This includes the isolated endpoint at n = 0. -/
theorem oddArc (x : ZMod r) (n : ℕ) :
    ∃ P : Set V, Span G (A x) (A (x+n)) (2*n+1) P ∧
      (∀ i : ℕ, i ≤ n → A (x+i) ∈ P) ∧ (∀ i : ℕ, i < n → B (x+i+1) ∈ P) := by
  by_cases hn : n = 0
  · subst n
    exact ⟨{A x}, by simpa using (Span.point (G := G) (A x)), by simp, by simp⟩
  obtain ⟨P, p, hp⟩ := pairs ab ba x n (by omega)
  refine ⟨_, p.link (ba _) (Span.point _), ?_, fun i hi => Or.inl (hp i hi).2⟩
  intro i hi
  rcases hi.eq_or_lt with h | h
  · subst i; exact Or.inr rfl
  · exact Or.inl (hp i h).1

end Cycle

variable {L R : ZMod r → V}

/-- One cut of each type, at 0 and u. The arcs may be singletons. -/
theorem splitRow (h0 : ∀ x, G.Adj (L x) (R x)) (h1 : ∀ x, G.Adj (L x) (R (x+1)))
    (u : ZMod r) :
    ∃ (P Q : Set V) (n m : ℕ), Span G (L 0) (L u) n P ∧
      Span G (R 0) (R (u+1)) m Q ∧ n + m = 2*r ∧ row L R ⊆ P ∪ Q := by
  let d := u.val
  let f := r - 1 - d
  have du : (d : ZMod r) = u := ZMod.natCast_zmod_val u
  have hu : d < r := u.val_lt
  have ef : d + 1 + f = r := by unfold f; omega
  have eu : u+1+(f : ZMod r) = 0 := by
    rw [← du, ← Nat.cast_succ, ← Nat.cast_add, ef, ZMod.natCast_self]
  obtain ⟨P, p, pL, pR⟩ := oddArc h1 (fun x => (h0 x).symm) 0 d
  simp only [zero_add, du] at p
  let B : ZMod r → V := fun x => L (x-1)
  have ab (x) : G.Adj (R x) (B (x+1)) := by simpa [B] using (h0 x).symm
  have ba (x) : G.Adj (B x) (R x) := by simpa [B] using h1 (x-1)
  obtain ⟨Q, q, qR, qL⟩ := oddArc ab ba (u+1) f
  rw [eu] at q
  refine ⟨P, Q, _, _, p, q.rev, by omega, ?_⟩
  have shift (i : ℕ) (hi : d < i) : u+1+((i-(d+1) : ℕ) : ZMod r) = (i : ZMod r) := by
    rw [← du, ← Nat.cast_succ, ← Nat.cast_add, Nat.add_sub_of_le hi]
  rintro v (⟨z,rfl⟩|⟨z,rfl⟩)
  · have hz := z.val_lt
    by_cases h : z.val ≤ d
    · exact Or.inl (by simpa using pL _ h)
    · have hq := qL (z.val-(d+1)) (by omega)
      simp only [B, add_sub_cancel_right, shift z.val (by omega), ZMod.natCast_zmod_val] at hq
      exact Or.inr hq
  · have hz := z.val_lt
    by_cases h : z.val ≤ d
    · by_cases he : z.val = 0
      · have : z = 0 := (ZMod.val_eq_zero _).mp he
        subst z
        exact Or.inr (by simpa [eu] using qR f le_rfl)
      have hp := pR (z.val-1) (by omega)
      rw [zero_add, ← Nat.cast_succ, show (z.val-1).succ = z.val by omega, ZMod.natCast_zmod_val] at hp
      exact Or.inl hp
    · have hq := qR (z.val-(d+1)) (by omega)
      rw [shift _ (by omega), ZMod.natCast_zmod_val] at hq
      exact Or.inr hq

/-- Two directed complementary sweeps, with equal endpoints interpreted as
one full sweep in the separate single-cut lemma. -/
theorem twoCuts {A B : ZMod r → V} (ab : ∀ x, G.Adj (A x) (B (x+1)))
    (ba : ∀ x, G.Adj (B x) (A x)) (x y : ZMod r) (hne : x ≠ y) :
    ∃ (P Q : Set V) (n m : ℕ), Span G (A x) (B y) n P ∧
      Span G (A y) (B x) m Q ∧ n + m = 2*r ∧ row A B ⊆ P ∪ Q := by
  let d := (y-x).val
  have hd : d < r := (y-x).val_lt
  have dx : x + (d : ZMod r) = y := by simp [d]
  have dp : 0 < d := by
    by_contra! h
    have e : d = 0 := by omega
    exact hne (by simpa [e] using dx)
  have dy : y + ((r-d : ℕ) : ZMod r) = x := by
    rw [← dx, add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hd.le, ZMod.natCast_self, add_zero]
  obtain ⟨P, p, hp⟩ := pairs ab ba x d dp
  obtain ⟨Q, q, hq⟩ := pairs ab ba y (r-d) (by omega)
  rw [dx] at p
  rw [dy] at q
  refine ⟨P,Q,_,_,p,q,by omega,?_⟩
  have cover (z : ZMod r) : A z ∈ P ∪ Q ∧ B (z+1) ∈ P ∪ Q := by
    let i := (z-x).val
    have hi : i < r := (z-x).val_lt
    have e : x + (i : ZMod r) = z := by simp [i]
    by_cases h : i < d
    · have t := hp i h
      rw [e] at t
      exact ⟨Or.inl t.1, Or.inl t.2⟩
    have t := hq (i-d) (by omega)
    have eq : y + ((i-d : ℕ) : ZMod r) = z := by
      rw [← dx, add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega : d ≤ i), e]
    rw [eq] at t
    exact ⟨Or.inr t.1, Or.inr t.2⟩
  rintro v (⟨z,rfl⟩|⟨z,rfl⟩)
  · exact (cover z).1
  · simpa using (cover (z-1)).2

theorem oneCut {A B : ZMod r → V} (ab : ∀ x, G.Adj (A x) (B (x+1)))
    (ba : ∀ x, G.Adj (B x) (A x)) (x : ZMod r) :
    Span G (A x) (B x) (2*r) (row A B) := by
  obtain ⟨P,p,hp⟩ := pairs ab ba x r (NeZero.pos _)
  rw [ZMod.natCast_self, add_zero] at p
  have cover (z : ZMod r) : A z ∈ P ∧ B (z+1) ∈ P := by
    simpa using hp (z-x).val (z-x).val_lt
  apply p.restrict rfl
  rintro v (⟨z,rfl⟩|⟨z,rfl⟩)
  · exact (cover z).1
  · simpa using (cover (z-1)).2

omit [NeZero r] in
theorem shiftedRow (L R : ZMod r → V) :
    row (fun x => R (x+1)) L = row L R := by
  have eq : Set.range (fun x => R (x+1)) = Set.range R := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x+1,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x-1, by simp⟩
  rw [row, row, eq, Set.union_comm]

theorem cutOnce (h0 : ∀ x, G.Adj (L x) (R x)) (h1 : ∀ x, G.Adj (L x) (R (x+1)))
    (x : ZMod r) (e : ℕ) (he : e ≤ 1) :
    Span G (R (x+e)) (L x) (2*r) (row L R) := by
  interval_cases e
  · simpa using (oneCut h1 (fun t => (h0 t).symm) x).rev
  · have h := oneCut (A := fun t => R (t+1)) (B := L)
      (fun t => (h0 (t+1)).symm) h1 x
    rw [shiftedRow] at h
    simpa using h

/-- Two equal-type cuts allow the two ends of an external walk to
travel across one fresh row. Both right ports advance by e. -/
theorem extend (h0 : ∀ x, G.Adj (L x) (R x)) (h1 : ∀ x, G.Adj (L x) (R (x+1)))
    (x y : ZMod r) (hne : x ≠ y) (e : ℕ) (he : e ≤ 1)
    (p : Span G a b n P) (hx : G.Adj (L x) a) (hy : G.Adj (L y) b) :
    Span G (R (x+e)) (R (y+e)) (n+2*r) (P ∪ row L R) := by
  interval_cases e
  · rw [Nat.cast_zero, add_zero, add_zero]
    obtain ⟨U,W,i,j,u,w,h,cov⟩ := twoCuts h1 (fun t => (h0 t).symm) x y hne
    apply ((w.rev.link hy p.rev).link hx.symm u).restrict (by omega)
    rintro z (h|h)
    · exact Or.inl (Or.inr h)
    rcases cov h with h|h
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  · rw [Nat.cast_one]
    obtain ⟨U,W,i,j,u,w,h,cov⟩ := twoCuts (A := fun t => R (t+1)) (B := L)
      (fun t => (h0 (t+1)).symm) h1 x y hne
    rw [shiftedRow] at cov
    apply ((u.link hy p.rev).link hx.symm w.rev).restrict (by omega)
    rintro z (h|h)
    · exact Or.inl (Or.inr h)
    rcases cov h with h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

section Bands
variable {l t : ℕ → ZMod r → V}

def band (l t : ℕ → ZMod r → V) (i j : ℕ) : Set V :=
  {v | ∃ b, i ≤ b ∧ b < j ∧ v ∈ row (l b) (t b)}

variable (h0 : ∀ i < k, ∀ x, G.Adj (l i x) (t i x))
  (h1 : ∀ i < k, ∀ x, G.Adj (l i x) (t i (x+1)))
  (hv : ∀ i < k, ∀ x, G.Adj (l i x) (t (i+1) x))
include h0 h1 hv

/-- Traverse rows i through i+h. Exactly q of the cuts have type one. -/
theorem forward (i h : ℕ) (bound : i+h < k) (x : ZMod r) (q : ℕ) (hq : q ≤ h+1) :
    Span G (t i x) (l (i+h) (x-q)) ((h+1)*(2*r)) (band l t i (i+h+1)) := by
  induction h generalizing q with
  | zero =>
    have u := cutOnce (h0 i bound) (h1 i bound) (x-q) q hq
    rw [sub_add_cancel] at u
    apply u.restrict (by simp)
    rintro z ⟨j,hj,hj',hz⟩
    rwa [show j = i by omega] at hz
  | succ h ih =>
    let e := q - (h+1)
    have he : e ≤ 1 := by unfold e; omega
    let a := q-e
    have ha : a ≤ h+1 := by unfold a e; omega
    have eq : a+e = q := by unfold a e; omega
    have f := ih (by omega) a ha
    have u := cutOnce (h0 (i+h+1) bound) (h1 _ bound) (x-q) e he
    have shift : x - (q : ZMod r) + e = x - a := by
      rw [← eq, Nat.cast_add]
      abel
    rw [shift] at u
    apply (f.link (hv (i+h) (by omega) _) u).restrict (by ring)
    rintro z ⟨j,hj,hj',hz⟩
    by_cases hlt : j < i+h+1
    · exact Or.inl ⟨j,hj,hlt,hz⟩
    exact Or.inr (by rwa [show j = i+h+1 by omega] at hz)

/-- Grow an end-to-end path backwards through h rows. -/
theorem backward (x y : ZMod r) (hne : x ≠ y)
    (p : Span G (t k x) (t k y) n P) (h : ℕ) (bound : h ≤ k) (q : ℕ) (hq : q ≤ h) :
    Span G (t (k-h) (x+q)) (t (k-h) (y+q)) (n+h*(2*r)) (P ∪ band l t (k-h) k) := by
  induction h generalizing q with
  | zero =>
    have : q = 0 := by omega
    subst q
    simp only [Nat.sub_zero, Nat.cast_zero, add_zero, zero_mul]
    apply p.restrict rfl
    rintro z (h|⟨j,hj,hj',_⟩)
    · exact h
    · omega
  | succ h ih =>
    let i := k-(h+1)
    have hi : i < k := by unfold i; omega
    have hi' : k-h = i+1 := by unfold i; omega
    let e := q-h
    let a := q-e
    have he : e ≤ 1 := by unfold e; omega
    have ha : a ≤ h := by unfold a e; omega
    have eq : a+e = q := by unfold a e; omega
    have u := ih (by omega) a ha
    rw [hi'] at u
    have v := extend (h0 i hi) (h1 i hi) (x+a) (y+a)
      (fun heq => hne (add_right_cancel heq)) e he u (hv i hi _) (hv i hi _)
    rw [add_assoc x, add_assoc y, ← Nat.cast_add, eq] at v
    apply v.restrict (by ring)
    rintro z (h|⟨j,hj,hj',hz⟩)
    · exact Or.inl (Or.inl h)
    change i ≤ j at hj
    rcases hj.eq_or_lt with h|h
    · exact Or.inr (by rwa [← h] at hz)
    · exact Or.inl (Or.inr ⟨j,h,hj',hz⟩)

end Bands
/-- Every twist can be compensated by selecting a subset of the k-1 forward rows. -/
theorem sameRow (hk : r ≤ k) (s y : ZMod r) :
    ∃ q : ℕ, q ≤ k-1 ∧ y - 1 - q + s = 0 := by
  let v := y + s - 1
  refine ⟨v.val, by have := v.val_lt; omega, ?_⟩
  rw [ZMod.natCast_zmod_val]
  unfold v
  abel

theorem nextRow (hk : r ≤ k) (s y : ZMod r) :
    ∃ (e q : ℕ), e ≤ 1 ∧ q ≤ k-1 ∧ y - q + s = (e : ZMod r) := by
  let v := y + s
  refine ⟨0,v.val, by decide, by have := v.val_lt; omega, ?_⟩
  rw [ZMod.natCast_zmod_val, Nat.cast_zero]
  unfold v
  abel

omit [NeZero r] in
/-- Two distinct right ports suffice. If the standard choice would merge
the two ports at zero, use the other end of the right path as the target. -/
theorem ports (hr : 3 ≤ r) (A Q y : ZMod r) (hy : A + A + Q + 1 = y) :
    ∃ u : ZMod r, u + 1 ≠ 0 ∧
      ((u - Q = A ∧ y = A + (u+1)) ∨
       (u - Q = A + (u+1) ∧ y = A)) := by
  by_cases h : A + Q + 1 = 0
  · have ne : (1 : ZMod r) + 1 ≠ 0 := by
      intro he
      have hh := congrArg ZMod.val he
      rw [← Nat.cast_one (R := ZMod r), ← Nat.cast_add, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hh
      omega
    refine ⟨1,ne,Or.inr ⟨?_,?_⟩⟩
    · linear_combination -h
    · linear_combination h - hy
  · refine ⟨A+Q,h,Or.inl ⟨by abel,?_⟩⟩
    rw [← hy]
    abel

/-- This form allows more positions than rows for targets far enough from
the end of the array. -/
theorem twoStrands (hr : 3 ≤ r) (j : ℕ) (hj : 2 ≤ j) (_hlt : j < k)
    (len : r ≤ 2*(k-j)+j) (s y : ZMod r) :
    ∃ (t q : ℕ) (u : ZMod r), t ≤ k-j ∧ q < j ∧ u+1 ≠ 0 ∧
      let A := (t : ZMod r) - s
      (u - q = A ∧ y = A + (u+1)) ∨ (u - q = A + (u+1) ∧ y = A) := by
  let z := y + s + s - 1
  let t := min (z.val / 2) (k-j)
  let q := z.val - 2*t
  have ht : t ≤ k-j := min_le_right _ _
  have bound := z.val_lt
  have hq : q < j := by unfold q t; omega
  have eq : t+t+q = z.val := by unfold q t; omega
  have he : (t : ZMod r) + t + q = z := by
    rw [← Nat.cast_add, ← Nat.cast_add, eq, ZMod.natCast_zmod_val]
  have h : ((t : ZMod r)-s) + (t-s) + q + 1 = y := by
    unfold z at he
    linear_combination he
  obtain ⟨u,hu,hu'⟩ := ports hr _ _ _ h
  exact ⟨t,q,u,ht,hq,hu,hu'⟩


section Arrays
variable {l t : ℕ → ZMod r → V} {s : ZMod r}
  (h0 : ∀ i < k, ∀ x, G.Adj (l i x) (t i x))
  (h1 : ∀ i < k, ∀ x, G.Adj (l i x) (t i (x+1)))
  (hv : ∀ i < k, ∀ x, G.Adj (l i x) (t (i+1) x))
  (wrap : ∀ x, t k x = t 0 (x+s))
include h0 h1 hv wrap

theorem home (hr : 3 ≤ r) (hk : r ≤ k) (y : ZMod r) :
    Span G (l 0 0) (t 0 y) (k*(2*r)) (band l t 0 k) := by
  obtain ⟨q,hq,eq⟩ := sameRow hk s y
  have pos : 0 < k := by omega
  obtain ⟨P,Q,n,m,p,w,hc,cov⟩ := splitRow (h0 0 pos) (h1 0 pos) (y-1)
  rw [sub_add_cancel] at w
  have f := forward h0 h1 hv 1 (k-2) (by omega) (y-1) q (by omega)
  rw [show 1+(k-2) = k-1 by omega, show k-1+1 = k by omega,
    show k-2+1 = k-1 by omega] at f
  have e := hv (k-1) (by omega) (y-1-q)
  rw [show k-1+1=k by omega, wrap, eq] at e
  apply ((p.link (hv 0 pos _) f).link e w).restrict
  · rw [show k*(2*r) = (k-1)*(2*r) + 2*r by
          conv => lhs; rw [show k = k-1+1 by omega]
          ring]
    omega
  rintro z ⟨i,_,hi,hz⟩
  by_cases h : i = 0
  · subst i
    exact (cov hz).imp_left Or.inl
  exact Or.inl (Or.inr ⟨i,by omega,hi,hz⟩)

theorem neighbor (hr : 3 ≤ r) (hk : r ≤ k) (y : ZMod r) :
    Span G (l 0 0) (t 1 y) (k*(2*r)) (band l t 0 k) := by
  obtain ⟨e,q,he,hq,eq⟩ := nextRow hk s y
  have pos : 0 < k := by omega
  have p := (cutOnce (h0 0 pos) (h1 0 pos) 0 e he).rev
  rw [zero_add] at p
  have f := forward h0 h1 hv 1 (k-2) (by omega) y q (by omega)
  rw [show 1+(k-2) = k-1 by omega, show k-1+1 = k by omega,
    show k-2+1 = k-1 by omega] at f
  have b := hv (k-1) (by omega) (y-q)
  rw [show k-1+1=k by omega, wrap, eq] at b
  apply (p.link b.symm f.rev).restrict
  · rw [← one_add_mul, show 1+(k-1) = k by omega]
  rintro z ⟨i,_,hi,hz⟩
  by_cases h : i = 0
  · subst i
    exact Or.inl hz
  exact Or.inr ⟨i,by omega,hi,hz⟩

theorem interior (hr : 3 ≤ r) (j : ℕ) (hj : 2 ≤ j) (hlt : j < k)
    (len : r ≤ 2*(k-j)+j) (y : ZMod r) :
    Span G (l 0 0) (t j y) (k*(2*r)) (band l t 0 k) := by
  obtain ⟨b,q,u,hb,hq,hu,eq⟩ := twoStrands hr j hj hlt len s y
  have pos : 0 < k := by omega
  obtain ⟨P,Q,n,m,p,w,hc,cov⟩ := splitRow (h0 0 pos) (h1 0 pos) u
  have wp : Span G (t k (-s)) (t k (u+1-s)) m Q := by
    rw [wrap,wrap,neg_add_cancel,sub_add_cancel]
    exact w
  have ne : -s ≠ u+1-s := by
    intro he
    apply hu
    calc
      u+1 = (u+1-s)+s := by abel
      _ = 0 := by rw [← he, neg_add_cancel]
  have v := backward h0 h1 hv _ _ ne wp (k-j) (by omega) b hb
  rw [show k-(k-j)=j by omega,
    show -s+(b : ZMod r) = (b : ZMod r)-s by abel,
    show u+1-s+(b : ZMod r) = (b : ZMod r)-s+(u+1) by abel] at v
  have tail : Span G (t j (u-q)) (t j y) (m+(k-j)*(2*r)) (Q ∪ band l t j k) := by
    rcases eq with ⟨ha,hb'⟩|⟨ha,hb'⟩
    · rw [ha,hb']
      exact v
    · rw [ha,hb']
      exact v.rev
  have f := forward h0 h1 hv 1 (j-2) (by omega) u q (by omega)
  rw [show 1+(j-2) = j-1 by omega, show j-1+1 = j by omega,
    show j-2+1 = j-1 by omega] at f
  have e := hv (j-1) (by omega) (u-q)
  rw [show j-1+1=j by omega] at e
  apply ((p.link (hv 0 pos _) f).link e tail).restrict
  · have ar : k*(2*r) = (j-1)*(2*r) + (k-j)*(2*r) + 2*r := by
      rw [← add_mul, ← add_one_mul, show j-1+(k-j)+1 = k by omega]
    omega
  rintro z ⟨i,_,hi,hz⟩
  by_cases h : i = 0
  · subst i
    exact (cov hz).imp Or.inl Or.inl
  by_cases h' : i < j
  · exact Or.inl (Or.inr ⟨i,by omega,h',hz⟩)
  exact Or.inr (Or.inr ⟨i,by omega,hi,hz⟩)

theorem spanning [Fintype V] (hr : 3 ≤ r) (hk : r ≤ k)
    (size : Fintype.card V = k*(2*r))
    (cover : ∀ v, ∃ i < k, ∃ x, l i x = v ∨ t i x = v)
    (j : ℕ) (hj : j < k) (y : ZMod r) :
    ∃ w : G.Walk (l 0 0) (t j y), w.IsPath ∧ ∀ v, v ∈ w.support := by
  have path : Span G (l 0 0) (t j y) (k*(2*r)) (band l t 0 k) := by
    by_cases h : j = 0
    · subst j
      exact home h0 h1 hv wrap hr hk y
    by_cases h' : j = 1
    · subst j
      exact neighbor h0 h1 hv wrap hr hk y
    exact interior h0 h1 hv wrap hr j (by omega) hj (by omega) y
  apply path.finish size.symm
  intro v
  obtain ⟨i,hi,x,hx⟩ := cover v
  exact ⟨i,Nat.zero_le _,hi,hx.imp (fun h => ⟨x,h⟩) (fun h => ⟨x,h⟩)⟩

end Arrays
end TwistedRows

theorem TwistedRows.arrayLemma : OMA.R_arxiv_2504_16205_R1_H2_R1_H1_R2.H1 := by
  intro V inst G r k nr hr hk size l t s h0 h1 hv wrap cover j hj y
  exact TwistedRows.spanning h0 h1 hv wrap hr hk size cover j hj y

namespace TwistedRows

lemma gcd_mem {m : ℕ} (D : AddSubgroup (ZMod m)) (p q : ℕ)
    (hp : (p : ZMod m) ∈ D) (hq : (q : ZMod m) ∈ D) : (p.gcd q : ZMod m) ∈ D := by
  have e := congrArg (fun z : ℤ => (z : ZMod m)) (Nat.gcd_eq_gcd_ab p q)
  push_cast at e
  rw [e]
  simpa only [zsmul_eq_mul, mul_comm] using
    D.add_mem (D.zsmul_mem hp (Nat.gcdA p q)) (D.zsmul_mem hq (Nat.gcdB p q))

set_option maxHeartbeats 800000 in
/-- The arithmetic criterion for a translated triple of offsets. No
individual difference is required to generate the full cyclic group. -/
theorem cyclic {m : ℕ} [NeZero m] (a b : ℕ) (c : ZMod m)
    (gen : (m.gcd a).gcd b = 1) (lo : 3 ≤ m / m.gcd a) (hi : m / m.gcd a ≤ m.gcd a)
    (x y : ZMod m) :
    ∃ w : (SimpleGraph.fromRel fun p q : ZMod m × Fin 2 =>
        p.2 = 0 ∧ q.2 = 1 ∧ q.1 - p.1 ∈ ({c,c+a,c+b} : Finset (ZMod m))).Walk (x,0) (y,1),
        w.IsPath ∧ ∀ v, v ∈ w.support := by
  let D := AddSubgroup.closure ({(a : ZMod m),(b : ZMod m)} : Set (ZMod m))
  have ha : (a : ZMod m) ∈ D := AddSubgroup.subset_closure (by simp)
  have hb : (b : ZMod m) ∈ D := AddSubgroup.subset_closure (by simp)
  have hm : (m : ZMod m) ∈ D := by rw [ZMod.natCast_self]; exact D.zero_mem
  have one := gcd_mem D (m.gcd a) b (gcd_mem D m a hm ha) hb
  rw [gen, Nat.cast_one] at one
  have full : D = ⊤ := by
    apply top_unique
    intro z _
    simpa using D.nsmul_mem one z.val
  have ord := ZMod.addOrderOf_coe a (NeZero.ne m)
  have idx : (AddSubgroup.zmultiples (a : ZMod m)).index = m.gcd a := by
    have e := (AddSubgroup.zmultiples (a : ZMod m)).index_mul_card
    rw [Nat.card_zmultiples,ord,Nat.card_eq_fintype_card,ZMod.card] at e
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < m / m.gcd a)
    rw [e,Nat.mul_div_cancel' (Nat.gcd_dvd_left m a)]
  refine OMA.R_arxiv_2504_16205_R1_H2_R1_H1_R2.short TwistedRows.arrayLemma (m := m)
    {c, c+(a : ZMod m), c+(b : ZMod m)} (a : ZMod m) (b : ZMod m) c rfl full ?_ ?_ x y
  · rwa [ord]
  · rwa [ord,idx]

end TwistedRows

theorem OMA.solution : OMA.R_arxiv_2504_16205_R1_H2_R1_H1_R2.H1 := TwistedRows.arrayLemma
