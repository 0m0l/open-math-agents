import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1
import Mathlib
-- Credit: @Qwert-ly

/-
A first rise to the maximum

A terminal pair forces an irregular return below the preferred label.
The obstruction to a jump between lower labels then forces an intermediate
label. The remaining alternatives are separated by whether any regular
lower label occurs.
-/

namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1_H2_R1

section

/- Periods, repeated suffixes and minimal witnesses -/

private abbrev Line := ℤ → ℤ
private def Pat (x : Line) (a b p : ℤ) : Prop :=
  ∀ i, a ≤ i → i+p < b → x i = x (i+p)
private def SqAt (x : Line) (t p : ℤ) : Prop := 0 < p ∧ Pat x (t-2*p) t p
private def CuAt (x : Line) (t p : ℤ) : Prop := 0 < p ∧ Pat x (t-3*p) t p
variable {x y z : Line} {p q a b c d t : ℤ}
lemma Pat.sub (h : Pat x a b p) (ac : a ≤ c) (db : d ≤ b) : Pat x c d p :=
  fun i hi hj => h i (by omega) (by omega)
private def LeastCu (x : Line) (t p : ℤ) : Prop :=
  CuAt x t p ∧ ∀ e, e < p → ¬ CuAt x t e
lemma CuAt.step (h : CuAt x t p) (e : x (t-p) = x t) : CuAt x (t+1) p := by
  refine ⟨h.1,?_⟩
  intro i lo hi
  by_cases lt : i+p< t
  · exact h.2 i (by omega) lt
  · rw [show i+p = t by omega,show i = t-p by omega]
    exact e
lemma CuAt.square (h : CuAt x t p) (lo : t-p ≤ a) (hi : a ≤ t) :
    SqAt x a p := ⟨h.1,h.2.sub (by omega) hi⟩
end

section
section Rules
variable {x y z : Line} {t i j a b c d e k l s h r p q B M Q : ℤ}
private def Tail (x y : Line) (i j h : ℤ) : Prop :=
  ∀ u, -h ≤ u → u < 0 → x (i+u) = y (j+u)
lemma Tail.flip (u : Tail x y i j h) : Tail y x j i h :=
  fun v lo hi => (u v lo hi).symm
lemma Tail.sub (u : Tail x y i j h) (le : l ≤ h) : Tail x y i j l :=
  fun v lo hi => u v (by omega) hi
lemma Tail.trans (u : Tail x y i j h) (v : Tail y z j k h) : Tail x z i k h :=
  fun n lo hi => (u n lo hi).trans (v n lo hi)
lemma Tail.refl (x : Line) (i h : ℤ) : Tail x x i i h := fun _ _ _ => rfl
lemma Pat.tail (u : Pat x a b p) (lo : a+h ≤ i) (hi : i+p ≤ b) :
    Tail x x i (i+p) h := by
  intro v l r'
  rw [show i+p+v = i+v+p by omega]
  exact u _ (by omega) (by omega)
lemma Tail.pat (u : Tail x y i j h) (pos : 0 < p)
    (w : Pat x (i-l) i p) (le : l ≤ h) : Pat y (j-l) j p := by
  intro v lo hi
  have left := u (v-j) (by omega) (by omega)
  have right := u (v-j+p) (by omega) (by omega)
  rw [show j+(v-j) = v by omega] at left
  rw [show j+(v-j+p) = v+p by omega, ← add_assoc] at right
  rw [← left,← right]
  exact w _ (by omega) (by omega)
lemma Tail.cube (u : Tail x y i j h) (w : CuAt x i p) (le : 3*p ≤ h) :
    CuAt y j p := ⟨w.1,u.pat w.1 w.2 le⟩
lemma SqAt.tail (w : SqAt x t p) : Tail x x (t-p) t p := by
  have u := w.2.tail (i:=t-p) (h:=p) (by omega) (by omega)
  rwa [show t-p+p = t by omega] at u
private def Power (x : Line) (t r p : ℤ) : Prop := 0 < p ∧ Pat x (t-r*p) t p

private structure LocalRule (x : Line) (t B M : ℤ) : Prop where
  bounds : 2 ≤ x t ∧ x t ≤ M
  high : 4 ≤ x t → ∃ p, Power x t (x t) p ∧ x t*p ≤ B
  lower : ∀ r p, 4 ≤ r → r*p ≤ B → Power x t r p → r ≤ x t
lemma LocalRule.copy (u : LocalRule x i B M) (v : LocalRule y j B M)
    (tail : Tail x y i j B) (high : 4 ≤ x i) : x i ≤ y j := by
  obtain ⟨p,w,le⟩ := u.high high
  exact v.lower _ _ high le ⟨w.1,tail.pat w.1 w.2 le⟩
lemma LocalRule.mismatch (u : LocalRule x i B M) (v : LocalRule y j B M)
    (tail : Tail x y i j B) (ne : x i ≠ y j) :
    (x i = 3 ∧ y j = 2) ∨ (x i = 2 ∧ y j = 3) := by
  have lo := u.bounds.1
  have hi := v.bounds.1
  have a := u.copy v tail
  have b' := v.copy u tail.flip
  omega
private def Window (x : Line) (i B M : ℤ) : Prop :=
  ∀ z : ℤ, 2 ≤ z → z ≤ M → ∃ j, i-B ≤ j ∧ j < i ∧ x j = z
lemma leastCube (w : CuAt x i p) : ∃ r, r ≤ p ∧ LeastCu x i r := by
  classical
  have e : ∃ n : ℕ, CuAt x i n := by
    have pos := w.1
    exact ⟨p.toNat,by rwa [Int.toNat_of_nonneg pos.le]⟩
  have sm (r : ℤ) (v : CuAt x i r) : (Nat.find e : ℤ) ≤ r := by
    have pos := v.1
    have := Nat.find_min' e (m:=r.toNat) (by rwa [Int.toNat_of_nonneg pos.le])
    omega
  exact ⟨_,sm p w,Nat.find_spec e,fun r lt v => (not_le_of_gt lt) (sm r v)⟩
end Rules
end

section
section Runs
variable {x y : Line} {Q B M a b i j t K p q r d h u : ℤ}
lemma CuAt.earlier (w : CuAt x i p) (v : CuAt x i q) (lt : q < p) :
    ∃ d, d < p ∧ CuAt x (i-p) d := by
  have qp := v.1
  by_cases sm : 3*q ≤ 2*p
  · exact ⟨q,lt,w.2.tail (i:=i-p) (h:=3*q) (by omega) (by omega) |>.flip.cube
      (by rw [show i-p+p = i by omega]; exact v) le_rfl⟩
  refine ⟨p-q,by omega,by omega,?_⟩
  intro j lo hi
  rw [w.2 j (by omega) (by omega),show j+p = j+(p-q)+q by omega]
  exact (v.2 _ (by omega) (by omega)).symm
end Runs
end

section
section ObservedWords
variable {w x y z : Line} {Q P B M i j t p r h a b l m n d : ℤ}

/- Completing a circle observed for two turns -/

private structure History (w : Line) (B M : ℤ) : Prop where
  bp : 0 < B
  pad : ∀ i, i < 0 → w i = 0
  law : ∀ i, B ≤ i → LocalRule w i B M
  support : ∀ i, B ≤ i → ∃ d, SqAt w i d
  force : ∀ i p, B ≤ i → 3*p ≤ i → CuAt w i p → 3 ≤ w i
  mark : ∀ i, B ≤ i → w i = 3 → ∃ p, 3*p ≤ i ∧ CuAt w i p
private def Block (w x : Line) (a b n : ℤ) : Prop :=
  ∀ i, 0 ≤ i → i < n → w (a+i) = x (b+i)
lemma Block.tail (bl : Block w x a b n) : Tail w x (a+n) (b+n) n := by
  intro i lo hi
  rw [add_assoc,add_assoc]
  exact bl _ (by omega) (by omega)
end ObservedWords
end

section
section Closure
variable {w x y : Line} {Q P B M R h t p : ℤ}
private def cutoff (B M : ℤ) : ℤ :=
  max (100*B) (((M-1).toNat ^ (300*B).toNat : ℕ) : ℤ)
end Closure
end

section
section LastGapBase
variable {x y : Line} {d Q B M p v a b t l k K r m u : ℤ}
private def NoTwo (x : Line) (a b : ℤ) : Prop := ∀ i, a ≤ i → i < b → x i ≠ 2
lemma NoTwo.sub (v : NoTwo x a b) (lo : a ≤ l) (hi : u ≤ b) : NoTwo x l u :=
  fun i left right => v i (lo.trans left) (lt_of_lt_of_le right hi)
lemma NoTwo.extend (v : NoTwo x (t-p) b) (pos : 0 < p)
    (pat : Pat x a t p) (endLe : t ≤ b) : NoTwo x a b := by
  suffices aux : ∀ n : ℕ, ∀ i, a ≤ i → i < b → t-p-i ≤ n → x i ≠ 2 from
    fun i lo hi => aux (t-p-i).toNat i lo hi (by omega)
  intro n
  induction n with
  | zero => intro i lo hi le; exact v i (by omega) hi
  | succ n ih =>
    intro i lo hi le
    by_cases late : t-p ≤ i
    · exact v i late hi
    rw [pat i lo (by omega)]
    exact ih _ (by omega) (by omega) (by omega)
end LastGapBase
end

section
section TerminalBase
variable {x y : Line} {Q B M d t s c m a b K l k i j p r u v : ℤ}
lemma Tail.back (tail : Tail x y i j d) (kn : 0 ≤ k) :
    Tail x y (i-k) (j-k) (d-k) := by
  intro z lo hi
  rw [show i-k+z = i+(z-k) by omega,show j-k+z = j+(z-k) by omega]
  exact tail _ (by omega) (by omega)
end TerminalBase
end

section
section ChronologicalLift

/- The recurrence after a finite initial segment -/

private structure Actual (w : Line) (B M : ℤ) : Prop extends History w B M where
  top : 3 ≤ M
  strong : ∀ i r p, B ≤ i → 3 ≤ r → r*p ≤ i → Power w i r p → r ≤ w i
  windows : ∀ i, 2*B ≤ i → Window w i B M
variable {w x : Line} {a t B M p q d i j c l k h : ℤ}
lemma Actual.least (A : Actual w B M) (late : B ≤ i) (hit : w i = 3) :
    ∃ r, 3*r ≤ i ∧ LeastCu w i r := by
  obtain ⟨p,fit,cu⟩ := A.mark i late hit
  obtain ⟨r,le,least⟩ := leastCube cu
  exact ⟨r,by omega,least⟩
end ChronologicalLift
end

section
section Markers
variable {w x y : Line} {Q B M t m u v c i p : ℤ}
private def Hard (x : Line) (t m : ℤ) : Prop :=
  ∀ j, Tail x x t j m → ∀ d, SqAt x j d → m ≤ d
lemma Tail.square (copy : Tail x x c (c+p) m) (pos : 0 < p) (len : p ≤ m) :
    SqAt x (c+p) p := by
  refine ⟨pos,?_⟩
  intro j lo hi
  have e := copy (j-c) (by omega) (by omega)
  rwa [show c+(j-c) = j by omega,show c+p+(j-c) = j+p by omega] at e
end Markers
end

section
section HistoryPowers
variable {w : Line} {t j d B M P r p : ℤ}
lemma History.square_fits (f : History w B M) (late : 2*B ≤ t)
    (sq : SqAt w t d) : 2*d ≤ t := by
  have pos := sq.1
  have bp := f.bp
  by_contra! bad
  by_cases far : t ≤ d
  · have eq := sq.2 (t-1-d) (by omega) (by omega)
    rw [show t-1-d+d = t-1 by omega,f.pad _ (by omega)] at eq
    have := (f.law (t-1) (by omega)).bounds
    omega
  have eq := sq.2 (-1) (by omega) (by omega)
  rw [f.pad (-1) (by omega)] at eq
  have := (f.law (-1+d) (by omega)).bounds
  omega
end HistoryPowers
end

section
section Canonical
variable {x y z : Line} {Q P B M a b c m p d i j h R : ℤ}
lemma Block.flip (e : Block x y a b m) : Block y x b a m :=
  fun _ lo hi => (e _ lo hi).symm
lemma Tail.block (e : Tail x y (a+m) (b+m) m) : Block x y a b m := by
  intro i lo hi
  have cmp := e (i-m) (by omega) (by omega)
  rwa [show a+m+(i-m) = a+i by omega,show b+m+(i-m) = b+i by omega] at cmp
end Canonical
end

section
section FirstDeparture
variable {w x y : Line} {B M m a b p t i j Q R : ℤ}

private structure Jump (w : Line) (a p : ℤ) : Prop where
  start : 0 ≤ a
  low : w a = 2
  high : w (a+3*p) = 3
  least : LeastCu w (a+3*p) p
end FirstDeparture
end

section
section DepartureBounds
variable {w : Line} {B M a p q : ℤ}
lemma Jump.double (u : Jump w a p) (v : Jump w a q) (lt : p < q) : 2*p < q := by
  by_contra! bad
  have pp := u.least.1.1
  have big := v.least.1.2
  have small := u.least.1.2
  have e := big (a+3*p-q) (by omega) (by omega)
  rw [sub_add_cancel,u.high] at e
  have f := small (a+2*p-q) (by omega) (by omega)
  rw [show a+2*p-q+p = a+3*p-q by omega,e] at f
  have h := big (a+2*p-q) (by omega) (by omega)
  rw [sub_add_cancel,f] at h
  have g := small (a+p) (by omega) (by omega)
  rw [show a+p+p = a+2*p by omega,← h] at g
  have z := small a (by omega) (by omega)
  rw [u.low,g] at z
  omega

theorem Actual.separate (A : Actual w B M) (u : Jump w a p) (v : Jump w a q)
    (large : 2*B ≤ p) (lt : p < q) : ¬ Tail w w (a+p) (a+q) B := by
  intro copy
  have bp := A.bp
  have nn := u.start
  have top := A.top
  have gap := u.double v lt
  obtain ⟨i,lo,hi,low⟩ := A.windows (a+p) (by omega) 2 le_rfl (by omega)
  have big := v.least.1.2
  have small := u.least.1.2
  have mirror : Pat w (i+q-p) (a+q+3*p) p := by
    intro j jl ju
    have right := big (j-q+p) (by omega) (by omega)
    rw [show j-q+p+q = j+p by omega] at right
    rw [← right]
    by_cases left : j < a+q
    · have eq := copy (j-(a+q)) (by omega) (by omega)
      rw [show a+p+(j-(a+q)) = j-q+p by omega,show a+q+(j-(a+q)) = j by omega] at eq
      exact eq.symm
    have eq := big (j-q) (by omega) (by omega)
    rw [sub_add_cancel] at eq
    exact eq.symm.trans (small _ (by omega) (by omega))
  have cu : CuAt w (i+q+2*p) p := ⟨by omega,mirror.sub (by omega) (by omega)⟩
  have force := A.force _ _ (by omega : B ≤ i+q+2*p) (by omega) cu
  have three := big (i+2*p) (by omega) (by omega)
  rw [show i+2*p+q = i+q+2*p by omega] at three
  have eq := (small i (by omega) (by omega)).trans (small (i+p) (by omega) (by omega))
  rw [show i+p+p = i+2*p by omega,three,low] at eq
  omega
lemma unique_bound {α : Type} (r : α → ℤ → Prop) (s : Finset α)
    (un : ∀ x p q, r x p → r x q → p = q) :
    ∃ N : ℤ, ∀ x ∈ s, ∀ p, r x p → p ≤ N := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨N,bound⟩ := ih
    by_cases yes : ∃ p, r a p
    · obtain ⟨p,hit⟩ := yes
      refine ⟨max N p,?_⟩
      intro x hx q v
      rcases Finset.mem_insert.mp hx with eq|mem
      · subst x
        rw [un _ _ _ v hit]
        exact le_max_right _ _
      exact (bound _ mem q v).trans (le_max_left _ _)
    refine ⟨N,?_⟩
    intro x hx q v
    rcases Finset.mem_insert.mp hx with eq|mem
    · subst x
      exact False.elim (yes ⟨q,v⟩)
    exact bound _ mem q v
lemma Actual.fixed (A : Actual w B M) (a : ℤ) :
    ∃ N : ℤ, ∀ p, Jump w a p → p ≤ N := by
  let digit := Fin B.toNat → Fin (M+1).toNat
  let R (x : digit) (p : ℤ) := Jump w a p ∧ 2*B ≤ p ∧
    ∀ i : Fin B.toNat, w (a+p-B+i.val) = (x i).val
  have same (x : digit) (p q : ℤ) (u : R x p) (v : R x q) : Tail w w (a+p) (a+q) B := by
    intro i lo hi
    let k : Fin B.toNat := ⟨(B+i).toNat,by omega⟩
    have eq := (u.2.2 k).trans (v.2.2 k).symm
    have val : (k.val:ℤ) = B+i := by dsimp [k]; omega
    rwa [show a+p-B+k.val = a+p+i by omega,show a+q-B+k.val = a+q+i by omega] at eq
  have unique (x : digit) (p q : ℤ) (u : R x p) (v : R x q) : p = q := by
    rcases lt_trichotomy p q with lt|eq|gt
    · exact False.elim (A.separate u.1 v.1 u.2.1 lt (same x p q u v))
    · exact eq
    exact False.elim (A.separate v.1 u.1 v.2.1 gt (same x q p v u))
  obtain ⟨N,all⟩ := unique_bound R Finset.univ unique
  refine ⟨max N (2*B),?_⟩
  intro p jump
  by_cases small : p < 2*B
  · exact small.le.trans (le_max_right _ _)
  have nn := jump.start
  have law (i : Fin B.toNat) := (A.law (a+p-B+i.val) (by omega)).bounds
  let x : digit := fun i => ⟨(w (a+p-B+i.val)).toNat,by have := law i; omega⟩
  refine (all x (Finset.mem_univ x) p ⟨jump,by omega,?_⟩).trans (le_max_left _ _)
  intro i
  dsimp [x]
  have := law i
  omega

theorem Actual.bounded_starts (A : Actual w B M) (n : ℕ) :
    ∃ N : ℤ, ∀ a p : ℤ, a ≤ n → Jump w a p → p ≤ N := by
  induction n with
  | zero =>
    obtain ⟨N,all⟩ := A.fixed 0
    refine ⟨N,?_⟩
    intro a p le h
    have := h.start
    rw [show a = 0 by omega] at h
    exact all p h
  | succ n ih =>
    obtain ⟨L,first⟩ := ih
    obtain ⟨N,all⟩ := A.fixed (n+1:ℕ)
    refine ⟨max L N,?_⟩
    intro a p le h
    by_cases earlier : a ≤ n
    · exact (first _ p earlier h).trans (le_max_left _ _)
    rw [show a = ((n+1:ℕ):ℤ) by omega] at h
    exact (all p h).trans (le_max_right _ _)
end DepartureBounds
end

section
section InternalSupport
variable {w : Line} {B M a p t d : ℤ}
lemma History.cube_fits (f : History w B M) (late : 2*B ≤ t)
    (cu : CuAt w t d) : 3*d ≤ t := by
  have sq := f.square_fits late (cu.square (a:=t) (by have := cu.1; omega) le_rfl)
  by_contra! bad
  have bp := f.bp
  have e := cu.2 (-1) (by omega) (by omega)
  rw [f.pad (-1) (by omega)] at e
  have u := cu.2 (-1+d) (by omega) (by omega)
  have := (f.law (-1+d+d) (by omega)).bounds
  omega
lemma Actual.slide (A : Actual w B M) (nn : 0 ≤ a) (big : 2*B ≤ p)
    (cu : CuAt w (a+3*p) p) : ∃ s, a ≤ s ∧ s < a+B ∧ Jump w s p := by
  classical
  have bp := A.bp
  have top := A.top
  obtain ⟨i,lo,hi,two⟩ := A.windows (a+3*p+B) (by omega) 2 le_rfl (by omega)
  have extend (k : ℤ) (kp : 0 ≤ k)
      (eq : ∀ j, 0 ≤ j → j < k → w (a+2*p+j) = w (a+3*p+j)) :
      CuAt w (a+3*p+k) p := by
    refine ⟨cu.1,?_⟩
    intro j l r
    by_cases early : j+p < a+3*p
    · exact cu.2 j (by omega) early
    have e := eq (j-(a+2*p)) (by omega) (by omega)
    rwa [show a+2*p+(j-(a+2*p)) = j by omega,show a+3*p+(j-(a+2*p)) = j+p by omega] at e
  have ex : ∃ n : ℕ, (n:ℤ) < B ∧ w (a+2*p+n) ≠ w (a+3*p+n) := by
    by_contra! all
    have v : CuAt w i p := by
      have h := extend (i-(a+3*p)) (by omega) (by
        intro j l r
        have e := all j.toNat (by omega)
        rwa [Int.toNat_of_nonneg l] at e)
      rwa [show a+3*p+(i-(a+3*p)) = i by omega] at h
    have := A.force i p (by omega) (by omega) v
    omega
  let k : ℤ := Nat.find ex
  have kn : k = (Nat.find ex:ℤ) := rfl
  obtain ⟨kb,ne⟩ := Nat.find_spec ex
  have v := extend k (by omega) (by
    intro j l r
    have eq : ¬ (w (a+2*p+j.toNat) ≠ w (a+3*p+j.toNat)) :=
      fun bad => Nat.find_min ex (show j.toNat < Nat.find ex by omega) ⟨by omega,bad⟩
    rw [Int.toNat_of_nonneg l] at eq
    exact not_not.mp eq)
  let u := a+3*p+k
  have un : u = a+3*p+k := rfl
  change CuAt w u p at v
  change w (a+2*p+k) ≠ w (a+3*p+k) at ne
  rw [show a+2*p+k = u-p by omega,← un] at ne
  have back := v.2.tail (i:=u-p) (h:=B) (by omega) (by omega)
  rw [sub_add_cancel] at back
  have diff := (A.law (u-p) (by omega)).mismatch (A.law u (by omega)) back ne
  have force := A.force u p (by omega) (by omega) v
  have low : w (u-p) = 2 := by omega
  have least : LeastCu w u p := by
    refine ⟨v,?_⟩
    intro r lt other
    obtain ⟨d,_,small⟩ := v.earlier other lt
    have room := A.cube_fits (by omega : 2*B ≤ u-p) small
    have := A.force _ _ (by omega) room small
    omega
  have start : w (u-3*p) = 2 := by
    rw [v.2 _ (by omega) (by omega),v.2 (u-3*p+p) (by omega) (by omega),
      show u-3*p+p+p = u-p by omega,low]
  exact ⟨u-3*p,by omega,by omega,by omega,start,by rw [sub_add_cancel]; omega,
    by rwa [sub_add_cancel]⟩

theorem Actual.initial_cubes (A : Actual w B M) (n : ℕ) :
    ∃ K : ℤ, 2*B ≤ K ∧ ∀ a p : ℤ, 0 ≤ a → a ≤ n → CuAt w (a+3*p) p → p ≤ K := by
  obtain ⟨L,bound⟩ := A.bounded_starts (n+B.toNat)
  refine ⟨max L (2*B),le_max_right _ _,?_⟩
  intro a p nn le cu
  by_cases small : p < 2*B
  · exact small.le.trans (le_max_right _ _)
  obtain ⟨s,_,hi,jump⟩ := A.slide nn (by omega) cu
  exact (bound s p (by omega) jump).trans (le_max_left _ _)
end InternalSupport
end

section
section Nuclei
private def TwoBefore (x : Line) (i d : ℤ) : Prop :=
  ∃ j, i-d ≤ j ∧ j < i ∧ x j = 2
end Nuclei

section InternalPromotion
variable {x y z : Line} {Q R P B M p q d a b t h i K D : ℤ}
lemma CuAt.meets (cu : CuAt x t p) (lo : t-3*p ≤ a) (hi : a < t) (low : x a = 2) :
    TwoBefore x t p := by
  by_contra bad
  have gap : NoTwo x (t-p) t := fun i l h v => bad ⟨i,l,h,v⟩
  exact gap.extend cu.1 cu.2 le_rfl a lo hi low
end InternalPromotion
end

section
section Prediction

private structure Predictor (x : Line) (L : ℤ) (N : ℕ) : Prop where
  low : ∀ i, L ≤ i → 2 ≤ x i
  force : ∀ i p, L ≤ i-3*p → 3*p ≤ (N:ℤ) → CuAt x i p → 3 ≤ x i
  high : ∀ a b i, L ≤ a → L ≤ b → x a = 2 → 0 < i → Block x x a b i →
    4 ≤ x (a+i) → x (a+i) ≤ x (b+i)
variable {x : Line} {L Q a b t B M p i : ℤ} {N m j n : ℕ}
lemma Actual.predict (A : Actual x B M) (large : 2*B ≤ L) (N : ℕ) : Predictor x L N := by
  have bp := A.bp
  refine ⟨fun i _ => (A.law i (by omega)).bounds.1,?_,?_⟩
  · intro i p _ _ cu
    have := cu.1
    exact A.force i p (by omega) (by omega) cu
  intro a b i la lb low pos copy high
  obtain ⟨p,pow,span⟩ := (A.law _ (by omega : B ≤ a+i)).high high
  have pp := pow.1
  have := mul_le_mul_of_nonneg_right high pp.le
  have tail : NoTwo x (a+i-p) (a+i) := by
    intro j lo hi hit
    have cu : CuAt x j p := ⟨pp,pow.2.sub (by omega) hi.le⟩
    have := A.force j p (by omega) (by omega) cu
    omega
  have gap := tail.extend pp pow.2 le_rfl
  have fit : x (a+i)*p ≤ i := by
    by_contra! bad
    exact gap a (by omega) (by omega) low
  exact (A.law (b+i) (by omega)).lower _ p high span
    ⟨pp,copy.tail.pat pp pow.2 fit⟩
end Prediction
end

section
section AlignExits

private structure ExitAt (x : Line) (t p : ℤ) : Prop where
  three : x t = 3
  two : x (t-p) = 2
  least : LeastCu x t p

private def ExitAtSpec (x : Line) (t p : ℤ) : Prop :=
  (x t = 3) ∧
  (x (t-p) = 2) ∧
  (LeastCu x t p)

lemma ExitAt.iff_spec (x : Line) (t p : ℤ) :
    ExitAt x t p ↔ ExitAtSpec x t p := by
  unfold ExitAtSpec
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

variable {x : Line} {a b B K M Q t p i : ℤ}
private def Aligns (x : Line) (t B p : ℤ) : Prop :=
  ∃ K, t ≤ K ∧ K < t+p ∧ K < t+B ∧ NoTwo x t (K+1) ∧ ExitAt x K p
lemma Actual.matched (g : Actual x B M) (late : 4*B ≤ t)
    (fit : 3*p ≤ t) (cu : CuAt x t p) (two : TwoBefore x t p)
    (ne : x (t-p) ≠ x t) : x (t-p) = 2 ∧ x t = 3 := by
  have bp := g.bp
  have pp := cu.1
  have high := g.force _ _ (by omega) fit cu
  have e := cu.2.tail (i:=t-p) (h:=2*p) (by omega) (by omega)
  rw [sub_add_cancel] at e
  by_cases big : B ≤ p
  · have := (g.law (t-p) (by omega)).mismatch (g.law t (by omega))
      (e.sub (by omega)) ne
    omega
  obtain ⟨j,l,r,low⟩ := two
  have start := cu.2 (j-p) (by omega) (by omega)
  rw [sub_add_cancel,low] at start
  have copy : Block x x (j-p) j (t-j) := by
    intro i lo hi
    have := cu.2 (j-p+i) (by omega) (by omega)
    rwa [show j-p+i+p = j+i by omega] at this
  have pred := g.predict le_rfl 0
  have left := pred.high _ _ _ (by omega) (by omega) start (by omega) copy
  have right := pred.high _ _ _ (by omega) (by omega) low (by omega) copy.flip
  rw [show j-p+(t-j) = t-p by omega,show j+(t-j) = t by omega] at left right
  have := (g.law (t-p) (by omega)).bounds.1
  omega
lemma Actual.align (g : Actual x B M) (late : 4*B ≤ t)
    (fit : 3*p ≤ t) (cu : CuAt x t p) (two : TwoBefore x t p) : Aligns x t B p := by
  classical
  have bp := g.bp
  have pos := cu.1
  have any : ∃ n : ℕ, x (t-p+n) = 2 := by
    obtain ⟨j,l,r,e⟩ := two
    exact ⟨(j-(t-p)).toNat,by rwa [show t-p+↑(j-(t-p)).toNat = j by omega]⟩
  let k : ℤ := Nat.find any
  have ke : k = (Nat.find any:ℤ) := rfl
  have kp : k < p := by
    obtain ⟨j,l,r,e⟩ := two
    have := Nat.find_min' any (m:=(j-(t-p)).toNat)
      (by rwa [show t-p+↑(j-(t-p)).toNat = j by omega])
    omega
  have low : x (t+k-p) = 2 := by
    rw [show t+k-p = t-p+Nat.find any by omega]
    exact Nat.find_spec any
  have extend (n : ℕ) (le : (n:ℤ) ≤ k) : CuAt x (t+n) p := by
    induction n with
    | zero => simpa using cu
    | succ n ih =>
      have v := ih (by omega)
      have same : x (t+n-p) = x (t+n) := by
        by_contra ne
        have meet : TwoBefore x (t+n) p := by
          refine v.meets (a:=t+k-p) (by omega) (by omega) low
        have l := (g.matched (by omega) (by omega) v meet ne).1
        exact Nat.find_min any (show n < Nat.find any by omega)
          (by rwa [show t-p+n = t+n-p by omega])
      simpa only [Nat.cast_succ,← add_assoc] using v.step same
  have last : CuAt x (t+k) p := extend _ le_rfl
  have force := g.force _ _ (by omega) (by omega) last
  have gap : NoTwo x t (t+k+1) := by
    intro i l h eq
    have v := extend (i-t).toNat (by omega)
    rw [show t+↑(i-t).toNat = i by omega] at v
    have := g.force i p (by omega) (by omega) v
    omega
  obtain ⟨j,l,r,e⟩ := g.windows (t+B) (by omega) 2 le_rfl (by have := g.top; omega)
  have kb : k < B := by
    by_contra! bad
    exact gap j (by omega) (by omega) e
  have hit := (g.matched (by omega) (by omega) last
    ⟨t+k-p,le_rfl,by omega,low⟩ (by omega)).2
  refine ⟨t+k,by omega,by omega,by omega,gap,hit,low,last,?_⟩
  intro q lt other
  obtain ⟨d,_,small⟩ := last.earlier other lt
  have room := g.cube_fits (by omega : 2*B ≤ t+k-p) small
  have := g.force _ _ (by omega) room small
  omega
end AlignExits
end

section
section DisjointMarkers

private structure Marker where
  stop : ℤ
  len : ℤ
private def Marker.ends (A : Marker) (z : Line) (t : ℤ) := Tail z z A.stop t A.len

private structure HardEnd (z : Line) (A : Marker) : Prop where
  pos : 0 < A.len
  low : z (A.stop-1) = 2
  hard : Hard z A.stop A.len

private def HardEndSpec (z : Line) (A : Marker) : Prop :=
  (0 < A.len) ∧
  (z (A.stop-1) = 2) ∧
  (Hard z A.stop A.len)

lemma HardEnd.iff_spec (z : Line) (A : Marker) :
    HardEnd z A ↔ HardEndSpec z A := by
  unfold HardEndSpec
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

private def Apart (z : Line) (A C : Marker) : Prop :=
  ∀ a c, A.ends z a → C.ends z c → a ≤ c-C.len ∨ c ≤ a-A.len

private structure EndPair (z : Line) (A C : Marker) : Prop where
  left : HardEnd z A
  right : HardEnd z C
  apart : Apart z A C
variable {z : Line} {B M a b c d t : ℤ} {A C D E : Marker}
lemma Marker.here (A : Marker) (z : Line) : A.ends z A.stop := Tail.refl _ _ _
lemma Marker.ends.low (v : A.ends z a) (h : HardEnd z A) : z (a-1) = 2 := by
  have eq := v (-1) (by have := h.pos; omega) (by omega)
  rw [← sub_eq_add_neg,← sub_eq_add_neg,h.low] at eq
  exact eq.symm
lemma Marker.ends.same (v : A.ends z a) (u : A.ends z b) : Tail z z a b A.len :=
  Tail.trans (Tail.flip v) u
lemma Marker.ends.transfer (v : A.ends z a) (e : Tail z z a b d) (le : A.len ≤ d) :
    A.ends z b := Tail.trans v (e.sub le)
lemma Marker.ends.square (v : A.ends z a) (h : HardEnd z A) (sq : SqAt z a d) :
    A.len ≤ d ∧ A.ends z (a-d) := by
  have le := h.hard a v d sq
  exact ⟨le,v.transfer sq.tail.flip le⟩
lemma HardEnd.distance (h : HardEnd z A) (u : A.ends z a) (v : A.ends z b) (lt : a < b) :
    a ≤ b-A.len := by
  by_contra! bad
  have e := u.same v
  have s : SqAt z b (b-a) := by
    have copy : Tail z z a (a+(b-a)) A.len := by rwa [show a+(b-a) = b by omega]
    have := copy.square (by omega) (by omega)
    rwa [show a+(b-a) = b by omega] at this
  have := h.hard _ v _ s
  omega
lemma Apart.flip (u : Apart z A C) : Apart z C A := fun _ _ x y => (u _ _ y x).symm
lemma EndPair.flip (u : EndPair z A C) : EndPair z C A := ⟨u.right,u.left,u.apart.flip⟩
end DisjointMarkers
end

section
section PrecedingWords
variable {z : Line} {A C D E : Marker} {a c d B M : ℤ}
private def Clean (z : Line) (A D : Marker) : Prop :=
  A.len ≤ D.len ∧ A.ends z D.stop ∧
    ∀ u t, D.ends z t → A.ends z u → u < t → u ≤ t-D.len
lemma Clean.occurs (k : Clean z A D) (e : D.ends z a) : A.ends z a :=
  k.2.1.transfer e k.1
lemma Clean.hardEnd (k : Clean z A D) (h : HardEnd z A) : HardEnd z D := by
  refine ⟨h.pos.trans_le k.1,k.2.1.low h,?_⟩
  intro t copy d sq
  obtain ⟨_,prior⟩ := (k.occurs copy).square h sq
  have := sq.1
  have := k.2.2 _ _ copy prior (by omega)
  omega
end PrecedingWords
end

section
section MarkerCountdown
variable {z : Line} {A C D E : Marker} {a b c d t u r s m n B M : ℤ}

private structure NextEnd (z : Line) (C : Marker) (a c : ℤ) : Prop where
  later : a < c
  hit : C.ends z c
  first : ∀ b, a < b → C.ends z b → c ≤ b

private def NextEndSpec (z : Line) (C : Marker) (a c : ℤ) : Prop :=
  (a < c) ∧
  (C.ends z c) ∧
  (∀ b, a < b → C.ends z b → c ≤ b)

lemma NextEnd.iff_spec (z : Line) (C : Marker) (a c : ℤ) :
    NextEnd z C a c ↔ NextEndSpec z C a c := by
  unfold NextEndSpec
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

private structure UntilEnd (z : Line) (A C : Marker) (a c : ℤ) : Prop extends NextEnd z C a c where
  fromA : A.ends z a

private def UntilEndSpec (z : Line) (A C : Marker) (a c : ℤ) : Prop :=
  (NextEndSpec z C a c) ∧
  (A.ends z a)

lemma UntilEnd.iff_spec (z : Line) (A C : Marker) (a c : ℤ) :
    UntilEnd z A C a c ↔ UntilEndSpec z A C a c := by
  unfold UntilEndSpec
  simp only [← NextEnd.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

lemma NextEnd.unique (f : NextEnd z C a b) (g : NextEnd z C a c) : b = c :=
  le_antisymm (f.first c g.later g.hit) (g.first b f.later f.hit)
lemma NextEnd.middle (f : NextEnd z C a c) (l : a ≤ b) (r : b < c) : NextEnd z C b c :=
  ⟨r,f.hit,fun _ lt => f.first _ (l.trans_lt lt)⟩
lemma UntilEnd.room (v : UntilEnd z A C a c) (g : EndPair z A C) : C.len ≤ c-a := by
  have := g.left.pos
  have := g.apart a c v.fromA v.hit
  have := v.later
  omega
lemma Marker.ends.copy (h : A.ends z a) (e : Tail z z c t m) (l : c-m ≤ a-A.len)
    (r : a ≤ c) : A.ends z (t-(c-a)) := by
  intro i lo hi
  rw [h _ lo hi,show a+i = c+(a-c+i) by omega,e _ (by omega) (by omega)]
  congr 1
  omega
lemma UntilEnd.transfer (u : UntilEnd z A C a c) (g : EndPair z A C)
    (copy : Tail z z c t (c-a+A.len)) : UntilEnd z A C (t-(c-a)) t := by
  have pos := g.left.pos
  have lt := u.later
  have fromA := u.fromA.copy copy (by omega) lt.le
  have span := u.room g
  refine ⟨⟨by omega,u.hit.transfer copy (by omega),?_⟩,fromA⟩
  intro b early h
  by_contra! bad
  have := g.apart _ _ fromA h
  have back := h.copy copy.flip (by omega) bad.le
  have := u.first _ (by omega) back
  omega

theorem UntilEnd.clean (u : UntilEnd z A C a c) (g : EndPair z A C) :
    Clean z C ⟨c,c-a+A.len⟩ := by
  have pos := g.left.pos
  have span := u.room g
  refine ⟨show C.len ≤ c-a+A.len by omega,u.hit,?_⟩
  intro b t copy h lt
  have v := u.transfer g copy
  have := g.apart _ _ v.fromA h
  change b ≤ t-(c-a+A.len)
  by_contra! bad
  have := g.right.pos
  have := v.first _ (by omega) h
  omega
end MarkerCountdown
end

section
section MarkerReturns
variable {z : Line} {A C : Marker} {B M a b t k h n : ℤ}

private structure ReturnTo (z : Line) (A : Marker) (a b : ℤ) : Prop extends NextEnd z A a b where
  start : A.ends z a

private def ReturnToSpec (z : Line) (A : Marker) (a b : ℤ) : Prop :=
  (NextEndSpec z A a b) ∧
  (A.ends z a)

lemma ReturnTo.iff_spec (z : Line) (A : Marker) (a b : ℤ) :
    ReturnTo z A a b ↔ ReturnToSpec z A a b := by
  unfold ReturnToSpec
  simp only [← NextEnd.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

lemma ReturnTo.span (u : ReturnTo z A a b) (h : HardEnd z A) : A.len ≤ b-a := by
  have := h.distance u.start u.hit u.later
  omega
end MarkerReturns

section CommonReturns
variable {z : Line} {A C : Marker} {B M a b c t r p : ℤ}

theorem ReturnTo.prefix_free {d : ℤ} (u : ReturnTo z A a b) (v : ReturnTo z A c d)
    (h : HardEnd z A) (le : b-a ≤ d-c) (e : Block z z a c (b-a)) : b-a = d-c := by
  have copy := e.tail
  rw [show a+(b-a) = b by omega] at copy
  have atC := u.hit.transfer copy (u.span h)
  have := u.later
  have := v.first _ (by omega) atC
  omega
end CommonReturns
end

section
section TwoRows

private structure Row where
  text : Line
  len : ℤ
  a : ℤ
  c : ℤ
private def Row.span (R : Row) := R.c-R.a
private def Row.hit (R : Row) (x : Line) (t : ℤ) := Tail R.text x R.a t R.len
private def Row.repeats (R : Row) : Prop :=
  ∃ i, R.a < i ∧ i < R.c ∧ R.hit R.text i
end TwoRows
end

section
section SeedMarkers
variable {w z : Line} {A C : Marker} {B M i j t k a c : ℤ}

/- Two maximal nonoverlapping hard words -/

private def Marker.recurs (A : Marker) (w : Line) : Prop :=
  ∀ N : ℤ, ∃ t, N ≤ t ∧ A.ends w t
lemma Marker.recurs.next (v : A.recurs w) (a : ℤ) : ∃ c, NextEnd w A a c := by
  classical
  obtain ⟨b,l,e⟩ := v (a+1)
  have ex : ∃ n : ℕ, 0 < n ∧ A.ends w (a+n) :=
    ⟨(b-a).toNat,by omega,by rwa [show a+↑(b-a).toNat = b by omega]⟩
  obtain ⟨lo,h⟩ := Nat.find_spec ex
  refine ⟨_,⟨by omega,h,?_⟩⟩
  intro t hi atT
  have := Nat.find_min' ex (m:=(t-a).toNat)
    ⟨by omega,by rwa [show a+↑(t-a).toNat = t by omega]⟩
  omega
lemma Marker.recurs.bounds (u : A.recurs w) (v : History w B M)
    (l : A.stop-A.len ≤ i) (r : i < A.stop) : 2 ≤ w i ∧ w i ≤ M := by
  obtain ⟨c,hi,e⟩ := u (B+A.len)
  rw [show i = A.stop+(i-A.stop) by omega,e _ (by omega) (by omega)]
  exact (v.law _ (by omega)).bounds

theorem History.first_end (v : History w B M) (h : HardEnd w A) :
    ∃ t, 1 ≤ t ∧ t < B ∧ A.ends w t := by
  classical
  have nn (i : ℤ) (f : A.ends w i) : 1 ≤ i := by
    by_contra! bad
    have e := f.low h
    rw [v.pad _ (by omega)] at e
    omega
  have hi := nn _ (A.here w)
  have ex : ∃ n : ℕ, A.ends w n :=
    ⟨A.stop.toNat,by rw [Int.toNat_of_nonneg (by omega)]; exact A.here w⟩
  have e := Nat.find_spec ex
  refine ⟨_,nn _ e,?_,e⟩
  by_contra! late
  obtain ⟨d,sq⟩ := v.support _ late
  obtain ⟨_,prior⟩ := e.square h sq
  have := nn _ prior
  have := sq.1
  have := Nat.find_min' ex (m:=((Nat.find ex:ℤ)-d).toNat)
    (by rwa [Int.toNat_of_nonneg (by omega : 0 ≤ (Nat.find ex:ℤ)-d)])
  omega
lemma History.seed_end (v : History w B M) (h : HardEnd w A)
    (real : w (A.stop-A.len) ≠ 0) :
    ∃ t, A.len ≤ t ∧ t < B ∧ A.ends w t := by
  obtain ⟨t,_,lt,e⟩ := v.first_end h
  refine ⟨t,?_,lt,e⟩
  by_contra! bad
  apply real
  have p := h.pos
  rw [sub_eq_add_neg,e _ le_rfl (by omega),v.pad _ (by omega)]
lemma Marker.recurs.nonzero (u : A.recurs w) (v : History w B M) (pos : 0 < A.len) :
    w (A.stop-A.len) ≠ 0 := by
  have := u.bounds v le_rfl (by omega)
  omega
lemma Marker.recurs.short (u : A.recurs w) (v : History w B M) (h : HardEnd w A) :
    A.len < B := by
  obtain ⟨_,l,r,_⟩ := v.seed_end h (u.nonzero v h.pos)
  omega

theorem UntilEnd.seed (e : UntilEnd w A C a c) (v : History w B M)
    (g : EndPair w A C) (r : A.recurs w) :
    ∃ t, c-a+A.len ≤ t ∧ t < B ∧ Tail w w c t (c-a+A.len) := by
  apply v.seed_end ((e.clean g).hardEnd g.right)
  change w (c-(c-a+A.len)) ≠ 0
  have pos := g.left.pos
  have h := e.fromA (-A.len) le_rfl (by omega)
  rw [show c-(c-a+A.len) = a+ -A.len by omega,← h,← sub_eq_add_neg]
  exact r.nonzero v pos

theorem UntilEnd.short (e : UntilEnd w A C a c) (v : History w B M)
    (g : EndPair w A C) (r : A.recurs w) : c-a+A.len < B := by
  obtain ⟨_,lo,hi,_⟩ := e.seed v g r
  omega
end SeedMarkers

section PairsOnHistory
variable {w z : Line} {B M D a t u : ℤ} {A C : Marker}

private structure LivePair (w : Line) (A C : Marker) : Prop extends EndPair w A C where
  oftenA : A.recurs w
  oftenC : C.recurs w

private structure BestPair (w : Line) (A C : Marker) : Prop extends LivePair w A C where
  largest : ∀ D E, LivePair w D E → D.len+E.len ≤ A.len+C.len
lemma LivePair.flip (u : LivePair w A C) : LivePair w C A :=
  ⟨u.toEndPair.flip,u.oftenC,u.oftenA⟩
lemma BestPair.flip (u : BestPair w A C) : BestPair w C A := by
  refine ⟨u.toLivePair.flip,?_⟩
  intro D E h
  have := u.largest D E h
  omega
end PairsOnHistory
end

section
section RowsOnHistory
variable {w : Line} {A C : Marker} {B M a b t c d L : ℤ} {R S : Row}
private def LiveSpan (w : Line) (A C : Marker) (a c : ℤ) : Prop :=
  UntilEnd w A C a c ∧ (Marker.mk c (c-a+A.len)).recurs w

private def LiveSpanSpec (w : Line) (A C : Marker) (a c : ℤ) : Prop :=
  UntilEndSpec w A C a c ∧ (Marker.mk c (c-a+A.len)).recurs w

lemma LiveSpan.iff_spec (w : Line) (A C : Marker) (a c : ℤ) :
    LiveSpan w A C a c ↔ LiveSpanSpec w A C a c := by
  unfold LiveSpan LiveSpanSpec
  simp only [← UntilEnd.iff_spec]

private def LiveRow (w : Line) (A C : Marker) (R : Row) : Prop :=
  ∃ a c, LiveSpan w A C a c ∧ (∀ b d, LiveSpan w A C b d → d-b ≤ c-a) ∧
    R=⟨w,A.len,a,c⟩
lemma BestPair.chain (u : BestPair w A C) (f : LiveSpan w A C a c)
    (g : LiveSpan w A C b d) (le : c-a ≤ d-b) : Tail w w c d (c-a+A.len) := by
  have r := f.1.clean u.toEndPair
  have s := g.1.clean u.toEndPair
  by_contra bad
  have apart : Apart w ⟨c,c-a+A.len⟩ ⟨d,d-b+A.len⟩ := by
    intro i j e h
    rcases lt_trichotomy i j with lt|eq|gt
    · exact Or.inl (s.2.2 _ _ h (r.occurs e) lt)
    · subst i
      exact False.elim (bad (e.transfer (Tail.flip h) (show c-a+A.len ≤ d-b+A.len by omega)))
    exact Or.inr (r.2.2 _ _ e (s.occurs h) gt)
  have total := u.largest _ _
    ⟨⟨r.hardEnd u.right,s.hardEnd u.right,apart⟩,f.2,g.2⟩
  change c-a+A.len+(d-b+A.len) ≤ A.len+C.len at total
  have := f.1.room u.toEndPair
  have := u.left.pos
  have := u.right.pos
  omega
lemma LiveRow.len (p : LiveRow w A C R) : R.len = A.len := by
  obtain ⟨_,_,_,_,rfl⟩ := p
  rfl
lemma LiveRow.word (p : LiveRow w A C R) : R.text = w := by
  obtain ⟨_,_,_,_,rfl⟩ := p
  rfl
lemma LiveRow.line (p : LiveRow w A C R) : LiveSpan w A C R.a R.c := by
  obtain ⟨_,_,u,_,rfl⟩ := p
  exact u
lemma LiveRow.hit (p : LiveRow w A C R) : R.hit w t ↔ A.ends w t := by
  unfold Row.hit
  rw [p.len,p.word]
  exact ⟨fun e => p.line.1.fromA.transfer e le_rfl,fun e => p.line.1.fromA.same e⟩
lemma LiveRow.max (p : LiveRow w A C R) (v : LiveSpan w A C a c) : c-a ≤ R.span := by
  obtain ⟨_,_,_,m,rfl⟩ := p
  exact m _ _ v
end RowsOnHistory
end

section
section StableOrigin
private def EventuallyHard (w : Line) (A : Marker) : Prop :=
  ∃ N : ℤ, ∀ t, N ≤ t → A.ends w t → ∀ d, SqAt w t d → A.len ≤ d
private def EventuallyApart (w : Line) (A C : Marker) : Prop :=
  ∃ N : ℤ, ∀ a c, N ≤ a → N ≤ c → A.ends w a → C.ends w c →
    a ≤ c-C.len ∨ c ≤ a-A.len
end StableOrigin
end

section
section EventualMaximality
variable {w : Line} {A C : Marker} {B M K t i a c : ℤ}
lemma Marker.recurs.real (u : A.recurs w) (v : History w B M) (e : A.ends w t)
    (l : t-A.len ≤ i) (r : i < t) : 2 ≤ w i := by
  rw [show i = t+(i-t) by omega,← e _ (by omega) (by omega)]
  exact (u.bounds v (by omega) (by omega)).1
lemma Marker.recurs.in_history (u : A.recurs w) (v : History w B M)
    (e : A.ends w t) (pos : 0 < A.len) : A.len ≤ t := by
  by_contra! bad
  have := u.real v e (i:=t-A.len) le_rfl (by omega)
  rw [v.pad _ (by omega)] at this
  omega

private structure LatePair (w : Line) (A C : Marker) : Prop where
  freqA : A.recurs w
  freqC : C.recurs w
  posA : 0 < A.len
  posC : 0 < C.len
  endA : w (A.stop-1) = 2
  endC : w (C.stop-1) = 2
  hardA : EventuallyHard w A
  hardC : EventuallyHard w C
  apart : EventuallyApart w A C

private structure StrongPair (w : Line) (A C : Marker) : Prop extends BestPair w A C where
  late : ∀ D E, LatePair w D E → D.len+E.len ≤ A.len+C.len

private def Admissible (w : ℤ → ℤ) (B M : ℤ) : Prop :=
  0 < B ∧ 3 ≤ M ∧ (∀ i, i < 0 → w i = 0) ∧
  (∀ i, B ≤ i → (2 ≤ w i ∧ w i ≤ M) ∧
    (4 ≤ w i → ∃ p, Power w i (w i) p ∧ w i*p ≤ B) ∧
    (∀ r p, 4 ≤ r → r*p ≤ B → Power w i r p → r ≤ w i)) ∧
  (∀ i, B ≤ i → ∃ d, SqAt w i d) ∧
  (∀ i p, B ≤ i → 3*p ≤ i → CuAt w i p → 3 ≤ w i) ∧
  (∀ i, B ≤ i → w i = 3 → ∃ p, 3*p ≤ i ∧ CuAt w i p) ∧
  (∀ i r p, B ≤ i → 3 ≤ r → r*p ≤ i → Power w i r p → r ≤ w i) ∧
  (∀ i, 2*B ≤ i → Window w i B M)

private def Frequent (w : ℤ → ℤ) (a k : ℤ) : Prop :=
  ∀ N : ℤ, ∃ i, N ≤ i ∧ Tail w w a i k

private def Separated (w : ℤ → ℤ) (a k c l : ℤ) : Prop :=
  (0 < k ∧ w (a-1) = 2 ∧ Hard w a k) ∧
  (0 < l ∧ w (c-1) = 2 ∧ Hard w c l) ∧
  (∀ i j, Tail w w a i k → Tail w w c j l → i ≤ j-l ∨ j ≤ i-k) ∧
  Frequent w a k ∧ Frequent w c l

private def SeparatedLate (w : ℤ → ℤ) (a k c l : ℤ) : Prop :=
  Frequent w a k ∧ Frequent w c l ∧ 0 < k ∧ 0 < l ∧
  w (a-1) = 2 ∧ w (c-1) = 2 ∧
  (∃ N : ℤ, ∀ i, N ≤ i → Tail w w a i k → ∀ d, SqAt w i d → k ≤ d) ∧
  (∃ N : ℤ, ∀ j, N ≤ j → Tail w w c j l → ∀ d, SqAt w j d → l ≤ d) ∧
  (∃ N : ℤ, ∀ i j, N ≤ i → N ≤ j → Tail w w a i k → Tail w w c j l →
    i ≤ j-l ∨ j ≤ i-k)

private def MaximalPair (w : ℤ → ℤ) (a k c l : ℤ) : Prop :=
  Separated w a k c l ∧
  (∀ b d f g, Separated w b d f g → d+g ≤ k+l) ∧
  (∀ b d f g, SeparatedLate w b d f g → d+g ≤ k+l)

private def Passage (w : ℤ → ℤ) (a k c l x y : ℤ) : Prop :=
  x < y ∧ Tail w w c y l ∧ (∀ b, x < b → Tail w w c b l → y ≤ b) ∧
  Tail w w a x k ∧ Frequent w y (y-x+k)

private def Longest (w : ℤ → ℤ) (a k c l x y : ℤ) : Prop :=
  Passage w a k c l x y ∧ ∀ u v, Passage w a k c l u v → v-u ≤ y-x

private def RowInside (w : ℤ → ℤ) (k x y : ℤ) : Prop :=
  ∃ t, x < t ∧ t < y ∧ Tail w w x t k

/- The coordinates of the two words and rows determine their records.
Here and below a condition with suffix Spec uses only the component
predicates of the record. The equivalences allow the same conditions
to be read in any of the subproblems. -/

section Coordinates
variable {w : Line} {A C : Marker} {B M x y : ℤ} {R : Row}

lemma actual_spec : Actual w B M ↔ Admissible w B M := by
  constructor
  · intro g
    exact ⟨g.bp,g.top,g.pad,fun i h => ⟨(g.law i h).bounds,(g.law i h).high,
      (g.law i h).lower⟩,g.support,g.force,g.mark,g.strong,g.windows⟩
  rintro ⟨p,top,pad,law,support,force,mark,strong,windows⟩
  refine ⟨⟨p,pad,?_,support,force,mark⟩,top,strong,windows⟩
  intro i l
  obtain ⟨a,b,c⟩ := law i l
  exact ⟨a,b,c⟩

lemma live_iff_separated : LivePair w A C ↔ Separated w A.stop A.len C.stop C.len := by
  constructor
  · intro h
    exact ⟨⟨h.left.pos,h.left.low,h.left.hard⟩,⟨h.right.pos,h.right.low,h.right.hard⟩,
      h.apart,h.oftenA,h.oftenC⟩
  rintro ⟨⟨p,q,r⟩,⟨s,t,u⟩,v,f,g⟩
  exact ⟨⟨⟨p,q,r⟩,⟨s,t,u⟩,v⟩,f,g⟩

private def StrongPairSpec (w : Line) (A C : Marker) :=
  MaximalPair w A.stop A.len C.stop C.len

lemma strongPair_spec : StrongPair w A C ↔ StrongPairSpec w A C := by
  constructor
  · intro g
    refine ⟨live_iff_separated.mp g.toLivePair,?_,?_⟩
    · intro b d f j h
      exact g.largest ⟨b,d⟩ ⟨f,j⟩ (live_iff_separated.mpr h)
    rintro b d f j ⟨p,q,r,s,t,u,v,x,y⟩
    exact g.late ⟨b,d⟩ ⟨f,j⟩ ⟨p,q,r,s,t,u,v,x,y⟩
  rintro ⟨live,best,late⟩
  refine ⟨⟨live_iff_separated.mpr live,?_⟩,?_⟩
  · intro D E g
    exact best D.stop D.len E.stop E.len (live_iff_separated.mp g)
  intro D E g
  exact late D.stop D.len E.stop E.len ⟨g.freqA,g.freqC,g.posA,g.posC,
    g.endA,g.endC,g.hardA,g.hardC,g.apart⟩

lemma span_iff_passage : LiveSpan w A C x y ↔ Passage w A.stop A.len C.stop C.len x y := by
  constructor
  · intro h
    exact ⟨h.1.later,h.1.hit,h.1.first,h.1.fromA,h.2⟩
  rintro ⟨p,q,r,s,t⟩
  exact ⟨⟨⟨p,q,r⟩,s⟩,t⟩

private def LiveRowSpec (w : Line) (A C : Marker) (R : Row) :=
  R.text = w ∧ R.len = A.len ∧ Longest w A.stop A.len C.stop C.len R.a R.c

lemma liveRow_spec : LiveRow w A C R ↔ LiveRowSpec w A C R := by
  constructor
  · rintro ⟨a,b,h,best,rfl⟩
    exact ⟨rfl,rfl,span_iff_passage.mp h,fun u v g => best u v (span_iff_passage.mpr g)⟩
  rintro ⟨txt,len,h,best⟩
  refine ⟨R.a,R.c,span_iff_passage.mpr h,fun u v g => best u v (span_iff_passage.mp g),?_⟩
  rw [← txt,← len]

end Coordinates

end EventualMaximality
end

section
section CompareReturns
variable {w : Line} {A : Marker} {a b c d i j p B M : ℤ}

private structure ForkAt (w : Line) (A : Marker) (a b c d j : ℤ) : Prop where
  left : ReturnTo w A a b
  right : ReturnTo w A c d
  nn : 0 ≤ j
  bound : a+j < b
  before : c+j < d
  common : Block w w a c j
  high : w (a+j) = 3
  low : w (c+j) = 2

private def ForkAtSpec (w : Line) (A : Marker) (a b c d j : ℤ) : Prop :=
  (ReturnToSpec w A a b) ∧
  (ReturnToSpec w A c d) ∧
  (0 ≤ j) ∧
  (a+j < b) ∧
  (c+j < d) ∧
  (Block w w a c j) ∧
  (w (a+j) = 3) ∧
  (w (c+j) = 2)

lemma ForkAt.iff_spec (w : Line) (A : Marker) (a b c d j : ℤ) :
    ForkAt w A a b c d j ↔ ForkAtSpec w A a b c d j := by
  unfold ForkAtSpec
  simp only [← ReturnTo.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩

private def SameReturn (w : Line) (a b c d : ℤ) := b-a = d-c ∧ Block w w a c (b-a)
lemma SameReturn.flip (e : SameReturn w a b c d) : SameReturn w c d a b :=
  ⟨e.1.symm,by rw [← e.1]; exact e.2.flip⟩
lemma ReturnTo.mismatch (v : ReturnTo w A a b) (u : ReturnTo w A c d) (h : HardEnd w A)
    (ne : ¬ SameReturn w a b c d) :
    ∃ j, 0 ≤ j ∧ a+j < b ∧ c+j < d ∧ Block w w a c j ∧ w (a+j) ≠ w (c+j) := by
  classical
  have ex : ∃ n : ℕ, a+n < b ∧ c+n < d ∧ w (a+n) ≠ w (c+n) := by
    by_contra! bad
    have matchBoth : Block w w a c (min (b-a) (d-c)) := by
      intro i lo hi
      have := bad i.toNat (by omega) (by omega)
      rwa [Int.toNat_of_nonneg lo] at this
    apply ne
    rcases le_total (b-a) (d-c) with le|le
    · rw [min_eq_left le] at matchBoth
      exact ⟨v.prefix_free u h le matchBoth,matchBoth⟩
    rw [min_eq_right le] at matchBoth
    exact SameReturn.flip ⟨u.prefix_free v h le matchBoth.flip,matchBoth.flip⟩
  obtain ⟨s,t,e⟩ := Nat.find_spec ex
  refine ⟨_,by omega,s,t,?_,e⟩
  intro i l r
  by_contra bad
  have := Nat.find_min' ex (m:=i.toNat)
    ⟨by omega,by omega,by rwa [Int.toNat_of_nonneg l]⟩
  omega
lemma HardEnd.prepend (h : HardEnd w A) (u : A.ends w a) (v : A.ends w c)
    (copy : Block w w a c j) : Block w w (a-1) (c-1) (j+1) := by
  intro i l r
  by_cases zero : i = 0
  · rw [zero,add_zero,add_zero,u.low h,v.low h]
  rw [show a-1+i = a+(i-1) by omega,show c-1+i = c+(i-1) by omega]
  exact copy _ (by omega) (by omega)
lemma Actual.fork (v : Actual w B M) (h : HardEnd w A) (u : ReturnTo w A a b)
    (r : ReturnTo w A c d) (late : 4*B ≤ a) (early : 4*B ≤ c)
    (ne : ¬ SameReturn w a b c d) :
    ∃ j, ForkAt w A a b c d j ∨ ForkAt w A c d a b j := by
  obtain ⟨j,l,s,t,e,diff⟩ := u.mismatch r h ne
  have := v.bp
  have low := (v.law (a+j) (by omega)).bounds
  have low' := (v.law (c+j) (by omega)).bounds
  have f := h.prepend u.start r.start e
  have g := v.predict (L:=2*B) le_rfl 0
  have x := g.high _ _ _ (by omega) (by omega) (u.start.low h) (by omega) f
  have y := g.high _ _ _ (by omega) (by omega) (r.start.low h) (by omega) f.flip
  rw [show a-1+(j+1) = a+j by omega,show c-1+(j+1) = c+j by omega] at x y
  by_cases val : w (a+j) = 3
  · exact ⟨j,Or.inl ⟨u,r,l,s,t,e,val,by omega⟩⟩
  exact ⟨j,Or.inr ⟨r,u,l,t,s,e.flip,by omega,by omega⟩⟩
lemma ForkAt.join (u : ForkAt w A a b c d j) :
    Tail w w (a+j) (c+j) (A.len+j) := by
  intro i lo hi
  rw [add_assoc,add_assoc]
  by_cases pos : 0 ≤ j+i
  · exact u.common _ pos (by omega)
  exact u.left.start.same u.right.start _ (by omega) (by omega)
lemma ForkAt.reaches (u : ForkAt w A a b c d j) (v : Actual w B M) (r : A.recurs w)
    (late : 4*B ≤ c) (cube : CuAt w (a+j) p) : A.len+j < 3*p := by
  have := v.bp
  have := u.nn
  have pos : 0 < A.len ∨ A.len ≤ 0 := lt_or_ge _ _
  by_contra! bad
  have room : A.len ≤ c := by
    rcases pos with hp|nonpos
    · exact r.in_history v.toHistory u.right.start hp
    omega
  have := v.force _ _ (by omega) (by omega) (u.join.cube cube bad)
  have := u.low
  omega
lemma ForkAt.long (u : ForkAt w A a b c d j)
    (cube : CuAt w (a+j) p) (le : A.len+j < 3*p) : j < p := by
  by_contra! small
  have pos := cube.1
  have atLater : A.ends w (a+p) := by
    intro i l r
    rw [u.left.start _ l r,show a+p+i = a+i+p by omega]
    exact cube.2 _ (by omega) (by omega)
  have := u.left.first _ (by omega) atLater
  have := u.bound
  omega
end CompareReturns
end

section
section PaymentAtAChoice
variable {w : Line} {A : Marker} {a b c d j p s f B M K : ℤ}

private structure ReturnPayment (w : Line) (A : Marker) (a b j p s f B : ℤ) : Prop where
  target : ReturnTo w A a b
  witness : LeastCu w (a+j) p
  copied : ReturnTo w A (a-p) f
  fork : ForkAt w A a b (a-p) f s
  start : 0 ≤ a+s-3*p
  shift : j ≤ s
  early : s < j+B
  inside : s < p
  gap : NoTwo w (a+j) (a+s+1)
  endpoint : ExitAt w (a+s) p

private def ReturnPaymentSpec (w : Line) (A : Marker) (a b j p s f B : ℤ) : Prop :=
  (ReturnToSpec w A a b) ∧
  (LeastCu w (a+j) p) ∧
  (ReturnToSpec w A (a-p) f) ∧
  (ForkAtSpec w A a b (a-p) f s) ∧
  (0 ≤ a+s-3*p) ∧
  (j ≤ s) ∧
  (s < j+B) ∧
  (s < p) ∧
  (NoTwo w (a+j) (a+s+1)) ∧
  (ExitAtSpec w (a+s) p)

lemma ReturnPayment.iff_spec (w : Line) (A : Marker) (a b j p s f B : ℤ) :
    ReturnPayment w A a b j p s f B ↔ ReturnPaymentSpec w A a b j p s f B := by
  unfold ReturnPaymentSpec
  simp only [← ReturnTo.iff_spec, ← ForkAt.iff_spec, ← ExitAt.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩

lemma ReturnPayment.period (h : ReturnPayment w A a b j p s f B) (g : HardEnd w A) :
    A.len ≤ p := by
  have := h.endpoint.least.1.1
  have := g.distance h.copied.start h.target.start (by omega)
  omega
lemma ReturnPayment.copy (h : ReturnPayment w A a b j p s f B) :
    Tail w w (a-p) a (2*p-s) := by
  have e := h.endpoint.least.1.2.tail (i:=a-p) (h:=2*p-s)
    (by omega) (by have := h.fork.nn; omega)
  rwa [sub_add_cancel] at e

theorem ForkAt.pay (u : ForkAt w A a b c d j) (v : Actual w B M)
    (g : HardEnd w A) (r : A.recurs w) (late : 4*B ≤ a) (also : 4*B ≤ c) :
    ∃ p s f, ReturnPayment w A a b j p s f B := by
  have bp := v.bp
  have nn := u.nn
  have finish := u.bound
  obtain ⟨p,fit,cu⟩ := v.least (by omega) u.high
  have pp := cu.1.1
  have reaches := u.reaches v r also cu.1
  have lt := u.long cu.1 reaches
  have low := u.left.start.low g
  have sq := cu.1.square (a:=a) (by omega) (by omega)
  obtain ⟨le,back⟩ := u.left.start.square g sq
  obtain ⟨f,next⟩ := r.next (a-p)
  have ret : ReturnTo w A (a-p) f := ⟨next,back⟩
  obtain ⟨K,l,h,small,gap,run⟩ := v.align (by omega) fit cu.1
    ⟨a-1,by omega,by omega,low⟩
  have stop : K < b-1 := by
    by_contra! bad
    exact gap (b-1) (by omega) (by omega) (u.left.hit.low g)
  have short : K < a+p := by
    by_contra! bad
    have copy := run.least.1.2 (a-1) (by omega) (by omega)
    exact gap (a-1+p) (by omega) (by omega) (copy.symm.trans low)
  have inside : K-p < f := by
    by_contra! bad
    have room := ret.span g
    have pos := g.pos
    have hit : A.ends w (f+p) := by
      intro i lo hi
      rw [next.hit _ lo hi,show f+p+i = f+i+p by omega]
      exact run.least.1.2 _ (by omega) (by omega)
    have := u.left.first _ (by omega) hit
    omega
  have common : Block w w a (a-p) (K-a) := by
    intro i lo hi
    have e := run.least.1.2 (a-p+i) (by omega) (by omega)
    rwa [show a-p+i+p = a+i by omega,eq_comm] at e
  have e : a+(K-a) = K := by omega
  have f' : a-p+(K-a) = K-p := by omega
  refine ⟨p,K-a,f,u.left,cu,ret,⟨u.left,ret,by omega,by omega,by omega,
    common,by rw [e,run.three],by rw [f',run.two]⟩,by omega,by omega,by omega,
    by omega,?_,?_⟩
  · rwa [e]
  rwa [e]

theorem Actual.late_payments (v : Actual w B M) (L : ℤ) :
    ∃ N, 4*B ≤ N ∧ ∀ (A : Marker) (a b c d j : ℤ), N ≤ a → 4*B ≤ c →
      HardEnd w A → A.recurs w → ForkAt w A a b c d j →
        ∃ p s f, ReturnPayment w A a b j p s f B ∧ L < a+s-3*p := by
  obtain ⟨T,_,bound⟩ := v.initial_cubes L.toNat
  refine ⟨max (4*B) (L+3*T+1),by omega,?_⟩
  intro H a b c d j late other h r u
  obtain ⟨p,s,f,e⟩ := u.pay v h r (by omega) other
  refine ⟨p,s,f,e,?_⟩
  by_contra! bad
  have := bound _ p e.start (by omega) (by rw [sub_add_cancel]; exact e.endpoint.least.1)
  have := e.fork.nn
  omega
end PaymentAtAChoice
end

namespace F1
namespace EventWidth
variable {α : Type} {x : ℕ → α} {f : ℕ → ℕ} {N : ℕ}
private def PastEq (x : ℕ → α) (a b k : ℕ) : Prop :=
  ∀ i < k, x (a-(i+1)) = x (b-(i+1))
end EventWidth
end F1

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {a b c d t B M L j : ℤ}

/- An isolated marker and the sequence of return lengths -/

private structure Layout (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ) : Prop where
  actual : Actual w B M
  best : StrongPair w A C
  ab : LiveRow w A C R
  ba : LiveRow w C A S
  alone : ¬ S.repeats
  start : 4 * B ≤ L
  live : ∀ t, L ≤ t → ∀ d, d ≤ B → (Marker.mk t d).recurs w

private def LayoutSpec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ) : Prop :=
  (Admissible w B M) ∧
  (StrongPairSpec w A C) ∧
  (LiveRowSpec w A C R) ∧
  (LiveRowSpec w C A S) ∧
  (¬ S.repeats) ∧
  (4 * B ≤ L) ∧
  (∀ t, L ≤ t → ∀ d, d ≤ B → (Marker.mk t d).recurs w)

lemma Layout.iff_spec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ) :
    Layout w A C R S B M L ↔ LayoutSpec w A C R S B M L := by
  unfold LayoutSpec
  simp only [← actual_spec, ← strongPair_spec, ← liveRow_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6,h7⟩

namespace Layout
variable (h : Layout w A C R S B M L)
include h
lemma liveAC (u : UntilEnd w A C a b) (l : L ≤ a) : LiveSpan w A C a b :=
  ⟨u,h.live b (l.trans u.later.le) _
    (u.short h.actual.toHistory h.best.toEndPair h.best.oftenA).le⟩
lemma liveCA (u : UntilEnd w C A a b) (l : L ≤ a) : LiveSpan w C A a b :=
  ⟨u,h.live b (l.trans u.later.le) _
    (u.short h.actual.toHistory h.best.toEndPair.flip h.best.oftenC).le⟩
lemma fixed (u : UntilEnd w C A a b) (l : L ≤ a) : b - a = S.span := by
  have e := h.liveCA u l
  have le := h.ba.max e
  have copy := h.best.toBestPair.flip.chain e h.ba.line le
  have hit := (u.transfer h.best.toEndPair.flip copy).fromA
  have lit := h.ba.hit.mpr hit
  by_contra ne
  apply h.alone
  have := u.later
  unfold Row.span at le ne
  refine ⟨S.c - (b - a),by omega,by omega,?_⟩
  rw [h.ba.word]
  exact lit
lemma firstA (e : C.ends w a) (l : L ≤ a) : UntilEnd w C A a (a + S.span) := by
  obtain ⟨b,f⟩ := h.best.oftenA.next a
  have u : UntilEnd w C A a b := ⟨f,e⟩
  have := h.fixed u l
  rwa [show a + S.span = b by omega]
lemma firstText (e : C.ends w a) (f : C.ends w c) (l : L ≤ a) (r : L ≤ c) :
    Block w w a c S.span := by
  have u := h.liveCA (h.firstA e l) l
  have v := h.liveCA (h.firstA f r) r
  have copy := h.best.toBestPair.flip.chain u v (by omega)
  have := h.best.right.pos
  intro i lo hi
  rw [show a + i = a + S.span + (i - S.span) by omega,
    show c + i = c + S.span + (i - S.span) by omega]
  exact copy _ (by omega) (by omega)
lemma rest (u : ReturnTo w C a b) (l : L ≤ a) :
    UntilEnd w A C (a + S.span) b := by
  have f := h.firstA u.start l
  have g := h.firstA u.hit (l.trans u.later.le)
  have lt := u.later
  have mid := f.later
  have short : a + S.span < b := by
    rcases lt_trichotomy (a + S.span) b with ok|eq|bad
    · exact ok
    · have := h.best.apart _ _ f.hit u.hit
      have := h.best.left.pos
      have := h.best.right.pos
      omega
    have := (f.toNextEnd.middle lt.le bad).unique g.toNextEnd
    omega
  exact ⟨u.toNextEnd.middle mid.le short,f.hit⟩
lemma bounds (u : ReturnTo w C a b) (l : L ≤ a) :
    A.len + C.len ≤ b - a ∧ b - a ≤ R.span + S.span ∧ b - a < 2 * B := by
  have p := h.firstA u.start l
  have q := h.rest u l
  have := p.room h.best.toEndPair.flip
  have := q.room h.best.toEndPair
  have := h.ab.max (h.liveAC q (l.trans p.later.le))
  have := p.short h.actual.toHistory h.best.toEndPair.flip h.best.oftenC
  have := q.short h.actual.toHistory h.best.toEndPair h.best.oftenA
  have := h.best.right.pos
  have := h.best.left.pos
  omega
lemma terminal (u : ReturnTo w C a b) (v : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (le : b - a ≤ d - c) :
    Tail w w b d (b - (a + S.span) + A.len) := by
  have x := h.liveAC (h.rest u l) (l.trans (h.firstA u.start l).later.le)
  have y := h.liveAC (h.rest v r) (r.trans (h.firstA v.start r).later.le)
  exact h.best.toBestPair.chain x y (by omega)

theorem same (u : ReturnTo w C a b) (v : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) : SameReturn w a b c d ↔ b - a = d - c := by
  refine ⟨fun e => e.1,fun eq => ⟨eq,?_⟩⟩
  have e := h.terminal u v l r eq.le
  have := h.best.left.pos
  intro i lo hi
  by_cases short : i < S.span
  · exact h.firstText u.start v.start l r _ lo short
  rw [show a + i = b + (a + i - b) by omega,show c + i = d + (a + i - b) by omega]
  exact e _ (by omega) (by omega)
lemma fork (u : ReturnTo w C a b) (v : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (ne : b - a ≠ d - c) :
    ∃ j, S.span ≤ j ∧ (ForkAt w C a b c d j ∨ ForkAt w C c d a b j) := by
  obtain ⟨j,e⟩ := h.actual.fork h.best.right u v (h.start.trans l) (h.start.trans r)
    (fun eq => ne eq.1)
  refine ⟨j,?_,e⟩
  by_contra! bad
  have f := h.firstText u.start v.start l r
  rcases e with x|x
  · have := f _ x.nn bad
    rw [x.high,x.low] at this
    omega
  have := f _ x.nn bad
  rw [x.high,x.low] at this
  omega
private def cut (S : Row) (a : ℤ) := a + S.span - 1
lemma two (e : C.ends w a) (l : L ≤ a) : w (cut S a) = 2 :=
  (h.firstA e l).hit.low h.best.left
lemma nested (u : ReturnTo w C a b) (v : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (le : b - a ≤ d - c) :
    Tail w w (cut S b) (cut S d) (b - a) := by
  have t := h.terminal u v l r le
  have e := h.firstText u.hit v.hit (l.trans u.later.le) (r.trans v.later.le)
  have := h.best.left.pos
  intro i lo hi
  unfold cut
  rw [show b + S.span - 1 + i = b + (S.span - 1 + i) by omega,
    show d + S.span - 1 + i = d + (S.span - 1 + i) by omega]
  by_cases positive : 0 ≤ S.span - 1 + i
  · exact e _ positive (by omega)
  exact t _ (by omega) (by omega)
end Layout
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {a b c d B M L : ℤ}
variable {e : ℕ → ℤ} {i j n p : ℕ}
private def weight (e : ℕ → ℤ) (i : ℕ) := (e (i + 1) - e i).toNat

private structure Stream (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) : Prop where
  layout : Layout w A C R S B M L
  late : ∀ i, L ≤ e i
  step : ∀ i, ReturnTo w C (e i) (e (i + 1))

private def StreamSpec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) : Prop :=
  (LayoutSpec w A C R S B M L) ∧
  (∀ i, L ≤ e i) ∧
  (∀ i, ReturnToSpec w C (e i) (e (i + 1)))

lemma Stream.iff_spec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) :
    Stream w A C R S B M L e ↔ StreamSpec w A C R S B M L e := by
  unfold StreamSpec
  simp only [← Layout.iff_spec, ← ReturnTo.iff_spec]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

namespace Stream
open Layout
variable (h : Stream w A C R S B M L e)
include h
lemma inc : StrictMono e := strictMono_nat_of_lt_succ fun i => (h.step i).later
lemma val (i : ℕ) : (weight e i : ℤ) = e (i + 1) - e i :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (h.step i).later.le)
lemma small (i : ℕ) : (weight e i : ℤ) < 2 * B := by
  rw [h.val]
  exact (h.layout.bounds (h.step i) (h.late i)).2.2
lemma literal (i j : ℕ) :
    SameReturn w (e i) (e (i + 1)) (e j) (e (j + 1)) ↔ weight e i = weight e j := by
  rw [h.layout.same (h.step i) (h.step j) (h.late i) (h.late j)]
  have := h.val i
  have := h.val j
  omega
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {a b c d j t B M L : ℤ}
variable {e : ℕ → ℤ} {i k : ℕ}
namespace Layout
variable (h : Layout w A C R S B M L)
include h
lemma lastA (x : ReturnTo w C a b) (l : L ≤ a) :
    ∃ t, a + S.span ≤ t ∧ t < b ∧ A.ends w t ∧
      ∀ u, t < u → A.ends w u → b ≤ u := by
  classical
  have v := h.rest x l
  have ex : ∃ n : ℕ, a + S.span ≤ b - n ∧ b - n < b ∧ A.ends w (b - n) := by
    have := v.later
    refine ⟨(b - (a + S.span)).toNat,by omega,by omega,?_⟩
    rw [show b - ↑(b - (a + S.span)).toNat = a + S.span by omega]
    exact v.fromA
  obtain ⟨lo,hi,hit⟩ := Nat.find_spec ex
  refine ⟨_,lo,hi,hit,?_⟩
  intro u lu atU
  by_contra! bad
  have := Nat.find_min' ex (m := (b - u).toNat)
    ⟨by omega,by omega,by rwa [show b - ↑(b - u).toNat = u by omega]⟩
  omega

theorem split (x : ReturnTo w C a b) (y : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (lt : b - a < d - c)
    (eq : Block w w a c j) :
    ∃ u, c + j < u ∧ u ≤ d - C.len ∧ A.ends w u := by
  obtain ⟨t,lo,hi,hit,last⟩ := h.lastA x l
  have cp := h.terminal x y l r lt.le
  have new := hit.copy cp (by omega) hi.le
  have := h.best.apart _ _ new y.hit
  have := h.best.left.pos
  have span := (h.firstA x.start l).room h.best.toEndPair.flip
  have len : d - (b - t) ≤ d - C.len := by omega
  refine ⟨_,?_,len,new⟩
  by_contra! bad
  have back := new.copy eq.tail.flip (by omega) bad
  have := last _ (by omega) back
  have := h.best.right.pos
  by_cases large : b ≤ a + j
  · have full : Block w w a c (b - a) := fun i il ir => eq i il (by omega)
    exact lt.ne (x.prefix_free y h.best.right lt.le full)
  omega
lemma different (v : ForkAt w C a b c d j) (l : L ≤ a) (r : L ≤ c) :
    b - a ≠ d - c := by
  intro eq
  have cp := ((h.same v.left v.right l r).mpr eq).2
  have := v.bound
  have lit := cp j v.nn (by omega)
  rw [v.high,v.low] at lit
  omega

theorem clippedHigher (v : ForkAt w C a b c d j) (l : L ≤ a) (r : L ≤ c)
    (clip : d < c + j + C.len) : d - c < b - a := by
  rcases lt_or_gt_of_ne (h.different v l r) with short|long
  · obtain ⟨_,lt,le,_⟩ := h.split v.left v.right l r short v.common
    omega
  exact long
end Layout

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma clippedHigher (v : ForkAt w C (e i) (e (i + 1)) (e k) (e (k + 1)) j)
    (clip : e (k + 1) < e k + j + C.len) : weight e k < weight e i := by
  have := h.layout.clippedHigher v (h.late i) (h.late k) clip
  have := h.val k
  have := h.val i
  omega
end Stream
end Isolated

section
namespace F1Rows
variable {w : Line} {A C D E : Marker} {R S : Row}
variable {B M t x y u a b c d e p q i j N : ℤ}
lemma flipStrong (g : StrongPair w A C) : StrongPair w C A := by
  refine ⟨g.toBestPair.flip,?_⟩
  intro D E s
  have := g.late D E s
  omega
private def piece (A : Marker) (a c : ℤ) : Marker := ⟨c,c-a+A.len⟩
lemma tail_recur (live : D.recurs w) (same : E.ends w D.stop) (le : E.len ≤ D.len) :
    E.recurs w := by
  intro n
  obtain ⟨u,h,g⟩ := live n
  exact ⟨u,h,same.transfer g le⟩
lemma span_inside (h : LiveSpan w A C a c) (lo : a ≤ b) (hi : b < c)
    (e : A.ends w b) : LiveSpan w A C b c :=
  ⟨⟨h.1.middle lo hi,e⟩,
    tail_recur h.2 ((piece A b c).here w) (show c-b+A.len ≤ c-a+A.len by omega)⟩

private structure LateWord (w : Line) (D : Marker) : Prop where
  live : D.recurs w
  pos : 0 < D.len
  low : w (D.stop-1) = 2
  hard : EventuallyHard w D
lemma late_of_hard (h : HardEnd w D) (r : D.recurs w) : LateWord w D :=
  ⟨r,h.pos,h.low,0,fun t _ e => h.hard t e⟩
lemma late_piece (g : EndPair w A C) (u : LiveSpan w A C a c) :
    LateWord w (piece A a c) :=
  late_of_hard ((u.1.clean g).hardEnd g.right) u.2

theorem meet (g : StrongPair w A C) (h : LateWord w D) (k : LateWord w E)
    (big : A.len+C.len < D.len+E.len) (N : ℤ) :
    ∃ x y, N ≤ x ∧ N ≤ y ∧ D.ends w x ∧ E.ends w y ∧ y-E.len < x ∧ x-D.len < y := by
  by_contra no
  refine (not_le_of_gt big) (g.late D E
    ⟨h.live,k.live,h.pos,k.pos,h.low,k.low,h.hard,k.hard,N,?_⟩)
  intro x y lx ly r s
  by_contra! bad
  exact no ⟨x,y,lx,ly,r,s,by omega,by omega⟩
lemma late_clean (h : HardEnd w A) (live : D.recurs w) (le : A.len ≤ D.len)
    (final_ : A.ends w D.stop) (N : ℤ)
    (fits : ∀ t u, N ≤ t → D.ends w t → A.ends w u → u < t → u ≤ t-D.len) :
    LateWord w D := by
  refine ⟨live,h.pos.trans_le le,final_.low h,N,?_⟩
  intro t hi e d sq
  have atT := final_.transfer e le
  obtain ⟨_,prior⟩ := atT.square h sq
  have := sq.1
  have := fits t _ hi e prior (by omega)
  omega

private structure Slice (w : Line) (A C : Marker) (a b c : ℤ) : Prop where
  span : LiveSpan w A C a c
  next : NextEnd w A a b
  internal : b < c
private def fragment (a c : ℤ) : Marker := ⟨c,c-a⟩
end F1Rows
end

namespace F3Trace

private structure Trace (w : Line) (A : Marker) (e : ℕ → ℤ) : Prop where
  step : ∀ i, ReturnTo w A (e i) (e (i+1))

private def TraceSpec (w : Line) (A : Marker) (e : ℕ → ℤ) : Prop :=
  (∀ i, ReturnToSpec w A (e i) (e (i+1)))

lemma Trace.iff_spec (w : Line) (A : Marker) (e : ℕ → ℤ) :
    Trace w A e ↔ TraceSpec w A e := by
  unfold TraceSpec
  simp only [← ReturnTo.iff_spec]
  exact ⟨fun h => h.step,fun h => ⟨h⟩⟩

variable {w : Line} {A : Marker} {e : ℕ → ℤ} {n q r t : ℕ}
  {j p s f B : ℤ}
lemma Trace.strict (h : Trace w A e) : StrictMono e :=
  strictMono_nat_of_lt_succ (fun i => (h.step i).later)
lemma Trace.cover (h : Trace w A e) {x : ℤ} (atX : A.ends w x)
    (lo : e 0 ≤ x) (hi : x ≤ e n) : ∃ i ≤ n, e i = x := by
  induction n with
  | zero => exact ⟨0, le_rfl, le_antisymm lo hi⟩
  | succ n ih =>
    rcases le_or_gt x (e n) with le | lt
    · obtain ⟨i, l, v⟩ := ih le
      exact ⟨i, by omega, v⟩
    exact ⟨n+1, le_rfl, le_antisymm ((h.step n).first x lt atX) hi⟩

private structure Window (w : Line) (A : Marker) (e : ℕ → ℤ) (n : ℕ)
    (j p s f B : ℤ) (q r : ℕ) : Prop where
  trace : Trace w A e
  hard : HardEnd w A
  pay : ReturnPayment w A (e n) (e (n+1)) j p s f B
  late : e 0 < e n+s-3*p
  pos : 0 < q
  le : q ≤ n
  back : e (n-q) = e n-p
  next : f = e (n-q+1)
  clip : (r = 0 ∧ e n-p+s+A.len ≤ f) ∨ (r = 1 ∧ f < e n-p+s+A.len)

private def WindowSpec (w : Line) (A : Marker) (e : ℕ → ℤ) (n : ℕ)
    (j p s f B : ℤ) (q r : ℕ) : Prop :=
  (TraceSpec w A e) ∧
  (HardEndSpec w A) ∧
  (ReturnPaymentSpec w A (e n) (e (n+1)) j p s f B) ∧
  (e 0 < e n+s-3*p) ∧
  (0 < q) ∧
  (q ≤ n) ∧
  (e (n-q) = e n-p) ∧
  (f = e (n-q+1)) ∧
  ((r = 0 ∧ e n-p+s+A.len ≤ f) ∨ (r = 1 ∧ f < e n-p+s+A.len))

lemma Window.iff_spec (w : Line) (A : Marker) (e : ℕ → ℤ) (n : ℕ)
    (j p s f B : ℤ) (q r : ℕ) :
    Window w A e n j p s f B q r ↔ WindowSpec w A e n j p s f B q r := by
  unfold WindowSpec
  simp only [← Trace.iff_spec, ← HardEnd.iff_spec, ← ReturnPayment.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩

lemma Trace.window (h : Trace w A e) (g : HardEnd w A)
    (v : ReturnPayment w A (e n) (e (n+1)) j p s f B)
    (late : e 0 < e n+s-3*p) :
    ∃ q r, Window w A e n j p s f B q r := by
  have := v.inside
  have := v.fork.nn
  obtain ⟨i, il, hi⟩ := h.cover (n := n) v.copied.start (by omega) (by omega)
  have ine : i ≠ n := by
    intro eq
    rw [eq] at hi
    omega
  have after := (h.step i).toNextEnd
  rw [hi] at after
  have en : f = e (i+1) := v.copied.toNextEnd.unique after
  have ix : n-(n-i) = i := by omega
  rcases le_or_gt (e n-p+s+A.len) f with lo | lt
  · exact ⟨n-i, 0, h, g, v, late, by omega, by omega, by rwa [ix],
      by rwa [ix], Or.inl ⟨rfl, lo⟩⟩
  exact ⟨n-i, 1, h, g, v, late, by omega, by omega, by rwa [ix],
    by rwa [ix], Or.inr ⟨rfl, lt⟩⟩
namespace Window
variable (v : Window w A e n j p s f B q r)
include v
lemma small : r ≤ 1 := by
  rcases v.clip with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
lemma rewindStep {i : ℕ} (lt : i < n) (room : e n+s-2*p+A.len ≤ e i) :
    ReturnTo w A (e i-p) (e (i+1)-p) := by
  have il := v.trace.strict (show i < i+1 by omega)
  have ir := v.trace.strict.monotone (show i+1 ≤ n by omega)
  have cp := v.pay.copy
  have move (x : ℤ) (hit : A.ends w x) (lo : e i ≤ x) (hi : x ≤ e n) :
      A.ends w (x-p) := by
    have tr := hit.copy cp.flip (by omega) hi
    rwa [show e n-p-(e n-x) = x-p by omega] at tr
  refine ⟨⟨by omega, move _ (v.trace.step i).hit (by omega) ir, ?_⟩,
    move _ (v.trace.step i).start le_rfl (by omega)⟩
  intro x lo hit
  by_contra! hi
  have tr := hit.copy cp (by omega) (by omega)
  have := (v.trace.step i).first _ (by omega) tr
  omega
lemma rewind {i : ℕ} (hi : i ≤ n) (room : e n+s-2*p+A.len ≤ e i) :
    q ≤ i ∧ e (i-q) = e i-p := by
  have aux (d : ℕ) : ∀ b, n-b = d → b ≤ n → e n+s-2*p+A.len ≤ e b →
      q ≤ b ∧ e (b-q) = e b-p := by
    induction d with
    | zero =>
      intro b diff le _
      rw [show b = n by omega]
      exact ⟨v.le, v.back⟩
    | succ d ih =>
      intro b diff le rb
      have up := v.trace.strict (show b < b+1 by omega)
      obtain ⟨ql, eq⟩ := ih (b+1) (by omega) (by omega) (by omega)
      have ret := v.rewindStep (i := b) (by omega) rb
      have := v.late
      have := v.hard.pos
      have := v.pay.period v.hard
      obtain ⟨k, _, ek⟩ := v.trace.cover (n := b) ret.start (by omega) (by omega)
      have nx := (v.trace.step k).toNextEnd
      rw [ek] at nx
      have ind := v.trace.strict.injective (nx.unique ret.toNextEnd |>.trans eq.symm)
      have sub : b-q = k := by omega
      exact ⟨by omega, by rwa [sub]⟩
  exact aux _ i rfl hi room
lemma firstRoom : e n-p+s+A.len ≤ e (n-q+1+r) := by
  have en := v.next
  rcases v.clip with ⟨rfl, lo⟩ | ⟨rfl, _⟩
  · rw [Nat.add_zero, ← en]
    exact lo
  have := (v.trace.step (n-q+1)).span v.hard
  have := v.pay.fork.before
  omega
lemma room {i : ℕ} (lo : n+1+r ≤ i+2*q) : e n+s-2*p+A.len ≤ e i := by
  have ql := v.le
  by_cases big : n < i+q
  · have := v.trace.strict.monotone (show n-q+1 ≤ i by omega)
    have := v.pay.fork.before
    have := v.pay.period v.hard
    have := v.next
    omega
  have := v.trace.strict.monotone (show n-q+1+r ≤ i+q by omega)
  have := v.firstRoom
  have := v.pay.period v.hard
  have := v.hard.pos
  obtain ⟨_, eq⟩ := v.rewind (i := i+q) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at eq
  omega
lemma fits : 3*q ≤ n+r := by
  by_contra! bad
  have := v.small
  have lo := v.room (i := q) (by omega)
  have eq := (v.rewind v.le lo).2
  rw [Nat.sub_self] at eq
  have := v.late
  have := v.hard.pos
  omega
lemma matched {i : ℕ} (lo : n+1+r ≤ i+3*q) (hi : i+q < n) :
    SameReturn w (e i) (e (i+1)) (e (i+q)) (e (i+q+1)) := by
  have rl := v.room (i := i+q) (by omega)
  have rr := v.room (i := i+q+1) (by omega)
  have l := (v.rewind (by omega) rl).2
  have u := (v.rewind (by omega) rr).2
  rw [Nat.add_sub_cancel] at l
  rw [show i+q+1-q = i+1 by omega] at u
  have := v.trace.strict.monotone (show i+q+1 ≤ n by omega)
  have := v.hard.pos
  refine ⟨by omega, ?_⟩
  intro a al au
  have copy := v.pay.copy (e (i+q)-e n+a) (by omega) (by omega)
  rw [show e n-p+(e (i+q)-e n+a) = e i+a by omega,
    show e n+(e (i+q)-e n+a) = e (i+q)+a by omega] at copy
  exact copy
end Window
end F3Trace

namespace F3Trace

private structure Restored (w : Line) (a b d : ℤ) : Prop where
  pos : 0 < d
  copy : Tail w w a b d
  low : w (b-d) = 2
  maximal : ∀ k, d < k → Tail w w a b k → w (b-k) ≠ 2
variable {w : Line} {A : Marker} {e : ℕ → ℤ} {n q r : ℕ}
  {j p s f B M a b d t x y k : ℤ}
lemma Restored.left (h : Restored w a b d) : w (a-d) = 2 := by
  rw [sub_eq_add_neg, h.copy _ le_rfl (by have := h.pos; omega), ← sub_eq_add_neg]
  exact h.low
lemma Restored.le (h : Restored w a b d) (cp : Tail w w a b k) (lo : w (b-k) = 2) :
    k ≤ d := le_of_not_gt fun lt => h.maximal _ lt cp lo
lemma Restored.unique (h : Restored w a b d) (v : Restored w a b k) : d = k :=
  le_antisymm (v.le h.copy h.low) (h.le v.copy v.low)
lemma restoreBefore (act : Actual w B M) (good : B ≤ t)
    (cp : CuAt w (t+3*p) p) (low : w (t+2*p) = 2)
    (early : t < a) (late : b ≤ t+3*p)
    (step : b = a+p ∨ b = a+2*p) : Restored w a b (a-t) := by
  have pp := cp.1
  have inside (i : ℤ) (l : t ≤ i) (h : i < t+2*p) : w i = w (i+p) :=
    cp.2 _ (by omega) (by omega)
  have turn (i : ℤ) (l : t ≤ i) (h : i < t+p) : w i = w (i+2*p) := by
    rw [inside i l (by omega), inside (i+p) (by omega) (by omega)]
    congr 1
    omega
  have first : w (t+p) = 2 := by
    rw [inside (t+p) (by omega) (by omega), show t+p+p = t+2*p by omega, low]
  have root : w t = 2 := (inside t le_rfl (by omega)).trans first
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i il ih
    rcases step with eq | eq
    · rw [show b+i = a+i+p by omega]
      exact inside _ (by omega) (by omega)
    rw [show b+i = a+i+2*p by omega]
    exact turn _ (by omega) (by omega)
  · rcases step with eq | eq
    · rwa [show b-(a-t) = t+p by omega]
    rwa [show b-(a-t) = t+2*p by omega]
  intro m longer more earlier
  let u := max (a-m) (t-p)
  have ue : u = max (a-m) (t-p) := rfl
  have ul : t-p ≤ u := by omega
  have uh : u < t := by omega
  have added (i : ℤ) (l : u ≤ i) (h : i < t) : w i = w (i+p) := by
    have e := more (i-a) (by omega) (by omega)
    rw [show a+(i-a) = i by omega] at e
    rcases step with eq | eq
    · rwa [show b+(i-a) = i+p by omega] at e
    have mid := inside (i+p) (by omega) (by omega)
    rw [show b+(i-a) = i+p+p by omega] at e
    exact e.trans mid.symm
  have atU : w u = 2 := by
    by_cases le : t-p ≤ a-m
    · rw [show u = a + -m by omega, more _ le_rfl (by omega), ← sub_eq_add_neg, earlier]
    rw [added u le_rfl uh, show u+p = t by omega, root]
  have nn : 0 ≤ u := by
    by_contra! neg
    rw [act.pad _ neg] at atU
    omega
  have move : CuAt w (u+3*p) p := by
    refine ⟨pp, ?_⟩
    intro i il ih
    rcases lt_or_ge i t with lt | le
    · exact added _ (by omega) lt
    exact inside _ le (by omega)
  have bottom : w (u+3*p) = 2 := by
    have agree := turn (u+p) (by omega) (by omega)
    rw [show u+3*p = u+p+2*p by omega, ← agree, ← added u le_rfl uh, atU]
  have := act.force _ _ (by omega) (by omega) move
  omega
namespace Window
variable (v : Window w A e n j p s f B q r)
include v
lemma source (full : 1+r ≤ q) :
    e (n+1+r-3*q) = e (n-q+1+r)-2*p := by
  have ql := v.le
  have room := v.firstRoom
  have := v.pay.period v.hard
  have := v.hard.pos
  obtain ⟨_, fst⟩ := v.rewind (i := n-q+1+r) (by omega) (by omega)
  obtain ⟨_, snd⟩ := v.rewind (i := n-q+1+r-q) (by omega) (by omega)
  rw [show n+1+r-3*q = n-q+1+r-q-q by omega, snd, fst]
  omega
lemma complete (c : r = 0) : e (n+1-3*q) = f-2*p := by
  have eq := v.source (by have := v.pos; omega)
  rw [c, Nat.add_zero, Nat.add_zero, ← v.next] at eq
  exact eq
lemma partialEnd (c : r = 1) (big : 2 ≤ q) :
    e (n+2-3*q) = e (n-q+2)-2*p := by
  have eq := v.source (by omega)
  rw [c] at eq
  exact eq
lemma restore (act : Actual w B M) (good : B ≤ e 0) :
    Restored w (e (n+1+r-3*q)) (e (min n (n-q+1+r)))
      (e (n+1+r-3*q) - (e n+s-3*p)) := by
  have ql := v.le
  have qpos := v.pos
  have rs := v.small
  have late := v.late
  have nn := v.pay.fork.nn
  have before := v.pay.inside
  have hs := v.hard.pos
  have copy := v.pay.endpoint.least.1
  have low := v.pay.fork.low
  apply restoreBefore (t := e n+s-3*p) act (by omega)
    (p := p) (by rwa [sub_add_cancel]) (by
      rw [show e n+s-3*p+2*p = e n-p+s by omega]
      exact low)
  · rcases le_or_gt (1+r) q with le | gt
    · have := v.source le
      have := v.firstRoom
      omega
    rw [show n+1+r-3*q = n-q by omega, v.back]
    omega
  · have := v.trace.strict.monotone (show min n (n-q+1+r) ≤ n from min_le_left _ _)
    omega
  rcases le_or_gt (1+r) q with le | gt
  · have := v.source le
    rw [min_eq_right (show n-q+1+r ≤ n by omega)]
    exact Or.inr (by omega)
  rw [min_eq_left (show n ≤ n-q+1+r by omega), show n+1+r-3*q = n-q by omega, v.back]
  exact Or.inl (by omega)
lemma restoreC (act : Actual w B M) (good : B ≤ e 0) (c : r = 0) :
    Restored w (e (n+1-3*q)) f (f-(e n-p+s)) := by
  have := v.le
  have := v.pos
  have h := v.restore act good
  rw [c, Nat.add_zero, Nat.add_zero, min_eq_right (by omega), ← v.next] at h
  rwa [show e (n+1-3*q) - (e n+s-3*p) = f-(e n-p+s)
    by have := v.complete c; omega] at h
lemma restoreP (act : Actual w B M) (good : B ≤ e 0) (c : r = 1) (big : 2 ≤ q) :
    Restored w (e (n+2-3*q)) (e (n-q+2)) (e (n-q+2)-(e n-p+s)) := by
  have := v.le
  have h := v.restore act good
  rw [c, min_eq_right (show n-q+1+1 ≤ n by omega)] at h
  change Restored w (e (n+2-3*q)) (e (n-q+2)) (e (n+2-3*q)-(e n+s-3*p)) at h
  rwa [show e (n+2-3*q) - (e n+s-3*p) = e (n-q+2)-(e n-p+s)
    by have := v.partialEnd c big; omega] at h
lemma restoreOne (act : Actual w B M) (good : B ≤ e 0) (c : r = 1) (one : q = 1) :
    Restored w (e (n-1)) (e n) (2*p-s) := by
  have := v.le
  have h := v.restore act good
  rw [min_eq_left (show n ≤ n-q+1+r by omega), show n+1+r-3*q = n-1 by omega] at h
  have eq := v.back
  rw [one] at eq
  rwa [show e (n-1) - (e n+s-3*p) = 2*p-s by omega] at h
end Window
end F3Trace

namespace Isolated
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {a b c d f g t u k m B M L : ℤ}

theorem preceded (v : Actual w B M) (h : StrongPair w A C)
    (live : ∀ t, L ≤ t → ∀ d, d ≤ B → (Marker.mk t d).recurs w)
    (atA : A.ends w a) (late : L ≤ a) : w (a - A.len - 1) = 2 := by
  let D := Marker.mk a (A.len + 1)
  have pos := h.left.pos
  have size := h.oftenA.short v.toHistory h.left
  have freq : D.recurs w := live a late (A.len+1) (by omega)
  have ext (x : ℤ) (cp : D.ends w x) : w (a - A.len - 1) = w (x - A.len - 1) := by
    change Tail w w a x (A.len + 1) at cp
    have eq := cp (-(A.len + 1)) le_rfl (by omega)
    rwa [show a + -(A.len + 1) = a - A.len - 1 by omega,
      show x + -(A.len + 1) = x - A.len - 1 by omega] at eq
  by_contra bad
  have clean : LateWord w D := by
    apply late_clean h.left freq (show A.len ≤ A.len + 1 by omega) atA L
    intro x y _ cp hit lt
    change y ≤ x - (A.len + 1)
    have := h.left.distance hit (atA.transfer cp (show A.len ≤ A.len + 1 by omega)) lt
    by_contra! close
    apply bad
    rw [ext x cp,show x - A.len - 1 = y - 1 by omega,hit.low h.left]
  obtain ⟨x,y,_,_,cp,hit,lo,hi⟩ :=
    meet h clean (late_of_hard h.right h.oftenC)
      (show A.len + C.len < A.len + 1 + C.len by omega) L
  change x - (A.len + 1) < y at hi
  have := h.apart x y (atA.transfer cp (show A.len ≤ A.len + 1 by omega)) hit
  apply bad
  rw [ext x cp,show x - A.len - 1 = y - 1 by omega,hit.low h.right]
lemma joinLeft (s : Tail w w b d k)
    (old : Tail w w a c m) (same : b - a = d - c) (fit : b - a ≤ k)
    (lo : w (a - m - 1) = 2) (hi : w (c - m - 1) = 2) :
    Tail w w b d (b - a + m + 1) := by
  intro n lower upper
  by_cases last : a ≤ b + n
  · exact s n (by omega) upper
  by_cases edge : b + n = a - m - 1
  · rw [edge,show d + n = c - m - 1 by omega,lo,hi]
  have cp := old (b - a + n) (by omega) (by omega)
  rwa [show a + (b - a + n) = b + n by omega,
    show c + (b - a + n) = d + n by omega] at cp
namespace Layout
variable (h : Layout w A C R S B M L)
include h
lemma noLonger (x : ReturnTo w C a b) (y : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (lt : b - a < d - c)
    (cp : Tail w w d b (d - (c + S.span) + A.len)) : False := by
  have v := h.rest y r
  have le := (v.clean h.best.toEndPair).2.2 a b cp x.start x.later
  change a ≤ b - (d - (c + S.span) + A.len) at le
  have := h.best.left.pos
  have := (h.firstA x.start l).first _ (by omega) (v.transfer h.best.toEndPair cp).fromA
  omega
lemma equalRoom (x : ReturnTo w C a b) (y : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (eq : b - a = d - c)
    (z : Restored w b d k) : d - c + C.len + 1 ≤ k := by
  have cp := ((h.same x y l r).mpr eq).2.tail
  rw [show a + (b - a) = b by omega,show c + (b - a) = d by omega] at cp
  have pa := preceded h.actual (flipStrong h.best) h.live x.start l
  have pc := preceded h.actual (flipStrong h.best) h.live y.start r
  have joined := joinLeft cp (x.start.same y.start) eq le_rfl pa pc
  rw [eq] at joined
  exact z.le joined (by rwa [show d - (d - c + C.len + 1) = c - C.len - 1 by omega])

theorem slot (x : ReturnTo w C a b) (y : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (lt : b - a < d - c)
    (z : Restored w b d k) :
    b - (a + S.span) + A.len < k ∧ k < d - (c + S.span) + A.len := by
  have t := h.terminal x y l r lt.le
  have f := h.firstA x.start l
  have u := (h.rest x l).transfer h.best.toEndPair t
  have pc := preceded h.actual h.best h.live f.hit (l.trans f.later.le)
  have span := f.later
  have pd := preceded h.actual h.best h.live u.fromA (by omega)
  have pos := h.best.left.pos
  have long := joinLeft t (f.hit.same u.fromA) (by omega) (by omega) pc pd
  constructor
  · have := z.le long (by
      rwa [show d - (b - (a + S.span) + A.len + 1) =
        d - (b - (a + S.span)) - A.len - 1 by omega])
    omega
  by_contra! bad
  exact h.noLonger x y l r lt (z.copy.flip.sub bad)
end Layout
end Isolated

namespace F3Trace
variable {α : Type*} {x : ℕ → α} {w : Line} {A : Marker} {e : ℕ → ℤ}
  {i j q r u n : ℕ} {B M a b c d p s f l : ℤ}

private structure Coding (w : Line) (A : Marker) (e : ℕ → ℤ) (x : ℕ → α) : Prop
    extends Trace w A e where
  hard : HardEnd w A
  code : ∀ i j, x i = x j ↔ SameReturn w (e i) (e (i+1)) (e j) (e (j+1))
private def Trail (x : ℕ → α) (u q : ℕ) : Prop :=
  ∀ i, u < i → i+q < u+3*q → x i = x (i+q)
lemma Window.trail (v : Window w A e n l p s f B q r)
    (h : Coding w A e x) (full : r = 0) (atU : u+3*q = n) : Trail x u q := by
  intro i il ih
  exact (h.code _ _).mpr (v.matched (by omega) (by omega))
lemma Window.fork (v : Window w A e n l p s f B q r) :
    ForkAt w A (e n) (e (n+1)) (e (n-q)) (e (n-q+1)) s := by
  rw [v.back, ← v.next]
  exact v.pay.fork
lemma Coding.travel (h : Coding w A e x) (le : i ≤ j)
    (hist : ∀ k, i ≤ k → k < j → x k = x (k+q))
    (start : e (i+q) = e i+p) :
    e (j+q) = e j+p ∧ ∀ y, e i ≤ y → y < e j → w y = w (y+p) := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    exact ⟨start, fun y yl yr => by omega⟩
  | succ j ih =>
    rcases eq_or_lt_of_le le with eq | lt
    · subst i
      exact ⟨start, fun y yl yr => by omega⟩
    obtain ⟨eq, cp⟩ := ih (by omega) (fun k kl kr => hist k kl (by omega))
    obtain ⟨len, blk⟩ := (h.code _ _).mp (hist j (by omega) (by omega))
    rw [show j.succ+q = j+q+1 by omega]
    refine ⟨by omega, ?_⟩
    intro y yl yr
    rcases lt_or_ge y (e j) with left | right
    · exact cp y yl left
    have m := blk (y-e j) (by omega) (by omega)
    rwa [show e j+(y-e j) = y by omega, show e (j+q)+(y-e j) = y+p by omega] at m
lemma buildCube (pos : 0 < p) (ab : b = a+p) (cd : d = c+p)
    (body : ∀ y, a ≤ y → y < c → w y = w (y+p))
    (left : Tail w w a b (b-(c-p)-s))
    (right : Block w w c d s) : CuAt w (d+s) p := by
  refine ⟨pos, ?_⟩
  intro i lo hi
  rcases lt_or_ge i a with lt | ge
  · have cp := left (i-a) (by omega) (by omega)
    rwa [show a+(i-a) = i by omega, show b+(i-a) = i+p by omega] at cp
  rcases lt_or_ge i c with lt | ge'
  · exact body _ ge lt
  have cp := right (i-c) (by omega) (by omega)
  rwa [show c+(i-c) = i by omega, show d+(i-c) = i+p by omega] at cp
lemma Coding.force (h : Coding w A e x) (act : Actual w B M)
    (good : B ≤ e 0) (lag : -1 ≤ s) (pos : 0 < q) (path : Trail x u q)
    (left : Tail w w (e (u+1)) (e (u+q+1)) (e (u+q+1)-e (u+q)-s))
    (right : Block w w (e (u+2*q)) (e (u+3*q)) s)
    (enough : e (u+q+1)-e (u+q)-s ≤ e (u+1)) :
    3 ≤ w (e (u+3*q)+s) := by
  let p := e (u+q+1)-e (u+1)
  have top : e (u+q+1) = e (u+1)+p := by dsimp [p]; omega
  have pp : 0 < p := by
    have := h.strict (show u+1 < u+q+1 by omega)
    omega
  have start : e (u+1+q) = e (u+1)+p := by rwa [show u+1+q = u+q+1 by omega]
  have mid := (h.travel (j := u+q) (by omega)
    (fun k kl kr => path k (by omega) (by omega)) start).1
  rw [show u+q+q = u+2*q by omega] at mid
  obtain ⟨last, body⟩ := h.travel (j := u+2*q) (by omega)
    (fun k kl kr => path k (by omega) (by omega)) start
  rw [show u+2*q+q = u+3*q by omega] at last
  have cube := buildCube pp top last body (s := s)
    (by rwa [show e (u+2*q)-p = e (u+q) by omega]) right
  have fit : 3*p ≤ e (u+3*q)+s := by omega
  have := h.strict (show 0 < u+3*q by omega)
  exact act.force _ _ (by omega) (by omega) cube
lemma Coding.leading (h : Coding w A e x) (same : x i = x j) :
    Tail w w (e (i+1)) (e (j+1)) (e (j+1)-e j+1) := by
  obtain ⟨le, cp⟩ := (h.code _ _).mp same
  intro a lo hi
  by_cases top : a = -(e (j+1)-e j+1)
  · rw [show e (i+1)+a = e i-1 by omega, show e (j+1)+a = e j-1 by omega,
      (h.step i).start.low h.hard, (h.step j).start.low h.hard]
  have b := cp (e (i+1)-e i+a) (by omega) (by omega)
  rwa [show e i+(e (i+1)-e i+a) = e (i+1)+a by omega,
    show e j+(e (i+1)-e i+a) = e (j+1)+a by omega] at b
lemma Coding.noCube (h : Coding w A e x) (act : Actual w B M)
    (good : B ≤ e 0) (u q : ℕ) (pos : 0 < q)
    (copy : ∀ i, i < 2*q → x (u+i) = x (u+i+q)) : False := by
  have path : Trail x u q := by
    intro i il ih
    have eq := copy (i-u) (by omega)
    rwa [show u+(i-u) = i by omega] at eq
  have same : x u = x (u+q) := by simpa using copy 0 (by omega)
  have le := ((h.code _ _).mp same).1
  have := h.strict.monotone (show 0 ≤ u by omega)
  have := act.bp
  have high := h.force act good (s := -1) le_rfl pos path
    (by rw [sub_neg_eq_add]; exact h.leading same)
    (by intro i lo hi; omega) (by omega)
  rw [← sub_eq_add_neg, (h.step (u+3*q)).start.low h.hard] at high
  omega
end F3Trace

namespace CurlingComb
variable {α : Type*} {f : ℕ → α} {N p q x z v g n l : ℕ}

/- How much of a repeated block is visible at a least continuation -/

private def HasStep (f : ℕ → α) (N p : ℕ) : Prop :=
  ∀ i, i + p < N → f i = f (i + p)
private def NoCube (f : ℕ → α) (N : ℕ) : Prop :=
  ∀ a p, 0 < p → a + 3 * p ≤ N →
    (∀ i, a ≤ i → i < a + 2 * p → f i = f (i + p)) → False
end CurlingComb

namespace CurlingLeast
variable {α : Type*} {f : ℕ → α} {r : α → α → Prop} {a t n p b : ℕ}
private def Least (f : ℕ → α) (r : α → α → Prop) (t n : ℕ) : Prop :=
  ∀ i, n ≤ i → i < t →
    (∀ k, k < n → f (t - 1 - k) = f (i - 1 - k)) → ¬ r (f i) (f t)

private structure Test (f : ℕ → α) (r : α → α → Prop) (t p b : ℕ) : Prop where
  pos : 0 < p
  fits : 3 * p ≤ t + b
  before : p ≤ t
  smaller : r (f (t - p)) (f t)
  periodic : ∀ i, t + b ≤ i + 2 * p → i < t → f i = f (i - p)

theorem Test.bound (h : Test f r t p b) (m : Least f r t n) :
    2 * p < n + b := by
  have hp := h.pos
  have fit := h.fits
  have room := h.before
  by_contra! le
  refine m (t - p) (by omega) (by omega) ?_ h.smaller
  intro k hk
  exact (h.periodic (t - 1 - k) (by omega) (by omega)).trans
    (congrArg f (by omega))
end CurlingLeast

namespace CurlingCycle
variable {α : Type*} {d : ℕ → α} {m : α} {n h p r : ℕ}

private structure Test (d : ℕ → α) (n p r : ℕ) : Prop where
  tag : r ≤ 1
  long : 2 ≤ p
  fits : 2 * p ≤ n + r
  copies : ∀ i, n + 1 + r ≤ i + 3 * p → i + p < n → d i = d (i + p)

theorem Test.one_turn (t : Test d n p r) (sz : 3 ≤ h) (stop : n ≤ 3 * h)
    (div : h ∣ p) : p = h := by
  obtain ⟨k, hk⟩ := div
  have long := t.long
  have fits := t.fits
  have tag := t.tag
  by_cases k0 : k = 0
  · rw [k0, Nat.mul_zero] at hk
    omega
  by_cases k1 : k = 1
  · rw [k1, Nat.mul_one] at hk
    exact hk
  have bound := Nat.mul_le_mul_left h (show 2 ≤ k by omega)
  omega
end CurlingCycle

namespace CurlingRotation
open CurlingComb
variable {α : Type*} {f : ℕ → α} {b : ℕ → ℕ} {a n d p N : ℕ}
private def Loop (f : ℕ → α) (d : ℕ) : Prop :=
  ∀ i, f (i + d) = f i
private def Agree (f : ℕ → α) (p n : ℕ) : Prop :=
  ∀ i, i < n → f i = f (i + p)
private def tally (b : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => tally b s j + b (s + j)

theorem tally_move (b : ℕ → ℕ) (s n : ℕ) :
    tally b (s + 1) n + b s = tally b s n + b (s + n) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally]
    rw [show s + 1 + n = s + (n + 1) by omega]
    omega

theorem Loop.tally_eq (h : Loop b d) (s : ℕ) :
    tally b s d = tally b 0 d := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have eq := tally_move b s d
    rw [h s] at eq
    omega

theorem Agree.tally_eq (h : Agree b p n) :
    tally b 0 n = tally b p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have pre : Agree b p n := fun i hi => h i (by omega)
    have eq := ih pre
    have last := h n (by omega)
    simp only [tally, Nat.zero_add, eq, last]
    rw [Nat.add_comm p n]

theorem Loop.last (h : Loop b (n + 1)) (eq : Agree b p n) :
    b n = b (n + p) := by
  have sums := h.tally_eq p
  have pre := eq.tally_eq
  simp only [tally, Nat.zero_add] at sums
  rw [Nat.add_comm p n] at sums
  omega

theorem Loop.last_two (h : Loop b (n + 2)) (eq : Agree b p n) :
    b n + b (n + 1) = b (n + p) + b (n + 1 + p) := by
  have sums := h.tally_eq p
  have pre := eq.tally_eq
  simp only [tally, Nat.zero_add] at sums
  rw [Nat.add_comm p n, Nat.add_comm p (n + 1)] at sums
  omega

theorem Loop.all (h : Loop f d) (pos : 0 < d) (eq : Agree f p d) :
    ∀ i, f i = f (i + p) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i < d
    · exact eq i small
    calc
      f i = f (i - d + d) := congrArg f (by omega)
      _ = f (i - d) := h _
      _ = f (i - d + p) := ih _ (by omega)
      _ = f (i - d + p + d) := (h _).symm
      _ = f (i + p) := congrArg f (by omega)

theorem Loop.one_left (h : Loop f (n + 1)) (eq : Agree f p n) :
    ∀ i, f i = f (i + p) := by
  classical
  let c : ℕ → ℕ := fun i => if f i = f n then 1 else 0
  have hc : Loop c (n + 1) := by
    intro i
    simp only [c, h i]
  have ec : Agree c p n := by
    intro i hi
    simp only [c, eq i hi]
  have last := hc.last ec
  have final : f n = f (n + p) := by
    by_contra ne
    simp [c, Ne.symm ne] at last
  apply h.all (by omega)
  intro i hi
  by_cases lt : i < n
  · exact eq i lt
  have same : i = n := by omega
  rw [same]
  exact final

theorem Loop.two_values (h : Loop f (n + 2)) (eq : Agree f p n)
    (bad : f n ≠ f (n + p)) :
    ∀ i, f i = f n ∨ f i = f (n + 1) := by
  classical
  let a : ℕ → ℕ := fun j => if f j = f n then 1 else 0
  have ha : Loop a (n + 2) := by
    intro j
    simp only [a, h j]
  have ea : Agree a p n := by
    intro j hj
    simp only [a, eq j hj]
  have bal := ha.last_two ea
  have diff : f (n + 1) ≠ f n := by
    intro e
    by_cases ex : f (n + 1 + p) = f n
    · simp [a, e, Ne.symm bad, ex] at bal
    · simp [a, e, Ne.symm bad, ex] at bal
  have swap : f (n + 1 + p) = f n := by
    by_contra ne
    simp [a, diff, Ne.symm bad, ne] at bal
  intro i
  by_contra! other
  let c : ℕ → ℕ := fun j => if f j = f i then 1 else 0
  have hc : Loop c (n + 2) := by
    intro j
    simp only [c, h j]
  have ec : Agree c p n := by
    intro j hj
    simp only [c, eq j hj]
  have zero : c n = 0 := if_neg (Ne.symm other.1)
  have zero' : c (n + 1) = 0 := if_neg (Ne.symm other.2)
  have both := hc.last_two ec
  have shift : ∀ j, c j = c (j + p) := by
    apply hc.all (by omega)
    intro j hj
    by_cases lt : j < n
    · exact ec j lt
    rcases show j = n ∨ j = n + 1 by omega with rfl | rfl
    · omega
    · omega
  have adjacent : ∀ k, c (n + k) = c (n + 1 + k) := by
    intro k
    let b : ℕ → ℕ := fun j => if f j = f n then c (j + k) else 0
    have hb : Loop b (n + 2) := by
      intro j
      simp only [b, h j, show j + (n + 2) + k = j + k + (n + 2) by omega, hc (j + k)]
    have eb : Agree b p n := by
      intro j hj
      simp only [b, eq j hj, show j + p + k = j + k + p by omega, ← shift (j + k)]
    have pair := hb.last_two eb
    simpa only [b, if_neg diff, if_neg (Ne.symm bad), if_pos swap, if_pos rfl,
      Nat.zero_add, Nat.add_zero, show n + 1 + p + k = n + 1 + k + p by omega,
      ← shift (n + 1 + k)] using pair
  have vanish : ∀ k, c (n + k) = 0 := by
    intro k
    induction k with
    | zero => exact zero
    | succ k ih =>
      rw [show n + (k + 1) = n + 1 + k by omega, ← adjacent k]
      exact ih
  have at_i : c i = 0 := by
    rw [← hc i, show i + (n + 2) = n + (i + 2) by omega]
    exact vanish _
  simp [c] at at_i

theorem Loop.early (h : Loop f d) (pos : 0 < d) (eq : Agree f p n)
    (bad : f n ≠ f (n + p)) : n + 1 < d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  by_contra! late
  have pre : Agree f p k := fun i hi => eq i (by omega)
  exact bad (h.one_left pre n)

theorem Loop.near (h : Loop f d) (pos : 0 < d) (eq : Agree f p n)
    (room : d ≤ n + 2) :
    (∀ i, f i = f (i + p)) ∨ ∃ x y, ∀ i, f i = x ∨ f i = y := by
  by_cases next : f n = f (n + p)
  · left
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    apply h.one_left
    intro i hi
    by_cases lt : i < n
    · exact eq i lt
    rw [show i = n by omega]
    exact next
  have limit := h.early pos eq next
  have size : d = n + 2 := by omega
  subst d
  exact Or.inr ⟨f n, f (n + 1), h.two_values eq next⟩
private def wrap (f : ℕ → α) (d : ℕ) (i : ℕ) : α := f (i % d)

theorem wrap_loop (f : ℕ → α) (d : ℕ) : Loop (wrap f d) d := by
  intro i
  unfold wrap
  rw [Nat.add_mod_right]

theorem wrap_eq (h : HasStep f N d) (pos : 0 < d) :
    ∀ i, i < N → wrap f d i = f i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases small : i < d
    · exact congrArg f (Nat.mod_eq_of_lt small)
    calc
      wrap f d i = wrap f d (i - d + d) := congrArg (wrap f d) (by omega)
      _ = wrap f d (i - d) := wrap_loop f d _
      _ = f (i - d) := ih _ (by omega) (by omega)
      _ = f (i - d + d) := h _ (by omega)
      _ = f i := congrArg f (by omega)

theorem wrap_agree (h : HasStep f N d) (pos : 0 < d)
    (eq : Agree f p n) (room : p + n ≤ N) : Agree (wrap f d) p n := by
  intro i hi
  rw [wrap_eq h pos i (by omega), wrap_eq h pos (i + p) (by omega)]
  exact eq i hi

theorem early (h : HasStep f N d) (pos : 0 < d)
    (eq : Agree f p n) (room : p + n < N) (bad : f n ≠ f (n + p)) :
    n + 1 < d := by
  apply (wrap_loop f d).early pos (wrap_agree h pos eq room.le)
  rw [wrap_eq h pos n (by omega), wrap_eq h pos (n + p) (by omega)]
  exact bad

theorem near (h : HasStep f N d) (pos : 0 < d)
    (eq : Agree f p n) (room : p + n ≤ N) (hits : d ≤ n + 2) :
    (∀ i, wrap f d i = wrap f d (i + p)) ∨
    ∃ x y, ∀ i, i < N → f i = x ∨ f i = y := by
  rcases (wrap_loop f d).near pos (wrap_agree h pos eq room) hits with same | two
  · exact Or.inl same
  obtain ⟨x, y, hs⟩ := two
  right
  refine ⟨x, y, ?_⟩
  intro i hi
  rw [← wrap_eq h pos i hi]
  exact hs i

theorem aligned (h : HasStep f N d) (pos : 0 < d) (le : d ≤ N)
    (pp : 0 < p) (lp : p ≤ N)
    (same : ∀ i, wrap f d i = wrap f d (i + p)) :
    HasStep f N p ∧ f (N - p) = f (N - d) := by
  constructor
  · intro i hi
    rw [← wrap_eq h pos i (by omega), ← wrap_eq h pos (i + p) hi]
    exact same i
  · calc
      f (N - p) = wrap f d (N - p) := (wrap_eq h pos _ (by omega)).symm
      _ = wrap f d (N - p + p) := same _
      _ = wrap f d (N - d + d) := congrArg (wrap f d) (by omega)
      _ = wrap f d (N - d) := wrap_loop f d _
      _ = f (N - d) := wrap_eq h pos _ (by omega)

theorem complete_exclusion (h : HasStep f N d) (pos : 0 < d) (le : d ≤ N)
    (pp : 0 < p) (lp : p ≤ N)
    (eq : Agree f p n) (room : p + n ≤ N) (hits : d ≤ n + 2)
    (forbid : HasStep f N p → f (N - p) ≠ f (N - d))
    (many : d = n + 2 → ∀ x y, ∃ i, i < N ∧ f i ≠ x ∧ f i ≠ y) : False := by
  have full : ∀ i, wrap f d i = wrap f d (i + p) := by
    by_cases edge : d = n + 2
    · rcases near h pos eq room hits with same | ⟨x,y,two⟩
      · exact same
      obtain ⟨i, hi, hx, hy⟩ := many edge x y
      exact False.elim ((two i hi).elim hx hy)
    obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    subst d
    have pre : Agree f p k := fun i hi => eq i (by omega)
    exact (wrap_loop f (k + 1)).one_left (wrap_agree h pos pre (by omega))
  obtain ⟨a, b⟩ := aligned h pos le pp lp full
  exact forbid a b
end CurlingRotation

namespace CurlingLeast
variable {α : Type*} {w : ℕ → α} {r : α → α → Prop} {a t p b : ℕ}

theorem Test.internal (h : Test w r t p b) (m : Least w r t (t - a))
    (width : b ≤ 2)
    (prior : a < t) (last : ∀ i, a < i → i < t → w i ≠ w a)
    (exception : p < b → w (t - p) ≠ w a) :
    3 * p < t - a + b := by
  have hp := h.pos
  have lim := h.bound m
  by_contra! bad
  have close : t ≤ a + p := by
    by_contra! early
    have eq := h.periodic (a + p) (by omega) early
    exact last (a + p) (by omega) early (eq.trans (congrArg w (by omega)))
  have tiny : p < b := by omega
  have le := h.before
  exact exception tiny (congrArg w (by omega))
end CurlingLeast

namespace CurlingCycle
variable {d : ℕ → ℕ} {z m n h p r : ℕ}

private structure Shifted (d : ℕ → ℕ) (z n h : ℕ) : Prop where
  size : 3 ≤ h
  stop : n ≤ 3 * h
  zero : d 0 ≠ z
  one : d 1 = z
  two : d 2 < z
  three : d 3 = z
  changed : d 0 ≠ d h
  unique : ∀ i q, 0 < i → i + q < n → d i ≠ z → d i = d (i + q) → h ∣ q
  runs : ∀ i, 0 < i → i + 2 < n → d i = z → d (i + 1) = z → d (i + 2) ≠ z
  finalZero : 2 * h < n → d (2 * h) = z
  finalOne : 2 * h + 1 < n → d (2 * h + 1) = z

private structure Paid (d : ℕ → ℕ) (n p r : ℕ) : Prop extends Test d n p r where
  complete : r = 0 → 3 * p ≤ n → d (n - 3 * p) < d (n - p)
  partialSource : r = 1 → 3 * p ≤ n + 1 → d (n - p + 1) < d (n + 1 - 3 * p)

theorem Test.shifted_hit (t : Test d n p r) (s : Shifted d z n h)
    (pos : 3 * p < n + 1 + r) : h ∣ p := by
  let a := n + 1 + r - 3 * p
  have long := t.long
  have tag := t.tag
  have ha : 0 < a := by omega
  have first := t.copies a (by omega) (by omega)
  have second := t.copies (a + 1) (by omega) (by omega)
  by_cases x : d a = z
  · by_cases y : d (a + 1) = z
    · have u := s.runs a ha (by omega) x y
      by_cases small : p = 2
      · rw [small] at first
        exact False.elim (u (first.symm.trans x))
      exact s.unique (a + 2) p (by omega) (by omega) u
        (t.copies _ (by omega) (by omega))
    exact s.unique (a + 1) p (by omega) (by omega) y second
  exact s.unique a p ha (by omega) x first

theorem Test.shifted (t : Test d n p r) (s : Shifted d z n h) :
    (d 0 = d 2 ∧ p = 2 ∧ ((n = 3 ∧ r = 1) ∨ n = 4)) ∨
    (p = h ∧ 3 * h ≤ n + r) := by
  have tag := t.tag
  have long := t.long
  have fits := t.fits
  by_cases pos : 3 * p < n + 1 + r
  · exact Or.inr ⟨t.one_turn s.size s.stop (t.shifted_hit s pos), by
      have eq := t.one_turn s.size s.stop (t.shifted_hit s pos)
      omega⟩
  have zero : d 0 = d p := (t.copies 0 (by omega) (by omega)).trans
    (congrArg d (Nat.zero_add p))
  by_cases enough : 2 + p < n
  · have div := s.unique 2 p (by omega) enough (Nat.ne_of_lt s.two)
      (t.copies 2 (by omega) enough)
    have eq := t.one_turn s.size s.stop div
    exact False.elim (s.changed (zero.trans (congrArg d eq)))
  by_cases three : p = 3
  · exact False.elim (s.zero (zero.trans ((congrArg d three).trans s.three)))
  have eq : p = 2 := by omega
  exact Or.inl ⟨zero.trans (congrArg d eq), eq, by omega⟩
end CurlingCycle

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {a b c d k B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {i n q r t u : ℕ}
lemma Layout.longer (h : Layout w A C R S B M L)
    (x : ReturnTo w C a b) (y : ReturnTo w C c d)
    (l : L ≤ a) (m : L ≤ c) (z : Restored w b d k)
    (lo : d - c ≤ k) (hi : k < d - c + C.len) : d - c < b - a := by
  rcases lt_trichotomy (b - a) (d - c) with less|eq|more
  · have := (h.slot x y l m less z).2
    have := (h.firstA y.start m).room h.best.toEndPair.flip
    omega
  · have := h.equalRoom x y l m eq z
    omega
  exact more
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma coding : Coding w C e (weight e) :=
  ⟨⟨h.step⟩,h.layout.best.right,fun i j => (h.literal i j).symm⟩
lemma good : B ≤ e 0 := by
  have := h.layout.start.trans (h.late 0)
  have := h.layout.actual.bp
  omega
lemma trail (v : F3Trace.Window w C e n j p s f B q r)
    (l : n + 1 + r ≤ i + 3 * q) (u' : i + q < n) :
    weight e i = weight e (i + q) :=
  (h.literal _ _).mp (v.matched l u')
lemma higher (v : F3Trace.Window w C e n j p s f B q 1) :
    weight e (n - q) < weight e n := by
  rcases v.clip with ⟨bad,_⟩|⟨_,clip⟩
  · omega
  apply h.clippedHigher v.fork
  rwa [v.back,← v.next]
lemma after (v : F3Trace.Window w C e n j p s f B q 1) (big : 2 ≤ q) :
    weight e (n - q + 1) < weight e (n + 1 - 3 * q) := by
  have fit := v.fits
  have rest := v.restoreP h.layout.actual h.good rfl big
  rw [show n + 2 - 3 * q = n + 1 - 3 * q + 1 by omega] at rest
  have hi : f < e n - p + s + C.len := by
    rcases v.clip with ⟨bad,_⟩|⟨_,clip⟩
    · omega
    exact clip
  have := v.next
  have := v.pay.fork.before
  rw [show n - q + 2 = n - q + 1 + 1 by omega] at rest
  have cmp := h.layout.longer (h.step (n + 1 - 3 * q)) (h.step (n - q + 1))
    (h.late _) (h.late _) rest (by omega) (by omega)
  have := h.val (n - q + 1)
  have := h.val (n + 1 - 3 * q)
  omega
lemma oneAfter (v : F3Trace.Window w C e n j p s f B 1 1) :
    weight e (n - 1) < weight e (n - 2) := by
  have fit := v.fits
  have back := v.back
  have next := v.next
  have same : f = e n := by rwa [show n - 1 + 1 = n by omega] at next
  have rest := v.restoreOne h.layout.actual h.good rfl rfl
  have lo := v.pay.inside
  have hi : f < e n - p + s + C.len := by
    rcases v.clip with ⟨bad,_⟩|⟨_,clip⟩
    · omega
    exact clip
  have atSource := h.step (n - 2)
  have atComp := h.step (n - 1)
  rw [show n - 2 + 1 = n - 1 by omega] at atSource
  rw [show n - 1 + 1 = n by omega] at atComp
  have cmp := h.layout.longer atSource atComp (h.late _) (h.late _) rest (by omega) (by omega)
  have s1 := h.val (n - 1)
  have s2 := h.val (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega] at s2
  rw [show n - 1 + 1 = n by omega] at s1
  omega
end Stream
end Isolated

namespace CurlingWords
private abbrev Seq := ℕ → ℕ
private def Often (D x : Seq) (n : ℕ) : Prop :=
  ∀ N, ∃ a, N ≤ a ∧ ∀ i, i < n → D (a + i) = x i
private def FiniteLetters (D : Seq) : Prop := ∃ b, ∀ i, D i < b
private def Present (D : Seq) (a : ℕ) : Prop := ∀ N, ∃ i, N ≤ i ∧ D i = a
private def Pair (D : Seq) (a b : ℕ) : Prop :=
  ∀ N, ∃ i, N ≤ i ∧ D i = a ∧ D (i + 1) = b
private def Triple (D : Seq) (a b c : ℕ) : Prop :=
  ∀ N, ∃ i, N ≤ i ∧ D i = a ∧ D (i + 1) = b ∧ D (i + 2) = c
private def Four (D : Seq) (a b c d : ℕ) : Prop :=
  ∀ N, ∃ i, N ≤ i ∧ D i = a ∧ D (i + 1) = b ∧ D (i + 2) = c ∧ D (i + 3) = d
private def Next (D x : Seq) (n y : ℕ) : Prop :=
  ∀ N, ∃ a, N ≤ a ∧ (∀ i, i < n → D (a + i) = x i) ∧ D (a + n) = y
private def Cheapest (D price x : Seq) (n : ℕ) : Prop :=
  ∀ y, Next D x n y → price (x n) ≤ price y
variable {D x y price : Seq} {a b c d n i j k : ℕ}
lemma Often.shortenWord (u : Often D x n) (le : k ≤ n) : Often D x k := by
  intro N
  obtain ⟨a,h,f⟩ := u N
  exact ⟨a,h,fun i l => f i (l.trans_le le)⟩
lemma Often.change (u : Often D x n) (eq : ∀ i, i < n → x i = y i) : Often D y n := by
  intro N
  obtain ⟨a,h,f⟩ := u N
  exact ⟨a,h,fun i l => (f i l).trans (eq i l)⟩
lemma Often.shift (u : Often D x n) (fit : i + k ≤ n) :
    Often D (fun j => x (i + j)) k := by
  intro N
  obtain ⟨a,h,f⟩ := u N
  refine ⟨a + i,by omega,?_⟩
  intro j l
  rw [Nat.add_assoc]
  exact f _ (by omega)
lemma Often.present (u : Often D x n) (l : i < n) : Present D (x i) := by
  intro N
  obtain ⟨a,h,f⟩ := u N
  exact ⟨a + i,by omega,f i l⟩
lemma Often.pair (u : Often D x n) (l : i + 1 < n) : Pair D (x i) (x (i + 1)) := by
  intro N
  obtain ⟨a,h,f⟩ := u N
  exact ⟨a + i,by omega,f _ (by omega),by rw [Nat.add_assoc]; exact f _ l⟩
lemma Often.triple (u : Often D x n) (l : i + 2 < n) :
    Triple D (x i) (x (i + 1)) (x (i + 2)) := by
  intro N
  obtain ⟨a,h,f⟩ := u N
  refine ⟨a + i,by omega,f _ (by omega),?_,?_⟩
  · rw [Nat.add_assoc]
    exact f _ (by omega)
  rw [Nat.add_assoc]
  exact f _ l
lemma Often.next (u : Often D x n) (l : i < n) : Next D x i (x i) := by
  intro N
  obtain ⟨a,h,f⟩ := u N
  exact ⟨a,h,fun j m => f _ (m.trans l),f i l⟩
lemma Next.change (u : Next D x n a) (eq : ∀ i, i < n → x i = y i) : Next D y n a := by
  intro N
  obtain ⟨j,h,f,g⟩ := u N
  exact ⟨j,h,fun i l => (f i l).trans (eq i l),g⟩
lemma Cheapest.change (u : Cheapest D price x n) (eq : ∀ i, i ≤ n → x i = y i) :
    Cheapest D price y n := by
  intro a v
  rw [← eq n le_rfl]
  exact u a (v.change fun i l => (eq i l.le).symm)

theorem FiniteLetters.settled (h : FiniteLetters D) (k : ℕ) :
    ∃ N, ∀ a, N ≤ a → Often D (fun i => D (a + i)) k := by
  classical
  obtain ⟨b,cap⟩ := h
  let F := Fin k → Fin b
  let word (i : ℕ) : F := fun r => ⟨D (i + r.val),cap _⟩
  have single (u : F) : ∃ t, ∀ i, t ≤ i → word i = u →
      ∀ L, ∃ j, L ≤ j ∧ word j = u := by
    by_cases yes : ∀ L, ∃ j, L ≤ j ∧ word j = u
    · exact ⟨0,fun _ _ _ => yes⟩
    push Not at yes
    obtain ⟨t,no⟩ := yes
    exact ⟨t,fun i l eq => False.elim (no i l eq)⟩
  choose bound hb using single
  refine ⟨Finset.univ.sup bound,?_⟩
  intro i large L
  have le : bound (word i) ≤ Finset.univ.sup bound :=
    Finset.le_sup (f := bound) (Finset.mem_univ _)
  obtain ⟨j,l,e⟩ := hb (word i) i (le.trans large) rfl L
  exact ⟨j,l,fun r hr => congrArg Fin.val (congrFun e ⟨r,hr⟩)⟩
lemma Often.extend (u : Often D x n) (finite : FiniteLetters D) (price : Seq) :
    ∃ y, Often D y (n + 1) ∧ (∀ i, i < n → y i = x i) ∧ Cheapest D price y n := by
  classical
  obtain ⟨N,settled⟩ := finite.settled (n + 1)
  obtain ⟨a,l,eq⟩ := u N
  have ex : ∃ k, ∃ c, Next D x n c ∧ price c = k :=
    ⟨_,_,((settled a l).next (i := n) (by omega)).change eq,rfl⟩
  obtain ⟨c,hc,cost⟩ := Nat.find_spec ex
  obtain ⟨i,hi,before,last⟩ := hc N
  refine ⟨_,settled i hi,before,?_⟩
  intro d hd
  have e := hd.change (y := x) before
  change price (D (i + n)) ≤ price d
  rw [last,cost]
  exact Nat.find_min' ex ⟨d,e,rfl⟩

theorem Often.walk (u : Often D x n) (finite : FiniteLetters D) (price : Seq)
    (len : n ≤ k) :
    ∃ y, Often D y k ∧ (∀ i, i < n → y i = x i) ∧
      ∀ i, n ≤ i → i < k → Cheapest D price y i := by
  induction k with
  | zero => exact ⟨x,u.shortenWord (by omega),fun _ _ => rfl,by intros; omega⟩
  | succ k ih =>
    by_cases same : n = k + 1
    · exact ⟨x,u.shortenWord (by omega),fun _ _ => rfl,by intros; omega⟩
    obtain ⟨y,v,agree,choices⟩ := ih (by omega)
    obtain ⟨z,w,old,last⟩ := v.extend finite price
    refine ⟨z,w,fun i hi => (old i (by omega)).trans (agree i hi),?_⟩
    intro i l r
    by_cases stop : i = k
    · subst i
      exact last
    exact (choices i l (by omega)).change (fun j h => (old j (by omega)).symm)
end CurlingWords

section
namespace F1Rows
open F1.EventWidth
variable {α : Type} {x : ℕ → α} {w : Line} {e t src : ℕ → ℤ}
  {pay : ℕ → Prop} {i j a b n k : ℕ} {B M p : ℤ}
private def Spells (w : Line) (e : ℕ → ℤ) (x : ℕ → α) : Prop :=
  ∀ i j, x i = x j → SameReturn w (e i) (e (i+1)) (e j) (e (j+1))
lemma Spells.past (h : Spells w e x) (ha : k ≤ a) (hb : k ≤ b)
    (same : PastEq x a b k) :
    e a-e (a-k) = e b-e (b-k) ∧ Tail w w (e a) (e b) (e a-e (a-k)) := by
  induction k with
  | zero =>
    simp only [Nat.sub_zero]
    refine ⟨by omega,?_⟩
    intro i lo hi
    omega
  | succ k ih =>
    obtain ⟨len,match_⟩ := ih (by omega) (by omega) (fun i l => same i (by omega))
    obtain ⟨span,copy⟩ := h _ _ (same k (by omega))
    rw [show a-(k+1)+1 = a-k by omega] at span copy
    rw [show b-(k+1)+1 = b-k by omega] at span
    refine ⟨by omega,?_⟩
    intro i lo hi
    by_cases left : e a+i < e (a-k)
    · have eq := copy (e a+i-e (a-(k+1))) (by omega) (by omega)
      rwa [show e (a-(k+1))+(e a+i-e (a-(k+1))) = e a+i by omega,
        show e (b-(k+1))+(e a+i-e (a-(k+1))) = e b+i by omega] at eq
    exact match_ i (by omega) hi
end F1Rows
end

namespace F3Trace
variable {α : Type*} {x : ℕ → α} {w : Line} {A : Marker} {e : ℕ → ℤ}
  {i j u q n r : ℕ} {B M a b c d s t p l f : ℤ}
lemma Trace.beyond (h : Trace w A e) (L : ℤ) : ∃ n, L ≤ e n := by
  have lower (k : ℕ) : e 0 + k ≤ e k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := (h.step k).later
      omega
  exact ⟨(L-e 0).toNat, by have := lower (L-e 0).toNat; omega⟩
lemma Trace.recurs (h : Trace w A e) : A.recurs w := by
  intro L
  obtain ⟨n, lo⟩ := h.beyond L
  exact ⟨e n, lo, (h.step n).start⟩
private def Offers (w : Line) (A : Marker) (e : ℕ → ℤ) (B : ℤ) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ i l, ForkAt w A (e n) (e (n+1)) (e i) (e (i+1)) l →
    ∃ p s f q r, Window w A e n l p s f B q r
lemma Trace.offers (h : Trace w A e) (act : Actual w B M)
    (g : HardEnd w A) (base : 4*B ≤ e 0) : ∃ N, Offers w A e B N := by
  obtain ⟨T, _, pay⟩ := act.late_payments (e 0)
  obtain ⟨N, late⟩ := h.beyond T
  refine ⟨N, ?_⟩
  intro n le i l fork
  obtain ⟨p,s,f,v,raw⟩ := pay A _ _ _ _ _ (late.trans (h.strict.monotone le))
    (base.trans (h.strict.monotone (Nat.zero_le i))) g h.recurs fork
  obtain ⟨q,r,u⟩ := h.window g v raw
  exact ⟨p,s,f,q,r,u⟩
lemma forkUnique (u : ForkAt w A a b c d s) (v : ForkAt w A a b c d t) :
    s = t := by
  rcases lt_trichotomy s t with lt | eq | gt
  · have := v.common s u.nn lt
    have := u.low
    have := u.high
    omega
  · exact eq
  have := u.common t v.nn gt
  have := v.low
  have := v.high
  omega
lemma Coding.different (h : Coding w A e x)
    (u : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) : x i ≠ x j := by
  intro eq
  have := u.bound
  have := ((h.code _ _).mp eq).2 s u.nn (by omega)
  have := u.low
  have := u.high
  omega
lemma fitsOfLow (act : Actual w B M) (cp : Tail w w a b d)
    (pos : 0 < d) (low : w (b-d) = 2) : d ≤ a := by
  have hit := cp (-d) le_rfl (by omega)
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, low] at hit
  by_contra! bad
  rw [act.pad _ (by omega)] at hit
  omega
lemma Window.completeFrom (v : Window w A e n l p s f B q r)
    (act : Actual w B M) (good : B ≤ e 0) (c : r = 0) (start : n = u+3*q) :
    Restored w (e (u+1)) (e (n-q+1)) (e (n-q+1)-e (n-q)-s) := by
  have cp := v.restoreC act good c
  rw [show n+1-3*q = u+1 by omega, v.next, ← v.back] at cp
  rw [show e (n-q+1)-(e (n-q)+s) = e (n-q+1)-e (n-q)-s by omega] at cp
  exact cp
end F3Trace

namespace Isolated
open CurlingWords F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L x : ℤ}
variable {e : ℕ → ℤ} {a i j n r : ℕ}
private def printed (C : Marker) (e : ℕ → ℤ) (i n : ℕ) :=
  piece C (e i) (e (i + n))
private def Seen (D : ℕ → ℕ) (i n : ℕ) := Often D (fun r => D (i + r)) n
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma printedCopy (eq : ∀ r, r < n → weight e (i + r) = weight e (j + r)) :
    (printed C e i n).ends w (e (j + n)) := by
  have code : Spells w e (weight e) := fun i j => (h.literal i j).mpr
  have past : F1.EventWidth.PastEq (weight e) (i + n) (j + n) n := by
    intro r lt
    rw [show i + n - (r + 1) = i + (n - (r + 1)) by omega,
      show j + n - (r + 1) = j + (n - (r + 1)) by omega]
    exact eq _ (by omega)
  obtain ⟨len,tail⟩ := code.past (by omega) (by omega) past
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel] at len
  rw [Nat.add_sub_cancel] at tail
  have start := (h.step i).start.same (h.step j).start
  change Tail w w (e (i + n)) (e (j + n)) (e (i + n) - e i + C.len)
  intro t lo hi
  by_cases right : e i ≤ e (i + n) + t
  · exact tail t (by omega) hi
  have hit := start (e (i + n) - e i + t) (by omega) (by omega)
  rwa [show e i + (e (i + n) - e i + t) = e (i + n) + t by omega,
    show e j + (e (i + n) - e i + t) = e (j + n) + t by omega] at hit
lemma printedLive (u : Seen (weight e) i n) : (printed C e i n).recurs w := by
  intro T
  obtain ⟨b,late⟩ := h.coding.toTrace.beyond T
  obtain ⟨j,l,eq⟩ := u b
  exact ⟨_,late.trans (h.inc.monotone (show b ≤ j + n by omega)),
    h.printedCopy (fun r lt => (eq r lt).symm)⟩
lemma printedEnd (d : (printed C e i n).ends w x) (le : r ≤ n) :
    C.ends w (x - (e (i + n) - e (i + r))) := by
  change Tail w w (e (i + n)) x (e (i + n) - e i + C.len) at d
  have := h.inc.monotone (show i ≤ i + r by omega)
  exact (h.step (i + r)).start.copy d (by omega) (h.inc.monotone (by omega))
lemma printedStep (d : (printed C e i n).ends w x) (lt : r < n) :
    NextEnd w C (x - (e (i + n) - e (i + r))) (x - (e (i + n) - e (i + (r + 1)))) := by
  have lo := h.inc.monotone (show i ≤ i + r by omega)
  have mid := h.inc (show i + r < i + (r + 1) by omega)
  have hi := h.inc.monotone (show i + (r + 1) ≤ i + n by omega)
  refine ⟨by omega,h.printedEnd d (by omega),?_⟩
  intro t after hit
  by_contra! early
  change Tail w w (e (i + n)) x (e (i + n) - e i + C.len) at d
  have cp := hit.copy d.flip (by omega) (by omega)
  have := (h.step (i + r)).first _ (by omega) cp
  rw [Nat.add_assoc i r 1] at this
  omega

theorem readPrinted (d : (printed C e i n).ends w x)
    (late : e 1 + (printed C e i n).len ≤ x) :
    ∃ a, 0 < a ∧ e (a + n) = x ∧ e a = x - (e (i + n) - e i) ∧
      ∀ r, r < n → weight e (a + r) = weight e (i + r) := by
  change e 1 + (e (i + n) - e i + C.len) ≤ x at late
  have pos := h.layout.best.right.pos
  have start := h.printedEnd d (Nat.zero_le n)
  rw [Nat.add_zero] at start
  have up := h.inc (show 0 < 1 by decide)
  obtain ⟨t,high⟩ := h.coding.toTrace.beyond (x - (e (i + n) - e i))
  obtain ⟨a,_,eq⟩ := h.coding.toTrace.cover start (by omega) high
  have ap : 0 < a := by
    by_contra! bad
    rw [show a = 0 by omega] at eq
    omega
  have cuts (r : ℕ) (le : r ≤ n) : e (a + r) = x - (e (i + n) - e (i + r)) := by
    induction r with
    | zero => exact eq
    | succ r ih =>
      have step := (h.step (a + r)).toNextEnd
      rw [ih (by omega)] at step
      exact step.unique (h.printedStep d le)
  refine ⟨a,ap,by simpa using cuts n le_rfl,eq,?_⟩
  intro r lt
  have one := cuts r lt.le
  have two := cuts (r + 1) lt
  rw [← Nat.add_assoc,← Nat.add_assoc] at two
  have := h.val (a + r)
  have := h.val (i + r)
  omega
end Stream
end Isolated

namespace CurlingAudit.Delay

/- Constraints on the source of a complete comparison -/

private abbrev Word := ℕ → ℕ
private def Copy (D : Word) (i s N : ℕ) : Prop :=
  ∀ r, 0 < r → r ≤ N → D (i+r) = D (s+r)

private structure SquareTail (D : Word) (i q : ℕ) : Prop where
  pos : 0 < q
  eqn : ∀ r, 0 < r → r < 2*q → D (i+r) = D (i+q+r)

private structure Complete (D : Word) (i q : ℕ) : Prop extends SquareTail D i q where
  lower : D i < D (i+q)
  maximal : ∀ s, Copy D i s (3*q) → D s ≤ D i
end CurlingAudit.Delay

namespace Isolated
open CurlingWords F1Rows CurlingAudit.Delay
variable {w : Line} {A C : Marker} {R S : Row} {B M L t x : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i j m n r u : ℕ}

private structure Skipped (D : ℕ → ℕ) (v i n : ℕ) : Prop where
  first : ∀ r, r < n → D (i + r) < v
  last : v ≤ D (i + n)
  absent : ∀ j, v ≤ D j → (∀ r, r ≤ n → D (j + 1 + r) = D (i + r)) → False
private def threshold (A : Marker) (S : Row) (e : ℕ → ℤ) (u : ℕ) :=
  piece A (e u + S.span) (e (u + 1))
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma cleanThreshold (u : ℕ) : Clean w C (threshold A S e u) :=
  (h.layout.rest (h.step u) (h.late u)).clean h.layout.best.toEndPair
lemma thresholdLive (u : ℕ) : LateWord w (threshold A S e u) :=
  late_piece h.layout.best.toEndPair
    (h.layout.liveAC (h.layout.rest (h.step u) (h.late u))
      ((h.late u).trans (h.layout.firstA (h.step u).start (h.late u)).later.le))
lemma highIff (u i : ℕ) :
    (threshold A S e u).ends w (e (i + 1)) ↔ weight e u ≤ weight e i := by
  have := h.val i
  have := h.val u
  constructor
  · intro cp
    by_contra! bad
    exact h.layout.noLonger (h.step i) (h.step u) (h.late i) (h.late u) (by omega) cp
  exact fun le => h.layout.terminal (b:=e (u+1)) (h.step u) (h.step i) (h.late u) (h.late i) (by omega)
lemma printedRoom (i n : ℕ) :
    A.len + C.len < (printed C e i (n + 1)).len := by
  have := (h.layout.bounds (h.step i) (h.late i)).1
  have := h.inc.monotone (show i + 1 ≤ i + (n + 1) by omega)
  have := h.layout.best.right.pos
  change A.len + C.len < e (i + (n + 1)) - e i + C.len
  omega
lemma thresholdRoom (le : weight e u ≤ weight e (i + n)) :
    (threshold A S e u).len ≤ (printed C e i (n + 1)).len := by
  have := h.val u
  have := h.val (i + n)
  have := (h.layout.firstA (h.step u).start (h.late u)).room h.layout.best.toEndPair.flip
  have := h.inc.monotone (show i ≤ i + n by omega)
  have := h.layout.best.right.pos
  change e (u + 1) - (e u + S.span) + A.len ≤ e (i + (n + 1)) - e i + C.len
  rw [← Nat.add_assoc]
  omega
lemma skippedClean (d : Skipped (weight e) (weight e u) i n)
    (late : e 1 + (printed C e i (n + 1)).len ≤ t)
    (cp : (printed C e i (n + 1)).ends w t)
    (hit : (threshold A S e u).ends w x) (before : x < t) :
    x ≤ t - (printed C e i (n + 1)).len := by
  obtain ⟨a,ap,end_,left,eq⟩ := h.readPrinted cp late
  change x ≤ t - (e (i + (n + 1)) - e i + C.len)
  have atX := (h.cleanThreshold u).occurs hit
  by_cases old : x < e a
  · have := h.layout.best.right.distance atX (h.step a).start old
    omega
  have lo := h.inc.monotone (Nat.zero_le a)
  obtain ⟨b,_,be⟩ := h.coding.toTrace.cover (n := a + (n + 1)) atX (by omega) (by omega)
  have ba : a ≤ b := h.inc.le_iff_le.mp (by omega)
  have bn : b < a + (n + 1) := h.inc.lt_iff_lt.mp (by omega)
  have prev : weight e u ≤ weight e (b - 1) := by
    rw [← h.highIff,show b - 1 + 1 = b by omega,be]
    exact hit
  exfalso
  rcases ba.eq_or_lt with same|lt
  · apply d.absent (b - 1) prev
    intro r l
    rw [show b - 1 + 1 = a by omega]
    exact eq r (by omega)
  have atR := eq (b - 1 - a) (by omega)
  rw [show a + (b - 1 - a) = b - 1 by omega] at atR
  have := d.first (b - 1 - a) (by omega)
  omega

theorem skippedLate (d : Skipped (weight e) (weight e u) i n)
    (seen : Seen (weight e) i (n + 1)) :
    LateWord w (printed C e i (n + 1)) := by
  have final_ : (threshold A S e u).ends w (e (i + (n + 1))) := by
    rw [← Nat.add_assoc]
    exact (h.highIff _ _).mpr d.last
  exact late_clean ((h.cleanThreshold u).hardEnd h.layout.best.right) (h.printedLive seen)
    (h.thresholdRoom d.last) final_ (e 1 + (printed C e i (n + 1)).len)
    (fun _ _ l f g lt => h.skippedClean d l f g lt)
end Stream
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C D E H : Marker} {R S : Row} {B M L N K t x : ℤ}
variable {e : ℕ → ℤ} {a b i j m n r u : ℕ}

private structure OnlyAtEnd (w : Line) (H D : Marker) (N : ℤ) : Prop extends LateWord w D where
  last : ∀ t, D.ends w t → H.ends w t
  first : ∀ t x, N ≤ t → D.ends w t → H.ends w x → x < t → x ≤ t - D.len
lemma OnlyAtEnd.join (g : StrongPair w A C) (d : OnlyAtEnd w H D N) (s : OnlyAtEnd w H E K)
    (room : A.len + C.len < D.len) :
    ∃ t, N ≤ t ∧ K ≤ t ∧ D.ends w t ∧ E.ends w t := by
  have := s.pos
  obtain ⟨x,y,lo,hi,p,q,l,r⟩ := meet g d.toLateWord s.toLateWord (by omega) (max N K)
  have nx := (le_max_left N K).trans lo
  have ky := (le_max_right N K).trans hi
  rcases lt_trichotomy x y with lt|eq|gt
  · exact False.elim (l.not_ge (s.first y x ky q (d.last x p) lt))
  · subst y
    exact ⟨x,nx,ky,p,q⟩
  exact False.elim (r.not_ge (d.first x y nx p (s.last y q) gt))
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma printedOnly (d : Skipped (weight e) (weight e u) i n)
    (seen : Seen (weight e) i (n + 1)) :
    OnlyAtEnd w (threshold A S e u) (printed C e i (n + 1))
      (e 1 + (printed C e i (n + 1)).len) := by
  have last : (threshold A S e u).ends w (e (i + (n + 1))) := by
    rw [← Nat.add_assoc]
    exact (h.highIff _ _).mpr d.last
  exact ⟨h.skippedLate d seen,fun _ cp => last.transfer cp (h.thresholdRoom d.last),
    fun _ _ => h.skippedClean d⟩
lemma thresholdOnly (le : weight e u ≤ weight e j) :
    OnlyAtEnd w (threshold A S e u) (threshold A S e j) 0 := by
  have size : (threshold A S e u).len ≤ (threshold A S e j).len := by
    have := h.val u
    have := h.val j
    change e (u + 1) - (e u + S.span) + A.len ≤ e (j + 1) - (e j + S.span) + A.len
    omega
  exact ⟨h.thresholdLive j,fun _ cp => ((h.highIff u j).mpr le).transfer cp size,
    fun _ _ _ cp hit => (h.cleanThreshold j).2.2 _ _ cp ((h.cleanThreshold u).occurs hit)⟩

theorem skippedTop (d : Skipped (weight e) (weight e u) i n)
    (seen : Seen (weight e) i (n + 1)) (j : ℕ) :
    weight e j ≤ weight e (i + n) := by
  by_contra! gt
  obtain ⟨t,lo,_,p,q⟩ := OnlyAtEnd.join h.layout.best (h.printedOnly d seen)
    (h.thresholdOnly (d.last.trans gt.le)) (h.printedRoom i n)
  obtain ⟨a,_,end_,_,eq⟩ := h.readPrinted p lo
  rw [← end_,← Nat.add_assoc] at q
  have le := (h.highIff j _).mp q
  rw [eq n (by omega)] at le
  exact gt.not_ge le

theorem chain (d : Skipped (weight e) (weight e u) i n)
    (s : Skipped (weight e) (weight e u) j m)
    (left : Seen (weight e) i (n + 1)) (right : Seen (weight e) j (m + 1))
    (le : m ≤ n) (r : ℕ) (lt : r ≤ m) :
    weight e (i + (n - m + r)) = weight e (j + r) := by
  obtain ⟨t,lo,hi,p,q⟩ := OnlyAtEnd.join h.layout.best (h.printedOnly d left)
    (h.printedOnly s right) (h.printedRoom i n)
  obtain ⟨a,_,ea,_,l⟩ := h.readPrinted p lo
  obtain ⟨b,_,eb,_,f⟩ := h.readPrinted q hi
  have same := h.inc.injective (ea.trans eb.symm)
  rw [← l _ (by omega),← f _ (by omega),show a + (n - m + r) = b + r by omega]
end Stream
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {a b c d t u B M L : ℤ}
namespace Layout
variable (h : Layout w A C R S B M L)
include h
lemma clear (x : ReturnTo w C a b) (l : L ≤ a) (late : L + (b - a) ≤ t)
    (copy : (fragment a b).ends w t) (hit : C.ends w u) (before : u < t) :
    u ≤ t - (b - a) := by
  have span := (h.firstA x.start l).room h.best.toEndPair.flip
  have pieceCopy : Tail w w b t (b - (a + S.span) + A.len) :=
    Tail.sub copy (show b - (a + S.span) + A.len ≤ b - a by omega)
  have atA := (h.rest x l).transfer h.best.toEndPair pieceCopy
  by_contra! bad
  have f := h.firstA hit (by omega)
  have up : u < t - (b - (a + S.span)) := by
    have := h.best.apart _ _ atA.fromA hit
    have := h.best.left.pos
    have := h.best.right.pos
    by_contra! ge
    have := atA.first _ (by omega) hit
    omega
  have := f.first _ up atA.fromA
  omega
lemma lateReturn (x : ReturnTo w C a b) (l : L ≤ a)
    (live : (fragment a b).recurs w) : LateWord w (fragment a b) := by
  exact late_clean h.best.right live (x.span h.best.right) x.hit (L + (b - a))
    (fun _ _ late lit hit before => h.clear x l late lit hit before)
lemma meetEnd (x : ReturnTo w C a b) (y : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (live : (fragment a b).recurs w) :
    ∃ t, (fragment a b).ends w t ∧ (piece A (c + S.span) d).ends w t := by
  have short := h.lateReturn x l live
  have v := h.rest y r
  have span := h.liveAC v (r.trans (h.firstA y.start r).later.le)
  have long := late_piece h.best.toEndPair span
  have size := v.room h.best.toEndPair
  have len := x.span h.best.right
  have := h.best.right.pos
  obtain ⟨i,j,li,_,f,g,lo,hi⟩ := meet h.best short long
    (show A.len + C.len < b - a + (d - (c + S.span) + A.len) by omega) (L + (b - a))
  change j - (d - (c + S.span) + A.len) < i at lo
  change i - (b - a) < j at hi
  rcases lt_trichotomy i j with lt|eq|gt
  · have atI := x.hit.transfer f len
    have := (v.clean h.best.toEndPair).2.2 _ _ g atI lt
    change i ≤ j - (d - (c + S.span) + A.len) at this
    omega
  · subst j
    exact ⟨i,f,g⟩
  have atJ := (v.transfer h.best.toEndPair g).hit
  have := h.clear x l li f atJ gt
  omega

theorem strict (x : ReturnTo w C a b) (y : ReturnTo w C c d)
    (l : L ≤ a) (r : L ≤ c) (live : (fragment a b).recurs w)
    (lt : b - a < d - c) :
    b - a < d - (c + S.span) + A.len ∧ Tail w w b d (b - a) := by
  obtain ⟨t,u,v⟩ := h.meetEnd x y l r live
  change Tail w w b t (b - a) at u
  change Tail w w d t (d - (c + S.span) + A.len) at v
  have big : b - a < d - (c + S.span) + A.len := by
    by_contra! le
    have f := (h.rest y r).transfer h.best.toEndPair (v.trans (u.flip.sub le))
    have := h.best.left.pos
    have := (h.firstA x.start l).first _ (by omega) f.fromA
    omega
  exact ⟨big,u.trans (v.flip.sub big.le)⟩
end Layout
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L t x : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i j n r u : ℕ}
private def crest (A : Marker) (S : Row) (e : ℕ → ℤ) (i n : ℕ) :=
  piece A (e i + S.span) (e (i + 1 + n + 1))

private structure Placed (w : Line) (A : Marker) (S : Row) (e : ℕ → ℤ)
    (i n a : ℕ) : Prop where
  start : (threshold A S e i).ends w (e a)
  steps : ∀ r, r ≤ n → weight e (a + r) = weight e (i + 1 + r)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma headSpan (i : ℕ) : (threshold A S e i).len ≤ e (i + 1) - e i := by
  have := (h.layout.firstA (h.step i).start (h.late i)).room h.layout.best.toEndPair.flip
  change e (i + 1) - (e i + S.span) + A.len ≤ e (i + 1) - e i
  omega
lemma crestSpan (i n : ℕ) :
    (printed C e (i + 1) (n + 1)).len ≤ (crest A S e i n).len := by
  have := (h.cleanThreshold i).1
  change C.len ≤ e (i + 1) - (e i + S.span) + A.len at this
  change e (i + 1 + (n + 1)) - e (i + 1) + C.len ≤ e (i + 1 + n + 1) - (e i + S.span) + A.len
  rw [← Nat.add_assoc]
  omega

theorem place (cp : (crest A S e i n).ends w t)
    (late : e 1 + (crest A S e i n).len ≤ t) :
    ∃ a, 0 < a ∧ e (a + n + 1) = t ∧
      t - (crest A S e i n).len = e a - (threshold A S e i).len ∧
      Placed w A S e i n a := by
  have sub := h.crestSpan i n
  have short : (printed C e (i + 1) (n + 1)).ends w t := Tail.sub cp sub
  obtain ⟨a,pos,end_,left,eq⟩ := h.readPrinted short (by omega)
  rw [← Nat.add_assoc] at end_
  rw [← Nat.add_assoc] at left
  refine ⟨a,pos,end_,?_,?_,fun r hr => eq r (by omega)⟩
  · change t - (e (i + 1 + n + 1) - (e i + S.span) + A.len) =
      e a - (e (i + 1) - (e i + S.span) + A.len)
    omega
  have hi := h.inc.monotone (show i + 1 ≤ i + 1 + n + 1 by omega)
  change Tail w w (e (i + 1 + n + 1)) t (e (i + 1 + n + 1) - (e i + S.span) + A.len) at cp
  have head : (threshold A S e i).ends w (e (i + 1)) := (threshold A S e i).here w
  rw [left]
  refine head.copy cp ?_ hi
  change e (i + 1 + n + 1) - (e (i + 1 + n + 1) - (e i + S.span) + A.len)
    ≤ e (i + 1) - (e (i + 1) - (e i + S.span) + A.len)
  omega
lemma inCrest (v : Placed w A S e i n a)
    (hit : (threshold A S e u).ends w x)
    (early : ∀ r, r < n → weight e (i + 1 + r) < weight e u)
    (lt : x < e (a + n + 1)) : x ≤ e a := by
  by_contra! bad
  have atX := (h.cleanThreshold u).occurs hit
  obtain ⟨b,_,be⟩ := h.coding.toTrace.cover (n := a + n + 1) atX
    ((h.inc.monotone (Nat.zero_le a)).trans bad.le) lt.le
  have ab : a < b := h.inc.lt_iff_lt.mp (by omega)
  have bn : b < a + n + 1 := h.inc.lt_iff_lt.mp (by omega)
  have l := early (b - 1 - a) (by omega)
  rw [← v.steps _ (by omega),show a + (b - 1 - a) = b - 1 by omega] at l
  have big : weight e u ≤ weight e (b - 1) := by
    rw [← h.highIff,show b - 1 + 1 = b by omega,be]
    exact hit
  exact l.not_ge big
end Stream
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L t x d : ℤ}
variable {e : ℕ → ℤ} {a b i j n r u : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma crestRoom (i n : ℕ) : A.len + C.len < (crest A S e i n).len :=
  (h.printedRoom (i + 1) n).trans_le (h.crestSpan i n)
end Stream
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L d : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i j n r u : ℕ}

private structure NewEnd (D : ℕ → ℕ) (i n : ℕ) : Prop where
  pos : 0 < n
  high : D (i + 1 + n) < D i
  diff : ∀ r, r < n → D (i + 1 + r) ≠ D (i + 1 + n)
  rise : D (i + n) < D (i + 1 + n)
  seen : Seen D i (n + 2)

private def NewEndSpec (D : ℕ → ℕ) (i n : ℕ) : Prop :=
  (0 < n) ∧
  (D (i + 1 + n) < D i) ∧
  (∀ r, r < n → D (i + 1 + r) ≠ D (i + 1 + n)) ∧
  (D (i + n) < D (i + 1 + n)) ∧
  (Seen D i (n + 2))

lemma NewEnd.iff_spec (D : ℕ → ℕ) (i n : ℕ) :
    NewEnd D i n ↔ NewEndSpec D i n := by
  unfold NewEndSpec
  exact ⟨fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩,
    fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma freshLive (p : NewEnd (weight e) i n) : (crest A S e i n).recurs w := by
  have seen := h.printedLive p.seen
  have room := h.headSpan i
  have := h.layout.best.right.pos
  change e (i + 1) - (e i + S.span) + A.len ≤ e (i + 1) - e i at room
  refine tail_recur seen ?_ ?_
  · change (crest A S e i n).ends w (e (i + (n + 2)))
    rw [show i + (n + 2) = i + 1 + n + 1 by omega]
    exact (crest A S e i n).here w
  change e (i + 1 + n + 1) - (e i + S.span) + A.len ≤ e (i + (n + 2)) - e i + C.len
  rw [show i + (n + 2) = i + 1 + n + 1 by omega]
  omega
lemma freshMiddle (p : NewEnd (weight e) i n) (v : Placed w A S e i n a)
    (sq : SqAt w (e (a + n + 1)) d)
    (mark : (threshold A S e u).ends w (e b))
    (high : weight e (i + 1 + n) < weight e u)
    (lt : b < a + n) (mid : e (a + n + 1) - d = e b) : False := by
  have live : (fragment (e (i + 1 + n)) (e (i + 1 + n + 1))).recurs w := by
    refine tail_recur (h.freshLive p) ((fragment _ _).here w) ?_
    have := h.inc.monotone (show i + 1 ≤ i + 1 + n by omega)
    have := (h.layout.rest (h.step i) (h.late i)).later
    have := h.layout.best.left.pos
    change e (i + 1 + n + 1) - e (i + 1 + n) ≤ e (i + 1 + n + 1) - (e i + S.span) + A.len
    omega
  have room := h.inc.monotone (show b + 1 ≤ a + n by omega)
  have span := (h.step b).span h.layout.best.right
  have last := (h.step (a + n)).later
  have hit := (h.step (a + n)).start.copy sq.tail.flip (by omega) last.le
  have := h.val u
  have := h.val (i + 1 + n)
  have len : e (i + 1 + n + 1) - e (i + 1 + n) < (threshold A S e u).len :=
    (h.layout.strict (h.step (i + 1 + n)) (h.step u) (h.late _) (h.late _) live (by omega)).1
  have := v.steps n le_rfl
  have := h.val (a + n)
  have := (h.cleanThreshold u).2.2 _ _ mark hit (by omega)
  omega

theorem freshHard (p : NewEnd (weight e) i n) (v : Placed w A S e i n a)
    (sq : SqAt w (e (a + n + 1)) d) :
    (threshold A S e i).len + e (a + n + 1) - e a ≤ d := by
  have atEnd := (h.highIff (i + 1 + n) (a + n)).mpr (v.steps n le_rfl).ge
  have hard := (h.cleanThreshold (i + 1 + n)).hardEnd h.layout.best.right
  have mid := (atEnd.square hard sq).2
  have hit := (h.cleanThreshold (i + 1 + n)).occurs mid
  have pos := sq.1
  have := p.pos
  rcases lt_trichotomy (e (a + n + 1) - d) (e a) with lt|eq|gt
  · have := (h.cleanThreshold i).2.2 _ _ v.start hit lt
    omega
  · exact False.elim (h.freshMiddle p v sq v.start p.high (by omega) eq)
  obtain ⟨b,_,be⟩ := h.coding.toTrace.cover (n := a + n + 1) hit
    ((h.inc.monotone (Nat.zero_le a)).trans gt.le) (by omega)
  have ab : a < b := h.inc.lt_iff_lt.mp (by omega)
  have bn : b ≤ a + n := by
    have := h.inc.lt_iff_lt.mp (show e b < e (a + n + 1) by omega)
    omega
  have le : weight e (i + 1 + n) ≤ weight e (b - 1) := by
    rw [← h.highIff,show b - 1 + 1 = b by omega,be]
    exact mid
  have same := v.steps (b - 1 - a) (by omega)
  rw [show a + (b - 1 - a) = b - 1 by omega] at same
  have diff := p.diff (b - 1 - a) (by omega)
  have high : weight e (i + 1 + n) < weight e (b - 1) := by omega
  have before : b < a + n := by
    by_contra! ge
    have := p.rise
    rw [show i + 1 + (b - 1 - a) = i + n by omega] at same
    omega
  have mk : (threshold A S e (b - 1)).ends w (e b) := by
    have start := (threshold A S e (b - 1)).here w
    change (threshold A S e (b - 1)).ends w (e (b - 1 + 1)) at start
    rwa [show b - 1 + 1 = b by omega] at start
  exact False.elim (h.freshMiddle p v sq mk high before be.symm)
end Stream
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L t : ℤ}
variable {e : ℕ → ℤ} {a b i j m n r u : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem freshLate (p : NewEnd (weight e) i n) : LateWord w (crest A S e i n) := by
  have room := h.crestRoom i n
  have := h.layout.best.left.pos
  have := h.layout.best.right.pos
  refine ⟨h.freshLive p,by omega,(h.step (i + 1 + n)).hit.low h.layout.best.right,
    e 1 + (crest A S e i n).len,?_⟩
  intro t l cp d sq
  obtain ⟨a,_,rfl,len,v⟩ := h.place cp l
  have := h.freshHard p v sq
  omega
lemma freshAlign (v : Placed w A S e i n a)
    (hi : ∀ r, r ≤ n → weight e (i + 1 + r) < weight e u)
    (hit : (threshold A S e u).ends w t)
    (lo : e a - (threshold A S e i).len < t)
    (up : t - (threshold A S e u).len < e (a + n + 1)) : t = e a := by
  rcases lt_trichotomy t (e (a + n + 1)) with lt|eq|gt
  · have le := h.inCrest v hit (fun r l => hi r l.le) lt
    refine le.antisymm (le_of_not_gt ?_)
    intro early
    exact lo.not_ge ((h.cleanThreshold i).2.2 _ _ v.start ((h.cleanThreshold u).occurs hit) early)
  · subst t
    have le := (h.highIff u (a + n)).mp hit
    have := v.steps n le_rfl
    have := hi n le_rfl
    omega
  exact False.elim (up.not_ge ((h.cleanThreshold u).2.2 _ _ hit (h.step (a + n)).hit gt))

theorem sameNew (p : NewEnd (weight e) i n) (q : NewEnd (weight e) j m)
    (hi : ∀ r, r ≤ n → weight e (i + 1 + r) < weight e j)
    (hj : ∀ r, r ≤ m → weight e (j + 1 + r) < weight e i)
    (r : ℕ) (l : r ≤ n) (s : r ≤ m) :
    weight e (i + 1 + r) = weight e (j + 1 + r) := by
  have room := h.crestRoom i n
  have := (h.freshLate q).pos
  let T := max (e 1 + (crest A S e i n).len) (e 1 + (crest A S e j m).len)
  obtain ⟨x,y,lx,ly,f,g,lo,up⟩ := meet h.layout.best (h.freshLate p)
    (h.freshLate q) (by omega) T
  obtain ⟨a,_,ea,left,v⟩ := h.place f ((le_max_left _ _).trans lx)
  obtain ⟨b,_,eb,right,d⟩ := h.place g ((le_max_right _ _).trans ly)
  have same : e a = e b := by
    rcases le_total (e a) (e b) with le|le
    · have := (h.thresholdLive i).pos
      exact (h.freshAlign v hi d.start (by omega) (by omega)).symm
    have := (h.thresholdLive j).pos
    exact h.freshAlign d hj v.start (by omega) (by omega)
  rw [← v.steps r l,← d.steps r s,h.inc.injective same]
end Stream
end Isolated

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {a b c d f g t u k m B M L : ℤ}
variable {e : ℕ → ℤ} {i j x y : ℕ}
lemma reverse (z : Restored w b d k) : Restored w d b k := by
  refine ⟨z.pos,z.copy.flip,z.left,?_⟩
  intro h gt cp low
  apply z.maximal h gt cp.flip
  have := z.pos
  rw [sub_eq_add_neg,cp _ le_rfl (by omega),← sub_eq_add_neg,low]
namespace Layout
variable (h : Layout w A C R S B M L)
include h
lemma below (p : ReturnTo w C a b) (q : ReturnTo w C c d)
    (v : ReturnTo w C f g) (l : L ≤ a) (r : L ≤ c) (s : L ≤ f)
    (lt : b - a < d - c) (more : b - a < g - f) (z : Restored w b d k) :
    k < g - (f + S.span) + A.len := by
  rcases le_total (d - c) (g - f) with le|le
  · have := (h.slot p q l r lt z).2
    omega
  by_contra! bad
  exact h.noLonger p v l s more ((h.terminal v q s r le).trans (z.copy.flip.sub bad))
lemma limited (p : ReturnTo w C a b) (q : ReturnTo w C c d)
    (lt : b - a < d - c) (z : Restored w b d k) : k < b - a + C.len := by
  by_contra! bad
  have := p.span h.best.right
  have := h.best.right.pos
  have cp := p.start.copy z.copy (by omega) (by omega)
  have := q.first _ (by omega) cp
  omega
lemma transferShort (p : ReturnTo w C a b) (v : ReturnTo w C f g)
    (l : L ≤ a) (s : L ≤ f) (eq : b - a = g - f)
    (fit : k ≤ b - a + C.len) : Tail w w b g k := by
  have tail := ((h.same p v l s).mpr eq).2.tail
  rw [show a + (b - a) = b by omega,show f + (b - a) = g by omega] at tail
  intro i lo hi
  by_cases last : -(b - a) ≤ i
  · exact tail i last hi
  have cp := p.start.same v.start (b - a + i) (by omega) (by omega)
  rwa [show a + (b - a + i) = b + i by omega,show f + (b - a + i) = g + i by omega] at cp
lemma transferLong (p : ReturnTo w C a b) (q : ReturnTo w C c d)
    (v : ReturnTo w C f g) (l : L ≤ a) (r : L ≤ c) (s : L ≤ f)
    (lt : b - a < d - c) (more : b - a < g - f) (z : Restored w b d k) :
    Tail w w d g k := by
  rcases le_total (d - c) (g - f) with le|le
  · exact (h.terminal q v r s le).sub (h.slot p q l r lt z).2.le
  exact (h.terminal v q s r le).flip.sub (h.below p q v l r s lt more z).le
end Layout

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma less (lt : weight e i < weight e j) : e (i + 1) - e i < e (j + 1) - e j := by
  rw [← h.val,← h.val]
  exact Int.ofNat_lt.mpr lt
lemma below (lt : weight e i < weight e j) (more : weight e i < weight e x)
    (z : Restored w (e (i + 1)) (e (j + 1)) k) :
    k < e (x + 1) - (e x + S.span) + A.len :=
  h.layout.below (h.step i) (h.step j) (h.step x) (h.late _) (h.late _) (h.late _)
    (h.less lt) (h.less more) z
lemma above (lt : weight e i < weight e j)
    (z : Restored w (e (i + 1)) (e (j + 1)) k) :
    e (i + 1) - (e i + S.span) + A.len < k :=
  (h.layout.slot (h.step i) (h.step j) (h.late _) (h.late _) (h.less lt) z).1
lemma separated (lt : weight e i < weight e j) (more : weight e i < weight e x)
    (other : weight e x < weight e y) (z : Restored w (e (i + 1)) (e (j + 1)) k)
    (v : Restored w (e (x + 1)) (e (y + 1)) m) : k < m :=
  (h.below lt more z).trans (h.above other v)
lemma transport (lt : weight e i < weight e j) (other : weight e x < weight e y)
    (eq : weight e i = weight e x)
    (z : Restored w (e (i + 1)) (e (j + 1)) k) :
    Tail w w (e (x + 1)) (e (y + 1)) k ∧ w (e (y + 1) - k) = 2 := by
  have p := h.step i
  have q := h.step j
  have lim := h.layout.limited p q (h.less lt) z
  have same := ((h.literal i x).mpr eq).1
  have short := h.layout.transferShort p (h.step x) (h.late _) (h.late _) same lim.le
  have long := h.layout.transferLong p q (h.step y) (h.late _) (h.late _) (h.late _)
    (h.less lt) (h.less (lt_of_eq_of_lt eq other)) z
  refine ⟨short.flip.trans (z.copy.trans long),?_⟩
  have := z.pos
  rw [sub_eq_add_neg,← long _ le_rfl (by omega),← sub_eq_add_neg,z.low]

theorem unique (lt : weight e i < weight e j) (other : weight e x < weight e y)
    (eq : weight e i = weight e x)
    (z : Restored w (e (i + 1)) (e (j + 1)) k)
    (v : Restored w (e (x + 1)) (e (y + 1)) m) : k = m := by
  obtain ⟨s,l⟩ := h.transport lt other eq z
  obtain ⟨t,r⟩ := h.transport other lt eq.symm v
  exact le_antisymm (v.le s l) (z.le t r)
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {a b c d B M L : ℤ}
variable {e : ℕ → ℤ} {i j n p : ℕ}
lemma trim_cube (v : Actual w B M) (late : 4 * B ≤ a) (fit : c - b ≤ b - a)
    (pos : b < c) (eq : d - c = c - b) (low : w d = 2)
    (x : Tail w w b c (c - b)) (y : Tail w w c d (d - c)) : False := by
  have cube : CuAt w d (c - b) := by
    refine ⟨by omega,?_⟩
    intro i lo hi
    by_cases early : i < b
    · have e := x (i - b) (by omega) (by omega)
      rwa [show b + (i - b) = i by omega,show c + (i - b) = i + (c - b) by omega] at e
    have e := y (i - c) (by omega) (by omega)
    rwa [show c + (i - c) = i by omega,show d + (i - c) = i + (c - b) by omega] at e
  have := v.bp
  have := v.force _ _ (by omega) (by omega) cube
  omega

private structure EndsLike (w : Line) (a b c d : ℤ) : Prop where
  le : b - a ≤ d - c
  same : Tail w w b d (b - a)
lemma EndsLike.append {x y : ℤ} (s : EndsLike w a b c d)
    (t : EndsLike w b x d y) (eq : x - b = y - d) : EndsLike w a x c y := by
  have := s.le
  refine ⟨by omega,?_⟩
  intro k l r
  by_cases inside : -(x - b) ≤ k
  · exact t.same k inside r
  have lit := s.same (x - b + k) (by omega) (by omega)
  rwa [show b + (x - b + k) = x + k by omega,
    show d + (x - b + k) = y + k by omega] at lit
lemma EndsLike.impossible (v : Actual w B M) (late : 4 * B ≤ a)
    (pos : b < c) (low : w d = 2)
    (x : EndsLike w b c a b) (y : EndsLike w b c c d)
    (z : EndsLike w c d b c) : False :=
  trim_cube v late x.le pos (le_antisymm z.le y.le) low x.same.flip z.same.flip
namespace Stream
open Layout
variable (h : Stream w A C R S B M L e)
include h
lemma gap (i : ℕ) : cut S (e (i + 1)) - cut S (e i) = (weight e i : ℤ) := by
  rw [h.val]
  unfold cut
  omega
lemma one (i j : ℕ) (le : weight e i ≤ weight e j) :
    EndsLike w (cut S (e i)) (cut S (e (i + 1))) (cut S (e j)) (cut S (e (j + 1))) := by
  have intLe : (weight e i : ℤ) ≤ (weight e j : ℤ) := Int.ofNat_le.mpr le
  constructor
  · rwa [h.gap,h.gap]
  rw [h.gap,h.val]
  rw [h.val,h.val] at intLe
  exact h.layout.nested (h.step i) (h.step j) (h.late i) (h.late j) intLe
lemma stack (i j n : ℕ) (first : weight e i ≤ weight e j)
    (copy : ∀ r, 0 < r → r < n → weight e (i + r) = weight e (j + r)) :
    EndsLike w (cut S (e i)) (cut S (e (i + n))) (cut S (e j)) (cut S (e (j + n))) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero]
    exact ⟨by omega,fun _ l r => by omega⟩
  | succ n ih =>
    by_cases zero : n = 0
    · subst n
      exact h.one i j first
    have prev := ih (fun r l u => copy r l (Nat.lt_succ_of_lt u))
    have eq := copy n (Nat.pos_of_ne_zero zero) (Nat.lt_succ_self n)
    have last := h.one (i + n) (j + n) eq.le
    rw [Nat.add_succ,Nat.add_succ]
    exact prev.append last (by rw [h.gap,h.gap,eq])
lemma cut_late (i : ℕ) : 4 * B ≤ cut S (e i) := by
  have := (h.layout.firstA (h.step i).start (h.late i)).later
  have := h.layout.start.trans (h.late i)
  unfold cut
  omega
lemma cut_inc {i j : ℕ} (lt : i < j) : cut S (e i) < cut S (e j) := by
  have := h.inc lt
  unfold cut
  omega

theorem ordered (i p : ℕ) (hp : 0 < p)
    (eq : ∀ r, 0 < r → r < 2 * p → weight e (i + r) = weight e (i + p + r)) :
    weight e i < weight e (i + p) := by
  by_contra! bad
  have mid : weight e (i + p) = weight e (i + p + p) := eq p hp (by omega)
  have later (r : ℕ) (_lo : 0 < r) (lt : r < p) :
      weight e (i + p + r) = weight e (i + p + p + r) := by
    rw [Nat.add_assoc i p r,Nat.add_assoc (i + p) p r]
    exact eq _ (by omega) (by omega)
  exact EndsLike.impossible h.layout.actual (h.cut_late i)
    (h.cut_inc (show i + p < i + p + p by omega))
    (h.layout.two (h.step (i + p + p + p)).start (h.late _))
    (h.stack (i + p) i p bad (fun r l u => (eq r l (by omega)).symm))
    (h.stack (i + p) (i + p + p) p mid.le later)
    (h.stack (i + p + p) (i + p) p mid.ge (fun r l u => (later r l u).symm))

theorem cube_free (i p : ℕ) (hp : 0 < p)
    (eq : ∀ r, r < 2 * p → weight e (i + r) = weight e (i + r + p)) : False := by
  have lt := h.ordered i p hp (by
    intro r _ hi
    rw [show i + p + r = i + r + p by omega]
    exact eq r hi)
  exact lt.ne (eq 0 (by omega))
end Stream
end Isolated

namespace Isolated
open F3Trace CurlingAudit.Delay
variable {w : Line} {A C : Marker} {R S : Row} {B M L j s p f : ℤ}
variable {e : ℕ → ℤ} {i n q r u t x y : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma offers : ∃ N, Offers w C e B N :=
  h.coding.toTrace.offers h.layout.actual h.layout.best.right (h.layout.start.trans (h.late 0))
lemma firstCopy (lt : weight e i < weight e t) :
    Tail w w (e (i + 1)) (e (t + 1)) (e (i + 1) - (e i + S.span) + A.len + 1) ∧
    w (e (t + 1) - (e (i + 1) - (e i + S.span) + A.len + 1)) = 2 := by
  have gap := h.less lt
  have v := h.layout
  have u := h.step i
  have a := v.firstA u.start (h.late i)
  have cp := v.terminal u (h.step t) (h.late i) (h.late t) gap.le
  have b := (v.rest u (h.late i)).transfer v.best.toEndPair cp
  have lo := preceded v.actual v.best v.live a.hit ((h.late i).trans a.later.le)
  have := h.late t
  have := a.later
  have hi := preceded v.actual v.best v.live b.fromA (by omega)
  have := v.best.left.pos
  refine ⟨joinLeft cp (a.hit.same b.fromA) (by omega) (by omega) lo hi,?_⟩
  rwa [show e (t + 1) - (e (i + 1) - (e i + S.span) + A.len + 1) =
    e (t + 1) - (e (i + 1) - (e i + S.span)) - A.len - 1 by omega]
lemma rise (pos : 0 < q) (path : Trail (weight e) u q) :
    weight e u < weight e (u + q) := by
  apply h.ordered u q pos
  intro r l m
  rw [show u + q + r = u + r + q by omega]
  exact path _ (by omega) (by omega)
lemma copyPrefix (a : weight e i = weight e x) (b : weight e t = weight e y)
    (li : e i + s < e (i + 1)) (lt : e t + s < e (t + 1))
    (cp : Block w w (e i) (e t) s) : Block w w (e x) (e y) s := by
  have left := (h.coding.code _ _).mp a
  have right := (h.coding.code _ _).mp b
  intro k lo hi
  rw [← left.2 k lo (by omega),← right.2 k lo (by omega)]
  exact cp k lo hi

theorem safe (pos : 0 < q) (path : Trail (weight e) u q)
    (common : Block w w (e (u + 2 * q)) (e (u + 3 * q)) s) :
    e (u + 1) - (e u + S.span) + A.len < e (u + q + 1) - e (u + q) - s := by
  have up := h.rise pos path
  have strict := h.less up
  obtain ⟨cp,low⟩ := h.firstCopy up
  have eq : weight e (u + q) = weight e (u + 2 * q) := by
    rw [show u + 2 * q = u + q + q by omega]
    exact path _ (by omega) (by omega)
  have first := (h.coding.code _ _).mp eq
  let k := e (u + 1) - (e u + S.span) + A.len + 1
  let lag := e (u + q + 1) - e (u + q) - k
  have hk : k = e (u + 1) - (e u + S.span) + A.len + 1 := rfl
  have hl : lag = e (u + q + 1) - e (u + q) - k := rfl
  change w (e (u + q + 1) - k) = 2 at low
  change Tail w w (e (u + 1)) (e (u + q + 1)) k at cp
  have room := (h.layout.firstA (h.step u).start (h.late u)).room h.layout.best.toEndPair.flip
  have inside := (h.layout.rest (h.step u) (h.late u)).later
  have pa := h.layout.best.left.pos
  have nn : 0 ≤ lag := by omega
  have fit := fitsOfLow h.layout.actual cp (by omega) low
  by_contra! bad
  have lt : lag < s := by omega
  have high := h.coding.force h.layout.actual h.good (s := lag) (by omega) pos path
    (by rwa [show e (u + q + 1) - e (u + q) - lag = k by omega])
    (fun i lo hi => common i lo (hi.trans lt)) (by omega)
  rw [← common lag nn lt,← first.2 lag nn (by omega),
    show e (u + q) + lag = e (u + q + 1) - k by omega,low] at high
  omega
omit h in
lemma copiedTrail (path : Trail (weight e) u q)
    (same : Copy (weight e) u t (3 * q)) : Trail (weight e) t q := by
  intro k l r
  have first := same (k - t) (by omega) (by omega)
  have second := same (k - t + q) (by omega) (by omega)
  rw [show t + (k - t) = k by omega] at first
  rw [show t + (k - t + q) = k + q by omega,← Nat.add_assoc] at second
  exact first.symm.trans ((path _ (by omega) (by omega)).trans second)

theorem complete (v : F3Trace.Window w C e n j p s f B q 0) (start : n = u + 3 * q) :
    CurlingAudit.Delay.Complete (weight e) u q := by
  subst n
  have pos := v.pos
  have path := v.trail h.coding rfl (u := u) rfl
  have inc := h.rise pos path
  have mid : weight e (u + q) = weight e (u + 2 * q) := by
    rw [show u + 2 * q = u + q + q by omega]
    exact path _ (by omega) (by omega)
  have pay := v.completeFrom h.layout.actual h.good rfl (u := u) rfl
  have fork := v.fork
  rw [show u + 3 * q - q = u + 2 * q by omega] at pay fork
  refine ⟨⟨pos,?_⟩,inc,?_⟩
  · intro a l r
    rw [show u + q + a = u + a + q by omega]
    exact path _ (by omega) (by omega)
  intro t same
  by_contra! bad
  have top := h.below (lt_of_lt_of_eq inc mid) bad pay
  have at2 := same (2 * q) (by omega) (by omega)
  have at3 := same (3 * q) (by omega) le_rfl
  have pref := h.copyPrefix at2 at3 fork.before fork.bound fork.common.flip
  have other := h.safe pos (copiedTrail path same) pref
  have at1 := same q pos (by omega)
  have ident := ((h.coding.code _ _).mp (mid.symm.trans at1)).1
  omega
end Stream
end Isolated

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {a b c d f g j k B M L : ℤ}
variable {e : ℕ → ℤ} {u v x y t i n : ℕ}
private def Earlier (w : Line) (C : Marker) (e : ℕ → ℤ) (x y : ℕ) : Prop :=
  ∃ u v j, weight e u = x ∧ weight e v = y ∧
    ForkAt w C (e v) (e (v + 1)) (e u) (e (u + 1)) j

private def EarlierSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (x y : ℕ) : Prop :=
  ∃ u v j, weight e u = x ∧ weight e v = y ∧
    ForkAtSpec w C (e v) (e (v + 1)) (e u) (e (u + 1)) j

lemma Earlier.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (x y : ℕ) :
    Earlier w C e x y ↔ EarlierSpec w C e x y := by
  unfold Earlier EarlierSpec
  simp only [← ForkAt.iff_spec]

private noncomputable def predecessors (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (y : ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.range (2 * B).toNat).filter fun x => Earlier w C e x y
private noncomputable def price (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (y : ℕ) :=
  (predecessors w C e B y).card

private noncomputable def costOf (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ)
    (y : ℕ) : ℕ := by
  classical
  exact ((Finset.range (2 * B).toNat).filter fun x => EarlierSpec w C e x y).card

lemma costOf_eq (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) :
    price w C e B = costOf w C e B := by
  classical
  funext y
  unfold price costOf predecessors
  apply congrArg Finset.card
  exact Finset.filter_congr (fun x _ => Earlier.iff_spec w C e x y)

lemma relay (h : ForkAt w C a b c d j) (q : ForkAt w C c d f g k) :
    ∃ s, ForkAt w C a b f g s := by
  rcases lt_trichotomy j k with lt|eq|gt
  · have := q.before
    refine ⟨j,h.left,q.right,h.nn,h.bound,by omega,?_,h.high,?_⟩
    · intro i lo hi
      exact (h.common i lo hi).trans (q.common i lo (hi.trans lt))
    exact (q.common _ h.nn lt).symm.trans h.low
  · subst k
    have := h.low
    have := q.high
    omega
  have := h.bound
  refine ⟨k,h.left,q.right,q.nn,by omega,q.before,?_,?_,q.low⟩
  · intro i lo hi
    exact (h.common i lo (hi.trans gt)).trans (q.common i lo hi)
  exact (h.common _ q.nn gt).trans q.high
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma finite : CurlingWords.FiniteLetters (weight e) := by
  refine ⟨(2 * B).toNat,?_⟩
  intro i
  have := h.small i
  omega
lemma moveFork (fork : ForkAt w C (e u) (e (u + 1)) (e v) (e (v + 1)) j)
    (l : weight e u = weight e x) (r : weight e v = weight e y) :
    ForkAt w C (e x) (e (x + 1)) (e y) (e (y + 1)) j := by
  obtain ⟨left,cp⟩ := (h.literal _ _).mpr l
  obtain ⟨right,diff⟩ := (h.literal _ _).mpr r
  have := fork.bound
  have := fork.before
  refine ⟨h.step x,h.step y,fork.nn,by omega,by omega,
    h.copyPrefix l r fork.bound fork.before fork.common,?_,?_⟩
  · exact (cp _ fork.nn (by omega)).symm.trans fork.high
  exact (diff _ fork.nn (by omega)).symm.trans fork.low
lemma earlierTrans (p : Earlier w C e x y) (q : Earlier w C e y t) :
    Earlier w C e x t := by
  obtain ⟨i,m,j,lo,hi,fork⟩ := p
  obtain ⟨l,n,k,eq,top,g⟩ := q
  have left := h.moveFork g (x := n) (y := m) rfl (eq.trans hi.symm)
  obtain ⟨s,v⟩ := relay left fork
  exact ⟨i,n,s,lo,top,v⟩
lemma earlierNe (p : Earlier w C e x y) : x ≠ y := by
  obtain ⟨i,m,_,lo,hi,fork⟩ := p
  intro eq
  exact h.coding.different fork (hi.trans (eq.symm.trans lo.symm))
lemma pred (x y : ℕ) : x ∈ predecessors w C e B y ↔ Earlier w C e x y := by
  classical
  unfold predecessors
  rw [Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right,fun p => ⟨?_,p⟩⟩
  obtain ⟨i,_,_,lo,_⟩ := p
  have := h.small i
  omega
lemma cost (p : Earlier w C e x y) : price w C e B x < price w C e B y := by
  unfold price
  apply Finset.card_lt_card
  constructor
  · intro b hb
    exact (h.pred _ _).mpr (h.earlierTrans ((h.pred _ _).mp hb) p)
  intro rev
  have bad := (h.pred x x).mp (rev ((h.pred x y).mpr p))
  exact h.earlierNe bad rfl
lemma forkPrice (f : ForkAt w C (e u) (e (u + 1)) (e v) (e (v + 1)) j) :
    price w C e B (weight e v) < price w C e B (weight e u) :=
  h.cost ⟨v,u,j,rfl,rfl,f⟩
lemma priceFork (lt : price w C e B (weight e v) < price w C e B (weight e u)) :
    ∃ j, ForkAt w C (e u) (e (u + 1)) (e v) (e (v + 1)) j := by
  have ne : e (u + 1) - e u ≠ e (v + 1) - e v := by
    intro eq
    rw [(h.literal u v).mp ((h.layout.same (h.step u) (h.step v)
      (h.late _) (h.late _)).mpr eq)] at lt
    exact lt_irrefl _ lt
  obtain ⟨j,_,f⟩ := h.layout.fork (h.step u) (h.step v) (h.late _) (h.late _) ne
  rcases f with yes|bad
  · exact ⟨j,yes⟩
  exact False.elim (lt_asymm lt (h.forkPrice bad))
lemma priceEq (eq : price w C e B (weight e v) = price w C e B (weight e u)) :
    weight e v = weight e u := by
  by_contra diff
  have ne : e (v + 1) - e v ≠ e (u + 1) - e u := by
    rw [← h.val,← h.val]
    omega
  obtain ⟨_,_,f⟩ := h.layout.fork (h.step v) (h.step u) (h.late _) (h.late _) ne
  rcases f with left|right
  · exact (h.forkPrice left).ne eq.symm
  exact (h.forkPrice right).ne eq
end Stream
end Isolated

namespace Isolated
open F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t : ℕ}

private structure Chosen (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ)
    (x : ℕ → ℕ) (a n : ℕ) : Prop where
  text : ∀ i, i ≤ n → weight e (a + i) = x i
  offers : ∀ b j, ForkAt w C (e (a + n)) (e (a + n + 1)) (e b) (e (b + 1)) j →
    ∃ p s f q r, F3Trace.Window w C e (a + n) j p s f B q r
  fit : ∀ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r → 2 * q ≤ n + r
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma chooseWord (actual : Often (weight e) x (n + 1))
    (least : Cheapest (weight e) (price w C e B) x n) (N : ℕ) :
    ∃ a, N ≤ a ∧ Chosen w C e B x a n := by
  obtain ⟨K,off⟩ := h.offers
  obtain ⟨J,ok⟩ := h.finite.settled (n + 1)
  obtain ⟨a,late,text⟩ := actual (N + K + 3 * J + n + 2)
  refine ⟨a,by omega,fun i l => text i (by omega),off _ (by omega),?_⟩
  intro j p s f q r v
  by_contra! short
  have bit := v.small
  have len := v.fits
  have pos := v.pos
  have after : J ≤ a - q := by omega
  have other := (ok (a - q) after).next (i := n) (by omega)
  have prefixEq (i : ℕ) (l : i < n) : weight e (a - q + i) = x i := by
    have copy := h.trail v (i := a - q + i) (by omega) (by omega)
    rw [show a - q + i + q = a + i by omega] at copy
    exact copy.trans (text i (by omega))
  have low := least _ (other.change prefixEq)
  change price w C e B (x n) ≤ price w C e B (weight e (a - q + n)) at low
  rw [← text n (by omega),show a - q + n = a + n - q by omega] at low
  exact (h.forkPrice v.fork).not_ge low
lemma chosenFork (u : Chosen w C e B x a n)
    (lt : price w C e B (weight e b) < price w C e B (x n)) :
    ∃ j p s f q r, ForkAt w C (e (a + n)) (e (a + n + 1)) (e b) (e (b + 1)) j ∧
      F3Trace.Window w C e (a + n) j p s f B q r := by
  rw [← u.text n le_rfl] at lt
  obtain ⟨j,g⟩ := h.priceFork lt
  obtain ⟨p,s,f,q,r,v⟩ := u.offers _ _ g
  exact ⟨j,p,s,f,q,r,g,v⟩
lemma chosenTest (u : Chosen w C e B x a n)
    (v : F3Trace.Window w C e (a + n) j p s f B q r) (big : 2 ≤ q) :
    CurlingCycle.Test x n q r := by
  refine ⟨v.small,big,u.fit _ _ _ _ _ _ v,?_⟩
  intro i lo hi
  rw [← u.text i (by omega),← u.text (i + q) hi.le,← Nat.add_assoc]
  exact h.trail v (by omega) (by omega)
lemma completeLess (v : F3Trace.Window w C e n j p s f B q 0) :
    weight e (n - 3 * q) < weight e (n - q) := by
  have fit := v.fits
  have pos := v.pos
  have g := h.complete v (u := n - 3 * q) (by omega)
  have eq := g.eqn q pos (by omega)
  rw [show n - q = n - 3 * q + q + q by omega,← eq]
  exact g.lower

theorem chosenPaid (u : Chosen w C e B x a n)
    (v : F3Trace.Window w C e (a + n) j p s f B q r) (big : 2 ≤ q) :
    CurlingCycle.Paid x n q r := by
  refine ⟨h.chosenTest u v big,?_,?_⟩
  · intro full fit
    subst r
    have cmp := h.completeLess v
    rw [show a + n - 3 * q = a + (n - 3 * q) by omega,
      show a + n - q = a + (n - q) by omega,u.text _ (by omega),u.text _ (by omega)] at cmp
    exact cmp
  intro partial_ fit
  subst r
  have cmp := h.after v big
  rw [show a + n - q + 1 = a + (n - q + 1) by omega,
    show a + n + 1 - 3 * q = a + (n + 1 - 3 * q) by omega,
    u.text _ (by omega),u.text _ (by omega)] at cmp
  exact cmp
lemma localFull (u : Chosen w C e B x a n)
    (v : F3Trace.Window w C e (a + n) j p s f B 1 0) :
    2 ≤ n ∧ x (n - 2) = x (n - 1) ∧
      (3 ≤ n → x (n - 3) < x (n - 1)) := by
  have fit := u.fit _ _ _ _ _ _ v
  have eq := h.trail v (i := a + (n - 2)) (by omega) (by omega)
  rw [show a + (n - 2) + 1 = a + (n - 1) by omega,
    u.text _ (by omega),u.text _ (by omega)] at eq
  refine ⟨by omega,eq,?_⟩
  intro len
  have cmp := h.completeLess v
  rw [show a + n - 3 * 1 = a + (n - 3) by omega,
    show a + n - 1 = a + (n - 1) by omega,u.text _ (by omega),u.text _ (by omega)] at cmp
  exact cmp
lemma localPart (u : Chosen w C e B x a n)
    (v : F3Trace.Window w C e (a + n) j p s f B 1 1) :
    1 ≤ n ∧ x (n - 1) < x n ∧ (2 ≤ n → x (n - 1) < x (n - 2)) := by
  have fit := u.fit _ _ _ _ _ _ v
  have eq := h.higher v
  rw [show a + n - 1 = a + (n - 1) by omega,
    u.text _ (by omega),u.text _ (by omega)] at eq
  refine ⟨by omega,eq,?_⟩
  intro len
  have cmp := h.oneAfter v
  rw [show a + n - 1 = a + (n - 1) by omega,
    show a + n - 2 = a + (n - 2) by omega,u.text _ (by omega),u.text _ (by omega)] at cmp
  exact cmp
end Stream
end Isolated

namespace Isolated
open F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t u v y z : ℕ}

private structure KeyAt (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a n : ℕ) : Prop where
  high : weight e n ≠ z
  sample : ∃ i, weight e i = z
  offer : ∀ t j, ForkAt w C (e n) (e (n + 1)) (e t) (e (t + 1)) j →
    ∃ p s f q r, F3Trace.Window w C e n j p s f B q r
  only : ∀ j p s f q r, F3Trace.Window w C e n j p s f B q r →
    r = 0 ∧ weight e (n - q) = z ∧ weight e (n - 3 * q) = a
  existsFork : ∃ i j, ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j

private def KeyAtSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a n : ℕ) : Prop :=
  (weight e n ≠ z) ∧
  (∃ i, weight e i = z) ∧
  (∀ t j, ForkAtSpec w C (e n) (e (n + 1)) (e t) (e (t + 1)) j →
    ∃ p s f q r, F3Trace.WindowSpec w C e n j p s f B q r) ∧
  (∀ j p s f q r, F3Trace.WindowSpec w C e n j p s f B q r →
    r = 0 ∧ weight e (n - q) = z ∧ weight e (n - 3 * q) = a) ∧
  (∃ i j, ForkAtSpec w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)

lemma KeyAt.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a n : ℕ) :
    KeyAt w C e B z a n ↔ KeyAtSpec w C e B z a n := by
  unfold KeyAtSpec
  simp only [← ForkAt.iff_spec, ← F3Trace.Window.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩,
    fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩⟩

private def Key (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a b : ℕ) : Prop :=
  ∃ n, KeyAt w C e B z a n ∧ weight e n = b

private def KeySpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a b : ℕ) : Prop :=
  ∃ n, KeyAtSpec w C e B z a n ∧ weight e n = b

lemma Key.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z a b : ℕ) :
    Key w C e B z a b ↔ KeySpec w C e B z a b := by
  unfold Key KeySpec
  simp only [← KeyAt.iff_spec]

private structure SplitAt (w : Line) (C : Marker) (e : ℕ → ℤ) (z a n u v : ℕ) (s : ℤ) : Prop where
  fork : ForkAt w C (e n) (e (n + 1)) (e v) (e (v + 1)) s
  source : weight e u = a
  base : weight e v = z
  lt : weight e u < weight e v
  offset : Restored w (e (u + 1)) (e (v + 1)) (e (v + 1) - e v - s)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma keySplit (g : KeyAt w C e B z a n)
    (d : ForkAt w C (e n) (e (n + 1)) (e t) (e (t + 1)) j) :
    ∃ i l s, j ≤ s ∧ SplitAt w C e z a n i l s := by
  obtain ⟨p,s,f,q,r,v⟩ := g.offer _ _ d
  obtain ⟨rfl,cmp,src⟩ := g.only _ _ _ _ _ _ v
  have := v.fits
  exact ⟨n - 3 * q,n - q,s,v.pay.shift,v.fork,src,cmp,h.completeLess v,
    v.completeFrom h.layout.actual h.good rfl (by omega)⟩
lemma keyHit (g : KeyAt w C e B z a n) : ∃ i l s, SplitAt w C e z a n i l s := by
  obtain ⟨_,_,d⟩ := g.existsFork
  obtain ⟨i,l,s,_,cp⟩ := h.keySplit g d
  exact ⟨i,l,s,cp⟩
lemma keyApart (g : KeyAt w C e B z a n) (g' : KeyAt w C e B z a i)
    (d : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j) : False := by
  obtain ⟨b,c,s,le,r⟩ := h.keySplit g d
  obtain ⟨b',c',s',r'⟩ := h.keyHit g'
  have src := r.source.trans r'.source.symm
  have base := r.base.trans r'.base.symm
  have gap := ((h.literal _ _).mpr base).1
  have len := h.unique r.lt r'.lt src r.offset r'.offset
  have shift : s' = s := by omega
  subst s'
  have fork := h.moveFork r'.fork (x := i) (y := c) rfl base.symm
  rcases le.eq_or_lt with eq|lt
  · subst j
    have := d.low
    have := fork.high
    omega
  have diff := (r.fork.common _ d.nn lt).trans (fork.common _ d.nn lt).symm
  rw [d.high,d.low] at diff
  omega
lemma keyRight (left : Key w C e B z a b) (right : Key w C e B z a y) : b = y := by
  obtain ⟨n,g,rfl⟩ := left
  obtain ⟨i,g',rfl⟩ := right
  by_contra ne
  have d : e (n + 1) - e n ≠ e (i + 1) - e i := by
    rw [← h.val,← h.val]
    omega
  obtain ⟨_,_,cp⟩ := h.layout.fork (h.step n) (h.step i) (h.late _) (h.late _) d
  exact cp.elim (h.keyApart g g') (h.keyApart g' g)
lemma keyLeft (left : Key w C e B z a y) (right : Key w C e B z b y) : a = b := by
  obtain ⟨n,g,eq⟩ := left
  obtain ⟨i,g',eq'⟩ := right
  obtain ⟨x,t,s,r⟩ := h.keyHit g
  obtain ⟨x',t',s',r'⟩ := h.keyHit g'
  have base := r.base.trans r'.base.symm
  have gap := ((h.literal _ _).mpr base).1
  have fork := h.moveFork r.fork (x := i) (y := t') (eq.trans eq'.symm) base
  have same := forkUnique fork r'.fork
  rw [← r.source,← r'.source]
  rcases lt_trichotomy (weight e x) (weight e x') with lt|yes|gt
  · have := h.separated r.lt lt r'.lt r.offset r'.offset
    omega
  · exact yes
  have := h.separated r'.lt gt r.lt r'.offset r.offset
  omega
end Stream
end Isolated

namespace Isolated
open F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t u v y z : ℕ}

private structure Preferred (w : Line) (C : Marker) (e : ℕ → ℤ) (z : ℕ) : Prop where
  sample : ∃ i, weight e i = z
  least : ∀ i t j, ForkAt w C (e i) (e (i + 1)) (e t) (e (t + 1)) j →
    weight e i ≠ z

private def PreferredSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (z : ℕ) : Prop :=
  (∃ i, weight e i = z) ∧
  (∀ i t j, ForkAtSpec w C (e i) (e (i + 1)) (e t) (e (t + 1)) j →
    weight e i ≠ z)

lemma Preferred.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (z : ℕ) :
    Preferred w C e z ↔ PreferredSpec w C e z := by
  unfold PreferredSpec
  simp only [← ForkAt.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma preferredFork (v : Preferred w C e z) (ne : weight e n ≠ z) :
    ∃ t j, ForkAt w C (e n) (e (n + 1)) (e t) (e (t + 1)) j := by
  obtain ⟨t,hit⟩ := v.sample
  have diff : e (n + 1) - e n ≠ e (t + 1) - e t := by
    rw [← h.val,← h.val,hit]
    omega
  obtain ⟨j,_,fork⟩ := h.layout.fork (h.step n) (h.step t) (h.late _) (h.late _) diff
  rcases fork with yes|bad
  · exact ⟨t,j,yes⟩
  exact False.elim (v.least _ _ _ bad hit)
lemma windowAt (v : Preferred w C e z) (g : Chosen w C e B x a n) (ne : x n ≠ z) :
    ∃ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r := by
  obtain ⟨t,j,fork⟩ := h.preferredFork v (n := a + n) (by rwa [g.text _ le_rfl])
  exact ⟨j,g.offers _ _ fork⟩
lemma double (v : Preferred w C e z) (g : Chosen w C e B x a 2)
    (low : x 0 < z) (next : x 1 = z) : x 2 = z := by
  by_contra ne
  obtain ⟨_,_,_,_,q,r,d⟩ := h.windowAt v g ne
  have fit := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  have one : q = 1 := by omega
  subst q
  rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have eq : x 0 = x 1 := (h.localFull g d).2.1
    omega
  have lt : x 1 < x 0 := (h.localPart g d).2.2 le_rfl
  omega
lemma third (g : Chosen w C e B x a 3) (low : x 0 < z)
    (first : x 1 = z) (last : x 2 = z)
    (d : F3Trace.Window w C e (a + 3) j p s f B q r) : q = 1 ∧ r = 0 := by
  have fit := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  by_cases one : q = 1
  · subst q
    refine ⟨rfl,?_⟩
    by_contra ne
    have bit : r = 1 := by omega
    subst r
    have lt : x 2 < x 1 := (h.localPart g d).2.2 (by decide)
    omega
  have two : q = 2 := by omega
  subst q
  have test := h.chosenTest g d (by decide)
  have eq : x 0 = x 2 := test.copies 0 (by omega) (by decide)
  omega
lemma thirdKey (v : Preferred w C e z) (g : Chosen w C e B x a 3)
    (low : x 0 < z) (first : x 1 = z) (last : x 2 = z) :
    Key w C e B z (x 0) (x 3) := by
  have high : weight e (a + 3) ≠ z := by
    intro bad
    have ban := h.ordered (a + 1) 1 (by decide) (by
      intro i l r
      rw [show i = 1 by omega]
      exact (g.text 2 (by decide)).trans (last.trans bad.symm))
    rw [g.text 1 (by decide),first] at ban
    have eq : weight e (a + 1 + 1) = z := (g.text 2 (by decide)).trans last
    omega
  refine ⟨a + 3,⟨high,v.sample,g.offers,?_,h.preferredFork v high⟩,g.text _ le_rfl⟩
  intro j p s f q r d
  obtain ⟨rfl,rfl⟩ := h.third g low first last d
  rw [show a + 3 - 1 = a + 2 by omega,show a + 3 - 3 * 1 = a + 0 by omega]
  exact ⟨rfl,(g.text 2 (by decide)).trans last,g.text 0 (by decide)⟩

theorem regular (v : Preferred w C e z) (low : b < z)
    (seen : CurlingWords.Pair (weight e) b z) :
    ∃ y, Four (weight e) b z z y ∧ Key w C e B z b y := by
  let base (i : ℕ) := if i = 0 then b else z
  have occur : Often (weight e) base 2 := by
    intro N
    obtain ⟨a,l,x,y⟩ := seen N
    refine ⟨a,l,?_⟩
    intro i hi
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact x
    exact y
  obtain ⟨w',walk,agree,cheap⟩ := occur.walk h.finite (price w C e B) (k := 4) (by decide)
  have zero : w' 0 = b := agree _ (by decide)
  have one : w' 1 = z := agree _ (by decide)
  obtain ⟨_,_,g⟩ := h.chooseWord (walk.shortenWord (k := 3) (by decide))
    (cheap 2 le_rfl (by decide)) 0
  have first : w' 0 < z := by omega
  have two := h.double v g first one
  obtain ⟨_,_,g'⟩ := h.chooseWord walk (cheap 3 (by decide) (by decide)) 0
  have key := h.thirdKey v g' first one two
  rw [zero] at key
  refine ⟨w' 3,?_,key⟩
  intro N
  obtain ⟨a,l,d⟩ := walk N
  exact ⟨a,l,(d 0 (by decide)).trans zero,(d 1 (by decide)).trans one,
    (d 2 (by decide)).trans two,d 3 (by decide)⟩
end Stream
end Isolated

namespace Isolated
open F1.EventWidth F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b i n q r d k N : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma spanBound (a k : ℕ) : (k : ℤ) ≤ e (a + k) - e a ∧
    e (a + k) - e a ≤ (k : ℤ) * (2 * B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have low := (h.step (a + k)).later
    have up := h.small (a + k)
    rw [h.val] at up
    rw [Nat.cast_succ,add_mul,one_mul]
    change (k:ℤ)+1 ≤ e (a+k+1)-e a ∧ e (a+k+1)-e a ≤ (k:ℤ)*(2*B)+2*B
    omega
end Stream
end Isolated

section
variable {w : Line} {A : Marker} {B M : ℤ}

theorem Actual.hard_length (v : Actual w B M) (u : A.recurs w)
    (h : EventuallyHard w A) : A.len ≤ cutoff B M :=
  OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3.marker_length (w := w) (B := B) (M := M)
    (t := A.stop) (n := A.len) (actual_spec.mp v) u h
end

namespace Isolated
open F1Rows CurlingAudit.Delay CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {i j n r u c z m k : ℕ}
private def Settled (D : ℕ → ℕ) (k : ℕ) := ∀ i, Seen D i k
lemma Settled.short (h : Settled D k) (i : ℕ) (l : n ≤ k) : Seen D i n :=
  Often.shortenWord (h i) l
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem skippedBound (d : Skipped (weight e) (weight e u) i n)
    (seen : Seen (weight e) i (n + 1)) : n + 1 ≤ (cutoff B M).toNat := by
  have v := h.skippedLate d seen
  have bound := h.layout.actual.hard_length v.live v.hard
  change e (i + (n + 1)) - e i + C.len ≤ cutoff B M at bound
  have := h.layout.best.right.pos
  have := (h.spanBound i (n + 1)).1
  omega
lemma afterLarge (seen : Seen (weight e) i (n + 1))
    (low : ∀ r, r < n → weight e (i + r) < weight e (i + n))
    (test : (cutoff B M).toNat < n + 1 ∨ ∃ j, weight e (i + n) < weight e j) :
    ∃ a, weight e (i + n) ≤ weight e a ∧
      ∀ r, r ≤ n → weight e (a + 1 + r) = weight e (i + r) := by
  by_contra bad
  have d : Skipped (weight e) (weight e (i + n)) i n :=
    ⟨low,le_rfl,fun a l eq => bad ⟨a,l,eq⟩⟩
  rcases test with big|⟨j,lt⟩
  · exact big.not_ge (h.skippedBound d seen)
  exact lt.not_ge (h.skippedTop d seen j)
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t y z : ℕ}

private structure FirstPay (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) : Prop where
  sample : ∃ i, weight e i = z
  pay : ∃ n j p s f, F3Trace.Window w C e n j p s f B 1 1 ∧
    weight e (n - 1) = t ∧ weight e n = y ∧ ∃ i, weight e i = z ∧
      ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j

private def FirstPaySpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) : Prop :=
  (∃ i, weight e i = z) ∧
  (∃ n j p s f, F3Trace.WindowSpec w C e n j p s f B 1 1 ∧
    weight e (n - 1) = t ∧ weight e n = y ∧ ∃ i, weight e i = z ∧
      ForkAtSpec w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)

lemma FirstPay.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) :
    FirstPay w C e B z t y ↔ FirstPaySpec w C e B z t y := by
  unfold FirstPaySpec
  simp only [← F3Trace.Window.iff_spec, ← ForkAt.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

private structure Follower (D cost : ℕ → ℕ) (t y : ℕ) : Prop where
  seen : CurlingWords.Pair D t y
  least : ∀ b, CurlingWords.Pair D t b → cost y ≤ cost b

private def FollowerSpec (D cost : ℕ → ℕ) (t y : ℕ) : Prop :=
  (CurlingWords.Pair D t y) ∧
  (∀ b, CurlingWords.Pair D t b → cost y ≤ cost b)

lemma Follower.iff_spec (D cost : ℕ → ℕ) (t y : ℕ) :
    Follower D cost t y ↔ FollowerSpec D cost t y := by
  unfold FollowerSpec
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma againstPreferred (v : Preferred w C e z) (ne : weight e n ≠ z) :
    ∃ i j, weight e i = z ∧ ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j := by
  obtain ⟨i,hit⟩ := v.sample
  have diff : e (n + 1) - e n ≠ e (i + 1) - e i := by
    rw [← h.val,← h.val,hit]
    omega
  obtain ⟨j,_,fork⟩ := h.layout.fork (h.step n) (h.step i) (h.late _) (h.late _) diff
  rcases fork with yes|bad
  · exact ⟨i,j,hit,yes⟩
  exact False.elim (v.least _ _ _ bad hit)
lemma fromOne (v : Preferred w C e z) (g : Chosen w C e B x a n)
    (ne : x n ≠ z)
    (only : ∀ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r → q = 1 ∧ r = 1) :
    FirstPay w C e B z (x (n - 1)) (x n) := by
  obtain ⟨i,j,eq,fork⟩ := h.againstPreferred v (n := a + n) (by rwa [g.text _ le_rfl])
  obtain ⟨p,s,f,q,r,d⟩ := g.offers _ _ fork
  obtain ⟨rfl,rfl⟩ := only _ _ _ _ _ _ d
  have := (h.localPart g d).1
  exact ⟨v.sample,a + n,j,p,s,f,d,by
    rw [show a + n - 1 = a + (n - 1) by omega,g.text _ (by omega)],g.text _ le_rfl,
    i,eq,fork⟩
lemma payRise (u : FirstPay w C e B z t y) : t < y ∧ price w C e B t < price w C e B y := by
  obtain ⟨n,_,_,_,_,d,rfl,rfl,_⟩ := u.pay
  exact ⟨h.higher d,h.forkPrice d.fork⟩

theorem firstFollower (v : Preferred w C e z) (seen : Present (weight e) t) :
    ∃ y, Follower (weight e) (price w C e B) t y ∧ (y = z ∨ FirstPay w C e B z t y) := by
  have one : Often (weight e) (fun _ => t) 1 := by
    intro T
    obtain ⟨a,l,eq⟩ := seen T
    exact ⟨a,l,fun r lr => by rw [show r = 0 by omega]; exact eq⟩
  obtain ⟨x,word,cp,cheap⟩ := one.extend h.finite (price w C e B)
  have eq : x 0 = t := cp 0 (by decide)
  refine ⟨x 1,⟨by rw [← eq]; exact word.pair (i := 0) (by decide),?_⟩,?_⟩
  · intro b hb
    apply cheap
    intro T
    obtain ⟨a,l,old,last⟩ := hb T
    exact ⟨a,l,fun r lr => by rw [show r = 0 by omega,eq]; exact old,last⟩
  by_cases yes : x 1 = z
  · exact Or.inl yes
  obtain ⟨a,_,g⟩ := h.chooseWord word cheap 0
  right
  rw [← eq]
  refine h.fromOne v g yes ?_
  intro j p s f q r d
  have := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  omega
lemma afterPair (v : Preferred w C e z) (g : Chosen w C e B x a 2)
    (diff : x 0 ≠ x 1) (ne : x 2 ≠ z) :
    FirstPay w C e B z (x 1) (x 2) ∧ x 1 < x 0 := by
  have only (j p s f : ℤ) (q r : ℕ)
      (d : F3Trace.Window w C e (a + 2) j p s f B q r) : q = 1 ∧ r = 1 := by
    have := g.fit _ _ _ _ _ _ d
    have := d.pos
    have := d.small
    have one : q = 1 := by omega
    subst q
    rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact False.elim (diff (h.localFull g d).2.1)
    exact ⟨rfl,rfl⟩
  obtain ⟨_,_,_,_,_,_,d⟩ := h.windowAt v g ne
  obtain ⟨rfl,rfl⟩ := only _ _ _ _ _ _ d
  exact ⟨h.fromOne v g ne only,(h.localPart g d).2.2 le_rfl⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i n k m z : ℕ}

private structure BaseRow (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop
    extends Preferred w C e z where
  maxSeen : ∃ i, weight e i = m
  top : ∀ i, weight e i ≤ m
  steady : Settled (weight e) ((cutoff B M).toNat + 4)

private def BaseRowSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop :=
  (PreferredSpec w C e z) ∧
  (∃ i, weight e i = m) ∧
  (∀ i, weight e i ≤ m) ∧
  (Settled (weight e) ((cutoff B M).toNat + 4))

lemma BaseRow.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) :
    BaseRow w C e B M z m ↔ BaseRowSpec w C e B M z m := by
  unfold BaseRowSpec
  simp only [← Preferred.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩,
    fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩

namespace BaseRow
variable (v : BaseRow w C e B M z m)
include v
lemma short (i : ℕ) (l : n ≤ 4) : Seen (weight e) i n := v.steady.short i (by omega)
lemma present (i : ℕ) : Present (weight e) (weight e i) :=
  Often.present (v.short i (by decide : 1 ≤ 4)) (i := 0) (by decide)
lemma maximum : Present (weight e) m := by
  obtain ⟨i,rfl⟩ := v.maxSeen
  exact v.present i
lemma minimum : Present (weight e) z := by
  obtain ⟨i,rfl⟩ := v.sample
  exact v.present i
end BaseRow
end Isolated

namespace Isolated
open F3Trace F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f j' p' s' f' : ℤ}
variable {e : ℕ → ℤ} {i n q u n' q' : ℕ}
private def second (n q : ℕ) := if q = 1 then n - 1 else n - q + 1
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma secondLt (v : F3Trace.Window w C e n j p s f B q 1)
    (st : n + 1 = u + 3 * q) : weight e (second n q) < weight e u := by
  have pos := v.pos
  by_cases one : q = 1
  · subst q
    rw [second,if_pos rfl,show u = n - 2 by omega]
    exact h.oneAfter v
  rw [second,if_neg one,show u = n + 1 - 3 * q by omega]
  exact h.after v (by omega)
lemma partFacts (v : F3Trace.Window w C e n j p s f B q 1)
    (st : n + 1 = u + 3 * q) :
    Restored w (e (second n q + 1)) (e (u + 1)) (e (u + 1) - (e n + s - 3 * p)) ∧
    e (u + 1) - (e n + s - 3 * p) = (weight e (second n q) : ℤ) + (f - (e n - p + s)) := by
  have pos := v.pos
  have rest := v.restore h.layout.actual h.good
  have last : min n (n - q + 1 + 1) = second n q + 1 := by
    unfold second
    split
    · omega
    omega
  rw [show n + 1 + 1 - 3 * q = u + 1 by omega,last] at rest
  refine ⟨reverse rest,?_⟩
  rw [h.val]
  by_cases one : q = 1
  · subst q
    have back := v.back
    have next := v.next
    rw [show n - 1 + 1 = n by omega] at next
    rw [second,if_pos rfl,show n - 1 + 1 = n by omega,show u + 1 = n - 1 by omega]
    omega
  have end_ := v.partialEnd rfl (by omega)
  rw [show n + 2 - 3 * q = u + 1 by omega,
    show n - q + 2 = n - q + 1 + 1 by omega] at end_
  have := v.next
  rw [second,if_neg one]
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f j' p' s' f' : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t y z k : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma clipSame (d : F3Trace.Window w C e n j p s f B q 1)
    (d' : F3Trace.Window w C e i j' p' s' f' B k 1)
    (same : weight e (n - q) = weight e (i - k))
    (next : weight e (second n q) = weight e (second i k)) : s = s' := by
  have := d.fits
  have := d'.fits
  have l : n + 1 = n + 1 - 3 * q + 3 * q := by omega
  have r : i + 1 = i + 1 - 3 * k + 3 * k := by omega
  obtain ⟨f1,e1⟩ := h.partFacts d l
  obtain ⟨f2,e2⟩ := h.partFacts d' r
  have eq := h.unique (h.secondLt d l) (h.secondLt d' r) next f1 f2
  have gap := ((h.literal _ _).mpr same).1
  rw [d.back,← d.next,d'.back,← d'.next] at gap
  omega
lemma forkClash (d : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)
    (d' : F3Trace.Window w C e n j p s f B 1 1)
    (r : F3Trace.Window w C e i j' p' s' f' B 1 1)
    (same : weight e (n - 1) = weight e (i - 1)) : False := by
  have eq := h.clipSame d' r same (by simpa [second] using same)
  have fork := h.moveFork r.fork (x := i) (y := n - 1) rfl same.symm
  rw [← eq] at fork
  rcases d'.pay.shift.eq_or_lt with hit|lt
  · subst j
    have := d.low
    have := fork.high
    omega
  have diff := (d'.fork.common _ d.nn lt).trans (fork.common _ d.nn lt).symm
  rw [d.high,d.low] at diff
  omega

theorem repeatFollower (u : Follower (weight e) (price w C e B) t y)
    (pay : FirstPay w C e B z t y) (g : Chosen w C e B x a n)
    (word : Often (weight e) x (n + 1)) (pos : 0 < n) (last : x (n - 1) = t)
    (only : ∀ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r → q = 1 ∧ r = 1) :
    x n = y := by
  have pair : CurlingWords.Pair (weight e) t (x n) := by
    have cp := word.pair (i := n - 1) (by omega)
    rwa [last,show n - 1 + 1 = n by omega] at cp
  have le := u.least _ pair
  obtain ⟨i,j',p',s',f',r,cmp,iy,_⟩ := pay.pay
  rw [← iy] at le ⊢
  rcases le.eq_or_lt with eq|lt
  · rw [← g.text _ le_rfl] at eq ⊢
    exact (h.priceEq eq).symm
  obtain ⟨_,_,_,_,_,_,fork,d⟩ := h.chosenFork g lt
  obtain ⟨rfl,rfl⟩ := only _ _ _ _ _ _ d
  exact False.elim (h.forkClash fork d r (by
    rw [show a + n - 1 = a + (n - 1) by omega,g.text _ (by omega),last,cmp]))
lemma keyedSplit (left : Key w C e B z a (weight e n))
    (v : Preferred w C e z)
    (d : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j) :
    ∃ b, weight e b = z ∧ ForkAt w C (e n) (e (n + 1)) (e b) (e (b + 1)) j := by
  obtain ⟨t,g,eq⟩ := left
  have fork := h.moveFork d (x := t) (y := i) eq.symm rfl
  obtain ⟨u,b,s,le,r⟩ := h.keySplit g fork
  have high := h.moveFork r.fork (x := n) (y := b) eq rfl
  rcases le.eq_or_lt with hit|lt
  · subst j
    exact ⟨b,r.base,high⟩
  exfalso
  refine v.least b i j ?_ r.base
  refine ⟨h.step _,h.step _,d.nn,by have := high.before; omega,d.before,?_,?_,d.low⟩
  · intro x lo hi
    exact (high.common x lo (hi.trans lt)).symm.trans (d.common x lo hi)
  exact (high.common _ d.nn lt).symm.trans d.high
end Stream
end Isolated

namespace Isolated
open F3Trace CurlingAudit.Delay
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b c k m n q r u t z N K Y : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma noThree (i : ℕ) (l : weight e i = z) (r : weight e (i + 1) = z) :
    weight e (i + 2) ≠ z := by
  intro bad
  have ban := h.ordered i 1 (by decide) (by
    intro t lo hi
    rw [show t = 1 by omega,r]
    exact bad.symm)
  omega
end Stream
end Isolated

namespace Isolated
open F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x y : ℕ → ℕ} {a b i n q r t u m N z : ℕ}

private structure Ordinary (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z : ℕ)
    (x : ℕ → ℕ) (n : ℕ) : Prop where
  two : 2 ≤ n
  prior : x (n - 1) = z → x (n - 2) ≤ z
  predict : (x (n - 2) ≠ x (n - 1) ∧ x n = z) ∨
    (3 ≤ n ∧ x (n - 2) = z ∧ x (n - 1) = z ∧ Key w C e B z (x (n - 3)) (x n))
end Isolated

namespace CurlingLaps
variable {lo : ℕ → Prop} {g back o : ℕ → ℕ} {a b z k n : ℕ}

private structure Perm (lo : ℕ → Prop) (g : ℕ → ℕ) (z : ℕ) : Prop where
  small : ∀ a, lo a → a < z
  next : ∀ a, lo a → lo (g a)
  inj : ∀ a b, lo a → lo b → g a = g b → a = b

private structure Ring (lo : ℕ → Prop) (g : ℕ → ℕ) (b k : ℕ) (o : ℕ → ℕ) : Prop where
  pos : 0 < k
  start : o 0 = b
  stays : ∀ i, lo (o i)
  step : ∀ i, o (i + 1) = g (o i)
  turn : ∀ i, o (i + k) = o i
  unique : ∀ i p, o i = o (i + p) → k ∣ p

theorem Perm.lap (v : Perm lo g z) (hb : lo b) :
    ∃ k o, Ring lo g b k o := by
  classical
  let f : ℕ → ℕ := Nat.rec b (fun _ x => g x)
  have step (i : ℕ) : f (i + 1) = g (f i) := rfl
  have stays (i : ℕ) : lo (f i) := by
    induction i with
    | zero => exact hb
    | succ i ih => exact v.next _ ih
  have cancel (i p : ℕ) (same : f i = f (i + p)) : f p = b := by
    induction i with
    | zero =>
      rw [Nat.zero_add] at same
      exact same.symm
    | succ i ih =>
      rw [Nat.succ_add] at same
      exact ih (v.inj _ _ (stays i) (stays (i + p)) same)
  have rep : ∃ p, 0 < p ∧ f p = b := by
    let F (i : Fin (z + 1)) : Fin z := ⟨f i.val,v.small _ (stays _)⟩
    have bad : ¬ Function.Injective F := by
      intro one
      have := Fintype.card_le_of_injective F one
      simp at this
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨i,j,eq,ne⟩ := bad
    have same : f i.val = f j.val := congrArg Fin.val eq
    have diff : i.val ≠ j.val := fun e => ne (Fin.ext e)
    rcases lt_or_gt_of_ne diff with lt|gt
    · refine ⟨j.val - i.val,by omega,cancel i.val _ ?_⟩
      rwa [show i.val + (j.val - i.val) = j.val by omega]
    refine ⟨i.val - j.val,by omega,cancel j.val _ ?_⟩
    rw [show j.val + (i.val - j.val) = i.val by omega]
    exact same.symm
  have minP (P : ℕ → Prop) (s : ∃ n, P n) : ∃ n, P n ∧ ∀ i, P i → n ≤ i :=
    ⟨Nat.find s,Nat.find_spec s,fun i hi => Nat.find_min' s hi⟩
  obtain ⟨h,⟨pos,root⟩,mn⟩ := minP _ rep
  have turn (i : ℕ) : f (i + h) = f i := by
    induction i with
    | zero =>
      rw [Nat.zero_add]
      exact root
    | succ i ih =>
      rw [Nat.succ_add]
      exact congrArg g ih
  have divides (p : ℕ) (hit : f p = b) : h ∣ p := by
    induction p using Nat.strongRecOn with
    | ind p ih =>
      by_cases zero : p = 0
      · rw [zero]
        exact dvd_zero _
      have le : h ≤ p := mn p ⟨by omega,hit⟩
      have earlier := turn (p - h)
      rw [Nat.sub_add_cancel le,hit] at earlier
      have div := ih (p - h) (by omega) earlier.symm
      have add : h ∣ p - h + h := dvd_add div (dvd_refl h)
      rwa [Nat.sub_add_cancel le] at add
  exact ⟨h,f,pos,rfl,stays,step,turn,fun i p eq => divides p (cancel i p eq)⟩
lemma Ring.prev (v : Ring lo g b k o) : g (o (k - 1)) = b := by
  have pos := v.pos
  have hit := v.turn 0
  rw [Nat.zero_add,v.start] at hit
  rw [← v.step,show k - 1 + 1 = k by omega,hit]
private def spelling (o : ℕ → ℕ) (z a i : ℕ) :=
  if i = 0 then a else if i % 3 = 2 then o (i / 3) else z
lemma spelling_pos (o : ℕ → ℕ) (z a : ℕ) (pos : 0 < n) :
    spelling o z a n = if n % 3 = 2 then o (n / 3) else z :=
  if_neg pos.ne'
end CurlingLaps

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {g o : ℕ → ℕ} {a c i k n q r m N z : ℕ}
private def Low (D : ℕ → ℕ) (z i : ℕ) := Present D i ∧ i < z
private def entryWord (o : ℕ → ℕ) (z m i : ℕ) :=
  if i = 0 then m else if i % 3 = 1 then o (i / 3) else z

private structure Orbit (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ)
    (g o : ℕ → ℕ) (z c k : ℕ) : Prop extends Ring (Low (weight e) z) g c k o where
  keys : ∀ i, Key w C e B z (o i) (o (i + 1))
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {g o : ℕ → ℕ} {b i k m n q r z N : ℕ}
lemma shiftLow (o : ℕ → ℕ) (z m : ℕ) (pos : 0 < n) (low : n % 3 = 2) :
    CurlingLaps.spelling o z m n = o (n / 3) := by
  rw [spelling_pos _ _ _ pos,if_pos low]
lemma shiftBase (o : ℕ → ℕ) (z m : ℕ) (pos : 0 < n) (base : n % 3 ≠ 2) :
    CurlingLaps.spelling o z m n = z := by
  rw [spelling_pos _ _ _ pos,if_neg base]
namespace Orbit
variable {e : ℕ → ℤ}
variable (v : Orbit w C e B g o z b k)
include v
lemma shifted (high : z < m) (fit : n ≤ 9 * k) :
    CurlingCycle.Shifted (CurlingLaps.spelling o z m) z n (3 * k) := by
  have size := v.pos
  have small (j : ℕ) := (v.stays j).2
  refine ⟨by omega,by omega,high.ne',rfl,small 0,rfl,?_,?_,?_,?_,?_⟩
  · rw [shiftBase o z m (n := 3 * k) (by omega) (by omega)]
    exact high.ne'
  · intro i p lo _ ne eq
    have fi : i % 3 = 2 := by
      by_contra bad
      exact ne (shiftBase _ _ _ lo bad)
    have fj : (i + p) % 3 = 2 := by
      by_contra bad
      exact ne (eq.trans (shiftBase _ _ _ (by omega) bad))
    rw [shiftLow _ _ _ lo fi,shiftLow _ _ _ (by omega) fj,
      show (i + p) / 3 = i / 3 + p / 3 by omega] at eq
    obtain ⟨d,hit⟩ := v.unique _ _ eq
    refine ⟨d,?_⟩
    rw [Nat.mul_assoc,← hit]
    omega
  · intro i lo _ first next
    have no (j : ℕ) (l : 0 < j) (eq : CurlingLaps.spelling o z m j = z) : j % 3 ≠ 2 := by
      intro yes
      rw [shiftLow _ _ _ l yes] at eq
      exact (small _).ne eq
    have := no _ lo first
    have := no _ (by omega) next
    rw [shiftLow _ _ _ (by omega) (by omega)]
    exact (small _).ne
  · exact fun _ => shiftBase _ _ _ (by omega) (by omega)
  exact fun _ => shiftBase _ _ _ (by omega) (by omega)
lemma shiftedStep (m : ℕ) (fit : 3 ≤ n) :
    Ordinary w C e B z (CurlingLaps.spelling o z m) n := by
  have small (j : ℕ) := (v.stays j).2
  by_cases low : n % 3 = 2
  · have last := shiftBase o z m (n := n - 1) (by omega) (by omega)
    have prev := shiftBase o z m (n := n - 2) (by omega) (by omega)
    refine ⟨by omega,fun _ => prev.le,Or.inr ⟨fit,prev,last,?_⟩⟩
    rw [shiftLow o z m (n := n - 3) (by omega) (by omega),shiftLow _ _ _ (by omega) low,
      show n / 3 = (n - 3) / 3 + 1 by omega]
    exact v.keys _
  refine ⟨by omega,?_,Or.inl ⟨?_,shiftBase _ _ _ (by omega) low⟩⟩
  · intro _
    by_cases vert : (n - 2) % 3 = 2
    · rw [shiftLow _ _ _ (by omega) vert]
      exact (small _).le
    rw [shiftBase _ _ _ (by omega) vert]
  by_cases vert : (n - 2) % 3 = 2
  · rw [shiftLow _ _ _ (by omega) vert,shiftBase _ _ _ (by omega) (by omega)]
    exact (small _).ne
  rw [shiftBase _ _ _ (by omega) vert,shiftLow _ _ _ (by omega) (by omega)]
  exact (small _).ne'
lemma shiftedBan (h : Stream w A C R S B M L e) (high : z < m) :
    ¬ Often (weight e) (CurlingLaps.spelling o z m) (9 * k) := by
  intro word
  obtain ⟨a,_,text⟩ := word 0
  have := v.pos
  have rise := h.ordered a (3 * k) (by omega) (by
    intro r p u
    rw [show a + 3 * k + r = a + (r + 3 * k) by omega,
      text _ (by omega),text _ (by omega),spelling_pos _ _ _ p,spelling_pos _ _ _ (by omega),
      show (r + 3 * k) % 3 = r % 3 by omega,
      show (r + 3 * k) / 3 = r / 3 + k by omega,v.turn])
  have zero : weight e a = m := text 0 (by omega)
  rw [zero,text _ (by omega),shiftBase _ _ _ (by omega) (by omega)] at rise
  omega
end Orbit
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n q r z N : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma stopSix (word : Often (weight e) x 7) (a : x 1 = x 3) (b : x 2 = x 4)
    (c : x 3 = x 5) (d : x 4 = x 6) : False := by
  obtain ⟨i,_,cp⟩ := word 0
  apply h.cube_free (i + 1) 2 (by decide)
  intro t ht
  rw [Nat.add_assoc i 1 t,Nat.add_assoc i (1 + t) 2,cp _ (by omega),cp _ (by omega)]
  rcases show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  exact d
end Stream
end Isolated

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b i n q r K N m z : ℕ}

private structure FinalPair (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop
    extends BaseRow w C e B M z m where
  above : ∀ i, z < weight e i → weight e i = m
  clip : ∀ a b j, ForkAt w C (e a) (e (a + 1)) (e b) (e (b + 1)) j →
    weight e a = m → weight e b = z ∧ e (b + 1) < e b + j + C.len

private def FinalPairSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop :=
  (BaseRowSpec w C e B M z m) ∧
  (∀ i, z < weight e i → weight e i = m) ∧
  (∀ a b j, ForkAtSpec w C (e a) (e (a + 1)) (e b) (e (b + 1)) j →
    weight e a = m → weight e b = z ∧ e (b + 1) < e b + j + C.len)

lemma FinalPair.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) :
    FinalPair w C e B M z m ↔ FinalPairSpec w C e B M z m := by
  unfold FinalPairSpec
  simp only [← BaseRow.iff_spec, ← ForkAt.iff_spec]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

end Isolated

section
namespace F1Rows
variable {w : Line} {A C D E : Marker} {R S : Row}
variable {B M t x y u a b c d e p q i j k N : ℤ}

private structure Change (w : Line) (A C : Marker) (a c : ℤ) : Prop
    extends UntilEnd w A C a c where
  empty : ∀ i, a < i → i < c → ¬ A.ends w i
end F1Rows
end

section
namespace F1Rows
variable {w : Line} {A C D E H : Marker} {R S : Row}
variable {B M t x y u a b c d e p q i j k l N : ℤ}

private structure Direct (w : Line) (A C : Marker) (a c : ℤ) : Prop
    extends Change w A C a c where
  live : (piece A a c).recurs w
lemma Direct.span (f : Direct w A C a c) : LiveSpan w A C a c :=
  ⟨f.toChange.toUntilEnd,f.live⟩
lemma Direct.shortest (f : Direct w A C a c) (g : BestPair w A C)
    (r : LiveSpan w A C b d) : c-a ≤ d-b := by
  by_contra! bad
  have copy := r.1.transfer g.toEndPair (g.chain r f.span bad.le)
  have := r.1.later
  exact f.empty _ (by omega) (by omega) copy.fromA
lemma Direct.unique (f : Direct w A C a c) (g : BestPair w A C)
    (r : Direct w A C b d) : c-a = d-b :=
  le_antisymm (f.shortest g r.span) (r.shortest g f.span)
lemma Slice.piece (h : Slice w A C a b c) : LiveSpan w A C b c :=
  span_inside h.span h.next.later.le h.internal h.next.hit
end F1Rows
end

namespace Alternating
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y z t : ℤ}

/- The alternative in which both markers can repeat -/

private noncomputable def spots (w : Line) (C : Marker) (a b : ℤ) : Finset ℕ := by
  classical
  exact (Finset.range (b-a).toNat).filter (fun k => C.ends w (b-k))
private noncomputable def tally (w : Line) (C : Marker) (a b : ℤ) : ℕ :=
  (spots w C a b).card
private noncomputable def depth (w : Line) (C : Marker) (c b : ℤ) : ℕ :=
  tally w C (c-1) b
lemma spot {k : ℕ} : k ∈ spots w C a b ↔ a < b-k ∧ C.ends w (b-k) := by
  classical
  rw [spots, Finset.mem_filter, Finset.mem_range]
  exact and_congr (by omega) Iff.rfl
lemma initialSpot (u : LiveSpan w C A c b) : (b-c).toNat ∈ spots w C (c-1) b := by
  have := u.1.later
  exact spot.mpr ⟨by omega,by rw [show b-↑(b-c).toNat = c by omega]; exact u.1.fromA⟩
lemma depth_pos (u : LiveSpan w C A c b) : 0 < depth w C c b :=
  Finset.card_pos.mpr ⟨_,initialSpot u⟩
lemma spot_subset (g : BestPair w A C) (u : LiveSpan w C A c b) (v : LiveSpan w C A z y)
    (le : b-c ≤ y-z) : spots w C (c-1) b ⊆ spots w C (z-1) y := by
  intro k hk
  obtain ⟨early,hit⟩ := spot.mp hk
  have cp := hit.copy (g.flip.chain u v le) (by omega) (by omega)
  rw [show y-(b-(b-k)) = y-k by omega] at cp
  exact spot.mpr ⟨by omega,cp⟩
lemma depth_le (g : BestPair w A C) (u : LiveSpan w C A c b) (v : LiveSpan w C A z y) :
    depth w C c b ≤ depth w C z y ↔ b-c ≤ y-z := by
  constructor
  · intro le
    by_contra! gt
    have ss : spots w C (z-1) y ⊂ spots w C (c-1) b := by
      refine ⟨spot_subset g v u gt.le, ?_⟩
      intro bad
      have := (spot.mp (bad (initialSpot u))).1
      omega
    exact (not_lt_of_ge le) (Finset.card_lt_card ss)
  exact fun le => Finset.card_le_card (spot_subset g u v le)
lemma depth_eq (g : BestPair w A C) (u : LiveSpan w C A c b) (v : LiveSpan w C A z y) :
    depth w C c b = depth w C z y ↔ b-c = y-z := by
  constructor
  · intro e
    exact le_antisymm ((depth_le g u v).mp e.le) ((depth_le g v u).mp e.ge)
  intro e
  exact le_antisymm ((depth_le g u v).mpr e.le) ((depth_le g v u).mpr e.ge)
lemma depth_step (s : Slice w C A a b c) :
    depth w C a c = depth w C b c + 1 := by
  have lt := s.next.later
  have le := s.internal
  have eq : spots w C (a-1) c = insert (c-a).toNat (spots w C (b-1) c) := by
    ext k
    rw [Finset.mem_insert,spot,spot]
    constructor
    · rintro ⟨lo,h⟩
      by_cases first : c-k = a
      · exact Or.inl (by omega)
      have := s.next.first _ (by omega) h
      exact Or.inr ⟨by omega,h⟩
    rintro (rfl | ⟨lo,h⟩)
    · exact spot.mp (initialSpot s.span)
    exact ⟨by omega,h⟩
  have no : (c-a).toNat ∉ spots w C (b-1) c := by
    intro hit
    have := (spot.mp hit).1
    omega
  unfold depth tally
  rw [eq, Finset.card_insert_of_notMem no]
lemma depth_one (u : Direct w C A c b) (g : EndPair w A C) : depth w C c b = 1 := by
  have lt := u.later
  have eq : spots w C (c-1) b = {(b-c).toNat} := by
    ext k
    rw [Finset.mem_singleton]
    constructor
    · intro mem
      obtain ⟨lo,hit⟩ := spot.mp mem
      have := g.apart _ _ u.hit hit
      have := g.left.pos
      have := g.right.pos
      by_contra ne
      exact u.empty _ (by omega) (by omega) hit
    rintro rfl
    exact initialSpot u.span
  unfold depth tally
  rw [eq, Finset.card_singleton]
lemma split_depth (g : LivePair w A C) (u : LiveSpan w C A c b)
    (two : 2 ≤ depth w C c b) : ∃ x, Slice w C A c x b := by
  obtain ⟨x,h⟩ := g.oftenC.next c
  by_cases lt : x < b
  · exact ⟨x,u,h,lt⟩
  have r : Direct w C A c b := by
    refine ⟨⟨u.1,?_⟩,u.2⟩
    intro i lo hi hit
    have := h.first _ lo hit
    omega
  have := depth_one r g.toEndPair
  omega
lemma proper_depth (g : LivePair w A C) (u : LiveSpan w C A c b) {n : ℕ}
    (pos : 0 < n) (lt : n < depth w C c b) :
    ∃ z x, c ≤ z ∧ Slice w C A z x b ∧ depth w C x b = n := by
  suffices ∀ k : ℕ, depth w C c b = n + 1 + k →
      ∃ z x, c ≤ z ∧ Slice w C A z x b ∧ depth w C x b = n from
    this (depth w C c b - (n+1)) (by omega)
  clear lt
  intro k
  induction k generalizing c with
  | zero =>
    intro eq
    obtain ⟨x,r⟩ := split_depth g u (by omega)
    have := depth_step r
    exact ⟨c,x,le_rfl,r,by omega⟩
  | succ k ih =>
    intro eq
    obtain ⟨x,r⟩ := split_depth g u (by omega)
    have := depth_step r
    obtain ⟨z,t,le,v,h⟩ := ih r.piece (by omega)
    exact ⟨z,t,r.next.later.le.trans le,v,h⟩
end Alternating

namespace Isolated
open Alternating F1Rows
private def Level (w : Line) (A C : Marker) (n : ℕ) (d : ℤ) : Prop :=
  ∃ a b, LiveSpan w A C a b ∧ depth w A a b = n ∧ b-a = d
private noncomputable def countOf (w : Line) (A C : Marker) (S : Row) (u : ℕ) : ℕ := by
  classical
  exact if e : ∃ n, Level w A C n (u-S.span) then e.choose else 0
private def literalStep (w : Line) (a b : ℤ) : ℤ × Line :=
  (b-a, fun i => if 0 ≤ i ∧ i < b-a then w (a+i) else 0)
private def IsStep (w : Line) (A C : Marker) (k : ℕ) (s : ℤ × Line) : Prop :=
  ∃ a r b, Slice w A C a r b ∧ depth w A a b = k ∧ literalStep w a r = s
private noncomputable def selfList (w : Line) (A C : Marker) (n i : ℕ) : ℤ × Line := by
  classical
  exact if e : ∃ s, IsStep w A C (n-i) s then e.choose else (0,fun _ => 0)
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d r t : ℤ}
  {e : ℕ → ℤ} {n k i j u v : ℕ}
lemma Level.le (h : Level w A C n r) (s : Level w A C k t)
    (g : BestPair w A C) : n ≤ k ↔ r ≤ t := by
  obtain ⟨a,b,p,rfl,rfl⟩ := h
  obtain ⟨c,d,q,rfl,rfl⟩ := s
  exact depth_le g.flip p q
lemma Level.label (h : Level w A C n (u-S.span)) (g : BestPair w A C) :
    countOf w A C S u = n := by
  have ex : ∃ k, Level w A C k (u-S.span) := ⟨n,h⟩
  rw [countOf,dif_pos ex]
  exact le_antisymm ((ex.choose_spec.le h g).mpr le_rfl) ((h.le ex.choose_spec g).mpr le_rfl)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma visit (i : ℕ) : LiveSpan w A C (e i+S.span) (e (i+1)) :=
  h.layout.liveAC (h.layout.rest (h.step i) (h.late i))
    ((h.late i).trans (h.layout.firstA (h.step i).start (h.late i)).later.le)
lemma levelAt (i : ℕ) : Level w A C (depth w A (e i+S.span) (e (i+1)))
    (weight e i - S.span) :=
  ⟨_,_,h.visit i,rfl,by have := h.val i; omega⟩
lemma count_val (i : ℕ) :
    countOf w A C S (weight e i) = depth w A (e i+S.span) (e (i+1)) :=
  (h.levelAt i).label h.layout.best.toBestPair
lemma count_pos (i : ℕ) : 0 < countOf w A C S (weight e i) :=
  (h.count_val i).symm ▸ depth_pos (h.visit i)
lemma count_le (i j : ℕ) :
    countOf w A C S (weight e i) ≤ countOf w A C S (weight e j) ↔ weight e i ≤ weight e j := by
  rw [h.count_val,h.count_val,(h.levelAt i).le (h.levelAt j) h.layout.best.toBestPair]
  omega
lemma count_lt (i j : ℕ) :
    countOf w A C S (weight e i) < countOf w A C S (weight e j) ↔ weight e i < weight e j := by
  rw [← not_le,h.count_le,not_le]
lemma count_eq (i j : ℕ) :
    countOf w A C S (weight e i) = countOf w A C S (weight e j) ↔ weight e i = weight e j := by
  rw [le_antisymm_iff,le_antisymm_iff (a:=weight e i),h.count_le,h.count_le]
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows
variable {w : Line} {A C : Marker} {a b c d r s i j t : ℤ} {n k : ℕ}
lemma matchA (u : A.ends w a) (v : A.ends w c) (e : Block w w a c j)
    (l : a ≤ t) (h : t ≤ a+j) (m : A.ends w t) : A.ends w (c+(t-a)) := by
  intro z lo hi
  rw [m _ lo hi,add_assoc c]
  by_cases lt : t-a+z < 0
  · have f := u.same v (t-a+z) (by omega) lt
    rwa [show a+(t-a+z) = t+z by omega] at f
  have f := e (t-a+z) (by omega) (by omega)
  rwa [show a+(t-a+z) = t+z by omega] at f
lemma literal_eq (p : literalStep w a r = literalStep w c s) :
    SameReturn w a r c s := by
  have len : r-a = s-c := congrArg Prod.fst p
  refine ⟨len,?_⟩
  intro i l h
  simpa only [literalStep,if_pos (And.intro l h),if_pos (And.intro l (h.trans_eq len))]
    using congrFun (congrArg Prod.snd p) i
lemma self_step (g : BestPair w A C) (u : Slice w A C a r b) :
    selfList w A C (depth w A a b) 0 = literalStep w a r := by
  have ex : ∃ s, IsStep w A C (depth w A a b) s := ⟨_,a,r,b,u,rfl,rfl⟩
  rw [selfList,Nat.sub_zero,dif_pos ex]
  obtain ⟨c,s,d,v,count,eq⟩ := ex.choose_spec
  rw [← eq]
  have same := (depth_eq g.flip v.span u.span).mp count
  have other := (depth_eq g.flip v.piece u.piece).mp
    (by rw [depth_step u,depth_step v] at count; omega)
  have cp := g.chain v.span u.span same.le
  have := g.left.pos
  have := v.internal
  have le : s-c = r-a := by omega
  unfold literalStep
  apply Prod.ext le
  funext i
  dsimp only
  rw [← le]
  split
  · have x := cp (c-d+i) (by omega) (by omega)
    rwa [show d+(c-d+i) = c+i by omega,show b+(c-d+i) = a+i by omega] at x
  rfl
lemma self_next (u : Slice w A C a r b) (i : ℕ) :
    selfList w A C (depth w A a b) (i+1) = selfList w A C (depth w A r b) i := by
  unfold selfList
  rw [depth_step u,show depth w A r b+1-(i+1) = depth w A r b-i by omega]
lemma same_step (g : LivePair w A C) (u : LiveSpan w A C a b) (v : LiveSpan w A C c d)
    (e : Block w w a c j) (past : c+j < d)
    (lt : a < t) (rt : t < b) (le : t ≤ a+j) (hit : A.ends w t) :
    ∃ r s, Slice w A C a r b ∧ Slice w A C c s d ∧
      r-a = s-c ∧ r ≤ t ∧ Block w w r s (j-(r-a)) := by
  obtain ⟨r,x⟩ := g.oftenA.next a
  obtain ⟨s,y⟩ := g.oftenA.next c
  have f := x.first t lt hit
  have l := x.later
  have h := y.first _ (by omega : c < c+(r-a))
    (matchA u.1.fromA v.1.fromA e l.le (by omega) x.hit)
  have q := y.later
  have m := x.first _ (by omega : a < a+(s-c))
    (matchA v.1.fromA u.1.fromA e.flip q.le (by omega) y.hit)
  refine ⟨r,s,⟨u,x,by omega⟩,⟨v,y,by omega⟩,by omega,f,?_⟩
  intro i lo hi
  have z := e (r-a+i) (by omega) (by omega)
  rwa [show a+(r-a+i) = r+i by omega,show c+(r-a+i) = s+i by omega] at z

theorem read_self (g : BestPair w A C) (u : LiveSpan w A C a b) (v : LiveSpan w A C c d)
    (e : Block w w a c j) (past : c+j < d)
    (lt : a ≤ t) (rt : t < b) (le : t ≤ a+j) (hit : A.ends w t) :
    depth w A a b + depth w A (c+(t-a)) d = depth w A c d + depth w A t b ∧
      depth w A a b - depth w A t b < depth w A c d ∧
      ∀ i, i < depth w A a b - depth w A t b →
        selfList w A C (depth w A a b) i = selfList w A C (depth w A c d) i := by
  suffices aux : ∀ n : ℕ, t-a ≤ (n:ℤ) →
      depth w A a b + depth w A (c+(t-a)) d = depth w A c d + depth w A t b ∧
      depth w A a b - depth w A t b < depth w A c d ∧
        ∀ i, i < depth w A a b - depth w A t b →
          selfList w A C (depth w A a b) i = selfList w A C (depth w A c d) i from
    aux (t-a).toNat (by omega)
  intro n
  induction n generalizing a c j with
  | zero =>
    intro hi
    have := depth_pos v
    rw [show a = t by omega]
    rw [sub_self,add_zero]
    exact ⟨by omega,by omega,fun i l => by omega⟩
  | succ n ih =>
    intro hi
    rcases lt.eq_or_lt with rfl|l
    · have := depth_pos v
      rw [sub_self,add_zero]
      exact ⟨by omega,by omega,fun i k => by omega⟩
    obtain ⟨r,s,p,q,eq,bound,copy⟩ := same_step g.toLivePair u v e past l rt le hit
    have := p.next.later
    obtain ⟨balance,short,same⟩ := ih p.piece q.piece copy (by omega) bound (by omega) (by omega)
    have := depth_step p
    have := depth_step q
    rw [show c+(t-a) = s+(t-r) by omega]
    refine ⟨by omega,by omega,?_⟩
    intro i lo
    cases i with
    | zero =>
        rw [self_step g p,self_step g q]
        unfold literalStep
        apply Prod.ext eq
        funext k
        dsimp only
        rw [← eq]
        split
        · exact e k (by omega) (by omega)
        rfl
    | succ i =>
      rw [self_next p,self_next q]
      exact same i (by omega)
end Isolated

namespace CurlingRotation
open CurlingComb

private structure ForkList {α : Type*} (f : ℕ → α) (z t w : ℕ) : Prop where
  pos : 0 < t
  middle : t < w
  bigger : w < z
  outer : HasStep f (z-1) (z-t)
  same : Agree f (z-w) (t-1)
  diff : f (t-1) ≠ f (t-1+(z-w))
private def FullStep {α : Type*} (f : ℕ → α) (z u : ℕ) : Prop :=
  ∃ p, 0 < p ∧ p ≤ u+1 ∧ Agree f p (z-u-2)
variable {α : Type*} {f : ℕ → α} {z t w u j : ℕ}

theorem ForkList.short (r : ForkList f z t w) : 2*t < z := by
  have := r.pos
  have := r.middle
  have := r.bigger
  have := early r.outer (by omega) r.same (by omega) r.diff
  omega

theorem ForkList.no_smaller (r : ForkList f z t w) (s : FullStep f z u) : t ≤ u := by
  by_contra! small
  obtain ⟨p,pos,le,ag⟩ := s
  have := r.short
  have := r.middle
  have := r.bigger
  have sub : Agree (wrap f (z-t)) p (z-t-1) :=
    wrap_agree r.outer (by omega) (fun i hi => ag i (by omega)) (by omega)
  have loop : Loop (wrap f (z-t)) (z-t-1+1) := by
    rw [show z-t-1+1 = z-t by omega]
    exact wrap_loop _ _
  have per := (aligned r.outer (by omega) (by omega) pos (by omega) (loop.one_left sub)).1
  have := early per pos r.same (by omega) r.diff
  omega

theorem ForkList.two (r : ForkList f z t w) (s : FullStep f z t) :
    ∀ i, i < z-1 → f i = f (t-1) ∨ f i = f (t-1+(z-w)) := by
  have := r.pos
  have := r.short
  have := r.middle
  have := r.bigger
  have usePeriod (p : ℕ) (pos : 0 < p) (per : HasStep f (z-1) p) (le : p ≤ t+1) :
      ∃ a b, ∀ i, i < z-1 → f i = a ∨ f i = b := by
    rcases near per pos r.same (by omega) (by omega) with all|done
    · have bad := all (t-1)
      rw [wrap_eq per pos _ (by omega),wrap_eq per pos _ (by omega)] at bad
      exact (r.diff bad).elim
    exact done
  obtain ⟨p,pos,le,ag⟩ := s
  obtain ⟨a,b,pair⟩ : ∃ a b, ∀ i, i < z-1 → f i = a ∨ f i = b := by
    rcases near r.outer (by omega) ag (by omega) (by omega) with all|done
    · exact usePeriod p pos
        (aligned r.outer (by omega) (by omega) pos (by omega) all).1 le
    exact done
  intro i l
  have ne := r.diff
  rcases pair (t-1) (by omega) with e|e <;>
    rcases pair (t-1+(z-w)) (by omega) with g|g <;>
    rcases pair i l with k|k <;> grind
end CurlingRotation

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j x : ℤ}
  {e : ℕ → ℤ} {n u v a z b i : ℕ}
lemma self_shift (le : b ≤ z) (i : ℕ) :
    selfList w A C b i = selfList w A C z (i + (z-b)) := by
  unfold selfList
  rw [show z-(i+(z-b)) = b-i by omega]
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma read_return (prefixEq : Block w w (e v) (e n) j)
    (endLt : e n+j < e (n+1)) (lo : e v+S.span ≤ x)
    (hi : x < e (v+1)) (copied : x ≤ e v+j) (hit : A.ends w x) :
    countOf w A C S (weight e v) + depth w A (e n+(x-e v)) (e (n+1)) =
      countOf w A C S (weight e n) + depth w A x (e (v+1)) ∧
    countOf w A C S (weight e v) - depth w A x (e (v+1)) < countOf w A C S (weight e n) ∧
      ∀ i, i < countOf w A C S (weight e v) - depth w A x (e (v+1)) →
        selfList w A C (countOf w A C S (weight e v)) i =
          selfList w A C (countOf w A C S (weight e n)) i := by
  rw [h.count_val,h.count_val]
  rw [show e n+(x-e v) = e n+S.span+(x-(e v+S.span)) by omega]
  refine read_self h.layout.best.toBestPair (h.visit v) (h.visit n) (j:=j-S.span)
    ?_ (by omega) lo hi (by omega) hit
  intro k l r
  have := (h.layout.firstA (h.step v).start (h.late v)).later
  rw [add_assoc,add_assoc]
  exact prefixEq _ (by omega) (by omega)
lemma past_source (d : SplitAt w C e z a n u v j) (hit : A.ends w x)
    (hi : x < e (v+1)) (span : LiveSpan w A C x (e (v+1)))
    (lt : countOf w A C S (weight e u) < depth w A x (e (v+1))) :
    x-A.len < e v+j := by
  by_contra! bad
  have g := h.layout.best.toBestPair
  rw [h.count_val] at lt
  have more := mt (depth_le g.flip span (h.visit u)).mpr (not_le.mpr lt)
  have back := hit.copy d.offset.copy.flip (by omega) hi.le
  have lim := h.layout.limited (h.step u) (h.step v) (h.less d.lt) d.offset
  have side := g.apart _ _ back (h.step u).start
  have := g.left.pos
  have := (h.layout.firstA (h.step u).start (h.late u)).first _ (by omega) back
  omega
lemma key_agree (d : SplitAt w C e z a n u v j) :
    countOf w A C S z - countOf w A C S a - 2 < countOf w A C S (weight e n) ∧
      ∀ i, i < countOf w A C S z - countOf w A C S a - 2 →
        selfList w A C (countOf w A C S z) i =
          selfList w A C (countOf w A C S (weight e n)) i := by
  rw [← d.source,← d.base]
  have pos := h.count_pos n
  by_cases large : countOf w A C S (weight e u) + 2 < countOf w A C S (weight e v)
  · obtain ⟨r,t,base,s,eq⟩ := proper_depth h.layout.best.toLivePair.flip (h.visit v)
      (n:=countOf w A C S (weight e u)+1) (by omega) (by rw [← h.count_val]; omega)
    have late := h.past_source d s.next.hit s.piece.1.later s.piece (by omega)
    have := h.layout.best.left.distance s.span.1.fromA s.next.hit s.next.later
    have rcopy := h.read_return d.fork.common.flip d.fork.bound base
      s.span.1.later (by omega) s.span.1.fromA
    have rcopy := rcopy.2
    rw [depth_step s,eq] at rcopy
    rwa [show countOf w A C S (weight e v) - countOf w A C S (weight e u) - 2 =
      countOf w A C S (weight e v) - (countOf w A C S (weight e u)+1+1) by omega]
  exact ⟨by omega,fun i l => by omega⟩

theorem full_step (d : SplitAt w C e z a n u v j) (lt : weight e n < z) :
    FullStep (selfList w A C (countOf w A C S z))
      (countOf w A C S z) (countOf w A C S a) := by
  obtain ⟨short,same⟩ := h.key_agree d
  have less : countOf w A C S (weight e n) < countOf w A C S z := by
    rw [← d.base,h.count_lt,d.base]
    exact lt
  refine ⟨countOf w A C S z-countOf w A C S (weight e n),by omega,by omega,?_⟩
  intro i l
  exact (same i l).trans (self_shift less.le i)

theorem key_step (d : Key w C e B z a b) (lt : b < z) :
    FullStep (selfList w A C (countOf w A C S z))
      (countOf w A C S z) (countOf w A C S a) := by
  obtain ⟨n,g,rfl⟩ := d
  obtain ⟨u,v,j,r⟩ := h.keyHit g
  exact h.full_step r lt
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j k x y : ℤ}
  {e : ℕ → ℤ} {n u v a z b i : ℕ}

private structure LastOn (w : Line) (A C : Marker) (S : Row) (e : ℕ → ℤ) (v : ℕ) (x : ℤ) : Prop where
  start : e v+S.span ≤ x
  fine : x < e (v+1)
  hit : A.ends w x
  last : ∀ t, x < t → A.ends w t → e (v+1) ≤ t
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma last_on (v : ℕ) : ∃ x, LastOn w A C S e v x := by
  obtain ⟨x,l,r,m,t⟩ := h.layout.lastA (h.step v) (h.late v)
  exact ⟨x,l,r,m,t⟩
lemma one_left (s : LastOn w A C S e v x) : depth w A x (e (v+1)) = 1 := by
  have span := span_inside (h.visit v) s.start s.fine s.hit
  exact depth_one (show Direct w A C x (e (v+1)) from
    ⟨⟨span.1,fun t l r hit => r.not_ge (s.last _ l hit)⟩,span.2⟩) h.layout.best.toEndPair.flip
lemma last_before (s : LastOn w A C S e v x) (late : e (v+1)-C.len ≤ e v+j) :
    x ≤ e v+j := by
  have := h.layout.best.apart _ _ s.hit (h.step v).hit
  have := s.fine
  have := h.layout.best.left.pos
  omega

theorem read_edge (s : LastOn w A C S e v x) (pre : Block w w (e v) (e n) j)
    (past : e n+j < e (n+1)) (bound : e v+j < e (v+1))
    (edge : x ≤ e v+j) (lt : weight e v < weight e n) :
    (∀ i, i < countOf w A C S (weight e v)-1 →
        selfList w A C (countOf w A C S (weight e v)) i =
        selfList w A C (countOf w A C S (weight e n)) i) ∧
    ∃ r, e n+j < r ∧
      selfList w A C (countOf w A C S (weight e n)) (countOf w A C S (weight e v)-1) =
      literalStep w (e n+(x-e v)) r := by
  obtain ⟨bal,_,cp⟩ := h.read_return pre past s.start s.fine edge s.hit
  rw [h.one_left s] at bal cp
  have inc := (h.count_lt v n).mpr lt
  have len := (h.layout.firstA (h.step v).start (h.late v)).room h.layout.best.toEndPair.flip
  have lo := s.start
  have atN := s.hit.copy pre.tail (by omega) edge
  rw [show e n+j-(e v+j-x) = e n+(x-e v) by omega] at atN
  have span := span_inside (h.visit n) (by omega) (by omega) atN
  obtain ⟨r,q⟩ := split_depth h.layout.best.toLivePair.flip span (by omega)
  refine ⟨cp,r,?_,?_⟩
  · by_contra! bad
    have := q.next.later
    have back := q.next.hit.copy pre.tail.flip (by omega) bad
    have := s.last _ (by omega) back
    omega
  have eq := self_step h.layout.best.toBestPair q
  have := h.count_pos v
  unfold selfList at eq ⊢
  rw [Nat.sub_zero] at eq
  rwa [show countOf w A C S (weight e n) - (countOf w A C S (weight e v)-1) =
    depth w A (e n+(x-e v)) (e (n+1)) by omega]
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
  {e : ℕ → ℤ} {n q v i : ℕ}

private structure SharedEnd (w : Line) (A C : Marker) (S : Row) (e : ℕ → ℤ) (v n i : ℕ)
    (j : ℤ) : Prop where
  late : ∃ x, LastOn w A C S e v x ∧ x ≤ e v+j
  bound : e v+j < e (v+1)
  one : Block w w (e v) (e n) j
  two : Block w w (e v) (e i) j
  pre : e n+j < e (n+1)
  post : e i+j < e (i+1)
  diff : w (e n+j) ≠ w (e i+j)
private noncomputable def TripFork (w : Line) (A C : Marker) (S : Row) (z t y : ℕ) : Prop :=
  ForkList (selfList w A C (countOf w A C S z))
    (countOf w A C S z) (countOf w A C S t) (countOf w A C S y)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma clipped (u : F3Trace.Window w C e n j p s f B q 1)
    (r : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j) :
    SharedEnd w A C S e (n-q) n i j := by
  obtain ⟨x,t⟩ := h.last_on (n-q)
  have cut := (u.clip.resolve_left (by omega)).2
  have := u.back
  have := u.next
  have hi := h.last_before t (j:=s) (by omega)
  have gap := u.pay.shift
  have e1 : Block w w (e (n-q)) (e n) j := fun k l b => u.fork.common.flip k l (by omega)
  have early : x ≤ e (n-q)+j := by
    by_contra! bad
    have eq := u.fork.common.flip (x-1-e (n-q)) (by have := r.nn; omega) (by omega)
    rw [show e (n-q)+(x-1-e (n-q)) = x-1 by omega,t.hit.low h.layout.best.left] at eq
    exact u.pay.gap _ (by omega) (by omega) eq.symm
  exact ⟨⟨x,t,early⟩,by have := u.fork.before; omega,e1,
    fun k l b => (e1 k l b).trans (r.common k l b),r.bound,r.before,by rw [r.high,r.low]; decide⟩
lemma share_le (u : SharedEnd w A C S e v n i j) : weight e v ≤ weight e i := by
  obtain ⟨x,t,l⟩ := u.late
  have le := (h.read_return u.two u.post t.start t.fine l t.hit).2.1
  rw [h.one_left t] at le
  exact (h.count_le _ _).mp (by omega)
lemma share_ne (u : SharedEnd w A C S e v n i j) : weight e n ≠ weight e i := by
  intro eq
  obtain ⟨x,t,l⟩ := u.late
  have lo := t.start
  have := (h.layout.firstA (h.step v).start (h.late v)).later
  have := u.pre
  exact u.diff (((h.literal n i).mpr eq).2 j (by omega) (by omega))

theorem share_fork (u : SharedEnd w A C S e v n i j)
    (mid : weight e v < weight e n) (big : weight e n < weight e i) :
    TripFork w A C S (weight e i) (weight e v) (weight e n) := by
  obtain ⟨x,t,l⟩ := u.late
  obtain ⟨a,r,hr,eqr⟩ := h.read_edge t u.one u.pre u.bound l mid
  obtain ⟨b,d,hd,eqd⟩ := h.read_edge t u.two u.post u.bound l (mid.trans big)
  have sm := (h.count_lt v n).mpr mid
  have lg := (h.count_lt n i).mpr big
  have pos := h.count_pos v
  refine ⟨pos,sm,lg,?_,?_,?_⟩
  · intro k lo
    exact (b k (by omega)).symm.trans (self_shift (sm.trans lg).le k)
  · intro k lo
    exact (b k lo).symm.trans ((a k lo).trans (self_shift lg.le k))
  intro bad
  rw [← self_shift lg.le,eqr,eqd] at bad
  have same := (literal_eq bad).2 (e v+j-x) (by omega) (by omega)
  rw [show e i+(x-e v)+(e v+j-x) = e i+j by omega,
    show e n+(x-e v)+(e v+j-x) = e n+j by omega] at same
  exact u.diff same.symm

theorem clipped_le (u : F3Trace.Window w C e n j p s f B q 1)
    (r : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j) :
    weight e (n-q) ≤ weight e i ∧ weight e (n-q) < weight e n ∧ weight e n ≠ weight e i :=
  ⟨h.share_le (h.clipped u r),h.higher u,h.share_ne (h.clipped u r)⟩

theorem clipped_fork (u : F3Trace.Window w C e n j p s f B q 1)
    (r : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (lt : weight e n < weight e i) :
    TripFork w A C S (weight e i) (weight e (n-q)) (weight e n) :=
  h.share_fork (h.clipped u r) (h.higher u) lt
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {e : ℕ → ℤ} {q t y z b u v : ℕ}
private def ClipPay (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (q z t y : ℕ) : Prop :=
  ∃ n j p s f, F3Trace.Window w C e n j p s f B q 1 ∧
    weight e (n-q) = t ∧ weight e n = y ∧ ∃ i, weight e i = z ∧
      ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j
lemma FirstPay.clip (p : FirstPay w C e B z t y) : ClipPay w C e B 1 z t y := p.pay
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma clip_le (p : ClipPay w C e B q z t y) : t ≤ z ∧ t < y ∧ y ≠ z := by
  obtain ⟨n,j,p,s,f,d,rfl,rfl,i,rfl,r⟩ := p
  exact h.clipped_le d r
lemma clip_fork (p : ClipPay w C e B q z t y) (lt : y < z) :
    TripFork w A C S z t y := by
  obtain ⟨n,j,p,s,f,d,rfl,rfl,i,rfl,r⟩ := p
  exact h.clipped_fork d r lt

theorem first_le (p : FirstPay w C e B z t y) : t ≤ z ∧ t < y ∧ y ≠ z :=
  h.clip_le p.clip

theorem clip_key (p : ClipPay w C e B q z t y) (lt : y < z)
    (k : Key w C e B z u b) (lo : b < z) : t ≤ u := by
  have le := ForkList.no_smaller (h.clip_fork p lt) (h.key_step k lo)
  obtain ⟨n,_,_,_,_,_,rfl,_⟩ := p
  obtain ⟨m,g,_⟩ := k
  obtain ⟨i,j,s,d⟩ := h.keyHit g
  rw [← d.source] at le ⊢
  exact (h.count_le _ _).mp le
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps CurlingRotation
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i n q t u y z : ℕ}
private def Reg (D : ℕ → ℕ) (z t : ℕ) := Low D z t ∧ CurlingWords.Pair D t z
private def Irr (D : ℕ → ℕ) (z t : ℕ) := Low D z t ∧ ¬ CurlingWords.Pair D t z
lemma actualSplit {j p s f : ℤ} {r : ℕ} (d : F3Trace.Window w C e n j p s f B q r) :
    F3Trace.Window w C e n s p s f B q r := by
  have := d.pay.shift
  have := d.pay.early
  exact ⟨d.trace,d.hard,⟨d.pay.target,d.pay.endpoint.least,d.pay.copied,d.pay.fork,
    d.pay.start,le_rfl,by omega,d.pay.inside,d.pay.gap.sub (by omega) le_rfl,d.pay.endpoint⟩,
    d.late,d.pos,d.le,d.back,d.next,d.clip⟩
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t u y z : ℕ}
private def LocalOnly (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (n : ℕ) :=
  ∀ j p s f q r, F3Trace.Window w C e n j p s f B q r → q = 1

private structure JumpTo (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) : Prop where
  irr : Irr (weight e) z t
  choice : Follower (weight e) (price w C e B) t y
  pay : FirstPay w C e B z t y
  lt : t < y
  target : Reg (weight e) z y

private def JumpToSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) : Prop :=
  (Irr (weight e) z t) ∧
  (FollowerSpec (weight e) (costOf w C e B) t y) ∧
  (FirstPaySpec w C e B z t y) ∧
  (t < y) ∧
  (Reg (weight e) z y)

lemma JumpTo.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) :
    JumpTo w C e B z t y ↔ JumpToSpec w C e B z t y := by
  unfold JumpToSpec
  simp only [← Follower.iff_spec, ← costOf_eq, ← FirstPay.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩,
    fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩⟩

lemma Chosen.twoLocal (g : Chosen w C e B x a 2) : LocalOnly w C e B (a + 2) := by
  intro _ _ _ _ _ _ d
  have := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma onlyClip (g : Chosen w C e B x a n) (loc : LocalOnly w C e B (a + n))
    (diff : x (n - 2) ≠ x (n - 1))
    (d : F3Trace.Window w C e (a + n) j p s f B q r) : q = 1 ∧ r = 1 := by
  have one := loc _ _ _ _ _ _ d
  subst q
  rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact False.elim (diff (h.localFull g d).2.1)
  exact ⟨rfl,rfl⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b c d i t u y z : ℕ}
lemma twoOften (p : CurlingWords.Pair D a b) :
    Often D (fun i => if i = 0 then a else b) 2 := by
  intro N
  obtain ⟨j,l,x,y⟩ := p N
  refine ⟨j,l,?_⟩
  intro i hi
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact x
  exact y
lemma threeOften (p : Triple D a b c) :
    Often D (fun i => if i = 0 then a else if i = 1 then b else c) 3 := by
  intro N
  obtain ⟨j,l,x,y,r⟩ := p N
  refine ⟨j,l,?_⟩
  intro i hi
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · exact x
  · exact y
  exact r
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma pickPair (p : CurlingWords.Pair (weight e) a b) :
    ∃ x i, Often (weight e) x 3 ∧ x 0 = a ∧ x 1 = b ∧ Chosen w C e B x i 2 := by
  obtain ⟨x,o,g,least⟩ := (twoOften p).extend h.finite (price w C e B)
  obtain ⟨i,_,v⟩ := h.chooseWord o least 0
  exact ⟨x,i,o,g 0 (by decide),g 1 (by decide),v⟩
lemma increasingPair (v : Preferred w C e z) (p : CurlingWords.Pair (weight e) a b)
    (lt : a < b) : Triple (weight e) a b z := by
  obtain ⟨x,i,o,l,r,g⟩ := h.pickPair p
  have end_ : x 2 = z := by
    by_contra bad
    have := (h.afterPair v g (by omega) bad).2
    omega
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rwa [l,r,end_] at tr
end Stream
end Isolated

namespace CurlingLaps
private abbrev Place := ℕ × ℕ
end CurlingLaps

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k m n t y z : ℕ}
lemma BaseRow.triple (v : BaseRow w C e B M z m) (i : ℕ) :
    Triple (weight e) (weight e i) (weight e (i + 1)) (weight e (i + 2)) :=
  Often.triple (v.short i (by decide : 3 ≤ 4)) (i := 0) (by decide)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma beforeDouble (v : BaseRow w C e B M z m)
    (p : CurlingWords.Pair (weight e) y y) :
    ∃ b, b < y ∧ Triple (weight e) b y y := by
  obtain ⟨i,l,h1,h2⟩ := p 1
  have first : weight e (i - 1 + 1) = y := by rwa [show i - 1 + 1 = i by omega]
  have last : weight e (i - 1 + 2) = y := by rwa [show i - 1 + 2 = i + 1 by omega]
  have lt := h.ordered (i - 1) 1 (by decide) (by
    intro r lo hi
    rw [show r = 1 by omega]
    exact first.trans last.symm)
  have tr := v.triple (i - 1)
  rw [first,last] at tr
  exact ⟨_,lt_of_lt_of_eq lt first,tr⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b c i k m n t y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma pickTriple (p : Triple (weight e) a b c) :
    ∃ x i, Often (weight e) x 4 ∧ x 0 = a ∧ x 1 = b ∧ x 2 = c ∧ Chosen w C e B x i 3 := by
  obtain ⟨x,o,g,least⟩ := (threeOften p).extend h.finite (price w C e B)
  obtain ⟨i,_,v⟩ := h.chooseWord o least 0
  exact ⟨x,i,o,g 0 (by decide),g 1 (by decide),g 2 (by decide),v⟩
lemma threeLocal (u : Chosen w C e B x a 3) (ne : x 0 ≠ x 2) :
    LocalOnly w C e B (a + 3) := by
  intro j p l f q r d
  have := d.pos
  have := u.fit _ _ _ _ _ _ d
  have := d.small
  by_contra diff
  have eq : q = 2 := by omega
  subst q
  exact ne ((h.chosenTest u d (by decide)).copies 0 (by omega) (by decide))
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f j' p' s' f' : ℤ}
variable {e : ℕ → ℤ} {a b i k n q q' r t u x y z : ℕ}
private def slotIndex (n q r : ℕ) := if r = 0 then n - 3 * q else second n q
private def Slot (e : ℕ → ℤ) (n q r k t a : ℕ) :=
  r = k ∧ weight e (n - q) = t ∧ weight e (slotIndex n q r) = a
private def Via (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) (j : ℤ) :=
  ∃ p s f q, F3Trace.Window w C e n j p s f B q k ∧
    weight e (n - q) = t ∧ weight e (slotIndex n q k) = a

private def ViaSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) (j : ℤ) : Prop :=
  ∃ p s f q, F3Trace.WindowSpec w C e n j p s f B q k ∧
    weight e (n - q) = t ∧ weight e (slotIndex n q k) = a

lemma Via.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) (j : ℤ) :
    Via w C e B k t a n j ↔ ViaSpec w C e B k t a n j := by
  unfold Via ViaSpec
  simp only [← F3Trace.Window.iff_spec]

private structure SelectAt (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) : Prop where
  hit : ∃ j, Via w C e B k t a n j
  unique : ∀ i j, ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j →
    price w C e B t ≤ price w C e B (weight e i) → Via w C e B k t a n j

private def SelectAtSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) : Prop :=
  (∃ j, ViaSpec w C e B k t a n j) ∧
  (∀ i j, ForkAtSpec w C (e n) (e (n + 1)) (e i) (e (i + 1)) j →
    costOf w C e B t ≤ costOf w C e B (weight e i) → ViaSpec w C e B k t a n j)

lemma SelectAt.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) :
    SelectAt w C e B k t a n ↔ SelectAtSpec w C e B k t a n := by
  unfold SelectAtSpec
  simp only [← Via.iff_spec, ← ForkAt.iff_spec, ← costOf_eq]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

private def Selection (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a y : ℕ) :=
  ∃ n, SelectAt w C e B k t a n ∧ weight e n = y

private def SelectionSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a y : ℕ) : Prop :=
  ∃ n, SelectAtSpec w C e B k t a n ∧ weight e n = y

lemma Selection.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a y : ℕ) :
    Selection w C e B k t a y ↔ SelectionSpec w C e B k t a y := by
  unfold Selection SelectionSpec
  simp only [← SelectAt.iff_spec]

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma selectOffset (d : F3Trace.Window w C e n j p s f B q k)
    (d' : F3Trace.Window w C e i j' p' s' f' B q' k)
    (cmp : weight e (n - q) = weight e (i - q'))
    (aux : weight e (slotIndex n q k) = weight e (slotIndex i q' k)) : s = s' := by
  rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have := d.fits
    have := d'.fits
    have src : weight e (n - 3 * q) = weight e (i - 3 * q') := aux
    have eq := h.unique (h.completeLess d) (h.completeLess d') src
      (d.completeFrom h.layout.actual h.good rfl (by omega))
      (d'.completeFrom h.layout.actual h.good rfl (by omega))
    have gap := ((h.literal _ _).mpr cmp).1
    omega
  exact h.clipSame d d' cmp aux
lemma sameOffer (d : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)
    (l : Via w C e B k t a n j) (r' : Via w C e B k t a i j') : False := by
  obtain ⟨_,s,_,q,g,c1,b1⟩ := l
  obtain ⟨_,s',_,q',g',c2,b2⟩ := r'
  have cmp := c1.trans c2.symm
  have eq := h.selectOffset g g' cmp (b1.trans b2.symm)
  have fork := h.moveFork g'.fork (x := i) (y := n - q) rfl cmp.symm
  rw [← eq] at fork
  rcases g.pay.shift.eq_or_lt with hit|lt
  · subst j
    have := d.low
    have := fork.high
    omega
  have diff := (g.fork.common _ d.nn lt).trans (fork.common _ d.nn lt).symm
  rw [d.high,d.low] at diff
  omega
lemma viaPrice (d : Via w C e B k t a n j) :
    price w C e B t < price w C e B (weight e n) := by
  obtain ⟨_,_,_,_,g,rfl,_⟩ := d
  exact h.forkPrice g.fork
lemma selectPrice (p : Selection w C e B k t a y) :
    price w C e B t < price w C e B y := by
  obtain ⟨_,d,rfl⟩ := p
  exact h.viaPrice (Classical.choose_spec d.hit)
lemma cheapestVia (p : Selection w C e B k t a y) (d : Via w C e B k t a n j) :
    price w C e B y ≤ price w C e B (weight e n) := by
  obtain ⟨i,g,rfl⟩ := p
  by_contra! lt
  obtain ⟨l,fork⟩ := h.priceFork lt
  exact h.sameOffer fork (g.unique _ _ fork (h.viaPrice d).le) d
lemma selected (p : Selection w C e B k t a y) (r' : Selection w C e B k t a x) :
    y = x := by
  obtain ⟨i,g,rfl⟩ := p
  obtain ⟨n,d,rfl⟩ := r'
  obtain ⟨_,v⟩ := g.hit
  obtain ⟨_,u'⟩ := d.hit
  exact h.priceEq (le_antisymm (h.cheapestVia ⟨i,g,rfl⟩ u') (h.cheapestVia ⟨n,d,rfl⟩ v))
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b c i k n q r t u v y z : ℕ}
lemma via_of_slot (d : F3Trace.Window w C e n j p s f B q r)
    (g : Slot e n q r k t a) : Via w C e B k t a n j := by
  obtain ⟨rfl,cmp,src⟩ := g
  exact ⟨p,s,f,q,d,cmp,src⟩
lemma Chosen.oneSlot (g : Chosen w C e B x i n) (pos : 0 < n) (last : x (n - 1) = t) :
    Slot e (i + n) 1 1 1 t t := by
  have cmp : weight e (i + n - 1) = t := by
    rw [show i + n - 1 = i + (n - 1) by omega,g.text _ (by omega),last]
  exact ⟨rfl,cmp,by simpa [slotIndex,second] using cmp⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma bySlot (row : Preferred w C e z) (g : Chosen w C e B x i n) (ne : x n ≠ z)
    (only : ∀ j p s f q r, F3Trace.Window w C e (i + n) j p s f B q r →
      Slot e (i + n) q r k t a) : Selection w C e B k t a (x n) := by
  obtain ⟨j,_,_,_,_,_,d⟩ := h.windowAt row g ne
  refine ⟨i + n,⟨⟨j,via_of_slot d (only _ _ _ _ _ _ d)⟩,?_⟩,g.text _ le_rfl⟩
  intro l j fork _
  obtain ⟨_,_,_,_,_,u'⟩ := g.offers l j fork
  exact via_of_slot u' (only _ _ _ _ _ _ u')
lemma byOther (row : Preferred w C e z) (g : Chosen w C e B x i n) (ne : x n ≠ z)
    (base : Selection w C e B k z a y)
    (options : ∀ j p s f q r, F3Trace.Window w C e (i + n) j p s f B q r →
      Slot e (i + n) q r k z a ∨ Slot e (i + n) q r c y b) :
    x n = y ∨ Selection w C e B c y b (x n) := by
  obtain ⟨l,d,eq⟩ := base
  subst y
  have le : price w C e B (weight e l) ≤ price w C e B (weight e (i + n)) := by
    obtain ⟨_,_,_,_,_,_,pay⟩ := h.windowAt row g ne
    rcases options _ _ _ _ _ _ pay with left|right
    · exact h.cheapestVia ⟨l,d,rfl⟩ (via_of_slot pay left)
    exact (h.viaPrice (via_of_slot pay right)).le
  rcases le.eq_or_lt with eq|lt
  · exact Or.inl ((g.text _ le_rfl).symm.trans (h.priceEq eq).symm)
  have aux (u : ℕ) (j : ℤ)
      (fork : ForkAt w C (e (i + n)) (e (i + n + 1)) (e u) (e (u + 1)) j)
      (high : price w C e B (weight e l) ≤ price w C e B (weight e u)) :
      Via w C e B c (weight e l) b (i + n) j := by
    obtain ⟨p,s,f,q,r,pay⟩ := g.offers _ _ fork
    rcases options _ _ _ _ _ _ pay with left|right
    · obtain ⟨j',via⟩ := d.hit
      have paid := via_of_slot pay left
      obtain ⟨_,_,_,q',d1,cmp1,src1⟩ := paid
      obtain ⟨_,_,_,q'',d2,cmp2,src2⟩ := via
      have offset := h.selectOffset d1 d2 (cmp1.trans cmp2.symm) (src1.trans src2.symm)
      have ref := h.moveFork d2.fork (x := l) (y := i + n - q') rfl (cmp2.trans cmp1.symm)
      rw [← offset] at ref
      have late := d1.pay.shift
      have lt' : price w C e B (weight e u) < price w C e B (weight e l) := by
        apply h.forkPrice (j := j)
        refine ⟨h.step _,h.step _,fork.nn,by have := ref.bound; omega,fork.before,?_,?_,fork.low⟩
        · intro a lo hi
          exact (ref.common _ lo (hi.trans_le late)).trans
            ((d1.fork.common _ lo (hi.trans_le late)).symm.trans (fork.common _ lo hi))
        rcases late.eq_or_lt with hit|strict
        · rw [hit]
          exact ref.high
        exact (ref.common _ fork.nn strict).trans
          ((d1.fork.common _ fork.nn strict).symm.trans fork.high)
      exact False.elim (lt'.not_ge high)
    exact via_of_slot pay right
  obtain ⟨j',fork⟩ := h.priceFork lt
  exact Or.inr ⟨i + n,⟨⟨j',aux l j' fork le_rfl⟩,aux⟩,g.text _ le_rfl⟩
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingComb F3Trace
variable {w : Line} {A C : Marker} {a b c d B M L : ℤ} {e : ℕ → ℤ} {R S : Row}
lemma literal_code : literalStep w a b = literalStep w c d ↔ SameReturn w a b c d := by
  refine ⟨literal_eq,?_⟩
  rintro ⟨len,cp⟩
  unfold literalStep
  apply Prod.ext len
  funext i
  dsimp only
  rw [← len]
  split
  · exact cp i (by omega) (by omega)
  rfl
lemma from_first (g : BestPair w A C) (hit : A.ends w a) :
    ∃ f, f 0 = a ∧ Coding w A f (fun i => literalStep w (f i) (f (i+1))) := by
  choose r hr using fun t => g.oftenA.next t
  let f : ℕ → ℤ := Nat.rec a (fun _ t => r t)
  have next (i : ℕ) : NextEnd w A (f i) (f (i+1)) := hr _
  refine ⟨f,rfl,⟨?_⟩,g.left,fun _ _ => literal_code⟩
  intro i
  refine ⟨next i,?_⟩
  cases i with
  | zero => exact hit
  | succ i => exact (next i).hit
lemma spell (g : BestPair w A C) (v : LiveSpan w A C (e 0) b)
    (r : Trace w A e) (i : ℕ) (lt : i < depth w A (e 0) b-1) :
    selfList w A C (depth w A (e 0) b) i = literalStep w (e i) (e (i+1)) := by
  have aux (j : ℕ) (hj : j < depth w A (e 0) b) :
      LiveSpan w A C (e j) b ∧ depth w A (e j) b = depth w A (e 0) b-j := by
    induction j with
    | zero => exact ⟨v,rfl⟩
    | succ j ih =>
      obtain ⟨s,dep⟩ := ih (by omega)
      obtain ⟨x,q⟩ := split_depth g.toLivePair.flip s (by omega)
      have eq := q.next.unique (r.step j).toNextEnd
      subst x
      exact ⟨q.piece,by have := depth_step q; omega⟩
  obtain ⟨p,dep⟩ := aux i (by omega)
  have q : Slice w A C (e i) (e (i+1)) b :=
    ⟨p,(r.step i).toNextEnd,(aux (i+1) (by omega)).1.1.later⟩
  have eq := self_step g q
  unfold selfList at eq ⊢
  rwa [Nat.sub_zero,dep] at eq

theorem free_list (g : BestPair w A C) (v : LiveSpan w A C a b)
    (act : Actual w B M) (start : B ≤ a) :
    NoCube (selfList w A C (depth w A a b)) (depth w A a b-1) := by
  obtain ⟨f,rfl,r⟩ := from_first g v.1.fromA
  intro i q pos le cp
  apply r.noCube act start i q pos
  intro j hi
  exact (spell g v r.toTrace (i+j) (by omega)).symm.trans
    ((cp _ (by omega) (by omega)).trans (spell g v r.toTrace (i+j+q) (by omega)))
lemma Stream.free (h : Stream w A C R S B M L e) (i : ℕ) :
    NoCube (selfList w A C (countOf w A C S (weight e i))) (countOf w A C S (weight e i)-1) := by
  rw [h.count_val]
  exact free_list h.layout.best.toBestPair (h.visit i) h.layout.actual
    ((h.good.trans (h.inc.monotone (Nat.zero_le i))).trans
      (h.layout.firstA (h.step i).start (h.late i)).later.le)
end Isolated

namespace Isolated
open Alternating F1Rows CurlingComb
variable {w : Line} {A C : Marker} {a b c d r t x y j : ℤ}
  {B M L : ℤ} {e : ℕ → ℤ} {R S : Row} {i n : ℕ}
lemma join_block (p : Block w w a c (r-a)) (eq : r-a = t-c)
    (q : Block w w r t (x-r)) : Block w w a c (x-a) := by
  intro k l h
  by_cases lt : k < r-a
  · exact p k l lt
  have z := q (a+k-r) (by omega) (by omega)
  rwa [show r+(a+k-r) = a+k by omega,show t+(a+k-r) = c+k by omega] at z
lemma direct_literal (g : BestPair w A C) (p : Direct w A C a b) (q : Direct w A C c d) :
    literalStep w a b = literalStep w c d := by
  have eq := p.unique g q
  have cp := g.chain p.span q.span eq.le
  have := g.left.pos
  apply literal_code.mpr
  refine ⟨eq,?_⟩
  intro k lo hi
  have h := cp (a+k-b) (by omega) (by omega)
  rwa [show b+(a+k-b) = a+k by omega,show d+(a+k-b) = c+k by omega] at h

theorem read_back {a c : ℤ} (g : BestPair w A C) (u : LiveSpan w A C a b) (v : LiveSpan w A C c d)
    (lt : depth w A a b < depth w A c d)
    (cp : ∀ i, i < depth w A a b-1 →
      selfList w A C (depth w A a b) i = selfList w A C (depth w A c d) i) :
    ∃ x y t, Direct w A C x b ∧ Slice w A C y t d ∧ a ≤ x ∧ x-a = y-c ∧
      Block w w a c (x-a) ∧ selfList w A C (depth w A c d) (depth w A a b-1) =
        literalStep w y t := by
  by_cases long : 2 ≤ depth w A a b
  · obtain ⟨r,p⟩ := split_depth g.toLivePair.flip u long
    obtain ⟨s,q⟩ := split_depth g.toLivePair.flip v (long.trans lt.le)
    have step := cp 0 (by omega)
    rw [self_step g p,self_step g q] at step
    obtain ⟨le,pre⟩ := literal_eq step
    have dep := depth_step p
    have dep' := depth_step q
    have nxt : ∀ i, i < depth w A r b-1 →
        selfList w A C (depth w A r b) i = selfList w A C (depth w A s d) i := by
      intro i hi
      rw [← self_next p,← self_next q]
      exact cp _ (by omega)
    obtain ⟨x,y,t,f,z,lo,eq,both,finalEq⟩ := read_back g p.piece q.piece (by omega) nxt
    have := p.next.later
    refine ⟨x,y,t,f,z,by omega,by omega,join_block pre le both,?_⟩
    rwa [show depth w A a b-1 = depth w A r b-1+1 by omega,self_next q]
  have := depth_pos u
  obtain ⟨t,p⟩ := split_depth g.toLivePair.flip v (by omega)
  refine ⟨a,c,t,⟨⟨u.1,?_⟩,u.2⟩,p,le_rfl,by omega,fun k l h => by omega,?_⟩
  · intro i lo hi hit
    obtain ⟨r,first⟩ := g.oftenA.next a
    have q : Slice w A C a r b := ⟨u,first,(first.first _ lo hit).trans_lt hi⟩
    have := depth_step q
    have := depth_pos q.piece
    omega
  rw [show depth w A a b-1 = 0 by omega,self_step g p]
termination_by depth w A a b
decreasing_by omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma back_edge (lt : weight e i < weight e n)
    (per : HasStep (selfList w A C (countOf w A C S (weight e n)))
      (countOf w A C S (weight e n)-1)
      (countOf w A C S (weight e n)-countOf w A C S (weight e i))) :
    ∃ x y t, LastOn w A C S e i x ∧ Direct w A C x (e (i+1)) ∧
      Slice w A C y t (e (n+1)) ∧ x-e i = y-e n ∧
      Block w w (e i) (e n) (x-e i) ∧
      selfList w A C (countOf w A C S (weight e n)) (countOf w A C S (weight e i)-1) =
        literalStep w y t := by
  have small := (h.count_lt i n).mpr lt
  have pre : ∀ k, k < countOf w A C S (weight e i)-1 →
      selfList w A C (countOf w A C S (weight e i)) k =
        selfList w A C (countOf w A C S (weight e n)) k := by
    intro k l
    exact (self_shift small.le k).trans (per k (by omega)).symm
  rw [h.count_val,h.count_val] at small pre ⊢
  obtain ⟨x,y,t,f,z,lo,eq,both,finalEq⟩ :=
    read_back h.layout.best.toBestPair (h.visit i) (h.visit n) small pre
  have start := h.layout.firstText (h.step i).start (h.step n).start (h.late i) (h.late n)
  refine ⟨x,y,t,⟨lo,f.later,f.fromA,?_⟩,f,z,by omega,?_,finalEq⟩
  · intro a l hit
    exact le_of_not_gt fun r => f.empty _ l r hit
  exact join_block (r:=e i+S.span) (t:=e n+S.span)
    (by rwa [add_sub_cancel_left]) (by omega) both
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingComb
variable {w : Line} {A C : Marker} {B M L j l r : ℤ}
  {e : ℕ → ℤ} {R S : Row} {i n a b : ℕ} {X Y : ℤ × Line}
private def StepDiff (X Y : ℤ × Line) (l r : ℤ) : Prop :=
  ∃ j, 0 ≤ j ∧ j < X.1 ∧ j < Y.1 ∧ X.2 j = l ∧ Y.2 j = r ∧
    ∀ u, 0 ≤ u → u < j → X.2 u = Y.2 u
lemma StepDiff.opposite (x : StepDiff X Y 2 3) (y : StepDiff X Y 3 2) : False := by
  obtain ⟨j,nn,_,_,a,b,p⟩ := x
  obtain ⟨k,mm,_,_,c,d,q⟩ := y
  rcases lt_trichotomy j k with u|u|u
  · have := q j nn u
    omega
  · subst k
    omega
  have := p k mm u
  omega
lemma literal_diff {a b c d : ℤ} (nn : 0 ≤ j) (lo : a+j < b) (hi : c+j < d)
    (low : w (a+j) = l) (high : w (c+j) = r) (pre : Block w w a c j) :
    StepDiff (literalStep w a b) (literalStep w c d) l r := by
  unfold literalStep StepDiff
  dsimp only
  refine ⟨j,nn,by omega,by omega,?_,?_,?_⟩
  · rwa [if_pos (by omega)]
  · rwa [if_pos (by omega)]
  intro u hu eu
  rw [if_pos (by omega),if_pos (by omega),pre _ hu eu]
private def InitialList (w : Line) (A C : Marker) (S : Row) (a b : ℕ) : Prop :=
  HasStep (selfList w A C (countOf w A C S b))
    (countOf w A C S b-1) (countOf w A C S b-countOf w A C S a)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma split_end (lt : weight e i < weight e n) (per : InitialList w A C S (weight e i) (weight e n))
    (nn : 0 ≤ j) (stop : e i+j < e (i+1)) (common : Block w w (e i) (e n) j)
    (lo : w (e i+j) = l) (hi : w (e n+j) = r) (ne : l ≠ r) :
    ∃ x, Direct w A C x (e (i+1)) ∧ x ≤ e i+j ∧
      StepDiff (literalStep w x (e (i+1)))
        (selfList w A C (countOf w A C S (weight e n)) (countOf w A C S (weight e i)-1)) l r := by
  obtain ⟨x,y,t,u,d,q,eq,cp,step⟩ := h.back_edge lt per
  have before : x ≤ e i+j := by
    by_contra! bad
    have := cp j nn (by omega)
    exact ne (lo.symm.trans (this.trans hi))
  have past : e n+j < t := by
    by_contra! bad
    have len := (h.layout.firstA (h.step i).start (h.late i)).room h.layout.best.toEndPair.flip
    have := u.start
    have := q.next.later
    have back := q.next.hit.copy common.tail.flip (by omega) bad
    have := u.last _ (by omega) back
    omega
  refine ⟨x,d,before,?_⟩
  rw [step]
  refine literal_diff (j:=e i+j-x) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · rwa [show x+(e i+j-x) = e i+j by omega]
  · rwa [show y+(e i+j-x) = e n+j by omega]
  intro k kl kr
  have := (h.layout.firstA (h.step i).start (h.late i)).later
  have := u.start
  have lit := common (x-e i+k) (by omega) (by omega)
  rwa [show e i+(x-e i+k) = x+k by omega,show e n+(x-e i+k) = y+k by omega] at lit
lemma terminal_initial (lt : weight e i < weight e n) (fork : ForkAt w C
    (e n) (e (n+1)) (e i) (e (i+1)) j) (late : e (i+1)-C.len ≤ e i+j) :
    InitialList w A C S (weight e i) (weight e n) := by
  obtain ⟨x,t⟩ := h.last_on i
  have cp := (h.read_edge t fork.common.flip fork.bound fork.before (h.last_before t late) lt).1
  have := (h.count_lt _ _).mpr lt
  intro k l
  exact (cp k (by omega)).symm.trans (self_shift this.le k)
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingComb CurlingRotation
variable {w : Line} {A C : Marker} {B M L j p s f : ℤ} {e : ℕ → ℤ}
  {R S : Row} {i n q u v a z m y : ℕ}
private def TwoSelf (w : Line) (A C : Marker) (S : Row) (m : ℕ) : Prop :=
  ∃ X Y, ∀ i, i < countOf w A C S m-1 →
    selfList w A C (countOf w A C S m) i = X ∨ selfList w A C (countOf w A C S m) i = Y

private structure RiseAt (w : Line) (A C : Marker) (S : Row) (z m : ℕ) : Prop where
  pos : 0 < countOf w A C S z
  lt : countOf w A C S z < countOf w A C S m
  per : InitialList w A C S z m
  sign : ∃ x b, Direct w A C x b ∧
    StepDiff (literalStep w x b)
      (selfList w A C (countOf w A C S m) (countOf w A C S z-1)) 2 3
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma rise_at (lt : weight e i < weight e n)
    (g : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (late : e (i+1)-C.len ≤ e i+j) :
    RiseAt w A C S (weight e i) (weight e n) := by
  have per := h.terminal_initial lt g late
  obtain ⟨x,d,_,l⟩ := h.split_end lt per g.nn g.before g.common.flip g.low g.high (by decide)
  exact ⟨h.count_pos i,(h.count_lt _ _).mpr lt,per,x,_,d,l⟩
lemma rise_partial (d : F3Trace.Window w C e n j p s f B q 1) :
    RiseAt w A C S (weight e (n-q)) (weight e n) := by
  have := d.back
  have := d.next
  have := (d.clip.resolve_left (by omega)).2
  exact h.rise_at (h.higher d) d.fork (by omega)
lemma rise_pay (d : FirstPay w C e B z z m) : RiseAt w A C S z m := by
  obtain ⟨_,_,_,_,_,v,rfl,rfl,_⟩ := d.pay
  exact h.rise_partial v
lemma rise_different (r : RiseAt w A C S z (weight e v)) (lt : weight e n < weight e v)
    (fork : ForkAt w C (e n) (e (n+1)) (e v) (e (v+1)) j)
    (per : InitialList w A C S (weight e n) (weight e v)) :
    selfList w A C (countOf w A C S (weight e v)) (countOf w A C S (weight e n)-1) ≠
      selfList w A C (countOf w A C S (weight e v)) (countOf w A C S z-1) := by
  intro same
  obtain ⟨x,b,d,up⟩ := r.sign
  obtain ⟨t,l,_,down⟩ := h.split_end lt per fork.nn fork.bound fork.common fork.high
    fork.low (by decide)
  rw [same,direct_literal h.layout.best.toBestPair l d] at down
  exact up.opposite down

theorem full_rise (r : RiseAt w A C S z m) (d : SplitAt w C e m a n u v j)
    (lt : weight e n < m) :
    countOf w A C S z < countOf w A C S a ∨
    (countOf w A C S z = countOf w A C S a ∧ countOf w A C S z+2 ≤ countOf w A C S m ∧
      TwoSelf w A C S m) := by
  rw [← d.base] at r lt ⊢
  have sm := (h.count_lt _ _).mpr lt
  have inc := r.lt
  have nz := r.pos
  have pos := h.count_pos n
  have eq := d.base
  obtain ⟨short,ag⟩ := h.key_agree d
  rw [← eq] at short ag
  by_cases more : countOf w A C S z < countOf w A C S a
  · exact Or.inl more
  let top := countOf w A C S (weight e v)
  let stride := top-countOf w A C S (weight e n)
  let k := top-countOf w A C S a-2
  let c := selfList w A C top
  have cp : Agree c stride k := fun i l => (ag i l).trans (self_shift sm.le i)
  have reject : HasStep c (top-1) stride → c (top-1-stride) ≠ c (top-1-(top-countOf w A C S z)) := by
    intro per
    rw [show top-1-stride = countOf w A C S (weight e n)-1 by unfold stride top; omega,
      show top-1-(top-countOf w A C S z) = countOf w A C S z-1 by unfold top; omega]
    exact h.rise_different r lt d.fork per
  by_contra bad
  apply complete_exclusion (d:=top-countOf w A C S z) (N:=top-1)
    r.per (by unfold top; omega) (by unfold top; omega)
    (p:=stride) (by unfold stride top; omega) (by unfold stride top; omega)
    cp (by unfold stride k top; omega) (by unfold k top; omega) reject
  intro edge X Y
  by_contra! no
  apply bad
  unfold k top at edge
  exact Or.inr ⟨by omega,by omega,X,Y,fun i h' => or_iff_not_imp_left.mpr (no i h')⟩

theorem payment_rise (r : RiseAt w A C S z m) (sample : ∃ i, weight e i = z)
    (d : F3Trace.Window w C e n j p s f B q 0)
    (atM : weight e (n-q) = m) (lt : weight e n < m) :
    z < weight e (n-3*q) ∨ (z = weight e (n-3*q) ∧
      countOf w A C S z+2 ≤ countOf w A C S m ∧ TwoSelf w A C S m) := by
  obtain ⟨i,rfl⟩ := sample
  have t : SplitAt w C e m (weight e (n-3*q)) n (n-3*q) (n-q) s :=
    ⟨d.fork,rfl,atM,h.completeLess d,
      d.completeFrom h.layout.actual h.good rfl (by have := d.fits; omega)⟩
  have res := h.full_rise r t lt
  rwa [h.count_lt,h.count_eq] at res
end Stream
end Isolated

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {B M L j k : ℤ} {e : ℕ → ℤ}
  {R S : Row} {i n a b z m y v : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma split_price (p : ForkAt w C (e a) (e (a+1)) (e i) (e (i+1)) j)
    (q : ForkAt w C (e b) (e (b+1)) (e i) (e (i+1)) k) (l : j < k) :
    price w C e B (weight e b) < price w C e B (weight e a) := by
  apply h.forkPrice (j:=j)
  exact ⟨p.left,q.left,p.nn,p.bound,by have := q.bound; omega,
    fun t lt hi => (p.common _ lt hi).trans (q.common _ lt (hi.trans l)).symm,
    p.high,(q.common _ p.nn l).trans p.low⟩
lemma in_last (d : FirstPay w C e B z z v)
    (p : ForkAt w C (e a) (e (a+1)) (e i) (e (i+1)) j)
    (tag : weight e i = z) (le : price w C e B (weight e a) ≤ price w C e B v) :
    e (i+1) < e i + j + C.len := by
  obtain ⟨n,_,_,s,_,win,cmp,rfl,_⟩ := d.pay
  have base := cmp.trans tag.symm
  have f := h.moveFork win.fork (x:=n) (y:=i) rfl base
  have order := le_of_not_gt fun lt => le.not_gt (h.split_price p f lt)
  have := ((h.literal _ _).mpr base).1
  have := win.next
  have := win.back
  have := (win.clip.resolve_left (by omega)).2
  omega
lemma price_above (g : Preferred w C e z) (d : FirstPay w C e B z z v)
    (ne : weight e a ≠ z) (le : price w C e B (weight e a) ≤ price w C e B v) :
    z < weight e a ∧ RiseAt w A C S z (weight e a) := by
  obtain ⟨i,j,tag,f⟩ := h.againstPreferred g ne
  have last := h.in_last d f tag le
  have lt := h.clippedHigher f last
  rw [← tag]
  exact ⟨lt,h.rise_at lt f (by omega)⟩

theorem cheaper_high (g : Preferred w C e z) (d : FirstPay w C e B z z v)
    (low : weight e a < z) :
    price w C e B v < price w C e B (weight e a) := by
  by_contra! bad
  exact low.not_ge (h.price_above g d low.ne bad).1.le

theorem make_final (g : BaseRow w C e B M z m) (d : FirstPay w C e B z z m)
    (top : ∀ i, z < weight e i → weight e i = m) : FinalPair w C e B M z m := by
  refine ⟨g,top,?_⟩
  intro a b j f mx
  have lt := h.forkPrice f
  rw [mx] at lt
  have tag : weight e b = z := by
    by_contra ne
    have := top _ (h.price_above g.toPreferred d ne lt.le).1
    rw [this] at lt
    exact lt_irrefl _ lt
  exact ⟨tag,h.in_last d f tag (by rw [mx])⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n p t v y z : ℕ}

private structure FirstRise (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop where
  row : BaseRow w C e B M z m
  pay : FirstPay w C e B z z v
  pick : Selection w C e B 1 z z v
  lt : z < v
  le : v ≤ m

private def FirstRiseSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop :=
  (BaseRowSpec w C e B M z m) ∧
  (FirstPaySpec w C e B z z v) ∧
  (SelectionSpec w C e B 1 z z v) ∧
  (z < v) ∧
  (v ≤ m)

lemma FirstRise.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) :
    FirstRise w C e B M z v m ↔ FirstRiseSpec w C e B M z v m := by
  unfold FirstRiseSpec
  simp only [← BaseRow.iff_spec, ← FirstPay.iff_spec, ← Selection.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩,
    fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma wordOrder (o : Often (weight e) x n) (i p : ℕ) (pos : 0 < p) (fit : i + 3 * p ≤ n)
    (eq : ∀ r, 0 < r → r < 2 * p → x (i + r) = x (i + p + r)) : x i < x (i + p) := by
  obtain ⟨a,_,g⟩ := o 0
  have lt := h.ordered (a + i) p pos (by
    intro r l hi
    rw [Nat.add_assoc a i r,Nat.add_assoc a i p,Nat.add_assoc a (i + p) r,
      g _ (by omega),g _ (by omega)]
    exact eq _ l hi)
  rwa [Nat.add_assoc a i p,g i (by omega),g _ (by omega)] at lt
lemma wordDouble (g : Chosen w C e B x i n) (len : 2 ≤ n)
    (high : x (n - 1) ≤ x (n - 2)) : x n ≠ x (n - 1) := by
  intro eq
  have lt := h.ordered (i + (n - 2)) 1 (by decide) (by
    intro r lo hi
    rw [show r = 1 by omega,show i + (n - 2) + 1 = i + (n - 1) by omega,
      show i + (n - 1) + 1 = i + n by omega,g.text _ (by omega),g.text _ le_rfl,eq])
  rw [show i + (n - 2) + 1 = i + (n - 1) by omega,g.text _ (by omega),
    g.text _ (by omega)] at lt
  omega
lemma highBase (row : Preferred w C e z) (l : Present (weight e) a) (gt : z < a) :
    CurlingWords.Pair (weight e) a z := by
  obtain ⟨b,d,rfl|other⟩ := h.firstFollower row l
  · exact d.seen
  exact False.elim (gt.not_ge (h.first_le other).1)
lemma localBase (row : Preferred w C e z) (g : Chosen w C e B x i n)
    (loc : LocalOnly w C e B (i + n)) (diff : x (n - 2) ≠ x (n - 1))
    (gt : z < x (n - 1)) : x n = z := by
  by_contra ne
  have pay := h.fromOne row g ne (fun _ _ _ _ _ _ d => h.onlyClip g loc diff d)
  exact gt.not_ge (h.first_le pay).1
lemma localUp (row : Preferred w C e z) (g : Chosen w C e B x i n)
    (loc : LocalOnly w C e B (i + n)) (len : 2 ≤ n) (gt : z < x (n - 2))
    (last : x (n - 1) = z) :
    FirstPay w C e B z z (x n) ∧ Selection w C e B 1 z z (x n) := by
  have ne : x n ≠ z := by rw [← last]; exact h.wordDouble g len (by omega)
  have only (j p s f : ℤ) (q r : ℕ)
      (d : F3Trace.Window w C e (i + n) j p s f B q r) : q = 1 ∧ r = 1 :=
    h.onlyClip g loc (by omega) d
  have pay := h.fromOne row g ne only
  rw [last] at pay
  refine ⟨pay,h.bySlot row g ne ?_⟩
  intro j p s f q r d
  obtain ⟨rfl,rfl⟩ := only j p s f q r d
  exact g.oneSlot (by omega) last

theorem firstRise (row : BaseRow w C e B M z m) (lt : z < m) :
    ∃ v, FirstRise w C e B M z v m := by
  obtain ⟨x,i,_,l,r,g⟩ := h.pickPair (h.highBase row.toPreferred row.maximum lt)
  obtain ⟨pay,sel⟩ := h.localUp row.toPreferred g g.twoLocal le_rfl
    (show z < x 0 by omega) r
  exact ⟨x 2,row,pay,sel,(h.first_le pay).2.1,le_of_eq_of_le (g.text _ le_rfl).symm (row.top _)⟩
lemma nextUp (d : FirstRise w C e B M z v m) (g : Chosen w C e B x i n)
    (loc : LocalOnly w C e B (i + n)) (len : 2 ≤ n) (gt : z < x (n - 2))
    (last : x (n - 1) = z) : x n = v :=
  h.selected (h.localUp d.row.toPreferred g loc len gt last).2 d.pick

theorem highTriple (d : FirstRise w C e B M z v m) (l : Present (weight e) a)
    (gt : z < a) : Triple (weight e) a z v := by
  obtain ⟨x,i,o,left,right,g⟩ := h.pickPair (h.highBase d.row.toPreferred l gt)
  have end_ := h.nextUp d g g.twoLocal le_rfl (show z < x 0 by omega) right
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rwa [left,right,end_] at tr
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i j m n r t u v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma abovePair (row : Preferred w C e z)
    (p : CurlingWords.Pair (weight e) a b) (diff : a ≠ b) (high : z < b) :
    Triple (weight e) a b z := by
  obtain ⟨x,i,o,l,r,g⟩ := h.pickPair p
  have end_ := h.localBase row g g.twoLocal (show x 0 ≠ x 1 by omega)
    (show z < x 1 by omega)
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rwa [l,r,end_] at tr
lemma aboveFour (d : FirstRise w C e B M z v m) (p : CurlingWords.Pair (weight e) a b)
    (diff : a ≠ b) (high : z < b) (lead : a ≠ z) : Four (weight e) a b z v := by
  obtain ⟨x,i,o,l,r,u,g⟩ := h.pickTriple (h.abovePair d.row.toPreferred p diff high)
  have loc := h.threeLocal g (by omega)
  have last := h.nextUp d g loc (by decide) (show z < x 1 by omega) u
  intro N
  obtain ⟨j,k,eq⟩ := o N
  exact ⟨j,k,(eq 0 (by decide)).trans l,(eq 1 (by decide)).trans r,
    (eq 2 (by decide)).trans u,(eq 3 (by decide)).trans last⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b c i j k m n r t u v y z : ℕ}
lemma leastIndex (p : ℕ → Prop) (d : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, j < i → ¬ p j := by
  classical
  exact ⟨Nat.find d,Nat.find_spec d,fun _ h => Nat.find_min d h⟩
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n q r t u v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma fourLocal (g : Chosen w C e B x i 4) (ne : x 0 ≠ x 2) :
    LocalOnly w C e B (i + 4) := by
  intro _ _ _ _ q _ d
  have := d.pos
  have := d.small
  have := g.fit _ _ _ _ _ _ d
  by_contra bad
  have two : q = 2 := by omega
  subst q
  exact ne ((h.chosenTest g d (by decide)).copies 0 (by omega) (by decide))
lemma fiveLong (g : Chosen w C e B x i 5) (ne : x 0 ≠ x 2) (diff : x 1 ≠ x 4)
    (d : F3Trace.Window w C e (i + 5) j p s f B q r) (long : 2 ≤ q) : q = 2 ∧ r = 1 := by
  have test := h.chosenTest g d long
  have := test.fits
  have := test.tag
  rcases show q = 2 ∨ q = 3 by omega with rfl|rfl
  · refine ⟨rfl,?_⟩
    by_contra bad
    exact ne (test.copies 0 (by omega) (by decide))
  exact False.elim (diff (test.copies 1 (by omega) (by decide)))
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f j' : ℤ}
variable {e : ℕ → ℤ} {a b c i k m n q r t u v y z : ℕ}
private def LateSplit (w : Line) (C : Marker) (e : ℕ → ℤ) (a b : ℕ) :=
  ∃ i n j, weight e i = a ∧ weight e n = b ∧
    ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j ∧ e (i + 1) < e i + j + C.len
lemma LateSplit.ofWindow (d : F3Trace.Window w C e n j p s f B q 1) :
    LateSplit w C e (weight e (n - q)) (weight e n) := by
  have := d.back
  have := d.next
  have := (d.clip.resolve_left (by omega)).2
  exact ⟨_,_,s,rfl,rfl,d.fork,by omega⟩
lemma Selection.late (d : Selection w C e B 1 a b y) : LateSplit w C e a y := by
  obtain ⟨i,g,rfl⟩ := d
  obtain ⟨_,_,_,_,_,win,rfl,_⟩ := g.hit
  exact LateSplit.ofWindow win
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma lateAt (l : LateSplit w C e (weight e i) (weight e n))
    (g : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j) :
    e (i + 1) < e i + j + C.len := by
  obtain ⟨b,a,_,hb,ha,d,lt⟩ := l
  have eq := F3Trace.forkUnique (h.moveFork d ha hb) g
  have := ((h.literal _ _).mpr hb).1
  omega
lemma lateFloor (l : LateSplit w C e (weight e i) (weight e n))
    (g : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)
    (d : F3Trace.Window w C e n j p s f B q r) : weight e i ≤ weight e (n - q) := by
  have late := h.lateAt l g
  by_contra! low
  have past := d.pay.shift
  have cp : Block w w (e (n - q)) (e i) j := by
    intro t lo hi
    exact (d.fork.common _ lo (hi.trans_le past)).symm.trans (g.common _ lo hi)
  obtain ⟨_,after,room,_⟩ := h.layout.split (h.step (n - q)) (h.step i)
    (h.late _) (h.late _) (h.less low) cp
  omega
lemma noEarlyPay (pay : FirstPay w C e B z t y) (low : t < z)
    (l : LateSplit w C e z y) : False := by
  obtain ⟨n,j,_,_,_,d,rfl,rfl,i,rfl,g⟩ := pay.pay
  exact low.not_ge (h.lateFloor l g d)
lemma fullApart (l : LateSplit w C e (weight e (n - q)) (weight e n))
    (d : F3Trace.Window w C e n j p s f B q 0) : False := by
  have := h.lateAt l d.fork
  have := d.back
  have := d.next
  rcases d.clip with ⟨_,lo⟩|⟨bad,_⟩
  · omega
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i k m n t u v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

/- Restricting the labels above the first rise -/

lemma dearJump (d : FirstRise w C e B M z v m) (pay : FirstPay w C e B z t y)
    (l : t < z) : price w C e B v < price w C e B y := by
  by_contra! le
  obtain ⟨n,j,_,_,_,win,cmp,rfl,i,base,fork⟩ := pay.pay
  have last := h.in_last d.pay fork base le
  have late : LateSplit w C e (weight e i) (weight e n) := ⟨i,n,j,rfl,rfl,fork,last⟩
  have := h.lateFloor late fork win
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i m n q r t v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma sixOptions (g : Chosen w C e B x i 6) (lt : z < v)
    (one : x 1 = z) (four : x 4 = v) (five : x 5 = z)
    (d : F3Trace.Window w C e (i + 6) j p s f B q r) :
    Slot e (i + 6) q r 1 z z ∨ Slot e (i + 6) q r 0 v (x 0) := by
  have := d.pos
  by_cases first : q = 1
  · subst q
    rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have bad : x 4 = x 5 := (h.localFull g d).2.1
      omega
    exact Or.inl (g.oneSlot (by decide) five)
  have test := h.chosenPaid g d (by omega)
  have := test.fits
  have := test.tag
  rcases show q = 2 ∨ q = 3 by omega with rfl|rfl
  · rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · right
      refine ⟨rfl,?_,?_⟩
      · rw [show i + 6 - 2 = i + 4 by omega,g.text _ (by decide),four]
      change weight e (i + 6 - 3 * 2) = x 0
      rw [show i + 6 - 3 * 2 = i + 0 by omega,g.text _ (by decide)]
    have bad : x 5 < x 1 := test.partialSource rfl (by decide)
    omega
  have bad : x 1 = x 4 := test.copies 1 (by omega) (by decide)
  omega

theorem sixRise (d : FirstRise w C e B M z v m)
    (p : Triple (weight e) a z v) (lo : a < v) :
    ∃ x, Often (weight e) x 7 ∧ x 0 = a ∧ x 1 = z ∧ x 2 = v ∧ x 3 = z ∧
      x 4 = v ∧ x 5 = z ∧ Selection w C e B 0 v a (x 6) := by
  obtain ⟨x,o,c,least⟩ := (threeOften p).walk h.finite (price w C e B) (k := 7) (by decide)
  have h0 : x 0 = a := c 0 (by decide)
  have h1 : x 1 = z := c 1 (by decide)
  have h2 : x 2 = v := c 2 (by decide)
  have := d.lt
  obtain ⟨_,_,g3⟩ := h.chooseWord (o.shortenWord (k := 4) (by decide)) (least 3 le_rfl (by decide)) 0
  have h3 := h.localBase d.row.toPreferred g3 (h.threeLocal g3 (by omega))
    (show x 1 ≠ x 2 by omega) (show z < x 2 by omega)
  obtain ⟨_,_,g4⟩ := h.chooseWord (o.shortenWord (k := 5) (by decide)) (least 4 (by decide) (by decide)) 0
  have h4 := h.nextUp d g4 (h.fourLocal g4 (by omega)) (by decide) (show z < x 2 by omega) h3
  obtain ⟨u,_,g5⟩ := h.chooseWord (o.shortenWord (k := 6) (by decide)) (least 5 (by decide) (by decide)) 0
  have loc : LocalOnly w C e B (u + 5) := by
    intro _ _ _ _ q r win
    have := win.pos
    by_contra ne
    obtain ⟨rfl,rfl⟩ := h.fiveLong g5 (by omega) (by omega) win (by omega)
    have bad : x 4 < x 0 := (h.chosenPaid g5 win (by decide)).partialSource rfl (by decide)
    omega
  have h5 := h.localBase d.row.toPreferred g5 loc
    (show x 3 ≠ x 4 by omega) (show z < x 4 by omega)
  obtain ⟨_,_,g⟩ := h.chooseWord o (least 6 (by decide) (by decide)) 0
  have ne : x 6 ≠ z := by
    rw [← h5]
    exact h.wordDouble g (by decide) (show x 5 ≤ x 4 by omega)
  have diff : x 6 ≠ v := fun eq => h.stopSix o (by omega) (by omega) (by omega) (by omega)
  have hit := h.byOther d.row.toPreferred g ne d.pick (fun _ _ _ _ _ _ w' =>
    h.sixOptions g d.lt h1 h4 h5 w')
  have sel := hit.resolve_left diff
  rw [h0] at sel
  exact ⟨x,o,h0,h1,h2,h3,h4,h5,sel⟩

theorem beforeLast (d : FirstRise w C e B M z m m)
    (p : Triple (weight e) a z m) (lt : a < z) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,i,sel,_⟩ := h.sixRise d p (lt.trans d.lt)
  obtain ⟨_,_,_,_,q,win,cmp,src⟩ := sel.hit
  change weight e (i - 3 * q) = a at src
  have small : weight e i < m := by
    refine lt_of_le_of_ne (d.row.top _) ?_
    intro eq
    exact (h.forkPrice win.fork).ne (congrArg (price w C e B) (cmp.trans eq.symm))
  rcases h.payment_rise (h.rise_pay d.pay) d.row.sample win cmp small with gt|⟨eq,_⟩
  · omega
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i m n q r t v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma middleChoice (d : FirstRise w C e B M z m m) (l : Present (weight e) a)
    (lo : z < a) (hi : a < m) :
    ∃ y, Triple (weight e) m z y ∧ Selection w C e B 0 m a y := by
  obtain ⟨x,word,_,_,_,_,four,five,sel⟩ := h.sixRise d (h.highTriple d l lo) hi
  have tr := word.triple (i := 4) (by decide)
  change Triple _ (x 4) (x 5) (x 6) at tr
  rw [four,five] at tr
  exact ⟨_,tr,sel⟩

theorem middlePay (d : FirstRise w C e B M z m m) (l : Present (weight e) a)
    (lo : z < a) (hi : a < m) :
    ∃ n j p s f q, F3Trace.Window w C e n j p s f B q 0 ∧
      weight e (n - q) = m ∧ weight e (n - 3 * q) = a := by
  obtain ⟨_,_,n,g,_⟩ := h.middleChoice d l lo hi
  obtain ⟨j,p,s,f,q,win,cmp,src⟩ := g.hit
  exact ⟨n,j,p,s,f,q,win,cmp,src⟩
end Stream
end Isolated

namespace CurlingSlopes

private structure Slopes (x : ℕ → ℕ) (m n : ℕ) : Prop where
  size : ∀ i, i < n → x i < m
  diff : ∀ i, i + 1 < n → x i ≠ x (i + 1)
  same : ∀ i j, i + 1 < n → j + 1 < n → x i < x (i + 1) → x j < x (j + 1) →
    x i = x j ∧ x (i + 1) = x (j + 1)
  back : ∀ i, i + 2 < n → x (i + 1) < x (i + 2) → x i = x (i + 2)
variable {x : ℕ → ℕ} {a b i j m n : ℕ}
namespace Slopes
variable (d : Slopes x m n)
include d
lemma descent (le : a ≤ b) (fit : b < n)
    (no : ∀ i, a ≤ i → i < b → ¬ x i < x (i + 1)) :
    x b + (b - a) ≤ x a := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    omega
  | succ b ih =>
    by_cases eq : a = b + 1
    · subst a
      omega
    have := ih (by omega) (by omega) (fun i l hi => no i l (by omega))
    have := no b (by omega) (by omega)
    have := d.diff b fit
    omega
lemma next (room : a + m < n) :
    ∃ i, a ≤ i ∧ i < a + m ∧ x i < x (i + 1) ∧
      ∀ j, a ≤ j → j < i → ¬ x j < x (j + 1) := by
  classical
  have ex : ∃ i, a ≤ i ∧ i < a + m ∧ x i < x (i + 1) := by
    by_contra bad
    have := d.descent (a := a) (by omega) room (fun i l r p => bad ⟨i,l,r,p⟩)
    have := d.size a (by omega)
    omega
  obtain ⟨a0,fit,up⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex,a0,fit,up,fun j l r p => Nat.find_min ex r ⟨l,by omega,p⟩⟩
lemma apart (ord : i < j) (fit : j + 1 < n)
    (left : x i < x (i + 1)) (right : x j < x (j + 1))
    (no : ∀ a, i + 1 ≤ a → a < j → ¬ x a < x (a + 1)) :
    j = i + 2 ∧ x i = x j ∧ x (i + 1) = x (j + 1) := by
  obtain ⟨u,v⟩ := d.same i j (by omega) fit left right
  refine ⟨?_,u,v⟩
  have hi : i + 1 < j := by
    by_contra! late
    rw [show j = i + 1 by omega] at u
    omega
  have eq := d.back (j - 1) (by omega) (by
    rw [show j - 1 + 1 = j by omega,show j - 1 + 2 = j + 1 by omega]
    exact right)
  rw [show j - 1 + 2 = j + 1 by omega] at eq
  have := d.descent (a := i + 1) (b := j - 1) (by omega) (by omega)
    (fun a l r => no a l (by omega))
  omega

theorem cube (room : 3 * m + 3 ≤ n) :
    ∃ i, i + 6 ≤ n ∧ ∀ r, r < 4 → x (i + r) = x (i + r + 2) := by
  obtain ⟨i,_,fi,a,_⟩ := d.next (a := 0) (by omega)
  obtain ⟨j,lj,fj,b,ab⟩ := d.next (a := i + 1) (by omega)
  obtain ⟨k,lk,fk,c,bc⟩ := d.next (a := j + 1) (by omega)
  obtain ⟨u,v,w⟩ := d.apart lj (by omega) a b ab
  obtain ⟨g,h,l⟩ := d.apart lk (by omega) b c bc
  subst k
  subst j
  refine ⟨i,by omega,?_⟩
  intro r hr
  rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega with rfl|rfl|rfl|rfl
  · exact v
  · exact w
  · exact h
  exact l
end Slopes
end CurlingSlopes

namespace Isolated
open CurlingWords CurlingSlopes
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b c i j k m n t u v y z : ℕ}
private def horizon (B M : ℤ) (m : ℕ) := (cutoff B M).toNat + 3 * m + 7
private def StartRise (D : ℕ → ℕ) (m a b : ℕ) :=
  ∃ i n, NewEnd D i n ∧ D i = m ∧ D (i + 1) = a ∧ D (i + 2) = b ∧
    ∀ r, r ≤ n → D (i + 1 + r) < m

private def StartRiseSpec (D : ℕ → ℕ) (m a b : ℕ) : Prop :=
  ∃ i n, NewEndSpec D i n ∧ D i = m ∧ D (i + 1) = a ∧ D (i + 2) = b ∧
    ∀ r, r ≤ n → D (i + 1 + r) < m

lemma StartRise.iff_spec (D : ℕ → ℕ) (m a b : ℕ) :
    StartRise D m a b ↔ StartRiseSpec D m a b := by
  unfold StartRise StartRiseSpec
  simp only [← NewEnd.iff_spec]

lemma startPair (row : BaseRow w C e B M z m) (word : Triple (weight e) m a b)
    (l : a < b) (r : b < m) : StartRise (weight e) m a b := by
  obtain ⟨i,_,i0,i1,i2⟩ := word 0
  refine ⟨i,1,⟨by decide,show weight e (i + 2) < weight e i by omega,?_,
    show weight e (i + 1) < weight e (i + 2) by omega,row.short _ (by decide)⟩,i0,i1,i2,?_⟩
  · intro j hj
    rw [show j = 0 by omega]
    exact ne_of_lt (show weight e (i + 1) < weight e (i + 2) by omega)
  intro j hj
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · exact lt_of_eq_of_lt i1 (by omega)
  exact lt_of_eq_of_lt i2 r
lemma startThree (row : BaseRow w C e B M z m) (word : Four (weight e) m a b c)
    (low : a < m) (ne : a ≠ c) (l : b < c) (r : c < m) : StartRise (weight e) m a b := by
  obtain ⟨i,_,i0,i1,i2,i3⟩ := word 0
  refine ⟨i,2,⟨by decide,show weight e (i + 3) < weight e i by omega,?_,
    show weight e (i + 2) < weight e (i + 3) by omega,row.short _ (by decide)⟩,i0,i1,i2,?_⟩
  · intro j hj
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · exact show weight e (i + 1) ≠ weight e (i + 3) by omega
    exact ne_of_lt (show weight e (i + 2) < weight e (i + 3) by omega)
  intro j hj
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl
  · exact lt_of_eq_of_lt i1 low
  · exact lt_of_eq_of_lt i2 (by omega)
  exact lt_of_eq_of_lt i3 r
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma startUnique (p : StartRise (weight e) m a b) (q : StartRise (weight e) m t y) :
    a = t ∧ b = y := by
  obtain ⟨i,n,d,top,left,right,lo⟩ := p
  obtain ⟨j,k,g,high,u,v,l⟩ := q
  have := d.pos
  have := g.pos
  have cp := h.sameNew d g (by rw [high]; exact lo) (by rw [top]; exact l)
  exact ⟨left.symm.trans ((cp 0 (by omega) (by omega)).trans u),
    right.symm.trans ((cp 1 (by omega) (by omega)).trans v)⟩
lemma farHead (row : BaseRow w C e B M z m) (word : Often (weight e) x (n + 1))
    (end_ : x n = m) (low : ∀ r, r < n → x r < m)
    (fit : k + 2 < n) (long : (cutoff B M).toNat < n - k + 1) :
    Four (weight e) m (x k) (x (k + 1)) (x (k + 2)) := by
  have rest := word.shift (i := k) (k := n - k + 1) (by omega)
  obtain ⟨i,_,cp⟩ := rest 0
  have seen : Seen (weight e) i (n - k + 1) := rest.change (fun j l => (cp j l).symm)
  have hit : weight e (i + (n - k)) = m := by
    rw [cp _ (by omega)]
    change x (k + (n - k)) = m
    rw [show k + (n - k) = n by omega,end_]
  have below (j : ℕ) (l : j < n - k) : weight e (i + j) < weight e (i + (n - k)) := by
    rw [hit,cp _ (by omega)]
    exact low _ (by omega)
  obtain ⟨a,hi,copy⟩ := h.afterLarge seen below (Or.inl long)
  have top := le_antisymm (row.top _) (hit.ge.trans hi)
  intro T
  obtain ⟨u,late,g⟩ := row.short a (by decide : 4 ≤ 4) T
  exact ⟨u,late,(g 0 (by decide)).trans top,
    (g 1 (by decide)).trans ((copy 0 (by omega)).trans (cp _ (by omega))),
    (g 2 (by decide)).trans ((copy 1 (by omega)).trans (cp _ (by omega))),
    (g 3 (by decide)).trans ((copy 2 (by omega)).trans (cp _ (by omega)))⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingSlopes
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i j k m n t u v y z : ℕ}
lemma fourStart {D : ℕ → ℕ} (p : Four D m a b z) : Triple D m a b := by
  intro N
  obtain ⟨i,l,one,two,three,_⟩ := p N
  exact ⟨i,l,one,two,three⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma slopeBound (row : BaseRow w C e B M z m)
    (word : Often (weight e) x (n + 1)) (end_ : x n = m)
    (low : ∀ r, r < n → x r < m) : n < horizon B M m := by
  unfold horizon
  by_contra! big
  let len := 3 * m + 3
  have fit : len + 2 < n := by dsimp [len]; omega
  have head (i : ℕ) (l : i < len) := h.farHead row word end_ low (k := i)
    (by omega) (by dsimp [len] at l; omega)
  have diff (i : ℕ) (l : i + 1 < len) : x i ≠ x (i + 1) := by
    intro eq
    obtain ⟨a,_,top,fst,snd,_⟩ := head i (by omega) 0
    have lt := h.ordered a 1 (by decide) (by
      intro r lr hr
      rw [show r = 1 by omega]
      exact fst.trans (eq.trans snd.symm))
    have := low i (by omega)
    omega
  have arc (i : ℕ) (l : i + 1 < len) (r : x i < x (i + 1)) :=
    startPair row (fourStart (head i (by omega))) r (low _ (by omega))
  have slopes : Slopes x m len := by
    refine ⟨fun i l => low i (by omega),diff,fun i j l r p q =>
      h.startUnique (arc i l p) (arc j r q),?_⟩
    intro i l r
    by_contra ne
    have first := startThree row (head i (by omega)) (low i (by omega))
      ne r (low _ (by omega))
    exact diff i (by omega) (h.startUnique first (arc (i + 1) l r)).1
  obtain ⟨i,room,eq⟩ := slopes.cube le_rfl
  have bad := h.wordOrder word i 2 (by decide) (by omega)
    (fun r _ hr => (eq r hr).trans (congrArg x (by omega)))
  exact bad.ne (eq 0 (by decide))

theorem untilMax (row : BaseRow w C e B M z m)
    (p : CurlingWords.Pair (weight e) a b) (l : a < m) (r : b < m) :
    ∃ i n, 2 ≤ n ∧ weight e i = a ∧ weight e (i + 1) = b ∧
      (∀ j, j < n → weight e (i + j) < m) ∧ weight e (i + n) = m ∧
      Seen (weight e) i (n + 1) := by
  let k := horizon B M m
  obtain ⟨N,steady⟩ := h.finite.settled (k + 1)
  obtain ⟨i,late,fst,snd⟩ := p N
  obtain ⟨j,hi,hit⟩ := row.maximum i
  have ex : ∃ n, weight e (i + n) = m := ⟨j - i,by rwa [show i + (j - i) = j by omega]⟩
  obtain ⟨n,last,first⟩ := leastIndex _ ex
  have low (t : ℕ) (lt : t < n) := lt_of_le_of_ne (row.top (i + t)) (first t lt)
  have len : 2 ≤ n := by
    by_contra bad
    rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
    · exact l.ne (fst.symm.trans last)
    exact r.ne (snd.symm.trans last)
  have short : n < k := by
    by_contra! long
    let u := i + (n - k)
    have stop : weight e (u + k) = m := by rwa [show u + k = i + n by dsimp [u]; omega]
    have before (t : ℕ) (lt : t < k) : weight e (u + t) < m := by
      rw [show u + t = i + (n - k + t) by dsimp [u]; omega]
      exact low _ (by omega)
    exact (lt_irrefl k) (h.slopeBound row (steady u (by dsimp [u]; omega)) stop before)
  exact ⟨i,n,len,fst,snd,low,last,(steady i late).shortenWord (by omega)⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i m n q t v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma wordAbove (row : BaseRow w C e B M z m) (word : Often (weight e) x (n + 1))
    (low : ∀ j, j < n → x j < x n) (hi : x n < m) :
    ∃ a, x n ≤ weight e a ∧ ∀ j, j ≤ n → weight e (a + 1 + j) = x j := by
  obtain ⟨u,hit⟩ := row.maxSeen
  obtain ⟨i,_,cp⟩ := word 0
  have seen : Seen (weight e) i (n + 1) := word.change (fun j l => (cp j l).symm)
  have small (j : ℕ) (l : j < n) : weight e (i + j) < weight e (i + n) := by
    rw [cp _ (by omega),cp _ (by omega)]
    exact low j l
  obtain ⟨a,large,g⟩ := h.afterLarge seen small (Or.inr ⟨u,by rw [cp n (by omega),hit]; exact hi⟩)
  exact ⟨a,(cp n (by omega)).ge.trans large,fun j l => (g j l).trans (cp j (by omega))⟩
lemma overDouble (row : BaseRow w C e B M z m) (word : Often (weight e) x (n + 1))
    (len : 2 ≤ n) (same : x 0 = x 1)
    (low : ∀ j, j < n → x j < x n) (hi : x n < m) : False := by
  obtain ⟨a,large,g⟩ := h.wordAbove row word low hi
  have bad := h.ordered a 1 (by decide) (by
    intro r l u
    rw [show r = 1 by omega]
    exact (g 0 (by omega)).trans (same.trans (g 1 (by omega)).symm))
  exact (low 0 (by omega)).not_ge (large.trans (bad.le.trans (g 0 (by omega)).le))
lemma crossesDouble (row : BaseRow w C e B M z m) (word : Often (weight e) x (n + 1))
    (fit : i + 2 ≤ n) (same : x i = x (i + 1)) (low : ∀ j, i ≤ j → j < n → x j < x n) :
    x n = m := by
  obtain ⟨a,_,cp⟩ := word 0
  have le := (cp n (by omega)).ge.trans (row.top _)
  refine le_antisymm le (le_of_not_gt fun hi => ?_)
  have rest := word.shift (i := i) (k := n - i + 1) (by omega)
  apply h.overDouble row rest (by omega) same
  · intro j l
    rw [show i + (n - i) = n by omega]
    exact low _ (by omega) (by omega)
  rwa [show i + (n - i) = n by omega]
lemma keyNeLast (d : FirstRise w C e B M z m m) (key : Key w C e B z b m) : False := by
  obtain ⟨i,g,hit⟩ := key
  obtain ⟨a,j,fork⟩ := g.existsFork
  obtain ⟨p,s,f,q,r,win⟩ := g.offer a j fork
  obtain ⟨rfl,cmp,_⟩ := g.only _ _ _ _ _ _ win
  exact h.fullApart (by rw [cmp,hit]; exact d.pick.late) win

theorem regularLast (d : FirstRise w C e B M z m m) (reg : Reg (weight e) z a) :
    ∃ b, Low (weight e) z b ∧ Four (weight e) a z z b ∧ Key w C e B z a b := by
  obtain ⟨b,word,key⟩ := h.regular d.row.toPreferred reg.1.2 reg.2
  obtain ⟨i,_,_,i1,i2,i3⟩ := word 0
  refine ⟨b,⟨by rw [← i3]; exact d.row.present _,?_⟩,word,key⟩
  obtain ⟨j,g,hit⟩ := key
  rcases lt_or_gt_of_ne (show b ≠ z by rw [← hit]; exact g.high) with lt|gt
  · exact lt
  exfalso
  have top := h.crossesDouble d.row (d.row.short i (by decide : 3 + 1 ≤ 4))
    (i := 1) (by decide) (i1.trans i2.symm) (by
      intro r l u
      rcases show r = 1 ∨ r = 2 by omega with rfl|rfl
      · exact lt_of_eq_of_lt i1 (lt_of_lt_of_eq gt i3.symm)
      exact lt_of_eq_of_lt i2 (lt_of_lt_of_eq gt i3.symm))
  exact h.keyNeLast d ⟨j,g,hit.trans (i3.symm.trans top)⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i j k m n t u v y z : ℕ}

private structure DoubleExit (D : ℕ → ℕ) (z m i n : ℕ) : Prop where
  len : 2 ≤ n
  small : ∀ j, j < n → D (i + j) ≤ z
  top : D (i + n) = m
  seen : Seen D i (n + 1)
  skip : Skipped D m i n
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem doubleExit (row : BaseRow w C e B M z m) (gt : z < m)
    (p : CurlingWords.Pair (weight e) z z) :
    ∃ i n, DoubleExit (weight e) z m i n := by
  obtain ⟨i,n,len,left,right,low,top,seen⟩ := h.untilMax row p gt gt
  refine ⟨i,n,len,?_,top,seen,low,top.ge,?_⟩
  · intro j l
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_contra! high
      have fit : 2 ≤ j := by
        by_contra bad
        rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
        · exact high.ne' left
        exact high.ne' right
      exact h.overDouble row (Often.shortenWord seen (k := j + 1) (by omega)) fit (left.trans right.symm)
        (fun r lr => (ih r lr (by omega)).trans_lt high) (low j l)
  intro a hi cp
  have bad := h.ordered a 1 (by decide) (by
    intro r lo hi
    rw [show r = 1 by omega]
    exact ((cp 0 (by omega)).trans left).trans ((cp 1 (by omega)).trans right).symm)
  have fst : weight e (a + 1) = z := (cp 0 (by omega)).trans left
  omega
lemma retainMiddle (row : BaseRow w C e B M z m)
    (d : DoubleExit (weight e) z m i n) (p : Four (weight e) t a z m)
    (lt : t < m) (lo : z < a) (hi : a < m) : Four (weight e) m t a z := by
  obtain ⟨j,_,j0,j1,j2,j3⟩ := p 0
  have seen := row.short j (by decide : 3 + 1 ≤ 4)
  have len := d.len
  have mid := d.small (n - 2) (by omega)
  obtain ⟨u,atM⟩ := row.maxSeen
  have skip := d.skip
  rw [← atM] at skip
  by_contra bad
  have other : Skipped (weight e) (weight e u) j 3 := by
    rw [atM]
    refine ⟨?_,j3.ge,?_⟩
    · intro r l
      rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl|rfl|rfl
      · exact lt_of_eq_of_lt j0 lt
      · exact lt_of_eq_of_lt j1 hi
      exact lt_of_eq_of_lt j2 (lo.trans hi)
    intro b big cp
    apply bad
    intro N
    obtain ⟨c,late,txt⟩ := row.short b (by decide : 4 ≤ 4) N
    exact ⟨c,late,(txt 0 (by decide)).trans (le_antisymm (row.top b) big),
      (txt 1 (by decide)).trans ((cp 0 (by decide)).trans j0),
      (txt 2 (by decide)).trans ((cp 1 (by decide)).trans j1),
      (txt 3 (by decide)).trans ((cp 2 (by decide)).trans j2)⟩
  rcases le_total 3 n with l|r
  · have eq := h.chain skip other d.seen seen l 1 (by decide)
    rw [show n - 3 + 1 = n - 2 by omega,j1] at eq
    omega
  have eq := h.chain other skip seen d.seen r (n - 2) (by omega)
  rw [show 3 - n + (n - 2) = 1 by omega,j1] at eq
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k m n t u y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma jumpLow (d : FirstRise w C e B M z m m) (irr : Irr (weight e) z t)
    (f : Follower (weight e) (price w C e B) t y) (p : FirstPay w C e B z t y)
    (lt : y < z) : JumpTo w C e B z t y := by
  have up := (h.first_le p).2.1
  have tr := threeOften (h.increasingPair d.row.toPreferred f.seen up)
  exact ⟨irr,f,p,up,⟨tr.present (i := 1) (by decide),lt⟩,tr.pair (i := 1) (by decide)⟩
lemma afterKey (d : FirstRise w C e B M z m m) (reg : Reg (weight e) z a)
    (word : Four (weight e) a z z b) (irr : Irr (weight e) z b) :
    ∃ u, JumpTo w C e B z b u := by
  obtain ⟨u,f,start⟩ := h.firstFollower d.row.toPreferred irr.1.1
  rcases start with rfl|p
  · exact False.elim (irr.2 f.seen)
  refine ⟨u,h.jumpLow d irr f p ?_⟩
  rcases lt_or_gt_of_ne (h.first_le p).2.2 with lt|gt
  · exact lt
  obtain ⟨j,_,j0,j1,j2,j3⟩ := word 0
  obtain ⟨x,o,c,cheap⟩ := Often.extend (d.row.short j (by decide : 4 ≤ 4))
    h.finite (price w C e B)
  have h0 : x 0 = a := (c 0 (by decide)).trans j0
  have h1 : x 1 = z := (c 1 (by decide)).trans j1
  have h2 : x 2 = z := (c 2 (by decide)).trans j2
  have h3 : x 3 = b := (c 3 (by decide)).trans j3
  have := reg.1.2
  have lo := irr.1.2
  obtain ⟨_,_,g'⟩ := h.chooseWord o cheap 0
  have loc := h.fourLocal g' (by omega)
  have h4 := h.repeatFollower f p g' o (by decide) h3
    (fun _ _ _ _ _ _ win => h.onlyClip g' loc (show x 2 ≠ x 3 by omega) win)
  have eq := h.crossesDouble d.row o (i := 1) (by decide) (h1.trans h2.symm) (by
    intro r l hi
    rcases show r = 1 ∨ r = 2 ∨ r = 3 by omega with rfl|rfl|rfl
    · omega
    · omega
    omega)
  have top : u = m := h4.symm.trans eq
  exact False.elim (h.noEarlyPay p lo (by rw [top]; exact d.pick.late))
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k m n q r t y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma afterDouble (v : Preferred w C e z) (g : Chosen w C e B x a n)
    (loc : LocalOnly w C e B (a + n)) (fit : 3 ≤ n)
    (one : x (n - 2) = z) (two : x (n - 1) = z) :
    Key w C e B z (x (n - 3)) (x n) := by
  have high : weight e (a + n) ≠ z := by
    intro bad
    have ban := h.noThree (z := z) (a + (n - 2)) ((g.text _ (by omega)).trans one)
      (by rw [show a + (n - 2) + 1 = a + (n - 1) by omega,g.text _ (by omega),two])
    exact ban (by rw [show a + (n - 2) + 2 = a + n by omega,bad])
  refine ⟨a + n,⟨high,v.sample,g.offers,?_,h.preferredFork v high⟩,g.text _ le_rfl⟩
  intro j p s f q r d
  have eq := loc _ _ _ _ _ _ d
  subst q
  rcases d.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · rw [show a + n - 1 = a + (n - 1) by omega,show a + n - 3 * 1 = a + (n - 3) by omega]
    exact ⟨rfl,(g.text _ (by omega)).trans two,g.text _ (by omega)⟩
  have := (h.localPart g d).2.2 (by omega)
  omega
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L t u j : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i k n a b : ℕ}
private def letters (w : Line) (f : ℕ → ℤ) (i : ℕ) : ℤ × Line :=
  literalStep w (f i) (f (i+1))

private structure ATape (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e f : ℕ → ℤ) : Prop extends Stream w A C R S B M L e where
  trace : Trace w A f
  first : f 0 = e 0+S.span
private def InsideC (w : Line) (C : Marker) (f : ℕ → ℤ) (i : ℕ) (t : ℤ) : Prop :=
  f i < t ∧ t < f (i+1) ∧ C.ends w t

theorem Stream.tape (h : Stream w A C R S B M L e) :
    ∃ f, ATape w A C R S B M L e f := by
  obtain ⟨f,l,r⟩ := from_first h.layout.best.toBestPair (h.visit 0).1.fromA
  exact ⟨f,h,r.toTrace,l⟩
lemma index_of {X : Marker} (h : Trace w X f) (hit : X.ends w t) (lt : f 0 ≤ t) :
    ∃ i, f i = t := by
  obtain ⟨k,r⟩ := h.beyond t
  obtain ⟨i,_,p⟩ := h.cover hit lt r
  exact ⟨i,p⟩
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma lateA (i : ℕ) : L ≤ f i := by
  have := (h.layout.firstA (h.step 0).start (h.late 0)).later
  exact le_trans (by have := h.first; have := h.late 0; omega : L ≤ f 0)
    (h.trace.strict.monotone (Nat.zero_le i))
lemma codingA : Coding w A f (letters w f) :=
  ⟨h.trace,h.layout.best.left,fun _ _ => literal_code⟩
lemma availableA : ∃ N, Offers w A f B N :=
  h.trace.offers h.layout.actual h.layout.best.left (h.layout.start.trans (h.lateA 0))
lemma cross_pos (x : InsideC w C f i t) : f (i+1) = t+S.span := by
  have n := h.layout.firstA x.2.2 ((h.lateA i).trans x.1.le)
  exact ((h.trace.step i).toNextEnd.middle x.1.le x.2.1).unique n.toNextEnd
lemma cross_left (x : InsideC w C f i t) : Direct w A C (f i) t := by
  have d : UntilEnd w A C (f i) t := by
    refine ⟨⟨x.1,x.2.2,?_⟩,(h.trace.step i).start⟩
    intro u l atU
    by_contra! bad
    have := h.cross_pos x
    have := h.cross_pos (show InsideC w C f i u from ⟨l,bad.trans x.2.1,atU⟩)
    omega
  refine ⟨⟨d,?_⟩,(h.layout.liveAC d (h.lateA i)).2⟩
  intro y lo hi hit
  exact (hi.trans x.2.1).not_ge ((h.trace.step i).first _ lo hit)
lemma cross_same (x : InsideC w C f i t) (y : InsideC w C f k u) :
    letters w f i = letters w f k := by
  obtain ⟨le,cp⟩ := literal_eq
    (direct_literal h.layout.best.toBestPair (h.cross_left x) (h.cross_left y))
  have := h.cross_pos x
  have := h.cross_pos y
  have tail := h.layout.firstText x.2.2 y.2.2
    ((h.lateA i).trans x.1.le) ((h.lateA k).trans y.1.le)
  exact literal_code.mpr ⟨by omega,join_block cp le (by rwa [show f (i+1)-t = S.span by omega])⟩
lemma cross_copy (x : InsideC w C f i t) (eq : letters w f i = letters w f k) :
    ∃ u, InsideC w C f k u ∧ u-f k = t-f i := by
  obtain ⟨len,p⟩ := literal_eq eq
  have := (h.cross_left x).toUntilEnd.room h.layout.best.toEndPair
  have := x.1
  have := x.2.1
  have atU := x.2.2.copy p.tail (by omega) (by omega)
  exact ⟨_,⟨by omega,by omega,atU⟩,by omega⟩
lemma cross_index (x : InsideC w C f i t) : ∃ k, e k = t := by
  have := h.first
  have := h.trace.strict.monotone (Nat.zero_le i)
  have := (h.layout.firstA (h.step 0).start (h.late 0)).later
  have := x.1
  exact index_of h.coding.toTrace x.2.2 (by omega)
lemma enter (hk : 0 < k) : ∃ i, InsideC w C f i (e k) := by
  have hi := h.inc.monotone (show 1 ≤ k by omega)
  have := h.first
  have lo := (h.visit 0).1.later
  obtain ⟨x,l,r,m,last⟩ := h.layout.lastA (h.step (k-1)) (h.late _)
  rw [show k-1+1 = k by omega] at r last
  have := h.inc.monotone (Nat.zero_le (k-1))
  obtain ⟨i,eq⟩ := index_of h.trace m (by omega)
  subst x
  refine ⟨i,r,?_,(h.step k).start⟩
  have := last _ (h.trace.step i).later (h.trace.step i).hit
  have := h.layout.best.apart _ _ (h.trace.step i).hit (h.step k).start
  have := h.layout.best.left.pos
  have := h.layout.best.right.pos
  omega
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L t u : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i k n a b g : ℕ}

private structure Passage (w : Line) (A C : Marker) (e f : ℕ → ℤ) (k a g : ℕ) : Prop where
  pos : 0 < g
  start : InsideC w C f a (e k)
  stop : InsideC w C f (a+g) (e (k+1))
  self : ∀ i, i < g-1 → letters w f (a+1+i) = selfList w A C g i
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma between (x : InsideC w C f a (e k)) (y : InsideC w C f b (e (k+1))) :
    a < b ∧ ∀ i, a < i → i ≤ b → LiveSpan w A C (f i) (e (k+1)) := by
  have v := h.visit k
  rw [← h.cross_pos x] at v
  have lt : a < b := by
    have := h.cross_pos x
    have := h.cross_pos y
    have := (h.step k).later
    exact Nat.lt_of_succ_lt_succ (h.trace.strict.lt_iff_lt.mp (by omega : f (a+1) < f (b+1)))
  exact ⟨lt,fun i lo hi => span_inside v (h.trace.strict.monotone lo)
    ((h.trace.strict.monotone hi).trans_lt y.1) (h.trace.step i).start⟩
lemma ends_left (x : InsideC w C f a (e k)) (y : InsideC w C f b (e (k+1)))
    (lo : a < i) (hi : i ≤ b) : depth w A (f i) (e (k+1)) = b+1-i := by
  have run := h.between x y
  suffices ∀ n : ℕ, b-i ≤ n → depth w A (f i) (e (k+1)) = b+1-i from this _ le_rfl
  intro n
  induction n generalizing i with
  | zero =>
    intro le
    rw [show i = b by omega,depth_one (h.cross_left y) h.layout.best.toEndPair.flip]
    omega
  | succ n ih =>
    intro le
    rcases hi.eq_or_lt with eq|lt
    · rw [eq,depth_one (h.cross_left y) h.layout.best.toEndPair.flip]
      omega
    have s : Slice w A C (f i) (f (i+1)) (e (k+1)) :=
      ⟨run.2 _ lo hi,(h.trace.step i).toNextEnd,(run.2 _ (by omega : a < i+1) lt).1.later⟩
    rw [depth_step s,ih (by omega) (by omega) (by omega)]
    omega
lemma passage (x : InsideC w C f a (e k)) :
    Passage w A C e f k a (countOf w A C S (weight e k)) := by
  obtain ⟨b,y⟩ := h.enter (k:=k+1) (by omega)
  obtain ⟨lt,q⟩ := h.between x y
  have eq : countOf w A C S (weight e k) = depth w A (f (a+1)) (e (k+1)) := by
    rw [h.count_val,h.cross_pos x]
  refine ⟨h.count_pos _,x,?_,?_⟩
  · rwa [eq,h.ends_left x y (by omega) lt,show a+(b+1-(a+1)) = b by omega]
  intro i hi
  rw [eq] at hi ⊢
  have r : Trace w A (fun i => f (a+1+i)) := ⟨fun j => h.trace.step (a+1+j)⟩
  exact (spell h.layout.best.toBestPair (q (a+1) (by omega) lt) r i hi).symm
lemma within (x : Passage w A C e f k a g) (l : a < i) (r : i < a+g) :
    e k < f i ∧ f (i+1) < e (k+1) := by
  have lo := h.trace.strict.monotone (show a+1 ≤ i by omega)
  have hi := h.trace.strict.monotone (show i+1 ≤ a+g by omega)
  exact ⟨x.start.2.1.trans_le lo,hi.trans_lt x.stop.1⟩
lemma middle (x : Passage w A C e f k a g) (l : a < i) (r : i < a+g) :
    letters w f i ≠ letters w f a := by
  intro eq
  obtain ⟨z,hit,_⟩ := h.cross_copy x.start eq.symm
  obtain ⟨lo,hi⟩ := h.within x l r
  exact (hit.2.1.trans hi).not_ge ((h.step k).first _ (lo.trans hit.1) hit.2.2)
lemma passage_late (N : ℕ) : ∃ J, ∀ k, J ≤ k → ∃ a, N ≤ a ∧ InsideC w C f a (e k) := by
  obtain ⟨j,hi⟩ := h.coding.toTrace.beyond (f N)
  refine ⟨j+1,?_⟩
  intro k l
  obtain ⟨a,hit⟩ := h.enter (k:=k) (by omega)
  have lt := h.trace.strict.lt_iff_lt.mp
    ((hi.trans (h.inc.monotone (by omega : j ≤ k))).trans_lt hit.2.1)
  exact ⟨a,by omega,hit⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L j s : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i k n a b g x y : ℕ}
private def digitLess (u v : ℤ × Line) := StepDiff u v 2 3
lemma digit_fork {p q r t : ℤ} (lo : ReturnTo w A p q) (hi : ReturnTo w A r t)
    (less : digitLess (literalStep w p q) (literalStep w r t)) :
    ∃ j, ForkAt w A r t p q j := by
  obtain ⟨j,nn,u,v,l,h,cp⟩ := less
  change j < q-p at u
  change j < t-r at v
  refine ⟨j,hi,lo,nn,by omega,by omega,?_,?_,?_⟩
  · intro z pz lz
    have e := (cp z pz lz).symm
    unfold literalStep at e
    dsimp only at e
    rwa [if_pos (by omega),if_pos (by omega)] at e
  · simpa only [literalStep,if_pos (And.intro nn v)] using h
  simpa only [literalStep,if_pos (And.intro nn u)] using l
lemma less_digits {p q r t : ℤ} (u : ForkAt w A p q r t j) :
    digitLess (literalStep w r t) (literalStep w p q) :=
  literal_diff u.nn u.before u.bound u.low u.high u.common.flip
lemma digit_ne {X Y : ℤ × Line} (h : digitLess X Y) : X ≠ Y := by
  obtain ⟨j,_,_,_,l,r,_⟩ := h
  intro eq
  subst Y
  omega
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma cannot_copy (x : InsideC w C f i s) (pre : Block w w (f i) (f k) j)
    (bound : f k+j < f (k+1)) (ne : letters w f i ≠ letters w f k) :
    f i+j < s := by
  by_contra! bad
  have := (h.cross_left x).toUntilEnd.room h.layout.best.toEndPair
  have := x.1
  have cp := x.2.2.copy pre.tail (by omega) bad
  exact ne (h.cross_same x (show InsideC w C f k _ from ⟨by omega,by omega,cp⟩))
lemma stop_before (x : Passage w A C e f k a g)
    (l : a < i) (r : i ≤ a+g)
    (pre : Block w w (f i) (f n) j) (bound : f n+j < f (n+1))
    (fit : f i+j < f (i+1)) (ne : letters w f i ≠ letters w f n) :
    f i+j < e (k+1) := by
  rcases r.eq_or_lt with rfl|lt
  · exact h.cannot_copy x.stop pre bound ne
  exact fit.trans (h.within x l lt).2
lemma no_partial_switch {u t : ℤ} {q : ℕ} (d : F3Trace.Window w A f n j t s u B q 1)
    (x : InsideC w C f (n-q) (e k)) : False := by
  have le := (h.layout.firstA (h.step k).start (h.late k)).room h.layout.best.toEndPair.flip
  have pos := h.cross_pos x
  have short := h.cannot_copy x d.fork.common.flip d.fork.bound
    (digit_ne (show digitLess (letters w f (n-q)) (letters w f n) from less_digits d.fork))
  have := d.back
  have := d.next
  have := (d.clip.resolve_left (by omega)).2
  omega
lemma write_same (size : ℕ)
    (eq : ∀ r, r < size → letters w f (a+r) = letters w f (b+r)) :
    SameReturn w (f a) (f (a+size)) (f b) (f (b+size)) := by
  induction size with
  | zero =>
    simp only [Nat.add_zero]
    exact ⟨by omega,fun i l h => by omega⟩
  | succ n ih =>
    obtain ⟨len,pre⟩ := ih (fun r l => eq r (by omega))
    obtain ⟨last,tail⟩ := (h.codingA.code _ _).mp (eq n (by omega))
    rw [show a+n.succ = a+n+1 by omega,show b+n.succ = b+n+1 by omega]
    exact ⟨by omega,join_block pre len tail⟩
end ATape
end Isolated

namespace Isolated
open F1Rows CurlingLeast F3Trace
variable {w : Line} {A C : Marker} {B M L j : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i k n a b g v y z : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma join_comparison (x : Passage w A C e f k a g) (lo : a < i) (hi : i ≤ a+g)
    (cp : ∀ u, u < i-a → letters w f (a+u) = letters w f (b+u))
    (endEq : a+n = b+i)
    (fo : ForkAt w A (f i) (f (i+1)) (f n) (f (n+1)) j) :
    ∃ m, ForkAt w C (e k) (e (k+1)) (e m) (e (m+1)) (f i-e k+j) := by
  have es : letters w f a = letters w f b := cp 0 (by omega)
  obtain ⟨t,r,align⟩ := h.cross_copy x.start es
  obtain ⟨m,atM⟩ := h.cross_index r
  subst t
  have p := h.passage r
  have ub : n ≤ b+countOf w A C S (weight e m) := by
    by_contra! bad
    have := p.pos
    have eq := (cp (countOf w A C S (weight e m)) (by omega)).trans
      (h.cross_same p.stop x.start)
    exact h.middle x (by omega) (by omega) eq
  have ne := digit_ne (show digitLess (letters w f n) (letters w f i) from less_digits fo)
  have left := h.stop_before x lo hi fo.common fo.before fo.bound (Ne.symm ne)
  have right := h.stop_before p (by omega : b < n) ub fo.common.flip fo.bound fo.before ne
  have s := h.write_same _ cp
  rw [show a+(i-a) = i by omega,show b+(i-a) = n by omega] at s
  obtain ⟨eq,pre⟩ := s
  have := (h.trace.strict.monotone (show a+1 ≤ i by omega))
  have := x.start.2.1
  have := x.start.1
  have := fo.nn
  refine ⟨m,h.step _,h.step _,by omega,by omega,by omega,?_,?_,?_⟩
  · intro u l t
    by_cases short : u < f i-e k
    · have r := pre (e k-f a+u) (by omega) (by omega)
      rwa [show f a+(e k-f a+u) = e k+u by omega,show f b+(e k-f a+u) = e m+u by omega] at r
    have r := fo.common (e k-f i+u) (by omega) (by omega)
    rwa [show f i+(e k-f i+u) = e k+u by omega,show f n+(e k-f i+u) = e m+u by omega] at r
  · rw [show e k+(f i-e k+j) = f i+j by omega,fo.high]
  rw [show e m+(f i-e k+j) = f n+j by omega,fo.low]
lemma least_after (x : Passage w A C e f k a g) (lo : a < i) (hi : i ≤ a+g)
    (ban : ∀ m j, ForkAt w C (e k) (e (k+1)) (e m) (e (m+1)) j →
      f i-e k ≤ j → False) :
    Least (letters w f) digitLess i (i-a) := by
  intro n limit _ same low
  obtain ⟨j,fo⟩ := digit_fork (h.trace.step n) (h.trace.step i) low
  have cp (u : ℕ) (l : u < i-a) :
      letters w f (a+u) = letters w f (n-(i-a)+u) := by
    have eq := same (i-1-(a+u)) (by omega)
    rwa [show i-1-(i-1-(a+u)) = a+u by omega,
      show n-1-(i-1-(a+u)) = n-(i-a)+u by omega] at eq
  obtain ⟨m,d⟩ := h.join_comparison x lo hi cp (by omega) fo
  exact ban _ _ d (by have := fo.nn; omega)
lemma least_preferred (p : Preferred w C e z) (tag : weight e k = z)
    (x : Passage w A C e f k a g) (lo : a < i) (hi : i ≤ a+g) :
    Least (letters w f) digitLess i (i-a) :=
  h.least_after x lo hi (fun _ _ d _ => p.least _ _ _ d tag)
end ATape
end Isolated

namespace Isolated
open F1Rows CurlingLeast F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i k n a b g q r z : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma as_test (d : F3Trace.Window w A f n j p s u B q r) :
    Test (letters w f) digitLess n q (r+1) := by
  refine ⟨d.pos,by have := d.fits; omega,d.le,less_digits d.fork,?_⟩
  intro i lo hi
  have := d.fits
  have copy := d.matched (i:=i-q) (by omega) (by omega)
  rw [show i-q+q = i by omega] at copy
  exact ((h.codingA.code _ _).mpr copy).symm

theorem internal (x : Passage w A C e f k a g) (lo : a < n) (hi : n ≤ a+g)
    (least : Least (letters w f) digitLess n (n-a))
    (d : F3Trace.Window w A f n j p s u B q r) :
    3*q ≤ n-a+r := by
  have tag := d.small
  have one := d.pos
  have le := (h.as_test d).internal least (by omega) lo
    (fun i l t => h.middle x l (by omega)) (by
      intro lt eq
      have rr : r = 1 := by omega
      subst r
      obtain ⟨t,hx,_⟩ := h.cross_copy x.start eq.symm
      obtain ⟨v,rfl⟩ := h.cross_index hx
      exact h.no_partial_switch d hx)
  omega

theorem min_internal (v : Preferred w C e z) (t : weight e k = z)
    (x : Passage w A C e f k a g) (lo : a < n) (hi : n ≤ a+g)
    (d : F3Trace.Window w A f n j p s u B q r) :
    3*q ≤ n-a+r :=
  h.internal x lo hi (h.least_preferred v t x lo hi) d
lemma min_first (v : Preferred w C e z) (t : weight e k = z)
    (x : Passage w A C e f k a g) (offer : Offers w A f B b) (l : b ≤ a+1)
    (i : ℕ) : ¬ digitLess (letters w f i) (letters w f (a+1)) := by
  intro low
  obtain ⟨j,d⟩ := digit_fork (h.trace.step i) (h.trace.step (a+1)) low
  obtain ⟨p,s,u,q,r,win⟩ := offer _ l i j d
  have := h.min_internal v t x (by omega : a < a+1) (by have := x.pos; omega) win
  have := win.pos
  have := win.small
  omega
end ATape
end Isolated

namespace Isolated
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i n a b : ℕ} {X Y Z : ℤ × Line}

private structure SuffixAt (w : Line) (f : ℕ → ℤ) (X Y : ℤ × Line) (k : ℤ) : Prop where
  ne : X ≠ Y
  proof : ∃ i n, letters w f i = X ∧ letters w f n = Y ∧ Restored w (f (i+1)) (f (n+1)) k
lemma SuffixAt.symm (v : SuffixAt w f X Y k) : SuffixAt w f Y X k := by
  obtain ⟨i,n,q,r,d⟩ := v.proof
  exact ⟨Ne.symm v.ne,n,i,r,q,reverse d⟩
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma letter_tail (eq : letters w f i = letters w f n) :
    Tail w w (f (i+1)) (f (n+1)) (f (i+1)-f i+A.len+1) ∧
      w (f (n+1)-(f (i+1)-f i+A.len+1)) = 2 := by
  obtain ⟨len,cp⟩ := (h.codingA.code _ _).mp eq
  have tail := cp.tail
  rw [show f i+(f (i+1)-f i) = f (i+1) by omega,
    show f n+(f (i+1)-f i) = f (n+1) by omega] at tail
  have lo t := preceded h.layout.actual h.layout.best h.layout.live
    (h.trace.step t).start (h.lateA t)
  refine ⟨joinLeft tail ((h.trace.step i).start.same (h.trace.step n).start)
    len le_rfl (lo i) (lo n),?_⟩
  rw [show f (n+1)-(f (i+1)-f i+A.len+1) = f n-A.len-1 by omega,lo]
lemma letter_ne (z : Restored w (f (i+1)) (f (n+1)) k)
    (lt : k < f (n+1)-f n+A.len+1) : letters w f i ≠ letters w f n := by
  intro eq
  have len := ((h.codingA.code _ _).mp eq).1
  have tail := h.letter_tail eq
  have := z.le tail.1 tail.2
  omega
lemma limit_left (neq : letters w f i ≠ letters w f n)
    (cp : Tail w w (f (i+1)) (f (n+1)) k)
    (le : f (i+1)-f i ≤ f (n+1)-f n) :
    k < f (i+1)-f i+A.len := by
  by_contra! bad
  have := (h.trace.step i).later
  have copied := (h.trace.step i).start.copy cp (by omega) (by omega)
  have eq : f (i+1)-f i = f (n+1)-f n := by
    by_contra ne
    have := (h.trace.step n).first _ (by omega) copied
    omega
  apply neq
  apply (h.codingA.code _ _).mpr
  refine ⟨eq,Tail.block ?_⟩
  rw [show f i+(f (i+1)-f i) = f (i+1) by omega,show f n+(f (i+1)-f i) = f (n+1) by omega]
  exact cp.sub (by have := h.layout.best.left.pos; omega)
lemma limit_letters (neq : letters w f i ≠ letters w f n)
    (cp : Tail w w (f (i+1)) (f (n+1)) k) :
    k < f (i+1)-f i+A.len ∧ k < f (n+1)-f n+A.len := by
  rcases le_total (f (i+1)-f i) (f (n+1)-f n) with l|l
  · have := h.limit_left neq cp l
    omega
  have := h.limit_left (Ne.symm neq) cp.flip l
  omega
lemma change_tail (eq : letters w f i = letters w f a) (s : letters w f n = letters w f b)
    (ne : letters w f i ≠ letters w f n)
    (cp : Tail w w (f (i+1)) (f (n+1)) k)
    (low : w (f (n+1)-k) = 2) (pos : 0 < k) :
    Tail w w (f (a+1)) (f (b+1)) k ∧ w (f (b+1)-k) = 2 := by
  have := h.limit_letters ne cp
  have l := (h.letter_tail eq).1.sub (show k ≤ _ by omega)
  have r := (h.letter_tail s).1.sub (show k ≤ _ by omega)
  exact ⟨l.flip.trans (cp.trans r),by rw [sub_eq_add_neg,← r _ le_rfl (by omega),← sub_eq_add_neg,low]⟩
lemma suffix_copy (v : SuffixAt w f X Y k) (eq : letters w f a = X) (s : letters w f b = Y) :
    Restored w (f (a+1)) (f (b+1)) k := by
  obtain ⟨i,n,l,r,z⟩ := v.proof
  subst X Y
  have ne := v.ne
  have orig : letters w f i ≠ letters w f n := by rwa [l,r]
  obtain ⟨c,u⟩ := h.change_tail l r orig z.copy z.low z.pos
  refine ⟨z.pos,c,u,?_⟩
  intro d lt cp lo
  have := z.pos
  obtain ⟨p,q⟩ := h.change_tail l.symm r.symm ne cp lo (by omega)
  exact z.maximal d lt p q
lemma suffix_unique (v : SuffixAt w f X Y k) (r : SuffixAt w f X Y d) : k = d := by
  obtain ⟨i,n,l,m,z⟩ := v.proof
  exact z.unique (h.suffix_copy r l m)
end ATape
end Isolated

namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t r u f k : ℤ}
lemma putTail (v : Tail w w b y d) (s : Tail w w c z k)
    (eq : b-c = y-z) (le : b-c ≤ d) : Tail w w b y (b-c+k) := by
  intro i lo hi
  rcases le_or_gt c (b+i) with l | l
  · exact v _ (by omega) hi
  rw [show b+i = c+(b+i-c) by omega,show y+i = z+(b+i-c) by omega]
  exact s _ (by omega) (by omega)
end Alternating

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L a b d k t u : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n r : ℕ} {O X Y : ℤ × Line}
private def Gate (w : Line) (C : Marker) (f : ℕ → ℤ) (O : ℤ × Line) : Prop :=
  ∃ i t, InsideC w C f i t ∧ letters w f i = O
lemma cut_suffix (p : Restored w a b k) (nn : 0 ≤ d) (le : d < k) :
    Restored w (a-d) (b-d) (k-d) := by
  refine ⟨by omega,p.copy.back nn,by rw [show b-d-(k-d) = b-k by omega,p.low],?_⟩
  intro j h cp low
  have z := Alternating.putTail p.copy cp (by omega) (by omega)
  apply p.maximal _ (by omega) z
  rwa [show b-(a-(a-d)+j) = b-d-j by omega]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma gate_exists : ∃ O, Gate w C f O := by
  obtain ⟨i,p⟩ := h.enter (k:=1) (by decide)
  exact ⟨_,i,_,p,rfl⟩
lemma gate_label (p : Gate w C f O) (x : InsideC w C f i t) : letters w f i = O := by
  obtain ⟨_,_,y,rfl⟩ := p
  exact h.cross_same x y
lemma at_gate (p : Gate w C f O) (eq : letters w f i = O) : ∃ t, InsideC w C f i t := by
  obtain ⟨_,_,y,rfl⟩ := p
  obtain ⟨_,q,_⟩ := h.cross_copy y eq.symm
  exact ⟨_,q⟩
lemma gate_short (p : Gate w C f O) (s : SuffixAt w f O X k) :
    k < C.len + S.span := by
  obtain ⟨i,n,rfl,rfl,z⟩ := s.proof
  obtain ⟨t,x⟩ := h.at_gate p rfl
  by_contra! large
  have := h.cross_pos x
  have := x.2.1
  have atC := x.2.2.copy z.copy (by omega) (by omega)
  have := h.limit_letters s.ne z.copy
  have := h.layout.best.apart _ _ (h.trace.step n).start atC
  have := h.layout.best.right.pos
  exact s.ne (h.cross_same x (show InsideC w C f n _ from ⟨by omega,by omega,atC⟩))
lemma gate_size (p : Gate w C f O) : C.len + S.span ≤ O.1 := by
  obtain ⟨i,t,x,rfl⟩ := p
  change C.len + S.span ≤ f (i+1)-f i
  have := h.cross_pos x
  have := (h.cross_left x).toUntilEnd.room h.layout.best.toEndPair
  omega
lemma gate_limit (p : Gate w C f O) (s : SuffixAt w f O X k) : k < O.1 :=
  (h.gate_short p s).trans_le (h.gate_size p)
lemma no_self_gate (p : Gate w C f O) (hit : Slice w A C (f i) (f (i+1)) u) :
    letters w f i ≠ O := by
  intro eq
  obtain ⟨t,x⟩ := h.at_gate p eq
  exact (x.2.1.trans hit.internal).not_ge (hit.span.1.first t x.1 x.2.2)
lemma prior (lt : weight e i < weight e n) :
    ∃ b, Slice w A C (f b) (f (b+1)) (e (n+1)) ∧
      e (n+1)-f (b+1) = e (i+1)-(e i+S.span) ∧
      letters w f b = selfList w A C (countOf w A C S (weight e i)+1) 0 := by
  have small := (h.count_lt i n).mpr lt
  obtain ⟨x,y,base,q,eq⟩ := proper_depth h.layout.best.toLivePair.flip (h.visit n)
    (h.count_pos i) (by rwa [← h.count_val])
  have lo := h.inc.monotone (Nat.zero_le n)
  obtain ⟨b,hit⟩ := index_of h.trace q.span.1.fromA (by have := h.first; omega)
  subst x
  have atY := q.next.unique (h.trace.step b).toNextEnd
  subst y
  refine ⟨b,q,?_,?_⟩
  · exact (depth_eq h.layout.best.toBestPair.flip q.piece (h.visit i)).mp
      (eq.trans (h.count_val i))
  have d := self_step h.layout.best.toBestPair q
  rw [depth_step q,eq] at d
  exact d.symm
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z : ℕ} {O X Y : ℤ × Line}
private noncomputable def incoming (w : Line) (A C : Marker) (S : Row) (t : ℕ) :=
  selfList w A C (countOf w A C S t + 1) 0
lemma incoming_eq (lt : countOf w A C S t < countOf w A C S z) :
    incoming w A C S t =
      selfList w A C (countOf w A C S z) (countOf w A C S z-countOf w A C S t-1) := by
  unfold incoming selfList
  rw [Nat.sub_zero,show countOf w A C S z-(countOf w A C S z-countOf w A C S t-1)=
    countOf w A C S t+1 by omega]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma remove_trip (gate : Gate w C f O) (lo : 0 < i) (lt : weight e i < weight e n)
    (d0 : 0 < d)
    (z : Restored w (e (i+1)) (e (n+1)) (e (i+1)-e i+d)) :
    SuffixAt w f O (incoming w A C S (weight e i)) (S.span+d) := by
  obtain ⟨a,x⟩ := h.enter lo
  obtain ⟨b,y,gap,lab⟩ := h.prior lt
  have pos := (h.layout.firstA (h.step i).start (h.late i)).later
  have size := (h.visit i).1.later
  have hit := h.cross_pos x
  have exactK := cut_suffix z (d:=e (i+1)-(e i+S.span)) (by omega) (by omega)
  rw [show e (i+1)-(e (i+1)-(e i+S.span)) = f (a+1) by omega,
    show e (n+1)-(e (i+1)-(e i+S.span)) = f (b+1) by omega,
    show e (i+1)-e i+d-(e (i+1)-(e i+S.span)) = S.span+d by omega] at exactK
  have diff := h.no_self_gate gate y
  exact ⟨fun eq => diff (lab.trans eq.symm),a,b,h.gate_label gate x,lab,exactK⟩
lemma partial_k (gate : Gate w C f O) (v : F3Trace.Window w C e n j p s u B q 1) :
    SuffixAt w f O (incoming w A C S (weight e (second n q))) (S.span+(u-(e n-p+s))) := by
  have := v.fits
  have := v.pos
  have atR : n+1 = (n+1-3*q)+3*q := by omega
  obtain ⟨r,eq⟩ := h.partFacts v atR
  rw [eq,h.val] at r
  have pos : 0 < second n q := by unfold second; split <;> omega
  have := (v.clip.resolve_left (by omega)).2
  have := v.pay.fork.before
  exact h.remove_trip gate pos (h.secondLt v atR) (by omega) r
lemma early_split (gate : Gate w C f O) (v : F3Trace.Window w C e n j p s u B q 1)
    (x : LastOn w A C S e (n-q) k) :
    SuffixAt w f O (incoming w A C S (weight e (second n q))) (O.1-(e (n-q)+s-k)) := by
  have := v.next
  have := v.back
  obtain ⟨a,y⟩ := h.enter (k:=n-q+1) (by omega)
  have cross := h.cross_pos y
  have eq : f a = k := by
    rcases lt_trichotomy (f a) k with l|r|l
    · exact False.elim ((x.fine.trans y.2.1).not_ge ((h.trace.step a).first _ l x.hit))
    · exact r
    exact False.elim (y.1.not_ge (x.last _ l (h.trace.step a).start))
  have len : f (a+1)-f a = O.1 := congrArg Prod.fst (h.gate_label gate y)
  rw [show O.1-(e (n-q)+s-k) = S.span+(u-(e n-p+s)) by omega]
  exact h.partial_k gate v
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}

private structure BreakAt (X Y : ℤ × Line) (j : ℤ) : Prop where
  nn : 0 ≤ j
  short : j < X.1
  long : j < Y.1
  low : X.2 j = 2
  high : Y.2 j = 3
  pre : ∀ k, 0 ≤ k → k < j → X.2 k = Y.2 k
namespace BreakAt
lemma less (v : BreakAt X Y j) : digitLess X Y :=
  ⟨j,v.nn,v.short,v.long,v.low,v.high,v.pre⟩
lemma unique (v : BreakAt X Y j) (r : BreakAt X Y k) : j = k := by
  have aux {s d : ℤ} (a : BreakAt X Y s) (b : BreakAt X Y d) : d ≤ s := by
    by_contra! lt
    have := b.pre _ a.nn lt
    rw [a.low,a.high] at this
    omega
  exact le_antisymm (aux r v) (aux v r)
lemma chain (v : BreakAt X Y j) (r : BreakAt Y Z k) : j ≠ k ∧ BreakAt X Z (min j k) := by
  have ne : j ≠ k := by
    rintro rfl
    exact (by decide : (3:ℤ) ≠ 2) (v.high.symm.trans r.low)
  refine ⟨ne,le_min v.nn r.nn,lt_of_le_of_lt (min_le_left ..) v.short,
    lt_of_le_of_lt (min_le_right ..) r.long,?_,?_,?_⟩
  · rcases lt_or_gt_of_ne ne with l|l
    · rw [min_eq_left l.le,v.low]
    rw [min_eq_right l.le,v.pre _ r.nn l,r.low]
  · rcases lt_or_gt_of_ne ne with l|l
    · rw [min_eq_left l.le,←r.pre _ v.nn l,v.high]
    rw [min_eq_right l.le,r.high]
  intro i l r'
  exact (v.pre i l (lt_min_iff.mp r').1).trans (r.pre i l (lt_min_iff.mp r').2)
lemma ofFork {a b c d : ℤ} (v : ForkAt w A a b c d j) :
    BreakAt (literalStep w c d) (literalStep w a b) j := by
  have := v.nn
  have := v.bound
  have := v.before
  refine ⟨v.nn,by change j < d-c; omega,by change j < b-a; omega,?_,?_,?_⟩ <;> simp only [literalStep]
  · rw [if_pos (by omega),v.low]
  · rw [if_pos (by omega),v.high]
  intro i l r
  rw [if_pos (by omega),if_pos (by omega),v.common _ l r]
lemma toFork {a b c d : ℤ} (v : BreakAt (literalStep w c d) (literalStep w a b) j)
    (x : ReturnTo w A c d) (y : ReturnTo w A a b) : ForkAt w A a b c d j := by
  obtain ⟨k,r⟩ := digit_fork x y v.less
  rwa [v.unique (ofFork r)]
end BreakAt
private noncomputable def token (w : Line) (A C : Marker) (S : Row) (z i : ℕ) :=
  selfList w A C (countOf w A C S z) i
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma end_gate (gate : Gate w C f O) (x : LastOn w A C S e i k) :
    O = literalStep w k (e (i+1)+S.span) := by
  obtain ⟨a,y⟩ := h.enter (k:=i+1) (by omega)
  have pos := h.cross_pos y
  have eq : f a = k := by
    rcases lt_trichotomy (f a) k with l|r|l
    · exact False.elim ((x.fine.trans y.2.1).not_ge ((h.trace.step a).first _ l x.hit))
    · exact r
    exact False.elim (y.1.not_ge (x.last _ l (h.trace.step a).start))
  rw [← h.gate_label gate y,letters,eq,pos]
lemma gate_edge (gate : Gate w C f O) (x : LastOn w A C S e i k)
    (pre : Block w w (e i) (e n) j)
    (past : e n+j < e (n+1)) (bound : e i+j < e (i+1))
    (edge : k ≤ e i+j) (lt : weight e i < weight e n) :
    ∃ r, e n+j < r ∧
      token w A C S (weight e n) (countOf w A C S (weight e i)-1) =
        literalStep w (e n+(k-e i)) r ∧ O = literalStep w k (e (i+1)+S.span) ∧
      Block w w k (e n+(k-e i)) (e i+j-k) := by
  obtain ⟨_,r,b,eq⟩ := h.read_edge x pre past bound edge lt
  refine ⟨r,b,eq,h.end_gate gate x,?_⟩
  intro m l t
  have := x.start
  have := (h.layout.firstA (h.step i).start (h.late i)).later
  have cp := pre (k-e i+m) (by omega) (by omega)
  rwa [show e i+(k-e i+m) = k+m by omega,show e n+(k-e i+m) = e n+(k-e i)+m by omega] at cp
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
lemma break_lit {a b c d : ℤ} (nn : 0 ≤ j) (lo : a+j < b) (hi : c+j < d)
    (low : w (a+j) = 2) (high : w (c+j) = 3) (pre : Block w w a c j) :
    BreakAt (literalStep w a b) (literalStep w c d) j := by
  refine ⟨nn,by change j < b-a; omega,by change j < d-c; omega,?_,?_,?_⟩ <;> simp only [literalStep]
  · rw [if_pos (by omega),low]
  · rw [if_pos (by omega),high]
  intro i l r
  rw [if_pos (by omega),if_pos (by omega),pre _ l r]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma upper_split (gate : Gate w C f O) (v : F3Trace.Window w C e n j p s u B q 1) :
    ∃ d, BreakAt O (token w A C S (weight e n) (countOf w A C S (weight e (n-q))-1)) d ∧
      SuffixAt w f O (incoming w A C S (weight e (second n q))) (O.1-d) := by
  obtain ⟨k,x⟩ := h.last_on (n-q)
  refine ⟨_,?_,h.early_split gate v x⟩
  have := v.back
  have := v.next
  have := (v.clip.resolve_left (by omega)).2
  have hi := h.last_before x (j:=s) (by omega)
  obtain ⟨r,b,eq,g,cp⟩ := h.gate_edge gate x v.fork.common.flip
    v.fork.bound v.fork.before hi (h.higher v)
  have := (h.layout.firstA (h.step 0).start (h.late 0)).later
  have := v.fork.before
  rw [eq,g]
  refine break_lit (by omega) (by omega) (by omega) ?_ ?_ cp
  · rw [show k+(e (n-q)+s-k) = e (n-q)+s by omega,v.fork.low]
  rw [show e n+(k-e (n-q))+(e (n-q)+s-k) = e n+s by omega,v.fork.high]
lemma lower_split (gate : Gate w C f O) (v : Preferred w C e z)
    (tag : weight e i = t) (lt : t < z) (per : InitialList w A C S t z) :
    ∃ k, BreakAt (token w A C S z (countOf w A C S t-1)) O k := by
  subst t
  obtain ⟨n,j,p,fo⟩ := h.againstPreferred v lt.ne
  subst z
  obtain ⟨x,_,_,a,_,_,_,cp,_⟩ := h.back_edge lt per
  have l : x ≤ e i+j := by
    by_contra! bad
    have := cp j fo.nn (by omega)
    rw [fo.high,fo.low] at this
    omega
  obtain ⟨r,b,eq,g,s⟩ := h.gate_edge gate a fo.common fo.before fo.bound l lt
  have := (h.layout.firstA (h.step 0).start (h.late 0)).later
  have := fo.bound
  rw [eq,g]
  refine ⟨e i+j-x,break_lit (by omega) (by omega) (by omega) ?_ ?_ s.flip⟩
  · rw [show e n+(x-e i)+(e i+j-x) = e n+j by omega,fo.low]
  rw [show x+(e i+j-x) = e i+j by omega,fo.high]
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {r : ℕ}
private def viewed (n q r : ℕ) := n-q+min r (q-1)
private def Amount (X Y : ℤ × Line) (s : ℤ) (r : ℕ) :=
  X.1-s+(if r = 0 then 0 else Y.1)

private structure Charge (w : Line) (f : ℕ → ℤ) (l : ℤ) (X Y Z : ℤ × Line)
    (s : ℤ) (r : ℕ) : Prop where
  clip : (r = 0 ∧ l ≤ X.1-s) ∨ (r = 1 ∧ X.1-s < l)
  suffix : SuffixAt w f Z Y (Amount X Y s r)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma goodA : B ≤ f 0 := by
  have := h.good
  have := h.first
  have := (h.layout.firstA (h.step 0).start (h.late 0)).later
  omega
lemma clip_rest (v : F3Trace.Window w A f n j p s u B q 1) :
    Restored w (f (n+1-3*q+1)) (f (viewed n q 1+1))
      (Amount (letters w f (n-q)) (letters w f (viewed n q 1)) s 1) := by
  have pos := v.pos
  have := v.fits
  have z := v.restore h.layout.actual h.goodA
  have last : min n (n-q+1+1) = viewed n q 1+1 := by unfold viewed; omega
  rw [show n+1+1-3*q = n+1-3*q+1 by omega,last] at z
  convert z using 1
  change f (n-q+1)-f (n-q)-s+(f (viewed n q 1+1)-f (viewed n q 1)) =
    f (n+1-3*q+1) - (f n+s-3*p)
  have := v.back
  by_cases one : q = 1
  · rw [show viewed n q 1 = n-q by unfold viewed; omega,
      show n-q+1 = n by omega,show n+1-3*q+1 = n-q by omega]
    omega
  have := v.partialEnd rfl (by omega)
  rw [show viewed n q 1 = n-q+1 by unfold viewed; omega]
  rw [show n+2-3*q = n+1-3*q+1 by omega,show n-q+2 = n-q+1+1 by omega] at this
  omega
lemma charge (v : F3Trace.Window w A f n j p s u B q r) :
    Charge w f A.len (letters w f (n-q)) (letters w f (viewed n q r))
      (letters w f (n+r-3*q)) s r := by
  have := v.back
  have := v.next
  have := h.layout.best.left.pos
  have := v.fork.nn
  rcases v.clip with ⟨rfl,le⟩|⟨rfl,lt⟩
  · have r := v.completeFrom h.layout.actual h.goodA rfl (u:=n-3*q) (by have := v.fits; omega)
    rw [show viewed n q 0 = n-q by unfold viewed; omega]
    refine ⟨Or.inl ⟨rfl,?_⟩,h.letter_ne r (by omega),_,_,rfl,rfl,?_⟩
    · change A.len ≤ f (n-q+1)-f (n-q)-s
      omega
    change Restored _ _ _ (f (n-q+1)-f (n-q)-s+0)
    simpa only [add_zero] using r
  have r := h.clip_rest v
  have diff : letters w f (n+1-3*q) ≠ letters w f (viewed n q 1) := by
    apply h.letter_ne r
    change f (n-q+1)-f (n-q)-s+(f (viewed n q 1+1)-f (viewed n q 1)) < _
    omega
  refine ⟨Or.inr ⟨rfl,?_⟩,diff,_,_,rfl,rfl,r⟩
  change f (n-q+1)-f (n-q)-s < A.len
  omega
end ATape
end Isolated

namespace CurlingDecisions
private abbrev Tag := ℕ × ℕ × ℕ
private def atRev (H : List ℕ) (i : ℕ) := H[i]?.getD 0
private def ticket (H : List ℕ) (q r : ℕ) : Tag :=
  (r,atRev H (q-1-min r (q-1)),atRev H (3*q-1-r))
private def matchesLag (H : List ℕ) (q k : ℕ) : Bool :=
  (List.range k).all fun i => atRev H i == atRev H (i+q)
private def permitted (H : List ℕ) (T : List Tag) (q r : ℕ) : Bool :=
  decide (3*q ≤ H.length + r) && atRev H (q-1) == 0 &&
  matchesLag H q (2*q-1-r) && decide (ticket H q r ∈ T)
private def canPay (H : List ℕ) (T : List Tag) : Bool :=
  (List.range ((H.length+1)/3)).any fun i => permitted H T (i+1) 0 || permitted H T (i+1) 1
private def hasCube (H : List ℕ) : Bool :=
  (List.range (H.length/3)).any fun i => matchesLag H (i+1) (2*(i+1))
private def cert (E F : List Tag) (V : List (List ℕ)) : ℕ → List ℕ → Bool
  | 0, H => hasCube H
  | k+1, H => hasCube H ||
    ((!canPay H F || decide (H ∈ V)) && cert E F V k (0::H) &&
      (!canPay H E || cert E F V k (2::H)))

private structure Occurs (v : ℕ → ℕ) (H : List ℕ) : Prop where
  seek : ∀ i, i < H.length → atRev H i = v (H.length-1-i)

private structure Receipt (v : ℕ → ℕ) (i q r : ℕ) : Prop where
  pos : 0 < q
  clip : r ≤ 1
  size : 3*q ≤ i+r
  cmp : v (i-q) = 0
  echo : ∀ a, i+1+r ≤ a+3*q → a+q < i → v a = v (a+q)
private def code (v : ℕ → ℕ) (i q r : ℕ) : Tag :=
  (r,v (i-q+min r (q-1)),v (i+r-3*q))
private def Legal (v : ℕ → ℕ) (i : ℕ) (T : List Tag) :=
  ∃ q r, Receipt v i q r ∧ code v i q r ∈ T
variable {v : ℕ → ℕ} {H : List ℕ} {i q r n l : ℕ} {E F : List Tag} {V : List (List ℕ)}
lemma Occurs.cons (a : Occurs v H) (e : v H.length = i) : Occurs v (i::H) := by
  constructor
  rintro (_|k) lt
  · exact e.symm
  simp only [List.length_cons] at lt ⊢
  rw [show H.length+1-1-(k+1) = H.length-1-k by omega]
  exact a.seek k (by omega)
lemma Occurs.cube (a : Occurs v H) (free : CurlingComb.NoCube v n) (le : H.length ≤ n) :
    hasCube H = false := by
  by_contra! b
  obtain ⟨k,hk,z⟩ := List.any_eq_true.mp (show hasCube H = true by cases u:hasCube H <;> simp_all)
  have := List.mem_range.mp hk
  apply free (H.length-3*(k+1)) (k+1) (by omega) (by omega)
  intro j lo hi
  have p := List.all_eq_true.mp z (H.length-1-j-(k+1)) (List.mem_range.mpr (by omega))
  have eq := eq_of_beq p
  rw [a.seek _ (by omega),a.seek _ (by omega),
    show H.length-1-(H.length-1-j-(k+1)) = j+(k+1) by omega,
    show H.length-1-(H.length-1-j-(k+1)+(k+1)) = j by omega] at eq
  exact eq.symm
lemma Occurs.payment (a : Occurs v H) (b : Legal v H.length F) : canPay H F = true := by
  obtain ⟨q,r,d,mem⟩ := b
  have := d.pos
  have := d.size
  have := d.clip
  have pay : permitted H F q r = true := by
    unfold permitted
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    refine ⟨⟨⟨d.size,?_⟩,?_⟩,?_⟩
    · rw [a.seek _ (by omega),show H.length-1-(q-1) = H.length-q by omega,d.cmp]
    · apply List.all_eq_true.mpr
      intro j lj
      have := List.mem_range.mp lj
      rw [beq_iff_eq,a.seek _ (by omega),a.seek _ (by omega)]
      have cp := d.echo (H.length-1-(j+q)) (by omega) (by omega)
      rw [show H.length-1-(j+q)+q = H.length-1-j by omega] at cp
      exact cp.symm
    unfold ticket
    rw [a.seek _ (by omega),a.seek _ (by omega),
      show H.length-1-(q-1-min r (q-1)) = H.length-q+min r (q-1) by omega,
      show H.length-1-(3*q-1-r) = H.length+r-3*q by omega]
    exact mem
  apply List.any_eq_true.mpr
  refine ⟨q-1,List.mem_range.mpr (by omega),?_⟩
  rw [show q-1+1 = q by omega,Bool.or_eq_true]
  rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
  · exact Or.inl pay
  exact Or.inr pay
end CurlingDecisions

namespace CurlingDecisions
variable {v : ℕ → ℕ} {H : List ℕ} {i q r n l k : ℕ} {E F : List Tag} {V : List (List ℕ)}
private def EndsAs (v : ℕ → ℕ) (n : ℕ) (V : List (List ℕ)) :=
  ∃ H ∈ V, H.length = n ∧ Occurs v H

private structure Route (v : ℕ → ℕ) (l n : ℕ) (E F : List Tag) : Prop where
  free : CurlingComb.NoCube v n
  lowHigh : ∀ i, l ≤ i → i < n → v i = 0 ∨ v i = 2 ∧ Legal v i E
  stop : Legal v n F
lemma Route.sound (r : Route v l n E F) (a : Occurs v H) (b : l ≤ H.length)
    (le : H.length ≤ n) (ok : cert E F V k H = true) : EndsAs v n V := by
  induction k generalizing H with
  | zero =>
    rw [cert,a.cube r.free le] at ok
    contradiction
  | succ k ih =>
    rw [cert,a.cube r.free le,Bool.false_or] at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨stop,low⟩,high⟩ := ok
    rcases le.eq_or_lt with eq|lt
    · subst n
      rw [a.payment r.stop] at stop
      exact ⟨H,by simpa using stop,rfl,a⟩
    rcases r.lowHigh _ b lt with u|⟨u,w⟩
    · exact ih (a.cons u) (by simp; omega) (by simp; omega) low
    rw [a.payment w] at high
    exact ih (a.cons u) (by simp; omega) (by simp; omega) (by simpa using high)
lemma Route.first (r : Route v 1 n E F) (a : v 0 = 1) (pos : 0 < n)
    (ok : cert E F V k [1] = true) : EndsAs v n V := by
  apply r.sound (H:=[1]) _ le_rfl pos ok
  constructor
  intro i hi
  have eq : i = 0 := by simp at hi; omega
  subst i
  exact a.symm
private abbrev CLO : Tag := (0,0,1)
private abbrev CLJ : Tag := (0,0,2)
private abbrev PLO : Tag := (1,0,1)
private abbrev PLJ : Tag := (1,0,2)
private abbrev PJO : Tag := (1,2,1)
private abbrev PJL : Tag := (1,2,0)
private abbrev smallA := [0,2,0,1]
private abbrev longA := [2,0,2,0,1]
private abbrev smallB := [0,0,2,0,0,1]
private abbrev longB := [0,2,0,0,2,0,0,1]
set_option maxHeartbeats 1500000 in
lemma first_table :
    cert [PLO,PLJ,PJL] [PJO,PJL] [longA] 11 [1] = true ∧
    cert [PLO,PJL] [PJO,PJL,PLJ] [smallA] 11 [1] = true ∧
    cert [CLO,CLJ] [PJO,PJL] [longB] 13 [1] = true ∧
    cert [CLO] [PJO,PJL,CLJ] [smallB] 13 [1] = true := by
  decide +kernel
end CurlingDecisions

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
private def symbol (X O Y : ℤ × Line) (r : ℕ) :=
  if r = 0 then X else if r = 1 then O else Y
private def settle (w : Line) (f : ℕ → ℤ) (l : ℤ) (X O Y : ℤ × Line) (s : ℤ) (b : Tag) :=
  Charge w f l X (symbol X O Y b.2.1) (symbol X O Y b.2.2) s b.1

private structure Script (w : Line) (f : ℕ → ℤ) (X O Y : ℤ × Line) (a n : ℕ) (v : ℕ → ℕ) : Prop where
  start : v 0 = 1
  finish : v n = 1
  mid : ∀ i, 0 < i → i < n → v i = 0 ∨ v i = 2
  read : ∀ i, i ≤ n → letters w f (a+i) = symbol X O Y (v i)

private structure Supported (w : Line) (f : ℕ → ℤ) (d : ℤ) (X O Y : ℤ × Line) (j k : ℤ)
    (v : ℕ → ℕ) (l n : ℕ) : Prop where
  pos : 0 < n
  first : v 0 = 1
  last : v n = 1
  mid : ∀ i, 0 < i → i < n → v i = 0 ∨ v i = 2
  free : CurlingComb.NoCube v n
  high : ∀ i, l ≤ i → i < n → v i = 2 → j < k ∧
    ∃ q r, Receipt v i q r ∧ settle w f d X O Y j (code v i q r)
  stop : ∃ q r, Receipt v n q r ∧ settle w f d X O Y k (code v n q r)
lemma BreakAt.anti (v : BreakAt X Y j) (z : BreakAt Y X k) : False := by
  obtain ⟨_,b⟩ := v.chain z
  exact digit_ne b.less rfl
lemma Script.read0 (x : Script w f X O Y a n v) (l : i ≤ n) (eq : v i = 0) :
    letters w f (a+i) = X := by rw [x.read _ l,eq]; rfl
lemma Script.read2 (x : Script w f X O Y a n v) (l : i ≤ n) (eq : v i = 2) :
    letters w f (a+i) = Y := by rw [x.read _ l,eq]; rfl
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma script_free (x : Script w f X O Y a n v) : CurlingComb.NoCube v n := by
  intro u q pos le cp
  apply h.codingA.noCube h.layout.actual h.goodA (a+u) q pos
  intro i b
  rw [add_assoc,add_assoc a,x.read _ (by omega),x.read _ (by omega),cp _ (by omega) (by omega)]
lemma bill (ne : X ≠ Y) (x : Script w f X O Y a n v) (hi : i ≤ n)
    (z : F3Trace.Window w A f (a+i) d p s u B q r)
    (le : 3*q ≤ i+r) (eq : v (i-q) = 0) :
    Receipt v i q r ∧ settle w f A.len X O Y s (code v i q r) := by
  have := z.pos
  have := z.small
  have := h.charge z
  rw [show a+i-q = a+(i-q) by omega,x.read0 (by omega) eq,
    show viewed (a+i) q r = a+(i-q+min r (q-1)) by unfold viewed; omega,
    show a+i+r-3*q = a+(i+r-3*q) by omega,
    x.read _ (by omega),x.read _ (by omega)] at this
  refine ⟨⟨z.pos,z.small,le,eq,?_⟩,this⟩
  intro b fl fr
  have cp := (h.codingA.code _ _).mpr (z.matched (i:=a+b) (by omega) (by omega))
  rw [add_assoc a,x.read _ (by omega),x.read _ (by omega)] at cp
  have start : 0 < b := by omega
  rcases x.mid b start (by omega) with r0|r2 <;>
    rcases x.mid (b+q) (by omega) (by omega) with s0|s2 <;>
    first | omega | skip
  · rw [r0,s2] at cp
    change X = Y at cp
    exact False.elim (ne cp)
  · rw [r2,s0] at cp
    change Y = X at cp
    exact False.elim (ne cp.symm)
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
private def Known (w : Line) (f : ℕ → ℤ) (X : ℤ × Line) := ∃ i, letters w f i = X
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma support (x : Script w f X O Y a n v) (z : Passage w A C e f c a n)
    (l0 : 0 < l) (le : l ≤ n)
    (gate : Gate w C f O) (hit : Known w f X)
    (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (offer : ∀ i, l ≤ i → i ≤ n → ∀ b d,
      ForkAt w A (f (a+i)) (f (a+i+1)) (f b) (f (b+1)) d →
      ∃ p s u q r, F3Trace.Window w A f (a+i) d p s u B q r ∧ 3*q ≤ i+r) :
    Supported w f A.len X O Y j k v l n := by
  obtain ⟨ne,cmp⟩ := lo.chain hi
  have diff := digit_ne cmp.less
  refine ⟨z.pos,x.start,x.finish,x.mid,h.script_free x,?_,?_⟩
  · intro i l1 i1 y
    have br : BreakAt (letters w f a) (letters w f (a+i)) j := by
      rw [h.gate_label gate z.start,x.read2 i1.le y]
      exact hi
    obtain ⟨p,s,u,q,r,d,le'⟩ := offer i l1 i1.le _ _ (br.toFork (h.trace.step _) (h.trace.step _))
    have act : BreakAt (letters w f (a+(i-q))) Y s := by
      rw [show a+(i-q) = a+i-q by have := d.small; omega,← x.read2 i1.le y]
      exact BreakAt.ofFork d.fork
    have := d.small
    have := d.pos
    have eq : v (i-q) = 0 := by
      refine (x.mid _ (by omega) (by omega)).resolve_right ?_
      intro two
      rw [x.read2 (by omega) two] at act
      exact digit_ne act.less rfl
    rw [x.read0 (by omega) eq] at act
    have := d.pay.shift
    have := act.unique cmp
    have eqs : s = j := by omega
    rw [eqs] at d
    exact ⟨by omega,q,r,h.bill diff x i1.le d le' eq⟩
  obtain ⟨b,t⟩ := hit
  have br : BreakAt (letters w f b) (letters w f (a+n)) k := by
    rw [t,h.gate_label gate z.stop]
    exact lo
  obtain ⟨p,s,u,q,r,d,le'⟩ := offer _ le le_rfl _ _ (br.toFork (h.trace.step _) (h.trace.step _))
  have := d.pos
  have := d.small
  have act : BreakAt (letters w f (a+(n-q))) O s := by
    rw [show a+(n-q) = a+n-q by omega,←h.gate_label gate z.stop]
    exact BreakAt.ofFork d.fork
  have eq : v (n-q) = 0 := by
    refine (x.mid _ (by omega) (by omega)).resolve_right ?_
    intro two
    rw [x.read2 (by omega) two] at act
    exact act.anti hi
  rw [x.read0 (by omega) eq] at act
  have := act.unique lo
  subst s
  exact ⟨q,r,h.bill diff x le_rfl d le' eq⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r l c : ℕ}
variable {E F : List Tag}
private def covered (w : Line) (f : ℕ → ℤ) (d : ℤ) (X O Y : ℤ × Line) (s : ℤ) (T : List Tag) :=
  ∀ b ∈ [CLO,CLJ,PLO,PLJ,PJO,PJL], settle w f d X O Y s b → b ∈ T
namespace Supported
variable (a : Supported w f d X O Y j k v l n)
include a
lemma pay_tags (hi : i ≤ n) (z : Receipt v i q r)
    (p : settle w f d X O Y s (code v i q r)) :
    code v i q r ∈ [CLO,CLJ,PLO,PLJ,PJO,PJL] := by
  have := z.size
  have := z.clip
  have := z.pos
  have sec := a.mid (i-q+min r (q-1)) (by omega) (by omega)
  have src : v (i+r-3*q) = 0 ∨ v (i+r-3*q) = 1 ∨ v (i+r-3*q) = 2 := by
    rcases Nat.eq_zero_or_pos (i+r-3*q) with eq|lt
    · exact Or.inr (Or.inl (by rw [eq,a.first]))
    have := a.mid _ lt (by omega)
    omega
  have ne : v (i+r-3*q) ≠ v (i-q+min r (q-1)) :=
    fun eq => p.suffix.ne (congrArg (symbol X O Y) eq)
  have h0 : r = 0 → v (i-q+min r (q-1)) = 0 := by
    rintro rfl
    simpa using z.cmp
  simp only [code,CLO,CLJ,PLO,PLJ,PJO,PJL,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq]
  omega
lemma gives (hi : i ≤ n) (cov : covered w f d X O Y s F)
    (z : ∃ q r, Receipt v i q r ∧ settle w f d X O Y s (code v i q r)) :
    Legal v i F := by
  obtain ⟨q,r,t,p⟩ := z
  exact ⟨q,r,t,cov _ (a.pay_tags hi t p) p⟩
lemma route (e : covered w f d X O Y j E) (t : covered w f d X O Y k F) (l0 : 0 < l) :
    Route v l n E F := by
  refine ⟨a.free,?_,a.gives le_rfl t a.stop⟩
  intro i lo h
  rcases a.mid _ (by omega : 0 < i) h with m|m
  · exact Or.inl m
  exact Or.inr ⟨m,a.gives h.le e (a.high i lo h m).2⟩
lemma first_high (lo : l = 1) (existsHigh : ∃ i, i < n ∧ v i = 2) :
    j < k ∧ ∃ r, Charge w f d X X O j r := by
  classical
  let i := Nat.find existsHigh
  obtain ⟨hi,u⟩ := Nat.find_spec existsHigh
  have hit : v i = 2 := u
  have last : i < n := hi
  have := a.first
  have ip : 0 < i := Nat.pos_of_ne_zero (by intro eq; rw [eq] at hit; omega)
  obtain ⟨lt,q,r,z,p⟩ := a.high i (by omega) last hit
  have zero (b : ℕ) (lb : 0 < b) (hb : b < i) : v b = 0 :=
    (a.mid _ lb (by omega)).resolve_right (fun y => Nat.find_min existsHigh hb ⟨by omega,y⟩)
  have := z.size
  have := z.pos
  have := z.clip
  have eq := zero (i-q+min r (q-1)) (by omega) (by omega)
  have src : v (i+r-3*q) = 1 := by
    rcases Nat.eq_zero_or_pos (i+r-3*q) with same|pos
    · rw [same,a.first]
    have diff : v (i+r-3*q) ≠ v (i-q+min r (q-1)) :=
      fun e => p.suffix.ne (congrArg (symbol X O Y) e)
    exact (diff ((zero _ pos (by omega)).trans eq.symm)).elim
  unfold code at p
  rw [eq,src] at p
  exact ⟨lt,r,p⟩
end Supported
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
lemma lowBound {a b c : ℤ} (l : Restored w a b j) (r : Restored w b c k)
    (t : Restored w a c d) : min j k ≤ d := by
  apply t.le ((l.copy.sub (min_le_left ..)).trans (r.copy.sub (min_le_right ..)))
  rcases le_total j k with s|s
  · rw [min_eq_left s,sub_eq_add_neg,←r.copy _ (by omega) (by have := l.pos; omega),
      ← sub_eq_add_neg,l.low]
  rw [min_eq_right s,r.low]
lemma litSize (h : letters w f i = X) : f (i+1)-f i = X.1 := congrArg Prod.fst h
lemma litDigit (h : letters w f i = X) (lo : 0 ≤ k) (hi : k < X.1) :
    w (f i+k) = X.2 k := by
  subst X
  change k < f (i+1)-f i at hi
  simp only [letters,literalStep,if_pos (And.intro lo hi)]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma triangle (l : SuffixAt w f X O j) (r : SuffixAt w f X Y k)
    (t : SuffixAt w f O Y d) (lt : j < k) : d = j := by
  obtain ⟨i,o,u,a,p⟩ := l.proof
  obtain ⟨_,y,_,b,_⟩ := r.proof
  have m := h.suffix_copy r u b
  have n := h.suffix_copy t a b
  have := lowBound (reverse p) m n
  have := lowBound m (reverse n) p
  omega
omit h in
lemma shield (b : BreakAt X O k) (lt : j ≤ k) (s : SuffixAt w f O X (O.1-j))
    (eq : O.1 = X.1) : False := by
  obtain ⟨m,i,l,r,t⟩ := s.proof
  have := litSize l
  have := litSize r
  have := b.long
  have cp := t.copy (k-O.1) (by omega) (by omega)
  rw [show f (m+1)+(k-O.1) = f m+k by omega,show f (i+1)+(k-O.1) = f i+k by omega,
    litDigit l b.nn b.long,litDigit r b.nn b.short,b.low,b.high] at cp
  omega
lemma no_partial_high (hit : Known w f X) (b : BreakAt X O k) (lt : j ≤ k)
    (s : SuffixAt w f O Y (O.1-j)) (p : Charge w f A.len X Y O j 1) : False := by
  have eq := h.suffix_unique s p.suffix
  change O.1-j = X.1-j+Y.1 at eq
  obtain ⟨i,l⟩ := hit
  obtain ⟨m,n,u,r,t⟩ := s.proof
  have := litSize l
  have := litSize u
  have := litSize r
  have := (p.clip.resolve_left (by omega)).2
  have := b.short
  have := b.long
  have cp := t.copy (k-O.1) (by omega) (by omega)
  have d := (h.trace.step n).start.same (h.trace.step i).hit (k-X.1) (by omega) (by omega)
  rw [show f (m+1)+(k-O.1) = f m+k by omega,show f (n+1)+(k-O.1) = f n+(k-X.1) by omega,d,
    show f (i+1)+(k-X.1) = f i+k by omega,litDigit u b.nn b.long,litDigit l b.nn b.short,
    b.low,b.high] at cp
  omega
lemma short_first (hit : Known w f X) (b : BreakAt X O k) (lt : j ≤ k)
    (s : SuffixAt w f O X (O.1-j)) (p : Charge w f A.len X X O j r) : False := by
  rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have eq := h.suffix_unique s p.suffix
    change O.1-j = X.1-j+0 at eq
    exact shield b lt s (by omega)
  exact h.no_partial_high hit b lt s p
lemma no_mixed (nn : 0 ≤ j) (b : BreakAt X O k) (lt : j < k)
    (s : SuffixAt w f O Y (O.1-j)) (p : Charge w f A.len X X O j 0)
    (t : Charge w f A.len X X Y k 1) : False := by
  have gap : Amount X X j 0 < Amount X X k 1 := by
    change X.1-j+0 < X.1-k+X.1
    have := b.short
    omega
  have eq := h.triangle p.suffix.symm t.suffix.symm s gap
  change O.1-j = X.1-j+0 at eq
  have same : O.1 = X.1 := by omega
  have z := p.suffix
  change SuffixAt w f O X (X.1-j+0) at z
  rw [← eq] at z
  exact shield b lt.le z same
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
private def earlyBook (r : ℕ) (c : Bool) : List Tag :=
  if r = 0 then if c then [CLO,CLJ] else [CLO]
  else if c then [PLO,PLJ,PJL] else [PLO,PJL]
private def lateBook (r : ℕ) (c : Bool) : List Tag :=
  if c then [PJO,PJL] else if r = 0 then [PJO,PJL,CLJ] else [PJO,PJL,PLJ]
private def answers (r : ℕ) (c : Bool) : List ℕ :=
  if r = 0 then if c then longB else smallB else if c then longA else smallA
lemma bookAnswers {c : Bool} (p : Route v 1 n (earlyBook r c) (lateBook r c))
    (a : v 0 = 1) (pos : 0 < n) : EndsAs v n [answers r c] := by
  unfold earlyBook lateBook answers at *
  by_cases eq : r = 0
  · simp only [eq,if_true] at *
    cases c
    · exact p.first a pos first_table.2.2.2
    exact p.first a pos first_table.2.2.1
  simp only [if_neg eq] at *
  cases c
  · exact p.first a pos first_table.2.1
  exact p.first a pos first_table.1
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma offset_same (a : Charge w f d X Y Z j r) (b : Charge w f d X Y Z k r) : j = k := by
  have := h.suffix_unique a.suffix b.suffix
  unfold Amount at this
  omega
lemma early_book {c : Bool} (hit : Known w f X) (b : BreakAt X O k) (lt : j < k)
    (s : SuffixAt w f O Y (O.1-j)) (p : Charge w f A.len X X O j r)
    (ok : Charge w f A.len X X Y j r → c = true) :
    covered w f A.len X O Y j (earlyBook r c) := by
  intro t mem paid
  have flag : t.1 = r := by
    rcases p.clip with m|m <;> rcases paid.clip with u|u <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> subst r
  · cases c <;> decide
  · rw [ok paid]; decide
  · cases c <;> decide
  · rw [ok paid]; decide
  · exact (h.no_partial_high hit b lt.le s paid).elim
  cases c <;> decide
lemma later_book {c : Bool} (nn : 0 ≤ j) (b : BreakAt X O k) (lt : j < k)
    (s : SuffixAt w f O Y (O.1-j)) (p : Charge w f A.len X X O j r)
    (ok : c = true → Charge w f A.len X X Y j r) :
    covered w f A.len X O Y k (lateBook r c) := by
  intro t mem paid
  have e := lt.ne
  have no (a : Charge w f A.len X X O k r) := e (h.offset_same p a)
  have one (a : Charge w f A.len X X Y k r) : c = false := by
    cases c with
    | false => rfl
    | true => exact (e (h.offset_same (ok rfl) a)).elim
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · have := paid.clip
    change (0 = 0 ∧ A.len ≤ X.1-k) ∨ ((0:ℕ) = 1 ∧ X.1-k < A.len) at this
    have eq : r = 0 := by rcases p.clip with z|z <;> omega
    subst r
    exact (no paid).elim
  · have h0 := (show Charge w f A.len X X Y k 0 from paid).clip
    have eq : r = 0 := by rcases p.clip with z|z <;> omega
    subst r
    rw [one paid]
    decide
  · rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have eq := h.suffix_unique p.suffix paid.suffix
      change X.1-j+0 = X.1-k+X.1 at eq
      have := b.short
      omega
    exact (no paid).elim
  · rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (h.no_mixed nn b lt s p paid).elim
    rw [one paid]
    decide
  · rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩ <;> cases c <;> decide
  rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩ <;> cases c <;> decide
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {H : List ℕ}
private noncomputable def digits (w : Line) (A C : Marker) (X : ℤ × Line) (g i : ℕ) : ℕ := by
  classical
  exact if i = 0 ∨ i = g then 1 else if selfList w A C g (i-1) = X then 0 else 2
private def binary (w : Line) (A C : Marker) (X Y : ℤ × Line) (g : ℕ) :=
  ∀ i, i < g-1 → selfList w A C g i = X ∨ selfList w A C g i = Y
lemma binary.take (x : binary w A C X Y g) (lt : n ≤ g) : binary w A C X Y n := by
  intro i l
  rw [self_shift lt]
  exact x _ (by omega)
lemma digitAt (l : 0 < i) (t : i < g) :
    digits w A C X g i = 0 ∨ digits w A C X g i = 2 := by
  unfold digits
  split_ifs <;> omega
lemma digitLow (l : 0 < i) (t : i < g) :
    digits w A C X g i = 0 ↔ selfList w A C g (i-1) = X := by
  unfold digits
  rw [if_neg (by omega)]
  split <;> simp_all
lemma digitHigh (x : binary w A C X Y g) (l : 0 < i) (t : i < g) (p : digits w A C X g i = 2) :
    selfList w A C g (i-1) = Y :=
  (x _ (by omega)).resolve_left fun eq => (by decide : (2:ℕ) ≠ 0) (p.symm.trans ((digitLow l t).mpr eq))
lemma digitSuffix (l : i < g-1) (t : g ≤ n) :
    digits w A C X g (g-1-i) = digits w A C X n (n-1-i) := by
  unfold digits
  rw [if_neg (by omega),if_neg (by omega : ¬(n-1-i = 0 ∨ n-1-i = n)),
    self_shift t,show g-1-i-1+(n-g) = n-1-i-1 by omega]
private def tailWord (H : List ℕ) (g : ℕ) := H.take (g-1) ++ [1]
lemma digitTail (z : Occurs (digits w A C X n) H) (len : H.length = n)
    (l : 0 < g) (t : g ≤ n) :
    Occurs (digits w A C X g) (tailWord H g) := by
  have size : (H.take (g-1)).length = g-1 := by rw [List.length_take]; omega
  constructor
  intro i low
  have eq : (tailWord H g).length = g := by
    simp only [tailWord,List.length_append,size,List.length_cons,List.length_nil]
    omega
  rw [eq] at low ⊢
  by_cases lt : i < g-1
  · have cur := z.seek i (by omega)
    rw [len] at cur
    rw [digitSuffix lt t,←cur]
    unfold atRev tailWord
    rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt lt]
  rw [show i = g-1 by omega,show g-1-(g-1) = 0 by omega]
  unfold atRev tailWord
  rw [List.getElem?_append_right (by omega),size,Nat.sub_self]
  simp [digits]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma makeScript (gate : Gate w C f O) (x : binary w A C X Y g)
    (p : Passage w A C e f c a g) : Script w f X O Y a g (digits w A C X g) := by
  have := p.pos
  refine ⟨by simp [digits],by simp [digits],fun _ l t => digitAt l t,?_⟩
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl|l
  · rw [Nat.add_zero,h.gate_label gate p.start]
    simp [digits,symbol]
  rcases hi.eq_or_lt with rfl|t
  · rw [h.gate_label gate p.stop]
    simp [digits,symbol]
  rw [show a+i = a+1+(i-1) by omega,p.self _ (by omega)]
  rcases digitAt (w:=w) (A:=A) (C:=C) (X:=X) l t with zero|two
  · rw [(digitLow l t).mp zero,zero]
    rfl
  rw [digitHigh x l t two,two]
  rfl
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {H : List ℕ}
private def deadShorter (H : List ℕ) (T : List Tag) : Bool :=
  (List.range H.length).all fun b => !canPay (tailWord H b) T
private def halfKey (H : List ℕ) : Bool :=
  let g := H.length
  (List.range g).all fun b =>
    decide (b < g/2) || !(List.range (g/2-1)).all
        (fun i => atRev H (g-2-i) == atRev H (b-2-i)) ||
      (b == g/2 && atRev H (g-1-b) == 2)
lemma bookEnds :
    deadShorter longA [PJO,PJL] = true ∧ deadShorter longB [PJO,PJL] = true ∧
    halfKey smallA = true ∧ halfKey smallB = true := by
  decide +kernel
lemma deadEnd {F : List Tag} (closed : deadShorter H F = true)
    (z : Occurs (digits w A C X n) H) (len : H.length = n)
    (l : 0 < g) (t : g < n) (p : Legal (digits w A C X g) g F) : False := by
  have s : (tailWord H g).length = g := by
    simp only [tailWord,List.length_append,List.length_take,List.length_cons,List.length_nil]
    omega
  have d := List.all_eq_true.mp closed g (List.mem_range.mpr (by omega))
  have u := (digitTail z len l t.le).payment (F:=F) (by rwa [s])
  rw [u] at d
  contradiction
lemma from_table (z : Occurs (digits w A C X n) H) (len : H.length = n)
    (l : i < g-1) (le : g ≤ n) :
    atRev H (g-2-i) = digits w A C X g (i+1) := by
  have cp := z.seek (g-2-i) (by omega)
  rw [len] at cp
  rw [cp,← digitSuffix (X:=X) (w:=w) (A:=A) (C:=C) (i:=g-2-i) (by omega) le,
    show g-1-(g-2-i) = i+1 by omega]
lemma key_half (forced : halfKey H = true) (z : Occurs (digits w A C X n) H)
    (len : H.length = n) (x : binary w A C X Y n) (pos : 0 < b) (lt : b < n) (sz : 2*t < n)
    (room : n-t-2 < b)
    (cp : ∀ i, i < n-t-2 → selfList w A C n i = selfList w A C b i) :
    CurlingComb.HasStep (selfList w A C n) (n-1) (n-b) ∧ selfList w A C n (b-1) = Y := by
  unfold halfKey at forced
  rw [len] at forced
  have agree : (List.range (n/2-1)).all
      (fun i => atRev H (n-2-i) == atRev H (b-2-i)) = true := by
    apply List.all_eq_true.mpr
    intro i hit
    have := List.mem_range.mp hit
    rw [beq_iff_eq,from_table z len (by omega) le_rfl,from_table z len (by omega) lt.le]
    unfold digits
    rw [if_neg (by omega),if_neg (by omega : ¬(i+1 = 0 ∨ i+1 = b)),Nat.add_sub_cancel,cp _ (by omega)]
  have d := List.all_eq_true.mp forced b (List.mem_range.mpr lt)
  simp only [agree,Bool.or_eq_true,Bool.and_eq_true,Bool.not_true,decide_eq_true_eq,beq_iff_eq,
    Bool.false_eq_true,or_false] at d
  obtain ⟨eq,high⟩ := d.resolve_left (by omega)
  rw [show n-1-b = n-2-(b-1) by omega,from_table z len (by omega) le_rfl,
    Nat.sub_add_cancel pos] at high
  refine ⟨?_,digitHigh x pos lt high⟩
  intro i u
  exact (cp i (by omega)).trans (self_shift lt.le i)
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
private def MaxHigh (w : Line) (A C : Marker) (S : Row) (e : ℕ → ℤ) (Y : ℤ × Line)
    (t g : ℕ) : Prop :=
  ∀ i, t < countOf w A C S (weight e i) →
    token w A C S (weight e i) (t-1) = Y → countOf w A C S (weight e i) ≤ g
private def CheapEnd (w : Line) (A C : Marker) (S : Row) (e : ℕ → ℤ) (y : ℕ) :=
  ∀ i n j x, weight e i = y → ForkAt w C (e i) (e (i+1)) (e n) (e (n+1)) j →
    LastOn w A C S e i x → e i+j < x
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma max_least (p : Passage w A C e f c a g) (pos : 0 < t) (lt : t < g)
    (z : selfList w A C g (t-1) = Y) (m : MaxHigh w A C S e Y t g) :
    Least (letters w f) digitLess (a+g) g := by
  intro i le _ same low
  let b := i-g
  have copy (k : ℕ) (l : k < g) : letters w f (a+k) = letters w f (b+k) := by
    have r := same (g-1-k) (by omega)
    rwa [show a+g-1-(g-1-k) = a+k by omega,show i-1-(g-1-k) = b+k by omega] at r
  have first : letters w f a = letters w f b := copy 0 p.pos
  obtain ⟨u,hit,_⟩ := h.cross_copy p.start first
  obtain ⟨r,rfl⟩ := h.cross_index hit
  have q := h.passage hit
  have l : g ≤ countOf w A C S (weight e r) := by
    by_contra! bad
    have s := copy _ bad
    rw [h.cross_same q.stop p.start] at s
    exact h.middle p (by have := q.pos; omega) (by omega) s
  have lab : token w A C S (weight e r) (t-1) = Y := by
    unfold token
    rw [← q.self _ (by omega),show b+1+(t-1) = b+t by omega,← copy _ lt,
      show a+t = a+1+(t-1) by omega,p.self _ (by omega),z]
  have more := m r (by omega) lab
  exact digit_ne low (by
    rw [show i = b+countOf w A C S (weight e r) by omega]
    exact h.cross_same q.stop p.stop)
lemma latePass (seen : CurlingWords.Present (weight e) y) :
    ∃ c a, weight e c = y ∧ Passage w A C e f c a (countOf w A C S y) ∧
      Offers w A f B a := by
  obtain ⟨N,offer⟩ := h.availableA
  obtain ⟨J,late⟩ := h.passage_late N
  obtain ⟨c,l,rfl⟩ := seen J
  obtain ⟨a,le,p⟩ := late c l
  exact ⟨c,a,rfl,h.passage p,fun i hi => offer i (le.trans hi)⟩
lemma read_preferred (gate : Gate w C f O) (hit : Known w f X)
    (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (pr : Preferred w C e z) (seen : CurlingWords.Present (weight e) z)
    (x : binary w A C X Y (countOf w A C S z)) :
    Supported w f A.len X O Y j k (digits w A C X (countOf w A C S z)) 1
      (countOf w A C S z) := by
  obtain ⟨c,a,tag,p,offer⟩ := h.latePass seen
  apply h.support (h.makeScript gate x p) p (by decide) p.pos gate hit lo hi
  intro i l t b d br
  obtain ⟨p',s,u,q,r,v⟩ := offer _ (by omega) b d br
  have := h.min_internal pr tag p (by omega : a < a+i) (by omega) v
  exact ⟨p',s,u,q,r,v,by omega⟩
lemma last_pass (p : Passage w A C e f c a g) :
    LastOn w A C S e c (f (a+g)) := by
  have d := h.cross_left p.stop
  refine ⟨?_,d.later,d.fromA,?_⟩
  · rw [← h.cross_pos p.start]
    exact h.trace.strict.monotone (by have := p.pos; omega)
  intro z l r
  exact le_of_not_gt fun t => d.empty _ l t r
lemma read_max (gate : Gate w C f O) (hit : Known w f X)
    (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (seen : CurlingWords.Present (weight e) y) (x : binary w A C X Y (countOf w A C S y))
    (pos : 0 < t) (lt : t < countOf w A C S y)
    (z : token w A C S y (t-1) = Y) (m : MaxHigh w A C S e Y t (countOf w A C S y) ∨ CheapEnd w A C S e y) :
    Supported w f A.len X O Y j k (digits w A C X (countOf w A C S y)) (countOf w A C S y)
      (countOf w A C S y) := by
  obtain ⟨c,a,tag,p,offer⟩ := h.latePass seen
  apply h.support (h.makeScript gate x p) p p.pos le_rfl gate hit lo hi
  intro i l t' b d br
  have eq := le_antisymm t' l
  subst i
  obtain ⟨p',s,u,q,r,v⟩ := offer _ (by omega) b d br
  have least : Least (letters w f) digitLess (a+countOf w A C S y) (countOf w A C S y) := by
    rcases m with yes|yes
    · exact h.max_least p pos lt z yes
    have ls := h.least_after p (by omega : a < a+countOf w A C S y) le_rfl (by
      intro i d fo late
      have := yes _ _ _ _ tag fo (h.last_pass p)
      omega)
    simpa using ls
  have := h.internal p (by omega : a < a+countOf w A C S y) le_rfl (by simpa using least) v
  exact ⟨p',s,u,q,r,v,by omega⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {H : List ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma knownA (i : ℕ) (m : ℕ) (l : m < countOf w A C S (weight e i)-1) :
    Known w f (token w A C S (weight e i) m) := by
  have := h.inc.monotone (Nat.zero_le i)
  have hit := (h.visit i).1.fromA
  obtain ⟨a,r⟩ := index_of h.trace hit (by have := h.first; omega)
  let g := fun b => f (a+b)
  have tr : Trace w A g := ⟨fun b => by
    dsimp [g]
    rw [show a+(b+1) = a+b+1 by omega]
    exact h.trace.step _⟩
  have u : LiveSpan w A C (g 0) (e (i+1)) := by
    dsimp [g]
    rw [r]
    exact h.visit i
  have eq : countOf w A C S (weight e i) = depth w A (g 0) (e (i+1)) := by
    dsimp [g]
    rw [r,h.count_val]
  unfold token
  rw [eq] at l ⊢
  refine ⟨a+m,?_⟩
  rw [spell h.layout.best.toBestPair u tr m l]
  change literalStep w (f (a+m)) (f (a+m+1)) = literalStep w (f (a+m)) (f (a+(m+1)))
  rw [add_assoc]
lemma max_high (top : ∀ i, token w A C S (weight e i) (t-1) = Y → weight e i ≤ z)
    (stop : token w A C S z (t-1) ≠ Y)
    (seed : t < countOf w A C S (weight e n))
    (atN : token w A C S (weight e n) (t-1) = Y) :
    ∃ i, weight e i < z ∧ t < countOf w A C S (weight e i) ∧ token w A C S (weight e i) (t-1) = Y ∧
      MaxHigh w A C S e Y t (countOf w A C S (weight e i)) := by
  classical
  have ex : ∃ b, ∃ i, z-weight e i = b ∧ t < countOf w A C S (weight e i) ∧
      token w A C S (weight e i) (t-1) = Y := ⟨_,n,rfl,seed,atN⟩
  obtain ⟨i,eq,clr,high⟩ := Nat.find_spec ex
  refine ⟨i,lt_of_le_of_ne (top _ high) (fun m => stop (by rwa [←m])),clr,high,?_⟩
  intro j lt hit
  have := Nat.find_min' ex ⟨j,rfl,lt,hit⟩
  have := top i high
  have := top j hit
  exact (h.count_le j i).mpr (by omega)
lemma key_death (pr : Preferred w C e z) (gate : Gate w C f O) (high : BreakAt O Y j)
    (x : binary w A C X Y (countOf w A C S z)) (d : Key w C e B z t b) (lt : b < z)
    (sz : 2*countOf w A C S t < countOf w A C S z)
    (occ : Occurs (digits w A C X (countOf w A C S z)) H)
    (len : H.length = countOf w A C S z) (er : halfKey H = true) : False := by
  obtain ⟨n,d,rfl⟩ := d
  obtain ⟨u,r,s,g⟩ := h.keyHit d
  obtain ⟨room,cp⟩ := h.key_agree g
  have less : countOf w A C S (weight e n) < countOf w A C S z := by
    rw [←g.base,h.count_lt,g.base]
    exact lt
  obtain ⟨per,tag⟩ := key_half er occ len x (h.count_pos n) less sz room cp
  obtain ⟨u,contra⟩ := h.lower_split gate pr (i:=n) rfl lt per
  unfold token at contra
  rw [tag] at contra
  exact contra.anti high
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}

private structure Classified (w : Line) (A C : Marker) (f : ℕ → ℤ) (X O Y : ℤ × Line)
    (j k : ℤ) (g r : ℕ) (c : Bool) : Prop where
  first : Charge w f A.len X X O j r
  available : Charge w f A.len X X Y j r ↔ c = true
  stop : covered w f A.len X O Y k (lateBook r c)
  len : (answers r c).length = g
  read : Occurs (digits w A C X g) (answers r c)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma classify (hit : Known w f X) (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (sup : Supported w f A.len X O Y j k (digits w A C X g) 1 g)
    (containsY : ∃ i, i < g ∧ digits w A C X g i = 2)
    (co : SuffixAt w f O X (O.1-j) ∨ SuffixAt w f O Y (O.1-j)) :
    j < k ∧ SuffixAt w f O Y (O.1-j) ∧ ∃ r c, Classified w A C f X O Y j k g r c := by
  classical
  obtain ⟨lt,r,p⟩ := sup.first_high rfl containsY
  have s := co.resolve_left fun eq => h.short_first hit lo lt.le eq p
  let c := decide (Charge w f A.len X X Y j r)
  have ok : Charge w f A.len X X Y j r ↔ c = true := by simp [c]
  have front := h.early_book hit lo lt s p ok.mp
  have back := h.later_book hi.nn lo lt s p ok.mpr
  obtain ⟨H,mem,len,z⟩ := bookAnswers (sup.route front back (by decide)) sup.first sup.pos
  rw [List.mem_singleton] at mem
  subst H
  exact ⟨lt,s,r,c,p,ok,back,len,z⟩
lemma smaller_dead {c : Bool} (gate : Gate w C f O) (hit : Known w f X)
    (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (seen : CurlingWords.Present (weight e) y) (x : binary w A C X Y g)
    (pos : 0 < t) (lt : t < countOf w A C S y) (small : countOf w A C S y < g)
    (z : token w A C S y (t-1) = Y) (m : MaxHigh w A C S e Y t (countOf w A C S y) ∨ CheapEnd w A C S e y)
    (cl : Classified w A C f X O Y j k g r c)
    (dead : deadShorter (answers r c) (lateBook r c) = true) : False := by
  have u := h.read_max gate hit lo hi seen (x.take small.le) pos lt z m
  exact deadEnd dead cl.read cl.len (by omega) small (u.gives le_rfl cl.stop u.stop)
lemma max_case (row : BaseRow w C e B M z m)
    (cut : (∀ i, z < weight e i → InitialList w A C S z (weight e i)) ∨ CheapEnd w A C S e (weight e n))
    (lower : weight e n < z) (gate : Gate w C f O)
    (hit : Known w f X) (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (x : binary w A C X Y (countOf w A C S z))
    (stop : token w A C S z (countOf w A C S t-1) = X)
    (pos : 0 < countOf w A C S t)
    (seed : countOf w A C S t < countOf w A C S (weight e n))
    (atN : token w A C S (weight e n) (countOf w A C S t-1) = Y)
    (d : Key w C e B z t b) (kb : b < z)
    (sz : 2*countOf w A C S t < countOf w A C S z)
    (co : SuffixAt w f O X (O.1-j) ∨ SuffixAt w f O Y (O.1-j)) : False := by
  have ne := digit_ne (lo.chain hi).2.less
  have alt : ∃ i, weight e i < z ∧ countOf w A C S t < countOf w A C S (weight e i) ∧
      token w A C S (weight e i) (countOf w A C S t-1) = Y ∧
      (MaxHigh w A C S e Y (countOf w A C S t) (countOf w A C S (weight e i)) ∨
        CheapEnd w A C S e (weight e i)) := by
    rcases cut with cut|yes
    case inr => exact ⟨n,lower,seed,atN,Or.inr yes⟩
    have top (i : ℕ) (u : token w A C S (weight e i) (countOf w A C S t-1) = Y) : weight e i ≤ z := by
      by_contra! bad
      have f := cut i bad
      obtain ⟨p,hp⟩ := row.sample
      have gl : countOf w A C S z < countOf w A C S (weight e i) := by rw [←hp,h.count_lt,hp]; exact bad
      apply ne
      rw [← stop,← u]
      unfold token
      exact (self_shift gl.le _).trans (f _ (by omega)).symm
    obtain ⟨i,a,b,c,d⟩ := h.max_high top (by rw [stop]; exact ne) seed atN
    exact ⟨i,a,b,c,Or.inl d⟩
  obtain ⟨i,less,lt,tag,best⟩ := alt
  have small : countOf w A C S (weight e i) < countOf w A C S z := by
    obtain ⟨a,eq⟩ := row.sample
    rw [←eq,h.count_lt,eq]
    exact less
  have full := h.read_preferred gate hit lo hi row.toPreferred row.minimum x
  have appears : ∃ m, m < countOf w A C S z ∧ digits w A C X (countOf w A C S z) m = 2 := by
    let a := countOf w A C S t-1+(countOf w A C S z-countOf w A C S (weight e i))
    refine ⟨a+1,by omega,(digitAt (by omega) (by omega)).resolve_left ?_⟩
    intro bad
    have r := (digitLow (by omega) (by omega)).mp bad
    unfold token at tag
    rw [self_shift small.le] at tag
    rw [Nat.add_sub_cancel] at r
    exact ne (r.symm.trans tag)
  obtain ⟨_,_,r,c,cl⟩ := h.classify hit lo hi full appears co
  cases c with
  | false =>
    apply h.key_death row.toPreferred gate hi x d kb sz cl.read cl.len
    by_cases v : r = 0
    · subst r
      exact bookEnds.2.2.2
    simpa only [answers,if_neg v,Bool.false_eq_true,if_false] using bookEnds.2.2.1
  | true =>
    apply h.smaller_dead gate hit lo hi (row.present i) x pos lt small tag best cl
    by_cases v : r = 0
    · subst r
      exact bookEnds.2.1
    simpa only [answers,lateBook,if_neg v,if_true] using bookEnds.1
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h

/- Excluding a preferred return of maximal length -/

lemma joint_dead (row : BaseRow w C e B M z m)
    (cut : (∀ i, z < weight e i → InitialList w A C S z (weight e i)) ∨ CheapEnd w A C S e (weight e n))
    (win : F3Trace.Window w C e n j p s u B q 1)
    (tag : weight e i = z) (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (key : Key w C e B z (weight e (n-q)) b) (kb : b < z) (lowerY : weight e n < z)
    (gate : Gate w C f O) (lt : weight e a < z)
    (od : SuffixAt w f O (incoming w A C S (weight e a)) (S.span+(u-(e n-p+s)))) :
    False := by
  have fork := h.clipped_fork win fo (by rwa [tag])
  rw [tag] at fork
  unfold TripFork at fork
  have two := ForkList.two fork (h.key_step key kb)
  have small := h.higher win
  obtain ⟨d,hi,ak⟩ := h.upper_split gate win
  obtain ⟨k,lo⟩ := h.lower_split gate row.toPreferred (i:=n-q) rfl
    (small.trans lowerY) fork.outer
  have known : Known w f (token w A C S z (countOf w A C S (weight e (n-q))-1)) := by
    have := fork.short
    have := fork.pos
    rw [← tag] at *
    exact h.knownA i _ (by omega)
  have x : binary w A C
      (token w A C S z (countOf w A C S (weight e (n-q))-1))
      (token w A C S (weight e n) (countOf w A C S (weight e (n-q))-1))
      (countOf w A C S z) := by
    intro m l
    unfold token
    rw [self_shift fork.bigger.le]
    exact two m l
  refine h.max_case row cut lowerY gate known lo hi x rfl fork.pos fork.middle rfl key kb fork.short ?_
  have lower : countOf w A C S (weight e a) < countOf w A C S z := by
    rw [←tag,h.count_lt,tag]
    exact lt
  have hit := x (countOf w A C S z-countOf w A C S (weight e a)-1)
    (by have := h.count_pos a; omega)
  rw [← incoming_eq lower] at hit
  rw [← h.suffix_unique ak (h.partial_k gate win)] at od
  rcases hit with eq|eq
  · exact Or.inl (by rwa [eq] at od)
  exact Or.inr (by rwa [eq] at od)
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma selectedBound (pick : Selection w C e B 1 (weight e i) t (weight e n))
    (main : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) s)
    (act : ForkAt w C (e n) (e (n+1)) (e b) (e (b+1)) j) : j ≤ s := by
  by_contra! bad
  have cmp : ForkAt w C (e b) (e (b+1)) (e i) (e (i+1)) s := by
    refine ⟨h.step _,h.step _,main.nn,by have := act.before; omega,main.before,?_,
      (act.common _ main.nn bad).symm.trans main.high,main.low⟩
    intro x l r
    exact (act.common _ l (r.trans bad)).symm.trans (main.common _ l r)
  obtain ⟨m,g,eq⟩ := pick
  have f := h.moveFork act (x:=m) (y:=b) eq.symm rfl
  obtain ⟨p,u,r,q,win,tag,_⟩ := g.unique _ _ f (h.forkPrice cmp).le
  have := win.pay.shift
  have := forkUnique (h.moveFork win.fork eq tag) main
  omega
lemma pickedOne (pr : Preferred w C e z) (ne : y ≠ z)
    (u : Follower (weight e) (price w C e B) t y) :
    Selection w C e B 1 t t y := by
  let a (i : ℕ) := if i = 0 then t else y
  have pair : Often (weight e) a 2 := by
    intro k
    obtain ⟨i,l,x,r⟩ := u.seen k
    refine ⟨_,l,?_⟩
    intro j z
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · exact x
    exact r
  have best : Cheapest (weight e) (price w C e B) a 1 := by
    intro c seen
    apply u.least c
    intro k
    obtain ⟨i,l,x,r⟩ := seen k
    exact ⟨i,l,x 0 (by decide),r⟩
  obtain ⟨_,_,g⟩ := h.chooseWord pair best 0
  apply h.bySlot pr g (show a 1 ≠ z from ne)
  intro j p s f q r d
  have := g.fit _ _ _ _ _ _ d
  have := d.pos
  have := d.small
  have sq : q = 1 := by omega
  have sr : r = 1 := by omega
  subst q r
  exact g.oneSlot (by decide) rfl
lemma clipEnd (d : F3Trace.Window w C e n j p s u B q 1)
    (bound : ∀ b k, ForkAt w C (e n) (e (n+1)) (e b) (e (b+1)) k → k ≤ s) :
    CheapEnd w A C S e (weight e n) := by
  intro i b k x eq f last
  have le := bound b k (h.moveFork f eq rfl)
  have l := h.moveFork d.fork (x:=i) (y:=n-q) eq.symm rfl
  have sm := h.higher d
  rw [←eq] at sm
  obtain ⟨y,t,c,a⟩ := h.layout.split (h.step (n-q)) (h.step i)
    (h.late _) (h.late _) (h.less sm) l.common.flip
  have last' : y ≤ x := by
    by_contra! bad
    have := last.last _ bad a
    have := h.layout.best.right.pos
    omega
  omega

theorem clipFloor (row : BaseRow w C e B M z m)
    (win : F3Trace.Window w C e n j p s u B q 1)
    (tag : weight e i = z) (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (key : Key w C e B z (weight e (n-q)) b) (kb : b < z) (lowerY : weight e n < z)
    (best : (∃ a, Key w C e B z a (weight e n)) ∨
      Follower (weight e) (price w C e B) (weight e (n-q)) (weight e n)) :
    z ≤ weight e (second n q) := by
  have proper : CheapEnd w A C S e (weight e n) := by
    apply h.clipEnd win
    intro c k act
    rcases best with ⟨a,d⟩|follow
    · obtain ⟨i',tag',p'⟩ := h.keyedSplit d row.toPreferred act
      have := forkUnique (h.moveFork p' (x:=n) (y:=i) rfl (tag'.trans tag.symm)) fo
      have := win.pay.shift
      omega
    exact h.selectedBound (h.pickedOne row.toPreferred lowerY.ne follow) win.fork act
  obtain ⟨f,tape⟩ := h.tape
  obtain ⟨O,gate⟩ := tape.gate_exists
  exact le_of_not_gt fun bad => tape.joint_dead row (Or.inr proper) win tag fo key kb lowerY gate
    bad (tape.partial_k gate win)
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b i m n q r t y z : ℕ}
private def SameSecond (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z m : ℕ) :=
  ∀ n j p s f q, F3Trace.Window w C e n j p s f B q 1 →
    weight e n = m → weight e (second n q) = z

private def SameSecondSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z m : ℕ) : Prop :=
  ∀ n j p s f q, F3Trace.WindowSpec w C e n j p s f B q 1 →
    weight e n = m → weight e (second n q) = z

lemma SameSecond.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z m : ℕ) :
    SameSecond w C e B z m ↔ SameSecondSpec w C e B z m := by
  unfold SameSecond SameSecondSpec
  simp only [← F3Trace.Window.iff_spec]

end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b i m n q r t y z : ℕ}

private structure LastPair (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop
    extends FinalPair w C e B M z m where
  lt : z < m
  block : ∀ n j p s f q, F3Trace.Window w C e n j p s f B q 0 →
    weight e (n - q) = m → False
  coupled : ∀ n j p s f q i b, F3Trace.Window w C e n j p s f B q 1 →
    weight e i = z → ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j →
    Key w C e B z (weight e (n - q)) b → b < z → weight e n < z →
    weight e (second n q) = z ∧ SameSecond w C e B z m

private def LastPairSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop :=
  (FinalPairSpec w C e B M z m) ∧
  (z < m) ∧
  (∀ n j p s f q, F3Trace.WindowSpec w C e n j p s f B q 0 →
    weight e (n - q) = m → False) ∧
  (∀ n j p s f q i b, F3Trace.WindowSpec w C e n j p s f B q 1 →
    weight e i = z → ForkAtSpec w C (e n) (e (n + 1)) (e i) (e (i + 1)) j →
    KeySpec w C e B z (weight e (n - q)) b → b < z → weight e n < z →
    weight e (second n q) = z ∧ SameSecondSpec w C e B z m)

lemma LastPair.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) :
    LastPair w C e B M z m ↔ LastPairSpec w C e B M z m := by
  unfold LastPairSpec
  simp only [← FinalPair.iff_spec, ← F3Trace.Window.iff_spec, ← ForkAt.iff_spec, ← Key.iff_spec,
    ← SameSecond.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩,
    fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩

end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x g : ℕ → ℕ} {s : ℕ → Place} {a b i k m n q t y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem noLastPair
    (escape : LastPair w C e B M z m → ∃ t, Irr (weight e) z t)
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : FirstRise w C e B M z m m) (row : LastPair w C e B M z m) : False := by
  obtain ⟨t,irr⟩ := escape row
  obtain ⟨y,f,rfl|pay⟩ := h.firstFollower d.row.toPreferred irr.1.1
  · exact irr.2 f.seen
  rcases lt_or_gt_of_ne (h.first_le pay).2.2 with lt|gt
  · exact blockJump _ _ d (h.jumpLow d irr f pay lt)
  obtain ⟨i,_,_,hit⟩ := f.seen 0
  have eq := hit.symm.trans (row.above _ (lt_of_lt_of_eq gt hit.symm))
  exact h.noEarlyPay pay irr.1.2 (by rw [eq]; exact d.pick.late)
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n t u v y z : ℕ}

private structure EndRise (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop
    extends FirstRise w C e B M z m m where
  block : ¬ Triple (weight e) z z m
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma entryLow (d : EndRise w C e B M z m) (e' : DoubleExit (weight e) z m i n) :
    ∃ k, Reg (weight e) z k ∧ CurlingWords.Pair (weight e) k m := by
  have := e'.len
  have tr := d.row.triple (i + (n - 2))
  rw [show i + (n - 2) + 1 = i + (n - 1) by omega,
    show i + (n - 2) + 2 = i + n by omega,e'.top] at tr
  have hi := e'.small (n - 2) (by omega)
  have lo : weight e (i + (n - 1)) < z := by
    refine lt_of_le_of_ne (e'.small _ (by omega)) ?_
    intro hit
    rw [hit] at tr
    rcases hi.eq_or_lt with eq|lt
    · rw [eq] at tr
      exact d.block tr
    exact h.beforeLast d.toFirstRise tr lt
  have pair : CurlingWords.Pair (weight e) (weight e (i + (n - 1))) m :=
    (threeOften tr).pair (i := 1) (by decide)
  have seen := d.row.present (i + (n - 1))
  refine ⟨_,⟨⟨seen,lo⟩,?_⟩,pair⟩
  obtain ⟨b,f,rfl|p⟩ := h.firstFollower d.row.toPreferred seen
  · exact f.seen
  exact False.elim ((h.dearJump d.toFirstRise p lo).not_ge (f.least _ pair))
lemma alternateKey (d : FirstRise w C e B M z m m)
    (g : Chosen w C e B x a 6) (o : Often (weight e) x 7)
    (one : x 1 = m) (two : x 2 = z) (three : x 3 = m) (four : x 4 = z) (five : x 5 = m) :
    Key w C e B z (x 0) (x 6) := by
  have := d.lt
  have high : weight e (a + 6) ≠ z := by
    rw [g.text _ le_rfl]
    intro eq
    exact h.stopSix o (by omega) (by omega) (by omega) (by omega)
  refine ⟨a + 6,⟨high,d.row.sample,g.offers,?_,h.preferredFork d.row.toPreferred high⟩,
    g.text _ le_rfl⟩
  intro j p s f q r win
  have := win.pos
  have := win.small
  have := g.fit _ _ _ _ _ _ win
  rcases show q = 1 ∨ q = 2 ∨ q = 3 by omega with rfl|rfl|rfl
  · rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have bad : x 4 = x 5 := (h.localFull g win).2.1
      omega
    have bad : x 5 < x 4 := (h.localPart g win).2.2 (by decide)
    omega
  · rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · rw [show a + 6 - 2 = a + 4 by omega,show a + 6 - 3 * 2 = a + 0 by omega]
      exact ⟨rfl,(g.text 4 (by decide)).trans four,g.text 0 (by decide)⟩
    have bad : x 5 < x 1 := (h.chosenPaid g win (by decide)).partialSource rfl (by decide)
    omega
  have bad : x 1 = x 4 := (h.chosenTest g win (by decide)).copies 1 (by omega) (by decide)
  omega

theorem keyAfterMax (d : FirstRise w C e B M z m m)
    (p : CurlingWords.Pair (weight e) k m) (lo : k < z) :
    ∃ b, CurlingWords.Pair (weight e) m b ∧ Key w C e B z k b := by
  obtain ⟨x,o,c,least⟩ := (twoOften p).walk h.finite (price w C e B) (k := 7) (by decide)
  have h0 : x 0 = k := c 0 (by decide)
  have h1 : x 1 = m := c 1 (by decide)
  have := d.lt
  obtain ⟨_,_,g2⟩ := h.chooseWord (o.shortenWord (k := 3) (by decide)) (least 2 le_rfl (by decide)) 0
  have h2 := h.localBase d.row.toPreferred g2 g2.twoLocal
    (show x 0 ≠ x 1 by omega) (show z < x 1 by omega)
  obtain ⟨_,_,g3⟩ := h.chooseWord (o.shortenWord (k := 4) (by decide)) (least 3 (by decide) (by decide)) 0
  have h3 := h.nextUp d g3 (h.threeLocal g3 (by omega)) (by decide) (show z < x 1 by omega) h2
  obtain ⟨_,_,g4⟩ := h.chooseWord (o.shortenWord (k := 5) (by decide)) (least 4 (by decide) (by decide)) 0
  have h4 := h.localBase d.row.toPreferred g4 (h.fourLocal g4 (by omega))
    (show x 2 ≠ x 3 by omega) (show z < x 3 by omega)
  obtain ⟨u,_,g5⟩ := h.chooseWord (o.shortenWord (k := 6) (by decide)) (least 5 (by decide) (by decide)) 0
  have loc : LocalOnly w C e B (u + 5) := by
    intro _ _ _ _ q r win
    have := win.pos
    by_contra ne
    obtain ⟨rfl,rfl⟩ := h.fiveLong g5 (by omega) (by omega) win (by omega)
    have bad : x 4 < x 0 := (h.chosenPaid g5 win (by decide)).partialSource rfl (by decide)
    omega
  have h5 := h.nextUp d g5 loc (by decide) (show z < x 3 by omega) h4
  obtain ⟨_,_,g⟩ := h.chooseWord o (least 6 (by decide) (by decide)) 0
  have key := h.alternateKey d g o h1 h2 h3 h4 h5
  rw [h0] at key
  refine ⟨x 6,?_,key⟩
  rw [← h5]
  exact o.pair (i := 5) (by decide)
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b c i k m n t u v y z : ℕ}

private structure HighJump (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z m t y : ℕ) : Prop where
  irr : Irr (weight e) z t
  choice : Follower (weight e) (price w C e B) t y
  pay : FirstPay w C e B z t y
  high : z < y
  low : y < m

private def HighJumpSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z m t y : ℕ) : Prop :=
  (Irr (weight e) z t) ∧
  (FollowerSpec (weight e) (costOf w C e B) t y) ∧
  (FirstPaySpec w C e B z t y) ∧
  (z < y) ∧
  (y < m)

lemma HighJump.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z m t y : ℕ) :
    HighJump w C e B z m t y ↔ HighJumpSpec w C e B z m t y := by
  unfold HighJumpSpec
  simp only [← Follower.iff_spec, ← costOf_eq, ← FirstPay.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩,
    fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma firstMiddle (d : FirstRise w C e B M z m m) (low : t < z)
    (p : FirstPay w C e B z t y) : y < m := by
  obtain ⟨i,_,_,_,_,_,_,hit,_⟩ := p.pay
  refine lt_of_le_of_ne (hit.ge.trans (d.row.top _)) ?_
  intro eq
  exact h.noEarlyPay p low (by rw [eq]; exact d.pick.late)
lemma highJump
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : FirstRise w C e B M z m m) (irr : Irr (weight e) z t) :
    ∃ y, HighJump w C e B z m t y := by
  obtain ⟨y,f,rfl|p⟩ := h.firstFollower d.row.toPreferred irr.1.1
  · exact False.elim (irr.2 f.seen)
  rcases lt_or_gt_of_ne (h.first_le p).2.2 with lt|gt
  · exact False.elim (blockJump _ _ d (h.jumpLow d irr f p lt))
  exact ⟨y,irr,f,p,gt,h.firstMiddle d irr.1.2 p⟩
lemma riseAfterMax (d : FirstRise w C e B M z m m)
    (p : CurlingWords.Pair (weight e) m b) (lt : b < z) :
    ∃ c, StartRise (weight e) m b c ∧ b < c ∧ c < m := by
  obtain ⟨x,i,o,l,r,g⟩ := h.pickPair p
  have := d.lt
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rw [l,r] at tr
  have test : b < x 2 ∧ x 2 < m := by
    by_cases eq : x 2 = z
    · omega
    have pay := (h.afterPair d.row.toPreferred g (by omega) eq).1
    rw [r] at pay
    exact ⟨(h.first_le pay).2.1,h.firstMiddle d lt pay⟩
  exact ⟨x 2,startPair d.row tr test.1 test.2,test⟩
lemma maxExit (d : FirstRise w C e B M z m m) (p : Triple (weight e) m z b)
    (pay : Selection w C e B 0 m t b) : b ≠ z ∧ b < m := by
  obtain ⟨i,_,i0,i1,i2⟩ := p 0
  refine ⟨?_,lt_of_le_of_ne (i2.ge.trans (d.row.top _)) ?_⟩
  · intro eq
    have bad := h.ordered i 1 (by decide) (by
      intro j lo hi
      rw [show j = 1 by omega]
      exact i1.trans (i2.trans eq).symm)
    have := d.lt
    omega
  intro eq
  have := h.selectPrice pay
  rw [eq] at this
  exact lt_irrefl _ this
lemma jumpHead (d : FirstRise w C e B M z m m) (jump : HighJump w C e B z m t y)
    (tr : Triple (weight e) m z t) : StartRise (weight e) m z t := by
  obtain ⟨x,i,o,h0,h1,h2,c⟩ := h.pickTriple tr
  have small := jump.irr.1.2
  have := d.lt
  have loc := h.threeLocal c (by omega)
  have h3 := h.repeatFollower jump.choice jump.pay c o (by decide) h2
    (fun _ _ _ _ _ _ win => h.onlyClip c loc (show x 1 ≠ x 2 by omega) win)
  have word : Four (weight e) m z t y := by
    intro N
    obtain ⟨j,l,g⟩ := o N
    exact ⟨j,l,(g 0 (by decide)).trans h0,(g 1 (by decide)).trans h1,
      (g 2 (by decide)).trans h2,(g 3 (by decide)).trans h3⟩
  exact startThree d.row word d.lt jump.high.ne (small.trans jump.high) jump.low
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma high_cost {n' j' p' s' u' q'} (row : FinalPair w C e B M z m)
    (x : F3Trace.Window w C e n j p s u B q 1) (a : weight e n = m)
    (y : F3Trace.Window w C e n' j' p' s' u' B q' 1) (b : weight e n' = m) :
    u-(e n-p+s) = u'-(e n'-p'+s') := by
  have l := (row.clip _ _ _ x.fork a).1
  have r := (row.clip _ _ _ y.fork b).1
  have f := forkUnique (h.moveFork x.fork (a.trans b.symm) (l.trans r.symm)) y.fork
  have len := ((h.literal _ _).mpr (l.trans r.symm)).1
  rw [x.back,←x.next,y.back,←y.next] at len
  omega
lemma second_bound (row : FinalPair w C e B M z m)
    (x : F3Trace.Window w C e n j p s u B q 1) : weight e (second n q) ≤ z := by
  by_contra! bad
  have := row.above _ bad
  have := h.secondLt x (u:=n+1-3*q) (by have := x.fits; omega)
  have := row.top (n+1-3*q)
  omega

theorem clipSecond (row : FinalPair w C e B M z m) (up : FirstPay w C e B z z m)
    (win : F3Trace.Window w C e n j p s u B q 1)
    (tag : weight e i = z) (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (key : Key w C e B z (weight e (n-q)) b) (kb : b < z) (lowerY : weight e n < z) :
    weight e (second n q) = z ∧
    ∀ n' j' p' s' u' q', F3Trace.Window w C e n' j' p' s' u' B q' 1 →
      weight e n' = m → weight e (second n' q') = z := by
  obtain ⟨f,hf⟩ := h.tape
  obtain ⟨O,gate⟩ := hf.gate_exists
  have cut (r : ℕ) (big : z < weight e r) : InitialList w A C S z (weight e r) := by
    rw [row.above _ big]
    exact (h.rise_pay up).per
  have ban {a : ℕ} := hf.joint_dead (a:=a) row.toBaseRow (Or.inl cut) win tag fo key kb lowerY gate
  have eq := le_antisymm (h.second_bound row win)
    (le_of_not_gt fun bad => ban bad (hf.partial_k gate win))
  refine ⟨eq,?_⟩
  intro n' j' p' s' u' q' y b'
  obtain ⟨a,i₀,p₀,s₀,u₀,x,l,r,_⟩ := up.pay
  have cost := h.high_cost row x r y b'
  have sx := hf.partial_k gate x
  have sw := hf.partial_k gate win
  rw [eq] at sw
  rw [show second a 1 = a-1 by rfl,l] at sx
  have gap := hf.suffix_unique sw sx
  refine le_antisymm (h.second_bound row y) (le_of_not_gt ?_)
  intro low
  apply ban low
  rw [gap,cost]
  exact hf.partial_k gate y
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
lemma Stream.repoint (h : Stream w A C R S B M L e) (lt : weight e i < weight e n)
    (eq : weight e i = weight e a) (v : Restored w (e (i+1)) (e (n+1)) k) :
    Restored w (e (a+1)) (e (n+1)) k := by
  have other := lt_of_eq_of_lt eq.symm lt
  obtain ⟨cp,low⟩ := h.transport lt other eq v
  refine ⟨v.pos,cp,low,?_⟩
  intro d high tail
  have short : d < e (a+1)-e a+C.len := by
    by_contra! bad
    have := (h.step a).span h.layout.best.right
    have := h.layout.best.right.pos
    have := h.less other
    have g := (h.step a).start.copy tail (by omega) (by omega)
    have := (h.step n).first _ (by omega) g
    omega
  have changeA := h.layout.transferShort (h.step a) (h.step i) (h.late _) (h.late _)
    ((h.literal _ _).mpr eq.symm).1 short.le
  exact v.maximal d high (changeA.flip.trans tail)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma fullK (gate : Gate w C f O) (d : SplitAt w C e m z n i b j)
    (seen : CurlingWords.Present (weight e) z) :
    SuffixAt w f O (incoming w A C S z) (S.span+((m:ℤ)-j-(z:ℤ))) := by
  obtain ⟨c,lo,tag⟩ := seen 1
  have lt : weight e c < weight e b := lt_of_eq_of_lt (tag.trans d.source.symm) d.lt
  have rest := h.repoint d.lt (d.source.trans tag.symm) d.offset
  have top := h.above lt rest
  have := h.layout.best.left.pos
  obtain ⟨a,u⟩ := h.enter (show 0 < c from lo)
  obtain ⟨v,y,gap,lab⟩ := h.prior lt
  have size := (h.visit c).1.later
  have cross := h.cross_pos u
  have base := (h.val b).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) d.base)
  have src := (h.val c).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) tag)
  have p := cut_suffix rest (d:=e (c+1)-(e c+S.span)) (by omega) (by omega)
  rw [show e (c+1)-(e (c+1)-(e c+S.span)) = f (a+1) by omega,
    show e (b+1)-(e (c+1)-(e c+S.span)) = f (v+1) by omega,
    show e (b+1)-e b-j-(e (c+1)-(e c+S.span)) = S.span+((m:ℤ)-j-(z:ℤ)) by omega] at p
  rw [tag] at lab
  have ne := h.no_self_gate gate y
  exact ⟨fun eq => ne (lab.trans eq.symm),a,v,h.gate_label gate u,lab,p⟩
lemma next_len (d : SplitAt w C e m z n i b j)
    (eq : countOf w A C S m = countOf w A C S z+1) :
    (incoming w A C S z).1 = (m:ℤ)-z := by
  obtain ⟨a,y,gap,lab⟩ := h.prior d.lt
  rw [d.source] at lab
  have start : f a = e b+S.span := by
    have := h.count_val b
    have r := depth_step y
    have dep := (depth_eq h.layout.best.toBestPair.flip y.piece (h.visit i)).mpr gap
    rw [← h.count_val i,d.source] at dep
    rw [d.base] at this
    have diff := (depth_eq h.layout.best.toBestPair.flip y.span (h.visit b)).mp
      (by omega)
    omega
  have := litSize lab
  have := (h.val b).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) d.base)
  have := (h.val i).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) d.source)
  unfold incoming
  omega
lemma no_adjacent (gate : Gate w C f O) (d : SplitAt w C e m z n i b j)
    (seen : CurlingWords.Present (weight e) z)
    (eq : countOf w A C S m = countOf w A C S z+1)
    (p : SuffixAt w f O (incoming w A C S z) k) (large : (incoming w A C S z).1 < k) : False := by
  have := h.suffix_unique p (h.fullK gate d seen)
  have := h.next_len d eq
  have split : S.span ≤ j := by
    by_contra! bad
    have first := h.layout.firstText (h.step n).start (h.step b).start (h.late n) (h.late b)
      j d.fork.nn bad
    rw [d.fork.high,d.fork.low] at first
    omega
  omega
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
lemma Stream.no_more (h : Stream w A C R S B M L e) (r : RiseAt w A C S z (weight e b))
    (lt : weight e n < weight e b) (d : ForkAt w C (e n) (e (n+1)) (e b) (e (b+1)) j)
    (wide : countOf w A C S z+2 ≤ countOf w A C S (weight e b))
    (room : countOf w A C S (weight e b)-countOf w A C S z-1 < countOf w A C S (weight e n))
    (ag : ∀ i, i < countOf w A C S (weight e b)-countOf w A C S z-1 →
      token w A C S (weight e b) i = token w A C S (weight e n) i) : False := by
  let top := countOf w A C S (weight e b)
  let step := top-countOf w A C S (weight e n)
  let len := top-countOf w A C S z-1
  have sm := (h.count_lt _ _).mpr lt
  have := r.pos
  have other := h.count_pos n
  have cp : Agree (selfList w A C top) step len :=
    fun i l => (ag i l).trans (self_shift sm.le i)
  refine complete_exclusion (d:=top-countOf w A C S z) (N:=top-1)
    r.per (by unfold top; omega) (by unfold top; omega)
    (p:=step) (by unfold step top; omega) (by unfold step top; omega)
    cp (by unfold step len top; omega) (by unfold len top; omega) ?_ ?_
  · intro per
    rw [show top-1-step = countOf w A C S (weight e n)-1 by unfold step top; omega,
      show top-1-(top-countOf w A C S z) = countOf w A C S z-1 by unfold top; omega]
    exact h.rise_different r lt d per
  intro eq
  unfold len top at eq
  omega
lemma prefix_impossible (x : ReturnTo w A p s) (y : ReturnTo w A u j)
    (hard : HardEnd w A) (ne : literalStep w p s ≠ literalStep w u j)
    (pre : Block w w p u k) : p+k < s := by
  by_contra! bad
  have := x.span hard
  have := x.later
  have cp := x.hit.copy pre.tail (by omega) bad
  have end_ := y.first _ (by omega) cp
  have eq := y.prefix_free x hard (by omega) (fun i l r => pre.flip _ l (by omega))
  exact ne (literal_code.mpr ⟨eq.symm,fun i l r => pre _ l (by omega)⟩)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma first_low (gate : Gate w C f O) (pr : Preferred w C e z)
    (seen : Present (weight e) z) (big : 1 < countOf w A C S z) :
    ∃ k, BreakAt (token w A C S z 0) O k := by
  obtain ⟨c,a,tag,p,offer⟩ := h.latePass seen
  have gl := h.gate_label gate p.start
  obtain ⟨i,t,_,lab⟩ := gate
  have diff : letters w f (a+1) ≠ letters w f i := by
    rw [lab,←gl]
    exact h.middle p (by omega) (by omega)
  have r := h.layout.actual.fork h.layout.best.left (h.trace.step (a+1)) (h.trace.step i)
    (h.layout.start.trans (h.lateA _)) (h.layout.start.trans (h.lateA _))
    (fun eq => diff ((h.codingA.code _ _).mpr eq))
  obtain ⟨k,l|l⟩ := r
  · exact (h.min_first pr tag p offer (by omega) i (less_digits l)).elim
  refine ⟨k,?_⟩
  unfold token
  rw [← p.self 0 (by omega),←lab]
  exact BreakAt.ofFork l
lemma pass_depth (p : Passage w A C e f c a g) (l : a < i) (hi : i ≤ a+g)
    (eq : a+g+1-i = countOf w A C S (weight e b)) :
    e (c+1)-f i = (weight e b:ℤ)-S.span := by
  have u := (h.between p.start p.stop).2 i l hi
  have depth_ := (h.ends_left p.start p.stop l hi).trans (eq.trans (h.count_val b))
  have := (depth_eq h.layout.best.toBestPair.flip u (h.visit b)).mp depth_
  have := h.val b
  omega
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma carry_fork (p : Passage w A C e f i a g) (d : Passage w A C e f n b m)
    (small : t < g-1) (le : t < m)
    (cp : ∀ k, k < t → selfList w A C g k = selfList w A C m k)
    (no : letters w f (a+1+t) ≠ letters w f (b+1+t))
    (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (nn : f (a+1+t) ≤ e i+j) :
    BreakAt (letters w f (a+1+t)) (letters w f (b+1+t)) (e i+j-f (a+1+t)) := by
  have eq := (h.write_same (a:=a+1) (b:=b+1) t (by
    intro k l
    rw [p.self _ (by omega),d.self _ (by omega),cp _ l])).1
  rw [h.cross_pos p.start,h.cross_pos d.start] at eq
  have pre : Block w w (f (a+1+t)) (f (b+1+t)) (e i+j-f (a+1+t)) := by
    intro k l r
    have := (h.within p (i:=a+1+t) (by omega) (by omega)).1
    have u := fo.common.flip (f (a+1+t)-e i+k) (by omega) (by omega)
    rwa [show e i+(f (a+1+t)-e i+k) = f (a+1+t)+k by omega,
      show e n+(f (a+1+t)-e i+k) = f (b+1+t)+k by omega] at u
  refine break_lit (by omega)
    (prefix_impossible (h.trace.step _) (h.trace.step _) h.layout.best.left no pre)
    (prefix_impossible (h.trace.step _) (h.trace.step _) h.layout.best.left (Ne.symm no) pre.flip)
    ?_ ?_ pre
  · rw [show f (a+1+t)+(e i+j-f (a+1+t)) = e i+j by omega,fo.low]
  rw [show f (b+1+t)+(e i+j-f (a+1+t)) = e n+j by omega,fo.high]
lemma dif_step (p : Passage w A C e f i a (countOf w A C S (weight e i)))
    (d : Passage w A C e f n b (countOf w A C S (weight e n)))
    (r : RiseAt w A C S z (weight e i)) (lt : weight e n < weight e i)
    (fo : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (eq : countOf w A C S (weight e i) = t+countOf w A C S z+2)
    (le : t < countOf w A C S (weight e n))
    (cp : ∀ k, k < t → token w A C S (weight e i) k = token w A C S (weight e n) k) :
    letters w f (a+1+t) ≠ letters w f (b+1+t) := by
  intro same
  by_cases end_ : t+1 = countOf w A C S (weight e n)
  · have := h.cross_same d.stop p.start
    rw [←end_,show b+(t+1) = b+1+t by omega] at this
    exact h.middle p (by omega) (by omega) (same.trans this)
  apply h.no_more r lt fo (by omega) (by omega)
  intro k l
  rcases show k < t ∨ k = t by omega with small|sameK
  · exact cp _ small
  subst k
  rw [p.self _ (by omega),d.self _ (by omega)] at same
  exact same
lemma boundK (cp : SuffixAt w f O X k) : k < X.1+A.len := by
  obtain ⟨i,n,l,r,d⟩ := cp.proof
  have u := (h.limit_letters (i:=i) (n:=n) (by rw [l,r]; exact cp.ne) d.copy).2
  rwa [litSize r] at u
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma into_step (p : Passage w A C e f i a (countOf w A C S (weight e i)))
    (tag : weight e b = z)
    (eq : countOf w A C S (weight e i) = t+countOf w A C S z+2)
    (cost : SuffixAt w f O (incoming w A C S z)
      (S.span+((weight e i:ℤ)-j-(z:ℤ)))) :
    f (a+1+t) < e i+j ∧
    incoming w A C S z = letters w f (a+1+t+1) ∧
    S.span+((weight e i:ℤ)-j-(z:ℤ)) = f (a+1+t+1+1)-(e i+j) := by
  have hp : 0 < countOf w A C S z := by rw [←tag]; exact h.count_pos _
  have diff := h.pass_depth p (i:=a+1+t+1+1) (b:=b) (by omega) (by omega) (by rw [tag]; omega)
  rw [tag] at diff
  have := h.val i
  have inc : incoming w A C S z = letters w f (a+1+t+1) := by
    rw [show a+1+t+1 = a+1+(t+1) by omega,p.self _ (by omega),incoming_eq (z:=weight e i) (by omega),
      show countOf w A C S (weight e i)-countOf w A C S z-1 = t+1 by omega]
  have up := h.boundK cost
  rw [inc] at up
  change S.span+((weight e i:ℤ)-j-(z:ℤ)) < f (a+1+t+1+1)-f (a+1+t+1)+A.len at up
  have v := h.trace.step (a+1+t)
  have := h.layout.best.left.distance v.start v.hit v.later
  exact ⟨by omega,inc,by omega⟩
lemma turn_step (row : BaseRow w C e B M z m) (r : RiseAt w A C S z m)
    (d : SplitAt w C e m z n i b j) (lt : weight e n < m)
    (gate : Gate w C f O) (eq : countOf w A C S m = t+countOf w A C S z+2)
    (two : binary w A C X Y (countOf w A C S m)) :
    ∃ V k, (V = O ∨ V = X ∨ V = Y) ∧ BreakAt (token w A C S m t) V k ∧
      Charge w f A.len (token w A C S m t) (incoming w A C S z) O k 1 := by
  obtain ⟨c,a,mc,p,_⟩ := h.latePass row.maximum
  obtain ⟨u,v,nu,q,_⟩ := h.latePass (row.present n)
  have fo := h.moveFork d.fork nu.symm (d.base.trans mc.symm)
  have le : countOf w A C S (weight e n) < countOf w A C S m := by
    rw [←mc,h.count_lt,mc]; exact lt
  obtain ⟨room,same⟩ := h.key_agree d
  rw [show countOf w A C S m-countOf w A C S z-2 = t by omega] at room same
  have pos := r.pos
  have no : letters w f (a+1+t) ≠ letters w f (v+1+t) := by
    have p' := p
    have q' := q
    rw [←mc] at p' r eq same
    rw [←nu] at q' room same
    exact h.dif_step p' q' r (by rw [nu,mc]; exact lt) fo eq room same
  have zt := h.fullK gate d row.minimum
  have p' := p
  rw [←mc] at p' eq zt
  obtain ⟨nn,inc,origin⟩ := h.into_step p' d.source eq zt
  rw [mc] at eq zt origin
  have br := h.carry_fork p q (t:=t) (by omega) room same no fo nn.le
  rw [p.self _ (by omega)] at br
  refine ⟨_,_,?_,br,Or.inr ⟨rfl,?_⟩,?_⟩
  · by_cases ed : t+1 = countOf w A C S (weight e n)
    · left
      rw [show v+1+t = v+countOf w A C S (weight e n) by omega,h.gate_label gate q.stop]
    right
    rw [q.self _ (by omega)]
    exact two.take le.le _ (by omega)
  · unfold token
    rw [←p.self _ (by omega)]
    change f (a+1+t+1)-f (a+1+t)-(e c+j-f (a+1+t)) < A.len
    have u := h.boundK zt
    rw [inc,origin] at u
    change f (a+1+t+1+1)-(e c+j) < f (a+1+t+1+1)-f (a+1+t+1)+A.len at u
    omega
  have id : Amount (token w A C S m t) (incoming w A C S z) (e c+j-f (a+1+t)) 1 =
      S.span+((m:ℤ)-j-(z:ℤ)) := by
    unfold token
    rw [←p.self _ (by omega),inc,origin]
    change f (a+1+t+1)-f (a+1+t)-(e c+j-f (a+1+t))+(f (a+1+t+1+1)-f (a+1+t+1)) = _
    omega
  rwa [id]
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
lemma binary_of_two (all : TwoSelf w A C S m)
    (l : a < countOf w A C S m-1) (r : b < countOf w A C S m-1)
    (x : token w A C S m a = X) (y : token w A C S m b = Y) (ne : X ≠ Y) :
    binary w A C X Y (countOf w A C S m) := by
  obtain ⟨l₁,l₂,t⟩ := all
  have p := t _ l
  have q := t _ r
  unfold token at x y
  rw [x] at p
  rw [y] at q
  intro i h
  have := t _ h
  grind

private structure Turn (w : Line) (A C : Marker) (S : Row) (f : ℕ → ℤ)
    (z m t : ℕ) (O X Y : ℤ × Line) (j k : ℤ) : Prop where
  gate : Gate w C f O
  pos : 1 < countOf w A C S z
  size : countOf w A C S m = t+countOf w A C S z+2
  small : BreakAt X O k
  big : BreakAt O Y j
  two : binary w A C X Y (countOf w A C S m)
  first : token w A C S z 0 = X
  next : token w A C S m (countOf w A C S z-1) = Y
  lower : token w A C S m t = X
  upper : incoming w A C S z = Y
  co : SuffixAt w f O Y (O.1-j)
  bill : Charge w f A.len X Y O k 1
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma turn_bill {O' V : ℤ × Line} (hit : Known w f X) (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (v : Z = X ∨ Z = Y) (co : SuffixAt w f O O' (O.1-j))
    (br : V = O ∨ V = X ∨ V = Y) (cmp : BreakAt Z V d)
    (bill : Charge w f A.len Z O' O d 1) :
    Z = X ∧ Charge w f A.len X O' O k 1 := by
  have l := lo.chain hi
  rcases v with rfl|rfl
  · refine ⟨rfl,?_⟩
    rcases br with rfl|rfl|rfl
    · rwa [←cmp.unique lo]
    · exact (digit_ne cmp.less rfl).elim
    have same := cmp.unique l.2
    by_cases le : j ≤ k
    · have eq : d = j := by omega
      rw [eq] at bill
      exact (h.no_partial_high hit lo le co bill).elim
    rwa [← show d = k by omega]
  rcases br with rfl|rfl|rfl
  · exact (cmp.anti hi).elim
  · exact (cmp.anti l.2).elim
  exact (digit_ne cmp.less rfl).elim
lemma lower_triple (seen : ∃ i, weight e i = m)
    (pos : 1 < countOf w A C S z) (sz : countOf w A C S m = t+countOf w A C S z+2)
    (start : token w A C S z 0 = X) (low : token w A C S m t = X)
    (two : binary w A C X Y (countOf w A C S m)) :
    incoming w A C S z = Y := by
  rw [incoming_eq (z:=m) (by omega),
    show countOf w A C S m-countOf w A C S z-1 = t+1 by omega]
  refine (two _ (by omega)).resolve_left ?_
  intro bad
  unfold token at start low
  rw [self_shift (z:=countOf w A C S m) (by omega),
    show 0+(countOf w A C S m-countOf w A C S z) = t+2 by omega] at start
  obtain ⟨i,tag⟩ := seen
  have free := h.free i
  rw [tag] at free
  apply free t 1 (by decide) (by omega)
  intro i l r
  rcases show i = t ∨ i = t+1 by omega with rfl|rfl
  · exact low.trans bad.symm
  exact bad.trans start.symm
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma pay_in (gate : Gate w C f O) (d : FirstPay w C e B z z m) :
    ∃ j, BreakAt O (token w A C S m (countOf w A C S z-1)) j ∧
      SuffixAt w f O (incoming w A C S z) (O.1-j) := by
  obtain ⟨a,_,_,_,_,p,rfl,rfl,_⟩ := d.pay
  exact h.upper_split gate p
lemma make_turn (row : BaseRow w C e B M z m) (up : FirstPay w C e B z z m)
    (big : 1 < countOf w A C S z) (d : SplitAt w C e m z n i b s) (lt : weight e n < m) :
    ∃ t O X Y j k, Turn w A C S f z m t O X Y j k := by
  have r := h.rise_pay up
  obtain ⟨_,wide,all⟩ := (h.full_rise r d lt).resolve_left (lt_irrefl _)
  obtain ⟨O,gate⟩ := h.gate_exists
  obtain ⟨k,lo⟩ := h.first_low gate row.toPreferred row.minimum big
  obtain ⟨j,hi,co⟩ := h.pay_in gate up
  have hit : Known w f (token w A C S z 0) := by
    obtain ⟨u,tag⟩ := row.sample
    rw [←tag] at big ⊢
    exact h.knownA u _ (by omega)
  have same : token w A C S m 0 = token w A C S z 0 := by
    unfold token
    rw [self_shift r.lt.le]
    exact r.per _ (by omega)
  have x := binary_of_two all (by omega : 0 < countOf w A C S m-1)
    (by omega : countOf w A C S z-1 < countOf w A C S m-1) same rfl (digit_ne (lo.chain hi).2.less)
  obtain ⟨t,eq⟩ : ∃ t, countOf w A C S m = t+countOf w A C S z+2 :=
    ⟨countOf w A C S m-countOf w A C S z-2,by omega⟩
  obtain ⟨V,l,br,cmp,bill⟩ := h.turn_step row r d lt gate eq x
  obtain ⟨low,bill'⟩ := h.turn_bill hit lo hi (x t (by omega)) co br cmp bill
  have high := h.lower_triple row.maxSeen big eq rfl low x
  rw [high] at co bill'
  exact ⟨t,O,_,_,j,k,gate,big,eq,lo,hi,x,rfl,rfl,low,high,co,bill'⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
private def reattach (H : List ℕ) := H.take (H.length-1) ++ [2,0]
lemma endChecks :
    hasCube (reattach longA) = true ∧ hasCube (reattach longB) = true ∧
    canPay smallA [PJO,PJL] = false ∧ canPay smallB [PJO,PJL] = false := by
  decide +kernel
lemma codes_free (x : binary w A C X Y g) (free : NoCube (selfList w A C g) (g-1))
    (pos : 0 < t) (le : t+n ≤ g) :
    NoCube (fun i => digits w A C X g (t+i)) n := by
  intro a p lp f cp
  apply free (t+a-1) p lp (by omega)
  intro i l r
  have eq := cp (i+1-t) (by omega) (by omega)
  dsimp only at eq
  rw [show t+(i+1-t) = i+1 by omega,show t+(i+1-t+p) = i+p+1 by omega] at eq
  have le₁ : 0 < i+1 := by omega
  have le₂ : 0 < i+p+1 := by omega
  rcases digitAt (w:=w) (X:=X) (A:=A) (C:=C) le₁ (by omega : i+1 < g) with z|z
  · exact ((digitLow le₁ (by omega)).mp z).trans
      ((digitLow le₂ (by omega)).mp (eq.symm.trans z)).symm
  exact (digitHigh x le₁ (by omega) z).trans
    (digitHigh x le₂ (by omega) (eq.symm.trans z)).symm
namespace Turn
variable (r₀ : Turn w A C S f z m t O X Y j k)
include r₀
lemma different : X ≠ Y := digit_ne (r₀.small.chain r₀.big).2.less
lemma inc : token w A C S m (t+1) = Y := by
  have s := r₀.size
  have u := r₀.upper
  rw [incoming_eq (z:=m) (by omega),
    show countOf w A C S m-countOf w A C S z-1 = t+1 by omega] at u
  exact u
lemma attach (l : H.length = countOf w A C S z)
    (p : Occurs (digits w A C X (countOf w A C S z)) H) :
    Occurs (fun i => digits w A C X (countOf w A C S m) (t+1+i)) (reattach H) := by
  have s := r₀.size
  have lo := r₀.pos
  have size : (H.take (H.length-1)).length = H.length-1 := by rw [List.length_take]; omega
  have len : (reattach H).length = H.length+1 := by
    unfold reattach
    rw [List.length_append,size,show [2,0].length = 2 by rfl]
    omega
  constructor
  intro i e
  rw [len] at e ⊢
  by_cases lt : i < H.length-1
  · have eq := p.seek i (by omega)
    rw [l] at eq
    unfold reattach atRev
    rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt lt]
    refine eq.trans ?_
    rw [digitSuffix (n:=countOf w A C S m) (by omega) (by omega)]
    congr 1
    omega
  unfold reattach atRev
  rw [List.getElem?_append_right (by omega),size]
  rcases show i = H.length-1 ∨ i = H.length by omega with eq|eq
  · rw [show i-(H.length-1) = 0 by omega,show t+1+(H.length+1-1-i) = t+1+1 by omega]
    change 2 = _
    symm
    refine (digitAt (by omega) (by omega)).resolve_left ?_
    intro bad
    have tag := (digitLow (by omega) (by omega)).mp bad
    exact r₀.different (tag.symm.trans r₀.inc)
  rw [show i-(H.length-1) = 1 by omega,show t+1+(H.length+1-1-i) = t+1 by omega]
  change 0 = _
  symm
  apply (digitLow (by omega) (by omega)).mpr
  exact r₀.lower
lemma no_attach (free : NoCube (selfList w A C (countOf w A C S m)) (countOf w A C S m-1))
    (l : H.length = countOf w A C S z) (p : Occurs (digits w A C X (countOf w A C S z)) H)
    (yes : hasCube (reattach H) = true) : False := by
  have := r₀.size
  have := r₀.pos
  have bad := (r₀.attach l p).cube
    (codes_free r₀.two free (t:=t+1) (n:=H.length+1) (by omega) (by omega)) (by
      unfold reattach
      rw [List.length_append,List.length_take,show [2,0].length = 2 by rfl]
      omega)
  simp [yes] at bad
end Turn
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma length_ne (s : SuffixAt w f X Y d) (le : X.1 ≤ d) : X.1 ≠ Y.1 := by
  intro eq
  obtain ⟨i,n,l,r,z⟩ := s.proof
  have p := litSize l
  have q := litSize r
  apply s.ne
  refine l.symm.trans (Eq.trans ?_ r)
  apply (h.codingA.code i n).mpr
  refine ⟨by omega,Tail.block ?_⟩
  rw [show f i+(f (i+1)-f i) = f (i+1) by omega,show f n+(f (i+1)-f i) = f (n+1) by omega]
  exact z.copy.sub (by omega)
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma late_charge (lt : j < k) (p : Charge w f A.len X X O j 1)
    (b : Charge w f A.len X X Y k 1) : False := by
  have eq := h.triangle b.suffix.symm p.suffix.symm turn.bill.suffix.symm
    (by change X.1-k+X.1 < X.1-j+X.1; omega)
  change X.1-k+Y.1 = X.1-k+X.1 at eq
  have := turn.small.short
  exact h.length_ne b.suffix.symm (by change X.1 ≤ X.1-k+X.1; omega) (by omega)
lemma short_cover (lt : j < k) (cl : Classified w A C f X O Y j k g r false) :
    covered w f A.len X O Y k [PJO,PJL] := by
  intro b mem paid
  have got := cl.stop b mem paid
  have short : X.1-k < A.len := by rcases turn.bill.clip with c|c <;> omega
  rcases cl.first.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · change b ∈ [PJO,PJL,CLJ] at got
    simp only [List.mem_cons,List.not_mem_nil,or_false] at got
    rcases got with rfl|rfl|rfl
    · decide
    · decide
    have := (show Charge w f A.len X X Y k 0 from paid).clip
    omega
  change b ∈ [PJO,PJL,PLJ] at got
  simp only [List.mem_cons,List.not_mem_nil,or_false] at got
  rcases got with rfl|rfl|rfl
  · decide
  · decide
  exact (h.late_charge turn lt cl.first paid).elim
lemma short_block (lt : j < k) (cl : Classified w A C f X O Y j k g r false)
    (sup : Supported w f A.len X O Y j k (digits w A C X g) 1 g) : False := by
  have bad := cl.read.payment (F:=[PJO,PJL]) (by
    rw [cl.len]
    exact sup.gives le_rfl (h.short_cover turn lt cl) sup.stop)
  rcases cl.first.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact Bool.false_ne_true (endChecks.2.2.2.symm.trans bad)
  exact Bool.false_ne_true (endChecks.2.2.1.symm.trans bad)
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma turnKnown (row : BaseRow w C e B M z m) : Known w f X := by
  obtain ⟨i,tag⟩ := row.sample
  rw [←turn.first,←tag]
  exact h.knownA i 0 (by have p := turn.pos; rw [←tag] at p; omega)
lemma turnLow (row : BaseRow w C e B M z m)
    (sup : Supported w f A.len X O Y j k (digits w A C X (countOf w A C S z)) 1
      (countOf w A C S z)) :
    ∀ i, 0 < i → i < countOf w A C S z → digits w A C X (countOf w A C S z) i = 0 := by
  intro i pos lt
  refine (sup.mid i pos lt).resolve_right ?_
  intro high
  obtain ⟨cmp,_,r,u,cl⟩ := h.classify (h.turnKnown turn row) turn.small turn.big sup
    ⟨i,lt,high⟩ (Or.inr turn.co)
  cases u
  · exact h.short_block turn cmp cl sup
  obtain ⟨i,tag⟩ := row.maxSeen
  have free := h.free i
  rw [tag] at free
  apply turn.no_attach free cl.len cl.read
  rcases cl.first.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact endChecks.2.1
  exact endChecks.1
end ATape

lemma unary_step
    (low : ∀ i, 0 < i → i < g → v i = 0) (pos : 1 < g)
    (sup : Supported w f d X O Y j k v 1 g) (part : X.1-k < d) :
    g = 2 ∧ Charge w f d X X O k 1 := by
  have le : g ≤ 3 := by
    by_contra! bad
    apply sup.free 1 1 (by decide) (by omega)
    intro i l r
    exact (low i (by omega) (by omega)).trans (low (i+1) (by omega) (by omega)).symm
  obtain ⟨q,r,z,p⟩ := sup.stop
  have := z.pos
  have := z.size
  have one : r = 1 := by
    have ck := p.clip
    change (r = 0 ∧ d ≤ X.1-k) ∨ (r = 1 ∧ X.1-k < d) at ck
    omega
  subst r
  have eq : q = 1 := by omega
  subst q
  unfold settle code at p
  dsimp only at p
  rcases show g = 2 ∨ g = 3 by omega with rfl|rfl
  · norm_num [sup.first,low 1 (by decide) (by decide),symbol] at p
    exact ⟨rfl,p⟩
  norm_num [low 1 (by decide) (by decide),low 2 (by decide) (by decide),symbol] at p
  exact (p.suffix.ne rfl).elim
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma turnTwo (turn : Turn w A C S f z m t O X Y j k) (row : BaseRow w C e B M z m) :
    countOf w A C S z = 2 ∧ Charge w f A.len X X O k 1 := by
  have sup := h.read_preferred turn.gate (h.turnKnown turn row) turn.small turn.big
    row.toPreferred row.minimum (turn.two.take (by have := turn.size; omega))
  exact unary_step (h.turnLow turn row sup) turn.pos sup (by rcases turn.bill.clip with c|c <;> omega)
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma leastSelected (p : Passage w A C e f c a (countOf w A C S m))
    (tag : weight e c = m) (pick : Selection w C e B 1 (weight e b) z m)
    (main : ForkAt w C (e c) (e (c+1)) (e b) (e (b+1)) s)
    (lo : countOf w A C S (weight e b) < i) (hi : i ≤ countOf w A C S m) :
    Least (letters w f) digitLess (a+i) (a+i-a) := by
  apply h.least_after p (by omega) (by omega)
  intro n j cmp le
  have bound := h.selectedBound (by rwa [tag] : Selection w C e B 1 (weight e b) z (weight e c)) main cmp
  have lower := h.trace.strict.monotone (by omega : a+1 ≤ a+i)
  rw [h.cross_pos p.start] at lower
  have upper := (h.trace.strict.monotone (by omega : a+i ≤ a+countOf w A C S m)).trans_lt p.stop.1
  have bad := (h.read_return main.common main.before lower upper (by omega)
    (h.trace.step _).start).2.1
  rw [tag,h.ends_left p.start p.stop (by omega) (by omega)] at bad
  omega
lemma turnRead (turn : Turn w A C S f z m t O X Y j k)
    (rise : FirstRise w C e B M z m m) (two : countOf w A C S z = 2) :
    Supported w f A.len X O Y j k (digits w A C X (countOf w A C S m)) 3
      (countOf w A C S m) := by
  obtain ⟨c,a,tag,p,offer⟩ := h.latePass rise.row.maximum
  have := turn.size
  apply h.support (h.makeScript turn.gate turn.two p) p (by decide) (by omega)
    turn.gate (h.turnKnown turn rise.row) turn.small turn.big
  intro i l hi b d br
  obtain ⟨p',s,u,q,r,v⟩ := offer _ (by omega) b d br
  obtain ⟨n,_,_,_,_,win,cmp,targ,_⟩ := rise.pay.pay
  have main := h.moveFork win.fork (targ.trans tag.symm) rfl
  have least := h.leastSelected p tag (z:=z) (by rw [cmp]; exact rise.pick) main
    (by rw [cmp]; omega : countOf w A C S (weight e (n-1)) < i) hi
  have := h.internal p (by omega : a < a+i) (by omega) least v
  exact ⟨p',s,u,q,r,v,by omega⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma early_charge (lt : j < k) (p : Charge w f A.len X X O k 1)
    (b : Charge w f A.len X X Y j 1) : False := by
  have eq := h.triangle p.suffix.symm b.suffix.symm turn.bill.suffix
    (by change X.1-k+X.1 < X.1-j+X.1; omega)
  change X.1-k+Y.1 = X.1-k+X.1 at eq
  have := turn.small.short
  exact h.length_ne b.suffix.symm (by change X.1 ≤ X.1-j+X.1; omega) (by omega)
lemma complete_charge (p : Charge w f A.len X X O k 1)
    (b : Charge w f A.len X X Y j 0) : False := by
  have := turn.big.nn
  have := turn.small.short
  have eq := h.triangle b.suffix.symm p.suffix.symm turn.co.symm
    (by change X.1-j+0 < X.1-k+X.1; omega)
  change O.1-j = X.1-j+0 at eq
  have lim := h.gate_limit turn.gate p.suffix
  change X.1-k+X.1 < O.1 at lim
  omega
lemma turnRoute (p : Charge w f A.len X X O k 1) (sup : Supported w f A.len X O Y j k v 3 n) :
    Route v 3 n [CLO,PLO,PJL,PJO] [PLO,PJO,PJL,PLJ] := by
  refine ⟨sup.free,?_,sup.gives le_rfl ?_ sup.stop⟩
  · intro i l r
    rcases sup.mid i (by omega) r with z|z
    · exact Or.inl z
    obtain ⟨lt,pay⟩ := sup.high i l r z
    refine Or.inr ⟨z,sup.gives r.le ?_ pay⟩
    intro b mem paid
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (h.complete_charge turn p paid).elim
    · decide
    · exact (h.early_charge turn lt p paid).elim
    · decide
    decide
  intro b mem paid
  have eq : b.1 = 1 := by rcases p.clip with g|g <;> rcases paid.clip with t|t <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction
end ATape
set_option maxHeartbeats 700000 in
lemma turnCert : cert [CLO,PLO,PJL,PJO] [PLO,PJO,PJL,PLJ] [smallA] 8 [2,0,1] = true := by
  decide +kernel
lemma turnFour (p : Route v 3 n [CLO,PLO,PJL,PJO] [PLO,PJO,PJL,PLJ])
    (pos : 3 ≤ n) (a : v 0 = 1) (b : v 1 = 0) (c : v 2 = 2) : n = 4 := by
  have first : Occurs v [1] := by
    constructor
    intro i s
    have : i = 0 := by simp at s; omega
    subst i
    exact a.symm
  obtain ⟨H,mem,len,_⟩ := p.sound ((first.cons b).cons c) le_rfl pos turnCert
  rw [List.mem_singleton] at mem
  subst H
  exact len.symm
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma completeSplit (win : F3Trace.Window w C e n j p s u B q 0)
    (cmp : weight e (n-q) = m) (src : weight e (n-3*q) = z) :
    SplitAt w C e m z n (n-3*q) (n-q) s :=
  ⟨win.fork,src,cmp,h.completeLess win,
    win.completeFrom h.layout.actual h.good rfl (by have := win.fits; omega)⟩
lemma completeDifferent (row : BaseRow w C e B M z m)
    (win : F3Trace.Window w C e n j p s u B q 0)
    (cmp : weight e (n-q) = m) : weight e n < m ∧ weight e n ≠ z := by
  refine ⟨(row.top n).lt_of_ne ?_,row.least _ _ _ win.fork⟩
  intro eq
  have g := h.forkPrice win.fork
  rw [cmp,eq] at g
  exact lt_irrefl _ g
end Stream

lemma prefix_token (p : RiseAt w A C S z m) (l : i < countOf w A C S z-1) :
    token w A C S m i = token w A C S z i := by
  have := p.lt
  unfold token
  rw [self_shift (z:=countOf w A C S m) p.lt.le]
  exact p.per i (by omega)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma turnCount (rise : FirstRise w C e B M z m m) (two : countOf w A C S z = 2)
    (p : Charge w f A.len X X O k 1) : countOf w A C S m = 4 := by
  have sup := h.turnRead turn rise two
  have := turn.size
  apply turnFour (h.turnRoute turn p sup) (by omega) sup.first
  · apply (digitLow (by decide) (by omega)).mpr
    exact (prefix_token (h.rise_pay rise.pay) (by omega : 0 < countOf w A C S z-1)).trans turn.first
  refine (sup.mid 2 (by decide) (by omega)).resolve_left ?_
  intro bad
  have eq := (digitLow (by omega) (by omega)).mp bad
  have y := turn.next
  rw [two] at y
  exact turn.different (eq.symm.trans y)
lemma turnBan (seen : CurlingWords.Present (weight e) a)
    (d : SplitAt w C e y a n i b s) (eq : countOf w A C S y = countOf w A C S a+1)
    (start : token w A C S y 0 = X) (p : Charge w f A.len X X O k 1) : False := by
  have inc : incoming w A C S a = X := by
    rw [incoming_eq (z:=y) (by omega),show countOf w A C S y-countOf w A C S a-1 = 0 by omega]
    exact start
  apply h.no_adjacent turn.gate d seen eq (k:=Amount X X k 1)
  · rw [inc]
    exact p.suffix
  rw [inc]
  have := turn.small.short
  change X.1 < X.1-k+X.1
  omega
lemma turnMiddle (rise : FirstRise w C e B M z m m)
    (two : countOf w A C S z = 2) (four : countOf w A C S m = 4)
    (p : Charge w f A.len X X O k 1) (l : z < weight e a) (u : weight e a < m) : False := by
  have mid : countOf w A C S (weight e a) = 3 := by
    obtain ⟨i,eq⟩ := rise.row.sample
    obtain ⟨b,e'⟩ := rise.row.maxSeen
    have lo := h.count_lt i a
    have hi := h.count_lt a b
    rw [eq] at lo
    rw [e'] at hi
    omega
  obtain ⟨n,j',p',s,u',q,win,cmp,src⟩ := h.middlePay rise (rise.row.present a) l u
  exact h.turnBan turn (rise.row.present a) (h.completeSplit win cmp src) (by omega)
    ((prefix_token (h.rise_pay rise.pay) (by omega : 0 < countOf w A C S z-1)).trans turn.first) p
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (turn : Turn w A C S f z m t O X Y j k)
include turn
lemma turnLowBan (rise : FirstRise w C e B M z m m)
    (two : countOf w A C S z = 2) (four : countOf w A C S m = 4)
    (p : Charge w f A.len X X O k 1) (l : weight e a < z) : False := by
  have one : countOf w A C S (weight e a) = 1 := by
    obtain ⟨i,eq⟩ := rise.row.sample
    have lo := h.count_lt a i
    rw [eq] at lo
    have := h.count_pos a
    omega
  obtain ⟨y,fol,hit⟩ := h.firstFollower rise.row.toPreferred (rise.row.present a)
  rcases hit with rfl|pay
  · obtain ⟨_,_,n,key,_⟩ := h.regular rise.row.toPreferred l fol.seen
    obtain ⟨i,b,s,d⟩ := h.keyHit key
    exact h.turnBan turn (rise.row.present a) d (by omega) turn.first p
  obtain ⟨n,_,_,_,_,win,tag,rfl,_⟩ := pay.pay
  obtain ⟨d,br,_⟩ := h.upper_split turn.gate win
  rw [tag,one] at br
  have lt := h.count_lt (n-1) n
  have more := h.higher win
  rw [tag] at more lt
  have bound : z ≤ weight e n := by
    obtain ⟨i,eq⟩ := rise.row.sample
    have le := h.count_le i n
    rw [eq] at le
    omega
  have choice : weight e n = z ∨ weight e n = m := by
    rcases bound.eq_or_lt with eq|pos
    · exact Or.inl eq.symm
    rcases (rise.row.top n).eq_or_lt with eq|hi
    · exact Or.inr eq
    exact (h.turnMiddle turn rise two four p pos hi).elim
  have first : token w A C S (weight e n) 0 = X := by
    rcases choice with eq|eq <;> rw [eq]
    · exact turn.first
    exact (prefix_token (h.rise_pay rise.pay) (by omega : 0 < countOf w A C S z-1)).trans turn.first
  rw [show 1-1 = (0:ℕ) by decide,first] at br
  exact turn.small.anti br
end ATape

namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem noSource (rise : FirstRise w C e B M z m m) (big : 1 < countOf w A C S z)
    (win : F3Trace.Window w C e n j p s u B q 0) (cmp : weight e (n-q) = m)
    (src : weight e (n-3*q) = z) : False := by
  obtain ⟨lt,ne⟩ := h.completeDifferent rise.row win cmp
  obtain ⟨f,g⟩ := h.tape
  obtain ⟨_,_,_,_,_,_,turn⟩ := g.make_turn rise.row rise.pay big (h.completeSplit win cmp src) lt
  obtain ⟨two,pay⟩ := g.turnTwo turn rise.row
  have four := g.turnCount turn rise two pay
  rcases ne.lt_or_gt with l|l
  · exact g.turnLowBan turn rise two four pay l
  exact g.turnMiddle turn rise two four pay l lt
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem noFullHigh (row : FinalPair w C e B M z m) (up : FirstPay w C e B z z m)
    (win : F3Trace.Window w C e n j p s u B q 0)
    (cmp : weight e (n-q) = m) : False := by
  obtain ⟨lt,ne⟩ := h.completeDifferent row.toBaseRow win cmp
  have low : weight e n < z := ne.lt_or_gt.resolve_right fun hi => lt.ne (row.above n hi)
  have big : 1 < countOf w A C S z := by
    obtain ⟨i,rfl⟩ := row.sample
    exact lt_of_le_of_lt (h.count_pos n) ((h.count_lt n i).mpr low)
  have less := h.completeLess win
  rw [cmp] at less
  have src := (h.payment_rise (h.rise_pay up) row.sample win cmp lt).resolve_left
    (fun l => less.ne (row.above _ l))
  obtain ⟨v,rise⟩ := h.firstRise row.toBaseRow (h.payRise up).1
  obtain ⟨i,_,eq⟩ := rise.pick
  have vm : v = m := eq.symm.trans (row.above i (by rw [eq]; exact rise.lt))
  rw [vm] at rise
  exact h.noSource rise big win cmp src.1.symm
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i m n t z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma twoCount (row : BaseRow w C e B M z m) (lt : weight e i < z) :
    1 < countOf w A C S z := by
  obtain ⟨j,rfl⟩ := row.sample
  exact lt_of_le_of_lt (h.count_pos i) ((h.count_lt _ _).mpr lt)

theorem endRise (d : FirstRise w C e B M z m m) : EndRise w C e B M z m := by
  refine ⟨d,?_⟩
  intro tr
  have pair : CurlingWords.Pair (weight e) z z := (threeOften tr).pair (i := 0) (by decide)
  obtain ⟨a,lt,word⟩ := h.beforeDouble d.row pair
  obtain ⟨i,_,hit,_⟩ := word 0
  have big := h.twoCount d.row (i := i) (lt_of_eq_of_lt hit lt)
  obtain ⟨_,_,_,_,_,_,_,_,n,g,_⟩ := h.sixRise d tr d.lt
  obtain ⟨_,_,_,_,_,win,cmp,src⟩ := g.hit
  exact h.noSource d big win cmp src

theorem noFinal
    (escape : LastPair w C e B M z m → ∃ t, Irr (weight e) z t)
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : FirstRise w C e B M z m m)
    (top : ∀ i, z < weight e i → weight e i = m) : False := by
  have row := h.make_final d.row d.pay top
  apply h.noLastPair escape blockJump d
  refine ⟨row,d.lt,?_,?_⟩
  · intro n j p s f q win cmp
    exact h.noFullHigh row d.pay win cmp
  intro n j p s f q a b win tag fo key kb lo
  exact h.clipSecond row d.pay win tag fo key kb lo

theorem hasMiddle
    (escape : LastPair w C e B M z m → ∃ t, Irr (weight e) z t)
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : FirstRise w C e B M z m m) :
    ∃ a, Present (weight e) a ∧ z < a ∧ a < m := by
  by_contra bad
  apply h.noFinal escape blockJump d
  intro i lt
  exact (d.row.top i).eq_or_lt.resolve_right (fun small => bad ⟨_,d.row.present i,lt,small⟩)
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b c i k m n r t u y z : ℕ}

private structure Anchored (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z m : ℕ) : Prop where
  rise : FirstRise w C e B M z m m
  below : ∃ b c, b < z ∧ StartRise (weight e) m b c
  regular : ∀ t, Low (weight e) z t → Reg (weight e) z t
lemma Anchored.noStart (d : Anchored w C e B M z m)
    (h : Stream w A C R S B M L e) (p : StartRise (weight e) m z t) : False := by
  obtain ⟨_,_,lt,head⟩ := d.below
  exact lt.ne (h.startUnique head p).1
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma regularKey
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : FirstRise w C e B M z m m) (reg : Reg (weight e) z a)
    (key : Key w C e B z a b) : Reg (weight e) z b := by
  obtain ⟨u,low,word,g⟩ := h.regularLast d reg
  have eq := h.keyRight key g
  subst u
  refine ⟨low,?_⟩
  by_contra bad
  obtain ⟨_,p⟩ := h.afterKey d reg word ⟨low,bad⟩
  exact blockJump _ _ d p

theorem anchored
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : FirstRise w C e B M z m m)
    (reg : Reg (weight e) z a) : Anchored w C e B M z m := by
  obtain ⟨_,_,word,_⟩ := h.regularLast d reg
  have zz : CurlingWords.Pair (weight e) z z := by
    intro N
    obtain ⟨i,l,_,one,two,_⟩ := word N
    exact ⟨i + 1,by omega,one,two⟩
  obtain ⟨_,_,ex⟩ := h.doubleExit d.row d.lt zz
  obtain ⟨k,r,p⟩ := h.entryLow (h.endRise d) ex
  obtain ⟨b,post,key⟩ := h.keyAfterMax d p r.1.2
  have good := h.regularKey blockJump d r key
  obtain ⟨c,head,_⟩ := h.riseAfterMax d post good.1.2
  refine ⟨d,⟨b,c,good.1.2,head⟩,?_⟩
  intro t low
  refine ⟨low,?_⟩
  by_contra bad
  obtain ⟨y,jump⟩ := h.highJump blockJump d (t := t) ⟨low,bad⟩
  have l := low.2.trans jump.high
  have path := h.aboveFour d jump.choice.seen l.ne jump.high low.2.ne
  have raised := h.retainMiddle d.row ex path (l.trans jump.low) jump.high jump.low
  have arc := startPair d.row (fourStart raised) l jump.low
  have eq := (h.startUnique head arc).1
  exact bad (eq ▸ good.2)
lemma lowImages (d : Anchored w C e B M z m) (p : Present (weight e) r)
    (l : z < r) (u : r < m) :
    ∃ b, Low (weight e) z b ∧ Triple (weight e) m z b ∧ Selection w C e B 0 m r b := by
  obtain ⟨b,tr,sel⟩ := h.middleChoice d.rise p l u
  obtain ⟨ne,hi⟩ := h.maxExit d.rise tr sel
  refine ⟨b,⟨(threeOften tr).present (i := 2) (by decide),?_⟩,tr,sel⟩
  exact ne.lt_or_gt.resolve_right fun gt => d.noStart h (startPair d.rise.row tr gt hi)

theorem anchoredOrbit (d : Anchored w C e B M z m) (l : Low (weight e) z b) :
    ∃ g o k, Orbit w C e B g o z b k := by
  classical
  have next (a : ℕ) (ok : Low (weight e) z a) :
      ∃ y, Low (weight e) z y ∧ Key w C e B z a y := by
    obtain ⟨y,lo,_,key⟩ := h.regularLast d.rise (d.regular a ok)
    exact ⟨y,⟨lo,key⟩⟩
  choose! g hg using next
  have perm : Perm (Low (weight e) z) g z := by
    refine ⟨fun _ u => u.2,fun i u => (hg i u).1,?_⟩
    intro i j u v eq
    have key := (hg i u).2
    rw [eq] at key
    exact h.keyLeft key (hg j v).2
  obtain ⟨k,o,ring⟩ := perm.lap l
  refine ⟨g,o,k,ring,?_⟩
  intro i
  rw [ring.step]
  exact (hg _ (ring.stays i)).2
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {g o x : ℕ → ℕ} {a b i k m n r t u y z : ℕ}
lemma Orbit.previous (v : Orbit w C e B g o z b k) :
    Key w C e B z (o (k - 1)) b := by
  have hit := v.keys (k - 1)
  rwa [v.step,v.toRing.prev] at hit
lemma Orbit.smallLabel (v : Orbit w C e B g o z b k) (pos : 0 < i) :
    CurlingLaps.spelling o z m i ≤ z := by
  rw [spelling_pos _ _ _ pos]
  split
  · exact (v.stays _).2.le
  exact le_rfl
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma anchorOnto (d : Anchored w C e B M z m) (l : Low (weight e) z b) :
    ∃ a, Low (weight e) z a ∧ Key w C e B z a b := by
  obtain ⟨g,o,k,v⟩ := h.anchoredOrbit d l
  exact ⟨_,v.stays (k - 1),v.previous⟩
lemma firstAbove (d : Anchored w C e B M z m) (p : FirstPay w C e B z t y)
    (lt : t < z) : z < y ∧ y < m := by
  refine ⟨?_,h.firstMiddle d.rise lt p⟩
  rcases lt_or_gt_of_ne (h.first_le p).2.2 with low|gt
  · obtain ⟨n,_,_,_,_,win,rfl,rfl,_,tag,fo⟩ := p.pay
    obtain ⟨b,kb,_,key⟩ := h.regularLast d.rise
      (d.regular _ ⟨d.rise.row.present _,lt⟩)
    obtain ⟨a,_,toY⟩ := h.anchorOnto d ⟨d.rise.row.present _,low⟩
    have le := h.clipFloor d.rise.row win tag fo key kb.2 low (Or.inl ⟨a,toY⟩)
    exact False.elim (lt.not_ge (by simpa [second] using le))
  exact gt
lemma shiftRead (d : Anchored w C e B M z m) (v : Orbit w C e B g o z b k)
    (word : Often (weight e) x (n + 1)) (c : Chosen w C e B x a n)
    (loc : LocalOnly w C e B (a + n)) (lo : 3 ≤ n)
    (cp : ∀ i, i < n → x i = CurlingLaps.spelling o z m i) :
    x n = CurlingLaps.spelling o z m n := by
  have one : x 1 = z := cp 1 (by omega)
  have small (i : ℕ) (l : 0 < i) (hi : i < n) : x i ≤ z :=
    (cp i hi).le.trans (v.smallLabel l)
  rcases (v.shiftedStep m lo).predict with ⟨diff,eq⟩|⟨_,fst,snd,key⟩
  · rw [eq]
    by_contra ne
    rw [← cp _ (by omega),← cp _ (by omega)] at diff
    have only := fun j p u f q r win => h.onlyClip c loc diff (j := j) (p := p)
      (s := u) (f := f) (q := q) (r := r) win
    obtain ⟨_,_,_,_,_,_,win⟩ := h.windowAt d.rise.row.toPreferred c ne
    obtain ⟨rfl,rfl⟩ := only _ _ _ _ _ _ win
    have lt := ((h.localPart c win).2.2 (by omega)).trans_le (small _ (by omega) (by omega))
    obtain ⟨gt,hi⟩ := h.firstAbove d (h.fromOne d.rise.row.toPreferred c ne only) lt
    rcases show n = 3 ∨ n = 4 ∨ 5 ≤ n by omega with rfl|rfl|len
    · have four : Four (weight e) m z (x 2) (x 3) := by
        intro N
        obtain ⟨j,l,t⟩ := word N
        exact ⟨j,l,(t 0 (by decide)).trans (cp 0 (by decide)),
          (t 1 (by decide)).trans one,t 2 (by decide),t 3 (by decide)⟩
      exact d.noStart h (startThree d.rise.row four d.rise.lt gt.ne (lt.trans gt) hi)
    · exact lt.ne (cp 3 (by decide))
    have three : x 3 = z := cp 3 (by omega)
    have four : x 4 = z := cp 4 (by omega)
    exact hi.ne (h.crossesDouble d.rise.row word (i := 3) (by omega) (three.trans four.symm)
      (fun i l r => (small _ (by omega) r).trans_lt gt))
  have previous := h.afterDouble d.rise.row.toPreferred c loc lo
    ((cp _ (by omega)).trans fst) ((cp _ (by omega)).trans snd)
  rw [cp _ (by omega)] at previous
  exact h.keyRight previous key
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {g o x u : ℕ → ℕ} {a b i k m n q r t y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma firstChange (start : Often (weight e) u i) (fit : i ≤ k)
    (ban : ¬ Often (weight e) u k) :
    ∃ n x a, i ≤ n ∧ n < k ∧ Often (weight e) x (n + 1) ∧ Chosen w C e B x a n ∧
      (∀ j, j < n → x j = u j) ∧ x n ≠ u n := by
  obtain ⟨x,word,cp,cheap⟩ := start.walk h.finite (price w C e B) fit
  have ex : ∃ n, n < k ∧ x n ≠ u n := by
    by_contra! agree
    exact ban (word.change agree)
  obtain ⟨n,⟨hi,diff⟩,first⟩ := leastIndex _ ex
  have lo : i ≤ n := le_of_not_gt fun lt => diff (cp _ lt)
  have seen := word.shortenWord (k := n + 1) hi
  obtain ⟨a,_,c⟩ := h.chooseWord seen (cheap n lo hi) 0
  exact ⟨n,x,a,lo,hi,seen,c,fun j l => Classical.byContradiction
    fun bad => first j l ⟨l.trans hi,bad⟩,diff⟩
lemma shiftPosition (d : Anchored w C e B M z m) (v : Orbit w C e B g o z b k)
    (c : Chosen w C e B x a n) (hi : n < 9 * k)
    (cp : ∀ i, i < n → x i = CurlingLaps.spelling o z m i)
    (win : F3Trace.Window w C e (a + n) j p s f B q r) (long : 2 ≤ q) :
    q = 3 * k ∧ n + 1 = 9 * k ∧ r = 1 := by
  have paid := h.chosenTest c win long
  have test : Test (CurlingLaps.spelling o z m) n q r := by
    refine ⟨paid.tag,paid.long,paid.fits,?_⟩
    intro i l u
    rw [← cp i (by omega),← cp (i + q) u]
    exact paid.copies _ l u
  have shape := v.shifted d.rise.lt hi.le
  rcases test.shifted shape with ⟨bad,_⟩|⟨eq,l⟩
  · exact False.elim (d.rise.lt.not_ge (bad.le.trans shape.two.le))
  have := win.small
  omega
lemma shiftExit (d : Anchored w C e B M z m) (v : Orbit w C e B g o z b k)
    (tr : Triple (weight e) m z b) :
    ∃ n x a j p s f, n + 1 = 9 * k ∧ Often (weight e) x (n + 1) ∧
      Chosen w C e B x a n ∧ (∀ i, i < n → x i = CurlingLaps.spelling o z m i) ∧
      F3Trace.Window w C e (a + n) j p s f B (3 * k) 1 := by
  have start : Often (weight e) (CurlingLaps.spelling o z m) 3 := by
    intro N
    obtain ⟨i,l,one,two,three⟩ := tr N
    refine ⟨i,l,?_⟩
    intro j hj
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl
    · exact one
    · exact two
    exact three.trans v.start.symm
  have := v.pos
  obtain ⟨n,x,a,lo,hi,word,c,cp,diff⟩ := h.firstChange start
    (by omega : 3 ≤ 9 * k) (v.shiftedBan h d.rise.lt)
  have ex : ∃ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r ∧ 2 ≤ q := by
    by_contra bad
    apply diff
    refine h.shiftRead d v word c ?_ lo cp
    intro j p s f q r win
    have := win.pos
    by_contra ne
    exact bad ⟨j,p,s,f,q,r,win,by omega⟩
  obtain ⟨j,p,s,f,q,r,win,long⟩ := ex
  obtain ⟨eq,len,one⟩ := h.shiftPosition d v c hi cp win long
  subst q
  subst r
  exact ⟨n,x,a,j,p,s,f,len,word,c,cp,win⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords

private structure MiddleCase (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r a b y : ℕ) : Prop where
  rise : FirstRise w C e B M z m m
  lower : z < r
  upper : r < m
  present : Present (weight e) r
  unique : ∀ i, z < weight e i → weight e i < m → weight e i = r
  keys : ∀ u, Low (weight e) z u → ∃ d, Low (weight e) z d ∧ Key w C e B z u d
  onto : ∀ d, Low (weight e) z d → ∃ u, Low (weight e) z u ∧ Key w C e B z u d
  small : Low (weight e) z a
  minimum : ∀ u, Low (weight e) z u → a ≤ u
  target : Low (weight e) z b
  exit : Low (weight e) z y
  select : Selection w C e B 0 m r b
  key : Key w C e B z a b
  clip : ∃ n j p s f q, F3Trace.Window w C e n j p s f B q 1 ∧
    weight e (n - q) = a ∧ weight e (second n q) = z ∧ weight e n = y ∧
    ∃ i, weight e i = z ∧ ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j

private def MiddleCaseSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r a b y : ℕ) : Prop :=
  (FirstRiseSpec w C e B M z m m) ∧
  (z < r) ∧
  (r < m) ∧
  (Present (weight e) r) ∧
  (∀ i, z < weight e i → weight e i < m → weight e i = r) ∧
  (∀ u, Low (weight e) z u → ∃ d, Low (weight e) z d ∧ KeySpec w C e B z u d) ∧
  (∀ d, Low (weight e) z d → ∃ u, Low (weight e) z u ∧ KeySpec w C e B z u d) ∧
  (Low (weight e) z a) ∧
  (∀ u, Low (weight e) z u → a ≤ u) ∧
  (Low (weight e) z b) ∧
  (Low (weight e) z y) ∧
  (SelectionSpec w C e B 0 m r b) ∧
  (KeySpec w C e B z a b) ∧
  (∃ n j p s f q, F3Trace.WindowSpec w C e n j p s f B q 1 ∧
    weight e (n - q) = a ∧ weight e (second n q) = z ∧ weight e n = y ∧
    ∃ i, weight e i = z ∧ ForkAtSpec w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)

lemma MiddleCase.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r a b y : ℕ) :
    MiddleCase w C e B M z m r a b y ↔ MiddleCaseSpec w C e B M z m r a b y := by
  unfold MiddleCaseSpec
  simp only [← FirstRise.iff_spec, ← Key.iff_spec, ← Selection.iff_spec,
    ← F3Trace.Window.iff_spec, ← ForkAt.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩

end Isolated

namespace Isolated
open CurlingWords CurlingLaps
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {g o x : ℕ → ℕ} {a b i k m n q r t y z : ℕ}
private def PayAtZ (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z t y : ℕ) :=
  ∃ n j p s f q, F3Trace.Window w C e n j p s f B q 1 ∧
    weight e (n - q) = t ∧ weight e (second n q) = z ∧ weight e n = y ∧
    ∃ i, weight e i = z ∧ ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j
lemma PayAtZ.toClip (p : PayAtZ w C e B z t y) : ∃ q, ClipPay w C e B q z t y := by
  obtain ⟨n,j,p,s,f,q,win,l,_,r,fo⟩ := p
  exact ⟨q,n,j,p,s,f,win,l,r,fo⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
omit h in
lemma shiftLabels (v : Orbit w C e B g o z b k) (len : n + 1 = 9 * k)
    (c : Chosen w C e B x a n)
    (cp : ∀ i, i < n → x i = CurlingLaps.spelling o z m i) :
    weight e (a + n - 3 * k) = o (k - 1) ∧ weight e (second (a + n) (3 * k)) = z := by
  have := v.pos
  constructor
  · rw [show a + n - 3 * k = a + (n - 3 * k) by omega,c.text _ (by omega),cp _ (by omega),
      shiftLow _ _ _ (by omega) (by omega),show (n - 3 * k) / 3 = k - 1 + k by omega,v.turn]
  rw [second,if_neg (by omega : 3 * k ≠ 1),show a + n - 3 * k + 1 = a + 6 * k by omega,
    c.text _ (by omega),cp _ (by omega),shiftBase _ _ _ (by omega) (by omega)]

theorem shiftBill (d : Anchored w C e B M z m) (v : Orbit w C e B g o z b k)
    (tr : Triple (weight e) m z b) :
    ∃ y, Low (weight e) z y ∧ PayAtZ w C e B z (o (k - 1)) y := by
  obtain ⟨n,x,a,j,p,s,f,len,word,c,cp,win⟩ := h.shiftExit d v tr
  obtain ⟨cmp,sec⟩ := shiftLabels v len c cp
  have := v.pos
  have cheap := h.cheaper_high d.rise.row.toPreferred d.rise.pay
    (lt_of_eq_of_lt cmp (v.stays _).2)
  have diff : weight e (a + n) ≠ m := by
    intro eq
    have lt := h.forkPrice win.fork
    rw [eq] at lt
    exact cheap.not_ge lt.le
  have low : weight e (a + n) < z := by
    rcases lt_or_gt_of_ne (d.rise.row.least _ _ _ win.fork) with lt|gt
    · exact lt
    have three : x 3 = z := cp 3 (by omega)
    have four : x 4 = z := cp 4 (by omega)
    rw [c.text _ le_rfl] at gt diff
    apply False.elim
    apply diff
    apply h.crossesDouble d.rise.row word (i := 3) (by omega) (three.trans four.symm)
    intro i l r
    rw [cp _ r]
    exact (v.smallLabel (i := i) (m := m) (by omega)).trans_lt gt
  have small : Low (weight e) z (weight e (a + n)) := ⟨d.rise.row.present _,low⟩
  obtain ⟨_,_,key⟩ := h.anchorOnto d small
  obtain ⟨i,eq,fo⟩ := h.keyedSplit key d.rise.row.toPreferred win.fork
  exact ⟨_,small,a + n,s,p,s,f,3 * k,actualSplit win,cmp,sec,rfl,i,eq,fo⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b m r y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma selectSource (p : Selection w C e B 0 m a y)
    (p' : Selection w C e B 0 m b y) : a = b := by
  obtain ⟨n,g,eq⟩ := p
  obtain ⟨i,g',eq'⟩ := p'
  obtain ⟨_,_,_,_,q,win,cmp,src⟩ := g.hit
  obtain ⟨_,_,_,_,q',win',cmp',src'⟩ := g'.hit
  have u := h.completeSplit win cmp (show weight e (n - 3 * q) = a from src)
  have v := h.completeSplit win' cmp' (show weight e (i - 3 * q') = b from src')
  have base := u.base.trans v.base.symm
  have gap := ((h.literal _ _).mpr base).1
  have fork := h.moveFork u.fork (x := i) (y := i - q') (eq.trans eq'.symm) base
  have same := F3Trace.forkUnique fork v.fork
  rw [← u.source,← v.source]
  rcases lt_trichotomy (weight e (n - 3 * q)) (weight e (i - 3 * q')) with lt|yes|gt
  · have := h.separated u.lt lt v.lt u.offset v.offset
    omega
  · exact yes
  have := h.separated v.lt gt u.lt v.offset u.offset
  omega
lemma anchoredSelection (d : Anchored w C e B M z m)
    (p : Present (weight e) r) (l : z < r) (u : r < m) :
    ∃ a b y, Low (weight e) z a ∧ (∀ t, Low (weight e) z t → a ≤ t) ∧
      Low (weight e) z b ∧ Low (weight e) z y ∧ Selection w C e B 0 m r b ∧
      Key w C e B z a b ∧ PayAtZ w C e B z a y := by
  obtain ⟨b,lb,tr,sel⟩ := h.lowImages d p l u
  obtain ⟨g,o,k,v⟩ := h.anchoredOrbit d lb
  obtain ⟨y,ly,bill⟩ := h.shiftBill d v tr
  refine ⟨_,b,y,v.stays (k - 1),?_,lb,ly,sel,v.previous,bill⟩
  intro t lt
  obtain ⟨_,clip⟩ := bill.toClip
  obtain ⟨_,la,_,key⟩ := h.regularLast d.rise (d.regular t lt)
  exact h.clip_key clip ly.2 key la.2

theorem toMiddleCase
    (escape : LastPair w C e B M z m → ∃ t, Irr (weight e) z t)
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : Anchored w C e B M z m) :
    ∃ r a b y, MiddleCase w C e B M z m r a b y := by
  obtain ⟨r,p,l,u⟩ := h.hasMiddle escape blockJump d.rise
  obtain ⟨a,b,y,la,mn,lb,ly,sel,key,bill⟩ := h.anchoredSelection d p l u
  refine ⟨r,a,b,y,d.rise,l,u,p,?_,?_,fun _ => h.anchorOnto d,la,mn,lb,ly,sel,key,bill⟩
  · intro i lo hi
    obtain ⟨a',b',_,la',mn',_,_,sel',key',_⟩ :=
      h.anchoredSelection d (d.rise.row.present i) lo hi
    have aa := le_antisymm (mn _ la') (mn' _ la)
    subst a'
    have bb := h.keyRight key key'
    subst b'
    exact h.selectSource sel' sel
  intro t lt
  obtain ⟨c,lc,_,kc⟩ := h.regularLast d.rise (d.regular t lt)
  exact ⟨c,lc,kc⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i m r t y z : ℕ}

private structure Steep (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r b : ℕ) : Prop where
  rise : FirstRise w C e B M z m m
  present : Present (weight e) r
  lower : z < r
  upper : r < m
  unique : ∀ i, z < weight e i → weight e i < m → weight e i = r
  next : ∀ t, Low (weight e) z t → HighJump w C e B z m t r
  head : StartRise (weight e) m z b
  target : b = r ∨ Low (weight e) z b
  select : Selection w C e B 0 m r b

private def SteepSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r b : ℕ) : Prop :=
  (FirstRiseSpec w C e B M z m m) ∧
  (Present (weight e) r) ∧
  (z < r) ∧
  (r < m) ∧
  (∀ i, z < weight e i → weight e i < m → weight e i = r) ∧
  (∀ t, Low (weight e) z t → HighJumpSpec w C e B z m t r) ∧
  (StartRiseSpec (weight e) m z b) ∧
  (b = r ∨ Low (weight e) z b) ∧
  (SelectionSpec w C e B 0 m r b)

lemma Steep.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r b : ℕ) :
    Steep w C e B M z m r b ↔ SteepSpec w C e B M z m r b := by
  unfold SteepSpec
  simp only [← FirstRise.iff_spec, ← HighJump.iff_spec, ← StartRise.iff_spec,
    ← Selection.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma steepHead
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : FirstRise w C e B M z m m)
    (none : ∀ t, Low (weight e) z t → Irr (weight e) z t)
    (p : Present (weight e) r) (lo : z < r) (hi : r < m) :
    ∃ b, StartRise (weight e) m z b ∧ Present (weight e) b ∧ b ≠ z ∧ b < m ∧
      Selection w C e B 0 m r b := by
  obtain ⟨b,tr,sel⟩ := h.middleChoice d p lo hi
  obtain ⟨ne,top⟩ := h.maxExit d tr sel
  have seen : Present (weight e) b := (threeOften tr).present (i := 2) (by decide)
  refine ⟨b,?_,seen,ne,top,sel⟩
  rcases ne.lt_or_gt with lt|gt
  · obtain ⟨_,jump⟩ := h.highJump blockJump d (none b ⟨seen,lt⟩)
    exact h.jumpHead d jump tr
  exact startPair d.row tr gt top

theorem steepCase
    (escape : LastPair w C e B M z m → ∃ t, Irr (weight e) z t)
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (d : FirstRise w C e B M z m m)
    (none : ∀ t, Low (weight e) z t → Irr (weight e) z t) :
    ∃ r b, Steep w C e B M z m r b := by
  obtain ⟨r,p,lo,hi⟩ := h.hasMiddle escape blockJump d
  obtain ⟨b,head,seen,ne,top,sel⟩ := h.steepHead blockJump d none p lo hi
  have unique (i) (l : z < weight e i) (u : weight e i < m) : weight e i = r := by
    obtain ⟨c,head',_,_,_,sel'⟩ := h.steepHead blockJump d none (d.row.present i) l u
    have eq := (h.startUnique head head').2
    subst c
    exact h.selectSource sel' sel
  have middle {a} (s : Present (weight e) a) (l : z < a) (u : a < m) : a = r := by
    obtain ⟨i,_,rfl⟩ := s 0
    exact unique i l u
  refine ⟨r,b,d,p,lo,hi,unique,?_,head,?_,sel⟩
  · intro t lt
    obtain ⟨y,jump⟩ := h.highJump blockJump d (none t lt)
    have ps : Present (weight e) y := (twoOften jump.choice.seen).present (i := 1) (by decide)
    have eq := middle ps jump.high jump.low
    exact eq ▸ jump
  rcases ne.lt_or_gt with lt|gt
  · exact Or.inr ⟨seen,lt⟩
  exact Or.inl (middle seen gt top)
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem steepOnly
    (escape : LastPair w C e B M z m → ∃ t, Irr (weight e) z t)
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (blockMiddle : ∀ r a b y, MiddleCase w C e B M z m r a b y → False)
    (rise : FirstRise w C e B M z m m) :
    ∃ r b, Steep w C e B M z m r b := by
  apply h.steepCase escape blockJump rise
  intro t low
  refine ⟨low,?_⟩
  intro pair
  obtain ⟨_,_,_,_,d⟩ := h.toMiddleCase escape blockJump (h.anchored blockJump rise ⟨low,pair⟩)
  exact blockMiddle _ _ _ _ d
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {b m r z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem noLast
    (escape : LastPair w C e B M z m → ∃ t, Irr (weight e) z t)
    (blockJump : ∀ t y, FirstRise w C e B M z m m → JumpTo w C e B z t y → False)
    (blockMiddle : ∀ r a b y, MiddleCase w C e B M z m r a b y → False)
    (blockSteep : ∀ r b, Steep w C e B M z m r b → False)
    (d : FirstRise w C e B M z m m) : False := by
  obtain ⟨_,_,steep⟩ := h.steepOnly escape blockJump blockMiddle d
  exact blockSteep _ _ steep
end Stream
end Isolated

/-- A terminal pair must have an irregular lower label. -/
def H1 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z m : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.LastPairSpec w ⟨c,l⟩ e B M z m → ∃ t, Isolated.Irr (Isolated.weight e) z t

/-- A jump from an irregular lower label to a regular lower label is impossible. -/
def H2 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z m t y₀ : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.FirstRiseSpec w ⟨c,l⟩ e B M z m m →
    Isolated.JumpToSpec w ⟨c,l⟩ e B z t y₀ → False

/-- The intermediate configuration with a regular lower label is impossible. -/
def H3 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z m r a₀ b y₀ : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.MiddleCaseSpec w ⟨c,l⟩ e B M z m r a₀ b y₀ → False

/-- The steep configuration with no regular lower label is impossible. -/
def H4 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z m r b : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.SteepSpec w ⟨c,l⟩ e B M z m r b → False

theorem assemble (escape : H1) (blockJump : H2) (blockMiddle : H3) (blockSteep : H4) :
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z m : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.FirstRiseSpec w ⟨c,l⟩ e B M z m m → False := by
  intro w B M a k c l x y u v L e z m path hit
  let A : Marker := ⟨a,k⟩
  let C : Marker := ⟨c,l⟩
  let R : Row := ⟨w,k,x,y⟩
  let S : Row := ⟨w,l,u,v⟩
  have h := (Isolated.Stream.iff_spec w A C R S B M L e).mpr path
  have d := (Isolated.FirstRise.iff_spec w C e B M z m m).mpr hit
  refine h.noLast ?_ ?_ ?_ ?_ d
  · intro pair
    exact escape w B M a k c l x y u v L e z m path
      ((Isolated.LastPair.iff_spec w C e B M z m).mp pair)
  · intro t j rise jump
    exact blockJump w B M a k c l x y u v L e z m t j path
      ((Isolated.FirstRise.iff_spec w C e B M z m m).mp rise)
      ((Isolated.JumpTo.iff_spec w C e B z t j).mp jump)
  · intro r i b j mid
    exact blockMiddle w B M a k c l x y u v L e z m r i b j path
      ((Isolated.MiddleCase.iff_spec w C e B M z m r i b j).mp mid)
  intro r b steep
  exact blockSteep w B M a k c l x y u v L e z m r b path
    ((Isolated.Steep.iff_spec w C e B M z m r b).mp steep)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1.H2 := by
  exact assemble

end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1_H2_R1
