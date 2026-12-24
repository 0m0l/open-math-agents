import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R3_H2_R1
import Mathlib
-- Credit: @Qwert-ly

/-
Return rows for the curling number conjecture

At least one of the two directions prefers to switch markers.
-/

namespace OMA.CurlingR3H2R1H1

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
private def offset (x : Line) (a : ℤ) : Line := fun i => x (a+i)
lemma offset_pat : Pat (offset x t) a b p ↔ Pat x (t+a) (t+b) p := by
  constructor
  · intro h i lo hi
    have e := h (i-t) (by omega) (by omega)
    change x (t+(i-t)) = x (t+(i-t+p)) at e
    rwa [show t+(i-t) = i by omega,show t+(i-t+p) = i+p by omega] at e
  · intro h i lo hi
    change x (t+i) = x (t+(i+p))
    rw [← add_assoc]
    exact h (t+i) (by omega) (by omega)
lemma offset_cube : CuAt (offset x t) a p ↔ CuAt x (t+a) p := by
  unfold CuAt
  rw [offset_pat,show t+(a-3*p) = t+a-3*p by omega]
lemma offset_least : LeastCu (offset x t) a p ↔ LeastCu x (t+a) p := by
  simp only [LeastCu,offset_cube]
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
section LastGapBase
variable {x y : Line} {d Q B M p v a b t l k K r m u : ℤ}
private def NoTwo (x : Line) (a b : ℤ) : Prop := ∀ i, a ≤ i → i < b → x i ≠ 2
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
lemma Tail.letter (tail : Tail x y i j d) (kp : 0 < k) (kd : k ≤ d) :
    x (i-k) = y (j-k) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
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
lemma Block.sub (e : Block x y a b m) (le : h ≤ m) : Block x y a b h :=
  fun _ lo hi => e _ lo (hi.trans_le le)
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
section TailCoverage
variable {w : Line} {a b t n B M K : ℤ}
lemma Actual.later (A : Actual w B M) (n : ℤ) :
    ∃ N : ℤ, ∀ a, N < a → ∃ b, a < b ∧ Block w w a b n := by
  let Alphabet := Fin n.toNat → Fin (M+1).toNat
  let label (a : ℤ) (ha : B ≤ a) : Alphabet := fun k =>
    ⟨(w (a+k.val)).toNat,by
      have := (A.law (a+k.val) (by omega)).bounds
      omega⟩
  let last (x : Alphabet) (a : ℤ) := (∃ ha, label a ha = x) ∧
    ∀ b, a < b → ¬ Block w w a b n
  have order (x : Alphabet) (i j : ℤ) (l : last x i) (r : last x j) : j ≤ i := by
    by_contra! bad
    obtain ⟨⟨hi,u⟩,none⟩ := l
    obtain ⟨⟨hj,v⟩,_⟩ := r
    apply none _ bad
    intro k lo up
    let d : Fin n.toNat := ⟨k.toNat,by omega⟩
    have eq := congrArg Fin.val (congrFun (u.trans v.symm) d)
    change (w (i+k.toNat)).toNat = (w (j+k.toNat)).toNat at eq
    rw [Int.toNat_of_nonneg lo] at eq
    have := (A.law (i+k) (by omega)).bounds
    have := (A.law (j+k) (by omega)).bounds
    omega
  obtain ⟨L,high⟩ := unique_bound last Finset.univ fun x i j l r =>
    le_antisymm (order x j i r l) (order x i j l r)
  refine ⟨max B L,?_⟩
  intro a late
  have h : B ≤ a := by omega
  by_contra! bad
  have := high (label a h) (Finset.mem_univ _) a ⟨⟨h,rfl⟩,bad⟩
  omega
end TailCoverage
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
lemma Predictor.inGap (g : Predictor x L N) (la : L ≤ a) (lb : L ≤ b)
    (low : x a = 2) (start : x b = 2) (gap : NoTwo x (a+1) (a+i))
    (other : NoTwo x (b+1) (b+i)) : Block x x a b i := by
  suffices h : ∀ j : ℕ, (j:ℤ) ≤ i → Block x x a b j from
    fun k lo hi => h (k+1).toNat (by omega) k lo (by omega)
  intro j
  induction j with
  | zero => intro _ _ _ _; omega
  | succ j ih =>
    intro size k lo hi
    have prev := ih (by omega)
    by_cases early : k < j
    · exact prev _ lo early
    by_cases first : k = 0
    · rw [first,add_zero,add_zero,low,start]
    have eq : k = (j:ℤ) := by omega
    subst k
    have := gap (a+j) (by omega) (by omega)
    have := other (b+j) (by omega) (by omega)
    have := g.low (a+j) (by omega)
    have := g.low (b+j) (by omega)
    have := g.high a b j la lb low (by omega) prev
    have := g.high b a j lb la start (by omega) prev.flip
    omega
end Prediction
end

section
section OrdinaryCuts
open Finset
variable {x : Line} {L a A : ℤ} {B N m k : ℕ}
private def PriorTwo (x : Line) (a : ℤ) (m : ℕ) : Prop :=
  x a = 2 ∧ NoTwo x (a+1) (a+m)
lemma prior_exists (h : ∃ j, a-(B:ℤ) ≤ j ∧ j < a ∧ x j = 2) :
    ∃ d ∈ range B, PriorTwo x (a-↑(d+1)) (d+1) := by
  classical
  obtain ⟨j,l,r,e⟩ := h
  have hit : ∃ d : ℕ, d < B ∧ x (a-↑(d+1)) = 2 := by
    refine ⟨(a-j-1).toNat,by omega,?_⟩
    rwa [show a-↑((a-j-1).toNat+1) = j by omega]
  obtain ⟨lt,low⟩ := Nat.find_spec hit
  refine ⟨Nat.find hit,mem_range.mpr lt,low,?_⟩
  intro i lo hi eq
  apply Nat.find_min hit (show (a-i-1).toNat < Nat.find hit by omega)
  refine ⟨by omega,?_⟩
  rwa [show a-↑((a-i-1).toNat+1) = i by omega]
end OrdinaryCuts

section AlignExits

private structure ExitAt (x : Line) (t p : ℤ) : Prop where
  three : x t = 3
  two : x (t-p) = 2
  least : LeastCu x t p
variable {x : Line} {a b B K M Q t p i : ℤ}
lemma ExitAt.start (h : ExitAt x t p) : x (t-3*p) = 2 := by
  have := h.least.1.1
  rw [h.least.1.2 _ (by omega) (by omega),h.least.1.2 (t-3*p+p) (by omega) (by omega),
    show t-3*p+p+p = t-p by omega,h.two]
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
section GapLabels
variable {x : Line} {a b p q Q B M t : ℤ} {m n : ℕ}
private def GapAtEnd (x : Line) (t : ℤ) (m : ℕ) : Prop :=
  0 < m ∧ x (t-m) = 2 ∧ NoTwo x (t-m+1) t
lemma gap_label (w : ∃ j, t-B ≤ j ∧ j < t ∧ x j = 2) :
    ∃ m : ℕ, (m:ℤ) ≤ B ∧ GapAtEnd x t m := by
  have w' : ∃ j, t-(B.toNat:ℤ) ≤ j ∧ j < t ∧ x j = 2 := by
    obtain ⟨j,l,r,low⟩ := w
    exact ⟨j,by omega,r,low⟩
  obtain ⟨d,mem,low,gap⟩ := prior_exists w'
  have := Finset.mem_range.mp mem
  rw [sub_add_cancel] at gap
  exact ⟨d+1,by omega,by omega,low,gap⟩
lemma GapAtEnd.short (v : GapAtEnd x t m) (low : x a = 2) (lt : a < t) : a ≤ t-m := by
  by_contra! bad
  exact v.2.2 a (by omega) lt low
lemma GapAtEnd.tail (pred : Predictor x a 0)
    (u : GapAtEnd x (a+p) m) (v : GapAtEnd x (a+q) m)
    (low : x a = 2) (pp : 0 < p) (qp : 0 < q) :
    Tail x x (a+p) (a+q) m := by
  have l := u.short low (by omega)
  have r := v.short low (by omega)
  have e := pred.inGap (i:=m) l r u.2.1 v.2.1
    (by rw [sub_add_cancel]; exact u.2.2) (by rw [sub_add_cancel]; exact v.2.2)
  have h := e.tail
  rwa [sub_add_cancel,sub_add_cancel] at h
lemma ExitAt.baseJump (u : ExitAt x (a+3*p) p) : Jump (offset x a) 0 p := by
  have lo := u.start
  rw [show a+3*p-3*p = a by omega] at lo
  refine ⟨le_rfl,?_,?_,?_⟩
  · simpa only [offset,add_zero] using lo
  · rw [zero_add]
    exact u.three
  rw [zero_add,offset_least]
  exact u.least
lemma ExitAt.distinguish (u : ExitAt x (a+3*p) p) (v : ExitAt x (a+3*q) q)
    (lt : p < q) (pred : Predictor x a 0)
    (ban : ∀ i, a+3*p ≤ i → x i = 2 → ¬ CuAt x i p)
    (small : GapAtEnd x (a+p) m) (large : GapAtEnd x (a+q) m) : False := by
  have pp := u.least.1.1
  have low := u.start
  rw [show a+3*p-3*p = a by omega] at low
  have gap := u.baseJump.double v.baseJump lt
  have same := GapAtEnd.tail pred small large low pp (by omega)
  let i := a+p-m
  have ie : i = a+p-m := rfl
  have lo : a ≤ i := small.short low (by omega)
  have hi : i < a+p := by have := small.1; omega
  have two : x i = 2 := small.2.1
  have big := v.least.1.2
  have little := u.least.1.2
  have mirror : Pat x (i+q-p) (a+q+3*p) p := by
    intro j jl ju
    have right := big (j-q+p) (by omega) (by omega)
    rw [show j-q+p+q = j+p by omega] at right
    rw [← right]
    by_cases left : j < a+q
    · have h := same (j-(a+q)) (by omega) (by omega)
      rw [show a+p+(j-(a+q)) = j-q+p by omega,show a+q+(j-(a+q)) = j by omega] at h
      exact h.symm
    have h := big (j-q) (by omega) (by omega)
    rw [sub_add_cancel] at h
    exact h.symm.trans (little _ (by omega) (by omega))
  have cu : CuAt x (i+q+2*p) p := ⟨pp,mirror.sub (by omega) (by omega)⟩
  apply ban _ (by omega) _ cu
  have three := big (i+2*p) (by omega) (by omega)
  rw [show i+2*p+q = i+q+2*p by omega] at three
  have eq := (little i (by omega) (by omega)).trans (little (i+p) (by omega) (by omega))
  rw [show i+p+p = i+2*p by omega,three,two] at eq
  exact eq.symm
lemma Actual.labels (g : Actual x B M) (late : 2*B ≤ a)
    (u : ExitAt x (a+3*p) p) (v : ExitAt x (a+3*q) q)
    (sl : GapAtEnd x (a+p) m) (sr : GapAtEnd x (a+q) m) : p = q := by
  have bp := g.bp
  have pp := u.least.1.1
  have qp := v.least.1.1
  have ban (r : ℤ) (pos : 0 < r) (i : ℤ) (h : a+3*r ≤ i) (low : x i = 2) (cu : CuAt x i r) :
      False := by
    have := g.force _ _ (by omega) (by omega) cu
    omega
  rcases lt_trichotomy p q with less|equal|gt
  · exact False.elim (u.distinguish v less (g.predict late 0) (ban p pp) sl sr)
  · exact equal
  exact False.elim (v.distinguish u gt (g.predict late 0) (ban q qp) sr sl)
end GapLabels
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
lemma HardEnd.clean (h : HardEnd z A) : Clean z A A :=
  ⟨le_rfl,A.here z,fun _ _ v u => h.distance u v⟩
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
lemma Actual.recurrent_tail (v : Actual w B M) (D : ℤ) :
    ∃ L, ∀ t, L ≤ t → ∀ d, d ≤ D → (Marker.mk t d).recurs w := by
  obtain ⟨N,later⟩ := v.later D
  refine ⟨N+D+1,?_⟩
  intro t late d le
  have aux (n : ℕ) : ∃ b, t+(n:ℤ) ≤ b ∧ Tail w w t b D := by
    induction n with
    | zero => exact ⟨t,by omega,Tail.refl _ _ _⟩
    | succ n ih =>
      obtain ⟨b,h,e⟩ := ih
      obtain ⟨c,lt,bl⟩ := later (b-D) (by omega)
      have f := bl.tail
      rw [sub_add_cancel] at f
      exact ⟨c+D,by omega,e.trans f⟩
  intro K
  obtain ⟨b,l,h⟩ := aux (K-t).toNat
  exact ⟨b,by omega,h.sub le⟩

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
lemma ReturnPayment.before (h : ReturnPayment w A a b j p s f B) : f ≤ a :=
  h.copied.first a (by have := h.endpoint.least.1.1; omega) h.target.start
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
section FiniteWidth

private structure Flow (f : ℕ → ℕ) (N : ℕ) : Prop where
  backstep : ∀ t ≥ N, f t ≤ t
  unique : ∀ t ≥ N, ∀ u ≥ N, f t = f u → t = u
lemma cut_bound {f : ℕ → ℕ} {N a : ℕ} (hf : Flow f N) (ha : N ≤ a)
    (g : ℕ → ℕ) (ge : ∀ i ≤ N, a ≤ g i) (lt : ∀ i ≤ N, f (g i) < a)
    (distinct : ∀ i ≤ N, ∀ j ≤ N, g i = g j → i = j) : False := by
  let h (i : ℕ) := if i ≤ N then g i else i-1
  have large (i : ℕ) (hi : i ≤ a) : N ≤ h i := by
    unfold h
    split
    · exact ha.trans (ge _ (by omega))
    · omega
  have small (i : ℕ) (hi : i ≤ a) : f (h i) < a := by
    unfold h
    split
    · exact lt _ (by omega)
    · have := hf.backstep (i-1) (by omega)
      omega
  let F : Fin (a+1) → Fin a := fun i => ⟨f (h i.val),small i.val (by omega)⟩
  have inj : Function.Injective F := by
    intro i j eq
    have val : f (h i.val) = f (h j.val) := congrArg Fin.val eq
    have same := hf.unique _ (large _ (by omega : i.val ≤ a))
      _ (large _ (by omega : j.val ≤ a)) val
    apply Fin.ext
    by_cases bi : i.val ≤ N
    · by_cases bj : j.val ≤ N
      · rw [show h i.val = g i.val from if_pos bi,
          show h j.val = g j.val from if_pos bj] at same
        exact distinct _ bi _ bj same
      · rw [show h i.val = g i.val from if_pos bi,
          show h j.val = j.val-1 from if_neg bj] at same
        have := ge _ bi
        omega
    · by_cases bj : j.val ≤ N
      · rw [show h i.val = i.val-1 from if_neg bi,
          show h j.val = g j.val from if_pos bj] at same
        have := ge _ bj
        omega
      · rw [show h i.val = i.val-1 from if_neg bi,
          show h j.val = j.val-1 from if_neg bj] at same
        omega
  have bad := Fintype.card_le_of_injective F inj
  simp at bad
private def LongLinks (f : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ d : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ a ≥ N, ∃ t, a ≤ t ∧ t < a+M ∧ f t+d < t
lemma internal_link {f : ℕ → ℕ} {N : ℕ} (hf : Flow f N)
    (long : LongLinks f N) (d : ℕ) :
    ∃ L, ∀ a ≥ N, ∃ t, a ≤ f t ∧ f t+d < t ∧ t < a+L := by
  classical
  obtain ⟨M,pos,hit⟩ := long d
  refine ⟨(N+1)*M,?_⟩
  intro a ha
  have find (i : ℕ) : ∃ t, a+i*M ≤ t ∧ t < a+(i+1)*M ∧ f t+d < t := by
    obtain ⟨t,x,y,z⟩ := hit (a+i*M) (by omega)
    exact ⟨t,x,by rw [Nat.succ_mul]; omega,z⟩
  choose g hg using find
  by_contra! no
  have before (i : ℕ) (hi : i ≤ N) : f (g i) < a := by
    have ord := Nat.mul_le_mul_right M (show i+1 ≤ N+1 by omega)
    obtain ⟨_,y,z⟩ := hg i
    by_contra! ge
    have := no (g i) ge z
    omega
  have strict (i j : ℕ) (ij : i < j) : g i < g j := by
    have ord := Nat.mul_le_mul_right M (show i+1 ≤ j by omega)
    have h := (hg i).2.1
    have k := (hg j).1
    omega
  refine cut_bound hf ha g (fun i _ => by have := (hg i).1; omega) before ?_
  intro i _ j _ same
  rcases lt_trichotomy i j with h | h | h
  · have := strict i j h
    omega
  · exact h
  · have := strict j i h
    omega
lemma enclosing {f : ℕ → ℕ} {N : ℕ} (hf : Flow f N)
    (long : LongLinks f N) (k d : ℕ) :
    ∃ a ≥ N, ∃ g : ℕ → ℕ, (∀ i < k, f (g i) < a) ∧
      (∀ i < k, a+d ≤ g i) ∧
      ∀ i < k, ∀ j < k, g i = g j → i = j := by
  induction k generalizing d with
  | zero =>
    exact ⟨N,le_rfl,id,by intros; omega,by intros; omega,by intros; omega⟩
  | succ k ih =>
    obtain ⟨L,test⟩ := internal_link hf long d
    obtain ⟨a,ha,g,before,after_,distinct⟩ := ih L
    obtain ⟨t,ht,span,stop⟩ := test a ha
    let v := fun i => if i < k then g i else t
    refine ⟨f t+1,by omega,v,?_,?_,?_⟩
    · intro i hi
      unfold v
      split
      · have := before i (by omega)
        omega
      · omega
    · intro i hi
      unfold v
      split
      · have := after_ i (by omega)
        omega
      · omega
    · intro i hi j hj eq
      unfold v at eq
      by_cases l : i < k
      · rw [if_pos l] at eq
        by_cases r : j < k
        · rw [if_pos r] at eq
          exact distinct i l j r eq
        · rw [if_neg r] at eq
          have := after_ i l
          omega
      · rw [if_neg l] at eq
        by_cases r : j < k
        · rw [if_pos r] at eq
          have := after_ j r
          omega
        · omega

theorem finite_width {f : ℕ → ℕ} {N : ℕ} (hf : Flow f N)
    (long : LongLinks f N) : False := by
  obtain ⟨a,ha,g,before,after_,distinct⟩ := enclosing hf long (N+1) 0
  exact cut_bound hf ha g (fun i hi => after_ i (by omega))
    (fun i hi => before i (by omega))
    (fun i hi j hj => distinct i (by omega) j (by omega))
end FiniteWidth

lemma finite_repeat (α : Type) [Fintype α] (g : ℕ → α) :
    ∃ i j, i < j ∧ j ≤ Fintype.card α ∧ g i = g j := by
  classical
  let G : Fin (Fintype.card α+1) → α := fun i => g i.val
  have fail : ¬ Function.Injective G := by
    intro hi
    have le := Fintype.card_le_of_injective G hi
    rw [Fintype.card_fin] at le
    omega
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨i,j,eq,ne⟩ := fail
  have neq : i.val ≠ j.val := fun h => ne (Fin.ext h)
  rcases lt_or_gt_of_ne neq with h | h
  · exact ⟨i.val,j.val,h,by omega,eq⟩
  · exact ⟨j.val,i.val,h,by omega,eq.symm⟩
namespace EventWidth
variable {α : Type} {x : ℕ → α} {f : ℕ → ℕ} {N : ℕ}
private def NoCube (x : ℕ → α) (N : ℕ) : Prop :=
  ∀ a ≥ N, ∀ p : ℕ, 0 < p →
    (∀ i < 2*p, x (a+i) = x (a+i+p)) → False
private def PastEq (x : ℕ → α) (a b k : ℕ) : Prop :=
  ∀ i < k, x (a-(i+1)) = x (b-(i+1))
lemma PastEq.symm {a b k : ℕ} (h : PastEq x a b k) : PastEq x b a k :=
  fun i hi => (h i hi).symm
private def LocalRule (x : ℕ → α) (f : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ d : ℕ, ∃ k : ℕ, ∀ a b, N+k ≤ a → N+k ≤ b →
    a ≤ f a+d → b ≤ f b+d → PastEq x a b k → x a = x b

theorem long_of_local [Fintype α]
    (ban : NoCube x N) (rule : LocalRule x f N) : LongLinks f N := by
  intro d
  obtain ⟨k,step⟩ := rule d
  let D := Fintype.card (Fin k → α)
  refine ⟨k+3*D+1,by omega,?_⟩
  intro a ha
  let g (i : ℕ) (r : Fin k) := x (a+i+r.val)
  obtain ⟨i,j,ij,hj,eq⟩ := finite_repeat (Fin k → α) g
  have bound : j ≤ D := hj
  by_contra! short
  have same (t : ℕ) (ht : t < k+2*(j-i)) :
      x (a+i+t) = x (a+j+t) := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases small : t < k
      · exact congrFun eq (⟨t,small⟩ : Fin k)
      apply step (a+i+t) (a+j+t) (by omega) (by omega)
        (short (a+i+t) (by omega) (by omega)) (short (a+j+t) (by omega) (by omega))
      intro r hr
      rw [show a+i+t-(r+1) = a+i+(t-(r+1)) by omega,
        show a+j+t-(r+1) = a+j+(t-(r+1)) by omega]
      exact ih _ (by omega) (by omega)
  apply ban (a+i) (by omega) (j-i) (by omega)
  intro u hu
  rw [show a+i+u+(j-i) = a+j+u by omega]
  exact same u (by omega)

theorem impossible [Fintype α] (ban : NoCube x N)
    (backstep : ∀ t ≥ N, f t ≤ t)
    (unique : ∀ t ≥ N, ∀ u ≥ N, f t = f u → t = u)
    (rule : LocalRule x f N) : False :=
  finite_width (f := f) (N := N) ⟨backstep,unique⟩ (long_of_local ban rule)

theorem paid [Fintype α] (ban : NoCube x N) (pay : ℕ → Prop)
    (backstep : ∀ t ≥ N, pay t → f t ≤ t ∧ pay (f t))
    (unique : ∀ t ≥ N, ∀ u ≥ N, pay t → pay u → f t = f u → t = u)
    (rule : ∀ d : ℕ, ∃ k : ℕ, ∀ a b, N+k ≤ a → N+k ≤ b →
      (pay a → a ≤ f a+d) → (pay b → b ≤ f b+d) →
      PastEq x a b k → x a = x b) : False := by
  classical
  let g (t : ℕ) := if pay t then f t else t
  apply impossible (f := g) ban
  · intro t ht
    by_cases pt : pay t
    · simpa only [g,if_pos pt] using (backstep t ht pt).1
    · simp [g,pt]
  · intro t ht u hu eq
    by_cases pt : pay t
    · by_cases pu : pay u
      · exact unique t ht u hu pt pu (by simpa only [g,if_pos pt,if_pos pu] using eq)
      · have e : f t = u := by simpa only [g,if_pos pt,if_neg pu] using eq
        exact (pu (e ▸ (backstep t ht pt).2)).elim
    · by_cases pu : pay u
      · have e : t = f u := by simpa only [g,if_neg pt,if_pos pu] using eq
        exact (pt (e.symm ▸ (backstep u hu pu).2)).elim
      · simpa only [g,if_neg pt,if_neg pu] using eq
  · intro d
    obtain ⟨k,test⟩ := rule d
    refine ⟨k,?_⟩
    intro a b ha hb sa sb
    exact test a b ha hb (fun h => by simpa only [g,if_pos h] using sa)
      (fun h => by simpa only [g,if_pos h] using sb)
end EventWidth
end F1

section
section FiniteMemoryCuts
open F1
variable {w : Line} {B M t a b k p q L lag : ℤ} {m : ℕ}
lemma ExitAt.gapBack (e : ExitAt w t p) (h : GapAtEnd w t m) :
    GapAtEnd w (t-2*p) m := by
  have pp := e.least.1.1
  have start := h.short e.two (by omega)
  have zero := h.1
  have cp (i : ℤ) (lo : t-2*p-m ≤ i) (hi : i < t-2*p) : w i = w (i+2*p) := by
    rw [e.least.1.2 i (by omega) (by omega),e.least.1.2 (i+p) (by omega) (by omega)]
    congr 1
    omega
  refine ⟨zero,?_,?_⟩
  · rw [cp _ le_rfl (by omega),show t-2*p-m+2*p = t-m by omega,h.2.1]
  intro i lo hi low
  rw [cp _ (by omega) hi] at low
  exact h.2.2 _ (by omega) (by omega) low
end FiniteMemoryCuts
end

section
section ChargeTheCuts
variable {w : Line} {B M t a b k p q L lag c : ℤ} {m : ℕ} {S : ℤ → Prop}
lemma ExitAt.same_charge (v : Actual w B M) (u : ExitAt w a p) (z : ExitAt w b q)
    (late : 2*B ≤ a-3*p) (eq : a-3*p = b-3*q)
    (h : GapAtEnd w a m) (g : GapAtEnd w b m) : a = b := by
  have e : p = q := by
    apply v.labels late
    · rwa [show a-3*p+3*p = a by omega]
    · rwa [show a-3*p+3*q = b by omega]
    · rw [show a-3*p+p = a-2*p by omega]
      exact u.gapBack h
    rw [show a-3*p+q = b-2*q by omega]
    exact z.gapBack g
  omega
end ChargeTheCuts
end

section
namespace F1Rows
variable {w : Line} {A C D E : Marker} {R S : Row}
variable {B M t x y u a b c d e p q i j N : ℤ}

/- An isolated marker and the sequence of return lengths -/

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
private def Head (w : Line) (A C : Marker) (b : ℤ) : Prop :=
  ∃ u, C.ends w u ∧ NextEnd w A u b
lemma piece_head (g : EndPair w A C) (s : UntilEnd w C A a c)
    (h : (piece C a c).ends w t) : Head w A C t := by
  have next := s.transfer g.flip h
  exact ⟨_,next.fromA,next.toNextEnd⟩

private structure Slice (w : Line) (A C : Marker) (a b c : ℤ) : Prop where
  span : LiveSpan w A C a c
  next : NextEnd w A a b
  internal : b < c
private def fragment (a c : ℤ) : Marker := ⟨c,c-a⟩
lemma Slice.room (h : Slice w A C a b c) (g : EndPair w A C) :
    a+A.len ≤ b ∧ b+C.len ≤ c := by
  have l := g.left.distance h.span.1.fromA h.next.hit h.next.later
  have r := g.apart b c h.next.hit h.span.1.hit
  have := h.internal
  have := g.left.pos
  omega
lemma Slice.live (h : Slice w A C a b c) (g : EndPair w A C) :
    (fragment a c).recurs w :=
  tail_recur h.span.2 ((fragment a c).here w)
    (show c-a ≤ c-a+A.len by have := g.left.pos; omega)
lemma Slice.copy (h : Slice w A C a b c) (g : EndPair w A C)
    (r : (fragment a c).ends w x) : UntilEnd w A C (x-(c-b)) x := by
  have room := (h.room g).1
  have later := h.next.later
  have sub : UntilEnd w A C b c :=
    ⟨h.span.1.middle later.le h.internal,h.next.hit⟩
  exact sub.transfer g (Tail.sub r (show c-b+A.len ≤ c-a by omega))
lemma Slice.source (h : Slice w A C a b c) (g : EndPair w A C)
    (r : (fragment a c).ends w x) (hit : C.ends w u) (hi : u < x) :
    u-C.len < x-(c-a) := by
  by_contra! le
  have := g.right.pos
  change Tail w w c x (c-a) at r
  have moved := hit.copy (Tail.flip r) le hi.le
  have := h.span.1.first _ (by omega) moved
  omega
lemma Slice.crossing (h : Slice w A C a b c) (g : EndPair w A C)
    (r : (fragment a c).ends w x) (hit : C.ends w u)
    (lo : x-(c-a) < u) (hi : u < x) : Head w A C (x-(c-b)) := by
  have block := h.copy g r
  have duration := block.later
  have before := h.source g r hit hi
  have room := (h.room g).1
  have pa := g.left.pos
  have sep := g.apart _ _ block.fromA hit
  refine ⟨u,hit,by omega,block.fromA,?_⟩
  intro i left atI
  by_contra! bad
  have := g.apart _ _ atI hit
  have := g.right.pos
  change Tail w w c x (c-a) at r
  have moved := atI.copy (Tail.flip r) (by omega) (by omega)
  have := h.next.first _ (by omega) moved
  omega

private structure Inside (w : Line) (A C : Marker) (d x : ℤ) : Prop where
  last : C.ends w x
  earlier : ∃ y, x-d < y ∧ y < x ∧ A.ends w y
  noC : ∀ u, C.ends w u → u < x → u ≤ x-d
  noHead : ∀ y, Head w A C y → y ≤ x → y ≤ x-d

theorem Slice.inside (h : Slice w A C a b c) (g : BestPair w A C)
    (v : Actual w B M)
    (live : ∀ n, n ≤ B → (Marker.mk x n).recurs w)
    (r : (fragment a c).ends w x) (none : ¬ Head w A C (x-(c-b))) :
    Inside w A C (c-a) x := by
  have atB := h.copy g.toEndPair r
  have later := h.next.later
  have early := h.internal
  have pc := g.right.pos
  have pa := g.left.pos
  have prior (u : ℤ) (e : C.ends w u) (lt : u < x) : u ≤ x-(c-a) :=
    le_of_not_gt fun gt => none (h.crossing g.toEndPair r e gt lt)
  refine ⟨atB.hit,⟨x-(c-b),by omega,by omega,atB.fromA⟩,prior,?_⟩
  intro y firstA le
  obtain ⟨u,atU,f⟩ := firstA
  have := g.apart y x f.hit atB.hit
  have fy := f.later
  have before := prior u atU (by omega)
  by_contra! bad
  have next : UntilEnd w A C y x :=
    ⟨⟨by omega,atB.hit,fun j lo e => le_of_not_gt (fun gt => by
      have := prior j e gt
      omega)⟩,f.hit⟩
  have span : LiveSpan w A C y x :=
    ⟨next,live _ (next.short v.toHistory g.toEndPair g.oftenA).le⟩
  have moved := next.transfer g.toEndPair (g.chain span h.span (by omega))
  have lim := h.next.first _ (by omega) moved.fromA
  have right := f.first _ (by omega) atB.fromA
  exact none (by rw [show x-(c-b) = y by omega]; exact ⟨u,atU,f⟩)
lemma Inside.align (h : Inside w A C d x) (g : EndPair w A C)
    (s : UntilEnd w C A a c) (r : (piece C a c).ends w y)
    (left : y-(piece C a c).len < x) (right : x-d < y) :
    y-(c-a) = x := by
  have u := s.transfer g.flip r
  have up : x < y := by
    by_contra! bad
    exact (not_le_of_gt right) (h.noHead _ (piece_head g s r) bad)
  change y-(c-a+C.len) < x at left
  rcases lt_trichotomy (y-(c-a)) x with lo|eq|hi
  · have small := h.noC _ u.fromA lo
    obtain ⟨v,before,early,hit⟩ := h.earlier
    have := u.first _ (by omega) hit
    omega
  · exact eq
  · have := g.right.distance h.last u.fromA hi
    omega
end F1Rows
end

namespace F3Trace

private structure Trace (w : Line) (A : Marker) (e : ℕ → ℤ) : Prop where
  step : ∀ i, ReturnTo w A (e i) (e (i+1))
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
end F3Trace

namespace F3Trace

private structure Restored (w : Line) (a b d : ℤ) : Prop where
  pos : 0 < d
  copy : Tail w w a b d
  low : w (b-d) = 2
  maximal : ∀ k, d < k → Tail w w a b k → w (b-k) ≠ 2
variable {w : Line} {A : Marker} {e : ℕ → ℤ} {n q r : ℕ}
  {j p s f B M a b d t x y k : ℤ}
lemma Restored.le (h : Restored w a b d) (cp : Tail w w a b k) (lo : w (b-k) = 2) :
    k ≤ d := le_of_not_gt fun lt => h.maximal _ lt cp lo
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
end Isolated

namespace F3Trace
variable {α : Type*} {x : ℕ → α} {w : Line} {A : Marker} {e : ℕ → ℤ}
  {i j q r u n : ℕ} {B M a b c d p s f l : ℤ}

private structure Coding (w : Line) (A : Marker) (e : ℕ → ℤ) (x : ℕ → α) : Prop
    extends Trace w A e where
  hard : HardEnd w A
  code : ∀ i j, x i = x j ↔ SameReturn w (e i) (e (i+1)) (e j) (e (j+1))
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
end F3Trace

namespace CurlingWords

/- How much of a repeated block is visible at a least continuation -/

private abbrev Seq := ℕ → ℕ
private def FiniteLetters (D : Seq) : Prop := ∃ b, ∀ i, D i < b
private def Present (D : Seq) (a : ℕ) : Prop := ∀ N, ∃ i, N ≤ i ∧ D i = a
end CurlingWords

section
section OneSource
variable {w : Line} {B M a b p q k : ℤ}
lemma Tail.last_gap (h : Tail w w a b k) (pos : 0 < k) (low : w (a-k) = 2) :
    ∃ m, GapAtEnd w a m ∧ GapAtEnd w b m := by
  obtain ⟨m,len,gap⟩ := gap_label (x:=w) (t:=a) (B:=k) ⟨_,le_rfl,by omega,low⟩
  have := gap.1
  refine ⟨m,gap,gap.1,?_,?_⟩
  · rw [sub_eq_add_neg,← h _ (by omega) (by omega),← sub_eq_add_neg]
    exact gap.2.1
  intro i l r t
  have e := h (i-b) (by omega) (by omega)
  rw [show b+(i-b) = i by omega,t] at e
  exact gap.2.2 _ (by omega) (by omega) e
lemma ExitAt.same_tail (u : ExitAt w a p) (z : ExitAt w b q) (v : Actual w B M)
    (late : 2*B ≤ a-3*p) (eq : a-3*p = b-3*q)
    (pos : 0 < k) (low : w (a-k) = 2) (same : Tail w w a b k) : a = b := by
  obtain ⟨m,h,g⟩ := same.last_gap pos low
  exact ExitAt.same_charge v u z late eq h g
end OneSource
end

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

private structure Lower (w : Line) (e t : ℕ → ℤ) (a b : ℕ) : Prop where
  nonneg : e a ≤ t a
  same : Block w w (e a) (e b) (t a-e a)
  low : w (e b+(t a-e a)) = 2

private structure Receipt (w : Line) (e t src : ℕ → ℤ) (pay : ℕ → Prop) (B : ℤ)
    (n i : ℕ) : Prop where
  prior : i ≤ n
  occupied : pay i
  room : e (i-1) ≤ src i
  exit : ∃ p, ExitAt w (t n) p ∧ 2*B ≤ t n-3*p ∧ t n-3*p = src i
lemma Receipt.conflict (u : Receipt w e t src pay B a i)
    (v : Actual w B M) (step : StrictMono e) (start : B ≤ e 0)
    (word : Spells w e x) (match_ : PastEq x a b (k+1)) (ha : k+1 ≤ a)
    (hb : k+1 ≤ b) (near : a ≤ i+k) (fork : Lower w e t a b) : False := by
  obtain ⟨p,exit_,_,eq⟩ := u.exit
  have early := step.monotone (show a-(k+1) ≤ i-1 by omega)
  have room := u.room
  have lo := fork.nonneg
  have left := start.trans (step.monotone (Nat.zero_le (b-(k+1))))
  have right := start.trans (step.monotone (Nat.zero_le b))
  obtain ⟨span,tail⟩ := word.past ha hb match_
  have both : Tail w w (t a) (e b+(t a-e a)) (3*p) := by
    intro z l r
    rw [add_assoc,show t a+z = e a+(t a-e a+z) by omega]
    by_cases pos : 0 ≤ t a-e a+z
    · exact fork.same _ pos (by omega)
    exact tail _ (by omega) (by omega)
  have := v.bp
  have high := v.force _ _ (by omega) (by omega) (both.cube exit_.least.1 le_rfl)
  have := fork.low
  omega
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
lemma forkOpposite (u : ForkAt w A a b c d s) (v : ForkAt w A c d a b t) :
    False := by
  rcases lt_trichotomy s t with lt | eq | gt
  · have := v.common s u.nn lt
    have := u.low
    have := u.high
    omega
  · subst t
    have := u.low
    have := v.high
    omega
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
end F3Trace

section
namespace F1Rows
variable {w : Line} {A C D E : Marker} {R S : Row}
variable {B M t x y u a b c d e p q i j k N : ℤ}

/- Constraints on the source of a complete comparison -/

lemma trim_end (h : D.ends w (x-k)) (hk : 0 ≤ k)
    (m : Tail w w x y (D.len+k)) : D.ends w (y-k) := by
  apply h.transfer (d := D.len) _ le_rfl
  intro i lo hi
  rw [sub_eq_add_neg,sub_eq_add_neg,add_assoc,add_assoc]
  exact m _ (by omega) (by omega)
lemma glue_end (f : D.ends w (x-k)) (g : D.ends w (y-k))
    (u : E.ends w x) (v : E.ends w y) (le : k ≤ E.len) :
    Tail w w x y (D.len+k) := by
  intro i lo hi
  by_cases early : i < -k
  · have e := f.same g (k+i) (by omega) (by omega)
    rwa [show x-k+(k+i) = x+i by omega,show y-k+(k+i) = y+i by omega] at e
  exact u.same v i (by omega) hi

private structure Stuck (w : Line) (A C D : Marker) (N : ℤ) : Prop where
  size : A.len+C.len ≤ D.len
  hard : LateWord w D
  closed : ∀ x, N ≤ x → D.ends w x → Inside w A C D.len x
lemma Stuck.join (h : Stuck w A C D N) (g : StrongPair w A C) (v : LiveSpan w C A p q)
    (n : ℤ) : ∃ y, n ≤ y ∧ D.ends w (y-(q-p)) ∧ (piece C p q).ends w y := by
  have size : 0 < (piece C p q).len := (late_piece g.toEndPair.flip v).pos
  have := h.size
  obtain ⟨x,y,lo,hi,r,s,l,u⟩ :=
    meet g h.hard (late_piece g.toEndPair.flip v) (by omega) (max N n)
  have eq := (h.closed x (by omega) r).align g.toEndPair v.1 s l u
  exact ⟨y,by omega,by rwa [eq],s⟩
lemma Stuck.clean (h : Stuck w A C D N) (g : EndPair w A C)
    (v : UntilEnd w C A p q) (hi : N+(q-p) ≤ t)
    (r : D.ends w (t-(q-p))) (s : (piece C p q).ends w t)
    (prior : (piece C p q).ends w u) (lt : u < t) :
    u ≤ t-(D.len+(q-p)) := by
  have f := v.transfer g.flip s
  have atU := piece_head g v prior
  have before : u ≤ t-(q-p) :=
    le_of_not_gt (fun gt => (not_le_of_gt lt) (f.first u gt (gather atU)))
  have := (h.closed _ (by omega) r).noHead u atU before
  omega
where
  gather {i : ℤ} (z : Head w A C i) : A.ends w i := by
    obtain ⟨_,_,e⟩ := z
    exact e.hit

theorem Stuck.extend (h : Stuck w A C D N) (g : StrongPair w A C)
    (v : LiveSpan w C A p q) :
    ∃ E, LateWord w E ∧ E.len = D.len+(q-p) ∧
      ∀ y, E.ends w y → D.ends w (y-(q-p)) ∧ (piece C p q).ends w y := by
  have pa := g.left.pos
  have pc := g.right.pos
  have sz := h.size
  have hp := v.1.later
  have le : (piece C p q).len ≤ D.len+(q-p) := by
    change q-p+C.len ≤ _
    omega
  obtain ⟨x,_,r,s⟩ := h.join g v N
  let E := Marker.mk x (D.len+(q-p))
  have live : E.recurs w := by
    intro n
    obtain ⟨y,hi,r',s'⟩ := h.join g v n
    exact ⟨y,hi,glue_end r r' s s' (show q-p ≤ q-p+C.len by omega)⟩
  have readback (y : ℤ) (hit : E.ends w y) :
      D.ends w (y-(q-p)) ∧ (piece C p q).ends w y :=
    ⟨trim_end r (by omega) hit,s.transfer hit le⟩
  have hard : HardEnd w (piece C p q) := (v.1.clean g.toEndPair.flip).hardEnd g.left
  refine ⟨E,late_clean hard live le s (N+(q-p)) ?_,rfl,readback⟩
  intro y u hi hit
  exact h.clean g.toEndPair v.1 hi (readback y hit).1 (readback y hit).2

theorem Stuck.impossible (h : Stuck w A C D N) (g : StrongPair w A C)
    (v : LiveSpan w C A a q) (lo : a < p) (hi : p < q) (atP : C.ends w p) : False := by
  have small := span_inside v lo.le hi atP
  obtain ⟨E,e,l,readback⟩ := h.extend g small
  have large := late_piece g.toEndPair.flip v
  have pos := large.pos
  have sz := h.size
  obtain ⟨x,y,hx,_,ex,ey,before,after_⟩ := meet g e large (by omega) (N+(q-p))
  obtain ⟨r,s⟩ := readback x ex
  have block := h.closed _ (by omega) r
  have f := v.1.transfer g.toEndPair.flip ey
  rcases lt_trichotomy x y with lt|eq|gt
  · have ending := (small.1.transfer g.toEndPair.flip s).hit
    have clean := v.1.clean g.toEndPair.flip
    exact (not_le_of_gt before) (clean.2.2 x y ey ending lt)
  · subst y
    have room := block.noC _ f.fromA (by omega)
    obtain ⟨i,early,late,atI⟩ := block.earlier
    have := f.first i (by omega) atI
    omega
  · have prev : (piece C p q).ends w y := by
      have l' : (piece C p q).len ≤ (piece C a q).len := by
        change q-p+C.len ≤ q-a+C.len
        omega
      exact ((piece C p q).here w).transfer ey l'
    have := h.clean g.toEndPair small.1 hx r s prev gt
    omega

theorem Slice.head (h : Slice w A C a b c) (g : StrongPair w A C)
    (v : Actual w B M) (row : LiveRow w C A S) (repeatC : S.repeats) (n : ℤ) :
    ∃ x, n ≤ x ∧ (fragment a c).ends w x ∧ Head w A C (x-(c-b)) := by
  obtain ⟨i,lo,hi,e⟩ := repeatC
  rw [row.word] at e
  have atI := row.hit.mp e
  obtain ⟨l,live⟩ := v.recurrent_tail B
  by_contra no
  have r := h.room g.toEndPair
  have pa := g.left.pos
  have size : A.len+C.len ≤ (fragment a c).len := by
    change A.len+C.len ≤ c-a
    omega
  have inside (x : ℤ) (hx : max n l ≤ x) (f : (fragment a c).ends w x) :
      Inside w A C (fragment a c).len x :=
    h.inside g.toBestPair v (live x (by omega)) f
      (fun hit => no ⟨x,by omega,f,hit⟩)
  have hard : LateWord w (fragment a c) :=
    late_clean g.right (h.live g.toEndPair) (by omega) h.span.1.hit (max n l)
      (fun x u hx f y => (inside x hx f).noC u y)
  have fail : Stuck w A C (fragment a c) (max n l) := ⟨size,hard,inside⟩
  exact fail.impossible g row.line lo hi atI

private structure Change (w : Line) (A C : Marker) (a c : ℤ) : Prop
    extends UntilEnd w A C a c where
  empty : ∀ i, a < i → i < c → ¬ A.ends w i
lemma Head.change (h : Head w A C b) : ∃ u, Change w C A u b := by
  classical
  obtain ⟨x,hit,f⟩ := h
  have before := f.later
  have ex : ∃ n : ℕ, x ≤ b-n ∧ b-n < b ∧ C.ends w (b-n) :=
    ⟨(b-x).toNat,by omega,by omega,by rwa [show b-↑(b-x).toNat = x by omega]⟩
  obtain ⟨lo,hi,e⟩ := Nat.find_spec ex
  refine ⟨_,⟨f.middle lo hi,e⟩,?_⟩
  intro i l r atI
  have := Nat.find_min' ex (m := (b-i).toNat)
    ⟨by omega,by omega,by rwa [show b-↑(b-i).toNat = i by omega]⟩
  omega

theorem Slice.first (h : Slice w A C a b c) (g : StrongPair w A C)
    (v : Actual w B M) (row : LiveRow w C A S) (repeatC : S.repeats) (n : ℤ) :
    ∃ x u, n ≤ x ∧ Tail w w c x (c-a) ∧ UntilEnd w A C (x-(c-b)) x ∧
      Change w C A u (x-(c-b)) ∧ u-C.len < x-(c-a) := by
  obtain ⟨x,lo,e,head⟩ := h.head g v row repeatC n
  obtain ⟨u,s⟩ := head.change
  have := s.later
  have := h.internal
  exact ⟨x,u,lo,e,h.copy g.toEndPair e,s,h.source g.toEndPair e s.fromA (by omega)⟩
end F1Rows
end

section
namespace F1Rows
variable {w : Line} {A C D E H : Marker} {R S : Row}
variable {B M t x y u a b c d e p q i j k l N : ℤ}
private def NearEnds (w : Line) (H : Marker) (d : ℤ) : Prop :=
  ∀ n : ℤ, ∃ x y, n ≤ x ∧ x < y ∧ y-x < d ∧ H.ends w x ∧ H.ends w y

theorem agree_or_close (g : StrongPair w A C) (h : HardEnd w H)
    (size : A.len+C.len < 2*d) (le : H.len ≤ d)
    (f : H.ends w a) (r : H.ends w b)
    (first_ : (Marker.mk a d).recurs w) (other : (Marker.mk b d).recurs w) :
    Tail w w a b d ∨ NearEnds w H d := by
  classical
  by_cases near : NearEnds w H d
  · exact Or.inr near
  unfold NearEnds at near
  push Not at near
  obtain ⟨n,no⟩ := near
  have fit (i t u : ℤ) (e : H.ends w i) (hi : n+d ≤ t) (u' : Tail w w i t d)
      (v : H.ends w u) (lt : u < t) : u ≤ t-d := by
    by_contra! bad
    exact no u t (by omega) lt (by omega) v (e.transfer u' le)
  have p := late_clean h first_ le f (n+d) (fun t u => fit a t u f)
  have q := late_clean h other le r (n+d) (fun t u => fit b t u r)
  obtain ⟨s,t,lo,hi,x,y,sm,lg⟩ :=
    meet g p q (show A.len+C.len < d+d by omega) (n+d)
  change Tail w w a s d at x
  change Tail w w b t d at y
  change t-d < s at sm
  change s-d < t at lg
  left
  rcases lt_trichotomy s t with lt|eq|gt
  · exact (not_le_of_gt sm (fit b t s r hi y (f.transfer x le) lt)).elim
  · subst t
    exact x.trans y.flip
  · exact (not_le_of_gt lg (fit a s t f lo x (r.transfer y le) gt)).elim

private structure Ready (w : Line) (A C : Marker) (N : ℤ) : Prop where
  ac : ∀ {a c}, N ≤ c → UntilEnd w A C a c → LiveSpan w A C a c
  ca : ∀ {a c}, N ≤ c → UntilEnd w C A a c → LiveSpan w C A a c

private def ReadySpec (w : Line) (A C : Marker) (N : ℤ) : Prop :=
  (∀ {a c}, N ≤ c → UntilEndSpec w A C a c → LiveSpanSpec w A C a c) ∧
  (∀ {a c}, N ≤ c → UntilEndSpec w C A a c → LiveSpanSpec w C A a c)

lemma Ready.iff_spec (w : Line) (A C : Marker) (N : ℤ) :
    Ready w A C N ↔ ReadySpec w A C N := by
  unfold ReadySpec
  simp only [← UntilEnd.iff_spec, ← LiveSpan.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

theorem ready (v : Actual w B M) (g : LivePair w A C) :
    ∃ N, Ready w A C N := by
  obtain ⟨n,live⟩ := v.recurrent_tail B
  exact ⟨n,fun {_ c} l s => ⟨s,live c l _ (s.short v.toHistory g.toEndPair g.oftenA).le⟩,
    fun {_ c} l s => ⟨s,live c l _ (s.short v.toHistory g.toEndPair.flip g.oftenC).le⟩⟩
lemma Ready.flip (r : Ready w A C N) : Ready w C A N := ⟨r.ca,r.ac⟩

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
lemma Direct.distance (f : Direct w C A p q) (g : BestPair w A C)
    (r : Ready w A C N) (hi : N ≤ x) (atX : C.ends w x)
    (atY : A.ends w y) (lt : x < y) : q-p ≤ y-x := by
  obtain ⟨i,n⟩ := g.oftenA.next x
  have := n.later
  have := n.first _ lt atY
  have u : UntilEnd w C A x i := ⟨n,atX⟩
  have := f.shortest g.flip (r.ca (by omega) u)
  omega
lemma Slice.piece (h : Slice w A C a b c) : LiveSpan w A C b c :=
  span_inside h.span h.next.later.le h.internal h.next.hit
lemma Slice.hard (h : Slice w A C a b c) (g : EndPair w A C) :
    HardEnd w (F1Rows.piece A b c) :=
  (h.piece.1.clean g).hardEnd g.right
lemma Slice.smaller (h : Slice w A C a b c) (g : BestPair w A C)
    (f : LiveSpan w A C x y) (lt : y-x < c-a) : y-x ≤ c-b := by
  have copied := f.1.transfer g.toEndPair (g.chain f h.span lt.le)
  have := h.next.first _ (by omega) copied.fromA
  omega

theorem Slice.gap (h : Slice w A C a b c) (g : BestPair w A C)
    (f : Direct w C A p q) (r : Ready w A C N)
    (hi : N ≤ x) (lt : x < y) (atX : C.ends w x)
    (atY : (F1Rows.piece A b c).ends w y) :
    c-b+(q-p) ≤ y-x ∧
      (y-x < c-a+A.len → y-x < c-b+(q-p)+C.len →
        y-x = c-b+(q-p) ∧ Change w C A x (y-(c-b))) := by
  have left := h.piece.1.clean g.toEndPair
  have span := h.piece.1.transfer g.toEndPair atY
  have pa := g.left.pos
  have pc := g.right.pos
  have room := left.2.2 x y atY atX lt
  change x ≤ y-(c-b+A.len) at room
  have dist := f.distance g r hi atX span.fromA (by omega)
  refine ⟨by omega,?_⟩
  intro cutA cutC
  have skip (i : ℤ) (lo : x < i) (right : i < y) (hit : C.ends w i) : False := by
    have limit := left.2.2 i y atY hit right
    change i ≤ y-(c-b+A.len) at limit
    have := g.right.distance atX hit lo
    have := f.distance g r (by omega) hit span.fromA (by omega)
    omega
  obtain ⟨i,n⟩ := g.oftenA.next x
  have ni := n.later
  have le := n.first _ (show x < y-(c-b) by omega) span.fromA
  have next : UntilEnd w C A x i := ⟨n,atX⟩
  have len := next.room g.toEndPair.flip
  have cb := h.internal
  have stop : UntilEnd w A C i y := by
    refine ⟨⟨by omega,span.hit,?_⟩,n.hit⟩
    intro j lo atJ
    exact le_of_not_gt (fun early => skip j (by omega) early atJ)
  have small := h.smaller g (r.ac (by omega) stop) (by omega)
  have change_ : Change w C A x i :=
    ⟨next,fun j l u => skip j l (by omega)⟩
  have direct : Direct w C A x i := ⟨change_,(r.ca (by omega) next).2⟩
  have := f.unique g.flip direct
  exact ⟨by omega,by rwa [show y-(c-b) = i by omega]⟩
lemma Slice.spaced (h : Slice w A C a b c) (g : BestPair w A C)
    (f : Direct w C A p q) (r : Ready w A C N) :
    ¬ NearEnds w (F1Rows.piece A b c) (c-b+(q-p)) := by
  intro near
  obtain ⟨x,y,hi,lt,small,left,right⟩ := near N
  have atX := (h.piece.1.clean g.toEndPair).occurs left
  exact (not_le_of_gt small) (h.gap g f r hi lt atX right).1
end F1Rows
end

section
namespace F1Rows
variable {w : Line} {A C : Marker} {R S : Row}
variable {B M t x y u a b c p q i j k N : ℤ}

private structure Entry (w : Line) (A C : Marker) (a b c t u : ℤ) : Prop where
  self : Slice w A C a b c
  switched : Direct w C A u (t-(c-b))
  retained : Tail w w c t (c-a)
  live : (Marker.mk t (c-a+A.len)).recurs w
  short : u-C.len < t-(c-a)

theorem Slice.entry (h : Slice w A C a b c) (g : StrongPair w A C)
    (v : Actual w B M) (row : LiveRow w C A S) (repeatC : S.repeats) (n : ℤ) :
    ∃ t u, n ≤ t ∧ Entry w A C a b c t u := by
  obtain ⟨m,r⟩ := ready v g.toLivePair
  obtain ⟨j,live⟩ := v.recurrent_tail (c-a+A.len)
  obtain ⟨t,u,late,tail,_,step,small⟩ := h.first g v row repeatC (max n (max j (m+(c-b))))
  exact ⟨t,u,by omega,h,⟨step,(r.ca (by omega) step.toUntilEnd).2⟩,
    tail,live t (by omega) _ le_rfl,small⟩
lemma Entry.hit (h : Entry w A C a b c t u) (g : EndPair w A C) :
    (piece A b c).ends w t := by
  have room := (h.self.room g).1
  exact h.retained.sub (show c-b+A.len ≤ c-a by omega)
lemma Entry.differ (h : Entry w A C a b c t u) (g : EndPair w A C) :
    ¬ Tail w w c t (min (c-a+A.len) (t-u+C.len)) := by
  intro agree
  have pa := g.left.pos
  have pc := g.right.pos
  have earlier := h.self.next.later
  have stop := h.self.internal
  have begin_ := h.switched.later
  have left := h.short
  rcases le_total (c-a+A.len) (t-u+C.len) with le|le
  · rw [min_eq_left le] at agree
    have moved := h.self.span.1.transfer g agree
    have := g.apart _ _ moved.fromA h.switched.fromA
    have := h.switched.first _ (show u < t-(c-a) by omega) moved.fromA
    omega
  · rw [min_eq_right le] at agree
    have moved := h.switched.fromA.copy agree.flip (by omega) (by omega)
    have := g.apart _ _ h.self.span.1.fromA moved
    have := h.self.span.1.first _ (show a < c-(t-u) by omega) moved
    omega
lemma Entry.close (h : Entry w A C a b c t u) (g : StrongPair w A C) :
    NearEnds w (piece A b c) (min (c-a+A.len) (t-u+C.len)) := by
  let m := min (c-a+A.len) (t-u+C.len)
  have limit : m ≤ c-a+A.len := min_le_left _ _
  have size := h.self.room g.toEndPair
  have long := h.switched.toChange.toUntilEnd.room g.toEndPair.flip
  have pa := g.left.pos
  have pc := g.right.pos
  have lo : c-b+A.len ≤ m := by dsimp [m]; omega
  have same := agree_or_close (d := m) g (h.self.hard g.toEndPair) (by omega) lo
    ((piece A b c).here w) (h.hit g.toEndPair)
    (tail_recur h.self.span.2 ((Marker.mk c m).here w) limit)
    (tail_recur h.live ((Marker.mk t m).here w) limit)
  exact same.resolve_left (h.differ g.toEndPair)
lemma Entry.twice (h : Entry w A C a b c t u) (g : StrongPair w A C)
    (r : Ready w A C N) (n : ℤ) :
    ∃ x y, n ≤ x ∧ x < y ∧ y-x = t-u ∧ t-u < c-a+A.len ∧
      (piece A b c).ends w x ∧ (piece A b c).ends w y ∧
      Change w C A x (y-(c-b)) := by
  obtain ⟨x,y,hi,lt,sm,s,e⟩ := h.close g (max n N)
  have endC := (h.self.piece.1.clean g.toEndPair).occurs s
  have shape := (h.self.gap g.toBestPair h.switched r (by omega) lt endC e).2
    (by omega) (by omega)
  exact ⟨x,y,by omega,lt,by omega,by omega,s,e,shape.2⟩
lemma Entry.matching (h : Entry w A C a b c t u) (g : StrongPair w A C)
    (r : Ready w A C N) (atX : (piece A b c).ends w x)
    (live : (Marker.mk x (t-u)).recurs w) : Tail w w c x (t-u) := by
  obtain ⟨_,_,_,_,_,lt,_⟩ := h.twice g r N
  have close := h.self.spaced g.toBestPair h.switched r
  rw [show c-b+(t-(c-b)-u) = t-u by omega] at close
  have room := h.self.room g.toEndPair
  have pa := g.left.pos
  have pc := g.right.pos
  have size := h.switched.toChange.toUntilEnd.room g.toEndPair.flip
  have fits : (piece A b c).len ≤ t-u := by
    change c-b+A.len ≤ t-u
    omega
  have prior : (Marker.mk c (t-u)).recurs w :=
    tail_recur h.self.span.2 ((Marker.mk c (t-u)).here w) lt.le
  exact (agree_or_close g (h.self.hard g.toEndPair) (by omega) fits
    ((piece A b c).here w) atX prior live).resolve_right close

theorem Slice.suffix (h : Slice w A C a b c) (g : StrongPair w A C)
    (v : Actual w B M) (row : LiveRow w C A S) (repeatC : S.repeats)
    (d : Direct w C A p q) :
    b-a < q-p+C.len ∧ q-p < b-a+A.len ∧
    Tail w w b q (max (b-a) (q-p)) := by
  obtain ⟨t,u,_,e⟩ := h.entry g v row repeatC 0
  obtain ⟨n,r⟩ := ready v g.toLivePair
  have eq := e.switched.unique g.toBestPair.flip d
  obtain ⟨_,_,_,_,_,lt,_⟩ := e.twice g r n
  have small := e.short
  have raw := e.matching g r (e.hit g.toEndPair)
    (tail_recur e.live ((Marker.mk t (t-u)).here w) lt.le)
  have ac := h.internal
  have bound := g.right.pos
  have both : Tail w w c t (max (c-a) (t-u)) := by
    rcases le_total (c-a) (t-u) with le|le
    · rw [max_eq_right le]
      exact raw
    rw [max_eq_left le]
    exact e.retained
  have sub : Tail w w b (t-(c-b)) (max (b-a) (q-p)) := by
    intro i l z
    have hit := both (i-(c-b)) (by omega) (by omega)
    rwa [show c+(i-(c-b)) = b+i by omega,show t+(i-(c-b)) = t-(c-b)+i by omega] at hit
  have change_ := g.toBestPair.flip.chain e.switched.span d.span eq.le
  exact ⟨by omega,by omega,sub.trans (change_.sub (by omega))⟩
end F1Rows
end

namespace F3Trace
open CurlingWords
variable {w : Line} {A : Marker} {e : ℕ → ℤ} {D price : ℕ → ℕ}
  {B M a b c d u v i j r s : ℤ}
lemma forkChain (h : ForkAt w A a b c d r) (k : ForkAt w A c d u v s) :
    ForkAt w A a b u v (min r s) := by
  have rn := h.nn
  have sn := k.nn
  have ra := h.bound
  have sv := k.before
  refine ⟨h.left,k.right,by omega,by omega,by omega,?_,?_,?_⟩
  · intro t lo hi
    exact (h.common t lo (by omega)).trans (k.common t lo (by omega))
  · rcases le_or_gt r s with le | gt
    · rw [min_eq_left le]
      exact h.high
    rw [min_eq_right gt.le, h.common s sn gt, k.high]
  rcases le_or_gt s r with le | gt
  · rw [min_eq_right le]
    exact k.low
  rw [min_eq_left gt.le, ← k.common r rn gt, h.low]
lemma forkMove (h : ForkAt w A a b c d s)
    (left : ReturnTo w A i j) (right : ReturnTo w A u v)
    (x : SameReturn w a b i j) (y : SameReturn w c d u v) :
    ForkAt w A i j u v s := by
  have bound := h.bound
  have before := h.before
  have xl := x.1
  have yl := y.1
  refine ⟨left,right,h.nn,by omega,by omega,?_,?_,?_⟩
  · intro t lo hi
    exact (x.2 t lo (by omega)).symm.trans
      ((h.common t lo hi).trans (y.2 t lo (by omega)))
  · exact (x.2 s h.nn (by omega)).symm.trans h.high
  exact (y.2 s h.nn (by omega)).symm.trans h.low

private structure Ranked (w : Line) (A : Marker) (e : ℕ → ℤ) (D price : ℕ → ℕ) : Prop
    extends Coding w A e D where
  lower : ∀ i j, price (D i) < price (D j) ↔
    ∃ s, ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) s
  separates : ∀ i j, price (D i) = price (D j) → D i = D j
namespace Coding
variable (h : Coding w A e D)
include h
lemma compare (act : Actual w B M) (base : 4*B ≤ e 0)
    (i j : ℕ) (ne : D i ≠ D j) :
    ∃ s, ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s ∨
      ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) s :=
  act.fork h.hard (h.step i) (h.step j)
    (base.trans (h.strict.monotone (Nat.zero_le _)))
    (base.trans (h.strict.monotone (Nat.zero_le _)))
    (fun eq => ne ((h.code i j).mpr eq))

theorem prices (finite : FiniteLetters D) (act : Actual w B M)
    (base : 4*B ≤ e 0) : ∃ price, Ranked w A e D price := by
  classical
  obtain ⟨K, cap⟩ := finite
  let rel (x y : ℕ) := ∃ i j, D i = x ∧ D j = y ∧
    ∃ s, ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) s
  have move (i j : ℕ) (lt : rel (D i) (D j)) :
      ∃ s, ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) s := by
    obtain ⟨a,b,lo,hi,t,f⟩ := lt
    exact ⟨t,forkMove f (h.step j) (h.step i)
      ((h.code b j).mp hi) ((h.code a i).mp lo)⟩
  let below (x : ℕ) := (Finset.range K).filter (fun y => rel y x)
  let cost (x : ℕ) := (below x).card
  have price_lt (i j : ℕ) (t : ℤ)
      (f : ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) t) :
      cost (D i) < cost (D j) := by
    apply Finset.card_lt_card
    constructor
    · intro x hx
      obtain ⟨inK, r⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr
      refine ⟨inK, ?_⟩
      obtain ⟨a,b,ha,hb,s,g⟩ := r
      have g' := forkMove g (h.step i) (h.step a)
        ((h.code b i).mp hb) ((h.code a a).mp rfl)
      exact ⟨a,j,ha,rfl,_,forkChain f g'⟩
    intro back
    have hit : D i ∈ below (D j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (cap i),i,j,rfl,rfl,t,f⟩
    obtain ⟨_,bad⟩ := move i i (Finset.mem_filter.mp (back hit)).2
    exact h.different bad rfl
  refine ⟨cost,h,?_,?_⟩
  · intro i j
    constructor
    · intro lt
      have ne : D i ≠ D j := fun v => lt.ne (congrArg cost v)
      obtain ⟨s,f | f⟩ := h.compare act base i j ne
      · exact (not_lt_of_ge lt.le (price_lt j i s f)).elim
      exact ⟨s,f⟩
    rintro ⟨s,f⟩
    exact price_lt i j s f
  intro i j eq
  by_contra ne
  obtain ⟨s,f | f⟩ := h.compare act base i j ne
  · exact (price_lt j i s f).ne eq.symm
  exact (price_lt i j s f).ne eq
end Coding
end F3Trace

namespace Alternating
open F1Rows F3Trace

/- The alternative in which both markers can repeat -/

private structure Both (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ) : Prop where
  actual : Actual w B M
  best : StrongPair w A C
  ac : LiveRow w A C R
  ca : LiveRow w C A S
  left : R.repeats
  right : S.repeats
  base : 4*B ≤ L
  ready : Ready w A C L
  live : ∀ x, L ≤ x → ∀ d, d ≤ 4*B → (Marker.mk x d).recurs w

private def BothSpec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ) : Prop :=
  (Admissible w B M) ∧
  (StrongPairSpec w A C) ∧
  (LiveRowSpec w A C R) ∧
  (LiveRowSpec w C A S) ∧
  (R.repeats) ∧
  (S.repeats) ∧
  (4*B ≤ L) ∧
  (ReadySpec w A C L) ∧
  (∀ x, L ≤ x → ∀ d, d ≤ 4*B → (Marker.mk x d).recurs w)

lemma Both.iff_spec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ) :
    Both w A C R S B M L ↔ BothSpec w A C R S B M L := by
  unfold BothSpec
  simp only [← actual_spec, ← strongPair_spec, ← liveRow_spec, ← Ready.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩

private structure Tour (w : Line) (A C : Marker) (a b c : ℤ) : Prop where
  out : Direct w A C a c
  back : LiveSpan w C A c b
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {a b c d x y z t i j : ℤ}
lemma Tour.step (h : Tour w A C a b c) (g : EndPair w A C) : ReturnTo w A a b := by
  have lt := h.out.later
  have after_ := h.back.1.later
  refine ⟨⟨by omega,h.back.1.hit,?_⟩,h.out.fromA⟩
  intro i lo hit
  rcases lt_trichotomy i c with first | eq | last
  · exact (h.out.empty i lo first hit).elim
  · subst i
    have := g.apart _ _ hit h.out.hit
    have := g.left.pos
    have := g.right.pos
    omega
  exact h.back.1.first i last hit
lemma Tour.len (h : Tour w A C a b c) (g : EndPair w A C) :
    C.len ≤ c-a ∧ A.len ≤ b-c :=
  ⟨h.out.toChange.toUntilEnd.room g, h.back.1.room g.flip⟩
lemma Tour.endLeg (h : Tour w A C a b c)
    (f : Ready w A C L) (late : L ≤ b) :
    ∃ t, c ≤ t ∧ Direct w C A t b := by
  have head : Head w A C b := ⟨c,h.out.hit,h.back.1.toNextEnd⟩
  obtain ⟨t,leg⟩ := head.change
  exact ⟨t,le_of_not_gt (fun lt => leg.empty c lt h.back.1.later h.out.hit),
    leg,(f.ca late leg.toUntilEnd).2⟩
lemma Tour.same (h : Tour w A C a b c) (k : Tour w A C x y z)
    (g : BestPair w A C) (len : b-a = y-x) : SameReturn w a b x y := by
  have eq := h.out.unique g k.out
  have prefix_ := g.chain h.out.span k.out.span eq.le
  have suffix_ := g.flip.chain h.back k.back (by omega)
  have := g.left.pos
  have := g.right.pos
  refine ⟨len, ?_⟩
  intro t tl tr
  rcases lt_or_ge (a+t) c with lt | ge
  · have cp := prefix_ (a+t-c) (by omega) (by omega)
    rwa [show c+(a+t-c) = a+t by omega, show z+(a+t-c) = x+t by omega] at cp
  have cp := suffix_ (a+t-b) (by omega) (by omega)
  rwa [show b+(a+t-b) = a+t by omega, show y+(a+t-b) = x+t by omega] at cp
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma flip : Both w C A S R B M L :=
  ⟨h.actual, flipStrong h.best, h.ca,h.ac,h.right,h.left,h.base,h.ready.flip,h.live⟩
lemma casesOf (u : ReturnTo w A a b) (late : L ≤ a) :
    (∃ c, Slice w A C a b c) ∨ ∃ c, Tour w A C a b c := by
  obtain ⟨c,r⟩ := h.best.oftenC.next a
  have before := r.later
  have span := h.ready.ac (by omega : L ≤ c) (show UntilEnd w A C a c from ⟨r,u.start⟩)
  rcases lt_trichotomy b c with lt | eq | gt
  · exact Or.inl ⟨c,span,u.toNextEnd,lt⟩
  · subst c
    have := h.best.apart _ _ u.hit r.hit
    have := h.best.left.pos
    have := h.best.right.pos
    omega
  right
  have after_ : UntilEnd w C A c b := ⟨u.toNextEnd.middle before.le gt,r.hit⟩
  refine ⟨c,⟨⟨span.1,?_⟩,span.2⟩,h.ready.ca (by omega) after_⟩
  intro i lo hi hit
  have := u.first i lo hit
  omega
lemma direct : ∃ a b, Direct w A C a b := by
  obtain ⟨a,late,hit⟩ := h.best.oftenA L
  obtain ⟨b,nx⟩ := h.best.oftenC.next a
  have head : Head w C A b := ⟨a,hit,nx⟩
  obtain ⟨u,r⟩ := head.change
  have := nx.later
  exact ⟨u,b,r,(h.ready.ac (by omega) r.toUntilEnd).2⟩
lemma bounds (u : ReturnTo w A a b) (late : L ≤ a) : A.len ≤ b-a ∧ b-a < 2*B := by
  refine ⟨u.span h.best.left,?_⟩
  have := h.actual.bp
  have := h.best.left.pos
  have := h.best.right.pos
  rcases h.casesOf u late with ⟨c,s⟩ | ⟨c,v⟩
  · have := s.span.1.short h.actual.toHistory h.best.toEndPair h.best.oftenA
    have := s.internal
    omega
  have := v.out.toChange.toUntilEnd.short h.actual.toHistory h.best.toEndPair h.best.oftenA
  have := v.back.1.short h.actual.toHistory h.best.toEndPair.flip h.best.oftenC
  omega
lemma viaLonger (u : Slice w A C a b c) (v : Tour w A C x y z)
    (late : L ≤ y) :
    b-a < y-x ∧ Tail w w b y (b-a) := by
  obtain ⟨t,le,d⟩ := v.endLeg h.ready late
  obtain ⟨short,_,cp⟩ := u.suffix h.best h.actual h.ca h.right d
  have := (v.len h.best.toEndPair).1
  exact ⟨by omega,cp.sub (le_max_left _ _)⟩
lemma sameSelf (u : Slice w A C a b c) (v : Slice w A C x y z)
    (len : b-a = y-x) : SameReturn w a b x y := by
  obtain ⟨p,q,d⟩ := h.flip.direct
  have r := (u.suffix h.best h.actual h.ca h.right d).2.2.sub (le_max_left _ _)
  have s := (v.suffix h.best h.actual h.ca h.right d).2.2.sub (le_max_left _ _)
  rw [← len] at s
  refine ⟨len,Tail.block ?_⟩
  rw [show a+(b-a) = b by omega,show x+(b-a) = y by omega]
  exact r.trans s.flip
lemma same (u : ReturnTo w A a b) (v : ReturnTo w A x y)
    (late : L ≤ a) (later : L ≤ x) : b-a = y-x ↔ SameReturn w a b x y := by
  refine ⟨fun len => ?_,fun cp => cp.1⟩
  have := u.later
  have := v.later
  rcases h.casesOf u late with ⟨c,s⟩ | ⟨c,p⟩ <;>
    rcases h.casesOf v later with ⟨z,r⟩ | ⟨z,q⟩
  · exact h.sameSelf s r len
  · have := (h.viaLonger s q (by omega)).1
    omega
  · have := (h.viaLonger r p (by omega)).1
    omega
  exact p.same q h.best.toBestPair len
end Both
private def spanLabel (e : ℕ → ℤ) (i : ℕ) : ℕ := (e (i+1)-e i).toNat

private structure Stream (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) : Prop extends Both w A C R S B M L, Trace w A e where
  initial : L ≤ e 0
variable {e : ℕ → ℤ}
lemma Both.stream (h : Both w A C R S B M L) (start : A.ends w a) (late : L ≤ a) :
    ∃ e, Stream w A C R S B M L e ∧ e 0 = a := by
  choose next hn using h.best.oftenA.next
  let e (i : ℕ) := Nat.rec (motive := fun _ => ℤ) a (fun _ z => next z) i
  have hit (i : ℕ) : A.ends w (e i) := by
    cases i with
    | zero => exact start
    | succ i => exact (hn (e i)).hit
  exact ⟨e,⟨h,⟨fun i => ⟨hn (e i),hit i⟩⟩,late⟩,rfl⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma late (k : ℕ) : L ≤ e k :=
  h.initial.trans (h.strict.monotone (Nat.zero_le k))
lemma literal : Coding w A e (spanLabel e) := by
  refine ⟨h.toTrace,h.best.left,?_⟩
  intro m n
  rw [← h.same (h.step m) (h.step n) (h.late m) (h.late n)]
  have := (h.step m).later
  have := (h.step n).later
  unfold spanLabel
  omega
lemma finite : CurlingWords.FiniteLetters (spanLabel e) := by
  refine ⟨(2*B).toNat,?_⟩
  intro i
  have := h.bounds (h.step i) (h.late i)
  have := (h.step i).later
  unfold spanLabel
  omega
lemma priced : ∃ price, Ranked w A e (spanLabel e) price :=
  h.literal.prices h.finite h.actual (h.base.trans h.initial)
end Stream
end Alternating

namespace Alternating
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y z t : ℤ}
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
lemma tour_tally (h : Tour w A C a b c) : tally w C a b = depth w C c b := by
  have := h.out.later
  have eq : spots w C a b = spots w C (c-1) b := by
    ext k
    rw [spot,spot]
    constructor
    · rintro ⟨lo,hit⟩
      have := h.out.first _ lo hit
      exact ⟨by omega,hit⟩
    rintro ⟨lo,hit⟩
    exact ⟨by omega,hit⟩
  unfold depth tally
  rw [eq]
lemma slice_tally (s : Slice w A C a b c) : tally w C a b = 0 := by
  apply Finset.card_eq_zero.mpr
  ext k
  simp only [Finset.notMem_empty, iff_false]
  intro hit
  obtain ⟨lo,cp⟩ := spot.mp hit
  have := s.span.1.first _ lo cp
  have := s.internal
  omega
lemma tour_pos (v : Tour w A C a b c) : 0 < tally w C a b := by
  rw [tour_tally v]
  exact depth_pos v.back
lemma tour_order (g : BestPair w A C) (h : Tour w A C a b c) (k : Tour w A C x y z) :
    tally w C a b ≤ tally w C x y ↔ b-a ≤ y-x := by
  rw [tour_tally h, tour_tally k, depth_le g h.back k.back]
  have := h.out.unique g k.out
  omega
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
private noncomputable def cap (w : Line) (C : Marker) (S : Row) : ℕ :=
  depth w C S.a S.c
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma cap_two : 2 ≤ cap w C S := by
  obtain ⟨i,lo,hi,hit⟩ := h.right
  rw [h.ca.word] at hit
  obtain ⟨x,r⟩ := h.best.oftenC.next S.a
  have le := r.first i lo (h.ca.hit.mp hit)
  have u : Slice w C A S.a x S.c := ⟨h.ca.line,r,by omega⟩
  have := depth_pos u.piece
  unfold cap
  rw [depth_step u]
  omega
lemma upper (u : LiveSpan w C A c b) : depth w C c b ≤ cap w C S :=
  (depth_le h.best.toBestPair u h.ca.line).mpr (h.ca.max u)
lemma limit (u : ReturnTo w A a b) (late : L ≤ a) : tally w C a b ≤ cap w C S := by
  rcases h.casesOf u late with ⟨_,s⟩ | ⟨_,v⟩
  · rw [slice_tally s]
    exact Nat.zero_le _
  rw [tour_tally v]
  exact h.upper v.back
end Both
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords

/- Restricting the labels above the first rise -/

private noncomputable def counts (w : Line) (C : Marker) (e : ℕ → ℤ) (i : ℕ) : ℕ :=
  tally w C (e i) (e (i+1))
namespace Stream
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y z t : ℤ}
  {e : ℕ → ℤ} {N n i j : ℕ}
variable (h : Stream w A C R S B M L e)
include h
lemma index (hit : A.ends w b) (late : e N < b) :
    ∃ i, N ≤ i ∧ e (i+1) = b := by
  obtain ⟨k,le⟩ := h.beyond b
  obtain ⟨i,_,eq⟩ := h.cover hit ((h.strict.monotone (Nat.zero_le N)).trans late.le) le
  have lt : N < i := h.strict.lt_iff_lt.mp (by rwa [eq])
  exact ⟨i-1,by omega,by rwa [show i-1+1 = i by omega]⟩
lemma locate (u : UntilEnd w C A c b) (late : e N < c) :
    ∃ i z, N ≤ i ∧ e (i+1) = b ∧ z ≤ c ∧ Tour w A C (e i) b z := by
  obtain ⟨i,le,eq⟩ := h.index u.hit (late.trans u.later)
  have r := h.step i
  rw [eq] at r
  have lt : e i < c := by
    rcases lt_trichotomy (e i) c with lo | tie | hi
    · exact lo
    · have := h.best.apart _ _ r.start u.fromA
      have := h.best.left.pos
      have := h.best.right.pos
      omega
    have := u.first _ hi r.start
    have := r.later
    omega
  rcases h.casesOf r (h.late i) with ⟨t,s⟩ | ⟨z,v⟩
  · have := s.span.1.first _ lt u.fromA
    have := s.internal
    have := u.later
    omega
  exact ⟨i,z,le,eq,v.out.first _ lt u.fromA,v⟩
lemma atHead (u : UntilEnd w C A c b) (late : e N < c) (first : Head w C A c) :
    ∃ i, N ≤ i ∧ e (i+1) = b ∧ Tour w A C (e i) b c := by
  obtain ⟨i,z,le,eq,lo,v⟩ := h.locate u late
  obtain ⟨a,atA,next⟩ := first
  have l : a ≤ e i := by
    by_contra! lt
    have := (v.step h.best.toEndPair).first _ lt atA
    have := u.later
    have := next.later
    omega
  have hi := next.first _ (l.trans_lt v.out.later) v.out.hit
  have tie : z = c := le_antisymm lo hi
  exact ⟨i,le,eq,tie ▸ v⟩
lemma realize (pos : 0 < n) (le : n ≤ cap w C S) : Present (counts w C e) n := by
  intro N
  rcases eq_or_lt_of_le le with eq | lt
  · obtain ⟨b,late,hit⟩ := h.ca.line.2 (e N+(S.c-S.a)+1)
    have r := h.ca.line.1.transfer h.best.toEndPair.flip hit
    obtain ⟨i,z,li,copy,lz,v⟩ := h.locate (N := N) r (by omega)
    have top := h.ca.max v.back
    unfold Row.span at top
    refine ⟨i,li,?_⟩
    unfold counts
    rw [copy,tour_tally v,eq]
    exact (depth_eq h.best.toBestPair v.back h.ca.line).mpr (by omega)
  obtain ⟨a,c,_,u,dep⟩ := proper_depth h.best.toLivePair h.ca.line pos lt
  obtain ⟨b,late,hit,first⟩ :=
    u.head (flipStrong h.best) h.actual h.ac h.left (e N+(S.c-c)+1)
  have r := u.copy h.best.toEndPair.flip hit
  obtain ⟨i,li,copy,v⟩ := h.atHead (N := N) r (by omega) first
  refine ⟨i,li,?_⟩
  unfold counts
  rw [copy,tour_tally v,← dep]
  exact (depth_eq h.best.toBestPair v.back u.piece).mpr (by omega)
lemma count_bound (i : ℕ) : counts w C e i ≤ cap w C S :=
  h.limit (h.step i) (h.late i)
lemma positive (hi : 0 < counts w C e i) :
    ∃ c, Tour w A C (e i) (e (i+1)) c := by
  rcases h.casesOf (h.step i) (h.late i) with ⟨c,u⟩ | v
  · exact (hi.ne' (slice_tally u)).elim
  exact v
lemma zero (hi : counts w C e i = 0) :
    ∃ c, Slice w A C (e i) (e (i+1)) c := by
  rcases h.casesOf (h.step i) (h.late i) with u | ⟨c,v⟩
  · exact u
  exact ((tour_pos v).ne' hi).elim
lemma label_le (hi : 0 < counts w C e i) (hj : 0 < counts w C e j) :
    spanLabel e i ≤ spanLabel e j ↔ counts w C e i ≤ counts w C e j := by
  obtain ⟨c,u⟩ := h.positive hi
  obtain ⟨z,v⟩ := h.positive hj
  unfold counts spanLabel
  rw [tour_order h.best.toBestPair u v]
  have := (h.step i).later
  have := (h.step j).later
  omega
lemma self_short (hi : counts w C e i = 0) (hj : 0 < counts w C e j) :
    spanLabel e i < spanLabel e j := by
  obtain ⟨c,u⟩ := h.zero hi
  obtain ⟨z,v⟩ := h.positive hj
  have := (h.viaLonger u v (h.late (j+1))).1
  have := (h.step i).later
  unfold spanLabel
  omega
lemma count_unique (eq : spanLabel e i = spanLabel e j) :
    counts w C e i = counts w C e j := by
  rcases Nat.eq_zero_or_pos (counts w C e i) with a|a <;>
    rcases Nat.eq_zero_or_pos (counts w C e j) with b|b
  · exact a.trans b.symm
  · exact ((h.self_short a b).ne eq).elim
  · exact ((h.self_short b a).ne eq.symm).elim
  exact le_antisymm ((h.label_le a b).mp eq.le) ((h.label_le b a).mp eq.ge)
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t r u f k : ℤ}
lemma sharpSelf (s : Slice w A C a b c) (o : Direct w C A x y) (g : StrongPair w A C)
    (act : Actual w B M) (row : LiveRow w C A S) (rep : S.repeats)
    (cp : Tail w w b y d) : d < b-a+A.len ∧ d < y-x+C.len := by
  obtain ⟨sa,sx,_⟩ := s.suffix g act row rep o
  have ba := s.next.later
  have yx := o.later
  have pa := g.left.pos
  have pc := g.right.pos
  constructor
  · by_contra! le
    have hit := s.span.1.fromA.copy cp (by omega) ba.le
    have := g.apart _ _ hit o.fromA
    have := o.first _ (by omega) hit
    omega
  by_contra! le
  have hit := o.fromA.copy cp.flip (by omega) yx.le
  have := g.apart _ _ s.span.1.fromA hit
  have := s.span.1.first _ (by omega) hit
  have := s.internal
  omega
lemma previous (s : LiveSpan w C A z y) (hit : C.ends w r) (lo : z < r) (hi : r < y) :
    ∃ t, z ≤ t ∧ Slice w C A t r y := by
  classical
  have ex : ∃ n : ℕ, z ≤ r-n ∧ r-n < r ∧ C.ends w (r-n) := by
    refine ⟨(r-z).toNat,by omega,by omega,?_⟩
    rw [show r-↑(r-z).toNat = z by omega]
    exact s.1.fromA
  obtain ⟨left,right,atT⟩ := Nat.find_spec ex
  refine ⟨_,left,span_inside s left (right.trans hi) atT,⟨right,hit,?_⟩,hi⟩
  intro j late atJ
  by_contra! lt
  have := Nat.find_min' ex (m := (r-j).toNat)
    ⟨by omega,by omega,by rwa [show r-↑(r-j).toNat = j by omega]⟩
  omega
lemma putTail (v : Tail w w b y d) (s : Tail w w c z k)
    (eq : b-c = y-z) (le : b-c ≤ d) : Tail w w b y (b-c+k) := by
  intro i lo hi
  rcases le_or_gt c (b+i) with l | l
  · exact v _ (by omega) hi
  rw [show b+i = c+(b+i-c) by omega,show y+i = z+(b+i-c) by omega]
  exact s _ (by omega) (by omega)
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma aligned (v : Tour w A C a b c) (p : Tour w A C x y z)
    (lt : b-a < y-x) :
    ∃ t r, z ≤ t ∧ Slice w C A t r y ∧ b-c = y-r ∧
      Tail w w b y (b-c+C.len) := by
  have eq := v.out.unique h.best.toBestPair p.out
  have cp := h.best.toBestPair.flip.chain v.back p.back (by omega)
  have hit := v.back.1.transfer h.best.toEndPair.flip cp
  obtain ⟨t,le,s⟩ := previous p.back hit.fromA (by omega) hit.later
  exact ⟨t,_,le,s,by omega,cp⟩
lemma sharpTour (v : Tour w A C a b c) (s : Slice w C A t r y)
    (eq : b-c = y-r) (cp : Tail w w b y d) :
    d < b-a+A.len ∧ d < y-t+C.len := by
  have := v.back.1.later
  have mid := cp.back (k := b-c) (by omega)
  rw [show b-(b-c) = c by omega,show y-(b-c) = r by omega] at mid
  have := sharpSelf s v.out (flipStrong h.best) h.actual h.ac h.left mid.flip
  omega
lemma sharp (v : Tour w A C a b c) (p : Tour w A C x y z)
    (lt : b-a < y-x) (cp : Tail w w b y d) :
    d < b-a+A.len ∧ d < y-z+C.len := by
  obtain ⟨t,r,l,s,eq,_⟩ := h.aligned v p lt
  have := h.sharpTour v s eq cp
  omega
end Both
end Alternating

section
namespace F1Rows
namespace Projection

/- Excluding a return strictly between the preferred label and its first rise -/

private def tag (A C : Marker) (v : Bool) : Marker := if v then C else A
variable {w : Line} {A C : Marker} {b b' : Bool} {x y : ℕ → Bool} {e f : ℕ → ℤ}
  {i j m n k : ℕ} {a c d r t u v : ℤ}
lemma hard (g : EndPair w A C) (b : Bool) : HardEnd w (tag A C b) := by
  cases b
  · exact g.left
  · exact g.right
lemma same (g : EndPair w A C) (p : (tag A C b).ends w t)
    (q : (tag A C b').ends w t) : b = b' := by
  have pa := g.left.pos
  have pc := g.right.pos
  cases b <;> cases b'
  · rfl
  · have := g.apart t t p q
    omega
  · have := g.apart t t q p
    omega
  · rfl
lemma space (g : EndPair w A C) (p : (tag A C b).ends w t)
    (q : (tag A C b').ends w u) (lt : t < u) : t ≤ u-(tag A C b').len := by
  have pa := g.left.pos
  have pc := g.right.pos
  cases b <;> cases b'
  · exact g.left.distance p q lt
  · change t ≤ u-C.len
    have := g.apart t u p q
    omega
  · change t ≤ u-A.len
    have := g.apart u t q p
    omega
  · exact g.right.distance p q lt

private structure Edge (w : Line) (A C : Marker) (b b' : Bool) (t u : ℤ) : Prop where
  left : (tag A C b).ends w t
  right : (tag A C b').ends w u
  lt : t < u
  gap : ∀ i, t < i → i < u → ∀ s, ¬ (tag A C s).ends w i

private def taggedHit (w : Line) (A C : Marker) (b : Bool) (t : ℤ) :=
  if b then C.ends w t else A.ends w t

lemma taggedHit_iff (w : Line) (A C : Marker) (b : Bool) (t : ℤ) :
    (tag A C b).ends w t ↔ taggedHit w A C b t := by
  cases b <;> rfl

private def EdgeSpec (w : Line) (A C : Marker) (b b' : Bool) (t u : ℤ) : Prop :=
  (taggedHit w A C b t) ∧
  (taggedHit w A C b' u) ∧
  (t < u) ∧
  (∀ i, t < i → i < u → ∀ s, ¬ taggedHit w A C s i)

lemma Edge.iff_spec (w : Line) (A C : Marker) (b b' : Bool) (t u : ℤ) :
    Edge w A C b b' t u ↔ EdgeSpec w A C b b' t u := by
  unfold EdgeSpec
  simp only [← taggedHit_iff]
  exact ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩,
    fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩

lemma Edge.copy (h : Edge w A C b b' t u) (g : EndPair w A C)
    (cp : Tail w w a c d) (lo : a-d ≤ t-(tag A C b).len) (hi : u ≤ a) :
    Edge w A C b b' (c-(a-t)) (c-(a-u)) := by
  have pos := (hard g b).pos
  have order := h.lt
  have room := space g h.left h.right order
  have left := h.left.copy cp lo (by omega)
  have right := h.right.copy cp (by omega) hi
  refine ⟨left,right,by omega,?_⟩
  intro i l r s hit
  have hold := space g left hit l
  have moved := hit.copy cp.flip (by omega) (by omega)
  exact h.gap _ (by omega) (by omega) s moved

private structure Chain (w : Line) (A C : Marker) (e : ℕ → ℤ) (x : ℕ → Bool) (n : ℕ) : Prop where
  hit : ∀ i ≤ n, (tag A C (x i)).ends w (e i)
  edge : ∀ i < n, Edge w A C (x i) (x (i+1)) (e i) (e (i+1))
private def size (A C : Marker) (e : ℕ → ℤ) (x : ℕ → Bool) (n : ℕ) : ℤ :=
  e n-e 0+(tag A C (x 0)).len
private def lift (A C : Marker) (e : ℕ → ℤ) (x : ℕ → Bool) (n : ℕ) : Marker :=
  ⟨e n,size A C e x n⟩
private def shift (e : ℕ → ℤ) (n : ℕ) (t : ℤ) (i : ℕ) : ℤ := t-(e n-e i)
namespace Chain
variable (h : Chain w A C e x n)
include h
lemma sub (le : m ≤ n) : Chain w A C e x m :=
  ⟨fun i hi => h.hit i (by omega),fun i hi => h.edge i (by omega)⟩
lemma strict (lt : i < j) (le : j ≤ n) : e i < e j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have last := (h.edge j (by omega)).lt
    rcases eq_or_lt_of_le (show i ≤ j by omega) with eq|low
    · subst i
      exact last
    exact lt_trans (ih low (by omega)) last
lemma mono (l : i ≤ j) (r : j ≤ n) : e i ≤ e j := by
  rcases eq_or_lt_of_le l with eq|lt
  · exact le_of_eq (congrArg e eq)
  exact (h.strict lt r).le
lemma room (g : EndPair w A C) (hi : i ≤ n) :
    e 0-(tag A C (x 0)).len ≤ e i-(tag A C (x i)).len := by
  by_cases zero : i = 0
  · rw [zero]
  have := (hard g (x 0)).pos
  have := space g (h.hit 0 (by omega)) (h.hit i hi) (h.strict (by omega) hi)
  omega
lemma cover (g : EndPair w A C) (atT : (tag A C b).ends w t)
    (lo : e 0-(tag A C (x 0)).len < t) (hi : t ≤ e n) :
    ∃ i ≤ n, e i = t ∧ x i = b := by
  induction n with
  | zero =>
    have eq : e 0 = t := by
      by_contra! ne
      have := space g atT (h.hit 0 le_rfl) (by omega)
      omega
    exact ⟨0,le_rfl,eq,same g (by rw [← eq]; exact h.hit 0 le_rfl) atT⟩
  | succ n ih =>
    by_cases low : t ≤ e n
    · obtain ⟨i,le,eq,key⟩ := ih (h.sub (by omega)) low
      exact ⟨i,by omega,eq,key⟩
    have eq : e (n+1) = t := by
      by_contra! ne
      exact (h.edge n (by omega)).gap t (by omega) (by omega) _ atT
    exact ⟨n+1,le_rfl,eq,same g (by rw [← eq]; exact h.hit _ le_rfl) atT⟩
lemma copy (g : EndPair w A C) (cp : (lift A C e x n).ends w t) :
    Chain w A C (shift e n t) x n := by
  change Tail w w (e n) t (e n-e 0+(tag A C (x 0)).len) at cp
  refine ⟨?_,?_⟩
  · intro i hi
    have := h.room g hi
    exact (h.hit i hi).copy cp (by omega) (h.mono hi le_rfl)
  intro i hi
  have := h.room g hi.le
  exact (h.edge i hi).copy g cp (by omega)
    (h.mono (show i+1 ≤ n by omega) le_rfl)
lemma lift_size (g : EndPair w A C) : 0 < (lift A C e x n).len := by
  have := (hard g (x 0)).pos
  have := h.mono (show 0 ≤ n by omega) le_rfl
  change 0 < e n-e 0+(tag A C (x 0)).len
  omega
end Chain
end Projection
end F1Rows
end

section
namespace F1Rows
namespace Projection
variable {w : Line} {A C : Marker} {b b' : Bool} {R S : Row}
  {a c i j t u v B M L : ℤ}
lemma neg_tag (A C : Marker) (b : Bool) : tag C A (!b) = tag A C b := by
  cases b <;> rfl
lemma tag_live (g : LivePair w A C) (b : Bool) :
    LivePair w (tag A C b) (tag A C (!b)) := by
  cases b
  · exact g
  · exact g.flip
lemma Edge.flip (h : Edge w A C b b' t u) : Edge w C A (!b) (!b') t u := by
  refine ⟨by rw [neg_tag]; exact h.left,by rw [neg_tag]; exact h.right,h.lt,?_⟩
  intro i lo hi s hit
  exact h.gap i lo hi (!s) (by rwa [neg_tag C A s])
lemma Edge.self (h : Edge w A C b b t u) : ReturnTo w (tag A C b) t u :=
  ⟨⟨h.lt,h.right,fun i l e => le_of_not_gt (fun r => h.gap i l r b e)⟩,h.left⟩
lemma Edge.change (h : Edge w A C b (!b) t u) :
    Change w (tag A C b) (tag A C (!b)) t u :=
  ⟨⟨⟨h.lt,h.right,fun i l e => le_of_not_gt (fun r => h.gap i l r (!b) e)⟩,h.left⟩,
    fun i l r => h.gap i l r b⟩
lemma Edge.of_change (h : Change w A C t u) : Edge w A C false true t u := by
  refine ⟨h.fromA,h.hit,h.later,?_⟩
  intro i l r s hit
  cases s
  · exact h.empty i l r hit
  · exact (not_le_of_gt r) (h.first _ l hit)
lemma Edge.turn (h : Edge w A C false true t u) : Change w A C t u :=
  Edge.change (b := false) h
lemma Edge.direct (h : Edge w A C false true t u)
    (r : Ready w A C L) (hi : L ≤ u) : Direct w A C t u :=
  ⟨h.turn,(r.ac hi h.turn.toUntilEnd).2⟩
lemma Edge.slice (h : Edge w A C false false t u) (g : LivePair w A C)
    (r : Ready w A C L) (hi : L ≤ t) : ∃ c, Slice w A C t u c := by
  obtain ⟨c,p⟩ := g.oftenC.next t
  have lt := p.later
  have step := h.lt
  have cut : u < c := by
    have pc := g.right.pos
    have pa := g.left.pos
    have := g.apart _ _ h.right p.hit
    by_contra! small
    exact h.gap c lt (by omega) true p.hit
  exact ⟨c,r.ac (by omega) ⟨p,h.left⟩,h.self.toNextEnd,cut⟩
lemma Edge.bound (h : Edge w A C b b' t u) (g : LivePair w A C)
    (v : Actual w B M) : u-t < B := by
  have q := tag_live g b
  obtain ⟨c,atC⟩ := q.oftenC.next t
  have count : UntilEnd w (tag A C b) (tag A C (!b)) t c := ⟨atC,h.left⟩
  have upper : u ≤ c :=
    le_of_not_gt fun lt => h.gap c atC.later lt _ atC.hit
  have := count.short v.toHistory q.toEndPair q.oftenA
  have := q.left.pos
  omega
lemma Edge.beyond (g : LivePair w A C) (atT : (tag A C b).ends w t) :
    ∃ u b', Edge w A C b b' t u := by
  obtain ⟨a,p⟩ := g.oftenA.next t
  obtain ⟨c,q⟩ := g.oftenC.next t
  rcases le_total a c with le|le
  · refine ⟨a,false,atT,p.hit,p.later,?_⟩
    intro i lo hi s hit
    cases s
    · exact (not_le_of_gt hi) (p.first _ lo hit)
    · exact (not_le_of_gt (hi.trans_le le)) (q.first _ lo hit)
  refine ⟨c,true,atT,q.hit,q.later,?_⟩
  intro i lo hi s hit
  cases s
  · exact (not_le_of_gt (hi.trans_le le)) (p.first _ lo hit)
  · exact (not_le_of_gt hi) (q.first _ lo hit)
lemma Edge.unique (h : Edge w A C b b' t u)
    {z : Bool} (other : Edge w A C b z t v) (g : EndPair w A C) :
    u = v ∧ b' = z := by
  rcases lt_trichotomy u v with lt|eq|gt
  · exact (other.gap _ h.lt lt _ h.right).elim
  · subst v
    exact ⟨rfl,same g h.right other.right⟩
  exact (h.gap _ other.lt gt _ other.right).elim
lemma direct_exists (g : LivePair w A C) (r : Ready w A C L) :
    ∃ t u, L ≤ t ∧ Direct w A C t u := by
  obtain ⟨y,late,atY⟩ := g.oftenA L
  obtain ⟨u,first_⟩ := g.oftenC.next y
  have head : Head w C A u := ⟨_,atY,first_⟩
  obtain ⟨t,change_⟩ := head.change
  have lateT : y ≤ t := by
    by_contra! bad
    exact change_.empty y bad first_.later atY
  exact ⟨t,u,late.trans lateT,change_,(r.ac (late.trans first_.later.le) change_.toUntilEnd).2⟩
end Projection
end F1Rows
end

section
namespace F1Rows
namespace Projection

private structure Split (w : Line) (t u a c d : ℤ) : Prop where
  nn : 0 ≤ d
  bound : t+d < u
  before : a+d < c
  common : Block w w t a d
  high : w (t+d) = 3
  low : w (a+d) = 2

private def SplitSpec (w : Line) (t u a c d : ℤ) : Prop :=
  (0 ≤ d) ∧
  (t+d < u) ∧
  (a+d < c) ∧
  (Block w w t a d) ∧
  (w (t+d) = 3) ∧
  (w (a+d) = 2)

lemma Split.iff_spec (w : Line) (t u a c d : ℤ) :
    Split w t u a c d ↔ SplitSpec w t u a c d := by
  unfold SplitSpec
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6⟩

private def Switches (w : Line) (A C : Marker) : Prop :=
  ∃ L, ∀ t u a c, L ≤ t → L ≤ a → Edge w A C false false t u →
    Edge w A C false true a c → ∃ d, Split w t u a c d

private def SwitchesSpec (w : Line) (A C : Marker) : Prop :=
  ∃ L, ∀ t u a c, L ≤ t → L ≤ a → EdgeSpec w A C false false t u →
    EdgeSpec w A C false true a c → ∃ d, SplitSpec w t u a c d

lemma Switches.iff_spec (w : Line) (A C : Marker) :
    Switches w A C ↔ SwitchesSpec w A C := by
  unfold Switches SwitchesSpec
  simp only [← Edge.iff_spec, ← Split.iff_spec]

variable {w : Line} {A C : Marker} {b b' s : Bool} {t u a c d i j r v f B M : ℤ}
lemma Edge.prefix_free (h : Edge w A C b b' t u) (g : EndPair w A C)
    (k : Edge w A C b s a c) (le : u-t ≤ c-a) (cp : Block w w t a (u-t)) :
    u-t = c-a ∧ b' = s := by
  have room := space g h.left h.right h.lt
  have order := h.lt
  have e := cp.tail
  rw [show t+(u-t) = u by omega] at e
  have hit := h.right.transfer e (by omega)
  have eq : a+(u-t) = c := by
    by_contra ne
    exact k.gap _ (by omega) (by omega) _ hit
  rw [eq] at hit
  exact ⟨by omega,same g hit k.right⟩
lemma Edge.same_prefix (h : Edge w A C b b' t u) (g : EndPair w A C)
    (k : Edge w A C b s a c) (lo : u-t ≤ r ∨ c-a ≤ r) (cp : Block w w t a r) :
    SameReturn w t u a c ∧ b' = s := by
  rcases le_total (u-t) (c-a) with le|le
  · have p := cp.sub (show u-t ≤ r by omega)
    have f := h.prefix_free g k le p
    exact ⟨⟨f.1,p⟩,f.2⟩
  have p := cp.flip.sub (show c-a ≤ r by omega)
  have f := k.prefix_free g h le p
  exact ⟨SameReturn.flip ⟨f.1,p⟩,f.2.symm⟩
lemma Edge.next_return (h : Edge w A C b b' t u) (g : LivePair w A C) :
    ∃ v, ReturnTo w (tag A C b) t v := by
  obtain ⟨v,k⟩ := (tag_live g b).oftenA.next t
  exact ⟨v,k,h.left⟩
lemma Edge.first (h : Edge w A C b b' t u) (r : ReturnTo w (tag A C b) t v) :
    u ≤ v := le_of_not_gt fun lt => h.gap _ r.later lt _ r.hit
lemma Edge.split (h : Edge w A C b b' t u) (g : EndPair w A C)
    (k : Edge w A C b s a c) (p : ForkAt w (tag A C b) t v a f d)
    (ne : ¬ (SameReturn w t u a c ∧ b' = s)) : Split w t u a c d := by
  have short : ¬ (u-t ≤ d ∨ c-a ≤ d) := fun le => ne (h.same_prefix g k le p.common)
  exact ⟨p.nn,by omega,by omega,p.common,p.high,p.low⟩
lemma Edge.split_self (h : Edge w A C b b t u) (g : EndPair w A C)
    (k : Edge w A C b s a c) (p : ForkAt w (tag A C b) t u a f d) :
    Split w t u a c d := by
  have bound := p.bound
  apply h.split g k p
  rintro ⟨⟨eq,cp⟩,_⟩
  have := cp d p.nn (by omega)
  have := p.high
  have := p.low
  omega
lemma Split.opposite (h : Split w t u a c d) (k : Split w a c t u r) : False := by
  rcases lt_trichotomy d r with lt|eq|gt
  · have := k.common d h.nn lt
    have := h.low
    have := h.high
    omega
  · subst r
    have := h.low
    have := k.high
    omega
  have := h.common r k.nn gt
  have := k.low
  have := k.high
  omega
lemma Split.move (h : Split w t u a c d) (x : SameReturn w t u i j)
    (y : SameReturn w a c v f) : Split w i j v f d := by
  have bound := h.bound
  have before := h.before
  have xl := x.1
  have yl := y.1
  refine ⟨h.nn,by omega,by omega,?_,?_,?_⟩
  · intro z lo hi
    exact (x.2 z lo (by omega)).symm.trans
      ((h.common z lo hi).trans (y.2 z lo (by omega)))
  · exact (x.2 d h.nn (by omega)).symm.trans h.high
  exact (y.2 d h.nn (by omega)).symm.trans h.low
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating F3Trace
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {b : Bool}
  {e : ℕ → ℤ} {L B M t u a c d i j : ℤ}
lemma step_of_slice (s : Slice w A C a c d) : Edge w A C false false a c := by
  refine ⟨s.span.1.fromA,s.next.hit,s.next.later,?_⟩
  intro x lo hi z hit
  cases z
  · exact (not_le_of_gt hi) (s.next.first _ lo hit)
  exact (not_le_of_gt (hi.trans s.internal)) (s.span.1.first _ lo hit)
lemma direct_same (g : BestPair w A C) (u : Direct w A C a c) (v : Direct w A C i j) :
    SameReturn w a c i j := by
  have eq := u.unique g v
  have pos := g.left.pos
  refine ⟨eq,Tail.block ?_⟩
  rw [show a+(c-a) = c by omega,show i+(c-a) = j by omega]
  exact (g.chain u.span v.span eq.le).sub (by omega)
lemma initial_stream (h : Both w A C R S B M L) :
    ∃ e, Stream w A C R S B M L e ∧
      ∀ a c, L ≤ a → ReturnTo w A a c → ∃ j, e j = a ∧ e (j+1) = c := by
  obtain ⟨x,nx⟩ := h.best.oftenA.next (L-1)
  obtain ⟨e,s,eq⟩ := h.stream nx.hit (by have := nx.later; omega)
  refine ⟨e,s,?_⟩
  intro a c late u
  obtain ⟨i,bound⟩ := s.toTrace.beyond a
  have lo := nx.first a (by omega) u.start
  obtain ⟨j,_,ej⟩ := s.toTrace.cover u.start (by omega) bound
  have r := (s.step j).toNextEnd
  rw [ej] at r
  exact ⟨j,ej,r.unique u.toNextEnd⟩
private def Cheapest (w : Line) (A : Marker) (L t u : ℤ) : Prop :=
  ∀ a c, L ≤ a → ReturnTo w A a c →
    SameReturn w t u a c ∨ ∃ d, ForkAt w A a c t u d
lemma cheapest_exists (h : Both w A C R S B M L) :
    ∃ t u, L ≤ t ∧ ReturnTo w A t u ∧ Cheapest w A L t u := by
  classical
  obtain ⟨e,s,all⟩ := initial_stream h
  obtain ⟨p,prices⟩ := s.priced
  have ex : ∃ n, ∃ i, p (spanLabel e i) = n := ⟨_,0,rfl⟩
  obtain ⟨i,eq⟩ := Nat.find_spec ex
  refine ⟨e i,e (i+1),s.late i,s.step i,?_⟩
  intro a c late u
  obtain ⟨j,rfl,rfl⟩ := all _ _ late u
  have le : p (spanLabel e i) ≤ p (spanLabel e j) :=
    eq.trans_le (Nat.find_min' ex ⟨j,rfl⟩)
  rcases le.eq_or_lt with same|lt
  · exact Or.inl ((s.literal.code i j).mp (prices.separates i j same))
  exact Or.inr ((prices.lower i j).mp lt)

private structure LowSelf (w : Line) (A C : Marker) (L t u : ℤ) : Prop where
  late : L ≤ t
  step : Edge w A C false false t u
  least : Cheapest w A L t u
lemma low_or_change (h : Both w A C R S B M L) :
    (∃ t u, LowSelf w A C L t u) ∨
    ∀ t u a c, L ≤ t → L ≤ a → Edge w A C false false t u →
      Edge w A C false true a c → ∃ d, Split w t u a c d := by
  obtain ⟨i,j,late,r,least⟩ := cheapest_exists h
  rcases h.casesOf r late with ⟨k,s⟩|⟨k,v⟩
  · exact Or.inl ⟨i,j,late,step_of_slice s,least⟩
  right
  intro t u a c lt la self change_
  have toC := Edge.of_change v.out.toChange
  have ne : ¬ SameReturn w i j t u := by
    intro eq
    have eq' := eq.1
    have := toC.first r
    exact Bool.noConfusion (toC.same_prefix h.best.toEndPair self
      (Or.inl (by omega)) eq.2).2
  obtain ⟨d,fork⟩ := (least _ _ lt self.self).resolve_left ne
  have eq := direct_same h.best.toBestPair v.out
    (change_.direct h.ready (la.trans change_.lt.le))
  have refl : SameReturn w t u t u := ⟨rfl,fun _ _ _ => rfl⟩
  exact ⟨d,(self.split_self h.best.toEndPair toC fork).move refl eq⟩

theorem low_of_not_switches (h : Both w A C R S B M L) (ns : ¬ Switches w A C) :
    ∃ t u, LowSelf w A C L t u :=
  (low_or_change h).resolve_right fun r => ns ⟨L,r⟩
lemma LowSelf.compare (h : LowSelf w A C L t u) (g : LivePair w A C)
    (late : L ≤ a) (k : Edge w A C false b a c) :
    (SameReturn w t u a c ∧ false = b) ∨ ∃ d, Split w a c t u d := by
  obtain ⟨j,r⟩ := k.next_return g
  rcases h.least a j late r with eq|⟨d,f⟩
  · exact Or.inl (h.step.same_prefix g.toEndPair k (Or.inl le_rfl) eq.2)
  right
  refine ⟨d,k.split g.toEndPair h.step f ?_⟩
  rintro ⟨⟨l,cp⟩,_⟩
  have := f.before
  have := cp d f.nn (by omega)
  have := f.low
  have := f.high
  omega
lemma LowSelf.switch_high (h : LowSelf w A C L t u) (g : LivePair w A C)
    (late : L ≤ a) (k : Edge w A C false true a c) :
    ∃ d, Split w a c t u d :=
  (h.compare g late k).resolve_left fun bad => Bool.noConfusion bad.2
lemma LowSelf.again (p : LowSelf w A C L t u) (h : Both w A C R S B M L) (N : ℤ) :
    ∃ i j, N ≤ i ∧ Edge w A C false false i j ∧ SameReturn w t u i j := by
  have lim := h.bounds p.step.self p.late
  have := p.step.lt
  obtain ⟨x,late,cp⟩ := h.live u (by have := p.late; omega) (u-t+A.len)
    (by omega) (N+(u-t))
  change Tail w w u x (u-t+A.len) at cp
  have k := p.step.copy h.best.toEndPair cp
    (by change u-(u-t+A.len) ≤ t-A.len; omega) le_rfl
  rw [sub_self,sub_zero] at k
  have := h.best.left.pos
  refine ⟨x-(u-t),x,by omega,k,by omega,Tail.block ?_⟩
  rw [show t+(u-t) = u by omega,show x-(u-t)+(u-t) = x by omega]
  exact cp.sub (by omega)
lemma LowSelf.no_switches (p : LowSelf w A C L t u) (h : Both w A C R S B M L) :
    ¬ Switches w A C := by
  rintro ⟨N,law⟩
  obtain ⟨i,j,late,k,eq⟩ := p.again h N
  obtain ⟨a,c,base,sw⟩ := direct_exists h.best.toLivePair
    (show Ready w A C (max L N) from
      ⟨fun {_ _} hi => h.ready.ac (by omega),fun {_ _} hi => h.ready.ca (by omega)⟩)
  have turn := Edge.of_change sw.toChange
  obtain ⟨d,hi⟩ := law i j a c late (by omega) k turn
  obtain ⟨f,lo⟩ := p.switch_high h.best.toLivePair (by omega) turn
  exact hi.opposite (lo.move ⟨rfl,fun _ _ _ => rfl⟩ eq)

theorem switch_law (h : Both w A C R S B M L) (yes : Switches w A C)
    (lt : L ≤ t) (la : L ≤ a) (s : Edge w A C false false t u)
    (v : Edge w A C false true a c) : ∃ d, Split w t u a c d := by
  rcases low_or_change h with ⟨_,_,p⟩|law
  · exact (p.no_switches h yes).elim
  exact law t u a c lt la s v
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
private def BlockRun (w : Line) (A C : Marker) (a b : ℤ) (i : ℕ) : Prop :=
  ∃ x y, Tour w C A a y x ∧ Direct w A C b y ∧ Alternating.tally w A a y = i
private def Twins (w : Line) (A C : Marker) (i j : ℕ) : Prop :=
  ∀ N, ∃ a b c, N ≤ a ∧ BlockRun w A C a b i ∧ BlockRun w C A b c j
private def Three (w : Line) (A C : Marker) (i j k : ℕ) : Prop :=
  ∀ N, ∃ a b c d, N ≤ a ∧ BlockRun w A C a b i ∧
    BlockRun w C A b c j ∧ BlockRun w A C c d k
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y t u : ℤ}
  {i j k : ℕ}
lemma same_source (f : Direct w A C a y) (g : Direct w A C b y) : a = b := by
  rcases lt_trichotomy a b with lt|eq|gt
  · exact (f.empty b lt g.later g.fromA).elim
  · exact eq
  exact (g.empty a gt f.later f.fromA).elim
lemma tour_inside (p : Tour w C A a y x) (r : Direct w A C b y) : x ≤ b :=
  le_of_not_gt fun lt => r.empty _ lt p.back.1.later p.out.hit
namespace BlockRun
variable (h : BlockRun w A C a b i)
include h
lemma pos : 0 < i := by
  obtain ⟨x,y,v,_,e⟩ := h
  exact (tour_pos v).trans_eq e
lemma lt : a < b := by
  obtain ⟨x,y,v,r,_⟩ := h
  exact v.out.later.trans_le (tour_inside v r)
lemma left : ∃ x, Direct w C A a x := by
  obtain ⟨x,_,v,_⟩ := h
  exact ⟨x,v.out⟩
lemma right : ∃ y, Direct w A C b y := by
  obtain ⟨_,y,_,r,_⟩ := h
  exact ⟨y,r⟩
lemma begins : C.ends w a := by
  obtain ⟨_,v⟩ := h.left
  exact v.fromA
lemma ends : A.ends w b := by
  obtain ⟨_,v⟩ := h.right
  exact v.fromA
lemma bound (p : Both w A C R S B M L) : i ≤ cap w A R := by
  obtain ⟨_,_,v,_,e⟩ := h
  rw [← e,tour_tally v]
  exact p.flip.upper v.back
lemma next (p : Both w A C R S B M L) (late : L ≤ b) :
    ∃ c j, BlockRun w C A b c j := by
  obtain ⟨y,out⟩ := h.right
  obtain ⟨z,step⟩ := p.best.oftenA.next y
  have high := (late.trans out.later.le).trans step.later.le
  have f : Tour w A C b z y := ⟨out,p.ready.ca high ⟨step,out.hit⟩⟩
  obtain ⟨c,_,r⟩ := f.endLeg p.ready high
  exact ⟨c,_,y,z,f,r,rfl⟩
lemma unique (r : BlockRun w A C a d j) : b = d ∧ i = j := by
  obtain ⟨x,y,v,q,e⟩ := h
  obtain ⟨u,t,f,s,l⟩ := r
  have hh := v.out.toNextEnd.unique f.out.toNextEnd
  subst u
  have ee := v.back.1.toNextEnd.unique f.back.1.toNextEnd
  subst t
  exact ⟨same_source q s,e.symm.trans l⟩
lemma literal (p : BestPair w A C) (r : BlockRun w A C t u i) :
    SameReturn w a b t u := by
  obtain ⟨x,y,v,q,e⟩ := h
  obtain ⟨z,c,f,s,l⟩ := r
  have eq := e.trans l.symm
  have h1 := (tour_order p.flip v f).mp eq.le
  have h2 := (tour_order p.flip f v).mp eq.ge
  have len := q.unique p s
  have := q.later
  exact ⟨by omega,(v.same f p.flip (le_antisymm h1 h2)).2.sub (by omega)⟩
end BlockRun

lemma Three.first (h : Three w A C i j k) : Twins w A C i j := by
  intro N
  obtain ⟨a,b,c,_,l,u,v,_⟩ := h N
  exact ⟨a,b,c,l,u,v⟩
lemma Three.last (h : Three w A C i j k) : Twins w C A j k := by
  intro N
  obtain ⟨a,b,c,d,l,u,v,r⟩ := h N
  exact ⟨b,c,d,l.trans u.lt.le,v,r⟩
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y t u z f : ℤ}
  {i j k : ℕ}
lemma direct_after (h : Both w A C R S B M L) (v : Direct w C A a x) (late : L ≤ a) :
    ∃ b i, BlockRun w A C a b i := by
  obtain ⟨y,step⟩ := h.best.oftenC.next x
  have high := (late.trans v.later.le).trans step.later.le
  have f : Tour w C A a y x := ⟨v,h.ready.ac high ⟨step,v.hit⟩⟩
  obtain ⟨b,_,r⟩ := f.endLeg h.ready.flip high
  exact ⟨b,_,x,y,f,r,rfl⟩
namespace BlockRun
variable (p : BlockRun w A C a b i)
include p
lemma span (h : Both w A C R S B M L) : b-a < 2*B := by
  obtain ⟨_,_,v,r,_⟩ := p
  have := v.out.toChange.toUntilEnd.short h.actual.toHistory h.best.toEndPair.flip h.best.oftenC
  have := v.back.1.short h.actual.toHistory h.best.toEndPair h.best.oftenA
  have := h.best.left.pos
  have := h.best.right.pos
  have := r.later
  omega
lemma before_next (q : BlockRun w C A b c j) (g : EndPair w A C)
    (v : Direct w C A t u) (lt : t < c) : t ≤ a := by
  obtain ⟨x,y,st,r,_⟩ := p
  obtain ⟨l,f,w',s,_⟩ := q
  by_contra! pos
  have le := (st.step g.flip).first _ pos v.fromA
  have late := r.later
  have small := s.later
  have high := (w'.step g).first _ (show b < u by have := v.later; omega) v.hit
  exact v.empty _ lt (by omega) s.fromA
lemma replay (h : Both w A C R S B M L) (cp : Tail w w b u d)
    (full : b-a+C.len ≤ d) (late : L ≤ u-(b-a)) (q : Direct w A C u f) :
    BlockRun w A C (u-(b-a)) u i := by
  obtain ⟨x,y,v,r,eq⟩ := p
  have lo := v.out.later
  have hi := tour_inside v r
  have cut := r.later
  have diff := r.unique h.best.toBestPair q
  have edge := (Edge.of_change v.out.toChange).copy h.best.toEndPair.flip cp
    (by change b-d ≤ a-C.len; omega) hi
  have l := edge.direct h.ready.flip (by omega)
  have base := (direct_same h.best.toBestPair r q).2.tail
  rw [show b+(y-b) = y by omega, show u+(y-b) = f by omega] at base
  have more := putTail base cp diff le_rfl
  have room := h.best.apart x a v.out.hit v.out.fromA
  have pc := h.best.right.pos
  have pa := h.best.left.pos
  have tail := v.back.1.transfer h.best.toEndPair (more.sub (by omega))
  rw [show f-(y-x) = u-(b-x) by omega] at tail
  have run : Tour w C A (u-(b-a)) f (u-(b-x)) :=
    ⟨l,h.ready.ac (by omega) tail⟩
  exact ⟨_,_,run,q,((tour_tally run).trans
    ((depth_eq h.best.toBestPair.flip run.back v.back).mpr (by omega))).trans
      ((tour_tally v).symm.trans eq)⟩
lemma singleton (g : EndPair w A C) (v : Direct w C A a b) : i = 1 := by
  obtain ⟨x,y,r,o,eq⟩ := p
  have e := r.out.toNextEnd.unique v.toNextEnd
  subst x
  rw [← eq,tour_tally r]
  exact depth_one o g.flip
end BlockRun
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
private def side {α : Type} (a c : α) (b : Bool) : α := if b then c else a

private structure RunLine (w : Line) (A C : Marker) (L : ℤ)
    (e : ℕ → ℤ) (x : ℕ → Bool) (y : ℕ → ℕ) : Prop where
  start : L ≤ e 0
  next : ∀ i, x (i+1) = !(x i)
  step : ∀ i, BlockRun w (tag A C (x i)) (tag C A (x i)) (e i) (e (i+1)) (y i)
variable {w : Line} {A C : Marker} {R S : Row} {B M L t u a b : ℤ}
  {i j m : ℕ} {e : ℕ → ℤ} {x : ℕ → Bool} {y : ℕ → ℕ} {v : Bool}
lemma on_side (h : Both w A C R S B M L) (v : Bool) :
    Both w (tag A C v) (tag C A v) (side R S v) (side S R v) B M L := by
  cases v
  · exact h
  exact h.flip

theorem run_line (h : Both w A C R S B M L) : ∃ e x y, RunLine w A C L e x y := by
  classical
  let Node := {q : ℤ × Bool // L ≤ q.1 ∧
    ∃ c, Direct w (tag C A q.2) (tag A C q.2) q.1 c}
  obtain ⟨t,u,late,r⟩ := direct_exists h.flip.best.toLivePair h.ready.flip
  let o : Node := ⟨(t,false),late,u,r⟩
  have successor (a : Node) : ∃ b : Node, ∃ n : ℕ, b.val.2 = !(a.val.2) ∧
      BlockRun w (tag A C a.val.2) (tag C A a.val.2) a.val.1 b.val.1 n := by
    obtain ⟨c,d⟩ := a.property.2
    obtain ⟨s,n,q⟩ := direct_after (on_side h a.val.2) d a.property.1
    obtain ⟨z,g⟩ := q.right
    have out : Direct w (tag C A (!a.val.2)) (tag A C (!a.val.2)) s z := by
      cases eq : a.val.2 <;> rw [eq] at g <;> exact g
    exact ⟨⟨(s,!a.val.2),a.property.1.trans q.lt.le,z,out⟩,n,rfl,q⟩
  choose f label ok using successor
  let path : ℕ → Node := Nat.rec o (fun _ a => f a)
  exact ⟨fun i => (path i).val.1,fun i => (path i).val.2,fun i => label (path i),
    o.property.1,fun i => (ok (path i)).1,fun i => (ok (path i)).2⟩
lemma BlockRun.covers (p : BlockRun w A C a b m) (g : EndPair w A C)
    (r : Direct w (tag A C v) (tag C A v) t u)
    (lo : a < t) (hi : t ≤ b) : b = t ∧ v = false := by
  obtain ⟨_,c,d,s,_⟩ := p
  have := s.later
  cases v
  · change Direct w A C t u at r
    have := r.later
    have := (d.step g.flip).first _ (by omega) r.hit
    exact ⟨le_antisymm (le_of_not_gt fun lt => r.empty b lt (by omega) s.fromA) hi,rfl⟩
  change Direct w C A t u at r
  have := (d.step g.flip).first _ lo r.fromA
  omega
namespace RunLine
variable (h : RunLine w A C L e x y)
include h
lemma strict : StrictMono e := strictMono_nat_of_lt_succ (fun i => (h.step i).lt)
lemma grows (i : ℕ) : e 0+i ≤ e i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := (h.step i).lt
    omega
lemma late (i : ℕ) : L ≤ e i := h.start.trans (h.strict.monotone (Nat.zero_le i))
lemma cover (g : EndPair w A C) (r : Direct w (tag A C v) (tag C A v) t u)
    (lo : e 0 < t) : ∃ i, e (i+1) = t ∧ x i = v := by
  have find (n : ℕ) (hi : t ≤ e n) : ∃ i, e i < t ∧ t ≤ e (i+1) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases lt_or_ge (e n) t with l|l
      · exact ⟨n,l,hi⟩
      exact ih l
  obtain ⟨i,l,u'⟩ := find (t-e 0).toNat (by have := h.grows (t-e 0).toNat; omega)
  have p := h.step i
  refine ⟨i,?_⟩
  cases eq : x i
  · rw [eq] at p
    change BlockRun w A C (e i) (e (i+1)) (y i) at p
    have z := p.covers g r l u'
    exact ⟨z.1,z.2.symm⟩
  rw [eq] at p
  change BlockRun w C A (e i) (e (i+1)) (y i) at p
  have d : Direct w (tag C A (!v)) (tag A C (!v)) t u := by cases v <;> exact r
  have z := p.covers g.flip d l u'
  refine ⟨z.1,?_⟩
  have f := z.2
  cases v
  · cases f
  rfl
end RunLine
end Projection
end F1Rows
end

section
namespace F1Rows
namespace Projection
namespace Chain
variable {w : Line} {A C : Marker} {b b' : Bool} {x y : ℕ → Bool} {e f : ℕ → ℤ}
  {i j m n k : ℕ} {d t u : ℤ}
lemma index_lt (h : Chain w A C e x n) (hi : i ≤ n) (lt : e i < e j) : i < j := by
  by_contra! bad
  exact (not_le_of_gt lt) (h.mono bad hi)
lemma next_index (h : Chain w A C e x n)
    (lo : i ≤ n) (hi : j ≤ n) (edge : Edge w A C b b' (e i) (e j)) :
    i+1 = j := by
  have lt := h.index_lt lo edge.lt
  by_contra! bad
  exact edge.gap (e (i+1)) (h.strict (by omega) (by omega))
    (h.strict (by omega) hi) (x (i+1)) (h.hit _ (by omega))
lemma mirror (h : Chain w A C e x n) (r : Chain w A C f y m)
    (g : EndPair w A C) (copy : Tail w w (e n) (f m) d)
    (room : d ≤ size A C f y m) (hi : k ≤ n)
    (fits : e n-d ≤ e (n-k)-(tag A C (x (n-k))).len) :
    k ≤ m ∧ f (m-k) = f m-(e n-e (n-k)) ∧ x (n-k) = y (m-k) := by
  unfold size at room
  have inside (i : ℕ) (a : i ≤ n)
      (lo : e n-d ≤ e i-(tag A C (x i)).len) :
      ∃ j ≤ m, f j = f m-(e n-e i) ∧ y j = x i := by
    have atI := (h.hit i a).copy copy lo (h.mono a le_rfl)
    have := h.mono a le_rfl
    have := (hard g (x i)).pos
    exact r.cover g atI (by omega) (by omega)
  induction k with
  | zero =>
    simp only [Nat.sub_zero] at fits ⊢
    have atLast := (h.hit n le_rfl).copy copy fits le_rfl
    rw [sub_self,sub_zero] at atLast
    exact ⟨by omega,by omega,same g atLast (r.hit m le_rfl)⟩
  | succ k ih =>
    have order := h.strict (show n-(k+1) < n-k by omega) (by omega)
    have gap := space g (h.hit (n-(k+1)) (by omega)) (h.hit (n-k) (by omega)) order
    have := (hard g (x (n-(k+1)))).pos
    obtain ⟨km,atNext,_⟩ := ih (by omega) (by omega)
    obtain ⟨i,j,eq,bit⟩ := inside (n-(k+1)) (by omega) fits
    have step := (h.edge (n-(k+1)) (by omega)).copy g copy fits
      (h.mono (show n-(k+1)+1 ≤ n by omega) le_rfl)
    rw [show n-(k+1)+1 = n-k by omega,← atNext,← eq] at step
    have := r.next_index j (show m-k ≤ m by omega) step
    rw [show m-(k+1) = i by omega]
    exact ⟨by omega,eq,bit.symm⟩
lemma suffix (h : Chain w A C e x n) (r : Chain w A C f y m)
    (g : EndPair w A C) (copy : Tail w w (e n) (f m) d)
    (room : d ≤ size A C f y m) (hi : j ≤ n)
    (fits : e n-d ≤ e j-(tag A C (x j)).len) :
    n-j ≤ m ∧ ∀ i, i ≤ n-j → x (n-i) = y (m-i) := by
  have top := h.mirror r g copy room (k := n-j) (by omega)
    (by rwa [show n-(n-j) = j by omega])
  refine ⟨top.1,?_⟩
  intro i l
  have fit : e n-d ≤ e (n-i)-(tag A C (x (n-i))).len := by
    by_cases eq : j = n-i
    · rw [← eq]
      exact fits
    have space_ := space g (h.hit j hi) (h.hit (n-i) (by omega))
      (h.strict (by omega) (by omega))
    have := (hard g (x j)).pos
    omega
  exact (h.mirror r g copy room (by omega : i ≤ n) fit).2.2
lemma whole (h : Chain w A C e x n) (r : Chain w A C f y m)
    (g : EndPair w A C) (copy : Tail w w (e n) (f m) (size A C e x n))
    (room : size A C e x n ≤ size A C f y m) :
    n ≤ m ∧ ∀ i, i ≤ n → x (n-i) = y (m-i) := by
  have := h.suffix r g copy room (j := 0) (by omega) (by unfold size; omega)
  rwa [Nat.sub_zero] at this
end Chain
end Projection
end F1Rows
end

section
namespace F1Rows
namespace Projection
variable {w : Line} {A C : Marker} {x y : ℕ → Bool} {e f : ℕ → ℤ}
  {i j m n k : ℕ} {d p t u : ℤ}

private structure Rigid (x : ℕ → Bool) (n : ℕ) : Prop where
  mixed : x 0 ≠ x n
  border : ∀ j < n, (∀ k ≤ j, x (j-k) = x (n-k)) → False
  square : ∀ j < n, n-j ≤ j+1 → (∀ k < n-j, x (n-k) = x (j-k)) → False
lemma shift_end (e : ℕ → ℤ) (n : ℕ) (t : ℤ) : shift e n t n = t := by
  unfold shift
  omega
lemma shift_size (A C : Marker) (e : ℕ → ℤ) (x : ℕ → Bool) (n : ℕ) (t : ℤ) :
    size A C (shift e n t) x n = size A C e x n := by
  unfold size shift
  omega
namespace Chain
variable (h : Chain w A C e x n)
include h
lemma long (g : EndPair w A C) (u : Rigid x n) :
    A.len+C.len ≤ size A C e x n := by
  have ne := u.mixed
  have pos : 0 < n := by
    by_contra! bad
    have eq : n = 0 := by omega
    exact ne (congrArg x eq.symm)
  have le := space g (h.hit 0 (by omega)) (h.hit n le_rfl) (h.strict pos le_rfl)
  unfold size
  cases l : x 0 <;> cases r : x n <;> simp [l,r,tag] at ne le ⊢ <;> omega
lemma deep (g : EndPair w A C) (r : Rigid x n)
    (square : SqAt w (e n) p) : size A C e x n ≤ p := by
  by_contra! short
  obtain ⟨_,first_⟩ := (h.hit n le_rfl).square (hard g _) square
  have pp := square.1
  unfold size at short
  obtain ⟨j,low,eq,_⟩ := h.cover g first_ (by omega) (by omega)
  have lt : j < n := h.index_lt low (by omega)
  have copy : Tail w w (e j) (e n) p := by rw [eq]; exact square.tail
  rcases le_total (size A C e x j) p with le|le
  · have length : size A C e x j ≤ size A C e x n := by
      unfold size
      omega
    exact r.border j lt ((h.sub low).whole h g (copy.sub le) length).2
  have room := space g (h.hit j low) (h.hit (j+1) (by omega))
    (h.strict (by omega) (by omega))
  obtain ⟨count,same⟩ := h.suffix (h.sub low) g copy.flip le (j := j+1)
    (by omega) (by omega)
  exact r.square j lt (by omega) (fun k hk => same k (by omega))

theorem hard_lift (g : EndPair w A C) (r : Rigid x n) :
    HardEnd w (lift A C e x n) := by
  refine ⟨h.lift_size g,(h.hit n le_rfl).low (hard g _),?_⟩
  intro t eq p square
  have sq : SqAt w (shift e n t n) p := by rwa [shift_end]
  have le := (h.copy g eq).deep g r sq
  rw [shift_size] at le
  exact le
end Chain
end Projection
end F1Rows
end

section
namespace F1Rows
namespace Projection
variable {w : Line} {A C : Marker} {x y : ℕ → Bool} {e f : ℕ → ℤ} {b : Bool}
  {B M L t u : ℤ} {n m k i j : ℕ}

private structure Tape (w : Line) (A C : Marker) (e : ℕ → ℤ) (x : ℕ → Bool) : Prop where
  edge : ∀ i, Edge w A C (x i) (x (i+1)) (e i) (e (i+1))

theorem build (g : LivePair w A C) (h : (tag A C b).ends w t) :
    ∃ e x, e 0 = t ∧ x 0 = b ∧ Tape w A C e x := by
  classical
  let Node := {p : ℤ × Bool // (tag A C p.2).ends w p.1}
  let first_ : Node := ⟨(t,b),h⟩
  have next (a : Node) :
      ∃ d : Node, Edge w A C a.val.2 d.val.2 a.val.1 d.val.1 := by
    obtain ⟨y,v,f⟩ := Edge.beyond g a.property
    exact ⟨⟨(y,v),f.right⟩,f⟩
  choose step ok using next
  let z : ℕ → Node := Nat.rec first_ (fun _ u => step u)
  exact ⟨fun i => (z i).val.1,fun i => (z i).val.2,rfl,rfl,⟨fun i => ok (z i)⟩⟩
private def fromIndex {α : Type} (e : ℕ → α) (i j : ℕ) := e (i+j)
namespace Tape
variable (h : Tape w A C e x)
include h
lemma hit (i : ℕ) : (tag A C (x i)).ends w (e i) := (h.edge i).left
lemma chain (n : ℕ) : Chain w A C e x n :=
  ⟨fun i _ => h.hit i,fun i _ => h.edge i⟩
lemma after (i : ℕ) : Tape w A C (fromIndex e i) (fromIndex x i) := by
  constructor
  intro j
  unfold fromIndex
  rw [← Nat.add_assoc]
  exact h.edge (i+j)
lemma strict : StrictMono e := strictMono_nat_of_lt_succ (fun i => (h.edge i).lt)
lemma grows (i : ℕ) : e 0+i ≤ e i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := (h.edge i).lt
    omega
lemma cover (g : EndPair w A C) (hit : (tag A C b).ends w t) (lo : e 0 ≤ t) :
    ∃ i, e i = t ∧ x i = b := by
  let j := (t-e 0).toNat
  have end_ : t ≤ e j := by
    have g := h.grows j
    dsimp [j] at *
    omega
  have pos := (hard g (x 0)).pos
  obtain ⟨i,_,eq,tag_⟩ := (h.chain j).cover g hit (by omega) end_
  exact ⟨i,eq,tag_⟩
lemma flip : Tape w C A e (fun i => !x i) := ⟨fun i => (h.edge i).flip⟩
lemma cut (z : ℕ → Bool) (agree : ∀ i ≤ n, x (k+i) = z i) :
    Chain w A C (fromIndex e k) z n := by
  refine ⟨?_,?_⟩
  · intro i hi
    rw [← agree _ hi]
    exact h.hit _
  intro i hi
  rw [← agree _ hi.le,← agree _ (by omega)]
  exact ((h.after k).chain n).edge i hi
lemma realize (g : EndPair w A C) (r : Chain w A C f y n) (start : e i = f 0) :
    ∀ j ≤ n, e (i+j) = f j ∧ x (i+j) = y j := by
  intro j hi
  induction j with
  | zero =>
    rw [Nat.add_zero]
    exact ⟨start,same g (h.hit i) (by rw [start]; exact r.hit 0 hi)⟩
  | succ j ih =>
    obtain ⟨eq,mark⟩ := ih (by omega)
    have step := h.edge (i+j)
    rw [eq,mark] at step
    rw [← Nat.add_assoc]
    exact step.unique (r.edge j hi) g
end Tape
private def Present (w : Line) (A C : Marker) (x : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ N, ∃ e, N ≤ e 0 ∧ Chain w A C e x n
private def OftenBits (x y : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ m, ∃ k, m ≤ k ∧ ∀ i ≤ n, x (k+i) = y i

theorem Tape.present (h : Tape w A C e x) (g : EndPair w A C) :
    Present w A C y n ↔ OftenBits x y n := by
  constructor
  · intro p m
    obtain ⟨f,lo,r⟩ := p (e m)
    obtain ⟨i,eq,_⟩ := h.cover g (r.hit 0 (by omega))
      ((h.strict.monotone (Nat.zero_le m)).trans lo)
    have le : m ≤ i := by
      by_contra! bad
      have := h.strict bad
      omega
    exact ⟨i,le,fun j l => (h.realize g r eq j l).2⟩
  intro p N
  obtain ⟨k,lo,step⟩ := p (N-e 0).toNat
  have := h.grows k
  exact ⟨fromIndex e k,by unfold fromIndex; rw [Nat.add_zero]; omega,h.cut y step⟩
lemma Chain.bound (h : Chain w A C e x n) (v : Actual w B M) (g : LivePair w A C) :
    e n-e 0 ≤ (n:ℤ)*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (h.sub (by omega))
    have := (h.edge n (by omega)).bound g v
    rw [Nat.cast_succ,add_mul,one_mul]
    omega

theorem Present.live (h : Present w A C x n) (g : LivePair w A C) (v : Actual w B M) :
    ∃ e, Chain w A C e x n ∧ (lift A C e x n).recurs w := by
  obtain ⟨m,ok⟩ := v.recurrent_tail ((n:ℤ)*B+(tag A C (x 0)).len)
  obtain ⟨e,high,c⟩ := h m
  have late := c.mono (Nat.zero_le n) le_rfl
  have upper := c.bound v g
  exact ⟨e,c,ok (e n) (by omega) (size A C e x n) (by unfold size; omega)⟩
end Projection
end F1Rows
end

section
namespace F1Rows
namespace Projection
variable {w : Line} {A C D E : Marker} {x y z : ℕ → Bool} {e f r : ℕ → ℤ}
  {B M t : ℤ} {a b i k m n : ℕ}
private def MatchBits (x : ℕ → Bool) (a : ℕ) (y : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ i ≤ n, x (a+i) = y i
lemma large_meet (g : StrongPair w A C) (d : D.recurs w) (f : E.recurs w)
    (hd : HardEnd w D) (he : HardEnd w E) (long : A.len+C.len < D.len+E.len)
    (N : ℤ) : ∃ t u, N ≤ t ∧ N ≤ u ∧ D.ends w t ∧ E.ends w u ∧
      u-E.len < t ∧ t-D.len < u := by
  by_contra! bad
  apply (not_le_of_gt long)
  refine g.late D E ⟨d,f,hd.pos,he.pos,hd.low,he.low,
    ⟨0,fun t _ => hd.hard t⟩,⟨0,fun t _ => he.hard t⟩,N,?_⟩
  intro t u lo hi p q
  rcases le_or_gt t (u-E.len) with le|gt
  · exact Or.inl le
  exact Or.inr (bad t u lo hi p q gt)
lemma Chain.place (h : Chain w A C f y n) (s : Tape w A C e x)
    (g : EndPair w A C) (p : (lift A C f y n).ends w t)
    (lo : e k + size A C f y n ≤ t) :
    ∃ i, k ≤ i ∧ MatchBits x i y n ∧ e (i+n) = t ∧
      e i-(tag A C (x i)).len = t-size A C f y n := by
  have sub := h.copy g p
  have pos := (hard g (y 0)).pos
  unfold size at lo
  have le := s.strict.monotone (Nat.zero_le k)
  obtain ⟨i,atI,lab⟩ := s.cover g (sub.hit 0 (by omega)) (by unfold shift; omega)
  have bounds := s.realize g sub atI
  refine ⟨i,?_,fun j l => (bounds j l).2,?_,?_⟩
  · by_contra! lt
    have := s.strict lt
    unfold shift at atI
    omega
  · rw [(bounds n le_rfl).1,shift_end]
  rw [atI,lab]
  unfold shift size
  omega
lemma Tape.no_gap (h : Tape w A C e x) (g : EndPair w A C)
    (lt : e i-(tag A C (x i)).len < e k) : i ≤ k := by
  by_contra! bad
  exact (not_le_of_gt lt) (space g (h.hit _) (h.hit _) (h.strict bad))
lemma Tape.meet_at (s : Tape w A C e x) (g : StrongPair w A C)
    (p : Chain w A C f y n) (q : Chain w A C r z m)
    (u : (lift A C f y n).recurs w) (v : (lift A C r z m).recurs w)
    (hp : HardEnd w (lift A C f y n)) (hq : HardEnd w (lift A C r z m))
    (big : A.len+C.len < size A C f y n+size A C r z m) (N : ℕ) :
    ∃ i j, N ≤ i ∧ N ≤ j ∧ MatchBits x i y n ∧ MatchBits x j z m ∧
      i ≤ j+m ∧ j ≤ i+n := by
  let bound := max (size A C f y n) (size A C r z m)
  obtain ⟨t,a,lt,la,atT,atA,left,right⟩ :=
    large_meet g u v hp hq big (e N+bound)
  dsimp [bound] at lt la
  obtain ⟨i,low,c,stop,fromI⟩ :=
    p.place s g.toEndPair atT (k := N) (by omega)
  obtain ⟨j,hi,d,fin,fromJ⟩ :=
    q.place s g.toEndPair atA (k := N) (by omega)
  refine ⟨i,j,low,hi,c,d,s.no_gap g.toEndPair ?_,s.no_gap g.toEndPair ?_⟩
  · rw [fromI,fin]
    exact right
  rw [fromJ,stop]
  exact left

theorem Tape.meet (s : Tape w A C e x) (g : StrongPair w A C)
    (v : Actual w B M) (p : OftenBits x y n) (q : OftenBits x z m)
    (hy : Rigid y n) (hz : Rigid z m) (N : ℕ) :
    ∃ i j, N ≤ i ∧ N ≤ j ∧ MatchBits x i y n ∧ MatchBits x j z m ∧
      i ≤ j+m ∧ j ≤ i+n := by
  obtain ⟨f,c,u⟩ := ((s.present g.toEndPair).mpr p).live g.toLivePair v
  obtain ⟨r,d,t⟩ := ((s.present g.toEndPair).mpr q).live g.toLivePair v
  refine s.meet_at g c d u t (c.hard_lift g.toEndPair hy) (d.hard_lift g.toEndPair hz) ?_ N
  have := c.long g.toEndPair hy
  have := d.long g.toEndPair hz
  have := g.left.pos
  have := g.right.pos
  omega
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection

private structure Chunk (x : ℕ → Bool) (a n : ℕ) : Prop where
  pos : 0 < n
  start : x a = true
  middle : ∀ k, a < k → k ≤ a+n → x k = false
  stop : x (a+n+1) = true
variable {w : Line} {A C : Marker} {R S : Row} {x : ℕ → Bool} {e : ℕ → ℤ}
  {B M L u t : ℤ} {a b i j k n : ℕ}
namespace Tape
variable (h : Tape w A C e x)
include h
lemma count (g : EndPair w A C) (p : LiveSpan w A C (e a) (e b))
    (lt : a < b) (middle : ∀ k, a ≤ k → k < b → x k = false) :
    depth w A (e a) (e b) = b-a := by
  suffices ∀ l : ℕ, b = a+1+l → depth w A (e a) (e b) = b-a from
    this (b-a-1) (by omega)
  intro l
  induction l generalizing a with
  | zero =>
    intro eq
    have d : Direct w A C (e a) (e b) := by
      have s := h.edge a
      have bit := same g (h.hit b) (b' := true) p.1.hit
      rw [middle a le_rfl lt,← eq,bit] at s
      exact ⟨s.turn,p.2⟩
    have := depth_one d g.flip
    omega
  | succ l ih =>
    intro eq
    have s := h.edge a
    rw [middle a le_rfl lt,middle (a+1) (by omega) (by omega)] at s
    have r : Slice w A C (e a) (e (a+1)) (e b) :=
      ⟨p,s.self.toNextEnd,h.strict (by omega)⟩
    have := ih r.piece (by omega) (fun k u v => middle k (by omega) v) (by omega)
    rw [depth_step r]
    omega
lemma block (g : EndPair w A C) (r : Ready w A C L)
    (late : L ≤ e a) (f : Chunk x a n) :
    BlockRun w A C (e a) (e (a+n)) n := by
  have pos := f.pos
  have left := h.flip.edge a
  simp only [f.start,f.middle (a+1) (by omega) (by omega),Bool.not_true,Bool.not_false] at left
  have right := h.edge (a+n)
  rw [f.middle _ (by omega) le_rfl,f.stop] at right
  have high := late.trans (h.strict.monotone (show a ≤ a+n+1 by omega))
  have out := left.direct r.flip (late.trans (h.edge a).lt.le)
  have back : UntilEnd w A C (e (a+1)) (e (a+n+1)) := by
    refine ⟨⟨h.strict (by omega),right.right,?_⟩,out.hit⟩
    intro t lo hit
    obtain ⟨i,eq,bit⟩ := h.cover g (b := true) hit
      ((h.strict.monotone (Nat.zero_le _)).trans lo.le)
    rw [← eq] at lo ⊢
    apply h.strict.monotone
    have lt := h.strict.lt_iff_lt.mp lo
    by_contra! small
    rw [f.middle i (by omega) (by omega)] at bit
    contradiction
  have v : Tour w C A (e a) (e (a+n+1)) (e (a+1)) := ⟨out,r.ac high back⟩
  refine ⟨_,_,v,right.direct r high,?_⟩
  rw [tour_tally v,h.count g v.back (by omega) (fun k l t => f.middle k (by omega) (by omega))]
  omega
lemma extend (g : LivePair w A C) (left : x a = true) (right : x (a+1) = false) :
    ∃ n, Chunk x a n := by
  obtain ⟨c,v⟩ := g.oftenC.next (e (a+1))
  obtain ⟨j,eq,key⟩ := h.cover g.toEndPair (b := true) v.hit
    ((h.strict.monotone (Nat.zero_le _)).trans v.later.le)
  have lt : a+1 < j := h.strict.lt_iff_lt.mp (by rw [eq]; exact v.later)
  refine ⟨j-a-1,by omega,left,?_,by rwa [show a+(j-a-1)+1 = j by omega]⟩
  intro k lo hi
  by_cases near : k = a+1
  · rwa [near]
  cases ebit : x k with
  | false => rfl
  | true =>
    have hit := h.hit k
    rw [ebit] at hit
    have le := v.first _ (h.strict (show a+1 < k by omega)) hit
    have high := h.strict (show k < j by omega)
    omega
lemma chunk (g : LivePair w A C) (r : Ready w A C L)
    (late : L ≤ e a) (p : BlockRun w A C (e a) t n) :
    Chunk x a n ∧ e (a+n) = t := by
  obtain ⟨u,f⟩ := p.left
  have bit := same g.toEndPair (h.hit a) (b' := true) f.fromA
  have edge := h.flip.edge a
  simp only [bit,Bool.not_true] at edge
  have bit' := (edge.unique (Edge.of_change f.toChange) g.toEndPair.flip).2
  have key : x (a+1) = false := by
    change (!x (a+1)) = true at bit'
    cases h' : x (a+1)
    · rfl
    rw [h'] at bit'
    contradiction
  obtain ⟨i,c⟩ := h.extend g bit key
  obtain ⟨stop,eq⟩ := (h.block g.toEndPair r late c).unique p
  subst i
  exact ⟨c,stop⟩
lemma locate_run (g : LivePair w A C) (r : Ready w A C L)
    (late : L ≤ u) (lo : e k ≤ u) (p : BlockRun w A C u t n) :
    ∃ a, k ≤ a ∧ e a = u ∧ Chunk x a n ∧ e (a+n) = t := by
  obtain ⟨a,eq,_⟩ := h.cover g.toEndPair (b := true) p.begins
    ((h.strict.monotone (Nat.zero_le k)).trans lo)
  subst u
  exact ⟨a,h.strict.le_iff_le.mp lo,rfl,h.chunk g r late p⟩
end Tape
end Projection
end F1Rows
end

section
namespace F1Rows
namespace Projection
private def crown (l k : ℕ) : Bool := decide (l ≤ k)
private def fall (r j i k : ℕ) : Bool := decide ((r ≤ k ∧ k < r+j) ∨ r+j+i ≤ k)
variable {l r j i k a b d f : ℕ} {x : ℕ → Bool}
lemma bool_dec {P Q : Prop} [Decidable P] [Decidable Q] :
    decide P = decide Q ↔ (P ↔ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]
lemma crown_rigid (pos : 0 < l) : Rigid (crown l) l := by
  refine ⟨by simp [crown,pos.ne'],?_,?_⟩
  · intro k lt copy
    have := copy 0 (by omega)
    simp only [crown,Nat.sub_zero,bool_dec] at this
    omega
  intro k lt _ copy
  have := copy 0 (by omega)
  simp only [crown,Nat.sub_zero,bool_dec] at this
  omega
lemma fall_rigid (desc : i < r) (pos : 0 < i) (mid : 2 ≤ j) :
    Rigid (fall r j i) (r+j+i) := by
  have first_ (k : ℕ) (lt : k < r+j+i)
      (eq : fall r j i k = fall r j i (r+j+i)) : r ≤ k ∧ k < r+j := by
    simp only [fall,bool_dec] at eq
    omega
  have origin (k : ℕ) (le : r ≤ k) (hi : k < r+j)
      (eq : fall r j i (k-1) = fall r j i (r+j+i-1)) : k = r := by
    simp only [fall,bool_dec] at eq
    omega
  have bad : fall r j i (r+j+i-(i+1)) ≠ fall r j i (r-(i+1)) := by
    simp only [fall,ne_eq,bool_dec]
    omega
  refine ⟨?_,?_,?_⟩
  · simp only [fall,ne_eq,bool_dec]
    omega
  · intro k lt copy
    obtain ⟨le,hi⟩ := first_ k lt (by simpa using copy 0 (by omega))
    have eq := origin k le hi (copy 1 (by omega))
    subst k
    exact bad (copy _ (by omega)).symm
  intro k lt _ copy
  obtain ⟨le,hi⟩ := first_ k lt (by simpa using (copy 0 (by omega)).symm)
  have eq := origin k le hi (copy 1 (by omega)).symm
  subst k
  exact bad (copy _ (by omega))
lemma MatchBits.top (h : MatchBits x a (crown l) l) : x (a+l) = true := by
  rw [h _ le_rfl]
  simp [crown]
lemma MatchBits.head (h : MatchBits x a (crown l) l) (lo : a ≤ k) (hi : k < a+l) :
    x k = false := by
  rw [show k = a+(k-a) by omega,h (k-a) (by omega)]
  simp [crown,show ¬ l ≤ k-a by omega]
lemma MatchBits.fall_pos (h : MatchBits x a (fall r j i) (r+j+i)) (lo : a ≤ k)
    (hi : k ≤ a+(r+j+i)) :
    x k = true ↔ (a+r ≤ k ∧ k < a+r+j) ∨ a+r+j+i ≤ k := by
  rw [show k = a+(k-a) by omega,h (k-a) (by omega),fall,decide_eq_true_eq]
  omega
lemma MatchBits.fall_neg (h : MatchBits x a (fall r j i) (r+j+i)) (lo : a ≤ k)
    (hi : k ≤ a+(r+j+i)) :
    x k = false ↔ k < a+r ∨ (a+r+j ≤ k ∧ k < a+r+j+i) := by
  have e : x k = false ↔ ¬ x k = true := by cases x k <;> decide
  rw [e,h.fall_pos lo hi]
  omega
lemma align (p : MatchBits x a (crown l) l) (q : MatchBits x b (fall r j i) (r+j+i))
    (desc : i < r) (pos : 0 < i) (mid : 2 ≤ j) (big : r ≤ l)
    (lo : a ≤ b+(r+j+i)) (hi : b ≤ a+l) : a+l = b+r := by
  have stop : a+l ≤ b+(r+j+i) := by
    by_contra! gt
    have val := p.head lo gt
    rw [q.fall_neg (by omega) le_rfl] at val
    omega
  have val := (q.fall_pos hi stop).mp p.top
  by_cases before : a+l < b+r+j
  · by_contra diff
    have eq := p.head (k := a+l-1) (by omega) (by omega)
    rw [q.fall_neg (by omega) (by omega)] at eq
    omega
  have eq := p.head (k := b+r+j-1) (by omega) (by omega)
  rw [q.fall_neg (by omega) (by omega)] at eq
  omega
lemma join_fall (p : MatchBits x a (crown l) l) (q : MatchBits x b (fall r j i) (r+j+i))
    (desc : i < r) (pos : 0 < i) (mid : 2 ≤ j) (big : r ≤ l)
    (lo : a ≤ b+(r+j+i)) (hi : b ≤ a+l) :
    MatchBits x a (fall l j i) (l+j+i) := by
  have eq := align p q desc pos mid big lo hi
  intro k hk
  have bool : ∀ u v : Bool, (u = true ↔ v = true) → u = v := by decide
  apply bool
  rw [fall,decide_eq_true_eq]
  rcases lt_or_ge k l with lt|ge
  · rw [p.head (by omega) (by omega)]
    constructor
    · intro e; cases e
    intro bad
    omega
  rw [q.fall_pos (by omega) (by omega)]
  omega
lemma fall_overlap (p : MatchBits x a (fall l j i) (l+j+i))
    (q : MatchBits x b (fall l d f) (l+d+f)) (small : i < l) (mid : 2 ≤ j)
    (lo : a ≤ b) (hi : b ≤ a+(l+j+i)) : a = b := by
  have first_ := (q.fall_neg (k := b) le_rfl (by omega)).mpr (by omega)
  have test := (p.fall_neg lo hi).mp first_
  rcases test with lt|⟨ge,lt⟩
  · by_contra ne
    have y := (q.fall_neg (k := a+l) (by omega) (by omega)).mpr (by omega)
    rw [p.fall_neg (by omega) (by omega)] at y
    omega
  have y := (q.fall_neg (k := a+l+j+i) (by omega) (by omega)).mpr (by omega)
  rw [p.fall_neg (by omega) (by omega)] at y
  omega
lemma fall_unique (p : MatchBits x a (fall l j i) (l+j+i))
    (q : MatchBits x a (fall l d f) (l+d+f)) (pos : 0 < i) (other : 0 < f) :
    j = d ∧ i = f := by
  have low := (p.fall_neg (k := a+l+j) (by omega) (by omega)).mpr (by omega)
  have high := (q.fall_neg (k := a+l+d) (by omega) (by omega)).mpr (by omega)
  have eq : j = d := by
    rcases lt_trichotomy j d with lt|eq|gt
    · rw [q.fall_neg (by omega) (by omega)] at low
      omega
    · exact eq
    rw [p.fall_neg (by omega) (by omega)] at high
    omega
  refine ⟨eq,?_⟩
  rcases lt_trichotomy i f with lt|same|gt
  · have v := (p.fall_pos (k := a+l+j+i) (by omega) (by omega)).mpr (by omega)
    rw [q.fall_pos (by omega) (by omega)] at v
    omega
  · exact same
  have v := (q.fall_pos (k := a+l+d+f) (by omega) (by omega)).mpr (by omega)
  rw [p.fall_pos (by omega) (by omega)] at v
  omega
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection

private structure Layout (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (x : ℕ → Bool) : Prop extends Both w A C R S B M L, Tape w A C e x where
  baseCut : L ≤ e 0
variable {w : Line} {A C : Marker} {R S : Row} {x : ℕ → Bool} {e : ℕ → ℤ}
  {B M L t : ℤ} {a b i j k n : ℕ}
lemma layout (h : Both w A C R S B M L) :
    ∃ e x, Layout w A C R S B M L e x := by
  obtain ⟨a,late,hit⟩ := h.best.oftenA L
  obtain ⟨e,x,eq,_,s⟩ := build h.best.toLivePair (b := false) hit
  exact ⟨e,x,h,s,eq.symm ▸ late⟩
lemma run_exists (h : Both w A C R S B M L) (pos : 0 < i) (le : i ≤ cap w A R)
    (N : ℤ) : ∃ a b, N ≤ a ∧ BlockRun w A C a b i := by
  obtain ⟨x,late,hit⟩ := h.best.oftenC (max L N)
  obtain ⟨e,r,eq⟩ := h.flip.stream hit (by omega)
  obtain ⟨j,_,count⟩ := r.realize pos le 0
  obtain ⟨z,v⟩ := r.positive (i := j) (by omega)
  obtain ⟨b,_,d⟩ := v.endLeg h.ready.flip (r.late _)
  have := r.strict.monotone (Nat.zero_le j)
  exact ⟨e j,b,by omega,z,_,v,d,count⟩
private def inv (x : ℕ → Bool) (i : ℕ) : Bool := !x i
lemma inv_inv (x : ℕ → Bool) : inv (inv x) = x := by
  funext i
  simp [inv]
namespace Layout
variable (h : Layout w A C R S B M L e x)
include h
lemma reverse : Layout w C A S R B M L e (inv x) :=
  ⟨h.toBoth.flip,h.toTape.flip,h.baseCut⟩
lemma late (i : ℕ) : L ≤ e i := h.baseCut.trans (h.strict.monotone (Nat.zero_le i))
lemma beyond (N : ℤ) : ∃ i, N ≤ e i :=
  ⟨(N-e 0).toNat,by have := h.grows (N-e 0).toNat; omega⟩
lemma read (p : Chunk x a n) : BlockRun w A C (e a) (e (a+n)) n :=
  h.block h.best.toEndPair h.ready (h.late _) p
lemma show_bits (p : BlockRun w A C (e a) t n) : Chunk x a n ∧ e (a+n) = t :=
  h.chunk h.best.toLivePair h.ready (h.late _) p
lemma supply (pos : 0 < i) (le : i ≤ cap w A R) (N : ℕ) :
    ∃ a, N ≤ a ∧ Chunk x a i := by
  obtain ⟨t,u,lo,run⟩ := run_exists h.toBoth pos le (e N)
  obtain ⟨a,l,_,bits,_⟩ := h.locate_run h.best.toLivePair h.ready
    ((h.late N).trans lo) lo run
  exact ⟨a,l,bits⟩
lemma length (lt : a < b) (last : x b = true)
    (middle : ∀ k, a ≤ k → k < b → x k = false) : b-a ≤ cap w A R := by
  have step : UntilEnd w A C (e a) (e b) := by
    have f := h.hit a
    have s := h.hit b
    rw [middle _ le_rfl lt] at f
    rw [last] at s
    refine ⟨⟨h.strict lt,s,?_⟩,f⟩
    intro t lo hit
    obtain ⟨i,eq,bit⟩ := h.cover h.best.toEndPair (b := true) hit
      ((h.strict.monotone (Nat.zero_le _)).trans lo.le)
    rw [← eq] at lo ⊢
    have l := h.strict.lt_iff_lt.mp lo
    apply h.strict.monotone
    by_contra! small
    rw [middle i l.le small] at bit
    contradiction
  have p := h.ready.ac (h.late b) step
  rw [← h.count h.best.toEndPair p lt middle]
  exact h.toBoth.flip.upper p
lemma full (s : MatchBits x (a+1) (crown (cap w A R)) (cap w A R)) :
    Chunk x a (cap w A R) := by
  have pos := h.toBoth.flip.cap_two
  have stop : x (a+cap w A R+1) = true := by
    rw [show a+cap w A R+1 = a+1+cap w A R by omega,s.top]
  refine ⟨by omega,?_,fun _ l r => s.head (by omega) (by omega),stop⟩
  cases eq : x a with
  | true => rfl
  | false =>
    have too := h.length (a := a) (by omega) stop (by
      intro k l r
      rcases l.eq_or_lt with e|lt
      · rwa [← e]
      exact s.head (by omega) (by omega))
    omega
lemma maximum : OftenBits x (crown (cap w A R)) (cap w A R) := by
  intro N
  have pos := h.toBoth.flip.cap_two
  obtain ⟨a,lo,f⟩ := h.supply (by omega) le_rfl N
  refine ⟨a+1,by omega,?_⟩
  intro k le
  rcases le.eq_or_lt with eq|lt
  · rw [eq,show a+1+cap w A R = a+cap w A R+1 by omega,f.stop]
    simp [crown]
  rw [f.middle _ (by omega) (by omega)]
  simp [crown,not_le_of_gt lt]
end Layout
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating F3Trace
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L a b c d t u x y s r : ℤ} {i j k z m : ℕ} {p : ℕ → ℕ}
private def Higher (w : Line) (A C : Marker) (i j : ℕ) (d : ℤ) : Prop :=
  ∃ a b x t u y, Tour w C A a b x ∧ Tour w C A t u y ∧
    Alternating.tally w A a b = i ∧ Alternating.tally w A t u = j ∧ ForkAt w C a b t u d
lemma same_tour (g : BestPair w A C) (v : Tour w C A a b x) (f : Tour w C A t u y)
    (eq : Alternating.tally w A a b = Alternating.tally w A t u) :
    SameReturn w a b t u :=
  v.same f g.flip (le_antisymm ((tour_order g.flip v f).mp eq.le)
    ((tour_order g.flip f v).mp eq.ge))
lemma Higher.at_tours (h : Higher w A C i j d) (g : BestPair w A C)
    (v : Tour w C A a b x) (f : Tour w C A t u y)
    (hi : Alternating.tally w A a b = i) (hj : Alternating.tally w A t u = j) :
    ForkAt w C a b t u d := by
  obtain ⟨_,_,_,_,_,_,v',f',i',j',cmp⟩ := h
  exact forkMove cmp (v.step g.toEndPair.flip) (f.step g.toEndPair.flip)
    (same_tour g v' v (i'.trans hi.symm)) (same_tour g f' f (j'.trans hj.symm))
lemma Higher.unique (h : Higher w A C i j d) (k : Higher w A C i j s)
    (g : BestPair w A C) : d = s := by
  obtain ⟨_,_,_,_,_,_,v,f,hi,hj,cmp⟩ := h
  exact forkUnique cmp (k.at_tours g v f hi hj)
lemma Higher.opposite (h : Higher w A C i j d) (k : Higher w A C j i s)
    (g : BestPair w A C) : False := by
  obtain ⟨_,_,_,_,_,_,v,f,hi,hj,cmp⟩ := h
  exact forkOpposite cmp (k.at_tours g f v hj hi)
lemma Higher.ne (h : Higher w A C i j d) (g : BestPair w A C) : i ≠ j := by
  rintro rfl
  exact h.opposite h g

private structure OrderRuns (w : Line) (A C : Marker) (m : ℕ) (p : ℕ → ℕ) : Prop where
  less : ∀ i j, 0 < i → i ≤ m → 0 < j → j ≤ m →
    (p j < p i ↔ ∃ d, Higher w A C i j d)
  inj : ∀ i j, 0 < i → i ≤ m → 0 < j → j ≤ m → p i = p j → i = j
lemma ranks (h : Both w A C R S B M L) :
    ∃ p, OrderRuns w A C (cap w A R) p := by
  classical
  obtain ⟨e,f,_⟩ := initial_stream h.flip
  obtain ⟨p,rt⟩ := f.priced
  have take (i : ℕ) (lower : 0 < i) (hit : i ≤ cap w A R) :
      ∃ n, counts w A e n = i := by
    obtain ⟨n,_,eq⟩ := f.realize lower hit 0
    exact ⟨n,eq⟩
  choose! index lab using take
  refine ⟨fun i => p (spanLabel e (index i)),?_,?_⟩
  · intro i j ip il jp jl
    have vi := lab i ip il
    have vj := lab j jp jl
    obtain ⟨x,u⟩ := f.positive (i := index i) (by omega)
    obtain ⟨y,v⟩ := f.positive (i := index j) (by omega)
    rw [rt.lower]
    constructor
    · rintro ⟨d,q⟩
      exact ⟨d,_,_,x,_,_,y,u,v,vi,vj,q⟩
    rintro ⟨d,q⟩
    exact ⟨d,q.at_tours h.best.toBestPair u v vi vj⟩
  intro i j ip il jp jl eq
  have := f.count_unique (rt.separates _ _ eq)
  exact (lab i ip il).symm.trans (this.trans (lab j jp jl))

private structure Preferred (w : Line) (A C : Marker) (m z : ℕ) : Prop where
  pos : 0 < z
  le : z ≤ m
  beats : ∀ i, 0 < i → i ≤ m → i ≠ z → ∃ d, Higher w A C i z d
lemma OrderRuns.minimize (r : OrderRuns w A C m p) (P : ℕ → Prop)
    (nonempty : ∃ i, P i) (valid : ∀ i, P i → 0 < i ∧ i ≤ m) :
    ∃ z, P z ∧ ∀ i, P i → i ≠ z → ∃ d, Higher w A C i z d := by
  classical
  obtain ⟨i,h⟩ := nonempty
  have ex : ∃ n, ∃ j, P j ∧ p j = n := ⟨p i,i,h,rfl⟩
  obtain ⟨z,hz,eq⟩ := Nat.find_spec ex
  refine ⟨z,hz,?_⟩
  intro a ha ne
  obtain ⟨ap,al⟩ := valid _ ha
  obtain ⟨zp,zl⟩ := valid _ hz
  have le := eq.trans_le (Nat.find_min' ex ⟨a,ha,rfl⟩)
  exact (r.less _ _ ap al zp zl).mp
    (lt_of_le_of_ne le fun e => ne (r.inj _ _ ap al zp zl e.symm))

theorem preferred_exists (h : Both w A C R S B M L) :
    ∃ z, Preferred w A C (cap w A R) z := by
  obtain ⟨_,r⟩ := ranks h
  have := h.flip.cap_two
  obtain ⟨z,⟨pos,le⟩,v⟩ := r.minimize (fun i => 0 < i ∧ i ≤ cap w A R)
    ⟨1,by omega,by omega⟩ (fun _ p => p)
  exact ⟨z,pos,le,fun i a b => v i ⟨a,b⟩⟩
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d t u x y s r f : ℤ} {i j k z : ℕ}
lemma singleton_exit (v : Tour w C A a b x) (one : Alternating.tally w A a b = 1) :
    Direct w A C x b := by
  refine ⟨⟨v.back.1,?_⟩,v.back.2⟩
  intro i lo hi hit
  rw [tour_tally v] at one
  have at0 := initialSpot v.back
  have at1 := initialSpot (span_inside v.back lo.le hi hit)
  have := v.back.1.later
  have next : (b-i).toNat ∈ spots w A (x-1) b :=
    spot.mpr ⟨by omega,(spot.mp at1).2⟩
  change (spots w A (x-1) b).card = 1 at one
  obtain ⟨p,eq⟩ := Finset.card_eq_one.mp one
  rw [eq,Finset.mem_singleton] at at0 next
  omega
lemma split_inside (h : BestPair w A C) (v : Tour w C A a b x) (q : Tour w C A t u y)
    (hi : r ≤ b) (lo : f ≤ u) (cmp : Split w x r y f d) :
    ForkAt w C a b t u (x-a+d) := by
  have cp := direct_same h.flip v.out q.out
  have eq := cp.1
  have lt := v.out.later
  have high := cmp.bound
  have low := cmp.before
  have nn := cmp.nn
  refine ⟨v.step h.toEndPair.flip,q.step h.toEndPair.flip,by omega,by omega,by omega,?_,?_,?_⟩
  · intro i i0 il
    by_cases early : i < x-a
    · exact cp.2 _ i0 early
    rw [show a+i = x+(i-(x-a)) by omega,show t+i = y+(i-(x-a)) by omega]
    exact cmp.common _ (by omega) (by omega)
  · rw [show a+(x-a+d) = x+d by omega,cmp.high]
  rw [show t+(x-a+d) = y+d by omega,cmp.low]
lemma first_self (h : Both w A C R S B M L) (q : Edge w A C false false t u)
    (late : L ≤ t) :
    ∃ a b x r, L ≤ a ∧ Tour w C A a b x ∧ Slice w A C x r b ∧
      SameReturn w t u x r := by
  obtain ⟨c,p⟩ := q.slice h.best.toLivePair h.ready late
  obtain ⟨a,j,lo,y,b,v,_,same⟩ :=
    run_exists h (depth_pos p.span) (h.flip.upper p.span) L
  rw [tour_tally v] at same
  have length := (depth_eq h.best.toBestPair.flip v.back p.span).mp same
  have cp := h.best.toBestPair.chain p.span v.back (by omega)
  have ut := q.lt
  have uc := p.internal
  have step := q.copy h.best.toEndPair cp
    (by change c-(c-t+A.len) ≤ t-A.len; omega) uc.le
  rw [show b-(c-t) = y by omega] at step
  have r : Slice w A C y (b-(c-u)) b := ⟨v.back,step.self.toNextEnd,by omega⟩
  exact ⟨a,b,y,_,lo,v,r,h.sameSelf p r (by omega)⟩
lemma switch_beats (h : Both w A C R S B M L) (yes : Switches w A C)
    (big : 2 ≤ i) (le : i ≤ cap w A R) : ∃ d, Higher w A C i 1 d := by
  obtain ⟨a,_,lo,x,b,v,_,hi⟩ := run_exists h (i := i) (by omega) le L
  obtain ⟨t,_,lt,y,u,q,_,one⟩ := run_exists h (i := 1) (by omega) (by omega) L
  obtain ⟨r,p⟩ := split_depth h.best.toLivePair.flip v.back
    (by rw [← tour_tally v,hi]; exact big)
  obtain ⟨d,cmp⟩ := switch_law h yes (lo.trans v.out.later.le) (lt.trans q.out.later.le)
    (step_of_slice p) (Edge.of_change (singleton_exit q one).toChange)
  exact ⟨_,a,b,x,t,u,y,v,q,hi,one,split_inside h.best.toBestPair v q p.internal.le le_rfl cmp⟩
lemma self_beats (h : Both w A C R S B M L) (no : ¬ Switches w A C) :
    ∃ i d, 2 ≤ i ∧ i ≤ cap w A R ∧ Higher w A C 1 i d := by
  obtain ⟨t,u,p⟩ := low_of_not_switches h no
  obtain ⟨a,b,x,r,_,v,s,eq⟩ := first_self h p.step p.late
  have big : 2 ≤ Alternating.tally w A a b := by
    rw [tour_tally v,depth_step s]
    have := depth_pos s.piece
    omega
  have le : Alternating.tally w A a b ≤ cap w A R := by
    rw [tour_tally v]
    exact h.flip.upper v.back
  obtain ⟨i,_,li,y,j,q,_,one⟩ := run_exists h (i := 1) (by omega) (by omega) L
  obtain ⟨d,cp⟩ := p.switch_high h.best.toLivePair (li.trans q.out.later.le)
    (Edge.of_change (singleton_exit q one).toChange)
  have cmp : Split w y j x r d := cp.move ⟨rfl,fun _ _ _ => rfl⟩ eq
  exact ⟨_,_,big,le,i,j,y,a,b,x,q,v,one,rfl,
    split_inside h.best.toBestPair q v le_rfl s.internal.le cmp⟩

theorem Preferred.one_iff (p : Preferred w A C (cap w A R) z)
    (h : Both w A C R S B M L) : z = 1 ↔ Switches w A C := by
  constructor
  · rintro rfl
    by_contra no
    obtain ⟨i,_,big,le,cmp⟩ := self_beats h no
    obtain ⟨_,opp⟩ := p.beats i (by omega) le (by omega)
    exact cmp.opposite opp h.best.toBestPair
  intro yes
  by_contra ne
  have small := p.pos
  have lim := p.le
  obtain ⟨_,cmp⟩ := switch_beats h yes (by omega : 2 ≤ z) lim
  obtain ⟨_,opp⟩ := p.beats 1 (by omega) (by omega) (by omega)
  exact cmp.opposite opp h.best.toBestPair
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x f y p d s t u r v N : ℤ}
  {i j k : ℕ}
lemma fork_after_switch (g : BestPair w A C) (h : Tour w C A a b x)
    (m : Tour w C A t u y) (q : ForkAt w C a b t u d) : x-a ≤ d := by
  by_contra! lt
  have := (direct_same g.flip h.out m.out).2 d q.nn lt
  have := q.high
  have := q.low
  omega
lemma fork_larger (g : BestPair w A C) (h : Tour w C A a b x)
    (m : Tour w C A t u y) (l : Direct w A C r b) (q : Direct w A C v u)
    (cmp : ForkAt w C a b t u s) (inside : u-C.len < t+s) :
    Alternating.tally w A t u < Alternating.tally w A a b := by
  have ht := m.out.later
  have hv := tour_inside m q
  have hi := cmp.bound
  have le := q.toChange.toUntilEnd.room g.toEndPair
  have len := l.unique g q
  have dist := g.apart _ _ q.fromA m.out.fromA
  have := g.left.pos
  have := g.right.pos
  have tail := (cmp.common.flip.sub (show v-t ≤ s by omega)).tail
  rw [show t+(v-t) = v by omega] at tail
  have hit := q.fromA.transfer tail (by omega)
  have end_ : a+(v-t) ≤ r := le_of_not_gt fun gt => l.empty _ gt (by omega) hit
  have low : u-t ≤ b-a := by omega
  have weak := (tour_order g.flip m h).mpr low
  apply lt_of_le_of_ne weak
  intro eq
  have cp := (same_tour g h m eq.symm).2 s cmp.nn (by omega)
  have := cmp.low
  have := cmp.high
  omega

private structure RunPay (w : Line) (A C : Marker) (a b x f y d p s B : ℤ) : Prop where
  now : Tour w C A a b x
  prior : Tour w C A (a-p) f y
  raw : ReturnPayment w C a b d p s f B
  delay : x-a ≤ d
lemma run_pay (h : Both w A C R S B M L) (N : ℤ) :
    ∃ T, ∀ {a b x i j d}, T ≤ a → Tour w C A a b x →
      Alternating.tally w A a b = i → 0 < j → j ≤ cap w A R → Higher w A C i j d →
      ∃ f y p s, RunPay w A C a b x f y d p s B ∧ max N L < a+s-3*p := by
  obtain ⟨T,_,give⟩ := h.actual.late_payments (max N L)
  refine ⟨T,?_⟩
  intro a b x i j d late v hi jp jl higher
  obtain ⟨t,_,lt,y,u,m,_,hj⟩ := run_exists h jp jl L
  have cmp := higher.at_tours h.best.toBestPair v m hi hj
  obtain ⟨p,s,f,q,small⟩ := give C a b t u d late (h.base.trans lt)
    h.best.right h.best.oftenC cmp
  have lag := fork_after_switch h.best.toBestPair v m cmp
  have shift := q.shift
  have tt := q.fork.before
  have bound := q.inside
  have nn := q.fork.nn
  have cp := (q.fork.common.sub (show x-a ≤ s by omega)).tail
  rw [show a+(x-a) = x by omega] at cp
  have hit := v.out.hit.transfer cp (v.out.toChange.toUntilEnd.room h.best.toEndPair.flip)
  rcases h.flip.casesOf q.copied (by omega) with ⟨_,k⟩|⟨z,r⟩
  · have := v.out.later
    have := k.span.1.first _ (by omega) hit
    have := k.internal
    omega
  exact ⟨f,z,p,s,⟨v,r,q,lag⟩,small⟩
namespace RunPay
variable (q : RunPay w A C a b x f y d p s B)
include q
lemma higher : Higher w A C (Alternating.tally w A a b) (Alternating.tally w A (a-p) f) s :=
  ⟨_,_,_,_,_,_,q.now,q.prior,rfl,rfl,q.raw.fork⟩
lemma back (h : EndPair w A C) (u1 : BlockRun w A C t u i) (u2 : BlockRun w C A u a j) :
    a-p ≤ t :=
  u1.before_next u2 h q.prior.out (by have := q.raw.inside; have := q.raw.fork.nn; omega)
lemma context (h : Both w A C R S B M L) (u1 : BlockRun w A C t u i)
    (u2 : BlockRun w C A u a j) (late : L ≤ a-p) :
    a-t+C.len ≤ 2*p-s ∨ (a-p = t ∧ j = 1 ∧ i < Alternating.tally w A a b) := by
  by_cases enough : a-t+C.len ≤ 2*p-s
  · exact Or.inl enough
  have le := q.back h.best.toEndPair u1 u2
  have bound := q.raw.inside
  have eq : a-p = t := by
    by_contra ne
    have := h.best.right.distance q.prior.out.fromA u1.begins (by omega)
    omega
  subst t
  obtain ⟨z,g,v,r,hi⟩ := u1
  have ef := (v.step h.best.toEndPair.flip).toNextEnd.unique q.raw.copied.toNextEnd
  subst g
  have low := q.raw.fork.before
  have stop : a = f := by
    have step := u2.lt
    have l := r.first _ step u2.ends
    by_contra ne
    have := h.best.right.distance r.hit u2.ends (by omega)
    omega
  obtain ⟨l,_,o⟩ := q.now.endLeg h.ready.flip
    (by have := q.now.back.1.later; have := q.now.out.later; have := q.raw.fork.nn; omega)
  have inc := fork_larger h.best.toBestPair q.now q.prior o r q.raw.fork (by omega)
  exact Or.inr ⟨rfl,u2.singleton h.best.toEndPair.flip (by rwa [stop]),by omega⟩
end RunPay
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
private def Frequent (P : ℤ → Prop) : Prop := ∀ N, ∃ a, N ≤ a ∧ P a
private def More (w : Line) (A C : Marker) (P : ℤ → Prop) (i : ℕ) (b : ℤ) : Prop :=
  ∃ a, P a ∧ BlockRun w A C a b i
private def Can (w : Line) (A C : Marker) (P : ℤ → Prop) (i : ℕ) : Prop :=
  Frequent (More w A C P i)

private structure LeastAfter (w : Line) (A C : Marker) (P : ℤ → Prop) (i : ℕ) : Prop where
  often : Can w A C P i
  minimal : ∀ j d, Higher w A C i j d → ¬ Can w A C P j
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b t u : ℤ}
  {i j k z : ℕ} {P : ℤ → Prop}
lemma Can.late (p : Can w A C P i) (h : Both w A C R S B M L) (N : ℤ) :
    ∃ a b, N ≤ a ∧ P a ∧ BlockRun w A C a b i := by
  obtain ⟨y,ly,x,q,r⟩ := p (N+2*B)
  have := r.span h
  exact ⟨x,y,by omega,q,r⟩
lemma Can.sizes (p : Can w A C P i) (h : Both w A C R S B M L) :
    0 < i ∧ i ≤ cap w A R := by
  obtain ⟨_,_,_,_,r⟩ := p 0
  exact ⟨r.pos,r.bound h⟩
lemma stable_choices (Q : ℕ → ℤ → Prop) (m : ℕ) :
    ∃ N, ∀ i ≤ m, ∀ t, N ≤ t → Q i t → Frequent (Q i) := by
  classical
  have single (i : ℕ) : ∃ N, ∀ t, N ≤ t → Q i t → Frequent (Q i) := by
    by_cases live : Frequent (Q i)
    · exact ⟨0,fun _ _ _ => live⟩
    unfold Frequent at live
    obtain ⟨n,bad⟩ := not_forall.mp live
    exact ⟨n,fun t l p => (bad ⟨t,l,p⟩).elim⟩
  induction m with
  | zero =>
    obtain ⟨n,r⟩ := single 0
    exact ⟨n,fun i h => by rw [show i = 0 by omega]; exact r⟩
  | succ m ih =>
    obtain ⟨n,r⟩ := ih
    obtain ⟨l,s⟩ := single (m+1)
    refine ⟨max n l,?_⟩
    intro i le t lo p
    rcases le.eq_or_lt with eq|lt
    · subst i
      exact s t (by omega) p
    exact r i (by omega) t (by omega) p
lemma minimum (h : Both w A C R S B M L) (nonempty : ∃ i, Can w A C P i) :
    ∃ i, LeastAfter w A C P i := by
  obtain ⟨_,order⟩ := ranks h
  obtain ⟨i,r,least⟩ := order.minimize _ nonempty (fun _ p => p.sizes h)
  refine ⟨i,r,?_⟩
  intro j d higher can
  obtain ⟨_,q⟩ := least j can (Ne.symm (higher.ne h.best.toBestPair))
  exact higher.opposite q h.best.toBestPair
lemma continue_run (h : Both w A C R S B M L) (p : Can w C A P j) :
    ∃ i, LeastAfter w A C (More w C A P j) i := by
  apply minimum h
  obtain ⟨N,fixed⟩ := stable_choices (More w A C (More w C A P j)) (cap w A R)
  obtain ⟨t,lo,u,ctx,q⟩ := p (max L N)
  obtain ⟨b,i,k⟩ := q.next h.flip (by omega)
  have := k.lt
  exact ⟨i,fixed i (k.bound h) b (by omega) ⟨t,⟨u,ctx,q⟩,k⟩⟩
lemma LeastAfter.depart (p : LeastAfter w A C P i) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (ne : i ≠ z) (N : ℤ) :
    ∃ a b x f y d q s, P a ∧ Higher w A C i z d ∧
      RunPay w A C a b x f y d q s B ∧ max L N < a+s-3*q ∧
      Alternating.tally w A a b = i ∧ ¬ P (a-q) := by
  obtain ⟨n,fixed⟩ := stable_choices (More w A C P) (cap w A R)
  obtain ⟨T,give⟩ := run_pay h (max n N)
  obtain ⟨a,u,lo,ctx,x,b,v,_,hi⟩ := p.often.late h T
  obtain ⟨ip,il⟩ := p.often.sizes h
  obtain ⟨d,cmp⟩ := best.beats i ip il ne
  obtain ⟨f,y,q,s,pay,late⟩ := give lo v hi best.pos best.le cmp
  refine ⟨a,b,x,f,y,d,q,s,ctx,cmp,pay,by omega,hi,?_⟩
  intro lower
  have := pay.raw.inside
  have := pay.raw.fork.nn
  have := pay.raw.copied.later
  obtain ⟨t,l,r⟩ := pay.prior.endLeg h.ready.flip (by omega)
  have earlier : BlockRun w A C (a-q) t (Alternating.tally w A (a-q) f) :=
    ⟨y,f,pay.prior,r,rfl⟩
  have high := pay.higher
  rw [hi] at high
  apply p.minimal _ s high
  have := earlier.lt
  exact fixed _ (earlier.bound h) _ (by omega) ⟨a-q,lower,earlier⟩
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {x : ℕ → Bool} {e : ℕ → ℤ}
  {B M L : ℤ} {a b i j k n d f l : ℕ}
lemma inv_true : inv x i = true ↔ x i = false := by
  simp [inv]
lemma inv_false : inv x i = false ↔ x i = true := by
  simp [inv]
lemma dec_neg {P : Prop} [Decidable P] : decide P = false ↔ ¬ P := by
  by_cases h : P <;> simp [h]
lemma Chunk.fall (p : Chunk x a k) (q : Chunk (inv x) (a+k) j)
    (r : Chunk x (a+k+j) i) :
    MatchBits x (a+1) (Projection.fall k j i) (k+j+i) := by
  intro b le
  rcases lt_or_ge b k with lt|ge
  · rw [p.middle _ (by omega) (by omega)]
    symm
    rw [Projection.fall,dec_neg]
    omega
  rcases lt_or_ge b (k+j) with low|high
  · rw [inv_false.mp (q.middle (a+1+b) (by omega) (by omega))]
    symm
    rw [Projection.fall,decide_eq_true_eq]
    omega
  rcases le.eq_or_lt with eq|lt
  · rw [show a+1+b = a+k+j+i+1 by omega,r.stop]
    symm
    rw [Projection.fall,decide_eq_true_eq]
    omega
  rw [r.middle _ (by omega) (by omega)]
  symm
  rw [Projection.fall,dec_neg]
  omega
lemma MatchBits.descending (p : MatchBits x (a+1) (fall l j i) (l+j+i))
    (mid : 2 ≤ j) (pos : 0 < i) (big : 0 < l) :
    MatchBits x (a+1) (crown l) l ∧ Chunk (inv x) (a+l) j ∧
      Chunk x (a+l+j) i := by
  refine ⟨?_,⟨by omega,?_,?_,?_⟩,pos,?_,?_,?_⟩
  · intro b le
    rcases le.eq_or_lt with eq|lt
    · rw [eq,(p.fall_pos (k := a+1+l) (by omega) (by omega)).mpr (by omega)]
      simp [crown]
    rw [(p.fall_neg (k := a+1+b) (by omega) (by omega)).mpr (by omega)]
    simp [crown,not_le_of_gt lt]
  · rw [inv_true,p.fall_neg (by omega) (by omega)]
    omega
  · intro b lo hi
    rw [inv_false,p.fall_pos (by omega) (by omega)]
    omega
  · rw [inv_true,p.fall_neg (by omega) (by omega)]
    omega
  · rw [p.fall_pos (by omega) (by omega)]
    omega
  · intro b lo hi
    rw [p.fall_neg (by omega) (by omega)]
    omega
  rw [p.fall_pos (by omega) (by omega)]
  omega
lemma Three.sizes (q : Three w A C k j i) (h : Both w A C R S B M L) :
    0 < k ∧ k ≤ cap w A R ∧ 0 < j ∧ j ≤ cap w C S ∧ 0 < i ∧ i ≤ cap w A R := by
  obtain ⟨_,_,_,_,_,u,v,r⟩ := q 0
  exact ⟨u.pos,u.bound h,v.pos,v.bound h.flip,r.pos,r.bound h⟩
lemma Three.bits (q : Three w A C k j i) (h : Layout w A C R S B M L e x) :
    OftenBits x (fall k j i) (k+j+i) := by
  intro N
  obtain ⟨t,u,v,s,lo,p,r,f⟩ := q (e N)
  obtain ⟨a,l,eq,head,step⟩ := h.locate_run h.best.toLivePair h.ready
    ((h.late N).trans lo) lo p
  subst u
  obtain ⟨mid,stop⟩ := h.reverse.show_bits r
  subst v
  exact ⟨a+1,by omega,head.fall mid (h.show_bits f).1⟩
lemma Three.promote_bits (q : Three w A C k j i) (h : Layout w A C R S B M L e x)
    (lt : i < k) (mid : 2 ≤ j) :
    OftenBits x (fall (cap w A R) j i) (cap w A R+j+i) := by
  obtain ⟨_,big,_,_,pos,_⟩ := q.sizes h.toBoth
  intro N
  obtain ⟨a,b,lo,_,s,r,l,t⟩ := h.meet h.best h.actual h.maximum (q.bits h)
    (crown_rigid (by omega)) (fall_rigid lt pos mid) N
  exact ⟨a,lo,join_fall s r lt pos mid big l t⟩

theorem Three.promote (q : Three w A C k j i) (h : Both w A C R S B M L)
    (lt : i < k) (mid : 2 ≤ j) : Three w A C (cap w A R) j i := by
  obtain ⟨e,x,s⟩ := layout h
  obtain ⟨_,big,_,_,pos,_⟩ := q.sizes h
  intro N
  obtain ⟨m,late⟩ := s.beyond N
  obtain ⟨a,lo,p⟩ := q.promote_bits s lt mid (m+1)
  cases a with
  | zero => omega
  | succ a =>
    obtain ⟨first_,second,third⟩ := MatchBits.descending p mid pos (by omega)
    exact ⟨_,_,_,_,late.trans (s.strict.monotone (show m ≤ a by omega)),
      s.read (s.full first_),s.reverse.read second,s.read third⟩

theorem Three.unique_descent (q : Three w A C k j i) (r : Three w A C n d f)
    (h : Both w A C R S B M L) (lt : i < k) (mid : 2 ≤ j)
    (lt' : f < n) (mid' : 2 ≤ d) : j = d ∧ i = f := by
  obtain ⟨e,x,s⟩ := layout h
  obtain ⟨_,big,_,_,pos,_⟩ := q.sizes h
  obtain ⟨_,high,_,_,pos',_⟩ := r.sizes h
  have li := lt.trans_le big
  have lf := lt'.trans_le high
  obtain ⟨a,b,_,_,u,v,left,right⟩ := s.meet h.best h.actual
    (q.promote_bits s lt mid) (r.promote_bits s lt' mid')
    (fall_rigid li pos mid) (fall_rigid lf pos' mid') 0
  have eq : a = b := by
    rcases le_total a b with le|le
    · exact fall_overlap u v li mid le right
    exact (fall_overlap v u lf mid' le left).symm
  subst b
  exact fall_unique u v pos pos'
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c t u d : ℤ}
  {i j k z : ℕ}
lemma BlockRun.room (p : BlockRun w A C a b i) (g : EndPair w A C) :
    A.len ≤ b-a := by
  have := g.apart _ _ p.ends p.begins
  have := p.lt
  have := g.right.pos
  omega
lemma replay_pair (h : Both w A C R S B M L)
    (p : BlockRun w A C a b i) (q : BlockRun w C A b c j)
    (cp : Tail w w c t d) (full : c-a+C.len ≤ d)
    (late : L ≤ t-(c-a)) (r : Direct w C A t u) :
    BlockRun w A C (t-(c-a)) (t-(c-b)) i ∧ BlockRun w C A (t-(c-b)) t j := by
  have := p.room h.best.toEndPair
  have := h.best.right.pos
  have := p.lt
  have last := q.replay h.flip cp (by omega) (by omega) r
  obtain ⟨z,sw⟩ := last.left
  have := q.lt
  have back := cp.back (k := c-b) (by omega)
  rw [show c-(c-b) = b by omega] at back
  have first_ := p.replay h back (by omega) (by omega) sw
  rw [show t-(c-b)-(b-a) = t-(c-a) by omega] at first_
  exact ⟨first_,last⟩
private def Anywhere (_ : ℤ) : Prop := True
private def Past2 (w : Line) (A C : Marker) (i j : ℕ) : ℤ → Prop :=
  More w C A (More w A C Anywhere i) j
lemma Twins.frequent (p : Twins w A C i j) : Frequent (Past2 w A C i j) := by
  intro N
  obtain ⟨a,b,c,l,u,v⟩ := p N
  exact ⟨c,(l.trans u.lt.le).trans v.lt.le,b,⟨a,trivial,u⟩,v⟩
lemma Twins.sizes (p : Twins w A C i j) (h : Both w A C R S B M L) :
    0 < i ∧ i ≤ cap w A R ∧ 0 < j ∧ j ≤ cap w C S := by
  obtain ⟨_,_,_,_,u,v⟩ := p 0
  exact ⟨u.pos,u.bound h,v.pos,v.bound h.flip⟩
lemma twins_of_freq (h : Both w A C R S B M L) (p : Frequent (Past2 w A C i j)) :
    Twins w A C i j := by
  intro N
  obtain ⟨c,l,b,⟨a,_,r⟩,q⟩ := p (N+4*B)
  have := r.span h
  have := q.span h.flip
  exact ⟨a,b,c,by omega,r,q⟩
lemma three_of_can (h : Both w A C R S B M L) (p : Can w A C (Past2 w A C i j) k) :
    Three w A C i j k := by
  intro N
  obtain ⟨c,d,l,⟨b,⟨a,_,r⟩,q⟩,s⟩ := p.late h (N+4*B)
  have := r.span h
  have := q.span h.flip
  exact ⟨a,b,c,d,by omega,r,q,s⟩
lemma LeastAfter.pair (v : LeastAfter w A C (Past2 w A C i j) k)
    (h : Both w A C R S B M L) (best : Preferred w A C (cap w A R) z) :
    k = z ∨ (j = 1 ∧ i < k) := by
  by_cases eq : k = z
  · exact Or.inl eq
  obtain ⟨a,b,x,f,y,d,p,s,⟨u,⟨t,_,r⟩,q⟩,_,pay,late,hi,missing⟩ :=
    v.depart h best eq L
  have := pay.raw.inside
  have := pay.raw.fork.nn
  rcases pay.context h r q (by omega) with full|⟨_,one,gt⟩
  · obtain ⟨k',l'⟩ := replay_pair h r q pay.raw.copy.flip full
      (by have := h.best.right.pos; omega) pay.prior.out
    exact (missing ⟨_,⟨_,trivial,k'⟩,l'⟩).elim
  exact Or.inr ⟨one,by omega⟩

theorem Twins.least (p : Twins w A C i j) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (test : 2 ≤ j ∨ i = cap w A R) :
    LeastAfter w A C (Past2 w A C i j) z := by
  obtain ⟨k,r⟩ := continue_run h (P := More w A C Anywhere i) (j := j) p.frequent
  rcases LeastAfter.pair (i := i) (j := j) r h best with same|higher
  · subst k
    exact r
  have := r.often.sizes h
  omega

theorem Twins.extend (p : Twins w A C i j) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (mid : 2 ≤ j) :
    Three w A C i j z :=
  three_of_can h (p.least h best (Or.inl mid)).often

theorem Twins.extend_top (p : Twins w A C (cap w A R) j) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) :
    Three w A C (cap w A R) j z :=
  three_of_can h (p.least h best (Or.inr rfl)).often
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
private def Past (w : Line) (A C : Marker) : List ℕ → ℤ → Prop
  | [],_ => True
  | i :: xs,b => ∃ a, Past w C A xs a ∧ BlockRun w A C a b i

private inductive Parsed (w : Line) : Marker → Marker → List ℕ → ℤ → ℤ → Prop
  | nil (A C : Marker) (b : ℤ) : Parsed w A C [] b (b-A.len)
  | cons {A C : Marker} {a b o : ℤ} {i : ℕ} {xs : List ℕ}
      (run : BlockRun w A C a b i) (earlier : Parsed w C A xs a o) :
      Parsed w A C (i :: xs) b o
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d u t o y : ℤ}
  {i j k : ℕ} {xs ys : List ℕ}
lemma Past.parse (h : Past w A C xs b) : ∃ o, Parsed w A C xs b o := by
  induction xs generalizing A C b with
  | nil => exact ⟨_,.nil _ _ _⟩
  | cons i xs ih =>
    obtain ⟨a,f,r⟩ := h
    obtain ⟨o,l⟩ := ih f
    exact ⟨o,.cons r l⟩
lemma BlockRun.same_end (p : BlockRun w A C a b i)
    (q : BlockRun w A C t b j) (g : EndPair w A C) : a = t ∧ i = j := by
  obtain ⟨x,y,r,s,h⟩ := p
  obtain ⟨u,d,f,l,k⟩ := q
  have end_ := s.toNextEnd.unique l.toNextEnd
  subst d
  have left := r.step g.flip
  have right := f.step g.flip
  have eq : a = t := by
    rcases lt_trichotomy a t with lt|eq|gt
    · have := left.first _ lt right.start
      have := right.later
      omega
    · exact eq
    have := right.first _ gt left.start
    have := left.later
    omega
  subst t
  exact ⟨rfl,h.symm.trans k⟩
namespace Parsed
lemma past (p : Parsed w A C xs b o) : Past w A C xs b := by
  induction p with
  | nil => trivial
  | cons r _ ih => exact ⟨_,ih,r⟩
lemma uncons (p : Parsed w A C (i :: xs) b o) :
    ∃ a, BlockRun w A C a b i ∧ Parsed w C A xs a o := by
  cases p with
  | cons r g => exact ⟨_,r,g⟩
lemma start (p : Parsed w A C xs b o) (g : EndPair w A C) : o ≤ b-A.len := by
  induction p with
  | nil => exact le_rfl
  | cons r _ ih =>
    have := r.room g
    have := g.right.pos
    have := ih g.flip
    omega
lemma same (p : Parsed w A C xs b o) (q : Parsed w A C ys b y) (g : EndPair w A C) :
    ∀ k, k < xs.length → k < ys.length → xs[k]? = ys[k]? := by
  induction xs generalizing A C ys b with
  | nil =>
    intro k l
    simp at l
  | cons i xs ih =>
    cases ys with
    | nil =>
      intro k _ l
      simp at l
    | cons j ys =>
      obtain ⟨a,r,f⟩ := p.uncons
      obtain ⟨u,s,h⟩ := q.uncons
      obtain ⟨eq,lab⟩ := r.same_end s g
      subst u
      subst j
      intro k lo hi
      cases k with
      | zero => rfl
      | succ k =>
        simp only [List.length_cons,Nat.succ_lt_succ_iff] at lo hi
        exact ih f h g.flip k lo hi
lemma replay (p : Parsed w A C xs b o) (h : Both w A C R S B M L)
    (cp : Tail w w b t d) (full : b-o ≤ d) (late : L ≤ t-d)
    (s : Direct w A C t u) : ∃ q, Parsed w A C xs t q := by
  induction xs generalizing A C R S b t d u with
  | nil => exact ⟨_,.nil _ _ _⟩
  | cons i xs ih =>
    obtain ⟨a,r,v⟩ := p.uncons
    have := v.start h.best.toEndPair.flip
    have := h.best.right.pos
    have := r.lt
    have r' := r.replay h cp (by omega) (by omega) s
    obtain ⟨z,f⟩ := r'.left
    have left := cp.back (k := b-a) (by omega)
    rw [show b-(b-a) = a by omega] at left
    obtain ⟨q,g⟩ := ih v h.flip left (by omega) (by omega) f
    exact ⟨q,.cons r' g⟩
end Parsed
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d u t o y p s f : ℤ} {i j k q : ℕ} {xs : List ℕ}
lemma BlockRun.before_last (h : BlockRun w C A b c j) (g : EndPair w A C)
    (v : Direct w C A t u) (lt : t < c) : t ≤ b := by
  obtain ⟨_,_,r,q,_⟩ := h
  by_contra! high
  have := (r.step g).first _ (high.trans v.later) v.hit
  have := q.later
  exact v.empty _ lt (by omega) q.fromA
lemma Parsed.empty (r : Parsed w A C [] b o) : o = b-A.len := by
  cases r
  rfl
lemma Parsed.cut (r : Parsed w C A xs a o) (g : EndPair w A C) (atA : C.ends w a)
    (sw : Direct w C A t u) (early : t ≤ a) (late : o < t) :
    ∃ q, q % 2 = 0 ∧ q ≤ xs.length ∧
      Parsed w C A (xs.take q) a (t-C.len) ∧ Parsed w C A (xs.drop q) t o := by
  suffices ∀ n : ℕ, xs.length ≤ n →
      ∃ q, q % 2 = 0 ∧ q ≤ xs.length ∧
        Parsed w C A (xs.take q) a (t-C.len) ∧ Parsed w C A (xs.drop q) t o from
    this _ le_rfl
  intro n
  induction n generalizing xs a with
  | zero =>
    intro size
    have eq : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    have same : t = a := by
      by_contra ne
      have := g.right.distance sw.fromA atA (by omega)
      have := r.empty
      omega
    subst a
    exact ⟨0,rfl,by omega,.nil _ _ _,r⟩
  | succ n ih =>
    intro size
    rcases early.eq_or_lt with eq|lt
    · subst a
      exact ⟨0,rfl,by omega,.nil _ _ _,r⟩
    cases xs with
    | nil =>
      have := g.right.distance sw.fromA atA lt
      have := r.empty
      omega
    | cons j rest =>
      obtain ⟨b,h,l⟩ := r.uncons
      cases rest with
      | nil =>
        have := l.empty
        have := h.before_last g sw lt
        have := g.apart _ _ h.begins sw.fromA
        have := g.right.pos
        omega
      | cons i tail =>
        obtain ⟨c,k,v⟩ := l.uncons
        have before := k.before_next h g sw lt
        simp only [List.length_cons] at size
        obtain ⟨q,even,hi,left,right⟩ := ih v k.begins before (by omega)
        exact ⟨q+2,by omega,by simp only [List.length_cons]; omega,
          .cons h (.cons k left),right⟩

private structure Echo (xs : List ℕ) (q : ℕ) : Prop where
  even : q % 2 = 0
  big : 4 ≤ q
  proper : q < xs.length
  copy : ∀ k, k < q → q+k < xs.length → xs[k]? = xs[q+k]?
lemma Parsed.echo (r : Parsed w C A xs a o) (h : Both w A C R S B M L)
    (atA : C.ends w a) (sw : Direct w C A t u)
    (early : t < a) (cp : Tail w w a t d) (full : a-t+C.len ≤ d)
    (late : L ≤ t-d) (miss : o < a-d) :
    ∃ q, 0 < q ∧ q % 2 = 0 ∧ q < xs.length ∧ Parsed w C A (xs.take q) a (t-C.len) ∧
      ∀ k, k < q → q+k < xs.length → xs[k]? = xs[q+k]? := by
  have := h.best.right.pos
  obtain ⟨q,ev,hi,first_,last⟩ := r.cut h.best.toEndPair atA sw early.le (by omega)
  have pos : 0 < q := by
    by_contra! bad
    have eq : q = 0 := by omega
    subst q
    have := first_.empty
    omega
  have lo : q < xs.length := by
    by_contra! bad
    rw [show q = xs.length by omega,List.drop_length] at last
    have := last.empty
    omega
  obtain ⟨l,left⟩ := first_.replay h.flip cp (by omega) late sw
  refine ⟨q,pos,ev,lo,first_,?_⟩
  intro k l r'
  have test := left.same last h.best.toEndPair.flip k
    (by rw [List.length_take]; omega) (by rw [List.length_drop]; omega)
  simpa [List.getElem?_take,List.getElem?_drop,l] using test
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating F3Trace
namespace Projection
private def ShortOnly (xs : List ℕ) : Prop := ∀ q, ¬ Echo xs q
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x f y p d s t u o : ℤ}
  {i j k z n : ℕ} {xs : List ℕ}
lemma short_four (le : xs.length ≤ 4) : ShortOnly xs := by
  intro q h
  have := h.big
  have := h.proper
  omega
lemma RunPay.local_pair (p0 : RunPay w A C a b x f y d p s B)
    (h : Both w A C R S B M L) (late : L < a+s-3*p)
    (r : BlockRun w A C t u i) (q : BlockRun w C A u a j)
    (earlier : Past w C A xs t) (miss : ¬ Past w C A (j::i::xs) (a-p))
    (short : ShortOnly (j::i::xs)) : a-p = t := by
  have le := p0.back h.best.toEndPair r q
  by_contra ne
  have lt : a-p < t := by omega
  have prior := p0.raw.copied.first _ lt r.begins
  have order := r.lt.trans q.lt
  have sep := h.best.right.distance r.begins q.ends order
  have bound := p0.raw.fork.before
  have inside := p0.raw.inside
  have nn := p0.raw.fork.nn
  obtain ⟨o,fst⟩ := earlier.parse
  have path := Parsed.cons q (.cons r fst)
  have low : L ≤ a-p-(2*p-s) := by omega
  have cut : o < a-(2*p-s) := by
    by_contra! ge
    obtain ⟨_,copy⟩ := path.replay h.flip p0.raw.copy.flip (by omega) low p0.prior.out
    exact miss copy.past
  obtain ⟨l,pos,even,len,first_,same⟩ := path.echo h q.ends p0.prior.out
    (by omega) p0.raw.copy.flip (by omega) low cut
  have big : 4 ≤ l := by
    by_contra! small
    have eq : l = 2 := by omega
    subst l
    change Parsed w C A [j,i] a (a-p-C.len) at first_
    obtain ⟨v,last,left⟩ := first_.uncons
    have vu := (last.same_end q h.best.toEndPair.flip).1
    subst v
    obtain ⟨e,prev,atE⟩ := left.uncons
    have := (prev.same_end r h.best.toEndPair).1
    have := atE.empty
    omega
  exact short l ⟨even,big,len,same⟩

private structure Turn (w : Line) (A C : Marker) (L B : ℤ) (xs : List ℕ) (i j k : ℕ)
    (a b x f y d p s u : ℤ) : Prop where
  pay : RunPay w A C a b x f y d p s B
  late : L < a+s-3*p
  first : BlockRun w A C (a-p) u i
  last : BlockRun w C A u a j
  past : Past w C A xs (a-p)
  current : Alternating.tally w A a b = k
lemma LeastAfter.turn (p0 : LeastAfter w A C (Past w C A (j::i::xs)) k)
    (h : Both w A C R S B M L) (best : Preferred w A C (cap w A R) z)
    (ne : k ≠ z) (short : ShortOnly (j::i::xs)) :
    ∃ a b x f y d p s u, Turn w A C L B xs i j k a b x f y d p s u := by
  obtain ⟨a,b,x,f,y,d,p,s,⟨u,⟨t,earlier,r⟩,q⟩,_,pay,late,lab,miss⟩ :=
    p0.depart h best ne L
  have start : L < a+s-3*p := by omega
  have eq := pay.local_pair h start r q earlier miss short
  subst t
  exact ⟨a,b,x,f,y,d,p,s,u,pay,start,r,q,earlier,lab⟩
namespace Turn
variable (v : Turn w A C L B xs i j k a b x f y d p s u)
include v
lemma via (g : EndPair w A C) : Direct w A C u f ∧ Alternating.tally w A (a-p) f = i := by
  obtain ⟨_,c,m,r,tie⟩ := v.first
  have eq := (m.step g.flip).toNextEnd.unique v.pay.raw.copied.toNextEnd
  subst c
  exact ⟨r,tie⟩
lemma departure (g : EndPair w A C) : Higher w A C k i s := by
  have q := v.pay.higher
  rwa [v.current,(v.via g).2] at q
lemma replay_last (h : Both w A C R S B M L) :
    BlockRun w C A (u-p) (a-p) j := by
  have := v.first.room h.best.toEndPair
  have := v.pay.raw.inside
  have := v.pay.raw.fork.nn
  have := v.late
  have := v.last.lt
  have := h.best.left.pos
  have q := v.last.replay h.flip v.pay.raw.copy.flip (by omega) (by omega) v.pay.prior.out
  rwa [show a-p-(a-u) = u-p by omega] at q
lemma twice (h : Both w A C R S B M L) (mid : 2 ≤ j) :
    BlockRun w A C (a-2*p) (u-p) i ∧ BlockRun w C A (u-p) (a-p) j := by
  have := v.pay.raw.inside
  have := v.pay.raw.fork.nn
  have := v.late
  have more := (v.pay.context h v.first v.last (by omega)).resolve_right (by omega)
  have pair := replay_pair h v.first v.last v.pay.raw.copy.flip more (by omega)
    v.pay.prior.out
  rwa [show a-p-(a-(a-p)) = a-2*p by omega,show a-p-(a-u) = u-p by omega] at pair
end Turn
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
private def SeenRuns (w : Line) (A C : Marker) (xs : List ℕ) : Prop :=
  Frequent (Past w A C xs)
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {i j k l z v : ℕ} {xs : List ℕ}
lemma LeastAfter.seen (p : LeastAfter w A C (Past w C A xs) i) :
    SeenRuns w A C (i::xs) := p.often
lemma SeenRuns.choose (p : SeenRuns w C A (i::xs)) (h : Both w A C R S B M L) :
    ∃ k, LeastAfter w A C (Past w C A (i::xs)) k :=
  continue_run h (P := Past w A C xs) (j := i) p
lemma SeenRuns.triple (p : SeenRuns w A C (k::j::i::xs)) (h : Both w A C R S B M L) :
    Three w A C i j k := by
  apply three_of_can h
  intro N
  obtain ⟨d,lo,c,⟨b,⟨a,_,r⟩,s⟩,v⟩ := p N
  exact ⟨d,lo,c,⟨b,⟨a,trivial,r⟩,s⟩,v⟩
lemma SeenRuns.head (p : SeenRuns w A C (i::xs)) (h : Both w A C R S B M L) :
    0 < i ∧ i ≤ cap w A R := by
  obtain ⟨_,_,_,_,r⟩ := p 0
  exact ⟨r.pos,r.bound h⟩
lemma SeenRuns.force_one (p : SeenRuns w C A (j::i::k::xs)) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (ne : k ≠ j)
    (short : ShortOnly (j::i::k::xs)) :
    SeenRuns w A C (z::j::i::k::xs) := by
  obtain ⟨y,s⟩ := p.choose h
  by_cases same : y = z
  · subst y
    exact s.seen
  obtain ⟨_,_,_,_,_,_,_,_,_,turn⟩ := s.turn h best same short
  obtain ⟨_,_,r⟩ := turn.past
  exact (ne (r.same_end (turn.replay_last h) h.best.toEndPair.flip).2).elim
lemma SeenRuns.force_two (p : SeenRuns w C A (j::i::k::l::xs)) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (mid : 2 ≤ j) (ne : l ≠ i)
    (short : ShortOnly (j::i::k::l::xs)) :
    SeenRuns w A C (z::j::i::k::l::xs) := by
  obtain ⟨y,s⟩ := p.choose h
  by_cases same : y = z
  · subst y
    exact s.seen
  obtain ⟨_,_,_,_,_,_,_,_,_,turn⟩ := s.turn h best same short
  obtain ⟨_,⟨_,_,r⟩,q⟩ := turn.past
  obtain ⟨r',q'⟩ := turn.twice h mid
  have eq := (q.same_end q' h.best.toEndPair.flip).1
  rw [eq] at r
  exact (ne (r.same_end r' h.best.toEndPair).2).elim
lemma short_five (ne : i ≠ z) : ShortOnly [z,v,z,v,i] := by
  intro q h
  have := h.big
  have small : q < 5 := h.proper
  have eq : q = 4 := by omega
  subst q
  have e : some z = some i := h.copy 0 (by decide) (by simp)
  exact ne (Option.some.inj e.symm)
lemma short_six (ne : i ≠ z) (v : ℕ) : ShortOnly [v,z,v,z,v,i] := by
  intro q h
  have := h.big
  have := h.even
  have small : q < 6 := h.proper
  have eq : q = 4 := by omega
  subst q
  have e : some z = some i := h.copy 1 (by decide) (by simp)
  exact ne (Option.some.inj e.symm)

theorem Twins.first_five (p : Twins w A C i v) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (other : Preferred w C A (cap w C S) v)
    (mid : 2 ≤ v) (ne : i ≠ z) : SeenRuns w A C [z,v,z,v,i] := by
  have first_ : SeenRuns w A C [z,v,i] := (p.least h best (Or.inl mid)).often
  have next := first_.force_one h.flip other ne (short_four (by simp))
  exact next.force_two h best mid ne (short_four (by simp))
end Projection
end F1Rows
end

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t r u f k : ℤ} {e : ℕ → ℤ} {i j : ℕ}
lemma returnCopy (h : ReturnTo w A a b)
    (cp : Tail w w b t (b-a+A.len)) : ReturnTo w A (t-(b-a)) t := by
  have ba := h.later
  have start := h.start.copy cp (by omega) ba.le
  refine ⟨⟨by omega,h.hit.transfer cp (by omega),?_⟩,start⟩
  intro i late hit
  by_contra! lt
  have back := hit.copy cp.flip (by omega) lt.le
  have := h.first _ (by omega) back
  omega
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma prior (u : A.ends w a) (late : L ≤ a) : w (a-A.len-1) = 2 := by
  have := h.actual.bp
  exact Isolated.preceded h.actual h.best
    (fun t l d le => h.live t l d (by omega)) u late
end Both

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma locateA (hit : A.ends w a) (late : e i ≤ a) : ∃ j, i ≤ j ∧ e j = a := by
  obtain ⟨n,le⟩ := h.beyond a
  obtain ⟨j,_,eq⟩ := h.cover hit ((h.strict.monotone (Nat.zero_le i)).trans late) le
  exact ⟨j,h.strict.le_iff_le.mp (by rwa [eq]),eq⟩
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace

private structure HighMark (w : Line) (A C D : Marker) (e : ℕ → ℤ) (k : ℕ) : Prop where
  live : D.recurs w
  hard : HardEnd w D
  span : A.len+C.len ≤ D.len
  final_ : A.ends w D.stop
  clean : Clean w A D
  level : ∀ i, D.ends w (e (i+1)) ↔ k ≤ counts w C e i
variable {w : Line} {A C D E : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L a b t y : ℤ} {i j k m : ℕ}
lemma HighMark.atA (v : HighMark w A C D e k) (hit : D.ends w t) : A.ends w t :=
  v.clean.occurs hit
lemma HighMark.fits (v : HighMark w A C D e k) (u : ReturnTo w A a b)
    (hit : D.ends w b) : D.len ≤ b-a := by
  have := v.clean.2.2 _ _ hit u.start u.later
  omega
lemma HighMark.room (v : HighMark w A C D e k) (u : Trace w A e)
    (hi : k ≤ counts w C e i) : D.len ≤ e (i+1)-e i :=
  v.fits (u.step i) ((v.level i).mpr hi)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma anchor_present (f : LiveSpan w C A a b) (hit : (piece C a b).ends w (e (i+1))) :
    depth w C a b ≤ counts w C e i := by
  have cp := f.1.transfer h.best.toEndPair.flip hit
  have low : e i < e (i+1)-(b-a) := by
    rcases lt_trichotomy (e i) (e (i+1)-(b-a)) with l|eq|gt
    · exact l
    · have := h.best.apart _ _ (h.step i).start cp.fromA
      have := h.best.left.pos
      have := h.best.right.pos
      omega
    have := cp.first _ gt (h.step i).start
    have := (h.step i).later
    omega
  obtain ⟨j,z,l,eq,le,v⟩ := h.locate cp low
  have same := h.strict.injective eq
  have jj : j = i := by omega
  subst j
  unfold counts
  rw [tour_tally v,depth_le h.best.toBestPair f v.back]
  omega
lemma anchor_level (f : LiveSpan w C A a b) (i : ℕ) :
    (piece C a b).ends w (e (i+1)) ↔ depth w C a b ≤ counts w C e i := by
  refine ⟨h.anchor_present f,?_⟩
  intro le
  obtain ⟨z,v⟩ := h.positive ((depth_pos f).trans_le le)
  unfold counts at le
  rw [tour_tally v,depth_le h.best.toBestPair f v.back] at le
  exact h.best.toBestPair.flip.chain f v.back le

theorem high_mark (pos : 0 < k) (le : k ≤ cap w C S) :
    ∃ D, HighMark w A C D e k := by
  obtain ⟨i,_,eq⟩ := h.realize pos le 0
  obtain ⟨t,v⟩ := h.positive (i := i) (by omega)
  have f := v.back
  have clean := f.1.clean h.best.toEndPair.flip
  have size := f.1.room h.best.toEndPair.flip
  refine ⟨piece C t (e (i+1)),f.2,clean.hardEnd h.best.left,?_,f.1.hit,clean,?_⟩
  · change A.len+C.len ≤ e (i+1)-t+C.len
    omega
  intro j
  unfold counts at eq
  rw [tour_tally v] at eq
  rw [← eq]
  exact h.anchor_level f j
lemma short_return (u : counts w C e i < counts w C e j) :
    e (i+1)-e i < e (j+1)-e j := by
  have bound : spanLabel e i < spanLabel e j := by
    rcases Nat.eq_zero_or_pos (counts w C e i) with zero|pos
    · exact h.self_short zero (by omega)
    exact lt_of_not_ge fun ge => (not_le_of_gt u) ((h.label_le (by omega) pos).mp ge)
  have := (h.step i).later
  have := (h.step j).later
  unfold spanLabel at bound
  omega
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d f g i j x y z t p : ℤ}
lemma stepped (u : SameReturn w a b c d) (eq : c = a+p)
    (lo : a ≤ i) (hi : i < b) : w i = w (i+p) := by
  have cp := u.2 (i-a) (by omega) (by omega)
  rwa [show a+(i-a) = i by omega,show c+(i-a) = i+p by omega] at cp
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma ordered_tail (u : Tour w A C a b x) (v : Tour w A C c d y)
    (late : L ≤ a) (later : L ≤ c) (le : b-x ≥ d-y) :
    Tail w w b d (d-y+C.len+1) := by
  have cp := h.best.toBestPair.flip.chain v.back u.back le
  have hit := v.back.1.transfer h.best.toEndPair.flip cp
  have low := u.out.later
  have high := v.out.later
  intro k lo hi
  by_cases more : -(d-y+C.len) ≤ k
  · exact cp.flip _ more hi
  rw [show b+k = b-(d-y)-C.len-1 by omega,show d+k = y-C.len-1 by omega,
    h.flip.prior hit.fromA (by omega),h.flip.prior v.out.hit (by omega)]

theorem ordered (u : Tour w A C a b x) (v : Tour w A C c d y)
    (r : Tour w A C f g z) (exit_ : Direct w A C i t)
    (early : L ≤ a) (_left : b ≤ c) (middle : d ≤ f) (_right : g ≤ i)
    (ge : tally w C c d ≤ tally w C a b) (same : tally w C c d = tally w C f g)
    (gap : SameReturn w b c d f) (end_ : SameReturn w d f g i) : False := by
  have ub := u.back.1.later
  have ux := u.out.later
  have vc := v.out.later
  have vd := v.back.1.later
  have rz := r.out.later
  have rg := r.back.1.later
  have xy := u.out.unique h.best.toBestPair v.out
  have yz := v.out.unique h.best.toBestPair r.out
  have zt := r.out.unique h.best.toBestPair exit_
  have l := gap.1
  have m := end_.1
  have vr := same_tour h.best.toBestPair.flip v r same
  have len := vr.1
  have order := (tour_order h.best.toBestPair v u).mp ge
  have head := h.ordered_tail u v early (by omega) (by omega)
  let lag := z-f-C.len-1
  have lagEq : lag = z-f-C.len-1 := rfl
  have body (k : ℤ) (lo : b ≤ k) (hi : k < f) : w k = w (k+(f-c)) := by
    rcases lt_or_ge k c with lt|lc
    · exact stepped gap (by omega) lo lt
    rcases lt_or_ge k d with lt|ld
    · exact stepped vr (by omega) lc lt
    exact stepped end_ (by omega) ld hi
  have pc := h.best.right.pos
  have cube := buildCube (w := w) (a := b) (b := d) (c := f) (d := i)
    (p := f-c) (s := lag) (by omega) (by omega) (by omega) body
    (head.sub (by omega))
    ((direct_same h.best.toBestPair r.out exit_).2.sub (by omega))
  have bound := v.back.1.short h.actual.toHistory h.best.toEndPair.flip h.best.oftenC
  have := h.actual.bp
  have := h.base
  have room := exit_.toChange.toUntilEnd.room h.best.toEndPair
  have force := h.actual.force _ _ (by omega) (by omega) cube
  have before := h.flip.prior exit_.hit (by omega)
  rw [show i+lag = t-C.len-1 by omega,before] at force
  omega
end Both
end Alternating

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d f g t u v x y : ℤ}
  {i j k l z : ℕ} {xs : List ℕ}
lemma BlockRun.after_switch (p : BlockRun w C A a b i)
    (q : BlockRun w C A c d i) (best : BestPair w A C)
    (first_ : Direct w A C a x) (second : Direct w A C c y) :
    SameReturn w x b y d := by
  have cp := p.literal best.flip q
  have eq := cp.1
  have same := first_.unique best second
  have := first_.later
  refine ⟨by omega,?_⟩
  intro k l r
  have e := cp.2 (x-a+k) (by omega) (by omega)
  rwa [show a+(x-a+k) = x+k by omega,show c+(x-a+k) = y+k by omega] at e
lemma BlockRun.leg (p : BlockRun w C A a b i) (first_ : Direct w A C a x) : x ≤ b := by
  obtain ⟨_,_,v,r,_⟩ := p
  have := v.out.toNextEnd.unique first_.toNextEnd
  have := tour_inside v r
  omega

theorem six_ban (h : Both w A C R S B M L)
    (r0 : BlockRun w A C a b i) (s0 : BlockRun w C A b c j)
    (r1 : BlockRun w A C c d k) (s1 : BlockRun w C A d f j)
    (r2 : BlockRun w A C f g k) (s2 : BlockRun w C A g t j)
    (late : L ≤ a) (le : k ≤ i) : False := by
  obtain ⟨_,_,v0,e0,eq0⟩ := r0
  obtain ⟨_,_,v1,e1,eq1⟩ := r1
  obtain ⟨_,_,v2,e2,eq2⟩ := r2
  obtain ⟨_,o⟩ := s2.right
  exact h.flip.ordered v0 v1 v2 o late (s0.leg e0) (s1.leg e1) (s2.leg e2)
    (by omega) (eq1.trans eq2.symm) (s0.after_switch s1 h.best.toBestPair e0 e1)
    (s1.after_switch s2 h.best.toBestPair e1 e2)
lemma SeenRuns.six (p : SeenRuns w C A (j::k::j::k::j::i::xs))
    (h : Both w A C R S B M L) (le : k ≤ i) : False := by
  obtain ⟨t,late,g,⟨f,⟨d,⟨c,⟨b,⟨a,_,r0⟩,s0⟩,r1⟩,s1⟩,r2⟩,s2⟩ := p (L+12*B)
  have := r0.span h
  have := r1.span h
  have := r2.span h
  have := s0.span h.flip
  have := s1.span h.flip
  have := s2.span h.flip
  exact six_ban h r0 s0 r1 s1 r2 s2 (by omega) le
lemma BlockRun.sharp (r : BlockRun w A C a b i) (q : BlockRun w A C c d j)
    (h : Both w A C R S B M L) (lt : i < j) (cp : Tail w w b d t) :
    t < b-a+C.len ∧ t < d-c := by
  obtain ⟨x,y,v,s,eq⟩ := r
  obtain ⟨z,u,p,f,same⟩ := q
  have ne : y-a < u-c := by
    apply lt_of_not_ge
    intro ge
    have := (tour_order h.best.toBestPair.flip p v).mpr ge
    omega
  have len := s.unique h.best.toBestPair f
  have base := (direct_same h.best.toBestPair s f).2.tail
  rw [show b+(y-b) = y by omega,show d+(y-b) = u by omega] at base
  have := h.flip.sharp v p ne (putTail base cp len le_rfl)
  have := p.out.toChange.toUntilEnd.room h.best.toEndPair.flip
  omega
lemma BlockRun.not_same (r : BlockRun w A C a b i) (q : BlockRun w A C c d j)
    (h : Both w A C R S B M L) (ne : i ≠ j) (cp : Tail w w b d t) :
    t < d-c+C.len := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · have := (r.sharp q h lt cp).2
    have := h.best.right.pos
    omega
  exact (q.sharp r h gt cp.flip).1
end Projection
end F1Rows
end

namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t l p s f : ℤ} {e : ℕ → ℤ} {i j q r n : ℕ}
lemma moveEnd (cp : Block w w a x s) (hit : C.ends w t)
    (lo : a ≤ t-C.len) (hi : t ≤ a+s) : C.ends w (x+(t-a)) := by
  intro k lk hk
  rw [hit _ lk hk,show t+k = a+(t-a+k) by omega,show x+(t-a)+k = x+(t-a+k) by omega]
  exact cp _ (by omega) (by omega)
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y t s : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j n H J Y : ℕ}
lemma copy_count (g : EndPair w A C) (p : ReturnTo w A a b)
    (last : Direct w C A t b) (cp : Block w w a x s)
    (low : t-C.len ≤ a+s) (hi : x+s < y) :
    tally w C a b ≤ tally w C x y + 1 := by
  let F (k : ℕ) : ℕ := if b-k = t then 0 else (y-(x+(b-k-a))).toNat
  have move (k : ℕ) (hk : k ∈ spots w C a b) (ne : b-k ≠ t) :
      b-k ≤ t-C.len ∧ a ≤ b-k-C.len ∧ C.ends w (x+(b-k-a)) := by
    obtain ⟨lo,hit⟩ := spot.mp hk
    have start := g.apart _ _ p.start hit
    have stop := g.apart _ _ p.hit hit
    have := g.left.pos
    have := g.right.pos
    have lt : b-k < t := by
      by_contra! bad
      exact last.empty _ (by omega) (by omega) hit
    have := g.right.distance hit last.fromA lt
    exact ⟨by omega,by omega,moveEnd cp hit (by omega) (by omega)⟩
  have eval (k : ℕ) (hk : k ∈ spots w C a b) (ne : b-k ≠ t) :
      (F k : ℤ) = y-(x+(b-k-a)) ∧ 0 < F k := by
    have := (move k hk ne).1
    unfold F
    rw [if_neg ne]
    omega
  unfold tally
  refine le_trans (b := (insert 0 (spots w C x y)).card) ?_ (Finset.card_insert_le _ _)
  apply Finset.card_le_card_of_injOn F
  · intro k hk
    change F k ∈ insert 0 (spots w C x y)
    rw [Finset.mem_insert]
    by_cases eq : b-k = t
    · exact Or.inl (if_pos eq)
    right
    have := (spot.mp hk).1
    have tag := (eval k hk eq).1
    rw [spot,show y-↑(F k) = x+(b-k-a) by omega]
    exact ⟨by omega,(move k hk eq).2.2⟩
  intro k hk j hj same
  by_cases u : b-k = t
  · have fk : F k = 0 := if_pos u
    by_cases v : b-j = t
    · omega
    have := (eval j hj v).2
    omega
  have ek := eval k hk u
  by_cases v : b-j = t
  · have fj : F j = 0 := if_pos v
    omega
  have ej := eval j hj v
  omega
end Alternating

section
namespace F1Rows
open Alternating F3Trace
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x f y p d s t u : ℤ}
  {i j k l : ℕ} {xs : List ℕ}
namespace Turn
section
variable (v : Turn w A C L B xs i j k a b x f y d p s u)
include v
lemma restored (h : Both w A C R S B M L) :
    Restored w (a-2*p) (a-p) (p-s) := by
  have := h.base
  have := h.actual.bp
  have := v.late
  have := v.pay.raw.inside
  have := v.pay.raw.fork.nn
  have raw := v.pay.raw.endpoint.least.1
  have low := v.pay.raw.fork.low
  rw [show p-s = a-2*p-(a+s-3*p) by omega]
  exact restoreBefore (t := a+s-3*p) h.actual (by omega)
    (p := p) (by rwa [sub_add_cancel])
    (by rwa [show a+s-3*p+2*p = a-p+s by omega])
    (by omega) (by omega) (Or.inl (by omega))
lemma after_end (h : Both w A C R S B M L) (reach : u ≤ a-p+s) : i < k := by
  have := v.late
  have := v.pay.raw.inside
  have := v.pay.raw.fork.nn
  have := v.pay.raw.fork.bound
  obtain ⟨r,_,last⟩ := v.pay.now.endLeg h.ready.flip (by omega)
  obtain ⟨prior,eq⟩ := v.via h.best.toEndPair
  have hit := moveEnd v.pay.raw.fork.common.flip prior.fromA
    (by have := v.first.room h.best.toEndPair; omega) reach
  have len := last.unique h.best.toBestPair prior
  have end_ : a+(u-(a-p)) ≤ r :=
    le_of_not_gt fun gt => last.empty _ gt (by omega) hit
  have le := (tour_order h.best.toBestPair.flip v.pay.prior v.pay.now).mpr
    (by omega)
  have := (v.departure h.best.toEndPair).ne h.best.toBestPair
  have := v.current
  omega
lemma adjacent (h : Both w A C R S B M L) (reach : u-A.len ≤ a-p+s) : i ≤ k+1 := by
  obtain ⟨prior,eq⟩ := v.via h.best.toEndPair
  have le := copy_count h.best.toEndPair.flip v.pay.raw.copied prior
    v.pay.raw.fork.common.flip reach v.pay.raw.fork.bound
  rwa [eq,v.current] at le
end
variable (v : Turn w A C L B (j::i::l::xs) i j k a b x f y d p s u)
include v
lemma source (h : Both w A C R S B M L) (mid : 2 ≤ j) :
    ∃ t, Past w A C xs t ∧ BlockRun w C A t (a-2*p) l := by
  obtain ⟨c,⟨b,⟨t,earlier,old⟩,r⟩,q⟩ := v.past
  obtain ⟨r',q'⟩ := v.twice h mid
  rw [(q.same_end q' h.best.toEndPair.flip).1] at r
  rw [(r.same_end r' h.best.toEndPair).1] at old
  exact ⟨_,earlier,old⟩
lemma shorter (h : Both w A C R S B M L) (mid : 2 ≤ j) (lt : l < j) :
    u < a-p+s ∧ i < k := by
  obtain ⟨_,_,old⟩ := v.source h mid
  have := (old.sharp (v.replay_last h) h.flip lt (v.restored h).copy).2
  exact ⟨by omega,v.after_end h (by omega)⟩
lemma different (h : Both w A C R S B M L) (mid : 2 ≤ j) (ne : l ≠ j) :
    u-A.len < a-p+s ∧ i ≤ k+1 := by
  obtain ⟨_,_,old⟩ := v.source h mid
  have := old.not_same (v.replay_last h) h.flip ne (v.restored h).copy
  exact ⟨by omega,v.adjacent h (by omega)⟩
end Turn
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating F3Trace
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d e f u t x y s : ℤ}
  {i j k z : ℕ}
lemma BlockRun.longtail (p : BlockRun w A C a b i) (q : BlockRun w A C c d j)
    (h : Both w A C R S B M L) (lo : L ≤ a) (hi : L ≤ c) (le : i ≤ j)
    (first_ : Direct w C A a x) :
    Tail w w b d (b-x+A.len+1) ∧ w (b-(b-x+A.len+1)) = 2 := by
  obtain ⟨x',y,v,r,eq⟩ := p
  obtain ⟨z,u,m,g,same⟩ := q
  have ex := v.out.toNextEnd.unique first_.toNextEnd
  have len := r.unique h.best.toBestPair g
  have cmp := v.out.unique h.best.toBestPair.flip m.out
  have := (tour_order h.best.toBestPair.flip v m).mp (by omega)
  have cp := (h.flip.ordered_tail m v hi lo (by omega)).flip.back
    (k := y-b) (by have := r.later; omega)
  rw [show y-(y-b) = b by omega,show u-(y-b) = d by omega,
    show y-x'+A.len+1-(y-b) = b-x+A.len+1 by omega] at cp
  have := first_.later
  exact ⟨cp,by rw [show b-(b-x+A.len+1) = x-A.len-1 by omega]; exact h.prior first_.hit (by omega)⟩
lemma BlockRun.miss (p : BlockRun w A C a b i) (q : BlockRun w A C c d j)
    (h : Both w A C R S B M L) (lt : i < j)
    (first_ : Direct w C A c x) (cp : Tail w w b d t) : t < d-x+A.len := by
  obtain ⟨_,y,v,r,eq⟩ := p
  obtain ⟨z,u,m,g,same⟩ := q
  have ex := m.out.toNextEnd.unique first_.toNextEnd
  have len := r.unique h.best.toBestPair g
  have ne : y-a < u-c := by
    apply lt_of_not_ge
    intro ge
    have := (tour_order h.best.toBestPair.flip m v).mpr ge
    omega
  have base := (direct_same h.best.toBestPair r g).2.tail
  rw [show b+(y-b) = y by omega,show d+(y-b) = u by omega] at base
  have := h.flip.sharp v m ne (putTail base cp len le_rfl)
  omega
private def Remnant (w : Line) (A C : Marker) (i z : ℕ) (d : ℤ) : Prop :=
  ∃ a b t u x, BlockRun w A C a b i ∧ BlockRun w A C t u z ∧ Direct w C A a x ∧
    b-x+A.len+1 ≤ d ∧ Tail w w b u d
private def SplitLeft (w : Line) (A C : Marker) (z k : ℕ) (d : ℤ) : Prop :=
  ∃ a b s, BlockRun w A C a b z ∧ Higher w A C k z s ∧ d = b-a-s
lemma SplitLeft.unique (p : SplitLeft w A C z k d) (q : SplitLeft w A C z k e)
    (g : BestPair w A C) : d = e := by
  obtain ⟨_,_,_,u,r,_⟩ := p
  obtain ⟨_,_,_,v,s,_⟩ := q
  have := (u.literal g v).1
  have := r.unique s g
  omega
lemma Remnant.full (p : Remnant w A C i z d) : A.len+1 ≤ d := by
  obtain ⟨_,_,_,_,_,r,_,f,_,_⟩ := p
  have := r.leg f
  omega
lemma Remnant.smaller (p : Remnant w A C i z d) (q : Remnant w A C j z d)
    (h : Both w A C R S B M L) (lt : i < j) (le : j ≤ z) : False := by
  obtain ⟨a,b,c,u,x,l,r,_,_,cp⟩ := p
  obtain ⟨e,f,g,t,y,m,n,o,_,eq⟩ := q
  have := (l.sharp r h (lt.trans_le le) cp).2
  obtain ⟨same,word⟩ := r.literal h.best.toBestPair n
  have base := word.tail
  rw [show c+(u-c) = u by omega,show g+(u-c) = t by omega] at base
  have := l.miss m h lt o ((cp.trans (base.sub (by omega))).trans eq.flip)
  omega
lemma Remnant.unique (p : Remnant w A C i z d) (q : Remnant w A C j z e)
    (h : Both w A C R S B M L) (le : i ≤ z) (hi : j ≤ z)
    (a : SplitLeft w A C z k d) (b : SplitLeft w A C z k e) : i = j := by
  have eq := a.unique b h.best.toBestPair
  subst e
  rcases lt_trichotomy i j with lt|same|gt
  · exact (p.smaller q h lt hi).elim
  · exact same
  exact (q.smaller p h gt le).elim
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating F3Trace
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x f y p d s t u : ℤ}
  {i j k l z : ℕ} {xs : List ℕ}
lemma LeastAfter.late_turn (p0 : LeastAfter w A C (Past w C A (j::i::xs)) k)
    (h : Both w A C R S B M L) (best : Preferred w A C (cap w A R) z)
    (ne : k ≠ z) (short : ShortOnly (j::i::xs)) :
    ∃ a b x f y d p s u, Turn w A C L B xs i j k a b x f y d p s u ∧
      L + 4*B < a+s-3*p := by
  obtain ⟨a,b,x,f,y,d,p,s,⟨u,⟨t,earlier,r⟩,q⟩,_,pay,late,lab,miss⟩ :=
    p0.depart h best ne (L+4*B)
  have start : L < a+s-3*p := by omega
  have eq := pay.local_pair h start r q earlier miss short
  subst t
  exact ⟨a,b,x,f,y,d,p,s,u,⟨pay,start,r,q,earlier,lab⟩,by omega⟩
lemma Turn.split (v : Turn w A C L B xs i j k a b x f y d p s u)
    (g : EndPair w A C) : SplitLeft w A C i k (u-(a-p)-s) :=
  ⟨_,_,_,v.first,v.departure g,rfl⟩
lemma Turn.fragment (v : Turn w A C L B (j::i::j::l::xs) i j k a b x f y d p s u)
    (h : Both w A C R S B M L) (mid : 2 ≤ j) (le : l ≤ i)
    (late : L + 4*B < a+s-3*p) : Remnant w A C l i (u-(a-p)-s) := by
  obtain ⟨o,⟨e,_,old⟩,last0⟩ := v.source h mid
  obtain ⟨prior,last1⟩ := v.twice h mid
  obtain ⟨t,r⟩ := old.left
  have := v.pay.raw.inside
  have := last0.span h.flip
  have := old.span h
  have := h.actual.bp
  obtain ⟨cp,low⟩ := old.longtail prior h (by omega) (by omega) le r
  obtain ⟨same,word⟩ := last0.literal h.best.toBestPair.flip last1
  have tail := word.tail
  rw [show o+(a-2*p-o) = a-2*p by omega,
    show u-p+(a-2*p-o) = a-p by omega] at tail
  have := old.leg r
  have := h.best.left.pos
  have hit := (cp.letter (by omega) le_rfl).symm.trans low
  have bound := (v.restored h).le (putTail tail cp same le_rfl)
    (by rw [show a-p-(a-2*p-o+(o-t+A.len+1)) = u-p-(o-t+A.len+1) by omega]; exact hit)
  refine ⟨_,_,_,_,_,old,prior,r,by omega,?_⟩
  have := last0.lt
  have back := (v.restored h).copy.back (k := a-2*p-o) (by omega)
  rwa [show a-2*p-(a-2*p-o) = o by omega,show a-p-(a-2*p-o) = u-p by omega,
    show p-s-(a-2*p-o) = u-(a-p)-s by omega] at back
lemma disjoint_split (p : SplitLeft w A C i k d) (q : SplitLeft w A C i k t)
    (g : BestPair w A C) (small : d < A.len) (big : A.len+1 ≤ t) : False := by
  have := p.unique q g
  omega
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {x : ℕ → Bool}
  {e : ℕ → ℤ} {B M L N : ℤ} {i j k a b z : ℕ}
lemma predecessor (h : Both w A C R S B M L) (pos : 0 < i) (le : i ≤ cap w A R) :
    ∃ j, Twins w C A j i := by
  obtain ⟨n,fixed⟩ := stable_choices (fun j => Past2 w C A j i) (cap w C S)
  obtain ⟨e,r,_⟩ := initial_stream h
  obtain ⟨t,u,lo,p⟩ := run_exists h pos le (max n (e 0+1))
  obtain ⟨x,s⟩ := p.left
  obtain ⟨j,y,_,_,_,q⟩ := r.locate s.toChange.toUntilEnd (N := 0) (by omega)
  have v : BlockRun w C A (e j) t (Alternating.tally w C (e j) x) :=
    ⟨y,x,q,s,rfl⟩
  have := p.lt
  exact ⟨_,twins_of_freq h.flip (fixed _ (v.bound h.flip) u (by omega)
    ⟨t,⟨e j,trivial,v⟩,p⟩)⟩
lemma follows (h : Both w A C R S B M L) (best : Preferred w C A (cap w C S) z)
    (big : 2 ≤ i) (le : i ≤ cap w A R) : Twins w A C i z := by
  obtain ⟨j,q⟩ := predecessor h (by omega : 0 < i) le
  exact (q.extend h.flip best big).last
lemma follows_two (h : Both w A C R S B M L) (best : Preferred w C A (cap w C S) z)
    (two : cap w C S = 2) (pos : 0 < i) (le : i ≤ cap w A R)
    (high : 2 ≤ z) : Twins w A C i z := by
  obtain ⟨j,q⟩ := predecessor h pos le
  obtain ⟨k,r⟩ := continue_run h.flip (P := More w C A Anywhere j) (j := i) q.frequent
  have eq : k = z := by
    rcases LeastAfter.pair (i := j) (j := i) r h.flip best with same|gt
    · exact same
    have := r.often.sizes h.flip
    have := q.sizes h.flip
    have := best.le
    omega
  subst k
  exact (three_of_can h.flip r.often).last
lemma inverse_crown (h : Layout w A C R S B M L e x) :
    OftenBits x (inv (crown (cap w C S))) (cap w C S) := by
  intro n
  obtain ⟨k,lo,s⟩ := h.reverse.maximum n
  refine ⟨k,lo,?_⟩
  intro j le
  have f := congrArg Bool.not (s _ le)
  simpa [inv] using f
lemma meet_top (h : Layout w A C R S B M L e x)
    (p : MatchBits x (a+1) (crown (cap w A R)) (cap w A R))
    (q : MatchBits (inv x) (b+1) (crown (cap w C S)) (cap w C S))
    (lo : a ≤ b) (hi : b+1 ≤ a+1+cap w A R) : b = a+cap w A R := by
  have zero := h.cap_two
  have bit := inv_false.mp (q.head (k := b+1) le_rfl (by omega))
  by_contra ne
  rw [p.head (by omega) (by omega)] at bit
  contradiction
lemma inv_rigid (h : Rigid x k) : Rigid (inv x) k := by
  have eq (a b : ℕ) (e : inv x a = inv x b) : x a = x b := by
    simpa [inv] using congrArg Bool.not e
  exact ⟨fun e => h.mixed (eq _ _ e),
    fun i l cp => h.border i l (fun j r => eq _ _ (cp j r)),
    fun i l a cp => h.square i l a (fun j r => eq _ _ (cp j r))⟩

theorem adjacent (h : Both w A C R S B M L) :
    Twins w A C (cap w A R) (cap w C S) ∨ Twins w C A (cap w C S) (cap w A R) := by
  obtain ⟨e,x,s⟩ := layout h
  by_contra! bad
  obtain ⟨n,none⟩ := not_forall.mp bad.1
  obtain ⟨m,none'⟩ := not_forall.mp bad.2
  obtain ⟨z,late⟩ := s.beyond (max n m)
  have ha := h.flip.cap_two
  have hc := h.cap_two
  obtain ⟨a,b,la,lb,p,q,ab,ba⟩ := s.meet h.best h.actual s.maximum (inverse_crown s)
    (crown_rigid (by omega)) (inv_rigid (crown_rigid (by omega))) (z+1)
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have r : MatchBits (inv x) (b+1) (crown (cap w C S)) (cap w C S) := by
        intro j le
        simpa [inv] using congrArg Bool.not (q j le)
      have pc := s.read (s.full p)
      have rc := s.reverse.read (s.reverse.full r)
      rcases le_total a b with le|le
      · have eq := meet_top s p r le ba
        subst b
        exact none ⟨_,_,_,(le_max_left _ _).trans (late.trans
          (s.strict.monotone (show z ≤ a by omega))),pc,rc⟩
      have eq := meet_top s.reverse r (by rw [inv_inv]; exact p) le ab
      subst a
      exact none' ⟨_,_,_,(le_max_right _ _).trans (late.trans
        (s.strict.monotone (show z ≤ b by omega))),rc,pc⟩
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L N a b c d t : ℤ}
  {i j k z v m : ℕ}
private def Single (w : Line) (A C : Marker) (t : ℤ) : Prop :=
  (∃ u, BlockRun w A C t u 1) ∨ (∃ u, BlockRun w C A t u 1)
private def Down (w : Line) (A C : Marker) (N : ℤ) : Prop :=
  ∃ a b c d i j, N ≤ a ∧ 2 ≤ i ∧ 2 ≤ j ∧
    BlockRun w A C a b i ∧ BlockRun w C A b c j ∧ BlockRun w A C c d 1
private def Landing (w : Line) (A C : Marker) (m : ℕ) : Prop :=
  ∃ j, 2 ≤ j ∧ Three w A C m j 1
lemma next_single (h : Both w A C R S B M L) (p : BlockRun w C A b c j)
    (q : BlockRun w A C c d k) (extra : 2 ≤ k) (s : Single w A C t)
    (lo : c ≤ t) : d ≤ t := by
  by_contra! early
  rcases s with ⟨u,r⟩|⟨u,r⟩
  · rcases lo.eq_or_lt with eq|lt
    · subst t
      have := (q.unique r).2
      omega
    have hit := r.begins
    obtain ⟨x,y,v,f,_⟩ := q
    have := (v.step h.best.toEndPair.flip).first _ lt hit
    have := f.later
    omega
  obtain ⟨_,v⟩ := r.left
  have := p.before_next q h.best.toEndPair.flip v early
  have := p.lt
  omega
lemma reach (h : Both w A C R S B M L) (p : BlockRun w A C a b i)
    (q : BlockRun w C A b c j) (large : 2 ≤ i) (big : 2 ≤ j)
    (late : L ≤ a) (start : N ≤ a) (s : Single w A C t)
    (lo : c ≤ t) (n : ℕ) (size : t-c < (n:ℤ)) :
    Down w A C N ∨ Down w C A N := by
  induction n generalizing A C R S a b c i j with
  | zero => omega
  | succ n ih =>
    have := p.lt
    have := q.lt
    obtain ⟨d,k,r⟩ := q.next h.flip (by omega)
    have := r.pos
    by_cases one : k = 1
    · subst k
      exact Or.inl ⟨a,b,c,d,i,j,start,large,big,p,q,r⟩
    have small := next_single h q r (by omega) s lo
    have := r.lt
    exact (ih h.flip q r big (by omega) (by omega) (by omega) (Or.symm s)
      small (by omega)).symm
lemma down_late (h : Both w A C R S B M L) (p : Twins w A C i j)
    (large : 2 ≤ i) (big : 2 ≤ j) (N : ℤ) : Down w A C N ∨ Down w C A N := by
  obtain ⟨a,b,c,l,u,v⟩ := p (max L N)
  obtain ⟨t,x,lo,r⟩ := run_exists h (i := 1) (by omega) (by have := h.flip.cap_two; omega) c
  exact reach h u v large big (by omega) (by omega) (Or.inl ⟨x,r⟩) lo
    ((t-c).toNat+1) (by omega)
lemma down_antitone (p : Down w A C a) (l : b ≤ a) : Down w A C b := by
  obtain ⟨x,y,u,v,k,r,e,f⟩ := p
  exact ⟨x,y,u,v,k,r,l.trans e,f⟩
lemma landing_of_down (h : Both w A C R S B M L) (p : ∀ N, Down w A C N) :
    Landing w A C (cap w A R) := by
  let P (i j : ℕ) (a : ℤ) := ∃ b c d, 2 ≤ i ∧ 2 ≤ j ∧
    BlockRun w A C a b i ∧ BlockRun w C A b c j ∧ BlockRun w A C c d 1
  obtain ⟨N,warm⟩ := stable_choices (fun i a => ∃ j, P i j a) (cap w A R)
  obtain ⟨a,b,c,d,i,j,l,r,s,x,y,z⟩ := p N
  have many := warm i (x.bound h) a l ⟨j,b,c,d,r,s,x,y,z⟩
  obtain ⟨n,steady⟩ := stable_choices (P i) (cap w C S)
  obtain ⟨e,f,k,u,v,t,_,mid,p',q,r'⟩ := many n
  have live := steady k (q.bound h.flip) e f ⟨u,v,t,r,mid,p',q,r'⟩
  have triple : Three w A C i k 1 := by
    intro K
    obtain ⟨a',late,b',c',d',_,_,first_,second,third⟩ := live K
    exact ⟨a',b',c',d',late,first_,second,third⟩
  exact ⟨k,mid,triple.promote h (by omega) mid⟩

theorem landing (h : Both w A C R S B M L) :
    Landing w A C (cap w A R) ∨ Landing w C A (cap w C S) := by
  have both (N : ℤ) : Down w A C N ∨ Down w C A N := by
    rcases adjacent h with p|p
    · exact down_late h p h.flip.cap_two h.cap_two N
    exact (down_late h.flip p h.cap_two h.flip.cap_two N).symm
  by_cases first_ : ∀ N, Down w A C N
  · exact Or.inl (landing_of_down h first_)
  obtain ⟨n,none⟩ := not_forall.mp first_
  apply Or.inr
  apply landing_of_down h.flip
  intro N
  rcases both (max n N) with l|r
  · exact (none (down_antitone l (by omega))).elim
  exact down_antitone r (by omega)

theorem Landing.extreme (p : Landing w A C (cap w A R))
    (h : Both w A C R S B M L) (best : Preferred w A C (cap w A R) z) :
    z = 1 ∨ z = cap w A R := by
  obtain ⟨j,big,v⟩ := p
  rcases best.le.eq_or_lt with eq|lt
  · exact Or.inr eq
  have q := v.first.extend h best big
  exact Or.inl (q.unique_descent v h lt big (by have := h.flip.cap_two; omega) big).2

theorem no_both_interior (h : Both w A C R S B M L)
    (p : Preferred w A C (cap w A R) z) (q : Preferred w C A (cap w C S) v)
    (zp : 2 ≤ z) (zl : z < cap w A R) (vp : 2 ≤ v) (vl : v < cap w C S) : False := by
  rcases landing h with a|b
  · have := a.extreme h p
    omega
  have := b.extreme h.flip q
  omega
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {i j k l z v : ℕ}

private structure Peel (w : Line) (A C : Marker) (i v z k : ℕ) : Prop where
  different : k ≠ z
  seen : SeenRuns w A C [k,v,z,v,z,v,i]
  fragment : ∃ d, SplitLeft w A C z k d ∧ Remnant w A C i z d
lemma Peel.injective (p : Peel w A C i v z k) (q : Peel w A C j v z k)
    (h : Both w A C R S B M L) (le : i ≤ z) (hi : j ≤ z) : i = j := by
  obtain ⟨_,u,r⟩ := p.fragment
  obtain ⟨_,s,t⟩ := q.fragment
  exact r.unique t h le hi u s
lemma Peel.full (p : Peel w A C i v z k) :
    ∃ d, SplitLeft w A C z k d ∧ A.len+1 ≤ d := by
  obtain ⟨_,u,r⟩ := p.fragment
  exact ⟨_,u,r.full⟩

theorem Twins.above (p : Twins w A C i v) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (other : Preferred w C A (cap w C S) v)
    (big : 2 ≤ z) (mid : 2 ≤ v) (lt : z < i) :
    ∃ k d, SeenRuns w C A [k,z,v,z,v,i] ∧ k ≠ v ∧ v ≤ k+1 ∧
      SplitLeft w C A v k d ∧ d < C.len := by
  have five := p.first_five h best other mid lt.ne'
  obtain ⟨k,q⟩ := five.choose h.flip
  have ne : k ≠ v := by
    rintro rfl
    exact q.seen.six h lt.le
  obtain ⟨_,_,_,_,_,_,_,_,_,turn⟩ := q.turn h.flip other ne (short_five lt.ne')
  obtain ⟨lag,bound⟩ := turn.different h.flip big lt.ne'
  exact ⟨k,_,q.seen,ne,bound,turn.split h.best.toEndPair.flip,by omega⟩
lemma Twins.sixth (p : Twins w A C i v) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (other : Preferred w C A (cap w C S) v)
    (big : 2 ≤ z) (mid : 2 ≤ v) (top : v = cap w C S) (lt : i < z) :
    SeenRuns w C A [v,z,v,z,v,i] := by
  have five := p.first_five h best other mid lt.ne
  obtain ⟨k,q⟩ := five.choose h.flip
  by_cases ne : k = v
  · subst k
    exact q.seen
  obtain ⟨_,_,_,_,_,_,_,_,_,turn⟩ := q.turn h.flip other ne (short_five lt.ne)
  have := (turn.shorter h.flip big lt).2
  have := q.seen.head h.flip
  omega

theorem Twins.below (p : Twins w A C i v) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (other : Preferred w C A (cap w C S) v)
    (big : 2 ≤ z) (mid : 2 ≤ v) (top : v = cap w C S) (lt : i < z) :
    ∃ k, Peel w A C i v z k := by
  have six := p.sixth h best other big mid top lt
  obtain ⟨k,q⟩ := six.choose h
  have ne : k ≠ z := by
    rintro rfl
    exact q.seen.six h.flip le_rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,turn,late⟩ := q.late_turn h best ne (short_six lt.ne v)
  exact ⟨k,ne,q.seen,_,turn.split h.best.toEndPair,turn.fragment h mid lt.le late⟩
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {i j k l : ℕ}
private abbrev TopChoice (w : Line) (A C : Marker) (R : Row) :=
  Preferred w A C (cap w A R) (cap w A R)
lemma Peel.descent (p : Peel w A C i (cap w C S) (cap w A R) k)
    (h : Both w A C R S B M L) :
    Three w A C (cap w A R) (cap w C S) k ∧ k < cap w A R := by
  have := p.seen.head h
  have := p.different
  exact ⟨p.seen.triple h,by omega⟩
lemma Peel.answers (p : Peel w A C i (cap w C S) (cap w A R) k)
    (q : Peel w A C j (cap w C S) (cap w A R) l)
    (h : Both w A C R S B M L) (le : i ≤ cap w A R) (hi : j ≤ cap w A R) : i = j := by
  obtain ⟨x,a⟩ := p.descent h
  obtain ⟨y,b⟩ := q.descent h
  have := (x.unique_descent y h a h.cap_two b h.cap_two).2
  subst l
  exact p.injective q h le hi
section
variable (h : Both w A C R S B M L)
    (p : TopChoice w A C R) (q : TopChoice w C A S)
include h p q
lemma top_answer (r : Twins w A C i (cap w C S)) (lt : i < cap w A R) :
    ∃ k, Peel w A C i (cap w C S) (cap w A R) k :=
  r.below h p q h.flip.cap_two h.cap_two rfl lt
lemma cap_two_of_one (r : Twins w A C 1 (cap w C S)) : cap w A R = 2 := by
  have := h.flip.cap_two
  by_contra ne
  obtain ⟨_,a⟩ := top_answer h p q r (by omega)
  obtain ⟨_,b⟩ := top_answer h p q (follows h q (i := 2) le_rfl (by omega)) (by omega)
  have := a.answers b h (by omega) (by omega)
  omega
lemma cap_two_of_landing (a : Landing w A C (cap w A R)) : cap w A R = 2 := by
  have := h.flip.cap_two
  by_contra ne
  obtain ⟨_,big,r⟩ := a
  obtain ⟨k,b⟩ := top_answer h p q (follows h q (i := 2) le_rfl (by omega)) (by omega)
  obtain ⟨s,lt⟩ := b.descent h
  have eq := (s.unique_descent r h lt h.cap_two (by omega) big).2
  subst k
  exact ne (cap_two_of_one h p q (s.last.extend_top h.flip q).last)

theorem both_caps : cap w A R = 2 ∧ cap w C S = 2 := by
  have := h.flip.cap_two
  have := h.cap_two
  rcases landing h with a|b
  · have eq := cap_two_of_landing h p q a
    exact ⟨eq,cap_two_of_one h.flip q p
      (follows_two h.flip p eq (by omega) (by omega) h.flip.cap_two)⟩
  have eq := cap_two_of_landing h.flip q p b
  exact ⟨cap_two_of_one h p q (follows_two h q eq (by omega) (by omega) h.cap_two),eq⟩

theorem singleton_split :
    cap w A R = 2 ∧ ∃ d, SplitLeft w A C 2 1 d ∧ A.len+1 ≤ d := by
  obtain ⟨left,right⟩ := both_caps h p q
  have twin : Twins w A C 1 (cap w C S) :=
    follows_two h q right (by omega) (by omega) h.cap_two
  obtain ⟨k,s⟩ := top_answer h p q twin (by omega)
  have := s.different
  have := s.seen.head h
  have eq : k = 1 := by omega
  subst k
  have r := s.full
  rw [left] at r
  exact ⟨left,r⟩
end
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating F3Trace
namespace Projection

private structure Wire (w : Line) (A C : Marker) (R : Row) (s d : ℤ) : Prop where
  two : cap w A R = 2
  level : Higher w A C 1 2 s
  room : A.len+1 ≤ d
  fixed : ∀ {a b}, BlockRun w A C a b 2 → d = b-a-s
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x f y p s d t u : ℤ}
  {i : ℕ}
lemma wire (h : Both w A C R S B M L) (l : TopChoice w A C R) (r : TopChoice w C A S) :
    ∃ s d, Wire w A C R s d := by
  obtain ⟨two,d,⟨a,b,s,z,price,eq⟩,full⟩ := singleton_split h l r
  refine ⟨s,d,two,price,full,?_⟩
  intro c e g
  have := (z.literal h.best.toBestPair g).1
  omega
namespace Wire
variable (v : Wire w A C R s d)
include v
lemma compare (g : BestPair w A C) (single_ : BlockRun w A C a b 1)
    (double_ : BlockRun w A C t u 2) :
    0 ≤ s ∧ Block w w a t s ∧ w (t+s) = 2 := by
  obtain ⟨_,_,h,_,one⟩ := single_
  obtain ⟨_,_,q,_,two⟩ := double_
  have f := v.level.at_tours g h q one two
  exact ⟨f.nn,f.common,f.low⟩
lemma common (g : BestPair w A C) (one : BlockRun w A C a b 1)
    (other : BlockRun w A C t u 1) :
    ∃ k, 0 < k ∧ w (a+s-k) = 2 ∧ Tail w w (a+s) (t+s) k := by
  obtain ⟨x,f,p,_,lo⟩ := one
  obtain ⟨_,_,q,_,hi⟩ := other
  obtain ⟨_,_,_,_,_,_,_,r,_,eq,_⟩ := v.level
  have fork := v.level.at_tours g p r lo eq
  have := fork_after_switch g p r fork
  have := fork.bound
  have := p.out.later
  have same := (same_tour g p q (lo.trans hi.symm)).2
  refine ⟨a+s-x+1,by omega,?_,((same.sub (show s ≤ f-a by omega)).tail.sub (by omega))⟩
  rw [show a+s-(a+s-x+1) = x-1 by omega]
  exact p.out.hit.low g.left
lemma identify (h : Both w A C R S B M L)
    (q : RunPay w A C a b x f y s p t B) (one : Alternating.tally w A a b = 1) :
    t = s ∧ Alternating.tally w A (a-p) f = 2 := by
  have high := q.higher
  rw [one] at high
  have := high.ne h.best.toBestPair
  have := tour_pos q.prior
  have bound := h.flip.upper q.prior.back
  rw [← tour_tally q.prior] at bound
  have := v.two
  have eq : Alternating.tally w A (a-p) f = 2 := by omega
  rw [eq] at high
  exact ⟨high.unique v.level h.best.toBestPair,eq⟩
end Wire
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
private def runCode (x : ℕ → Bool) (y : ℕ → ℕ) (i : ℕ) : Bool × Bool :=
  (x i,decide (y i = 1))
private def due (e : ℕ → ℤ) (x : ℕ → Bool) (s : Bool → ℤ) (i : ℕ) := e i+s (x i)
private def oldCut (e : ℕ → ℤ) (x : ℕ → Bool) (d : Bool → ℤ) (i : ℕ) := e (i+1)-d (x i)

private structure Signed (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (x : ℕ → Bool) (y : ℕ → ℕ) (s d : Bool → ℤ) : Prop
    extends Both w A C R S B M L, RunLine w A C L e x y where
  fees : ∀ b, Wire w (tag A C b) (tag C A b) (side R S b) (s b) (d b)
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {i j : ℕ}
  {e : ℕ → ℤ} {x : ℕ → Bool} {y : ℕ → ℕ} {s d : Bool → ℤ}
lemma signed_line (h : Both w A C R S B M L) (p : TopChoice w A C R) (q : TopChoice w C A S) :
    ∃ e x y s d, Signed w A C R S B M L e x y s d := by
  obtain ⟨e,x,y,r⟩ := run_line h
  obtain ⟨a,b,l⟩ := wire h p q
  obtain ⟨c,f,t⟩ := wire h.flip q p
  refine ⟨e,x,y,side a c,side b f,h,r,?_⟩
  intro v
  cases v
  · exact l
  exact t
namespace Signed
variable (h : Signed w A C R S B M L e x y s d)
include h
lemma number (i : ℕ) : y i = 1 ∨ y i = 2 := by
  have := (h.step i).pos
  have := (h.step i).bound (on_side h.toBoth (x i))
  have := (h.fees (x i)).two
  omega
lemma start_low (i : ℕ) : w (e i-1) = 2 :=
  (h.step i).begins.low (on_side h.toBoth (x i)).best.right
lemma spells : Spells w e (runCode x y) := by
  intro a b eq
  have label : x a = x b := congrArg Prod.fst eq
  have bit : decide (y a = 1) = decide (y b = 1) := congrArg Prod.snd eq
  have same : y a = y b := by
    rcases h.number a with l|l <;> rcases h.number b with r|r <;> simp [l,r] at bit ⊢
  have left := h.step a
  rw [same,label] at left
  exact left.literal (on_side h.toBoth (x b)).best.toBestPair (h.step b)
lemma from_one (label : x i = x j) (one : y i = 1) (two : y j = 2) :
    Lower w e (due e x s) i j := by
  have l := h.step i
  have r := h.step j
  rw [one] at l
  rw [two,← label] at r
  obtain ⟨nn,cp,low⟩ := (h.fees _).compare (on_side h.toBoth (x i)).best.toBestPair l r
  have eq : due e x s i-e i = s (x i) := by unfold due; omega
  exact ⟨by omega,by rwa [eq],by rwa [eq]⟩
lemma differs (ip : 0 < i) (jp : 0 < j) (prev : runCode x y (i-1) = runCode x y (j-1))
    (ne : runCode x y i ≠ runCode x y j) :
    (y i = 1 ∧ Lower w e (due e x s) i j) ∨ (y j = 1 ∧ Lower w e (due e x s) j i) := by
  have bits : x (i-1) = x (j-1) := congrArg Prod.fst prev
  have label : x i = x j := by
    have a := h.next (i-1)
    have b := h.next (j-1)
    rw [Nat.sub_add_cancel ip,bits] at a
    rw [Nat.sub_add_cancel jp] at b
    exact a.trans b.symm
  have count : y i ≠ y j := by
    intro eq
    apply ne
    unfold runCode
    rw [label,eq]
  rcases h.number i with l|l
  · exact Or.inl ⟨l,h.from_one label l (by have := h.number j; omega)⟩
  have r : y j = 1 := by have := h.number j; omega
  exact Or.inr ⟨r,h.from_one label.symm r l⟩
lemma common (a : y i = 1) (b : y j = 1) (label : x i = x j) :
    due e x s i-e i = due e x s j-e j ∧
    ∃ k, 0 < k ∧ w (due e x s i-k) = 2 ∧ Tail w w (due e x s i) (due e x s j) k := by
  have l := h.step i
  have r := h.step j
  rw [a] at l
  rw [b,← label] at r
  unfold due
  rw [← label]
  exact ⟨by omega,(h.fees _).common (on_side h.toBoth (x i)).best.toBestPair l r⟩
end Signed
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating F3Trace
namespace Projection

private structure Origin (w : Line) (A C : Marker) (B L a s d t : ℤ) : Prop where
  earlier : t < a
  edge : ∃ u, Direct w A C t u
  marked : ∀ {c i}, L ≤ c → BlockRun w A C c t i → i = 1 ∧ c-C.len < t-d
  exit : ∃ p, ExitAt w (a+s) p ∧ 2*B ≤ a+s-3*p ∧ a+s-3*p = t-d
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x f y p s d t u N : ℤ}
  {i : ℕ}
namespace Wire
lemma copy_edge (h : Both w A C R S B M L)
    (q : RunPay w A C a b x f y s p s B)
    (late : L < a+s-3*p) (last : Direct w A C u f) (room : A.len+1 ≤ u-(a-p)-s) :
    Direct w A C (u-2*p) (f-2*p) := by
  have := q.raw.before
  have := q.raw.fork.nn
  have := h.best.left.pos
  have := last.later
  have pat := q.raw.endpoint.least.1.2
  have l := pat.tail (i := f-2*p) (h := f-u+A.len) (by omega) (by omega)
  have r := pat.tail (i := f-p) (h := f-u+A.len) (by omega) (by omega)
  rw [show f-2*p+p = f-p by omega] at l
  rw [sub_add_cancel] at r
  have cp := (l.trans r).flip
  have move := (Edge.of_change last.toChange).copy h.best.toEndPair cp
    (by change f-(f-u+A.len) ≤ u-A.len; omega) le_rfl
  rw [show f-2*p-(f-u) = u-2*p by omega,show f-2*p-(f-f) = f-2*p by omega] at move
  exact move.direct h.ready (by omega)
variable (v : Wire w A C R s d)
include v
lemma origin (h : Both w A C R S B M L) (q : RunPay w A C a b x f y s p s B)
    (late : L < a+s-3*p) (last : Direct w A C u f)
    (two : Alternating.tally w A (a-p) f = 2) : Origin w A C B L a s d (u-2*p) := by
  have r : BlockRun w A C (a-p) u 2 := ⟨_,_,q.prior,last,two⟩
  have := h.actual.bp
  have := h.base
  have := q.raw.inside
  have := q.raw.fork.nn
  have := q.raw.before
  have := last.later
  have eq := v.fixed r
  have := v.room
  have := h.best.left.pos
  refine ⟨by omega,⟨_,copy_edge h q late last (by omega)⟩,?_,
    p,q.raw.endpoint,by omega,by omega⟩
  intro c i lc old
  have restore : Restored w (u-2*p) u d := by
    have raw := q.raw.endpoint.least.1
    have low := q.raw.fork.low
    rw [show d = u-2*p-(a+s-3*p) by omega]
    exact restoreBefore (t := a+s-3*p) h.actual (by omega)
      (p := p) (by rwa [sub_add_cancel])
      (by rwa [show a+s-3*p+2*p = a-p+s by omega])
      (by omega) (by omega) (Or.inr (by omega))
  have one : i = 1 := by
    have := old.pos
    by_contra ne
    obtain ⟨cp,lo⟩ := r.longtail old h (by omega) lc (by omega) q.prior.out
    have := restore.le cp.flip lo
    have := q.now.out.unique h.best.toBestPair.flip q.prior.out
    have := fork_after_switch h.best.toBestPair q.now q.prior q.raw.fork
    omega
  have := (old.sharp r h (by omega) restore.copy).1
  exact ⟨one,by omega⟩

theorem supply (h : Both w A C R S B M L) (N : ℤ) :
    ∃ T, ∀ {a u}, T ≤ a → BlockRun w A C a u 1 →
      ∃ t, N < t-d ∧ Origin w A C B L a s d t := by
  obtain ⟨T,give⟩ := run_pay h N
  refine ⟨T,?_⟩
  rintro a u late ⟨x,b,r,_,one⟩
  obtain ⟨f,y,p,j,q,hi⟩ := give late r one (by decide) v.two.ge v.level
  obtain ⟨same,two⟩ := v.identify h q one
  subst j
  have := q.raw.inside
  have := q.raw.fork.nn
  have := q.raw.copied.later
  obtain ⟨z,_,last⟩ := q.prior.endLeg h.ready.flip (by omega)
  have eq := v.fixed (a := a-p) (b := z) ⟨_,_,q.prior,last,two⟩
  exact ⟨_,by omega,v.origin h q (by omega) last two⟩
end Wire
end Projection
end F1Rows
end

section
namespace F1Rows
open F1.EventWidth
variable {α β : Type} {w : Line} {e t src : ℕ → ℤ} {x : ℕ → α}
  {pay : ℕ → Prop} {kind : ℕ → β} {B M : ℤ} {n : ℕ}
lemma Spells.no_cube (h : Spells w e x) (act : Actual w B M)
    (step : StrictMono e) (start : B ≤ e 0)
    (low : ∀ i, w (e i-1) = 2) (N : ℕ) : NoCube x N := by
  intro a _ p pos same
  have span (r : ℕ) (le : r ≤ 2*p) :
      e (a+r)-e a = e (a+r+p)-e (a+p) ∧
      Tail w w (e (a+r)) (e (a+r+p)) (e (a+r)-e a) := by
    have old : PastEq x (a+r) (a+r+p) r := by
      intro i hi
      rw [show a+r-(i+1) = a+(r-(i+1)) by omega,
        show a+r+p-(i+1) = a+(r-(i+1))+p by omega]
      exact same _ (by omega)
    have pair := h.past (by omega) (by omega) old
    rwa [show a+r-r = a by omega,show a+r+p-r = a+p by omega] at pair
  obtain ⟨both,cp⟩ := span (2*p) le_rfl
  have one := (span p (by omega)).1
  rw [show a+p+p = a+2*p by omega] at one
  have := step (show a < a+p by omega)
  have := step.monotone (Nat.zero_le a)
  have := act.bp
  have cube : CuAt w (e (a+2*p+p)-1) (e (a+p)-e a) := by
    refine ⟨by omega,?_⟩
    intro j l r
    by_cases first_ : j = e a-1
    · rw [first_,show e a-1+(e (a+p)-e a) = e (a+p)-1 by omega,low,low]
    have eq := cp (j-e (a+2*p)) (by omega) (by omega)
    rwa [show e (a+2*p)+(j-e (a+2*p)) = j by omega,
      show e (a+2*p+p)+(j-e (a+2*p)) = j+(e (a+p)-e a) by omega] at eq
  have := act.force _ _ (by omega) (by omega) cube
  have := low (a+2*p+p)
  omega

private structure Ledger (w : Line) (e t src : ℕ → ℤ) (x : ℕ → α) (kind : ℕ → β)
    (pay : ℕ → Prop) (B : ℤ) (n : ℕ) : Prop where
  step : StrictMono e
  start : B ≤ e 0
  spell : Spells w e x
  low : ∀ i, w (e i-1) = 2
  issue : ∀ a ≥ n, pay a → ∃ i, kind a = kind i ∧ Receipt w e t src pay B a i
  differs : ∀ a b, n < a → n < b → x (a-1) = x (b-1) → x a ≠ x b →
    (pay a ∧ Lower w e t a b) ∨ (pay b ∧ Lower w e t b a)
  same : ∀ a b, n ≤ a → n ≤ b → pay a → pay b → kind a = kind b →
    t a-e a = t b-e b ∧ ∃ d, 0 < d ∧ w (t a-d) = 2 ∧ Tail w w (t a) (t b) d

theorem Ledger.impossible [Fintype α] (h : Ledger w e t src x kind pay B n)
    (v : Actual w B M) : False := by
  classical
  have one (a : ℕ) (lower : n ≤ a) (hit : pay a) :
      ∃ i, kind a = kind i ∧ Receipt w e t src pay B a i := by
    exact h.issue _ lower hit
  choose! f bill using one
  apply F1.EventWidth.paid (f := f) (h.spell.no_cube v h.step h.start h.low n) pay
  · intro a ha pa
    have u := (bill a ha pa).2
    exact ⟨u.prior,u.occupied⟩
  · intro a ha b hb pa pb eq
    obtain ⟨left,u⟩ := bill a ha pa
    obtain ⟨right,z⟩ := bill b hb pb
    rw [eq] at left u
    obtain ⟨len,d,lo,low,same⟩ := h.same a b ha hb pa pb (left.trans right.symm)
    obtain ⟨p,r,late,start⟩ := u.exit
    obtain ⟨q,g,_,other⟩ := z.exit
    have := r.same_tail g v late (start.trans other.symm) lo low same
    exact h.step.injective (by omega)
  intro d
  refine ⟨d+1,?_⟩
  intro a b ha hb sa sb past
  by_contra ne
  have prev : x (a-1) = x (b-1) := past 0 (by omega)
  rcases h.differs a b (by omega) (by omega) prev ne with ⟨pa,l⟩|⟨pb,l⟩
  · exact (bill a (by omega) pa).2.conflict v h.step h.start h.spell past
      (by omega) (by omega) (sa pa) l
  exact (bill b (by omega) pb).2.conflict v h.step h.start h.spell past.symm
    (by omega) (by omega) (sb pb) l
end F1Rows
end

namespace Alternating
open F1Rows F3Trace CurlingWords
private def RunAt (w : Line) (A C : Marker) (e : ℕ → ℤ) (i n : ℕ) : Prop :=
  ∃ c, LiveSpan w A C (e i) c ∧ depth w A (e i) c = n+1
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d : ℤ}
  {e : ℕ → ℤ} {i j k n m t : ℕ}
lemma RunAt.unique (x : RunAt w A C e i n) (y : RunAt w A C e i m) : n = m := by
  obtain ⟨c,u,h⟩ := x
  obtain ⟨d,v,k⟩ := y
  have eq := u.1.toNextEnd.unique v.1.toNextEnd
  subst d
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma run (i : ℕ) : ∃ n, RunAt w A C e i n := by
  obtain ⟨c,q⟩ := h.best.oftenC.next (e i)
  have u : LiveSpan w A C (e i) c :=
    h.ready.ac ((h.late i).trans q.later.le) ⟨q,(h.step i).start⟩
  have := depth_pos u
  exact ⟨depth w A (e i) c - 1,c,u,by omega⟩
lemma run_bound (p : RunAt w A C e i n) : n < cap w A R := by
  obtain ⟨_,u,dep⟩ := p
  have := h.toBoth.flip.upper u
  omega
lemma run_zero : RunAt w A C e i 0 ↔ 0 < counts w C e i := by
  constructor
  · rintro ⟨c,u,eq⟩
    by_contra! bad
    obtain ⟨d,s⟩ := h.zero (i := i) (by omega)
    have : d = c := s.span.1.toNextEnd.unique u.1.toNextEnd
    subst d
    have := depth_pos s.piece
    have := depth_step s
    omega
  intro positive
  obtain ⟨c,v⟩ := h.positive positive
  exact ⟨c,v.out.span,depth_one v.out h.best.toEndPair.flip⟩
lemma run_step : RunAt w A C e i (n+1) ↔
    counts w C e i = 0 ∧ RunAt w A C e (i+1) n := by
  constructor
  · intro p
    have z : counts w C e i = 0 := by
      by_contra! bad
      have := p.unique (h.run_zero.mpr (by omega))
      omega
    obtain ⟨c,s⟩ := h.zero z
    obtain ⟨d,u,eq⟩ := p
    have : d = c := u.1.toNextEnd.unique s.span.1.toNextEnd
    subst d
    have := depth_step s
    exact ⟨z,c,s.piece,by omega⟩
  rintro ⟨z,d,u,eq⟩
  obtain ⟨c,s⟩ := h.zero z
  have : d = c := u.1.toNextEnd.unique s.piece.1.toNextEnd
  subst d
  have := depth_step s
  exact ⟨c,s.span,by omega⟩
lemma run_full (allSelf : ∀ j, j < n → counts w C e (i+j) = 0)
    (end_ : RunAt w A C e (i+n) m) : RunAt w A C e i (m+n) := by
  induction n generalizing m with
  | zero => exact end_
  | succ n ih =>
    have v := (h.run_step (i := i+n) (n := m)).mpr ⟨allSelf n (by omega),end_⟩
    rw [show m+(n+1) = m+1+n by omega]
    exact ih (fun j hj => allSelf j (by omega)) v
lemma run_label (x : RunAt w A C e i (n+1)) (y : RunAt w A C e j (n+1)) :
    spanLabel e i = spanLabel e j := by
  obtain ⟨c,s⟩ := h.zero (h.run_step.mp x).1
  obtain ⟨d,v⟩ := h.zero (h.run_step.mp y).1
  obtain ⟨a,p,dp⟩ := x
  obtain ⟨b,q,dq⟩ := y
  have : a = c := p.1.toNextEnd.unique s.span.1.toNextEnd
  subst a
  have : b = d := q.1.toNextEnd.unique v.span.1.toNextEnd
  subst b
  have := depth_step s
  have := depth_step v
  have front := (depth_eq h.best.toBestPair.flip s.span v.span).mp (by omega)
  have back := (depth_eq h.best.toBestPair.flip s.piece v.piece).mp (by omega)
  unfold spanLabel
  omega
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L a b t u : ℤ} {i j k m n z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma run_count (p : BlockRun w C A (e i) t m) : counts w C e i = m := by
  obtain ⟨c,d,v,_,eq⟩ := p
  have stop := (h.step i).toNextEnd.unique (v.step h.best.toEndPair).toNextEnd
  unfold counts
  rwa [stop]
lemma run_span (p : BlockRun w C A (e i) t m) (q : BlockRun w A C t u n) :
    e (i+n) = u ∧ ∀ r, 0 < r → r < n → counts w C e (i+r) = 0 := by
  obtain ⟨a,b,v,first_,_⟩ := p
  obtain ⟨x,y,s,last,len⟩ := q
  have atB := (h.step i).toNextEnd.unique (v.step h.best.toEndPair).toNextEnd
  have eq := first_.toNextEnd.unique s.out.toNextEnd
  subst x
  subst b
  have le := tour_inside s last
  obtain ⟨j,lo,atJ⟩ := h.locateA last.fromA le
  have self (k : ℕ) (lk : i+1 ≤ k) (kj : k < j) : counts w C e k = 0 := by
    by_contra! bad
    obtain ⟨d,r⟩ := h.positive (i := k) (by omega)
    have sub := h.strict.monotone lk
    have high := h.strict kj
    have step := r.out.later
    have before := s.back.1.first _ (by omega) r.out.hit
    have := last.later
    exact r.out.empty u (by omega) (by omega) last.fromA
  have run : RunAt w A C e (i+1) (n-1) := by
    rw [tour_tally s] at len
    exact ⟨y,s.back,by have := depth_pos s.back; omega⟩
  have tail : RunAt w A C e j 0 := by
    unfold RunAt
    rw [atJ]
    exact ⟨y,last.span,depth_one last h.best.toEndPair.flip⟩
  have r := h.run_full (i := i+1) (n := j-(i+1)) (m := 0)
    (fun k lk => self _ (by omega) (by omega))
    (by rwa [show i+1+(j-(i+1)) = j by omega])
  have unique := run.unique r
  have := tour_pos s
  have sj : i+n = j := by omega
  rw [sj]
  exact ⟨atJ,fun r l k => self _ (by omega) (by omega)⟩
lemma read_three (p : Three w C A m n z) (N : ℕ) :
    ∃ i, N ≤ i ∧ counts w C e i = m ∧ counts w C e (i+n) = z ∧
      ∀ r, 0 < r → r < n → counts w C e (i+r) = 0 := by
  obtain ⟨t,u,a,b,lo,v,r,s⟩ := p (e N)
  obtain ⟨i,hi,eq⟩ := h.locateA v.begins lo
  subst t
  obtain ⟨atA,zero⟩ := h.run_span v r
  subst a
  exact ⟨i,hi,h.run_count v,h.run_count s,zero⟩
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
namespace Stream
variable {w : Line} {A C : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L : ℤ} {i j k v : ℕ} (h : Stream w A C R S B M L e)
include h
lemma before_zero (two : cap w A R = 2) (ip : 0 < i)
    (z : counts w C e i = 0) : 0 < counts w C e (i-1) := by
  by_contra! bad
  obtain ⟨n,r⟩ := h.run (i+1)
  have cur := h.run_step.mpr ⟨z,r⟩
  have prev : RunAt w A C e (i-1) (n+1+1) :=
    h.run_step.mpr ⟨by omega,by rwa [Nat.sub_add_cancel ip]⟩
  have := h.run_bound prev
  omega
lemma single_after (two : cap w A R = 2) (ip : 0 < i)
    (z : counts w C e i = 0) (p : 0 < counts w C e (i+1))
    (q : 0 < counts w C e (i+2)) :
    ∃ a b, e (i-1) ≤ a ∧ BlockRun w A C a (e (i+1)) 2 ∧
      BlockRun w C A (e (i+1)) b (counts w C e (i+1)) ∧
      BlockRun w A C b (e (i+2)) 1 := by
  obtain ⟨_,before⟩ := h.positive (h.before_zero two ip z)
  rw [Nat.sub_add_cancel ip] at before
  obtain ⟨a,l,first_⟩ := before.endLeg h.ready (h.late _)
  obtain ⟨c,s⟩ := h.zero z
  obtain ⟨x,v⟩ := h.positive p
  obtain ⟨b,_,last⟩ := v.endLeg h.ready (h.late _)
  obtain ⟨y,r⟩ := h.positive q
  have eq := s.piece.1.toNextEnd.unique v.out.toNextEnd
  subst c
  have start : Tour w C A a x (e i) := ⟨first_,s.span⟩
  have final_ : Tour w C A b y (e (i+2)) := ⟨last,r.out.span⟩
  refine ⟨a,b,before.out.later.le.trans l,⟨_,_,start,v.out,?_⟩,⟨_,_,v,last,rfl⟩,
    ⟨_,_,final_,r.out,?_⟩⟩
  · rw [tour_tally start]
    rw [depth_step s,depth_one v.out h.best.toEndPair.flip]
  rw [tour_tally final_]
  exact depth_one r.out h.best.toEndPair.flip

theorem ban_single (two : cap w A R = 2) (ref : Three w A C 2 v 1)
    (vp : 2 ≤ v) (gt : v < k) :
    ∃ N, ∀ i, N ≤ i → counts w C e i = 0 → counts w C e (i+1) = k →
      0 < counts w C e (i+2) → False := by
  by_contra! bad
  have alt : Three w A C 2 k 1 := by
    intro T
    obtain ⟨j,lo⟩ := h.beyond T
    obtain ⟨i,l,z,p,q⟩ := bad (j+1)
    obtain ⟨a,b,u,x,y,r⟩ := h.single_after two (by omega : 0 < i) z (by omega) q.1
    rw [p] at y
    exact ⟨_,_,_,_,lo.trans ((h.strict.monotone (by omega)).trans u),x,y,r⟩
  have := alt.unique_descent ref h.toBoth (by decide) (by omega) (by decide) vp
  omega
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
private def segment (D : Marker) (e : ℕ → ℤ) (i n : ℕ) : Marker :=
  ⟨e (i+n),e (i+n)-e i+D.len⟩
variable {w : Line} {A C D E : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L t : ℤ} {i j k m n r : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma interval_length (i n : ℕ) : e (i+n)-e i ≤ ↑n*(2*B) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := (h.bounds (h.step (i+n)) (h.late _)).2
    rw [Nat.cast_succ,add_mul,one_mul,← Nat.add_assoc]
    omega
lemma live_segment (D : Marker) (n : ℕ) :
    ∃ N, ∀ i, N ≤ i → (segment D e i n).recurs w := by
  obtain ⟨m,supply⟩ := h.actual.recurrent_tail (↑n*(2*B)+D.len)
  obtain ⟨N,l⟩ := h.beyond m
  refine ⟨N,?_⟩
  intro i lo
  have := h.interval_length i n
  exact supply (e (i+n)) (l.trans (h.strict.monotone (by omega)))
    (e (i+n)-e i+D.len) (by omega)
lemma segment_step (span : A.len ≤ D.len) (cp : (segment D e i n).ends w t) (lt : r < n) :
    ReturnTo w A (t-(e (i+n)-e (i+r))) (t-(e (i+n)-e (i+(r+1)))) := by
  have lo := h.strict.monotone (show i ≤ i+r by omega)
  have hi := h.strict.monotone (show i+r+1 ≤ i+n by omega)
  change Tail w w (e (i+n)) t (e (i+n)-e i+D.len) at cp
  have sub := cp.back (k := e (i+n)-e (i+r+1)) (by omega)
  rw [show e (i+n)-(e (i+n)-e (i+r+1)) = e (i+r+1) by omega] at sub
  have turn := returnCopy (h.step (i+r)) (sub.sub (by omega))
  rw [show t-(e (i+n)-e (i+r+1))-(e (i+r+1)-e (i+r)) = t-(e (i+n)-e (i+r)) by omega,
    Nat.add_assoc i r 1] at turn
  exact turn

theorem read_segment (span : A.len ≤ D.len) (start : D.ends w (e i))
    (cp : (segment D e i n).ends w t) (late : e 1+(segment D e i n).len ≤ t) :
    ∃ j, 0 < j ∧ e (j+n) = t ∧ e j = t-(e (i+n)-e i) ∧ D.ends w (e j) ∧
      ∀ r < n, counts w C e (j+r) = counts w C e (i+r) := by
  have le := h.strict.monotone (show i ≤ i+n by omega)
  have len := h.best.left.pos
  have first_ := cp
  change Tail w w (e (i+n)) t (e (i+n)-e i+D.len) at first_
  change e 1+(e (i+n)-e i+D.len) ≤ t at late
  have mark := start.copy first_ (by omega) le
  have hit := (h.step i).start.copy first_ (by omega) le
  obtain ⟨j,lo,eq⟩ := h.locateA hit (i := 1) (by omega)
  have match_ (k : ℕ) (small : k ≤ n) :
      e (j+k) = t-(e (i+n)-e (i+k)) := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      have u := (h.step (j+k)).toNextEnd
      rw [ih (by omega)] at u
      exact u.unique (h.segment_step span cp small).toNextEnd
  refine ⟨j,by omega,by simpa using match_ n le_rfl,eq,by rwa [eq],?_⟩
  intro r hi
  have back := match_ r hi.le
  have next := match_ (r+1) hi
  rw [← Nat.add_assoc,← Nat.add_assoc] at next
  apply h.count_unique
  unfold spanLabel
  omega
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A C D E : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L t u : ℤ} {i j k m n : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma return_mark (hit : E.ends w (e i)) (clean : Clean w A E)
    (v : HighMark w A C D e k) (low : ∀ r, r+1 < n → counts w C e (i+r) < k)
    (pos : e i-E.len < t) (stop : t < e (i+n)) (atT : D.ends w t) : t = e i := by
  rcases lt_trichotomy t (e i) with lt|eq|gt
  · exact False.elim <| (not_le_of_gt pos) (clean.2.2 _ _ hit (v.atA atT) lt)
  · exact eq
  obtain ⟨j,lo,atJ⟩ := h.index (v.atA atT) gt
  have short := h.strict.lt_iff_lt.mp (atJ.trans_lt stop)
  have high := (v.level j).mp (by rwa [atJ])
  have := low (j-i) (by omega)
  rw [show i+(j-i) = j by omega] at this
  omega
lemma return_hard (v : HighMark w A C D e k) (pos : 0 < n)
    (term : counts w C e (i+(n-1)) = k)
    (live : (segment A e i n).recurs w)
    (low : ∀ r, r+1 < n → counts w C e (i+r) < k)
    (ban : ∀ j, 0 < j → (∀ r < n, counts w C e (j+r) = counts w C e (i+r)) →
      ¬ D.ends w (e j)) : LateWord w (segment A e i n) := by
  have end_ : i+(n-1)+1 = i+n := by omega
  have len := v.room h.toTrace term.ge
  rw [end_] at len
  have le := h.strict.monotone (show i ≤ i+(n-1) by omega)
  have pa := h.best.left.pos
  refine late_clean v.hard live (by change D.len ≤ e (i+n)-e i+A.len; omega)
    (by change D.ends w (e (i+n)); rw [← end_]; exact (v.level _).mpr term.ge)
    (e 1+(segment A e i n).len) ?_
  intro t u late cp hit lt
  by_contra! bad
  obtain ⟨j,l,eq,start,first_,lab⟩ := h.read_segment le_rfl (h.step i).start cp late
  have lo : ∀ r, r+1 < n → counts w C e (j+r) < k := by
    intro r small
    rw [lab r (by omega)]
    exact low _ small
  change t-(e (i+n)-e i+A.len) < u at bad
  have atU := h.return_mark first_ h.best.left.clean v lo (by omega) (by omega) hit
  exact ban j l lab (by rwa [← atU])

theorem return_crest (pos : 0 < n) (kp : 0 < k)
    (term : counts w C e (i+(n-1)) = k)
    (live : (segment A e i n).recurs w)
    (low : ∀ r, r+1 < n → counts w C e (i+r) < k)
    (ban : ∀ j, 0 < j → (∀ r < n, counts w C e (j+r) = counts w C e (i+r)) →
      counts w C e (j-1) < k) : k = cap w C S := by
  have bound : k ≤ cap w C S := term ▸ h.count_bound (i+(n-1))
  obtain ⟨D,v⟩ := h.high_mark kp bound
  have base (j : ℕ) (jp : 0 < j)
      (lab : ∀ r < n, counts w C e (j+r) = counts w C e (i+r)) : ¬ D.ends w (e j) := by
    intro hit
    have low' := ban j jp lab
    exact (not_le_of_gt low') ((v.level _).mp (by rwa [Nat.sub_add_cancel jp]))
  have hard := h.return_hard v pos term live low base
  obtain ⟨E,p⟩ := h.high_mark (k := cap w C S) (by omega) le_rfl
  have span := p.span
  have ppos := hard.pos
  obtain ⟨t,u,lt,_,raw,atU,tu,ut⟩ := F1Rows.meet h.best hard
    (late_of_hard p.hard p.live) (by omega) (e 1+(segment A e i n).len)
  obtain ⟨j,l,eq,start,first_,lab⟩ := h.read_segment le_rfl (h.step i).start raw lt
  have atT : A.ends w t := by rw [← eq]; exact (h.step _).start
  have end_ : j+(n-1)+1 = j+n := by omega
  have stop : u ≤ t := le_of_not_gt fun gt => (not_le_of_gt tu)
    (p.clean.2.2 _ _ atU atT gt)
  rcases stop.eq_or_lt with same|before
  · have high := (p.level (j+(n-1))).mp (by rwa [end_,eq,← same])
    rw [lab _ (by omega),term] at high
    omega
  have lo : ∀ r, r+1 < n → counts w C e (j+r) < cap w C S := by
    intro r small
    rw [lab _ (by omega)]
    exact (low _ small).trans_le bound
  change t-(e (i+n)-e i+A.len) < u at ut
  have atJ := h.return_mark first_ h.best.left.clean p lo (by omega) (by omega) atU
  have high := (p.level (j-1)).mp (by rwa [Nat.sub_add_cancel l,← atJ])
  have := ban j l lab
  omega
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace

private structure Valley (w : Line) (C D : Marker) (e : ℕ → ℤ) (i n k : ℕ) : Prop where
  length : 2 ≤ n
  live : (segment D e i n).recurs w
  head : D.ends w (e i)
  peak : counts w C e (i+(n-1)) = k
  dip : ∀ r, r+1 < n → counts w C e (i+r) < k
variable {w : Line} {A C D E : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L t u p : ℤ} {i j k m n d a b r : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma valley_read (v : HighMark w A C D e (cap w C S)) (q : Valley w C D e i n k)
    (cp : (segment D e i n).ends w t) (late : e 1+(segment D e i n).len ≤ t) :
    ∃ j, 0 < j ∧ e (j+n) = t ∧ t-(segment D e i n).len = e j-D.len ∧
      D.ends w (e j) ∧ counts w C e (j-1) = cap w C S ∧
      counts w C e (j+(n-1)) = k ∧
      (∀ r, r+1 < n → counts w C e (j+r) < k) ∧
      ∀ r < n, counts w C e (j+r) = counts w C e (i+r) := by
  obtain ⟨j,pos,eq,start,hit,lab⟩ := h.read_segment v.clean.1 q.head cp late
  have := q.length
  have top := (v.level (j-1)).mp (by rwa [Nat.sub_add_cancel pos])
  refine ⟨j,pos,eq,?_,hit,le_antisymm (h.count_bound _) top,
    (lab _ (by omega)).trans q.peak,?_,lab⟩
  · change t-(e (i+n)-e i+D.len) = e j-D.len
    omega
  intro r l
  rw [lab r (by omega)]
  exact q.dip _ l
lemma valley_mid (jp : 0 < j) (pn : 2 ≤ n)
    (high : counts w C e (j+(n-1)) < counts w C e (j-1))
    (sq : SqAt w (e (j+n)) p) (eq : e (j+n)-p = e j) : False := by
  have short := h.short_return high
  rw [Nat.sub_add_cancel jp,show j+(n-1)+1 = j+n by omega] at short
  have lt := h.strict (show j < j+(n-1) by omega)
  have room := h.best.left.distance (h.step j).start (h.step (j+(n-1))).start lt
  have cp := sq.tail.flip
  rw [eq] at cp
  have hit := (h.step (j+(n-1))).start.copy cp (by omega) (h.strict.monotone (by omega))
  have order := h.strict (show j+(n-1) < j+n by omega)
  have bad := (h.step (j-1)).first _ (by omega) hit
  rw [Nat.sub_add_cancel jp] at bad
  omega

theorem valley_hard (v : HighMark w A C D e (cap w C S)) (q : Valley w C D e i n k)
    (kp : 0 < k) (kl : k < cap w C S) : LateWord w (segment D e i n) := by
  obtain ⟨E,r⟩ := h.high_mark kp kl.le
  have pn := q.length
  have last := q.peak
  have suffix_ := r.room h.toTrace last.ge
  rw [show i+(n-1)+1 = i+n by omega] at suffix_
  have := h.strict.monotone (show i ≤ i+(n-1) by omega)
  have := v.hard.pos
  have size : E.len ≤ (segment D e i n).len := by
    change E.len ≤ e (i+n)-e i+D.len
    omega
  have final_ : E.ends w (segment D e i n).stop := by
    change E.ends w (e (i+n))
    rw [show i+n = i+(n-1)+1 by omega]
    exact (r.level _).mpr last.ge
  refine ⟨q.live,r.hard.pos.trans_le size,final_.low r.hard,e 1+(segment D e i n).len,?_⟩
  intro t hi cp p sq
  by_contra! bad
  obtain ⟨j,jp,eq,origin,atJ,top,term,low,_⟩ := h.valley_read v q cp hi
  obtain ⟨_,prior⟩ := (final_.transfer cp size).square r.hard sq
  have := sq.1
  have middle := h.return_mark atJ v.clean r low (by omega) (by omega) prior
  subst t
  exact h.valley_mid jp pn (by rwa [term,top]) sq middle
lemma valley_front (v : HighMark w A C D e (cap w C S)) (q : Valley w C D e i n k)
    (kl : k < cap w C S) (cp : (segment D e i n).ends w t)
    (late : e 1+(segment D e i n).len ≤ t) (atU : D.ends w u)
    (l : t-(segment D e i n).len < u) (s : u-D.len < t) :
    ∃ j, e j = u ∧ counts w C e j = counts w C e i := by
  obtain ⟨j,_,eq,origin,atJ,_,term,low,lab⟩ := h.valley_read v q cp late
  have pn := q.length
  have atT : A.ends w t := by rw [← eq]; exact (h.step _).start
  have lt : u < t := by
    rcases lt_trichotomy u t with lt|same|gt
    · exact lt
    · have high := (v.level (j+(n-1))).mp (by
        rw [show j+(n-1)+1 = j+n by omega,eq,← same]
        exact atU)
      omega
    exact ((not_le_of_gt s) (v.clean.2.2 _ _ atU atT gt)).elim
  have at_ := h.return_mark atJ v.clean v (n := n)
    (fun r hr => (low r hr).trans kl) (by omega) (by omega) atU
  exact ⟨j,at_.symm,lab 0 (by omega)⟩

theorem valley_agree (v : HighMark w A C D e (cap w C S))
    (q : Valley w C D e i n k) (r : Valley w C D e j d m)
    (kp : 0 < k) (kl : k < cap w C S) (mp : 0 < m) (ml : m < cap w C S) :
    counts w C e i = counts w C e j := by
  have qh := h.valley_hard v q kp kl
  have rh := h.valley_hard v r mp ml
  have long : A.len+C.len < (segment D e i n).len+(segment D e j d).len := by
    have := v.span
    have := h.strict.monotone (show i ≤ i+n by omega)
    have := rh.pos
    change A.len+C.len < e (i+n)-e i+D.len+(segment D e j d).len
    omega
  obtain ⟨t,u,lt,lu,p,s,tu,ut⟩ := F1Rows.meet h.best qh rh long
    (e 1+max (segment D e i n).len (segment D e j d).len)
  obtain ⟨a,_,_,lo,atA,_,_,_,left⟩ := h.valley_read v q p (by omega)
  obtain ⟨b,_,_,hi,atB,_,_,_,right⟩ := h.valley_read v r s (by omega)
  have := q.length
  have := r.length
  have := v.hard.pos
  rcases le_total (e a) (e b) with le|le
  · obtain ⟨c,eq,lab⟩ := h.valley_front v q kl p (by omega) atB (by omega) (by omega)
    have := h.strict.injective eq
    subst c
    exact lab.symm.trans (right 0 (by omega))
  obtain ⟨c,eq,lab⟩ := h.valley_front v r ml s (by omega) atA (by omega) (by omega)
  have := h.strict.injective eq
  subst c
  exact (left 0 (by omega)).symm.trans lab
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
variable {w : Line} {A C D : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L : ℤ} {H i k d : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma reference_valley (v : HighMark w A C D e (cap w C S))
    (abc : Three w C A (cap w C S) (cap w A R) H) (hp : 0 < H) :
    ∃ i, Valley w C D e i (cap w A R) H ∧ counts w C e i = 0 := by
  obtain ⟨N,stable⟩ := h.live_segment D (cap w A R)
  obtain ⟨j,late,head,stop,zero⟩ := h.read_three abc N
  have size := h.toBoth.flip.cap_two
  refine ⟨j+1,⟨size,stable _ (by omega),(v.level j).mpr head.ge,?_,?_⟩,
    zero 1 (by omega) (by omega)⟩
  · rwa [show j+1+(cap w A R-1) = j+cap w A R by omega]
  intro r le
  rw [Nat.add_assoc,zero _ (by omega) (by omega)]
  exact hp
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
namespace Stream
variable {w : Line} {A C D : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L p t : ℤ} {i j k v N : ℕ} (h : Stream w A C R S B M L e)
include h
lemma copy_last_pair (cp : (segment A e i 5).ends w t)
    (sq : SqAt w t p) (eq : t-p = e j) (start : e j = t-(e (i+5)-e i))
    (late : e (N+1)+2*(segment A e i 5).len ≤ t) :
    ∃ r, N ≤ r ∧ r+2 = j ∧ counts w C e r = counts w C e (i+3) ∧
      counts w C e (r+1) = counts w C e (i+4) := by
  have room := h.best.left.distance (h.step i).start (h.step (i+3)).start
    (h.strict (by omega))
  have := h.best.left.pos
  have := h.strict.monotone (show 1 ≤ N+1 by omega)
  change e (N+1)+2*(e (i+5)-e i+A.len) ≤ t at late
  have short : (segment A e (i+3) 2).ends w (e j) := by
    change Tail w w (e (i+5)) t (e (i+5)-e i+A.len) at cp
    change Tail w w (e (i+5)) (e j) (e (i+5)-e (i+3)+A.len)
    rw [← eq]
    exact (cp.sub (by omega)).trans (sq.tail.flip.sub (by omega))
  obtain ⟨r,_,end_,origin,_,lab⟩ := h.read_segment le_rfl (h.step (i+3)).start short
    (by change e 1+(e (i+5)-e (i+3)+A.len) ≤ e j; omega)
  change e r = e j-(e (i+5)-e (i+3)) at origin
  have := h.strict.monotone (show N ≤ N+1 by omega)
  exact ⟨r,h.strict.le_iff_le.mp (by omega),h.strict.injective end_,
    lab 0 (by decide),lab 1 (by decide)⟩

theorem strict_five (two : cap w A R = 2) (down : Three w A C 2 v 1)
    (vp : 2 ≤ v) (gt : v < k) (live : (segment A e i 5).recurs w)
    (first_ : 0 < counts w C e i) (zero : counts w C e (i+3) = 0)
    (last : counts w C e (i+4) = k)
    (low : ∀ r, r+1 < 5 → counts w C e (i+r) < k) :
    LateWord w (segment A e i 5) := by
  obtain ⟨N,ban⟩ := h.ban_single two down vp gt
  obtain ⟨D,v⟩ := h.high_mark (k := k) (by omega) (last ▸ h.count_bound (i+4))
  have room := v.room h.toTrace last.ge
  have := h.strict.monotone (show i ≤ i+4 by omega)
  have := h.best.left.pos
  have size : D.len ≤ (segment A e i 5).len := by
    change D.len ≤ e (i+5)-e i+A.len
    have : e (i+4+1) = e (i+5) := rfl
    omega
  have end_ : D.ends w (segment A e i 5).stop := (v.level (i+4)).mpr last.ge
  refine ⟨live,v.hard.pos.trans_le size,end_.low v.hard,e (N+1)+2*(segment A e i 5).len,?_⟩
  intro t late cp p sq
  by_contra! bad
  have := v.hard.pos
  have := h.strict.monotone (show 1 ≤ N+1 by omega)
  obtain ⟨j,_,endJ,start,hit,lab⟩ :=
    h.read_segment le_rfl (h.step i).start cp (by omega)
  obtain ⟨_,prior⟩ := (end_.transfer cp size).square v.hard sq
  have := sq.1
  have lo : ∀ r, r+1 < 5 → counts w C e (j+r) < k := by
    intro r l
    rw [lab _ (by omega)]
    exact low _ l
  change p < e (i+5)-e i+A.len at bad
  have mid := h.return_mark hit h.best.left.clean v lo (by omega) (by omega) prior
  obtain ⟨r,bound,eq,z,m⟩ := h.copy_last_pair cp sq mid start late
  have next : counts w C e j = counts w C e i := lab 0 (by decide)
  exact ban _ bound (z.trans zero) (m.trans last) (by rw [eq,next]; exact first_)
end Stream
end Alternating

section
namespace F1Rows
open Alternating
namespace Projection

private structure Middle (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (v : ℕ) extends Both w A C R S B M L where
  two : cap w A R = 2
  bestA : Preferred w A C (cap w A R) 2
  bestC : Preferred w C A (cap w C S) v
  high : 2 ≤ v
  short : v < cap w C S
  downA : Three w A C 2 v 1
  downC : Three w C A (cap w C S) 2 v
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {i j k v : ℕ}

theorem middle (h : Both w A C R S B M L) (p : TopChoice w A C R)
    (q : Preferred w C A (cap w C S) v) (big : 2 ≤ v) (lt : v < cap w C S) :
    Middle w A C R S B M L v := by
  have land : Landing w A C (cap w A R) := by
    rcases landing h with a|b
    · exact a
    have := b.extreme h.flip q
    omega
  obtain ⟨j,mid,down⟩ := land
  have edge := follows h.flip p h.cap_two le_rfl
  have other := edge.extend h.flip q h.flip.cap_two
  obtain ⟨k,_,seen,ne,bound,_,_⟩ :=
    edge.above h.flip q p big h.flip.cap_two lt
  have := seen.head h
  have := h.flip.cap_two
  have eq := (seen.triple h).unique_descent down h (by omega) big (by omega) mid
  have two : cap w A R = 2 := by omega
  have left : Preferred w A C (cap w A R) 2 := two ▸ p
  have first_ := seen.triple h
  rw [two,eq.2] at first_
  rw [two] at other
  exact ⟨h,two,left,q,big,lt,first_,other⟩
namespace Middle
variable (h : Middle w A C R S B M L v)
include h
lemma above (lt : v < i) (le : i ≤ cap w C S) :
    SeenRuns w A C [1,v,2,v,2,i] ∧ ∃ d, SplitLeft w A C 2 1 d ∧ d < A.len := by
  have := h.high
  have p := follows h.toBoth.flip h.bestA (by omega : 2 ≤ i) le
  obtain ⟨k,d,seen,ne,_,s,small⟩ :=
    p.above h.toBoth.flip h.bestC h.bestA h.high le_rfl lt
  have := seen.head h.toBoth
  have := h.two
  have eq : k = 1 := by omega
  subst k
  exact ⟨seen,d,s,small⟩
lemma below (pos : 0 < i) (lt : i < v) : ∃ k, v < k ∧ Peel w C A i 2 v k := by
  have := h.short
  have p := follows_two h.toBoth.flip h.bestA h.two pos (by omega) le_rfl
  obtain ⟨k,r⟩ := p.below h.toBoth.flip h.bestC h.bestA h.high le_rfl h.two.symm lt
  refine ⟨k,?_,r⟩
  have ne := r.different
  by_contra! le
  have := (r.seen.triple h.toBoth.flip).unique_descent h.downC h.toBoth.flip
    (by omega) le_rfl h.short le_rfl
  omega
end Middle
end Projection
end F1Rows
end

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
namespace Stream
variable {w : Line} {A C : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L : ℤ} {i j k v m : ℕ} (h : Stream w A C R S B M L e)
include h
lemma same_self (a : counts w C e i = 0) (b : 0 < counts w C e (i+1))
    (c : counts w C e j = 0) (d : 0 < counts w C e (j+1)) :
    SameReturn w (e i) (e (i+1)) (e j) (e (j+1)) :=
  (h.literal.code _ _).mp (h.run_label (n := 0)
    (h.run_step.mpr ⟨a,h.run_zero.mpr b⟩) (h.run_step.mpr ⟨c,h.run_zero.mpr d⟩))
lemma before_double (ip : 0 < i) (vp : 0 < v)
    (a : counts w C e i = 0) (b : counts w C e (i+1) = v)
    (c : counts w C e (i+2) = 0) (d : counts w C e (i+3) = v)
    (r : counts w C e (i+4) = 0) (s : 0 < counts w C e (i+5)) :
    counts w C e (i-1) < v := by
  by_contra! ge
  have bp : 0 < counts w C e (i+1) := by omega
  have dp : 0 < counts w C e (i+3) := by omega
  obtain ⟨_,u⟩ := h.positive (vp.trans_le ge)
  obtain ⟨_,m⟩ := h.positive bp
  obtain ⟨_,n⟩ := h.positive dp
  obtain ⟨_,o⟩ := h.positive s
  have xy := h.same_self a bp c dp
  have yz := h.same_self c dp r s
  unfold counts at ge b d
  rw [Nat.sub_add_cancel ip] at u ge
  exact h.toBoth.ordered u m n o.out (h.late _) (h.strict (Nat.lt_succ_self _)).le
    (h.strict (Nat.lt_succ_self _)).le (h.strict (Nat.lt_succ_self _)).le
    (by omega) (by omega) xy yz
lemma read_double (seen : SeenRuns w C A [k,2,v,2,v,2,m]) (N : ℕ) :
    ∃ i, N ≤ i ∧ counts w C e i = 0 ∧ counts w C e (i+1) = v ∧
      counts w C e (i+2) = 0 ∧ counts w C e (i+3) = v ∧
      counts w C e (i+4) = 0 ∧ counts w C e (i+5) = k := by
  obtain ⟨t,lo,g,⟨f,⟨d,⟨c,⟨b,⟨a,⟨o,_,r0⟩,s0⟩,r1⟩,s1⟩,r2⟩,s2⟩,r3⟩ :=
    seen (e N+14*B)
  have := r0.span h.toBoth.flip
  have := r1.span h.toBoth.flip
  have := r2.span h.toBoth.flip
  have := r3.span h.toBoth.flip
  have := s0.span h.toBoth
  have := s1.span h.toBoth
  have := s2.span h.toBoth
  obtain ⟨i,le,eq⟩ := h.locateA (i := N) r0.begins (by omega)
  subst o
  obtain ⟨q0,z0⟩ := h.run_span r0 s0
  subst b
  obtain ⟨q1,z1⟩ := h.run_span r1 s1
  subst d
  obtain ⟨q2,z2⟩ := h.run_span r2 s2
  subst g
  exact ⟨i+1,by omega,z0 1 (by omega) (by omega),h.run_count r1,z1 1 (by omega) (by omega),
    h.run_count r2,z2 1 (by omega) (by omega),h.run_count r3⟩

theorem double_max (seen : SeenRuns w C A [k,2,v,2,v,2,m])
    (vp : 0 < v) (high : v < k) : k = cap w C S := by
  obtain ⟨N,stable⟩ := h.live_segment A 6
  obtain ⟨i,lo,a,b,c,d,r,s⟩ := h.read_double seen N
  refine h.return_crest (n := 6) (i := i) (by omega) (by omega : 0 < k) s
    (stable _ lo) ?_ ?_
  · intro x small
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact a.trans_lt (by omega)
    · exact b.trans_lt high
    · exact c.trans_lt (by omega)
    · exact d.trans_lt high
    exact r.trans_lt (by omega)
  intro j jp lab
  have kp := (lab 5 (by omega)).trans s
  exact (h.before_double jp vp ((lab 0 (by omega)).trans a) ((lab 1 (by omega)).trans b)
    ((lab 2 (by omega)).trans c) ((lab 3 (by omega)).trans d) ((lab 4 (by omega)).trans r)
    (by omega)).trans high
end Stream
end Alternating

section
namespace F1Rows
open Alternating
namespace Projection
variable {m : ℕ}
lemma prefix_6 (m : ℕ) : ShortOnly [1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 6 := r.proper
  rcases (show q = 4 by omega) with rfl
  · have eq : some (1 : ℕ) = some 2 := r.copy 0 (by decide) (by simp)
    have := Option.some.inj eq
    omega
lemma prefix_7 (gt : 2 < m) : ShortOnly [2,1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 7 := r.proper
  rcases (show q = 4 ∨ q = 6 by omega) with rfl|rfl
  · have eq : some (1 : ℕ) = some 2 := r.copy 1 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 0 (by decide) (by simp)
    have := Option.some.inj eq
    omega
lemma prefix_8 (gt : 2 < m) : ShortOnly [2,2,1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 8 := r.proper
  rcases (show q = 4 ∨ q = 6 by omega) with rfl|rfl
  · have eq : some (1 : ℕ) = some 2 := r.copy 2 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 1 (by decide) (by simp)
    have := Option.some.inj eq
    omega
lemma prefix_9 (gt : 2 < m) : ShortOnly [2,2,2,1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 9 := r.proper
  rcases (show q = 4 ∨ q = 6 ∨ q = 8 by omega) with rfl|rfl|rfl
  · have eq : some (1 : ℕ) = some 2 := r.copy 3 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 2 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 0 (by decide) (by simp)
    have := Option.some.inj eq
    omega
lemma prefix_10 (gt : 2 < m) : ShortOnly [2,2,2,2,1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 10 := r.proper
  rcases (show q = 4 ∨ q = 6 ∨ q = 8 by omega) with rfl|rfl|rfl
  · have eq : some (2 : ℕ) = some 1 := r.copy 0 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 3 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 1 (by decide) (by simp)
    have := Option.some.inj eq
    omega
lemma prefix_11 (gt : 2 < m) : ShortOnly [2,2,2,2,2,1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 11 := r.proper
  rcases (show q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 10 by omega) with rfl|rfl|rfl|rfl
  · have eq : some (2 : ℕ) = some 1 := r.copy 1 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 4 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 2 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 0 (by decide) (by simp)
    have := Option.some.inj eq
    omega
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {i j k v : ℕ}
namespace Middle
lemma to_max (h : Middle w A C R S B M L v) (pos : 0 < i) (lt : i < v) :
    Peel w C A i 2 v (cap w C S) := by
  obtain ⟨k,gt,p⟩ := h.below pos lt
  obtain ⟨_,stream,_⟩ := initial_stream h.toBoth
  have := h.high
  have eq := stream.double_max p.seen (by omega) gt
  subst k
  exact p

theorem interior_two (h : Middle w A C R S B M L v) : v = 2 := by
  have := h.high
  by_contra ne
  have one := h.to_max (i := 1) (by omega) (by omega)
  have two := h.to_max (i := 2) (by omega) (by omega)
  have := one.injective two h.toBoth.flip (by omega) (by omega)
  omega
variable (h : Middle w A C R S B M L 2)
include h
lemma first_split : ∃ d, SplitLeft w A C 2 1 d ∧ d < A.len :=
  (h.above h.short le_rfl).2
lemma forced_ten : SeenRuns w A C [2,2,2,2,1,2,2,2,2,cap w C S] := by
  have a := (h.above h.short le_rfl).1
  have b := a.force_one h.toBoth.flip h.bestC (by decide) (prefix_6 _)
  have c := b.force_two h.toBoth h.bestA le_rfl (by decide) (prefix_7 h.short)
  have d := c.force_one h.toBoth.flip h.bestC (by decide) (prefix_8 h.short)
  exact d.force_two h.toBoth h.bestA le_rfl (by decide) (prefix_9 h.short)
lemma no_eleventh_double
    (p : SeenRuns w C A [2,2,2,2,2,1,2,2,2,2,cap w C S]) : False := by
  obtain ⟨k,q⟩ := p.choose h.toBoth
  have ne : k ≠ 2 := by
    rintro rfl
    exact q.seen.six h.toBoth.flip le_rfl
  have := q.seen.head h.toBoth
  have := h.two
  have eq : k = 1 := by omega
  subst k
  obtain ⟨_,_,_,_,_,_,_,_,_,turn,late⟩ :=
    q.late_turn h.toBoth h.bestA ne (prefix_11 h.short)
  obtain ⟨d,u,small⟩ := h.first_split
  have full := (turn.fragment h.toBoth le_rfl (by decide) late).full
  exact disjoint_split u (turn.split h.best.toEndPair) h.best.toBestPair small full

theorem second_split :
    ∃ k, 2 < k ∧ k < cap w C S ∧ SeenRuns w C A [k,2,2,2,2,1,2,2,2,2,cap w C S] := by
  obtain ⟨k,q⟩ := h.forced_ten.choose h.toBoth.flip
  have ne : k ≠ 2 := by
    rintro rfl
    exact h.no_eleventh_double q.seen
  obtain ⟨_,_,_,_,_,_,_,_,_,turn⟩ := q.turn h.toBoth.flip h.bestC ne (prefix_10 h.short)
  obtain ⟨lag,gt⟩ := turn.shorter h.toBoth.flip le_rfl (by decide)
  refine ⟨k,gt,?_,q.seen⟩
  apply lt_of_le_of_ne (q.seen.head h.toBoth.flip).2
  intro eq
  subst k
  obtain ⟨_,u,full⟩ := (h.to_max (i := 1) (by decide) (by decide)).full
  have := h.best.right.pos
  exact disjoint_split (turn.split h.best.toEndPair.flip) u h.best.toBestPair.flip
    (by omega) full
end Middle
end Projection
end F1Rows
end

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
namespace Stream
variable {w : Line} {A C D : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L : ℤ} {i j k v n : ℕ} {xs : List ℕ}
  (h : Stream w A C R S B M L e)
include h
lemma attach_max (p : HighMark w A C D e (cap w C S))
    (hard : LateWord w (segment A e i n)) (pn : 2 ≤ n)
    (term : counts w C e (i+(n-1)) = k) (lt : k < cap w C S)
    (low : ∀ r, r+1 < n → counts w C e (i+r) < k) :
    ∃ j, Valley w C D e j n k ∧ counts w C e j = counts w C e i := by
  obtain ⟨N,stable⟩ := h.live_segment D n
  have := p.span
  have := hard.pos
  have := h.strict.monotone (show 1 ≤ N+1 by omega)
  obtain ⟨t,u,l,_,raw,atU,tu,ut⟩ := F1Rows.meet h.best hard
    (late_of_hard p.hard p.live) (by omega) (e (N+1)+(segment A e i n).len)
  obtain ⟨j,_,eq,start,first_,lab⟩ :=
    h.read_segment le_rfl (h.step i).start raw (by omega)
  have atT : A.ends w t := by rw [← eq]; exact (h.step _).start
  have stop : u ≤ t := le_of_not_gt fun gt => (not_le_of_gt tu)
    (p.clean.2.2 _ _ atU atT gt)
  rcases stop.eq_or_lt with same|before
  · have high := (p.level (j+(n-1))).mp (by
      rwa [show j+(n-1)+1 = j+n by omega,eq,← same])
    rw [lab _ (by omega),term] at high
    omega
  have lo : ∀ r, r+1 < n → counts w C e (j+r) < k := by
    intro r small
    rw [lab _ (by omega)]
    exact low _ small
  change t-(e (i+n)-e i+A.len) < u at ut
  change e (N+1)+(e (i+n)-e i+A.len) ≤ t at l
  have atJ := h.return_mark first_ h.best.left.clean p (n := n)
    (fun r f => (lo r f).trans lt) (by omega) (by omega) atU
  have := h.strict.monotone (show N ≤ N+1 by omega)
  have := h.best.left.pos
  have late : N ≤ j := h.strict.le_iff_le.mp (by omega)
  exact ⟨j,⟨pn,stable _ late,by rwa [← atJ],(lab _ (by omega)).trans term,lo⟩,
    lab 0 (by omega)⟩
lemma five_impossible (two : cap w A R = 2) (down : Three w A C 2 v 1)
    (other : Three w C A (cap w C S) 2 v)
    (vp : 2 ≤ v) (gt : v < k) (lt : k < cap w C S)
    (live : (segment A e i 5).recurs w)
    (first_ : 0 < counts w C e i) (zero : counts w C e (i+3) = 0)
    (last : counts w C e (i+4) = k)
    (low : ∀ r, r+1 < 5 → counts w C e (i+r) < k) : False := by
  have hard := h.strict_five two down vp gt live first_ zero last low
  obtain ⟨D,p⟩ := h.high_mark (k := cap w C S) (by omega) le_rfl
  obtain ⟨j,q,f⟩ := h.attach_max p hard (by decide) last lt low
  have other' : Three w C A (cap w C S) (cap w A R) v := by rwa [two]
  obtain ⟨a,r,z⟩ := h.reference_valley p other' (by omega)
  have := h.valley_agree p q r (by omega) lt (by omega) (by omega)
  omega
end Stream
end Alternating

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {e : ℕ → ℤ}
  {i j k v : ℕ} {xs : List ℕ}
lemma SeenRuns.at_five (p : SeenRuns w C A (k::2::v::2::v::xs))
    (h : Stream w A C R S B M L e) (N : ℕ) :
    ∃ i, N ≤ i ∧ counts w C e i = v ∧ counts w C e (i+1) = 0 ∧
      counts w C e (i+2) = v ∧ counts w C e (i+3) = 0 ∧ counts w C e (i+4) = k := by
  obtain ⟨t,lo,g,⟨f,⟨d,⟨c,⟨b,_,r1⟩,s1⟩,r2⟩,s2⟩,r3⟩ := p (e N+10*B)
  have := r1.span h.toBoth.flip
  have := r2.span h.toBoth.flip
  have := r3.span h.toBoth.flip
  have := s1.span h.toBoth
  have := s2.span h.toBoth
  obtain ⟨i,le,eq⟩ := h.locateA (i := N) r1.begins (by omega)
  subst b
  obtain ⟨q1,z1⟩ := h.run_span r1 s1
  subst d
  obtain ⟨q2,z2⟩ := h.run_span r2 s2
  subst g
  exact ⟨i,le,h.run_count r1,z1 1 (by omega) (by omega),
    h.run_count r2,z2 1 (by omega) (by omega),h.run_count r3⟩

theorem Middle.impossible (h : Middle w A C R S B M L v) : False := by
  have eq := h.interior_two
  subst v
  obtain ⟨k,gt,lt,p⟩ := h.second_split
  obtain ⟨e,s,_⟩ := initial_stream h.toBoth
  obtain ⟨N,stable⟩ := s.live_segment A 5
  obtain ⟨i,lo,a,b,c,d,f⟩ := p.at_five s N
  apply s.five_impossible h.two h.downA h.downC le_rfl gt lt (stable i lo) (by omega) d f
  intro r small
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl|rfl|rfl|rfl
  · exact a.trans_lt gt
  · exact b.trans_lt (by omega)
  · exact c.trans_lt gt
  exact d.trans_lt (by omega)

theorem no_mixed (h : Both w A C R S B M L) (p : TopChoice w A C R)
    (q : Preferred w C A (cap w C S) v) (big : 2 ≤ v) (lt : v < cap w C S) :
    False := (middle h p q big lt).impossible

theorem both_top (h : Both w A C R S B M L)
    (p : Preferred w A C (cap w A R) i) (q : Preferred w C A (cap w C S) j)
    (ip : 2 ≤ i) (jp : 2 ≤ j) : TopChoice w A C R ∧ TopChoice w C A S := by
  rcases p.le.eq_or_lt with eq|lt
  · subst i
    rcases q.le.eq_or_lt with eq|lt
    · subst j
      exact ⟨p,q⟩
    exact (no_mixed h p q jp lt).elim
  rcases q.le.eq_or_lt with eq|lt'
  · subst j
    exact (no_mixed h.flip q p ip lt).elim
  exact (no_both_interior h p q ip lt jp lt').elim
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L t : ℤ} {i j : ℕ}
  {e : ℕ → ℤ} {x : ℕ → Bool} {y : ℕ → ℕ} {s d : Bool → ℤ}
namespace Signed
variable (h : Signed w A C R S B M L e x y s d)
include h

/- At least one direction must prefer a switch -/

lemma previous_room (ip : 0 < i) : (tag C A (x i)).len ≤ e i-e (i-1) := by
  have room := (h.step (i-1)).room (on_side h.toBoth (x (i-1))).best.toEndPair
  have eq := h.next (i-1)
  rw [Nat.sub_add_cancel ip] at room eq
  rw [eq]
  cases v : x (i-1) <;> rw [v] at room <;> exact room
lemma record (late : e 0 < t-d (x i))
    (o : Origin w (tag A C (x i)) (tag C A (x i)) B L (e i) (s (x i)) (d (x i)) t) :
    ∃ j, x i = x j ∧ Receipt w e (due e x s) (oldCut e x d) (fun r => y r = 1) B i j := by
  have := (h.fees (x i)).room
  have := (on_side h.toBoth (x i)).best.left.pos
  obtain ⟨_,edge⟩ := o.edge
  obtain ⟨j,eq,label⟩ := h.toRunLine.cover h.best.toEndPair edge (by omega)
  have old := h.step j
  rw [label,eq] at old
  obtain ⟨one,bound⟩ := o.marked (h.toRunLine.late j) old
  have start : oldCut e x d j = t-d (x i) := by unfold oldCut; rw [eq,label]
  have earlier := o.earlier
  have before := h.toRunLine.strict.lt_iff_lt.mp (eq.trans_lt earlier)
  refine ⟨j,label.symm,by omega,one,?_,?_⟩
  · rcases Nat.eq_zero_or_pos j with zero|pos
    · rw [start,zero]
      exact late.le
    have room := h.previous_room pos
    rw [label] at room
    omega
  rw [start]
  exact o.exit
lemma issues : ∃ n, ∀ i ≥ n, y i = 1 →
    ∃ j, x i = x j ∧ Receipt w e (due e x s) (oldCut e x d) (fun r => y r = 1) B i j := by
  have give (b : Bool) := (h.fees b).supply (on_side h.toBoth b) (e 0)
  choose T ready using give
  refine ⟨(max (T false) (T true) - e 0).toNat,?_⟩
  intro i hi one
  have l := h.toRunLine.grows i
  have late : T (x i) ≤ e i := by cases x i <;> omega
  have q := h.step i
  rw [one] at q
  obtain ⟨_,bound,o⟩ := ready _ late q
  exact h.record bound o

theorem impossible : False := by
  obtain ⟨n,pay⟩ := h.issues
  have := h.base
  have := h.start
  have := h.actual.bp
  have ledger : Ledger w e (due e x s) (oldCut e x d) (runCode x y) x
      (fun i => y i = 1) B n :=
    ⟨h.toRunLine.strict,by omega,h.spells,h.start_low,pay,
      fun _ _ a b => h.differs (by omega) (by omega),fun _ _ _ _ => h.common⟩
  exact ledger.impossible h.actual
end Signed

theorem no_both_top (h : Both w A C R S B M L)
    (p : TopChoice w A C R) (q : TopChoice w C A S) : False := by
  obtain ⟨_,_,_,_,_,v⟩ := signed_line h p q
  exact v.impossible

theorem no_both_self (h : Both w A C R S B M L)
    (p : Preferred w A C (cap w A R) i) (q : Preferred w C A (cap w C S) j)
    (ip : 2 ≤ i) (jp : 2 ≤ j) : False := by
  obtain ⟨l,r⟩ := both_top h p q ip jp
  exact no_both_top h l r

theorem one_switch (h : Both w A C R S B M L) : Switches w A C ∨ Switches w C A := by
  obtain ⟨i,p⟩ := preferred_exists h
  obtain ⟨j,q⟩ := preferred_exists h.flip
  have := p.pos
  have := q.pos
  by_cases a : i = 1
  · exact Or.inl ((p.one_iff h).mp a)
  by_cases b : j = 1
  · exact Or.inr ((q.one_iff h.flip).mp b)
  exact (no_both_self h p q (by omega) (by omega)).elim
end Projection
end F1Rows
end

theorem conclude :
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ),
    Alternating.BothSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L →
    F1Rows.Projection.SwitchesSpec w ⟨a,k⟩ ⟨c,l⟩ ∨ F1Rows.Projection.SwitchesSpec w ⟨c,l⟩ ⟨a,k⟩ := by
  intro w B M a k c l x y u v L path
  let A : Marker := ⟨a,k⟩
  let C : Marker := ⟨c,l⟩
  let R : Row := ⟨w,k,x,y⟩
  let S : Row := ⟨w,l,u,v⟩
  have h := (Alternating.Both.iff_spec w A C R S B M L).mpr path
  rcases F1Rows.Projection.one_switch h with left|right
  · exact Or.inl ((F1Rows.Projection.Switches.iff_spec w A C).mp left)
  exact Or.inr ((F1Rows.Projection.Switches.iff_spec w C A).mp right)

end OMA.CurlingR3H2R1H1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H2_R1.H1 := by
  exact OMA.CurlingR3H2R1H1.conclude
