import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R3_H2_R1
import Mathlib
-- Credit: @Qwert-ly

/-
Return rows for the curling number conjecture

The two directions cannot both prefer to switch markers.
-/

namespace OMA.CurlingR3H2R1H4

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
lemma Block.trans (e : Block x y a b m) (g : Block y z b c m) : Block x z a c m :=
  fun _ lo hi => (e _ lo hi).trans (g _ lo hi)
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
lemma EndPair.nontrivial (u : EndPair z A C) : 1 < A.len := by
  have := u.left.pos
  have := u.right.pos
  by_contra! small
  have e : A.ends z C.stop := by
    intro i l h
    rw [show i= -1 by omega,← sub_eq_add_neg,← sub_eq_add_neg,u.left.low,u.right.low]
  have := u.apart _ _ e (C.here z)
  omega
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
lemma ReturnPayment.period (h : ReturnPayment w A a b j p s f B) (g : HardEnd w A) :
    A.len ≤ p := by
  have := h.endpoint.least.1.1
  have := g.distance h.copied.start h.target.start (by omega)
  omega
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

section
section FollowerAtMarker
variable {w : Line} {A : Marker} {B M a k i L : ℤ}
lemma Actual.after_two (v : Actual w B M) (l : 2*B ≤ i) (h : w (i-1) = 2) :
    w i = 2 ∨ w i = 3 := by
  have bp := v.bp
  have law := v.law i (by omega)
  have := law.bounds
  by_contra! bad
  have big : 4 ≤ w i := by omega
  obtain ⟨p,pow,fit⟩ := law.high big
  have := mul_le_mul_of_nonneg_right big pow.1.le
  have := pow.1
  have cube : CuAt w (i-1) p := ⟨pow.1,pow.2.sub (by omega) (by omega)⟩
  have := v.force _ _ (by omega) (by omega) cube
  omega
private def LowAfter (w : Line) (A : Marker) (k : ℤ) : Prop :=
  ∀ L : ℤ, ∃ a, L ≤ a ∧ A.ends w a ∧ ∀ i, 0 ≤ i → i < k → w (a+i) = 2

theorem LowAfter.step (prev : LowAfter w A k) (v : Actual w B M) (h : HardEnd w A)
    (nn : 0 ≤ k) (small : k ≤ 1) : LowAfter w A (k+1) := by
  classical
  intro L
  have bp := v.bp
  have pos := h.pos
  obtain ⟨N,reg⟩ := v.recurrent_tail (A.len+B+1)
  let T := max L (max N (4*B))
  have tl : L ≤ T := le_max_left _ _
  have tn : N ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have tb : 4*B ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
  have ex : ∃ n : ℕ, (n:ℤ) < B ∧ ∃ a, T ≤ a ∧ A.ends w a ∧
      (∀ i, 0 ≤ i → i < k → w (a+i) = 2) ∧ w (a+k+n) = 2 := by
    obtain ⟨a,lo,hit,low⟩ := prev T
    obtain ⟨b,l,r,two⟩ := v.windows (a+k+B) (by omega) 2 le_rfl (by have := v.top; omega)
    exact ⟨(b-(a+k)).toNat,by omega,a,lo,hit,low,by rwa [show a+k+↑(b-(a+k)).toNat = b by omega]⟩
  let m : ℤ := Nat.find ex
  have defm : m = (Nat.find ex:ℤ) := rfl
  obtain ⟨bound,a,la,ha,low,last⟩ := Nat.find_spec ex
  change w (a+k+m) = 2 at last
  have rep := reg (a+k+m+1) (by omega) (A.len+k+m+1) (by omega)
  obtain ⟨b,lb,e⟩ := rep (2*T+k+m+1)
  let c := b-(k+m+1)
  have ce : c = b-(k+m+1) := rfl
  have copy (i : ℤ) (l : -A.len ≤ i) (r : i ≤ k+m) : w (a+i) = w (c+i) := by
    change Tail w w (a+k+m+1) b (A.len+k+m+1) at e
    have eq := e (i-(k+m+1)) (by omega) (by omega)
    rwa [show a+k+m+1+(i-(k+m+1)) = a+i by omega,
      show b+(i-(k+m+1)) = c+i by omega] at eq
  have mark : A.ends w c := ha.transfer (d:=A.len) (fun _ l r => copy _ l (by omega)) le_rfl
  have lows (i : ℤ) (l : 0 ≤ i) (r : i < k) : w (c+i) = 2 :=
    (copy i (by omega) (by omega)).symm.trans (low i l r)
  have start : w (c+k-1) = 2 := by
    by_cases zero : k = 0
    · rw [zero,add_zero,mark.low h]
    rw [show c+k-1 = c+(k-1) by omega]
    exact lows _ (by omega) (by omega)
  rcases v.after_two (by omega) start with yes|high
  · refine ⟨c,by omega,mark,?_⟩
    intro i l r
    rcases lt_or_eq_of_le (show i ≤ k by omega) with lt|eq
    · exact lows _ l lt
    rwa [eq]
  obtain ⟨p,fit,cu⟩ := v.least (by omega) high
  have := cu.1.1
  have sq := cu.1.square (a:=c) (by omega) (by omega)
  obtain ⟨_,prior⟩ := mark.square h sq
  obtain ⟨u,ul,ur,_,gap,exit⟩ := v.align (by omega) fit cu.1
    ⟨c+k-1,by omega,by omega,start⟩
  have lt : u < c+k+m := by
    by_contra! wrong
    apply gap (c+k+m) (by omega) (by omega)
    rw [add_assoc,← copy _ (by omega) le_rfl,← add_assoc,last]
  have other (i : ℤ) (l : 0 ≤ i) (r : i < k) : w (c-p+i) = 2 := by
    rw [cu.1.2 _ (by omega) (by omega),show c-p+i+p = c+i by omega]
    exact lows i l r
  have := Nat.find_min' ex (m:=(u-(c+k)).toNat)
    ⟨by omega,c-p,by omega,prior,other,by
      rw [show c-p+k+↑(u-(c+k)).toNat = u-p by omega,exit.two]⟩
  omega

theorem Actual.double_follower (v : Actual w B M) (g : HardEnd w A) (r : A.recurs w)
    (L : ℤ) : ∃ a, L ≤ a ∧ A.ends w a ∧ w a = 2 ∧ w (a+1) = 2 := by
  have e : LowAfter w A 0 := by
    intro N
    obtain ⟨b,l,h⟩ := r N
    exact ⟨b,l,h,fun _ l u => by omega⟩
  obtain ⟨a,l,h,f⟩ := ((e.step v g le_rfl (by omega)).step v g (by omega) (by omega)) L
  exact ⟨a,l,h,by simpa using f 0 le_rfl (by omega),f 1 (by omega) (by omega)⟩
end FollowerAtMarker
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

namespace CurlingWords

/- How much of a repeated block is visible at a least continuation -/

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
lemma Coding.extended (h : Coding w A e x)
    (cp : Restored w (e (i+1)) (e (j+1)) d)
    (len : d ≤ e (j+1)-e j) : x i ≠ x j := by
  intro eq
  have low : w (e (j+1)-(e (j+1)-e j+1)) = 2 := by
    rw [show e (j+1)-(e (j+1)-e j+1) = e j-1 by omega]
    exact (h.step j).start.low h.hard
  have := cp.le (h.leading eq) low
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

theorem Slice.doubled (h : Slice w A C a b c) (g : StrongPair w A C)
    (v : Actual w B M) (row : LiveRow w C A S) (repeatC : S.repeats)
    (d : Direct w C A p q) (n : ℤ) :
    ∃ x y, n ≤ x ∧ x < y ∧ y-x = c-b+(q-p) ∧
      UntilEnd w A C (x-(c-b)) x ∧ UntilEnd w A C (y-(c-b)) y ∧
      Change w C A x (y-(c-b)) ∧ Tail w w x y (y-x) := by
  obtain ⟨t,u,_,e⟩ := h.entry g v row repeatC 0
  obtain ⟨i,r⟩ := ready v g.toLivePair
  have eq := e.switched.unique g.toBestPair.flip d
  obtain ⟨l,live⟩ := v.recurrent_tail (t-u)
  obtain ⟨x,y,late,lt,dist,_,atX,atY,jump⟩ := e.twice g r (max n l)
  have same := (e.matching g r atX (live _ (by omega) _ le_rfl)).flip.trans
    (e.matching g r atY (live _ (by omega) _ le_rfl))
  exact ⟨x,y,by omega,lt,by omega,h.piece.1.transfer g.toEndPair atX,
    h.piece.1.transfer g.toEndPair atY,jump,by rwa [dist]⟩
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
lemma nested (v : Tour w A C a b c) (p : Tour w A C x y z)
    (le : b-a ≤ y-x) : Tail w w b y (b-a) := by
  rcases eq_or_lt_of_le le with eq|lt
  · have cp := (v.same p h.best.toBestPair eq).2.tail
    rwa [show a+(b-a) = b by omega,show x+(b-a) = y by omega] at cp
  obtain ⟨t,r,_,s,len,cp⟩ := h.aligned v p lt
  have pref := (s.suffix (flipStrong h.best) h.actual h.ac h.left v.out).2.2
  have := h.best.right.pos
  exact (putTail cp pref.flip len (by omega)).sub (by omega)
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
lemma sharpVia (s : Slice w A C a b c) (v : Tour w A C x y z) (late : L ≤ y)
    (cp : Tail w w b y d) : d < b-a+A.len ∧ d < y-z+C.len := by
  obtain ⟨t,le,o⟩ := v.endLeg h.ready late
  have := sharpSelf s o h.best h.actual h.ca h.right cp
  omega
lemma suffixToTour (p : ReturnTo w A a b) (v : Tour w A C x y z)
    (early : L ≤ a) (late : L ≤ y) (le : b-a ≤ y-x) :
    Tail w w b y (b-a) := by
  rcases h.casesOf p early with ⟨_,s⟩|⟨_,u⟩
  · exact (h.viaLonger s v late).2
  exact h.nested u v le
lemma shortToTour (p : ReturnTo w A a b) (v : Tour w A C x y z)
    (early : L ≤ a) (late : L ≤ y) (lt : b-a < y-x)
    (cp : Tail w w b y d) : d < b-a+A.len ∧ d < y-z+C.len := by
  rcases h.casesOf p early with ⟨_,s⟩|⟨_,u⟩
  · exact h.sharpVia s v late cp
  exact h.sharp u v lt cp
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

theorem Edge.suffix (h : Edge w A C false false t u) (g : StrongPair w A C)
    (v : Actual w B M) (s : LiveRow w C A S) (both : S.repeats)
    (r : Ready w A C L) (hi : L ≤ t) (direct : Direct w C A i j) :
    u-t < j-i+C.len ∧ j-i < u-t+A.len ∧ Tail w w u j (max (u-t) (j-i)) := by
  obtain ⟨c,block⟩ := h.slice g.toLivePair r hi
  exact block.suffix g v s both direct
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
lemma Split.fork (p : Split w t u a c d) (h : Edge w A C b b' t u)
    (k : Edge w A C b s a c) (x : ReturnTo w (tag A C b) t v)
    (y : ReturnTo w (tag A C b) a f) : ForkAt w (tag A C b) t v a f d :=
  ⟨x,y,p.nn,p.bound.trans_le (h.first x),p.before.trans_le (k.first y),p.common,p.high,p.low⟩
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
end BlockRun
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y t u z f : ℤ}
  {i j k : ℕ}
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
variable {w : Line} {A C : Marker} {R S : Row} {B M L t u a b : ℤ}
  {i j m : ℕ} {e : ℕ → ℤ} {x : ℕ → Bool} {y : ℕ → ℕ} {v : Bool}
lemma on_side (h : Both w A C R S B M L) (v : Bool) :
    Both w (tag A C v) (tag C A v) (side R S v) (side S R v) B M L := by
  cases v
  · exact h
  exact h.flip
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
private def Cross (x : ℕ → Bool) (n : ℕ) (y : ℕ → Bool) (m : ℕ) : Prop :=
  ∃ j ≤ m, ∀ k, k ≤ n → k ≤ j → x (n-k) = y (j-k)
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
lemma at_end (r : Chain w A C f y m) (g : EndPair w A C)
    (hi : j ≤ m) (eq : f j = e n) :
    ∀ k, k ≤ n → k ≤ j → x (n-k) = y (j-k) := by
  rcases le_total (size A C e x n) (size A C f y j) with le|le
  · have cp : Tail w w (e n) (f j) (size A C e x n) := by
      rw [eq]
      exact Tail.refl _ _ _
    exact fun k l _ => (h.whole (r.sub hi) g cp le).2 k l
  have cp : Tail w w (f j) (e n) (size A C f y j) := by
    rw [eq]
    exact Tail.refl _ _ _
  exact fun k _ l => (((r.sub hi).whole h g cp le).2 k l).symm
lemma crosses (r : Chain w A C f y m) (g : EndPair w A C)
    (lo : f m-size A C f y m < e n) (hi : e n ≤ f m) :
    ∃ j ≤ m, f j = e n ∧ ∀ k, k ≤ n → k ≤ j → x (n-k) = y (j-k) := by
  unfold size at lo
  obtain ⟨j,le,same,_⟩ := r.cover g (h.hit n le_rfl) (by omega) hi
  exact ⟨j,le,same,h.at_end r g le same⟩
lemma project (r : Chain w A C f y m) (g : EndPair w A C)
    (a : (lift A C e x n).ends w t) (b : (lift A C f y m).ends w u)
    (lo : u-(lift A C f y m).len < t) (hi : t ≤ u) : Cross x n y m := by
  have left := h.copy g a
  have right := r.copy g b
  have top : shift f m u m-size A C (shift f m u) y m < shift e n t n := by
    rw [shift_end,shift_end,shift_size]
    exact lo
  obtain ⟨j,le,_,equal⟩ := left.crosses right g top (by rwa [shift_end,shift_end])
  exact ⟨j,le,equal⟩

theorem incompatible (r : Chain w A C f y m) (g : BestPair w A C)
    (u : Rigid x n) (v : Rigid y m)
    (first_ : (lift A C e x n).recurs w) (last : (lift A C f y m).recurs w)
    (no : ¬ Cross x n y m) (rev : ¬ Cross y m x n) : False := by
  have apart : Apart w (lift A C e x n) (lift A C f y m) := by
    intro a b pa pb
    rcases le_total a b with le|le
    · exact Or.inl (le_of_not_gt (fun lo => no (h.project r g.toEndPair pa pb lo le)))
    exact Or.inr (le_of_not_gt (fun lo => rev (r.project h g.toEndPair pb pa lo le)))
  have le := g.largest _ _ ⟨⟨h.hard_lift g.toEndPair u,r.hard_lift g.toEndPair v,
    apart⟩,first_,last⟩
  change size A C e x n + size A C f y m ≤ A.len+C.len at le
  have := h.long g.toEndPair u
  have := r.long g.toEndPair v
  have := g.left.pos
  have := g.right.pos
  omega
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

theorem Present.must_meet (h : Present w A C x n) (r : Present w A C y m)
    (v : Actual w B M) (g : BestPair w A C) (p : Rigid x n) (q : Rigid y m) :
    Cross x n y m ∨ Cross y m x n := by
  obtain ⟨e,l,left⟩ := h.live g.toLivePair v
  obtain ⟨f,s,right⟩ := r.live g.toLivePair v
  by_contra! bad
  exact l.incompatible s g p q left right bad.1 bad.2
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
lemma more (atA : A.ends w a) (atB : A.ends w b) (l : L ≤ a) (r : L ≤ b) :
    Tail w w a b (A.len+1) := by
  intro t lo hi
  rcases eq_or_lt_of_le lo with eq | lt
  · rw [show a+t = a-A.len-1 by omega,show b+t = b-A.len-1 by omega]
    exact (h.prior atA l).trans (h.prior atB r).symm
  exact atA.same atB t (by omega) hi
lemma atLeast (atA : A.ends w a) (atB : A.ends w b) (l : L ≤ a) (r : L ≤ b)
    (v : Restored w a b d) : A.len < d := by
  have := v.le (h.more atA atB l r)
    (by rw [show b-(A.len+1) = b-A.len-1 by omega]; exact h.prior atB r)
  omega
lemma matching (s : ReturnTo w A a b) (p : ReturnTo w A x y) (l : L ≤ a)
    (r : L ≤ x) (len : b-a = y-x) (v : Restored w b y d) :
    y-x+A.len < d := by
  have cp := ((h.same s p l r).mp len).2.tail
  rw [show a+(b-a) = b by omega,show x+(b-a) = y by omega] at cp
  have full := putTail cp (h.more s.start p.start l r) len le_rfl
  have := v.le full (by
    rw [show y-(b-a+(A.len+1)) = x-A.len-1 by omega]
    exact h.prior p.start r)
  omega
end Both

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma locateA (hit : A.ends w a) (late : e i ≤ a) : ∃ j, i ≤ j ∧ e j = a := by
  obtain ⟨n,le⟩ := h.beyond a
  obtain ⟨j,_,eq⟩ := h.cover hit ((h.strict.monotone (Nat.zero_le i)).trans late) le
  exact ⟨j,h.strict.le_iff_le.mp (by rwa [eq]),eq⟩
lemma atReturn (p : ReturnTo w A a b) (late : e i ≤ a) :
    ∃ j, i ≤ j ∧ e j = a ∧ e (j+1) = b := by
  obtain ⟨j,le,eq⟩ := h.locateA p.start late
  have v := (h.step j).toNextEnd
  rw [eq] at v
  exact ⟨j,le,eq,v.unique p.toNextEnd⟩
lemma supplied (p : ReturnTo w A a b) (late : L ≤ a) :
    Present (spanLabel e) (b-a).toNat := by
  intro N
  have size := h.bounds p late
  have := p.later
  have := h.best.oftenA.short h.actual.toHistory h.best.left
  have := h.actual.bp
  obtain ⟨t,l,cp⟩ := h.live b (by omega) (b-a+A.len) (by omega) (e N+(b-a))
  obtain ⟨j,le,eq,eq'⟩ := h.atReturn (i := N) (returnCopy p cp) (by omega)
  refine ⟨j,le,?_⟩
  unfold spanLabel
  rw [eq,eq']
  omega
lemma present (i : ℕ) : Present (spanLabel e) (spanLabel e i) :=
  h.supplied (h.step i) (h.late i)
lemma starts22 : ∃ i, w (e i) = 2 ∧ w (e i+1) = 2 := by
  obtain ⟨a,late,hit,u,v⟩ := h.actual.double_follower h.best.left h.best.oftenA (e 0)
  obtain ⟨i,_,eq⟩ := h.locateA hit late
  exact ⟨i,by rwa [eq],by rwa [eq]⟩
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
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t l p s f : ℤ} {e : ℕ → ℤ} {i j q r n : ℕ}
lemma moveEnd (cp : Block w w a x s) (hit : C.ends w t)
    (lo : a ≤ t-C.len) (hi : t ≤ a+s) : C.ends w (x+(t-a)) := by
  intro k lk hk
  rw [hit _ lk hk,show t+k = a+(t-a+k) by omega,show x+(t-a)+k = x+(t-a+k) by omega]
  exact cp _ (by omega) (by omega)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma basic : B ≤ e 0 := by
  have := h.actual.bp
  have := h.base
  have := h.initial
  omega
lemma numeric : spanLabel e i < spanLabel e j ↔
    e (i+1)-e i < e (j+1)-e j := by
  have := (h.step i).later
  have := (h.step j).later
  unfold spanLabel
  omega
lemma lt_count (z : 0 < counts w C e i) (lt : spanLabel e i < spanLabel e j) :
    counts w C e i < counts w C e j := by
  rcases Nat.eq_zero_or_pos (counts w C e j) with eq|gt
  · exact (lt.not_ge (h.self_short eq z).le).elim
  exact lt_of_not_ge (fun le => lt.not_ge ((h.label_le gt z).mpr le))
lemma larger_source (z : 0 < counts w C e j)
    (v : Restored w (e (i+1)) (e (j+1)) d)
    (full : e (j+1)-e j ≤ d) (clipped : d < e (j+1)-e j+A.len) :
    counts w C e j < counts w C e i := by
  apply h.lt_count z
  rcases lt_trichotomy (spanLabel e i) (spanLabel e j) with lt|eq|gt
  · obtain ⟨c,tour⟩ := h.positive z
    have size := (h.numeric.mp lt)
    have := h.shortToTour (h.step i) tour (h.late i) (h.late (j+1)) size v.copy
    have := (tour.len h.best.toEndPair).1
    omega
  · have len := ((h.literal.code _ _).mp eq).1
    have := h.matching (h.step i) (h.step j) (h.late i) (h.late j) len v
    omega
  exact gt
lemma later_split (v : Tour w A C (e i) (e (i+1)) c)
    (last : Direct w C A t (e (i+1))) (start : c ≤ t)
    (fo : ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) s)
    (far : t ≤ e i+s) : counts w C e i < counts w C e j := by
  have size := (v.len h.best.toEndPair).1
  have hit := moveEnd fo.common.flip last.fromA (by omega) far
  have room := fo.bound
  have := v.out.later
  have := h.late j
  have lim := last.distance h.best.toBestPair h.ready (by omega) hit
    (h.step j).hit (by omega)
  have ne := h.literal.different fo
  apply h.lt_count (tour_pos v)
  unfold spanLabel at ne ⊢
  omega
lemma partial_target (v : F3Trace.Window w A e n l p s f B q 1)
    (z : 0 < counts w C e (n-q)) : counts w C e (n-q) < counts w C e n := by
  obtain ⟨c,u⟩ := h.positive z
  obtain ⟨t,le,o⟩ := u.endLeg h.ready (h.late _)
  have lim := o.toChange.toUntilEnd.room h.best.toEndPair.flip
  have cut : f < e n-p+s+A.len := (v.clip.resolve_left (by omega)).2
  rw [v.next,← v.back] at cut
  exact h.later_split u o le v.fork (by omega)
lemma partial_one (v : F3Trace.Window w A e (i+2) l p s f B 1 1)
    (z : 0 < counts w C e (i+1)) : counts w C e (i+1) < counts w C e i := by
  have cp := v.restoreOne h.actual h.basic rfl rfl
  have eq := v.back
  have end_ := v.next
  rw [show i+2-1 = i+1 by omega] at cp eq end_
  have cut : f < e (i+2)-p+s+A.len := (v.clip.resolve_left (by omega)).2
  have := v.pay.inside
  have : e (i+2) = e (i+1+1) := rfl
  apply h.larger_source z cp <;> omega
lemma partial_many (v : F3Trace.Window w A e n l p s f B q 1)
    (big : 2 ≤ q) (z : 0 < counts w C e (n-q+1)) :
    counts w C e (n-q+1) < counts w C e (n+1-3*q) := by
  have cp := v.restoreP h.actual h.basic rfl big
  have := v.fits
  rw [show n+2-3*q = n+1-3*q+1 by omega] at cp
  have cut : f < e n-p+s+A.len := (v.clip.resolve_left (by omega)).2
  have := v.pay.fork.before
  have := v.next
  have : e (n-q+2) = e (n-q+1+1) := rfl
  apply h.larger_source z cp <;> omega
end Stream
end Alternating

namespace F3Trace
open CurlingWords
variable {w : Line} {A : Marker} {e : ℕ → ℤ} {D price y : ℕ → ℕ}
  {B M l p s f : ℤ} {i k n t a q r : ℕ}

private structure Bid (w : Line) (A : Marker) (e : ℕ → ℤ) (D y : ℕ → ℕ)
    (a t i : ℕ) (l p s f B : ℤ) (q r : ℕ) : Prop where
  agree : ∀ j ≤ t, D (a+j) = y j
  initial : ForkAt w A (e (a+t)) (e (a+t+1)) (e i) (e (i+1)) l
  win : Window w A e (a+t) l p s f B q r
  width : 2*q ≤ t+r
namespace Ranked
variable (h : Ranked w A e D price)
include h
lemma affordable (v : Window w A e (a+t) l p s f B q r)
    (walk : ∀ j ≤ t, D (a+j) = y j)
    (settled : ∀ j, k ≤ j → Often D (fun i => D (j+i)) (t+1))
    (large : 2*(k+t+1) ≤ a) (best : Cheapest D price y t) : 2*q ≤ t+r := by
  by_contra! bad
  have rle := v.small
  have fit := v.fits
  have le : k ≤ a-q := by omega
  have other := (settled _ le).next (i := t) (by omega)
  have same (i : ℕ) (lt : i < t) : D (a-q+i) = y i := by
    have cp := v.matched (i := a-q+i) (by omega) (by omega)
    have eq := (h.code _ _).mpr cp
    rw [show a-q+i+q = a+i by omega] at eq
    exact eq.trans (walk i lt.le)
  have cheap : price (y t) ≤ price (D (a-q+t)) := best _ (other.change same)
  have strict := (h.lower _ _).mpr ⟨s,v.fork⟩
  rw [show a+t-q = a-q+t by omega, walk t le_rfl] at strict
  exact strict.not_ge cheap

theorem bid (finite : FiniteLetters D) (off : Offers w A e B n)
    (live : Often D y (t+1)) (best : Cheapest D price y t)
    (cheap : price (D i) < price (y t)) (N : ℕ) :
    ∃ a l p s f q r, N ≤ a ∧ Bid w A e D y a t i l p s f B q r := by
  obtain ⟨k,settled⟩ := finite.settled (t+1)
  obtain ⟨a,large,copy⟩ := live (max (max N n) (2*(k+t+1)))
  have walk (j : ℕ) (le : j ≤ t) := copy j (by omega)
  obtain ⟨l,init⟩ := (h.lower i (a+t)).mp (by rwa [walk t le_rfl])
  obtain ⟨p,s,f,q,r,v⟩ := off (a+t) (by omega) _ _ init
  exact ⟨a,l,p,s,f,q,r,by omega,walk,init,v,h.affordable v walk settled (by omega) best⟩
end Ranked

namespace Bid
variable (u : Bid w A e D y a t i l p s f B q r)
include u
lemma positive : 0 < q := u.win.pos
lemma tag : r ≤ 1 := u.win.small
lemma copies (h : Coding w A e D) (lo : t+1+r ≤ k+3*q) (hi : k+q < t) :
    y k = y (k+q) := by
  rw [← u.agree k (by omega), ← u.agree (k+q) (by omega), ← Nat.add_assoc]
  exact (h.code _ _).mpr (u.win.matched (by omega) (by omega))
lemma le : q ≤ t := by
  have := u.tag
  have := u.width
  omega
lemma comparator (h : Ranked w A e D price) : price (y (t-q)) < price (y t) := by
  have less := (h.lower _ _).mpr ⟨s,u.win.fork⟩
  have := u.le
  rw [show a+t-q = a+(t-q) by omega, u.agree (t-q) (by omega),
    u.agree t le_rfl] at less
  exact less
lemma sourceC (act : Actual w B M) (base : B ≤ e 0) (c : r = 0) (fit : 3*q ≤ t) :
    Restored w (e (a+(t-3*q)+1)) (e (a+t-q+1))
      (e (a+t-q+1)-e (a+t-q)-s) :=
  u.win.completeFrom act base c (by omega)
end Bid
end F3Trace

namespace Alternating
open F1Rows F3Trace CurlingWords
private def Names (w : Line) (C : Marker) (e : ℕ → ℤ) (Q : ℕ → ℕ) : Prop :=
  ∀ i, 0 < counts w C e i → spanLabel e i = Q (counts w C e i)

private structure Book (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H : ℕ) : Prop extends Stream w A C R S B M L e where
  rank : Ranked w A e (spanLabel e) price
  names : Names w C e Q
  prefers : ∀ i j, 0 < counts w C e i → counts w C e j = 0 →
    price (spanLabel e i) < price (spanLabel e j)
  pos : 0 < H
  valid : H ≤ cap w C S
  minimum : ∀ i, price (Q H) ≤ price (spanLabel e i)
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d : ℤ}
  {e : ℕ → ℤ} {price Q y : Seq} {i j k n H t : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma nameable : ∃ Q, Names w C e Q := by
  classical
  have ex : ∀ n, ∃ u, ∀ i, 0 < n → counts w C e i = n → spanLabel e i = u := by
    intro n
    by_cases ok : 0 < n ∧ n ≤ cap w C S
    · obtain ⟨j,_,eq⟩ := h.realize ok.1 ok.2 0
      have hj : 0 < counts w C e j := by omega
      refine ⟨spanLabel e j,?_⟩
      intro i pos hit
      have hi : 0 < counts w C e i := by omega
      exact le_antisymm ((h.label_le hi hj).mpr (by omega))
        ((h.label_le hj hi).mpr (by omega))
    refine ⟨0,?_⟩
    intro i pos hit
    exact (ok ⟨pos,hit ▸ h.count_bound i⟩).elim
  choose Q hQ using ex
  exact ⟨Q,fun i hi => hQ _ i hi rfl⟩
lemma selfExists (N : ℕ) : ∃ i, N ≤ i ∧ counts w C e i = 0 := by
  obtain ⟨a,late,atA⟩ := h.best.oftenA (e N)
  obtain ⟨c,l,atC⟩ := h.best.oftenC a
  obtain ⟨f,v,eq⟩ := h.toBoth.flip.stream atC ((h.late N).trans (late.trans l))
  obtain ⟨j,_,two⟩ := v.realize (n := 2) (by omega) h.toBoth.flip.cap_two 0
  obtain ⟨x,tour⟩ := v.positive (i := j) (by omega)
  have dep : depth w A x (f (j+1)) = 2 := (tour_tally tour).symm.trans two
  obtain ⟨b,sl⟩ := split_depth h.best.toLivePair.flip tour.back (by omega)
  have r : ReturnTo w A x b := ⟨sl.next,sl.span.1.fromA⟩
  have := v.strict.monotone (Nat.zero_le j)
  have := tour.out.later
  obtain ⟨i,le,fi,gi⟩ := h.atReturn (i := N) r (by omega)
  exact ⟨i,le,by unfold counts; rw [fi,gi]; exact slice_tally sl⟩
lemma available : ∃ N, Offers w A e B N :=
  h.toTrace.offers h.actual h.best.left (h.base.trans h.initial)
end Stream

namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma atCount (eq : counts w C e i = n) (pos : 0 < n) : spanLabel e i = Q n := by
  rw [h.names i (by omega),eq]
lemma counted (pos : 0 < n) (le : n ≤ cap w C S) :
    Present (spanLabel e) (Q n) := by
  intro N
  obtain ⟨i,hi,eq⟩ := h.realize pos le N
  exact ⟨i,hi,h.atCount eq pos⟩
lemma identifies (pos : 0 < n) (le : n ≤ cap w C S) (eq : spanLabel e i = Q n) :
    counts w C e i = n := by
  obtain ⟨j,_,f⟩ := h.realize pos le 0
  exact (h.count_unique (eq.trans (h.atCount f pos).symm)).trans f
lemma order (pi : 0 < i) (ij : i < j) (lim : j ≤ cap w C S) : Q i < Q j := by
  obtain ⟨a,_,x⟩ := h.realize pi (ij.le.trans lim) 0
  obtain ⟨b,_,y⟩ := h.realize (pi.trans ij) lim 0
  rw [← h.atCount x pi, ← h.atCount y (pi.trans ij)]
  exact lt_of_not_ge (fun le => by
    have := (h.label_le (i := b) (j := a) (by omega) (by omega)).mp le
    omega)
lemma head : Present (spanLabel e) (Q H) :=
  h.counted h.pos h.valid
lemma higher (ne : spanLabel e i ≠ Q H) : price (Q H) < price (spanLabel e i) := by
  obtain ⟨j,_,eq⟩ := h.head 0
  refine lt_of_le_of_ne (h.minimum i) ?_
  intro tie
  rw [← eq] at tie
  exact ne ((h.rank.separates i j tie.symm).trans eq)
lemma winner (eq : spanLabel e i = Q H) : counts w C e i = H :=
  h.identifies h.pos h.valid eq
lemma first22 (eq : spanLabel e i = Q H) : w (e i) = 2 ∧ w (e i+1) = 2 := by
  obtain ⟨j,x,y⟩ := h.starts22
  have := h.best.toLivePair.nontrivial
  have := (h.step i).span h.best.left
  have hp := (h.step j).span h.best.left
  by_cases tie : spanLabel e j = Q H
  · have cp := ((h.literal.code i j).mp (eq.trans tie.symm)).2
    exact ⟨by simpa only [add_zero,x] using cp 0 le_rfl (by omega),
      (cp 1 (by omega) (by omega)).trans y⟩
  obtain ⟨s,f⟩ := (h.rank.lower i j).mp (by rw [eq]; exact h.higher tie)
  have nonneg := f.nn
  have high := f.high
  have big : 1 < s := by
    by_contra! le
    rcases eq_or_lt_of_le le with one|zero
    · rw [one,y] at high
      omega
    rw [show s = 0 by omega, add_zero,x] at high
    omega
  exact ⟨by simpa only [add_zero,x] using (f.common 0 le_rfl (by omega)).symm,
    (f.common 1 (by omega) big).symm.trans y⟩
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d : ℤ}
  {e : ℕ → ℤ} {price Q y D : Seq} {i j k n H J t : ℕ}

private structure Greatest (D price : Seq) (J : ℕ) : Prop where
  live : Present D J
  peak : ∀ i, price (D i) ≤ price J
lemma singleton (v : Present D J) : Often D (fun _ => J) 1 := by
  intro N
  obtain ⟨a,late,hit⟩ := v N
  exact ⟨a,late,fun i hi => by rw [show i = 0 by omega,Nat.add_zero]; exact hit⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma final_step (self : counts w C e i = 0) (after_ : 0 < counts w C e (i+1)) :
    ∃ c, Slice w A C (e i) (e (i+1)) c ∧ Direct w A C (e (i+1)) c := by
  obtain ⟨c,s⟩ := h.zero self
  obtain ⟨d,p⟩ := h.positive after_
  have eq := s.piece.1.toNextEnd.unique p.out.toChange.toUntilEnd.toNextEnd
  subst d
  exact ⟨c,s,p.out⟩
lemma final_eq (self : counts w C e i = 0) (after_ : 0 < counts w C e (i+1))
    (self' : counts w C e j = 0) (after' : 0 < counts w C e (j+1)) :
    spanLabel e i = spanLabel e j := by
  obtain ⟨c,s,u⟩ := h.final_step self after_
  obtain ⟨d,p,v⟩ := h.final_step self' after'
  have len := u.unique h.best.toBestPair v
  have eq : depth w A (e i) c = depth w A (e j) d := by
    rw [depth_step s, depth_step p,depth_one u h.best.toEndPair.flip,
        depth_one v h.best.toEndPair.flip]
  have := (depth_eq h.best.toBestPair.flip s.span p.span).mp eq
  unfold spanLabel
  omega
end Stream

namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h

theorem greatest : ∃ J, Greatest (spanLabel e) price J := by
  classical
  obtain ⟨b,ub⟩ := h.finite
  let capP := (Finset.range b).sup price
  have bound (i : ℕ) : price (spanLabel e i) ≤ capP :=
    Finset.le_sup (f := price) (Finset.mem_range.mpr (ub i))
  have ex : ∃ n, ∃ i, price (spanLabel e i) + n = capP :=
    ⟨capP-price (spanLabel e 0),0,by have := bound 0; omega⟩
  obtain ⟨i,eq⟩ := Nat.find_spec ex
  refine ⟨_,h.present i,?_⟩
  intro j
  have := bound j
  have := Nat.find_min' ex (m := capP-price (spanLabel e j)) ⟨j,by omega⟩
  omega
lemma isSelf (g : Greatest (spanLabel e) price J) (eq : spanLabel e i = J) :
    counts w C e i = 0 := by
  by_contra! ne
  obtain ⟨j,_,zero⟩ := h.selfExists 0
  have lt := h.prefers i j (by omega) zero
  rw [eq] at lt
  exact lt.not_ge (g.peak j)
lemma bid (live : Often (spanLabel e) y (t+1))
    (cheap : Cheapest (spanLabel e) price y t) (ne : y t ≠ Q H) (N : ℕ) :
    ∃ a i l p s f q r, N ≤ a ∧ spanLabel e i = Q H ∧
      Bid w A e (spanLabel e) y a t i l p s f B q r := by
  obtain ⟨j,_,target⟩ := live.present (i := t) (by omega) 0
  obtain ⟨i,_,low⟩ := h.head 0
  have strict : price (spanLabel e i) < price (y t) := by
    rw [low,← target]
    exact h.higher (by rwa [target])
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,l,p,s,f,q,r,le,v⟩ := h.rank.bid h.finite off live cheap strict N
  exact ⟨a,i,l,p,s,f,q,r,le,low,v⟩
lemma rise (live : Often (spanLabel e) y 2)
    (cheap : Cheapest (spanLabel e) price y 1) (ne : y 1 ≠ Q H) :
    price (y 0) < price (y 1) := by
  obtain ⟨_,_,_,_,_,_,q,r,_,_,v⟩ := h.bid live cheap ne 0
  have := v.positive
  have := v.le
  have := v.comparator h.rank
  rwa [show 1-q = 0 by omega] at this
lemma first_pair (g : Greatest (spanLabel e) price J) : Pair (spanLabel e) J (Q H) := by
  obtain ⟨y,v,agree,cheap⟩ := (singleton g.live).extend h.finite price
  have x : y 0 = J := agree 0 (by omega)
  have win : y 1 = Q H := by
    by_contra ne
    have u := h.rise v cheap ne
    obtain ⟨i,_,eq⟩ := v.present (i := 1) (by omega) 0
    rw [x,← eq] at u
    exact u.not_ge (g.peak i)
  have p := v.pair (i := 0) (by omega)
  change Pair (spanLabel e) (y 0) (y 1) at p
  rwa [x,win] at p
lemma lastSelf (g : Greatest (spanLabel e) price J) (self : counts w C e i = 0)
    (after_ : 0 < counts w C e (i+1)) : spanLabel e i = J := by
  obtain ⟨j,_,eq,u⟩ := h.first_pair g 0
  have hj := h.winner u
  exact (h.final_eq self after_ (h.isSelf g eq) (by rw [hj]; exact h.pos)).trans eq
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L l p s f : ℤ}
  {e : ℕ → ℤ} {price Q y D : Seq} {i j a q r H J X W Y : ℕ}
private def pairSeq (X W : ℕ) : Seq := fun n => if n = 0 then X else W
lemma often_pair (u : Pair D X W) : Often D (pairSeq X W) 2 := by
  intro N
  obtain ⟨a,late,x,z⟩ := u N
  refine ⟨a,late,?_⟩
  intro i hi
  rcases Nat.eq_zero_or_pos i with eq|gt
  · subst i
    exact x
  rw [show i = 1 by omega]
  exact z

private structure Turn (D price : Seq) (X W Y : ℕ) : Prop where
  word : Four D X W W Y
  least : ∀ v, Four D X W W v → price Y ≤ price v

private structure Exit (w : Line) (A : Marker) (e : ℕ → ℤ) (X W Y a : ℕ) (s : ℤ) : Prop where
  begin_ : spanLabel e a = X
  one : spanLabel e (a+1) = W
  two : spanLabel e (a+2) = W
  next : spanLabel e (a+3) = Y
  fork : ForkAt w A (e (a+3)) (e (a+4)) (e (a+2)) (e (a+3)) s
  restore : Restored w (e (a+1)) (e (a+3)) (e (a+3)-e (a+2)-s)
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma prefer_short (live : Often (spanLabel e) y 3)
    (cheap : Cheapest (spanLabel e) price y 2) (short : y 0 < Q H) (eq : y 1 = Q H) :
    y 2 = Q H := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,q,r,_,_,v⟩ := h.bid live cheap ne 0
  have := v.width
  have := v.positive
  have := v.tag
  have one : q = 1 := by omega
  subst q
  rcases v.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have := v.copies h.literal (k := 0) (by omega) (by omega)
    exact short.ne (this.trans eq)
  have high := h.winner ((v.agree 1 (by omega)).trans eq)
  have low : spanLabel e a < spanLabel e (a+1) := by
    have t := v.agree 0 (by omega)
    rw [Nat.add_zero] at t
    rwa [t,v.agree 1 (by omega),eq]
  have bigger := h.partial_one v.win (by rw [high]; exact h.pos)
  have := h.pos
  exact low.not_ge ((h.label_le (i := a+1) (j := a) (by omega)
    (by omega)).mpr bigger.le)
lemma double (short : X < Q H) (pair : Pair (spanLabel e) X (Q H)) :
    Often (spanLabel e) (pairSeq X (Q H)) 3 := by
  obtain ⟨y,v,eq,least⟩ := (often_pair pair).extend h.finite price
  have next := h.prefer_short v least (by rw [eq 0 (by omega)]; exact short)
    (eq 1 (by omega))
  apply v.change
  intro i hi
  rcases lt_or_ge i 2 with lt|ge
  · exact eq _ lt
  rw [show i = 2 by omega]
  exact next
lemma notTriple (word : Four (spanLabel e) X W W Y) : Y ≠ W := by
  intro eq
  obtain ⟨a,_,_,x,y,z⟩ := word 0
  apply h.literal.noCube h.actual h.basic (a+1) 1 (by omega)
  intro t lt
  rcases Nat.eq_zero_or_pos t with zero|pos
  · subst t
    exact x.trans y.symm
  rw [show t = 1 by omega]
  exact y.trans (z.trans eq).symm
omit h in
lemma turn (live : Often (spanLabel e) y 4) (cheap : Cheapest (spanLabel e) price y 3)
    (x : y 0 = X) (u : y 1 = W) (v : y 2 = W) : Turn (spanLabel e) price X W (y 3) := by
  constructor
  · intro N
    obtain ⟨a,le,eq⟩ := live N
    exact ⟨a,le,(eq 0 (by omega)).trans x,(eq 1 (by omega)).trans u,
      (eq 2 (by omega)).trans v,eq 3 (by omega)⟩
  intro c p
  apply cheap
  intro N
  obtain ⟨a,le,f,g,r,s⟩ := p N
  refine ⟨a,le,?_,s⟩
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · exact f.trans x.symm
  · exact g.trans u.symm
  · exact r.trans v.symm
lemma forced_exit (live : Often (spanLabel e) y 4)
    (cheap : Cheapest (spanLabel e) price y 3) (short : y 0 < Q H)
    (u : y 1 = Q H) (v : y 2 = Q H) (N : ℕ) :
    ∃ a s, N ≤ a ∧ Exit w A e (y 0) (Q H) (y 3) a s := by
  have ne := h.notTriple (turn live cheap rfl u v).word
  obtain ⟨a,i,l,p,s,f,q,r,le,_,d⟩ := h.bid live cheap ne N
  have := d.width
  have := d.tag
  have := d.positive
  have one : q = 1 := by
    by_contra! bad
    have eq := d.copies h.literal (k := 0) (by omega) (by omega)
    rw [show 0+q = 2 by omega,v] at eq
    exact short.ne eq
  subst q
  have x := (d.agree 1 (by omega)).trans u
  have z := (d.agree 2 (by omega)).trans v
  have zero : r = 0 := by
    by_contra! bad
    have rr : r = 1 := by omega
    subst r
    have lo := h.winner x
    have hi := h.winner z
    have := h.partial_one (i := a+1) d.win (by rw [hi]; exact h.pos)
    exact this.not_ge (hi.trans lo.symm).ge
  have cp := d.sourceC h.actual h.basic zero (by omega)
  have fo := d.win.fork
  rw [show a+3-1 = a+2 by omega] at fo cp
  exact ⟨a,s,le,d.agree 0 (by omega),x,z,d.agree 3 (by omega),fo,cp⟩
lemma after_short (short : X < Q H) (pair : Pair (spanLabel e) X (Q H)) :
    ∃ Y, Turn (spanLabel e) price X (Q H) Y ∧
      ∀ N, ∃ a s, N ≤ a ∧ Exit w A e X (Q H) Y a s := by
  obtain ⟨y,v,eq,cheap⟩ := (h.double short pair).extend h.finite price
  have first : y 0 = X := eq 0 (by omega)
  have one : y 1 = Q H := eq 1 (by omega)
  have two : y 2 = Q H := eq 2 (by omega)
  refine ⟨y 3,turn v cheap first one two,?_⟩
  rw [← first]
  exact h.forced_exit v cheap (by rwa [first]) one two
lemma first_exit (g : Greatest (spanLabel e) price J) :
    ∃ Y, Turn (spanLabel e) price J (Q H) Y ∧
      ∀ N, ∃ a s, N ≤ a ∧ Exit w A e J (Q H) Y a s := by
  have pair := h.first_pair g
  obtain ⟨a,_,x,y⟩ := pair 0
  have hi := h.winner y
  have lt := h.self_short (h.isSelf g x) (j := a+1) (by rw [hi]; exact h.pos)
  rw [x,y] at lt
  exact h.after_short lt pair
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y t s : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j n H J Y : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma last_lag (g : Greatest (spanLabel e) price J) (u : Exit w A e J (Q H) Y i s)
    (last : Direct w C A t (e (i+3))) :
    t-C.len < e (i+2)+s ∧ e (i+2)+s < e (i+3)-A.len := by
  obtain ⟨c,p⟩ := h.zero (h.isSelf g u.begin_)
  have lim := sharpSelf p last h.best h.actual h.ca h.right u.restore.copy
  have := h.atLeast (h.step i).hit (h.step (i+2)).hit
    (h.late (i+1)) (h.late (i+3)) u.restore
  omega
end Book
end Alternating

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {x : ℕ → Bool}
  {e : ℕ → ℤ} {B M L N : ℤ} {i j k a b z : ℕ}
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
lemma run_tail (p : RunAt w A C e i n) (le : k ≤ n) :
    RunAt w A C e (i+k) (n-k) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    have v := ih (by omega)
    rw [show n-k = n-(k+1)+1 by omega] at v
    exact (h.run_step.mp v).2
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
lemma run_again (p : RunAt w A C e i n) (N : ℕ) :
    ∃ j, N ≤ j ∧ RunAt w A C e j n := by
  obtain ⟨c,u,dep⟩ := p
  obtain ⟨d,late,cp⟩ := u.2 (e N+(c-e i))
  have v := u.1.transfer h.best.toEndPair cp
  obtain ⟨j,le,eq⟩ := h.locateA (i := N) v.fromA (by omega)
  have := u.1.later
  have := h.late N
  have s := h.ready.ac (by omega) v
  rw [← eq] at s
  exact ⟨j,le,d,s,((depth_eq h.best.toBestPair.flip s u).mpr (by omega)).trans dep⟩
lemma repeat_self (z : ∀ j, j < n → counts w C e (i+j) = 0) :
    Often (spanLabel e) (fun j => spanLabel e (i+j)) n := by
  obtain ⟨m,end_⟩ := h.run (i+n)
  have x := h.run_full z end_
  intro N
  obtain ⟨a,le,y⟩ := h.run_again x N
  refine ⟨a,le,?_⟩
  intro j lt
  have u := h.run_tail y (k := j) (by omega)
  have v := h.run_tail x (k := j) (by omega)
  rw [show m+n-j = m+n-j-1+1 by omega] at u v
  exact h.run_label u v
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

theorem extended (abc : Three w C A (cap w C S) (cap w A R) H)
    (hp : 0 < H) (high : H < k) (size : 2 ≤ d)
    (live : ∀ N, ∃ i, N ≤ i ∧ counts w C e i = cap w C S ∧
      0 < counts w C e (i+1) ∧ counts w C e (i+d) = k ∧
      ∀ j, 0 < j → j < d → counts w C e (i+j) ≤ H) : k = cap w C S := by
  have := h.cap_two
  obtain ⟨D,v⟩ := h.high_mark (k := cap w C S) (by omega) le_rfl
  obtain ⟨j,p,zero⟩ := h.reference_valley v abc hp
  obtain ⟨N,stable⟩ := h.live_segment D d
  obtain ⟨i,late,head,next,stop,low⟩ := live N
  have le := h.count_bound (i+d)
  by_contra ne
  have q : Valley w C D e (i+1) d k := by
    refine ⟨size,stable _ (by omega),(v.level i).mpr head.ge,?_,?_⟩
    · rwa [show i+1+(d-1) = i+d by omega]
    intro r small
    rw [Nat.add_assoc]
    exact (low _ (by omega) (by omega)).trans_lt high
  have := h.valley_agree v q p (by omega) (by omega) hp (by omega)
  omega
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y z t : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j H : ℕ}

/- At least one direction must prefer a switch -/

lemma direct_copy (g : BestPair w A C) (u : Direct w A C a c) (v : Direct w A C x z) :
    Block w w a x (c-a) := by
  have eq := u.unique g v
  have cp := (g.chain u.span v.span eq.le).sub
    (show c-a ≤ c-a+A.len by have := g.left.pos; omega)
  apply Tail.block
  rwa [show a+(c-a) = c by omega,show x+(c-a) = z by omega]
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma first_after : ∃ i c, Tour w A C (e i) (e (i+1)) c ∧ w c = 2 := by
  obtain ⟨t,late,atT,low,_⟩ := h.actual.double_follower h.best.right h.best.oftenC L
  obtain ⟨a,next⟩ := h.best.oftenA.next t
  have u := h.ready.ca (late.trans next.later.le)
    (show UntilEnd w C A t a from ⟨next,atT⟩)
  obtain ⟨i,_,eq⟩ := h.realize (depth_pos u) (h.upper u) 0
  have pos := depth_pos u
  obtain ⟨c,v⟩ := h.positive (i := i) (by omega)
  have len := (depth_eq h.best.toBestPair v.back u).mp ((tour_tally v).symm.trans eq)
  have cp := h.best.toBestPair.flip.chain v.back u len.le
  have := v.back.1.later
  have := h.best.right.pos
  have same := cp (c-e (i+1)) (by omega) (by omega)
  rw [show e (i+1)+(c-e (i+1)) = c by omega,
    show a+(c-e (i+1)) = t by omega] at same
  exact ⟨i,c,v,same.trans low⟩
lemma same_first (u : Tour w A C (e i) (e (i+1)) c)
    (v : Tour w A C (e j) (e (j+1)) d) : w (e i) = w (e j) := by
  have := u.out.later
  simpa only [add_zero] using
    (direct_copy h.best.toBestPair u.out v.out) 0 le_rfl (by omega)
end Stream

namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma lowTour (pos : 0 < counts w C e i) : w (e i) = 2 := by
  obtain ⟨j,_,eq⟩ := h.head 0
  have high := h.winner eq
  obtain ⟨c,u⟩ := h.positive pos
  obtain ⟨d,v⟩ := h.positive (i := j) (by rw [high]; exact h.pos)
  exact (h.same_first u v).trans (h.first22 eq).1
lemma lowFirst (eq : spanLabel e i = Q H)
    (u : Tour w A C (e i) (e (i+1)) c) : w c = 2 := by
  obtain ⟨j,d,v,low⟩ := h.first_after
  have := h.base
  have := h.late i
  have := h.actual.bp
  have := u.out.later
  rcases h.actual.after_two (i := c) (by omega) (u.out.hit.low h.best.right) with ok|hi
  · exact ok
  have len := u.out.unique h.best.toBestPair v.out
  have := u.back.1.later
  have := v.back.1.later
  have fork : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) (c-e i) :=
    ⟨h.step i,h.step j,by omega,by omega,by omega,
      direct_copy h.best.toBestPair u.out v.out,
      by rwa [show e i+(c-e i) = c by omega],by rwa [show e j+(c-e i) = d by omega]⟩
  have lt := (h.rank.lower j i).mpr ⟨_,fork⟩
  rw [eq] at lt
  exact (lt.not_ge (h.minimum j)).elim
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {e : ℕ → ℤ} {price Q y : Seq} {i j k n m H J t : ℕ}

private structure FinalCopy (w : Line) (A C : Marker) (e : ℕ → ℤ) (i n a : ℕ) : Prop where
  run : RunAt w A C e a (n+1)
  copy : ∀ r, r ≤ n → spanLabel e (a+r) = spanLabel e (i+r)

private structure Rise (w : Line) (A C : Marker) (e : ℕ → ℤ) (price : Seq) (J i n : ℕ) : Prop where
  self : ∀ k, k ≤ n → counts w C e (i+k) = 0
  last : spanLabel e (i+n) = J
  inc : ∀ k, k < n → price (spanLabel e (i+k)) < price (spanLabel e (i+k+1))
  suffix : ∃ a, FinalCopy w A C e i n a
lemma Rise.lt (v : Rise w A C e price J i n) (pos : 0 < k) (le : k ≤ n) :
    price (spanLabel e i) < price (spanLabel e (i+k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have next := v.inc k (by omega)
    rcases Nat.eq_zero_or_pos k with eq|gt
    · subst k
      exact next
    exact (ih gt (by omega)).trans next
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma selfRise (g : Greatest (spanLabel e) price J)
    (self : counts w C e i = 0) (ne : spanLabel e i ≠ J) :
    counts w C e (i+1) = 0 ∧ price (spanLabel e i) < price (spanLabel e (i+1)) := by
  have next : counts w C e (i+1) = 0 := by
    by_contra! pos
    exact ne (h.lastSelf g self (by omega))
  refine ⟨next,?_⟩
  have freq := h.repeat_self (i := i) (n := 2) (by
    intro j hj
    rcases Nat.eq_zero_or_pos j with eq|gt
    · subst j
      exact self
    rw [show j = 1 by omega]
    exact next)
  obtain ⟨y,live,agree,least⟩ := (singleton (h.present i)).extend h.finite price
  have x : y 0 = spanLabel e i := agree 0 (by omega)
  have diff : y 1 ≠ Q H := by
    intro same
    obtain ⟨a,_,left,right⟩ := live.pair (i := 0) (by omega) 0
    rw [x] at left
    have step := h.winner (i := a+1) (right.trans same)
    have a0 := (h.count_unique left).trans self
    exact ne (left.symm.trans (h.lastSelf g a0 (by rw [step]; exact h.pos)))
  have lt := h.rise live least diff
  rw [x] at lt
  refine lt.trans_le (least _ ?_)
  apply (freq.next (i := 1) (by omega)).change
  intro j hj
  rw [show j = 0 by omega,Nat.add_zero,x]
lemma afterJ (g : Greatest (spanLabel e) price J)
    (freq : Often (spanLabel e) y (n+1)) (last : y n = J)
    (prior : ∀ j, j+2 ≤ n → y j ≠ J) :
    Next (spanLabel e) y (n+1) (Q H) := by
  obtain ⟨x,live,eq,least⟩ := freq.extend h.finite price
  have same : x n = J := (eq n (by omega)).trans last
  have win : x (n+1) = Q H := by
    by_contra ne
    obtain ⟨a,i,l,p,s,f,q,r,_,_,v⟩ := h.bid live least ne 0
    have tag := v.tag
    have pos := v.positive
    have room := v.width
    by_cases one : q = 1
    · have lt := v.comparator h.rank
      rw [one,show n+1-1 = n by omega,same] at lt
      obtain ⟨b,_,hp⟩ := live.present (i := n+1) (by omega) 0
      rw [← hp] at lt
      exact lt.not_ge (g.peak b)
    have match_ := v.copies h.literal (k := n-q) (by omega) (by omega)
    rw [show n-q+q = n by omega,same,eq _ (by omega)] at match_
    exact prior _ (by omega) match_
  rw [← win]
  exact (live.next (i := n+1) (by omega)).change eq
lemma finish (g : Greatest (spanLabel e) price J)
    (z : ∀ k, k ≤ n → counts w C e (i+k) = 0) (last : spanLabel e (i+n) = J)
    (prior : ∀ j, j+2 ≤ n → spanLabel e (i+j) ≠ J) (N : ℕ) :
    ∃ a, N ≤ a ∧ FinalCopy w A C e i n a ∧ spanLabel e (a+(n+1)) = Q H := by
  have freq := h.repeat_self (i := i) (n := n+1) (fun k lt => z k (by omega))
  obtain ⟨a,le,copy,win⟩ := h.afterJ g freq last prior N
  refine ⟨a,le,⟨?_,fun j l => copy _ (by omega)⟩,win⟩
  have tr := h.winner win
  have end_ := (h.run_zero (i := a+(n+1))).mpr (by rw [tr]; exact h.pos)
  have self (j : ℕ) (lt : j < n+1) : counts w C e (a+j) = 0 :=
    (h.count_unique (copy _ lt)).trans (z j (by omega))
  simpa only [Nat.zero_add] using h.run_full self end_
lemma block (g : Greatest (spanLabel e) price J) (self : counts w C e i = 0) :
    ∃ n, Rise w A C e price J i n := by
  classical
  have ex : ∃ n, spanLabel e (i+n) = J := by
    obtain ⟨j,le,eq⟩ := g.live i
    exact ⟨j-i,by rwa [show i+(j-i) = j by omega]⟩
  let n := Nat.find ex
  have last : spanLabel e (i+n) = J := Nat.find_spec ex
  have earlier (j : ℕ) (lt : j < n) : spanLabel e (i+j) ≠ J :=
    Nat.find_min ex lt
  have zeros (j : ℕ) (le : j ≤ n) : counts w C e (i+j) = 0 := by
    induction j with
    | zero => exact self
    | succ j ih => exact (h.selfRise g (ih (by omega)) (earlier j (by omega))).1
  obtain ⟨a,_,v,_⟩ := h.finish g zeros last (fun j l => earlier j (by omega)) 0
  exact ⟨n,zeros,last,fun j l => (h.selfRise g (zeros j l.le) (earlier j l)).2,a,v⟩
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j a b k n m H J : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma copy_suffix (x : FinalCopy w A C e i n a) (y : FinalCopy w A C e j m b)
    (ik : k ≤ n) (jm : k ≤ m) :
    spanLabel e (i+(n-k)) = spanLabel e (j+(m-k)) := by
  rw [← x.copy (n-k) (by omega), ← y.copy (m-k) (by omega)]
  have first := h.run_tail x.run (k := n-k) (by omega)
  have second := h.run_tail y.run (k := m-k) (by omega)
  rw [show n+1-(n-k) = k+1 by omega] at first
  rw [show m+1-(m-k) = k+1 by omega] at second
  exact h.run_label first second
lemma rise_le (x : Rise w A C e price J i n) (y : Rise w A C e price J j m)
    (eq : spanLabel e i = spanLabel e j) : n ≤ m := by
  by_contra! lt
  obtain ⟨a,p⟩ := x.suffix
  obtain ⟨b,q⟩ := y.suffix
  have tie := h.copy_suffix p q (k := m) lt.le le_rfl
  rw [Nat.sub_self,Nat.add_zero,← eq] at tie
  have := x.lt (k := n-m) (by omega) (by omega)
  rw [tie] at this
  exact lt_irrefl _ this
lemma rise_eq (x : Rise w A C e price J i n) (y : Rise w A C e price J j m)
    (eq : spanLabel e i = spanLabel e j) : n = m :=
  le_antisymm (h.rise_le x y eq) (h.rise_le y x eq.symm)
end Stream

namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma unique_next (g : Greatest (spanLabel e) price J) (z : counts w C e i = 0)
    (ne : spanLabel e i ≠ J) (eq : spanLabel e i = spanLabel e j) :
    spanLabel e (i+1) = spanLabel e (j+1) := by
  obtain ⟨n,x⟩ := h.block g z
  obtain ⟨m,y⟩ := h.block g ((h.count_unique eq).symm.trans z)
  have same := h.rise_eq x y eq
  subst m
  have pos : 0 < n := by
    by_contra! bad
    have := x.last
    rw [show n = 0 by omega,Nat.add_zero] at this
    exact ne this
  obtain ⟨a,p⟩ := x.suffix
  obtain ⟨b,q⟩ := y.suffix
  have tie := h.copy_suffix p q (k := n-1) (by omega) (by omega)
  rwa [show n-(n-1) = 1 by omega] at tie
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d l p s f : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j k q r H J : ℕ}
lemma sameEnd (v : ReturnTo w A a c) (u : ReturnTo w A b c) : a = b := by
  rcases lt_trichotomy a b with lt|eq|lt
  · exact (u.later.not_ge (v.first b lt u.start)).elim
  · exact eq
  exact (v.later.not_ge (u.first a lt v.start)).elim
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma copyOne (v : F3Trace.Window w A e (i+1) l p s f B q r) (one : q = 1)
    (nn : 0 ≤ l) (fits : l + A.len ≤ p) :
    spanLabel e i = spanLabel e (i-1) := by
  have back := v.back
  rw [one,show i+1-1 = i by omega] at back
  have := v.fits
  have := v.small
  have cp : Tail w w (e (i+1)-p) (e (i+1)) (2*p-l) := by
    have m := v.pay.witness.1.2.tail (i := e (i+1)-p) (h := 2*p-l)
      (by omega) (by omega)
    rwa [sub_add_cancel] at m
  have prior := returnCopy (h.step i)
    (t := e i) (by rw [back]; exact cp.flip.sub (by omega))
  have past := h.step (i-1)
  rw [show i-1+1 = i by omega] at past
  have eq := sameEnd prior past
  unfold spanLabel
  rw [show i-1+1 = i by omega]
  omega
lemma begins (eq : spanLabel e i = spanLabel e j) : w (e i) = w (e j) := by
  have cp := ((h.literal.code i j).mp eq).2
  have := (h.step i).later
  simpa only [add_zero] using cp 0 le_rfl (by omega)
end Stream

namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma local_step (g : Greatest (spanLabel e) price J)
    (z : counts w C e i = 0) (ne : spanLabel e i ≠ J)
    (v : F3Trace.Window w A e (i+1) l p s f B q r) (nn : 0 ≤ l) :
    q = 1 ∧ r = 1 ∧ p < l+A.len := by
  have pos := v.pos
  have tag := v.small
  have fit := v.fits
  have diff := h.literal.different v.fork
  have bad : ¬ 1+r ≤ q := by
    intro le
    have same := (h.literal.code _ _).mpr (v.matched (i := i-q) (by omega) (by omega))
    rw [show i-q+q = i by omega] at same
    apply diff
    rw [show i+1-q = i-q+1 by omega]
    exact h.unique_next g z ne same.symm
  have one : q = 1 := by omega
  refine ⟨one,by omega,?_⟩
  by_contra! fail
  have eq := h.copyOne v one nn fail
  apply diff
  rw [show i+1-q = i-1+1 by omega]
  exact h.unique_next g z ne eq
lemma cheaperTour (self : counts w C e i = 0) :
    ∃ j l, spanLabel e j = Q H ∧ ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) l := by
  obtain ⟨j,_,eq⟩ := h.head 0
  have := h.winner eq
  have lower := h.prefers j i (by rw [this]; exact h.pos) self
  obtain ⟨l,fo⟩ := (h.rank.lower j i).mp lower
  exact ⟨j,l,eq,fo⟩
lemma payment (g : Greatest (spanLabel e) price J)
    (z : counts w C e i = 0) (ne : spanLabel e i ≠ J) (N : ℕ) :
    ∃ a j l p s f, N ≤ a ∧ spanLabel e a = spanLabel e i ∧
      spanLabel e (a+1) = spanLabel e (i+1) ∧ spanLabel e j = Q H ∧
      ForkAt w A (e (a+1)) (e (a+2)) (e j) (e (j+1)) l ∧
      F3Trace.Window w A e (a+1) l p s f B 1 1 ∧ p < l+A.len := by
  obtain ⟨m,off⟩ := h.available
  obtain ⟨a,late,eq⟩ := h.present i (max m N)
  have az := (h.count_unique eq).trans z
  have an : spanLabel e a ≠ J := fun bad => ne (eq.symm.trans bad)
  have next := h.unique_next g az an eq
  obtain ⟨j,l,win,fork⟩ := h.cheaperTour (h.selfRise g az an).1
  obtain ⟨p,s,f,q,r,v⟩ := off (a+1) (by omega) j l fork
  obtain ⟨rfl,rfl,inside⟩ := h.local_step g az an v fork.nn
  exact ⟨a,j,l,p,s,f,by omega,eq,next,win,fork,v,inside⟩
lemma low_step (g : Greatest (spanLabel e) price J)
    (z : counts w C e i = 0) (ne : spanLabel e i ≠ J) :
    w (e i) = 2 ∧ w (e (i+1)) = 2 := by
  obtain ⟨a,j,l,p,s,f,_,eq,next,win,fork,v,inside⟩ := h.payment g z ne 0
  have pp := v.pay.period h.best.left
  have ls := v.pay.shift
  have high : w (e (a+1)) = 2 := by
    have cp := fork.common 0 le_rfl (by omega)
    simpa only [add_zero,(h.first22 win).1] using cp
  have raw := v.fork.common 0 le_rfl (by omega)
  have low : w (e a) = 2 := by
    rw [show a+1-1 = a by omega,add_zero,add_zero,high] at raw
    exact raw.symm
  exact ⟨(h.begins eq).symm.trans low,(h.begins next).symm.trans high⟩
lemma topLow (g : Greatest (spanLabel e) price J)
    (z : counts w C e i = 0) (ne : spanLabel e i ≠ J)
    (eq : spanLabel e j = J) : w (e j) = 2 := by
  obtain ⟨n,u⟩ := h.block g z
  have pos : 0 < n := by
    by_contra! bad
    have := u.last
    rw [show n = 0 by omega,Nat.add_zero] at this
    exact ne this
  have lt := u.inc (n-1) (by omega)
  rw [show i+(n-1)+1 = i+n by omega,u.last] at lt
  have before : spanLabel e (i+(n-1)) ≠ J :=
    fun tie => lt.ne (congrArg price tie)
  have last := (h.low_step g (u.self (n-1) (by omega)) before).2
  rw [show i+(n-1)+1 = i+n by omega] at last
  exact (h.begins (eq.trans u.last.symm)).trans last
end Book
end Alternating

section
namespace F3Trace.Restored
variable {w : Line} {a b c d x y k l : ℤ} (u : Restored w a b k)
include u
lemma swapEnds : Restored w b a k := by
  refine ⟨u.pos,u.copy.flip,u.left,?_⟩
  intro j gt cp low
  have := u.pos
  exact u.maximal _ gt cp.flip ((cp.letter (by omega) le_rfl).trans low)
lemma replaceLeft (same : Tail w w a c l) (fit : k ≤ l)
    (bound : ∀ j, k < j → Tail w w c b j → w (b-j) = 2 → j ≤ l) :
    Restored w c b k := by
  refine ⟨u.pos,(same.flip.sub fit).trans u.copy,u.low,?_⟩
  intro j gt cp low
  exact u.maximal _ gt ((same.sub (bound j gt cp low)).trans cp) low
end F3Trace.Restored
end

namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L d : ℤ} {e : ℕ → ℤ} {i j r t : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma longer (lt : counts w C e i < counts w C e j) :
    e (i+1)-e i < e (j+1)-e j := by
  rcases Nat.eq_zero_or_pos (counts w C e i) with zero|pos
  · have := h.self_short zero (j := j) (by omega)
    unfold spanLabel at this
    omega
  obtain ⟨_,u⟩ := h.positive pos
  obtain ⟨_,v⟩ := h.positive (i := j) (by omega)
  exact lt_of_not_ge (fun le => lt.not_ge ((tour_order h.best.toBestPair v u).mpr le))
lemma higherTail (lt : counts w C e i < counts w C e j) :
    Tail w w (e (i+1)) (e (j+1)) (e (i+1)-e i) := by
  obtain ⟨_,v⟩ := h.positive (i := j) (by omega)
  exact h.suffixToTour (h.step i) v (h.late i) (h.late (j+1)) (h.longer lt).le
lemma exactBoundary (lt : counts w C e i < counts w C e j) :
    ∃ t, LiveSpan w C A t (e (j+1)) ∧ depth w C t (e (j+1)) = counts w C e i + 1 ∧
      ∀ k, Tail w w (e (i+1)) (e (j+1)) k →
        k < e (i+1)-e i+A.len ∧ k < e (j+1)-t+C.len := by
  obtain ⟨z,v⟩ := h.positive (i := j) (by omega)
  rcases Nat.eq_zero_or_pos (counts w C e i) with zero|pos
  · obtain ⟨_,p⟩ := h.zero zero
    obtain ⟨t,_,u⟩ := v.endLeg h.ready (h.late (j+1))
    refine ⟨t,u.span,by rw [depth_one u h.best.toEndPair,zero],?_⟩
    exact fun _ cp => sharpSelf p u h.best h.actual h.ca h.right cp
  obtain ⟨c,p⟩ := h.positive pos
  obtain ⟨t,r,_,u,eq,_⟩ := h.aligned p v (h.longer lt)
  refine ⟨t,u.span,?_,fun _ cp => h.sharpTour p u eq cp⟩
  rw [depth_step u,← (depth_eq h.best.toBestPair p.back u.piece).mpr eq]
  exact congrArg (fun n => n+1) (tour_tally p).symm
lemma replaceLater (p : Restored w (e (i+1)) (e (j+1)) d)
    (lt : counts w C e i < counts w C e j) (gt : counts w C e i < counts w C e t) :
    Restored w (e (i+1)) (e (t+1)) d := by
  obtain ⟨a,u,x,m⟩ := h.exactBoundary lt
  obtain ⟨b,v,y,n⟩ := h.exactBoundary gt
  have eq := (depth_eq h.best.toBestPair u v).mp (x.trans y.symm)
  have cp := h.best.toBestPair.flip.chain u v eq.le
  refine (p.swapEnds.replaceLeft cp (m d p.copy).2.le ?_).swapEnds
  intro k _ f _
  have := (n k f.flip).2
  omega
lemma replaceEarlier (p : Restored w (e (i+1)) (e (j+1)) d)
    (lt : counts w C e i < counts w C e j) (same : spanLabel e i = spanLabel e r) :
    Restored w (e (r+1)) (e (j+1)) d := by
  obtain ⟨_,_,_,m⟩ := h.exactBoundary lt
  have eq := h.count_unique same
  obtain ⟨_,_,_,n⟩ := h.exactBoundary (i := r) (j := j) (by omega)
  obtain ⟨len,copy⟩ := (h.literal.code _ _).mp same
  have cp := copy.tail
  rw [show e i+(e (i+1)-e i) = e (i+1) by omega,
      show e r+(e (i+1)-e i) = e (r+1) by omega] at cp
  have full := putTail cp ((h.step i).start.same (h.step r).start) len le_rfl
  refine p.replaceLeft full (m d p.copy).1.le ?_
  intro k _ f _
  have := (n k f).1
  omega

theorem switchK (p : Restored w (e (i+1)) (e (j+1)) d)
    (lt : counts w C e i < counts w C e j) (same : spanLabel e i = spanLabel e r)
    (gt : counts w C e i < counts w C e t) :
    Restored w (e (r+1)) (e (t+1)) d :=
  h.replaceEarlier (h.replaceLater p lt gt) gt same
end Stream
end Alternating

namespace Alternating
open F1Rows F1Rows.Projection F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j H : ℕ}
lemma Stream.tourFirst (h : Stream w A C R S B M L e)
    (sw : Switches w A C) (rank : Ranked w A e (spanLabel e) price)
    (i j : ℕ) (pos : 0 < counts w C e i) (zero : counts w C e j = 0) :
    price (spanLabel e i) < price (spanLabel e j) := by
  obtain ⟨a,u⟩ := h.positive pos
  obtain ⟨b,v⟩ := h.zero zero
  have self := step_of_slice v
  have change_ := Edge.of_change u.out.toChange
  obtain ⟨d,s⟩ := switch_law h.toBoth sw (h.late j) (h.late i) self change_
  exact (rank.lower i j).mpr ⟨d,s.fork self change_ (h.step j) (h.step i)⟩

theorem Stream.book (h : Stream w A C R S B M L e) (sw : Switches w A C)
    (pref : Preferred w C A (cap w C S) H) :
    ∃ price Q, Book w A C R S B M L e price Q H := by
  obtain ⟨price,rank⟩ := h.priced
  obtain ⟨Q,names⟩ := h.nameable
  have low := h.tourFirst sw rank
  refine ⟨price,Q,h,rank,names,low,pref.pos,pref.le,?_⟩
  intro i
  obtain ⟨j,_,hit⟩ := h.realize pref.pos pref.le 0
  have pos : 0 < counts w C e j := by rw [hit]; exact pref.pos
  have eq := names j pos
  rw [hit] at eq
  rw [← eq]
  rcases Nat.eq_zero_or_pos (counts w C e i) with self|tour
  · exact (low j i pos self).le
  by_cases same : counts w C e i = H
  · rw [eq,names i tour,same]
  obtain ⟨_,s⟩ := pref.beats _ tour (h.count_bound i) same
  obtain ⟨x,v⟩ := h.positive tour
  obtain ⟨y,u⟩ := h.positive pos
  have fo := s.at_tours h.best.toBestPair.flip v u rfl hit
  exact ((rank.lower j i).mpr ⟨_,fo⟩).le

theorem Both.book (h : Both w A C R S B M L)
    (sw : Switches w A C) (pref : Preferred w C A (cap w C S) H) :
    ∃ e price Q, Book w A C R S B M L e price Q H := by
  obtain ⟨e,v,_⟩ := initial_stream h
  exact ⟨e,v.book sw pref⟩

theorem Both.both_sides (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A) :
    ∃ e price Q, Book w A C R S B M L e price Q 1 := by
  obtain ⟨H,pref⟩ := preferred_exists h.flip
  have := (pref.one_iff h.flip).mpr other
  subst H
  exact h.book sw pref
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z α β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j J U : ℕ}
lemma Stream.labelSize (h : Stream w A C R S B M L e) (eq : spanLabel e i = U) :
    e (i+1)-e i = (U : ℤ) := by
  have := (h.step i).later
  unfold spanLabel at eq
  omega
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L c d l p s f : ℤ}
  {e : ℕ → ℤ} {price Q y : Seq} {i j a n k q r H J : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma cover_last (pos : 0 < counts w C e i)
    (cp : Block w w (e i) (e j) l)
    (room : e j+l < e (j+1)) (late : e (i+1) ≤ e i+l+A.len) :
    counts w C e i ≤ counts w C e j := by
  obtain ⟨c,v⟩ := h.positive pos
  obtain ⟨t,le,last⟩ := v.endLeg h.ready (h.late _)
  have size := (v.len h.best.toEndPair).1
  have left := last.toChange.toUntilEnd.room h.best.toEndPair.flip
  have hit := moveEnd cp last.fromA (by omega) (by omega)
  have := h.late j
  have := v.out.later
  have lim := last.distance h.best.toBestPair h.ready (by omega) hit
    (h.step j).hit (by omega)
  have longer : spanLabel e i ≤ spanLabel e j := by unfold spanLabel; omega
  rcases Nat.eq_zero_or_pos (counts w C e j) with eq|gt
  · exact ((h.self_short eq pos).not_ge longer).elim
  exact (h.label_le pos gt).mp longer
end Stream

namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma after_one (live : Often (spanLabel e) y 2) (least : Cheapest (spanLabel e) price y 1)
    (ne : y 1 ≠ Q H) :
    ∃ a j l p s f, spanLabel e a = y 0 ∧ spanLabel e (a+1) = y 1 ∧
      spanLabel e j = Q H ∧ ForkAt w A (e (a+1)) (e (a+2)) (e j) (e (j+1)) l ∧
      F3Trace.Window w A e (a+1) l p s f B 1 1 ∧ p < l+A.len := by
  obtain ⟨N,settled⟩ := h.finite.settled 2
  obtain ⟨a,j,l,p,s,f,q,r,large,win,v⟩ := h.bid live least ne (N+1)
  have := v.positive
  have := v.tag
  have := v.width
  have oq : q = 1 := by omega
  have or' : r = 1 := by omega
  subst q
  subst r
  have start : spanLabel e a = y 0 := v.agree 0 (by omega)
  refine ⟨a,j,l,p,s,f,start,v.agree 1 le_rfl,win,v.initial,v.win,?_⟩
  by_contra! early
  have eq := h.copyOne v.win rfl v.initial.nn early
  have less := v.comparator h.rank
  change price (y 0) < price (y 1) at less
  apply less.not_ge
  apply least
  intro m
  obtain ⟨u,late,cp⟩ := settled (a-1) (by omega) m
  refine ⟨u,late,?_,?_⟩
  · intro i hi
    rw [show i = 0 by omega]
    exact (cp 0 (by omega)).trans (eq.symm.trans start)
  refine (cp 1 (by omega)).trans ?_
  change spanLabel e (a-1+1) = y 0
  rw [show a-1+1 = a by omega,start]
lemma step_up (live : Often (spanLabel e) y 2) (least : Cheapest (spanLabel e) price y 1)
    (ne : y 1 ≠ Q H) (x : y 0 = Q n) (pos : 0 < n) (le : n ≤ cap w C S) :
    n ≤ H ∧ ∃ k, n < k ∧ k ≤ cap w C S ∧ y 1 = Q k ∧ k ≠ H := by
  obtain ⟨a,j,l,p,s,f,start,finish,win,fo,v,lg⟩ := h.after_one live least ne
  have lhs := h.identifies pos le (start.trans x)
  have first : 0 < counts w C e a := by omega
  have back := v.back
  have fork := v.fork
  rw [show a+1-1 = a by omega] at back fork
  have cp := (fork.common.flip.sub v.pay.shift).trans fo.common
  have old := h.cover_last first cp fo.before (by omega)
  rw [h.winner win,lhs] at old
  have lt : counts w C e a < counts w C e (a+1) := h.partial_target v first
  have exact_ := finish.symm.trans (h.names (a+1) (by omega))
  refine ⟨old,_,by rw [← lhs]; exact lt,h.count_bound _,exact_,?_⟩
  intro same
  rw [same] at exact_
  exact ne exact_
lemma choose (pos : 0 < n) (le : n ≤ cap w C S)
    (stop : ∀ k, n ≤ H → n < k → k ≤ cap w C S → k ≠ H → False) :
    Pair (spanLabel e) (Q n) (Q H) := by
  obtain ⟨y,live,start,least⟩ := (singleton (h.counted pos le)).extend h.finite price
  have x : y 0 = Q n := start 0 (by omega)
  have t : y 1 = Q H := by
    by_contra ne
    obtain ⟨small,k,gt,bound,_,diff⟩ := h.step_up live least ne x pos le
    exact stop k small gt bound diff
  intro N
  obtain ⟨a,l,eq⟩ := live N
  exact ⟨a,l,(eq 0 (by omega)).trans x,(eq 1 (by omega)).trans t⟩
lemma follows_high (high : H < n) (le : n ≤ cap w C S) :
    Pair (spanLabel e) (Q n) (Q H) :=
  h.choose (h.pos.trans high) le (by intros; omega)
lemma follows_top : Pair (spanLabel e) (Q (cap w C S)) (Q H) :=
  h.choose (h.pos.trans_le h.valid) le_rfl (by intros; omega)
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c α β s : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j r t J X Y : ℕ}
lemma Stream.relocate (h : Stream w A C R S B M L e)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (hi : spanLabel e i = spanLabel e r) (lo : spanLabel e j = spanLabel e t) :
    ForkAt w A (e r) (e (r+1)) (e t) (e (t+1)) s :=
  forkMove fo (h.step r) (h.step t) ((h.literal.code _ _).mp hi)
    ((h.literal.code _ _).mp lo)
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {e : ℕ → ℤ} {i j n N : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma freeRun (small : n < cap w A R) (N : ℕ) :
    ∃ i, N ≤ i ∧ 0 < counts w C e i ∧ RunAt w A C e (i+1) n := by
  obtain ⟨x,q⟩ := h.best.oftenC.next (e N)
  have late := q.later
  have := h.late N
  obtain ⟨f,k,base⟩ := h.toBoth.flip.stream q.hit (by omega)
  obtain ⟨j,_,v⟩ := k.realize (n := n+1) (by omega) (by omega) 0
  obtain ⟨c,p⟩ := k.positive (i := j) (by omega)
  have := k.strict.monotone (Nat.zero_le j)
  obtain ⟨i,z,le,eq,_,u⟩ := h.locate (N := N) p.out.toChange.toUntilEnd (by omega)
  have dep : depth w A c (f (j+1)) = n+1 := (tour_tally p).symm.trans v
  refine ⟨i,le,?_,?_⟩
  · unfold counts
    rw [eq]
    exact tour_pos u
  unfold RunAt
  rw [eq]
  exact ⟨_,p.back,dep⟩
lemma freeLabel (self : counts w C e i = 0) (N : ℕ) :
    ∃ j, N ≤ j ∧ 0 < counts w C e j ∧ spanLabel e (j+1) = spanLabel e i := by
  obtain ⟨n,p⟩ := h.run i
  cases n with
  | zero => exact ((h.run_zero.mp p).ne' self).elim
  | succ n =>
    obtain ⟨j,l,gt,v⟩ := h.freeRun (h.run_bound p) N
    exact ⟨j,l,gt,h.run_label v p⟩
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L l p s f u α β : ℤ} {e : ℕ → ℤ} {price Q y D : Seq}
  {i j a q r H J X Y W : ℕ}
private def KeyAt (w : Line) (A : Marker) (e : ℕ → ℤ) (price : Seq) (Y : ℕ) (s : ℤ) : Prop :=
  ∀ i j, spanLabel e i = Y → price (spanLabel e j) < price Y →
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s
lemma Turn.spell (t : Turn D price X W Y) :
    ∃ x, Often D x 4 ∧ Cheapest D price x 3 ∧
      x 0 = X ∧ x 1 = W ∧ x 2 = W ∧ x 3 = Y := by
  let x : Seq := fun i => if i = 0 then X else if i = 3 then Y else W
  refine ⟨x,?_,?_,rfl,rfl,rfl,rfl⟩
  · intro N
    obtain ⟨a,late,b,c,d,g⟩ := t.word N
    refine ⟨a,late,?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · exact b
    · exact c
    · exact d
    exact g
  intro v freq
  apply t.least
  intro N
  obtain ⟨a,late,copy,next⟩ := freq N
  exact ⟨a,late,copy 0 (by omega),copy 1 (by omega),copy 2 (by omega),next⟩
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma exit_of_bid (d : Bid w A e (spanLabel e) y a 3 i l p s f B q r)
    (short : X < Q H) (b : y 0 = X)
    (c : y 1 = Q H) (z : y 2 = Q H) (last : y 3 = Y) :
    Exit w A e X (Q H) Y a s := by
  have := d.width
  have := d.tag
  have := d.positive
  have one : q = 1 := by
    by_contra! bad
    have eq := d.copies h.literal (k := 0) (by omega) (by omega)
    rw [show 0+q = 2 by omega,z,b] at eq
    exact short.ne eq
  subst q
  have left := (d.agree 1 (by omega)).trans c
  have right := (d.agree 2 (by omega)).trans z
  have zero : r = 0 := by
    by_contra! bad
    have rr : r = 1 := by omega
    subst r
    have lo := h.winner left
    have hi := h.winner right
    have := h.partial_one (i := a+1) d.win (by rw [hi]; exact h.pos)
    exact this.not_ge (hi.trans lo.symm).ge
  have cp := d.sourceC h.actual h.basic zero (by omega)
  have fo := d.win.fork
  rw [show a+3-1 = a+2 by omega] at fo cp
  exact ⟨(d.agree 0 (by omega)).trans b,left,right,(d.agree 3 (by omega)).trans last,fo,cp⟩
lemma lag_unique (fo : ForkAt w A (e i) (e (i+1)) (e a) (e (a+1)) s)
    (win : spanLabel e a = Q H)
    (init : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) l) (le : l ≤ s) : l = s := by
  by_cases eq : spanLabel e j = Q H
  · exact forkUnique (h.relocate init rfl (eq.trans win.symm)) fo
  obtain ⟨d,fork⟩ := (h.rank.lower a j).mp (by rw [win]; exact h.higher eq)
  have := forkUnique fo (forkChain init fork)
  omega
lemma key_of_turn (t : Turn (spanLabel e) price X (Q H) Y) (short : X < Q H)
    (eq : ∀ i s, Exit w A e X (Q H) Y i s → s = u) :
    KeyAt w A e price Y u := by
  obtain ⟨x,live,cheap,b,c,z,last⟩ := t.spell
  obtain ⟨n,off⟩ := h.available
  intro i j first better
  obtain ⟨a,l,p,s,f,q,r,_,v⟩ := h.rank.bid h.finite off live cheap
    (i := j) (by rwa [last]) 0
  have t' := h.exit_of_bid v short b c z last
  have lag := h.lag_unique t'.fork t'.two v.initial v.win.pay.shift
  rw [← eq _ _ t',← lag]
  exact h.relocate v.initial (t'.next.trans first.symm) rfl
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β s : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j H J Y : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma selfReceipt (g : Greatest (spanLabel e) price J)
    (self : counts w C e i = 0) (ne : spanLabel e i ≠ J)
    (fo : ForkAt w A (e (i+1)) (e (i+2)) (e i) (e (i+1)) s)
    (pos : 0 < counts w C e j) :
    Restored w (e (i+1)) (e (j+1)) (2*(e (i+1)-e i)-s) := by
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,large,gt,eq⟩ := h.freeLabel self n
  have az := (h.count_unique eq).trans self
  have an : spanLabel e (a+1) ≠ J := fun e' => ne (eq.symm.trans e')
  have next := h.unique_next g self ne eq.symm
  have init := h.relocate fo next eq.symm
  obtain ⟨p,t,f,q,r,v⟩ := off (a+2) (by omega) _ _ init
  obtain ⟨rfl,rfl,_⟩ := h.local_step g az an v init.nn
  have hit := v.restoreOne h.actual h.basic rfl rfl
  have back := v.back
  have turn := v.fork
  rw [show a+2-1 = a+1 by omega] at hit back turn
  have lag := forkUnique turn init
  have len := ((h.literal.code _ _).mp eq).1
  have : e (a+1+1) = e (a+2) := rfl
  rw [show 2*p-t = 2*(e (i+1)-e i)-s by omega] at hit
  exact h.switchK (i := a+1) (j := a) hit.swapEnds (by omega) eq (by omega)
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x y p α β : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j t J : ℕ}
lemma half_impossible (g : HardEnd w A) (one : ReturnTo w A a b)
    (two : ReturnTo w A x y) (size : y-x = 2*(b-a))
    (near : b-a-α < A.len) (front : Block w w a x α)
    (back : Tail w w b y (2*(b-a)-α)) : False := by
  have := one.span g
  have := one.later
  have cp : Block w w a x (b-a) := by
    intro k lo hi
    rcases lt_or_ge k α with lt|ge
    · exact front _ lo lt
    have eq := one.hit.same one.start (k-(b-a)) (by omega) (by omega)
    have other := back (k-2*(b-a)) (by omega) (by omega)
    rw [show b+(k-(b-a)) = a+k by omega,
        show a+(k-(b-a)) = b+(k-2*(b-a)) by omega] at eq
    rw [show y+(k-2*(b-a)) = x+k by omega] at other
    exact eq.trans other
  have mid := moveEnd cp one.hit (by omega) (by omega)
  have := two.first _ (by omega) mid
  omega
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords

private structure Routine (w : Line) (A : Marker) (e : ℕ → ℤ) (price y : Seq)
    (B : ℤ) (t : ℕ) : Prop where
  live : Often (spanLabel e) y (t+1)
  least : Cheapest (spanLabel e) price y t
  localize : ∀ {a i l p s f q r}, Bid w A e (spanLabel e) y a t i l p s f B q r → q = 1
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t r H J X Y : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma bidAt (v : Routine w A e price y B t) (seen : Present (spanLabel e) X)
    (lo : price X ≤ price (y t)) (ne : y t ≠ X) :
    ∃ a i l p s f r, spanLabel e i = X ∧ Bid w A e (spanLabel e) y a t i l p s f B 1 r := by
  obtain ⟨j,_,eq⟩ := v.live.present (i := t) (by omega) 0
  obtain ⟨i,_,hit⟩ := seen 0
  have lt : price (spanLabel e i) < price (y t) := by
    rw [hit]
    refine lt_of_le_of_ne lo ?_
    intro same
    exact ne (eq.symm.trans ((h.rank.separates _ _ (by rw [eq,hit,same])).trans hit))
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,l,p,s,f,q,r,_,d⟩ := h.rank.bid h.finite off v.live v.least lt 0
  have := v.localize d
  subst q
  exact ⟨a,i,l,p,s,f,r,hit,d⟩
lemma endWinner (v : Routine w A e price y B t) (ne : y t ≠ Q H) :
    ∃ a i l p s f r, spanLabel e i = Q H ∧
      Bid w A e (spanLabel e) y a t i l p s f B 1 r := by
  obtain ⟨a,i,l,p,s,f,q,r,_,hit,d⟩ := h.bid v.live v.least ne 0
  have := v.localize d
  subst q
  exact ⟨a,i,l,p,s,f,r,hit,d⟩
lemma nextGreatest (g : Greatest (spanLabel e) price J)
    (v : Routine w A e price y B (t+1)) (last : y t = J) : y (t+1) = Q H := by
  by_contra ne
  obtain ⟨_,_,_,_,_,_,_,_,d⟩ := h.endWinner v ne
  have lt := d.comparator h.rank
  obtain ⟨u,_,eq⟩ := v.live.present (i := t+1) (by omega) 0
  rw [Nat.add_sub_cancel,last,← eq] at lt
  exact lt.not_ge (g.peak u)
lemma nextShort (v : Routine w A e price y B (t+2))
    (low : y t < Q H) (last : y (t+1) = Q H) : y (t+2) = Q H := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,d⟩ := h.endWinner v ne
  rcases d.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact low.ne ((d.copies h.literal (k := t) (by omega) (by omega)).trans last)
  have hit := (d.agree (t+1) (by omega)).trans last
  rw [← Nat.add_assoc] at hit
  have high := h.winner hit
  have gt : 0 < counts w C e (a+t+1) := by rw [high]; exact h.pos
  have win := d.win
  rw [← Nat.add_assoc] at win
  have rise := h.partial_one (i := a+t) win gt
  have le := (h.label_le gt (gt.trans rise)).mpr rise.le
  rw [hit,d.agree t (by omega)] at le
  exact low.not_ge le
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j J n : ℕ}
private def Sole (w : Line) (C : Marker) (e : ℕ → ℤ) (J : ℕ) : Prop :=
  ∀ i, counts w C e i = 0 → spanLabel e i = J
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q b : Seq}
  {a i q n H J δ X : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma allLow (g : Greatest (spanLabel e) price J)
    (v : ∃ i, counts w C e i = 0 ∧ spanLabel e i ≠ J) (i : ℕ) : w (e i) = 2 := by
  rcases Nat.eq_zero_or_pos (counts w C e i) with z|pos
  · by_cases last : spanLabel e i = J
    · obtain ⟨k,self,ne⟩ := v
      exact h.topLow g self ne last
    exact (h.low_step g z last).1
  exact h.lowTour pos
lemma orderBan (low : ∀ i, w (e i) = 2) (pos : 0 < q)
    (gt : counts w C e (a+q) < counts w C e a)
    (path : Trail (spanLabel e) a q) : False := by
  have cp := (h.higherTail gt).flip
  have left := (h.step (a+q)).later
  have enough := fitsOfLow h.actual cp (by omega)
    (by rw [show e (a+q+1)-(e (a+q+1)-e (a+q)) = e (a+q) by omega]; exact low _)
  have bad := h.literal.force h.actual h.basic (s := 0) (by omega) pos path
    (by rwa [sub_zero]) (by intro t lo hi; omega) (by rwa [sub_zero])
  rw [add_zero,low] at bad
  omega
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L d : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j H J : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
omit h in
lemma nearTrail (eq : spanLabel e (i+1) = spanLabel e (i+2)) :
    Trail (spanLabel e) i 1 := by
  intro k lo hi
  rw [show k = i+1 by omega]
  exact eq
lemma afterDouble (gt : counts w C e (i+1) < counts w C e i)
    (eq : spanLabel e (i+1) = spanLabel e (i+2)) : w (e (i+3)) = 3 := by
  have cp := (h.higherTail gt).flip
  have := h.longer gt
  have := h.basic
  have := h.late i
  have := h.base
  have := h.actual.bp
  have : e (i+1+1) = e (i+2) := rfl
  have high := h.literal.force h.actual h.basic (s := 0) (by omega)
    (by omega : 0 < (1 : ℕ)) (nearTrail eq) (by rwa [sub_zero])
    (by intro _ l r; omega) (by omega)
  rw [add_zero,show i+3*1 = i+3 by omega] at high
  exact (h.actual.after_two (i := e (i+3))
    (by have := h.late (i+3); omega) ((h.step (i+3)).start.low h.best.left)).resolve_left
    (by omega)
lemma uniqueSelf (g : Greatest (spanLabel e) price J) (hi : w (e i) = 3) :
    Sole w C e J := by
  intro j z
  by_contra ne
  have low := h.allLow g ⟨j,z,ne⟩ i
  omega
lemma plateau (gt : counts w C e (i+1) < counts w C e i)
    (eq : spanLabel e (i+1) = spanLabel e (i+2))
    (pos : 0 < counts w C e (i+1)) :
    Restored w (e (i+1)) (e (i+2)) (e (i+2)-e (i+1)) := by
  have cp := (h.higherTail gt).flip
  have len := (h.step (i+1)).later
  refine ⟨sub_pos.mpr len,cp,?_,?_⟩
  · rw [show e (i+2)-(e (i+2)-e (i+1)) = e (i+1) by omega]
    exact h.lowTour pos
  intro k longer more _
  have := h.longer gt
  have := h.basic
  have := h.late i
  have := h.base
  have := h.actual.bp
  have : e (i+1+1) = e (i+2) := rfl
  have high := h.literal.force h.actual h.basic (s := -1) le_rfl
    (by omega : 0 < (1 : ℕ)) (nearTrail eq) (more.sub (by omega))
    (by intro _ l r; omega) (by omega)
  rw [show i+3*1 = i+3 by omega,← sub_eq_add_neg,(h.step (i+3)).start.low h.best.left] at high
  omega
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection CurlingWords
private def Shadow (w : Line) (A : Marker) (L : ℤ) : Prop :=
  ∀ ⦃a⦄, L ≤ a → A.ends w a → w a = 2

private structure Bright (w : Line) (A C : Marker) (L : ℤ) : Prop where
  low : ∀ ⦃a b⦄, Direct w A C a b → w a = 2
  high : ∀ ⦃a b⦄, L ≤ a → Edge w A C false false a b → w a = 3
  same : ∀ ⦃a b c d⦄, L ≤ a → L ≤ c → Edge w A C false false a b →
    Edge w A C false false c d → SameReturn w a b c d
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i H : ℕ}
lemma Both.full_book (h : Both w A C R S B M L) (sw : Switches w A C)
    (other : Switches w C A) :
    ∃ e price Q, Book w A C R S B M L e price Q 1 ∧
      ∀ a b, L ≤ a → ReturnTo w A a b → ∃ j, e j = a ∧ e (j+1) = b := by
  obtain ⟨k,p⟩ := preferred_exists h.flip
  have := (p.one_iff h.flip).mpr other
  subst k
  obtain ⟨e,q,cover⟩ := initial_stream h
  obtain ⟨u,v,r⟩ := q.book sw p
  exact ⟨e,u,v,r,cover⟩
lemma Book.direct_low (h : Book w A C R S B M L e price Q H)
    (u : Direct w A C a b) : w a = 2 := by
  obtain ⟨j,_,eq⟩ := h.head 0
  have pos : 0 < counts w C e j := by rw [h.winner eq]; exact h.pos
  obtain ⟨c,v⟩ := h.positive pos
  have cp := direct_copy h.best.toBestPair u v.out 0 le_rfl (sub_pos.mpr u.later)
  simpa only [add_zero] using cp.trans (by rw [add_zero]; exact h.lowTour pos)
lemma Stream.zero_of_edge (h : Stream w A C R S B M L e)
    (u : Edge w A C false false (e i) (e (i+1))) : counts w C e i = 0 := by
  obtain ⟨_,s⟩ := u.slice h.best.toLivePair h.ready (h.late i)
  exact slice_tally s

theorem Both.dusk (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A) :
    Shadow w A L ∨ Bright w A C L := by
  by_cases all : Shadow w A L
  · exact Or.inl all
  right
  unfold Shadow at all
  push Not at all
  obtain ⟨t,lt,hit,ne⟩ := all
  have hi := (h.actual.after_two (i := t)
    (by have := h.base; have := h.actual.bp; omega) (hit.low h.best.left)).resolve_left ne
  obtain ⟨e,u,v,q,cover⟩ := h.full_book sw other
  obtain ⟨b,next⟩ := h.best.oftenA.next t
  obtain ⟨i,rfl,rfl⟩ := cover _ b lt ⟨next,hit⟩
  obtain ⟨J,g⟩ := q.greatest
  have sole := q.uniqueSelf g hi
  have z : counts w C e i = 0 := by
    by_contra! ng
    have := q.lowTour (i := i) (by omega)
    omega
  refine ⟨fun _ _ v => q.direct_low v,?_,?_⟩
  · intro a b la r
    obtain ⟨j,rfl,rfl⟩ := cover _ _ la r.self
    exact (q.begins ((sole _ (q.toStream.zero_of_edge r)).trans (sole _ z).symm)).trans hi
  intro a b c d la lc r s
  obtain ⟨j,rfl,rfl⟩ := cover _ _ la r.self
  obtain ⟨k,rfl,rfl⟩ := cover _ _ lc s.self
  exact (q.literal.code j k).mp ((sole _ (q.toStream.zero_of_edge r)).trans
    (sole _ (q.toStream.zero_of_edge s)).symm)
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L s : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i J Y : ℕ}

theorem Book.inner_exit (h : Book w A C R S B M L e price Q 1)
    (v : Shadow w C L) (g : Greatest (spanLabel e) price J)
    (u : Exit w A e J (Q 1) Y i s) :
    (∃ c, Direct w A C (e (i+2)) c ∧ Direct w C A c (e (i+3)) ∧
      c-C.len < e (i+2)+s ∧ e (i+2)+s < c) ∧
    0 < s ∧ w (e (i+3)) = 2 ∧ counts w C e (i+3) = 0 := by
  have one := h.winner u.two
  obtain ⟨c,r⟩ := h.positive (i := i+2) (by omega)
  have last := singleton_exit r one
  have room := r.out.toChange.toUntilEnd.room h.best.toEndPair
  have start := (h.last_lag g u last).1
  have pos : 0 < s := by omega
  have early : e (i+2)+s < c := by
    by_contra! bad
    have hit := moveEnd u.fork.common.flip r.out.hit (by omega) bad
    obtain ⟨_,z⟩ := h.zero (h.isSelf g u.begin_)
    have cp := (z.suffix h.best h.actual h.ca h.right last).2.2
    have lim := u.restore.le (cp.sub (le_max_right _ _))
      (by rw [sub_sub_cancel]; exact h.lowFirst u.two r)
    have : e (i+2+1) = e (i+3) := rfl
    rw [show c-e (i+2) = s by omega] at hit
    have lo := v (by have := h.late (i+3); omega) hit
    have := u.fork.high
    omega
  refine ⟨⟨c,r.out,last,start,early⟩,pos,?_,?_⟩
  · have cp := u.fork.common 0 le_rfl pos
    rw [add_zero,add_zero] at cp
    exact cp.trans (h.first22 u.two).1
  by_contra! ne
  obtain ⟨d,z⟩ := h.positive (i := i+3) (by omega)
  have cp := direct_copy h.best.toBestPair r.out z.out s pos.le (by omega)
  have := u.fork.low
  have := u.fork.high
  omega

theorem Both.coupled (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A) (v : Shadow w C L) :
    Shadow w A L := by
  rcases h.dusk sw other with low|high
  · exact low
  obtain ⟨e,p,Q,q⟩ := h.both_sides sw other
  obtain ⟨J,g⟩ := q.greatest
  obtain ⟨Y,_,live⟩ := q.first_exit g
  obtain ⟨i,s,_,u⟩ := live 0
  obtain ⟨_,_,lo,z⟩ := q.inner_exit v g u
  obtain ⟨_,r⟩ := q.zero z
  have := high.high (q.late (i+3)) (step_of_slice r)
  omega
end Alternating

namespace Alternating
open F1Rows F3Trace

private structure Slope (w : Line) (A : Marker) (x y z k l : ℤ) : Prop where
  split : ForkAt w A y z x y k
  first : w x = 2
  inside : y-x-A.len < k
  beyond : z-y-A.len < k
  later : z-y-A.len < l
  stop : l < z-y
  suffix : Tail w w y z (2*(z-y)-l)
variable {w : Line} {A : Marker} {x y z k l v B M i : ℤ}
namespace Slope
variable (h : Slope w A x y z k l)
include h
lemma copy (lo : y-(2*(z-y)-l) ≤ i) (hi : i < y) : w i = w (i+(z-y)) := by
  have cp := h.suffix (i-y) (by omega) (by omega)
  rwa [show y+(i-y) = i by omega,show z+(i-y) = i+(z-y) by omega] at cp
lemma short (hard : HardEnd w A) : z-y < y-x+A.len := by
  by_contra! bad
  have := hard.pos
  have := h.stop
  have hit := h.split.right.start.copy h.suffix (by omega) h.split.right.later.le
  have := h.split.left.first _ (by omega) hit
  have := h.split.right.later
  omega
lemma reverse (act : Actual w B M) (hard : HardEnd w A) (good : B ≤ x)
    (pos : 0 < v) (eq : z-y = y-x+v) : False := by
  have := h.split.before
  have := h.beyond
  have := h.stop
  have := h.split.right.span hard
  have := h.short hard
  have := act.bp
  have cu : CuAt w (y+v+k) v := by
    refine ⟨pos,?_⟩
    intro j lo hi
    by_cases neg : j < y
    · have left := h.split.right.start.same h.split.right.hit (j-y) (by omega) (by omega)
      rw [show y+(j-y) = j by omega] at left
      have cp := h.copy (i := x+(j-y)) (by omega) (by omega)
      rw [show x+(j-y)+(z-y) = j+v by omega] at cp
      exact left.symm.trans cp
    have left := h.split.common (j-y) (by omega) (by omega)
    rw [show y+(j-y) = j by omega] at left
    have cp := h.copy (i := x+(j-y)) (by omega) (by omega)
    rw [show x+(j-y)+(z-y) = j+v by omega] at cp
    exact left.trans cp
  have high := act.force _ _ (by omega) (by omega) cu
  have cp := h.copy (i := x+k) (by omega) (by omega)
  rw [show x+k+(z-y) = y+v+k by omega,h.split.low] at cp
  omega

theorem shorter (act : Actual w B M) (hard : HardEnd w A) (good : B ≤ x) :
    z-y < y-x := by
  rcases lt_trichotomy (z-y) (y-x) with lt|eq|gt
  · exact lt
  · have := h.stop
    have := h.split.nn
    have cp := h.copy (i := x+k) (by omega) h.split.before
    rw [show x+k+(z-y) = y+k by omega,h.split.low,h.split.high] at cp
    omega
  exact (h.reverse act hard good (sub_pos.mpr gt) (by omega)).elim
end Slope
end Alternating

namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A : Marker} {x y z k l v B M i : ℤ}
namespace Slope
variable (h : Slope w A x y z k l)
include h
lemma lead (eq : y-x = z-y+v) (lo : -(z-y-l) ≤ i) (hi : i < z-y) :
    w (x+v+i) = w (y+i) := by
  have cp := h.copy (i := x+v+i) (by omega) (by omega)
  rwa [show x+v+i+(z-y) = y+i by omega] at cp
lemma period (eq : y-x = z-y+v) (lo : 0 ≤ i) (hi : i < k) :
    w (x+i) = w (x+i+v) := by
  have := h.stop
  have := h.split.bound
  rw [show x+i+v = x+v+i by omega]
  exact (h.split.common i lo hi).symm.trans (h.lead eq (by omega) (by omega)).symm
lemma tail_short (act : Actual w B M) (hard : HardEnd w A)
    (good : B ≤ x) (fit : A.len ≤ x)
    (pos : 0 < v) (eq : y-x = z-y+v) : z-y-l < v := by
  have := h.split.left.span hard
  have := h.inside
  have := h.later
  have := h.split.bound
  by_contra! big
  have cu : CuAt w (x+2*v) v := by
    refine ⟨pos,?_⟩
    intro j lo hi
    by_cases small : j < x
    · have left := h.split.right.start.same h.split.right.hit (j-x) (by omega) (by omega)
      rw [show x+(j-x) = j by omega] at left
      have cp := h.lead eq (i := j-x) (by omega) (by omega)
      rw [show x+v+(j-x) = j+v by omega] at cp
      exact left.trans cp.symm
    have cp := h.period eq (i := j-x) (by omega) (by omega)
    rwa [show x+(j-x) = j by omega] at cp
  have high := act.force _ _ (by omega) (by omega) cu
  have a := h.period eq (i := 0) le_rfl (by omega)
  have b := h.period eq (i := v) pos.le (by omega)
  rw [add_zero,h.first] at a
  rw [show x+v+v = x+2*v by omega] at b
  omega
lemma lag_long (act : Actual w B M) (hard : HardEnd w A)
    (good : B ≤ x) (fit : A.len ≤ x)
    (pos : 0 < v) (eq : y-x = z-y+v) : v < l := by
  have := h.tail_short act hard good fit pos eq
  have := h.split.left.span hard
  have := h.split.bound
  have := h.inside
  have := h.later
  by_contra! bad
  have sq : SqAt w z (z-y-v) := by
    refine ⟨by omega,?_⟩
    intro j lo hi
    have cp := h.lead eq (i := j-(y+v)) (by omega) (by omega)
    have left := h.split.common (j-y) (by omega) (by omega)
    have end_ := h.split.left.start.same h.split.left.hit (j-(y+v))
      (by omega) (by omega)
    rw [show x+v+(j-(y+v)) = x+(j-y) by omega] at cp
    rw [show y+(j-y) = j by omega] at left
    rw [show z+(j-(y+v)) = j+(z-y-v) by omega] at end_
    exact left.trans (cp.trans end_)
  have := (h.split.left.hit.square hard sq).1
  omega
end Slope
end Alternating

namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A : Marker} {a x y z d k l v B M i : ℤ}
namespace Slope
variable (h : Slope w A a x y d k)
include h
lemma prefix_copy (act : Actual w B M) (hard : HardEnd w A)
    (good : B ≤ a) (fit : A.len ≤ a)
    (pos : 0 < v) (eq : x-a = y-x+v) (lo : 0 ≤ i) (hi : i < y-x-k) :
    w (x+(v-(y-x-k)+i)) = w (x+k+i) := by
  have := h.tail_short act hard good fit pos eq
  have := h.inside
  have := h.later
  have := h.split.left.span hard
  have left := h.split.common (v-(y-x-k)+i) (by omega) (by omega)
  have cp := h.lead eq (i := -(y-x-k)+i) (by omega) (by omega)
  have same := h.split.left.start.same h.split.left.hit (-(y-x-k)+i)
    (by omega) (by omega)
  rw [show a+v+(-(y-x-k)+i) = a+(v-(y-x-k)+i) by omega] at cp
  rw [show y+(-(y-x-k)+i) = x+k+i by omega] at same
  exact left.trans (cp.trans same)

theorem impossible (q : Slope w A x y z k l) (act : Actual w B M)
    (hard : HardEnd w A) (good : B ≤ a) (fit : A.len ≤ a) : False := by
  let r := x-a-(y-x)
  let s := y-x-(z-y)
  have rp : 0 < r := sub_pos.mpr (h.shorter act hard good)
  have sp : 0 < s := sub_pos.mpr (q.shorter act hard (good.trans h.split.right.later.le))
  have left : x-a = y-x+r := by unfold r; omega
  have right : y-x = z-y+s := by unfold s; omega
  have := h.lag_long act hard good fit rp left
  have := h.tail_short act hard good fit rp left
  have := q.split.bound
  have := q.stop
  have u := h.prefix_copy act hard good fit rp left (i := 0) le_rfl (by omega)
  have v := h.prefix_copy act hard good fit rp left (i := s) sp.le (by omega)
  have cycle := q.period right (i := r-(y-x-k)) (by omega) (by omega)
  have cross := q.lead right (i := k) (by have := q.split.nn; omega) (by omega)
  rw [add_zero,add_zero,q.split.low] at u
  rw [show x+s+k = x+k+s by omega,q.split.high] at cross
  rw [← add_assoc x] at v
  exact (by decide : (2 : ℤ) ≠ 3) (u.symm.trans (cycle.trans (v.trans cross)))
end Slope
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L d k : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i n J H : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
omit h in
lemma below_peak (g : Greatest (spanLabel e) price J)
    (lt : price (spanLabel e i) < price (spanLabel e (i+1))) : spanLabel e i ≠ J := by
  intro eq
  rw [eq] at lt
  exact lt.not_ge (g.peak _)
lemma slope (g : Greatest (spanLabel e) price J) (off : Offers w A e B n)
    (late : n ≤ i) (self : counts w C e i = 0)
    (first : ForkAt w A (e (i+1)) (e (i+2)) (e i) (e (i+1)) d)
    (second : ForkAt w A (e (i+2)) (e (i+3)) (e (i+1)) (e (i+2)) k) :
    Slope w A (e i) (e (i+1)) (e (i+2)) d k := by
  have one := (h.rank.lower i (i+1)).mpr ⟨d,first⟩
  have two := (h.rank.lower (i+1) (i+2)).mpr ⟨k,second⟩
  have ne := below_peak g one
  have next := (h.selfRise g self ne).1
  obtain ⟨p,_,_,_,_,v⟩ := off (i+1) (by omega) i _ first
  obtain ⟨rfl,_,early⟩ := h.local_step g self ne v first.nn
  have back := v.back
  rw [show i+1-1 = i by omega] at back
  obtain ⟨l,t⟩ := (h.rank.lower i (i+2)).mp (one.trans two)
  obtain ⟨q,s,_,_,_,r⟩ := off (i+2) (by omega) i _ t
  obtain ⟨rfl,rfl,lim⟩ := h.local_step g next (below_peak g two) r t.nn
  have eq := r.back
  have f := r.fork
  have cp := r.restoreOne h.actual h.basic rfl rfl
  rw [show i+2-1 = i+1 by omega] at eq f cp
  have shift := r.pay.shift
  have same := forkUnique f second
  have earlier : l ≤ d := by
    by_contra! after
    have left := t.common d first.nn after
    have right := f.common d first.nn (by omega)
    rw [first.low] at left
    rw [first.high] at right
    omega
  rw [show 2*q-s = 2*(e (i+2)-e (i+1))-k by omega] at cp
  exact ⟨first,(h.low_step g self ne).1,by omega,by omega,by omega,
    by have := second.before; omega,cp.copy⟩

theorem rise_bound (g : Greatest (spanLabel e) price J)
    (u : Rise w A C e price J i n) : n ≤ 2 := by
  by_contra! bad
  obtain ⟨m,off⟩ := h.available
  obtain ⟨b,room⟩ := h.toTrace.beyond A.len
  obtain ⟨a,large,eq⟩ := h.present i (max m b)
  have zero : counts w C e a = 0 := (h.count_unique eq).trans (u.self 0 (by omega))
  obtain ⟨r,v⟩ := h.block g zero
  have := h.rise_eq v u eq
  obtain ⟨d,fd⟩ := (h.rank.lower a (a+1)).mp (v.inc 0 (by omega))
  obtain ⟨k,fk⟩ := (h.rank.lower (a+1) (a+2)).mp (v.inc 1 (by omega))
  obtain ⟨l,fl⟩ := (h.rank.lower (a+2) (a+3)).mp (v.inc 2 (by omega))
  have left := h.slope g off (by omega) zero fd fk
  have right := h.slope g off (i := a+1) (by omega) (v.self 1 (by omega)) fk fl
  exact left.impossible right h.actual h.best.left
    (h.basic.trans (h.strict.monotone (Nat.zero_le a)))
    (room.trans (h.strict.monotone (by omega)))
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq} {i k j a m N : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma basin
    (p : Three w C A (cap w C S) m 1) (mid : 2 ≤ m)
    (large : 1 < k)
    (live : ∀ N, ∃ i, N ≤ i ∧ counts w C e i = cap w C S ∧
      counts w C e (i+1) = 1 ∧ counts w C e (i+2) = k) : k = cap w C S := by
  have := h.cap_two
  obtain ⟨D,u⟩ := h.high_mark (k := cap w C S) (by omega) le_rfl
  obtain ⟨n,stable⟩ := h.live_segment D m
  obtain ⟨j,late,head,stop,zero⟩ := h.read_three p n
  have r : Valley w C D e (j+1) m 1 := by
    refine ⟨mid,stable _ (by omega),(u.level j).mpr head.ge,?_,?_⟩
    · rwa [show j+1+(m-1) = j+m by omega]
    intro t lt
    rw [Nat.add_assoc,zero _ (by omega) (by omega)]
    omega
  obtain ⟨l,later⟩ := h.live_segment D 2
  obtain ⟨i,hi,maxi,single,up⟩ := live l
  have := h.count_bound (i+2)
  by_contra ne
  have q : Valley w C D e (i+1) 2 k := by
    refine ⟨by omega,later _ (by omega),(u.level i).mpr maxi.ge,up,?_⟩
    intro t lt
    rw [show t = 0 by omega,Nat.add_zero,single]
    exact large
  have eq := h.valley_agree u q r (by omega) (by omega) (by omega) (by omega)
  rw [zero 1 (by omega) (by omega),single] at eq
  omega
end Stream

private structure Bank (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q y : Seq) : Prop extends Book w A C R S B M L e price Q 1 where
  text3 : Often (spanLabel e) y 3
  cheap : CurlingWords.Cheapest (spanLabel e) price y 2
  top : y 0 = Q (cap w C S)
  once : y 1 = Q 1
  again : y 2 = Q (cap w C S)
namespace Book
variable (h : Book w A C R S B M L e price Q 1)
include h
lemma peak_count (eq : spanLabel e i = Q (cap w C S)) : counts w C e i = cap w C S :=
  h.identifies (by have := h.cap_two; omega) le_rfl eq
lemma pair_bid {l p s f : ℤ} {q r : ℕ}
    (x : y 0 = Q (cap w C S)) (z : y 1 = Q 1)
    (u : Bid w A e (spanLabel e) y a 2 i l p s f B q r) : q = 1 ∧ r = 1 := by
  have := u.positive
  have := u.width
  have := u.tag
  have one : q = 1 := by omega
  subst q
  refine ⟨rfl,?_⟩
  by_contra! bad
  have eq := u.copies h.literal (k := 0) (by omega) (by omega)
  have lt := h.order h.pos (show 1 < cap w C S by have := h.cap_two; omega) le_rfl
  exact lt.ne (z.symm.trans (eq.symm.trans x))

theorem bank (low : Shadow w A L) (p : Three w C A (cap w C S) m 1)
    (mid : 2 ≤ m) : ∃ y, Bank w A C R S B M L e price Q y := by
  obtain ⟨y,v,head,least⟩ := (often_pair h.follows_top).extend h.finite price
  have x : y 0 = Q (cap w C S) := head 0 (by omega)
  have z : y 1 = Q 1 := head 1 (by omega)
  refine ⟨y,h,v,least,x,z,?_⟩
  have ne : y 2 ≠ Q 1 := by
    intro eq
    obtain ⟨i,_,cp⟩ := v 0
    have first := h.peak_count (i := i) ((cp 0 (by omega)).trans x)
    have next := (cp 1 (by omega)).trans z
    have more := (cp 2 (by omega)).trans eq
    have hi := h.afterDouble (i := i)
      (by rw [first,h.winner next]; exact h.cap_two) (next.trans more.symm)
    have := low (h.late (i+3)) (h.step (i+3)).start
    omega
  obtain ⟨a,i,l,p',s,f,q,r,_,_,d⟩ := h.bid v least ne 0
  obtain ⟨rfl,rfl⟩ := h.pair_bid x z d
  have one := h.winner ((d.agree 1 (by omega)).trans z)
  have gt := h.partial_target d.win (by rw [show a+2-1 = a+1 by omega,one]; omega)
  rw [show a+2-1 = a+1 by omega,one] at gt
  have name := (d.agree 2 le_rfl).symm.trans (h.names (a+2) (by omega))
  suffices eq : counts w C e (a+2) = cap w C S by rwa [eq] at name
  apply h.basin p mid gt
  intro N
  obtain ⟨j,late,cp⟩ := v N
  exact ⟨j,late,h.peak_count ((cp 0 (by omega)).trans x),
    h.winner ((cp 1 (by omega)).trans z),h.count_unique
      ((cp 2 (by omega)).trans (d.agree 2 le_rfl).symm)⟩
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d k : ℤ} {e : ℕ → ℤ} {price Q y : Seq} {i j : ℕ}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h
lemma cuts (top : spanLabel e i = Q (cap w C S))
    (f : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) k) :
    ∃ t s, spanLabel e t = Q 1 ∧ k ≤ s ∧
      ForkAt w A (e i) (e (i+1)) (e t) (e (t+1)) s := by
  have lt := (h.rank.lower j i).mpr ⟨k,f⟩
  rw [top,← h.again] at lt
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,l,p,s,u,q,r,_,v⟩ := h.rank.bid h.finite off h.text3 h.cheap lt 0
  obtain ⟨rfl,rfl⟩ := h.pair_bid h.top h.once v
  have same := (v.agree 2 le_rfl).trans (h.again.trans top.symm)
  have eq := forkUnique (h.relocate v.initial same rfl) f
  have cmp := v.win.fork
  rw [show a+2-1 = a+1 by omega] at cmp
  exact ⟨a+1,s,(v.agree 1 (by omega)).trans h.once,by have := v.win.pay.shift; omega,
    h.relocate cmp same rfl⟩
lemma early (top : spanLabel e i = Q (cap w C S))
    (r : Tour w A C (e i) (e (i+1)) c)
    (lt : c < d) (hit : C.ends w d)
    (f : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) k) :
    e i+k < d := by
  obtain ⟨t,s,one,le,fo⟩ := h.cuts top f
  have cnt := h.winner one
  obtain ⟨x,u⟩ := h.positive (i := t) (by omega)
  have last := singleton_exit u cnt
  have size := r.out.unique h.best.toBestPair u.out
  have := r.out.toChange.toUntilEnd.room h.best.toEndPair
  have := fo.before
  by_contra! bad
  have move := moveEnd fo.common hit (by omega) (by omega)
  exact last.empty _ (by omega) (by omega) move
end Bank

lemma glue_prefix {a b t u x z : ℤ}
    (p : SameReturn w a b t u) (q : SameReturn w b x u z) (_lo : a ≤ b) :
    SameReturn w a x t z := by
  have := p.1
  have := q.1
  refine ⟨by omega,?_⟩
  intro i hi le
  by_cases short : i < b-a
  · exact p.2 i hi short
  rw [show a+i = b+(i-(b-a)) by omega,show t+i = u+(i-(b-a)) by omega]
  exact q.2 _ (by omega) (by omega)
lemma before_split {a b t u x z g l : ℤ}
    (p : SameReturn w a b t u) (q : Split w b x u z k) (lo : a ≤ b)
    (v : ReturnTo w A a g) (r : ReturnTo w A t l) (fit : x ≤ g) (fit' : z ≤ l) :
    ForkAt w A a g t l (b-a+k) := by
  have := p.1
  have := q.nn
  have := q.bound
  have := q.before
  refine ⟨v,r,by omega,by omega,by omega,?_,?_,?_⟩
  · intro i hi le
    by_cases short : i < b-a
    · exact p.2 i hi short
    rw [show a+i = b+(i-(b-a)) by omega,show t+i = u+(i-(b-a)) by omega]
    exact q.common _ (by omega) (by omega)
  · rw [show a+(b-a+k) = b+k by omega,q.high]
  rw [show t+(b-a+k) = u+k by omega,q.low]
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a : ℤ} {e f : ℕ → ℤ} {price Q y : Seq} {i j n k m : ℕ}
namespace Stream
variable (h : Stream w C A S R B M L f)
include h
lemma through_run (v : LiveSpan w C A (f i) a)
    (p : RunAt w C A f i n) (le : k ≤ n) :
    LiveSpan w C A (f (i+k)) a := by
  induction k with
  | zero => exact v
  | succ k ih =>
    have past := ih (by omega)
    have u := h.run_tail p (k := k) (by omega)
    rw [show n-k = n-(k+1)+1 by omega] at u
    obtain ⟨b,s⟩ := h.zero (h.run_step.mp u).1
    have eq := past.1.toNextEnd.unique s.span.1.toNextEnd
    subst b
    exact s.piece
lemma last_direct (v : LiveSpan w C A (f i) a)
    (p : RunAt w C A f i n) : Direct w C A (f (i+n)) a := by
  have step := h.through_run v p le_rfl
  have u := h.run_tail p le_rfl
  rw [Nat.sub_self] at u
  obtain ⟨c,r⟩ := h.positive (h.run_zero.mp u)
  have eq := step.1.toNextEnd.unique r.out.toChange.toUntilEnd.toNextEnd
  subst c
  exact r.out
lemma next_self (v : LiveSpan w C A (f i) a)
    (p : RunAt w C A f i n) (lt : k < n) :
    Edge w C A false false (f (i+k)) (f (i+k+1)) ∧ f (i+k+1) < a := by
  have past := h.through_run v p lt.le
  have u := h.run_tail p lt.le
  rw [show n-k = n-(k+1)+1 by omega] at u
  obtain ⟨b,s⟩ := h.zero (h.run_step.mp u).1
  have eq := past.1.toNextEnd.unique s.span.1.toNextEnd
  subst b
  exact ⟨step_of_slice s,s.internal⟩
lemma agree_run (same : ∀ t < k, spanLabel f (i+t) = spanLabel f (j+t)) :
    SameReturn w (f i) (f (i+k)) (f j) (f (j+k)) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,Nat.add_zero]
    refine ⟨by omega,?_⟩
    intro d l r
    omega
  | succ k ih =>
    exact glue_prefix (ih (fun t lt => same t (by omega)))
      ((h.literal.code _ _).mp (same k (by omega))) (h.strict.monotone (by omega))
lemma visit (b : Stream w A C R S B M L e) (small : n < cap w C S) :
    ∃ i j, counts w C e i = n+1 ∧
      Tour w A C (e i) (e (i+1)) (f j) ∧ RunAt w C A f j n := by
  obtain ⟨N,base⟩ := b.toTrace.beyond (f 0)
  obtain ⟨i,large,eq⟩ := b.realize (n := n+1) (by omega) small N
  obtain ⟨c,v⟩ := b.positive (i := i) (by omega)
  obtain ⟨j,_,hit⟩ := h.locateA (i := 0) v.out.hit
    ((base.trans (b.strict.monotone large)).trans v.out.later.le)
  subst c
  exact ⟨i,j,eq,v,_,v.back,(tour_tally v).symm.trans eq⟩
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e f : ℕ → ℤ} {price Q y P T : Seq} {i j n k m H J : ℕ}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h
lemma no_cut (r : Stream w C A S R B M L f) (sw : Switches w C A)
    (top : spanLabel e i = Q (cap w C S))
    (u : Tour w A C (e i) (e (i+1)) (f j)) (next : RunAt w C A f j m)
    (v : RunAt w C A f k (n+1))
    (cp : ∀ t ≤ n, spanLabel f (k+t) = spanLabel f (j+t)) : m ≤ n+1 := by
  by_contra! bad
  obtain ⟨a,b,_,p,q⟩ := r.visit h.toStream (r.run_bound v)
  have agree : SameReturn w (f j) (f (j+(n+1))) (f b) (f (b+(n+1))) := by
    apply r.agree_run
    intro t lt
    have x := r.run_tail v lt.le
    have z := r.run_tail q lt.le
    rw [show n+1-t = n-t+1 by omega] at x z
    exact (cp t (by omega)).symm.trans (r.run_label x z)
  have full := glue_prefix (direct_same h.best.toBestPair u.out p.out) agree u.out.later.le
  obtain ⟨self,fit⟩ := r.next_self u.back next bad
  have last := r.last_direct p.back q
  obtain ⟨d,s⟩ := switch_law r.toBoth sw (r.late _) (r.late _)
    self (Edge.of_change last.toChange)
  have fo := before_split full s
    (u.out.later.le.trans (r.strict.monotone (by omega))) (h.step i) (h.step a) fit.le le_rfl
  have early := h.early top u (r.strict (by omega : j < j+(n+1))) (r.step _).start fo
  have := s.nn
  omega
end Bank
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e f : ℕ → ℤ} {price Q y P T : Seq}
  {i j n k m H J : ℕ}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h
lemma above_top (maxi : spanLabel e j = Q (cap w C S))
    (lt : price (spanLabel e j) < price (spanLabel e i)) :
    counts w C e i = 0 ∨ 1 < counts w C e i ∧ counts w C e i < cap w C S := by
  rw [maxi] at lt
  rcases Nat.eq_zero_or_pos (counts w C e i) with z|p
  · exact Or.inl z
  rw [h.names _ p] at lt
  have le := h.count_bound i
  have ne : counts w C e i ≠ cap w C S := fun eq => by rw [eq] at lt; omega
  have gt : counts w C e i ≠ 1 := by
    intro eq
    rw [eq] at lt
    have u := h.minimum j
    rw [maxi] at u
    omega
  exact Or.inr ⟨by omega,by omega⟩
end Bank
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
private def Payment (w : Line) (A C : Marker) (e : ℕ → ℤ) (k m b : ℕ) (s : ℤ) : Prop :=
  ∃ i j u, counts w C e i = k ∧ counts w C e j = m ∧ counts w C e u = b ∧
    ForkAt w A (e u) (e (u+1)) (e j) (e (j+1)) s ∧
    Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s)
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
private def HigherAt (w : Line) (A : Marker) (e : ℕ → ℤ) (X Y : ℕ) (δ : ℤ) : Prop :=
  ∃ i j, spanLabel e i = Y ∧ spanLabel e j = X ∧
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) δ

private structure FirstAt (w : Line) (A : Marker) (e : ℕ → ℤ) (price : Seq)
    (X Y : ℕ) (δ : ℤ) : Prop where
  rises : HigherAt w A e X Y δ
  least : ∀ Z, HigherAt w A e X Z δ → price Y ≤ price Z
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma sameChoice (m : FirstAt w A e price X Y δ) (n : FirstAt w A e price X Z δ) :
    Y = Z := by
  have eq := le_antisymm (m.least _ n.rises) (n.least _ m.rises)
  obtain ⟨i,_,u,_⟩ := m.rises
  obtain ⟨j,_,v,_⟩ := n.rises
  exact u.symm.trans ((h.rank.separates i j (by rw [u,v,eq])).trans v)
lemma firstAt (live : Often (spanLabel e) y (t+1)) (cheap : Cheapest (spanLabel e) price y t)
    (ne : y t ≠ Q H)
    (fixed : ∀ {a i l p s f q r}, Bid w A e (spanLabel e) y a t i l p s f B q r →
      spanLabel e (a+t-q) = X ∧ s = δ) :
    FirstAt w A e price X (y t) δ := by
  constructor
  · obtain ⟨a,i,l,p,s,f,q,r,_,_,d⟩ := h.bid live cheap ne 0
    obtain ⟨eq,rfl⟩ := fixed d
    exact ⟨_,_,d.agree _ le_rfl,eq,d.win.fork⟩
  rintro Z ⟨i,j,top,low,fo⟩
  by_contra! bad
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,l,p,s,f,q,r,_,d⟩ :=
    h.rank.bid h.finite off live cheap (i := i) (by rwa [top]) 0
  obtain ⟨eq,lag⟩ := fixed d
  have other := h.relocate fo (r := i) rfl (low.trans eq.symm)
  rw [← lag] at other
  have := forkUnique d.win.fork (forkChain d.initial other)
  have := d.win.pay.shift
  have hi := other.high
  rw [show s = l by omega,d.initial.low] at hi
  omega
lemma singleTag (d : Bid w A e (spanLabel e) y a (t+2) i l p s f B 1 r)
    (diff : y t ≠ y (t+1)) : r = 1 := by
  by_contra ne
  have := d.tag
  exact diff (d.copies h.literal (k := t) (by omega) (by omega))
lemma singleLag (v : Routine w A e price y B (t+2))
    (cmp : y (t+1) = X) (diff : y t ≠ X)
    (rest : ∀ a, spanLabel e a = y t → spanLabel e (a+1) = X →
      Restored w (e (a+1)) (e (a+2)) (2*(X : ℤ)-δ))
    (d : Bid w A e (spanLabel e) y a (t+2) i l p s f B q r) :
    spanLabel e (a+(t+2)-q) = X ∧ s = δ := by
  have := v.localize d
  subst q
  have := h.singleTag d (by rwa [cmp])
  subst r
  have eq := (d.agree (t+1) (by omega)).trans cmp
  have u := rest (a+t) (d.agree _ (by omega)) (by rwa [Nat.add_assoc])
  have cp := d.win.restoreOne h.actual h.basic rfl rfl
  have back := d.win.back
  rw [show a+(t+2)-1 = a+(t+1) by omega] at cp back ⊢
  rw [← Nat.add_assoc,← Nat.add_assoc] at cp
  have := u.unique cp
  have := h.labelSize eq
  have : e (a+(t+1)+1) = e (a+(t+2)) := by rw [Nat.add_assoc]
  exact ⟨eq,by omega⟩
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords

private structure Duet (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H : ℕ) (δ : ℤ) : Prop
    extends Book w A C R S B M L e price Q H where
  high : H < cap w C S
  inside : δ < (Q H : ℤ)
  extra : ∀ i j, spanLabel e i = Q H → H < counts w C e j →
    Restored w (e (i+1)) (e (j+1)) (2*(Q H : ℤ)-δ)
  choice : FirstAt w A e price (Q H) (Q (cap w C S)) δ
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Duet
variable (h : Duet w A C R S B M L e price Q H δ)
include h
lemma rise (hot : y t = Q k) (mid : y (t+1) = Q H) (high : H < k) (le : k ≤ cap w C S)
    (v : Often (spanLabel e) y (t+3)) : y (t+2) ≠ Q H := by
  intro eq
  obtain ⟨a,_,g⟩ := v 0
  have src := h.identifies (h.pos.trans high) le ((g t (by omega)).trans hot)
  have win := (g (t+1) (by omega)).trans mid
  have last := (g (t+2) (by omega)).trans eq
  rw [← Nat.add_assoc] at win last
  have := h.winner win
  have cp := h.plateau (i := a+t) (by omega) (win.trans last.symm) (by have := h.pos; omega)
  have := cp.unique (h.extra _ (a+t) win (by omega)).swapEnds
  have := h.labelSize win
  have : e (a+t+1+1) = e (a+t+2) := rfl
  have := h.inside
  omega
lemma takeN (hot : y t = Q k) (mid : y (t+1) = Q H) (high : H < k) (le : k ≤ cap w C S)
    (v : Routine w A e price y B (t+2)) : y (t+2) = Q (cap w C S) := by
  refine h.sameChoice ?_ h.choice
  have ne := h.rise hot mid high le v.live
  have diff : y t ≠ Q H := by rw [hot]; exact (h.order h.pos high le).ne'
  refine h.firstAt v.live v.least ne (fun {_ _ _ _ _ _ _ _} d =>
    h.singleLag v mid diff ?_ d)
  intro a one two
  have src := h.identifies (h.pos.trans high) le (one.trans hot)
  exact (h.extra _ a two (by omega)).swapEnds
lemma full (d : F3Trace.Window w A e t l p s f B q 1)
    (cmp : spanLabel e (t-q) = Q (cap w C S)) : False := by
  have eq := h.identifies (h.pos.trans h.high) le_rfl cmp
  have := h.partial_target d (by rw [eq]; exact h.pos.trans h.high)
  have := h.count_bound t
  omega
lemma takeW (u : Routine w A e price y B (t+2)) (one : y t = Q H)
    (two : y (t+1) = Q (cap w C S)) : y (t+2) = Q H := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,b⟩ := h.endWinner u ne
  have diff : y t ≠ y (t+1) := by rw [one,two]; exact (h.order h.pos h.high le_rfl).ne
  have := h.singleTag b diff
  subst r
  apply h.full b.win
  rw [show a+(t+2)-1 = a+(t+1) by omega,b.agree _ (by omega),two]
end Duet
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h

theorem duet : ∃ δ, Duet w A C R S B M L e price Q 1 δ := by
  have hi : 1 < cap w C S := h.cap_two
  have ne : y 2 ≠ Q 1 := by rw [h.again]; exact (h.order h.pos hi le_rfl).ne'
  obtain ⟨a,i,l,p,s,f,q,r,_,_,d⟩ := h.bid h.text3 h.cheap ne 0
  obtain ⟨rfl,rfl⟩ := h.pair_bid h.top h.once d
  have cmp := d.win.fork
  have cp := d.win.restoreOne h.actual h.basic rfl rfl
  have back := d.win.back
  rw [show a+2-1 = a+1 by omega] at cmp cp back
  have win := (d.agree 1 (by omega)).trans h.once
  have before := h.peak_count (i := a) ((d.agree 0 (by omega)).trans h.top)
  have size := h.labelSize win
  have : e (a+1+1) = e (a+2) := rfl
  refine ⟨s,h.toBook,hi,by have := d.win.pay.inside; omega,?_,?_⟩
  · intro j k eq gt
    rw [show 2*p-s = 2*(Q 1 : ℤ)-s by omega] at cp
    exact h.switchK (i := a+1) (j := a) cp.swapEnds
      (by rw [h.winner win,before]; exact hi) (win.trans eq.symm)
      (by rw [h.winner win]; exact gt)
  rw [← h.again]
  refine h.firstAt h.text3 h.cheap ne ?_
  intro b j l' p' s' f' q' r' v
  obtain ⟨rfl,rfl⟩ := h.pair_bid h.top h.once v
  have second := v.win.fork
  rw [show b+2-1 = b+1 by omega] at second ⊢
  exact ⟨(v.agree 1 (by omega)).trans h.once,
    forkUnique second (h.relocate cmp
      ((d.agree 2 le_rfl).trans (v.agree 2 le_rfl).symm)
      ((d.agree 1 (by omega)).trans (v.agree 1 (by omega)).symm))⟩
end Bank
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L s : ℤ} {e : ℕ → ℤ} {price Q y z : Seq}
  {i j k m t : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma self_clip (p : Payment w A C e k m 0 s) (lt : k < m) : m = k+1 := by
  obtain ⟨i,j,u,left,right,zero,fo,cp⟩ := p
  obtain ⟨x,visit⟩ := h.positive (i := j) (by omega)
  obtain ⟨y,r⟩ := h.zero zero
  have edge := step_of_slice r
  have cross := Edge.of_change visit.out.toChange
  have short := (edge.split_self h.best.toEndPair cross fo).before
  obtain ⟨t,v,dep,limit⟩ := h.exactBoundary (i := i) (j := j) (by omega)
  have cut := (limit _ cp.copy).2
  have start : e j < t := by
    have := h.best.apart _ _ (h.step j).start v.1.fromA
    have := h.best.left.pos
    have := h.best.right.pos
    have := (h.step j).later
    by_contra! bad
    have := v.1.first _ (by omega : t < e j) (h.step j).start
    omega
  have early := visit.out.first _ start v.1.fromA
  have eq : t = x := by
    by_contra! ne
    have := h.best.right.distance visit.out.hit v.1.fromA (by omega)
    omega
  subst t
  have same := (tour_tally visit).trans dep
  exact right.symm.trans (same.trans (by rw [left]))
end Stream

namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h
lemma escape (p : Three w C A (cap w C S) m 1) (mid : 2 ≤ m)
    (live : Often (spanLabel e) z (t+3))
    (top : z t = Q (cap w C S)) (win : z (t+1) = Q 1)
    (end_ : spanLabel e i = z (t+2))
    (up : price (Q (cap w C S)) < price (z (t+2))) :
    counts w C e i = 0 := by
  obtain ⟨j,_,eq⟩ := h.counted (n := cap w C S) (by have := h.cap_two; omega) le_rfl 0
  rcases h.above_top (i := i) eq (by rwa [eq,end_]) with done|⟨gt,small⟩
  · exact done
  apply False.elim
  apply small.ne
  apply h.basin p mid gt
  intro N
  obtain ⟨a,late,g⟩ := live N
  refine ⟨a+t,by omega,h.peak_count ((g t (by omega)).trans top),?_,?_⟩
  · rw [Nat.add_assoc]
    exact h.winner ((g (t+1) (by omega)).trans win)
  rw [Nat.add_assoc]
  exact h.count_unique ((g (t+2) (by omega)).trans end_.symm)
end Bank
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Duet
variable (h : Duet w A C R S B M L e price Q H δ)
include h
lemma test (gt : H < k) (lt : k < cap w C S) (hi : t ≤ 6)
    (start : y 0 = Q k)
    (pre : ∀ j, 0 < j → j < t → y j = if j%2 = 0 then Q (cap w C S) else Q H)
    (b : Bid w A e (spanLabel e) y a t i l p s f B q r) (big : 2 ≤ q) :
    t = 6 ∧ q = 2 ∧ r = 0 := by
  have := b.width
  have := b.tag
  have size : 3*q ≤ t+r := by
    by_contra! bad
    have eq := b.copies h.literal (k := 0) (by omega) (by omega)
    rw [Nat.zero_add,start,pre _ (by omega) (by omega)] at eq
    split at eq
    · exact (h.order (h.pos.trans gt) lt le_rfl).ne eq
    exact (h.order h.pos gt lt.le).ne' eq
  have : q = 2 := by omega
  subst q
  by_cases zero : r = 0
  · exact ⟨by omega,rfl,zero⟩
  have : r = 1 := by omega
  subst r
  have top : spanLabel e (a+4) = Q (cap w C S) :=
    (b.agree 4 (by omega)).trans (pre 4 (by omega) (by omega))
  exfalso
  rcases (show t = 5 ∨ t = 6 by omega) with rfl|rfl
  · have cmp : spanLabel e (a+5-2+1) = Q (cap w C S) := by
      rwa [show a+5-2+1 = a+4 by omega]
    have := h.identifies (h.pos.trans h.high) le_rfl cmp
    have := h.high
    have := h.partial_many b.win (by omega) (by omega)
    have := h.count_bound (a+5+1-3*2)
    omega
  exact h.full b.win (by rwa [show a+6-2 = a+4 by omega])
lemma early (gt : H < k) (lt : k < cap w C S) (hi : t < 6)
    (start : y 0 = Q k)
    (pre : ∀ j, 0 < j → j < t → y j = if j%2 = 0 then Q (cap w C S) else Q H)
    (b : Bid w A e (spanLabel e) y a t i l p s f B q r) : q = 1 := by
  by_contra! bad
  have := b.positive
  have := (h.test gt lt hi.le start pre b (by omega)).1
  omega
lemma noEnd (live : Often (spanLabel e) y 7)
    (one : y 1 = Q H) (two : y 2 = Q (cap w C S)) (three : y 3 = Q H)
    (four : y 4 = Q (cap w C S)) (five : y 5 = Q H)
    (six : y 6 = Q (cap w C S)) : False := by
  obtain ⟨a,_,copy⟩ := live 0
  apply h.literal.noCube h.actual h.basic (a+1) 2 (by omega)
  intro i hi
  rw [Nat.add_assoc,Nat.add_assoc,copy _ (by omega),copy _ (by omega)]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact one.trans three.symm
  · exact two.trans four.symm
  · exact three.trans five.symm
  exact four.trans six.symm
end Duet
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Duet
variable (h : Duet w A C R S B M L e price Q H δ)
include h

theorem payTwo (gt : H < k) (lt : k < cap w C S) :
    ∃ z a i l p s f, Often (spanLabel e) z 7 ∧ Cheapest (spanLabel e) price z 6 ∧
      z 0 = Q k ∧ z 1 = Q H ∧ z 2 = Q (cap w C S) ∧ z 3 = Q H ∧
      z 4 = Q (cap w C S) ∧ z 5 = Q H ∧
      Bid w A e (spanLabel e) z a 6 i l p s f B 2 0 := by
  obtain ⟨z,live,eq,cheap⟩ := (often_pair (h.follows_high gt lt.le)).walk h.finite price
    (k := 7) (by omega)
  have start : z 0 = Q k := eq 0 (by omega)
  have step (t : ℕ) (lo : 2 ≤ t) (hi : t < 6)
      (pre : ∀ j, 0 < j → j < t → z j = if j%2 = 0 then Q (cap w C S) else Q H) :
      Routine w A e price z B t :=
    ⟨live.shortenWord (by omega),cheap _ lo (by omega),
      fun {_ _ _ _ _ _ _ _} b => h.early gt lt hi start pre b⟩
  have pre : ∀ t, 0 < t → t < 6 → z t = if t%2 = 0 then Q (cap w C S) else Q H := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro lo hi
      by_cases small : t = 1
      · subst t
        exact eq 1 (by omega)
      have old : ∀ j, 0 < j → j < t → z j = if j%2 = 0 then Q (cap w C S) else Q H :=
        fun j pos le => ih j le pos (by omega)
      have v := step t (by omega) hi old
      rcases (show t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl|rfl|rfl|rfl
      · exact h.takeN (t := 0) start (old 1 (by omega) (by omega)) gt lt.le v
      · exact h.takeW (t := 1) v (old 1 (by omega) (by omega)) (old 2 (by omega) (by omega))
      · exact h.takeN (t := 2) (old 2 (by omega) (by omega)) (old 3 (by omega) (by omega))
          h.high le_rfl v
      exact h.takeW (t := 3) v (old 3 (by omega) (by omega)) (old 4 (by omega) (by omega))
  have one : z 1 = Q H := pre 1 (by omega) (by omega)
  have two : z 2 = Q (cap w C S) := pre 2 (by omega) (by omega)
  have three : z 3 = Q H := pre 3 (by omega) (by omega)
  have four : z 4 = Q (cap w C S) := pre 4 (by omega) (by omega)
  have five : z 5 = Q H := pre 5 (by omega) (by omega)
  have least := cheap 6 (by omega) (by omega)
  by_contra bad
  apply h.noEnd live one two three four five
  refine h.takeN (t := 4) four five h.high le_rfl ⟨live,least,?_⟩
  intro a i l p s f q r b
  by_contra! ne
  have := b.positive
  obtain ⟨_,rfl,rfl⟩ := h.test gt lt le_rfl start pre b (by omega)
  exact bad ⟨z,a,i,l,p,s,f,live,least,start,one,two,three,four,five,b⟩
end Duet
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection

private structure Gleam (w : Line) (A C : Marker) (L B a d u : ℤ) : Prop where
  hit : C.ends w u
  before : u < a
  prior : ∀ {t b}, L ≤ t → Edge w A C b true t u → b = true ∧ t-C.len < u-d
  exit : ∃ p, ExitAt w a p ∧ 2*B ≤ a-3*p ∧ a-3*p = u-d
private def Leg (w : Line) (A C : Marker) (d : ℤ) : Prop :=
  ∀ ⦃a b⦄, Direct w A C a b → b-a = d
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b d y f p s : ℤ}
lemma Both.leg (h : Both w A C R S B M L) : ∃ d, Leg w A C d := by
  obtain ⟨a,b,_,u⟩ := direct_exists h.best.toLivePair h.ready
  exact ⟨b-a,fun _ _ r => r.unique h.best.toBestPair u⟩
lemma Both.gleam (h : Both w A C R S B M L) (dur : Leg w A C d)
    (q : ReturnPayment w A a b 0 p 0 f B) (late : L < a-3*p)
    (r : Tour w A C (a-p) f y) : Gleam w A C L B a d (y-2*p) := by
  have size := dur r.out
  have := q.before
  have := q.inside
  have := r.out.later
  have := r.back.1.later
  have := h.base
  have := h.actual.bp
  have restore : Restored w (y-2*p) y d := by
    have cu := q.endpoint.least.1
    have low := q.fork.low
    rw [add_zero] at cu low
    rw [show d = y-2*p-(a-3*p) by omega]
    exact restoreBefore (t := a-3*p) h.actual (by omega) (p := p)
      (by rwa [sub_add_cancel]) (by rwa [show a-3*p+2*p = a-p by omega])
      (by omega) (by omega) (Or.inr (by omega))
  have room := r.out.toChange.toUntilEnd.room h.best.toEndPair
  refine ⟨r.out.hit.transfer restore.copy.flip (by omega),by omega,?_,p,
    by simpa only [add_zero] using q.endpoint,by omega,by omega⟩
  intro t v lt edge
  cases v
  · have z := edge.direct h.ready (lt.trans edge.lt.le)
    have eq := dur z
    have tail := h.best.toBestPair.chain z.span r.out.span (by omega)
    have := h.best.left.pos
    have := restore.le (tail.sub (show d+1 ≤ y-2*p-t+A.len by omega))
      (by rw [show y-(d+1) = a-p-1 by omega]; exact r.out.fromA.low h.best.left)
    omega
  have z : Edge w C A false false t (y-2*p) := edge.flip
  have := (z.suffix h.flip.best h.actual h.ac h.left h.ready.flip lt r.out).2.1
  exact ⟨rfl,by omega⟩
lemma Bright.no_slide (v : Bright w A C L) (h : Both w A C R S B M L)
    (now : Edge w A C false false a b) (q : ReturnPayment w A a b 0 p s f B)
    (late : L < a+s-3*p) : s = 0 ∧ ∃ y, Tour w A C (a-p) f y := by
  have := q.inside
  have := q.fork.nn
  rcases h.casesOf q.copied (by omega) with ⟨_,z⟩|⟨y,r⟩
  · have eq := v.same (by omega) (by omega) now (step_of_slice z)
    have := eq.2 s q.fork.nn (by have := q.fork.bound; omega)
    have := q.fork.high
    have := q.fork.low
    omega
  refine ⟨?_,y,r⟩
  by_contra! bad
  have cp := q.fork.common 0 le_rfl (by omega)
  rw [add_zero,add_zero] at cp
  have := v.high (by omega) now
  have := v.low r.out
  omega

theorem Bright.supply (v : Bright w A C L) (h : Both w A C R S B M L)
    (dur : Leg w A C d) {N : ℤ} (start : L ≤ N) :
    ∃ T, ∀ {a b}, T ≤ a → Edge w A C false false a b →
      ∃ u, N < u ∧ N < u-d ∧ Gleam w A C L B a d u := by
  obtain ⟨T,_,give⟩ := h.actual.late_payments N
  obtain ⟨t,u,lt,m⟩ := direct_exists h.best.toLivePair h.ready
  obtain ⟨c,r⟩ := h.best.oftenA.next t
  refine ⟨max T N,?_⟩
  intro a b la now
  have fork : ForkAt w A a b t c 0 := by
    have := now.lt
    have := r.later
    exact ⟨now.self,⟨r,m.fromA⟩,le_rfl,by omega,by omega,by intro _ l k; omega,
      by rw [add_zero]; exact v.high (by omega) now,by rw [add_zero]; exact v.low m⟩
  obtain ⟨p,s,f,q,late⟩ := give A a b t c 0 (by omega) (h.base.trans lt)
    h.best.left h.best.oftenA fork
  obtain ⟨rfl,y,z⟩ := v.no_slide h now q (by omega)
  have := dur z.out
  have := z.out.later
  exact ⟨_,by omega,by omega,h.gleam dur q (by omega) z⟩
end Alternating

section
namespace F1Rows
open Alternating
namespace Projection
private def couple (x : ℕ → Bool) (i : ℕ) := (x i,x (i+1))
private abbrev glint (x : ℕ → Bool) (i : ℕ) := x i = x (i+1)
private def sourceCut (e : ℕ → ℤ) (x : ℕ → Bool) (d : Bool → ℤ) (i : ℕ) := e (i+1)-d (x i)

private structure Glow (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (x : ℕ → Bool) (d : Bool → ℤ) : Prop
    extends Both w A C R S B M L, Tape w A C e x where
  initial : L ≤ e 0
  signs : ∀ b, Bright w (tag A C b) (tag C A b) L
  lengths : ∀ b, Leg w (tag A C b) (tag C A b) (d (!b))
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L t u : ℤ} {e : ℕ → ℤ} {x : ℕ → Bool} {d : Bool → ℤ}
  {i j : ℕ} {v : Bool}
lemma Edge.on_self (h : Edge w A C v v t u) :
    Edge w (tag A C v) (tag C A v) false false t u := by
  cases v
  · exact h
  exact h.flip
lemma Edge.on_turn (h : Edge w A C v (!v) t u) :
    Edge w (tag A C v) (tag C A v) false true t u := by
  cases v
  · exact h
  exact h.flip
lemma bool_other {b c : Bool} (ne : b ≠ c) : c = !b := by
  cases b <;> cases c <;> simp_all
namespace Glow
variable (h : Glow w A C R S B M L e x d)
include h
lemma late (i : ℕ) : L ≤ e i := h.initial.trans (h.toTape.strict.monotone (Nat.zero_le i))
lemma start_low (i : ℕ) : w (e i-1) = 2 :=
  (h.toTape.hit i).low (hard h.best.toEndPair _)
lemma paid_edge (p : glint x i) :
    Edge w (tag A C (x i)) (tag C A (x i)) false false (e i) (e (i+1)) := by
  have u := h.edge i
  unfold glint at p
  rw [← p] at u
  exact u.on_self
lemma free_edge (p : ¬ glint x i) :
    Direct w (tag A C (x i)) (tag C A (x i)) (e i) (e (i+1)) := by
  have u := h.edge i
  rw [bool_other p] at u
  exact u.on_turn.direct (on_side h.toBoth _).ready (h.late _)
lemma spells : Spells w e (couple x) := by
  intro i j eq
  have start : x i = x j := congrArg Prod.fst eq
  have stop : x (i+1) = x (j+1) := congrArg Prod.snd eq
  have mode : glint x i ↔ glint x j := by unfold glint; rw [start,stop]
  by_cases z : glint x i
  · have left := h.paid_edge z
    rw [start] at left
    exact (h.signs _).same (h.late _) (h.late _) left (h.paid_edge (mode.mp z))
  have left := h.free_edge z
  rw [start] at left
  exact direct_same (on_side h.toBoth _).best.toBestPair left
    (h.free_edge (mt mode.mpr z))
lemma free_low (i : ℕ) (p : ¬ glint x j) : Lower w e e i j := by
  exact ⟨le_rfl,by intro _ l r; omega,
    by rw [sub_self,add_zero]; exact (h.signs _).low (h.free_edge p)⟩
lemma differs (ip : 0 < i) (jp : 0 < j)
    (prev : couple x (i-1) = couple x (j-1)) (ne : couple x i ≠ couple x j) :
    (glint x i ∧ Lower w e e i j) ∨ (glint x j ∧ Lower w e e j i) := by
  have start : x (i-1+1) = x (j-1+1) := congrArg Prod.snd prev
  rw [Nat.sub_add_cancel ip,Nat.sub_add_cancel jp] at start
  have bad : x (i+1) ≠ x (j+1) := fun eq => ne (Prod.ext start eq)
  by_cases s : glint x i
  · exact Or.inl ⟨s,h.free_low i (fun z => bad (s.symm.trans (start.trans z)))⟩
  right
  refine ⟨?_,h.free_low j s⟩
  by_contra f
  exact bad ((bool_other s).trans (by rw [start,← bool_other f]))
end Glow
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L t u a k : ℤ} {e : ℕ → ℤ} {x : ℕ → Bool} {d : Bool → ℤ}
  {i j : ℕ} {v b : Bool}
lemma prior_side (g : Gleam w (tag A C v) (tag C A v) L B a k u)
    (late : L ≤ t) (q : Edge w A C b (!v) t u) :
    b = !v ∧ t-(tag A C b).len < u-k := by
  cases v
  · obtain ⟨eq,z⟩ := g.prior late q
    rw [eq]
    exact ⟨rfl,z⟩
  obtain ⟨eq,z⟩ := g.prior late q.flip
  have zero : b = false := by cases b <;> simp_all
  rw [zero]
  exact ⟨rfl,z⟩
namespace Glow
variable (h : Glow w A C R S B M L e x d)
include h
lemma record (lo : e 0 < u) (start : e 0 < u-d (!x i))
    (g : Gleam w (tag A C (x i)) (tag C A (x i)) L B (e i) (d (!x i)) u) :
    ∃ j, Receipt w e e (sourceCut e x d) (glint x) B i j := by
  have hit : (tag A C (!x i)).ends w u := by rw [neg_tag]; exact g.hit
  obtain ⟨m,eq,label⟩ := h.toTape.cover h.best.toEndPair hit lo.le
  cases m with
  | zero => exact (lo.ne eq).elim
  | succ j =>
    have q := h.edge j
    rw [eq,label] at q
    obtain ⟨side_,bound⟩ := prior_side g (h.late j) q
    have earlier := h.toTape.strict.lt_iff_lt.mp (eq.trans_lt g.before)
    have cut : sourceCut e x d j = u-d (!x i) := by unfold sourceCut; rw [eq,side_]
    refine ⟨j,by omega,side_.trans label.symm,?_,?_⟩
    · rw [cut]
      rcases Nat.eq_zero_or_pos j with z|p
      · rw [z, Nat.zero_sub]
        exact start.le
      have room := space h.best.toEndPair (h.toTape.hit (j-1)) (h.toTape.hit j)
        (h.toTape.strict (by omega))
      exact (room.trans bound.le)
    rw [cut]
    exact g.exit
lemma supply : ∃ n, ∀ i ≥ n, glint x i →
    ∃ j, Receipt w e e (sourceCut e x d) (glint x) B i j := by
  have give (v : Bool) := (h.signs v).supply (on_side h.toBoth v) (h.lengths v) h.initial
  choose T ready using give
  refine ⟨(max (T false) (T true) - e 0).toNat,?_⟩
  intro i hi p
  have := h.toTape.grows i
  have late : T (x i) ≤ e i := by cases x i <;> omega
  obtain ⟨_,lo,start,g⟩ := ready _ late (h.paid_edge p)
  exact h.record lo start g

theorem impossible : False := by
  obtain ⟨n,pay⟩ := h.supply
  have := h.base
  have := h.initial
  have := h.actual.bp
  have ledger : Ledger w e e (sourceCut e x d) (couple x) (fun _ => ()) (glint x) B n := by
    refine ⟨h.toTape.strict,by omega,h.spells,h.start_low,?_,
      fun _ _ a b => h.differs (by omega) (by omega),?_⟩
    · intro i hi p
      obtain ⟨j,r⟩ := pay i hi p
      exact ⟨j,rfl,r⟩
    intro i j _ _ _ _ _
    refine ⟨by omega,1,by omega,h.start_low i,?_⟩
    intro k lk hk
    rw [show k = -1 by omega,← sub_eq_add_neg,← sub_eq_add_neg,h.start_low,h.start_low]
  exact ledger.impossible h.actual
end Glow

theorem no_bright (h : Both w A C R S B M L)
    (p : Bright w A C L) (q : Bright w C A L) : False := by
  obtain ⟨t,r⟩ := h.best.oftenA.next L
  obtain ⟨e,x,eq,_,v⟩ := build (b := false) h.best.toLivePair r.hit
  obtain ⟨a,g⟩ := h.leg
  obtain ⟨c,f⟩ := h.flip.leg
  have z : Glow w A C R S B M L e x (side c a) := by
    refine ⟨h,v,by rw [eq]; exact r.later.le,?_,?_⟩
    · intro b
      cases b
      · exact p
      exact q
    intro b
    cases b
    · exact g
    exact f
  exact z.impossible

theorem both_low (h : Both w A C R S B M L)
    (p : Switches w A C) (q : Switches w C A) : Shadow w A L ∧ Shadow w C L := by
  rcases h.dusk p q with x|x
  · exact ⟨x,h.flip.coupled q p x⟩
  rcases h.flip.dusk q p with y|y
  · exact ⟨h.coupled p q y,y⟩
  exact (no_bright h x y).elim
end Projection
end F1Rows
end

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {m j : ℕ}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h

theorem paid (p : Three w C A (cap w C S) m 1) (mid : 2 ≤ m)
    (more : 2 < cap w C S) :
    ∃ s, Payment w A C e 2 (cap w C S) 0 s := by
  obtain ⟨δ,d⟩ := h.duet
  obtain ⟨z,a,i,l,P,s,f,v,_,head,_,_,_,top,win,u⟩ :=
    d.payTwo (k := 2) (by omega) more
  have up := u.comparator h.rank
  rw [show 6-2 = 4 by decide,top] at up
  have last := h.escape (t := 4) p mid v top win (u.agree 6 le_rfl) up
  have split := u.win.fork
  have cp := u.sourceC h.actual h.basic rfl (by decide)
  rw [show a+6-2 = a+4 by omega] at split cp
  rw [show 6-3*2 = 0 by decide,Nat.add_zero] at cp
  exact ⟨s,a,a+4,a+6,h.identifies (by omega) more.le ((u.agree 0 (by omega)).trans head),
    h.peak_count ((u.agree 4 (by omega)).trans top),last,split,cp⟩

theorem three (p : Three w C A (cap w C S) m 1) (mid : 2 ≤ m) :
    cap w C S ≤ 3 := by
  rcases le_or_gt (cap w C S) 2 with le|more
  · omega
  obtain ⟨s,paid⟩ := h.paid p mid more
  exact (h.self_clip paid more).le
end Bank

theorem Both.at_high (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A)
    (v : Twins w C A j m) (one : 2 ≤ j) (mid : 2 ≤ m) :
    ∃ e price Q y, Bank w A C R S B M L e price Q y ∧
      Three w C A (cap w C S) m 1 ∧ cap w C S ≤ 3 := by
  obtain ⟨_,low⟩ := both_low h.flip other sw
  obtain ⟨H,p⟩ := preferred_exists h.flip
  have eq := (p.one_iff h.flip).mpr other
  subst H
  have ref := (v.extend h.flip p mid).promote h.flip (by omega) mid
  obtain ⟨e,r,Q,b⟩ := h.both_sides sw other
  obtain ⟨y,g⟩ := b.bank low ref mid
  exact ⟨e,r,Q,y,g,ref,g.three ref mid⟩
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z : Seq}
  {a i j t k m n q r J X Y : ℕ}
namespace Duet
variable (h : Duet w A C R S B M L e price Q 1 δ)
include h

/- The six-trip case -/

lemma gate_test (lo : 3 ≤ t) (hi : t ≤ 6)
    (one : z 0 ≠ Q 1) (top : z 0 ≠ Q (cap w C S))
    (pre : ∀ j, 0 < j → j < t → z j = if j%2 = 0 then Q (cap w C S) else Q 1)
    (b : Bid w A e (spanLabel e) z a t i l p s f B q r) :
    q = 1 ∨ t = 6 ∧ q = 2 ∧ r = 0 := by
  have := b.width
  have := b.tag
  have := b.positive
  by_cases small : q = 1
  · exact Or.inl small
  right
  have size : 3*q ≤ t+r := by
    by_contra! bad
    have eq := b.copies h.literal (k := 0) (by omega) (by omega)
    rw [Nat.zero_add,pre q (by omega) (by omega)] at eq
    split at eq
    · exact top eq
    exact one eq
  have : q = 2 := by omega
  subst q
  by_cases zero : r = 0
  · exact ⟨by omega,rfl,zero⟩
  have : r = 1 := by omega
  subst r
  have maxi : spanLabel e (a+4) = Q (cap w C S) :=
    (b.agree 4 (by omega)).trans (pre 4 (by omega) (by omega))
  exfalso
  rcases (show t = 5 ∨ t = 6 by omega) with rfl|rfl
  · have cmp : spanLabel e (a+5-2+1) = Q (cap w C S) := by
      rwa [show a+5-2+1 = a+4 by omega]
    have := h.peak_count cmp
    have := h.high
    have := h.partial_many b.win (by omega) (by omega)
    have := h.count_bound (a+5+1-3*2)
    omega
  exact h.full b.win (by rwa [show a+6-2 = a+4 by omega])

theorem gate_bid (live : Often (spanLabel e) z 7)
    (cheap : ∀ j, 3 ≤ j → j < 7 → Cheapest (spanLabel e) price z j)
    (one : z 0 ≠ Q 1) (top : z 0 ≠ Q (cap w C S))
    (win : z 1 = Q 1) (next : z 2 = Q (cap w C S)) :
    ∃ a i l p s f, z 4 = Q (cap w C S) ∧ z 5 = Q 1 ∧
      Bid w A e (spanLabel e) z a 6 i l p s f B 2 0 := by
  have pre : ∀ j, 0 < j → j < 6 → z j = if j%2 = 0 then Q (cap w C S) else Q 1 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro pos hi
      by_cases first : j = 1
      · subst j
        exact win
      by_cases second : j = 2
      · subst j
        exact next
      have old : ∀ k, 0 < k → k < j → z k = if k%2 = 0 then Q (cap w C S) else Q 1 :=
        fun k gt lt => ih k lt gt (by omega)
      have v : Routine w A e price z B j := by
        refine ⟨live.shortenWord (by omega),cheap _ (by omega) (by omega),?_⟩
        intro a i l p s f q r b
        exact (h.gate_test (by omega) (by omega) one top old b).resolve_right (by omega)
      rcases (show j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl|rfl|rfl
      · exact h.takeW (t := 1) v win next
      · exact h.takeN (t := 2) next (old 3 (by omega) (by omega)) h.high le_rfl v
      exact h.takeW (t := 3) v (old 3 (by omega) (by omega)) (old 4 (by omega) (by omega))
  have four : z 4 = Q (cap w C S) := pre 4 (by omega) (by omega)
  have five : z 5 = Q 1 := pre 5 (by omega) (by omega)
  by_contra bad
  apply h.noEnd live win next (pre 3 (by omega) (by omega)) four five
  refine h.takeN (t := 4) four five h.high le_rfl ⟨live,cheap 6 (by omega) (by omega),?_⟩
  intro a i l p s f q r b
  rcases h.gate_test (by omega) le_rfl one top pre b with eq|⟨_,rfl,rfl⟩
  · exact eq
  exact (bad ⟨a,i,l,p,s,f,four,five,b⟩).elim
end Duet
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z : Seq}
  {a i j t k m n q r J X Y : ℕ}
namespace Bank
variable (h : Bank w A C R S B M L e price Q y)
include h

theorem no_gate (p₀ : Three w C A (cap w C S) m 1) (mid : 2 ≤ m)
    (live : Often (spanLabel e) z n) (fit : t+2 < n)
    (prev : z t = spanLabel e j) (self : counts w C e j = 0)
    (win : z (t+1) = Q 1) (peak : z (t+2) = Q (cap w C S)) : False := by
  obtain ⟨δ,d⟩ := h.duet
  have seed := live.shift (i := t) (k := 3) (by omega)
  obtain ⟨x,v,old,least⟩ := seed.walk h.finite price (k := 7) (by omega)
  have head : x 0 = spanLabel e j := (old 0 (by omega)).trans prev
  have one : x 0 ≠ Q 1 := fun eq => by
    have := h.winner (head.symm.trans eq)
    omega
  have top : x 0 ≠ Q (cap w C S) := fun eq => by
    have := h.peak_count (head.symm.trans eq)
    have := h.cap_two
    omega
  obtain ⟨a,i,l,p,s,f,four,five,u⟩ := d.gate_bid v least one top
    ((old 1 (by omega)).trans win) ((old 2 (by omega)).trans peak)
  have up := u.comparator h.rank
  rw [show 6-2 = 4 by decide,four] at up
  have last := h.escape (t := 4) p₀ mid v four five (u.agree 6 le_rfl) up
  have split := u.win.fork
  have cp := u.sourceC h.actual h.basic rfl (by decide)
  rw [show a+6-2 = a+4 by omega] at split cp
  rw [show 6-3*2 = 0 by decide,Nat.add_zero] at cp
  have pay : Payment w A C e 0 (cap w C S) 0 s :=
    ⟨a,a+4,a+6,(h.count_unique ((u.agree 0 (by omega)).trans head)).trans self,
      h.peak_count ((u.agree 4 (by omega)).trans four),last,split,cp⟩
  have := h.cap_two
  have := h.self_clip pay (by omega)
  omega
end Bank
end Alternating

namespace F1.WindowDigits

/- Encoding a bounded return history by decimal digits -/

private def digit (w i : ℕ) : ℕ := w / 10^i % 10
private def read (w j : ℕ) : ℕ := digit w (j-1)
private def echo (w q m : ℕ) : Bool := w % 10^m == (w / 10^q) % 10^m
private def append (w x : ℕ) : ℕ := w*10 + x
private def packed (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => append (packed d t) (d t)
lemma shift (w q i : ℕ) : digit (w / 10^q) i = digit w (q+i) := by
  unfold digit
  rw [Nat.div_div_eq_div_mul,pow_add]
lemma strip (w i : ℕ) : digit w (i+1) = digit (w/10) i := by
  simpa only [pow_one,Nat.add_comm 1 i] using (shift w 1 i).symm
lemma split_low (w n : ℕ) : w % 10^(n+1) = w%10 + 10*((w/10) % 10^n) := by
  have eq := Nat.mod_add_div w (10^(n+1))
  have sub := Nat.mod_add_div (w/10) (10^n)
  rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_assoc] at eq
  rw [pow_succ']
  omega
lemma same_low (u v n : ℕ) :
    u % 10^n = v % 10^n ↔ ∀ i < n, digit u i = digit v i := by
  induction n generalizing u v with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [split_low,split_low]
    constructor
    · intro e i lo
      cases i with
      | zero =>
        simp only [digit,pow_zero,Nat.div_one]
        omega
      | succ i =>
        rw [strip,strip]
        exact (ih (u/10) (v/10)).mp (by omega) i (by omega)
    · intro h
      have low := h 0 (by omega)
      simp only [digit,pow_zero,Nat.div_one] at low
      have high := (ih (u/10) (v/10)).mpr (fun i hi => by
        rw [← strip,← strip]
        exact h _ (by omega))
      rw [low,high]

theorem echo_iff {w q m : ℕ} :
    echo w q m = true ↔ ∀ j, 0 < j → j ≤ m → read w j = read w (j+q) := by
  rw [echo,beq_iff_eq,same_low]
  constructor
  · intro h j pos le
    have eq := h (j-1) (by omega)
    rw [shift,show q+(j-1) = j+q-1 by omega] at eq
    exact eq
  intro h i lt
  have eq := h (i+1) (by omega) (by omega)
  rw [shift]
  rwa [read,read,show i+1+q-1 = q+i by omega] at eq
lemma read_append {w j x : ℕ} (small : x < 10) (pos : 0 < j) :
    read (append w x) (j+1) = read w j := by
  rw [read,read,show j+1-1 = j-1+1 by omega,strip,append,
    show (w*10+x)/10 = w by omega]
lemma read_packed {d : ℕ → ℕ} {t j : ℕ} (small : ∀ i < t, d i < 10)
    (pos : 0 < j) (le : j ≤ t) : read (packed d t) j = d (t-j) := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    have end_ := small t (by omega)
    cases j with
    | zero => omega
    | succ j =>
      rw [packed,show t+1-(j+1) = t-j by omega]
      by_cases zero : j = 0
      · subst j
        simp only [read,digit,append,Nat.sub_zero,Nat.sub_self,pow_zero,Nat.div_one]
        omega
      rw [read_append end_ (by omega)]
      exact ih (fun i l => small _ (by omega)) (by omega) (by omega)
end F1.WindowDigits

namespace F1.LowWalk
open WindowDigits
private def heavier (u v : ℕ) : Bool :=
  decide (u = v ∨ u = 0 ∧ 1 ≤ v ∧ v ≤ 3 ∨ u = 4 ∧ v = 0)
private def blocked (w t : ℕ) : Bool :=
  (List.range (t/3+1)).any fun q =>
    decide (0 < q) && heavier (read w (3*q)) (read w (2*q)) && echo w q (2*q-1)
private def usual (w y : ℕ) : ℕ :=
  if 2 ≤ read w 1 then read w 1 - 1 else
    if read w 1 = 0 ∧ read w 2 = 0 then y else 0
private def source (w y d q r : ℕ) : Bool :=
  let x := read w q
  let u := read w (3*q-r)
  if r = 0 then
    decide ((x = 0 → u = 1 → y = 1 → d = 1) ∧
            (x = 0 → u = 3 → y = 2 → d ≠ 2))
  else
    let c := read w (q-1)
    decide ((c = 0 → u = 4) ∧ (x = 3 → c = 2 → u ≠ 0))
private def test (w t y d q r : ℕ) : Bool :=
  decide (2*q ≤ t+r ∧ read w q ≠ 1) &&
  echo w q (min (t-q) (2*q-1-r)) &&
  decide (r = 1 → (read w q = 2 → d = 1) ∧ (read w q = 0 → d = 4)) &&
  (decide (t+r < 3*q) || source w y d q r)
private def exception (w t y d : ℕ) : Bool :=
  (List.range ((t+1)/2+1)).any fun q =>
    decide (2 ≤ q) && (test w t y d q 0 || test w t y d q 1)
private def allow (w t y d : ℕ) : Bool :=
  decide (2 ≤ y → read w 1 = 0 → read w 2 = 1 → d ≠ 4) &&
  (decide (d = usual w y) || (decide (read w 1 ≤ 1) && exception w t y d))
private def closes (y : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,w,t => blocked w t
  | fuel+1,w,t => blocked w t || (List.range 5).all fun d =>
      (!allow w t y d) || (decide (d < 4) && closes y fuel (append w d) (t+1))
private def Small (d : ℕ → ℕ) (t : ℕ) : Prop := ∀ i, 0 < i → i < t → d i < 4

private structure Play (d : ℕ → ℕ) (y start n : ℕ) : Prop where
  range : ∀ i < n, d i ≤ 4
  live : ∀ t, start ≤ t → t ≤ n → Small d t → blocked (packed d t) t = false
  step : ∀ t, start ≤ t → t < n → Small d t → allow (packed d t) t y (d t) = true

theorem Play.impossible {d : ℕ → ℕ} {y start n t fuel : ℕ}
    (v : Play d y start n) (lo : start ≤ t) (fit : t+fuel ≤ n)
    (small : Small d t) (pass : closes y fuel (packed d t) t = true) : False := by
  induction fuel generalizing t with
  | zero =>
    rw [closes,v.live _ lo (by omega) small] at pass
    contradiction
  | succ fuel ih =>
    rw [closes,v.live _ lo (by omega) small,Bool.false_or,List.all_eq_true] at pass
    have bound := v.range t (by omega)
    have next := pass (d t) (List.mem_range.mpr (by omega))
    rw [v.step _ lo (by omega) small,Bool.not_true,Bool.false_or,
      Bool.and_eq_true,decide_eq_true_eq] at next
    refine ih (t := t+1) (by omega) (by omega) ?_ next.2
    intro i pos lt
    rcases lt_or_eq_of_le (show i ≤ t by omega) with l|rfl
    · exact small i pos l
    exact next.1
end F1.LowWalk

namespace F1.LowWalk
open WindowDigits

private structure Trial (d : ℕ → ℕ) (y t q r : ℕ) : Prop where
  big : 2 ≤ q
  tag : r ≤ 1
  width : 2*q ≤ t+r
  copies : ∀ k, t+1+r ≤ k+3*q → k+q < t → d k = d (k+q)
  below : d (t-q) ≠ 1
  partial_t : r = 1 → d (t-q) = 2 → d t = 1
  partial_w : r = 1 → d (t-q) = 0 → d t = 4
  jump : r = 1 → 3*q ≤ t+1 → d (t-q+1) = 0 → d (t+1-3*q) = 4
  shrink : r = 1 → 3*q ≤ t+1 → d (t-q) = 3 → d (t-q+1) = 2 → d (t+1-3*q) ≠ 0
  mandatory : r = 0 → 3*q ≤ t → d (t-q) = 0 → d (t-3*q) = 1 → y = 1 → d t = 1
  half : r = 0 → 3*q ≤ t → d (t-q) = 0 → d (t-3*q) = 3 → y = 2 → d t ≠ 2
variable {d : ℕ → ℕ} {y t q r : ℕ}

theorem Trial.tested (v : Trial d y t q r) (fit : ∀ i < t, d i < 10) :
    test (packed d t) t y (d t) q r = true := by
  have := v.tag
  have := v.width
  have := v.big
  have digit_at (j : ℕ) (lo : 0 < j) (hi : j ≤ t) :
      read (packed d t) j = d (t-j) := read_packed fit lo hi
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,and_assoc]
  refine ⟨v.width,by rw [digit_at q (by omega) (by omega)]; exact v.below,
    echo_iff.mpr ?_,?_,?_⟩
  · intro j pos le
    rw [digit_at j pos (by omega),digit_at (j+q) (by omega) (by omega)]
    have cp := v.copies (t-(j+q)) (by omega) (by omega)
    rw [show t-(j+q)+q = t-j by omega] at cp
    exact cp.symm
  · intro eq
    rw [digit_at q (by omega) (by omega)]
    exact ⟨v.partial_t eq,v.partial_w eq⟩
  rcases lt_or_ge (t+r) (3*q) with lt|le
  · exact Or.inl lt
  right
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · simp only [source,Nat.sub_zero,ite_true,decide_eq_true_eq]
    rw [digit_at q (by omega) (by omega),digit_at (3*q) (by omega) (by omega)]
    exact ⟨v.mandatory rfl le,v.half rfl le⟩
  simp only [source,if_neg (by decide : (1:ℕ) ≠ 0),decide_eq_true_eq]
  rw [digit_at q (by omega) (by omega),digit_at (3*q-1) (by omega) (by omega),
    digit_at (q-1) (by omega) (by omega),show t-(q-1) = t-q+1 by omega,
    show t-(3*q-1) = t+1-3*q by omega]
  exact ⟨v.jump rfl le,v.shrink rfl le⟩

theorem Trial.accepted (v : Trial d y t q r) (fit : ∀ i < t, d i < 10) :
    exception (packed d t) t y (d t) = true := by
  have := v.tag
  have := v.width
  rw [exception,List.any_eq_true]
  refine ⟨q,List.mem_range.mpr (by omega),?_⟩
  rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
  refine ⟨v.big,?_⟩
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · exact Or.inl (v.tested fit)
  exact Or.inr (v.tested fit)
end F1.LowWalk

namespace F1.LowWalk
open WindowDigits
private def ordinary (d : ℕ → ℕ) (y t : ℕ) : ℕ :=
  if 2 ≤ d (t-1) then d (t-1) - 1 else
    if d (t-1) = 0 ∧ d (t-2) = 0 then y else 0

private structure Legal (d : ℕ → ℕ) (y start n : ℕ) : Prop where
  begin_ : 3 ≤ start
  range : ∀ i < n, d i ≤ 4
  safe : ∀ a q, 0 < q → a+3*q ≤ n → Small d (a+3*q) →
    (d a = d (a+q) ∨ d a = 0 ∧ 1 ≤ d (a+q) ∧ d (a+q) ≤ 3 ∨
      d a = 4 ∧ d (a+q) = 0) →
    (∀ i, 0 < i → i < 2*q → d (a+i) = d (a+i+q)) → False
  gate : ∀ t, start ≤ t → t < n → Small d t →
    2 ≤ y → d (t-1) = 0 → d (t-2) = 1 → d t ≠ 4
  rule : ∀ t, start ≤ t → t < n → Small d t →
    d t ≠ ordinary d y t → d (t-1) ≤ 1 ∧ ∃ q r, Trial d y t q r
namespace Legal
variable {d : ℕ → ℕ} {y start n t : ℕ}
variable (h : Legal d y start n)
include h
lemma ready (fit : t ≤ n) : ∀ i < t, d i < 10 := by
  intro i hi
  have := h.range i (by omega)
  omega
lemma lives (fit : t ≤ n) (small : Small d t) : blocked (packed d t) t = false := by
  by_contra bad
  have yes : blocked (packed d t) t = true := by
    cases eq : blocked (packed d t) t with
    | false => exact (bad eq).elim
    | true => rfl
  rw [blocked,List.any_eq_true] at yes
  obtain ⟨q,le,v⟩ := yes
  simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at v
  rw [List.mem_range] at le
  obtain ⟨pos,heavy,raw⟩ := v
  have digits := h.ready fit
  rw [heavier,decide_eq_true_eq,read_packed digits (by omega : 0 < 3*q) (by omega),
    read_packed digits (by omega : 0 < 2*q) (by omega)] at heavy
  apply h.safe (t-3*q) q pos (by omega) (by rwa [Nat.sub_add_cancel (by omega : 3*q ≤ t)])
  · rwa [show t-3*q+q = t-2*q by omega]
  intro i lo hi
  have eq := echo_iff.mp raw (2*q-i) (by omega) (by omega)
  rw [read_packed digits (by omega) (by omega),read_packed digits (by omega) (by omega),
    show t-(2*q-i) = t-3*q+i+q by omega,show t-(2*q-i+q) = t-3*q+i by omega] at eq
  exact eq.symm

theorem play : Play d y start n := by
  refine ⟨h.range,fun _ _ fit sm => h.lives fit sm,?_⟩
  intro t lo fit sm
  have := h.begin_
  have valid := h.ready fit.le
  have last := read_packed valid (by decide : 0 < 1) (by omega)
  have prev := read_packed valid (by decide : 0 < 2) (by omega)
  simp only [allow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,usual,last,prev]
  refine ⟨h.gate t lo fit sm,?_⟩
  by_cases eq : d t = ordinary d y t
  · exact Or.inl eq
  obtain ⟨low,q,r,v⟩ := h.rule t lo fit sm eq
  exact Or.inr ⟨low,v.accepted valid⟩
end Legal
end F1.LowWalk

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}

private structure Graded (w : Line) (A C : Marker) (e : ℕ → ℤ) (price : Seq) (J i u : ℕ) : Prop where
  bound : u ≤ 4
  small : u = 0 ↔ counts w C e i = 1
  high : u = 4 ↔ 1 < counts w C e i
  chain : counts w C e i = 0 → Rise w A C e price J i (u-1)
lemma Graded.self {u : ℕ} (v : Graded w A C e price J i u) :
    counts w C e i = 0 ↔ 1 ≤ u ∧ u ≤ 3 := by
  have := v.bound
  have := v.small
  have := v.high
  omega

private structure Scale (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (D : Seq) : Prop
    extends Book w A C R S B M L e price Q 1 where
  summit : Greatest (spanLabel e) price J
  grade : ∀ i, Graded w A C e price J i (D (spanLabel e i))

theorem Book.scale (h : Book w A C R S B M L e price Q 1)
    (g : Greatest (spanLabel e) price J) :
    ∃ D, Scale w A C R S B M L e price Q J D := by
  have make (X : ℕ) : ∃ u, ∀ i, spanLabel e i = X → Graded w A C e price J i u := by
    by_cases seen : ∃ i, spanLabel e i = X
    · obtain ⟨j,rfl⟩ := seen
      rcases Nat.eq_zero_or_pos (counts w C e j) with zero|pos
      · obtain ⟨n,v⟩ := h.block g zero
        have := h.rise_bound g v
        refine ⟨n+1,?_⟩
        intro i eq
        have self := (h.count_unique eq).trans zero
        obtain ⟨m,u⟩ := h.block g self
        have tie := h.rise_eq u v eq
        subst m
        exact ⟨by omega,by omega,by omega,fun _ => u⟩
      by_cases one : counts w C e j = 1
      · refine ⟨0,?_⟩
        intro i eq
        have := h.count_unique eq
        exact ⟨by omega,by omega,by omega,fun bad => by omega⟩
      refine ⟨4,?_⟩
      intro i eq
      have := h.count_unique eq
      exact ⟨by omega,by omega,by omega,fun bad => by omega⟩
    exact ⟨0,fun i eq => (seen ⟨i,eq⟩).elim⟩
  choose D v using make
  exact ⟨D,h,g,fun i => v _ i rfl⟩
namespace Scale
variable (h : Scale w A C R S B M L e price Q J D)
include h
lemma winner_digit : D (Q 1) = 0 := by
  obtain ⟨i,_,eq⟩ := h.head 0
  rw [← eq]
  exact (h.grade i).small.mpr (h.winner eq)
lemma top_digit : D (Q (cap w C S)) = 4 := by
  obtain ⟨i,_,eq⟩ := h.counted (by have := h.cap_two; omega : 0 < cap w C S) le_rfl 0
  rw [← eq]
  exact (h.grade i).high.mpr (by rw [h.peak_count eq]; exact h.cap_two)
lemma at_zero (z : D (spanLabel e i) = 0) : spanLabel e i = Q 1 :=
  h.atCount ((h.grade i).small.mp z) (by omega)
lemma at_one : D (spanLabel e i) = 1 ↔ spanLabel e i = J := by
  constructor
  · intro one
    have c := ((h.grade i).chain ((h.grade i).self.mpr (by omega))).last
    rwa [one,show 1-1 = 0 by omega,Nat.add_zero] at c
  intro eq
  have self := h.isSelf h.summit eq
  have := (h.grade i).self.mp self
  by_contra ne
  have v := (h.grade i).chain self
  have up := v.inc 0 (by omega)
  rw [Nat.add_zero,eq] at up
  exact up.not_ge (h.summit.peak _)
end Scale
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Scale
variable (h : Scale w A C R S B M L e price Q J D)
include h
lemma tail_digit (left : counts w C e i = 0) (right : counts w C e j = 0)
    (le : D (spanLabel e j) ≤ D (spanLabel e i)) :
    spanLabel e (i+(D (spanLabel e i)-D (spanLabel e j))) = spanLabel e j := by
  have := (h.grade j).self.mp right
  obtain ⟨a,v⟩ := ((h.grade i).chain left).suffix
  obtain ⟨b,u⟩ := ((h.grade j).chain right).suffix
  have eq := h.copy_suffix v u (k := D (spanLabel e j)-1) (by omega) le_rfl
  rwa [Nat.sub_self,Nat.add_zero,show D (spanLabel e i)-1-(D (spanLabel e j)-1) =
    D (spanLabel e i)-D (spanLabel e j) by omega] at eq
lemma same_digit (eq : D (spanLabel e i) = D (spanLabel e j))
    (small : D (spanLabel e j) < 4) : spanLabel e i = spanLabel e j := by
  by_cases win : D (spanLabel e j) = 0
  · exact (h.at_zero (eq.trans win)).trans (h.at_zero win).symm
  have same := h.tail_digit (i := i) (j := j) ((h.grade i).self.mpr (by omega))
    ((h.grade j).self.mpr (by omega)) eq.ge
  rwa [eq,Nat.sub_self,Nat.add_zero] at same
lemma earlier (left : counts w C e i = 0) (right : counts w C e j = 0)
    (le : D (spanLabel e j) ≤ D (spanLabel e i)) :
    price (spanLabel e i) ≤ price (spanLabel e j) := by
  have := (h.grade j).self.mp right
  rcases le.eq_or_lt with eq|lt
  · exact (congrArg price (h.same_digit eq.symm (by omega))).le
  have inc := ((h.grade i).chain left).lt
    (k := D (spanLabel e i)-D (spanLabel e j)) (by omega) (by omega)
  rw [h.tail_digit left right le] at inc
  exact inc.le
lemma rises (left : counts w C e i = 0)
    (up : price (spanLabel e i) < price (spanLabel e j)) :
    1 ≤ D (spanLabel e j) ∧ D (spanLabel e j) < D (spanLabel e i) := by
  have right : counts w C e j = 0 := by
    by_contra! bad
    exact up.not_ge (h.prefers j i (by omega) left).le
  exact ⟨((h.grade j).self.mp right).1,lt_of_not_ge fun le =>
    up.not_ge (h.earlier right left le)⟩
lemma down (gt : 2 ≤ D (spanLabel e i)) (le : D (spanLabel e i) ≤ 3) :
    D (spanLabel e (i+1)) = D (spanLabel e i)-1 := by
  have left := (h.grade i).self.mpr (by omega)
  have u := (h.grade i).chain left
  have hi := h.rises left (u.inc 0 (by omega))
  simp only [Nat.add_zero] at hi
  by_contra ne
  have step := u.inc 1 (by omega)
  have eq := (h.at_one (i := i+1)).mp (by omega)
  rw [eq] at step
  exact step.not_ge (h.summit.peak _)
lemma last_digit : D J = 1 := by
  obtain ⟨i,_,eq⟩ := h.summit.live 0
  rw [← eq]
  exact h.at_one.mpr eq
end Scale
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}

private structure Response (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (D : Seq) (Y : ℕ) (α : ℤ) : Prop
    extends Scale w A C R S B M L e price Q J D where
  turn : Turn (spanLabel e) price J (Q 1) Y
  key : KeyAt w A e price Y α
  digit : 1 ≤ D Y ∧ D Y ≤ 3
  restored : ∀ i j, spanLabel e i = J → spanLabel e j = Q 1 →
    Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-α)

theorem Scale.response (h : Scale w A C R S B M L e price Q J D)
    (low : Shadow w C L) :
    ∃ Y α, Response w A C R S B M L e price Q J D Y α := by
  obtain ⟨Y,tr,late⟩ := h.first_exit h.summit
  obtain ⟨a,s,_,u⟩ := late 0
  have z := (h.inner_exit low h.summit u).2.2.2
  have self := h.isSelf h.summit u.begin_
  have one := h.winner u.two
  have short := h.self_short self (j := a+2) (by omega)
  rw [u.begin_,u.two] at short
  refine ⟨Y,s,h,tr,h.key_of_turn tr short ?_,?_,?_⟩
  · intro i s' v
    exact forkUnique v.fork (h.relocate u.fork
      (u.next.trans v.next.symm) (u.two.trans v.two.symm))
  · rw [← u.next]
    exact (h.grade _).self.mp z
  intro i j left right
  have := h.winner right
  have := h.labelSize right
  have := h.labelSize u.two
  have : e (a+2+1) = e (a+3) := rfl
  rw [show e (j+1)-e j-s = e (a+3)-e (a+2)-s by omega]
  exact h.switchK (i := a) (j := a+2) (r := i) (t := j) u.restore (by omega)
    (u.begin_.trans left.symm) (by omega)
namespace Response
variable (h : Response w A C R S B M L e price Q J D Y α)
include h

theorem force_last (left : D (spanLabel e i) = 1) (win : D (spanLabel e j) = 0)
    (fo : ForkAt w A (e k) (e (k+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s))
    (last : D Y = 1) : D (spanLabel e k) = 1 := by
  have one := h.at_one.mp left
  have eq := cp.unique (h.restored i j one (h.at_zero win))
  rw [show s = α by omega] at fo
  obtain ⟨b,_,_,_,_,hit⟩ := h.turn.word 0
  have jy : Y = J := by
    rw [← hit]
    exact h.at_one.mp (by rwa [hit])
  by_contra ne
  have lt : price (spanLabel e k) < price Y := by
    rw [jy,← one]
    by_contra! bad
    have eq := h.rank.separates i k (le_antisymm bad (by rw [one]; exact h.summit.peak _))
    exact ne (by rw [← eq,left])
  have lower := h.key i k (one.trans jy.symm) lt
  have := lower.low
  have := fo.high
  omega
end Response
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Response
variable (h : Response w A C R S B M L e price Q J D Y α)
include h
lemma before_pair (low : Shadow w A L)
    (one : spanLabel e (i+1) = Q 1) (two : spanLabel e (i+2) = Q 1) :
    spanLabel e i = J := by
  have first := h.winner one
  refine h.lastSelf h.summit ?_ (by omega)
  rcases lt_trichotomy (counts w C e i) 1 with lt|eq|gt
  · omega
  · exfalso
    have start := h.atCount eq (by omega)
    apply h.literal.noCube h.actual h.basic i 1 (by omega)
    intro k le
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact start.trans one.symm
    exact one.trans two.symm
  have := h.afterDouble (i := i) (by omega) (one.trans two.symm)
  have := low (h.late (i+3)) (h.step (i+3)).start
  omega

theorem pair_response (v : Routine w A e price z B (t+3))
    (start : z t = J) (one : z (t+1) = Q 1) (two : z (t+2) = Q 1) :
    z (t+3) = Y := by
  by_contra ne
  have live : Four (spanLabel e) J (Q 1) (Q 1) (z (t+3)) := by
    intro N
    obtain ⟨a,late,cp⟩ := v.live N
    refine ⟨a+t,by omega,(cp t (by omega)).trans start,?_,?_,?_⟩
    · rw [Nat.add_assoc]
      exact (cp _ (by omega)).trans one
    · rw [Nat.add_assoc]
      exact (cp _ (by omega)).trans two
    rw [Nat.add_assoc]
    exact cp _ (by omega)
  have seen : Present (spanLabel e) Y := by
    intro N
    obtain ⟨a,late,_,_,_,eq⟩ := h.turn.word N
    exact ⟨a+3,by omega,eq⟩
  obtain ⟨a,i,l,p,s,f,r,hit,b⟩ := h.bidAt v seen (h.turn.least _ live) ne
  have head := (b.agree t (by omega)).trans start
  have win := (b.agree (t+2) (by omega)).trans two
  have zero : r = 0 := by
    by_contra! bad
    have := b.tag
    have : r = 1 := by omega
    subst r
    have first := h.winner ((b.agree (t+1) (by omega)).trans one)
    have sec := h.winner win
    rw [← Nat.add_assoc] at sec
    have u := b.win
    rw [show a+(t+3) = a+(t+1)+2 by omega] at u
    have less := h.partial_one (i := a+(t+1)) u (by
      rw [show a+(t+1)+1 = a+t+2 by omega]; omega)
    rw [show a+(t+1)+1 = a+t+2 by omega,first,sec] at less
    omega
  have cp := b.sourceC h.actual h.basic zero (by omega)
  have fo := b.win.fork
  rw [show a+(t+3)-1 = a+(t+2) by omega] at cp fo
  rw [show t+3-3*1 = t by omega] at cp
  have lag := cp.unique (h.restored _ _ head win)
  have self := (h.grade i).self.mpr (by rw [hit]; exact h.digit)
  have lower := h.key i (a+(t+2)) hit (by
    rw [← hit]
    exact h.prefers _ _ (by rw [h.winner win]; omega) self)
  have := forkUnique fo (forkChain b.initial lower)
  have := b.win.pay.shift
  have high := lower.high
  rw [show α = l by omega,b.initial.low] at high
  omega
end Response
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Response
variable (h : Response w A C R S B M L e price Q J D Y α)
include h

theorem not_middle (left : D (spanLabel e i) = 3) (win : D (spanLabel e j) = 0)
    (fo : ForkAt w A (e k) (e (k+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s))
    (middle : D Y = 2) : D (spanLabel e k) ≠ 2 := by
  intro target
  have self := (h.grade i).self.mpr (by omega)
  have next := h.down (i := i) (by omega) (by omega)
  have up := ((h.grade i).chain self).inc 0 (by omega)
  obtain ⟨a,_,_,_,_,hit⟩ := h.turn.word 0
  have chosen : spanLabel e (i+1) = Y := by
    rw [← hit]
    apply h.same_digit <;> rw [hit] <;> omega
  have picked : spanLabel e k = Y :=
    (h.same_digit (j := i+1) (by omega) (by omega)).trans chosen
  have first := h.key (i+1) i chosen (by rw [← chosen]; exact up)
  have early := (h.rank.lower j k).mpr ⟨s,fo⟩
  have second := h.key k j picked (by rwa [← picked])
  have same := forkUnique fo second
  have pos := (h.grade j).small.mp win
  have recpt := h.selfReceipt h.summit self
    (fun eq => by have := h.at_one.mpr eq; omega) first (j := j) (by omega)
  have len := recpt.unique cp
  obtain ⟨_,_,_,limit⟩ := h.exactBoundary (i := i) (j := j) (by omega)
  have := (limit _ recpt.copy).1
  have front := h.relocate second (picked.trans chosen.symm) rfl
  exact half_impossible h.best.left (h.step i) (h.step j) (by omega)
    (by omega) (first.common.flip.trans front.common) recpt.copy
end Response
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Scale
variable (h : Scale w A C R S B M L e price Q J D)
include h
lemma before_middle (left : D (spanLabel e i) = 3) (mid : D (spanLabel e j) = 2)
    (fo : ForkAt w A (e b) (e (b+1)) (e i) (e (i+1)) s)
    (step : ForkAt w A (e j) (e (j+1)) (e i) (e (i+1)) δ) : s ≤ δ := by
  have up := (h.rank.lower i b).mpr ⟨s,fo⟩
  have more := h.rises ((h.grade i).self.mpr (by omega)) up
  have le := h.earlier (i := j) (j := b)
    ((h.grade j).self.mpr (by omega)) ((h.grade b).self.mpr (by omega)) (by omega)
  rcases le.eq_or_lt with eq|lt
  · exact (forkUnique fo (h.relocate step (h.rank.separates _ _ eq) rfl)).le
  obtain ⟨l,p⟩ := (h.rank.lower _ _).mp lt
  exact (forkUnique fo (forkChain p step)).le.trans (min_le_right _ _)
lemma larger_remainder (left : D (spanLabel e i) = 3)
    (fo : ForkAt w A (e b) (e (b+1)) (e i) (e (i+1)) s)
    (last : ForkAt w A (e (i+2)) (e (i+3)) (e (i+1)) (e (i+2)) δ) :
    e (i+2)-e (i+1)-δ < e (i+1)-e i-s := by
  obtain ⟨m,off⟩ := h.available
  obtain ⟨n,room⟩ := h.toTrace.beyond A.len
  obtain ⟨j,late,eq⟩ := h.present i (max m n)
  have head : D (spanLabel e j) = 3 := by rwa [eq]
  have self := (h.grade j).self.mpr (by omega)
  have mid : D (spanLabel e (j+1)) = 2 := by
    rw [h.down (i := j) (by omega) (by omega),head]
  have next := h.down (i := i) (by omega) (by omega)
  have next' := h.down (i := i+1) (by omega) (by omega)
  have mid' := h.down (i := j+1) (by omega) (by omega)
  have eq₁ := h.same_digit (i := i+1) (j := j+1) (by omega) (by omega)
  rw [show i+1+1 = i+2 by omega] at next'
  rw [show j+1+1 = j+2 by omega] at mid'
  have eq₂ := h.same_digit (i := i+2) (j := j+2) (by omega) (by omega)
  have first := ((h.grade j).chain self).inc 0 (by omega)
  obtain ⟨k,step⟩ := (h.rank.lower j (j+1)).mp first
  have early := h.before_middle head mid (h.relocate fo rfl eq.symm) step
  have v := h.slope h.summit off (by omega) self step (h.relocate last eq₂ eq₁)
  have good := h.basic.trans (h.strict.monotone (Nat.zero_le j))
  have short := v.shorter h.actual h.best.left good
  have small := v.tail_short h.actual h.best.left good
    (room.trans (h.strict.monotone (by omega))) (sub_pos.mpr short)
    (by omega)
  have := ((h.literal.code _ _).mp eq).1
  have := ((h.literal.code _ _).mp eq₁).1
  have := step.bound
  have ei : e (i+1+1) = e (i+2) := rfl
  have ej : e (j+1+1) = e (j+2) := rfl
  omega
lemma no_clipped_s (left : D (spanLabel e i) = 3)
    (win : D (spanLabel e j) = 0)
    (fo : ForkAt w A (e b) (e (b+1)) (e i) (e (i+1)) s)
    (cp : Restored w (e (j+1)) (e (i+2)) (e (i+2)-(e i+s))) : False := by
  have self := (h.grade i).self.mpr (by omega)
  have mid := h.down (i := i) (by omega) (by omega)
  have chain := (h.grade i).chain self
  obtain ⟨δ,k⟩ := (h.rank.lower (i+1) (i+2)).mp (chain.inc 1 (by omega))
  have diff := h.larger_remainder left fo k
  have one := (h.grade j).small.mp win
  have recpt := h.selfReceipt h.summit (chain.self 1 (by omega))
    (fun eq => by have := h.at_one.mpr eq; omega) k (j := j) (by omega)
  have := recpt.unique cp.swapEnds
  have ei : e (i+1+1) = e (i+2) := rfl
  omega
end Scale
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Response
variable (h : Response w A C R S B M L e price Q J D Y α)
include h

theorem trial (u : Bid w A e (spanLabel e) z a t i l p s f B q r)
    (big : 2 ≤ q) : F1.LowWalk.Trial (D ∘ z) (D Y) t q r := by
  have := u.le
  have cmp : spanLabel e (a+t-q) = z (t-q) := by
    rw [show a+t-q = a+(t-q) by omega,u.agree _ (by omega)]
  have nxt : spanLabel e (a+t-q+1) = z (t-q+1) := by
    rw [show a+t-q+1 = a+(t-q+1) by omega,u.agree _ (by omega)]
  have out := u.agree t le_rfl
  have lt := (h.rank.lower _ _).mpr ⟨s,u.win.fork⟩
  have back (le : 3*q ≤ t+1) : spanLabel e (a+t+1-3*q) = z (t+1-3*q) := by
    rw [show a+t+1-3*q = a+(t+1-3*q) by omega,u.agree _ (by omega)]
  refine ⟨big,u.tag,u.width,fun _ lo hi => congrArg D (u.copies h.literal lo hi),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro same
    have one := h.at_one (i := a+t-q) |>.mp (by rwa [cmp])
    rw [one] at lt
    exact lt.not_ge (h.summit.peak _)
  · intro _ left
    have two : D (spanLabel e (a+t-q)) = 2 := by rw [cmp]; exact left
    have up := h.rises ((h.grade (a+t-q)).self.mpr (by omega)) lt
    change D (z t) = 1
    rw [← out]
    omega
  · intro one left
    subst r
    have cnt := (h.grade (a+t-q)).small.mp (by rw [cmp]; exact left)
    have gt := h.partial_target u.win (by omega)
    change D (z t) = 4
    rw [← out]
    exact (h.grade _).high.mpr (by omega)
  · intro one fit left
    subst r
    have cnt := (h.grade (a+t-q+1)).small.mp (by rw [nxt]; exact left)
    have gt := h.partial_many u.win big (by omega)
    change D (z (t+1-3*q)) = 4
    rw [← back fit]
    exact (h.grade _).high.mpr (by omega)
  · intro one fit left _ src
    subst r
    have cp := u.win.restoreP h.actual h.basic rfl big
    rw [← u.win.back,show a+t+2-3*q = a+t+1-3*q+1 by omega] at cp
    exact h.no_clipped_s (i := a+t-q) (j := a+t+1-3*q)
      (by rw [cmp]; exact left) (by rw [back fit]; exact src) u.win.fork cp
  · intro zero fit win src last
    subst r
    have cp := u.sourceC h.actual h.basic rfl fit
    change D (z t) = 1
    rw [← out]
    exact h.force_last (i := a+(t-3*q)) (j := a+t-q)
      (by rw [u.agree _ (by omega)]; exact src) (by rw [cmp]; exact win) u.win.fork cp last
  intro zero fit win src mid
  subst r
  have cp := u.sourceC h.actual h.basic rfl fit
  change D (z t) ≠ 2
  rw [← out]
  exact h.not_middle (i := a+(t-3*q)) (j := a+t-q)
    (by rw [u.agree _ (by omega)]; exact src) (by rw [cmp]; exact win) u.win.fork cp mid
end Response
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Response
variable (h : Response w A C R S B M L e price Q J D Y α)
include h
lemma must_finish (live : Often (spanLabel e) z (t+1)) (hi : 3 ≤ t)
    (small : Small (D ∘ z) t) (next : D (z t) ≠ ordinary (D ∘ z) (D Y) t) :
    D (z (t-1)) ≤ 1 := by
  by_contra! gt
  apply next
  obtain ⟨a,_,cp⟩ := live 0
  have code : D (z (t-1)) < 4 := small _ (by omega) (by omega)
  have at_ := cp (t-1) (by omega)
  have down := h.down (i := a+(t-1)) (by rw [at_]; omega) (by rw [at_]; omega)
  rw [at_,show a+(t-1)+1 = a+t by omega,cp t (by omega)] at down
  simp only [ordinary,Function.comp_apply,if_pos (show 2 ≤ D (z (t-1)) by omega)]
  exact down
lemma per_step (low : Shadow w A L) (v : Routine w A e price z B (t+3))
    (small : Small (D ∘ z) (t+3)) :
    D (z (t+3)) = ordinary (D ∘ z) (D Y) (t+3) := by
  by_contra ne
  have le := h.must_finish v.live (by omega) small ne
  rw [show t+3-1 = t+2 by omega] at le
  apply ne
  simp only [ordinary,Function.comp_apply,show t+3-1 = t+2 by omega,
    show t+3-2 = t+1 by omega,if_neg (by omega : ¬ 2 ≤ D (z (t+2)))]
  obtain ⟨a,_,cp⟩ := v.live 0
  have last := cp (t+2) (by omega)
  have prev := cp (t+1) (by omega)
  by_cases one : D (z (t+2)) = 1
  · have end_ := h.at_one (i := a+(t+2)) |>.mp (by rw [last,one])
    have eq : z (t+2) = J := last.symm.trans end_
    have eqw : z (t+3) = Q 1 := h.nextGreatest h.summit (t := t+2) v eq
    rw [if_neg (by omega),eqw,h.winner_digit]
  have two : D (z (t+2)) = 0 := by omega
  have win := h.at_zero (i := a+(t+2)) (by rw [last,two])
  by_cases zero : D (z (t+1)) = 0
  · have before := h.at_zero (i := a+(t+1)) (by rw [prev,zero])
    have start : z t = J := by
      rw [← cp t (by omega)]
      apply h.before_pair low
      · rwa [Nat.add_assoc]
      rwa [Nat.add_assoc]
    rw [if_pos ⟨two,zero⟩,h.pair_response v start (prev.symm.trans before) (last.symm.trans win)]
  have bound : D (z (t+1)) < 4 := small _ (by omega) (by omega)
  have self := (h.grade (a+(t+1))).self.mpr (by rw [prev]; omega)
  have short := h.self_short self (j := a+(t+2)) (by rw [h.winner win]; omega)
  rw [prev,win] at short
  have eqw : z (t+3) = Q 1 := h.nextShort (t := t+1) v short (last.symm.trans win)
  rw [if_neg (by omega),eqw,h.winner_digit]

theorem check_rule (low : Shadow w A L) (hi : 3 ≤ t)
    (live : Often (spanLabel e) z (t+1)) (least : Cheapest (spanLabel e) price z t)
    (small : Small (D ∘ z) t) (ne : D (z t) ≠ ordinary (D ∘ z) (D Y) t) :
    D (z (t-1)) ≤ 1 ∧ ∃ q r, F1.LowWalk.Trial (D ∘ z) (D Y) t q r := by
  refine ⟨h.must_finish live hi small ne,?_⟩
  by_contra bad
  have v : Routine w A e price z B t := by
    refine ⟨live,least,?_⟩
    intro a i l p s f q r b
    have := b.positive
    by_contra! gt
    exact bad ⟨q,r,h.trial b (by omega)⟩
  obtain ⟨u,rfl⟩ : ∃ u, t = u+3 := ⟨t-3,by omega⟩
  exact ne (h.per_step low v small)
end Response
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Scale
variable (h : Scale w A C R S B M L e price Q J D)
include h

theorem protected_path (low : Shadow w A L)
    (live : Often (spanLabel e) z n) (pos : 0 < q) (le : a+3*q ≤ n)
    (small : Small (D ∘ z) (a+3*q))
    (heavy : D (z a) = D (z (a+q)) ∨
      D (z a) = 0 ∧ 1 ≤ D (z (a+q)) ∧ D (z (a+q)) ≤ 3 ∨
      D (z a) = 4 ∧ D (z (a+q)) = 0)
    (match_ : ∀ i, 0 < i → i < 2*q → D (z (a+i)) = D (z (a+i+q))) : False := by
  obtain ⟨b,_,cp⟩ := live 0
  have walk (i : ℕ) (lo : 0 < i) (hi : i < 2*q) :
      spanLabel e (b+a+i) = spanLabel e (b+a+i+q) := by
    apply h.same_digit
    · rw [show b+a+i+q = b+(a+i+q) by omega,show b+a+i = b+(a+i) by omega,
        cp _ (by omega),cp _ (by omega)]
      exact match_ i lo hi
    rw [show b+a+i+q = b+(a+i+q) by omega,cp _ (by omega)]
    exact small _ (by omega) (by omega)
  have middle : spanLabel e (b+a+q) = z (a+q) := by
    rw [Nat.add_assoc]
    exact cp _ (by omega)
  rw [← cp a (by omega),← middle] at heavy
  rcases heavy with same|more
  · apply h.literal.noCube h.actual h.basic (b+a) q pos
    intro i hi
    rcases Nat.eq_zero_or_pos i with zero|gt
    · subst i
      rw [Nat.add_zero]
      apply h.same_digit same
      rw [middle]
      exact small _ (by omega) (by omega)
    exact walk i gt hi
  apply h.orderBan (a := b+a) (fun i => low (h.late i) (h.step i).start) pos
  · rcases more with ⟨one,z⟩|⟨gt,one⟩
    · rw [(h.grade _).small.mp one,(h.grade _).self.mpr z]
      omega
    rw [(h.grade _).small.mp one]
    exact (h.grade _).high.mp gt
  intro i lo hi
  have same := walk (i-(b+a)) (by omega) (by omega)
  rwa [show b+a+(i-(b+a)) = i by omega] at same
end Scale
end Alternating

namespace F1.LowWalk

/- Finite certificates for a longer run -/

theorem short_path {y : ℕ} (pos : 1 ≤ y) (le : y ≤ 3) :
    closes y 12 1010 4 = true := by
  rcases (show y = 1 ∨ y = 2 ∨ y = 3 by omega) with rfl|rfl|rfl <;> decide +kernel
private theorem path₁ : closes 1 43 401 3 = true := by decide +kernel
private theorem path₂ : closes 2 43 401 3 = true := by decide +kernel
private theorem path₃ : closes 3 43 401 3 = true := by decide +kernel
private theorem path₄ : closes 2 43 402 3 = true := by decide +kernel
private theorem path₅ : closes 3 43 402 3 = true := by decide +kernel
private theorem path₆ : closes 2 43 403 3 = true := by decide +kernel
private theorem path₇ : closes 3 43 403 3 = true := by decide +kernel

theorem long_path {x y : ℕ} (xp : 1 ≤ x) (xl : x ≤ 3)
    (yp : 1 ≤ y) (yl : y ≤ 3) (one : y = 1 → x = 1) :
    closes y 43 (400+x) 3 = true := by
  rcases (show x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl|rfl|rfl
  · rcases (show y = 1 ∨ y = 2 ∨ y = 3 by omega) with rfl|rfl|rfl
    · exact path₁
    · exact path₂
    exact path₃
  · rcases (show y = 2 ∨ y = 3 by omega) with rfl|rfl
    · exact path₄
    exact path₅
  rcases (show y = 2 ∨ y = 3 by omega) with rfl|rfl
  · exact path₆
  exact path₇
end F1.LowWalk

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}

private structure Rail (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (D : Seq) (Y : ℕ) (α : ℤ) : Prop
    extends Response w A C R S B M L e price Q J D Y α where
  dim : Shadow w A L
  adj : Three w C A (cap w C S) (cap w A R) 1
  banked : ∃ y, Bank w A C R S B M L e price Q y
namespace Rail
variable (h : Rail w A C R S B M L e price Q J D Y α)
include h
lemma guard (live : Often (spanLabel e) z n)
    (head : cap w C S = 2 ∨ z 0 = Q (cap w C S) ∧ z 1 = Q 1)
    (lo : 3 ≤ t) (fit : t < n) (small : Small (D ∘ z) t)
    (win : D (z (t-1)) = 0) (self : D (z (t-2)) = 1) :
    D (z t) ≠ 4 := by
  intro high
  obtain ⟨a,_,cp⟩ := live 0
  have prev := cp (t-2) (by omega)
  have end_ := cp t fit
  have gt := (h.grade (a+t)).high.mp (by rw [end_,high])
  have top : counts w C e (a+t) = cap w C S := by
    rcases head with two|⟨maxi,one⟩
    · have := h.count_bound (a+t)
      omega
    apply h.extended (d := t) h.adj (by omega) gt (by omega)
    intro N
    obtain ⟨b,late,u⟩ := live N
    refine ⟨b,late,h.peak_count ((u 0 (by omega)).trans maxi),
      by rw [h.winner ((u 1 (by omega)).trans one)]; omega,
      h.count_unique ((u t fit).trans end_.symm),?_⟩
    intro j pos hi
    have sm : D (z j) < 4 := small j pos hi
    by_contra! bad
    have eq := (h.grade _).high.mpr bad
    rw [u j (by omega)] at eq
    omega
  obtain ⟨_,bank⟩ := h.banked
  have empty := (h.grade (a+(t-2))).self.mpr (by rw [prev]; omega)
  have one := h.at_zero (i := a+(t-1)) (by rw [cp _ (by omega),win])
  exact bank.no_gate h.adj h.toBoth.flip.cap_two live (t := t-2) (by omega)
    prev.symm empty (by rw [show t-2+1 = t-1 by omega,← cp (t-1) (by omega)]; exact one)
    (by rw [show t-2+2 = t by omega,← end_]; exact h.atCount top (by omega))

theorem legal (live : Often (spanLabel e) z n) (bound : 3 ≤ k)
    (head : 2 ≤ D Y → cap w C S = 2 ∨ z 0 = Q (cap w C S) ∧ z 1 = Q 1)
    (least : ∀ t, k ≤ t → t < n → Cheapest (spanLabel e) price z t) :
    Legal (D ∘ z) (D Y) k n := by
  refine ⟨bound,?_,?_,?_,?_⟩
  · intro i lt
    obtain ⟨j,_,eq⟩ := live.present lt 0
    change D (z i) ≤ 4
    rw [← eq]
    exact (h.grade j).bound
  · intro a q pos le small heavy cp
    exact h.protected_path h.dim live pos le small heavy cp
  · intro t lo hi small large win last
    exact h.guard live (head large) (by omega) hi small win last
  intro t lo hi small ne
  exact h.check_rule h.dim (by omega) (live.shortenWord (by omega)) (least t lo hi) small ne
end Rail
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
open F1.WindowDigits
namespace Rail
variable (h : Rail w A C R S B M L e price Q J D Y α)
include h

theorem no_short (large : 2 ≤ D Y → cap w C S = 2)
    (hit : Four (spanLabel e) J (Q 1) J (Q 1)) : False := by
  let u : Seq := fun i => if i%2 = 0 then J else Q 1
  have start : Often (spanLabel e) u 4 := by
    intro N
    obtain ⟨a,late,first,second,third,fourth⟩ := hit N
    refine ⟨a,late,?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · exact first
    · exact second
    · exact third
    exact fourth
  obtain ⟨z,live,old,least⟩ := start.walk h.finite price (k := 16) (by omega)
  have legal := h.legal live (by omega : 3 ≤ 4) (fun gt => Or.inl (large gt)) least
  have first : D (z 0) = 1 := (congrArg D (old 0 (by omega))).trans h.last_digit
  have second : D (z 1) = 0 := (congrArg D (old 1 (by omega))).trans h.winner_digit
  have third : D (z 2) = 1 := (congrArg D (old 2 (by omega))).trans h.last_digit
  have fourth : D (z 3) = 0 := (congrArg D (old 3 (by omega))).trans h.winner_digit
  apply legal.play.impossible (t := 4) (fuel := 12) le_rfl le_rfl
  · intro i pos hi
    change D (z i) < 4
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl <;> omega
  have eq : packed (D ∘ z) 4 = 1010 := by
    simp only [packed,Function.comp_apply,first,second,third,fourth]
    rfl
  rw [eq]
  exact short_path h.digit.1 h.digit.2

theorem no_long (hit : Triple (spanLabel e) (Q (cap w C S)) (Q 1) X)
    (self : 1 ≤ D X ∧ D X ≤ 3) (first : D Y = 1 → D X = 1) : False := by
  let u : Seq := fun i => if i = 0 then Q (cap w C S) else if i = 1 then Q 1 else X
  have start : Often (spanLabel e) u 3 := by
    intro N
    obtain ⟨a,late,one,two,three⟩ := hit N
    refine ⟨a,late,?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact one
    · exact two
    exact three
  obtain ⟨z,live,old,least⟩ := start.walk h.finite price (k := 46) (by omega)
  have top : z 0 = Q (cap w C S) := old 0 (by omega)
  have one : z 1 = Q 1 := old 1 (by omega)
  have two : z 2 = X := old 2 (by omega)
  have legal := h.legal live le_rfl (fun _ => Or.inr ⟨top,one⟩) least
  apply legal.play.impossible (t := 3) (fuel := 43) le_rfl le_rfl
  · intro i pos hi
    change D (z i) < 4
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
    · rw [one,h.winner_digit]
      omega
    rw [two]
    omega
  have eq : packed (D ∘ z) 3 = 400+D X := by
    simp only [packed,Function.comp_apply,top,one,two,h.top_digit,h.winner_digit]
    rfl
  rw [eq]
  exact long_path self.1 self.2 h.digit.1 h.digit.2 first
end Rail
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Rail
variable (h : Rail w A C R S B M L e price Q J D Y α)
include h
lemma high_seed (gt : 2 < cap w C S) :
    ∃ X, Triple (spanLabel e) (Q (cap w C S)) (Q 1) X ∧ 1 ≤ D X ∧ D X ≤ 3 := by
  obtain ⟨_,bank⟩ := h.banked
  obtain ⟨δ,d⟩ := bank.duet
  obtain ⟨x,a,i,l,P,s,f,v,_,_,_,_,_,top,one,u⟩ :=
    d.payTwo (k := 2) (by omega) gt
  have up := u.comparator h.rank
  rw [show 6-2 = 4 by decide,top] at up
  have last := bank.escape (t := 4) h.adj h.toBoth.flip.cap_two v top one
    (u.agree 6 le_rfl) up
  have self := (h.grade _).self.mp last
  rw [u.agree 6 le_rfl] at self
  refine ⟨x 6,?_,self⟩
  intro N
  obtain ⟨b,late,cp⟩ := v N
  exact ⟨b+4,by omega,(cp 4 (by omega)).trans top,(cp 5 (by omega)).trans one,
    cp 6 (by omega)⟩

theorem high (gt : 2 < cap w C S) : 2 < cap w A R ∧ D Y = 1 := by
  obtain ⟨X,hit,self⟩ := h.high_seed gt
  have ne : D X ≠ 1 := fun eq => h.no_long hit self (fun _ => eq)
  have one : D Y = 1 := by
    by_contra bad
    exact h.no_long hit self (fun u => (bad u).elim)
  obtain ⟨a,_,_,_,eq⟩ := hit 0
  have empty := (h.grade (a+2)).self.mpr (by rw [eq]; exact self)
  obtain ⟨b,copy⟩ := ((h.grade _).chain empty).suffix
  have bound := h.run_bound copy.run
  rw [eq] at bound
  exact ⟨by omega,one⟩

theorem two_gate (hit : Four (spanLabel e) J (Q 1) J (Q 1)) : False := by
  refine h.no_short ?_ hit
  intro mid
  have := h.cap_two
  by_contra ne
  have := (h.high (by omega)).2
  omega
end Rail
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Rail
variable (h : Rail w A C R S B M L e price Q J D Y α)
include h
lemma doubled_two (high : 2 < cap w A R) (N : ℕ) (P : ℤ) :
    ∃ i k t, N ≤ i ∧ P ≤ t ∧ spanLabel e i = J ∧ spanLabel e (i+1) = Q 1 ∧
      spanLabel e (i+2) = J ∧ counts w C e (i+3) = k ∧ 0 < k ∧
      Past2 w A C 2 k t := by
  obtain ⟨a,c,_,sl,dep⟩ := proper_depth h.best.toLivePair.flip h.ac.line
    (n := 2) (by omega) high
  obtain ⟨_,_,d⟩ := h.toBoth.flip.direct
  obtain ⟨x,y,late,lt,_,u,v,r,_⟩ := sl.doubled h.best h.actual h.ca h.right d
    (max P (e N+(R.c-c)+1))
  have := u.later
  have := h.late N
  have := r.later
  obtain ⟨i,le,atI⟩ := h.locateA (i := N) u.fromA (by omega)
  have left := h.ready.ac (by omega) u
  have left_dep := ((depth_eq h.best.toBestPair.flip left sl.piece).mpr (by omega)).trans dep
  rw [← atI] at left left_dep
  have first : RunAt w A C e i 1 := ⟨x,left,left_dep⟩
  have turn := h.last_direct left first
  have direct : Direct w C A x (y-(R.c-c)) :=
    ⟨r,(h.ready.ca (by omega) r.toUntilEnd).2⟩
  have head : Head w C A x := ⟨_,u.fromA,u.toNextEnd⟩
  obtain ⟨j,_,eq,p⟩ := h.atHead (N := N) r.toUntilEnd (by omega) head
  have id := h.strict.injective (same_source p.out turn)
  subst j
  have one : counts w C e (i+1) = 1 := by
    unfold counts
    rw [eq,tour_tally p]
    exact depth_one direct h.best.toEndPair
  have tail := h.ready.ac (by omega) v
  have dep' := ((depth_eq h.best.toBestPair.flip tail sl.piece).mpr (by omega)).trans dep
  have pair : Tour w C A x y (y-(R.c-c)) := ⟨direct,tail⟩
  have count : tally w A x y = 2 := (tour_tally pair).trans dep'
  rw [← eq] at tail dep'
  have end_ : RunAt w A C e (i+2) 1 := ⟨y,tail,dep'⟩
  have exit_ : Direct w A C (e (i+3)) y := h.last_direct (i:=i+2) (n:=1) tail end_
  have prev : BlockRun w A C x (e (i+3)) 2 := ⟨_,y,pair,exit_,count⟩
  have large := prev.lt
  obtain ⟨t,k,next⟩ := prev.next h.toBoth (by omega)
  have : P ≤ t := by have := next.lt; omega
  have big := next.pos
  have exact_ := h.run_count next
  refine ⟨i,k,t,le,this,h.lastSelf h.summit (h.run_step.mp first).1 (by omega),
    h.atCount one (by omega),h.lastSelf h.summit (h.run_step.mp end_).1 ?_,
    exact_,big,_,⟨_,trivial,prev⟩,next⟩
  exact h.run_zero.mp (h.run_step.mp end_).2

theorem reverse_neighbor (high : 2 < cap w A R) :
    ∃ k, 2 ≤ k ∧ Twins w A C 2 k := by
  obtain ⟨P,fixed⟩ := stable_choices (fun k => Past2 w A C 2 k) (cap w C S)
  by_contra bad
  apply h.two_gate
  intro N
  obtain ⟨i,k,t,lo,late,x,y,z,eq,pos,both⟩ := h.doubled_two high N P
  have le := h.count_bound (i+3)
  have v := twins_of_freq h.toBoth (fixed k (by omega) t late both)
  have one : k = 1 := by
    by_contra! ne
    exact bad ⟨k,by omega,v⟩
  exact ⟨i,lo,x,y,z,h.atCount (eq.trans one) (by omega)⟩
end Rail
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
variable {c d u v x : ℤ} {P T : Seq} {g : ℕ → ℤ}
lemma Stream.bridge_tours (h : Stream w A C R S B M L e)
    (p : Tour w C A c d (e i)) (q : Direct w C A d x)
    (size : tally w A c d = k+1) :
    RunAt w A C e i k ∧ counts w C e (i+k) = 1 ∧ e (i+k+1) = x := by
  have run : RunAt w A C e i k := ⟨d,p.back,(tour_tally p).symm.trans size⟩
  have out := h.last_direct p.back run
  have r : Tour w A C (e (i+k)) x d := ⟨out,q.span⟩
  have eq := (h.step (i+k)).toNextEnd.unique (r.step h.best.toEndPair).toNextEnd
  refine ⟨run,?_,eq⟩
  unfold counts
  rw [eq,tour_tally r]
  exact depth_one q h.best.toEndPair
namespace Response
variable (h : Response w A C R S B M L e price Q J D Y α)
include h
lemma all_last (one : D Y = 1) :
    ∃ N, ∀ i, N ≤ i → spanLabel e i = J → spanLabel e (i+1) = Q 1 →
      spanLabel e (i+2) = Q 1 → spanLabel e (i+3) = J := by
  obtain ⟨a,_,_,_,_,yes⟩ := h.turn.word 0
  have last : Y = J := by
    rw [← yes]
    exact h.at_one.mp (by rwa [yes])
  obtain ⟨N,steady⟩ := h.finite.settled 4
  refine ⟨N,?_⟩
  intro i hi head win next
  have hit : Four (spanLabel e) J (Q 1) (Q 1) (spanLabel e (i+3)) := by
    intro m
    obtain ⟨b,late,cp⟩ := steady i hi m
    exact ⟨b,late,(cp 0 (by omega)).trans head,(cp 1 (by omega)).trans win,
      (cp 2 (by omega)).trans next,cp 3 (by omega)⟩
  have least := h.turn.least _ hit
  rw [last] at least
  have tie := le_antisymm (h.summit.peak (i+3)) least
  rw [← head] at tie
  exact (h.rank.separates _ _ tie).trans head

theorem reverse_limit (sw : Switches w A C) (one : D Y = 1)
    (r : Bank w C A S R B M L g P T z) : cap w A R ≤ 2 := by
  by_contra! big
  obtain ⟨t,size⟩ : ∃ t, cap w A R = t+2 := ⟨cap w A R-2,by omega⟩
  obtain ⟨N,all⟩ := h.all_last one
  obtain ⟨b,bound⟩ := r.toTrace.beyond (e N)
  obtain ⟨a,late,cp⟩ := r.text3 b
  have first : counts w A g a = cap w A R := r.peak_count ((cp 0 (by omega)).trans r.top)
  have mid := r.winner ((cp 1 (by omega)).trans r.once)
  have top := (cp 2 (by omega)).trans r.again
  have end_ := r.peak_count top
  obtain ⟨x,u⟩ := r.positive (i := a) (by omega)
  obtain ⟨y,v⟩ := r.positive (i := a+1) (by omega)
  obtain ⟨l,p⟩ := r.positive (i := a+2) (by omega)
  have lo := bound.trans (r.strict.monotone late)
  obtain ⟨i,le,atI⟩ := h.locateA u.out.hit (lo.trans u.out.later.le)
  subst x
  obtain ⟨run,win,atY⟩ := h.bridge_tours u v.out (k := t+1) (first.trans size)
  subst y
  obtain ⟨_,next,atL⟩ := h.bridge_tours v p.out (k := 0) mid
  subst l
  have tail := h.run_tail run (k := t) (by omega)
  rw [show t+1-t = 1 by omega] at tail
  have self := (h.run_step.mp tail).1
  have last := h.lastSelf h.summit self (by
    rw [show i+t+1 = i+(t+1) by omega,win]
    omega)
  have head : spanLabel e (i+t+3) = J := all (i+t) (by omega) last
    (h.atCount (by rwa [show i+t+1 = i+(t+1) by omega]) (by omega))
    (h.atCount (by rwa [show i+t+2 = i+(t+1)+1 by omega]) (by omega))
  have finish : RunAt w A C e (i+t+3) (t+1) :=
    ⟨_,p.back,(tour_tally p).symm.trans (end_.trans size)⟩
  have forced := r.no_cut h.toStream sw top p finish (n := 0) tail (by
    intro k hk
    simp only [show k = 0 by omega,Nat.add_zero]
    exact last.trans head.symm)
  omega
end Response
end Alternating

namespace CurlingSmall
open F1.WindowDigits

/- Finite certificates when both run bounds are two -/

private def anyOne (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n+1 => p (n+1) || anyOne p n
lemma anyOne_iff {p : ℕ → Bool} {n : ℕ} :
    anyOne p n = true ↔ ∃ q, 0 < q ∧ q ≤ n ∧ p q = true := by
  induction n with
  | zero => simp [anyOne]
  | succ n ih =>
    rw [anyOne,Bool.or_eq_true,ih]
    constructor
    · rintro (hit|⟨q,pos,le,hit⟩)
      · exact ⟨_,by omega,le_rfl,hit⟩
      exact ⟨q,pos,by omega,hit⟩
    rintro ⟨q,pos,le,hit⟩
    rcases eq_or_lt_of_le le with rfl|lt
    · exact Or.inl hit
    exact Or.inr ⟨q,pos,by omega,hit⟩
private def excess (w q : ℕ) : Bool :=
  echo w q (2*q-1) && decide (read w (2*q) ≤ read w (3*q))
private def full (t w q : ℕ) : Bool :=
  echo w q (min t (3*q-1)-q) && decide (0 < read w q) &&
    decide (t < 3*q ∨ read w (3*q) < read w q)
private def cut (t w q : ℕ) : Bool :=
  let d := read w (if q = 1 then 1 else q-1)
  echo w q (min t (3*q-2)-q) && decide (read w q = 1) &&
    decide (d < 2) && decide (d = 0 ∨ t+1 < 3*q ∨ d < read w (3*q-1))
private def legal (t w x : ℕ) : Bool :=
  (if x = 0 then decide (0 < read w 1) && anyOne (full t w) (t/2)
   else if x = 1 then true else anyOne (cut t w) ((t+1)/2)) &&
    !(anyOne (excess (append w x)) ((t+1)/3))
private def tree (goal : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, w => goal.contains w
  | k+1, t, w =>
    (!legal t w 0 || tree goal k (t+1) (append w 0)) &&
    (!legal t w 1 || tree goal k (t+1) (append w 1)) &&
    (!legal t w 2 || tree goal k (t+1) (append w 2))
private def batch (t k : ℕ) (s g : List ℕ) : Bool := s.all (tree g k t)

private structure Passes (y : ℕ → ℕ) : Prop where
  first : y 0 = 2
  small : ∀ i, i < 65 → y i ≤ 2
  step : ∀ i, 0 < i → i < 65 → legal i (packed y i) (y i) = true
variable {s g : List ℕ} {t k : ℕ} {y : ℕ → ℕ}
lemma advance (p : Passes y) (lo : 0 < t) (hi : t+k ≤ 65)
    (v : tree g k t (packed y t) = true) : packed y (t+k) ∈ g := by
  induction k generalizing t with
  | zero => simpa [tree] using v
  | succ k ih =>
    rw [tree,Bool.and_eq_true,Bool.and_eq_true] at v
    rw [show t+k.succ = t+1+k by omega]
    apply ih (by omega) (by omega)
    have e := p.step t lo (by omega)
    have := p.small t (by omega)
    have eq : packed y (t+1) = append (packed y t) (y t) := by rfl
    rw [eq]
    rcases (show y t = 0 ∨ y t = 1 ∨ y t = 2 by omega) with h|h|h
    · rw [h] at e ⊢
      simpa only [e,Bool.not_true,Bool.false_or] using v.1.1
    · rw [h] at e ⊢
      simpa only [e,Bool.not_true,Bool.false_or] using v.1.2
    rw [h] at e ⊢
    simpa only [e,Bool.not_true,Bool.false_or] using v.2
lemma advanceAll (p : Passes y) (lo : 0 < t) (hi : t+k ≤ 65)
    (v : batch t k s g = true) (prior : packed y t ∈ s) : packed y (t+k) ∈ g :=
  advance p lo hi ((List.all_eq_true.mp v) _ prior)
end CurlingSmall

namespace CurlingSmall
open F1.WindowDigits
private def front63 : List ℕ :=
  [212120110110212120110110201101102121201101102121201101102120110,
   212120110110212120110110212011011021212011011021212011011020110,
   212120110110212120110110212120110102121201101102121201101102121,
   212120110110212120110110212120110212120110110212120110110212120,
   212120110110212120110110212120212120110110212120110110212120110]
private def front65 : List ℕ :=
  [21212011011021212011011020110110212120110110212120110110212011011,
   21212011011021212011011021201101102121201101102121201101102011011,
   21212011011021212011011021212011010212120110110212120110110212120,
   21212011011021212011011021212011021212011011021212011011021212021,
   21212011011021212011011021212021212011011021212011011021212011021]
lemma sweep63 : batch 63 2 front63 front65 = true := by decide +kernel
end CurlingSmall

namespace CurlingSmall
open F1.WindowDigits
private def front1 : List ℕ :=
  [2]
private def front16 : List ℕ :=
  [2121201101102121]
private def front29 : List ℕ :=
  [21212011011021212011011020110,
   21212011011021212011011021011,
   21212011011021212011011021201,
   21212011011021212011011021210,
   21212011011021212011011021212]
private def front32 : List ℕ :=
  [21212011011021212011011020110110,
   21212011011021212011011021011011,
   21212011011021212011011021201101,
   21212011011021212011011021210110,
   21212011011021212011011021212010,
   21212011011021212011011021212011,
   21212011011021212011011021212012,
   21212011011021212011011021212021]
private def front34 : List ℕ :=
  [2121201101102121201101102011011021,
   2121201101102121201101102120110110,
   2121201101102121201101102121011011,
   2121201101102121201101102121201011,
   2121201101102121201101102121201101,
   2121201101102121201101102121201102,
   2121201101102121201101102121201212,
   2121201101102121201101102121202121]
private def front36 : List ℕ :=
  [212120110110212120110110201101102121,
   212120110110212120110110212011011021,
   212120110110212120110110212120101101,
   212120110110212120110110212120110102,
   212120110110212120110110212120110121,
   212120110110212120110110212120110212,
   212120110110212120110110212120121210,
   212120110110212120110110212120212120]
private def front38 : List ℕ :=
  [21212011011021212011011020110110212120,
   21212011011021212011011021201101102121,
   21212011011021212011011021212010110110,
   21212011011021212011011021212011010212,
   21212011011021212011011021212011012121,
   21212011011021212011011021212011021212,
   21212011011021212011011021212012121011,
   21212011011021212011011021212021212011]
lemma sweep1 : batch 1 15 front1 front16 = true := by decide +kernel
lemma sweep16 : batch 16 13 front16 front29 = true := by decide +kernel
lemma sweep29 : batch 29 3 front29 front32 = true := by decide +kernel
lemma sweep32 : batch 32 2 front32 front34 = true := by decide +kernel
lemma sweep34 : batch 34 2 front34 front36 = true := by decide +kernel
lemma sweep36 : batch 36 2 front36 front38 = true := by decide +kernel
end CurlingSmall

namespace CurlingSmall
open F1.WindowDigits
private def front40 : List ℕ :=
  [2121201101102121201101102011011021212011,
   2121201101102121201101102120110110212120,
   2121201101102121201101102121201101021212,
   2121201101102121201101102121201101212101,
   2121201101102121201101102121201102121201,
   2121201101102121201101102121201212101101,
   2121201101102121201101102121202121201101]
private def front42 : List ℕ :=
  [212120110110212120110110201101102121201101,
   212120110110212120110110212011011021212011,
   212120110110212120110110212120110102121201,
   212120110110212120110110212120110121210110,
   212120110110212120110110212120110212120110,
   212120110110212120110110212120212120110110]
private def front44 : List ℕ :=
  [21212011011021212011011020110110212120110110,
   21212011011021212011011021201101102121201101,
   21212011011021212011011021212011010212120110,
   21212011011021212011011021212011012121011011,
   21212011011021212011011021212011021212011011,
   21212011011021212011011021212021212011011021]
private def front47 : List ℕ :=
  [21212011011021212011011020110110212120110110212,
   21212011011021212011011021201101102121201101102,
   21212011011021212011011021212011010212120110110,
   21212011011021212011011021212011021212011011021,
   21212011011021212011011021212021212011011021212]
private def front50 : List ℕ :=
  [21212011011021212011011020110110212120110110212120,
   21212011011021212011011021201101102121201101102121,
   21212011011021212011011021212011010212120110110212,
   21212011011021212011011021212011021212011011021212,
   21212011011021212011011021212021212011011021212011]
lemma sweep38 : batch 38 2 front38 front40 = true := by decide +kernel
lemma sweep40 : batch 40 2 front40 front42 = true := by decide +kernel
lemma sweep42 : batch 42 2 front42 front44 = true := by decide +kernel
lemma sweep44 : batch 44 3 front44 front47 = true := by decide +kernel
lemma sweep47 : batch 47 3 front47 front50 = true := by decide +kernel
end CurlingSmall

namespace CurlingSmall
open F1.WindowDigits
private def front53 : List ℕ :=
  [21212011011021212011011020110110212120110110212120110,
   21212011011021212011011021201101102121201101102121201,
   21212011011021212011011021212011010212120110110212120,
   21212011011021212011011021212011021212011011021212011,
   21212011011021212011011021212021212011011021212011011]
private def front56 : List ℕ :=
  [21212011011021212011011020110110212120110110212120110110,
   21212011011021212011011021201101102121201101102121201101,
   21212011011021212011011021212011010212120110110212120110,
   21212011011021212011011021212011021212011011021212011011,
   21212011011021212011011021212021212011011021212011011021]
private def front59 : List ℕ :=
  [21212011011021212011011020110110212120110110212120110110212,
   21212011011021212011011021201101102121201101102121201101102,
   21212011011021212011011021212011010212120110110212120110110,
   21212011011021212011011021212011021212011011021212011011021,
   21212011011021212011011021212021212011011021212011011021212]
private def front62 : List ℕ :=
  [21212011011021212011011020110110212120110110212120110110212011,
   21212011011021212011011021201101102121201101102121201101102011,
   21212011011021212011011021212011010212120110110212120110110212,
   21212011011021212011011021212011021212011011021212011011021212,
   21212011011021212011011021212021212011011021212011011021212011]
lemma sweep50 : batch 50 3 front50 front53 = true := by decide +kernel
lemma sweep53 : batch 53 3 front53 front56 = true := by decide +kernel
lemma sweep56 : batch 56 3 front56 front59 = true := by decide +kernel
lemma sweep59 : batch 59 3 front59 front62 = true := by decide +kernel
lemma sweep62 : batch 62 1 front62 front63 = true := by decide +kernel

theorem Passes.five {y : ℕ → ℕ} (p : Passes y) : packed y 65 ∈ front65 := by
  have h1 : packed y 1 ∈ front1 := by
    have eq : packed y 1 = y 0 := by simp [packed,append]
    rw [eq,p.first]
    decide
  have h16 : packed y 16 ∈ front16 :=
    advanceAll p (by decide) (by decide) sweep1 h1
  have h29 : packed y 29 ∈ front29 :=
    advanceAll p (by decide) (by decide) sweep16 h16
  have h32 : packed y 32 ∈ front32 :=
    advanceAll p (by decide) (by decide) sweep29 h29
  have h34 : packed y 34 ∈ front34 :=
    advanceAll p (by decide) (by decide) sweep32 h32
  have h36 : packed y 36 ∈ front36 :=
    advanceAll p (by decide) (by decide) sweep34 h34
  have h38 : packed y 38 ∈ front38 :=
    advanceAll p (by decide) (by decide) sweep36 h36
  have h40 : packed y 40 ∈ front40 :=
    advanceAll p (by decide) (by decide) sweep38 h38
  have h42 : packed y 42 ∈ front42 :=
    advanceAll p (by decide) (by decide) sweep40 h40
  have h44 : packed y 44 ∈ front44 :=
    advanceAll p (by decide) (by decide) sweep42 h42
  have h47 : packed y 47 ∈ front47 :=
    advanceAll p (by decide) (by decide) sweep44 h44
  have h50 : packed y 50 ∈ front50 :=
    advanceAll p (by decide) (by decide) sweep47 h47
  have h53 : packed y 53 ∈ front53 :=
    advanceAll p (by decide) (by decide) sweep50 h50
  have h56 : packed y 56 ∈ front56 :=
    advanceAll p (by decide) (by decide) sweep53 h53
  have h59 : packed y 59 ∈ front59 :=
    advanceAll p (by decide) (by decide) sweep56 h56
  have h62 : packed y 62 ∈ front62 :=
    advanceAll p (by decide) (by decide) sweep59 h59
  have h63 : packed y 63 ∈ front63 :=
    advanceAll p (by decide) (by decide) sweep62 h62
  have h65 : packed y 65 ∈ front65 :=
    advanceAll p (by decide) (by decide) sweep63 h63
  exact h65
end CurlingSmall

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps
variable {x z : ℕ → Bool} {b : ℕ → ℤ} {n d : ℕ}
lemma bitsAt (h : Stream w A C R S B M L e)
    (v : Layout w A C R S B M L b x) (atA : b a = e i)
    (cnt : counts w C e i = n) :
    x a = false ∧ (∀ j, 0 < j → j ≤ n → x (a+j) = true) ∧
      b (a+n+1) = e (i+1) := by
  have head := same h.best.toEndPair (v.hit a) (b' := false)
    (by rw [atA]; exact (h.step i).start)
  refine ⟨head,?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · obtain ⟨c,t⟩ := h.zero cnt
    have edge := v.edge a
    rw [atA,head] at edge
    exact ⟨by intros; omega,(edge.unique (step_of_slice t) h.best.toEndPair).1⟩
  obtain ⟨c,t⟩ := h.positive (i := i) (by omega)
  obtain ⟨u,_,last⟩ := t.endLeg h.ready (h.late _)
  have run : BlockRun w C A (b a) u n := by
    rw [atA]
    exact ⟨c,e (i+1),t,last,cnt⟩
  obtain ⟨ch,fin⟩ := v.reverse.show_bits run
  have mid : ∀ j, 0 < j → j ≤ n → x (a+j) = true :=
    fun j lo hi => inv_false.mp (ch.middle _ (by omega) (by omega))
  have edge := v.reverse.edge (a+n)
  rw [fin,ch.middle _ (by omega) le_rfl] at edge
  exact ⟨mid,(edge.unique (Edge.of_change last.toChange) h.best.toEndPair.flip).1⟩
private def spelling : ℕ → Seq → List Bool
  | 0, _ => [false]
  | n+1, y => false :: (List.replicate (y 0) true ++ spelling n (fun i => y (i+1)))
private def reads (x : ℕ → Bool) : ℕ → List Bool → Prop
  | _, [] => True
  | a, b::s => x a = b ∧ reads x (a+1) s
lemma readsNext {s : List Bool} (mid : ∀ j, 0 < j → j ≤ n → x (a+j) = true)
    (tail : reads x (a+n+1) s) : reads x (a+1) (List.replicate n true ++ s) := by
  induction n generalizing a with
  | zero => simpa using tail
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,reads]
    refine ⟨mid 1 (by omega) (by omega),ih (a := a+1) ?_ ?_⟩
    · intro j lo hi
      rw [show a+1+j = a+(j+1) by omega]
      exact mid _ (by omega) (by omega)
    rwa [show a+1+n+1 = a+(n+1)+1 by omega]
lemma spellAt (h : Stream w A C R S B M L e)
    (v : Layout w A C R S B M L b x) (atA : b a = e i)
    (tie : ∀ j, j < n → counts w C e (i+j) = y j) :
    reads x a (spelling n y) := by
  induction n generalizing a i y with
  | zero =>
    exact ⟨(bitsAt h v atA rfl).1, trivial⟩
  | succ n ih =>
    obtain ⟨head,mid,fin⟩ := bitsAt h v atA (tie 0 (by omega))
    rw [spelling,reads]
    refine ⟨head,readsNext mid (ih (y := fun j => y (j+1)) fin ?_)⟩
    intro j le
    rw [show i+1+j = i+(j+1) by omega]
    exact tie _ (by omega)
private def bitAt : List Bool → ℕ → Bool
  | [], _ => false
  | b::_, 0 => b
  | _::s, k+1 => bitAt s k
lemma readAt {s : List Bool} (p : reads x a s) (lt : k < s.length) :
    x (a+k) = bitAt s k := by
  induction s generalizing a k with
  | nil => simp at lt
  | cons b s ih =>
    rw [reads] at p
    cases k with
    | zero => exact p.1
    | succ k =>
      rw [show a+k.succ = a+1+k by omega]
      exact ih p.2 (by simpa using lt)
lemma spelling_present (h : Stream w A C R S B M L e)
    (live : Often (counts w C e) y n)
    (fit : d+k < (spelling n y).length)
    (cp : ∀ j : Fin (k+1), bitAt (spelling n y) (d+j.val) = z j.val) :
    F1Rows.Projection.Present w A C z k := by
  intro N
  obtain ⟨u,lo⟩ := h.toTrace.beyond N
  obtain ⟨i,hi,tie⟩ := live u
  have late : N ≤ e i := lo.trans (h.strict.monotone hi)
  obtain ⟨b,x,eq,_,tap⟩ := build h.best.toLivePair (b := false) (h.step i).start
  have v : Layout w A C R S B M L b x := ⟨h.toBoth,tap,eq.symm ▸ h.late i⟩
  have t := spellAt h v eq tie
  refine ⟨fromIndex b d,?_,tap.cut z ?_⟩
  · unfold fromIndex
    rw [Nat.add_zero]
    exact (late.trans eq.ge).trans (tap.strict.monotone (Nat.zero_le d))
  intro j le
  have b0 := readAt (k := d+j) t (by omega)
  rw [Nat.zero_add] at b0
  exact b0.trans (cp ⟨j,by omega⟩)
end SmallCaps
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection F1.WindowDigits
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps
variable {u v m n : ℕ}
private def mask (u n i : ℕ) : Bool := read u (n+1-i) == 1
private def sharp (u n : ℕ) : Prop :=
  mask u n 0 ≠ mask u n n ∧ ∀ j : Fin n,
    ∃ k : Fin (min (j.val+1) (n-j.val)),
      mask u n (j.val-k.val) ≠ mask u n (n-k.val)
private def failCross (u n v m : ℕ) : Prop :=
  ∀ j : Fin (m+1), ∃ k : Fin (min n j.val + 1),
    mask u n (n-k.val) ≠ mask v m (j.val-k.val)
private def blockPair (u n v m : ℕ) : Prop :=
  sharp u n ∧ sharp v m ∧ failCross u n v m ∧ failCross v m u n
private instance (u n v m : ℕ) : Decidable (blockPair u n v m) := by
  unfold blockPair sharp failCross
  infer_instance
lemma sharp.rigid (p : sharp u n) : Rigid (mask u n) n := by
  refine ⟨p.1,?_,?_⟩
  · intro j lt tie
    obtain ⟨k,ne⟩ := p.2 ⟨j,lt⟩
    have := k.isLt
    change k.val < min (j+1) (n-j) at this
    exact ne (tie k.val (by omega))
  intro j lt _ tie
  obtain ⟨k,ne⟩ := p.2 ⟨j,lt⟩
  have := k.isLt
  change k.val < min (j+1) (n-j) at this
  exact ne (tie k.val (by omega)).symm
lemma failCross.ban (p : failCross u n v m) :
    ¬ Cross (mask u n) n (mask v m) m := by
  rintro ⟨j,le,tie⟩
  obtain ⟨k,ne⟩ := p ⟨j,by omega⟩
  have := k.isLt
  change k.val < min n j+1 at this
  exact ne (tie k.val (by omega) (by omega))
lemma blockPair.ban (p : blockPair u n v m)
    (h : Stream w A C R S B M L e)
    (l : F1Rows.Projection.Present w A C (mask u n) n)
    (r : F1Rows.Projection.Present w A C (mask v m) m) : False := by
  rcases l.must_meet r h.actual h.best.toBestPair p.1.rigid p.2.1.rigid with x|x
  · exact p.2.2.1.ban x
  exact p.2.2.2.ban x
end SmallCaps
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection F1.WindowDigits CurlingSmall
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps
variable {u v b n m d : ℕ}
private def segment (b i j : ℕ) := read b (65-(i+j))
private def found (b i a d u n : ℕ) : Prop :=
  i+a ≤ 65 ∧ d+n < (spelling a (segment b i)).length ∧
    ∀ j : Fin (n+1), bitAt (spelling a (segment b i)) (d+j.val) = mask u n j.val
private instance (b i a d u n : ℕ) : Decidable (found b i a d u n) := by
  unfold found
  infer_instance
lemma found.live (g : found b i a d u n) (h : Stream w A C R S B M L e)
    (v : Often (counts w C e) y 65) (p : Passes y) (eq : packed y 65 = b) :
    F1Rows.Projection.Present w A C (mask u n) n := by
  refine spelling_present h ?_ g.2.1 g.2.2
  apply (v.shift g.1).change
  intro k lt
  have := g.1
  unfold segment
  rw [← eq,read_packed (fun j hi => by have := p.small j hi; omega)
    (by omega) (by omega),show 65-(65-(i+k)) = i+k by omega]
lemma shortPair : blockPair 1001101 8 101001101 10 := by decide +kernel
lemma longPair : blockPair 1010010100110101101011001101 29
    101001010011010110101100101001101 34 := by decide +kernel
lemma reversePair : blockPair 110101101011001010010100110010 29
    11010110101100101001010011010110010 34 := by decide +kernel
end SmallCaps
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection F1.WindowDigits CurlingSmall
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps
lemma end1 (h : Stream w A C R S B M L e)
    (v : Often (counts w C e) y 65) (p : Passes y)
    (eq : packed y 65 = 21212011011021212011011020110110212120110110212120110110212011011) : False := by
  have one : found 21212011011021212011011020110110212120110110212120110110212011011
      12 15 1 110101101011001010010100110010 29 := by decide +kernel
  have two : found 21212011011021212011011020110110212120110110212120110110212011011
      44 17 1 11010110101100101001010011010110010 34 := by decide +kernel
  exact reversePair.ban h (one.live h v p eq) (two.live h v p eq)
lemma end2 (h : Stream w A C R S B M L e)
    (v : Often (counts w C e) y 65) (p : Passes y)
    (eq : packed y 65 = 21212011011021212011011021201101102121201101102121201101102011011) : False := by
  have one : found 21212011011021212011011021201101102121201101102121201101102011011
      46 15 1 110101101011001010010100110010 29 := by decide +kernel
  have two : found 21212011011021212011011021201101102121201101102121201101102011011
      12 17 1 11010110101100101001010011010110010 34 := by decide +kernel
  exact reversePair.ban h (one.live h v p eq) (two.live h v p eq)
lemma end3 (h : Stream w A C R S B M L e)
    (v : Often (counts w C e) y 65) (p : Passes y)
    (eq : packed y 65 = 21212011011021212011011021212011010212120110110212120110110212120) : False := by
  have one : found 21212011011021212011011021212011010212120110110212120110110212120
      32 5 0 1001101 8 := by decide +kernel
  have two : found 21212011011021212011011021212011010212120110110212120110110212120
      8 6 0 101001101 10 := by decide +kernel
  exact shortPair.ban h (one.live h v p eq) (two.live h v p eq)
lemma end4 (h : Stream w A C R S B M L e)
    (v : Often (counts w C e) y 65) (p : Passes y)
    (eq : packed y 65 = 21212011011021212011011021212011021212011011021212011011021212021) : False := by
  have one : found 21212011011021212011011021212011021212011011021212011011021212021
      50 15 0 1010010100110101101011001101 29 := by decide +kernel
  have two : found 21212011011021212011011021212011021212011011021212011011021212021
      17 18 0 101001010011010110101100101001101 34 := by decide +kernel
  exact longPair.ban h (one.live h v p eq) (two.live h v p eq)
lemma end5 (h : Stream w A C R S B M L e)
    (v : Often (counts w C e) y 65) (p : Passes y)
    (eq : packed y 65 = 21212011011021212011011021212021212011011021212011011021212011021) : False := by
  have one : found 21212011011021212011011021212021212011011021212011011021212011021
      17 15 0 1010010100110101101011001101 29 := by decide +kernel
  have two : found 21212011011021212011011021212021212011011021212011011021212011021
      47 18 0 101001010011010110101100101001101 34 := by decide +kernel
  exact longPair.ban h (one.live h v p eq) (two.live h v p eq)
end SmallCaps
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps

private structure Setting (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) : Prop
    extends Book w A C R S B M L e price Q 1 where
  twoA : cap w A R = 2
  twoC : cap w C S = 2
  leftLow : Shadow w A L
  rightLow : Shadow w C L
namespace Setting
variable (h : Setting w A C R S B M L e price Q)
include h
lemma low (i : ℕ) : w (e i) = 2 := h.leftLow (h.late i) (h.step i).start
lemma bound (i : ℕ) : counts w C e i ≤ 2 := (h.count_bound i).trans h.twoC.le
lemma alphabet : FiniteLetters (counts w C e) := ⟨3,fun i => by have := h.bound i; omega⟩
lemma afterZero (z : counts w C e i = 0) : 0 < counts w C e (i+1) := by
  obtain ⟨n,p⟩ := h.run (i+1)
  have := h.run_bound (h.run_step.mpr ⟨z,p⟩)
  have := h.twoA
  rw [show n = 0 by omega] at p
  exact h.run_zero.mp p
lemma uniqueLabel (eq : counts w C e i = counts w C e j) :
    spanLabel e i = spanLabel e j := by
  rcases Nat.eq_zero_or_pos (counts w C e i) with z|pos
  · have z' := eq.symm.trans z
    exact h.final_eq z (h.afterZero z) z' (h.afterZero z')
  rw [h.names i pos,h.names j (by omega),eq]
lemma codec : Coding w A e (counts w C e) := by
  refine ⟨h.toTrace,h.best.left,?_⟩
  intro i j
  rw [← h.literal.code i j]
  exact ⟨h.uniqueLabel,h.count_unique⟩
lemma above (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) :
    0 < counts w C e j := by
  by_contra! bad
  have z : counts w C e j = 0 := by omega
  obtain ⟨X,g⟩ := h.greatest
  have lt := (h.rank.lower j i).mpr ⟨_,fo⟩
  rw [h.lastSelf g z (h.afterZero z)] at lt
  exact lt.not_ge (g.peak i)
lemma smaller (fo : ForkAt w A (e t) (e (t+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s)) :
    counts w C e i < counts w C e j := by
  have pos : 0 < s := by
    have hi := fo.high
    have nn := fo.nn
    by_contra! le
    rw [show s = 0 by omega,add_zero,h.low] at hi
    omega
  rcases lt_trichotomy (counts w C e i) (counts w C e j) with lt|eq|gt
  · exact lt
  · exact (h.literal.extended cp (by omega) (h.uniqueLabel eq)).elim
  have too := cp.le (h.higherTail gt).flip (by rw [sub_sub_cancel,h.low])
  omega
lemma inward (fo : ForkAt w A (e t) (e (t+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s))
    (one : counts w C e j = 1) : counts w C e t = 0 := by
  have lt := h.smaller fo cp
  have z : counts w C e i = 0 := by omega
  obtain ⟨X,g⟩ := h.greatest
  obtain ⟨_,_,seed⟩ := h.first_exit g
  obtain ⟨a,u,_,r⟩ := seed 0
  obtain ⟨⟨c,v,_,_,inC⟩,pos,_,_⟩ := h.inner_exit h.rightLow g r
  have za := h.isSelf g r.begin_
  have same := h.uniqueLabel (za.trans z.symm)
  have small := h.winner r.two
  have rest := h.switchK (i := a) (j := a+2) (t := j) r.restore
    (by omega) same (by omega)
  have eq := rest.unique cp
  have len := h.labelSize r.two
  have len' := h.labelSize (h.atCount one (by omega))
  have : e (a+2+1) = e (a+3) := rfl
  have tie : s = u := by omega
  subst s
  by_contra! ne
  obtain ⟨d,p⟩ := h.positive (i := t) (by omega)
  have hit := direct_copy h.best.toBestPair v p.out u pos.le (by omega)
  have := r.fork.low
  have := fo.high
  omega
end Setting
end SmallCaps
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps
variable {c : Seq}
private def echoAt (y : Seq) (t q r : ℕ) : Prop :=
  ∀ k, t+1+r ≤ k+3*q → k+q < t → y k = y (k+q)
private def FullStep (y : Seq) (t : ℕ) : Prop :=
  ∃ q, 0 < q ∧ 2*q ≤ t ∧ echoAt y t q 0 ∧ 0 < y (t-q) ∧
    (3*q ≤ t → y (t-3*q) < y (t-q))
private def CutStep (y : Seq) (t : ℕ) : Prop :=
  ∃ q, 0 < q ∧ 2*q ≤ t+1 ∧ echoAt y t q 1 ∧ y (t-q) = 1 ∧
    let d := y (t-(if q = 1 then 1 else q-1))
    d < 2 ∧ (0 < d → 3*q ≤ t+1 → d < y (t+1-3*q))
namespace Setting
variable (h : Setting w A C R S B M L e price Q)
include h
lemma cheaper (rank : Ranked w A e (counts w C e) c)
    (live : Often (counts w C e) y (t+1))
    (least : Cheapest (counts w C e) c y t) (ne : y t ≠ 1) :
    ∃ a i l p s f q r, 3*t ≤ a ∧ Bid w A e (counts w C e) y a t i l p s f B q r := by
  obtain ⟨j,_,hit⟩ := live.present (i := t) (by omega) 0
  obtain ⟨i,_,win⟩ := h.head 0
  have gt := h.higher (i := j) (fun eq => ne (hit.symm.trans (h.winner eq)))
  rw [← win] at gt
  have step := (rank.lower i j).mpr ((h.rank.lower i j).mp gt)
  rw [hit] at step
  obtain ⟨n,off⟩ := h.available
  obtain ⟨a,l,p,s,f,q,r,late,b⟩ := rank.bid h.alphabet off live least step (3*t)
  exact ⟨a,i,l,p,s,f,q,r,late,b⟩
lemma finishFull (v : Bid w A e (counts w C e) y a t i l p s f B q 0)
    (late : 3*t ≤ a) : y t = 0 ∧ FullStep y t := by
  have pos := v.positive
  have le := v.width
  have fo := v.win.fork
  have cp := v.win.completeFrom (u := a+t-3*q) h.actual h.basic rfl (by omega)
  have gt := h.above fo
  have cmp : counts w C e (a+t-q) = y (t-q) := by
    rw [show a+t-q = a+(t-q) by omega,v.agree _ (by omega)]
  refine ⟨?_,q,pos,le,fun k lo hi => v.copies h.codec lo hi,by omega,?_⟩
  · rw [← v.agree t le_rfl]
    by_cases one : counts w C e (a+t-q) = 1
    · exact h.inward fo cp one
    have := h.bound (a+t-q)
    have := h.bound (a+t)
    have := h.codec.different fo
    by_contra! bad
    have : counts w C e (a+t) = 1 := by omega
    have less := (h.rank.lower _ _).mpr ⟨s,fo⟩
    rw [h.atCount this (by omega)] at less
    exact less.not_ge (h.minimum _)
  intro fit
  have src := h.smaller fo cp
  rw [show a+t-3*q = a+(t-3*q) by omega,v.agree _ (by omega),cmp] at src
  exact src
lemma finishCut (v : Bid w A e (counts w C e) y a t i l p s f B q 1)
    (late : 3*t ≤ a) : y t = 2 ∧ CutStep y t := by
  have pos := v.positive
  have le := v.width
  have gt := h.above v.win.fork
  have up := h.partial_target v.win gt
  have := h.bound (a+t)
  have cmp : counts w C e (a+t-q) = y (t-q) := by
    rw [show a+t-q = a+(t-q) by omega,v.agree _ (by omega)]
  have top := v.agree t le_rfl
  refine ⟨by omega,q,pos,le,fun k lo hi => v.copies h.codec lo hi,by omega,?_⟩
  by_cases one : q = 1
  · subst q
    simp only [ite_true]
    refine ⟨by omega,?_⟩
    intro positive enough
    have win := v.win
    rw [show a+t = a+(t-2)+2 by omega] at win
    have x := h.partial_one win (by rw [show a+(t-2)+1 = a+t-1 by omega]; exact gt)
    rw [show a+(t-2)+1 = a+t-1 by omega,cmp,v.agree (t-2) (by omega)] at x
    rwa [show t+1-3*1 = t-2 by omega]
  simp only [if_neg one]
  have link : counts w C e (a+t-q+1) = y (t-(q-1)) := by
    rw [show a+t-q+1 = a+(t-(q-1)) by omega,v.agree _ (by omega)]
  by_cases zero : y (t-(q-1)) = 0
  · exact ⟨by omega,fun _ _ => by omega⟩
  have x := h.partial_many v.win (by omega) (by omega)
  have := h.bound (a+t+1-3*q)
  rw [link] at x
  refine ⟨by omega,?_⟩
  intro _ fit
  rw [show a+t+1-3*q = a+(t+1-3*q) by omega,v.agree _ (by omega)] at x
  exact x
end Setting
end SmallCaps
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps

private structure Path (y : Seq) : Prop where
  begin_ : y 0 = 2
  small : ∀ i, i < 65 → y i ≤ 2
  apart : ∀ t, 0 < t → t < 65 → y t = 0 → 0 < y (t-1)
  step : ∀ t, 0 < t → t < 65 → y t ≠ 1 →
    (y t = 0 ∧ FullStep y t) ∨ (y t = 2 ∧ CutStep y t)
  order : ∀ t q, t ≤ 65 → 0 < q → 3*q ≤ t →
    (∀ i, t-3*q < i → i+q < t → y i = y (i+q)) → y (t-3*q) < y (t-2*q)
namespace Setting
variable (h : Setting w A C R S B M L e price Q)
include h
lemma terminal (pos : 0 < q) (ge : counts w C e (a+q) ≤ counts w C e a)
    (path : Trail (counts w C e) a q) : False := by
  rcases ge.eq_or_lt with eq|gt
  · apply h.codec.noCube h.actual h.basic a q pos
    intro k hi
    rcases Nat.eq_zero_or_pos k with rfl|lo
    · exact eq.symm
    exact path (a+k) (by omega) (by omega)
  exact h.orderBan h.low pos gt (fun i lo hi => h.uniqueLabel (path i lo hi))
lemma orderAt (live : Often (counts w C e) y 65)
    (bound : t ≤ 65) (pos : 0 < q) (fit : 3*q ≤ t)
    (copy : ∀ i, t-3*q < i → i+q < t → y i = y (i+q)) :
    y (t-3*q) < y (t-2*q) := by
  by_contra! bad
  obtain ⟨a,_,walk⟩ := live 0
  refine h.terminal (a := a+(t-3*q)) pos ?_ ?_
  · rw [show a+(t-3*q)+q = a+(t-2*q) by omega,walk _ (by omega),walk _ (by omega)]
    exact bad
  intro i lo hi
  rw [show i = a+(i-a) by omega,Nat.add_assoc,walk _ (by omega),walk _ (by omega)]
  exact copy _ (by omega) (by omega)

theorem path : ∃ y, Often (counts w C e) y 65 ∧ Path y := by
  obtain ⟨c,rk⟩ := h.codec.prices h.alphabet h.actual (h.base.trans h.initial)
  obtain ⟨y,live,old,least⟩ := (singleton (h.realize (n := 2) (by omega)
    h.twoC.ge)).walk h.alphabet c (k := 65) (by omega)
  obtain ⟨a,_,g⟩ := live 0
  refine ⟨y,live,old 0 (by omega),fun i hi => by rw [← g i hi]; exact h.bound _,?_,?_,
    fun _ _ high pos fit copy => h.orderAt live high pos fit copy⟩
  · intro t lo hi z
    by_contra! le
    have u : counts w C e (a+(t-1)) = 0 := by rw [g _ (by omega)]; omega
    have p := h.afterZero u
    rw [show a+(t-1)+1 = a+t by omega,g _ hi,z] at p
    omega
  intro t lo hi ne
  obtain ⟨u,i,l,p,s,f,q,r,late,v⟩ :=
    h.cheaper rk (live.shortenWord (by omega)) (least t lo hi) ne
  rcases v.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact Or.inl (h.finishFull v late)
  exact Or.inr (h.finishCut v late)
end Setting
end SmallCaps
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection F1.WindowDigits CurlingSmall
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps
namespace Path
variable (h : Path y)
include h
lemma digit (stop : t ≤ 65) (lo : 0 < j) (hi : j ≤ t) :
    read (packed y t) j = y (t-j) :=
  read_packed (fun i le => by have := h.small i (by omega); omega) lo hi
lemma echoes (stop : t ≤ 65) (cp : echoAt y t q r) :
    echo (packed y t) q (min t (3*q-(1+r))-q) = true := by
  rw [echo_iff]
  intro j lo hi
  rw [h.digit stop lo (by omega),h.digit stop (by omega) (by omega)]
  rw [show t-j = t-(j+q)+q by omega]
  exact (cp _ (by omega) (by omega)).symm
lemma noExcess (stop : t ≤ 65) :
    (!anyOne (excess (packed y t)) (t/3)) = true := by
  cases hit : anyOne (excess (packed y t)) (t/3)
  · rfl
  exfalso
  obtain ⟨q,pos,le,ok⟩ := anyOne_iff.mp hit
  simp only [excess,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨cp,gt⟩ := ok
  rw [h.digit stop (by omega) (by omega),h.digit stop (by omega) (by omega)] at gt
  refine gt.not_gt (h.order t q stop pos (by omega) ?_)
  intro i lo hi
  have obs := echo_iff.mp cp (t-(i+q)) (by omega) (by omega)
  rw [h.digit stop (by omega) (by omega),h.digit stop (by omega) (by omega),
    show t-(t-(i+q)) = i+q by omega,show t-(t-(i+q)+q) = i by omega] at obs
  exact obs.symm
lemma fullOk (stop : t ≤ 65) (v : FullStep y t) :
    anyOne (full t (packed y t)) (t/2) = true := by
  obtain ⟨q,pos,fit,cp,wins,src⟩ := v
  refine anyOne_iff.mpr ⟨q,pos,by omega,?_⟩
  simp only [full,Bool.and_eq_true,decide_eq_true_eq]
  rw [h.digit stop pos (by omega)]
  refine ⟨⟨h.echoes stop cp,wins⟩,?_⟩
  rcases lt_or_ge t (3*q) with lt|ge
  · exact Or.inl lt
  exact Or.inr (by rw [h.digit stop (by omega) ge]; exact src ge)
lemma cutOk (stop : t ≤ 65) (v : CutStep y t) :
    anyOne (cut t (packed y t)) ((t+1)/2) = true := by
  obtain ⟨q,pos,fit,cp,wins,lo,src⟩ := v
  refine anyOne_iff.mpr ⟨q,pos,by omega,?_⟩
  simp only [cut,Bool.and_eq_true,decide_eq_true_eq]
  have lower : 0 < (if q = 1 then 1 else q-1) := by split <;> omega
  have upper : (if q = 1 then 1 else q-1) ≤ t := by split <;> omega
  rw [h.digit stop pos (by omega),h.digit stop lower upper]
  refine ⟨⟨⟨h.echoes stop cp,wins⟩,lo⟩,?_⟩
  rcases Nat.eq_zero_or_pos (y (t-(if q = 1 then 1 else q-1))) with eq|gt
  · exact Or.inl eq
  right
  rcases lt_or_ge (t+1) (3*q) with lt|ge
  · exact Or.inl lt
  right
  rw [h.digit stop (by omega) (by omega),show t-(3*q-1) = t+1-3*q by omega]
  exact src gt ge

theorem passes : Passes y := by
  refine ⟨h.begin_,h.small,?_⟩
  intro i lo hi
  rw [legal,Bool.and_eq_true]
  refine ⟨?_,h.noExcess (t := i+1) hi⟩
  by_cases one : y i = 1
  · simp [one]
  rcases h.step i lo hi one with ⟨zero,v⟩|⟨top,v⟩
  · rw [if_pos zero,Bool.and_eq_true,decide_eq_true_eq,h.digit hi.le (by omega) lo]
    exact ⟨h.apart i lo hi zero,h.fullOk hi.le v⟩
  rw [if_neg (by omega),if_neg one]
  exact h.cutOk hi.le v
end Path
end SmallCaps
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1Rows.Projection F1.WindowDigits CurlingSmall
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace SmallCaps

/- The five final histories are inconsistent with the two projections -/

theorem impossible (h : Setting w A C R S B M L e price Q) : False := by
  obtain ⟨y,live,path⟩ := h.path
  have p := path.passes
  have atEnd := p.five
  simp only [front65,List.mem_cons,List.not_mem_nil,or_false] at atEnd
  rcases atEnd with a|a|a|a|a
  · exact end1 h.toStream live p a
  · exact end2 h.toStream live p a
  · exact end3 h.toStream live p a
  · exact end4 h.toStream live p a
  exact end5 h.toStream live p a
end SmallCaps

theorem Both.smallCaps (h : Both w A C R S B M L)
    (sw : Switches w A C) (other : Switches w C A)
    (t : cap w A R = 2) (u : cap w C S = 2) : False := by
  obtain ⟨x,z⟩ := both_low h sw other
  obtain ⟨e,p,Q,b⟩ := h.both_sides sw other
  exact SmallCaps.impossible (e := e) (price := p) (Q := Q)
    (w := w) (A := A) (C := C) (R := R) (S := S) (B := B) (M := M) (L := L)
    ⟨b,t,u,x,z⟩
end Alternating

namespace Alternating
open F1Rows F3Trace
open CurlingWords F1Rows.Projection
open F1.LowWalk
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y z D : Seq}
  {a i j b t k m n q r J X Y : ℕ}
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma to_rail (sw : Switches w A C) (other : Switches w C A)
    (v : Twins w C A m (cap w A R)) (large : 2 ≤ m) :
    ∃ e price Q J D Y α, Rail w A C R S B M L e price Q J D Y α := by
  obtain ⟨left,right⟩ := both_low h sw other
  obtain ⟨e,price,Q,y,b,adj,_⟩ := h.at_high sw other v large h.flip.cap_two
  obtain ⟨J,g⟩ := b.greatest
  obtain ⟨D,u⟩ := b.toBook.scale g
  obtain ⟨Y,α,z⟩ := u.response right
  exact ⟨e,price,Q,J,D,Y,α,z,left,adj,y,b⟩

theorem first_cap (sw : Switches w A C) (other : Switches w C A)
    (v : Twins w C A m (cap w A R)) (large : 2 ≤ m) : cap w C S = 2 := by
  have := h.cap_two
  by_contra ne
  obtain ⟨_,_,_,_,_,_,_,r⟩ := h.to_rail sw other v large
  obtain ⟨big,one⟩ := r.high (by omega)
  obtain ⟨k,hi,p⟩ := r.reverse_neighbor big
  obtain ⟨_,_,_,_,b,_,_⟩ := h.flip.at_high other sw p le_rfl hi
  exact big.not_ge (r.reverse_limit sw one b)
lemma full_pair (sw : Switches w A C) (other : Switches w C A)
    (v : Twins w C A (cap w C S) (cap w A R)) : False := by
  have two := h.first_cap sw other v h.cap_two
  obtain ⟨_,_,_,_,_,_,_,r⟩ := h.to_rail sw other v h.cap_two
  have low := h.flip.cap_two
  rcases low.eq_or_lt with eq|gt
  · exact h.smallCaps sw other eq.symm two
  obtain ⟨k,hi,p⟩ := r.reverse_neighbor gt
  have le := (p.sizes h).2.2.2
  rw [show k = cap w C S by omega] at p
  exact gt.ne (h.flip.first_cap other sw p le_rfl).symm

theorem noSwitchPair (sw : Switches w A C) (other : Switches w C A) : False := by
  rcases adjacent h with v|v
  · exact h.flip.full_pair other sw v
  exact h.full_pair sw other v
end Both
end Alternating

theorem conclude :
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ),
    Alternating.BothSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L →
    F1Rows.Projection.SwitchesSpec w ⟨a,k⟩ ⟨c,l⟩ →
    F1Rows.Projection.SwitchesSpec w ⟨c,l⟩ ⟨a,k⟩ → False := by
  intro w B M a k c l x y u v L path first second
  let A : Marker := ⟨a,k⟩
  let C : Marker := ⟨c,l⟩
  let R : Row := ⟨w,k,x,y⟩
  let S : Row := ⟨w,l,u,v⟩
  have h := (Alternating.Both.iff_spec w A C R S B M L).mpr path
  exact h.noSwitchPair ((F1Rows.Projection.Switches.iff_spec w A C).mpr first)
    ((F1Rows.Projection.Switches.iff_spec w C A).mpr second)

end OMA.CurlingR3H2R1H4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H2_R1.H4 := by
  exact OMA.CurlingR3H2R1H4.conclude
