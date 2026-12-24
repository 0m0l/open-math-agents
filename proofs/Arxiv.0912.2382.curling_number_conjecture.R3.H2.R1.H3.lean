import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R3_H2_R1
import Mathlib
-- Credit: @Qwert-ly

/-
Return rows for the curling number conjecture

The low exit in the asymmetric case is impossible.
-/

namespace OMA.CurlingR3H2R1H3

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
end Prediction
end

section
section AlignExits

private structure ExitAt (x : Line) (t p : ℤ) : Prop where
  three : x t = 3
  two : x (t-p) = 2
  least : LeastCu x t p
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

private def RestoredSpec (w : Line) (a b d : ℤ) : Prop :=
  (0 < d) ∧
  (Tail w w a b d) ∧
  (w (b-d) = 2) ∧
  (∀ k, d < k → Tail w w a b k → w (b-k) ≠ 2)

lemma Restored.iff_spec (w : Line) (a b d : ℤ) :
    Restored w a b d ↔ RestoredSpec w a b d := by
  unfold RestoredSpec
  exact ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩,
    fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩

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

private def CodingSpec (w : Line) (A : Marker) (e : ℕ → ℤ) (x : ℕ → α) : Prop :=
  (TraceSpec w A e) ∧
  (HardEndSpec w A) ∧
  (∀ i j, x i = x j ↔ SameReturn w (e i) (e (i+1)) (e j) (e (j+1)))

lemma Coding.iff_spec (w : Line) (A : Marker) (e : ℕ → ℤ) (x : ℕ → α) :
    Coding w A e x ↔ CodingSpec w A e x := by
  unfold CodingSpec
  simp only [← Trace.iff_spec, ← HardEnd.iff_spec]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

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

namespace CurlingCycle
variable {α : Type*} {d : ℕ → α} {m : α} {n h p r : ℕ}

/- How much of a repeated block is visible at a least continuation -/

private structure Test (d : ℕ → α) (n p r : ℕ) : Prop where
  tag : r ≤ 1
  long : 2 ≤ p
  fits : 2 * p ≤ n + r
  copies : ∀ i, n + 1 + r ≤ i + 3 * p → i + p < n → d i = d (i + p)
end CurlingCycle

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
lemma Coding.forkZero (h : Coding w A e x) (hi : w (e i) = 3) (lo : w (e j) = 2) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) 0 := by
  refine ⟨h.step i, h.step j, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (h.step i).later
  · simpa using (h.step j).later
  · intro t tl tr
    omega
  · simpa using hi
  simpa using lo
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

private def ChangeSpec (w : Line) (A C : Marker) (a c : ℤ) : Prop :=
  (UntilEndSpec w A C a c) ∧
  (∀ i, a < i → i < c → ¬ A.ends w i)

lemma Change.iff_spec (w : Line) (A C : Marker) (a c : ℤ) :
    Change w A C a c ↔ ChangeSpec w A C a c := by
  unfold ChangeSpec
  simp only [← UntilEnd.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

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

private def DirectSpec (w : Line) (A C : Marker) (a c : ℤ) : Prop :=
  (ChangeSpec w A C a c) ∧
  ((piece A a c).recurs w)

lemma Direct.iff_spec (w : Line) (A C : Marker) (a c : ℤ) :
    Direct w A C a c ↔ DirectSpec w A C a c := by
  unfold DirectSpec
  simp only [← Change.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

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

private def RankedSpec (w : Line) (A : Marker) (e : ℕ → ℤ) (D price : ℕ → ℕ) : Prop :=
  (CodingSpec w A e D) ∧
  (∀ i j, price (D i) < price (D j) ↔
    ∃ s, ForkAtSpec w A (e j) (e (j+1)) (e i) (e (i+1)) s) ∧
  (∀ i j, price (D i) = price (D j) → D i = D j)

lemma Ranked.iff_spec (w : Line) (A : Marker) (e : ℕ → ℤ) (D price : ℕ → ℕ) :
    Ranked w A e D price ↔ RankedSpec w A e D price := by
  unfold RankedSpec
  simp only [← Coding.iff_spec, ← ForkAt.iff_spec]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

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

private def TourSpec (w : Line) (A C : Marker) (a b c : ℤ) : Prop :=
  (DirectSpec w A C a c) ∧
  (LiveSpanSpec w C A c b)

lemma Tour.iff_spec (w : Line) (A C : Marker) (a b c : ℤ) :
    Tour w A C a b c ↔ TourSpec w A C a b c := by
  unfold TourSpec
  simp only [← Direct.iff_spec, ← LiveSpan.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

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

private def StreamSpec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) : Prop :=
  (BothSpec w A C R S B M L) ∧
  (TraceSpec w A e) ∧
  (L ≤ e 0)

lemma Stream.iff_spec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) :
    Stream w A C R S B M L e ↔ StreamSpec w A C R S B M L e := by
  unfold StreamSpec
  simp only [← Both.iff_spec, ← Trace.iff_spec]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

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
end BlockRun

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

private def HigherSpec (w : Line) (A C : Marker) (i j : ℕ) (d : ℤ) : Prop :=
  ∃ a b x t u y, TourSpec w C A a b x ∧ TourSpec w C A t u y ∧
    Alternating.tally w A a b = i ∧ Alternating.tally w A t u = j ∧ ForkAtSpec w C a b t u d

lemma Higher.iff_spec (w : Line) (A C : Marker) (i j : ℕ) (d : ℤ) :
    Higher w A C i j d ↔ HigherSpec w A C i j d := by
  unfold Higher HigherSpec
  simp only [← Tour.iff_spec, ← ForkAt.iff_spec]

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

private def PreferredSpec (w : Line) (A C : Marker) (m z : ℕ) : Prop :=
  (0 < z) ∧
  (z ≤ m) ∧
  (∀ i, 0 < i → i ≤ m → i ≠ z → ∃ d, HigherSpec w A C i z d)

lemma Preferred.iff_spec (w : Line) (A C : Marker) (m z : ℕ) :
    Preferred w A C m z ↔ PreferredSpec w A C m z := by
  unfold PreferredSpec
  simp only [← Higher.iff_spec]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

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
lemma test (h : Coding w A e D) (big : 2 ≤ q) : CurlingCycle.Test y t q r :=
  ⟨u.tag,big,u.width,fun _ lo hi => u.copies h lo hi⟩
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

private def BookSpec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H : ℕ) : Prop :=
  (StreamSpec w A C R S B M L e) ∧
  (RankedSpec w A e (spanLabel e) price) ∧
  (Names w C e Q) ∧
  (∀ i j, 0 < counts w C e i → counts w C e j = 0 →
    price (spanLabel e i) < price (spanLabel e j)) ∧
  (0 < H) ∧
  (H ≤ cap w C S) ∧
  (∀ i, price (Q H) ≤ price (spanLabel e i))

lemma Book.iff_spec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H : ℕ) :
    Book w A C R S B M L e price Q H ↔ BookSpec w A C R S B M L e price Q H := by
  unfold BookSpec
  simp only [← Stream.iff_spec, ← Ranked.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6,h7⟩

variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d : ℤ}
  {e : ℕ → ℤ} {price Q y : Seq} {i j k n H t : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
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

private def GreatestSpec (D price : Seq) (J : ℕ) : Prop :=
  (Present D J) ∧
  (∀ i, price (D i) ≤ price J)

lemma Greatest.iff_spec (D price : Seq) (J : ℕ) :
    Greatest D price J ↔ GreatestSpec D price J := by
  unfold GreatestSpec
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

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

private def TurnSpec (D price : Seq) (X W Y : ℕ) : Prop :=
  (Four D X W W Y) ∧
  (∀ v, Four D X W W v → price Y ≤ price v)

lemma Turn.iff_spec (D price : Seq) (X W Y : ℕ) :
    Turn D price X W Y ↔ TurnSpec D price X W Y := by
  unfold TurnSpec
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

private structure Exit (w : Line) (A : Marker) (e : ℕ → ℤ) (X W Y a : ℕ) (s : ℤ) : Prop where
  begin_ : spanLabel e a = X
  one : spanLabel e (a+1) = W
  two : spanLabel e (a+2) = W
  next : spanLabel e (a+3) = Y
  fork : ForkAt w A (e (a+3)) (e (a+4)) (e (a+2)) (e (a+3)) s
  restore : Restored w (e (a+1)) (e (a+3)) (e (a+3)-e (a+2)-s)

private def ExitSpec (w : Line) (A : Marker) (e : ℕ → ℤ) (X W Y a : ℕ) (s : ℤ) : Prop :=
  (spanLabel e a = X) ∧
  (spanLabel e (a+1) = W) ∧
  (spanLabel e (a+2) = W) ∧
  (spanLabel e (a+3) = Y) ∧
  (ForkAtSpec w A (e (a+3)) (e (a+4)) (e (a+2)) (e (a+3)) s) ∧
  (RestoredSpec w (e (a+1)) (e (a+3)) (e (a+3)-e (a+2)-s))

lemma Exit.iff_spec (w : Line) (A : Marker) (e : ℕ → ℤ) (X W Y a : ℕ) (s : ℤ) :
    Exit w A e X W Y a s ↔ ExitSpec w A e X W Y a s := by
  unfold ExitSpec
  simp only [← ForkAt.iff_spec, ← Restored.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6⟩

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

lemma three_top (h : Both w A C R S B M L) (sw : Switches w A C)
    (best : Preferred w C A (cap w C S) z) (zp : 2 ≤ z) (hi : z < cap w C S) :
    Three w C A (cap w C S) (cap w A R) z := by
  obtain ⟨i,r⟩ := preferred_exists h
  have one := (r.one_iff h).mpr sw
  subst i
  have big := h.flip.cap_two
  have hc := h.cap_two
  rcases adjacent h with p|p
  · have q := follows h best big le_rfl
    have e := (p.extend h r hc).unique_descent (q.extend h r zp) h (by omega) hc (by omega) zp
    omega
  exact p.extend h.flip best big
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

theorem valley (best : Preferred w C A (cap w C S) H) (sw : Switches w A C)
    (two : 2 ≤ H) (high : H < k) (size : 2 ≤ d)
    (live : ∀ N, ∃ i, N ≤ i ∧ counts w C e i = cap w C S ∧
      0 < counts w C e (i+1) ∧ counts w C e (i+d) = k ∧
      ∀ j, 0 < j → j < d → counts w C e (i+j) ≤ H) : k = cap w C S := by
  obtain ⟨i,_,_,_,stop,_⟩ := live 0
  have := h.count_bound (i+d)
  exact h.extended (three_top h.toBoth sw best two (by omega)) (by omega) high size live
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

namespace Alternating
open F1Rows F1Rows.Projection F3Trace CurlingWords

private structure Twin (w : Line) (A C : Marker) (a b x y c d z β : ℤ) : Prop where
  long : Tour w A C a b c
  self : Slice w C A c d b
  back : Direct w C A d b
  short : Tour w A C x y z
  last : Direct w C A z y
  fo : ForkAt w A x y a b β
  lo : d-C.len < a+β
  hi : a+β < d
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t s β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i J : ℕ}
lemma singleton_depth (u : LiveSpan w C A d b) (g : BestPair w A C)
    (one : depth w C d b = 1) : Direct w C A d b := by
  refine ⟨⟨u.1,?_⟩,u.2⟩
  intro t lo hi hit
  have r := span_inside u lo.le hi hit
  have pos := depth_pos r
  have le := (depth_le g r u).mpr (by omega)
  have := (depth_eq g r u).mp (by omega)
  omega
namespace Book
variable (h : Book w A C R S B M L e price Q 2)
include h
lemma twin (g : Greatest (spanLabel e) price J) (u : Exit w A e J (Q 2) (Q 1) i β) :
    ∃ c d z, Twin w A C (e (i+2)) (e (i+3)) (e (i+3)) (e (i+4)) c d z β := by
  have src := h.winner u.two
  have small := h.valid
  have tgt := h.identifies (n := 1) (by omega) (by omega) u.next
  obtain ⟨c,v⟩ := h.positive (i := i+2) (by omega)
  obtain ⟨z,f⟩ := h.positive (i := i+3) (by omega)
  have dep : depth w C c (e (i+2+1)) = 2 := (tour_tally v).symm.trans src
  obtain ⟨d,r⟩ := split_depth h.best.toLivePair v.back dep.ge
  have one : depth w C d (e (i+2+1)) = 1 := by have := depth_step r; omega
  have old : Direct w C A d (e (i+3)) := singleton_depth r.piece h.best.toBestPair one
  have high : e (i+2)+β < d := by
    by_contra! bad
    have := h.later_split v old r.next.later.le u.fork bad
    omega
  exact ⟨c,d,z,v,r,old,f,singleton_exit f tgt,u.fork,(h.last_lag g u old).1,high⟩
end Book

namespace Twin
variable (u : Twin w A C a b x y c d z β)
include u
lemma sizes (g : BestPair w A C) :
    c-a = z-x ∧ b-d = y-z ∧ 0 < d-c ∧ d-c < β ∧ c < a+β := by
  have := u.long.out.unique g u.short.out
  have := u.back.unique g.flip u.last
  have := (u.long.len g.toEndPair).1
  have := (u.self.room g.toEndPair.flip).1
  have := u.self.next.later
  have := u.lo
  omega
end Twin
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
lemma extendRight (same : Tail w w x y (x-a)) (step : x-a = y-b) (nn : 0 ≤ x-a) :
    Restored w x y (x-a+k) := by
  have := u.pos
  refine ⟨by omega,Alternating.putTail same u.copy step le_rfl,?_,?_⟩
  · rw [show y-(x-a+k) = b-k by omega]
    exact u.low
  intro j gt cp low
  have back := cp.back nn
  rw [show x-(x-a) = a by omega,show y-(x-a) = b by omega] at back
  apply u.maximal (j-(x-a)) (by omega) back
  rwa [show b-(j-(x-a)) = y-j by omega]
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
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t s : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i H J k : ℕ}
lemma forbid_step (act : Actual w B M) (late : B ≤ c) (lt : c < d) (low : w c = 2)
    (old : Tail w w c d (d-c)) (next : Block w w c d (d-c+1)) : False := by
  have start := old (-(d-c)) le_rfl (by omega)
  rw [show d+ -(d-c) = c by omega,low] at start
  have hit := next (d-c) (by omega) (by omega)
  have same := next 0 le_rfl (by omega)
  rw [add_zero,add_zero,low] at same
  rw [show c+(d-c) = d by omega,← same] at hit
  have nn : 0 ≤ c+ -(d-c) := by
    by_contra! bad
    rw [act.pad _ bad] at start
    omega
  have cube : CuAt w (d+(d-c)) (d-c) := by
    refine ⟨by omega,?_⟩
    intro j lo hi
    rcases lt_or_ge j c with early|late'
    · have cp := old (j-c) (by omega) (by omega)
      rwa [show c+(j-c) = j by omega,show d+(j-c) = j+(d-c) by omega] at cp
    have cp := next (j-c) (by omega) (by omega)
    rwa [show c+(j-c) = j by omega,show d+(j-c) = j+(d-c) by omega] at cp
  have := act.force _ _ (by omega) (by omega) cube
  omega
lemma first_overlap (g : BestPair w A C)
    (u : Tour w A C a b c) (v : Tour w A C x y z)
    (first : Slice w C A c d b) (size : tally w C a b = tally w C x y + 1)
    (common : Block w w a x s) (fit : x+s < y) (early : d < a+s) :
    Block w w c d (d-c+1) := by
  rw [tour_tally u, tour_tally v, depth_step first] at size
  have len := (depth_eq g first.piece v.back).mp (by omega)
  have cp := g.flip.chain first.piece v.back len.le
  have eq := u.out.unique g v.out
  have := g.right.pos
  have := u.out.later
  intro j lo hi
  have f := common (c+j-a) (by omega) (by omega)
  have t := cp (d+j-b) (by omega) (by omega)
  rw [show a+(c+j-a) = c+j by omega,show x+(c+j-a) = y+(d+j-b) by omega] at f
  rw [show b+(d+j-b) = d+j by omega] at t
  exact f.trans t.symm
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords

private structure BreakAt (w : Line) (A : Marker) (e : ℕ → ℤ) (price Q : Seq) (J H k : ℕ) : Prop where
  greatest : Greatest (spanLabel e) price J
  turn : Turn (spanLabel e) price J (Q H) (Q k)
  live : ∀ N, ∃ i s, N ≤ i ∧ Exit w A e J (Q H) (Q k) i s

private def BreakAtSpec (w : Line) (A : Marker) (e : ℕ → ℤ) (price Q : Seq) (J H k : ℕ) : Prop :=
  (GreatestSpec (spanLabel e) price J) ∧
  (TurnSpec (spanLabel e) price J (Q H) (Q k)) ∧
  (∀ N, ∃ i s, N ≤ i ∧ ExitSpec w A e J (Q H) (Q k) i s)

lemma BreakAt.iff_spec (w : Line) (A : Marker) (e : ℕ → ℤ) (price Q : Seq) (J H k : ℕ) :
    BreakAt w A e price Q J H k ↔ BreakAtSpec w A e price Q J H k := by
  unfold BreakAtSpec
  simp only [← Greatest.iff_spec, ← Turn.iff_spec, ← Exit.iff_spec]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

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

private structure LowCase (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β : ℤ) : Prop
    extends Book w A C R S B M L e price Q 2 where
  departure : BreakAt w A e price Q J 2 1
  alpha : 0 < α
  beta : α < β
  early : β+A.len < (Q 2 : ℤ)
  span : (Q 1 : ℤ)-α = (Q 2 : ℤ)-β
  sample : ∃ i, Exit w A e J (Q 2) (Q 1) i β ∧
    Restored w (e (i+4)) (e (i+3)) ((Q 2 : ℤ)-α) ∧
    ∃ k, 0 < k ∧ k ≤ α+1 ∧ w (e (i+2)+α-k) = 2 ∧
      Tail w w (e (i+2)+α) (e (i+2)+β) k

private def LowCaseSpec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β : ℤ) : Prop :=
  (BookSpec w A C R S B M L e price Q 2) ∧
  (BreakAtSpec w A e price Q J 2 1) ∧
  (0 < α) ∧
  (α < β) ∧
  (β+A.len < (Q 2 : ℤ)) ∧
  ((Q 1 : ℤ)-α = (Q 2 : ℤ)-β) ∧
  (∃ i, ExitSpec w A e J (Q 2) (Q 1) i β ∧
    RestoredSpec w (e (i+4)) (e (i+3)) ((Q 2 : ℤ)-α) ∧
    ∃ k, 0 < k ∧ k ≤ α+1 ∧ w (e (i+2)+α-k) = 2 ∧
      Tail w w (e (i+2)+α) (e (i+2)+β) k)

lemma LowCase.iff_spec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β : ℤ) :
    LowCase w A C R S B M L e price Q J α β ↔ LowCaseSpec w A C R S B M L e price Q J α β := by
  unfold LowCaseSpec
  simp only [← Book.iff_spec, ← BreakAt.iff_spec, ← Exit.iff_spec, ← Restored.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6,h7⟩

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
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma smallCount (d : spanLabel e i = Q 1) : counts w C e i = 1 :=
  h.identifies (by omega) (by have := h.valid; omega) d
lemma shortGap : Q 1 < Q 2 := h.order (by omega) (by omega) h.valid
lemma dw (d : spanLabel e i = Q 1) (u : spanLabel e j = Q 2) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) β := by
  obtain ⟨a,v,_⟩ := h.sample
  exact h.relocate v.fork (v.next.trans d.symm) (v.two.trans u.symm)
lemma kD (d : spanLabel e i = Q 1) (gt : 1 < counts w C e j) :
    Restored w (e (i+1)) (e (j+1)) ((Q 2 : ℤ)-α) := by
  obtain ⟨a,v,k,_⟩ := h.sample
  have := h.smallCount v.next
  have := h.winner v.two
  exact h.switchK (i := a+3) (j := a+2) k (by omega)
    (v.next.trans d.symm) (by omega)
lemma kJ (g : spanLabel e i = J) (gt : 0 < counts w C e j) :
    Restored w (e (i+1)) (e (j+1)) ((Q 2 : ℤ)-β) := by
  obtain ⟨a,v,_⟩ := h.sample
  have := h.isSelf h.departure.greatest v.begin_
  have := h.winner v.two
  have cp := v.restore
  rw [h.labelSize v.two] at cp
  exact h.switchK (i := a) (j := a+2) cp (by omega)
    (v.begin_.trans g.symm) (by omega)
lemma location (p : Tour w A C (e i) (e (i+1)) c) :
    c-C.len < e i+α ∧ e i+α < c := by
  obtain ⟨a,v,_⟩ := h.sample
  obtain ⟨u,d,z,twin⟩ := h.twin h.departure.greatest v
  have := twin.sizes h.best.toBestPair
  have := twin.lo
  have := twin.hi
  have := h.labelSize v.two
  have := h.labelSize v.next
  have := h.span
  have : e (a+2+1) = e (a+3) := rfl
  have : e (a+3+1) = e (a+4) := rfl
  have := p.out.unique h.best.toBestPair twin.long.out
  omega
lemma selfAt (d : spanLabel e j = Q 2)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) α) :
    counts w C e i = 0 := by
  by_contra! ne
  have := h.winner d
  obtain ⟨c,p⟩ := h.positive (i := i) (by omega)
  obtain ⟨b,u⟩ := h.positive (i := j) (by omega)
  have := (h.location p).2
  have cp := direct_copy h.best.toBestPair p.out u.out α h.alpha.le (by omega)
  rw [fo.high,fo.low] at cp
  omega
lemma exitD (v : Exit w A e (Q 1) (Q 2) Y i s) :
    s = α ∧ counts w C e (i+3) = 0 := by
  have := h.winner v.two
  have k := h.kD v.begin_ (j := i+2) (by omega)
  have co := k.unique v.restore
  have := h.labelSize v.two
  have : e (i+2+1) = e (i+3) := rfl
  have eq : s = α := by omega
  subst s
  exact ⟨rfl,h.selfAt v.two v.fork⟩
lemma viaD (pair : Pair (spanLabel e) (Q 1) (Q 2)) :
    ∃ Y, Turn (spanLabel e) price (Q 1) (Q 2) Y ∧
      ∀ N, ∃ i, N ≤ i ∧ Exit w A e (Q 1) (Q 2) Y i α ∧ counts w C e (i+3) = 0 := by
  obtain ⟨Y,p,g⟩ := h.after_short h.shortGap pair
  refine ⟨Y,p,?_⟩
  intro N
  obtain ⟨i,s,late,v⟩ := g N
  obtain ⟨rfl,zero⟩ := h.exitD v
  exact ⟨i,late,v,zero⟩
end LowCase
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
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma shortJ : J < Q 2 := by
  obtain ⟨a,v,_⟩ := h.sample
  have low := h.isSelf h.departure.greatest v.begin_
  have := h.winner v.two
  have lt := h.self_short low (j := a+2) (by omega)
  rwa [v.begin_,v.two] at lt
lemma keyD : KeyAt w A e price (Q 1) β := by
  refine h.key_of_turn h.departure.turn h.shortJ ?_
  intro i s v
  exact forkUnique v.fork (h.dw v.next v.two)
end LowCase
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
  {B M L α β l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t r H J X Y : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma localExit (d : Bid w A e (spanLabel e) y a (t+3) i l p s f B 1 r)
    (b : y t = X) (c : y (t+1) = Q H) (z : y (t+2) = Q H) :
    Exit w A e X (Q H) (y (t+3)) (a+t) s := by
  have x := (d.agree (t+1) (by omega)).trans c
  have u := (d.agree (t+2) (by omega)).trans z
  have last := d.agree (t+3) le_rfl
  have win := d.win
  rw [← Nat.add_assoc] at x u last win
  have zero : r = 0 := by
    by_contra! bad
    have tag := d.tag
    have rr : r = 1 := by omega
    subst r
    have lo := h.winner x
    have hi := h.winner u
    have := h.partial_one (i := a+t+1) win (by rw [hi]; exact h.pos)
    exact this.not_ge (hi.trans lo.symm).ge
  have cp := win.completeFrom h.actual h.basic zero (u := a+t) (by omega)
  have fo := win.fork
  rw [show a+t+3-1 = a+t+2 by omega] at fo cp
  exact ⟨(d.agree t (by omega)).trans b,x,u,last,fo,cp⟩
lemma nextTurn (v : Routine w A e price y B (t+3))
    (turn : Turn (spanLabel e) price X (Q H) Y)
    (fixed : ∀ i s Z, Exit w A e X (Q H) Z i s → s = α)
    (key : KeyAt w A e price Y α)
    (b : y t = X) (c : y (t+1) = Q H) (z : y (t+2) = Q H) :
    y (t+3) = Y := by
  by_contra ne
  have up := turn.least (y (t+3)) (by
    intro N
    obtain ⟨a,le,g⟩ := v.live N
    refine ⟨a+t,by omega,(g t (by omega)).trans b,?_,?_,?_⟩
    · rw [Nat.add_assoc]
      exact (g _ (by omega)).trans c
    · rw [Nat.add_assoc]
      exact (g _ (by omega)).trans z
    rw [Nat.add_assoc]
    exact g _ (by omega))
  have seen : Present (spanLabel e) Y := by
    intro N
    obtain ⟨a,le,_,_,_,last⟩ := turn.word N
    exact ⟨a+3,by omega,last⟩
  obtain ⟨a,i,l,p,s,f,r,eq,d⟩ := h.bidAt v seen up ne
  have ex := h.localExit d b c z
  have split := fixed _ _ _ ex
  have init := d.initial
  rw [← Nat.add_assoc] at init
  have tie := h.lag_unique ex.fork ex.two init d.win.pay.shift
  have gt := h.higher (i := i) (by
    intro same
    exact h.notTriple turn.word (eq.symm.trans same))
  have alt := key i (a+t+2) eq (by rwa [ex.two,← eq])
  have low := init.low
  rw [tie,split,alt.high] at low
  omega
end Book

namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma nextD (v : Routine w A e price y B (t+3)) (b : y t = J)
    (c : y (t+1) = Q 2) (z : y (t+2) = Q 2) : y (t+3) = Q 1 := by
  refine h.nextTurn v h.departure.turn ?_ h.keyD b c z
  intro i s Z u
  have eq := h.kJ u.begin_ (j := i+2) (by rw [h.winner u.two]; omega)
  have := eq.unique u.restore
  have := h.labelSize u.two
  have : e (i+2+1) = e (i+3) := rfl
  omega
end LowCase
end Alternating

namespace CurlingWheel
open CurlingWords CurlingCycle

private structure Plan (b : Seq) (n δ X W D : ℕ) : Prop where
  seed : (n = 0 ∧ δ = 1 ∧ X ≠ W) ∨ (0 < n ∧ δ = 0 ∧ X = D)
  different : D ≠ W
  away : ∀ i, i ≤ n → b i ≠ W ∧ b i ≠ D
  unique : ∀ i j, i ≤ n → j ≤ n → b i = b j → i = j
private def phase (n δ i : ℕ) : ℕ :=
  if i < δ+(n+6) then i-δ else
  if i < δ+2*(n+6) then i-(δ+(n+6)) else i-(δ+2*(n+6))
private def face (b : Seq) (n W D i : ℕ) : ℕ :=
  if i ≤ n then b i else if i = n+3 then D else W
variable {b : Seq} {n δ X W D i j t q r : ℕ}
lemma phase_size (hi : i < δ+3*(n+6)) : phase n δ i < n+6 := by
  unfold phase
  split_ifs <;> omega
lemma phase_at (lo : δ ≤ i) :
    i = δ+phase n δ i ∨ i = δ+(n+6)+phase n δ i ∨
      i = δ+2*(n+6)+phase n δ i := by
  unfold phase
  split_ifs <;> omega
lemma phase_next (lo : δ ≤ i) (hi : i+1 < δ+3*(n+6)) :
    phase n δ (i+1) = phase n δ i + 1 ∨
      (phase n δ i = n+5 ∧ phase n δ (i+1) = 0) := by
  unfold phase
  split_ifs <;> omega
lemma phase_step (lo : δ ≤ i) (hi : i < δ+2*(n+6)) :
    phase n δ (i+(n+6)) = phase n δ i := by
  unfold phase
  split_ifs <;> omega
namespace Plan
variable (h : Plan b n δ X W D)
include h
lemma same_face (_hi : i ≤ n+5) (_hj : j ≤ n+5)
    (ne : face b n W D i ≠ W) (eq : face b n W D i = face b n W D j) : i = j := by
  unfold face at ne eq
  by_cases li : i ≤ n
  · rw [if_pos li] at eq
    split_ifs at eq with lj
    · exact h.unique i j li lj eq
    · exact ((h.away i li).2 eq).elim
    exact ((h.away i li).1 eq).elim
  rw [if_neg li] at ne eq
  have ix : i = n+3 := by
    by_contra bad
    exact ne (if_neg bad)
  rw [if_pos ix] at eq
  split_ifs at eq with lj
  · exact ((h.away j lj).2 eq.symm).elim
  · omega
  exact (h.different eq).elim
lemma atW (hi : i ≤ n+5) (eq : face b n W D i = W) :
    i = n+1 ∨ i = n+2 ∨ i = n+4 ∨ i = n+5 := by
  unfold face at eq
  split_ifs at eq with lo
  · exact ((h.away _ lo).1 eq).elim
  · exact (h.different eq).elim
  omega
end Plan
end CurlingWheel

namespace CurlingWheel
open CurlingWords

private structure Moves (b y : Seq) (n W D t : ℕ) : Prop where
  self : ∀ k, k < n → 1 ≤ t → y (t-1) = b k → y t = b (k+1)
  last : 1 ≤ t → y (t-1) = b n → y t = W
  jw : 2 ≤ t → y (t-2) = b n → y (t-1) = W → y t = W
  dw : 2 ≤ t → y (t-2) = D → y (t-1) = W → y t = W
  wd : 2 ≤ t → y (t-2) = W → y (t-1) = D → y t = W
  jww : 3 ≤ t → y (t-3) = b n → y (t-2) = W → y (t-1) = W → y t = D
  dww : 3 ≤ t → y (t-3) = D → y (t-2) = W → y (t-1) = W → y t = b 0
end CurlingWheel

namespace F1
namespace FourReturns
open EventWidth

private inductive Token
  | W | D | N | J
  deriving DecidableEq
open Token
private instance : Fintype Token := ⟨{W, D, N, J}, by intro t; cases t <;> simp⟩
variable {x : ℕ → Token} {a b k m q s t cut : ℕ}

private structure MatchAt (x : ℕ → Token) (s m : ℕ) : Prop where
  pos : 0 < m
  mid : x (s+m) = W
  shift : ∀ i, 0 < i → i < 2*m → x (s+i) = x (s+i+m)
lemma MatchAt.copy (r : MatchAt x s m) (i : ℕ) (hi : 0 < i) (end_ : i < 2*m) :
    x (s+i) = x (s+m+i) := by
  rw [show s+m+i = s+i+m by omega]
  exact r.shift i hi end_
lemma MatchAt.collision (r : MatchAt x s m) (h : MatchAt x s q)
    (ban : NoCube x 0) (lt : m < q) (different : x (s+3*m) ≠ W) : False := by
  have pos := r.pos
  by_cases le : q ≤ 2*m
  · apply different
    have last := h.copy (3*m-q) (by omega) (by omega)
    rw [show s+q+(3*m-q) = s+3*m by omega] at last
    rw [← last]
    by_cases eq : q = 2*m
    · rw [show 3*m-q = m by omega]
      exact r.mid
    have left := r.copy (2*m-q) (by omega) (by omega)
    have right := h.copy (2*m-q) (by omega) (by omega)
    rw [show s+m+(2*m-q) = s+(3*m-q) by omega] at left
    rw [show s+q+(2*m-q) = s+m+m by omega] at right
    exact left.symm.trans (right.trans ((r.shift m pos (by omega)).symm.trans r.mid))
  · apply ban (s+q) (by omega) m pos
    intro i hi
    have right := h.copy (i+m) (by omega) (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc] at right
    by_cases zero : i = 0
    · subst i
      simp only [Nat.add_zero] at right ⊢
      exact h.mid.trans (r.mid.symm.trans right)
    exact (h.copy i (by omega) (by omega)).symm.trans
      ((r.shift i (by omega) hi).trans right)
lemma MatchAt.transfer (r : MatchAt x s m) (end_ : a = s+3*m)
    (fits : 3*m ≤ k) (hb : k ≤ b) (same : PastEq x a b k) :
    MatchAt x (b-3*m) m ∧ x (b-3*m) = x s := by
  have pos := r.pos
  have tr (i : ℕ) (hi : i < 3*m) : x (b-3*m+i) = x (s+i) := by
    have e := same (3*m-i-1) (by omega)
    rw [show a-(3*m-i-1+1) = s+i by omega,
        show b-(3*m-i-1+1) = b-3*m+i by omega] at e
    exact e.symm
  refine ⟨⟨pos,(tr m (by omega)).trans r.mid,?_⟩,by simpa using tr 0 (by omega)⟩
  intro i ip ih
  rw [Nat.add_assoc (b-3*m) i m,tr i (by omega),tr (i+m) (by omega),
    ← Nat.add_assoc s i m]
  exact r.shift i ip ih

private structure Data (x : ℕ → Token) (cut : ℕ) : Prop where
  ban : NoCube x 0
  pair : ∀ t, x t = N ↔ 0 < t ∧ x (t-1) = D
  needJ : ∀ t ≥ cut, x t = J → ∃ s m, t = s+3*m ∧ MatchAt x s m ∧ x s = N
  needD : ∀ t ≥ cut, x t = D → ∃ s m, t = s+3*m ∧ MatchAt x s m ∧ x s = J
  forceJ : ∀ s m, cut ≤ s+3*m → MatchAt x s m → x s = N → x (s+3*m) = J
  forbidW : ∀ s m, cut ≤ s+3*m → MatchAt x s m → x s = J → x (s+3*m) ≠ W
private def Paid (x : ℕ → Token) (t : ℕ) : Prop := x t = J ∨ x t = D
private def Bill (x : ℕ → Token) (t c : ℕ) : Prop :=
  ∃ s m, t = s+3*m ∧ MatchAt x s m ∧
    ((x t = J ∧ x s = N ∧ c = s-1) ∨ (x t = D ∧ x s = J ∧ c = s))
lemma Data.pay (h : Data x cut) (ht : cut ≤ t) (p : Paid x t) :
    ∃ c, Bill x t c := by
  rcases p with e|e
  · obtain ⟨u,v,eq,r,src⟩ := h.needJ t ht e
    exact ⟨u-1,u,v,eq,r,Or.inl ⟨e,src,rfl⟩⟩
  · obtain ⟨u,v,eq,r,src⟩ := h.needD t ht e
    exact ⟨u,u,v,eq,r,Or.inr ⟨e,src,rfl⟩⟩
lemma Bill.back {c : ℕ} (p : Bill x t c) (h : Data x cut) :
    c ≤ t ∧ Paid x c := by
  obtain ⟨u,v,e,r,either⟩ := p
  rcases either with ⟨_,src,rfl⟩|⟨_,src,rfl⟩
  · exact ⟨by omega,Or.inr ((h.pair u).mp src).2⟩
  · exact ⟨by omega,Or.inl src⟩
lemma Bill.raw {c : ℕ} (p : Bill x t c) (h : Data x cut) :
    ∃ u v, t = u+3*v ∧ MatchAt x u v ∧ x t ≠ W ∧
      u = (if x c = D then c+1 else c) := by
  obtain ⟨u,v,e,r,either⟩ := p
  refine ⟨u,v,e,r,?_⟩
  rcases either with ⟨ans,src,rfl⟩|⟨ans,src,rfl⟩
  · obtain ⟨pos,prev⟩ := (h.pair u).mp src
    rw [if_pos prev]
    exact ⟨by simp [ans],by omega⟩
  · simp [src,ans]
lemma Bill.unique {c : ℕ} (p : Bill x a c) (r : Bill x b c)
    (h : Data x cut) : a = b := by
  obtain ⟨u,v,ea,f,da,eu⟩ := p.raw h
  obtain ⟨y,z,eb,g,db,ey⟩ := r.raw h
  have same := eu.trans ey.symm
  rw [← same] at g eb
  rw [ea] at da
  rw [eb] at db
  rcases lt_trichotomy v z with lt|eq|lt
  · exact (f.collision g h.ban lt da).elim
  · omega
  · exact (g.collision f h.ban lt db).elim
lemma Bill.toJ {c d : ℕ} (p : Bill x a c) (h : Data x cut)
    (eq : x a = J) (len : a ≤ c+d) (hb : cut+(d+1) ≤ b)
    (same : PastEq x a b (d+1)) : x b = J := by
  obtain ⟨u,v,e,r,either⟩ := p
  rcases either with ⟨_,src,ec⟩|⟨ans,_,_⟩
  · obtain ⟨match_,first⟩ := r.transfer e (by omega : 3*v ≤ d+1) (by omega) same
    have final := h.forceJ (b-3*v) v (by omega) match_ (first.trans src)
    rwa [show b-3*v+3*v = b by omega] at final
  · simp [ans] at eq
lemma Bill.notW {c d : ℕ} (p : Bill x a c) (h : Data x cut)
    (eq : x a = D) (len : a ≤ c+d) (hb : cut+(d+1) ≤ b)
    (same : PastEq x a b (d+1)) : x b ≠ W := by
  obtain ⟨u,v,e,r,either⟩ := p
  rcases either with ⟨ans,_,_⟩|⟨_,src,ec⟩
  · simp [ans] at eq
  · obtain ⟨match_,first⟩ := r.transfer e (by omega : 3*v ≤ d+1) (by omega) same
    have final := h.forbidW (b-3*v) v (by omega) match_ (first.trans src)
    rwa [show b-3*v+3*v = b by omega] at final

theorem impossible (h : Data x cut) : False := by
  classical
  have one (t : ℕ) (lower : cut ≤ t) (hit : Paid x t) :
      ∃ c, Bill x t c := by
    exact h.pay lower hit
  choose! f bill using one
  have free : NoCube x cut := fun a _ => h.ban a (Nat.zero_le a)
  apply EventWidth.paid (f := f) free (Paid x)
  · intro t ht pt
    exact (bill t ht pt).back h
  · intro a ha b hb pa pb eq
    have left := bill a ha pa
    rw [eq] at left
    exact left.unique (bill b hb pb) h
  · intro d
    refine ⟨d+1,?_⟩
    intro a b ha hb sa sb same
    have aj (e : x a = J) : x b = J :=
      (bill a (by omega) (Or.inl e)).toJ h e (sa (Or.inl e)) hb same
    have bj (e : x b = J) : x a = J :=
      (bill b (by omega) (Or.inl e)).toJ h e (sb (Or.inl e)) ha same.symm
    have ad (e : x a = D) : x b ≠ W :=
      (bill a (by omega) (Or.inr e)).notW h e (sa (Or.inr e)) hb same
    have bd (e : x b = D) : x a ≠ W :=
      (bill b (by omega) (Or.inr e)).notW h e (sb (Or.inr e)) ha same.symm
    have prev : x (a-1) = x (b-1) := same 0 (by omega)
    have paired : x a = N ↔ x b = N := by
      rw [h.pair a,h.pair b,prev]
      exact ⟨fun e => ⟨by omega,e.2⟩,fun e => ⟨by omega,e.2⟩⟩
    cases ea : x a <;> cases eb : x b <;> simp [ea,eb] at aj bj ad bd paired ⊢
end FourReturns
end F1

namespace F3Trace.Four
open F1.FourReturns
open F1.FourReturns.Token
private def count : F1.FourReturns.Token → ℕ
  | J => 0
  | D => 1
  | W => 2
  | N => 3

private structure Shape (w : Line) (A : Marker) (e : ℕ → ℤ) (x : ℕ → F1.FourReturns.Token) (δ : ℤ)
    : Prop extends Coding w A e x where
  existsW : ∃ i, x i = W
  existsD : ∃ i, x i = D
  pair : ∀ t, x t = N ↔ 0 < t ∧ x (t-1) = D
  starts : ∀ i, x i ≠ J → w (e i) = 2
  jump : ∀ i, x i = J → w (e i) = 3
  early : ∀ i, x i = W → δ+A.len ≤ e (i+1)-e i
  dw : ∀ i j, x i = D → x j = W →
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) δ
  nd : ∀ i j, x i = N → x j = D →
    ∃ s, ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s
  order : ∀ i j, Tail w w (e (i+1)) (e (j+1)) (e (j+1)-e j) → count (x j) ≤ count (x i)
  fullW : ∀ i j, x i = N → x j = W →
    Tail w w (e (i+1)) (e (j+1)) (e (j+1)-e j)
  partW : ∀ i j, x i = J → x j = W →
    Tail w w (e (i+1)) (e (j+1)) (e (j+1)-e j-δ)
  extraD : ∀ i j, 1 < count (x i) → x j = D →
    ∃ k, e (j+1)-e j < k ∧ Tail w w (e (i+1)) (e (j+1)) k ∧ w (e (j+1)-k) = 2
  extraW : ∀ i j, x i = D → x j = W →
    ∃ k, e (j+1)-e j-δ < k ∧ Tail w w (e (i+1)) (e (j+1)) k ∧ w (e (j+1)-k) = 2
variable {w : Line} {A : Marker} {e : ℕ → ℤ} {x : ℕ → F1.FourReturns.Token}
  {i j n q r u cut : ℕ} {B M δ l s p f : ℤ}
lemma matchTrail (m : MatchAt x u q) : Trail x u q := by
  intro i il ih
  have cp := m.shift (i-u) (by omega) (by omega)
  rwa [show u+(i-u) = i by omega] at cp
lemma matchFrom (h : Shape w A e x δ) (v : Window w A e n l p s f B q r)
    (full : r = 0) (atU : n = u+3*q) (mid : x (n-q) = W) : MatchAt x u q := by
  have path := v.trail h.toCoding full atU.symm
  have pos := v.pos
  refine ⟨pos, ?_, ?_⟩
  · rw [path _ (by omega) (by omega), show u+q+q = n-q by omega]
    exact mid
  intro k kl kh
  exact path _ (by omega) (by omega)
namespace Shape
variable (h : Shape w A e x δ)
include h
lemma sourceJ (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j)) :
    x j = W ∧ x i = N := by
  have ne := h.extended cp le_rfl
  have order := h.order i j cp.copy
  have nD : x j ≠ D := by
    intro eq
    have big : 1 < count (x i) := by
      rw [eq] at order ne
      cases he : x i <;> simp [he, count] at order ne ⊢
    obtain ⟨k, gt, m, low⟩ := h.extraD i j big eq
    exact cp.maximal k gt m low
  have nj : x j ≠ J := by
    intro eq
    have hi := h.jump j eq
    have lo := cp.low
    rw [show e (j+1)-(e (j+1)-e j) = e j by omega] at lo
    omega
  cases ei : x i <;> cases ej : x j <;> simp [ei, ej, count] at ne order nD nj ⊢
lemma comparatorD (fork : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (di : x i = D) : x j = W ∧ s = δ := by
  cases ej : x j with
  | W => exact ⟨rfl, forkUnique fork (h.dw i j di ej)⟩
  | D => exact (h.different fork (di.trans ej.symm)).elim
  | N =>
    obtain ⟨t, flip⟩ := h.nd j i ej di
    exact (forkOpposite fork flip).elim
  | J =>
    have flip := h.forkZero (h.jump j ej) (h.starts i (by simp [di]))
    exact (forkOpposite fork flip).elim
lemma sourceD (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-δ))
    (wj : x j = W) (pos : 0 < δ) : x i = J := by
  cases ei : x i with
  | W => exact (h.extended cp (by omega) (ei.trans wj.symm)).elim
  | D =>
    obtain ⟨k,gt,m,low⟩ := h.extraW i j ei wj
    exact (cp.maximal k gt m low).elim
  | N =>
    have lo := h.starts j (by simp [wj])
    exact (cp.maximal _ (by omega) (h.fullW i j ei wj)
      (by rwa [show e (j+1)-(e (j+1)-e j) = e j by omega])).elim
  | J => rfl
lemma needJ (act : Actual w B M) (good : B ≤ e 0) (offers : Offers w A e B cut)
    (late : cut ≤ n) (jn : x n = J) :
    ∃ u q, n = u+3*q ∧ MatchAt x u q ∧ x u = N := by
  obtain ⟨k,wk⟩ := h.existsW
  have hi := h.jump n jn
  obtain ⟨p,s,f,q,r,v⟩ := offers n late k 0
    (h.forkZero hi (h.starts k (by simp [wk])))
  have less : x (n-q) ≠ J := fun eq => h.different v.fork (jn.trans eq.symm)
  have zero := forkUnique v.fork (h.forkZero hi (h.starts _ less))
  have all : r = 0 := by
    rcases v.clip with c | c
    · exact c.1
    have := v.pay.copied.span h.hard
    omega
  have start : n = n-3*q+3*q := by have := v.fits; omega
  have cp := v.completeFrom act good all start
  rw [zero, sub_zero] at cp
  obtain ⟨mid, src⟩ := h.sourceJ cp
  exact ⟨_, _, start, matchFrom h v all start mid, src⟩
lemma needD (act : Actual w B M) (good : B ≤ e 0) (offers : Offers w A e B cut)
    (late : cut ≤ n) (dn : x n = D) :
    ∃ u q, n = u+3*q ∧ MatchAt x u q ∧ x u = J := by
  obtain ⟨k,wk⟩ := h.existsW
  obtain ⟨p,s,f,q,r,v⟩ := offers n late k δ (h.dw n k dn wk)
  obtain ⟨mid, eq⟩ := h.comparatorD v.fork dn
  have pos : 0 < δ := by
    have nn := v.fork.nn
    have hi := v.fork.high
    have lo := h.starts n (by simp [dn])
    by_contra! bad
    rw [show s = 0 by omega, add_zero, lo] at hi
    omega
  have all : r = 0 := by
    rcases v.clip with c | c
    · exact c.1
    have small := h.early _ mid
    rw [v.back, ← v.next] at small
    omega
  have start : n = n-3*q+3*q := by have := v.fits; omega
  have cp := v.completeFrom act good all start
  rw [eq] at cp
  exact ⟨_, _, start, matchFrom h v all start mid, h.sourceD cp mid pos⟩
lemma forceJ (act : Actual w B M) (good : B ≤ e 0) (m : MatchAt x u q)
    (nu : x u = N) : x (u+3*q) = J := by
  have cp := h.fullW _ _ nu m.mid
  have enough := fitsOfLow act cp (by have := (h.step (u+q)).later; omega)
    (by rw [show e (u+q+1)-(e (u+q+1)-e (u+q)) = e (u+q) by omega]
        exact h.starts _ (by simp [m.mid]))
  have high := h.force act good (s := 0) (by omega) m.pos (matchTrail m)
    (by rwa [sub_zero]) (by intro i lo hi; omega) (by rwa [sub_zero])
  by_contra bad
  rw [add_zero, h.starts _ bad] at high
  omega
lemma forbidW (act : Actual w B M) (good : B ≤ e 0) (m : MatchAt x u q)
    (ju : x u = J) : x (u+3*q) ≠ W := by
  intro endW
  have cp := h.partW _ _ ju m.mid
  obtain ⟨i, di⟩ := h.existsD
  have fork := h.dw i _ di m.mid
  have lo := fork.low
  have nn := fork.nn
  have enough := fitsOfLow act cp (by have := fork.before; omega)
    (by rwa [show e (u+q+1)-(e (u+q+1)-e (u+q)-δ) = e (u+q)+δ by omega])
  have pos := m.pos
  have midW : x (u+2*q) = W := by
    have eq := m.shift q pos (by omega)
    rw [show u+q+q = u+2*q by omega, m.mid] at eq
    exact eq.symm
  have shift := ((h.code (u+2*q) (u+3*q)).mp (midW.trans endW.symm)).2
  have high := h.force act good (s := δ) (by omega) pos (matchTrail m) cp
    (by intro k kl kh; exact shift k kl (by have := (h.dw i _ di midW).before; omega)) enough
  have := (h.dw i _ di endW).low
  omega

theorem impossible (act : Actual w B M) (base : 4*B ≤ e 0) : False := by
  have good : B ≤ e 0 := by have := act.bp; omega
  obtain ⟨T, off⟩ := h.offers act h.hard base
  apply F1.FourReturns.impossible (x := x) (cut := T)
  exact ⟨fun u _ q => h.noCube act good u q, h.pair,
    fun _ => h.needJ act good off, fun _ => h.needD act good off,
    fun _ _ _ => h.forceJ act good, fun _ _ _ => h.forbidW act good⟩
end Shape
end F3Trace.Four

namespace Alternating
open F1Rows F3Trace CurlingWords F1.FourReturns
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j J n : ℕ}
private def shade (n : ℕ) : F1.FourReturns.Token :=
  if n = 0 then .J else if n = 1 then .D else if n = 2 then .W else .N
lemma shade_zero : shade n = .J ↔ n = 0 := by
  unfold shade
  split_ifs <;> simp_all
lemma shade_one : shade n = .D ↔ n = 1 := by
  unfold shade
  split_ifs <;> simp_all
lemma shade_two : shade n = .W ↔ n = 2 := by
  unfold shade
  split_ifs <;> simp_all
lemma shade_many : shade n = .N ↔ 2 < n := by
  unfold shade
  split_ifs <;> simp <;> omega
lemma shade_count (le : n ≤ 3) : F3Trace.Four.count (shade n) = n := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl|rfl <;> rfl
private def Sole (w : Line) (C : Marker) (e : ℕ → ℤ) (J : ℕ) : Prop :=
  ∀ i, counts w C e i = 0 → spanLabel e i = J
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma codeSmall (sole : Sole w C e J) (small : cap w C S ≤ 3) :
    Coding w A e (fun i => shade (counts w C e i)) := by
  refine ⟨h.toTrace,h.best.left,?_⟩
  intro i j
  rw [← h.literal.code i j]
  constructor
  · intro eq
    have same := congrArg F3Trace.Four.count eq
    change F3Trace.Four.count (shade (counts w C e i)) =
      F3Trace.Four.count (shade (counts w C e j)) at same
    rw [shade_count ((h.count_bound i).trans small),
        shade_count ((h.count_bound j).trans small)] at same
    rcases Nat.eq_zero_or_pos (counts w C e i) with zero|pos
    · exact (sole i zero).trans (sole j (same.symm.trans zero)).symm
    exact (h.names i pos).trans (h.atCount same.symm pos).symm
  exact fun eq => congrArg shade (h.count_unique eq)
end LowCase
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1.FourReturns
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q : Seq} {i j J : ℕ}
namespace LowCase
variable (h : LowCase w A C R S B M L e price Q J α β)
include h
lemma atW (u : shade (counts w C e i) = .W) : spanLabel e i = Q 2 :=
  h.atCount (shade_two.mp u) (by omega)
lemma atD (d : shade (counts w C e i) = .D) : spanLabel e i = Q 1 :=
  h.atCount (shade_one.mp d) (by omega)
lemma earlyAt (u : shade (counts w C e i) = .W) : β+A.len ≤ e (i+1)-e i := by
  rw [h.labelSize (h.atW u)]
  exact h.early.le
lemma forkAtDW (d : shade (counts w C e i) = .D) (u : shade (counts w C e j) = .W) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) β :=
  h.dw (h.atD d) (h.atW u)
end LowCase
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingWheel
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
lemma shortRow (sole : Sole w C e J) : cap w A R = 2 := by
  have := h.toBoth.flip.cap_two
  by_contra! ne
  obtain ⟨a,_,gt,u⟩ := h.freeRun (n := 2) (by omega) 0
  obtain ⟨x,v⟩ := h.run_step.mp u
  obtain ⟨y,f⟩ := h.run_step.mp v
  have low := h.lowTour (h.run_zero.mp f)
  have hi := h.afterDouble (i := a) (by omega) ((sole _ x).trans (sole _ y).symm)
  exact (by decide : (2 : ℤ) ≠ 3) (low.symm.trans hi)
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
open F1Rows F3Trace CurlingWords CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q b : Seq}
  {a i j k n H J : ℕ}
lemma Rise.before (u : Rise w A C e price J i n) (lt : j < k) (le : k ≤ n) :
    price (spanLabel e (i+j)) < price (spanLabel e (i+k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have step := u.inc k (by omega)
    rcases lt_or_eq_of_le (show j ≤ k by omega) with l|r
    · exact (ih l (by omega)).trans step
    subst j
    exact step
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j k n J δ X : ℕ}
private def blockWord (e : ℕ → ℤ) (i : ℕ) : Seq := fun k => spanLabel e (i+k)
end Alternating

namespace Alternating
open F1Rows F1Rows.Projection F3Trace CurlingWords

private structure Interior (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H J : ℕ) : Prop
    extends Book w A C R S B M L e price Q H where
  sw : Switches w A C
  pref : Preferred w C A (cap w C S) H
  two : 2 ≤ H
  high : H < cap w C S
  peak : Greatest (spanLabel e) price J

private def InteriorSpec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H J : ℕ) : Prop :=
  (BookSpec w A C R S B M L e price Q H) ∧
  (SwitchesSpec w A C) ∧
  (PreferredSpec w C A (cap w C S) H) ∧
  (2 ≤ H) ∧
  (H < cap w C S) ∧
  (GreatestSpec (spanLabel e) price J)

lemma Interior.iff_spec (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H J : ℕ) :
    Interior w A C R S B M L e price Q H J ↔ InteriorSpec w A C R S B M L e price Q H J := by
  unfold InteriorSpec
  simp only [← Book.iff_spec, ← Switches.iff_spec, ← Preferred.iff_spec, ← Greatest.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6⟩

variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q : Seq} {H J k d : ℕ}
lemma Interior.valley_end (h : Interior w A C R S B M L e price Q H J)
    (lt : H < k) (size : 2 ≤ d)
    (v : ∀ N, ∃ i, N ≤ i ∧ counts w C e i = cap w C S ∧
      0 < counts w C e (i+1) ∧ counts w C e (i+d) = k ∧
      ∀ j, 0 < j → j < d → counts w C e (i+j) ≤ H) : k = cap w C S :=
  h.valley h.pref h.sw h.two lt size v
lemma Interior.top_count (h : Interior w A C R S B M L e price Q H J)
    {i : ℕ} (v : spanLabel e i = Q (cap w C S)) : counts w C e i = cap w C S :=
  h.identifies (h.pos.trans h.high) le_rfl v
lemma Interior.short_self (h : Interior w A C R S B M L e price Q H J) : J < Q H := by
  obtain ⟨i,_,x⟩ := h.peak.live 0
  obtain ⟨j,_,v⟩ := h.head 0
  have lt := h.self_short (h.isSelf h.peak x) (j := j) (by rw [h.winner v]; exact h.pos)
  rwa [x,v] at lt
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords

private structure Crown (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (H J : ℕ) : Prop
    extends Interior w A C R S B M L e price Q H J where
  sole : Sole w C e J
  highJ : ∀ i, spanLabel e i = J → w (e i) = 3
  row : cap w A R = 2
  whole : ∀ i j, spanLabel e i = Q H → H < counts w C e j →
    Restored w (e (i+1)) (e (j+1)) (Q H : ℤ)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq} {i j H J a k : ℕ}
namespace Interior
variable (h : Interior w A C R S B M L e price Q H J)
include h
lemma crown_of_double (hot : H < counts w C e a)
    (one : spanLabel e (a+1) = Q H) (two : spanLabel e (a+2) = Q H) :
    Crown w A C R S B M L e price Q H J := by
  have hit := h.winner one
  have gt : counts w C e (a+1) < counts w C e a := by omega
  have high := h.afterDouble gt (one.trans two.symm)
  have sole := h.uniqueSelf h.peak high
  have self : counts w C e (a+3) = 0 := by
    by_contra! ne
    have := h.lowTour (i := a+3) (by omega)
    omega
  refine ⟨h,sole,?_,h.shortRow sole,?_⟩
  · intro i eq
    exact (h.begins (eq.trans (sole _ self).symm)).trans high
  intro i j eq big
  have cp := h.plateau gt (one.trans two.symm) (by rw [hit]; exact h.pos)
  rw [h.labelSize one] at cp
  exact h.switchK (i := a+1) (j := a) cp.swapEnds gt (one.trans eq.symm) (by omega)
lemma after_top (v : Often (spanLabel e) y 3)
    (x : y 0 = Q (cap w C S)) (one : y 1 = Q H) (eq : y 2 = Q k)
    (big : H < k) (le : k ≤ cap w C S) : k = cap w C S := by
  apply h.valley_end big (d := 2) (by omega)
  intro N
  obtain ⟨a,late,g⟩ := v N
  have mid := h.winner ((g 1 (by omega)).trans one)
  refine ⟨a,late,h.top_count ((g 0 (by omega)).trans x),
    by rw [mid]; exact h.pos,h.identifies (h.pos.trans big) le ((g 2 (by omega)).trans eq),?_⟩
  intro i lo hi
  rw [show i = 1 by omega,mid]
lemma top_choice (v : Often (spanLabel e) y 3) (cheap : Cheapest (spanLabel e) price y 2)
    (x : y 0 = Q (cap w C S)) (one : y 1 = Q H) (ne : y 2 ≠ Q H) :
    y 2 = Q (cap w C S) ∧ ∃ a l p s f,
      spanLabel e a = Q (cap w C S) ∧ spanLabel e (a+1) = Q H ∧
      spanLabel e (a+2) = Q (cap w C S) ∧ F3Trace.Window w A e (a+2) l p s f B 1 1 := by
  obtain ⟨a,i,l,p,s,f,q,r,_,_,d⟩ := h.bid v cheap ne 0
  have := d.positive
  have := d.tag
  have := d.width
  have : q = 1 := by omega
  subst q
  have mid := (d.agree 1 (by omega)).trans one
  have end_ := d.agree 2 le_rfl
  have z : r = 1 := by
    by_contra! bad
    have eq := d.copies h.literal (k := 0) (by omega) (by omega)
    have lt := h.order h.pos h.high le_rfl
    exact lt.ne (one.symm.trans (eq.symm.trans x))
  subst r
  have high := h.winner mid
  have more := h.partial_target d.win (by
    rw [show a+2-1 = a+1 by omega,high]
    exact h.pos)
  rw [show a+2-1 = a+1 by omega,high] at more
  have label := h.names (a+2) (h.pos.trans more)
  have same := h.after_top v x one (end_.symm.trans label) more (h.count_bound _)
  rw [same] at label
  exact ⟨end_.symm.trans label,a,l,p,s,f,(d.agree 0 (by omega)).trans x,mid,label,d.win⟩
end Interior
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {n t k i j a H J q r : ℕ}
namespace Crown
variable (h : Crown w A C R S B M L e price Q H J)
include h
lemma noTiny (d : F3Trace.Window w A e (a+2) l p s f B 1 1)
    (mid : spanLabel e (a+1) = Q H) : False := by
  have win := h.winner mid
  have gt := h.partial_one d (by rw [win]; exact h.pos)
  have cp := d.restoreOne h.actual h.basic rfl rfl
  have back := d.back
  rw [show a+2-1 = a+1 by omega] at cp back
  have len := h.labelSize mid
  have : e (a+1+1) = e (a+2) := rfl
  have equal := (h.whole (a+1) a mid (by omega)).unique cp.swapEnds
  have := d.pay.inside
  omega
lemma noLater (d : F3Trace.Window w A e n l p s f B q 1) (big : 2 ≤ q)
    (mid : spanLabel e (n-q+1) = Q H) : False := by
  have win := h.winner mid
  have gt := h.partial_many d big (by rw [win]; exact h.pos)
  have cp := d.restoreP h.actual h.basic rfl big
  have := d.fits
  rw [show n+2-3*q = n+1-3*q+1 by omega] at cp
  have eq := (h.whole _ _ mid (by omega : H < counts w C e (n+1-3*q))).unique cp.swapEnds
  have len := h.labelSize mid
  have := d.pay.fork.before
  have := d.next
  have : e (n-q+1+1) = e (n-q+2) := rfl
  omega
lemma nextW (v : Routine w A e price y B (t+2))
    (prev : y t ≠ Q H) (mid : y (t+1) = Q H) : y (t+2) = Q H := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,d⟩ := h.endWinner v ne
  rcases d.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact prev ((d.copies h.literal (k := t) (by omega) (by omega)).trans mid)
  have win := d.win
  have eq := (d.agree (t+1) (by omega)).trans mid
  rw [← Nat.add_assoc] at win eq
  exact h.noTiny win eq
lemma noMax (d : F3Trace.Window w A e n l p s f B q 1)
    (mid : spanLabel e (n-q) = Q (cap w C S)) : False := by
  have eq := h.top_count mid
  have := h.partial_target d (by rw [eq]; exact h.pos.trans h.high)
  have := h.count_bound n
  omega
lemma nextMax (v : Routine w A e price y B (t+2))
    (prev : y t ≠ Q (cap w C S)) (mid : y (t+1) = Q (cap w C S)) :
    y (t+2) = Q H := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,d⟩ := h.endWinner v ne
  rcases d.win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact prev ((d.copies h.literal (k := t) (by omega) (by omega)).trans mid)
  apply h.noMax d.win
  rw [show a+(t+2)-1 = a+(t+1) by omega,d.agree _ (by omega),mid]
lemma nextJ (v : Often (spanLabel e) y (t+4)) (gt : H < k) (le : k ≤ cap w C S)
    (hot : y t = Q k) (one : y (t+1) = Q H) (two : y (t+2) = Q H) : y (t+3) = J := by
  obtain ⟨a,_,g⟩ := v 0
  have first := h.identifies (h.pos.trans gt) le ((g t (by omega)).trans hot)
  have u := (g (t+1) (by omega)).trans one
  have z := (g (t+2) (by omega)).trans two
  have last := g (t+3) (by omega)
  rw [← Nat.add_assoc] at u z last
  have := h.winner u
  have high := h.afterDouble (i := a+t) (by omega) (u.trans z.symm)
  refine last.symm.trans (h.sole _ ?_)
  by_contra! bad
  have := h.lowTour (i := a+t+3) (by omega)
  omega
end Crown
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a n t i X H J q r δ : ℕ}
namespace Crown
variable (h : Crown w A C R S B M L e price Q H J)
include h
lemma noHigh (d : F3Trace.Window w A e n l p s f B q 1) (big : 2 ≤ q)
    (mid : spanLabel e (n-q+1) = Q H ∨ spanLabel e (n-q+1) = Q (cap w C S)) :
    False := by
  rcases mid with win|top
  · exact h.noLater d big win
  have eq := h.top_count top
  have := h.partial_many d big (by rw [eq]; exact h.pos.trans h.high)
  have := h.count_bound (n+1-3*q)
  omega
end Crown
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L d f s : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j u v H J : ℕ}
lemma Stream.restShort (h : Stream w A C R S B M L e)
    (lt : counts w C e i < counts w C e j)
    (cp : Tail w w (e (i+1)) (e (j+1)) d) : d < e (j+1)-e j := by
  obtain ⟨c,tour⟩ := h.positive (i := j) (by omega)
  have := h.shortToTour (h.step i) tour (h.late i) (h.late (j+1)) (h.longer lt) cp
  have := (tour.len h.best.toEndPair).1
  omega
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma restLong (pos : 0 < counts w C e i) (lt : counts w C e i < counts w C e j)
    (cp : Restored w (e (i+1)) (e (j+1)) d) : e (i+1)-e i ≤ d := by
  apply cp.swapEnds.le (h.higherTail lt).flip
  rw [show e (i+1)-(e (i+1)-e i) = e i by omega]
  exact h.lowTour pos
end Book

lemma Crown.positiveChoice (h : Crown w A C R S B M L e price Q H J)
    (gt : 0 < counts w C e j) (pos : 0 < s)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) :
    0 < counts w C e i := by
  by_contra! bad
  have hi := h.highJ _ (h.sole i (by omega))
  have lo := h.lowTour gt
  have same := fo.common 0 le_rfl pos
  rw [add_zero,add_zero,lo,hi] at same
  omega
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z r l s k : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j H : ℕ}
lemma cancelRestored (u : Restored w x y k) (eq : x-a = y-b)
    (pos : 0 ≤ x-a) (large : x-a < k) : Restored w a b (k-(x-a)) := by
  have cp := u.copy.back pos
  rw [show x-(x-a) = a by omega,show y-(x-a) = b by omega] at cp
  refine ⟨by omega,cp,?_,?_⟩
  · rw [show b-(k-(x-a)) = y-k by omega]
    exact u.low
  intro t hi sub low
  apply u.maximal (x-a+t) (by omega) (putTail u.copy sub eq large.le)
  rwa [show y-(x-a+t) = b-t by omega]
lemma Both.changeEntry (h : Both w A C R S B M L)
    (u : Direct w A C a b) (v : Direct w A C x y) (p : Slice w C A c d z)
    (cp : Restored w b d k) : Restored w y d k := by
  have same := h.best.toBestPair.chain u.span v.span (u.unique h.best.toBestPair v).le
  have bound := (sharpSelf p u (flipStrong h.best) h.actual h.ac h.left cp.copy.flip).2
  refine cp.replaceLeft same bound.le ?_
  intro j _ f _
  exact (sharpSelf p v (flipStrong h.best) h.actual h.ac h.left f.flip).2.le.trans
    (by have := u.unique h.best.toBestPair v; omega)
lemma Book.cancelTour (h : Book w A C R S B M L e price Q H)
    (p : Tour w A C (e i) (e (i+1)) c)
    (piece : LiveSpan w C A d (e (j+1)))
    (eq : counts w C e i = depth w C d (e (j+1)))
    (lt : counts w C e i < counts w C e j)
    (cp : Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-s)) :
    Restored w c d (d-e j-s) := by
  have pos := tour_pos p
  have size := (depth_eq h.best.toBestPair p.back piece).mp ((tour_tally p).symm.trans eq)
  have := h.restLong pos lt cp
  have := p.out.later
  have := p.back.1.later
  rw [show d-e j-s = e (j+1)-e j-s-(e (i+1)-c) by omega]
  exact cancelRestored cp size (by omega) (by omega)
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords

private structure Beyond (w : Line) (e : ℕ → ℤ) (i : ℕ) (d : ℤ) (u : ℕ) : Prop where
  copy : Block w w (e i) (e u) (d+1-e i)
  fit : e u+(d+1-e i) < e (u+1)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d s : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i u v H : ℕ}
lemma beyondFork (fo : ForkAt w A (e u) (e (u+1)) (e i) (e (i+1)) s)
    (late : d < e i+s) : Beyond w e i d u :=
  ⟨fo.common.flip.sub (by omega),by have := fo.bound; omega⟩
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma sharedLow (p : Tour w A C (e i) (e (i+1)) c) (low : w c = 2)
    (cd : c < d) (a : Beyond w e i d u)
    (q : Tour w A C (e u) (e (u+1)) b) : w b = 2 := by
  have eq := p.out.unique h.best.toBestPair q.out
  have := p.out.later
  have cp := a.copy (c-e i) (by omega) (by omega)
  rw [show e i+(c-e i) = c by omega,show e u+(c-e i) = b by omega,low] at cp
  exact cp.symm
lemma skipOne (p : Tour w A C (e i) (e (i+1)) c) (low : w c = 2)
    (r : Slice w C A c d (e (i+1))) (a : Beyond w e i d u) (b : Beyond w e i d v)
    (pos : 0 < counts w C e v) (diff : counts w C e u = counts w C e v + 1) :
    False := by
  obtain ⟨x,q⟩ := h.positive (i := u) (by omega)
  obtain ⟨y,z⟩ := h.positive pos
  have size := (tour_tally q).symm.trans diff
  obtain ⟨t,sl⟩ := split_depth h.best.toLivePair q.back (by omega)
  have eq := p.out.unique h.best.toBestPair q.out
  have := p.out.later
  have := r.next.later
  have := (r.room h.best.toEndPair.flip).1
  have hit := moveEnd a.copy r.next.hit (by omega) (by omega)
  have := sl.next.first _ (by omega) hit
  have copy : Block w w (e u) (e v) (d+1-e i) :=
    fun j lo hi => (a.copy j lo hi).symm.trans (b.copy j lo hi)
  have same := first_overlap h.best.toBestPair q z sl diff copy b.fit (by omega)
  have tail := (sl.suffix (flipStrong h.best) h.actual h.ac h.left q.out).2.2
  have := h.actual.bp
  have := h.base
  have := h.late u
  have := q.out.later
  exact forbid_step h.actual (by omega) sl.next.later (h.sharedLow p low r.next.later a q)
    (tail.flip.sub (le_max_left _ _)) same
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L c d t x y k b l s : ℤ} {e : ℕ → ℤ} {price Q : Seq}
  {i j u r n H : ℕ}
namespace Book
variable (h : Book w A C R S B M L e price Q H)
include h
lemma appendSteps (p : Tour w A C (e i) (e (i+1)) c)
    (q : Tour w A C (e j) (e (j+1)) x)
    (r : Slice w C A t y (e (i+1))) (dep : depth w C y (e (i+1)) = counts w C e j)
    (cp : Restored w c y k) :
    e (j+1)-e j = e (i+1)-e i-(y-c) ∧
    Restored w (e (j+1)) (e (i+1)) (e (i+1)-y+k) := by
  have first := p.out.unique h.best.toBestPair q.out
  have equal := (depth_eq h.best.toBestPair q.back r.piece).mp
    ((tour_tally q).symm.trans dep.symm)
  have old := h.changeEntry p.out q.out r cp
  have tail := h.best.toBestPair.flip.chain q.back r.piece equal.le
  have := q.back.1.later
  have := h.best.right.pos
  refine ⟨by omega,?_⟩
  rw [← equal]
  exact old.extendRight (tail.sub (by omega)) equal (by omega)
end Book
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a b i k n H J : ℕ}
private def Below (Q : Seq) (H J X : ℕ) : Prop :=
  X = J ∨ ∃ r, 0 < r ∧ r ≤ H ∧ X = Q r
lemma Interior.wordValley (h : Interior w A C R S B M L e price Q H J)
    (live : Often (spanLabel e) y n) (gap : a+2 ≤ b) (fit : b < n)
    (top : y a = Q (cap w C S)) (next : y (a+1) = Q H)
    (small : ∀ i, a < i → i < b → Below Q H J (y i))
    (high : H < k) (le : k ≤ cap w C S) (last : y b = Q k) :
    k = cap w C S := by
  apply h.valley_end high (d := b-a) (by omega)
  intro N
  obtain ⟨u,late,eq⟩ := live N
  refine ⟨u+a,by omega,h.top_count ((eq a (by omega)).trans top),?_,?_,?_⟩
  · rw [Nat.add_assoc,h.winner ((eq (a+1) (by omega)).trans next)]
    exact h.pos
  · rw [Nat.add_assoc,Nat.add_sub_of_le (by omega : a ≤ b)]
    exact h.identifies (h.pos.trans high) le ((eq b fit).trans last)
  intro j pos lim
  rw [Nat.add_assoc]
  have hit := eq (a+j) (by omega)
  rcases small (a+j) (by omega) (by omega) with self|⟨r,p,l,hl⟩
  · rw [h.isSelf h.peak (hit.trans self)]
    exact Nat.zero_le _
  rw [h.identifies p (l.trans h.valid) (hit.trans hl)]
  exact l
lemma Interior.shorterJ (h : Interior w A C R S B M L e price Q H J)
    (pos : 0 < i) (le : i ≤ cap w C S) : J < Q i := by
  obtain ⟨a,_,x⟩ := h.peak.live 0
  obtain ⟨j,_,u⟩ := h.realize pos le 0
  have lt := h.self_short (h.isSelf h.peak x) (j := j) (by omega)
  rwa [x,h.atCount u pos] at lt
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
private def RangeAt (w : Line) (C : Marker) (S : Row) (e : ℕ → ℤ) (H Y : ℕ) : Prop :=
  ∀ i, spanLabel e i = Y → counts w C e i ≤ H ∨ counts w C e i = cap w C S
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

private structure Plain (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β : ℤ) : Prop
    extends Crown w A C R S B M L e price Q 2 J where
  low : LowCase w A C R S B M L e price Q J α β

private structure ExtendedLow (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β δ : ℤ) : Prop
    extends Interior w A C R S B M L e price Q 2 J where
  low : LowCase w A C R S B M L e price Q J α β
  lateSplit : (Q 2 : ℤ) < δ+A.len
  inside : δ < (Q 2 : ℤ)
  extra : ∀ i j, spanLabel e i = Q 2 → 2 < counts w C e j →
    Restored w (e (i+1)) (e (j+1)) (2*(Q 2 : ℤ)-δ)
  choice : FirstAt w A e price (Q 2) (Q (cap w C S)) δ
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}

theorem Interior.divide (h : Interior w A C R S B M L e price Q 2 J)
    (u : LowCase w A C R S B M L e price Q J α β) :
    Plain w A C R S B M L e price Q J α β ∨
      ∃ d, ExtendedLow w A C R S B M L e price Q J α β d := by
  obtain ⟨x,v,eq,least⟩ := (often_pair h.follows_top).extend h.finite price
  have start : x 0 = Q (cap w C S) := eq 0 (by omega)
  have mid : x 1 = Q 2 := eq 1 (by omega)
  by_cases rep : x 2 = Q 2
  · left
    obtain ⟨i,_,g⟩ := v 0
    have hot := h.top_count (i := i) ((g 0 (by omega)).trans start)
    exact ⟨h.crown_of_double (a := i) (by rw [hot]; exact h.high)
      ((g 1 (by omega)).trans mid) ((g 2 (by omega)).trans rep),u⟩
  obtain ⟨last,a,l,p,d,f,top,win,_,z⟩ := h.top_choice v least start mid rep
  have cp := z.restoreOne h.actual h.basic rfl rfl
  have back := z.back
  have end_ := z.next
  rw [show a+2-1 = a+1 by omega] at cp back end_
  have len := h.labelSize win
  have : e (a+1+1) = e (a+2) := rfl
  have same : p = (Q 2 : ℤ) := by omega
  rw [same] at cp
  have extra : ∀ i j, spanLabel e i = Q 2 → 2 < counts w C e j →
      Restored w (e (i+1)) (e (j+1)) (2*(Q 2 : ℤ)-d) := by
    intro i j hit gt
    have := h.winner win
    have := h.top_count top
    have := h.high
    exact h.switchK (i := a+1) (j := a) cp.swapEnds (by omega)
      (win.trans hit.symm) (by omega)
  have cut := (z.clip.resolve_left (by omega)).2
  refine Or.inr ⟨d,h,u,by omega,by have := z.pay.inside; omega,extra,?_⟩
  rw [← last]
  have routine : Routine w A e price x B 2 := by
    refine ⟨v,least,?_⟩
    intro _ _ _ _ _ _ _ _ b
    have := b.width
    have := b.tag
    have := b.positive
    omega
  have diff : x 0 ≠ Q 2 := by rw [start]; exact (h.order h.pos h.high le_rfl).ne'
  refine h.firstAt v least rep (fun {_ _ _ _ _ _ _ _} b =>
    h.singleLag (t := 0) routine mid diff ?_ b)
  intro i hit small
  exact (extra (i+1) i small (by rw [h.top_count (hit.trans start)]; exact h.high)).swapEnds
lemma Plain.noDW (h : Plain w A C R S B M L e price Q J α β) :
    ¬ Pair (spanLabel e) (Q 1) (Q 2) := by
  intro pair
  obtain ⟨_,_,more⟩ := h.low.viaD pair
  obtain ⟨i,_,d,zero⟩ := more 0
  have := h.winner d.two
  have := h.positiveChoice (i := i+3) (j := i+2) (by omega) h.low.alpha d.fork
  omega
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
lemma ExtendedLow.duet (h : ExtendedLow w A C R S B M L e price Q J α β δ) :
    Duet w A C R S B M L e price Q 2 δ :=
  ⟨h.toBook,h.high,h.inside,h.extra,h.choice⟩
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
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {c d x y' z : ℤ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma nw (top : spanLabel e i = Q (cap w C S)) (win : spanLabel e j = Q 2) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) δ := by
  obtain ⟨_,_,a,b,f⟩ := h.choice.rises
  exact h.relocate f (a.trans top.symm) (b.trans win.symm)
lemma afterSecond (win : spanLabel e i = Q 2)
    (p : Slice w C A c d (e (i+1))) : d < e i+δ := by
  have := h.lateSplit
  have := h.labelSize win
  have := p.piece.1.room h.best.toEndPair.flip
  omega
lemma room : 4 ≤ cap w C S := by
  obtain ⟨a,v,_⟩ := h.low.sample
  obtain ⟨b,t,y,u⟩ := h.twin h.peak v
  obtain ⟨r,_,n⟩ := h.counted (h.pos.trans h.high) le_rfl 0
  have nx := h.top_count n
  have win := h.winner v.two
  have fo := h.nw n v.two
  have far := h.afterSecond v.two u.self
  have low := h.lowFirst v.two u.long
  have := h.high
  by_contra! bad
  refine h.skipOne (u := r) (v := a+2) u.long low u.self (beyondFork fo far) ?_
    (by omega) (by omega)
  have := fo.before
  exact ⟨fun _ _ _ => rfl,by omega⟩
lemma second (win : spanLabel e i = Q 2) (top : spanLabel e j = Q (cap w C S))
    (p : Tour w A C (e i) (e (i+1)) c) (r : Slice w C A c d (e (i+1)))
    (u : Tour w A C (e j) (e (j+1)) x) :
    ∃ t, Slice w C A x t (e (j+1)) ∧ t-e j = d-e i ∧ Tail w w d t (d-e i) := by
  have f := h.nw top win
  have far := h.afterSecond win r
  have := p.out.later
  have := r.next.later
  have := (p.len h.best.toEndPair).1
  have := u.out.unique h.best.toBestPair p.out
  have pick := moveEnd f.common.flip r.next.hit (by omega) far.le
  have nx := (tour_tally u).symm.trans (h.top_count top)
  have := h.high
  obtain ⟨t,s⟩ := split_depth h.best.toLivePair u.back (by omega)
  have short := s.next.first _ (by omega) pick
  have := s.next.later
  have := (u.len h.best.toEndPair).1
  have second := moveEnd f.common s.next.hit (by omega) (by omega)
  have := r.next.first _ (by omega) second
  have eq : t-e j = d-e i := by omega
  have cp := (f.common.flip.sub (show d-e i ≤ δ by omega)).tail
  rw [show e i+(d-e i) = d by omega,show e j+(d-e i) = t by omega] at cp
  exact ⟨t,s,eq,cp⟩
end ExtendedLow
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {c d x z : ℤ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma entryK (win : spanLabel e i = Q 2)
    (p : Tour w A C (e i) (e (i+1)) c) (r : Slice w C A c d (e (i+1))) :
    Restored w c d (d-e i-α) := by
  obtain ⟨a,_,one⟩ := h.realize (n := 1) (by omega) (by have := h.high; omega) 0
  obtain ⟨y,q⟩ := h.positive (i := a) (by omega)
  have dep := (tour_tally p).symm.trans (h.winner win)
  have := depth_step r
  have eq : counts w C e a = depth w C d (e (i+1)) := by omega
  have := h.winner win
  have cp := h.low.kD (h.atCount one (by omega)) (j := i) (by omega)
  rw [← h.labelSize win] at cp
  exact h.changeEntry q.out p.out r (h.cancelTour q r.piece eq (by omega) cp)
lemma secondK (win : spanLabel e i = Q 2) (top : spanLabel e j = Q (cap w C S))
    (p : Tour w A C (e i) (e (i+1)) c) (r : Slice w C A c d (e (i+1)))
    (u : Tour w A C (e j) (e (j+1)) x) :
    ∃ t, Slice w C A x t (e (j+1)) ∧ Restored w x t (t-e j-α) := by
  obtain ⟨t,g,len,cp⟩ := h.second win top p r u
  have old := h.entryK win p r
  have bound := (sharpSelf r p.out (flipStrong h.best) h.actual h.ac h.left old.copy.flip).1
  have := (p.len h.best.toEndPair).1
  have := p.out.unique h.best.toBestPair u.out
  have next := old.swapEnds.replaceLeft cp (by omega) (by
    intro k _ eq _
    have := (sharpSelf g p.out (flipStrong h.best) h.actual h.ac h.left eq).1
    omega)
  refine ⟨t,g,?_⟩
  rw [len]
  exact h.changeEntry p.out u.out g next.swapEnds
lemma penultimateK (src : spanLabel e i = Q (cap w C S - 1))
    (top : spanLabel e j = Q (cap w C S)) :
    Restored w (e (i+1)) (e (j+1)) (e (j+1)-e j-α) := by
  have := h.room
  have size := h.identifies (n := cap w C S - 1) (by omega) (by omega) src
  have high := h.top_count top
  obtain ⟨a,_,win⟩ := h.head 0
  have count := h.winner win
  obtain ⟨c,p⟩ := h.positive (i := a) (by omega)
  obtain ⟨x,u⟩ := h.positive (i := j) (by omega)
  obtain ⟨y,q⟩ := h.positive (i := i) (by omega)
  have := (tour_tally p).symm.trans count
  obtain ⟨d,r⟩ := split_depth h.best.toLivePair p.back (by omega)
  obtain ⟨t,g,cp⟩ := h.secondK win top p r u
  have := (tour_tally u).symm.trans high
  have := depth_step g
  have dep : depth w C t (e (j+1)) = counts w C e i := by omega
  have paid := (h.appendSteps u q g dep cp).2
  rwa [show e (j+1)-t+(t-e j-α) = e (j+1)-e j-α by omega] at paid
end ExtendedLow
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma early : β < δ := by
  have := h.lateSplit
  have := h.low.early
  omega
lemma atFirst (top : spanLabel e j = Q (cap w C S))
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) α) :
    counts w C e i = 0 := by
  obtain ⟨a,_,win⟩ := h.head 0
  have pair := forkChain fo (h.nw top win)
  rw [min_eq_left (h.low.beta.trans h.early).le] at pair
  exact h.low.selfAt win pair
lemma changeKey (k : FirstAt w A e price (Q (cap w C S)) X α) :
    FirstAt w A e price (Q 2) X α := by
  obtain ⟨i,j,hi,nx,fo⟩ := k.rises
  obtain ⟨a,_,win⟩ := h.head 0
  have early := h.low.beta.trans h.early
  constructor
  · have pay := forkChain fo (h.nw nx win)
    rw [min_eq_left early.le] at pay
    exact ⟨i,a,hi,win,pay⟩
  rintro Z ⟨u,v,x,y,f⟩
  have trail := h.nw nx y
  have := trail.bound
  have := f.before
  refine k.least Z ⟨u,j,x,nx,f.left,trail.left,f.nn,f.bound,by omega,?_,f.high,?_⟩
  · exact f.common.trans (trail.common.flip.sub early.le)
  exact (trail.common _ f.nn early).trans f.low
lemma twoLag (start : y 0 = Q (cap w C S-1)) (four : y 4 = Q (cap w C S))
    (b : Bid w A e (spanLabel e) y a 6 i l p s f B 2 0) :
    s = α ∧ counts w C e (a+6) = 0 := by
  have src : spanLabel e a = Q (cap w C S-1) := (b.agree 0 (by omega)).trans start
  have top := (b.agree 4 (by omega)).trans four
  have cp := b.sourceC h.actual h.basic rfl (by omega)
  have fo := b.win.fork
  rw [show a+6-2 = a+4 by omega] at cp fo
  have := (h.penultimateK src top).unique cp
  have : s = α := by omega
  subst s
  exact ⟨rfl,h.atFirst top fo⟩
lemma firstR :
    ∃ X, CurlingWords.Triple (spanLabel e) (Q (cap w C S)) (Q 2) X ∧
      FirstAt w A e price (Q 2) X α ∧ ∀ j, spanLabel e j = X → counts w C e j = 0 := by
  have := h.room
  obtain ⟨z,a,i,l,p,s,f,live,cheap,start,one,two,three,four,five,b⟩ :=
    h.duet.payTwo (k := cap w C S-1) (by omega) (by omega)
  have zero := (h.twoLag start four b).2
  have self (j : ℕ) (x : spanLabel e j = z 6) : counts w C e j = 0 :=
    (h.count_unique (x.trans (b.agree _ le_rfl).symm)).trans zero
  refine ⟨z 6,?_,h.changeKey ?_,self⟩
  · intro N
    obtain ⟨u,le,g⟩ := live N
    exact ⟨u+4,by omega,(g 4 (by omega)).trans four,(g 5 (by omega)).trans five,g 6 (by omega)⟩
  have ne : z 6 ≠ Q 2 := by
    intro eq
    have := h.winner ((b.agree 6 le_rfl).trans eq)
    omega
  refine h.firstAt live cheap ne ?_
  intro u j m p' v g q r d
  have := d.positive
  by_cases small : q = 1
  · subst q
    have tag := h.singleTag (t := 4) d (by rw [four,five]; exact (h.order h.pos h.high le_rfl).ne')
    subst r
    have win : counts w C e (u+6-1) = 2 := by
      rw [show u+6-1 = u+5 by omega]
      exact h.winner ((d.agree 5 (by omega)).trans five)
    have := h.partial_target d.win (by omega)
    have := self _ (d.agree 6 le_rfl)
    omega
  have pre : ∀ k, 0 < k → k < 6 → z k = if k%2 = 0 then Q (cap w C S) else Q 2 := by
    intro k lo hi
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact one
    · exact two
    · exact three
    · exact four
    exact five
  obtain ⟨_,rfl,rfl⟩ := h.duet.test (by omega) (by omega) le_rfl start pre d (by omega)
  exact ⟨by rw [show u+6-2 = u+4 by omega,d.agree _ (by omega),four],(h.twoLag start four d).1⟩
end ExtendedLow
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma takeR (v : Routine w A e price y B (t+3)) (key : FirstAt w A e price (Q 2) X α)
    (low : y t = Q 1) (one : y (t+1) = Q 2) (two : y (t+2) = Q 2) :
    y (t+3) = X := by
  have ne : y (t+3) ≠ Q 2 := by
    intro eq
    obtain ⟨a,_,g⟩ := v.live 0
    apply h.literal.noCube h.actual h.basic (a+(t+1)) 1 (by omega)
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact ((g (t+1) (by omega)).trans one).trans ((g (t+2) (by omega)).trans two).symm
    exact ((g (t+2) (by omega)).trans two).trans ((g (t+3) (by omega)).trans eq).symm
  refine h.sameChoice (h.firstAt v.live v.least ne ?_) key
  intro a i l p s f q r d
  have := v.localize d
  subst q
  have ex := h.localExit d low one two
  exact ⟨by rw [show a+(t+3)-1 = a+(t+2) by omega,d.agree _ (by omega),two],
    (h.low.exitD ex).1⟩
lemma noPartialD (v : F3Trace.Window w A e t l p s f B q 1)
    (d : spanLabel e (t-q) = Q 1)
    (scope : counts w C e t ≤ 2 ∨ counts w C e t = cap w C S) : False := by
  have := h.low.smallCount d
  have rise := h.partial_target v (by omega)
  have hit := (h.rank.lower _ _).mpr ⟨s,v.fork⟩
  rcases scope with small|top
  · rw [h.atCount (i := t) (n := 2) (by omega) (by omega)] at hit
    exact hit.not_ge (h.minimum _)
  obtain ⟨j,_,win⟩ := h.head 0
  have max_ := h.atCount top (h.pos.trans h.high)
  have := forkUnique (h.nw max_ win) (forkChain v.fork (h.low.dw d win))
  have := h.early
  omega
lemma afterWD (v : Routine w A e price y B (t+2)) (scope : RangeAt w C S e 2 (y (t+2)))
    (win : y t = Q 2) (d : y (t+1) = Q 1) : y (t+2) = Q 2 := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,u⟩ := h.endWinner v ne
  have := h.singleTag u (by rw [d,win]; exact h.low.shortGap.ne')
  subst r
  exact h.noPartialD u.win (by rw [show a+(t+2)-1 = a+(t+1) by omega,u.agree _ (by omega),d])
    (scope _ (u.agree _ le_rfl))
end ExtendedLow
end Alternating

namespace CurlingWheel
open CurlingWords CurlingCycle
private def track (b : Seq) (n N W D : ℕ) : Seq := fun i =>
  if i = 0 then N else if i = 1 then W else face b n W D (phase n 2 i)

private structure Track (b : Seq) (n N W D : ℕ) : Prop where
  plan : Plan b n (if n = 0 then 1 else 0) D W D
  high : W < N
  first : D < N
  away : ∀ i, i ≤ n → b i ≠ N
variable {b y : Seq} {n N W D i j t q r : ℕ}
namespace Track
variable (h : Track b n N W D)
include h
lemma unique (pos : 0 < i) : track b n N W D i ≠ N := by
  rw [track,if_neg pos.ne']
  split
  · exact h.high.ne
  unfold face
  split_ifs with lo
  · exact h.away _ lo
  · exact h.first.ne
  exact h.high.ne
lemma notRun (pos : 0 < i) (hi : i+2 < 3*(n+6)) (x : track b n N W D i = W)
    (u : track b n N W D (i+1) = W) (z : track b n N W D (i+2) = W) : False := by
  by_cases one : i = 1
  · subst i
    have start : track b n N W D 2 = b 0 := by
      rw [track,if_neg (by omega),if_neg (by omega),face,
        show phase n 2 2 = 0 by unfold phase; split_ifs <;> omega,if_pos (by omega)]
    exact (h.plan.away 0 (by omega)).1 (start.symm.trans u)
  have f (k : ℕ) (lo : i ≤ k) (le : k ≤ i+2) (eq : track b n N W D k = W) :
      phase n 2 k = n+1 ∨ phase n 2 k = n+2 ∨
      phase n 2 k = n+4 ∨ phase n 2 k = n+5 := by
    rw [track,if_neg (by omega),if_neg (by omega)] at eq
    have lim : phase n 2 k < n+6 := phase_size (by omega)
    exact h.plan.atW (by omega) eq
  have := f i le_rfl (by omega) x
  have := f (i+1) (by omega) (by omega) u
  have := f (i+2) (by omega) le_rfl z
  have := phase_next (n := n) (show 2 ≤ i by omega) (by omega)
  have := phase_next (n := n) (show 2 ≤ i+1 by omega) (by omega)
  have : phase n 2 (i+1+1) = phase n 2 (i+2) := rfl
  omega
lemma same (pos : 0 < i) (hi : i+q < 3*(n+6)) (ne : track b n N W D i ≠ W)
    (eq : track b n N W D i = track b n N W D (i+q)) (big : 2 ≤ q)
    (fit : 3*q ≤ 3*(n+6)) : q = n+6 := by
  have : i ≠ 1 := by intro hit; subst i; exact ne rfl
  rw [track,if_neg (by omega),if_neg (by omega)] at ne eq
  rw [track,if_neg (by omega),if_neg (by omega)] at eq
  have f : phase n 2 i < n+6 := phase_size (by omega)
  have g : phase n 2 (i+q) < n+6 := phase_size (by omega)
  have := h.plan.same_face (by omega) (by omega) ne eq
  have := phase_at (n := n) (show 2 ≤ i by omega)
  have := phase_at (n := n) (show 2 ≤ i+q by omega)
  omega
end Track
end CurlingWheel

namespace CurlingWheel
open CurlingWords CurlingCycle
variable {b y : Seq} {n N W D i j t q r : ℕ}
namespace Track
variable (h : Track b n N W D)
include h
lemma window (stop : t < 3*(n+6)) (test : Test (track b n N W D) t q r) :
    q = n+6 ∧ t+1 = 3*(n+6) ∧ r = 1 ∧ track b n N W D (t-q) = D := by
  have := test.long
  have := test.tag
  have := test.fits
  have size : 3*q ≤ t+r := by
    by_contra! bad
    have eq : N = track b n N W D (0+q) := test.copies 0 (by omega) (by omega)
    exact h.unique (by omega : 0 < 0+q) eq.symm
  let a := t+1+r-3*q
  have sa : 0 < a := by omega
  have first := test.copies a (by omega) (by omega)
  have second := test.copies (a+1) (by omega) (by omega)
  have step : q = n+6 := by
    by_cases one : track b n N W D a = W
    · by_cases two : track b n N W D (a+1) = W
      · have third := h.notRun sa (by omega) one two
        by_cases eq : q = 2
        · subst q
          exact (third (first.symm.trans one)).elim
        exact h.same (i := a+2) (by omega) (by omega) third
          (test.copies _ (by omega) (by omega)) test.long (by omega)
      exact h.same (by omega) (by omega) two second test.long (by omega)
    exact h.same sa (by omega) one first test.long (by omega)
  refine ⟨step,by omega,by omega,?_⟩
  rw [track,if_neg (by omega),if_neg (by omega),face,
    show phase n 2 (t-q) = n+3 by unfold phase; split_ifs <;> omega,
    if_neg (by omega),if_pos rfl]
omit h in
lemma repeats (pos : 0 < i) (hi : i < 2*(n+6)) :
    track b n N W D i = track b n N W D (i+(n+6)) := by
  by_cases one : i = 1
  · subst i
    change W = track b n N W D (1+(n+6))
    rw [track,if_neg (by omega),if_neg (by omega),face,
      show phase n 2 (1+(n+6)) = n+5 by unfold phase; split_ifs <;> omega,
      if_neg (by omega),if_neg (by omega)]
  unfold track
  rw [if_neg pos.ne',if_neg one,if_neg (by omega),if_neg (by omega),
    phase_step (by omega) (by omega)]
omit h in
lemma middle : track b n N W D (n+6) = W := by
  rw [track,if_neg (by omega),if_neg (by omega),face,
    show phase n 2 (n+6) = n+4 by unfold phase; split_ifs <;> omega,
    if_neg (by omega),if_neg (by omega)]
end Track
end CurlingWheel

namespace CurlingWheel.Track
open CurlingWords
variable {b y : Seq} {n N W D t : ℕ}
lemma look (lo : 2+n+1 ≤ t) (stop : t < 3*(n+6))
    (prefix_ : ∀ i, i < t → y i = track b n N W D i)
    (k j : ℕ) (pos : 0 < k) (past : k < t) (fit : j < n+6)
    (step : j+k = phase n 2 t ∨ j+k = n+6+phase n 2 t) :
    y (t-k) = face b n W D j := by
  have u := phase_at (n := n) (show 2 ≤ t by omega)
  by_cases one : t-k = 1
  · have jlast : j = n+5 := by omega
    rw [one,prefix_ _ (by omega)]
    change W = face b n W D j
    rw [jlast,face,if_neg (by omega),if_neg (by omega)]
  have early : 2 ≤ t-k := by omega
  have a := phase_at (n := n) early
  have s : phase n 2 (t-k) < n+6 := phase_size (by omega)
  rw [prefix_ _ (by omega),track,if_neg (by omega),if_neg (by omega),
    show phase n 2 (t-k) = j by omega]
lemma read (lo : 2+n+1 ≤ t) (stop : t < 3*(n+6))
    (prefix_ : ∀ i, i < t → y i = track b n N W D i)
    (rule : Moves b y n W D t) : y t = track b n N W D t := by
  have large := phase_at (n := n) (show 2 ≤ t by omega)
  have size := phase_size (n := n) (δ := 2) (i := t) (by omega)
  have seen := look lo stop prefix_
  have letter (k j : ℕ) (pos : 0 < k) (past : k < t) (small : j ≤ n)
      (hit : j+k = phase n 2 t ∨ j+k = n+6+phase n 2 t) :
      y (t-k) = b j := by rw [seen k j pos past (by omega) hit,face,if_pos small]
  have low (k j : ℕ) (pos : 0 < k) (past : k < t)
      (fit : n < j ∧ j < n+6 ∧ j ≠ n+3)
      (hit : j+k = phase n 2 t ∨ j+k = n+6+phase n 2 t) :
      y (t-k) = W := by
    rw [seen k j pos past (by omega) hit,face,if_neg (by omega),if_neg fit.2.2]
  have middle (k : ℕ) (pos : 0 < k) (past : k < t)
      (hit : n+3+k = phase n 2 t ∨ n+3+k = n+6+phase n 2 t) :
      y (t-k) = D := by
    rw [seen k (n+3) pos past (by omega) hit,face,if_neg (by omega),if_pos rfl]
  rw [track,if_neg (by omega),if_neg (by omega),face]
  rcases Nat.eq_zero_or_pos (phase n 2 t) with z|p
  · rw [if_pos (by omega),z]
    exact rule.dww (by omega) (middle 3 (by omega) (by omega) (by omega))
      (low 2 (n+4) (by omega) (by omega) (by omega) (by omega))
      (low 1 (n+5) (by omega) (by omega) (by omega) (by omega))
  by_cases le : phase n 2 t ≤ n
  · rw [if_pos le]
    have step := rule.self (phase n 2 t-1) (by omega) (by omega)
      (letter 1 _ (by omega) (by omega) (by omega) (by omega))
    rwa [Nat.sub_add_cancel p] at step
  rw [if_neg le]
  by_cases hit : phase n 2 t = n+3
  · rw [if_pos hit]
    exact rule.jww (by omega) (letter 3 n (by omega) (by omega) le_rfl (by omega))
      (low 2 (n+1) (by omega) (by omega) (by omega) (by omega))
      (low 1 (n+2) (by omega) (by omega) (by omega) (by omega))
  rw [if_neg hit]
  rcases (show phase n 2 t = n+1 ∨ phase n 2 t = n+2 ∨
      phase n 2 t = n+4 ∨ phase n 2 t = n+5 by omega) with a|a|a|a
  · exact rule.last (by omega) (letter 1 n (by omega) (by omega) le_rfl (by omega))
  · exact rule.jw (by omega) (letter 2 n (by omega) (by omega) le_rfl (by omega))
      (low 1 (n+1) (by omega) (by omega) (by omega) (by omega))
  · exact rule.wd (by omega) (low 2 (n+2) (by omega) (by omega) (by omega) (by omega))
      (middle 1 (by omega) (by omega) (by omega))
  exact rule.dw (by omega) (middle 2 (by omega) (by omega) (by omega))
    (low 1 (n+4) (by omega) (by omega) (by omega) (by omega))
end CurlingWheel.Track

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingWheel

private structure Passage (w : Line) (A C : Marker) (e : ℕ → ℤ) (price Q b : Seq)
    (J n N : ℕ) (α : ℤ) : Prop extends Track b n N (Q 2) (Q 1) where
  finish : b n = J
  key : FirstAt w A e price (Q 2) (b 0) α
  path : ∀ k, k < n → ∀ i, spanLabel e i = b k → spanLabel e (i+1) = b (k+1)
  self : ∀ k, k ≤ n → ∀ i, spanLabel e i = b k → counts w C e i = 0
  start : CurlingWords.Triple (spanLabel e) N (Q 2) (b 0)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {b : Seq} {n : ℕ}
lemma Passage.seed {N : ℕ} (c : Passage w A C e price Q b J n N α) :
    Often (spanLabel e) (track b n N (Q 2) (Q 1)) (2+n+1) := by
  intro m
  obtain ⟨i,le,top,win,start⟩ := c.start m
  have walk (k : ℕ) (hi : k ≤ n) : spanLabel e (i+2+k) = b k := by
    induction k with
    | zero => exact start
    | succ k ih => exact c.path k (by omega) _ (ih (by omega))
  refine ⟨i,le,?_⟩
  intro k hi
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl|rfl|lo
  · exact top
  · exact win
  rw [track,if_neg (by omega),if_neg (by omega),face,
    show phase n 2 k = k-2 by unfold phase; split_ifs <;> omega,if_pos (by omega)]
  have cp := walk (k-2) (by omega)
  rwa [show i+2+(k-2) = i+k by omega] at cp
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma passage : ∃ b n, Passage w A C e price Q b J n (Q (cap w C S)) α := by
  obtain ⟨X,start,key,self⟩ := h.firstR
  obtain ⟨i,_,_,_,hit⟩ := start 0
  obtain ⟨n,x⟩ := h.block h.peak (self _ hit)
  have diff := h.low.shortGap
  have high := h.order h.pos h.high le_rfl
  have plan : Plan (blockWord e (i+2)) n (if n = 0 then 1 else 0) (Q 1) (Q 2) (Q 1) := by
    refine ⟨?_,diff.ne,?_,?_⟩
    · split_ifs
      · exact Or.inl ⟨by omega,rfl,diff.ne⟩
      exact Or.inr ⟨by omega,rfl,rfl⟩
    · intro k le
      have := x.self k le
      change spanLabel e (i+2+k) ≠ Q 2 ∧ spanLabel e (i+2+k) ≠ Q 1
      exact ⟨fun eq => by have := h.winner eq; omega,
        fun eq => by have := h.low.smallCount eq; omega⟩
    intro a b l r same
    change spanLabel e (i+2+a) = spanLabel e (i+2+b) at same
    rcases lt_trichotomy a b with lt|eq|gt
    · exact ((x.before lt r).ne (congrArg price same)).elim
    · exact eq
    exact ((x.before gt l).ne (congrArg price same.symm)).elim
  rw [← hit] at key start
  refine ⟨blockWord e (i+2),n,⟨plan,high,diff.trans high,?_⟩,x.last,key,?_,?_,start⟩
  · intro k le eq
    have := x.self k le
    have := h.top_count (i := i+2+k) eq
    have := h.high
    omega
  · intro k lt j eq
    have ne : spanLabel e (i+2+k) ≠ J :=
      fun bad => (x.before lt le_rfl).ne (congrArg price (bad.trans x.last.symm))
    exact (h.unique_next h.peak (x.self k lt.le) ne eq.symm).symm
  intro k le j eq
  exact (h.count_unique (j := i+2+k) eq).trans (x.self k le)
end ExtendedLow
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {b : Seq} {n : ℕ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma trackSmall (c : Passage w A C e price Q b J n (Q (cap w C S)) α)
    (pos : 0 < k)
    (eq : spanLabel e i = track b n (Q (cap w C S)) (Q 2) (Q 1) k) :
    counts w C e i ≤ 2 := by
  rw [track,if_neg pos.ne'] at eq
  split at eq
  · exact (h.winner eq).le
  unfold face at eq
  split_ifs at eq with lo
  · rw [c.self _ lo i eq]
    omega
  · rw [h.low.smallCount eq]
    omega
  exact (h.winner eq).le
lemma trackScope (c : Passage w A C e price Q b J n (Q (cap w C S)) α)
    (pre : ∀ k, k < t → y k = track b n (Q (cap w C S)) (Q 2) (Q 1) k)
    (lo : 2 ≤ t) (live : Often (spanLabel e) y (t+1)) :
    RangeAt w C S e 2 (y t) := by
  intro i eq
  rcases le_or_gt (counts w C e i) 2 with le|gt
  · exact Or.inl le
  right
  apply h.valley_end gt lo
  intro m
  obtain ⟨a,late,g⟩ := live m
  have top : spanLabel e a = Q (cap w C S) := (g 0 (by omega)).trans (pre 0 (by omega))
  have win : spanLabel e (a+1) = Q 2 := (g 1 (by omega)).trans (pre 1 (by omega))
  refine ⟨a,late,h.top_count top,by rw [h.winner win]; omega,
    h.count_unique ((g t (by omega)).trans eq.symm),?_⟩
  intro j pos hi
  exact h.trackSmall c pos ((g j (by omega)).trans (pre j hi))
lemma trackLocal (c : Passage w A C e price Q b J n (Q (cap w C S)) α)
    (pre : ∀ k, k < t → y k = track b n (Q (cap w C S)) (Q 2) (Q 1) k)
    (stop : t < 3*(n+6)) (scope : RangeAt w C S e 2 (y t))
    (v : Bid w A e (spanLabel e) y a t i l p s f B q r) : q = 1 := by
  by_contra! bad
  have := v.positive
  have test := v.test h.literal (by omega)
  have obs : CurlingCycle.Test (track b n (Q (cap w C S)) (Q 2) (Q 1)) t q r := by
    refine ⟨test.tag,test.long,test.fits,?_⟩
    intro k lo hi
    rw [← pre k (by omega),← pre (k+q) hi]
    exact test.copies k lo hi
  obtain ⟨size,last,rfl,d⟩ := c.toTrack.window stop obs
  refine h.noPartialD v.win ?_ (scope _ (v.agree _ le_rfl))
  rw [show a+t-q = a+(t-q) by omega,v.agree _ (by omega),pre _ (by omega),d]
end ExtendedLow
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {b : Seq} {n : ℕ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma moves (c : Passage w A C e price Q b J n (Q (cap w C S)) α)
    (v : Routine w A e price y B t) (scope : RangeAt w C S e 2 (y t)) :
    Moves b y n (Q 2) (Q 1) t := by
  have short : b n < Q 2 := by rw [c.finish]; exact h.short_self
  constructor
  · intro k lt le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+1 := ⟨t-1,by omega⟩
    rw [Nat.add_sub_cancel]
    intro eq
    obtain ⟨a,_,copy⟩ := v.live 0
    have atK := c.path k lt (a+j) ((copy j (by omega)).trans eq)
    rw [← copy (j+1) (by omega),← Nat.add_assoc]
    exact atK
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+1 := ⟨t-1,by omega⟩
    rw [Nat.add_sub_cancel,c.finish]
    exact h.nextGreatest h.peak v
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
    rw [show j+2-2 = j by omega,show j+2-1 = j+1 by omega]
    exact fun eq => h.nextShort v (by rw [eq]; exact short)
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
    rw [show j+2-2 = j by omega,show j+2-1 = j+1 by omega]
    exact fun eq => h.nextShort v (by rw [eq]; exact h.low.shortGap)
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
    rw [show j+2-2 = j by omega,show j+2-1 = j+1 by omega]
    exact h.afterWD v scope
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+3 := ⟨t-3,by omega⟩
    rw [show j+3-3 = j by omega,show j+3-2 = j+1 by omega,show j+3-1 = j+2 by omega,c.finish]
    exact h.low.nextD v
  intro le
  obtain ⟨j,rfl⟩ : ∃ j, t = j+3 := ⟨t-3,by omega⟩
  rw [show j+3-3 = j by omega,show j+3-2 = j+1 by omega,show j+3-1 = j+2 by omega]
  exact h.takeR v c.key
lemma trackLive (c : Passage w A C e price Q b J n (Q (cap w C S)) α) :
    Often (spanLabel e) (track b n (Q (cap w C S)) (Q 2) (Q 1)) (3*(n+6)) := by
  obtain ⟨z,live,start,cheap⟩ := c.seed.walk h.finite price (k := 3*(n+6)) (by omega)
  apply live.change
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro stop
    by_cases small : t < 2+n+1
    · exact start _ small
    have pre : ∀ k, k < t → z k = track b n (Q (cap w C S)) (Q 2) (Q 1) k :=
      fun k lt => ih _ lt (by omega)
    have seen := live.shortenWord (show t+1 ≤ 3*(n+6) by omega)
    have scope := h.trackScope c pre (by omega) seen
    have v : Routine w A e price z B t :=
      ⟨seen,cheap t (by omega) stop,
        fun {_ _ _ _ _ _ _ _} d => h.trackLocal c pre stop scope d⟩
    exact Track.read (by omega) stop pre (h.moves c v scope)
end ExtendedLow
end Alternating

namespace CurlingSeven
open CurlingWords CurlingCycle
private def seven (X W J D N d : ℕ) : Seq := fun i =>
  if i = 0 then X else if (i+d)%7 = 0 then N else if (i+d)%7 = 3 then J
  else if (i+d)%7 = 6 then D else W

private structure Rhythm (W J D N : ℕ) : Prop where
  small : J < D
  mid : D < W
  big : W < N
variable {X W J D N d i t q r : ℕ}
lemma repeats (pos : 0 < i) :
    seven X W J D N d i = seven X W J D N d (i+7) := by
  unfold seven
  rw [if_neg pos.ne',if_neg (show i+7 ≠ 0 by omega),show (i+7+d)%7 = (i+d)%7 by omega]
namespace Rhythm
variable (h : Rhythm W J D N)
include h
lemma aligned (pos : 0 < i)
    (eq : seven X W J D N d i = seven X W J D N d (i+q)) :
    q%7 = 0 ∨ ((i+d)%7 ≠ 0 ∧ (i+d)%7 ≠ 3 ∧ (i+d)%7 ≠ 6 ∧
      (i+q+d)%7 ≠ 0 ∧ (i+q+d)%7 ≠ 3 ∧ (i+q+d)%7 ≠ 6) := by
  obtain ⟨_,_,_⟩ := h
  unfold seven at eq
  rw [if_neg pos.ne',if_neg (show i+q ≠ 0 by omega)] at eq
  split_ifs at eq <;> omega
lemma positive (stop : t ≤ 21) (lb : 3*q ≤ t+r)
    (test : Test (seven X W J D N d) t q r) :
    q = 7 ∧ 21 ≤ t+r := by
  have := test.tag
  have := test.long
  let a := t+1+r-3*q
  have one := h.aligned (by omega : 0 < a) (test.copies a (by omega) (by omega))
  have two := h.aligned (by omega : 0 < a+1) (test.copies (a+1) (by omega) (by omega))
  by_cases small : q = 2
  · omega
  have three := h.aligned (by omega : 0 < a+2) (test.copies (a+2) (by omega) (by omega))
  omega
lemma window (stop : t ≤ 21)
    (phase : (d = 0 ∧ W < X ∧ (X ≠ N ∨ t ≤ 7)) ∨ (d = 2 ∧ X = D) ∨ (d = 6 ∧ X ≠ D))
    (test : Test (seven X W J D N d) t q r) :
    (q = 7 ∧ 21 ≤ t+r) ∨ (d = 6 ∧ q = 2 ∧ t = 3 ∧ r = 1) := by
  by_cases lb : 3*q ≤ t+r
  · exact Or.inl (h.positive stop lb test)
  have := test.fits
  have := test.tag
  have := test.long
  have eq := test.copies 0 (by omega) (by omega)
  rw [Nat.zero_add,seven,if_pos rfl,seven,if_neg (show q ≠ 0 by omega)] at eq
  have := h.small
  have := h.mid
  have := h.big
  right
  by_cases fit : 1+q < t
  · have one := h.aligned (by omega : 0 < 1) (test.copies 1 (by omega) fit)
    rcases phase with ⟨rfl,_,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> split_ifs at eq <;> omega
  rcases phase with ⟨rfl,_,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> split_ifs at eq <;> omega
end Rhythm
end CurlingSeven

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSeven

private structure Linked (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β : ℤ) : Prop
    extends Plain w A C R S B M L e price Q J α β where
  route : FirstAt w A e price (Q 1) (Q (cap w C S)) (2*(Q 1 : ℤ)-((Q 2 : ℤ)-α))
  longD : (Q 1 : ℤ) < (Q 2 : ℤ)-α
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Plain
variable (h : Plain w A C R S B M L e price Q J α β)
include h
lemma rhythm : Rhythm (Q 2) J (Q 1) (Q (cap w C S)) :=
  ⟨h.shorterJ (by omega) (by have := h.high; omega),h.low.shortGap,h.order h.pos h.high le_rfl⟩
lemma afterWD (v : Routine w A e price y B (t+2))
    (win : y t = Q 2) (d : y (t+1) = Q 1) :
    FirstAt w A e price (Q 1) (y (t+2)) (2*(Q 1 : ℤ)-((Q 2 : ℤ)-α)) ∧
    ∃ k, 2 < k ∧ k ≤ cap w C S ∧ y (t+2) = Q k := by
  have ne : y (t+2) ≠ Q 2 := by
    intro hit
    have pair := v.live.pair (i := t+1) (by omega)
    change Pair (spanLabel e) (y (t+1)) (y (t+2)) at pair
    rw [d,hit] at pair
    exact h.noDW pair
  have diff : y t ≠ Q 1 := by rw [win]; exact h.low.shortGap.ne'
  constructor
  · refine h.firstAt v.live v.least ne (fun {_ _ _ _ _ _ _ _} b =>
      h.singleLag v d diff ?_ b)
    intro a one two
    have cp := h.low.kD two (j := a) (by rw [h.winner (one.trans win)]; omega)
    rw [show 2*(Q 1 : ℤ)-(2*(Q 1 : ℤ)-((Q 2 : ℤ)-α)) = (Q 2 : ℤ)-α by omega]
    exact cp.swapEnds
  obtain ⟨a,i,l,p,s,f,r,_,b⟩ := h.endWinner v ne
  have := h.singleTag b (by rwa [d])
  subst r
  have low := h.low.smallCount ((b.agree (t+1) (by omega)).trans d)
  have rise := h.partial_target b.win (by
    rw [show a+(t+2)-1 = a+(t+1) by omega,low]
    omega)
  rw [show a+(t+2)-1 = a+(t+1) by omega,low] at rise
  have eq := (b.agree _ le_rfl).symm.trans (h.names _ (by omega : 0 < counts w C e (a+(t+2))))
  have : counts w C e (a+(t+2)) ≠ 2 := by intro same; rw [same] at eq; exact ne eq
  exact ⟨_,by omega,h.count_bound _,eq⟩
lemma testSeven {d : ℕ} (stop : t ≤ 21)
    (phase : (d = 0 ∧ Q 2 < X ∧ (X ≠ Q (cap w C S) ∨ t ≤ 7)) ∨
      (d = 2 ∧ X = Q 1) ∨ (d = 6 ∧ X ≠ Q 1))
    (pre : ∀ k, k < t → y k = seven X (Q 2) J (Q 1) (Q (cap w C S)) d k)
    (v : Bid w A e (spanLabel e) y a t i l p s f B q r) (big : 2 ≤ q) :
    (q = 7 ∧ 21 ≤ t+r) ∨ (d = 6 ∧ q = 2 ∧ t = 3 ∧ r = 1) := by
  have test := v.test h.literal big
  apply h.rhythm.window stop phase
  refine ⟨test.tag,test.long,test.fits,?_⟩
  intro k lo hi
  rw [← pre k (by omega),← pre (k+q) hi]
  exact test.copies k lo hi
end Plain
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Plain
variable (h : Plain w A C R S B M L e price Q J α β)
include h
lemma openSeven (v : Routine w A e price y B t) (lo : 2 ≤ t) (hi : t ≤ 6)
    (gt : 2 < k) (le : k ≤ cap w C S)
    (pre : ∀ i, i < t → y i = seven (Q k) (Q 2) J (Q 1) (Q (cap w C S)) 0 i) :
    y t = seven (Q k) (Q 2) J (Q 1) (Q (cap w C S)) 0 t := by
  rcases (show t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 by omega) with
    rfl|rfl|rfl|rfl|rfl
  · refine h.nextW (t := 0) v ?_ (pre 1 (by omega))
    rw [pre 0 (by omega)]
    exact (h.order h.pos gt le).ne'
  · exact h.nextJ (t := 0) v.live gt le (pre 0 (by omega)) (pre 1 (by omega))
      (pre 2 (by omega))
  · exact h.nextGreatest (t := 3) h.peak v (pre 3 (by omega))
  · refine h.nextW (t := 3) v ?_ (pre 4 (by omega))
    rw [pre 3 (by omega)]
    exact h.short_self.ne
  exact h.low.nextD (t := 3) v (pre 3 (by omega)) (pre 4 (by omega)) (pre 5 (by omega))
lemma link : Linked w A C R S B M L e price Q J α β := by
  obtain ⟨z,live,agree,cheap⟩ := (often_pair h.follows_top).walk h.finite price (k := 8)
    (by omega)
  let u := seven (Q (cap w C S)) (Q 2) J (Q 1) (Q (cap w C S)) 0
  have easy (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 7) (pre : ∀ i, i < n → z i = u i) :
      Routine w A e price z B n := by
    refine ⟨live.shortenWord (by omega),cheap n lo (by omega),?_⟩
    intro a i l p s f q r b
    by_contra! bad
    have := b.tag
    have := b.positive
    have test := h.testSeven (d := 0) (X := Q (cap w C S)) (by omega)
      (Or.inl ⟨rfl,h.rhythm.big,Or.inr hi⟩) pre b (by omega)
    omega
  have pre : ∀ t, t < 7 → z t = u t := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro hi
      rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl|rfl|lo
      · exact agree 0 (by omega)
      · exact agree 1 (by omega)
      have eq : ∀ k, k < t → z k = u k := fun k lt => ih _ lt (by omega)
      exact h.openSeven (easy t lo hi.le eq) lo (by omega) h.high le_rfl eq
  obtain ⟨route,k,gt,le,last⟩ := h.afterWD (t := 5) (easy 7 (by omega) le_rfl pre)
    (pre 5 (by omega)) (pre 6 (by omega))
  have eq := h.wordValley live (a := 0) (b := 7) (by omega) (by omega)
    (pre 0 (by omega)) (pre 1 (by omega)) (by
      intro i pos hi
      have win : Below Q 2 J (Q 2) := Or.inr ⟨2,by omega,le_rfl,rfl⟩
      rw [pre _ hi]
      rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
        rfl|rfl|rfl|rfl|rfl|rfl
      · exact win
      · exact win
      · exact Or.inl rfl
      · exact win
      · exact win
      exact Or.inr ⟨1,by omega,by omega,rfl⟩) gt le last
  change FirstAt w A e price (Q 1) (z 7) _ at route
  change z 7 = Q k at last
  rw [last,eq] at route
  refine ⟨h,route,?_⟩
  obtain ⟨_,_,_,small,fo⟩ := route.rises
  have := h.labelSize small
  have := fo.before
  omega
end Plain
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma nd (n : spanLabel e i = Q (cap w C S)) (d : spanLabel e j = Q 1) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) (2*(Q 1 : ℤ)-((Q 2 : ℤ)-α)) := by
  obtain ⟨_,_,x,y,v⟩ := h.route.rises
  exact h.relocate v (x.trans n.symm) (y.trans d.symm)
lemma atMax (cmp : spanLabel e j = Q (cap w C S)) (pos : 0 < counts w C e i)
    (scope : counts w C e i ≤ 2 ∨ counts w C e i = cap w C S)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) : False := by
  rcases (show counts w C e i = 1 ∨ counts w C e i = 2 ∨
      counts w C e i = cap w C S by omega) with one|two|top
  · exact forkOpposite fo (h.nd cmp (h.atCount one (by omega)))
  · have := (h.rank.lower j i).mpr ⟨s,fo⟩
    rw [h.atCount two h.pos] at this
    exact this.not_ge (h.minimum j)
  exact h.literal.different fo ((h.atCount top (by omega)).trans cmp.symm)
lemma noN (v : F3Trace.Window w A e t l p s f B q r)
    (scope : counts w C e t ≤ 2 ∨ counts w C e t = cap w C S)
    (cmp : spanLabel e (t-q) = Q (cap w C S)) : False := by
  rcases v.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have := v.fits
    have cp := v.completeFrom h.actual h.basic rfl (u := t-3*q) (by omega)
    have top := h.top_count cmp
    have lt : counts w C e (t-3*q) < counts w C e (t-q) := by
      have := h.count_bound (t-3*q)
      by_contra! ge
      have eq := h.atCount (show counts w C e (t-3*q) = cap w C S by omega)
        (h.pos.trans h.high)
      exact h.literal.extended cp (by have := v.fork.nn; omega) (eq.trans cmp.symm)
    have := h.restShort lt cp.copy
    have := h.high
    exact h.atMax cmp (h.positiveChoice (by omega) (by omega) v.fork) scope v.fork
  exact h.noMax v cmp
lemma noW (v : F3Trace.Window w A e t l p s f B q 1)
    (scope : counts w C e t ≤ 2 ∨ counts w C e t = cap w C S)
    (cmp : spanLabel e (t-q) = Q 2) : False := by
  have mid := h.winner cmp
  have := h.partial_target v (by omega)
  have top := h.atCount (show counts w C e t = cap w C S by omega)
    (h.pos.trans h.high)
  obtain ⟨i,_,d⟩ := h.counted (n := 1) (by omega) (by have := h.high; omega) 0
  have := forkUnique v.fork (forkChain (h.nd top d) (h.low.dw d cmp))
  have := h.labelSize cmp
  have := h.low.early
  have := (v.clip.resolve_left (by omega)).2
  have := v.back
  have := v.next
  omega
lemma noAlpha (z : 0 < counts w C e j)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) α) : False := by
  have pos := h.positiveChoice z h.low.alpha fo
  obtain ⟨c,u⟩ := h.positive pos
  obtain ⟨b,v⟩ := h.positive z
  have := (h.low.location u).2
  have cp := direct_copy h.best.toBestPair u.out v.out α h.low.alpha.le (by omega)
  rw [fo.high,fo.low] at cp
  omega
end Linked
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {d : ℕ}
private def SevenMode (Q : Seq) (m d X : ℕ) : Prop :=
  (d = 0 ∧ ∃ k, 2 < k ∧ k < m ∧ X = Q k) ∨
  (m = 3 ∧ ((d = 2 ∧ X = Q 1) ∨ (d = 6 ∧ X ≠ Q 1)))
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma nextN (v : Routine w A e price y B (t+2)) (u : y t = Q 2) (z : y (t+1) = Q 1) :
    y (t+2) = Q (cap w C S) := h.sameChoice (h.afterWD v u z).1 h.route
lemma laterSeven (v : Routine w A e price y B (t+4))
    (pre : ∀ k, k < t+4 → y k = seven X (Q 2) J (Q 1) (Q (cap w C S)) d k) :
    y (t+4) = seven X (Q 2) J (Q 1) (Q (cap w C S)) d (t+4) := by
  have wn (i : ℕ) (pos : 0 < i) (hi : i < t+4)
      (x : (i+d)%7 ≠ 0) (z : (i+d)%7 ≠ 3) (u : (i+d)%7 ≠ 6) : y i = Q 2 := by
    rw [pre i hi,seven,if_neg pos.ne',if_neg x,if_neg z,if_neg u]
  have max_ (i : ℕ) (pos : 0 < i) (hi : i < t+4) (x : (i+d)%7 = 0) :
      y i = Q (cap w C S) := by
    rw [pre i hi,seven,if_neg pos.ne',if_pos x]
  have j (i : ℕ) (pos : 0 < i) (hi : i < t+4) (x : (i+d)%7 = 3) : y i = J := by
    rw [pre i hi,seven,if_neg pos.ne',if_neg (show (i+d)%7 ≠ 0 by omega),if_pos x]
  have low (i : ℕ) (pos : 0 < i) (hi : i < t+4) (x : (i+d)%7 = 6) : y i = Q 1 := by
    rw [pre i hi,seven,if_neg pos.ne',if_neg (show (i+d)%7 ≠ 0 by omega),
      if_neg (show (i+d)%7 ≠ 3 by omega),if_pos x]
  rw [seven,if_neg (show t+4 ≠ 0 by omega)]
  split_ifs with x z u
  · exact h.nextN (t := t+2) v (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (low _ (by omega) (by omega) (by omega))
  · exact h.nextJ (t := t+1) v.live h.high le_rfl (max_ _ (by omega) (by omega) (by omega))
      (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact h.low.nextD (t := t+1) v (j _ (by omega) (by omega) (by omega))
      (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
  rcases (show (t+4+d)%7 = 1 ∨ (t+4+d)%7 = 2 ∨ (t+4+d)%7 = 4 ∨ (t+4+d)%7 = 5
    by omega) with r|r|r|r
  · refine h.nextMax (t := t+2) v ?_ (max_ _ (by omega) (by omega) (by omega))
    rw [low (t+2) (by omega) (by omega) (by omega)]
    exact (h.rhythm.mid.trans h.rhythm.big).ne
  · refine h.nextW (t := t+2) v ?_ (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
    rw [max_ (t+2) (by omega) (by omega) (by omega)]
    exact h.rhythm.big.ne'
  · exact h.nextGreatest (t := t+3) h.peak v (j _ (by omega) (by omega) (by omega))
  refine h.nextW (t := t+2) v ?_ (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
  rw [j (t+2) (by omega) (by omega) (by omega)]
  exact h.short_self.ne
end Linked
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {d : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma closedW (src : spanLabel e a = Q 1) (win : spanLabel e j = Q 2)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (a+1)) (e (j+1)) (e (j+1)-e j-s)) : False := by
  have := h.winner win
  have := cp.unique (h.low.kD src (j := j) (by omega))
  have := h.labelSize win
  have : s = α := by omega
  subst s
  exact h.noAlpha (by omega) fo
lemma closedD (src : spanLabel e a ≠ Q 1) (mid : spanLabel e j = Q 1)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (a+1)) (e (j+1)) (e (j+1)-e j-s)) : False := by
  have := h.low.smallCount mid
  have := h.labelSize mid
  rcases lt_trichotomy (counts w C e a) 1 with low|eq|gt
  · have := cp.unique (h.low.kJ (h.sole a (by omega)) (j := j) (by omega))
    have := h.low.span
    have : s = α := by omega
    subst s
    exact h.noAlpha (by omega) fo
  · exact src (h.atCount eq (by omega))
  have := cp.unique (h.low.kD mid gt).swapEnds
  have := fo.nn
  have := h.longD
  omega
lemma smallScope (sm : cap w C S = 3) (n : ℕ) :
    counts w C e n ≤ 2 ∨ counts w C e n = cap w C S := by
  have := h.count_bound n
  omega
lemma lastSeven (mode : SevenMode Q (cap w C S) d X)
    (pre : ∀ i, i < 21 → y i = seven X (Q 2) J (Q 1) (Q (cap w C S)) d i)
    (live : Often (spanLabel e) y 22)
    (b : Bid w A e (spanLabel e) y a 21 i l p s f B 7 0) : False := by
  have cp := b.sourceC h.actual h.basic rfl (by omega)
  have fo := b.win.fork
  rw [show a+21-7 = a+14 by omega] at fo cp
  change Restored w (e (a+1)) (e (a+14+1)) (e (a+14+1)-e (a+14)-s) at cp
  have src : spanLabel e a = X := (b.agree 0 (by omega)).trans (pre 0 (by omega))
  have mid := (b.agree 14 (by omega)).trans (pre 14 (by omega))
  rcases mode with ⟨rfl,k,gt,lt,rfl⟩|⟨_,⟨rfl,rfl⟩|⟨rfl,diff⟩⟩
  · refine h.noN b.win ?_ (by rw [show a+21-7 = a+14 by omega]; exact mid)
    by_cases low : counts w C e (a+21) ≤ 2
    · exact Or.inl low
    right
    refine h.wordValley live (a := 14) (b := 21) (by omega) (by omega)
      (pre 14 (by omega)) (pre 15 (by omega)) ?_ (by omega) (h.count_bound _)
      ((b.agree 21 le_rfl).symm.trans (h.names _ (by omega)))
    intro k pos hi
    have win : Below Q 2 J (Q 2) := Or.inr ⟨2,by omega,le_rfl,rfl⟩
    rw [pre _ hi]
    rcases (show k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl
    · exact win
    · exact win
    · exact Or.inl rfl
    · exact win
    · exact win
    exact Or.inr ⟨1,by omega,by omega,rfl⟩
  · exact h.closedW src mid fo cp
  exact h.closedD (by rwa [src]) mid fo cp
end Linked
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {d : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma partialSeven (mode : SevenMode Q (cap w C S) d X)
    (pre : ∀ i, i < t → y i = seven X (Q 2) J (Q 1) (Q (cap w C S)) d i)
    (lo : 20 ≤ t) (hi : t ≤ 21)
    (b : Bid w A e (spanLabel e) y a t i l p s f B 7 1) : False := by
  rcases mode with ⟨rfl,_⟩|⟨sm,⟨rfl,_⟩|⟨rfl,_⟩⟩
  · apply h.noHigh b.win (by omega)
    rw [show a+t-7+1 = a+(t-7+1) by omega,b.agree _ (by omega),pre _ (by omega)]
    rcases (show t = 20 ∨ t = 21 by omega) with rfl|rfl
    · exact Or.inr rfl
    exact Or.inl rfl
  · apply h.noW b.win (h.smallScope sm _)
    rw [show a+t-7 = a+(t-7) by omega,b.agree _ (by omega),pre _ (by omega)]
    rcases (show t = 20 ∨ t = 21 by omega) with rfl|rfl <;> rfl
  rcases (show t = 20 ∨ t = 21 by omega) with rfl|rfl
  · apply h.noW b.win (h.smallScope sm _)
    rw [show a+20-7 = a+13 by omega,b.agree _ (by omega),pre _ (by omega)]
    rfl
  apply h.noHigh b.win (by omega)
  right
  rw [show a+21-7+1 = a+15 by omega,b.agree _ (by omega),pre _ (by omega)]
  rfl
lemma sevenLocal (mode : SevenMode Q (cap w C S) d X)
    (pre : ∀ i, i < t → y i = seven X (Q 2) J (Q 1) (Q (cap w C S)) d i)
    (hi : t ≤ 21) (live : Often (spanLabel e) y (t+1))
    (b : Bid w A e (spanLabel e) y a t i l p s f B q r) : q = 1 := by
  have phase : (d = 0 ∧ Q 2 < X ∧ (X ≠ Q (cap w C S) ∨ t ≤ 7)) ∨
      (d = 2 ∧ X = Q 1) ∨ (d = 6 ∧ X ≠ Q 1) := by
    rcases mode with ⟨rfl,k,gt,lt,rfl⟩|⟨_,cases_⟩
    · exact Or.inl ⟨rfl,h.order h.pos gt lt.le,Or.inl ((h.order (h.pos.trans gt) lt le_rfl).ne)⟩
    exact Or.inr cases_
  by_contra! bad
  have := b.positive
  have := b.tag
  rcases h.testSeven hi phase pre b (by omega) with ⟨rfl,lim⟩|⟨rfl,rfl,rfl,rfl⟩
  · rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
    · have : t = 21 := by omega
      subst t
      exact h.lastSeven mode pre live b
    exact h.partialSeven mode pre (by omega) hi b
  apply h.noMax b.win
  rw [show a+3-2 = a+1 by omega,b.agree _ (by omega),pre _ (by omega)]
  rfl
end Linked
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {d : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma sevenStep (mode : SevenMode Q (cap w C S) d X)
    (pre : ∀ i, i < t → y i = seven X (Q 2) J (Q 1) (Q (cap w C S)) d i)
    (lo : 2 ≤ t) (v : Routine w A e price y B t) :
    y t = seven X (Q 2) J (Q 1) (Q (cap w C S)) d t := by
  by_cases hi : 4 ≤ t
  · obtain ⟨a,rfl⟩ : ∃ a, t = a+4 := ⟨t-4,by omega⟩
    exact h.laterSeven v pre
  rcases mode with ⟨rfl,k,gt,lt,rfl⟩|⟨sm,⟨rfl,rfl⟩|⟨rfl,_⟩⟩
  · exact h.openSeven v lo (by omega) gt lt.le pre
  · rcases (show t = 2 ∨ t = 3 by omega) with rfl|rfl
    · exact h.nextGreatest (t := 1) h.peak v (pre 1 (by omega))
    refine h.nextW (t := 1) v ?_ (pre 2 (by omega))
    rw [pre 1 (by omega)]
    exact h.short_self.ne
  rcases (show t = 2 ∨ t = 3 by omega) with rfl|rfl
  · change y 2 = Q 2
    by_contra ne
    obtain ⟨a,i,l,p,s,f,r,_,b⟩ := h.endWinner v ne
    apply h.noN b.win (h.smallScope sm _)
    rw [show a+2-1 = a+1 by omega,b.agree _ (by omega),pre _ (by omega)]
    rfl
  refine h.nextW (t := 1) v ?_ (pre 2 (by omega))
  rw [pre 1 (by omega)]
  exact h.rhythm.big.ne'
lemma sevenBan (mode : SevenMode Q (cap w C S) d X)
    (start : Pair (spanLabel e) X (seven X (Q 2) J (Q 1) (Q (cap w C S)) d 1)) :
    False := by
  obtain ⟨z,live,agree,cheap⟩ := (often_pair start).walk h.finite price (k := 22) (by omega)
  have path : ∀ t, t < 22 → z t = seven X (Q 2) J (Q 1) (Q (cap w C S)) d t := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro hi
      rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl|rfl|lo
      · exact agree 0 (by omega)
      · exact agree 1 (by omega)
      have pre : ∀ i, i < t → z i = seven X (Q 2) J (Q 1) (Q (cap w C S)) d i :=
        fun i lt => ih _ lt (by omega)
      have seen := live.shortenWord (show t+1 ≤ 22 by omega)
      exact h.sevenStep mode pre lo ⟨seen,cheap t lo hi,
        fun {_ _ _ _ _ _ _ _} b => h.sevenLocal mode pre (by omega) seen b⟩
  obtain ⟨a,_,copy⟩ := live.change path 0
  apply h.literal.noCube h.actual h.basic (a+1) 7 (by omega)
  intro k hi
  rw [Nat.add_assoc,Nat.add_assoc,copy _ (by omega),copy _ (by omega)]
  exact CurlingSeven.repeats (by omega)
lemma three : cap w C S = 3 := by
  have := h.high
  by_contra! bad
  exact h.sevenBan (d := 0) (X := Q 3) (Or.inl ⟨rfl,3,by omega,by omega,rfl⟩)
    (h.follows_high (n := 3) (by omega) (by omega))
lemma noDJ : ¬ Pair (spanLabel e) (Q 1) J :=
  fun v => h.sevenBan (d := 2) (X := Q 1) (Or.inr ⟨h.three,Or.inl ⟨rfl,rfl⟩⟩) v
lemma beforeN (pair : Pair (spanLabel e) X (Q (cap w C S))) : X = Q 1 := by
  by_contra bad
  exact h.sevenBan (d := 6) (X := X) (Or.inr ⟨h.three,Or.inr ⟨rfl,bad⟩⟩) pair
end Linked
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma afterJDD (zero : counts w C e i = 0) (x : spanLabel e (i+1) = Q 1)
    (y : spanLabel e (i+2) = Q 1) (pos : 0 < counts w C e (i+3)) : False := by
  have := h.low.smallCount x
  have := h.low.smallCount y
  have span := h.low.span
  have len := h.labelSize x
  have : e (i+1+1) = e (i+2) := rfl
  have cp := h.low.kJ (h.sole _ zero) (j := i+1) (by omega)
  rw [show (Q 2 : ℤ)-β = e (i+2)-e (i+1)-α by omega,
    show i+1+1 = i+2 by omega] at cp
  have low := cp.low
  rw [show e (i+2)-(e (i+2)-e (i+1)-α) = e (i+1)+α by omega] at low
  have fit := fitsOfLow h.actual cp.copy cp.pos cp.low
  obtain ⟨b,u⟩ := h.positive (i := i+1) (by omega)
  obtain ⟨c,v⟩ := h.positive (i := i+2) (by omega)
  obtain ⟨d,z⟩ := h.positive pos
  have lt := (h.low.location u).2
  have lim := (h.low.location v).2
  have ap := h.low.alpha
  have next := (direct_copy h.best.toBestPair u.out z.out α ap.le (by omega)).symm.trans low
  have high := h.literal.force h.actual h.basic (s := α) (by omega)
    (by omega : 0 < (1 : ℕ)) (Book.nearTrail (x.trans y.symm)) cp.copy
    (fun k kl kr => direct_copy h.best.toBestPair v.out z.out k kl (by omega)) fit
  rw [show i+3*1 = i+3 by omega,next] at high
  omega
lemma noDD : ¬ Pair (spanLabel e) (Q 1) (Q 1) := by
  intro both
  obtain ⟨n,ok⟩ := h.finite.settled 2
  obtain ⟨a,late,x,y⟩ := both (n+1)
  obtain ⟨i,rfl⟩ : ∃ i, a = i+1 := ⟨a-1,by omega⟩
  change spanLabel e (i+2) = Q 1 at y
  have one := h.low.smallCount x
  rcases lt_trichotomy (counts w C e i) 1 with low|eq|gt
  · have pos : 0 < counts w C e (i+3) := by
      by_contra! bad
      have pair : Pair (spanLabel e) (spanLabel e (i+2)) (spanLabel e (i+3)) :=
        (ok (i+2) (by omega)).pair (i := 0) (by omega)
      rw [y,h.sole (i+3) (by omega)] at pair
      exact h.noDJ pair
    exact h.afterJDD (by omega) x y pos
  · apply h.literal.noCube h.actual h.basic i 1 (by omega)
    intro k hi
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact (h.atCount eq (by omega)).trans x.symm
    exact x.trans y.symm
  have cp := h.plateau (i := i) (by omega) (x.trans y.symm) (by omega)
  have := cp.unique (h.low.kD x gt).swapEnds
  have := h.labelSize x
  have : e (i+1+1) = e (i+2) := rfl
  have := h.longD
  omega
lemma afterD (pair : Pair (spanLabel e) (Q 1) X) : X = Q (cap w C S) := by
  obtain ⟨i,_,_,same⟩ := pair 0
  have := h.count_bound (i+1)
  have := h.three
  rcases (show counts w C e (i+1) = 0 ∨ counts w C e (i+1) = 1 ∨
      counts w C e (i+1) = 2 ∨ counts w C e (i+1) = cap w C S by omega) with
    z|d|u|n
  · rw [← same,h.sole _ z] at pair
    exact (h.noDJ pair).elim
  · rw [← same,h.atCount d (by omega)] at pair
    exact (h.noDD pair).elim
  · rw [← same,h.atCount u (by omega)] at pair
    exact (h.noDW pair).elim
  exact same.symm.trans (h.atCount n (by omega))
end Linked
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1.FourReturns
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma threeBound (i : ℕ) : counts w C e i ≤ 3 := (h.count_bound i).trans h.three.le
lemma atN (hit : shade (counts w C e i) = .N) :
    spanLabel e i = Q (cap w C S) := by
  have := shade_many.mp hit
  have := h.three
  have := h.count_bound i
  exact h.atCount (by omega) (by omega)
lemma paired : ∃ n, ∀ t, shade (counts w C e (n+t)) = .N ↔
    0 < t ∧ shade (counts w C e (n+(t-1))) = .D := by
  obtain ⟨m,ok⟩ := h.finite.settled 2
  obtain ⟨n,late,start⟩ := h.head m
  refine ⟨n,?_⟩
  intro t
  cases t with
  | zero =>
    constructor
    · intro bad
      exact (h.rhythm.big.ne (start.symm.trans (h.atN (i := n) bad))).elim
    rintro ⟨bad,_⟩
    omega
  | succ t =>
    have pair : Pair (spanLabel e) (spanLabel e (n+t)) (spanLabel e (n+t+1)) :=
      (ok (n+t) (by omega)).pair (i := 0) (by omega)
    constructor
    · intro hit
      rw [h.atN (i := n+t+1) hit] at pair
      exact ⟨Nat.succ_pos _,shade_one.mpr (h.low.smallCount (h.beforeN pair))⟩
    rintro ⟨_,hit⟩
    rw [h.low.atD (i := n+t) hit] at pair
    exact shade_many.mpr ((h.top_count (h.afterD pair)).symm ▸ h.high)
lemma four (n : ℕ) (pairs : ∀ t, shade (counts w C e (n+t)) = .N ↔
    0 < t ∧ shade (counts w C e (n+(t-1))) = .D) :
    F3Trace.Four.Shape w A (fun t => e (n+t)) (fun t => shade (counts w C e (n+t))) β := by
  have old := h.low.codeSmall h.sole h.three.le
  have code : Coding w A (fun t => e (n+t)) (fun t => shade (counts w C e (n+t))) :=
    ⟨⟨fun i => h.step (n+i)⟩,h.best.left,fun i j => old.code (n+i) (n+j)⟩
  have seen (k : ℕ) (pos : 0 < k) (le : k ≤ cap w C S) :
      ∃ t, counts w C e (n+t) = k := by
    obtain ⟨i,hi,x⟩ := h.realize pos le n
    exact ⟨i-n,by rwa [Nat.add_sub_of_le hi]⟩
  refine ⟨code,?_,?_,pairs,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨t,hit⟩ := seen 2 h.pos h.valid
    exact ⟨t,shade_two.mpr hit⟩
  · obtain ⟨t,hit⟩ := seen 1 (by omega) (by have := h.high; omega)
    exact ⟨t,shade_one.mpr hit⟩
  · intro i ne
    exact h.lowTour (i := n+i) (Nat.pos_of_ne_zero (fun z => ne (shade_zero.mpr z)))
  · intro i self
    exact h.highJ _ (h.sole _ (shade_zero.mp self))
  · intro i win
    exact h.low.earlyAt win
  · intro i j d u
    exact h.low.forkAtDW d u
  · intro i j top d
    exact ⟨_,h.nd (h.atN top) (h.low.atD d)⟩
  · intro i j cp
    rw [shade_count (h.threeBound _),shade_count (h.threeBound _)]
    by_contra! lt
    exact (lt_irrefl _ (h.restShort lt cp))
  · intro i j top win
    exact (h.higherTail (i := n+j) (j := n+i) (by
      have := shade_many.mp top
      have := shade_two.mp win
      omega)).flip
  · intro i j self win
    have eq := h.low.atW win
    have cp := h.low.kJ (h.sole _ (shade_zero.mp self)) (j := n+j)
      (by rw [h.winner eq]; omega)
    rw [← h.labelSize eq] at cp
    exact cp.copy
  · intro i j big d
    rw [shade_count (h.threeBound _)] at big
    have eq := h.low.atD d
    have cp := h.low.kD eq big
    exact ⟨_,(h.labelSize eq).trans_lt h.longD,cp.copy.flip,cp.left⟩
  intro i j d win
  have eq := h.low.atW win
  have cp := h.low.kD (h.low.atD d) (j := n+j) (by rw [h.winner eq]; omega)
  have lt : e (n+j+1)-e (n+j)-β < (Q 2 : ℤ)-α := by
    rw [h.labelSize eq]
    have := h.low.beta
    omega
  exact ⟨_,lt,cp.copy,cp.low⟩

theorem impossible : False := by
  obtain ⟨n,pair⟩ := h.paired
  exact (h.four n pair).impossible h.actual (h.base.trans (h.late n))
end Linked

theorem Plain.impossible (h : Plain w A C R S B M L e price Q J α β) : False :=
  h.link.impossible
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingWheel F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h

/- The two switch preferences coincide -/

theorem impossible : False := by
  obtain ⟨b,n,c⟩ := h.passage
  obtain ⟨a,_,copy⟩ := h.trackLive c 0
  let q := n+6
  have size : q = n+6 := rfl
  have pos : 0 < q := by omega
  have path : Trail (spanLabel e) a q := by
    intro i lo hi
    have eq := Track.repeats (b := b) (n := n) (N := Q (cap w C S)) (W := Q 2) (D := Q 1)
      (i := i-a) (by omega) (by omega)
    rw [← copy _ (by omega),← copy _ (by omega),
      show a+(i-a) = i by omega,show a+(i-a+(n+6)) = i+q by omega] at eq
    exact eq
  have max_ : spanLabel e a = Q (cap w C S) := copy 0 (by omega)
  have win : spanLabel e (a+q) = Q 2 :=
    (copy q (by omega)).trans Track.middle
  have rest := (h.extra _ a win (by rw [h.top_count max_]; exact h.high)).swapEnds
  have := h.labelSize win
  have := h.inside
  have left : Tail w w (e (a+1)) (e (a+q+1)) (e (a+q+1)-e (a+q)-(-1)) :=
    rest.copy.sub (by omega)
  have := (h.step (a+q)).later
  have fit := fitsOfLow h.actual left (by omega) (by
    rw [show e (a+q+1)-(e (a+q+1)-e (a+q)-(-1)) = e (a+q)-1 by omega]
    exact (h.step (a+q)).start.low h.best.left)
  have clash := h.literal.force h.actual h.basic (s := -1) le_rfl pos path left
    (by intro _ lo hi; omega) fit
  rw [← sub_eq_add_neg,(h.step (a+3*q)).start.low h.best.left] at clash
  omega
end ExtendedLow
end Alternating

theorem conclude :
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (price Q : ℕ → ℕ) (j : ℕ) (α β : ℤ),
    Alternating.InteriorSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e price Q 2 j →
    Alternating.LowCaseSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e price Q j α β → False := by
  intro w B M a k c l x y u v L e price Q j α β inside low
  let A : Marker := ⟨a,k⟩
  let C : Marker := ⟨c,l⟩
  let R : Row := ⟨w,k,x,y⟩
  let S : Row := ⟨w,l,u,v⟩
  have interior := (Alternating.Interior.iff_spec w A C R S B M L e price Q 2 j).mpr inside
  have d := (Alternating.LowCase.iff_spec w A C R S B M L e price Q j α β).mpr low
  rcases interior.divide d with g|⟨_,g⟩
  · exact g.impossible
  exact g.impossible

end OMA.CurlingR3H2R1H3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H2_R1.H3 := by
  exact OMA.CurlingR3H2R1H3.conclude
