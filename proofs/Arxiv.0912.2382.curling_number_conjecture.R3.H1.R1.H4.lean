import OMAReductions.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1
import Mathlib
-- Credit: @Qwert-ly

/-
Return rows for the curling number conjecture

Excluding the case where the first rise is interior and the chosen successor is below the preferred length.
-/

namespace OMA.CurlingR3H1R1H4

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
end F3Trace

namespace CurlingComb
variable {α : Type*} {f : ℕ → α} {N p q x z v g n l : ℕ}

/- How much of a repeated block is visible at a least continuation -/

private def HasStep (f : ℕ → α) (N p : ℕ) : Prop :=
  ∀ i, i + p < N → f i = f (i + p)
end CurlingComb

namespace CurlingCycle
variable {α : Type*} {d : ℕ → α} {m : α} {n h p r : ℕ}

private structure Test (d : ℕ → α) (n p r : ℕ) : Prop where
  tag : r ≤ 1
  long : 2 ≤ p
  fits : 2 * p ≤ n + r
  copies : ∀ i, n + 1 + r ≤ i + 3 * p → i + p < n → d i = d (i + p)
end CurlingCycle

namespace CurlingRotation
open CurlingComb
variable {α : Type*} {f : ℕ → α} {b : ℕ → ℕ} {a n d p N : ℕ}
private def Agree (f : ℕ → α) (p n : ℕ) : Prop :=
  ∀ i, i < n → f i = f (i + p)
end CurlingRotation

namespace CurlingCycle
variable {d : ℕ → ℕ} {z m n h p r : ℕ}

private structure Paid (d : ℕ → ℕ) (n p r : ℕ) : Prop extends Test d n p r where
  complete : r = 0 → 3 * p ≤ n → d (n - 3 * p) < d (n - p)
  partialSource : r = 1 → 3 * p ≤ n + 1 → d (n - p + 1) < d (n + 1 - 3 * p)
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

private structure Ascent (D : ℕ → ℕ) (i n : ℕ) : Prop where
  pos : 0 < n
  high : D (i + 1 + n) < D i
  low : ∀ r, r < n → D (i + 1 + r) < D (i + 1 + n)
  seen : Seen D i (n + 2)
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
lemma crestLive (p : Ascent (weight e) i n) : (crest A S e i n).recurs w := by
  have seen := h.printedLive p.seen
  have room := h.headSpan i
  have := h.layout.best.right.pos
  change e (i + 1) - (e i + S.span) + A.len ≤ e (i + 1) - e i at room
  refine tail_recur seen ?_ ?_
  · change (crest A S e i n).ends w (e (i + (n + 2)))
    rw [show i + (n + 2) = i + 1 + n + 1 by omega]
    exact (crest A S e i n).here w
  change e (i + 1 + n + 1) - (e i + S.span) + A.len ≤ e (i + (n + 2)) - e i + C.len
  rw [show i + 1 + n + 1 = i + (n + 2) by omega]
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
lemma crestLast (p : Ascent (weight e) i n) :
    e (i + 1 + n + 1) - e (i + 1 + n) < (threshold A S e i).len := by
  have live : (fragment (e (i + 1 + n)) (e (i + 1 + n + 1))).recurs w := by
    refine tail_recur (h.crestLive p) ((fragment _ _).here w) ?_
    have := h.inc.monotone (show i + 1 ≤ i + 1 + n by omega)
    have := (h.layout.firstA (h.step i).start (h.late i)).room h.layout.best.toEndPair.flip
    have := (h.layout.rest (h.step i) (h.late i)).later
    have := h.layout.best.left.pos
    change e (i + 1 + n + 1) - e (i + 1 + n) ≤ e (i + 1 + n + 1) - (e i + S.span) + A.len
    omega
  have := p.high
  have := h.val (i + 1 + n)
  have := h.val i
  exact (h.layout.strict (h.step (i + 1 + n)) (h.step i) (h.late _) (h.late _) live
    (by omega)).1
lemma crestMiddle (p : Ascent (weight e) i n) (v : Placed w A S e i n a)
    (sq : SqAt w (e (a + n + 1)) d) (mid : e (a + n + 1) - d = e a) : False := by
  have pos := p.pos
  have room := h.inc.monotone (show a + 1 ≤ a + n by omega)
  have span := (h.step a).span h.layout.best.right
  have last := (h.step (a + n)).later
  have hit := (h.step (a + n)).start.copy sq.tail.flip (by omega) last.le
  have len := h.crestLast p
  have := v.steps n le_rfl
  have := h.val (a + n)
  have := h.val (i + 1 + n)
  have := (h.cleanThreshold i).2.2 _ _ v.start hit (by omega)
  omega

theorem crestHard (p : Ascent (weight e) i n) (v : Placed w A S e i n a)
    (sq : SqAt w (e (a + n + 1)) d) :
    (threshold A S e i).len + e (a + n + 1) - e a ≤ d := by
  have atEnd := (h.highIff (i + 1 + n) (a + n)).mpr (v.steps n le_rfl).ge
  have hard := (h.cleanThreshold (i + 1 + n)).hardEnd h.layout.best.right
  have mid := (atEnd.square hard sq).2
  have pos := sq.1
  have before := h.inCrest v mid p.low (by omega)
  rcases before.eq_or_lt with eq|lt
  · exact False.elim (h.crestMiddle p v sq eq)
  have hit := (h.cleanThreshold (i + 1 + n)).occurs mid
  have := (h.cleanThreshold i).2.2 _ _ v.start hit lt
  omega

theorem crestLate (p : Ascent (weight e) i n) : LateWord w (crest A S e i n) := by
  have room := h.crestRoom i n
  have := h.layout.best.left.pos
  have := h.layout.best.right.pos
  refine ⟨h.crestLive p,by omega,(h.step (i + 1 + n)).hit.low h.layout.best.right,
    e 1 + (crest A S e i n).len,?_⟩
  intro t l cp d sq
  obtain ⟨a,_,rfl,len,v⟩ := h.place cp l
  have := h.crestHard p v sq
  omega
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
lemma Ascent.newEnd (p : Ascent D i n) : NewEnd D i n := by
  have := p.pos
  have u := p.low (n - 1) (by omega)
  rw [show i + 1 + (n - 1) = i + n by omega] at u
  exact ⟨p.pos,p.high,fun r l => (p.low r l).ne,u,p.seen⟩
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

theorem raiseNew (p : NewEnd (weight e) i n)
    (hi : ∀ r, r ≤ n → weight e (i + 1 + r) < weight e u) (N : ℕ) :
    ∃ b, N ≤ b ∧ weight e u ≤ weight e b ∧
      ∀ r, r ≤ n → weight e (b + 1 + r) = weight e (i + 1 + r) := by
  have room := h.crestRoom i n
  have := (h.thresholdLive u).pos
  obtain ⟨x,t,l,_,cp,hit,left,right⟩ := meet h.layout.best (h.freshLate p)
    (h.thresholdLive u) (by omega) (e (N + 1) + (crest A S e i n).len)
  have := h.inc.monotone (show 1 ≤ N + 1 by omega)
  obtain ⟨a,_,_,_,v⟩ := h.place cp (by omega)
  have aligned := h.freshAlign v hi hit (by omega) (by omega)
  have := (h.thresholdLive i).pos
  have na : N + 1 ≤ a := h.inc.le_iff_le.mp (by omega)
  refine ⟨a - 1,by omega,?_,?_⟩
  · rw [← h.highIff,show a - 1 + 1 = a by omega,← aligned]
    exact hit
  rw [show a - 1 + 1 = a by omega]
  exact v.steps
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
open F3Trace F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {a b c d k m B M L j p s f : ℤ}
variable {j' p' s' f' : ℤ}
variable {e : ℕ → ℤ} {i n q r u t x y n' q' : ℕ}
lemma untrim (cp : Tail w w b d m) (low : w (b - m) = 2) (nn : 0 ≤ k) (lt : k < m)
    (left : Tail w w (b - k) a (m - k)) (right : Tail w w (d - k) c (m - k)) :
    w (a - (m - k)) = 2 ∧ Tail w w a c (m - k) := by
  constructor
  · rw [sub_eq_add_neg,← left _ le_rfl (by omega),
      show b - k + -(m - k) = b - m by omega,low]
  apply left.flip.trans
  refine Tail.trans ?_ right
  intro j l h
  have eq := cp (j - k) (by omega) (by omega)
  rwa [show b + (j - k) = b - k + j by omega,show d + (j - k) = d - k + j by omega] at eq
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma atMostOne (v : ReturnPayment w C (e n) (e (n + 1)) j p s f B)
    (u' : ReturnPayment w C (e n') (e (n' + 1)) j' p' s' f' B)
    (late : e 0 < e n + s - 3 * p)
    (start : e n + s - 3 * p = e n' + s' - 3 * p')
    (l : f - k = e n - p + s) (r' : f' - k = e n' - p' + s')
    (before : k < m) (size : m - k ≤ C.len + s) (size' : m - k ≤ C.len + s')
    (cp : Tail w w f f' m) (low : w (f - m) = 2) : n = n' := by
  have left := v.fork.join.flip.sub size
  have right := u'.fork.join.flip.sub size'
  rw [← l] at left
  rw [← r'] at right
  have clip := v.fork.before
  obtain ⟨lo,eq⟩ := untrim cp low (by omega) before left right
  have := h.layout.start.trans (h.late 0)
  have := h.layout.actual.bp
  have same := v.endpoint.same_tail u'.endpoint h.layout.actual (by omega)
    start (by omega) lo eq
  have := v.fork.nn
  have := u'.fork.nn
  have := v.fork.bound
  have := u'.fork.bound
  rcases lt_trichotomy n n' with lt|yes|gt
  · have := h.inc.monotone (show n + 1 ≤ n' by omega)
    omega
  · exact yes
  have := h.inc.monotone (show n' + 1 ≤ n by omega)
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
end Stream
end Isolated

namespace Isolated
open F1.EventWidth F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b i n q r d k N : ℕ}
private def Witness (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (a b i : ℕ) : Prop :=
  ∃ j p s f q r, F3Trace.Window w C e a j p s f B q r ∧
    a + r = i + 3 * q ∧ ForkAt w C (e a) (e (a + 1)) (e b) (e (b + 1)) j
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
lemma conflict (v : F3Trace.Window w C e a j p s f B q r)
    (fork : ForkAt w C (e a) (e (a + 1)) (e b) (e (b + 1)) j)
    (ha : k ≤ a) (hb : k ≤ b) (bound : 3 * p ≤ k)
    (same : PastEq (weight e) a b k) : False := by
  have spell : Spells w e (weight e) := fun i l => (h.literal i l).mpr
  obtain ⟨len,match_⟩ := spell.past ha hb same
  have step := (h.spanBound (a - k) k).1
  rw [Nat.sub_add_cancel ha] at step
  have nn := fork.nn
  have copy : Tail w w (e a + j) (e b + j) (3 * p) := by
    intro t lo hi
    rw [add_assoc,add_assoc]
    by_cases late : 0 ≤ j + t
    · exact fork.common _ late (by omega)
    exact match_ _ (by omega) (by omega)
  have start := h.good.trans (h.inc.monotone (Nat.zero_le (b - k)))
  have bp := h.layout.actual.bp
  have force := h.layout.actual.force _ _ (by omega) (by omega)
    (copy.cube v.pay.witness.1 le_rfl)
  have := fork.low
  omega
lemma shortConflict (v : Witness w C e B a b i) (near : a ≤ i + d)
    (ha : k ≤ a) (hb : k ≤ b) (size : 3 * (((d : ℤ) + 1) * (2 * B)).toNat ≤ k)
    (same : PastEq (weight e) a b k) : False := by
  obtain ⟨j,p,s,f,q,r,g,rel,fork⟩ := v
  have length := (h.spanBound (a - q) q).2
  rw [Nat.sub_add_cancel g.le,g.back] at length
  have bp := h.layout.actual.bp
  have bit := g.small
  have high := mul_le_mul_of_nonneg_right (show (q : ℤ) ≤ (d : ℤ) + 1 by omega)
    (show 0 ≤ 2 * B by omega)
  exact h.conflict g fork ha hb (by omega) same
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
lemma pair (i : ℕ) : CurlingWords.Pair (weight e) (weight e i) (weight e (i + 1)) :=
  Often.pair (v.short i (by decide : 2 ≤ 4)) (i := 0) (by decide)
lemma maximum : Present (weight e) m := by
  obtain ⟨i,rfl⟩ := v.maxSeen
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
lemma beforeBoth (v : F3Trace.Window w C e n j p s f B q 1)
    (v' : F3Trace.Window w C e n' j' p' s' f' B q' 1) :
    Tail w w f f' (C.len + 1) ∧ w (f - (C.len + 1)) = 2 := by
  have lo := h.late (n - q + 1)
  have hi := h.late (n' - q' + 1)
  rw [← v.next] at lo
  rw [← v'.next] at hi
  have x := v.pay.copied.hit
  have y := v'.pay.copied.hit
  have cx := preceded h.layout.actual (flipStrong h.layout.best) h.layout.live x lo
  have cy := preceded h.layout.actual (flipStrong h.layout.best) h.layout.live y hi
  refine ⟨?_,by rwa [show f - (C.len + 1) = f - C.len - 1 by omega]⟩
  intro i l r
  by_cases last : -C.len ≤ i
  · exact x.same y i last r
  rw [show f + i = f - C.len - 1 by omega,show f' + i = f' - C.len - 1 by omega,cx,cy]

theorem partUnique (v : F3Trace.Window w C e n j p s f B q 1)
    (v' : F3Trace.Window w C e n' j' p' s' f' B q' 1)
    (st : n + 1 = u + 3 * q) (st' : n' + 1 = u + 3 * q')
    (same : weight e (second n q) = weight e (second n' q')) : n = n' := by
  obtain ⟨u1,len⟩ := h.partFacts v st
  obtain ⟨u2,len'⟩ := h.partFacts v' st'
  have k := h.unique (h.secondLt v st) (h.secondLt v' st') same u1 u2
  rw [same] at len
  obtain ⟨cp,low⟩ := h.beforeBoth v v'
  have clip : f < e n - p + s + C.len := by
    rcases v.clip with ⟨bad,_⟩|⟨_,ok⟩
    · omega
    exact ok
  have := v.pay.fork.before
  have := v.pay.fork.nn
  have := v'.pay.fork.nn
  exact h.atMostOne v.pay v'.pay v.late (by omega) (k := f - (e n - p + s))
    (by omega) (by omega) (by omega) (by omega) (by omega) cp low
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
end Stream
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
variable {α : Type*} {f : ℕ → α} {z t w u j : ℕ}
lemma ForkList.unique (r : ForkList f z t w) (h : ForkList f z u w) : t = u := by
  have := r.pos
  have := h.pos
  rcases lt_trichotomy t u with l|e|l
  · exact (r.diff (h.same _ (by omega))).elim
  · exact e
  exact (h.diff (r.same _ (by omega))).elim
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
lemma SharedEnd.flip (u : SharedEnd w A C S e v n i j) : SharedEnd w A C S e v i n j :=
  ⟨u.late,u.bound,u.two,u.one,u.post,u.pre,u.diff.symm⟩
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
lemma clip_flip (p : ClipPay w C e B q z t y) (lo : t < z) (hi : z < y) :
    TripFork w A C S y t z := by
  obtain ⟨n,j,p,s,f,d,rfl,rfl,i,rfl,r⟩ := p
  exact h.share_fork (h.clipped d r).flip lo hi

theorem first_le (p : FirstPay w C e B z t y) : t ≤ z ∧ t < y ∧ y ≠ z :=
  h.clip_le p.clip
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i n q r t u y z : ℕ}
private def LocalOnly (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (n : ℕ) :=
  ∀ j p s f q r, F3Trace.Window w C e n j p s f B q r → q = 1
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
lemma Selection.present (d : Selection w C e B k t a y) : ∃ i, weight e i = y := by
  obtain ⟨i,_,eq⟩ := d
  exact ⟨i,eq⟩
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
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b c i j m n r t u v z : ℕ}

private structure Interior (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop
    extends FirstRise w C e B M z v m where
  below : v < m

private def InteriorSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop :=
  (FirstRiseSpec w C e B M z v m) ∧
  (v < m)

lemma Interior.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) :
    Interior w C e B M z v m ↔ InteriorSpec w C e B M z v m := by
  unfold InteriorSpec
  simp only [← FirstRise.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

lemma NewEnd.copy (p : NewEnd D i n) (hi : D i ≤ D j)
    (same : ∀ r, r ≤ n → D (j + 1 + r) = D (i + 1 + r))
    (seen : Seen D j (n + 2)) : NewEnd D j n := by
  have := p.pos
  refine ⟨p.pos,?_,?_,?_,seen⟩
  · rw [same n le_rfl]
    exact p.high.trans_le hi
  · intro r l
    rw [same r l.le,same n le_rfl]
    exact p.diff r l
  have prior := same (n - 1) (by omega)
  rw [show j + 1 + (n - 1) = j + n by omega,show i + 1 + (n - 1) = i + n by omega] at prior
  rw [prior,same n le_rfl]
  exact p.rise
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma liftFresh (row : BaseRow w C e B M z m) (p : NewEnd (weight e) i n)
    (low : ∀ r, r ≤ n → weight e (i + 1 + r) < m) :
    ∃ j, NewEnd (weight e) j n ∧ weight e j = m ∧
      ∀ r, r ≤ n → weight e (j + 1 + r) = weight e (i + 1 + r) := by
  obtain ⟨u,hit⟩ := row.maxSeen
  have go (N : ℕ) := h.raiseNew p (u := u) (by rwa [hit]) N
  obtain ⟨j,_,le,same⟩ := go 0
  have eq := le_antisymm (row.top j) (hit.ge.trans le)
  refine ⟨j,p.copy ((row.top i).trans eq.ge) same ?_,eq,same⟩
  intro N
  obtain ⟨a,l,ha,d⟩ := go N
  refine ⟨a,l,?_⟩
  intro r hr
  cases r with
  | zero => exact (le_antisymm (row.top a) (hit.ge.trans ha)).trans eq.symm
  | succ r =>
    change weight e (a + (r + 1)) = weight e (j + (r + 1))
    rw [show a + (r + 1) = a + 1 + r by omega,show j + (r + 1) = j + 1 + r by omega,
      d _ (by omega),same _ (by omega)]
lemma prefixRise (d : Interior w C e B M z v m) (p : NewEnd (weight e) i n)
    (low : ∀ r, r ≤ n → weight e (i + 1 + r) < m) :
    weight e (i + 1) = z ∧ weight e (i + 2) = v := by
  obtain ⟨j,q,top,copy⟩ := h.liftFresh d.row p low
  have := d.lt
  have := d.below
  have := p.pos
  obtain ⟨a,_,a0,a1,a2⟩ := h.highTriple d.toFirstRise d.row.maximum (by omega) 0
  have s : NewEnd (weight e) a 1 :=
    ⟨by decide,show weight e (a + 2) < weight e a by omega,
      fun r l => by rw [show r = 0 by omega]; exact ne_of_lt (show weight e (a + 1) < weight e (a + 2) by omega),
      show weight e (a + 1) < weight e (a + 2) by omega,d.row.short _ (by decide)⟩
  have left (r : ℕ) (l : r ≤ n) : weight e (j + 1 + r) < weight e a := by
    rw [copy r l,a0]
    exact low r l
  have right (r : ℕ) (l : r ≤ 1) : weight e (a + 1 + r) < weight e j := by
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact lt_of_eq_of_lt a1 (by omega)
    exact lt_of_eq_of_lt a2 (by omega)
  have eq := h.sameNew q s left right
  exact ⟨(copy 0 (by omega)).symm.trans ((eq 0 (by omega) (by decide)).trans a1),
    (copy 1 (by omega)).symm.trans ((eq 1 (by omega) le_rfl).trans a2)⟩
lemma onlyValley (d : Interior w C e B M z v m)
    (p : Triple (weight e) a b c) (lo : b < c) (hi : c < a) : b = z ∧ c = v := by
  obtain ⟨i,_,i0,i1,i2⟩ := p 0
  have := d.row.top i
  have path : Ascent (weight e) i 1 := by
    refine ⟨by decide,show weight e (i + 2) < weight e i by omega,?_,d.row.short _ (by decide)⟩
    intro r l
    rw [show r = 0 by omega]
    change weight e (i + 1) < weight e (i + 2)
    omega
  have low (r : ℕ) (l : r ≤ 1) : weight e (i + 1 + r) < m := by
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact lt_of_eq_of_lt i1 (by omega)
    exact lt_of_eq_of_lt i2 (by omega)
  have := h.prefixRise d path.newEnd low
  omega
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
lemma lowFollowing (d : Interior w C e B M z v m)
    (p : CurlingWords.Pair (weight e) a b) (high : z < a) (lo : b < z) :
    ∃ y, Triple (weight e) a b y ∧ a ≤ y ∧ FirstPay w C e B z b y := by
  obtain ⟨x,i,o,l,r,g⟩ := h.pickPair p
  have tr := o.triple (i := 0) (by decide)
  change Triple _ (x 0) (x 1) (x 2) at tr
  rw [l,r] at tr
  have ne : x 2 ≠ z := by
    intro eq
    rw [eq] at tr
    exact lo.ne (h.onlyValley d tr lo high).1
  have pay := (h.afterPair d.row.toPreferred g (by omega) ne).1
  rw [r] at pay
  refine ⟨_,tr,?_,pay⟩
  by_contra! small
  exact lo.ne (h.onlyValley d tr (h.first_le pay).2.1 small).1
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b c i j k m n r t u v y z : ℕ}
private def gapDepth (B M : ℤ) := (cutoff B M).toNat + 8
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem flipUnique (p : FirstPay w C e B z a y) (q : FirstPay w C e B z b y)
    (l : a < z) (r : b < z) (hi : z < y) : a = b := by
  have eq := CurlingRotation.ForkList.unique (h.clip_flip p.clip l hi) (h.clip_flip q.clip r hi)
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := p.pay
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := q.pay
  exact (h.count_eq _ _).mp eq
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b c i j k m n r t u v y z : ℕ}
private def reach (B M : ℤ) := 16 * gapDepth B M + 128

private structure Spaced (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop
    extends Interior w C e B M z v m where
  fixed : Settled (weight e) (reach B M)
  near : ∀ i, ∃ n, n < gapDepth B M ∧ weight e (i + n) = m

private def SpacedSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop :=
  (InteriorSpec w C e B M z v m) ∧
  (Settled (weight e) (reach B M)) ∧
  (∀ i, ∃ n, n < gapDepth B M ∧ weight e (i + n) = m)

lemma Spaced.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) :
    Spaced w C e B M z v m ↔ SpacedSpec w C e B M z v m := by
  unfold SpacedSpec
  simp only [← Interior.iff_spec]
  exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩,
    fun ⟨h1,h2,h3⟩ => ⟨h1,h2,h3⟩⟩

lemma leastIndex (p : ℕ → Prop) (d : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, j < i → ¬ p j := by
  classical
  exact ⟨Nat.find d,Nat.find_spec d,fun _ h => Nat.find_min d h⟩
namespace Spaced
variable (d : Spaced w C e B M z v m)
include d
lemma seen (i : ℕ) (len : n ≤ 16 * gapDepth B M + 128) : Seen (weight e) i n :=
  d.fixed.short i len
lemma firstAfter (p : ℕ → Prop) (hit : p m) (i : ℕ) :
    ∃ n, n < gapDepth B M ∧ p (weight e (i + n)) ∧ ∀ r, r < n → ¬ p (weight e (i + r)) := by
  obtain ⟨k,l,top⟩ := d.near i
  obtain ⟨n,yes,no⟩ := leastIndex (fun j => p (weight e (i + j))) ⟨k,by rwa [top]⟩
  have le : n ≤ k := le_of_not_gt fun lt => no k lt (by rwa [top])
  exact ⟨n,by omega,yes,no⟩
end Spaced
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C E H : Marker} {R S : Row} {B M L N : ℤ}
variable {e : ℕ → ℤ} {D : ℕ → ℕ} {a b i j k n u t v z : ℕ}

private structure Flag (D : ℕ → ℕ) (z v u : ℕ) : Prop where
  lt : z < v
  high : v < D u
  first : D (u + 1) = z
  last : D (u + 2) = v
  seen : Seen D u 3

private structure SpanTo (D : ℕ → ℕ) (z v t i k : ℕ) : Prop where
  pos : 0 < k
  start : v < D i
  first : D (i + 1) = v
  low : ∀ r, r < k → D (i + 1 + r) ≤ v
  high : v < t
  last : D (i + 1 + k) = t
  left : D (i + 1 + k + 1) = z
  right : D (i + 1 + k + 2) = v
  seen : Seen D i (k + 2 + 2)
lemma Flag.ascent (p : Flag D z v u) : Ascent D u 1 := by
  refine ⟨by decide,lt_of_eq_of_lt p.last p.high,?_,p.seen⟩
  intro r l
  rw [show r = 0 by omega]
  change D (u + 1) < D (u + 2)
  rw [p.first,p.last]
  exact p.lt
lemma endingLate (h : LateWord w H) (live : E.recurs w) (le : H.len ≤ E.len)
    (final_ : H.ends w E.stop)
    (fits : ∀ t x, N ≤ t → E.ends w t → H.ends w x → x < t → x ≤ t - E.len) :
    OnlyAtEnd w H E N := by
  obtain ⟨K,hard⟩ := h.hard
  have last (t : ℤ) (p : E.ends w t) : H.ends w t := final_.transfer p le
  refine ⟨⟨live,h.pos.trans_le le,?_,max K N,?_⟩,last,fits⟩
  · have eq := final_ (-1) (by have := h.pos; omega) (by omega)
    rw [← sub_eq_add_neg,← sub_eq_add_neg,h.low] at eq
    exact eq.symm
  intro t l p d sq
  have hit := last t p
  have prior := hit.transfer sq.tail.flip (hard _ (by omega) hit d sq)
  have := sq.1
  have := fits t _ (by omega) p prior (by omega)
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma spanLive (p : Seen (weight e) i (n + 2)) : (crest A S e i n).recurs w := by
  have seen := h.printedLive p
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
lemma flagBlock (p : Flag (weight e) z v u) (l : weight e (b + 1) = z)
    (r : weight e (b + 2) = v) :
    e (u + 3) - e (u + 1) = e (b + 3) - e (b + 1) ∧
      Tail w w (e (u + 3)) (e (b + 3)) (e (u + 3) - e (u + 1)) := by
  have left := p.first.trans l.symm
  have right := p.last.trans r.symm
  have a1 := ((h.literal _ _).mpr left).1
  have a2 := ((h.literal _ _).mpr right).1
  change e (u + 2) - e (u + 1) = e (b + 2) - e (b + 1) at a1
  change e (u + 3) - e (u + 2) = e (b + 3) - e (b + 2) at a2
  refine ⟨by omega,?_⟩
  have pair := h.printedCopy (i := u + 1) (j := b + 1) (n := 2) (by
    intro k hk
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · exact left
    exact right)
  change Tail w w (e (u + 3)) (e (b + 3)) (e (u + 3) - e (u + 1) + C.len) at pair
  exact pair.sub (by have := h.layout.best.right.pos; omega)
lemma flagEnd (p : Flag (weight e) z v u) (d : SpanTo (weight e) z v t i k)
    (le : weight e u ≤ t) :
    (crest A S e u 1).len ≤ (crest A S e i (k + 2)).len ∧
    (crest A S e u 1).ends w (crest A S e i (k + 2)).stop := by
  let b := i + 1 + k
  have hi : weight e u ≤ weight e b := le.trans d.last.ge
  have cp := (h.highIff u b).mpr hi
  have room := h.thresholdRoom (i := i + 1) (n := k) hi
  change e (u + 1) - (e u + S.span) + A.len ≤ e (i + 1 + (k + 1)) - e (i + 1) + C.len at room
  rw [show i + 1 + (k + 1) = b + 1 by unfold b; omega] at room
  have left := h.crestSpan i (k + 2)
  change e (i + 1 + (k + 2) + 1) - e (i + 1) + C.len ≤ e (i + 1 + (k + 2) + 1) -
    (e i + S.span) + A.len at left
  rw [show i + 1 + (k + 2) + 1 = b + 3 by unfold b; omega] at left
  obtain ⟨len,tail⟩ := h.flagBlock p (b := b) d.left d.right
  change e (u + 3) - (e u + S.span) + A.len ≤ e (i + 1 + (k + 2) + 1) - (e i + S.span) +
    A.len ∧ Tail w w (e (u + 3)) (e (i + 1 + (k + 2) + 1)) (e (u + 3) - (e u + S.span) + A.len)
  rw [show i + 1 + (k + 2) + 1 = b + 3 by unfold b; omega]
  refine ⟨by omega,?_⟩
  change Tail w w (e (u + 1)) (e (b + 1)) (e (u + 1) - (e u + S.span) + A.len) at cp
  intro j lo up
  by_cases right : e (u + 1) ≤ e (u + 3) + j
  · exact tail j (by omega) up
  have eq := cp (e (u + 3) - e (u + 1) + j) (by omega) (by omega)
  rwa [show e (u + 1) + (e (u + 3) - e (u + 1) + j) = e (u + 3) + j by omega,
    show e (b + 1) + (e (u + 3) - e (u + 1) + j) = e (b + 3) + j by omega] at eq
end Stream
end Isolated

namespace Isolated
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L t x : ℤ}
variable {e : ℕ → ℤ} {a b c i j k n r u v y z : ℕ}
private def flagLimit (A : Marker) (S : Row) (e : ℕ → ℤ) (u i k : ℕ) :=
  e 1 + (crest A S e u 1).len + (crest A S e i (k + 2)).len
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma placedHigh (g : Placed w A S e i n a) (pos : 0 < a) :
    weight e i ≤ weight e (a - 1) := by
  rw [← h.highIff,show a - 1 + 1 = a by omega]
  exact g.start
lemma noEarlierFlag (p : Flag (weight e) z v u) (d : SpanTo (weight e) z v y i k)
    (g : Placed w A S e i (k + 2) a) (pa : 0 < a)
    (f : Placed w A S e u 1 b) (pb : 0 < b) (lt : b + 2 < a + (k + 2) + 1) :
    b + 2 < a := by
  have ha := d.start.trans_le (h.placedHigh g pa)
  have hb := p.high.trans_le (h.placedHigh f pb)
  have f0 : weight e b = z := (f.steps 0 (by decide)).trans p.first
  have f1 : weight e (b + 1) = v := (f.steps 1 le_rfl).trans p.last
  have g0 : weight e a = v := (g.steps 0 (by omega)).trans d.first
  have := p.lt
  by_contra! bad
  by_cases low : b < a
  · rcases show a - 1 = b ∨ a - 1 = b + 1 by omega with eq|eq
    · rw [eq] at ha
      omega
    rw [eq] at ha
    omega
  by_cases same : b = a
  · subst b
    omega
  have prior := g.steps (b - 1 - a) (by omega)
  rw [show a + (b - 1 - a) = b - 1 by omega] at prior
  have bound := d.low (b - 1 - a) (by omega)
  omega

theorem terminalFlag (p : Flag (weight e) z v u) (d : SpanTo (weight e) z v y i k)
    (le : weight e u ≤ y) :
    OnlyAtEnd w (crest A S e u 1) (crest A S e i (k + 2)) (flagLimit A S e u i k) := by
  obtain ⟨room,last⟩ := h.flagEnd p d le
  have flag := h.crestLate p.ascent
  apply endingLate flag (h.spanLive d.seen) room last
  intro t x l cp f lt
  by_contra! bad
  unfold flagLimit at l
  have := flag.pos
  obtain ⟨a,pa,ea,left,g⟩ := h.place cp (by omega)
  obtain ⟨b,pb,eb,_,h'⟩ := h.place f (by omega)
  change e (b + 2) = x at eb
  have early := h.noEarlierFlag p d g pa h' pb (h.inc.lt_iff_lt.mp (by omega))
  have before := h.inc early
  have : e (b+1+1) = e (b+2) := rfl
  have clean := (h.cleanThreshold i).2.2 _ _ g.start (h.step (b + 1)).hit before
  omega
lemma placedLow (d : SpanTo (weight e) z v y i k)
    (g : Placed w A S e i (k + 2) a) (pa : 0 < a)
    (q : SpanTo (weight e) z v c j n) (f : Placed w A S e j (n + 2) b)
    (end_ : a + (k + 2) + 1 = b + (n + 2) + 1) : a ≤ b := by
  by_contra! bad
  have hi := d.start.trans_le (h.placedHigh g pa)
  have eq := f.steps (a - 1 - b) (by omega)
  rw [show b + (a - 1 - b) = a - 1 by omega] at eq
  have := q.low (a - 1 - b) (by omega)
  omega

theorem sameSpan (p : Flag (weight e) z v u) (d : SpanTo (weight e) z v y i k)
    (q : SpanTo (weight e) z v c j n) (l : weight e u ≤ y) (r : weight e u ≤ c) :
    k = n ∧ y = c ∧ ∀ b, b < k → weight e (i + 1 + b) = weight e (j + 1 + b) := by
  obtain ⟨t,lt,rt,cp,f⟩ := OnlyAtEnd.join h.layout.best (h.terminalFlag p d l)
    (h.terminalFlag p q r) (h.crestRoom _ _)
  have := (h.crestLate p.ascent).pos
  unfold flagLimit at lt rt
  obtain ⟨a,pa,ea,_,g⟩ := h.place cp (by omega)
  obtain ⟨b,pb,eb,_,h'⟩ := h.place f (by omega)
  have end_ := h.inc.injective (ea.trans eb.symm)
  have eq := le_antisymm (h.placedLow d g pa q h' end_) (h.placedLow q h' pb d g end_.symm)
  have size : k = n := by omega
  subst n
  subst b
  have same (r : ℕ) (hr : r ≤ k) :
      weight e (i + 1 + r) = weight e (j + 1 + r) :=
    (g.steps r (by omega)).symm.trans (h'.steps r (by omega))
  exact ⟨rfl,d.last.symm.trans ((same k le_rfl).trans q.last),fun b l => same b l.le⟩
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x y : ℕ → ℕ} {a b i k m n q r u v z : ℕ}

private structure Across (x : ℕ → ℕ) (v n : ℕ) : Prop where
  size : 2 ≤ n
  start : v < x 0
  first : x 1 = v
  low : ∀ r, 0 < r → r < n → x r ≤ v
  high : v < x n
lemma Across.copy (d : Across x v n) (eq : ∀ i, i < n + 1 → y i = x i) : Across y v n := by
  have := d.size
  exact ⟨d.size,by rw [eq 0 (by omega)]; exact d.start,(eq 1 (by omega)).trans d.first,
    fun i l r => le_of_eq_of_le (eq _ (by omega)) (d.low _ l r),
    by rw [eq n (by omega)]; exact d.high⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma shortGap (d : Interior w C e B M z v m)
    (g : Chosen w C e B x a 3) (mid : x 1 = v) (high : v < x 2)
    (pay : F3Trace.Window w C e (a + 3) j p s f B 2 1) : False := by
  have := pay.fits
  have hi := h.after pay (by decide)
  rw [show a + 3 - 2 + 1 = a + 2 by omega,show a + 3 + 1 - 3 * 2 = a - 2 by omega] at hi
  have prev := h.trail pay (i := a - 1) (by omega) (by omega)
  have cmp := h.trail pay (i := a) (by omega) (by omega)
  rw [show a - 1 + 2 = a + 1 by omega,g.text 1 (by decide),mid] at prev
  have tr := d.row.triple (a - 2)
  rw [show a - 2 + 1 = a - 1 by omega,show a - 2 + 2 = a by omega,prev,cmp] at tr
  have up : v < weight e (a + 2) := by rw [g.text 2 (by decide)]; exact high
  exact d.lt.ne' (h.onlyValley d tr up hi).1
lemma afterGap (d : Interior w C e B M z v m) (g : Chosen w C e B x a (n + 1))
    (gap : Across x v n) : x (n + 1) = z := by
  have sz := gap.size
  have end_ := gap.high
  have prior := gap.low (n - 1) (by omega) (by omega)
  have := d.lt
  refine h.localBase d.row.toPreferred g ?_ (by
    rw [show n + 1 - 2 = n - 1 by omega,show n + 1 - 1 = n by omega]
    omega) (by rw [show n + 1 - 1 = n by omega]; omega)
  intro j p s f q r pay
  have := pay.pos
  by_contra ne
  have test := h.chosenTest g pay (by omega)
  have := test.tag
  have := test.fits
  by_cases tiny : n = 2
  · subst n
    have two : q = 2 := by omega
    have one : r = 1 := by omega
    subst q
    subst r
    exact h.shortGap d g gap.first gap.high pay
  have cp := test.copies (n - q) (by omega) (by omega)
  rw [show n - q + q = n by omega] at cp
  have low := gap.low (n - q) (by omega) (by omega)
  omega
lemma afterGapZ (d : Interior w C e B M z v m) (g : Chosen w C e B x a (n + 2))
    (gap : Across x v n) (last : x (n + 1) = z) : x (n + 2) = v := by
  have sz := gap.size
  have end_ := gap.high
  have := d.lt
  refine h.nextUp d.toFirstRise g ?_ (by omega) (by rw [show n + 2 - 2 = n by omega]; omega)
    (by rwa [show n + 2 - 1 = n + 1 by omega])
  intro j p s f q r pay
  have := pay.pos
  by_contra ne
  have test := h.chosenTest g pay (by omega)
  have := test.tag
  have := test.fits
  by_cases full : n = q
  · subst q
    have cp := test.copies 1 (by omega) (by omega)
    rw [gap.first,show 1 + n = n + 1 by omega,last] at cp
    omega
  have cp := test.copies (n - q) (by omega) (by omega)
  rw [show n - q + q = n by omega] at cp
  have low := gap.low (n - q) (by omega) (by omega)
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {D x : ℕ → ℕ} {a b i j k m n t u v y z : ℕ}
private def GapSeen (D : ℕ → ℕ) (v t k : ℕ) :=
  ∃ x, Often D x (k + 1 + 1) ∧ Across x v (k + 1) ∧ x (k + 1) = t
lemma GapSeen.first (d : GapSeen D v t k) :
    ∃ a, v < a ∧ CurlingWords.Pair D a v := by
  obtain ⟨x,o,p,_⟩ := d
  have := p.size
  have pair := o.pair (i := 0) (by omega)
  change CurlingWords.Pair _ (x 0) (x 1) at pair
  rw [p.first] at pair
  exact ⟨_,p.start,pair⟩
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma flagOf (d : FirstRise w C e B M z v m)
    (p : Present (weight e) t) (gt : v < t) :
    ∃ u, Flag (weight e) z v u ∧ weight e u = t := by
  obtain ⟨u,_,hit,l,r⟩ := h.highTriple d p (d.lt.trans gt) 0
  exact ⟨u,⟨d.lt,by omega,l,r,d.row.short _ (by decide)⟩,hit⟩

theorem spanOf (d : Interior w C e B M z v m) (p : GapSeen (weight e) v t k) :
    ∃ i, SpanTo (weight e) z v t i k := by
  obtain ⟨x,o,u,hit⟩ := p
  have := u.size
  obtain ⟨y,word,copy,least⟩ := o.walk h.finite (price w C e B) (k := k + 2 + 2) (by omega)
  have gap := u.copy copy
  obtain ⟨_,_,g⟩ := h.chooseWord (word.shortenWord (k := k + 1 + 1 + 1) (by omega))
    (least _ le_rfl (by omega)) 0
  have left := h.afterGap d g gap
  obtain ⟨_,_,g'⟩ := h.chooseWord word (least (k + 1 + 2) (by omega) (by omega)) 0
  have right := h.afterGapZ d g' gap left
  obtain ⟨i,_,text⟩ := word 0
  have last := (copy (k + 1) (by omega)).trans hit
  have start : v < weight e i := lt_of_lt_of_eq gap.start (text 0 (by omega)).symm
  refine ⟨i,by omega,start,(text 1 (by omega)).trans gap.first,?_,
    lt_of_lt_of_eq gap.high last,?_,?_,?_,word.change (fun r hr => (text r hr).symm)⟩
  · intro r l
    rw [show i + 1 + r = i + (r + 1) by omega,text _ (by omega)]
    exact gap.low _ (by omega) (by omega)
  · rw [show i + 1 + k = i + (k + 1) by omega,text _ (by omega),last]
  · rw [show i + 1 + k + 1 = i + (k + 1 + 1) by omega,text _ (by omega),left]
  rw [show i + 1 + k + 2 = i + (k + 1 + 2) by omega,text _ (by omega),right]

theorem commonGap (d : Interior w C e B M z v m)
    (p : GapSeen (weight e) v t k) (q : GapSeen (weight e) v y n) :
    k = n ∧ t = y := by
  obtain ⟨i,g⟩ := h.spanOf d p
  obtain ⟨j,f⟩ := h.spanOf d q
  have live : Present (weight e) (min t y) := by
    rcases le_total t y with l|r
    · rw [min_eq_left l,← g.last]
      exact d.row.present _
    rw [min_eq_right r,← f.last]
    exact d.row.present _
  obtain ⟨u,flag,eq⟩ := h.flagOf d.toFirstRise live (lt_min g.high f.high)
  obtain ⟨one,two,_⟩ := h.sameSpan flag g f (by rw [eq]; exact min_le_left _ _)
    (by rw [eq]; exact min_le_right _ _)
  exact ⟨one,two⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n q r t u v y z : ℕ}
lemma Chosen.bigSlot (g : Chosen w C e B x i n) (long : 2 ≤ q) (fit : q ≤ n)
    (cmp : x (n - q) = a) (next : x (n - q + 1) = b) :
    Slot e (i + n) q 1 1 a b := by
  refine ⟨rfl,?_,?_⟩
  · rw [show i + n - q = i + (n - q) by omega,g.text _ (by omega),cmp]
  have eq : slotIndex (i + n) q 1 = i + (n - q + 1) := by
    simp only [slotIndex,second,if_neg (show q ≠ 1 by omega),if_neg (by decide : 1 ≠ 0)]
    omega
  rw [eq,g.text _ (by omega),next]
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma selectHigher (sel : Selection w C e B 1 a b t) : a < t := by
  obtain ⟨i,d,rfl⟩ := sel
  obtain ⟨_,_,_,_,_,pay,rfl,_⟩ := d.hit
  exact h.higher pay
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

theorem fiveUp (d : FirstRise w C e B M z v m)
    (p : Triple (weight e) a v z) (gt : z < a) :
    ∃ x, Often (weight e) x 6 ∧ x 0 = a ∧ x 1 = v ∧ x 2 = z ∧ x 3 = v ∧ x 4 = z ∧
      Selection w C e B 1 v z (x 5) := by
  obtain ⟨x,o,c,least⟩ := (threeOften p).walk h.finite (price w C e B) (k := 6) (by decide)
  have h0 : x 0 = a := c 0 (by decide)
  have h1 : x 1 = v := c 1 (by decide)
  have h2 : x 2 = z := c 2 (by decide)
  have := d.lt
  obtain ⟨_,_,g3⟩ := h.chooseWord (o.shortenWord (k := 4) (by decide)) (least 3 le_rfl (by decide)) 0
  have h3 := h.nextUp d g3 (h.threeLocal g3 (by omega)) (by decide)
    (show z < x 1 by omega) h2
  obtain ⟨_,_,g4⟩ := h.chooseWord (o.shortenWord (k := 5) (by decide)) (least 4 (by decide) (by decide)) 0
  have h4 := h.localBase d.row.toPreferred g4 (h.fourLocal g4 (by omega))
    (show x 2 ≠ x 3 by omega) (show z < x 3 by omega)
  obtain ⟨i,_,g⟩ := h.chooseWord o (least 5 (by decide) (by decide)) 0
  have ne : x 5 ≠ z := by
    rw [← h4]
    exact h.wordDouble g (by decide) (show x 4 ≤ x 3 by omega)
  have diff : x 5 ≠ v := by
    intro eq
    have bad := h.wordOrder o 0 2 (by decide) le_rfl (by
      intro r lo hi
      rcases show r = 1 ∨ r = 2 ∨ r = 3 by omega with rfl|rfl|rfl
      · exact h1.trans h3.symm
      · exact h2.trans h4.symm
      exact h3.trans eq.symm)
    change x 0 < x 2 at bad
    omega
  refine ⟨x,o,h0,h1,h2,h3,h4,Or.resolve_left (h.byOther d.row.toPreferred g ne d.pick ?_) diff⟩
  intro j p s f q r pay
  by_cases one : q = 1
  · subst q
    rcases pay.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have bad : x 3 = x 4 := (h.localFull g pay).2.1
      omega
    exact Or.inl (g.oneSlot (by decide) h4)
  have := pay.pos
  obtain ⟨rfl,rfl⟩ := h.fiveLong g (by omega) (by omega) pay (by omega)
  exact Or.inr (g.bigSlot (by decide) (by decide) h3 h4)
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n t u v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma forcedGap (d : Interior w C e B M z v m)
    (p : CurlingWords.Pair (weight e) a v) (gt : v < a) :
    ∃ x, Often (weight e) x 6 ∧ x 3 = v ∧ x 4 = z ∧
      Selection w C e B 1 v z (x 5) ∧ GapSeen (weight e) v (x 5) 4 := by
  obtain ⟨x,o,a0,a1,a2,a3,a4,sel⟩ := h.fiveUp d.toFirstRise
    (h.abovePair d.row.toPreferred p gt.ne' d.lt) (d.lt.trans gt)
  refine ⟨x,o,a3,a4,sel,x,o,⟨by decide,lt_of_lt_of_eq gt a0.symm,a1,?_,h.selectHigher sel⟩,rfl⟩
  intro r lo hi
  have := d.lt
  rcases show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega with rfl|rfl|rfl|rfl
  all_goals omega

theorem gapFour (d : Interior w C e B M z v m) (p : GapSeen (weight e) v t k) :
    k = 4 ∧ Selection w C e B 1 v z t ∧ Triple (weight e) v z t := by
  obtain ⟨a,gt,pair⟩ := p.first
  obtain ⟨x,o,l,r,sel,q⟩ := h.forcedGap d pair gt
  obtain ⟨size,last⟩ := h.commonGap d p q
  have tr := o.triple (i := 3) (by decide)
  change Triple _ (x 3) (x 4) (x 5) at tr
  rw [l,r] at tr
  rw [last]
  exact ⟨size,sel,tr⟩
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
lemma lateHigher (d : LateSplit w C e a b) : a < b := by
  obtain ⟨_,_,_,rfl,rfl,g,lt⟩ := d
  exact h.clippedHigher g lt
lemma latePrice (d : LateSplit w C e a b) : price w C e B a < price w C e B b := by
  obtain ⟨_,_,_,rfl,rfl,g,_⟩ := d
  exact h.forkPrice g
lemma lateAt (l : LateSplit w C e (weight e i) (weight e n))
    (g : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j) :
    e (i + 1) < e i + j + C.len := by
  obtain ⟨b,a,_,hb,ha,d,lt⟩ := l
  have eq := F3Trace.forkUnique (h.moveFork d ha hb) g
  have := ((h.literal _ _).mpr hb).1
  omega
lemma extendLate (l : LateSplit w C e a b) (r' : LateSplit w C e b c) :
    LateSplit w C e a c := by
  obtain ⟨i,u,j,rfl,rfl,g,lt⟩ := l
  obtain ⟨v,n,k,eq,rfl,d,late⟩ := r'
  have cp := h.moveFork d (x := n) (y := u) rfl eq
  have := ((h.literal _ _).mpr eq).1
  have low := h.clippedHigher g lt
  obtain ⟨_,after,room,_⟩ := h.layout.split g.right g.left (h.late i) (h.late u)
    (h.less low) g.common.flip
  have before : j < k := by omega
  refine ⟨i,n,j,rfl,rfl,?_,lt⟩
  refine ⟨h.step n,h.step i,g.nn,by have := cp.bound; omega,g.before,?_,?_,g.low⟩
  · intro t l r
    exact (cp.common _ l (r.trans before)).trans (g.common _ l r)
  exact (cp.common _ g.nn before).trans g.high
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
lemma selectApart (sel : Selection w C e B 0 a b y) (l : LateSplit w C e a y) : False := by
  obtain ⟨i,g,rfl⟩ := sel
  obtain ⟨_,_,_,_,_,win,rfl,_⟩ := g.hit
  exact h.fullApart l win
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i k m n t u v y z : ℕ}

/- Restricting the labels above the first rise -/

private structure SoleHigh (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop
    extends Spaced w C e B M z v m where
  above : ∀ i, v < weight e i → weight e i = m

private def SoleHighSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop :=
  (SpacedSpec w C e B M z v m) ∧
  (∀ i, v < weight e i → weight e i = m)

lemma SoleHigh.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) :
    SoleHigh w C e B M z v m ↔ SoleHighSpec w C e B M z v m := by
  unfold SoleHighSpec
  simp only [← Spaced.iff_spec]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

lemma SoleHigh.only (d : SoleHigh w C e B M z v m) (p : Present (weight e) a)
    (lt : v < a) : a = m := by
  obtain ⟨i,_,hit⟩ := p 0
  exact hit.symm.trans (d.above i (by omega))
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma dearJump (d : FirstRise w C e B M z v m) (pay : FirstPay w C e B z t y)
    (l : t < z) : price w C e B v < price w C e B y := by
  by_contra! le
  obtain ⟨n,j,_,_,_,win,cmp,rfl,i,base,fork⟩ := pay.pay
  have last := h.in_last d.pay fork base le
  have late : LateSplit w C e (weight e i) (weight e n) := ⟨i,n,j,rfl,rfl,fork,last⟩
  have := h.lateFloor late fork win
  omega
lemma noLowRise (d : Interior w C e B M z v m) (p : CurlingWords.Pair (weight e) a b)
    (lt : a < b) (lo : b < z) : False := by
  obtain ⟨i,_,i0,i1,i2⟩ := h.increasingPair d.row.toPreferred p lt 0
  have := d.lt.trans d.below
  have low (r : ℕ) (l : r < 2) : weight e (i + r) < weight e (i + 2) := by
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact lt_of_eq_of_lt i0 (by omega)
    exact lt_of_eq_of_lt i1 (by omega)
  obtain ⟨u,top⟩ := d.row.maxSeen
  obtain ⟨j,high,copy⟩ := h.afterLarge (d.row.short i (by decide)) low (Or.inr ⟨u,by omega⟩)
  have left : weight e (j + 1) = a := (copy 0 (by decide)).trans i0
  have right : weight e (j + 2) = b := (copy 1 (by decide)).trans i1
  have tr := d.row.triple j
  rw [left,right] at tr
  exact (lt.trans lo).ne (h.onlyValley d tr lt (by omega)).1
lemma lowToMiddle (d : Interior w C e B M z v m)
    (p : CurlingWords.Pair (weight e) a b) (lo : a < z)
    (hi : z < b) (small : b < v) : False := by
  obtain ⟨i,_,i0,i1,i2,i3⟩ := h.aboveFour d.toFirstRise p (lo.trans hi).ne hi lo.ne 0
  have low (r : ℕ) (l : r < 3) : weight e (i + r) < weight e (i + 3) := by
    rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl|rfl|rfl
    · exact lt_of_eq_of_lt i0 (by omega)
    · exact lt_of_eq_of_lt i1 (by omega)
    exact lt_of_eq_of_lt i2 (by omega)
  obtain ⟨u,top⟩ := d.row.maxSeen
  have := d.below
  obtain ⟨j,high,copy⟩ := h.afterLarge (d.row.short i (by decide)) low (Or.inr ⟨u,by omega⟩)
  have left : weight e (j + 1) = a := (copy 0 (by decide)).trans i0
  have right : weight e (j + 2) = b := (copy 1 (by decide)).trans i1
  have tr := d.row.triple j
  rw [left,right] at tr
  exact lo.ne (h.onlyValley d tr (lo.trans hi) (by omega)).1
lemma lowExit (d : SoleHigh w C e B M z v m) (p : CurlingWords.Pair (weight e) a t)
    (high : z < a) (low : t < z) : Triple (weight e) a t m ∧ FirstPay w C e B z t m := by
  obtain ⟨b,tr,le,pay⟩ := h.lowFollowing d.toInterior p high low
  have lt : v < b := by
    rcases lt_trichotomy b v with l|eq|g
    · exact False.elim (h.lowToMiddle d.toInterior (a := t) (b := b)
        ((threeOften tr).pair (i := 1) (by decide))
        low (high.trans_le le) l)
    · have := h.dearJump d.toFirstRise pay low
      rw [eq] at this
      exact (lt_irrefl _ this).elim
    exact g
  have same := d.only (a := b) ((threeOften tr).present (i := 2) (by decide)) lt
  rw [same] at tr pay
  exact ⟨tr,pay⟩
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
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingLaps CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {g o x u : ℕ → ℕ} {a b i k m n q r t y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

/- Excluding a preferred return of maximal length -/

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
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L j l u f : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b k m n p q r s t z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma clippedBelow (row : BaseRow w C e B M z m)
    (g : Chosen w C e B x a n) (big : 2 ≤ q)
    (win : F3Trace.Window w C e (a + n) j l u f B q 1) :
    x (n - q) ≠ m ∧ x (n - q + 1) ≠ m := by
  have := g.fit _ _ _ _ _ _ win
  have one := (h.higher win).trans_le (row.top _)
  have two := (h.after win big).trans_le (row.top _)
  rw [show a + n - q = a + (n - q) by omega,g.text _ (by omega)] at one
  rw [show a + n - q + 1 = a + (n - q + 1) by omega,g.text _ (by omega)] at two
  exact ⟨one.ne,two.ne⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {i j k l m n t v z : ℕ}

/- The two switch preferences coincide -/

lemma Spaced.shortSkip (d : Spaced w C e B M z v m)
    (s : Skipped (weight e) m i n) : Seen (weight e) i (n + 1) := by
  obtain ⟨r,len,top⟩ := d.near i
  have le : n ≤ r := le_of_not_gt fun lt => (s.first r lt).ne top
  exact d.seen _ (by omega)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem sameBack (d : Spaced w C e B M z v m)
    (p : Skipped (weight e) m i n) (q : Skipped (weight e) m j k)
    (left : l ≤ n) (right : l ≤ k) :
    weight e (i + (n - l)) = weight e (j + (k - l)) := by
  obtain ⟨u,eq⟩ := d.row.maxSeen
  have a := d.shortSkip p
  have b := d.shortSkip q
  rw [← eq] at p q
  rcases le_total k n with le|le
  · have cp := h.chain p q a b le (k - l) (by omega)
    rwa [show n - k + (k - l) = n - l by omega] at cp
  have cp := h.chain q p b a le (n - l) (by omega)
  rw [show k - n + (n - l) = k - l by omega] at cp
  exact cp.symm
lemma shortVZ (d : Interior w C e B M z v m) (i : ℕ)
    (a : weight e i = m) (b : weight e (i + 1) = v) (c : weight e (i + 2) = z)
    (end_ : weight e (i + 3) = m) : False := by
  have gap : GapSeen (weight e) v m 2 := by
    refine ⟨fun j => weight e (i + j),d.row.short i (by decide),⟨by decide,
      lt_of_lt_of_eq d.below a.symm,b,?_,lt_of_lt_of_eq d.below end_.symm⟩,end_⟩
    intro r lo hi
    rcases show r = 1 ∨ r = 2 by omega with rfl|rfl
    · exact b.le
    exact c.le.trans d.lt.le
  have := (h.gapFour d gap).1
  omega
lemma skippedVZ (d : Interior w C e B M z v m)
    (p : Triple (weight e) v z m) :
    ∃ i, Skipped (weight e) m i 2 ∧ weight e i = v ∧ weight e (i + 1) = z := by
  obtain ⟨i,_,a,b,c⟩ := p 0
  refine ⟨i,⟨?_,c.ge,?_⟩,a,b⟩
  · intro r l
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
    · exact lt_of_eq_of_lt a d.below
    exact lt_of_eq_of_lt b (d.lt.trans d.below)
  intro j high cp
  exact h.shortVZ d j (le_antisymm (d.row.top j) high) ((cp 0 (by decide)).trans a)
    ((cp 1 (by decide)).trans b) ((cp 2 (by decide)).trans c)
lemma belowVZ (d : Spaced w C e B M z v m)
    (p : Triple (weight e) v z m) (s : Skipped (weight e) m i n)
    (low : weight e i < z) (small : ∀ j, j < n → weight e (i + j) ≤ z) : False := by
  obtain ⟨k,q,start,next⟩ := h.skippedVZ d.toInterior p
  have := d.lt
  have := d.below
  rcases lt_or_ge n 2 with short|long
  · rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
    · have bad : m ≤ weight e i := s.last
      omega
    have eq : weight e i = weight e (k + 1) := h.sameBack d s q (l := 1) le_rfl (by decide)
    omega
  have eq : weight e (i + (n - 2)) = weight e k := h.sameBack d s q long le_rfl
  have := small (n - 2) (by omega)
  omega
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {i m n q r t u v z : ℕ}

private structure Ladder (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop
    extends SoleHigh w C e B M z v m where
  last : LateSplit w C e v m
  alphabet : ∀ i, weight e i = z ∨ weight e i = v ∨ weight e i = m
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma ladderFork (d : Ladder w C e B M z v m)
    (fo : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j) :
    LateSplit w C e (weight e i) (weight e n) := by
  have less := h.forkPrice fo
  have first := h.latePrice d.pick.late
  have last := h.latePrice d.last
  have ne := d.row.least _ _ _ fo
  rcases d.alphabet i with l|l|l
  · rw [l]
    rcases (d.alphabet n).resolve_left ne with r|r
    · rw [r]
      exact d.pick.late
    rw [r]
    exact h.extendLate d.pick.late d.last
  · rw [l] at less ⊢
    rcases (d.alphabet n).resolve_left ne with r|r
    · rw [r] at less
      omega
    rw [r]
    exact d.last
  rw [l] at less
  rcases (d.alphabet n).resolve_left ne with r|r
  · rw [r] at less
    omega
  rw [r] at less
  omega
lemma ladderClip (d : Ladder w C e B M z v m)
    (fo : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)
    (win : F3Trace.Window w C e n j p s f B q r) :
    r = 1 ∧ weight e (n - q) = weight e i := by
  rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact False.elim (h.fullApart (h.ladderFork d win.fork) win)
  have data : ClipPay w C e B q (weight e i) (weight e (n - q)) (weight e n) :=
    ⟨n,j,p,s,f,win,rfl,rfl,i,rfl,fo⟩
  exact ⟨rfl,le_antisymm (h.clip_le data).1 (h.lateFloor (h.ladderFork d fo) fo win)⟩
lemma noZZ (d : Ladder w C e B M z v m) (pos : 0 < i)
    (l : weight e i = z) : weight e (i + 1) ≠ z := by
  intro r
  have bad := h.ordered (i - 1) 1 (by decide) (by
    intro k lk uk
    rw [show k = 1 by omega,show i - 1 + 1 = i by omega,l,r])
  rw [show i - 1 + 1 = i by omega,l] at bad
  have := d.alphabet (i - 1)
  have := d.lt
  have := d.below
  omega
lemma ladderPrimary (d : Ladder w C e B M z v m)
    (win : F3Trace.Window w C e n j p s f B q 1)
    (base : weight e (n - q) = z) (prev : weight e (n - 1) ≠ z) :
    weight e (second n q) = v := by
  have := win.pos
  have := win.fits
  have big : q ≠ 1 := by intro eq; subst q; exact prev base
  have low := h.secondLt win (u := n + 1 - 3 * q) (by omega)
  have top := d.row.top (n + 1 - 3 * q)
  have ne : weight e (second n q) ≠ z := by
    rw [second,if_neg big]
    exact h.noZZ d (by omega) base
  have := d.alphabet (second n q)
  omega
lemma ladderNext (d : Ladder w C e B M z v m)
    (win : F3Trace.Window w C e n j p s f B q 1)
    (cmp : weight e (n - q) = v) (sec : weight e (second n q) = z)
    (st : n + 1 = u + 3 * q) : weight e (u + 1) ≠ z := by
  have := win.pos
  have := d.lt
  have big : q ≠ 1 := by
    intro eq
    subst q
    rw [second,if_pos rfl] at sec
    omega
  rw [second,if_neg big] at sec
  rw [h.trail win (i := u + 1) (by omega) (by omega)]
  by_cases two : q = 2
  · rw [show u + 1 + q = n - q by omega,cmp]
    omega
  rw [h.trail win (i := u + 1 + q) (by omega) (by omega),
    show u + 1 + q + q = n - q + 1 + 1 by omega]
  exact h.noZZ d (by omega) sec
end Stream
end Isolated

namespace CurlingPairs
open F1.EventWidth
variable {D : ℕ → ℕ} {z K a b k N : ℕ}
private def record (D : ℕ → ℕ) (z : ℕ) (small : ∀ i, D i < K) (i : ℕ) : Bool ⊕ Fin K :=
  if i % 2 = 0 then .inl (decide (D (i / 2) = z)) else .inr ⟨D (i / 2),small _⟩
variable (small : ∀ i, D i < K)
lemma parity (eq : record D z small a = record D z small b) : a % 2 = b % 2 := by
  unfold record at eq
  split at eq
  · split at eq
    · omega
    contradiction
  split at eq
  · contradiction
  omega
lemma value (odd : a % 2 = 1) (eq : record D z small a = record D z small b) :
    D (a / 2) = D (b / 2) := by
  have := parity small eq
  rw [record,record,if_neg (by omega : a % 2 ≠ 0),if_neg (by omega : b % 2 ≠ 0)] at eq
  exact congrArg Fin.val (Sum.inr.inj eq)
lemma test (even : a % 2 = 0) (eq : record D z small a = record D z small b) :
    D (a / 2) = z ↔ D (b / 2) = z := by
  have same := parity small eq
  rw [record,record,if_pos even,if_pos (same.symm.trans even)] at eq
  simpa using Sum.inl.inj eq
lemma recordFree (free : NoCube D 0) : NoCube (record D z small) N := by
  intro i _ p pos cp
  have := parity small (cp 0 (by omega))
  have even : p = 2 * (p / 2) := by omega
  apply free (i / 2) (by omega) (p / 2) (by omega)
  intro j hj
  let t := 2 * j + (1 - i % 2)
  have odd : (i + t) % 2 = 1 := by unfold t; omega
  have eq := value small odd (cp t (by unfold t; omega))
  rwa [show (i + t) / 2 = i / 2 + j by unfold t; omega,
    show (i + t + p) / 2 = i / 2 + j + p / 2 by unfold t; omega] at eq
lemma history (ha : 2 * k + 2 ≤ a) (hb : 2 * k + 2 ≤ b)
    (cp : PastEq (record D z small) a b (2 * k + 2)) :
    a % 2 = b % 2 ∧ PastEq D (a / 2) (b / 2) k ∧
    (a % 2 = 1 → (D (a / 2) = z ↔ D (b / 2) = z)) := by
  have eq := cp 0 (by omega)
  have := parity small eq
  have same : a % 2 = b % 2 := by omega
  refine ⟨same,?_,?_⟩
  · intro i l
    let j := 2 * i + a % 2
    have odd : (a - (j + 1)) % 2 = 1 := by unfold j; omega
    have h := value small odd (cp j (by unfold j; omega))
    rwa [show (a - (j + 1)) / 2 = a / 2 - (i + 1) by unfold j; omega,
      show (b - (j + 1)) / 2 = b / 2 - (i + 1) by unfold j; omega] at h
  intro odd
  have h := test small (by omega) eq
  rwa [show (a - (0 + 1)) / 2 = a / 2 by omega,
    show (b - (0 + 1)) / 2 = b / 2 by omega] at h
lemma agree (par : a % 2 = b % 2)
    (first : a % 2 = 0 → (D (a / 2) = z ↔ D (b / 2) = z))
    (last : a % 2 = 1 → D (a / 2) = D (b / 2)) :
    record D z small a = record D z small b := by
  by_cases even : a % 2 = 0
  · rw [record,record,if_pos even,if_pos (par.symm.trans even)]
    simp [first even]
  rw [record,record,if_neg even,if_neg (by omega : b % 2 ≠ 0)]
  exact congrArg Sum.inr (Fin.ext (last (by omega)))
end CurlingPairs

namespace Isolated
open F1.EventWidth CurlingPairs
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b N z : ℕ} {pay : ℕ → Prop} {edge : ℕ → ℕ → Prop}
private def DoubleTicket (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ)
    (pay : ℕ → Prop) (edge : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  pay a ∧ ∃ i c, edge a c ∧ c ≤ 2 * i + 2 ∧ Witness w C e B (a / 2) (b / 2) i

private structure DoubleBalance (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z : ℕ)
    (pay : ℕ → Prop) (edge : ℕ → ℕ → Prop) (N : ℕ) : Prop where
  issue : ∀ a, N ≤ a → pay a → ∃ i, edge a i
  back : ∀ a i, N ≤ a → pay a → edge a i → i ≤ a ∧ pay i
  unique : ∀ a b i, N ≤ a → N ≤ b → pay a → pay b → edge a i → edge b i → a = b
  ask : ∀ a b j, N ≤ a → N ≤ b → weight e (a / 2 - 1) = weight e (b / 2 - 1) →
    (a % 2 = 0 ↔ weight e (b / 2) = z) →
    ForkAt w C (e (a / 2)) (e (a / 2 + 1)) (e (b / 2)) (e (b / 2 + 1)) j →
    DoubleTicket w C e B pay edge a b
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma doubleFork (law : DoubleBalance w C e B z pay edge N) (row : Preferred w C e z)
    (ha : N ≤ a) (hb : N ≤ b) (prev : weight e (a / 2 - 1) = weight e (b / 2 - 1))
    (first : a % 2 = 0 → ¬ (weight e (a / 2) = z ↔ weight e (b / 2) = z))
    (last : a % 2 = 1 → (weight e (a / 2) = z ↔ weight e (b / 2) = z))
    (lt : price w C e B (weight e (b / 2)) < price w C e B (weight e (a / 2))) :
    DoubleTicket w C e B pay edge a b := by
  obtain ⟨j,fork⟩ := h.priceFork lt
  have ne := row.least _ _ _ fork
  refine law.ask _ _ _ ha hb prev ⟨?_,?_⟩ fork
  · intro even
    by_contra bad
    exact first even ⟨fun x => (ne x).elim,fun x => (bad x).elim⟩
  intro eq
  by_contra bad
  exact ne ((last (by omega)).mpr eq)

theorem doubleImpossible (law : DoubleBalance w C e B z pay edge N)
    (row : Preferred w C e z) : False := by
  classical
  let src (a : ℕ) := if hit : ∃ i, edge a i then Nat.find hit else a
  have chosen (a : ℕ) (ha : N ≤ a) (pa : pay a) : edge a (src a) := by
    have ex := law.issue a ha pa
    unfold src
    rw [dif_pos ex]
    exact Nat.find_spec ex
  have earliest (a i : ℕ) (link : edge a i) : src a ≤ i := by
    have ex : ∃ i, edge a i := ⟨i,link⟩
    unfold src
    rw [dif_pos ex]
    exact Nat.find_min' ex link
  have small : ∀ i, weight e i < (2 * B).toNat := fun i => by have := h.small i; omega
  have ban : NoCube (record (weight e) z small) N :=
    recordFree small (fun i _ p pos cp => h.cube_free i p pos cp)
  apply F1.EventWidth.paid (f := src) ban pay
  · exact fun a ha pa => law.back a _ ha pa (chosen a ha pa)
  · intro a ha b hb pa pb eq
    have left := chosen a ha pa
    rw [eq] at left
    exact law.unique a b _ ha hb pa pb left (chosen b hb pb)
  intro d
  let k := 3 * ((((d + 2 : ℕ) : ℤ) + 1) * (2 * B)).toNat + 1
  have large : 3 * ((((d + 2 : ℕ) : ℤ) + 1) * (2 * B)).toNat ≤ k := by dsimp [k]; omega
  have pos : 0 < k := by dsimp [k]; omega
  refine ⟨2 * k + 2,?_⟩
  intro a b ha hb sa sb same
  obtain ⟨par,cp,last⟩ := history small (by omega) (by omega) same
  have prev : weight e (a / 2 - 1) = weight e (b / 2 - 1) := cp 0 pos
  have equal (first : a % 2 = 0 → ¬ (weight e (a / 2) = z ↔ weight e (b / 2) = z)) :
      weight e (a / 2) = weight e (b / 2) := by
    rcases lt_trichotomy (price w C e B (weight e (b / 2))) (price w C e B (weight e (a / 2)))
      with lt|eq|gt
    · obtain ⟨pa,i,c,link,le,t⟩ := h.doubleFork law row (a := a) (b := b)
        (by omega) (by omega) prev first last lt
      have := earliest a c link
      have := sa pa
      exact False.elim (h.shortConflict (d := d + 2) t (by omega) (by omega) (by omega) large cp)
    · exact (h.priceEq eq).symm
    obtain ⟨pb,i,c,link,le,t⟩ := h.doubleFork law row (a := b) (b := a) (by omega) (by omega) prev.symm
      (fun l yes => first (by omega) yes.symm) (fun l => (last (by omega)).symm) gt
    have := earliest b c link
    have := sb pb
    exact False.elim (h.shortConflict (d := d + 2) t (by omega) (by omega) (by omega) large cp.symm)
  refine agree small par ?_ ?_
  · intro even
    by_contra bad
    exact bad (by rw [equal (fun _ => bad)])
  intro odd
  exact equal (fun _ => by omega)
end Stream
end Isolated

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j : ℤ}
variable {e : ℕ → ℤ} {a b c i m n q u v z : ℕ}
private def LMark (D : ℕ → ℕ) (z m a : ℕ) :=
  if a % 2 = 0 then D (a / 2) ≠ z ∧ D (a / 2 - 1) ≠ z else D (a / 2) = m
private def LType (D : ℕ → ℕ) (z v a q : ℕ) :=
  (a % 2 = 0 ∧ D (a / 2 - q) = z) ∨ (a % 2 = 1 ∧ D (a / 2 - q) = v)
private def LEdge (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (z v a c : ℕ) :=
  ∃ u j p s f q, F3Trace.Window w C e (a / 2) j p s f B q 1 ∧
    a / 2 + 1 = u + 3 * q ∧ LType (weight e) z v a q ∧
    ((weight e (second (a / 2) q) = v ∧ c = 2 * u + 1) ∨
     (weight e (second (a / 2) q) = z ∧ c = 2 * u + 2))
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma ladderBack (d : Ladder w C e B M z v m) (paid : LMark (weight e) z m a)
    (edge : LEdge w C e B z v a c) : c ≤ a ∧ LMark (weight e) z m c := by
  obtain ⟨u,_,_,_,_,q,win,st,kind,src⟩ := edge
  have := win.pos
  have := d.lt
  have lt := h.secondLt win st
  rcases src with ⟨sec,rfl⟩|⟨sec,rfl⟩
  · have eq := d.above u (by omega)
    rw [LMark,if_neg (by omega : (2 * u + 1) % 2 ≠ 0),
      show (2 * u + 1) / 2 = u by omega]
    exact ⟨by omega,eq⟩
  have after : weight e (u + 1) ≠ z := by
    rcases kind with ⟨even,cmp⟩|⟨_,cmp⟩
    · rw [LMark,if_pos even] at paid
      have := h.ladderPrimary d win cmp paid.2
      omega
    exact h.ladderNext d win cmp sec st
  rw [LMark,if_pos (by omega : (2 * u + 2) % 2 = 0),show (2 * u + 2) / 2 = u + 1 by omega]
  exact ⟨by omega,after,show weight e u ≠ z by omega⟩

theorem ladderUnique (d : Ladder w C e B M z v m)
    (one : LEdge w C e B z v a c) (two : LEdge w C e B z v b c) : a = b := by
  obtain ⟨u,_,_,_,_,q,win,st,kind,src⟩ := one
  obtain ⟨u',_,_,_,_,q',win',st',kind',src'⟩ := two
  have both : u = u' ∧ weight e (second (a / 2) q) = weight e (second (b / 2) q') := by
    rcases src with ⟨_,_⟩|⟨_,_⟩
    · rcases src' with ⟨_,_⟩|⟨_,_⟩
      · omega
      omega
    rcases src' with ⟨_,_⟩|⟨_,_⟩
    · omega
    omega
  obtain ⟨rfl,eq⟩ := both
  have same := h.partUnique win win' st st' eq
  have width : q = q' := by omega
  have := d.lt
  unfold LType at kind kind'
  rw [same,width] at kind
  omega
lemma ladderEdge (d : Ladder w C e B M z v m) (off : Offers w C e B n)
    (late : n ≤ a / 2) (base : a % 2 = 0 ↔ weight e (b / 2) = z)
    (paid : LMark (weight e) z m a)
    (fo : ForkAt w C (e (a / 2)) (e (a / 2 + 1)) (e (b / 2)) (e (b / 2 + 1)) j) :
    DoubleTicket w C e B (LMark (weight e) z m) (LEdge w C e B z v) a b := by
  obtain ⟨p,s,f,q,r,win⟩ := off _ late _ j fo
  obtain ⟨rfl,cmp⟩ := h.ladderClip d fo win
  have := win.fits
  have lt := h.higher win
  have := d.row.top (a / 2)
  have kind : LType (weight e) z v a q := by
    have := d.alphabet (b / 2)
    unfold LType
    omega
  let u := a / 2 + 1 - 3 * q
  have st : a / 2 + 1 = u + 3 * q := by unfold u; omega
  have low := h.secondLt win st
  have := d.row.top u
  have sec := d.alphabet (second (a / 2) q)
  rcases sec with z'|v'|bad
  · exact ⟨paid,u,2 * u + 2,⟨u,j,p,s,f,q,win,st,kind,.inr ⟨z',rfl⟩⟩,
      le_rfl,j,p,s,f,q,1,win,st,fo⟩
  · exact ⟨paid,u,2 * u + 1,⟨u,j,p,s,f,q,win,st,kind,.inl ⟨v',rfl⟩⟩,
      by omega,j,p,s,f,q,1,win,st,fo⟩
  omega
end Stream
end Isolated

namespace Isolated
open F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j : ℤ}
variable {e : ℕ → ℤ} {a b m n v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma ladderIssue (d : Ladder w C e B M z v m) (off : Offers w C e B n)
    (late : n ≤ a / 2) (paid : LMark (weight e) z m a) :
    ∃ c, LEdge w C e B z v a c := by
  have test : ∃ i j, (a % 2 = 0 ↔ weight e i = z) ∧
      ForkAt w C (e (a / 2)) (e (a / 2 + 1)) (e i) (e (i + 1)) j := by
    by_cases even : a % 2 = 0
    · rw [LMark,if_pos even] at paid
      obtain ⟨i,j,eq,fo⟩ := h.againstPreferred d.row.toPreferred paid.1
      exact ⟨i,j,⟨fun _ => eq,fun _ => even⟩,fo⟩
    rw [LMark,if_neg even] at paid
    obtain ⟨i,eq⟩ := d.pick.present
    have less := h.latePrice d.last
    rw [← eq,← paid] at less
    obtain ⟨j,fo⟩ := h.priceFork less
    exact ⟨i,j,by have := d.lt; omega,fo⟩
  obtain ⟨i,j,base,fo⟩ := test
  have eq : 2 * i / 2 = i := by omega
  obtain ⟨_,_,c,edge,_⟩ := h.ladderEdge d off (b := 2 * i) (j := j) late
    (by rwa [eq]) paid (by rwa [eq])
  exact ⟨c,edge⟩
lemma ladderAsk (d : Ladder w C e B M z v m) (off : Offers w C e B n)
    (ha : 2 * n + 6 ≤ a) (hb : 2 * n + 6 ≤ b)
    (prev : weight e (a / 2 - 1) = weight e (b / 2 - 1))
    (base : a % 2 = 0 ↔ weight e (b / 2) = z)
    (fo : ForkAt w C (e (a / 2)) (e (a / 2 + 1)) (e (b / 2)) (e (b / 2 + 1)) j) :
    DoubleTicket w C e B (LMark (weight e) z m) (LEdge w C e B z v) a b := by
  refine h.ladderEdge d off (by omega) base ?_ fo
  unfold LMark
  split
  · rename_i even
    refine ⟨d.row.least _ _ _ fo,?_⟩
    intro bad
    have ne := h.noZZ d (by omega) (prev.symm.trans bad)
    rw [show b / 2 - 1 + 1 = b / 2 by omega] at ne
    exact ne (base.mp even)
  rename_i odd
  have := h.lateHigher (h.ladderFork d fo)
  have := d.alphabet (b / 2)
  have := d.row.top (a / 2)
  exact d.above _ (by omega)

theorem noLadder (d : Ladder w C e B M z v m) : False := by
  obtain ⟨n,off⟩ := h.offers
  refine h.doubleImpossible (pay := LMark (weight e) z m) (edge := LEdge w C e B z v)
    (N := 2 * n + 6) ?_ d.row.toPreferred
  exact ⟨fun _ l paid => h.ladderIssue d off (by omega) paid,
    fun _ _ _ paid edge => h.ladderBack d paid edge,
    fun _ _ _ _ _ _ _ x y => h.ladderUnique d x y,
    fun _ _ _ l g prev base fo => h.ladderAsk d off l g prev base fo⟩
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i m t v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma belowSkip (d : Spaced w C e B M z v m) (low : weight e i < z)
    (bad : ∀ j, z < weight e j → weight e (j + 1) = weight e i →
      weight e (j + 2) = weight e (i + 1) → False) :
    ∃ n, Skipped (weight e) m i n ∧ ∀ r, r < n → weight e (i + r) ≤ z := by
  have lt := d.lt.trans d.below
  obtain ⟨n,len,top,rest⟩ := d.firstAfter (fun a => z < a) lt i
  change z < weight e (i + n) at top
  have small (r : ℕ) (l : r < n) := le_of_not_gt (rest r l)
  have pos : 0 < n := by
    by_contra! no
    rw [show n = 0 by omega,Nat.add_zero] at top
    omega
  have no (j : ℕ) (gt : z < weight e j)
      (cp : ∀ r, r ≤ n → weight e (j + 1 + r) = weight e (i + r)) : False :=
    bad j gt (cp 0 (by omega)) (cp 1 (by omega))
  refine ⟨n,⟨fun r l => (small r l).trans_lt lt,?_,
    fun j high => no j (lt.trans_le high)⟩,small⟩
  by_contra! lower
  obtain ⟨u,hit⟩ := d.row.maxSeen
  obtain ⟨j,l,cp⟩ := h.afterLarge (n := n) (d.seen i (by omega))
    (fun r hr => (small r hr).trans_lt top) (Or.inr ⟨u,by rwa [hit]⟩)
  exact no j (top.trans_le l) cp
lemma lateNoLow (d : SoleHigh w C e B M z v m) (p : Triple (weight e) v z m)
    (late : LateSplit w C e v m) (i : ℕ) : z ≤ weight e i := by
  by_contra! low
  obtain ⟨n,s,small⟩ := h.belowSkip d.toSpaced low (by
    intro j high one _
    have pay := (h.lowExit d (d.row.pair j) high (lt_of_eq_of_lt one low)).2
    exact h.noEarlyPay pay (lt_of_eq_of_lt one low) (h.extendLate d.pick.late late))
  exact h.belowVZ d.toSpaced p s low small
lemma sideChoice (d : SoleHigh w C e B M z v m) (pa : Present (weight e) a)
    (lo : z < a) (hi : a < v) :
    ∃ b, Triple (weight e) v z b ∧ Selection w C e B 0 v a b ∧ (b < z ∨ b = m) := by
  obtain ⟨x,word,_,_,_,_,four,five,sel⟩ := h.sixRise d.toFirstRise
    (h.highTriple d.toFirstRise pa lo) hi
  have tr := word.triple (i := 4) (by decide)
  change Triple _ (x 4) (x 5) (x 6) at tr
  rw [four,five] at tr
  refine ⟨_,tr,sel,?_⟩
  obtain ⟨i,eq⟩ := sel.present
  have ne : x 6 ≠ z := by
    obtain ⟨j,g,hit⟩ := sel
    obtain ⟨_,_,_,_,_,win,_⟩ := g.hit
    exact hit ▸ d.row.least _ _ _ win.fork
  rcases ne.lt_or_gt with small|big
  · exact .inl small
  rcases lt_trichotomy (x 6) v with lt|same|gt
  · exact False.elim (lt.ne (h.onlyValley d.toInterior tr big lt).2)
  · have := h.selectPrice sel
    rw [same] at this
    exact (lt_irrefl _ this).elim
  exact .inr (eq.symm.trans (d.above i (by omega)))

theorem noSVZ (d : SoleHigh w C e B M z v m)
    (p : Triple (weight e) a v z) (high : z < a) : False := by
  obtain ⟨x,o,_,_,_,three,four,sel⟩ := h.fiveUp d.toFirstRise p high
  have eq := d.only (o.present (i := 5) (by decide)) (h.selectHigher sel)
  have tr := o.triple (i := 3) (by decide)
  change Triple _ (x 3) (x 4) (x 5) at tr
  rw [three,four,eq] at tr
  rw [eq] at sel
  have min := h.lateNoLow d tr sel.late
  refine h.noLadder ⟨d,sel.late,?_⟩
  intro i
  rcases (min i).eq_or_lt with same|gt
  · exact .inl same.symm
  rcases lt_trichotomy (weight e i) v with lt|same|large
  · obtain ⟨b,_,pick,small|rfl⟩ := h.sideChoice d (d.row.present i) gt lt
    · obtain ⟨j,hit⟩ := pick.present
      exact False.elim (small.not_ge ((min j).trans hit.le))
    exact False.elim (h.selectApart pick sel.late)
  · exact .inr (.inl same)
  exact .inr (.inr (d.above i large))
lemma noHighV (d : SoleHigh w C e B M z v m)
    (p : CurlingWords.Pair (weight e) a v) (gt : z < a) : a = v := by
  by_contra ne
  exact h.noSVZ d (h.abovePair d.row.toPreferred p ne d.lt) gt
lemma noMV (d : SoleHigh w C e B M z v m)
    (p : CurlingWords.Pair (weight e) m v) : False :=
  d.below.ne' (h.noHighV d p (d.lt.trans d.below))
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i m n t v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma lowToV (d : Interior w C e B M z v m)
    (p : CurlingWords.Pair (weight e) t v) (lt : t < z) : False := by
  obtain ⟨i,le,cp⟩ := h.wordAbove d.row (n := 1) (twoOften p) (by
    intro j hj
    rw [show j = 0 by omega]
    exact lt.trans d.lt) d.below
  change v ≤ weight e i at le
  have one : weight e (i + 1) = t := cp 0 (by decide)
  have two : weight e (i + 2) = v := cp 1 (by decide)
  have tr := d.row.triple i
  rw [one,two] at tr
  have word := threeOften tr
  obtain ⟨x,o,c,least⟩ := (word.shortenWord (k := 2) (by decide)).extend h.finite (price w C e B)
  have h0 : x 0 = weight e i := c 0 (by decide)
  have h1 : x 1 = t := c 1 (by decide)
  have bound : price w C e B (x 2) ≤ price w C e B v :=
    least v ((word.next (i := 2) (by decide)).change (fun j l => (c j l).symm))
  have := d.lt
  have ne : x 2 ≠ z := by
    intro eq
    have q := o.triple (i := 0) (by decide)
    change Triple _ (x 0) (x 1) (x 2) at q
    rw [h0,h1,eq] at q
    exact lt.ne (h.onlyValley d q lt (by omega)).1
  obtain ⟨_,_,g⟩ := h.chooseWord o least 0
  have pay := (h.afterPair d.row.toPreferred g (by omega) ne).1
  rw [h1] at pay
  exact (h.dearJump d.toFirstRise pay lt).not_ge bound
lemma doubleDecision (d : SoleHigh w C e B M z v m)
    (g : Chosen w C e B x a n) (o : Often (weight e) x (n + 1)) (len : 3 ≤ n)
    (l : x (n - 3) = z) (mid : x (n - 2) = v) (r : x (n - 1) = v)
    (loc : LocalOnly w C e B (a + n)) : Selection w C e B 0 v z (x n) := by
  have ne : x n ≠ z := by
    intro eq
    have tr := o.triple (i := n - 2) (by omega)
    rw [show n - 2 + 1 = n - 1 by omega,show n - 2 + 2 = n by omega,mid,r,eq] at tr
    exact h.noSVZ d tr d.lt
  apply h.bySlot d.row.toPreferred g ne
  intro j p s f q t win
  have one := loc _ _ _ _ _ _ win
  subst q
  rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · refine ⟨rfl,?_,?_⟩
    · rw [show a + n - 1 = a + (n - 1) by omega,g.text _ (by omega),r]
    change weight e (a + n - 3) = z
    rw [show a + n - 3 = a + (n - 3) by omega,g.text _ (by omega),l]
  have := (h.localPart g win).2.2 (by omega)
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a m v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

theorem crossWord (d : FirstRise w C e B M z v m)
    (p : Present (weight e) a) (gt : v < a) :
    ∃ x, Often (weight e) x 6 ∧ x 0 = a ∧ x 1 = z ∧ x 2 = v ∧ x 3 = z ∧ x 4 = v ∧
      Selection w C e B 1 z v (x 5) := by
  have tr := h.highTriple d p (d.lt.trans gt)
  obtain ⟨x,o,c,least⟩ := (threeOften tr).walk h.finite (price w C e B) (k := 6) (by decide)
  have h0 : x 0 = a := c 0 (by decide)
  have h1 : x 1 = z := c 1 (by decide)
  have h2 : x 2 = v := c 2 (by decide)
  have := d.lt
  obtain ⟨_,_,g3⟩ := h.chooseWord (o.shortenWord (k := 4) (by decide)) (least 3 le_rfl (by decide)) 0
  have h3 := h.localBase d.row.toPreferred g3 (h.threeLocal g3 (by omega))
    (show x 1 ≠ x 2 by omega) (show z < x 2 by omega)
  obtain ⟨_,_,g4⟩ := h.chooseWord (o.shortenWord (k := 5) (by decide)) (least 4 (by decide) (by decide)) 0
  have h4 := h.nextUp d g4 (h.fourLocal g4 (by omega)) (by decide) (show z < x 2 by omega) h3
  obtain ⟨_,_,g⟩ := h.chooseWord o (least 5 (by decide) (by decide)) 0
  have ne : x 5 ≠ z := by
    intro eq
    have bad := h.wordOrder o 0 2 (by decide) le_rfl (by
      intro r lo hi
      rcases show r = 1 ∨ r = 2 ∨ r = 3 by omega with rfl|rfl|rfl
      · exact h1.trans h3.symm
      · exact h2.trans h4.symm
      exact h3.trans eq.symm)
    change x 0 < x 2 at bad
    omega
  refine ⟨x,o,h0,h1,h2,h3,h4,h.bySlot d.row.toPreferred g ne ?_⟩
  intro j p' s f q t win
  have := win.pos
  by_cases one : q = 1
  · subst q
    rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have bad : x 3 = x 4 := (h.localFull g win).2.1
      omega
    have bad : x 4 < x 3 := (h.localPart g win).2.2 (by decide)
    omega
  obtain ⟨rfl,rfl⟩ := h.fiveLong g (by omega) (by omega) win (by omega)
  exact g.bigSlot (by decide) (by decide) h3 h4
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i m n t v y z : ℕ}

/- The two final choices for the isolated case -/

private structure FinalTwo (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z v m b : ℕ) : Prop extends SoleHigh w C e B M z v m where
  select : Selection w C e B 0 v z b
  double : Triple (weight e) v v b
  ends : b = m ∨ (b < z ∧ FirstPay w C e B z b m ∧ Triple (weight e) v b m)

private def FinalTwoSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z v m b : ℕ) : Prop :=
  (SoleHighSpec w C e B M z v m) ∧
  (SelectionSpec w C e B 0 v z b) ∧
  (Triple (weight e) v v b) ∧
  (b = m ∨ (b < z ∧ FirstPaySpec w C e B z b m ∧ Triple (weight e) v b m))

lemma FinalTwo.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z v m b : ℕ) :
    FinalTwo w C e B M z v m b ↔ FinalTwoSpec w C e B M z v m b := by
  unfold FinalTwoSpec
  simp only [← SoleHigh.iff_spec, ← Selection.iff_spec, ← FirstPay.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩,
    fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma skipAtV (d : SoleHigh w C e B M z v m)
    (start : weight e i = v) (end_ : weight e (i + n) = m)
    (low : ∀ r, r < n → weight e (i + r) < m) : Skipped (weight e) m i n := by
  refine ⟨low,end_.ge,?_⟩
  intro j hi cp
  have first := (cp 0 (by omega)).trans start
  change weight e (j + 1) = v at first
  have top := le_antisymm (d.row.top j) hi
  have p := d.row.pair j
  rw [top,first] at p
  exact h.noMV d p
lemma finalWitness (d : FinalTwo w C e B M z v m b) :
    ∃ i, Skipped (weight e) m i 2 ∧ weight e i = v ∧
      (weight e (i + 1) = v ∨ weight e (i + 1) < z) := by
  have ex : ∃ x, Triple (weight e) v x m ∧ (x = v ∨ x < z) := by
    rcases d.ends with eq|⟨low,_,tr⟩
    · exact ⟨v,eq ▸ d.double,.inl rfl⟩
    exact ⟨b,tr,.inr low⟩
  obtain ⟨x,tr,small⟩ := ex
  obtain ⟨i,_,l,mid,r⟩ := tr 0
  have := d.lt
  have := d.below
  refine ⟨i,h.skipAtV d.toSoleHigh l r ?_,l,by omega⟩
  intro j hj
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · exact lt_of_eq_of_lt l d.below
  exact lt_of_eq_of_lt mid (by omega)

theorem finalTail (d : FinalTwo w C e B M z v m b)
    (s : Skipped (weight e) m i n) (l : 2 ≤ n) :
    weight e (i + (n - 2)) = v ∧ weight e (i + (n - 1)) ≠ z := by
  obtain ⟨j,k,first,second⟩ := h.finalWitness d
  have cmp : weight e (i + (n - 1)) = weight e (j + 1) :=
    h.sameBack d.toSpaced s k (l := 1) (by omega) (by decide)
  have := d.lt
  exact ⟨(h.sameBack d.toSpaced s k l le_rfl).trans first,by omega⟩
lemma finalNoRegular (d : FinalTwo w C e B M z v m b)
    (p : CurlingWords.Pair (weight e) t z) (lt : t < z) : False := by
  obtain ⟨i,_,l,r⟩ := p 0
  obtain ⟨n,s,small⟩ := h.belowSkip d.toSpaced (lt_of_eq_of_lt l lt) (by
    intro j high one two
    have tr := d.row.triple j
    rw [one,two,l,r] at tr
    exact lt.ne (h.onlyValley d.toInterior tr lt high).1)
  have := d.lt
  have := d.below
  have len : 2 ≤ n := by
    by_contra! short
    have last := s.last
    rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
    · change m ≤ weight e i at last
      omega
    omega
  have := (h.finalTail d s len).1
  have := small (n - 2) (by omega)
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {a b i m n t u v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma finalLowRise (d : FinalTwo w C e B M z v m b)
    (p : CurlingWords.Pair (weight e) t a) (lo : t < z) (gt : t < a) : a = m := by
  rcases lt_trichotomy a z with ls|eq|big
  · exact False.elim (h.noLowRise d.toInterior p gt ls)
  · subst a
    exact False.elim (h.finalNoRegular d p lo)
  rcases lt_trichotomy a v with ls|eq|large
  · exact False.elim (h.lowToMiddle d.toInterior p lo big ls)
  · subst a
    exact False.elim (h.lowToV d.toInterior p lo)
  exact d.toSoleHigh.only ((twoOften p).present (i := 1) (by decide)) large
lemma finalJump (d : FinalTwo w C e B M z v m b) (p : Present (weight e) t)
    (lo : t < z) : FirstPay w C e B z t m := by
  obtain ⟨y,choice,rfl|pay⟩ := h.firstFollower d.row.toPreferred p
  · exact False.elim (h.finalNoRegular d choice.seen lo)
  have eq := h.finalLowRise d choice.seen lo (h.payRise pay).1
  exact eq ▸ pay
lemma finalLowUnique (d : FinalTwo w C e B M z v m b) (p : Present (weight e) t)
    (q : Present (weight e) u) (l : t < z) (r : u < z) : t = u :=
  h.flipUnique (h.finalJump d p l) (h.finalJump d q r) l r (d.lt.trans d.below)
lemma finalJumpAt (d : FinalTwo w C e B M z v m b) (lo : weight e i < z) :
    weight e (i + 1) = m := by
  refine h.finalLowRise d (d.row.pair i) lo ?_
  by_contra! lower
  have same := h.finalLowUnique d (d.row.present i) (d.row.present (i + 1)) lo
    (lower.trans_lt lo)
  obtain ⟨j,late,first,last⟩ := d.row.pair i 1
  have bad := h.ordered (j - 1) 1 (by decide) (by
    intro r l u
    rw [show r = 1 by omega,show j - 1 + 1 = j by omega,first,last,same])
  rw [show j - 1 + 1 = j by omega,first] at bad
  exact bad.ne (h.finalLowUnique d (d.row.present _) (d.row.present i) (bad.trans lo) lo)
lemma finalNoZZ (d : FinalTwo w C e B M z v m b) (l : weight e i = z) :
    weight e (i + 1) ≠ z := by
  intro r
  obtain ⟨j,late,first,last⟩ := d.row.pair i 1
  have bad := h.ordered (j - 1) 1 (by decide) (by
    intro k lo hi
    rw [show k = 1 by omega,show j - 1 + 1 = j by omega,first,last,l,r])
  rw [show j - 1 + 1 = j by omega,first,l] at bad
  have p := d.row.pair (j - 1)
  rw [show j - 1 + 1 = j by omega,first,l] at p
  exact h.finalNoRegular d p bad
lemma finalNoVZM (d : FinalTwo w C e B M z v m b) (tr : Triple (weight e) v z m) : False := by
  obtain ⟨i,s,_,last⟩ := h.skippedVZ d.toInterior tr
  exact (h.finalTail d s le_rfl).2 last
lemma finalFour (d : FinalTwo w C e B M z v m b) (l : weight e i = v)
    (mid : weight e (i + 1) = z) (lo : weight e (i + 2) < m)
    (last : weight e (i + 3) = m) : False := by
  have s := h.skipAtV d.toSoleHigh l last (by
    intro r hr
    rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl|rfl|rfl
    · exact lt_of_eq_of_lt l d.below
    · exact lt_of_eq_of_lt mid (d.lt.trans d.below)
    exact lo)
  have eq : weight e (i + 1) = v := (h.finalTail d s (by decide)).1
  exact d.lt.ne (mid.symm.trans eq)
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {a b i m n q r t v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma finalNoMiddle (d : FinalTwo w C e B M z v m b)
    (pa : Present (weight e) a) (lo : z < a) (hi : a < v) : False := by
  obtain ⟨t,tr,_,low|rfl⟩ := h.sideChoice d.toSoleHigh pa lo hi
  · obtain ⟨i,_,l,mid,r⟩ := tr 0
    have lt := lt_of_eq_of_lt r low
    exact h.finalFour d l mid (lt.trans (d.lt.trans d.below)) (h.finalJumpAt d lt)
  exact h.finalNoVZM d tr

theorem finalLetters (d : FinalTwo w C e B M z v m b) (i : ℕ) :
    weight e i < z ∨ weight e i = z ∨ weight e i = v ∨ weight e i = m := by
  rcases lt_trichotomy (weight e i) z with lt|eq|gt
  · exact .inl lt
  · exact .inr (.inl eq)
  rcases lt_trichotomy (weight e i) v with lt|eq|large
  · exact False.elim (h.finalNoMiddle d (d.row.present i) gt lt)
  · exact .inr (.inr (.inl eq))
  exact .inr (.inr (.inr (d.above i large)))

theorem finalCross (d : FinalTwo w C e B M z v m b) :
    Selection w C e B 1 z v v := by
  obtain ⟨x,o,_,_,two,three,four,sel⟩ := h.crossWord d.toFirstRise d.row.maximum d.below
  obtain ⟨i,_,cp⟩ := o 0
  have lt := h.selectHigher sel
  have labels := h.finalLetters d (i + 5)
  rw [cp 5 (by decide)] at labels
  have ne : x 5 ≠ m := by
    intro eq
    exact h.finalFour d (i := i + 2) ((cp 2 (by decide)).trans two) ((cp 3 (by decide)).trans three)
      (lt_of_eq_of_lt ((cp 4 (by decide)).trans four) d.below) ((cp 5 (by decide)).trans eq)
  rwa [show x 5 = v by omega] at sel
lemma finalLate (d : FinalTwo w C e B M z v m b) (late : LateSplit w C e v m) : False := by
  rcases d.ends with eq|⟨lo,pay,_⟩
  · exact h.selectApart (eq ▸ d.select) late
  exact h.noEarlyPay pay lo (h.extendLate d.pick.late late)
lemma finalPrice (d : FinalTwo w C e B M z v m b) :
    price w C e B v < price w C e B m := by
  have lt := h.selectPrice d.select
  rcases d.ends with eq|⟨_,jump,_⟩
  · rwa [eq] at lt
  exact lt.trans (h.payRise jump).2
lemma finalTop (d : FinalTwo w C e B M z v m b) (i : ℕ) :
    price w C e B (weight e i) ≤ price w C e B m := by
  rcases h.finalLetters d i with lo|eq|eq|eq
  · exact (h.payRise (h.finalJump d (d.row.present i) lo)).2.le
  · rw [eq]
    exact ((h.payRise d.pay).2.trans (h.finalPrice d)).le
  · rw [eq]
    exact (h.finalPrice d).le
  rw [eq]
lemma finalNoM (d : FinalTwo w C e B M z v m b)
    (win : F3Trace.Window w C e n j p s f B q r) : weight e (n - q) ≠ m := by
  intro eq
  have lt := h.forkPrice win.fork
  rw [eq] at lt
  exact lt.not_ge (h.finalTop d _)
lemma finalNoClipV (d : FinalTwo w C e B M z v m b)
    (win : F3Trace.Window w C e n j p s f B q 1) : weight e (n - q) ≠ v := by
  intro eq
  have top := d.above n (lt_of_eq_of_lt eq.symm (h.higher win))
  have late := LateSplit.ofWindow win
  rw [eq,top] at late
  exact h.finalLate d late
end Stream
end Isolated

namespace Isolated
open CurlingWords

/- The seven-trip case and its exceptional returns -/

private structure SevenEnd (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m t : ℕ) : Prop
    extends FinalTwo w C e B M z v m t where
  low : t < z
  prev : ∀ i, weight e (i+1) = m → weight e i = t
  after : ∀ i, weight e i = m → weight e (i+1) = z
  short : ∀ i, weight e i = m → weight e (i+1) = z → weight e (i+2) = v →
    weight e (i+3) = v → weight e (i+4) = t → False
end Isolated

namespace Isolated
open CurlingWords F3Trace CurlingAudit.Delay
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {e : ℕ → ℤ}
variable {z v m t i b n r u q k a : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e) (d : SevenEnd w C e B M z v m t)
include h d
lemma sevenLetters (i : ℕ) : weight e i = t ∨ weight e i = z ∨ weight e i = v ∨ weight e i = m := by
  refine (h.finalLetters d.toFinalTwo i).imp_left ?_
  obtain ⟨k,tag⟩ := d.select.present
  intro lo
  exact h.finalLowUnique d.toFinalTwo (d.row.present i) (by rw [←tag]; exact d.row.present k) lo d.low
lemma sevenLeast (i : ℕ) : t ≤ weight e i := by
  have := h.sevenLetters d i
  have := d.low
  have := d.lt
  have := d.below
  omega
lemma sevenJump (eq : weight e i = t) : weight e (i+1) = m :=
  h.finalJumpAt d.toFinalTwo (lt_of_eq_of_lt eq d.low)
lemma sevenZ (eq : weight e i = z) : weight e (i+1) = t ∨ weight e (i+1) = v := by
  have := h.sevenLetters d (i+1)
  have := h.finalNoZZ d.toFinalTwo eq
  have n := mt (d.prev i) (by have := d.low; omega)
  omega
lemma sevenV (eq : weight e i = v) :
    weight e (i+1) = t ∨ weight e (i+1) = z ∨ weight e (i+1) = v := by
  have := h.sevenLetters d (i+1)
  have n := mt (d.prev i) (by have := d.low; have := d.lt; omega)
  omega
lemma sevenVV (a : weight e i = v) (b : weight e (i+1) = v) : weight e (i+2) = t := by
  rcases h.sevenV d b with lo|ze|ve
  · exact lo
  · have tr := d.row.triple i
    change weight e (i+2) = z at ze
    rw [a,b,ze] at tr
    exact (h.noSVZ d.toSoleHigh tr d.lt).elim
  have bad := h.ordered i 1 (by decide) (by
    intro r l u
    rw [show r = 1 by omega,b,ve])
  rw [a,b] at bad
  exact (lt_irrefl _ bad).elim
lemma sevenVZ (a : weight e i = v) (b : weight e (i+1) = z) : weight e (i+2) = v := by
  apply (h.sevenZ d b).resolve_left
  intro low
  have lt : weight e (i+2) < z := lt_of_eq_of_lt low d.low
  exact h.finalFour d.toFinalTwo a b (lt.trans (d.lt.trans d.below)) (h.sevenJump d low)
lemma sevenShort (a : weight e i = m) (b : weight e (i+1) = z)
    (c : weight e (i+2) = v) (r : weight e (i+3) = v) : False :=
  d.short i a b c r (h.sevenVV d c r)
lemma sevenPayment {N : ℕ} (off : Offers w C e B N) (late : N ≤ n) (lo : weight e n = t) :
    ∃ u q, n = u+3*q ∧ SquareTail (weight e) u q ∧ weight e u = z ∧ weight e (u+q) = v := by
  obtain ⟨i,tag⟩ := d.pick.present
  have lt := h.selectPrice d.select
  rw [←lo,←tag] at lt
  obtain ⟨j,fork⟩ := h.priceFork lt
  obtain ⟨p,s,g,q,r,win⟩ := off _ late _ _ fork
  rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have := win.fits
    obtain ⟨u,eq⟩ : ∃ u, n = u+3*q := ⟨n-3*q,by omega⟩
    have tail := h.complete win eq
    have pos := tail.pos
    have step := tail.eqn q pos (by omega)
    rw [show u+q+q = n-q by omega] at step
    have top : weight e (u+q) ≠ m := by rw [step]; exact h.finalNoM d.toFinalTwo win
    have notlow : weight e u ≠ t := by
      intro bad
      have hit := h.sevenJump d bad
      have cmp := (tail.eqn 1 (by decide) (by omega)).symm.trans hit
      have := d.prev _ cmp
      have := tail.lower
      omega
    have := tail.lower
    have := h.sevenLetters d u
    have := h.sevenLetters d (u+q)
    have := d.low
    have := d.lt
    have := d.below
    exact ⟨u,q,eq,tail.toSquareTail,by omega,by omega⟩
  have := h.higher win
  have := h.sevenLeast d (n-q)
  omega
end Stream
end Isolated

namespace Isolated
open CurlingWords F3Trace CurlingAudit.Delay
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {e : ℕ → ℤ}
variable {z v m t i b n r u q k a : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e) (d : SevenEnd w C e B M z v m t)
include h d
lemma sevenLift (size : 1 ≤ n) (len : n ≤ 3) (hit : weight e (i+n) = t)
    (except : ¬(weight e (i+(n-1)) = v ∧ (2 ≤ n → weight e (i+(n-2)) = v))) :
    ∃ j, (∀ r, r < n → weight e (j+r) = weight e (i+r)) ∧ weight e (j+n) = v ∧
      (weight e (j+n+1) = v ∨ (weight e (j+n+1) = t ∧ ∃ u, weight e u = z ∧ weight e (u+1) = t)) := by
  obtain ⟨N,off⟩ := h.offers
  obtain ⟨b,late,cp⟩ := d.toSpaced.seen i (n:=n+1) (by omega) N
  have same (r : ℕ) (l : r ≤ n) : weight e (b+r) = weight e (i+r) := cp r (by omega)
  obtain ⟨u,q,eq,g,src,mid⟩ := h.sevenPayment d off (by omega) ((same n le_rfl).trans hit)
  have pos := g.pos
  have last : weight e (u+2*q) = v := by
    rw [show u+2*q = u+q+q by omega,← g.eqn q pos (by omega),mid]
  have live : 2 ≤ q := by
    by_contra! bad
    apply except
    constructor
    · rw [←same _ (by omega),show b+(n-1) = u+2*q by omega,last]
    intro more
    rw [←same _ (by omega),show b+(n-2) = u+q by omega,mid]
  let j := u+2*q-n
  have here : j+n = u+2*q := by unfold j; omega
  refine ⟨j,?_,here.symm ▸ last,?_⟩
  · intro r l
    have loc := g.eqn (2*q-n+r) (by omega) (by omega)
    rwa [show u+(2*q-n+r) = j+r by omega,show u+q+(2*q-n+r) = b+r by omega,same r l.le] at loc
  have at1 : weight e (j+n+1) = weight e (u+1) := by
    rw [here,show u+2*q+1 = u+q+(q+1) by omega,←g.eqn (q+1) (by omega) (by omega),
      ← Nat.add_assoc,←g.eqn 1 (by decide) (by omega)]
  rcases h.sevenZ d src with a|a
  · exact .inr ⟨at1.trans a,u,src,a⟩
  exact .inl (at1.trans a)
lemma sevenNoB (a : weight e i = m) (b : weight e (i+1) = z)
    (c : weight e (i+2) = v) (r : weight e (i+3) = t) : False := by
  obtain ⟨j,cp,ve,next⟩ := h.sevenLift d (by decide) (by decide) r
    (fun u => d.lt.ne (b.symm.trans (u.2 (by decide))))
  exact h.sevenShort d ((cp 0 (by decide)).trans a) ((cp 1 (by decide)).trans b)
    ((cp 2 (by decide)).trans c) ve
lemma sevenNoA (a : weight e i = m) (b : weight e (i+1) = z)
    (r : weight e (i+2) = t) : False := by
  obtain ⟨j,cp,ve,next⟩ := h.sevenLift d (by decide) (by decide) r
    (fun u => d.lt.ne (b.symm.trans u.1))
  have first := (cp 0 (by decide)).trans a
  have second := (cp 1 (by decide)).trans b
  rcases next with more|⟨low,_⟩
  · exact h.sevenShort d first second ve more
  exact h.sevenNoB d first second ve low
end Stream
end Isolated

namespace Isolated
open CurlingWords F3Trace CurlingAudit.Delay
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {e : ℕ → ℤ}
variable {z v m t i b n r u q k a : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e) (d : SevenEnd w C e B M z v m t)
include h d
lemma sevenNoZT (a : weight e i = z) (b : weight e (i+1) = t) : False := by
  obtain ⟨j,late,first,last⟩ := d.row.pair i 1
  have ze : weight e (j-1+1) = z := by rw [show j-1+1 = j by omega,first,a]
  have lo : weight e (j-1+2) = t := by rw [show j-1+2 = j+1 by omega,last,b]
  rcases h.sevenLetters d (j-1) with low|zz|vv|top
  · have := h.sevenJump d low
    have := d.lt
    have := d.below
    omega
  · exact h.finalNoZZ d.toFinalTwo zz ze
  · have := h.sevenVZ d vv ze
    have := d.low
    have := d.lt
    omega
  exact h.sevenNoA d top ze lo
lemma sevenUp (a : weight e i = z) : weight e (i+1) = v :=
  (h.sevenZ d a).resolve_left (h.sevenNoZT d a)
lemma sevenNoD (a : weight e i = z) (b : weight e (i+1) = v) (r : weight e (i+2) = t) :
    False := by
  obtain ⟨j,cp,ve,next⟩ := h.sevenLift d (by decide) (by decide) r
    (fun u => d.lt.ne (a.symm.trans (u.2 (by decide))))
  rcases next with more|⟨_,u,ze,lo⟩
  · have low := h.sevenVV d ((cp 1 (by decide)).trans b) ve
    have := d.low
    have := d.lt
    change weight e (j+2+1) = t at low
    omega
  exact h.sevenNoZT d ze lo
lemma sevenChoice (a : weight e i = z) (b : weight e (i+1) = v) :
    weight e (i+2) = z ∨ weight e (i+2) = v :=
  (h.sevenV d b).resolve_left (h.sevenNoD d a b)
lemma sevenBlock (a : weight e i = m) :
    weight e (i+1) = z ∧ weight e (i+2) = v ∧ weight e (i+3) = z ∧ weight e (i+4) = v ∧
    weight e (i+5) = v ∧ weight e (i+6) = t ∧ weight e (i+7) = m := by
  have b := d.after _ a
  have c : weight e (i+2) = v := h.sevenUp d b
  have r : weight e (i+3) = z := (h.sevenChoice d b c).resolve_right (h.sevenShort d a b c)
  have l : weight e (i+4) = v := h.sevenUp d r
  have p : weight e (i+5) = v := by
    refine (h.sevenChoice d r l).resolve_left ?_
    intro bad
    change weight e (i+5) = z at bad
    have gt := h.ordered i 2 (by decide) (by
      intro x lo hi
      rcases show x = 1 ∨ x = 2 ∨ x = 3 by omega with rfl|rfl|rfl
      · exact b.trans r.symm
      · exact c.trans l.symm
      exact r.trans bad.symm)
    rw [a,c] at gt
    exact d.below.not_ge gt.le
  have q : weight e (i+6) = t := h.sevenVV d l p
  exact ⟨b,c,r,l,p,q,h.sevenJump d q⟩
lemma sevenShift (a : weight e i = m) (le : k ≤ 7) :
    weight e (i+k) = weight e (i+7+k) := by
  obtain ⟨b,c,f,g,l,p,u⟩ := h.sevenBlock d a
  obtain ⟨b',c',f',g',l',p',u'⟩ := h.sevenBlock d u
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a.trans u.symm
  · exact b.trans b'.symm
  · exact c.trans c'.symm
  · exact f.trans f'.symm
  · exact g.trans g'.symm
  · exact l.trans l'.symm
  · exact p.trans p'.symm
  exact u.trans u'.symm

theorem noSevenEnd : False := by
  obtain ⟨i,a⟩ := d.row.maxSeen
  have b : weight e (i+7) = m := h.sevenShift d a (k:=0) (by decide) |>.symm.trans a
  have gt := h.ordered i 7 (by decide) (by
    intro r lo hi
    rcases le_or_gt r 7 with le|lt
    · exact h.sevenShift d a le
    have u := h.sevenShift d b (k:=r-7) (by omega)
    rwa [show i+7+(r-7) = i+r by omega,show i+7+7+(r-7) = i+7+r by omega] at u)
  rw [a,b] at gt
  exact lt_irrefl _ gt
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
variable {e : ℕ → ℤ} {x u : ℕ → ℕ} {a b k m n q r v z : ℕ}
private def PlainStep (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (a n k : ℕ) :=
  ∀ j p s f q r, F3Trace.Window w C e (a + n) j p s f B q r →
    q = 1 ∨ (n = k + 5 ∧ q = 2 ∧ r = 1)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma finalTest (d : FinalTwo w C e B M z v m b) (g : Chosen w C e B x a n)
    (win : F3Trace.Window w C e (a + n) j p s f B q r) (big : 2 ≤ q) :
    CurlingCycle.Paid x n q r ∧ x (n - q) ≠ m ∧ (r = 1 → x (n - q) ≠ v) := by
  have := g.fit _ _ _ _ _ _ win
  have := win.small
  have eq : weight e (a + n - q) = x (n - q) := by
    rw [show a + n - q = a + (n - q) by omega,g.text _ (by omega)]
  refine ⟨h.chosenPaid g win big,?_,?_⟩
  · exact fun same => h.finalNoM d win (eq.trans same)
  intro tag same
  subst r
  exact h.finalNoClipV d win (eq.trans same)
lemma plainFive (d : FinalTwo w C e B M z v m b)
    (g : Chosen w C e B x a (k + 5)) (o : Often (weight e) x (k + 5 + 1))
    (i0 : x k = m) (i1 : x (k + 1) = z) (i2 : x (k + 2) = v)
    (i3 : x (k + 3) = z) (i4 : x (k + 4) = v)
    (read : PlainStep w C e B a (k + 5) k) : x (k + 5) = v := by
  have := d.lt
  have := d.below
  have ne : x (k + 5) ≠ z := by
    intro eq
    have bad := h.wordOrder o k 2 (by decide) (by omega) (by
      intro j l r
      rcases show j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl|rfl|rfl
      · exact i1.trans i3.symm
      · exact i2.trans i4.symm
      exact i3.trans eq.symm)
    omega
  refine h.selected (h.bySlot d.row.toPreferred g ne ?_) (h.finalCross d)
  intro j p s f q r win
  rcases read _ _ _ _ _ _ win with rfl|⟨_,rfl,rfl⟩
  · rcases win.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have bad : x (k + 3) = x (k + 4) := (h.localFull g win).2.1
      omega
    have bad : x (k + 4) < x (k + 3) := (h.localPart g win).2.2 (by omega)
    omega
  exact g.bigSlot (by decide) (by omega) i3 i4
lemma march (d : FinalTwo w C e B M z v m b)
    (g : Chosen w C e B x a n) (o : Often (weight e) x (n + 1))
    (cp : ∀ i, i < n → x i = u i) (lo : k < n) (hi : n ≤ k + 7)
    (block : u k = m ∧ u (k + 1) = z ∧ u (k + 2) = v ∧ u (k + 3) = z ∧
      u (k + 4) = v ∧ u (k + 5) = v ∧ u (k + 6) = b)
    (last : n = k + 7 → b < z ∧ u (k + 7) = m)
    (read : PlainStep w C e B a n k) : x n = u n := by
  obtain ⟨zero,one,two,three,four,five,six⟩ := block
  have x0 := (cp _ lo).trans zero
  have := d.lt
  have := d.below
  by_cases fth : n = k + 5
  · subst n
    rw [five]
    exact h.plainFive d g o x0 ((cp _ (by omega)).trans one) ((cp _ (by omega)).trans two)
      ((cp _ (by omega)).trans three) ((cp _ (by omega)).trans four) read
  have loc : LocalOnly w C e B (a + n) := fun _ _ _ _ _ _ win =>
    (read _ _ _ _ _ _ win).resolve_right fun bad => fth bad.1
  by_cases fst : n = k + 1
  · subst n
    rw [one]
    by_contra ne
    obtain ⟨_,_,_,_,q,_,win⟩ := h.windowAt d.row.toPreferred g ne
    have eq := loc _ _ _ _ _ _ win
    exact h.finalNoM d win (by rw [show a + (k + 1) - q = a + k by omega,g.text _ (by omega),x0])
  have x1 := (cp _ (by omega)).trans one
  by_cases snd : n = k + 2
  · subst n
    rw [two]
    exact h.nextUp d.toFirstRise g loc (by omega) (show z < x k by omega) x1
  have x2 := (cp _ (by omega)).trans two
  by_cases trd : n = k + 3
  · subst n
    rw [three]
    exact h.localBase d.row.toPreferred g loc
      (show x (k + 1) ≠ x (k + 2) by omega) (show z < x (k + 2) by omega)
  have x3 := (cp _ (by omega)).trans three
  by_cases fth' : n = k + 4
  · subst n
    rw [four]
    exact h.nextUp d.toFirstRise g loc (by omega) (show z < x (k + 2) by omega) x3
  have x4 := (cp _ (by omega)).trans four
  have x5 := (cp _ (by omega)).trans five
  by_cases sth : n = k + 6
  · subst n
    rw [six]
    exact h.selected (h.doubleDecision d.toSoleHigh g o (by omega) x3 x4 x5 loc) d.select
  have fin : n = k + 7 := by omega
  obtain ⟨low,eq⟩ := last fin
  subst n
  have x6 := (cp _ (by omega)).trans six
  have jump := h.finalJumpAt d (lt_of_eq_of_lt ((g.text _ (by omega)).trans x6) low)
  rw [show a + (k + 6) + 1 = a + (k + 7) by omega,g.text _ le_rfl] at jump
  exact jump.trans eq.symm
end Stream
end Isolated

namespace CurlingCycle
variable {z v m b s d i n k : ℕ}
private def sevenWord (z v m b s d i : ℕ) :=
  if i = 0 then s else
  if (i + 7 - d) % 7 = 0 then m else
  if (i + 7 - d) % 7 = 6 then b else
  if (i + 7 - d) % 7 = 1 ∨ (i + 7 - d) % 7 = 3 then z else v

private structure SevenTurn (z v m b s d : ℕ) : Prop where
  small : b < z
  low : z < v
  high : v < m
  offset : (d = 1 ∧ b < s) ∨ (d = 2 ∧ s = m) ∨ (d = 5 ∧ s = m)
private def SevenRoot (d k : ℕ) := k = d ∨ k = d + 7 ∨ k = d + 14
namespace SevenTurn
variable (w : SevenTurn z v m b s d)
include w
lemma bounds : 1 ≤ d ∧ d ≤ 5 := by
  have := w.offset
  omega
lemma repeatSeven (pos : 0 < i) :
    sevenWord z v m b s d i = sevenWord z v m b s d (i + 7) := by
  have := w.bounds
  simp only [sevenWord,if_neg pos.ne',if_neg (by omega : i + 7 ≠ 0)]
  rw [show i + 7 + 7 - d = i + 7 - d + 7 by omega,Nat.add_mod_right]
lemma first : sevenWord z v m b s d d = m ∧ sevenWord z v m b s d 7 < s ∧
    (d ≠ 5 → sevenWord z v m b s d 13 = v) := by
  rcases w.offset with ⟨rfl,lt⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,lt,fun _ => rfl⟩
  · exact ⟨rfl,w.high,fun _ => rfl⟩
  exact ⟨rfl,w.high,fun no => (no rfl).elim⟩
lemma mark (pos : 0 < i) (eq : sevenWord z v m b s d i = m) : i % 7 = d := by
  have := w.small
  have := w.low
  have := w.high
  have := w.bounds
  simp only [sevenWord,if_neg pos.ne'] at eq
  split at eq
  · omega
  split at eq
  · omega
  split at eq
  · omega
  omega
lemma rootBefore (start : d < n) (stop : n < 21) :
    ∃ k, SevenRoot d k ∧ k < n ∧ n ≤ k + 7 := by
  have := w.bounds
  unfold SevenRoot
  by_cases small : n ≤ d + 7
  · exact ⟨d,by omega⟩
  by_cases mid : n ≤ d + 14
  · exact ⟨d + 7,by omega⟩
  exact ⟨d + 14,by omega⟩
lemma block (rt : SevenRoot d k) :
    (sevenWord z v m b s d k = m ∧ sevenWord z v m b s d (k + 1) = z ∧
     sevenWord z v m b s d (k + 2) = v ∧ sevenWord z v m b s d (k + 3) = z ∧
     sevenWord z v m b s d (k + 4) = v ∧ sevenWord z v m b s d (k + 5) = v ∧
     sevenWord z v m b s d (k + 6) = b) ∧ sevenWord z v m b s d (k + 7) = m := by
  rcases rt with rfl|rfl|rfl
  all_goals
    rcases w.offset with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    all_goals exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
end SevenTurn
end CurlingCycle

namespace CurlingCycle
variable {z v m b s d n k q t : ℕ} {x : ℕ → ℕ}
namespace SevenTurn
variable (w : SevenTurn z v m b s d) (u : Test x n q t)
    (start : d < n) (stop : n < 21) (cp : ∀ j, j < n → x j = sevenWord z v m b s d j)
    (top : x (n - q) ≠ m) (sec : t = 1 → x (n - q + 1) ≠ m)
include w u start stop cp top sec
lemma inside : 3 * q < n + 1 + t := by
  have := w.bounds
  have := u.tag
  have := u.fits
  have := u.long
  by_contra! bound
  have zero := u.copies 0 (by omega) (by omega)
  rw [Nat.zero_add,cp _ (by omega),cp _ (by omega)] at zero
  change s = sevenWord z v m b s d q at zero
  have atM := (cp d start).trans w.first.1
  by_cases inside : d + q < n
  · have eq := u.copies d (by omega) inside
    rw [atM,cp _ inside] at eq
    have := w.mark (by omega) eq.symm
    rw [show q = 7 by omega] at zero
    exact w.first.2.1.ne' zero
  have short : n - q < d := by
    by_contra! high
    exact top (by rwa [show n - q = d by omega])
  have eq : s = m := by have := w.offset; omega
  have := w.mark (by omega) (zero.symm.trans eq)
  have width : q = d := by omega
  apply sec (by omega)
  rwa [show n - q + 1 = d by omega]

theorem windowSeven (clip : t = 1 → x (n - q) ≠ v)
    (rt : SevenRoot d k) (l : k < n) (r : n ≤ k + 7) :
    (n = k + 5 ∧ q = 2 ∧ t = 1) ∨ (n = 20 ∧ d = 5 ∧ q = 7 ∧ t = 1) := by
  have := w.bounds
  have := u.tag
  have := u.fits
  have := u.long
  have bound := w.inside u start stop cp top sec
  by_cases seven : q = 7
  · right
    have tag : t = 1 := by omega
    refine ⟨by omega,?_,seven,tag⟩
    by_contra ne
    apply clip tag
    rw [show n - q = 13 by omega,cp 13 (by omega),w.first.2.2 ne]
  left
  obtain ⟨⟨zero,_,_,three,_,five,_⟩,_⟩ := w.block rt
  have atM := (cp _ l).trans zero
  have kd : k % 7 = d := by unfold SevenRoot at rt; omega
  have miss : k + 3 * q < n + 1 + t := by
    by_contra! le
    by_cases early : k + q < n
    · have eq := u.copies k le early
      rw [atM,cp _ early] at eq
      have := w.mark (by omega) eq.symm
      omega
    have eq := u.copies (k - q) (by omega) (by omega)
    rw [show k - q + q = k by omega,atM,cp _ (by omega)] at eq
    have := w.mark (by omega) eq
    omega
  have two : q = 2 := by omega
  by_cases last : k + 6 ≤ n
  · have eq := u.copies (k + 3) (by omega) (by omega)
    rw [show k + 3 + q = k + 5 by omega,cp _ (by omega),cp _ (by omega),three,five] at eq
    exact False.elim (w.low.ne eq)
  exact ⟨by omega,two,by omega⟩
end SevenTurn
end CurlingCycle

namespace Isolated
open CurlingWords CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {b i k m s v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma sevenBan (g : SevenTurn z v m b s k) :
    ¬ Often (weight e) (sevenWord z v m b s k) 21 := by
  intro o
  have lt := h.wordOrder o 0 7 (by decide) (by decide) (by
    intro j l _
    rw [Nat.zero_add,Nat.zero_add,Nat.add_comm 7 j]
    exact g.repeatSeven l)
  change s < sevenWord z v m b s k 7 at lt
  exact g.first.2.1.not_ge lt.le

theorem sevenStop (d : FinalTwo w C e B M z v m b) (g : SevenTurn z v m b s k)
    (seed : Often (weight e) (sevenWord z v m b s k) (k + 1))
    (after : k = 5 → ∀ i, weight e i = m → weight e (i + 1) = z) : False := by
  have := g.bounds
  obtain ⟨n,x,a,lo,hi,o,c,cp,bad⟩ := h.firstChange seed (by omega) (h.sevenBan g)
  by_cases exc : n = 20 ∧ k = 5
  · obtain ⟨rfl,rfl⟩ := exc
    have left : x 19 = m := cp 19 (by decide)
    have right := after rfl (a + 19) ((c.text 19 (by decide)).trans left)
    rw [show a + 19 + 1 = a + 20 by omega,c.text _ le_rfl] at right
    exact bad right
  obtain ⟨j,rt,l,r⟩ := g.rootBefore lo hi
  obtain ⟨block,last⟩ := g.block rt
  apply bad
  refine h.march d c o cp l r block (fun _ => ⟨g.small,last⟩) ?_
  intro j' p s' f q t win
  have := win.pos
  by_cases one : q = 1
  · exact .inl one
  have big : 2 ≤ q := by omega
  obtain ⟨test,top,clip⟩ := h.finalTest d c win big
  have sec : t = 1 → x (n - q + 1) ≠ m := by
    intro tag
    subst t
    exact (h.clippedBelow d.row c big win).2
  rcases g.windowSeven test.toTest lo hi cp top sec clip rt l r with ok|⟨end_,five,_⟩
  · exact .inr ok
  exact False.elim (exc ⟨end_,five⟩)
lemma sevenBefore (d : FinalTwo w C e B M z v m b) (low : b < z) (i : ℕ)
    (eq : weight e (i + 1) = m) : weight e i ≤ b := by
  by_contra! gt
  refine h.sevenStop d (s := weight e i) (k := 1) ⟨low,d.lt,d.below,.inl ⟨rfl,gt⟩⟩ ?_ (by omega)
  apply (twoOften (d.row.pair i)).change
  intro j hj
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · rfl
  exact eq
lemma sevenPrev (d : FinalTwo w C e B M z v m b) (low : b < z) (i : ℕ)
    (eq : weight e (i + 1) = m) : weight e i = b :=
  h.finalLowUnique d (d.row.present i) ((threeOften d.double).present (i := 2) (by decide))
    ((h.sevenBefore d low i eq).trans_lt low) low
end Stream
end Isolated

namespace Isolated
open CurlingWords CurlingCycle
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {b m v z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma sevenAfter (d : FinalTwo w C e B M z v m b) (low : b < z) (i : ℕ)
    (eq : weight e i = m) : weight e (i + 1) = z := by
  rcases h.finalLetters d (i + 1) with lt|yes|right|high
  · have top := h.finalJumpAt d lt
    have next := h.sevenPrev d low (i + 1) top
    apply False.elim
    refine h.sevenStop d (s := m) (k := 2) ⟨low,d.lt,d.below,.inr (.inl ⟨rfl,rfl⟩)⟩
      ((d.row.short i (by decide : 3 ≤ 4)).change ?_) (by omega)
    intro j hj
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl
    · exact eq
    · exact next
    exact top
  · exact yes
  · have p := d.row.pair i
    rw [eq,right] at p
    exact False.elim (h.noMV d.toSoleHigh p)
  have := h.sevenPrev d low i high
  have := d.lt
  have := d.below
  omega
lemma sevenShortFromLow (d : FinalTwo w C e B M z v m b) (low : b < z) (i : ℕ)
    (i0 : weight e i = m) (i1 : weight e (i + 1) = z)
    (i2 : weight e (i + 2) = v) (i3 : weight e (i + 3) = v)
    (i4 : weight e (i + 4) = b) : False := by
  have i5 := h.finalJumpAt d (lt_of_eq_of_lt i4 low)
  refine h.sevenStop d (s := m) (k := 5) ⟨low,d.lt,d.below,.inr (.inr ⟨rfl,rfl⟩)⟩
    ((d.seen i (n := 6) (by omega)).change ?_) (fun _ => h.sevenAfter d low)
  intro j hj
  rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact i0
  · exact i1
  · exact i2
  · exact i3
  · exact i4
  exact i5

theorem sevenEnd (d : FinalTwo w C e B M z v m b) (lo : b < z) :
    SevenEnd w C e B M z v m b :=
  ⟨d,lo,h.sevenPrev d lo,h.sevenAfter d lo,h.sevenShortFromLow d lo⟩
end Stream
end Isolated

theorem conclude :
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (z r m b : ℕ),
    Isolated.StreamSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e →
    Isolated.FinalTwoSpec w ⟨c,l⟩ e B M z r m b → b < z → False := by
  intro w B M a k c l x y u v L e z r m b path data_ low
  let A : Marker := ⟨a,k⟩
  let C : Marker := ⟨c,l⟩
  let R : Row := ⟨w,k,x,y⟩
  let S : Row := ⟨w,l,u,v⟩
  have h := (Isolated.Stream.iff_spec w A C R S B M L e).mpr path
  have d := (Isolated.FinalTwo.iff_spec w C e B M z r m b).mpr data_
  exact h.noSevenEnd (h.sevenEnd d low)

end OMA.CurlingR3H1R1H4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H1_R1.H4 := by
  exact OMA.CurlingR3H1R1H4.conclude
