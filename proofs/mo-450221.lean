import OMAStatements.S_mo_450221
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Field.ZMod

-- Source: https://mathoverflow.net/questions/450221
-- Credit: @PianothShaveck
-- Crux. Integrate the vertical coefficients from the left. A nonzero
-- value needs a vertical edge on each side in the same row. Subtracting
-- adjacent Weierstrass equations forces a₁ = 0, and only one row can occur.
-- Thus cancellation cannot hide a missing horizontal side.

namespace CurveLoops
open OMA.S_mo_450221

variable {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve.Affine (ZMod p)}
variable {x y i j : ℕ}

lemma inj (hi : i < p) (hj : j < p) (h : (i : ZMod p) = j) : i = j := by
  simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using
    congrArg ZMod.val h

lemma two (h : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro e
  have t := inj h (show 0 < p by omega) (by simpa using e)
  omega

lemma vert (hy : 0 < y) (a : Dot E x (y-1)) (b : Dot E x y) :
    2 * (y : ZMod p) - 1 + E.a₁ * x + E.a₃ = 0 := by
  have ha := (E.equation_iff _ _).mp a.2.2
  have hb := (E.equation_iff _ _).mp b.2.2
  rw [Nat.cast_sub hy, Nat.cast_one] at ha
  linear_combination hb - ha

lemma slope (hi : i < p) (hj : j < p) (hij : i ≠ j)
    (a : 2 * (y : ZMod p) - 1 + E.a₁ * i + E.a₃ = 0)
    (b : 2 * (y : ZMod p) - 1 + E.a₁ * j + E.a₃ = 0) : E.a₁ = 0 := by
  have t : E.a₁ * ((i : ZMod p) - j) = 0 := by linear_combination a - b
  exact (mul_eq_zero.mp t).resolve_right (fun e => hij (inj hi hj (sub_eq_zero.mp e)))

def Row (E : WeierstrassCurve.Affine (ZMod p)) (y : ℕ) : Prop :=
  0 < y ∧ y < p ∧ 2 * (y : ZMod p) - 1 + E.a₃ = 0

lemma sameRow (a : Row E i) (b : Row E j) : i = j := by
  obtain ⟨i0,ip,hi⟩ := a
  obtain ⟨j0,jp,hj⟩ := b
  by_cases hp : 2 < p
  · have t : 2 * ((i : ZMod p) - j) = 0 := by linear_combination hi - hj
    exact inj ip jp (sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (two hp)))
  omega

lemma squareRow (s : Square E x y) : Row E y := by
  obtain ⟨hx,hy,a,b,c,d⟩ := s
  have hc := vert hy a c
  have hd := vert hy b d
  have hz := slope c.1 d.1 (by omega) hc hd
  exact ⟨hy,d.2.1,by simpa [hz] using hd⟩

lemma quad (s : Square E x y) :
    3 * (x : ZMod p)^2 + (2 * E.a₂ - 3) * x + (1 - E.a₂ + E.a₄) = 0 := by
  obtain ⟨hx,hy,a,b,c,d⟩ := s
  have hz := slope c.1 d.1 (by omega) (vert hy a c) (vert hy b d)
  have hc := (E.equation_iff _ _).mp c.2.2
  have hd := (E.equation_iff _ _).mp d.2.2
  rw [Nat.cast_sub hx, Nat.cast_one, hz] at hc
  rw [hz] at hd
  linear_combination hc - hd

lemma secant (a : Square E i y) (b : Square E j y) (hne : i ≠ j) :
    3 * ((i : ZMod p) + j) + (2 * E.a₂ - 3) = 0 := by
  have h : ((i : ZMod p) - j) * (3 * ((i : ZMod p) + j) + (2 * E.a₂ - 3)) = 0 := by
    linear_combination quad a - quad b
  exact (mul_eq_zero.mp h).resolve_left fun e =>
    hne (inj a.2.2.2.2.2.1 b.2.2.2.2.2.1 (sub_eq_zero.mp e))

lemma bound (E : WeierstrassCurve.Affine (ZMod p)) :
    ∃ i j : ℕ × ℕ, ∀ x y, Square E x y → (x,y) = i ∨ (x,y) = j := by
  by_cases ex : ∃ i y, Square E i y
  · obtain ⟨i,y,a⟩ := ex
    by_cases ex' : ∃ j, Square E j y ∧ i ≠ j
    · obtain ⟨j,b,ij⟩ := ex'
      refine ⟨(i,y),(j,y),?_⟩
      intro x t c
      obtain rfl := sameRow (squareRow a) (squareRow c)
      by_cases ix : i = x
      · exact Or.inl (by rw [ix])
      right
      suffices x = j by rw [this]
      have ip := a.2.2.2.2.2.1
      have jp := b.2.2.2.2.2.1
      have xp := c.2.2.2.2.2.1
      by_cases hp : 3 < p
      · have nz : (3 : ZMod p) ≠ 0 := by
          intro e
          have := inj hp (show 0 < p by omega) (by simpa using e)
          omega
        have h : 3 * ((x : ZMod p) - j) = 0 := by
          linear_combination secant a c ix - secant a b ij
        exact inj xp jp (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nz))
      have := a.1
      have := b.1
      have := c.1
      omega
    · refine ⟨(i,y),(i,y),?_⟩
      intro x t c
      obtain rfl := sameRow (squareRow a) (squareRow c)
      have e : i = x := Classical.byContradiction fun he => ex' ⟨x,c,he⟩
      exact Or.inl (by rw [e])
  · exact ⟨(0,0),(0,0),fun x y h => (ex ⟨x,y,h⟩).elim⟩

variable {R : Type} [AddCommGroup R] {h v w : Grid R}

lemma makeCycle (sw : Supported E w) : Cycle E (east w) (south w) := by
  refine ⟨?_,?_,?_⟩
  · intro x y he
    by_cases hw : w x y = 0
    · have h' : w x (y+1) ≠ 0 := by intro e; exact he (by simp [east,hw,e])
      obtain ⟨hx,_,a,b,_,_⟩ := sw x _ h'
      exact ⟨hx,a,b⟩
    obtain ⟨hx,_,_,_,a,b⟩ := sw x _ hw
    exact ⟨hx,a,b⟩
  · intro x y he
    by_cases hw : w x y = 0
    · have h' : w (x+1) y ≠ 0 := by intro e; exact he (by simp [south,hw,e])
      obtain ⟨_,hy,a,_,b,_⟩ := sw _ y h'
      exact ⟨hy,a,b⟩
    obtain ⟨_,hy,_,a,_,b⟩ := sw _ y hw
    exact ⟨hy,a,b⟩
  · intro x y
    unfold east south
    abel

def potential (v : Grid R) : Grid R := fun x y => ∑ i ∈ Finset.range x, v i y

lemma ds (v : Grid R) : south (potential v) = v := by
  funext x y
  simp [south,potential,Finset.sum_range_succ]

lemma de (c : Cycle E h v) : east (potential v) = h := by
  funext x y
  induction x with
  | zero =>
    have hz : h 0 y = 0 := Classical.byContradiction fun hn =>
      (Nat.lt_irrefl _) (c.1 0 y hn).1
    simp [east,potential,hz]
  | succ x ih =>
    have hd := c.2.2 x y
    have e1 : potential v (x+1) (y+1) = potential v x (y+1) + v x (y+1) :=
      Finset.sum_range_succ _ _
    have e2 : potential v (x+1) y = potential v x y + v x y :=
      Finset.sum_range_succ _ _
    unfold east at *
    rw [e1,e2,add_sub_add_comm,ih,← hd]
    abel

lemma far (c : Cycle E h v) (hx : p ≤ x) (t : ℕ) : potential v x t = 0 := by
  induction t with
  | zero =>
    exact Finset.sum_eq_zero fun i _ => Classical.byContradiction fun hn =>
      (Nat.lt_irrefl _) (c.2.1 i 0 hn).1
  | succ y ih =>
    have he := congrFun (congrFun (de c) x) y
    have hz : h x y = 0 := Classical.byContradiction fun hn =>
      hx.not_gt (c.1 x y hn).2.2.1
    exact (sub_eq_zero.mp (he.trans hz)).trans ih

lemma rowOf (c : Cycle E h v) (hw : potential v x y ≠ 0) : Row E y := by
  have hx : x < p := lt_of_not_ge (fun e => hw (far c e y))
  have hl : ∃ i < x, v i y ≠ 0 := by
    by_contra! h
    exact hw (Finset.sum_eq_zero fun i hi => h i (Finset.mem_range.mp hi))
  have hr : ∃ j, x ≤ j ∧ v j y ≠ 0 := by
    by_contra! h
    have ht (z : ℕ) (hz : x ≤ z) : potential v z y = potential v x y := by
      induction z, hz using Nat.le_induction with
      | base => rfl
      | succ z hz ih =>
        rw [potential, Finset.sum_range_succ, h z hz, add_zero]
        exact ih
    exact hw ((ht p hx.le).symm.trans (far c le_rfl y))
  obtain ⟨i,hi,vi⟩ := hl
  obtain ⟨j,hj,vj⟩ := hr
  obtain ⟨hy,a,b⟩ := c.2.1 i y vi
  obtain ⟨_,d,e⟩ := c.2.1 j y vj
  have u := vert hy a b
  have hz := slope b.1 e.1 (by omega) u (vert hy d e)
  exact ⟨hy,b.2.1,by simpa [hz] using u⟩

lemma full (c : Cycle E h v) : Supported E (potential v) := by
  intro x y he
  have a := rowOf c he
  have hy := a.1
  have h0 : potential v x (y-1) = 0 := Classical.byContradiction fun hn =>
    (show y ≠ y-1 by omega) (sameRow a (rowOf c hn))
  have h1 : potential v x (y+1) = 0 := Classical.byContradiction fun hn =>
    (show y ≠ y+1 by omega) (sameRow a (rowOf c hn))
  have bot : h x (y-1) ≠ 0 := by
    rw [← de c, east, Nat.sub_add_cancel hy, h0, sub_zero]
    exact he
  have top : h x y ≠ 0 := by
    rw [← de c, east, h1, zero_sub]
    exact neg_ne_zero.mpr he
  exact ⟨(c.1 x _ top).1,hy,(c.1 x _ bot).2.1,(c.1 x _ bot).2.2,(c.1 x _ top).2⟩

lemma uniq (hw : Supported E w) : potential (south w) = w := by
  funext x y
  have hz : w 0 y = 0 := Classical.byContradiction fun he => (Nat.lt_irrefl _) (hw 0 y he).1
  induction x with
  | zero => simp [potential,hz]
  | succ x ih =>
    change potential (south w) (x+1) y = _
    have ht : potential (south w) (x+1) y = potential (south w) x y + south w x y :=
      Finset.sum_range_succ _ _
    rw [ht,ih,south]
    abel

lemma fill (hw : Supported E w) : Filled E (east w) (south w) := by
  refine ⟨w,w,?_,?_,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => sub_self _⟩
  · intro x y he
    obtain ⟨hx,hy,a,b,_,d⟩ := hw x y he
    exact ⟨hx,hy,a,b,d⟩
  · intro x y he
    obtain ⟨hx,hy,a,_,c,d⟩ := hw x y he
    exact ⟨hx,hy,a,c,d⟩

end CurveLoops

open OMA.S_mo_450221 CurveLoops in
theorem OMA.solution : type_of% @OMA.S_mo_450221.main := by
  intro p _ E _
  refine ⟨bound E, ?_⟩
  intro R _
  refine ⟨fun _ hw => makeCycle hw, ?_⟩
  intro h v c
  have hs := full c
  constructor
  · refine ⟨potential v, ⟨hs,de c,ds v⟩,?_⟩
    rintro w ⟨hw,_,rfl⟩
    exact (uniq hw).symm
  · simpa only [de c,ds] using fill hs
