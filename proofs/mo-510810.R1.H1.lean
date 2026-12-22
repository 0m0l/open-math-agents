import OMAReductions.R_mo_510810_R1

/-!
For m = 2h, sample the orbit when its last entry wraps to zero.
Three successive steps translate all three entries by a vector with
coordinates zero or one until a half-boundary or exceptional mark is
hit. The nine return formulas below concatenate these runs using only
integer inequalities. On the lower h by h square, a pair below the
diagonal moves forward by two, turns at the upper edge and returns by
steps of two above the diagonal. Reflection therefore connects the two
orders of any pair. The diagonal and its adjacent line connect all these
paths to the origin. Every remaining unmarked wrap state enters the square.
The reduction supplying the wrap section is due to the authors of the
merged mo-510810.R1 reduction. Source: https://mathoverflow.net/questions/510810
Credit: @dzako.
-/

open Function OMA.S_mo_510810
namespace EvenSection

abbrev Vertex (h : ℕ) := ZMod (2*h) × ZMod (2*h) × ZMod (2*h)

def point (h : ℕ) (a b c : ℤ) : Vertex h := (a,b,c)

def Arc (h : ℕ) : Vertex h → Vertex h → Prop :=
  Relation.EqvGen (fun x y ↦ step (2*h) x = y)

theorem Arc.refl {h : ℕ} (a : Vertex h) : Arc h a a := Relation.EqvGen.refl _
theorem Arc.symm {h : ℕ} {a b : Vertex h} (u : Arc h a b) : Arc h b a :=
  Relation.EqvGen.symm _ _ u
theorem Arc.trans {h : ℕ} {a b c : Vertex h} (u : Arc h a b) (v : Arc h b c) : Arc h a c :=
  Relation.EqvGen.trans _ _ _ u v

def flag (h : ℕ) (b c : ℤ) : Prop :=
  (b < h ∧ h ≤ c) ∨ (h < b ∧ c = 2*(h:ℤ)-1-b)

def valid (h : ℕ) (a b c u : ℤ) : Prop :=
  0 ≤ b ∧ b < 2*(h:ℤ) ∧ 0 ≤ c ∧ c < 2*(h:ℤ) ∧
  ((flag h b c ∧ u = a) ∨
    (¬flag h b c ∧ (u = a+1 ∨ (u = 0 ∧ a+1 = 2*(h:ℤ)))))

private theorem castVal {h : ℕ} (hh : 0 < h) {z : ℤ}
    (h0 : 0 ≤ z) (hlt : z < 2*(h:ℤ)) : ((z : ZMod (2*h)).val : ℤ) = z := by
  let : NeZero (2*h) := ⟨by omega⟩
  rw [ZMod.val_intCast,Int.emod_eq_of_lt h0 (by exact_mod_cast hlt)]

private theorem flag_iff {h : ℕ} (hh : 0<h) (b c : ℤ)
    (bl : 0≤b) (bu : b<2*(h:ℤ)) (cl : 0≤c) (cu : c<2*(h:ℤ)) :
    marked (2*h) (b : ZMod (2*h)).val (c : ZMod (2*h)).val ↔ flag h b c := by
  have B := castVal hh bl bu
  have C := castVal hh cl cu
  unfold marked flag
  simp only [Nat.mul_mod_right,Nat.reduceEqDiff,and_false,false_and,ite_false]
  omega

theorem single {h : ℕ} (hh : 0<h) (a b c u : ℤ) (ok : valid h a b c u) :
    Arc h (point h a b c) (point h b c u) := by
  apply Relation.EqvGen.rel
  obtain ⟨bl,bu,cl,cu,hx⟩ := ok
  have eq := flag_iff hh b c bl bu cl cu
  rcases hx with ⟨m,rfl⟩ | ⟨m,hu⟩
  · simp [point,step,eq.mpr m]
  · have hn := mt eq.mp m
    rcases hu with rfl | ⟨rfl,hu⟩
    · simp [point,step,hn]
    · have hcast : ((a : ZMod (2*h)) + 1) = 0 := by
        have E := congrArg (fun z : ℤ ↦ (z : ZMod (2*h))) hu
        calc
          _ = ((2*h : ℕ) : ZMod (2*h)) := by
            simpa only [Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat] using E
          _ = 0 := ZMod.natCast_self _
      simp [point,step,hn,hcast]

private theorem walk {h : ℕ} (X : ℤ → Vertex h) (n : ℤ) (hn : 0 ≤ n)
    (hs : ∀ i : ℤ, 0 ≤ i → i < n → Arc h (X i) (X (i+1))) : Arc h (X 0) (X n) := by
  lift n to ℕ using hn
  induction n with
  | zero => exact Arc.refl _
  | succ n ih =>
    exact (ih (fun i hi hi' ↦ hs i hi (by omega))).trans (hs n (by omega) (by omega))

theorem block {h : ℕ} (hh : 0<h) (a b c da db dc n : ℤ) (hn : 0 ≤ n)
    (hs : ∀ i : ℤ, 0 ≤ i → i < n →
      let A := a+i*da
      let B := b+i*db
      let C := c+i*dc
      valid h A B C (A+da) ∧ valid h B C (A+da) (B+db) ∧ valid h C (A+da) (B+db) (C+dc)) :
    Arc h (point h a b c) (point h (a+n*da) (b+n*db) (c+n*dc)) := by
  let X (i : ℤ) := point h (a+i*da) (b+i*db) (c+i*dc)
  have ss (i : ℤ) (hi : 0 ≤ i) (hi' : i < n) : Arc h (X i) (X (i+1)) := by
    obtain ⟨s1,s2,s3⟩ := hs i hi hi'
    have r := ((single hh _ _ _ _ s1).trans (single hh _ _ _ _ s2)).trans (single hh _ _ _ _ s3)
    simpa only [X,add_mul,one_mul,add_assoc] using r
  simpa [X] using walk X n hn ss

theorem stride {h : ℕ} (hh : 0 < h) {a b c A B C : ℤ} (da db dc n : ℤ)
    (hn : 0 ≤ n) (ha : A = a+n*da) (hb : B = b+n*db) (hc : C = c+n*dc)
    (hs : ∀ i : ℤ, 0 ≤ i → i < n →
      let X := a+i*da
      let Y := b+i*db
      let Z := c+i*dc
      valid h X Y Z (X+da) ∧ valid h Y Z (X+da) (Y+db) ∧ valid h Z (X+da) (Y+db) (Z+dc)) :
    Arc h (point h a b c) (point h A B C) := by
  rw [ha,hb,hc]
  exact block hh a b c da db dc n hn hs

end EvenSection

namespace EvenSection

theorem lowOrigin {h : ℕ} (hh : 2 ≤ h)  :
    Arc h (point h 0 0 0) (point h (2*(h:ℤ) - 1) (2*(h:ℤ) - 1) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h 0 0 0) (point h ((h:ℤ) - 1) ((h:ℤ) - 1) ((h:ℤ) - 1)) := by
    apply stride hp 1 1 1 ((h:ℤ) - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r1 : Arc h (point h ((h:ℤ) - 1) ((h:ℤ) - 1) ((h:ℤ) - 1)) (point h (h:ℤ) ((h:ℤ) - 1) (h:ℤ)) := by
    apply stride hp 1 0 1 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r2 : Arc h (point h (h:ℤ) ((h:ℤ) - 1) (h:ℤ)) (point h (h:ℤ) (h:ℤ) ((h:ℤ) + 1)) := by
    apply stride hp 0 1 1 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r3 : Arc h (point h (h:ℤ) (h:ℤ) ((h:ℤ) + 1)) (point h (2*(h:ℤ) - 2) (2*(h:ℤ) - 2) (2*(h:ℤ) - 1)) := by
    apply stride hp 1 1 1 ((h:ℤ) - 2) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (2*(h:ℤ) - 2) (2*(h:ℤ) - 2) (2*(h:ℤ) - 1)) (point h (2*(h:ℤ) - 2) (2*(h:ℤ) - 1) (2*(h:ℤ) - 1)) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,Or.inr ⟨by unfold flag; omega,?_⟩⟩
    exact Or.inl (by omega)
  have s1 : Arc h (point h (2*(h:ℤ) - 2) (2*(h:ℤ) - 1) (2*(h:ℤ) - 1)) (point h (2*(h:ℤ) - 1) (2*(h:ℤ) - 1) (2*(h:ℤ) - 1)) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,Or.inr ⟨by unfold flag; omega,?_⟩⟩
    exact Or.inl (by omega)
  have s2 : Arc h (point h (2*(h:ℤ) - 1) (2*(h:ℤ) - 1) (2*(h:ℤ) - 1)) (point h (2*(h:ℤ) - 1) (2*(h:ℤ) - 1) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,Or.inr ⟨by unfold flag; omega,?_⟩⟩
    exact Or.inr ⟨by omega,by omega⟩
  exact ((((((r0.trans r1).trans r2).trans r3).trans s0).trans s1).trans s2)

theorem lowDiag {h : ℕ} (hh : 2 ≤ h) (x : ℤ) (hx : 0 < x) (xu : x < h) :
    Arc h (point h x x 0) (point h (2*(h:ℤ) - x - 1) (2*(h:ℤ) - x) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x x 0) (point h ((h:ℤ) - 1) ((h:ℤ) - 1) ((h:ℤ) - x - 1)) := by
    apply stride hp 1 1 1 ((h:ℤ) - x - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r1 : Arc h (point h ((h:ℤ) - 1) ((h:ℤ) - 1) ((h:ℤ) - x - 1)) (point h ((h:ℤ) + x) ((h:ℤ) - 1) (h:ℤ)) := by
    apply stride hp 1 0 1 (x + 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r2 : Arc h (point h ((h:ℤ) + x) ((h:ℤ) - 1) (h:ℤ)) (point h ((h:ℤ) + x) (h:ℤ) ((h:ℤ) + 1)) := by
    apply stride hp 0 1 1 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r3 : Arc h (point h ((h:ℤ) + x) (h:ℤ) ((h:ℤ) + 1)) (point h (2*(h:ℤ) - 1) (2*(h:ℤ) - x - 1) (2*(h:ℤ) - x)) := by
    apply stride hp 1 1 1 ((h:ℤ) - x - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (2*(h:ℤ) - 1) (2*(h:ℤ) - x - 1) (2*(h:ℤ) - x)) (point h (2*(h:ℤ) - x - 1) (2*(h:ℤ) - x) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,Or.inr ⟨by unfold flag; omega,?_⟩⟩
    exact Or.inr ⟨by omega,by omega⟩
  exact ((((r0.trans r1).trans r2).trans r3).trans s0)

theorem lowNext {h : ℕ} (hh : 2 ≤ h) (x : ℤ) (hx : 0 ≤ x) (xu : x+1 < h) :
    Arc h (point h x (x + 1) 0) (point h (2*(h:ℤ) - x - 2) (2*(h:ℤ) - x - 2) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x (x + 1) 0) (point h ((h:ℤ) - 2) ((h:ℤ) - 1) ((h:ℤ) - x - 2)) := by
    apply stride hp 1 1 1 ((h:ℤ) - x - 2) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r1 : Arc h (point h ((h:ℤ) - 2) ((h:ℤ) - 1) ((h:ℤ) - x - 2)) (point h ((h:ℤ) - 1) (h:ℤ) ((h:ℤ) - x - 2)) := by
    apply stride hp 1 1 0 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
  have r2 : Arc h (point h ((h:ℤ) - 1) (h:ℤ) ((h:ℤ) - x - 2)) (point h ((h:ℤ) + x + 1) (h:ℤ) (h:ℤ)) := by
    apply stride hp 1 0 1 (x + 2) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r3 : Arc h (point h ((h:ℤ) + x + 1) (h:ℤ) (h:ℤ)) (point h (2*(h:ℤ) - 1) (2*(h:ℤ) - x - 2) (2*(h:ℤ) - x - 2)) := by
    apply stride hp 1 1 1 ((h:ℤ) - x - 2) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (2*(h:ℤ) - 1) (2*(h:ℤ) - x - 2) (2*(h:ℤ) - x - 2)) (point h (2*(h:ℤ) - x - 2) (2*(h:ℤ) - x - 2) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,Or.inr ⟨by unfold flag; omega,?_⟩⟩
    exact Or.inr ⟨by omega,by omega⟩
  exact ((((r0.trans r1).trans r2).trans r3).trans s0)

theorem lowAbove {h : ℕ} (hh : 2 ≤ h) (x y : ℤ) (hx : 0 ≤ x) (sep : x+2 ≤ y) (yu : y < h) :
    Arc h (point h x y 0) (point h (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h ((h:ℤ) + x - y - 1) ((h:ℤ) - 1) ((h:ℤ) - y - 1)) := by
    apply stride hp 1 1 1 ((h:ℤ) - y - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r1 : Arc h (point h ((h:ℤ) + x - y - 1) ((h:ℤ) - 1) ((h:ℤ) - y - 1)) (point h ((h:ℤ) - 1) ((h:ℤ) - x + y - 1) ((h:ℤ) - y - 1)) := by
    apply stride hp 1 1 0 (-x + y) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
  have r2 : Arc h (point h ((h:ℤ) - 1) ((h:ℤ) - x + y - 1) ((h:ℤ) - y - 1)) (point h ((h:ℤ) + x) ((h:ℤ) - x + y - 1) ((h:ℤ) + x - y)) := by
    apply stride hp 1 0 1 (x + 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r3 : Arc h (point h ((h:ℤ) + x) ((h:ℤ) - x + y - 1) ((h:ℤ) + x - y)) (point h ((h:ℤ) + x) ((h:ℤ) - x + y - 1) ((h:ℤ) + x - y + 1)) := by
    apply stride hp 0 0 1 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r4 : Arc h (point h ((h:ℤ) + x) ((h:ℤ) - x + y - 1) ((h:ℤ) + x - y + 1)) (point h ((h:ℤ) + y - 1) ((h:ℤ) - x + y - 1) (h:ℤ)) := by
    apply stride hp 1 0 1 (-x + y - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r5 : Arc h (point h ((h:ℤ) + y - 1) ((h:ℤ) - x + y - 1) (h:ℤ)) (point h (2*(h:ℤ) - 1) (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y)) := by
    apply stride hp 1 1 1 ((h:ℤ) - y) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (2*(h:ℤ) - 1) (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y)) (point h (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,Or.inr ⟨by unfold flag; omega,?_⟩⟩
    exact Or.inr ⟨by omega,by omega⟩
  exact ((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans s0)

theorem lowBelow {h : ℕ} (hh : 2 ≤ h) (x y : ℤ) (hy : 0 ≤ y) (sep : y < x) (xu : x+1 < h) :
    Arc h (point h x y 0) (point h (2*(h:ℤ) - x - 2) (2*(h:ℤ) - y - 1) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h ((h:ℤ) - 1) ((h:ℤ) - x + y - 1) ((h:ℤ) - x - 1)) := by
    apply stride hp 1 1 1 ((h:ℤ) - x - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r1 : Arc h (point h ((h:ℤ) - 1) ((h:ℤ) - x + y - 1) ((h:ℤ) - x - 1)) (point h ((h:ℤ) + x - y - 1) ((h:ℤ) - x + y - 1) ((h:ℤ) - y - 1)) := by
    apply stride hp 1 0 1 (x - y) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r2 : Arc h (point h ((h:ℤ) + x - y - 1) ((h:ℤ) - x + y - 1) ((h:ℤ) - y - 1)) (point h ((h:ℤ) + x - y) ((h:ℤ) - x + y - 1) ((h:ℤ) - y - 1)) := by
    apply stride hp 1 0 0 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
  have r3 : Arc h (point h ((h:ℤ) + x - y) ((h:ℤ) - x + y - 1) ((h:ℤ) - y - 1)) (point h ((h:ℤ) + x + 1) ((h:ℤ) - x + y - 1) (h:ℤ)) := by
    apply stride hp 1 0 1 (y + 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r4 : Arc h (point h ((h:ℤ) + x + 1) ((h:ℤ) - x + y - 1) (h:ℤ)) (point h ((h:ℤ) + x + 1) (h:ℤ) ((h:ℤ) + x - y + 1)) := by
    apply stride hp 0 1 1 (x - y + 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r5 : Arc h (point h ((h:ℤ) + x + 1) (h:ℤ) ((h:ℤ) + x - y + 1)) (point h (2*(h:ℤ) - 1) (2*(h:ℤ) - x - 2) (2*(h:ℤ) - y - 1)) := by
    apply stride hp 1 1 1 ((h:ℤ) - x - 2) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (2*(h:ℤ) - 1) (2*(h:ℤ) - x - 2) (2*(h:ℤ) - y - 1)) (point h (2*(h:ℤ) - x - 2) (2*(h:ℤ) - y - 1) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,Or.inr ⟨by unfold flag; omega,?_⟩⟩
    exact Or.inr ⟨by omega,by omega⟩
  exact ((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans s0)

theorem lowEdge {h : ℕ} (hh : 2 ≤ h) (y : ℤ) (hy : 0 ≤ y) (yu : y+1 < h) :
    Arc h (point h ((h:ℤ) - 1) y 0) (point h y ((h:ℤ) - 1) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h ((h:ℤ) - 1) y 0) (point h (2*(h:ℤ) - y - 2) y ((h:ℤ) - y - 1)) := by
    apply stride hp 1 0 1 ((h:ℤ) - y - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r1 : Arc h (point h (2*(h:ℤ) - y - 2) y ((h:ℤ) - y - 1)) (point h (2*(h:ℤ) - y - 1) y ((h:ℤ) - y - 1)) := by
    apply stride hp 1 0 0 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
  have r2 : Arc h (point h (2*(h:ℤ) - y - 1) y ((h:ℤ) - y - 1)) (point h (2*(h:ℤ) - 1) y ((h:ℤ) - 1)) := by
    apply stride hp 1 0 1 y (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (2*(h:ℤ) - 1) y ((h:ℤ) - 1)) (point h y ((h:ℤ) - 1) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,Or.inr ⟨by unfold flag; omega,?_⟩⟩
    exact Or.inr ⟨by omega,by omega⟩
  exact (((r0.trans r1).trans r2).trans s0)

theorem highLess {h : ℕ} (hh : 2 ≤ h) (x y : ℤ) (xl : (h:ℤ) ≤ x) (xu : x < 2*(h:ℤ)) (yl : 0 ≤ y) (ys : y < 2*(h:ℤ)-1-x) :
    Arc h (point h x y 0) (point h y (2*(h:ℤ) - x - 2) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h (2*(h:ℤ) - y - 2) y (2*(h:ℤ) - x - y - 2)) := by
    apply stride hp 1 0 1 (2*(h:ℤ) - x - y - 2) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r1 : Arc h (point h (2*(h:ℤ) - y - 2) y (2*(h:ℤ) - x - y - 2)) (point h (2*(h:ℤ) - y - 1) y (2*(h:ℤ) - x - y - 2)) := by
    apply stride hp 1 0 0 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
  have r2 : Arc h (point h (2*(h:ℤ) - y - 1) y (2*(h:ℤ) - x - y - 2)) (point h (2*(h:ℤ) - 1) y (2*(h:ℤ) - x - 2)) := by
    apply stride hp 1 0 1 y (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (2*(h:ℤ) - 1) y (2*(h:ℤ) - x - 2)) (point h y (2*(h:ℤ) - x - 2) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,Or.inr ⟨by unfold flag; omega,?_⟩⟩
    exact Or.inr ⟨by omega,by omega⟩
  exact (((r0.trans r1).trans r2).trans s0)

theorem highGreater {h : ℕ} (hh : 2 ≤ h) (x y : ℤ) (xl : (h:ℤ) ≤ x) (xy : x ≤ y) (yl : (h:ℤ) < y) (yu : y < 2*(h:ℤ)) :
    Arc h (point h x y 0) (point h y (2*(h:ℤ) - x) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h (2*(h:ℤ) + x - y - 1) y (2*(h:ℤ) - y - 1)) := by
    apply stride hp 1 0 1 (2*(h:ℤ) - y - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r1 : Arc h (point h (2*(h:ℤ) + x - y - 1) y (2*(h:ℤ) - y - 1)) (point h (2*(h:ℤ) + x - y - 1) y (2*(h:ℤ) - y)) := by
    apply stride hp 0 0 1 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r2 : Arc h (point h (2*(h:ℤ) + x - y - 1) y (2*(h:ℤ) - y)) (point h (2*(h:ℤ) - 1) y (2*(h:ℤ) - x)) := by
    apply stride hp 1 0 1 (-x + y) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (2*(h:ℤ) - 1) y (2*(h:ℤ) - x)) (point h y (2*(h:ℤ) - x) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,Or.inr ⟨by unfold flag; omega,?_⟩⟩
    exact Or.inr ⟨by omega,by omega⟩
  exact (((r0.trans r1).trans r2).trans s0)

theorem highMiddle {h : ℕ} (hh : 2 ≤ h) (x y : ℤ) (xl : (h:ℤ) ≤ x) (xu : x < 2*(h:ℤ)) (ys : 2*(h:ℤ)-1-x ≤ y) (yu : y < 2*(h:ℤ)) (hy : y < x ∨ y ≤ (h:ℤ)) :
    Arc h (point h x y 0) (point h y (2*(h:ℤ) - x - 1) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h (2*(h:ℤ) - 1) y (2*(h:ℤ) - x - 1)) := by
    apply stride hp 1 0 1 (2*(h:ℤ) - x - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (2*(h:ℤ) - 1) y (2*(h:ℤ) - x - 1)) (point h y (2*(h:ℤ) - x - 1) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,Or.inr ⟨by unfold flag; omega,?_⟩⟩
    exact Or.inr ⟨by omega,by omega⟩
  exact (r0.trans s0)

end EvenSection

namespace EvenSection

theorem align {h : ℕ} {a b c d A B C D : ℤ}
    (p : Arc h (point h a b 0) (point h c d 0))
    (ha : a=A) (hb : b=B) (hc : c=C) (hd : d=D) :
    Arc h (point h A B 0) (point h C D 0) := by
  subst A B C D
  exact p

theorem corner {h : ℕ} (hh : 2 ≤ h)  :
    Arc h (point h 0 0 0) (point h 1 0 0) := by
  have e0 : Arc h (point h 0 0 0) (point h (2*(h:ℤ) - 1) (2*(h:ℤ) - 1) 0) := by
    exact align (lowOrigin hh ) (by omega) (by omega) (by omega) (by omega)
  have e1 : Arc h (point h (2*(h:ℤ) - 1) (2*(h:ℤ) - 1) 0) (point h (2*(h:ℤ) - 1) 1 0) := by
    exact align (highGreater hh (2*(h:ℤ) - 1) (2*(h:ℤ) - 1) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e2 : Arc h (point h (2*(h:ℤ) - 1) 1 0) (point h 1 0 0) := by
    exact align (highMiddle hh (2*(h:ℤ) - 1) 1 (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  exact align ((e0.trans e1).trans e2) (by omega) (by omega) (by omega) (by omega)

theorem diagonal {h : ℕ} (hh : 2 ≤ h) (x : ℤ) (xl : 0 < x) (xu : x+1 < h) :
    Arc h (point h x x 0) (point h (x + 1) (x - 1) 0) := by
  have e0 : Arc h (point h x x 0) (point h (2*(h:ℤ) - x - 1) (2*(h:ℤ) - x) 0) := by
    exact align (lowDiag hh x (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e1 : Arc h (point h (2*(h:ℤ) - x - 1) (2*(h:ℤ) - x) 0) (point h (2*(h:ℤ) - x) (x + 1) 0) := by
    exact align (highGreater hh (2*(h:ℤ) - x - 1) (2*(h:ℤ) - x) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e2 : Arc h (point h (2*(h:ℤ) - x) (x + 1) 0) (point h (x + 1) (x - 1) 0) := by
    exact align (highMiddle hh (2*(h:ℤ) - x) (x + 1) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  exact align ((e0.trans e1).trans e2) (by omega) (by omega) (by omega) (by omega)

theorem topDiagonal {h : ℕ} (hh : 2 ≤ h)  :
    Arc h (point h ((h:ℤ) - 1) ((h:ℤ) - 1) 0) (point h ((h:ℤ) - 2) ((h:ℤ) - 2) 0) := by
  have e0 : Arc h (point h ((h:ℤ) - 1) ((h:ℤ) - 1) 0) (point h (h:ℤ) ((h:ℤ) + 1) 0) := by
    exact align (lowDiag hh ((h:ℤ) - 1) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e1 : Arc h (point h (h:ℤ) ((h:ℤ) + 1) 0) (point h ((h:ℤ) + 1) (h:ℤ) 0) := by
    exact align (highGreater hh (h:ℤ) ((h:ℤ) + 1) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e2 : Arc h (point h ((h:ℤ) + 1) (h:ℤ) 0) (point h (h:ℤ) ((h:ℤ) - 2) 0) := by
    exact align (highMiddle hh ((h:ℤ) + 1) (h:ℤ) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e3 : Arc h (point h (h:ℤ) ((h:ℤ) - 2) 0) (point h ((h:ℤ) - 2) ((h:ℤ) - 2) 0) := by
    exact align (highLess hh (h:ℤ) ((h:ℤ) - 2) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  exact align (((e0.trans e1).trans e2).trans e3) (by omega) (by omega) (by omega) (by omega)

theorem adjacent {h : ℕ} (hh : 2 ≤ h) (x : ℤ) (xl : 0 ≤ x) (xu : x+2 < h) :
    Arc h (point h x (x + 1) 0) (point h (x + 2) (x + 1) 0) := by
  have e0 : Arc h (point h x (x + 1) 0) (point h (2*(h:ℤ) - x - 2) (2*(h:ℤ) - x - 2) 0) := by
    exact align (lowNext hh x (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e1 : Arc h (point h (2*(h:ℤ) - x - 2) (2*(h:ℤ) - x - 2) 0) (point h (2*(h:ℤ) - x - 2) (x + 2) 0) := by
    exact align (highGreater hh (2*(h:ℤ) - x - 2) (2*(h:ℤ) - x - 2) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e2 : Arc h (point h (2*(h:ℤ) - x - 2) (x + 2) 0) (point h (x + 2) (x + 1) 0) := by
    exact align (highMiddle hh (2*(h:ℤ) - x - 2) (x + 2) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  exact align ((e0.trans e1).trans e2) (by omega) (by omega) (by omega) (by omega)

theorem topAdjacent {h : ℕ} (hh : 2 ≤ h)  :
    Arc h (point h ((h:ℤ) - 2) ((h:ℤ) - 1) 0) (point h ((h:ℤ) - 1) ((h:ℤ) - 1) 0) := by
  have e0 : Arc h (point h ((h:ℤ) - 2) ((h:ℤ) - 1) 0) (point h (h:ℤ) (h:ℤ) 0) := by
    exact align (lowNext hh ((h:ℤ) - 2) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e1 : Arc h (point h (h:ℤ) (h:ℤ) 0) (point h (h:ℤ) ((h:ℤ) - 1) 0) := by
    exact align (highMiddle hh (h:ℤ) (h:ℤ) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e2 : Arc h (point h (h:ℤ) ((h:ℤ) - 1) 0) (point h ((h:ℤ) - 1) ((h:ℤ) - 1) 0) := by
    exact align (highMiddle hh (h:ℤ) ((h:ℤ) - 1) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  exact align ((e0.trans e1).trans e2) (by omega) (by omega) (by omega) (by omega)

theorem above {h : ℕ} (hh : 2 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (sep : x+2 ≤ y) (yu : y < h) :
    Arc h (point h x y 0) (point h x (y - 2) 0) := by
  have e0 : Arc h (point h x y 0) (point h (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y) 0) := by
    exact align (lowAbove hh x y (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e1 : Arc h (point h (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y) 0) (point h (2*(h:ℤ) - y) x 0) := by
    exact align (highMiddle hh (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e2 : Arc h (point h (2*(h:ℤ) - y) x 0) (point h x (y - 2) 0) := by
    exact align (highLess hh (2*(h:ℤ) - y) x (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  exact align ((e0.trans e1).trans e2) (by omega) (by omega) (by omega) (by omega)

theorem below {h : ℕ} (hh : 2 ≤ h) (x y : ℤ) (yl : 0 ≤ y) (sep : y < x) (xu : x+2 < h) :
    Arc h (point h x y 0) (point h (x + 2) y 0) := by
  have e0 : Arc h (point h x y 0) (point h (2*(h:ℤ) - x - 2) (2*(h:ℤ) - y - 1) 0) := by
    exact align (lowBelow hh x y (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e1 : Arc h (point h (2*(h:ℤ) - x - 2) (2*(h:ℤ) - y - 1) 0) (point h (2*(h:ℤ) - y - 1) (x + 2) 0) := by
    exact align (highGreater hh (2*(h:ℤ) - x - 2) (2*(h:ℤ) - y - 1) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e2 : Arc h (point h (2*(h:ℤ) - y - 1) (x + 2) 0) (point h (x + 2) y 0) := by
    exact align (highMiddle hh (2*(h:ℤ) - y - 1) (x + 2) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  exact align ((e0.trans e1).trans e2) (by omega) (by omega) (by omega) (by omega)

theorem nextEdge {h : ℕ} (hh : 2 ≤ h) (y : ℤ) (yl : 0 ≤ y) (yu : y+2 < h) :
    Arc h (point h ((h:ℤ) - 2) y 0) (point h y ((h:ℤ) - 2) 0) := by
  have e0 : Arc h (point h ((h:ℤ) - 2) y 0) (point h (h:ℤ) (2*(h:ℤ) - y - 1) 0) := by
    exact align (lowBelow hh ((h:ℤ) - 2) y (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e1 : Arc h (point h (h:ℤ) (2*(h:ℤ) - y - 1) 0) (point h (2*(h:ℤ) - y - 1) (h:ℤ) 0) := by
    exact align (highGreater hh (h:ℤ) (2*(h:ℤ) - y - 1) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e2 : Arc h (point h (2*(h:ℤ) - y - 1) (h:ℤ) 0) (point h (h:ℤ) y 0) := by
    exact align (highMiddle hh (2*(h:ℤ) - y - 1) (h:ℤ) (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have e3 : Arc h (point h (h:ℤ) y 0) (point h y ((h:ℤ) - 2) 0) := by
    exact align (highLess hh (h:ℤ) y (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  exact align (((e0.trans e1).trans e2).trans e3) (by omega) (by omega) (by omega) (by omega)

theorem lastEdge {h : ℕ} (hh : 2 ≤ h) (y : ℤ) (yl : 0 ≤ y) (yu : y+1 < h) :
    Arc h (point h ((h:ℤ) - 1) y 0) (point h y ((h:ℤ) - 1) 0) := by
  have e0 : Arc h (point h ((h:ℤ) - 1) y 0) (point h y ((h:ℤ) - 1) 0) := by
    exact align (lowEdge hh y (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  exact align e0 (by omega) (by omega) (by omega) (by omega)

end EvenSection


namespace EvenSection

private theorem mirror {h : ℕ} (hh : 2 ≤ h) (x y : ℤ)
    (yl : 0 ≤ y) (xy : y < x) (xu : x < h) :
    Arc h (point h x y 0) (point h y x 0) := by
  by_cases room : x+2 < h
  · have step₁ := below hh x y yl xy room
    have step₂ := mirror hh (x+2) y yl (by omega) room
    have step₃ := above hh y (x+2) yl (by omega) room
    exact align ((step₁.trans step₂).trans step₃) rfl rfl rfl (by omega)
  · by_cases eq : x = (h:ℤ)-1
    · subst x
      exact lastEdge hh _ yl (by omega)
    · have eq : x = (h:ℤ)-2 := by omega
      subst x
      exact nextEdge hh _ yl (by omega)
termination_by ((h:ℤ)-x).toNat
decreasing_by omega

private theorem diagonalBase {h : ℕ} (hh : 2 ≤ h) (x : ℤ) (xl : 0 ≤ x) (xu : x < h) :
    Arc h (point h x x 0) (point h 0 0 0) := by
  by_cases z : x=0
  · subst x
    exact Arc.refl _
  have prev := diagonalBase hh (x-1) (by omega) (by omega)
  by_cases top : x+1 = h
  · have down := topDiagonal hh
    exact (align down (by omega) (by omega) (show (h:ℤ)-2=x-1 by omega)
      (show (h:ℤ)-2=x-1 by omega)).trans prev
  · have down := diagonal hh x (by omega) (by omega)
    have turn := mirror hh (x+1) (x-1) (by omega) (by omega) (by omega)
    have back := above hh (x-1) (x+1) (by omega) (by omega) (by omega)
    exact (align ((down.trans turn).trans back) rfl rfl rfl (by omega)).trans prev
termination_by x.toNat
decreasing_by omega

private theorem adjacentBase {h : ℕ} (hh : 2 ≤ h) (x : ℤ) (xl : 0 ≤ x) (xu : x+1 < h) :
    Arc h (point h x (x+1) 0) (point h 0 0 0) := by
  by_cases room : x+2 < h
  · have forward := adjacent hh x xl room
    have turn := mirror hh (x+2) (x+1) (by omega) (by omega) room
    have next := adjacentBase hh (x+1) (by omega) (by omega)
    exact ((forward.trans turn).trans (align next rfl (by omega) rfl rfl))
  · have base := diagonalBase hh ((h:ℤ)-1) (by omega) (by omega)
    exact align ((topAdjacent hh).trans base) (by omega) (by omega) rfl rfl
termination_by ((h:ℤ)-x).toNat
decreasing_by omega

private theorem upperBase {h : ℕ} (hh : 2 ≤ h) (x y : ℤ)
    (xl : 0 ≤ x) (xy : x ≤ y) (yu : y < h) :
    Arc h (point h x y 0) (point h 0 0 0) := by
  by_cases eq : y=x
  · subst y
    exact diagonalBase hh x xl yu
  by_cases adj : y=x+1
  · subst y
    exact adjacentBase hh x xl yu
  exact (above hh x y xl (by omega) yu).trans (upperBase hh x (y-2) xl (by omega) (by omega))
termination_by y.toNat
decreasing_by omega

theorem squareBase {h : ℕ} (hh : 2 ≤ h) (x y : ℤ)
    (xl : 0 ≤ x) (xu : x < h) (yl : 0 ≤ y) (yu : y < h) :
    Arc h (point h x y 0) (point h 0 0 0) := by
  by_cases order : x ≤ y
  · exact upperBase hh x y xl order yu
  · exact (mirror hh x y yl (by omega) xu).trans (upperBase hh y x yl (by omega) xu)

private theorem highLowBase {h : ℕ} (hh : 2 ≤ h) (x y : ℤ)
    (xl : (h:ℤ) ≤ x) (xu : x < 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y < h) :
    Arc h (point h x y 0) (point h 0 0 0) := by
  by_cases cut : y < 2*(h:ℤ)-1-x
  · exact (highLess hh x y xl xu yl cut).trans (squareBase hh _ _ yl yu (by omega) (by omega))
  · exact (highMiddle hh x y xl xu (by omega) (by omega) (by omega)).trans
      (squareBase hh _ _ yl yu (by omega) (by omega))

theorem highBase {h : ℕ} (hh : 2 ≤ h) (x y : ℤ)
    (xl : (h:ℤ) ≤ x) (xu : x < 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y < 2*(h:ℤ)) :
    Arc h (point h x y 0) (point h 0 0 0) := by
  by_cases low : y < h
  · exact highLowBase hh x y xl xu yl low
  by_cases peak : x ≤ y ∧ (h:ℤ) < y
  · have start := highGreater hh x y xl peak.1 peak.2 yu
    by_cases edge : x = h
    · have mid := highMiddle hh y (h:ℤ) (by omega) yu (by omega) (by omega) (by omega)
      exact (start.trans (align mid rfl (by omega) rfl rfl)).trans
        (highLowBase hh _ _ (by omega) (by omega) (by omega) (by omega))
    · exact start.trans (highLowBase hh _ _ (by omega) yu (by omega) (by omega))
  · exact (highMiddle hh x y xl xu (by omega) yu (by omega)).trans
      (highLowBase hh _ _ (by omega) yu (by omega) (by omega))

end EvenSection


open Function OMA.S_mo_510810
namespace EvenSection

private theorem inj (m : ℕ) : Injective (step m) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ eq
  have hb : b=b' := by
    simpa [step,apply_ite] using congrArg Prod.fst eq
  have hc : c=c' := by
    simpa [step,apply_ite] using congrArg (fun u : ZMod m × ZMod m × ZMod m ↦ u.2.1) eq
  subst b' c'
  by_cases mark : marked m b.val c.val
  · simpa [step,mark] using eq
  · simpa [step,mark] using eq

private theorem forward {h : ℕ} (hh : 0 < h) {a b : Vertex h} (e : Arc h a b) :
    ∃ k : ℕ, (step (2*h))^[k] a = b := by
  let : NeZero (2*h) := ⟨by omega⟩
  induction e with
  | rel x y r => exact ⟨1,r⟩
  | refl x => exact ⟨0,rfl⟩
  | symm x y _ ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨p,hp,period⟩ := mem_periodicPts.mp ((inj (2*h)).mem_periodicPts x)
    have bound : k ≤ p*k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ p by omega)
    exact ⟨p*k-k,by rw [← hk,← iterate_add_apply,Nat.sub_add_cancel bound]; exact period.mul_const k⟩
  | trans x y z _ _ ih ih' =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨j,hj⟩ := ih'
    exact ⟨j+k,by rw [iterate_add_apply,hk,hj]⟩

end EvenSection

open EvenSection

theorem OMA.solution : OMA.R_mo_510810_R1.H1 := by
  intro m hm he
  let h := m/2
  have eq : m=2*h := by dsimp [h]; omega
  clear_value h
  subst m
  intro b c unmarked
  by_cases small : h=1
  · subst h
    change ∃ k : ℕ, (step 2)^[k] (0,0,0) = (b,c,0)
    have all : ∀ b c : ZMod 2, ∃ k : Fin 8, (step 2)^[k.val] (0,0,0) = (b,c,0) := by decide
    obtain ⟨k,hk⟩ := all b c
    exact ⟨k.val,hk⟩
  have hh : 2 ≤ h := by omega
  let : NeZero (2*h) := ⟨by omega⟩
  have xb := ZMod.val_lt b
  have yb := ZMod.val_lt c
  have path : Arc h (point h (b.val:ℤ) (c.val:ℤ) 0) (point h 0 0 0) := by
    by_cases xl : b.val < h
    · have yl : c.val < h := by
        unfold marked at unmarked
        simp only [Nat.mul_mod_right,Nat.reduceEqDiff,false_and,ite_false] at unmarked
        omega
      exact squareBase hh _ _ (by omega) (by omega) (by omega) (by omega)
    · exact highBase hh _ _ (by omega) (by omega) (by omega) (by omega)
  simpa [point] using forward (by omega : 0<h) path.symm
