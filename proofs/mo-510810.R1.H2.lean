import OMAReductions.R_mo_510810_R1

/-!
For m = 2h+1 the wrap section has an exceptional point (0,h) besides its
lower square and the states with first entry at least h. The lemmas
starting with wrap_ record segments of the actual orbit. Each run of
three steps is a translation with entries zero or one, and its length
is verified by integer inequalities that take both exceptional marks
into account.

In the square, most moves slide by two horizontally or vertically. Fold
these runs to the last two rows. On one parity the last-row index moves
up by two. On the other parity, a path through the penultimate row moves
it down by two. The end turns connect both families. This proves the
claim for h at least five. The four smaller moduli have explicit short
iteration certificates checked by the kernel.

The merged mo-510810.R1 reduction supplies the wrap section.
Source: https://mathoverflow.net/questions/510810
Credit: @dzako.
-/

open Function OMA.S_mo_510810
namespace OddSection

abbrev Vertex (h : ℕ) := ZMod (2*h+1) × ZMod (2*h+1) × ZMod (2*h+1)

def point (h : ℕ) (a b c : ℤ) : Vertex h := (a,b,c)

def Arc (h : ℕ) : Vertex h → Vertex h → Prop :=
  Relation.EqvGen (fun x y ↦ step (2*h+1) x = y)

theorem Arc.refl {h : ℕ} (a : Vertex h) : Arc h a a := Relation.EqvGen.refl _
theorem Arc.symm {h : ℕ} {a b : Vertex h} (u : Arc h a b) : Arc h b a :=
  Relation.EqvGen.symm _ _ u
theorem Arc.trans {h : ℕ} {a b c : Vertex h} (u : Arc h a b) (v : Arc h b c) : Arc h a c :=
  Relation.EqvGen.trans _ _ _ u v

def flag (h : ℕ) (b c : ℤ) : Prop :=
  ¬ (b = 0 ∧ c = h) ∧ ((b = 2*(h:ℤ) ∧ c = h) ∨ (b < h ∧ h ≤ c) ∨ (h < b ∧ c = 2*(h:ℤ)-b))

def valid (h : ℕ) (a b c u : ℤ) : Prop :=
  0 ≤ b ∧ b < (2*(h:ℤ)+1) ∧ 0 ≤ c ∧ c < (2*(h:ℤ)+1) ∧
  ((flag h b c ∧ u = a) ∨
    (¬flag h b c ∧ (u = a+1 ∨ (u = 0 ∧ a+1 = (2*(h:ℤ)+1)))))

private theorem castVal {h : ℕ} (hh : 0 < h) {z : ℤ}
    (h0 : 0 ≤ z) (hlt : z < (2*(h:ℤ)+1)) : ((z : ZMod (2*h+1)).val : ℤ) = z := by
  let : NeZero (2*h+1) := ⟨by omega⟩
  rw [ZMod.val_intCast,Int.emod_eq_of_lt h0 (by exact_mod_cast hlt)]

private theorem flag_iff {h : ℕ} (hh : 0<h) (b c : ℤ)
    (bl : 0≤b) (bu : b<(2*(h:ℤ)+1)) (cl : 0≤c) (cu : c<(2*(h:ℤ)+1)) :
    marked (2*h+1) (b : ZMod (2*h+1)).val (c : ZMod (2*h+1)).val ↔ flag h b c := by
  have B := castVal hh bl bu
  have C := castVal hh cl cu
  have half : (2*h+1)/2 = h := by omega
  have odd : (2*h+1)%2 = 1 := by omega
  have last : 2*h+1-1=2*h := by omega
  have bz : (b : ZMod (2*h+1)).val = 0 ↔ b=0 := by
    conv_rhs => rw [← B]
    exact_mod_cast Iff.rfl
  have cf : (c : ZMod (2*h+1)).val = h ↔ c=(h:ℤ) := by
    conv_rhs => rw [← C]
    exact_mod_cast Iff.rfl
  have bm : (b : ZMod (2*h+1)).val = 2*h ↔ b=2*(h:ℤ) := by
    conv_rhs => rw [← B]
    exact_mod_cast Iff.rfl
  unfold marked flag
  simp only [half,odd,last,true_and,bz,cf,bm]
  split_ifs with h0 h1
  · simp [h0]
  · simp [h0,h1, Nat.ne_of_gt hh]
  · simp only [h0,h1,not_false_eq_true,true_and,false_or]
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
    · have hcast : ((a : ZMod (2*h+1)) + 1) = 0 := by
        have E := congrArg (fun z : ℤ ↦ (z : ZMod (2*h+1))) hu
        calc
          _ = ((2*h+1 : ℕ) : ZMod (2*h+1)) := by
            simpa only [Int.cast_add,Nat.cast_add,Nat.cast_one,Int.cast_one,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat] using E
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

end OddSection

namespace OddSection

theorem align {h : ℕ} {a b c d A B C D : ℤ}
    (p : Arc h (point h a b 0) (point h c d 0))
    (ha : a=A) (hb : b=B) (hc : c=C) (hd : d=D) :
    Arc h (point h A B 0) (point h C D 0) := by
  subst A B C D
  exact p

theorem wrap_origin {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x = 0) (h1 : y = 0) :
    Arc h (point h x y 0) (point h (2*(h:ℤ)) (2*(h:ℤ)) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h ((h:ℤ) + x - 1) ((h:ℤ) + y - 1) ((h:ℤ) - 1)) := by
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
  have r1 : Arc h (point h ((h:ℤ) + x - 1) ((h:ℤ) + y - 1) ((h:ℤ) - 1)) (point h ((h:ℤ) + x) ((h:ℤ) + y - 1) (h:ℤ)) := by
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
  have r2 : Arc h (point h ((h:ℤ) + x) ((h:ℤ) + y - 1) (h:ℤ)) (point h ((h:ℤ) + x) ((h:ℤ) + y) ((h:ℤ) + 1)) := by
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
  have r3 : Arc h (point h ((h:ℤ) + x) ((h:ℤ) + y) ((h:ℤ) + 1)) (point h (2*(h:ℤ) + x - 1) (2*(h:ℤ) + y - 1) (2*(h:ℤ))) := by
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
  have s0 : Arc h (point h (2*(h:ℤ) + x - 1) (2*(h:ℤ) + y - 1) (2*(h:ℤ))) (point h (2*(h:ℤ) + y - 1) (2*(h:ℤ)) (2*(h:ℤ) + x)) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s1 : Arc h (point h (2*(h:ℤ) + y - 1) (2*(h:ℤ)) (2*(h:ℤ) + x)) (point h (2*(h:ℤ)) (2*(h:ℤ) + x) (2*(h:ℤ) + y)) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s2 : Arc h (point h (2*(h:ℤ)) (2*(h:ℤ) + x) (2*(h:ℤ) + y)) (point h (2*(h:ℤ) + x) (2*(h:ℤ) + y) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align ((((((r0.trans r1).trans r2).trans r3).trans s0).trans s1).trans s2) rfl rfl (by omega) (by omega)

theorem wrap_adj {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : y = x+1) (h1 : y+1 < h) :
    Arc h (point h x y 0) (point h (2*(h:ℤ) - y) (2*(h:ℤ) - y) 0) := by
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
  have r1 : Arc h (point h ((h:ℤ) + x - y - 1) ((h:ℤ) - 1) ((h:ℤ) - y - 1)) (point h ((h:ℤ) + x - y) (h:ℤ) ((h:ℤ) - y - 1)) := by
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
  have r2 : Arc h (point h ((h:ℤ) + x - y) (h:ℤ) ((h:ℤ) - y - 1)) (point h ((h:ℤ) + x + 1) (h:ℤ) (h:ℤ)) := by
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
  have r3 : Arc h (point h ((h:ℤ) + x + 1) (h:ℤ) (h:ℤ)) (point h (2*(h:ℤ) + x - y + 1) (2*(h:ℤ) - y) (2*(h:ℤ) - y)) := by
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
  have s0 : Arc h (point h (2*(h:ℤ) + x - y + 1) (2*(h:ℤ) - y) (2*(h:ℤ) - y)) (point h (2*(h:ℤ) - y) (2*(h:ℤ) - y) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align ((((r0.trans r1).trans r2).trans r3).trans s0) rfl rfl (by omega) (by omega)

theorem wrap_above {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x+2 ≤ y) (h1 : y+1 < h) :
    Arc h (point h x y 0) (point h (2*(h:ℤ) - x) (2*(h:ℤ) - y + 1) 0) := by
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
  have r2 : Arc h (point h ((h:ℤ) - 1) ((h:ℤ) - x + y - 1) ((h:ℤ) - y - 1)) (point h ((h:ℤ) + x + 1) ((h:ℤ) - x + y - 1) ((h:ℤ) + x - y + 1)) := by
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
  have r3 : Arc h (point h ((h:ℤ) + x + 1) ((h:ℤ) - x + y - 1) ((h:ℤ) + x - y + 1)) (point h ((h:ℤ) + x + 1) ((h:ℤ) - x + y - 1) ((h:ℤ) + x - y + 2)) := by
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
  have r4 : Arc h (point h ((h:ℤ) + x + 1) ((h:ℤ) - x + y - 1) ((h:ℤ) + x - y + 2)) (point h ((h:ℤ) + y - 1) ((h:ℤ) - x + y - 1) (h:ℤ)) := by
    apply stride hp 1 0 1 (-x + y - 2) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r5 : Arc h (point h ((h:ℤ) + y - 1) ((h:ℤ) - x + y - 1) (h:ℤ)) (point h (2*(h:ℤ)) (2*(h:ℤ) - x) (2*(h:ℤ) - y + 1)) := by
    apply stride hp 1 1 1 ((h:ℤ) - y + 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (2*(h:ℤ)) (2*(h:ℤ) - x) (2*(h:ℤ) - y + 1)) (point h (2*(h:ℤ) - x) (2*(h:ℤ) - y + 1) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align ((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans s0) rfl rfl (by omega) (by omega)

theorem wrap_topzero {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x=0) (h1 : y+1=h) :
    Arc h (point h x y 0) (point h ((h:ℤ) + 1) (2*(h:ℤ)) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h (x + y) (2*y) 0) := by
    apply stride hp 1 1 0 y (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
  have r1 : Arc h (point h (x + y) (2*y) 0) (point h (x + y + 1) (2*y + 1) 1) := by
    apply stride hp 1 1 1 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r2 : Arc h (point h (x + y + 1) (2*y + 1) 1) (point h (x + y + 1) (2*y + 1) 2) := by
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
  have r3 : Arc h (point h (x + y + 1) (2*y + 1) 2) (point h (x + 2*y) (2*y + 1) (y + 1)) := by
    apply stride hp 1 0 1 (y - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r4 : Arc h (point h (x + 2*y) (2*y + 1) (y + 1)) (point h (x + 2*y + 1) (2*y + 2) (y + 2)) := by
    apply stride hp 1 1 1 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (x + 2*y + 1) (2*y + 2) (y + 2)) (point h (2*y + 2) (y + 2) (x + 2*y + 2)) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s1 : Arc h (point h (2*y + 2) (y + 2) (x + 2*y + 2)) (point h (y + 2) (x + 2*y + 2) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align ((((((r0.trans r1).trans r2).trans r3).trans r4).trans s0).trans s1) rfl rfl (by omega) (by omega)

theorem wrap_extra {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x=0) (h1 : y=h) :
    Arc h (point h x y 0) (point h (h:ℤ) (2*(h:ℤ) - 1) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h ((h:ℤ) + x - 1) ((h:ℤ) + y - 1) 0) := by
    apply stride hp 1 1 0 ((h:ℤ) - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
  have r1 : Arc h (point h ((h:ℤ) + x - 1) ((h:ℤ) + y - 1) 0) (point h ((h:ℤ) + x) ((h:ℤ) + y) 1) := by
    apply stride hp 1 1 1 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r2 : Arc h (point h ((h:ℤ) + x) ((h:ℤ) + y) 1) (point h (2*(h:ℤ) + x - 1) ((h:ℤ) + y) (h:ℤ)) := by
    apply stride hp 1 0 1 ((h:ℤ) - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (2*(h:ℤ) + x - 1) ((h:ℤ) + y) (h:ℤ)) (point h ((h:ℤ) + y) (h:ℤ) (2*(h:ℤ) + x - 1)) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inl ⟨by unfold flag; omega, rfl⟩
  have s1 : Arc h (point h ((h:ℤ) + y) (h:ℤ) (2*(h:ℤ) + x - 1)) (point h (h:ℤ) (2*(h:ℤ) + x - 1) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align ((((r0.trans r1).trans r2).trans s0).trans s1) rfl rfl (by omega) (by omega)

theorem wrap_bottom {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : 0 < x) (h1 : x+1 < h) (h2 : y=0) :
    Arc h (point h x y 0) (point h (2*(h:ℤ) - x) (2*(h:ℤ)) 0) := by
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
  have r1 : Arc h (point h ((h:ℤ) - 1) ((h:ℤ) - x + y - 1) ((h:ℤ) - x - 1)) (point h ((h:ℤ) + x) ((h:ℤ) - x + y - 1) (h:ℤ)) := by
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
  have r2 : Arc h (point h ((h:ℤ) + x) ((h:ℤ) - x + y - 1) (h:ℤ)) (point h ((h:ℤ) + x) ((h:ℤ) - x + y) (h:ℤ)) := by
    apply stride hp 0 1 0 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
  have r3 : Arc h (point h ((h:ℤ) + x) ((h:ℤ) - x + y) (h:ℤ)) (point h ((h:ℤ) + x) ((h:ℤ) + y) ((h:ℤ) + x)) := by
    apply stride hp 0 1 1 x (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r4 : Arc h (point h ((h:ℤ) + x) ((h:ℤ) + y) ((h:ℤ) + x)) (point h (2*(h:ℤ)) (2*(h:ℤ) - x + y) (2*(h:ℤ))) := by
    apply stride hp 1 1 1 ((h:ℤ) - x) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (2*(h:ℤ)) (2*(h:ℤ) - x + y) (2*(h:ℤ))) (point h (2*(h:ℤ) - x + y) (2*(h:ℤ)) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align (((((r0.trans r1).trans r2).trans r3).trans r4).trans s0) rfl rfl (by omega) (by omega)

theorem wrap_diagLow {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : 0 < y) (h1 : y ≤ x) (h2 : x+1 < h) :
    Arc h (point h x y 0) (point h (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y) 0) := by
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
  have r1 : Arc h (point h ((h:ℤ) - 1) ((h:ℤ) - x + y - 1) ((h:ℤ) - x - 1)) (point h ((h:ℤ) + x - y) ((h:ℤ) - x + y - 1) ((h:ℤ) - y)) := by
    apply stride hp 1 0 1 (x - y + 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r2 : Arc h (point h ((h:ℤ) + x - y) ((h:ℤ) - x + y - 1) ((h:ℤ) - y)) (point h ((h:ℤ) + x - y + 1) ((h:ℤ) - x + y - 1) ((h:ℤ) - y)) := by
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
  have r3 : Arc h (point h ((h:ℤ) + x - y + 1) ((h:ℤ) - x + y - 1) ((h:ℤ) - y)) (point h ((h:ℤ) + x + 1) ((h:ℤ) - x + y - 1) (h:ℤ)) := by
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
  have r5 : Arc h (point h ((h:ℤ) + x + 1) (h:ℤ) ((h:ℤ) + x - y + 1)) (point h (2*(h:ℤ)) (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y)) := by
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
  have s0 : Arc h (point h (2*(h:ℤ)) (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y)) (point h (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align ((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans s0) rfl rfl (by omega) (by omega)

theorem wrap_top {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : 0 < x) (h1 : x+1 < h) (h2 : y+1=h) :
    Arc h (point h x y 0) (point h (2*(h:ℤ) - x + 1) ((h:ℤ) + 2) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h y (-x + 2*y) 0) := by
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
  have r1 : Arc h (point h y (-x + 2*y) 0) (point h (y + 1) (-x + 2*y + 1) 1) := by
    apply stride hp 1 1 1 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r2 : Arc h (point h (y + 1) (-x + 2*y + 1) 1) (point h (x + y + 1) (-x + 2*y + 1) (x + 1)) := by
    apply stride hp 1 0 1 x (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r3 : Arc h (point h (x + y + 1) (-x + 2*y + 1) (x + 1)) (point h (x + y + 1) (-x + 2*y + 1) (x + 2)) := by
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
  have r4 : Arc h (point h (x + y + 1) (-x + 2*y + 1) (x + 2)) (point h (2*y) (-x + 2*y + 1) (y + 1)) := by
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
  have r5 : Arc h (point h (2*y) (-x + 2*y + 1) (y + 1)) (point h (2*y + 2) (-x + 2*y + 3) (y + 3)) := by
    apply stride hp 1 1 1 2 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (2*y + 2) (-x + 2*y + 3) (y + 3)) (point h (-x + 2*y + 3) (y + 3) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align ((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans s0) rfl rfl (by omega) (by omega)

theorem wrap_last {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x+1=h) (h1 : y < x) :
    Arc h (point h x y 0) (point h (h:ℤ) (2*x - y) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h (x + 1) (y + 1) 1) := by
    apply stride hp 1 1 1 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r1 : Arc h (point h (x + 1) (y + 1) 1) (point h (2*x - y) (y + 1) (x - y)) := by
    apply stride hp 1 0 1 (x - y - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r2 : Arc h (point h (2*x - y) (y + 1) (x - y)) (point h (2*x - y + 1) (y + 1) (x - y)) := by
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
  have r3 : Arc h (point h (2*x - y + 1) (y + 1) (x - y)) (point h (2*x + 2) (y + 1) (x + 1)) := by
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
  have r4 : Arc h (point h (2*x + 2) (y + 1) (x + 1)) (point h (2*x + 2) x (2*x - y)) := by
    apply stride hp 0 1 1 (x - y - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r5 : Arc h (point h (2*x + 2) x (2*x - y)) (point h (2*x + 2) (x + 1) (2*x - y)) := by
    apply stride hp 0 1 0 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
  have s0 : Arc h (point h (2*x + 2) (x + 1) (2*x - y)) (point h (x + 1) (2*x - y) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align ((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans s0) rfl rfl (by omega) (by omega)

theorem wrap_lastdiag {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x+1=h) (h1 : y=x) :
    Arc h (point h x y 0) (point h ((h:ℤ) + 1) ((h:ℤ) + 1) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h (x + 1) (y + 1) 1) := by
    apply stride hp 1 1 1 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r1 : Arc h (point h (x + 1) (y + 1) 1) (point h (2*x + 1) (y + 1) (x + 1)) := by
    apply stride hp 1 0 1 x (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r2 : Arc h (point h (2*x + 1) (y + 1) (x + 1)) (point h (2*x + 2) (y + 2) (x + 2)) := by
    apply stride hp 1 1 1 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (2*x + 2) (y + 2) (x + 2)) (point h (y + 2) (x + 2) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align (((r0.trans r1).trans r2).trans s0) rfl rfl (by omega) (by omega)

theorem wrap_hl_less {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : (h:ℤ) ≤ x) (h1 : y < h) (h2 : y < 2*(h:ℤ)-x) :
    Arc h (point h x y 0) (point h y (2*(h:ℤ) - x - 1) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h (2*(h:ℤ) - y - 1) y (2*(h:ℤ) - x - y - 1)) := by
    apply stride hp 1 0 1 (2*(h:ℤ) - x - y - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r1 : Arc h (point h (2*(h:ℤ) - y - 1) y (2*(h:ℤ) - x - y - 1)) (point h (2*(h:ℤ) - y) y (2*(h:ℤ) - x - y - 1)) := by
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
  have r2 : Arc h (point h (2*(h:ℤ) - y) y (2*(h:ℤ) - x - y - 1)) (point h (2*(h:ℤ)) y (2*(h:ℤ) - x - 1)) := by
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
  have s0 : Arc h (point h (2*(h:ℤ)) y (2*(h:ℤ) - x - 1)) (point h y (2*(h:ℤ) - x - 1) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align (((r0.trans r1).trans r2).trans s0) rfl rfl (by omega) (by omega)

theorem wrap_hl_rest {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : (h:ℤ) ≤ x) (h1 : y < h) (h2 : 2*(h:ℤ)-x ≤ y) :
    Arc h (point h x y 0) (point h y (2*(h:ℤ) - x) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h (2*(h:ℤ)) y (2*(h:ℤ) - x)) := by
    apply stride hp 1 0 1 (2*(h:ℤ) - x) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (2*(h:ℤ)) y (2*(h:ℤ) - x)) (point h y (2*(h:ℤ) - x) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align (r0.trans s0) rfl rfl (by omega) (by omega)

theorem wrap_hhhalfLast {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x=2*(h:ℤ)) (h1 : y=h) :
    Arc h (point h x y 0) (point h (h:ℤ) 0 0) := by
  have hp : 0 < h := by omega
  have s0 : Arc h (point h x y 0) (point h y 0 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align s0 rfl rfl (by omega) (by omega)

theorem wrap_hhhalf {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : (h:ℤ) ≤ x) (h1 : x < 2*(h:ℤ)) (h2 : y=h) :
    Arc h (point h x y 0) (point h (h:ℤ) (2*(h:ℤ) - x - 1) 0) := by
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
  have r1 : Arc h (point h (2*(h:ℤ) - 1) y (2*(h:ℤ) - x - 1)) (point h (2*(h:ℤ)) y (2*(h:ℤ) - x - 1)) := by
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
  have s0 : Arc h (point h (2*(h:ℤ)) y (2*(h:ℤ) - x - 1)) (point h y (2*(h:ℤ) - x - 1) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align ((r0.trans r1).trans s0) rfl rfl (by omega) (by omega)

theorem wrap_hhleft {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x=h) (h1 : (h:ℤ) < y) (h2 : y < 2*(h:ℤ)) :
    Arc h (point h x y 0) (point h (y + 1) ((h:ℤ) + 1) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h (2*(h:ℤ) + x - y) y (2*(h:ℤ) - y)) := by
    apply stride hp 1 0 1 (2*(h:ℤ) - y) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r1 : Arc h (point h (2*(h:ℤ) + x - y) y (2*(h:ℤ) - y)) (point h (2*(h:ℤ) + x - y) y (2*(h:ℤ) - y + 1)) := by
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
  have r2 : Arc h (point h (2*(h:ℤ) + x - y) y (2*(h:ℤ) - y + 1)) (point h ((h:ℤ) + x - 1) y (h:ℤ)) := by
    apply stride hp 1 0 1 (-(h:ℤ) + y - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r3 : Arc h (point h ((h:ℤ) + x - 1) y (h:ℤ)) (point h ((h:ℤ) + x) (y + 1) ((h:ℤ) + 1)) := by
    apply stride hp 1 1 1 1 (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h ((h:ℤ) + x) (y + 1) ((h:ℤ) + 1)) (point h (y + 1) ((h:ℤ) + 1) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align ((((r0.trans r1).trans r2).trans r3).trans s0) rfl rfl (by omega) (by omega)

theorem wrap_hhleftEnd {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x=h) (h1 : y=2*(h:ℤ)) :
    Arc h (point h x y 0) (point h 0 (h:ℤ) 0) := by
  have hp : 0 < h := by omega
  have s0 : Arc h (point h x y 0) (point h y 0 x) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inl ⟨by unfold flag; omega, rfl⟩
  have s1 : Arc h (point h y 0 x) (point h 0 x 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align (s0.trans s1) rfl rfl (by omega) (by omega)

theorem wrap_hhTwist {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x=(h:ℤ)+1) (h1 : y=2*(h:ℤ)) :
    Arc h (point h x y 0) (point h (h:ℤ) y 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h x y 1) := by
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
  have r1 : Arc h (point h x y 1) (point h ((h:ℤ) + x - 1) y (h:ℤ)) := by
    apply stride hp 1 0 1 ((h:ℤ) - 1) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h ((h:ℤ) + x - 1) y (h:ℤ)) (point h y (h:ℤ) ((h:ℤ) + x - 1)) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inl ⟨by unfold flag; omega, rfl⟩
  have s1 : Arc h (point h y (h:ℤ) ((h:ℤ) + x - 1)) (point h (h:ℤ) ((h:ℤ) + x - 1) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align (((r0.trans r1).trans s0).trans s1) rfl rfl (by omega) (by omega)

theorem wrap_hhGreater {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : (h:ℤ) < x) (h1 : x ≤ y) (h2 : x ≠ (h:ℤ)+1 ∨ y ≠ 2*(h:ℤ)) :
    Arc h (point h x y 0) (point h y (2*(h:ℤ) - x + 1) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h (2*(h:ℤ) + x - y) y (2*(h:ℤ) - y)) := by
    apply stride hp 1 0 1 (2*(h:ℤ) - y) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have r1 : Arc h (point h (2*(h:ℤ) + x - y) y (2*(h:ℤ) - y)) (point h (2*(h:ℤ) + x - y) y (2*(h:ℤ) - y + 1)) := by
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
  have r2 : Arc h (point h (2*(h:ℤ) + x - y) y (2*(h:ℤ) - y + 1)) (point h (2*(h:ℤ)) y (2*(h:ℤ) - x + 1)) := by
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
  have s0 : Arc h (point h (2*(h:ℤ)) y (2*(h:ℤ) - x + 1)) (point h y (2*(h:ℤ) - x + 1) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align (((r0.trans r1).trans r2).trans s0) rfl rfl (by omega) (by omega)

theorem wrap_hhLower {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : (h:ℤ) < y) (h1 : y < x) :
    Arc h (point h x y 0) (point h y (2*(h:ℤ) - x) 0) := by
  have hp : 0 < h := by omega
  have r0 : Arc h (point h x y 0) (point h (2*(h:ℤ)) y (2*(h:ℤ) - x)) := by
    apply stride hp 1 0 1 (2*(h:ℤ) - x) (by omega) (by omega) (by omega) (by omega)
    intro i hi hu
    dsimp only
    refine ⟨?_,?_,?_⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inl ⟨by unfold flag; omega, by omega⟩
    · refine ⟨by omega,by omega,by omega,by omega,?_⟩
      exact Or.inr ⟨by unfold flag; omega, Or.inl (by omega)⟩
  have s0 : Arc h (point h (2*(h:ℤ)) y (2*(h:ℤ) - x)) (point h y (2*(h:ℤ) - x) 0) := by
    apply single hp
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    exact Or.inr ⟨by unfold flag; omega, Or.inr ⟨rfl,by omega⟩⟩
  exact align (r0.trans s0) rfl rfl (by omega) (by omega)

end OddSection

namespace OddSection

theorem square_bottomRight {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x+1 < h) (h1 : y=0) :
    Arc h (point h x y 0) (point h (x + 1) 0 0) := by
  by_cases cut : x = 0
  · have e0 : Arc h (point h x y 0) (point h (2*(h:ℤ)) (2*(h:ℤ)) 0) := by
      exact align (wrap_origin hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    have e1 : Arc h (point h (2*(h:ℤ)) (2*(h:ℤ)) 0) (point h (2*(h:ℤ)) 1 0) := by
      exact align (wrap_hhGreater hh (2*(h:ℤ)) (2*(h:ℤ)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    have e2 : Arc h (point h (2*(h:ℤ)) 1 0) (point h 1 0 0) := by
      exact align (wrap_hl_rest hh (2*(h:ℤ)) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    exact align ((e0.trans e1).trans e2) rfl rfl (by omega) (by omega)
  · have e0 : Arc h (point h x y 0) (point h (2*(h:ℤ) - x) (2*(h:ℤ)) 0) := by
      exact align (wrap_bottom hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    have e1 : Arc h (point h (2*(h:ℤ) - x) (2*(h:ℤ)) 0) (point h (2*(h:ℤ)) (x + 1) 0) := by
      exact align (wrap_hhGreater hh (2*(h:ℤ) - x) (2*(h:ℤ)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    have e2 : Arc h (point h (2*(h:ℤ)) (x + 1) 0) (point h (x + 1) 0 0) := by
      exact align (wrap_hl_rest hh (2*(h:ℤ)) (x + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    exact align ((e0.trans e1).trans e2) rfl rfl (by omega) (by omega)

theorem square_rowRight {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x+2 < h) (h1 : 1 ≤ y) (h2 : y ≤ x+1) :
    Arc h (point h x y 0) (point h (x + 2) y 0) := by
  by_cases cut : y = x + 1
  · have e0 : Arc h (point h x y 0) (point h (2*(h:ℤ) - y) (2*(h:ℤ) - y) 0) := by
      exact align (wrap_adj hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    have e1 : Arc h (point h (2*(h:ℤ) - y) (2*(h:ℤ) - y) 0) (point h (2*(h:ℤ) - y) (y + 1) 0) := by
      exact align (wrap_hhGreater hh (2*(h:ℤ) - y) (2*(h:ℤ) - y) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    have e2 : Arc h (point h (2*(h:ℤ) - y) (y + 1) 0) (point h (y + 1) y 0) := by
      exact align (wrap_hl_rest hh (2*(h:ℤ) - y) (y + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    exact align ((e0.trans e1).trans e2) rfl rfl (by omega) (by omega)
  · have e0 : Arc h (point h x y 0) (point h (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y) 0) := by
      exact align (wrap_diagLow hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    have e1 : Arc h (point h (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y) 0) (point h (2*(h:ℤ) - y) (x + 2) 0) := by
      exact align (wrap_hhGreater hh (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    have e2 : Arc h (point h (2*(h:ℤ) - y) (x + 2) 0) (point h (x + 2) y 0) := by
      exact align (wrap_hl_rest hh (2*(h:ℤ) - y) (x + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    exact align ((e0.trans e1).trans e2) rfl rfl (by omega) (by omega)

theorem square_colDown {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x+2 ≤ y) (h1 : y+1 < h) :
    Arc h (point h x y 0) (point h x (y - 2) 0) := by
  have e0 : Arc h (point h x y 0) (point h (2*(h:ℤ) - x) (2*(h:ℤ) - y + 1) 0) := by
    exact align (wrap_above hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e1 : Arc h (point h (2*(h:ℤ) - x) (2*(h:ℤ) - y + 1) 0) (point h (2*(h:ℤ) - y + 1) x 0) := by
    exact align (wrap_hhLower hh (2*(h:ℤ) - x) (2*(h:ℤ) - y + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e2 : Arc h (point h (2*(h:ℤ) - y + 1) x 0) (point h x (y - 2) 0) := by
    exact align (wrap_hl_less hh (2*(h:ℤ) - y + 1) x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact align ((e0.trans e1).trans e2) rfl rfl (by omega) (by omega)

theorem square_leftTop {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x=0) (h1 : y+1=h) :
    Arc h (point h x y 0) (point h 0 ((h:ℤ) - 2) 0) := by
  have e0 : Arc h (point h x y 0) (point h ((h:ℤ) + 1) (2*(h:ℤ)) 0) := by
    exact align (wrap_topzero hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e1 : Arc h (point h ((h:ℤ) + 1) (2*(h:ℤ)) 0) (point h (h:ℤ) (2*(h:ℤ)) 0) := by
    exact align (wrap_hhTwist hh ((h:ℤ) + 1) (2*(h:ℤ)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e2 : Arc h (point h (h:ℤ) (2*(h:ℤ)) 0) (point h 0 (h:ℤ) 0) := by
    exact align (wrap_hhleftEnd hh (h:ℤ) (2*(h:ℤ)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e3 : Arc h (point h 0 (h:ℤ) 0) (point h (h:ℤ) (2*(h:ℤ) - 1) 0) := by
    exact align (wrap_extra hh 0 (h:ℤ) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e4 : Arc h (point h (h:ℤ) (2*(h:ℤ) - 1) 0) (point h (2*(h:ℤ)) ((h:ℤ) + 1) 0) := by
    exact align (wrap_hhleft hh (h:ℤ) (2*(h:ℤ) - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e5 : Arc h (point h (2*(h:ℤ)) ((h:ℤ) + 1) 0) (point h ((h:ℤ) + 1) 0 0) := by
    exact align (wrap_hhLower hh (2*(h:ℤ)) ((h:ℤ) + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e6 : Arc h (point h ((h:ℤ) + 1) 0 0) (point h 0 ((h:ℤ) - 2) 0) := by
    exact align (wrap_hl_less hh ((h:ℤ) + 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact align ((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6) rfl rfl (by omega) (by omega)

theorem square_topDown {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : 1 ≤ x) (h1 : x+2 < h) (h2 : y+1=h) :
    Arc h (point h x y 0) (point h (x - 1) ((h:ℤ) - 3) 0) := by
  have e0 : Arc h (point h x y 0) (point h (2*(h:ℤ) - x + 1) ((h:ℤ) + 2) 0) := by
    exact align (wrap_top hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e1 : Arc h (point h (2*(h:ℤ) - x + 1) ((h:ℤ) + 2) 0) (point h ((h:ℤ) + 2) (x - 1) 0) := by
    exact align (wrap_hhLower hh (2*(h:ℤ) - x + 1) ((h:ℤ) + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e2 : Arc h (point h ((h:ℤ) + 2) (x - 1) 0) (point h (x - 1) ((h:ℤ) - 3) 0) := by
    exact align (wrap_hl_less hh ((h:ℤ) + 2) (x - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact align ((e0.trans e1).trans e2) rfl rfl (by omega) (by omega)

theorem square_topTurn {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x+2=h) (h1 : y+1=h) :
    Arc h (point h x y 0) (point h ((h:ℤ) - 3) ((h:ℤ) - 3) 0) := by
  have e0 : Arc h (point h x y 0) (point h (2*(h:ℤ) - x + 1) ((h:ℤ) + 2) 0) := by
    exact align (wrap_top hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e1 : Arc h (point h (2*(h:ℤ) - x + 1) ((h:ℤ) + 2) 0) (point h ((h:ℤ) + 2) (x - 1) 0) := by
    exact align (wrap_hhLower hh (2*(h:ℤ) - x + 1) ((h:ℤ) + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e2 : Arc h (point h ((h:ℤ) + 2) (x - 1) 0) (point h (x - 1) ((h:ℤ) - 3) 0) := by
    exact align (wrap_hl_less hh ((h:ℤ) + 2) (x - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact align ((e0.trans e1).trans e2) rfl rfl (by omega) (by omega)

theorem square_turnA {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x+2=h) (h1 : 1 ≤ y) (h2 : y+1 < h) :
    Arc h (point h x y 0) (point h (y - 1) ((h:ℤ) - 1) 0) := by
  have e0 : Arc h (point h x y 0) (point h (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y) 0) := by
    exact align (wrap_diagLow hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e1 : Arc h (point h (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y) 0) (point h (2*(h:ℤ) - y) (x + 2) 0) := by
    exact align (wrap_hhGreater hh (2*(h:ℤ) - x - 1) (2*(h:ℤ) - y) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e2 : Arc h (point h (2*(h:ℤ) - y) (x + 2) 0) (point h (h:ℤ) (y - 1) 0) := by
    exact align (wrap_hhhalf hh (2*(h:ℤ) - y) (x + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e3 : Arc h (point h (h:ℤ) (y - 1) 0) (point h (y - 1) ((h:ℤ) - 1) 0) := by
    exact align (wrap_hl_less hh (h:ℤ) (y - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact align (((e0.trans e1).trans e2).trans e3) rfl rfl (by omega) (by omega)

theorem square_turnB {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x+1=h) (h1 : y+2 < h) :
    Arc h (point h x y 0) (point h (y + 1) ((h:ℤ) - 2) 0) := by
  have e0 : Arc h (point h x y 0) (point h (h:ℤ) (2*x - y) 0) := by
    exact align (wrap_last hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e1 : Arc h (point h (h:ℤ) (2*x - y) 0) (point h (2*x - y + 1) ((h:ℤ) + 1) 0) := by
    exact align (wrap_hhleft hh (h:ℤ) (2*x - y) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e2 : Arc h (point h (2*x - y + 1) ((h:ℤ) + 1) 0) (point h ((h:ℤ) + 1) (2*(h:ℤ) - 2*x + y - 1) 0) := by
    exact align (wrap_hhLower hh (2*x - y + 1) ((h:ℤ) + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e3 : Arc h (point h ((h:ℤ) + 1) (2*(h:ℤ) - 2*x + y - 1) 0) (point h (2*(h:ℤ) - 2*x + y - 1) ((h:ℤ) - 2) 0) := by
    exact align (wrap_hl_less hh ((h:ℤ) + 1) (2*(h:ℤ) - 2*x + y - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact align (((e0.trans e1).trans e2).trans e3) rfl rfl (by omega) (by omega)

theorem square_peakB {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x+1=h) (h1 : y+2=h) :
    Arc h (point h x y 0) (point h ((h:ℤ) - 1) ((h:ℤ) - 1) 0) := by
  have e0 : Arc h (point h x y 0) (point h (h:ℤ) (2*x - y) 0) := by
    exact align (wrap_last hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e1 : Arc h (point h (h:ℤ) (2*x - y) 0) (point h (h:ℤ) ((h:ℤ) - 1) 0) := by
    exact align (wrap_hhhalf hh (h:ℤ) (2*x - y) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e2 : Arc h (point h (h:ℤ) ((h:ℤ) - 1) 0) (point h ((h:ℤ) - 1) ((h:ℤ) - 1) 0) := by
    exact align (wrap_hl_less hh (h:ℤ) ((h:ℤ) - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact align ((e0.trans e1).trans e2) rfl rfl (by omega) (by omega)

theorem square_peakA {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x+1=h) (h1 : y+1=h) :
    Arc h (point h x y 0) (point h ((h:ℤ) - 2) ((h:ℤ) - 1) 0) := by
  have e0 : Arc h (point h x y 0) (point h ((h:ℤ) + 1) ((h:ℤ) + 1) 0) := by
    exact align (wrap_lastdiag hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e1 : Arc h (point h ((h:ℤ) + 1) ((h:ℤ) + 1) 0) (point h ((h:ℤ) + 1) (h:ℤ) 0) := by
    exact align (wrap_hhGreater hh ((h:ℤ) + 1) ((h:ℤ) + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e2 : Arc h (point h ((h:ℤ) + 1) (h:ℤ) 0) (point h (h:ℤ) ((h:ℤ) - 2) 0) := by
    exact align (wrap_hhhalf hh ((h:ℤ) + 1) (h:ℤ) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e3 : Arc h (point h (h:ℤ) ((h:ℤ) - 2) 0) (point h ((h:ℤ) - 2) ((h:ℤ) - 1) 0) := by
    exact align (wrap_hl_less hh (h:ℤ) ((h:ℤ) - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact align (((e0.trans e1).trans e2).trans e3) rfl rfl (by omega) (by omega)

end OddSection


namespace OddSection

abbrev Link (h : ℕ) (x y X Y : ℤ) := Arc h (point h x y 0) (point h X Y 0)

theorem rowSlide {h : ℕ} (hh : 5 ≤ h) {n : ℤ} (hn : n+1=h) (x y r : ℤ)
    (xl : 0 ≤ x) (xr : x ≤ r) (ru : r ≤ n) (yl : 0 ≤ y) (ys : y ≤ x+1)
    (par : y=0 ∨ (r-x)%2=0) : Link h x y r y := by
  by_cases eq : x=r
  · subst r
    exact Arc.refl _
  by_cases zero : y=0
  · subst y
    have front := square_bottomRight hh x 0 xl (by omega) (by omega) (by omega) (by omega) rfl
    exact front.trans (rowSlide hh hn (x+1) 0 r (by omega) (by omega) ru (by omega) (by omega) (Or.inl rfl))
  · have front := square_rowRight hh x y xl (by omega) yl (by omega) (by omega) (by omega) ys
    exact front.trans (rowSlide hh hn (x+2) y r (by omega) (by omega) ru yl (by omega)
      (Or.inr (by omega)))
termination_by (r-x).toNat
decreasing_by all_goals omega

theorem colSlide {h : ℕ} (hh : 5 ≤ h) {n : ℤ} (hn : n+1=h) (x y v : ℤ)
    (xl : 0 ≤ x) (xv : x ≤ v) (vy : v ≤ y) (yu : y < n) (par : (y-v)%2=0) :
    Link h x y x v := by
  by_cases eq : v=y
  · subst y
    exact Arc.refl _
  have front := square_colDown hh x y xl (by omega) (by omega) (by omega) (by omega) (by omega)
  exact front.trans (colSlide hh hn x (y-2) v xl xv (by omega) (by omega) (by omega))
termination_by (y-v).toNat
decreasing_by omega

theorem foldToRow {h : ℕ} (hh : 5 ≤ h) {n : ℤ} (hn : n+1=h) (x y r v : ℤ)
    (xl : 0 ≤ x) (xv : x ≤ v) (vy : v ≤ y) (yu : y < n) (vc : (y-v)%2=0)
    (vx : v ≤ x+1) (xr : x ≤ r) (ru : r ≤ n) (rc : v=0 ∨ (r-x)%2=0) :
    Link h x y r v :=
  (colSlide hh hn x y v xl xv vy yu vc).trans
    (rowSlide hh hn x v r xl xr ru (by omega) vx rc)


theorem bOther {h : ℕ} (hh : 5 ≤ h) {n : ℤ} (hn : n+1=h) (j : ℤ)
    (jl : 0 ≤ j) (ju : j+2 ≤ n) (par : (n-j)%2=1) : Link h n j n (j+2) := by
  have t := square_turnB hh n j (by omega) (by omega) jl (by omega) (by omega) (by omega)
  have f := foldToRow hh hn (j+1) (n-1) n (j+2) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
  exact t.trans (align f rfl (by omega) rfl rfl)

theorem bSame {h : ℕ} (hh : 5 ≤ h) {n : ℤ} (hn : n+1=h) (j : ℤ)
    (jl : 0 ≤ j) (ju : j+2 ≤ n) (par : (n-j)%2=0) : Link h n j (n-1) (j+1) := by
  have t := square_turnB hh n j (by omega) (by omega) jl (by omega) (by omega) (by omega)
  have f := foldToRow hh hn (j+1) (n-1) (n-1) (j+1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
  exact t.trans (align f rfl (by omega) rfl rfl)

private theorem aInside {h : ℕ} (hh : 5 ≤ h) {n : ℤ} (hn : n+1=h) (j : ℤ)
    (jl : 2 ≤ j) (ju : j < n) : Link h (n-1) j (j-2) (n-2) := by
  have t := square_turnA hh (n-1) j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have u := square_topDown hh (j-1) n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact align (t.trans (align u rfl (by omega) rfl rfl)) rfl rfl (by omega) (by omega)

theorem aSame {h : ℕ} (hh : 5 ≤ h) {n : ℤ} (hn : n+1=h) (j : ℤ)
    (jl : 2 ≤ j) (ju : j ≤ n) (par : (n-j)%2=0) : Link h (n-1) j n (j-2) := by
  by_cases top : j=n
  · subst j
    have t := square_topTurn hh (n-1) n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have f := rowSlide hh hn (n-2) (n-2) n (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    exact t.trans (align f (by omega) (by omega) rfl rfl)
  · exact (aInside hh hn j jl (by omega)).trans
      (foldToRow hh hn (j-2) (n-2) n (j-2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)))

theorem aOther {h : ℕ} (hh : 5 ≤ h) {n : ℤ} (hn : n+1=h) (j : ℤ)
    (jl : 2 ≤ j) (ju : j < n) (par : (n-j)%2=1) : Link h (n-1) j (n-1) (j-1) := by
  exact (aInside hh hn j jl ju).trans
    (foldToRow hh hn (j-2) (n-2) (n-1) (j-1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)))

end OddSection


namespace OddSection

private theorem bOtherGood {h : ℕ} (hh : 5 ≤ h) {n : ℤ} (hn : n+1=h) (j : ℤ)
    (jl : 0 ≤ j) (ju : j ≤ n) (par : (n-j)%2=1) : Link h n j n n := by
  by_cases top : j+1=n
  · have t := square_peakB hh n j (by omega) (by omega) jl (by omega) (by omega) (by omega)
    exact align t rfl rfl (by omega) (by omega)
  · exact (bOther hh hn j jl (by omega) par).trans (bOtherGood hh hn (j+2) (by omega) (by omega) (by omega))
termination_by (n-j).toNat
decreasing_by omega

private theorem bSameDown {h : ℕ} (hh : 5 ≤ h) {n : ℤ} (hn : n+1=h) (j : ℤ)
    (jl : 0 ≤ j) (ju : j+2 ≤ n) (par : (n-j)%2=0) : Link h n (j+2) n j := by
  by_cases top : j+2=n
  · have t := square_peakA hh n n (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have a := aSame hh hn n (by omega) (by omega) (by omega)
    exact align ((align t rfl rfl (show (h:ℤ)-2 = n-1 by omega) (show (h:ℤ)-1=n by omega)).trans a)
      rfl (by omega) rfl (by omega)
  · have b := bSame hh hn (j+2) (by omega) (by omega) (by omega)
    have turn := aOther hh hn (j+3) (by omega) (by omega) (by omega)
    have back := aSame hh hn (j+2) (by omega) (by omega) (by omega)
    exact align ((b.trans (align turn rfl (by omega) rfl (show j+3-1=j+2 by omega))).trans back) rfl rfl rfl (by omega)

private theorem bSameGood {h : ℕ} (hh : 5 ≤ h) {n : ℤ} (hn : n+1=h) (j : ℤ)
    (jl : 0 ≤ j) (ju : j ≤ n) (par : (n-j)%2=0) : Link h n j n n := by
  by_cases top : j=n
  · subst j
    exact Arc.refl _
  · exact (bSameDown hh hn j jl (by omega) par).symm.trans
      (bSameGood hh hn (j+2) (by omega) (by omega) (by omega))
termination_by (n-j).toNat
decreasing_by omega

private theorem bGood {h : ℕ} (hh : 5 ≤ h) {n : ℤ} (hn : n+1=h) (j : ℤ)
    (jl : 0 ≤ j) (ju : j ≤ n) : Link h n j n n := by
  by_cases par : (n-j)%2=0
  · exact bSameGood hh hn j jl ju par
  · exact bOtherGood hh hn j jl ju (by omega)

private theorem aGood {h : ℕ} (hh : 5 ≤ h) {n : ℤ} (hn : n+1=h) (j : ℤ)
    (jl : 0 ≤ j) (ju : j ≤ n) : Link h (n-1) j n n := by
  by_cases z : j=0
  · subst j
    exact (rowSlide hh hn (n-1) 0 n (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl)).trans
      (bGood hh hn 0 (by omega) (by omega))
  by_cases par : (n-j)%2=0
  · by_cases sm : j=1
    · subst j
      have t := square_turnA hh (n-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have u := square_leftTop hh 0 n (by omega) (by omega) (by omega) (by omega) rfl (by omega)
      have f := foldToRow hh hn 0 (n-1) n 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl rfl)
      exact ((t.trans (align u (by omega) (by omega) rfl rfl)).trans (align f rfl (by omega) rfl rfl)).trans
        (bGood hh hn 0 (by omega) (by omega))
    · exact (aSame hh hn j (by omega) ju par).trans (bGood hh hn (j-2) (by omega) (by omega))
  · have b := bSame hh hn (j-1) (by omega) (by omega) (by omega)
    exact (align b rfl rfl rfl (show j-1+1=j by omega)).symm.trans (bGood hh hn (j-1) (by omega) (by omega))

private theorem interiorGood {h : ℕ} (hh : 5 ≤ h) {n : ℤ} (hn : n+1=h) (x y : ℤ)
    (xl : 0 ≤ x) (xu : x ≤ n) (yl : 0 ≤ y) (yu : y < n) : Link h x y n n := by
  let r := if (n-x)%2=0 then n else n-1
  have terminal : r=n ∨ r=n-1 := by dsimp [r]; split <;> omega
  have xr : x ≤ r := by dsimp [r]; split <;> omega
  have par : (r-x)%2=0 := by dsimp [r]; split <;> omega
  have good (v : ℤ) (vl : 0 ≤ v) (vu : v ≤ n) : Link h r v n n := by
    rcases terminal with eq | eq
    · rw [eq]; exact bGood hh hn v vl vu
    · rw [eq]; exact aGood hh hn v vl vu
  by_cases horizontal : y ≤ x+1
  · exact (rowSlide hh hn x y r xl xr (by omega) yl horizontal (Or.inr par)).trans (good y yl yu.le)
  · let v := if (y-x)%2=0 then x else x+1
    have vlim : x ≤ v ∧ v ≤ x+1 ∧ (y-v)%2=0 := by dsimp [v]; split <;> omega
    exact (foldToRow hh hn x y r v xl vlim.1 (by omega) yu vlim.2.2 vlim.2.1 xr (by omega) (Or.inr par)).trans
      (good v (by omega) (by omega))

theorem squareGood {h : ℕ} (hh : 5 ≤ h) {n : ℤ} (hn : n+1=h) (x y : ℤ)
    (xl : 0 ≤ x) (xu : x ≤ n) (yl : 0 ≤ y) (yu : y ≤ n) : Link h x y n n := by
  by_cases interior : y < n
  · exact interiorGood hh hn x y xl xu yl interior
  have top : y=n := by omega
  subst y
  by_cases b : x=n
  · subst x
    exact Arc.refl _
  by_cases a : x=n-1
  · subst x
    exact aGood hh hn n (by omega) (by omega)
  by_cases z : x=0
  · subst x
    have t := square_leftTop hh 0 n (by omega) (by omega) (by omega) (by omega) rfl (by omega)
    exact t.trans (interiorGood hh hn _ _ (by omega) (by omega) (by omega) (by omega))
  · have t := square_topDown hh x n xl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact t.trans (interiorGood hh hn _ _ (by omega) (by omega) (by omega) (by omega))

theorem squareBase {h : ℕ} (hh : 5 ≤ h) (x y : ℤ)
    (xl : 0 ≤ x) (xu : x < h) (yl : 0 ≤ y) (yu : y < h) : Link h x y 0 0 := by
  let n : ℤ := h-1
  have hn : n+1=h := by dsimp [n]; omega
  exact (squareGood hh hn x y xl (by omega) yl (by omega)).trans
    (squareGood hh hn 0 0 (by omega) (by omega) (by omega) (by omega)).symm

end OddSection

namespace OddSection

theorem finish_extra {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x=0) (h1 : y=h) :
    Link h x y 0 0 := by
  have e0 : Arc h (point h x y 0) (point h (h:ℤ) (2*(h:ℤ) - 1) 0) := by
    exact align (wrap_extra hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e1 : Arc h (point h (h:ℤ) (2*(h:ℤ) - 1) 0) (point h (2*(h:ℤ)) ((h:ℤ) + 1) 0) := by
    exact align (wrap_hhleft hh (h:ℤ) (2*(h:ℤ) - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e2 : Arc h (point h (2*(h:ℤ)) ((h:ℤ) + 1) 0) (point h ((h:ℤ) + 1) 0 0) := by
    exact align (wrap_hhLower hh (2*(h:ℤ)) ((h:ℤ) + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e3 : Arc h (point h ((h:ℤ) + 1) 0 0) (point h 0 ((h:ℤ) - 2) 0) := by
    exact align (wrap_hl_less hh ((h:ℤ) + 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact (((e0.trans e1).trans e2).trans e3).trans (squareBase hh _ _ (by omega) (by omega) (by omega) (by omega))

theorem finish_hl_less {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : (h:ℤ) ≤ x) (h1 : y < h) (h2 : y < 2*(h:ℤ)-x) :
    Link h x y 0 0 := by
  have e0 : Arc h (point h x y 0) (point h y (2*(h:ℤ) - x - 1) 0) := by
    exact align (wrap_hl_less hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact e0.trans (squareBase hh _ _ (by omega) (by omega) (by omega) (by omega))

theorem finish_hhhalf {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : (h:ℤ) ≤ x) (h1 : x < 2*(h:ℤ)) (h2 : y=h) :
    Link h x y 0 0 := by
  have e0 : Arc h (point h x y 0) (point h (h:ℤ) (2*(h:ℤ) - x - 1) 0) := by
    exact align (wrap_hhhalf hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e1 : Arc h (point h (h:ℤ) (2*(h:ℤ) - x - 1) 0) (point h (2*(h:ℤ) - x - 1) ((h:ℤ) - 1) 0) := by
    exact align (wrap_hl_less hh (h:ℤ) (2*(h:ℤ) - x - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact (e0.trans e1).trans (squareBase hh _ _ (by omega) (by omega) (by omega) (by omega))

theorem finish_hhleft {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x=h) (h1 : (h:ℤ) < y) (h2 : y < 2*(h:ℤ)) :
    Link h x y 0 0 := by
  have e0 : Arc h (point h x y 0) (point h (y + 1) ((h:ℤ) + 1) 0) := by
    exact align (wrap_hhleft hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e1 : Arc h (point h (y + 1) ((h:ℤ) + 1) 0) (point h ((h:ℤ) + 1) (2*(h:ℤ) - y - 1) 0) := by
    exact align (wrap_hhLower hh (y + 1) ((h:ℤ) + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e2 : Arc h (point h ((h:ℤ) + 1) (2*(h:ℤ) - y - 1) 0) (point h (2*(h:ℤ) - y - 1) ((h:ℤ) - 2) 0) := by
    exact align (wrap_hl_less hh ((h:ℤ) + 1) (2*(h:ℤ) - y - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact ((e0.trans e1).trans e2).trans (squareBase hh _ _ (by omega) (by omega) (by omega) (by omega))

theorem finish_hhleftEnd {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x=h) (h1 : y=2*(h:ℤ)) :
    Link h x y 0 0 := by
  have e0 : Arc h (point h x y 0) (point h 0 (h:ℤ) 0) := by
    exact align (wrap_hhleftEnd hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e1 : Arc h (point h 0 (h:ℤ) 0) (point h (h:ℤ) (2*(h:ℤ) - 1) 0) := by
    exact align (wrap_extra hh 0 (h:ℤ) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e2 : Arc h (point h (h:ℤ) (2*(h:ℤ) - 1) 0) (point h (2*(h:ℤ)) ((h:ℤ) + 1) 0) := by
    exact align (wrap_hhleft hh (h:ℤ) (2*(h:ℤ) - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e3 : Arc h (point h (2*(h:ℤ)) ((h:ℤ) + 1) 0) (point h ((h:ℤ) + 1) 0 0) := by
    exact align (wrap_hhLower hh (2*(h:ℤ)) ((h:ℤ) + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e4 : Arc h (point h ((h:ℤ) + 1) 0 0) (point h 0 ((h:ℤ) - 2) 0) := by
    exact align (wrap_hl_less hh ((h:ℤ) + 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact ((((e0.trans e1).trans e2).trans e3).trans e4).trans (squareBase hh _ _ (by omega) (by omega) (by omega) (by omega))

theorem finish_hl_rest {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : (h:ℤ) ≤ x) (h1 : y < h) (h2 : 2*(h:ℤ)-x ≤ y) :
    Link h x y 0 0 := by
  have e0 : Arc h (point h x y 0) (point h y (2*(h:ℤ) - x) 0) := by
    exact align (wrap_hl_rest hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact e0.trans (squareBase hh _ _ (by omega) (by omega) (by omega) (by omega))

theorem finish_hhGreater {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : (h:ℤ) < x) (h1 : x ≤ y) (h2 : x ≠ (h:ℤ)+1 ∨ y ≠ 2*(h:ℤ)) :
    Link h x y 0 0 := by
  by_cases cut : x = (h:ℤ) + 1
  · have e0 : Arc h (point h x y 0) (point h y (2*(h:ℤ) - x + 1) 0) := by
      exact align (wrap_hhGreater hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    have e1 : Arc h (point h y (2*(h:ℤ) - x + 1) 0) (point h (h:ℤ) (2*(h:ℤ) - y - 1) 0) := by
      exact align (wrap_hhhalf hh y (2*(h:ℤ) - x + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    have e2 : Arc h (point h (h:ℤ) (2*(h:ℤ) - y - 1) 0) (point h (2*(h:ℤ) - y - 1) ((h:ℤ) - 1) 0) := by
      exact align (wrap_hl_less hh (h:ℤ) (2*(h:ℤ) - y - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    exact ((e0.trans e1).trans e2).trans (squareBase hh _ _ (by omega) (by omega) (by omega) (by omega))
  · have e0 : Arc h (point h x y 0) (point h y (2*(h:ℤ) - x + 1) 0) := by
      exact align (wrap_hhGreater hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    have e1 : Arc h (point h y (2*(h:ℤ) - x + 1) 0) (point h (2*(h:ℤ) - x + 1) (2*(h:ℤ) - y) 0) := by
      exact align (wrap_hl_rest hh y (2*(h:ℤ) - x + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
    exact (e0.trans e1).trans (squareBase hh _ _ (by omega) (by omega) (by omega) (by omega))

theorem finish_hhTwist {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x=(h:ℤ)+1) (h1 : y=2*(h:ℤ)) :
    Link h x y 0 0 := by
  have e0 : Arc h (point h x y 0) (point h (h:ℤ) y 0) := by
    exact align (wrap_hhTwist hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e1 : Arc h (point h (h:ℤ) y 0) (point h 0 (h:ℤ) 0) := by
    exact align (wrap_hhleftEnd hh (h:ℤ) y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e2 : Arc h (point h 0 (h:ℤ) 0) (point h (h:ℤ) (2*(h:ℤ) - 1) 0) := by
    exact align (wrap_extra hh 0 (h:ℤ) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e3 : Arc h (point h (h:ℤ) (2*(h:ℤ) - 1) 0) (point h (2*(h:ℤ)) ((h:ℤ) + 1) 0) := by
    exact align (wrap_hhleft hh (h:ℤ) (2*(h:ℤ) - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e4 : Arc h (point h (2*(h:ℤ)) ((h:ℤ) + 1) 0) (point h ((h:ℤ) + 1) 0 0) := by
    exact align (wrap_hhLower hh (2*(h:ℤ)) ((h:ℤ) + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e5 : Arc h (point h ((h:ℤ) + 1) 0 0) (point h 0 ((h:ℤ) - 2) 0) := by
    exact align (wrap_hl_less hh ((h:ℤ) + 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact (((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans (squareBase hh _ _ (by omega) (by omega) (by omega) (by omega))

theorem finish_hhLower {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : (h:ℤ) < y) (h1 : y < x) :
    Link h x y 0 0 := by
  have e0 : Arc h (point h x y 0) (point h y (2*(h:ℤ) - x) 0) := by
    exact align (wrap_hhLower hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e1 : Arc h (point h y (2*(h:ℤ) - x) 0) (point h (2*(h:ℤ) - x) (2*(h:ℤ) - y - 1) 0) := by
    exact align (wrap_hl_less hh y (2*(h:ℤ) - x) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact (e0.trans e1).trans (squareBase hh _ _ (by omega) (by omega) (by omega) (by omega))

theorem finish_hhhalfLast {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ)) (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (h0 : x=2*(h:ℤ)) (h1 : y=h) :
    Link h x y 0 0 := by
  have e0 : Arc h (point h x y 0) (point h (h:ℤ) 0 0) := by
    exact align (wrap_hhhalfLast hh x y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  have e1 : Arc h (point h (h:ℤ) 0 0) (point h 0 ((h:ℤ) - 1) 0) := by
    exact align (wrap_hl_less hh (h:ℤ) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) rfl rfl (by omega) (by omega)
  exact (e0.trans e1).trans (squareBase hh _ _ (by omega) (by omega) (by omega) (by omega))

theorem highBase {h : ℕ} (hh : 5 ≤ h) (x y : ℤ) (xl : 0 ≤ x) (xu : x ≤ 2*(h:ℤ))
    (yl : 0 ≤ y) (yu : y ≤ 2*(h:ℤ)) (high : (h:ℤ) ≤ x) : Link h x y 0 0 := by
  by_cases low : y < h
  · by_cases less : y < 2*(h:ℤ)-x
    · exact finish_hl_less hh x y xl xu yl yu (by omega) (by omega) (by omega)
    · exact finish_hl_rest hh x y xl xu yl yu (by omega) (by omega) (by omega)
  by_cases half : y=h
  · by_cases last : x=2*(h:ℤ)
    · exact finish_hhhalfLast hh x y xl xu yl yu (by omega) (by omega)
    · exact finish_hhhalf hh x y xl xu yl yu (by omega) (by omega) (by omega)
  by_cases left : x=h
  · by_cases last : y=2*(h:ℤ)
    · exact finish_hhleftEnd hh x y xl xu yl yu (by omega) (by omega)
    · exact finish_hhleft hh x y xl xu yl yu (by omega) (by omega) (by omega)
  by_cases twist : x=(h:ℤ)+1 ∧ y=2*(h:ℤ)
  · exact finish_hhTwist hh x y xl xu yl yu (by omega) (by omega)
  by_cases gt : x ≤ y
  · exact finish_hhGreater hh x y xl xu yl yu (by omega) (by omega) (by omega)
  · exact finish_hhLower hh x y xl xu yl yu (by omega) (by omega)

end OddSection


open Function OMA.S_mo_510810
namespace OddSection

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

theorem forward {h : ℕ} (hh : 0 < h) {a b : Vertex h} (e : Arc h a b) :
    ∃ k : ℕ, (step (2*h+1))^[k] a = b := by
  let : NeZero (2*h+1) := ⟨by omega⟩
  induction e with
  | rel x y r => exact ⟨1,r⟩
  | refl x => exact ⟨0,rfl⟩
  | symm x y _ ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨p,hp,period⟩ := mem_periodicPts.mp ((inj (2*h+1)).mem_periodicPts x)
    have bound : k ≤ p*k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ p by omega)
    exact ⟨p*k-k,by rw [← hk,← iterate_add_apply,Nat.sub_add_cancel bound]; exact period.mul_const k⟩
  | trans x y z _ _ ih ih' =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨j,hj⟩ := ih'
    exact ⟨j+k,by rw [iterate_add_apply,hk,hj]⟩


private theorem alongIterate {h : ℕ} (u : Vertex h) (k : ℕ) :
    Arc h u ((step (2*h+1))^[k] u) := by
  induction k with
  | zero => exact Arc.refl _
  | succ k ih =>
    rw [iterate_succ_apply']
    exact ih.trans (Relation.EqvGen.rel _ _ rfl)

private theorem knownMove {h : ℕ} {u v : Vertex h} (k : ℕ)
    (e : (step (2*h+1))^[k] u = v) : Arc h u v := e ▸ alongIterate u k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem small3 (b c : ZMod 3) : ∃ k : ℕ, (step 3)^[k] (0,0,0) = (b,c,0) := by
  have p0 : Arc 1 (0,0,0) (0,0,0) := Arc.refl _
  have p1 : Arc 1 (0,0,0) (2,2,0) := p0.trans (knownMove 7 (by decide))
  have p2 : Arc 1 (0,0,0) (1,2,0) := p1.trans (knownMove 5 (by decide))
  have p3 : Arc 1 (0,0,0) (0,1,0) := p2.trans (knownMove 2 (by decide))
  have p4 : Arc 1 (0,0,0) (1,1,0) := p3.trans (knownMove 5 (by decide))
  have p5 : Arc 1 (0,0,0) (2,1,0) := p4.trans (knownMove 3 (by decide))
  have p6 : Arc 1 (0,0,0) (1,0,0) := p5.trans (knownMove 1 (by decide))
  have p7 : Arc 1 (0,0,0) (0,2,0) := p6.trans (knownMove 2 (by decide))
  have p8 : Arc 1 (0,0,0) (2,0,0) := p7.trans (knownMove 1 (by decide))
  apply forward (h := 1) (by decide)
  fin_cases b <;> fin_cases c <;> assumption

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem small5 (b c : ZMod 5) : ∃ k : ℕ, (step 5)^[k] (0,0,0) = (b,c,0) := by
  have p0 : Arc 2 (0,0,0) (0,0,0) := Arc.refl _
  have p1 : Arc 2 (0,0,0) (4,4,0) := p0.trans (knownMove 15 (by decide))
  have p2 : Arc 2 (0,0,0) (4,1,0) := p1.trans (knownMove 4 (by decide))
  have p3 : Arc 2 (0,0,0) (1,0,0) := p2.trans (knownMove 1 (by decide))
  have p4 : Arc 2 (0,0,0) (2,2,0) := p3.trans (knownMove 13 (by decide))
  have p5 : Arc 2 (0,0,0) (2,1,0) := p4.trans (knownMove 7 (by decide))
  have p6 : Arc 2 (0,0,0) (3,1,0) := p5.trans (knownMove 3 (by decide))
  have p7 : Arc 2 (0,0,0) (1,1,0) := p6.trans (knownMove 4 (by decide))
  have p8 : Arc 2 (0,0,0) (3,3,0) := p7.trans (knownMove 10 (by decide))
  have p9 : Arc 2 (0,0,0) (3,2,0) := p8.trans (knownMove 7 (by decide))
  have p10 : Arc 2 (0,0,0) (4,2,0) := p9.trans (knownMove 3 (by decide))
  have p11 : Arc 2 (0,0,0) (2,0,0) := p10.trans (knownMove 1 (by decide))
  have p12 : Arc 2 (0,0,0) (0,3,0) := p11.trans (knownMove 2 (by decide))
  have p13 : Arc 2 (0,0,0) (1,4,0) := p12.trans (knownMove 3 (by decide))
  have p14 : Arc 2 (0,0,0) (0,1,0) := p13.trans (knownMove 2 (by decide))
  have p15 : Arc 2 (0,0,0) (1,2,0) := p14.trans (knownMove 3 (by decide))
  have p16 : Arc 2 (0,0,0) (3,4,0) := p15.trans (knownMove 11 (by decide))
  have p17 : Arc 2 (0,0,0) (2,4,0) := p16.trans (knownMove 8 (by decide))
  have p18 : Arc 2 (0,0,0) (0,2,0) := p17.trans (knownMove 2 (by decide))
  have p19 : Arc 2 (0,0,0) (1,3,0) := p18.trans (knownMove 3 (by decide))
  have p20 : Arc 2 (0,0,0) (2,3,0) := p19.trans (knownMove 8 (by decide))
  have p21 : Arc 2 (0,0,0) (4,3,0) := p20.trans (knownMove 10 (by decide))
  have p22 : Arc 2 (0,0,0) (3,0,0) := p21.trans (knownMove 1 (by decide))
  have p23 : Arc 2 (0,0,0) (0,4,0) := p22.trans (knownMove 2 (by decide))
  have p24 : Arc 2 (0,0,0) (4,0,0) := p23.trans (knownMove 1 (by decide))
  apply forward (h := 2) (by decide)
  fin_cases b <;> fin_cases c <;> assumption

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem small7 (b c : ZMod 7) : ∃ k : ℕ, (step 7)^[k] (0,0,0) = (b,c,0) := by
  have p0 : Arc 3 (0,0,0) (0,0,0) := Arc.refl _
  have p1 : Arc 3 (0,0,0) (6,6,0) := p0.trans (knownMove 21 (by decide))
  have p2 : Arc 3 (0,0,0) (6,1,0) := p1.trans (knownMove 4 (by decide))
  have p3 : Arc 3 (0,0,0) (1,0,0) := p2.trans (knownMove 1 (by decide))
  have p4 : Arc 3 (0,0,0) (5,6,0) := p3.trans (knownMove 22 (by decide))
  have p5 : Arc 3 (0,0,0) (6,2,0) := p4.trans (knownMove 7 (by decide))
  have p6 : Arc 3 (0,0,0) (2,0,0) := p5.trans (knownMove 1 (by decide))
  have p7 : Arc 3 (0,0,0) (3,4,0) := p6.trans (knownMove 19 (by decide))
  have p8 : Arc 3 (0,0,0) (5,4,0) := p7.trans (knownMove 13 (by decide))
  have p9 : Arc 3 (0,0,0) (4,1,0) := p8.trans (knownMove 4 (by decide))
  have p10 : Arc 3 (0,0,0) (5,1,0) := p9.trans (knownMove 3 (by decide))
  have p11 : Arc 3 (0,0,0) (1,1,0) := p10.trans (knownMove 4 (by decide))
  have p12 : Arc 3 (0,0,0) (4,5,0) := p11.trans (knownMove 19 (by decide))
  have p13 : Arc 3 (0,0,0) (5,3,0) := p12.trans (knownMove 10 (by decide))
  have p14 : Arc 3 (0,0,0) (6,3,0) := p13.trans (knownMove 3 (by decide))
  have p15 : Arc 3 (0,0,0) (3,0,0) := p14.trans (knownMove 1 (by decide))
  have p16 : Arc 3 (0,0,0) (0,4,0) := p15.trans (knownMove 2 (by decide))
  have p17 : Arc 3 (0,0,0) (1,5,0) := p16.trans (knownMove 3 (by decide))
  have p18 : Arc 3 (0,0,0) (2,6,0) := p17.trans (knownMove 3 (by decide))
  have p19 : Arc 3 (0,0,0) (0,2,0) := p18.trans (knownMove 2 (by decide))
  have p20 : Arc 3 (0,0,0) (1,3,0) := p19.trans (knownMove 3 (by decide))
  have p21 : Arc 3 (0,0,0) (2,4,0) := p20.trans (knownMove 3 (by decide))
  have p22 : Arc 3 (0,0,0) (4,6,0) := p21.trans (knownMove 14 (by decide))
  have p23 : Arc 3 (0,0,0) (3,6,0) := p22.trans (knownMove 11 (by decide))
  have p24 : Arc 3 (0,0,0) (0,3,0) := p23.trans (knownMove 2 (by decide))
  have p25 : Arc 3 (0,0,0) (1,4,0) := p24.trans (knownMove 3 (by decide))
  have p26 : Arc 3 (0,0,0) (2,5,0) := p25.trans (knownMove 3 (by decide))
  have p27 : Arc 3 (0,0,0) (3,5,0) := p26.trans (knownMove 11 (by decide))
  have p28 : Arc 3 (0,0,0) (6,4,0) := p27.trans (knownMove 13 (by decide))
  have p29 : Arc 3 (0,0,0) (4,0,0) := p28.trans (knownMove 1 (by decide))
  have p30 : Arc 3 (0,0,0) (0,5,0) := p29.trans (knownMove 2 (by decide))
  have p31 : Arc 3 (0,0,0) (1,6,0) := p30.trans (knownMove 3 (by decide))
  have p32 : Arc 3 (0,0,0) (0,1,0) := p31.trans (knownMove 2 (by decide))
  have p33 : Arc 3 (0,0,0) (5,5,0) := p32.trans (knownMove 19 (by decide))
  have p34 : Arc 3 (0,0,0) (5,2,0) := p33.trans (knownMove 7 (by decide))
  have p35 : Arc 3 (0,0,0) (2,1,0) := p34.trans (knownMove 4 (by decide))
  have p36 : Arc 3 (0,0,0) (3,3,0) := p35.trans (knownMove 16 (by decide))
  have p37 : Arc 3 (0,0,0) (3,2,0) := p36.trans (knownMove 10 (by decide))
  have p38 : Arc 3 (0,0,0) (4,2,0) := p37.trans (knownMove 3 (by decide))
  have p39 : Arc 3 (0,0,0) (2,2,0) := p38.trans (knownMove 7 (by decide))
  have p40 : Arc 3 (0,0,0) (4,4,0) := p39.trans (knownMove 13 (by decide))
  have p41 : Arc 3 (0,0,0) (4,3,0) := p40.trans (knownMove 10 (by decide))
  have p42 : Arc 3 (0,0,0) (3,1,0) := p41.trans (knownMove 7 (by decide))
  have p43 : Arc 3 (0,0,0) (1,2,0) := p42.trans (knownMove 10 (by decide))
  have p44 : Arc 3 (0,0,0) (2,3,0) := p43.trans (knownMove 3 (by decide))
  have p45 : Arc 3 (0,0,0) (6,5,0) := p44.trans (knownMove 16 (by decide))
  have p46 : Arc 3 (0,0,0) (5,0,0) := p45.trans (knownMove 1 (by decide))
  have p47 : Arc 3 (0,0,0) (0,6,0) := p46.trans (knownMove 2 (by decide))
  have p48 : Arc 3 (0,0,0) (6,0,0) := p47.trans (knownMove 1 (by decide))
  apply forward (h := 3) (by decide)
  fin_cases b <;> fin_cases c <;> assumption

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem small9 (b c : ZMod 9) : ∃ k : ℕ, (step 9)^[k] (0,0,0) = (b,c,0) := by
  have p0 : Arc 4 (0,0,0) (0,0,0) := Arc.refl _
  have p1 : Arc 4 (0,0,0) (8,8,0) := p0.trans (knownMove 27 (by decide))
  have p2 : Arc 4 (0,0,0) (8,1,0) := p1.trans (knownMove 4 (by decide))
  have p3 : Arc 4 (0,0,0) (1,0,0) := p2.trans (knownMove 1 (by decide))
  have p4 : Arc 4 (0,0,0) (7,8,0) := p3.trans (knownMove 28 (by decide))
  have p5 : Arc 4 (0,0,0) (8,2,0) := p4.trans (knownMove 7 (by decide))
  have p6 : Arc 4 (0,0,0) (2,0,0) := p5.trans (knownMove 1 (by decide))
  have p7 : Arc 4 (0,0,0) (6,8,0) := p6.trans (knownMove 28 (by decide))
  have p8 : Arc 4 (0,0,0) (8,3,0) := p7.trans (knownMove 10 (by decide))
  have p9 : Arc 4 (0,0,0) (3,0,0) := p8.trans (knownMove 1 (by decide))
  have p10 : Arc 4 (0,0,0) (4,6,0) := p9.trans (knownMove 25 (by decide))
  have p11 : Arc 4 (0,0,0) (7,5,0) := p10.trans (knownMove 16 (by decide))
  have p12 : Arc 4 (0,0,0) (5,1,0) := p11.trans (knownMove 4 (by decide))
  have p13 : Arc 4 (0,0,0) (1,2,0) := p12.trans (knownMove 10 (by decide))
  have p14 : Arc 4 (0,0,0) (6,6,0) := p13.trans (knownMove 22 (by decide))
  have p15 : Arc 4 (0,0,0) (6,3,0) := p14.trans (knownMove 10 (by decide))
  have p16 : Arc 4 (0,0,0) (3,2,0) := p15.trans (knownMove 7 (by decide))
  have p17 : Arc 4 (0,0,0) (4,4,0) := p16.trans (knownMove 19 (by decide))
  have p18 : Arc 4 (0,0,0) (4,3,0) := p17.trans (knownMove 13 (by decide))
  have p19 : Arc 4 (0,0,0) (5,3,0) := p18.trans (knownMove 3 (by decide))
  have p20 : Arc 4 (0,0,0) (3,3,0) := p19.trans (knownMove 10 (by decide))
  have p21 : Arc 4 (0,0,0) (5,5,0) := p20.trans (knownMove 16 (by decide))
  have p22 : Arc 4 (0,0,0) (5,4,0) := p21.trans (knownMove 13 (by decide))
  have p23 : Arc 4 (0,0,0) (4,2,0) := p22.trans (knownMove 10 (by decide))
  have p24 : Arc 4 (0,0,0) (2,3,0) := p23.trans (knownMove 13 (by decide))
  have p25 : Arc 4 (0,0,0) (3,4,0) := p24.trans (knownMove 3 (by decide))
  have p26 : Arc 4 (0,0,0) (7,6,0) := p25.trans (knownMove 19 (by decide))
  have p27 : Arc 4 (0,0,0) (6,1,0) := p26.trans (knownMove 4 (by decide))
  have p28 : Arc 4 (0,0,0) (7,1,0) := p27.trans (knownMove 3 (by decide))
  have p29 : Arc 4 (0,0,0) (1,1,0) := p28.trans (knownMove 4 (by decide))
  have p30 : Arc 4 (0,0,0) (6,7,0) := p29.trans (knownMove 25 (by decide))
  have p31 : Arc 4 (0,0,0) (7,3,0) := p30.trans (knownMove 10 (by decide))
  have p32 : Arc 4 (0,0,0) (3,1,0) := p31.trans (knownMove 4 (by decide))
  have p33 : Arc 4 (0,0,0) (4,5,0) := p32.trans (knownMove 22 (by decide))
  have p34 : Arc 4 (0,0,0) (6,5,0) := p33.trans (knownMove 16 (by decide))
  have p35 : Arc 4 (0,0,0) (5,2,0) := p34.trans (knownMove 7 (by decide))
  have p36 : Arc 4 (0,0,0) (6,2,0) := p35.trans (knownMove 3 (by decide))
  have p37 : Arc 4 (0,0,0) (2,2,0) := p36.trans (knownMove 7 (by decide))
  have p38 : Arc 4 (0,0,0) (5,6,0) := p37.trans (knownMove 22 (by decide))
  have p39 : Arc 4 (0,0,0) (6,4,0) := p38.trans (knownMove 13 (by decide))
  have p40 : Arc 4 (0,0,0) (4,1,0) := p39.trans (knownMove 7 (by decide))
  have p41 : Arc 4 (0,0,0) (1,3,0) := p40.trans (knownMove 13 (by decide))
  have p42 : Arc 4 (0,0,0) (2,4,0) := p41.trans (knownMove 3 (by decide))
  have p43 : Arc 4 (0,0,0) (3,5,0) := p42.trans (knownMove 3 (by decide))
  have p44 : Arc 4 (0,0,0) (8,6,0) := p43.trans (knownMove 19 (by decide))
  have p45 : Arc 4 (0,0,0) (6,0,0) := p44.trans (knownMove 1 (by decide))
  have p46 : Arc 4 (0,0,0) (0,7,0) := p45.trans (knownMove 2 (by decide))
  have p47 : Arc 4 (0,0,0) (1,8,0) := p46.trans (knownMove 3 (by decide))
  have p48 : Arc 4 (0,0,0) (0,1,0) := p47.trans (knownMove 2 (by decide))
  have p49 : Arc 4 (0,0,0) (7,7,0) := p48.trans (knownMove 25 (by decide))
  have p50 : Arc 4 (0,0,0) (7,2,0) := p49.trans (knownMove 7 (by decide))
  have p51 : Arc 4 (0,0,0) (2,1,0) := p50.trans (knownMove 4 (by decide))
  have p52 : Arc 4 (0,0,0) (5,7,0) := p51.trans (knownMove 25 (by decide))
  have p53 : Arc 4 (0,0,0) (7,4,0) := p52.trans (knownMove 13 (by decide))
  have p54 : Arc 4 (0,0,0) (8,4,0) := p53.trans (knownMove 3 (by decide))
  have p55 : Arc 4 (0,0,0) (4,0,0) := p54.trans (knownMove 1 (by decide))
  have p56 : Arc 4 (0,0,0) (0,5,0) := p55.trans (knownMove 2 (by decide))
  have p57 : Arc 4 (0,0,0) (1,6,0) := p56.trans (knownMove 3 (by decide))
  have p58 : Arc 4 (0,0,0) (2,7,0) := p57.trans (knownMove 3 (by decide))
  have p59 : Arc 4 (0,0,0) (3,8,0) := p58.trans (knownMove 3 (by decide))
  have p60 : Arc 4 (0,0,0) (0,3,0) := p59.trans (knownMove 2 (by decide))
  have p61 : Arc 4 (0,0,0) (1,4,0) := p60.trans (knownMove 3 (by decide))
  have p62 : Arc 4 (0,0,0) (2,5,0) := p61.trans (knownMove 3 (by decide))
  have p63 : Arc 4 (0,0,0) (3,6,0) := p62.trans (knownMove 3 (by decide))
  have p64 : Arc 4 (0,0,0) (5,8,0) := p63.trans (knownMove 17 (by decide))
  have p65 : Arc 4 (0,0,0) (4,8,0) := p64.trans (knownMove 14 (by decide))
  have p66 : Arc 4 (0,0,0) (0,4,0) := p65.trans (knownMove 2 (by decide))
  have p67 : Arc 4 (0,0,0) (1,5,0) := p66.trans (knownMove 3 (by decide))
  have p68 : Arc 4 (0,0,0) (2,6,0) := p67.trans (knownMove 3 (by decide))
  have p69 : Arc 4 (0,0,0) (3,7,0) := p68.trans (knownMove 3 (by decide))
  have p70 : Arc 4 (0,0,0) (4,7,0) := p69.trans (knownMove 14 (by decide))
  have p71 : Arc 4 (0,0,0) (8,5,0) := p70.trans (knownMove 16 (by decide))
  have p72 : Arc 4 (0,0,0) (5,0,0) := p71.trans (knownMove 1 (by decide))
  have p73 : Arc 4 (0,0,0) (0,6,0) := p72.trans (knownMove 2 (by decide))
  have p74 : Arc 4 (0,0,0) (1,7,0) := p73.trans (knownMove 3 (by decide))
  have p75 : Arc 4 (0,0,0) (2,8,0) := p74.trans (knownMove 3 (by decide))
  have p76 : Arc 4 (0,0,0) (0,2,0) := p75.trans (knownMove 2 (by decide))
  have p77 : Arc 4 (0,0,0) (8,7,0) := p76.trans (knownMove 28 (by decide))
  have p78 : Arc 4 (0,0,0) (7,0,0) := p77.trans (knownMove 1 (by decide))
  have p79 : Arc 4 (0,0,0) (0,8,0) := p78.trans (knownMove 2 (by decide))
  have p80 : Arc 4 (0,0,0) (8,0,0) := p79.trans (knownMove 1 (by decide))
  apply forward (h := 4) (by decide)
  fin_cases b <;> fin_cases c <;> assumption

end OddSection


open Function OMA.S_mo_510810 OddSection

theorem OMA.solution : OMA.R_mo_510810_R1.H2 := by
  intro m hm he
  let h := m/2
  have eq : m=2*h+1 := by dsimp [h]; omega
  clear_value h
  subst m
  intro b c unmarked
  by_cases small : h < 5
  · have hs : h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega
    rcases hs with rfl | rfl | rfl | rfl
    · exact small3 b c
    · exact small5 b c
    · exact small7 b c
    · exact small9 b c
  have hh : 5 ≤ h := by omega
  have xb := ZMod.val_lt b
  have yb := ZMod.val_lt c
  have path : Link h (b.val:ℤ) (c.val:ℤ) 0 0 := by
    by_cases xl : b.val < h
    · by_cases exc : b.val=0 ∧ c.val=h
      · exact finish_extra hh _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have yl : c.val < h := by
          have half : (2*h+1)/2=h := by omega
          have odd : (2*h+1)%2=1 := by omega
          unfold marked at unmarked
          simp only [half,odd,true_and,exc,ite_false] at unmarked
          split at unmarked <;> omega
        exact squareBase hh _ _ (by omega) (by omega) (by omega) (by omega)
    · exact highBase hh _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  simpa [point] using forward (by omega : 0<h) path.symm
