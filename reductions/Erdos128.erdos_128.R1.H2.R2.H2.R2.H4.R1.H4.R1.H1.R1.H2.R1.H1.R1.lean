import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1

/-!
Separate residual graphs covered by the double-neighbor classes of a seven-cycle
from graphs with an exceptional vertex. The double-neighbor classes admit the
cycle adjacency rule. The fractional cut can use weights on individual vertices.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 12≤n → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n) → (∃ x,4*d x<n) →
  G.Adj u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u →
  (∀ x y,G.Adj x y → d x+d y≤d u+d v) → 8*(d u+d v)<5*n →
  3*n^2<500*E R → 250*E R<11*n^2 →
  (∃ x y,G.Adj x y∧2*(d x+d y)<n) →
  (∃ x y z,¬G.Adj x y∧¬G.Adj x z∧¬G.Adj y z∧n≤2*(N x∪N y∪N z).ncard) →
  (26≤n → ∃ a b c s,a≠c∧b≠s∧G.Adj a b∧G.Adj b c∧G.Adj c s∧G.Adj s a) →
  ∀ f : Fin 7 → R, let a i (x : R) := G.Adj (f i).1 x.1
  Function.Injective f → (∀ i,a i (f (i+1))) →
  ∀ c : R→Fin 7, (∀ i,c (f i)=i) →
  (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
  (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 12≤n → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n) → (∃ x,4*d x<n) →
  G.Adj u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u →
  (∀ x y,G.Adj x y → d x+d y≤d u+d v) → 8*(d u+d v)<5*n →
  3*n^2<500*E R → 250*E R<11*n^2 →
  (∃ x y,G.Adj x y∧2*(d x+d y)<n) →
  (∃ x y z,¬G.Adj x y∧¬G.Adj x z∧¬G.Adj y z∧n≤2*(N x∪N y∪N z).ncard) →
  (26≤n → ∃ a b c s,a≠c∧b≠s∧G.Adj a b∧G.Adj b c∧G.Adj c s∧G.Adj s a) →
  ∀ f : Fin 7 → R, let a i (x : R) := G.Adj (f i).1 x.1
  Function.Injective f → (∀ i,a i (f (i+1))) →
  (¬∃ g : Fin 5→R,∀ i,G.Adj (g i).1 (g (i+1)).1) →
  let C i x := a (i-1) x∧a (i+1) x
  (∀ i x,C i x → ∀ j,a j x ↔ j=i-1∨j=i+1) →
  (∀ i j x y,C i x → C j y → G.Adj x.1 y.1 → i+1=j∨j+1=i) →
  (∀ (i j : Fin 7) x y,i≤j → a i x → G.Adj x.1 y.1 → a j y →
    j.val-i.val∈({1,3,4,6} : Finset ℕ)) →
  (∀ x,(∃ i,C i x) ∨ ∀ i j,a i x → a j x → i=j) →
  (∃ x : R,∀ i j,a i x → a j x → i=j) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

section CycleArithmetic

private lemma modStep (i : Fin 7) : (i - 1) + 1 = i :=
  (by decide : ∀ j : Fin 7, (j - 1) + 1 = j) i

private lemma twoGaps (i j : Fin 7)
    (h : i.val ≤ j.val → j.val - i.val = 2 ∨ j.val - i.val = 5)
    (h' : j.val ≤ i.val → i.val - j.val = 2 ∨ i.val - j.val = 5) :
    j - i = 2 ∨ i - j = 2 :=
  (by decide : ∀ i j : Fin 7,
    (i.val ≤ j.val → j.val - i.val = 2 ∨ j.val - i.val = 5) →
    (j.val ≤ i.val → i.val - j.val = 2 ∨ i.val - j.val = 5) →
    j - i = 2 ∨ i - j = 2) i j h h'

private lemma threeGaps (i j : Fin 7)
    (h : i.val ≤ j.val → j.val - i.val ∈ ({1,3,4,6} : Finset ℕ))
    (h' : j.val ≤ i.val → i.val - j.val ∈ ({1,3,4,6} : Finset ℕ)) :
    j - i ∈ ({1,3,4,6} : Finset (Fin 7)) :=
  (by decide : ∀ i j : Fin 7,
    (i.val ≤ j.val → j.val - i.val ∈ ({1,3,4,6} : Finset ℕ)) →
    (j.val ≤ i.val → i.val - j.val ∈ ({1,3,4,6} : Finset ℕ)) →
    j - i ∈ ({1,3,4,6} : Finset (Fin 7))) i j h h'

private lemma exactSides (i j : Fin 7)
    (h : j - (i-1) = 2 ∨ (i-1) - j = 2)
    (h' : j - (i+1) = 2 ∨ (i+1) - j = 2) : False :=
  (by decide : ∀ i j : Fin 7,
    (j - (i-1) = 2 ∨ (i-1) - j = 2) →
    (j - (i+1) = 2 ∨ (i+1) - j = 2) → False) i j h h'

private lemma adjacentCenters (i j : Fin 7)
    (h₁ : (j-1) - (i-1) ∈ ({1,3,4,6} : Finset (Fin 7)))
    (h₂ : (j+1) - (i-1) ∈ ({1,3,4,6} : Finset (Fin 7)))
    (h₃ : (j-1) - (i+1) ∈ ({1,3,4,6} : Finset (Fin 7))) : i+1=j ∨ j+1=i :=
  (by decide : ∀ i j : Fin 7,
    (j-1) - (i-1) ∈ ({1,3,4,6} : Finset (Fin 7)) →
    (j+1) - (i-1) ∈ ({1,3,4,6} : Finset (Fin 7)) →
    (j-1) - (i+1) ∈ ({1,3,4,6} : Finset (Fin 7)) → i+1=j ∨ j+1=i) i j h₁ h₂ h₃

private lemma centerForPair (i j : Fin 7) (h : j-i=2 ∨ i-j=2) :
    ∃ k : Fin 7, (i=k-1 ∧ j=k+1) ∨ (j=k-1 ∧ i=k+1) :=
  (by decide : ∀ i j : Fin 7, (j-i=2 ∨ i-j=2) →
    ∃ k : Fin 7, (i=k-1 ∧ j=k+1) ∨ (j=k-1 ∧ i=k+1)) i j h

private lemma centersUnique (i j : Fin 7) (h : j-1=i-1 ∨ j-1=i+1)
    (h' : j+1=i-1 ∨ j+1=i+1) : i=j :=
  (by decide : ∀ i j : Fin 7, (j-1=i-1 ∨ j-1=i+1) →
    (j+1=i-1 ∨ j+1=i+1) → i=j) i j h h'

end CycleArithmetic

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro hcovered hpartial V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow hsum
    huv hord hheavy hdu hmax hrlo hrhi hrcol hedge htriple hc4
    g hg ge ginj hmin htwo hgap hbridge _
  classical
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let f (i : Fin 7) : R := g i.val
  let a (i : Fin 7) (x : R) := G.Adj (f i).1 x.1
  let C (i : Fin 7) (x : R) := a (i-1) x ∧ a (i+1) x
  have finj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hlt
    · exact ginj i.val j.val hlt j.isLt hij
    · exact ginj j.val i.val hlt i.isLt hij.symm
  have cycle : ∀ i, a i (f (i+1)) := by
    intro i
    have hi := ge i.val i.isLt
    change G.Adj (g i.val).1 (g ((i+1 : Fin 7).val)).1
    rw [Fin.val_add]
    change G.Adj (g i.val).1 (g ((i.val+1)%7)).1
    by_cases h6 : i.val = 6
    · simpa [h6, hg] using hi
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact hi
  have anchor (i : Fin 7) : C i (f i) := by
    refine ⟨?_, (cycle i).symm⟩
    simpa only [modStep] using cycle (i-1)
  have two {i j : Fin 7} {x : R} (hne : i ≠ j) (hi : a i x) (hj : a j x) :
      j-i=2 ∨ i-j=2 := by
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    exact twoGaps i j
      (fun h => hgap i.val j.val x (lt_of_le_of_ne h hne') j.isLt hi hj)
      (fun h => hgap j.val i.val x (lt_of_le_of_ne h (Ne.symm hne')) i.isLt hj hi)
  have sides (i : Fin 7) (x : R) (hx : C i x) (j : Fin 7) :
      a j x ↔ j=i-1 ∨ j=i+1 := by
    constructor
    · intro hj
      by_contra h
      push Not at h
      exact exactSides i j (two h.1.symm hx.1 hj) (two h.2.symm hx.2 hj)
    · rintro (rfl | rfl)
      exacts [hx.1, hx.2]
  have bridge (i j : Fin 7) (x y : R) (hij : i ≤ j)
      (hi : a i x) (hxy : G.Adj x.1 y.1) (hj : a j y) :
      j.val-i.val ∈ ({1,3,4,6} : Finset ℕ) := by
    simpa using hbridge i.val j.val x y hij j.isLt hi hxy hj
  have inter (i j : Fin 7) (x y : R) (hi : C i x) (hj : C j y) (hxy : G.Adj x.1 y.1) :
      i+1=j ∨ j+1=i := by
    have allowed (p q : Fin 7) (hp : a p x) (hq : a q y) :
        q-p ∈ ({1,3,4,6} : Finset (Fin 7)) :=
      threeGaps p q (fun h => bridge p q x y h hp hxy hq)
        (fun h => bridge q p y x h hq hxy.symm hp)
    exact adjacentCenters i j (allowed _ _ hi.1 hj.1) (allowed _ _ hi.1 hj.2)
      (allowed _ _ hi.2 hj.1)
  have five : ¬∃ w : Fin 5→R,∀ i,G.Adj (w i).1 (w (i+1)).1 := by
    rintro ⟨w, hw⟩
    apply hmin 5 (by decide) (by decide)
    let g (i : ℕ) := w ⟨i % 5, Nat.mod_lt i (by decide)⟩
    refine ⟨g, rfl, ?_⟩
    intro i hi
    interval_cases i
    exacts [hw 0, hw 1, hw 2, hw 3, hw 4]
  by_cases hS : ∃ S : Set V, Fintype.card V ≤ 2*S.ncard+1 ∧
      50*(G.induce S).edgeSet.ncard ≤ Fintype.card V^2
  · exact hS
  have cut (w : V → ℚ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (hm : (↑(Fintype.card V / 2) : ℚ) ≤ ∑ x, w x) :
      (Fintype.card V : ℚ)^2 < 25*∑ x,∑ y,if G.Adj x y then w x*w y else 0 := by
    exact lt_of_not_ge fun he => hS
      (OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.fractional_sparse_half G w hw hm he)
  have sparseOnCycle (x : R) (hnoc : ∀ i, ¬ C i x) (i j : Fin 7)
      (hi : a i x) (hj : a j x) : i = j := by
    by_contra hne
    obtain ⟨k, hk | hk⟩ := centerForPair i j (two hne hi hj)
    · exact hnoc k ⟨hk.1 ▸ hi, hk.2 ▸ hj⟩
    · exact hnoc k ⟨hk.1 ▸ hj, hk.2 ▸ hi⟩
  have classes (x : R) : (∃ i, C i x) ∨ ∀ i j, a i x → a j x → i=j := by
    by_cases hx : ∃ i, C i x
    · exact Or.inl hx
    · exact Or.inr (sparseOnCycle x (fun i hi => hx ⟨i, hi⟩))
  by_cases hall : ∀ x : R, ∃ i, C i x
  · choose c hc using hall
    have fixes (i : Fin 7) : c (f i) = i :=
      centersUnique _ _ ((sides _ _ (hc (f i)) _).mp (anchor i).1)
        ((sides _ _ (hc (f i)) _).mp (anchor i).2)
    exact hcovered V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg
      hlow huv hord hheavy hdu hmax (hsum u v huv) hrlo hrhi hedge htriple hc4
      f finj cycle c fixes (fun x i => sides (c x) x (hc x) i)
      (fun x y hxy => inter (c x) (c y) x y (hc x) (hc y) hxy) cut
  · push Not at hall
    obtain ⟨x, hx⟩ := hall
    exact hpartial V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg
      hlow huv hord hheavy hdu hmax (hsum u v huv) hrlo hrhi hedge htriple hc4
      f finj cycle five sides inter bridge classes ⟨x, sparseOnCycle x hx⟩ cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
