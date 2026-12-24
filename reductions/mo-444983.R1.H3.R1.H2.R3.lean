import OMAReductions.R_mo_444983_R1_H3_R1
import Mathlib

/-!
MO 444983. Three binary observations of the beta sets of a diagram and
its transpose. Credit: @qtyan0721. Parent reduction by @Deldor14.

The polynomial of a packed abacus records one bit per occupied position.
Its expansion modulo a power of a cyclotomic factor only asks for a
projection of the runner data. Sum and product remove the choice of
orientation before taking any projections. The reconstruction theorem
below works for all diagrams in a common box, with no core-size condition.
Only the three implications from the deletion counts remain as hypotheses.
-/
namespace OMA.R_mo_444983_R1_H3_R1_H2_R3
open Polynomial Finset YoungDiagram


/-- Each beta number is occupied at most once, so one bit suffices. -/
private lemma occupied (D : YoungDiagram) (h i : ℕ) (hi : i < h) :
    (∑ j ∈ range h, (X : (ZMod 2)[X])^(D.rowLen j + (h-1-j))).coeff
      (D.rowLen i + (h-1-i)) = 1 := by
  rw [finsetSum_coeff, sum_eq_single i, coeff_X_pow, if_pos rfl]
  · intro j hj ne
    rw [coeff_X_pow, if_neg]
    have lt := mem_range.mp hj
    rcases lt_or_gt_of_ne ne with e|e
    · have := D.rowLen_anti j i e.le
      omega
    · have := D.rowLen_anti i j e.le
      omega
  · exact fun hn => (hn (mem_range.mpr hi)).elim

private lemma find_beta (D E : YoungDiagram) (h : ℕ)
    (e : (∑ j ∈ range h, (X : (ZMod 2)[X])^(D.rowLen j + (h-1-j))) =
      ∑ j ∈ range h, (X : (ZMod 2)[X])^(E.rowLen j + (h-1-j))) (i : ℕ) (hi : i < h) :
    ∃ j < h, D.rowLen i + (h-1-i) = E.rowLen j + (h-1-j) := by
  have p := occupied D h i hi
  rw [e, finsetSum_coeff] at p
  by_contra! none
  have z : (∑ j ∈ range h, ((X : (ZMod 2)[X])^(E.rowLen j + (h-1-j))).coeff
      (D.rowLen i + (h-1-i))) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [coeff_X_pow, if_neg (none j (mem_range.mp hj))]
  exact zero_ne_one (z.symm.trans p)

/-- Equality of occupied beta positions forces equality in decreasing order. -/
private lemma restore (D E : YoungDiagram) (h : ℕ)
    (hd : D.transpose.rowLen 0 ≤ h) (he : E.transpose.rowLen 0 ≤ h)
    (e : (∑ j ∈ range h, (X : (ZMod 2)[X])^(D.rowLen j + (h-1-j))) =
      ∑ j ∈ range h, (X : (ZMod 2)[X])^(E.rowLen j + (h-1-j))) : D = E := by
  have rows (i : ℕ) (hi : i < h) : D.rowLen i = E.rowLen i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      obtain ⟨j,hj,a⟩ := find_beta D E h e i hi
      obtain ⟨k,hk,b⟩ := find_beta E D h e.symm i hi
      by_cases l : j < i
      · have := ih j l hj
        have := D.rowLen_anti j i l.le
        omega
      by_cases r : k < i
      · have := ih k r hk
        have := E.rowLen_anti k i r.le
        omega
      have := E.rowLen_anti i j (by omega)
      have := D.rowLen_anti i k (by omega)
      omega
  apply YoungDiagram.ext
  ext ⟨i,j⟩
  change (i,j) ∈ D ↔ (i,j) ∈ E
  by_cases hi : i < h
  · rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, rows i hi]
  · have aux (T : YoungDiagram) (ht : T.transpose.rowLen 0 ≤ h) (p : (i,j) ∈ T) : False := by
      have u : (0,i) ∈ T.transpose := mem_transpose.mpr (T.up_left_mem (le_refl i) (Nat.zero_le j) p)
      have := mem_iff_lt_rowLen.mp u
      omega
    exact iff_of_false (aux D hd) (aux E he)

private lemma small (D : YoungDiagram) (h : ℕ) (hd : D.rowLen 0 ≤ h) :
    (∑ j ∈ range h, (X : (ZMod 2)[X])^(D.rowLen j + (h-1-j))).natDegree ≤ 2*h-1 := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  rw [natDegree_X_pow]
  have := D.rowLen_anti 0 j (Nat.zero_le _)
  have := mem_range.mp hj
  omega

/-- Degree budget of the three pairwise coprime local factors. -/
private lemma combine (P : (ZMod 2)[X]) (a b c : ℕ)
    (lim : P.natDegree < a+2*b+4*c)
    (two : (X+1)^a ∣ P) (three : (X^2+(X+1))^b ∣ P)
    (five : (X^4+(X^3+(X^2+(X+1))))^c ∣ P) : P = 0 := by
  let A : (ZMod 2)[X] := X+1
  let B : (ZMod 2)[X] := X^2+(X+1)
  let C : (ZMod 2)[X] := X^4+(X^3+(X^2+(X+1)))
  have ab : IsCoprime A B := ⟨-X,1,by dsimp [A,B]; ring⟩
  have ac : IsCoprime A C := ⟨-(X^3+X),1,by dsimp [A,C]; ring⟩
  have bc : IsCoprime B C := ⟨1+X^3,-X,by dsimp [B,C]; ring⟩
  have dvd : A^a * B^b * C^c ∣ P :=
    (ac.pow.mul_left bc.pow).mul_dvd (ab.pow.mul_dvd two three) five
  have da : A.natDegree = 1 := by
    change ((X : (ZMod 2)[X])+1).natDegree = 1
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one,natDegree_X]; decide),natDegree_X]
  have db : B.natDegree = 2 := by
    change (X^2+A).natDegree = 2
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [da,natDegree_X_pow]; decide),natDegree_X_pow]
  have dt : (X^3+B).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [db,natDegree_X_pow]; decide),natDegree_X_pow]
  have dc : C.natDegree = 4 := by
    change (X^4+(X^3+B)).natDegree = 4
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [dt,natDegree_X_pow]; decide),natDegree_X_pow]
  have na : A ≠ 0 := by intro h; rw [h,natDegree_zero] at da; contradiction
  have nb : B ≠ 0 := by intro h; rw [h,natDegree_zero] at db; contradiction
  have nc : C ≠ 0 := by intro h; rw [h,natDegree_zero] at dc; contradiction
  by_contra ne
  have l := natDegree_le_of_dvd dvd ne
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ na) (pow_ne_zero _ nb)) (pow_ne_zero _ nc),
    natDegree_mul (pow_ne_zero _ na) (pow_ne_zero _ nb), natDegree_pow, natDegree_pow,
    natDegree_pow, da,db,dc] at l
  omega

/-- No orientations need to be chosen in the three separate observations. -/
theorem joint_reconstruction (D E : YoungDiagram) (h k : ℕ)
    (hp : 0 < h) (size : h ≤ 3*k)
    (d : D.rowLen 0 ≤ h) (dt : D.transpose.rowLen 0 ≤ h)
    (e : E.rowLen 0 ≤ h) (et : E.transpose.rowLen 0 ≤ h) :
    let f (T : YoungDiagram) := ∑ j ∈ range h, (X : (ZMod 2)[X])^(T.rowLen j + (h-1-j))
    let S := f E + f E.transpose - (f D + f D.transpose)
    let P := f E * f E.transpose - f D * f D.transpose
    ((X+1)^(2*k) ∣ S ∧ (X+1)^(4*k) ∣ P) →
    ((X^2+(X+1))^k ∣ S ∧ (X^2+(X+1))^(2*k) ∣ P) →
    ((X^4+(X^3+(X^2+(X+1))))^((k+1)/2) ∣ S ∧ (X^4+(X^3+(X^2+(X+1))))^k ∣ P) →
    E = D ∨ E = D.transpose := by
  intro f S P t u v
  have bd : (f D).natDegree ≤ 2*h-1 := small D h d
  have bdt : (f D.transpose).natDegree ≤ 2*h-1 := small D.transpose h dt
  have be : (f E).natDegree ≤ 2*h-1 := small E h e
  have bet : (f E.transpose).natDegree ≤ 2*h-1 := small E.transpose h et
  have hs : S = 0 := by
    refine combine S (2*k) k ((k+1)/2) ?_ t.1 u.1 v.1
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt
      (lt_of_le_of_lt (natDegree_add_le_of_degree_le be bet) (by omega))
      (lt_of_le_of_lt (natDegree_add_le_of_degree_le bd bdt) (by omega)))
  have hm : P = 0 := by
    refine combine P (4*k) (2*k) k ?_ t.2 u.2 v.2
    have l := natDegree_mul_le (p := f E) (q := f E.transpose)
    have r := natDegree_mul_le (p := f D) (q := f D.transpose)
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt
      (lt_of_le_of_lt l (by omega)) (lt_of_le_of_lt r (by omega)))
  have split : (f E-f D)*(f E-f D.transpose)=0 := by
    calc
      _ = f E*S-P := by unfold S P; ring
      _ = 0 := by rw [hs,hm,mul_zero,sub_zero]
  rcases mul_eq_zero.mp split with a|a
  · exact Or.inl (restore E D h et dt (sub_eq_zero.mp a))
  · exact Or.inr (restore E D.transpose h et (by rw [transpose_transpose]; exact d)
      (sub_eq_zero.mp a))

/-- Binary observation at one. -/
def H1 : Prop :=
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let rich (D : YoungDiagram) := (1,1)∈D ∧ (0,2)∈D ∧ (2,0)∈D ∧ ((0,3)∈D ∨ (3,0)∈D)
  ∀ n (D E : YoungDiagram), D.cells.card=n → E.cells.card=n → 2≤g D 1 → 2≤g E 1 →
    rich D → rich E → ((2,2)∈D ∧ (2,2)∈E) → (∀ k≤n, g D k=g E k) →
    let h := max (max (D.rowLen 0) (D.transpose.rowLen 0)) (max (E.rowLen 0) (E.transpose.rowLen 0))
    let k := (h+2)/3
    let f (T : YoungDiagram) := ∑ j ∈ range h, (X : (ZMod 2)[X])^(T.rowLen j + (h-1-j))
    let S := f E + f E.transpose - (f D + f D.transpose)
    let P := f E * f E.transpose - f D * f D.transpose
    (X+1)^(2*k) ∣ S ∧ (X+1)^(4*k) ∣ P

/-- Binary observation at primitive third roots. -/
def H2 : Prop :=
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let rich (D : YoungDiagram) := (1,1)∈D ∧ (0,2)∈D ∧ (2,0)∈D ∧ ((0,3)∈D ∨ (3,0)∈D)
  ∀ n (D E : YoungDiagram), D.cells.card=n → E.cells.card=n → 2≤g D 1 → 2≤g E 1 →
    rich D → rich E → ((2,2)∈D ∧ (2,2)∈E) → (∀ k≤n, g D k=g E k) →
    let h := max (max (D.rowLen 0) (D.transpose.rowLen 0)) (max (E.rowLen 0) (E.transpose.rowLen 0))
    let k := (h+2)/3
    let f (T : YoungDiagram) := ∑ j ∈ range h, (X : (ZMod 2)[X])^(T.rowLen j + (h-1-j))
    let S := f E + f E.transpose - (f D + f D.transpose)
    let P := f E * f E.transpose - f D * f D.transpose
    (X^2+(X+1))^k ∣ S ∧ (X^2+(X+1))^(2*k) ∣ P

/-- Binary observation at primitive fifth roots. -/
def H3 : Prop :=
  let g (D : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard
  let rich (D : YoungDiagram) := (1,1)∈D ∧ (0,2)∈D ∧ (2,0)∈D ∧ ((0,3)∈D ∨ (3,0)∈D)
  ∀ n (D E : YoungDiagram), D.cells.card=n → E.cells.card=n → 2≤g D 1 → 2≤g E 1 →
    rich D → rich E → ((2,2)∈D ∧ (2,2)∈E) → (∀ k≤n, g D k=g E k) →
    let h := max (max (D.rowLen 0) (D.transpose.rowLen 0)) (max (E.rowLen 0) (E.transpose.rowLen 0))
    let k := (h+2)/3
    let f (T : YoungDiagram) := ∑ j ∈ range h, (X : (ZMod 2)[X])^(T.rowLen j + (h-1-j))
    let S := f E + f E.transpose - (f D + f D.transpose)
    let P := f E * f E.transpose - f D * f D.transpose
    (X^4+(X^3+(X^2+(X+1))))^((k+1)/2) ∣ S ∧ (X^4+(X^3+(X^2+(X+1))))^k ∣ P

theorem main : H1 → H2 → H3 → OMA.R_mo_444983_R1_H3_R1.H2 := by
  intro h₁ h₂ h₃ n D E hd he cd ce rd re sq same
  let h := max (max (D.rowLen 0) (D.transpose.rowLen 0)) (max (E.rowLen 0) (E.transpose.rowLen 0))
  have row : 2 < D.rowLen 0 := mem_iff_lt_rowLen.mp rd.2.1
  apply joint_reconstruction D E h ((h+2)/3) (by unfold h; omega) (by omega)
    (by unfold h; omega) (by unfold h; omega) (by unfold h; omega) (by unfold h; omega)
  · exact h₁ n D E hd he cd ce rd re sq same
  · exact h₂ n D E hd he cd ce rd re sq same
  · exact h₃ n D E hd he cd ce rd re sq same

end OMA.R_mo_444983_R1_H3_R1_H2_R3
