import OMAStatements.S_oeis_a347637
import Mathlib

/-!
OEIS A347637, Barker et al. Conjecture 3.
The first hypothesis lets a player keep an unpaired position unpaired
through all replies. The second asks for a single high even layer at
each odd k on which all losing positions consist of two equal pairs.
A mirror reply proves that paired positions are always losing. From a
base layer the recurrence classifies every higher even layer, gives a
one-pile losing position at every higher odd total, and propagates
existence back to the small totals.
-/

namespace OMA.R_oeis_a347637_R1
open OMA.S_oeis_a347637

/-- A two-move property of unpaired positions of large total. -/
def H1 : Prop :=
  let P (c : Position) := (c 0=c 1 ∧ c 2=c 3) ∨ (c 0=c 2 ∧ c 1=c 3) ∨ (c 0=c 3 ∧ c 1=c 2)
  ∀ k : ℕ, 3≤k → ∀ c : Position, 8*k+2<∑ i,c i → ¬P c →
    ∃ i j : Fin 4, i≠j ∧ k+1≤ c i ∧ ∀ u v : Fin 4, u≠v →
      k+1≤ move k c i j u → ¬P (move k (move k c i j) u v)

/-- One finite base layer suffices at each parameter. -/
def H2 : Prop :=
  let P (c : Position) := (c 0=c 1 ∧ c 2=c 3) ∨ (c 0=c 2 ∧ c 1=c 3) ∨ (c 0=c 3 ∧ c 1=c 2)
  ∀ k : ℕ, Odd k → 3≤k → ∃ m : ℕ, Even m ∧ 8*k+2≤ m ∧
    ∀ c : Position, (∑ i,c i)=m → nextWins k c=false → P c


namespace PebblingLift
open OMA.S_oeis_a347637

theorem move_total (k : ℕ) (c : Position) (i j : Fin 4)
    (ij : i ≠ j) (enough : k+1 ≤ c i) :
    (∑ v, move k c i j v) + 1 = ∑ v, c v := by
  fin_cases i <;> fin_cases j <;> simp_all [move, Fin.sum_univ_four] <;> omega

theorem winning_move (k : ℕ) (c : Position) :
    nextWins k c = true ↔ ∃ i j : Fin 4, i ≠ j ∧ k+1 ≤ c i ∧
      nextWins k (move k c i j) = false := by
  unfold nextWins
  generalize total : (∑ i,c i) = n
  cases n with
  | zero =>
    simp only [winsWithFuel,Bool.false_eq_true,false_iff,not_exists]
    intro i j ⟨_,h,_⟩
    have small : c i ≤ ∑ i,c i := Finset.single_le_sum (fun v _ => Nat.zero_le (c v)) (Finset.mem_univ i)
    omega
  | succ n =>
    simp only [winsWithFuel,List.any_eq_true,List.mem_finRange,
      true_and,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
    constructor
    · rintro ⟨i,j,⟨ij,h⟩,win⟩
      have amt := move_total k c i j ij h
      have eq : ∑ v,move k c i j v = n := by omega
      exact ⟨i,j,ij,h,eq.symm ▸ win⟩
    · rintro ⟨i,j,ij,h,win⟩
      have amt := move_total k c i j ij h
      have eq : ∑ v,move k c i j v = n := by omega
      exact ⟨i,j,⟨ij,h⟩,eq ▸ win⟩

theorem even_step (k m : ℕ) (P : Position → Prop)
    (paired_loses : ∀ c, P c → nextWins k c = false)
    (before : ∀ c : Position, (∑ i,c i)=m → nextWins k c=false → P c)
    (structural : ∀ c : Position, (∑ i,c i)=m+2 → ¬P c →
       ∃ i j : Fin 4, i≠j ∧ k+1 ≤ c i ∧ ∀ u v : Fin 4, u≠v →
         k+1 ≤ move k c i j u → ¬P (move k (move k c i j) u v)) :
    ∀ c : Position, (∑ i,c i)=m+2 → (nextWins k c=false ↔ P c) := by
  intro c cm
  refine ⟨?_,paired_loses c⟩
  intro loses
  by_contra unpaired
  obtain ⟨i,j,ij,h,reply⟩ := structural c cm unpaired
  have oddLoss : nextWins k (move k c i j)=false := by
    apply Bool.eq_false_iff.mpr
    intro win
    obtain ⟨u,v,uv,hu,grandLoss⟩ := (winning_move k _).mp win
    have p := move_total k c i j ij h
    have q := move_total k (move k c i j) u v uv hu
    exact reply u v uv hu (before _ (by omega) grandLoss)
  have := (winning_move k c).mpr ⟨i,j,ij,h,oddLoss⟩
  simp_all

theorem even_layers (k m : ℕ) (P : Position → Prop)
    (paired_loses : ∀ c, P c → nextWins k c = false)
    (base : ∀ c : Position, (∑ i,c i)=m → nextWins k c=false → P c)
    (structural : ∀ n : ℕ, ∀ c : Position, (∑ i,c i) = m+2*(n+1) → ¬P c →
       ∃ i j : Fin 4, i≠j ∧ k+1 ≤ c i ∧ ∀ u v : Fin 4, u≠v →
         k+1 ≤ move k c i j u → ¬P (move k (move k c i j) u v)) :
    ∀ n : ℕ, ∀ c : Position, (∑ i,c i)=m+2*n → (nextWins k c=false ↔ P c) := by
  intro n
  induction n with
  | zero =>
    intro c h
    exact ⟨base c (by simpa using h),paired_loses c⟩
  | succ n ih =>
    intro c h
    apply even_step k (m+2*n) P paired_loses (fun d hd => (ih d hd).mp) _ c (by omega)
    intro d hd
    exact structural n d (by omega)

theorem one_pile (k m : ℕ) (large : 2*k< m)
    (complete : ∀ c : Position, (∑ i,c i)=m → nextWins k c=false →
      ((c 0=c 1 ∧ c 2=c 3) ∨ (c 0=c 2 ∧ c 1=c 3) ∨ (c 0=c 3 ∧ c 1=c 2))) :
    let c : Position := fun i => if i=0 then m+1 else 0
    (∑ i, c i)=m+1 ∧ nextWins k c=false := by
  intro c
  have cnt : (∑ i,c i)=m+1 := by simp [c]
  refine ⟨cnt,Bool.eq_false_iff.mpr ?_⟩
  intro h
  obtain ⟨i,j,ne,enough,hlose⟩ := (winning_move k c).mp h
  have ht := move_total k c i j ne enough
  have pp := complete _ (by omega) hlose
  fin_cases i <;> fin_cases j <;> simp_all [move,c] <;> omega

theorem stable_tail (k m : ℕ) (large : 2*k< m) :
    let P (c : Position) := (c 0=c 1 ∧ c 2=c 3) ∨
      (c 0=c 2 ∧ c 1=c 3) ∨ (c 0=c 3 ∧ c 1=c 2)
    (∀ c, P c → nextWins k c=false) →
    (∀ c : Position, (∑ i,c i)=m → nextWins k c=false → P c) →
    (∀ n : ℕ, ∀ c : Position, (∑ i,c i)=m+2*(n+1) → ¬P c →
      ∃ i j : Fin 4, i≠j ∧ k+1≤c i ∧ ∀ u v : Fin 4, u≠v →
        k+1≤ move k c i j u → ¬P (move k (move k c i j) u v)) →
    ∀ n : ℕ,
      (∀ c : Position, (∑ i,c i)=m+2*n → (nextWins k c=false ↔ P c)) ∧
      (let c : Position := fun i => if i=0 then m+2*n+1 else 0
       (∑ i,c i)=m+2*n+1 ∧ nextWins k c=false) := by
  intro P mirror basis closure n
  have last := even_layers k m P mirror basis closure n
  exact ⟨last,one_pile k (m+2*n) (by omega) (fun c hc => (last c hc).mp)⟩

end PebblingLift


namespace PebblingLift
open OMA.S_oeis_a347637

theorem closed_reply_loses (k : ℕ) (P : Position → Prop)
    (closed : ∀ c : Position, P c → ∀ i j : Fin 4, i ≠ j → k+1 ≤ c i →
      ∃ u v : Fin 4, u≠v ∧ k+1 ≤ move k c i j u ∧ P (move k (move k c i j) u v)) :
    ∀ c, P c → nextWins k c=false := by
  suffices h : ∀ n : ℕ, ∀ c : Position, (∑ i,c i)=n → P c → nextWins k c=false by
    exact fun c => h _ c rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c cn hc
    apply Bool.eq_false_iff.mpr
    intro win
    obtain ⟨i,j,ij,hi,opponent_loses⟩ := (winning_move k c).mp win
    obtain ⟨u,v,uv,hu,paired_again⟩ := closed c hc i j ij hi
    have s₁ := move_total k c i j ij hi
    have s₂ := move_total k (move k c i j) u v uv hu
    have short : (∑ w,move k (move k c i j) u v w)<n := by omega
    have loses := ih _ short _ rfl paired_again
    have wins := (winning_move k _).mpr ⟨u,v,uv,hu,loses⟩
    simp_all

theorem paired_mirror (k : ℕ) (c : Position) :
    ((c 0=c 1 ∧ c 2=c 3) ∨ (c 0=c 2 ∧ c 1=c 3) ∨ (c 0=c 3 ∧ c 1=c 2)) →
    nextWins k c=false := by
  let P (d : Position) := (d 0=d 1 ∧ d 2=d 3) ∨
    (d 0=d 2 ∧ d 1=d 3) ∨ (d 0=d 3 ∧ d 1=d 2)
  apply closed_reply_loses k P _ c
  intro d paired i j distinct legal
  rcases paired with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · let s : Fin 4 → Fin 4 := ![1,0,3,2]
    refine ⟨s i,s j,?_,?_,Or.inl ?_⟩ <;>
      fin_cases i <;> fin_cases j <;> simp_all [s,move] <;> omega
  · let s : Fin 4 → Fin 4 := ![2,3,0,1]
    refine ⟨s i,s j,?_,?_,Or.inr (Or.inl ?_)⟩ <;>
      fin_cases i <;> fin_cases j <;> simp_all [s,move] <;> omega
  · let s : Fin 4 → Fin 4 := ![3,2,1,0]
    refine ⟨s i,s j,?_,?_,Or.inr (Or.inr ?_)⟩ <;>
      fin_cases i <;> fin_cases j <;> simp_all [s,move] <;> omega

end PebblingLift


namespace PebblingLift
open OMA.S_oeis_a347637

theorem terminal_below (k m : ℕ) (hm : m ≤ 4*k) :
    ∃ c : Position, (∑ i,c i)=m ∧ nextWins k c=false := by
  let c : Position := ![min k m,min k (m-k),min k (m-2*k),m-3*k]
  have total : (∑ i,c i)=m := by
    simp [c,Fin.sum_univ_four]
    omega
  refine ⟨c,total,Bool.eq_false_iff.mpr ?_⟩
  intro h
  obtain ⟨i,j,_,enough,_⟩ := (winning_move k c).mp h
  fin_cases i <;> simp [c] at enough
  omega

theorem back_two (k m : ℕ)
    (at_next : ∃ c : Position, (∑ i,c i)=m+2 ∧ nextWins k c=false) :
    ∃ c : Position, (∑ i,c i)=m ∧ nextWins k c=false := by
  by_cases small : m≤4*k
  · exact terminal_below k m small
  obtain ⟨c,total,loses⟩ := at_next
  have donor : ∃ i, k+1≤c i := by
    by_contra! few
    have d0 := few 0
    have d1 := few 1
    have d2 := few 2
    have d3 := few 3
    rw [Fin.sum_univ_four] at total
    omega
  obtain ⟨i,rich⟩ := donor
  have distinct : i ≠ i+1 := by fin_cases i <;> decide
  have childWins : nextWins k (move k c i (i+1))=true := by
    cases ch : nextWins k (move k c i (i+1)) with
    | true => rfl
    | false =>
      have won := (winning_move k c).mpr ⟨i,i+1,distinct,rich,ch⟩
      simp_all
  obtain ⟨u,v,uv,enough,lost⟩ := (winning_move k _).mp childWins
  have one := move_total k c i (i+1) distinct rich
  have two := move_total k (move k c i (i+1)) u v uv enough
  exact ⟨_,by omega,lost⟩

theorem back_even_distance (k m n : ℕ)
    (at_larger : ∃ c : Position, (∑ i,c i)=m+2*n ∧ nextWins k c=false) :
    ∃ c : Position, (∑ i,c i)=m ∧ nextWins k c=false := by
  induction n with
  | zero => simpa using at_larger
  | succ n ih =>
    apply ih
    apply back_two k (m+2*n)
    simpa [Nat.mul_succ,Nat.add_assoc] using at_larger

theorem all_totals_of_unbounded_odd (k : ℕ)
    (cofinal : ∀ n : ℕ, ∃ t : ℕ, n≤t ∧ Odd t ∧
      ∃ c : Position, (∑ i,c i)=t ∧ nextWins k c=false) :
    ∀ m : ℕ, ∃ c : Position, (∑ i,c i)=m ∧ nextWins k c=false := by
  intro m
  rcases Nat.even_or_odd m with ⟨a,ha⟩ | ⟨a,ha⟩
  · let c : Position := ![a,a,0,0]
    refine ⟨c,?_,paired_mirror k c (Or.inl ⟨rfl,rfl⟩)⟩
    simpa [c,Fin.sum_univ_four] using ha.symm
  · obtain ⟨t,large,⟨b,hb⟩,h⟩ := cofinal m
    have diff : m+2*((t-m)/2)=t := by omega
    exact back_even_distance k m ((t-m)/2) (diff.symm ▸ h)

end PebblingLift

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347637.main := by
  intro avoid bases k odd hk n _
  obtain ⟨m,even,large,basis⟩ := bases k odd hk
  let P (c : Position) := (c 0=c 1 ∧ c 2=c 3) ∨ (c 0=c 2 ∧ c 1=c 3) ∨ (c 0=c 3 ∧ c 1=c 2)
  have layers := PebblingLift.stable_tail k m (by omega) (PebblingLift.paired_mirror k) basis
    (fun r c h => avoid k hk c (by omega))
  apply PebblingLift.all_totals_of_unbounded_odd k _ n
  intro t
  obtain ⟨b,hb⟩ := even
  exact ⟨m+2*t+1,by omega,⟨b+t,by omega⟩,
    (fun i => if i=0 then m+2*t+1 else 0),(layers t).2⟩

end OMA.R_oeis_a347637_R1
