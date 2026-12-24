import OMAReductions.R_oeis_a357993_R1

-- Reduction oeis-a357993.R1.H1.R1 of step oeis-a357993.R1.H1
-- Credit: @minimumnz

namespace OMA.R_oeis_a357993_R1_H1_R1
open Finset OMA.S_oeis_a357993 OMA.R_oeis_a357993_R1
open scoped Classical

/- At the last admissible index F fewer than b values through F can
remain unused if at least two holes through x persist. The transfer
inequality counts how many choices of rank at most r force deletions
below z. In particular, if no low weight is met, the initial unused
low weights above x contribute permanent additional holes. Consequently
the tests below involve only the cutoff profile and the number of
remaining lower holes. The conclusion asks for a strict change in a
single finite count. The two cases distinguish a frozen pair of holes
from at least three holes. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 1=1 →
    (∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1))+1=(Nat.digits 2 (a n)).sum) →
    ∀ e : ℕ, 5 ≤ e →
    let x := 2^e
    let b := (Nat.digits 2 (3*e)).length+1
    let c := x-e+2*(e-b)
    let F := x+2*e-2
    let k := unusedBelow a F (x+1)
    let count := fun n u v r : ℕ =>
      ((Ioc u v).filter (fun j => Unused a n j ∧ (Nat.digits 2 j).sum ≤ r)).card
    Unused a c x →
    (∀ n, c ≤ n → n ≤ F → 3 ≤ unusedBelow a n (x+1) →
      (Nat.digits 2 (a n)).sum ≠ unusedBelow a n (x+1)) →
    2 < (Nat.digits 2 (a c)).sum →
    k = 2 → k < b → unusedBelow a F (F+1) < b →
    (∀ z, x ≤ z → z ≤ F →
      let r := k + count c x z 2
      count c 0 F r + r ≤ unusedBelow a c (z+1) + b) →
    count F 0 (x+3*e) 2 < count c 0 (x+3*e) 2

def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 1=1 →
    (∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1))+1=(Nat.digits 2 (a n)).sum) →
    ∀ e : ℕ, 5 ≤ e →
    let x := 2^e
    let b := (Nat.digits 2 (3*e)).length+1
    let c := x-e+2*(e-b)
    let F := x+2*e-2
    let k := unusedBelow a F (x+1)
    let count := fun n u v r : ℕ =>
      ((Ioc u v).filter (fun j => Unused a n j ∧ (Nat.digits 2 j).sum ≤ r)).card
    Unused a c x →
    (∀ n, c ≤ n → n ≤ F → 3 ≤ unusedBelow a n (x+1) →
      (Nat.digits 2 (a n)).sum ≠ unusedBelow a n (x+1)) →
    2 < (Nat.digits 2 (a c)).sum →
    3 ≤ k → k < b → unusedBelow a F (F+1) < b →
    (∀ z, x ≤ z → z ≤ F →
      let r := k + count c x z 2
      count c 0 F r + r ≤ unusedBelow a c (z+1) + b) →
    count F 0 (x+3*e) 2 < count c 0 (x+3*e) 2


lemma tally_step (a : ℕ → ℕ) (n y r : ℕ) (hu : Unused a n (a (n+1))) :
    let W := fun t => ((Icc 1 y).filter (fun v => Unused a t v ∧ (Nat.digits 2 v).sum ≤ r)).card
    W n = W (n+1) + if a (n+1) ≤ y ∧ (Nat.digits 2 (a (n+1))).sum ≤ r then 1 else 0 := by
  let S := fun t => (Icc 1 y).filter (fun v => Unused a t v ∧ (Nat.digits 2 v).sum ≤ r)
  have eq : S (n+1) = (S n).erase (a (n+1)) := by
    ext i
    simp only [S,mem_erase,mem_filter,unused_succ]
    grind
  change (S n).card = (S (n+1)).card + _
  rw [eq]
  split
  · rename_i h
    exact (card_erase_add_one (mem_filter.mpr ⟨mem_Icc.mpr ⟨hu.1,h.1⟩,hu,h.2⟩ : a (n+1) ∈ S n)).symm
  · rename_i h
    have no : a (n+1) ∉ S n := by
      intro mem
      obtain ⟨m,_,l⟩ := mem_filter.mp mem
      exact h ⟨(mem_Icc.mp m).2,l⟩
    rw [erase_eq_of_notMem no,add_zero]

lemma transfer {a : ℕ → ℕ}
    (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1)) + 1 = (Nat.digits 2 (a n)).sum)
    {c F z r : ℕ} (pc : 0 < c) (cf : c ≤ F) (last : r ≤ unusedBelow a F (z+1)) :
    ((Icc 1 F).filter (fun v => Unused a c v ∧ (Nat.digits 2 v).sum ≤ r)).card + r ≤
      unusedBelow a c (z+1) + unusedBelow a F (F+1) + 1 := by
  let W := fun t => ((Icc 1 F).filter (fun v => Unused a t v ∧ (Nat.digits 2 v).sum ≤ r)).card
  let small := fun t => if (Nat.digits 2 (a t)).sum ≤ r then (1:ℕ) else 0
  have aux (n : ℕ) (cn : c ≤ n) (nf : n ≤ F) :
      W c + unusedBelow a n (z+1) ≤ unusedBelow a c (z+1) + W n + small n := by
    induction n,cn using Nat.le_induction with
    | base => omega
    | succ n cn ih =>
      have h := ih (by omega)
      have u := tally_step a n F r (rule n (by omega)).1
      change W n = W (n+1) + _ at u
      have v := hole_step a n z (rule n (by omega)).1
      have e : (Nat.digits 2 (a n)).sum ≤ r → a (n+1) ≤ z := fun w =>
        pick_low rule (by omega) (w.trans (last.trans (holes_mono_time a _ (by omega : n ≤ F))))
      unfold small at *
      split_ifs at * <;> omega
  have cap : W F ≤ unusedBelow a F (F+1) := by
    unfold W unusedBelow
    apply card_le_card
    intro v hv
    obtain ⟨m,h,_⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (mem_Icc.mp m).2),h⟩
  have h := aux F cf le_rfl
  have one : small F ≤ 1 := by unfold small;split <;> omega
  change W c + r ≤ _
  omega

lemma final_cap {a : ℕ → ℕ} (first : a 1 = 1)
    (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1)) + 1 = (Nat.digits 2 (a n)).sum)
    {e : ℕ} (he : 5 ≤ e) :
    let x := 2^e
    let b := (Nat.digits 2 (3*e)).length+1
    let c := x-e+2*(e-b)
    let F := x+2*e-2
    2 ≤ unusedBelow a F (x+1) → unusedBelow a F (F+1) < b := by
  intro x b c F lo
  have room : 3*e+1 ≤ x := exponent_room (by omega)
  have bp : 1 ≤ b := by unfold b;omega
  have cf : c ≤ F := by unfold c F; omega
  have pc : 0 < c := by unfold c;omega
  have start : unusedBelow a c (x+1) ≤ b := window_bound a first rule e he
  have init : unusedBelow a c (F+1) + c = F := by
    apply confined_count first rule
    intro i pi ic
    by_cases hi : i=1
    · rw [hi,first]; unfold F;omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pi.ne'
    have lim : j ≤ 2^e+2*e := by change j ≤ x+2*e;unfold F at cf;omega
    have bound := binary_weight_bound _ _ (in_window first rule he (by omega : 0<j) lim).1
    have step := index_bound rule (by omega : 0<j)
    change a (j+1) ≤ F
    unfold c F at *
    omega
  by_contra! bad
  have upper (n : ℕ) (hn : c ≤ n) (lt : n < F) (hx : x < a n) : a (n+1) ≤ F := by
    have hu := (in_window first rule he (by omega : 0 < n)
      (by change n ≤ x+2*e;unfold F at lt;omega)).2
    change a n ≤ x + 3 * e at hu
    let j := a n - x
    have hj : j ≤ 3 * e := by dsimp [j]; omega
    have hjlen := Nat.le_length_digits_le 2 j (3 * e) hj
    have hweight := binary_weight_bound j _ ((Nat.digits_length_le_iff (by decide) j).1 hjlen)
    have hsum := weight_offset (e := e) (j := j) (by change j<x;omega)
    change (Nat.digits 2 (x+j)).sum = _ at hsum
    rw [show x+j=a n by unfold j;omega] at hsum
    apply pick_low rule (by omega)
    have := holes_mono_time a (F+1) lt.le
    change unusedBelow a F (F+1) ≤ unusedBelow a n (F+1) at this
    unfold b at bad
    omega
  let low := fun n => if a n ≤ x then (1:ℕ) else 0
  have aux (n : ℕ) (cn : c ≤ n) (nf : n ≤ F) :
      unusedBelow a n (F+1)+n+unusedBelow a n (x+1)+low n ≤ F+b+1 := by
    induction n,cn using Nat.le_induction with
    | base => unfold low;split <;> omega
    | succ n cn ih =>
      have h := ih (by omega)
      have l := hole_step a n x (rule n (by omega)).1
      have u := hole_step a n F (rule n (by omega)).1
      have v := upper n cn nf
      unfold low at *
      split_ifs at * <;> omega
  have := aux F cf le_rfl
  omega

theorem main : H1 → H2 → OMA.R_oeis_a357993_R1.H1 := by
  intro two more a first rule e he x b c hx no hi
  let F := x+2*e-2
  have room : 3*e+1 ≤ x := exponent_room (by omega)
  have pc : 0 < c := by unfold c;omega
  have cf : c ≤ F := by unfold c F;omega
  by_contra! bad
  have heavy (n : ℕ) (cn : c ≤ n) (nf : n ≤ F) :
      2 < (Nat.digits 2 (a n)).sum := bad n cn (by unfold F at nf;omega)
  have keep (y : ℕ) (hy : Unused a c y) (ly : (Nat.digits 2 y).sum ≤ 2) : Unused a F y := by
    refine ⟨hy.1,?_⟩
    intro i hmem eq
    obtain ⟨pi,fi⟩ := mem_Icc.mp hmem
    by_cases h : i ≤ c
    · exact hy.2 i (mem_Icc.mpr ⟨pi,h⟩) eq
    have := heavy i (by omega) fi
    rw [eq] at this
    omega
  let k := unusedBelow a F (x+1)
  have low : 2 ≤ k := by
    suffices aux : ∀ n : ℕ, c ≤ n → n ≤ F → 2 ≤ unusedBelow a n (x+1) from aux F cf le_rfl
    intro n cn nf
    induction n,cn using Nat.le_induction with
    | base => exact hi
    | succ n cn ih =>
      obtain ⟨u,w⟩ := rule n (by omega)
      have h := hole_step a n x u
      have pre := ih (by omega)
      split at h
      · rename_i sm
        have := heavy n cn (by omega)
        have strong : unusedBelow a n (a (n+1)) + 1 ≤ unusedBelow a n (x+1) := by
          have bump : unusedBelow a n (a (n+1)+1) = unusedBelow a n (a (n+1))+1 := by
            unfold unusedBelow
            rw [range_add_one,filter_insert]
            simp [u]
          rw [← bump]
          exact holes_mono_value a n (by omega)
        omega
      · omega
  have cap : unusedBelow a F (F+1) < b := final_cap first rule he low
  have klt : k < b := lt_of_le_of_lt (holes_mono_value a F
    (show x+1 ≤ F+1 by unfold F;omega)) cap
  let count := fun n u v r : ℕ =>
    ((Ioc u v).filter (fun j => Unused a n j ∧ (Nat.digits 2 j).sum ≤ r)).card
  have press (z : ℕ) (xz : x ≤ z) (_zf : z ≤ F) :
      let r := k + count c x z 2
      count c 0 F r + r ≤ unusedBelow a c (z+1) + b := by
    intro r
    have final : r ≤ unusedBelow a F (z+1) := by
      let A := (range (x+1)).filter (Unused a F)
      let B := (Ioc x z).filter (fun j => Unused a c j ∧ (Nat.digits 2 j).sum ≤ 2)
      have dis : Disjoint A B := by
        apply disjoint_left.mpr
        intro i ia ib
        have := mem_range.mp (mem_filter.mp ia).1
        have := (mem_Ioc.mp (mem_filter.mp ib).1).1
        omega
      change A.card + B.card ≤ _
      rw [← card_union_of_disjoint dis]
      unfold unusedBelow
      apply card_le_card
      intro j hj
      rcases mem_union.mp hj with ha|hb
      · obtain ⟨m,h⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp m;omega),h⟩
      · obtain ⟨m,h,l⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (mem_Ioc.mp m).2),keep j h l⟩
    have h := transfer rule pc cf final
    have inter : Ioc 0 F = Icc 1 F := by ext i;simp;omega
    unfold count
    rw [inter]
    exact h.trans (by omega)
  have nm (n : ℕ) (cn : c ≤ n) (nf : n ≤ F) := no n cn (by unfold F at nf;omega)
  have dec : count F 0 (x+3*e) 2 < count c 0 (x+3*e) 2 := by
    rcases low.eq_or_lt with h|h
    · exact two a first rule e he hx nm (heavy c le_rfl cf) h.symm klt cap press
    · exact more a first rule e he hx nm (heavy c le_rfl cf) h klt cap press
  apply dec.not_ge
  apply card_le_card
  intro i hi
  obtain ⟨m,h,l⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨m,keep i h l,l⟩
end OMA.R_oeis_a357993_R1_H1_R1
