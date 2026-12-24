import OMAReductions.R_Kurepa_kurepa_conjecture_R1_H2_R1
import Mathlib

-- Reduction Kurepa.kurepa_conjecture.R1.H2.R1.H1.R2 of step Kurepa.kurepa_conjecture.R1.H2.R1.H1
-- Credit: @Falcury

/-! # Signed derangements and the even moments of their value distribution

For f(x+1) = 1-(x+1)f(x), the number of matches with any fixed nonzero
polynomial of degree r satisfies h N ≤ p + choose(h,3) + (r+1) choose(h,2)
for all h. For the zero polynomial the final term can be removed entirely.

The negative sum of the even moments 2,4,...,p-1 of 2f-1, represented in
[0,p), is either the zero count or the zero count plus (p+1)/2.
The former happens exactly for a vanishing left factorial. This uses only
the multiset, without access to the order or the final entry.
H1 follows from the polynomial bound. The converse proves that H2, the
remaining distribution problem, is also necessary.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R2

open Finset Polynomial
open scoped BigOperators


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1833d08cced1c8251c03d91fba40c749ee8791e7/proofs/Kurepa.kurepa_conjecture.R1.H2.R1.H1.R1.H1.lean#L7-L30 (via LTS Wiki)
private theorem normalize : ∀ p : ℕ, p.Prime → ∀ D : ℕ → ZMod p, D 0 = 1 → (∀ n : ℕ, D (n + 1) = ((n + 1 : ℕ) : ZMod p) * D n + (-1 : ZMod p) ^ (n + 1)) → ∀ n : ℕ, n < p → D n = (n.factorial : ZMod p) * (1 + ∑ k ∈ Finset.Icc 1 n, (-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹) := by
  intro p hp D h0 hrec n
  have : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero =>
    intro _
    have hemp : Finset.Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by norm_num)
    rw [h0, hemp]
    simp
  | succ n ih =>
    intro hn
    have ihn := ih (by omega)
    have hfac : ((n + 1).factorial : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ (n + 1).factorial := (ZMod.natCast_eq_zero_iff _ _).mp h
      exact absurd ((Nat.Prime.dvd_factorial hp).mp hdvd) (by omega)
    have e1 : ((n + 1).factorial : ZMod p) = ((n + 1 : ℕ) : ZMod p) * (n.factorial : ZMod p) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have e2 : ((n + 1).factorial : ZMod p) * (((n + 1).factorial : ZMod p))⁻¹ = 1 := mul_inv_cancel₀ hfac
    rw [hrec n, ihn, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    linear_combination (-(1 + ∑ k ∈ Finset.Icc 1 n, (-1 : ZMod p) ^ k * (k.factorial : ZMod p)⁻¹)) * e1 - ((-1 : ZMod p) ^ (n + 1)) * e2

/-- The signed derangements form a single periodic orbit in the field.
Its terminal value equals the negative of the interior sum. -/
theorem orbit (p : ℕ) (hp : p.Prime) (large : 3 ≤ p) :
    ∃ f : ZMod p → ZMod p, (∀ x, f (x+1) = 1-(x+1)*f x) ∧
      f (-1) = -(∑ k ∈ Icc 1 (p-2), (-1:ZMod p)^k * (k.factorial : ZMod p)⁻¹) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let D := Nat.rec (motive := fun _ => ZMod p) 1 fun n a => ((n+1:ℕ):ZMod p)*a+(-1)^(n+1)
  have recD (n : ℕ) : D (n+1) = ((n+1:ℕ):ZMod p)*D n+(-1)^(n+1) := rfl
  let f := fun x : ZMod p => (-1:ZMod p)^x.val * D x.val
  have terminal : ((p-1:ℕ):ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p),ZMod.natCast_self,Nat.cast_one,zero_sub]
  have atn (n : ℕ) (hn : n < p) : f (n:ZMod p) = (-1:ZMod p)^n*D n := by
    unfold f
    rw [ZMod.val_natCast_of_lt hn]
  refine ⟨f,?_,?_⟩
  · intro x
    obtain ⟨n,hn,rfl⟩ : ∃ n : ℕ, n < p ∧ (n:ZMod p) = x :=
      ⟨x.val,ZMod.val_lt _,ZMod.natCast_zmod_val _⟩
    by_cases h : n+1 < p
    · rw [← Nat.cast_one (R:=ZMod p),← Nat.cast_add,atn (n+1) h,atn n hn,recD]
      have unit : (-1:ZMod p)^(n+1)*(-1:ZMod p)^(n+1) = 1 := by
        rw [← pow_add]; exact (show Even (n+1+(n+1)) from ⟨n+1,rfl⟩).neg_one_pow
      rw [mul_add,unit,pow_succ]
      push_cast
      ring
    · rw [show n=p-1 by omega,terminal,neg_add_cancel,zero_mul,sub_zero]
      simpa [D] using atn 0 hp.pos
  · conv_lhs => rw [← terminal, atn _ (by omega)]
    have even : Even (p-1) := Nat.even_iff.mpr (by have := hp.eq_two_or_odd; omega)
    rw [even.neg_one_pow,one_mul,normalize p hp D rfl recD _ (by omega),
      ZMod.wilsons_lemma p,show p-1=p-2+1 by omega,sum_Icc_succ_top (by omega : 1 ≤ p-2+1),
      show p-2+1=p-1 by omega,even.neg_one_pow,ZMod.wilsons_lemma p]
    simp

/-- A conservation law for the zero and one fibers. -/
theorem conservation {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p)
    (step : ∀ x, f (x+1) = 1-(x+1)*f x) :
    (univ.filter fun x => f x = 1).card =
      (univ.filter fun x => f x = 0).card + if f (-1) = 0 then 0 else 1 := by
  let Z := univ.filter fun x => f x = 0
  have eq : (univ.filter fun x => f x = 1).card = (insert (-1) Z).card := by
    rw [card_filter,← Equiv.sum_comp (Equiv.addRight (1:ZMod p))]
    have e : insert (-1) Z = univ.filter (fun x => f (x+1) = 1) := by
      ext x
      simp only [Z,mem_insert,mem_filter,mem_univ,true_and,step,sub_eq_self,mul_eq_zero,
        add_eq_zero_iff_eq_neg]
    rw [e,card_filter]
    rfl
  rw [eq]
  split
  next h =>
    have : (-1:ZMod p) ∈ Z := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [insert_eq_of_mem this,add_zero]
  next h =>
    exact card_insert_of_notMem (show (-1:ZMod p) ∉ Z from fun he => h (mem_filter.mp he).2)

/-- A nonzero polynomial followed along the recurrence gains one degree
per step. No reduction modulo X^p-X is needed. -/
theorem follow {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p)
    (step : ∀ x, f (x+1) = 1-(x+1)*f x)
    (P : (ZMod p)[X]) (nz : P ≠ 0) (d : ℕ) :
    ∃ Q : (ZMod p)[X], Q ≠ 0 ∧ Q.natDegree = P.natDegree+d ∧
      ∀ x, f x = P.eval x → f (x+(d:ZMod p)) = Q.eval x := by
  induction d with
  | zero => exact ⟨P,nz,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨Q,hq,deg,val⟩ := ih
    let R : (ZMod p)[X] := 1 - (X+C ((d:ZMod p)+1))*Q
    have mul : ((X+C ((d:ZMod p)+1))*Q).natDegree = 1 + (P.natDegree+d) := by
      rw [natDegree_mul (monic_X_add_C _).ne_zero hq,natDegree_X_add_C,deg]
    have dd : R.natDegree = P.natDegree + (d+1) := by
      unfold R
      rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [mul,natDegree_one]; omega),mul]
      omega
    refine ⟨R,fun he => ?_,dd,?_⟩
    · rw [he,natDegree_zero] at dd
      omega
    · intro x hx
      rw [Nat.cast_succ,← add_assoc, step, val x hx]
      simp [R,add_assoc]

/-- At offset d+1, the graph can visit a polynomial of degree r at both
ends in at most d+1+r positions. The zero polynomial saves one root. -/
theorem contacts {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p)
    (step : ∀ x, f (x+1) = 1-(x+1)*f x)
    (P : (ZMod p)[X]) (d : ℕ) :
    ∃ R : (ZMod p)[X], R ≠ 0 ∧
      R.natDegree = d + (if P = 0 then 0 else P.natDegree+1) ∧
      ∀ x, f x = P.eval x →
        f (x+((d+1:ℕ):ZMod p)) = P.eval (x+((d+1:ℕ):ZMod p)) → R.eval x = 0 := by
  classical
  by_cases z : P = 0
  · subst P
    obtain ⟨Q,hq,deg,val⟩ := follow f step 1 one_ne_zero d
    refine ⟨Q.comp (X+C 1),?_,?_,?_⟩
    · intro he
      have := congrArg (fun S : (ZMod p)[X] => S.comp (X-C 1)) he
      simp [comp_assoc] at this
      exact hq this
    · rw [natDegree_comp,natDegree_X_add_C,deg]; simp
    intro x h hx
    have one : f (x+1) = (1 : (ZMod p)[X]).eval (x+1) := by simp [step,h]
    have e := val _ one
    rw [eval_comp,eval_add,eval_X,eval_C,← e]
    simpa [add_assoc,add_comm,add_left_comm] using hx
  obtain ⟨Q,hq,deg,val⟩ := follow f step P z (d+1)
  let G := P.comp (X+C (((d+1:ℕ):ZMod p)))
  have dg : G.natDegree = P.natDegree := by unfold G; rw [natDegree_comp,natDegree_X_add_C,mul_one]
  have ne : G.natDegree < Q.natDegree := by omega
  have dd := natDegree_sub_eq_left_of_natDegree_lt ne
  refine ⟨Q-G,fun he => ?_,?_,?_⟩
  · rw [he,natDegree_zero] at dd
    omega
  · rw [dd,if_neg z,deg]; omega
  intro x h hx
  rw [eval_sub,← val _ h,hx]
  simp [G]

/-- Incrementally exposing translates costs at most one triangular
number and one linear term per new translate. -/
theorem packing {α : Type*} [DecidableEq α] (T : ℕ → Finset α) (m r : ℕ)
    (size : ∀ i, (T i).card = m)
    (meet : ∀ i d, (T i ∩ T (i+(d+1))).card ≤ d+r)
    (h : ℕ) :
    h*m ≤ ((range h).biUnion T).card + h.choose 3 + r*h.choose 2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    let U := (range h).biUnion T
    have cap : (U ∩ T h).card ≤ h.choose 2 + r*h := by
      have sub : U ∩ T h ⊆ (range h).biUnion (fun d => T (h-(d+1)) ∩ T h) := by
        intro x hx
        obtain ⟨hu,hh⟩ := mem_inter.mp hx
        obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hu
        have := mem_range.mp hi
        exact mem_biUnion.mpr ⟨h-(i+1),mem_range.mpr (by omega),mem_inter.mpr
          ⟨by rw [show h-(h-(i+1)+1) = i by omega]; exact ht,hh⟩⟩
      refine ((card_le_card sub).trans card_biUnion_le).trans ?_
      calc
        _ ≤ ∑ d ∈ range h, (d+r) := by
          refine sum_le_sum fun d hd => ?_
          have := meet (h-(d+1)) d
          rwa [Nat.sub_add_cancel (mem_range.mp hd)] at this
        _ = _ := by
          rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,Nat.choose_two_right,mul_comm h r]
          have := sum_range_id_mul_two h
          omega
    have u := card_union_add_card_inter U (T h)
    rw [size] at u
    rw [range_add_one,biUnion_insert,union_comm,Nat.choose_succ_succ h 2,
      Nat.choose_succ_succ h 1,Nat.choose_one_right,mul_add,Nat.succ_mul]
    change h*m + m ≤ (U ∪ T h).card + (h.choose 2 + h.choose 3) + (r*h + r*h.choose 2)
    unfold U at *
    omega

/-- For every h, an explicit bound on agreement with any polynomial.
For fixed degree, choosing h of order p^(1/3) gives O(p^(2/3)) agreements. -/
theorem agreement {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p)
    (step : ∀ x, f (x+1) = 1-(x+1)*f x)
    (P : (ZMod p)[X]) (h : ℕ) :
    h * (univ.filter fun x => f x = P.eval x).card ≤
      p + h.choose 3 + (if P = 0 then 0 else P.natDegree+1)*h.choose 2 := by
  let A := univ.filter fun x => f x = P.eval x
  let T := fun i : ℕ => A.image fun x => x-(i:ZMod p)
  have size (i) : (T i).card = A.card := card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)
  have hit {i x} (hx : x ∈ T i) : f (x+(i:ZMod p)) = P.eval (x+i) := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [sub_add_cancel]
    exact (mem_filter.mp hy).2
  have meet (i d : ℕ) :
      (T i ∩ T (i+(d+1))).card ≤ d + (if P = 0 then 0 else P.natDegree+1) := by
    obtain ⟨R,nz,deg,key⟩ := contacts f step P d
    refine (card_le_card_of_injOn (fun x => x+(i:ZMod p)) ?_ ?_).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' R).trans_eq deg))
    · intro x hx
      obtain ⟨a,b⟩ := mem_inter.mp hx
      change x+(i:ZMod p) ∈ R.roots.toFinset
      rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def]
      apply key _ (hit a)
      simpa only [Nat.cast_add,add_assoc] using hit b
    · exact fun _ _ _ _ e => add_right_cancel e
  have ub := card_le_univ ((range h).biUnion T)
  rw [ZMod.card] at ub
  exact (packing T A.card _ size meet h).trans (by gcongr)

theorem sparse {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p)
    (step : ∀ x, f (x+1) = 1-(x+1)*f x) (h : ℕ) :
    h * (univ.filter fun x => f x = 0).card ≤ p + h.choose 3 := by
  simpa using agreement f step 0 h

theorem critical {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p)
    (step : ∀ x, f (x+1) = 1-(x+1)*f x) :
    (univ.filter fun x => f x * (1-f x) = 0).card =
      2 * (univ.filter fun x => f x = 0).card + if f (-1) = 0 then 0 else 1 := by
  let Z := univ.filter fun x => f x = 0
  let O := univ.filter fun x => f x = 1
  have dis : Disjoint Z O := disjoint_left.mpr fun x hz ho =>
    zero_ne_one ((mem_filter.mp hz).2.symm.trans (mem_filter.mp ho).2)
  have e : (univ.filter fun x => f x * (1-f x) = 0) = Z ∪ O := by
    ext x
    simp only [Z,O,mem_filter,mem_union,mem_univ,true_and,mul_eq_zero,sub_eq_zero]
    tauto
  rw [e,card_union_of_disjoint dis]
  unfold Z O
  rw [conservation f step]
  omega

/-- A trace involving only even moments of the centered sequence.
The outer negative sign normalizes (p-1)/2 to one half in the field. -/
theorem trace_count {p : ℕ} [Fact p.Prime] (odd : p % 2 = 1)
    (f : ZMod p → ZMod p) :
    2 * (-(∑ j ∈ range ((p-1)/2), ∑ x : ZMod p, (2*f x-1)^(2*(j+1)))) =
      ((univ.filter fun x => f x * (1-f x) = 0).card : ZMod p) := by
  let m := (p-1)/2
  have pm : 2*m+1 = p := by unfold m; omega
  have hm : 2*(m:ZMod p)+1 = 0 := by
    have := congrArg (fun n : ℕ => (n:ZMod p)) pm
    simpa using this
  have key (x : ZMod p) :
      2 * (-(∑ j ∈ range m, (2*f x-1)^(2*(j+1)))) =
        if f x * (1-f x) = 0 then 1 else 0 := by
    let a := 2*f x-1
    have sq : a^2 = 1 ↔ f x * (1-f x) = 0 := by
      have ne : (2:ZMod p) ≠ 0 := by intro h; rw [h] at hm; simp at hm
      have e : 1 - a^2 = 2^2 * (f x * (1-f x)) := by unfold a; ring
      rw [← sub_eq_zero,← neg_eq_zero,neg_sub,e,mul_eq_zero]
      simp [ne]
    split
    next hx =>
      have e := sq.mpr hx
      change 2 * (-(∑ j ∈ range m, a^(2*(j+1)))) = 1
      simp only [pow_mul,e,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
      linear_combination -hm
    next hx =>
      have e := mt sq.mp hx
      have tel : (∑ j ∈ range m, a^(2*(j+1))) * (a^2-1) = 0 := by
        calc
          _ = ∑ j ∈ range m, (a^(2*(j+1+1))-a^(2*(j+1))) := by
            rw [sum_mul]
            refine sum_congr rfl fun j _ => ?_
            rw [mul_add 2 (j+1) 1,mul_one,pow_add,mul_sub,mul_one]
          _ = a^(2*(m+1))-a^(2*(0+1)) := sum_range_sub (fun j => a^(2*(j+1))) m
          _ = 0 := by
            rw [show 2*(m+1)=p+1 by omega,pow_succ,ZMod.pow_card]
            ring
      have hz := (mul_eq_zero.mp tel).resolve_right (sub_ne_zero.mpr e)
      change 2 * (-(∑ j ∈ range m, a^(2*(j+1)))) = 0
      rw [hz,neg_zero,mul_zero]
  rw [sum_comm]
  rw [← sum_neg_distrib,mul_sum]
  exact (sum_congr rfl (fun x _ => key x)).trans (sum_boole _ _)

/-- The least natural representative lies either at the zero count or
exactly (p+1)/2 above it. For p≥13 there is no wraparound. -/
theorem trace_value {p : ℕ} [Fact p.Prime] (large : 13 ≤ p) (odd : p % 2 = 1)
    (f : ZMod p → ZMod p) (step : ∀ x, f (x+1) = 1-(x+1)*f x) :
    (-(∑ j ∈ range ((p-1)/2), ∑ x : ZMod p, (2*f x-1)^(2*(j+1)))).val =
      (univ.filter fun x => f x = 0).card + if f (-1) = 0 then 0 else (p+1)/2 := by
  let z := (univ.filter fun x => f x = 0).card
  let b := if f (-1) = 0 then 0 else (p+1)/2
  have two : (2:ZMod p) ≠ 0 := by
    have h : ((2:ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using h
  have bound : 3*z ≤ p+1 := by simpa [z] using sparse f step 3
  have small : z+b < p := by unfold b; split <;> omega
  rw [← ZMod.val_natCast_of_lt small]
  apply congrArg ZMod.val
  apply mul_left_cancel₀ two
  rw [trace_count odd,critical f step]
  change ((2*z+(if f (-1) = 0 then 0 else 1):ℕ):ZMod p) = 2*((z+b:ℕ):ZMod p)
  unfold b
  split
  · push_cast; ring
  · have eq : 2*(((p+1)/2:ℕ):ZMod p) = 1 := by
      have h := congrArg (fun n : ℕ => (n:ZMod p)) (show 2*((p+1)/2) = p+1 by omega)
      simpa using h
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_add,mul_add,eq]

theorem unique {p : ℕ} [Fact p.Prime] {f g : ZMod p → ZMod p}
    (hf : ∀ x, f (x+1) = 1-(x+1)*f x) (hg : ∀ x, g (x+1) = 1-(x+1)*g x) :
    f = g := by
  have e (i : ℕ) : f i = g i := by
    induction i with
    | zero =>
      have a := hf (-1)
      have b := hg (-1)
      simp at a b
      simp [a,b]
    | succ i ih => rw [Nat.cast_succ,hf,hg,ih]
  funext x
  simpa using e x.val

/-- A bound for the zero fiber at every window length. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ f : ZMod p → ZMod p, (∀ x, f (x+1) = 1-(x+1)*f x) →
    ∀ h : ℕ, h * (univ.filter fun x => f x = 0).card ≤ p + h.choose 3

/-- Can the even moments beat the sparse-fiber bound at some length?
This depends only on the multiset of values, with no designated index. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 50000 < p → p % 4 = 1 →
    ∀ f : ZMod p → ZMod p, (∀ x, f (x+1) = 1-(x+1)*f x) →
      ∃ h : ℕ, p + h.choose 3 <
        h * (-(∑ j ∈ range ((p-1)/2), ∑ x : ZMod p, (2*f x-1)^(2*(j+1)))).val

theorem first : H1 := by
  intro p hp f step h
  exact sparse f step h

theorem converse (answer : OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1.H1) : H2 := by
  intro p inst big mod4 f step
  have hp := inst.out
  obtain ⟨g,hg,eq⟩ := orbit p hp (by omega)
  have nz : f (-1) ≠ 0 := by
    rw [unique step hg,eq]
    exact neg_ne_zero.mpr (answer p big hp mod4)
  refine ⟨2,?_⟩
  rw [trace_value (by omega) (by omega) f step,if_neg nz,show Nat.choose 2 3 = 0 by decide]
  omega

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1.H1 := by
  intro bound moments p big hp mod4 hz
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨f,step,eq⟩ := orbit p hp (by omega)
  rw [hz,neg_zero] at eq
  obtain ⟨h,lt⟩ := moments p big mod4 f step
  rw [trace_value (by omega) (by omega) f step,if_pos eq,add_zero] at lt
  exact (bound p f step h).not_gt lt

end OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R2
