import OMAReductions.R_oeis_a370394_R1_H2_R1_H3_R1

-- Reduction oeis-a370394.R1.H2.R1.H3.R1.H3.R1 of step oeis-a370394.R1.H2.R1.H3.R1.H3
-- Credit: @minimumnz

namespace OMA.R_oeis_a370394_R1_H2_R1_H3_R1_H3_R1

/-!
# Exponentially thin ternary residues for a branch of A370394

Bundle the odd operation with the next division. The first eleven
accelerated steps have a fixed itinerary on the requested progression.
They send 35883 + 354294 q to 1978125 + 19531250 q.

Give each odd state weight 5001 and each even state weight 1000. Along
an orbit above 35883, dividing the running product by the corresponding
power of 3000 bounds the growth factor from above. When the next ternary
digit of q is free, exactly one of the three choices produces an odd
state. The total weight thus grows by 7001 per level. Lemma thin gives
the resulting exponential bound on the fraction of possible exceptions.

For a return with i odd and j even accelerated steps, a second estimate
using both sides of the floor errors forces
    43/63 < i/(i+j) < 114/167.
These are Farey neighbors, so the return time is at least 230. H1 asks
only about such long returns reachable from this progression. H2 treats
escape to infinity for the heavy residues at every level.
-/

section
open Finset Function

variable (T C : ℕ → ℕ)
variable (ht : ∀ x, T x = if x % 2 = 1 then (5*x+1)/3 else x/3)
variable (hc : ∀ x, C x = if x % 2 = 1 then 5001 else 1000)

include ht in
lemma triple (x d : ℕ) (hd : d % 3 ≠ 0) :
    ∃ e, e % 3 ≠ 0 ∧ ∀ q : ℕ, T (x+6*d*q) = T x + 2*e*q := by
  by_cases h : x % 2 = 1
  · refine ⟨5*d,by omega,fun q => ?_⟩
    rw [ht,ht x,if_pos h,if_pos (by rw [mul_assoc];omega)]
    rw [mul_assoc, mul_assoc 2, mul_assoc 5]
    omega
  · refine ⟨d,hd,fun q => ?_⟩
    rw [ht,ht x,if_neg h,if_neg (by rw [mul_assoc];omega),mul_assoc,mul_assoc 2]
    omega

include ht hc in
lemma split (x d : ℕ) (hd : d % 3 ≠ 0) :
    C (T x) + C (T (x+2*d)) + C (T (x+4*d)) = 7001 := by
  have key (y : ℕ) : C (T y) = if y%6 = 3 ∨ y%6 = 4 then 5001 else 1000 := by
    rw [hc,ht]
    split_ifs <;> omega
  have j : (x+2*d)%6 = (x%6+2*(d%3))%6 := by
    calc
      _ = (x%6+2*(d%3)+6*(x/6+d/3))%6 := by congr 1;omega
      _ = _ := Nat.add_mul_mod_self_left _ _ _
  have k : (x+4*d)%6 = (x%6+4*(d%3))%6 := by
    calc
      _ = (x%6+4*(d%3)+6*(x/6+2*(d/3)))%6 := by congr 1;omega
      _ = _ := Nat.add_mul_mod_self_left _ _ _
  rw [key,key,key,j,k]
  have u := Nat.mod_lt x (by decide : 0 < 6)
  have v := Nat.mod_lt d (by decide : 0 < 3)
  interval_cases x % 6 <;> interval_cases d % 3 <;> first | decide | omega

include ht hc in
lemma shift (x d m : ℕ) (hd : d % 3 ≠ 0) :
    ∃ e, e % 3 ≠ 0 ∧ ∀ q : ℕ,
      T^[m] (x+2*d*3^m*q) = T^[m] x + 2*e*q ∧
      (∏ i ∈ range (m+1), C (T^[i] (x+2*d*3^m*q))) =
        ∏ i ∈ range (m+1), C (T^[i] x) := by
  induction m generalizing x d with
  | zero =>
    refine ⟨d,hd,fun q => ?_⟩
    simp only [pow_zero,mul_one,iterate_zero_apply,zero_add,prod_range_one]
    have eq : (x+2*d*q)%2 = x%2 := by rw [mul_assoc];omega
    rw [hc,hc x,eq]
    exact ⟨trivial,rfl⟩
  | succ m ih =>
    obtain ⟨u,hu,h⟩ := triple T ht x d hd
    obtain ⟨e,he,f⟩ := ih (T x) u hu
    refine ⟨e,he,fun q => ?_⟩
    have r : T (x+2*d*3^(m+1)*q) = T x + 2*u*3^m*q := by
      convert h (3^m*q) using 2 <;> ring
    constructor
    · rw [iterate_succ_apply,iterate_succ_apply T m x,r]
      exact (f q).1
    conv_lhs => rw [prod_range_succ']
    conv_rhs => rw [prod_range_succ']
    simp only [iterate_succ_apply,iterate_zero_apply,r]
    have eq : C (x+2*d*3^(m+1)*q) = C x := by
      rw [hc,hc x,show 2*d*3^(m+1)*q = 2*(d*3^(m+1)*q) by ring]
      simp
    rw [(f q).2,eq]

include ht hc in
lemma total (x d m : ℕ) (hd : d % 3 ≠ 0) :
    (∑ q ∈ range (3^m), ∏ i ∈ range (m+1), C (T^[i] (x+2*d*q))) = C x * 7001^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3^(m+1) = 3^m + 3^m + 3^m by ring, sum_range_add,sum_range_add,
      ←sum_add_distrib,←sum_add_distrib,pow_succ 7001,←mul_assoc,←ih,sum_mul]
    refine sum_congr rfl ?_
    intro q _
    let y := x+2*d*q
    obtain ⟨e,he,h⟩ := shift T C ht hc y d m hd
    have h1 := h 1
    have h2 := h 2
    simp only [mul_one] at h1
    have u : x+2*d*(3^m+q) = y+2*d*3^m := by unfold y;ring
    have v : x+2*d*(3^m+3^m+q) = y+2*d*3^m*2 := by unfold y;ring
    rw [u,v]
    simp only [prod_range_succ _ (m+1),iterate_succ_apply',h1.1,h2.1,h1.2,h2.2]
    rw [show 2*e*2 = 4*e by ring, ←mul_add,←mul_add,split T C ht hc _ e he]
end

section
open Finset Function

variable (T C : ℕ → ℕ)
variable (ht : ∀ x, T x = if x % 2 = 1 then (5*x+1)/3 else x/3)
variable (hc : ∀ x, C x = if x % 2 = 1 then 5001 else 1000)

include ht hc in
lemma bound (x m : ℕ) (h : ∀ i : ℕ, 35883 ≤ T^[i] x) :
    3000^m*T^[m] x ≤ x * ∏ i ∈ range m, C (T^[i] x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have one : 3000*T (T^[m] x) ≤ T^[m] x*C (T^[m] x) := by
      rw [ht,hc]
      have := h m
      split <;> omega
    rw [prod_range_succ,pow_succ,iterate_succ_apply',mul_assoc,←mul_assoc x]
    exact (Nat.mul_le_mul_left _ one).trans (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ ih)

include ht hc in
lemma thin (m : ℕ) :
    let W := fun q => ∏ i ∈ range (m+1), C (T^[i] (1978125+2*9765625*q))
    ((range (3^m)).filter fun q => 3000^(m+1) ≤ 56*W q).card * 3000^(m+1) ≤
      56*5001*7001^m := by
  intro W
  let S := (range (3^m)).filter fun q => 3000^(m+1) ≤ 56*W q
  have z := total T C ht hc 1978125 9765625 m (by decide)
  rw [hc 1978125,if_pos (by decide)] at z
  calc
    _ = ∑ _q ∈ S, 3000^(m+1) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ q ∈ S, 56*W q := sum_le_sum fun q h => (mem_filter.mp h).2
    _ ≤ ∑ q ∈ range (3^m), 56*W q := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by rw [←mul_sum, mul_assoc 56]; unfold W;rw [z]

include ht in
lemma intro_steps (q : ℕ) :
    T^[11] (35883 + 354294*q) = 1978125+2*9765625*q := by
  simp only [iterate_succ_apply',iterate_zero_apply]
  rw [show T (35883+354294*q) = 59805+590490*q by rw [ht];split <;> omega]
  rw [show T (59805+590490*q) = 99675+984150*q by rw [ht];split <;> omega]
  rw [show T (99675+984150*q) = 166125+1640250*q by rw [ht];split <;> omega]
  rw [show T (166125+1640250*q) = 276875+2733750*q by rw [ht];split <;> omega]
  rw [show T (276875+2733750*q) = 461458+4556250*q by rw [ht];split <;> omega]
  rw [show T (461458+4556250*q) = 153819+1518750*q by rw [ht];split <;> omega]
  rw [show T (153819+1518750*q) = 256365+2531250*q by rw [ht];split <;> omega]
  rw [show T (256365+2531250*q) = 427275+4218750*q by rw [ht];split <;> omega]
  rw [show T (427275+4218750*q) = 712125+7031250*q by rw [ht];split <;> omega]
  rw [show T (712125+7031250*q) = 1186875+11718750*q by rw [ht];split <;> omega]
  rw [show T (1186875+11718750*q) = 1978125+19531250*q by rw [ht];split <;> omega]

include ht hc in
lemma heavy (q m : ℕ)
    (h : ∀ i, 35883 + 354294*q ≤ T^[i] (1978125+2*9765625*q)) :
    let W := fun j => ∏ i ∈ range (m+1), C (T^[i] (1978125+2*9765625*j))
    q % 3^m ∈ (range (3^m)).filter fun j => 3000^(m+1) ≤ 56*W j := by
  intro W
  have z := bound T C ht hc (1978125+2*9765625*q) (m+1) (fun i => by have := h i;omega)
  have res : 3000^(m+1) ≤ 56*W q := by
    apply le_of_mul_le_mul_right _ (show 0 < 35883 + 354294*q by omega)
    apply (Nat.mul_le_mul_left _ (h (m+1))).trans
    refine z.trans ?_
    rw [mul_comm (56 * _),←mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
  obtain ⟨e,he,a⟩ := shift T C ht hc (1978125+2*9765625*(q%3^m)) 9765625 m (by decide)
  have r := (a (q/3^m)).2
  rw [show 1978125+2*9765625*(q%3^m)+2*9765625*3^m*(q/3^m) = 1978125+2*9765625*q by
    rw [add_assoc,mul_assoc (2*9765625),←mul_add,Nat.mod_add_div]] at r
  unfold W at *
  rwa [←r]
end

section
open Finset Function

lemma weight_mono {i j k l a b : ℕ} (h : i ≤ k) (e : i+j=k+l) (ab : b ≤ a) :
    a^i*b^j ≤ a^k*b^l := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show j=u+l by omega,pow_add,pow_add,←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab u))

lemma approx (i j : ℕ) (pos : 0 < i+j)
    (l : 49999^i*9999^j ≤ 30000^(i+j)) (u : 30000^(i+j) ≤ 50001^i*10000^j) :
    230 ≤ i+j := by
  have lb : 43*(i+j) < 63*i := by
    by_contra! h
    have t := Nat.pow_le_pow_left u 63
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at t
    have g := Nat.pow_lt_pow_left (by decide +kernel : 50001^43*10000^20 < 30000^63) pos.ne'
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm 63] at g
    exact (not_lt.mpr (t.trans (weight_mono (by omega) (by omega) (by decide)))) g
  have ub : 167*i < 114*(i+j) := by
    by_contra! h
    have t := Nat.pow_le_pow_left l 167
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at t
    have g := Nat.pow_lt_pow_left (by decide +kernel : 30000^167 < 49999^114*9999^53) pos.ne'
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm 167] at g
    exact (not_lt.mpr ((weight_mono (by omega) (by omega) (by decide)).trans t)) g
  have f : 1 ≤ 63*i-43*(i+j) := by omega
  have g : 1 ≤ 114*(i+j)-167*i := by omega
  omega

variable (T : ℕ → ℕ)
variable (ht : ∀ x, T x = if x % 2 = 1 then (5*x+1)/3 else x/3)

include ht in
lemma sandwich (x m : ℕ) (h : ∀ i, 35883 ≤ T^[i] x) :
    ∃ i j : ℕ, i+j = m ∧
      49999^i*9999^j*x ≤ 30000^m*T^[m] x ∧
      30000^m*T^[m] x ≤ 50001^i*10000^j*x := by
  induction m with
  | zero => exact ⟨0,0,rfl,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨i,j,r,l,u⟩ := ih
    let y := T^[m] x
    have p : 35883 ≤ y := h m
    have join (a b : ℕ) (al : a*y ≤ 30000*T y) (bu : 30000*T y ≤ b*y) :
        (49999^i*9999^j)*a*x ≤ 30000^(m+1)*T^[m+1] x ∧
        30000^(m+1)*T^[m+1] x ≤ (50001^i*10000^j)*b*x := by
      rw [iterate_succ_apply',pow_succ]
      change _ ≤ _ * T y ∧ _ * T y ≤ _
      change _ ≤ _ * y at l
      change _ * y ≤ _ at u
      constructor
      · linarith only [Nat.mul_le_mul_right a l,Nat.mul_le_mul_left (30000^m) al]
      · linarith only [Nat.mul_le_mul_right b u,Nat.mul_le_mul_left (30000^m) bu]
    by_cases o : y%2=1
    · refine ⟨i+1,j,by omega,?_⟩
      rw [pow_succ 49999,pow_succ 50001,mul_right_comm _ 49999,mul_right_comm _ 50001]
      exact join 49999 50001 (by rw [ht,if_pos o];omega) (by rw [ht,if_pos o];omega)
    · refine ⟨i,j+1,by omega,?_⟩
      rw [pow_succ 9999,pow_succ 10000,←mul_assoc _ _ 9999,←mul_assoc _ _ 10000]
      exact join 9999 10000 (by rw [ht,if_neg o];omega) (by rw [ht,if_neg o];omega)
end

open OMA.S_oeis_a370394 Finset Function Filter

/-- Long returns to the same value. Only lengths admitting the indicated
two-sided exponential approximation need to be considered. -/
def H1 : Prop :=
  let A := fun x : ℕ => if x%2 = 1 then (5*x+1)/3 else x/3
  ∀ q a i j : ℕ, 230 ≤ i+j →
    49999^i*9999^j ≤ 30000^(i+j) → 30000^(i+j) ≤ 50001^i*10000^j →
    let y := A^[a] (1978125 + 19531250*q)
    (∀ b < i+j, 35883 + 354294*q ≤ A^[b] y) → A^[i+j] y ≠ y

/-- Escape to infinity on the exceptional tree. The bound in thin shows
that level m contains at most 56 * 5001 * 7001^m / 3000^(m+1) residues. -/
def H2 : Prop :=
  let A := fun x : ℕ => if x%2 = 1 then (5*x+1)/3 else x/3
  let B := fun x : ℕ => if x%2 = 1 then 5001 else 1000
  let W := fun m q : ℕ => ∏ i ∈ range (m+1), B (A^[i] (1978125 + 19531250*q))
  ∀ q : ℕ, (∀ m : ℕ, 3000^(m+1) ≤ 56 * W m (q % 3^m)) →
    ¬ Tendsto (fun i : ℕ => A^[i] (1978125 + 19531250*q)) atTop atTop

lemma access (T : ℕ → ℕ) (ht : ∀ x, T x = if x%2 = 1 then (5*x+1)/3 else x/3)
    (n k : ℕ) : ∃ t, f^[t] n = T^[k] n := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨t,h⟩ := ih
    rw [iterate_succ_apply',ht]
    split
    next ho =>
      refine ⟨2+t,?_⟩
      rw [iterate_add_apply,h,iterate_succ_apply',iterate_one,f,f,if_pos ho,if_neg (by omega)]
    next he =>
      refine ⟨1+t,?_⟩
      rw [iterate_add_apply,h,iterate_one,f,if_neg he]

theorem main : H1 → H2 → OMA.R_oeis_a370394_R1_H2_R1_H3_R1.H3 := by
  intro cycle escape n hn hr
  simp only [List.mem_singleton] at hr
  let q := n/354294
  have eq : n = 35883+354294*q := by unfold q;omega
  let A := fun x : ℕ => if x%2 = 1 then (5*x+1)/3 else x/3
  let B := fun x : ℕ => if x%2 = 1 then 5001 else 1000
  let x := 1978125 + 19531250*q
  have hs : A^[11] n = x := by rw [eq];exact intro_steps A (fun _ => rfl) q
  by_contra! fail
  have large (i : ℕ) : 35883+354294*q ≤ A^[i] x := by
    obtain ⟨k,h⟩ := access A (fun _ => rfl) n (i+11)
    rw [iterate_add_apply,hs] at h
    rw [←h,←eq]
    exact fail k
  have inj : Function.Injective (fun i : ℕ => A^[i] x) := by
    suffices no : ∀ a b : ℕ, a < b → A^[a] x ≠ A^[b] x by
      intro i j h
      rcases lt_trichotomy i j with l|l|l
      · exact (no _ _ l h).elim
      · exact l
      · exact (no _ _ l h.symm).elim
    intro a b ab e
    let y := A^[a] x
    have pos : 0 < y := by have := large a;unfold y;omega
    have base (k : ℕ) : 35883+354294*q ≤ A^[k] y := by
      unfold y
      rw [←iterate_add_apply]
      exact large _
    have ret : A^[b-a] y = y := by
      unfold y
      rw [←iterate_add_apply,Nat.sub_add_cancel ab.le,e]
    obtain ⟨i,j,s,l,u⟩ := sandwich A (fun _ => rfl) y (b-a)
      (fun k => by have := base k;omega)
    rw [ret,←s] at l u
    have lo := Nat.le_of_mul_le_mul_right l pos
    have hi := Nat.le_of_mul_le_mul_right u pos
    have ll := approx i j (by omega) lo hi
    exact cycle q a i j ll lo hi (fun k _ => base k) (by rw [s];exact ret)
  apply escape q _ (by simpa only [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite)
  intro m
  exact (mem_filter.mp (heavy A B (fun _ => rfl) (fun _ => rfl) q m large)).2

end OMA.R_oeis_a370394_R1_H2_R1_H3_R1_H3_R1
