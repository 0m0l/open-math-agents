import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# No simultaneous even-odd zero modulo 43 squared

Use the weighted walk on nonnegative integers with weight k for a
step from k to a neighboring integer. If A(n,k) is its total weight
after n steps starting at k, then A(n,1) = 2^n times the zigzag number,
by the binomial product rule and the parent reduction's André recurrence.

The finite calculation checks the combination
A(n+86,k) + 2 A(n+44,k) + A(n+2,k) at n = 0 for 0 ≤ k ≤ 86.
The recurrence propagates divisibility by 43 for k ≤ 86 and by 43²
for k ≤ 43. The factors at k = 86 and k = 43 enforce the two boundaries.

Consequently any zero at s+42t, for s ≥ 2, forces
A(s,1) = t (A(s,1) + A(s+42,1)) modulo 43². For the 21 possible even
starting indices s = 2,4,...,42 and their odd successors the coefficient
of t is divisible by 43. The last check only needs t modulo 43.
The argument gives the conclusion at every positive index pair.
-/

namespace Zig43
def A : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, k => k * (A n (k-1) + A n (k+1))

private def tailStep : ℕ → List ℕ → List ℕ
  | k, x :: y :: z :: xs => (k * (x+z)) % 1849 :: tailStep (k+1) (y :: z :: xs)
  | _, _ => []

private def row : ℕ → List ℕ
  | 0 => List.replicate 173 1
  | n+1 => 0 :: tailStep 1 (row n)

private def tab (n k : ℕ) : ℕ := (row n).getD k 0

private def baseCheck : Bool :=
  (List.range 87).all fun k => (tab 86 k + 2 * tab 44 k + tab 2 k) % 1849 == 0

private def smallCheck : Bool :=
  (List.range 21).all fun i =>
    let s := 2*i+2
    let x := tab s 1
    let y := tab (s+1) 1
    let u := x + tab (s+42) 1
    let v := y + tab (s+43) 1
    u % 43 == 0 && v % 43 == 0 &&
    (List.range 43).all (fun t =>
      x % 1849 != (t*u) % 1849 || y % 1849 != (t*v) % 1849)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem base_check : baseCheck = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem small_check : smallCheck = true := by decide +kernel

open Finset

private theorem split (n : ℕ) (f g : ℕ → ℕ) :
    (∑ j ∈ range (n+2), (n+1).choose j * f j * g (n+1-j)) =
    (∑ j ∈ range (n+1), n.choose j * f (j+1) * g (n-j)) +
    (∑ j ∈ range (n+1), n.choose j * f j * g (n-j+1)) := by
  let h (j : ℕ) := n.choose j * f j * g (n+1-j)
  have he : (∑ j ∈ range (n+1), h j) =
      ∑ j ∈ range (n+1), n.choose j * f j * g (n-j+1) := by
    refine sum_congr rfl ?_
    intro j hj
    have := mem_range.mp hj
    dsimp [h]
    rw [show n+1-j = n-j+1 by omega]
  have hz : (∑ j ∈ range (n+2), h j) = ∑ j ∈ range (n+1), h j := by
    rw [sum_range_succ]
    simp [h]
  rw [← he,← hz, sum_range_succ', sum_range_succ' h]
  rw [← add_assoc,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro j _
    dsimp [h]
    rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
    ring
  · simp [h]

private theorem binomial (n k l : ℕ) :
    A n (k+l) = ∑ j ∈ range (n+1), n.choose j * A j k * A (n-j) l := by
  induction n generalizing k l with
  | zero => simp [A]
  | succ n ih =>
    rw [split n (fun j => A j k) (fun j => A j l)]
    have hk : k * A n (k+l-1) = k * A n (k-1+l) := by
      cases k with
      | zero => simp
      | succ k => rw [show k+1+l-1 = k+1-1+l by omega]
    have hl : l * A n (k+l-1) = l * A n (k+(l-1)) := by
      cases l with
      | zero => simp
      | succ l => rw [show k+(l+1)-1 = k+(l+1-1) by omega]
    have h : A (n+1) (k+l) =
        k * A n (k-1+l) + k * A n (k+1+l) +
        (l * A n (k+(l-1)) + l * A n (k+(l+1))) := by
      rw [A,add_mul,mul_add,mul_add,hk,hl,
        show k+1+l = k+l+1 by omega,show k+(l+1) = k+l+1 by omega]
    rw [h,ih,ih,ih,ih]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have step (i t : ℕ) : A (i+1) t = t*(A i (t-1)+A i (t+1)) := rfl
    rw [step j k,step (n-j) l]
    ring

private theorem bridge (E : ℕ → ℕ) (e0 : E 0 = 1) (e1 : E 1 = 1)
    (recE : ∀ {n : ℕ}, 1 ≤ n → 2 * E (n+1) =
        ∑ j ∈ range (n+1), n.choose j * E j * E (n-j))
    (n : ℕ) : A n 1 = 2^n * E n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n
    · simp [A,e0]
    by_cases hz : n = 0
    · subst n
      simp [A,e1]
    have h0 : A n 0 = 0 := by
      cases n with
      | zero => contradiction
      | succ m => simp [A]
    have h : A (n+1) 1 = A n (1+1) := by
      change 1 * (A n 0 + A n (1+1)) = _
      rw [h0,zero_add,one_mul]
    rw [h,binomial n 1 1,pow_succ,mul_assoc,recE (by omega),Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [ih j (by omega), ih (n-j) (by omega)]
    have he : 2^n = (2:ℕ)^j * 2^(n-j) := by
      rw [← pow_add,show j+(n-j)=n by omega]
    rw [he]
    ring

private theorem get_tail (k : ℕ) (xs : List ℕ) (j : ℕ) (h : j + 3 ≤ xs.length) :
    (tailStep k xs).getD j 0 =
      ((k+j) * (xs.getD j 0 + xs.getD (j+2) 0)) % 1849 := by
  induction j generalizing k xs with
  | zero =>
    match xs with
    | x :: y :: z :: l => rfl
    | [] | [_] | [_,_] => simp at h
  | succ j ih =>
    match xs with
    | x :: y :: z :: l =>
      have hh := ih (k+1) (y::z::l) (by simp at h ⊢; omega)
      rw [show k+1+j = k+j.succ by omega] at hh
      exact hh
    | [] | [_] | [_,_] => simp at h

private theorem length_tail (k : ℕ) (xs : List ℕ) :
    (tailStep k xs).length = xs.length-2 := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    match xs with
    | [] | [_] => rfl
    | y :: z :: l =>
      rw [tailStep,List.length_cons,ih]
      simp

private theorem row_length (n : ℕ) (h : n ≤ 86) : (row n).length = 173-n := by
  induction n with
  | zero => rw [row,List.length_replicate]
  | succ n ih =>
    rw [row,List.length_cons,length_tail,ih (by omega)]
    omega

private theorem tab_spec (n k : ℕ) (hn : n ≤ 86) (hk : k+n < 173) :
    A n k ≡ tab n k [MOD 1849] := by
  induction n generalizing k with
  | zero =>
    have : (List.replicate 173 (1:ℕ))[k]? = some 1 := by
      rw [List.getElem?_replicate, if_pos (show k < 173 by omega)]
    simp only [tab,row,A,List.getD,this, Option.getD_some]
    exact Nat.ModEq.refl _
  | succ n ih =>
    cases k with
    | zero => simp [A,tab,row,List.getD]; rfl
    | succ k =>
      have he : tab (n+1) (k+1) =
          ((k+1) * (tab n k + tab n (k+2))) % 1849 := by
        have h := get_tail 1 (row n) k (by rw [row_length n (by omega)]; omega)
        rw [Nat.add_comm 1 k] at h
        exact h
      rw [he,A,Nat.succ_sub_one]
      exact ((ih k (by omega) (by omega)).add (ih (k+2) (by omega) (by omega)) |>.mul_left
        (k+1)).trans (Nat.mod_modEq _ _).symm

private def C (n k : ℕ) := A (n+86) k + 2*A (n+44) k + A (n+2) k

private theorem base_div (k : ℕ) (h : k ≤ 86) : 1849 ∣ C 0 k := by
  have hc := List.all_eq_true.mp base_check k (List.mem_range.mpr (by omega))
  have eq := of_decide_eq_true (show decide ((tab 86 k + 2*tab 44 k + tab 2 k) % 1849 = 0) = true
    from by simpa using hc)
  have he := ((tab_spec 86 k (by decide) (by omega)).add
    ((tab_spec 44 k (by decide) (by omega)).mul_left 2)).add (tab_spec 2 k (by decide) (by omega))
  exact Nat.dvd_of_mod_eq_zero (he.trans (show _ ≡ 0 [MOD 1849] from eq))

private theorem C_step (n k : ℕ) : C (n+1) k = k*(C n (k-1)+C n (k+1)) := by
  have step (m : ℕ) : A (m+1) k = k*(A m (k-1)+A m (k+1)) := rfl
  unfold C
  rw [show n+1+86=n+86+1 by omega,show n+1+44=n+44+1 by omega,
    show n+1+2=n+2+1 by omega, step (n+86), step (n+44), step (n+2)]
  ring

private theorem vanish (n : ℕ) :
    (∀ k ≤ 43, 1849 ∣ C n k) ∧ (∀ k ≤ 86, 43 ∣ C n k) := by
  induction n with
  | zero =>
    exact ⟨fun k hk => base_div k (by omega),
      fun k hk => dvd_trans (by decide : 43 ∣ 1849) (base_div k hk)⟩
  | succ n ih =>
    constructor
    · intro k hk
      rw [C_step]
      by_cases h : k = 43
      · subst k
        exact mul_dvd_mul (dvd_refl 43) (dvd_add (ih.2 (43-1) (by decide)) (ih.2 (43+1) (by decide)))
      · exact dvd_mul_of_dvd_right (dvd_add (ih.1 _ (by omega)) (ih.1 _ (by omega))) _
    · intro k hk
      rw [C_step]
      by_cases h : k = 86
      · subst k
        exact dvd_mul_of_dvd_left (by decide) _
      · exact dvd_mul_of_dvd_right (dvd_add (ih.2 _ (by omega)) (ih.2 _ (by omega))) _

private def z (n : ℕ) : ZMod 1849 := A n 1

private theorem shift (s : ℕ) (h : 2 ≤ s) :
    z (s+84) + 2*z (s+42) + z s = 0 := by
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr ((vanish (s-2)).1 1 (by decide))
  unfold C at hh
  rw [show s-2+86=s+84 by omega,show s-2+44=s+42 by omega,show s-2+2=s by omega] at hh
  push_cast at hh
  exact hh

private theorem peel (s t : ℕ) (hs : 2 ≤ s) (h : z (s+42*t) = 0) :
    z s = (t : ZMod 1849) * (z s + z (s+42)) := by
  induction t generalizing s with
  | zero => simpa using h
  | succ t ih =>
    rw [show s+42*(t+1) = s+42+42*t by omega] at h
    have H := ih (s+42) (by omega) h
    rw [show s+42+42 = s+84 by omega] at H
    push_cast
    linear_combination -H - (t : ZMod 1849) * shift s hs

private theorem test_index (s t : ℕ) (hs : 2 ≤ s) (hle : s ≤ 43)
    (hu : 43 ∣ (tab s 1 + tab (s+42) 1)) (h : z (s+42*t) = 0) :
    tab s 1 % 1849 = (t % 43 * (tab s 1 + tab (s+42) 1)) % 1849 := by
  have he := peel s t hs h
  have cast (m : ℕ) (hm : m ≤ 86) : z m = (tab m 1 : ZMod 1849) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (tab_spec m 1 hm (by omega))
  rw [cast s (by omega),cast (s+42) (by omega)] at he
  have div : 1849 ∣ 43 * (t/43) * (tab s 1 + tab (s+42) 1) := by
    exact mul_dvd_mul (dvd_mul_right _ _) hu
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr div
  have ht := congrArg (fun x : ℕ => (x : ZMod 1849)) (Nat.mod_add_div t 43)
  push_cast at eq ht
  change tab s 1 ≡ _ [MOD 1849]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  linear_combination he + eq - ((tab s 1 : ZMod 1849) + tab (s+42) 1) * ht

private theorem separate (k : ℕ) (hk : 1 ≤ k) :
    ¬ (z (2*k) = 0 ∧ z (2*k+1) = 0) := by
  rintro ⟨hx,hy⟩
  let i := (k-1)%21
  let t := (k-1)/21
  let s := 2*i+2
  have hi : i < 21 := by dsimp [i]; omega
  have he : 2*k = s+42*t := by dsimp [s,t,i]; omega
  have cert := List.all_eq_true.mp small_check i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at cert
  obtain ⟨⟨hd,hd'⟩,test⟩ := cert
  rw [he] at hx hy
  rw [show s+42*t+1 = s+1+42*t by omega] at hy
  have X := test_index s t (by dsimp [s]; omega) (by dsimp [s]; omega)
    (Nat.dvd_of_mod_eq_zero hd) hx
  have Y := test_index (s+1) t (by dsimp [s]; omega) (by dsimp [s]; omega)
    (Nat.dvd_of_mod_eq_zero hd') hy
  have fail := test (t%43) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change (tab s 1 % 1849 != (t%43 * (tab s 1 + tab (s+42) 1)) % 1849 ||
    tab (s+1) 1 % 1849 != (t%43 * (tab (s+1) 1 + tab (s+1+42) 1)) % 1849) = true at fail
  simp [X,Y] at fail

theorem no_pair (E : ℕ → ℕ) (scaled : ∀ n, A n 1 = 2^n * E n) (k : ℕ) (hk : 1 ≤ k) :
    ¬ (43^2 ∣ E (2*k) ∧ 43^2 ∣ E (2*k+1)) := by
  have transport (n) (hd : 43^2 ∣ E n) : z n = 0 := by
    unfold z
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    rw [scaled]
    exact dvd_mul_of_dvd_right hd _
  exact fun h => separate k hk ⟨transport _ h.1,transport _ h.2⟩

end Zig43

open OMA.S_arxiv_2608_27058

theorem OMA.solution : OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro k hk _
  exact Zig43.no_pair zigzag
    (Zig43.bridge zigzag (by decide) (by decide) OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1.zigzag_recurrence)
    k hk
