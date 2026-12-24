import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Affine variation of Euler zigzag numbers modulo the prime square

The scaled numbers are values of a weighted walk at 1. Its one-period
difference is divisible by p at every position. Divide by p and reduce
modulo p again. This new state evolves by the very same walk, and its
two boundary values at 0 and p vanish after the first step.

The Gemini collaborator proved the transfer lemma below. It propagates
the period identity from the constant state to every state with matching
endpoints by polynomial interpolation. Applying it to the divided
difference shows that the original walk has zero second difference
modulo p² after time two. Removing the scale factor preserves this
property. Summation gives a linear congruence with parameter j mod p.

The walk and the Leibniz argument also occur in my companion proof for
43. We use both André's recurrence and the mod-p periodicity theorem
from the preceding reduction.
-/

namespace ZigLift

open Finset

def A : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, k => k * (A n (k-1) + A n (k+1))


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

def T (p : ℕ) (f : ℕ → ZMod p) (k : ℕ) : ZMod p :=
  (k : ZMod p) * (f (k - 1) + f (k + 1))

private lemma T_zero (p : ℕ) (f : ℕ → ZMod p) : T p f 0 = 0 := by
  simp [T]

private lemma T_self (p : ℕ) (f : ℕ → ZMod p) : T p f p = 0 := by
  simp [T]

private lemma T_add (p : ℕ) (f g : ℕ → ZMod p) :
    T p (fun k => f k + g k) = fun k => T p f k + T p g k := by
  ext k; simp only [T]; ring

private lemma T_smul (p : ℕ) (c : ZMod p) (f : ℕ → ZMod p) :
    T p (fun k => c * f k) = fun k => c * T p f k := by
  ext k; simp only [T]; ring

private lemma T_iter_add (p m : ℕ) (f g : ℕ → ZMod p) :
    (T p)^[m] (fun k => f k + g k) = fun k => (T p)^[m] f k + (T p)^[m] g k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, T_add]

private lemma T_iter_smul (p m : ℕ) (c : ZMod p) (f : ℕ → ZMod p) :
    (T p)^[m] (fun k => c * f k) = fun k => c * (T p)^[m] f k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, T_smul]

private lemma T_iter_sum {ι : Type*} (p m : ℕ) (s : Finset ι) (F : ι → ℕ → ZMod p) :
    (T p)^[m] (fun k => ∑ i ∈ s, F i k) = fun k => ∑ i ∈ s, (T p)^[m] (F i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun _ : ℕ => (0 : ZMod p)) = fun k => (0 : ZMod p) * (fun _ => 1) k := by
      ext k; simp
    have hiter0 : (T p)^[m] (fun _ => (0 : ZMod p)) = fun _ => 0 := by
      rw [h0, T_iter_smul]; ext k; simp
    simpa using hiter0
  | @insert a s ha ih =>
    have hfn : (fun k => ∑ i ∈ insert a s, F i k) = fun k => F a k + ∑ i ∈ s, F i k := by
      ext k; exact Finset.sum_insert ha
    rw [hfn, T_iter_add, ih]
    ext k; simp only [Finset.sum_insert ha]

private lemma T_congr_le {p : ℕ} {f g : ℕ → ZMod p}
    (hfg : ∀ k ≤ p, f k = g k) : ∀ k ≤ p, T p f k = T p g k := by
  intro k hk
  by_cases h0 : k = 0
  · subst h0; simp [T]
  · by_cases hp : k = p
    · subst hp; simp [T]
    · simp only [T]
      rw [hfg (k - 1) (by omega), hfg (k + 1) (by omega)]

private lemma T_iter_congr_le {p : ℕ} (m : ℕ) {f g : ℕ → ZMod p}
    (hfg : ∀ k ≤ p, f k = g k) : ∀ k ≤ p, (T p)^[m] f k = (T p)^[m] g k := by
  induction m with
  | zero => exact hfg
  | succ m ih =>
    intro k hk
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact T_congr_le ih k hk

private def Good (p D : ℕ) (f : ℕ → ZMod p) : Prop :=
  ∀ k ≤ p, (T p)^[D + 1] f k = T p f k

private lemma Good_congr {p D : ℕ} {f g : ℕ → ZMod p}
    (hfg : ∀ k ≤ p, f k = g k) (hg : Good p D g) : Good p D f := by
  intro k hk
  rw [T_iter_congr_le (D + 1) hfg k hk, hg k hk, T_congr_le hfg k hk]

private lemma Good_add {p D : ℕ} {f g : ℕ → ZMod p}
    (hf : Good p D f) (hg : Good p D g) : Good p D (fun k => f k + g k) := by
  intro k hk
  simp only [T_iter_add, T_add, hf k hk, hg k hk]

private lemma Good_smul {p D : ℕ} (c : ZMod p) {f : ℕ → ZMod p}
    (hf : Good p D f) : Good p D (fun k => c * f k) := by
  intro k hk
  simp only [T_iter_smul, T_smul, hf k hk]

private lemma Good_sum {ι : Type*} {p D : ℕ} (s : Finset ι) (F : ι → ℕ → ZMod p)
    (hF : ∀ i ∈ s, Good p D (F i)) : Good p D (fun k => ∑ i ∈ s, F i k) := by
  intro k hk
  rw [T_iter_sum, show T p (fun k => ∑ i ∈ s, F i k) k = ∑ i ∈ s, T p (F i) k from by
    have := congrFun (T_iter_sum p 1 s F) k; simpa using this]
  exact Finset.sum_congr rfl fun i hi => hF i hi k hk

private lemma Good_T {p D : ℕ} {f : ℕ → ZMod p} (hf : Good p D f) : Good p D (T p f) := by
  intro k hk
  rw [← Function.iterate_succ_apply (T p) (D + 1) f, Function.iterate_succ_apply' (T p) (D + 1) f]
  exact T_congr_le hf k hk

private lemma pow_expand (p j : ℕ) :
    ∀ k ≤ p, T p (fun n => (n : ZMod p) ^ j) k =
      (2 : ZMod p) * (k : ZMod p) ^ (j + 1) +
        ∑ i ∈ range j, ((j.choose i : ZMod p) * (1 + (-1 : ZMod p) ^ (j - i))) *
          (k : ZMod p) ^ (i + 1) := by
  intro k _
  by_cases h0 : k = 0
  · subst h0
    simp [T]
  · simp only [T]
    have hsub : ((k - 1 : ℕ) : ZMod p) = (k : ZMod p) + (-1 : ZMod p) := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0), Nat.cast_one, sub_eq_add_neg]
    have hadd : ((k + 1 : ℕ) : ZMod p) = (k : ZMod p) + (1 : ZMod p) := by
      push_cast; rfl
    rw [hsub, hadd, add_pow, add_pow, ← Finset.sum_add_distrib, Finset.sum_range_succ]
    have htop : (k : ZMod p) *
        ((k : ZMod p) ^ j * (-1 : ZMod p) ^ (j - j) * (j.choose j : ZMod p) +
         (k : ZMod p) ^ j * (1 : ZMod p) ^ (j - j) * (j.choose j : ZMod p)) =
        (2 : ZMod p) * (k : ZMod p) ^ (j + 1) := by
      simp [pow_succ]; ring
    rw [mul_add, htop, add_comm]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_pow, pow_succ]
    ring

private lemma Good_pow {p D : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (one : ∀ k : ℕ, (T p)^[D + 1] (fun _ => 1) k = T p (fun _ => 1) k) :
    ∀ j : ℕ, Good p D (fun k => (k : ZMod p) ^ j) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hzero)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have h2le : 2 ≤ p := hp.two_le
    omega
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 =>
      intro k _
      simpa using one k
    | m + 1 =>
      have hm : Good p D (fun k => (k : ZMod p) ^ m) := ih m (Nat.lt_succ_self m)
      have hTm : Good p D (T p (fun k => (k : ZMod p) ^ m)) := Good_T hm
      have hlow : Good p D (fun k =>
          ∑ i ∈ range m, ((m.choose i : ZMod p) * (1 + (-1 : ZMod p) ^ (m - i))) *
            (k : ZMod p) ^ (i + 1)) := by
        refine Good_sum (range m) _ fun i hi => ?_
        rw [mem_range] at hi
        exact Good_smul _ (ih (i + 1) (by omega))
      have hdiff : Good p D (fun k => (2 : ZMod p) * (k : ZMod p) ^ (m + 1)) := by
        refine Good_congr (g := fun k => T p (fun n => (n : ZMod p) ^ m) k +
            (-1 : ZMod p) * (∑ i ∈ range m,
              ((m.choose i : ZMod p) * (1 + (-1 : ZMod p) ^ (m - i))) *
                (k : ZMod p) ^ (i + 1))) ?_ (Good_add hTm (Good_smul (-1) hlow))
        intro k hk
        rw [pow_expand p m k hk]
        ring
      have hscaled := Good_smul (2 : ZMod p)⁻¹ hdiff
      refine Good_congr ?_ hscaled
      intro k _
      rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]

private lemma Good_shift_pow {p D : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (one : ∀ k : ℕ, (T p)^[D + 1] (fun _ => 1) k = T p (fun _ => 1) k)
    (a : ZMod p) (m : ℕ) :
    Good p D (fun k => ((k : ZMod p) - a) ^ m) := by
  refine Good_congr (g := fun k => ∑ i ∈ range (m + 1),
      ((-a) ^ (m - i) * (m.choose i : ZMod p)) * (k : ZMod p) ^ i) ?_ ?_
  · intro k _
    rw [sub_eq_add_neg, add_pow]
    apply Finset.sum_congr rfl
    intro i _; ring
  · exact Good_sum (range (m + 1)) _ fun i _ => Good_smul _ (Good_pow hp h2 one i)

theorem transfer {p D : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (one : ∀ k : ℕ, (T p)^[D + 1] (fun _ => 1) k = T p (fun _ => 1) k)
    (f : ℕ → ZMod p) (h : f 0 = f p) :
    (T p)^[D + 1] f 1 = T p f 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : p - 1 ≠ 0 := by omega
  let g : ℕ → ZMod p := fun k =>
    f 0 + ∑ a ∈ Ico 1 p, (f a - f 0) * ((1 : ZMod p) + (-1 : ZMod p) * ((k : ZMod p) - (a : ZMod p)) ^ (p - 1))
  have hGood_g : Good p D g := by
    have hOne : Good p D (fun _ => (1 : ZMod p)) := fun k _ => one k
    have hConst : Good p D (fun _ => f 0) := by simpa using Good_smul (f 0) hOne
    refine Good_add hConst ?_
    refine Good_sum (Ico 1 p) _ fun a _ => Good_smul (f a - f 0) ?_
    exact Good_add hOne (Good_smul (-1) (Good_shift_pow hp h2 one (a : ZMod p) (p - 1)))
  have hfg : ∀ k ≤ p, f k = g k := by
    intro k hk
    dsimp only [g]
    have hdelta : ∀ a ∈ Ico 1 p,
        (1 : ZMod p) + (-1 : ZMod p) * ((k : ZMod p) - (a : ZMod p)) ^ (p - 1) =
          if (k : ZMod p) = (a : ZMod p) then 1 else 0 := by
      intro a _
      split_ifs with hka
      · rw [hka, sub_self, zero_pow hp1]; ring
      · have hne : (k : ZMod p) - (a : ZMod p) ≠ 0 := sub_ne_zero.mpr hka
        rw [ZMod.pow_card_sub_one_eq_one hne]; ring
    have hsum : ∑ a ∈ Ico 1 p,
        (f a - f 0) * ((1 : ZMod p) + (-1 : ZMod p) * ((k : ZMod p) - (a : ZMod p)) ^ (p - 1)) =
        ∑ a ∈ Ico 1 p, if (k : ZMod p) = (a : ZMod p) then f a - f 0 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [hdelta a ha]
      split_ifs <;> ring
    rw [hsum]
    by_cases h0 : k = 0
    · subst h0
      have hzero : ∑ a ∈ Ico 1 p, (if ((0 : ℕ) : ZMod p) = (a : ZMod p) then f a - f 0 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        rw [mem_Ico] at ha
        have hne : ((0 : ℕ) : ZMod p) ≠ (a : ZMod p) := by
          intro heq
          have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp (by simpa using heq.symm)
          have hle : p ≤ a := Nat.le_of_dvd (by omega) hdvd
          omega
        rw [if_neg hne]
      rw [hzero, add_zero]
    · by_cases hkp : k = p
      · subst k
        have hzero : ∑ a ∈ Ico 1 p, (if (p : ZMod p) = (a : ZMod p) then f a - f 0 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro a ha
          rw [mem_Ico] at ha
          have hne : (p : ZMod p) ≠ (a : ZMod p) := by
            intro heq
            rw [ZMod.natCast_self] at heq
            have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp heq.symm
            have hle : p ≤ a := Nat.le_of_dvd (by omega) hdvd
            omega
          rw [if_neg hne]
        rw [hzero, add_zero, h]
      · have hkmem : k ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, by omega⟩
        have hiff : ∀ a ∈ Ico 1 p, ((k : ZMod p) = (a : ZMod p)) ↔ a = k := by
          intro a ha
          rw [mem_Ico] at ha
          constructor
          · intro heq
            have hmod := (ZMod.natCast_eq_natCast_iff k a p).mp heq
            rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha.2] at hmod
            exact hmod.symm
          · intro heq; rw [heq]
        have hsingle : ∑ a ∈ Ico 1 p, (if (k : ZMod p) = (a : ZMod p) then f a - f 0 else 0) =
            f k - f 0 := by
          trans ∑ a ∈ Ico 1 p, if a = k then f a - f 0 else 0
          · apply Finset.sum_congr rfl; intro a ha; rw [if_congr (hiff a ha) rfl rfl]
          · simp [hkmem]
        rw [hsingle]; ring
  have hGood_f : Good p D f := Good_congr hfg hGood_g
  exact hGood_f 1 (by omega)

private theorem walk (p n k : ℕ) :
    (T p)^[n] (fun _ => 1) k = (A n k : ZMod p) := by
  induction n generalizing k with
  | zero => simp [A]
  | succ n ih =>
    rw [Function.iterate_succ_apply', T, ih, ih, A]
    push_cast
    rfl

private theorem after_multiple {p k : ℕ} (hk : (k : ZMod p) = 0) (n : ℕ) :
    (A n (k+1) : ZMod p) = A n 1 := by
  rw [binomial n k 1, sum_range_succ']
  have hz : (∑ j ∈ range n, ((n.choose (j+1) * A (j+1) k * A (n-(j+1)) 1 : ℕ) : ZMod p)) = 0 := by
    refine sum_eq_zero ?_
    intro j _
    rw [A]
    push_cast
    rw [hk]
    ring
  rw [Nat.cast_add,Nat.cast_sum,hz,zero_add]
  simp [A]

private theorem all_periodic {p D : ℕ} (hp : p.Prime)
    (period : ∀ n : ℕ, 1 ≤ n → (A (n+D) 1 : ZMod p) = A n 1) :
    ∀ k n : ℕ, 1 ≤ n → (A (n+D) k : ZMod p) = A n k := by
  let : Fact p.Prime := ⟨hp⟩
  have zero (n : ℕ) (hn : 1 ≤ n) : A n 0 = 0 := by
    cases n with
    | zero => omega
    | succ m => simp [A]
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hn
    cases k with
    | zero => rw [zero _ (by omega),zero _ hn]
    | succ k =>
      by_cases hk : (k : ZMod p) = 0
      · rw [after_multiple hk,after_multiple hk]
        exact period n hn
      have h := ih k (by omega) (n+1) (by omega)
      have hprev := ih (k-1) (by omega) n hn
      have ste (l : ℕ) : A (l+1) k = k * (A l (k-1) + A l (k+1)) := rfl
      rw [show n+1+D=n+D+1 by omega,ste (n+D),ste n] at h
      push_cast at h
      rw [hprev] at h
      exact add_left_cancel (mul_left_cancel₀ hk h)

private theorem constant_period {p D : ℕ}
    (hall : ∀ k n : ℕ, 1 ≤ n → (A (n+D) k : ZMod p) = A n k) :
    ∀ k : ℕ, (T p)^[D+1] (fun _ => 1) k = T p (fun _ => 1) k := by
  intro k
  rw [walk,add_comm D,hall k 1 le_rfl]
  exact (walk p 1 k).symm

private theorem lift {p D : ℕ} (hp : p.Prime)
    (period : ∀ n : ℕ, 1 ≤ n → (A (n+D) 1 : ZMod p) = A n 1)
    (trans : (∀ k : ℕ, (T p)^[D+1] (fun _ => 1) k = T p (fun _ => 1) k) →
      ∀ f : ℕ → ZMod p, f 0 = f p → (T p)^[D+1] f 1 = T p f 1)
    (m : ℕ) (hm : 3 ≤ m) :
    (A (m+D+D) 1 : ZMod (p^2)) - A (m+D) 1 = A (m+D) 1 - A m 1 := by
  have hall := all_periodic hp period
  have div (n k : ℕ) : ∃ t : ℤ,
      (A (n+1+D) k : ℤ) - A (n+1) k = p*t := by
    apply (CharP.intCast_eq_zero_iff (ZMod p) p _).mp
    push_cast
    rw [hall _ _ (by omega),sub_self]
  choose q hq using div
  have step (n k : ℕ) : q (n+1) k = (k:ℤ)*(q n (k-1)+q n (k+1)) := by
    have hu := hq (n+1) k
    have hstep (i : ℕ) : A (i+1) k = k*(A i (k-1)+A i (k+1)) := rfl
    rw [show n+1+1+D = n+1+D+1 by omega,hstep (n+1+D),hstep (n+1)] at hu
    push_cast at hu
    apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    linear_combination -hu + (k:ℤ)*hq n (k-1) + (k:ℤ)*hq n (k+1)
  let f (n k : ℕ) : ZMod p := q n k
  have evo (n : ℕ) : f (n+1) = T p (f n) := by
    funext k
    unfold f T
    rw [step]
    push_cast
    rfl
  have it (n j : ℕ) : (T p)^[j] (f n) = f (n+j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,← evo,Nat.add_assoc]
  have fd (n : ℕ) : f (n+2+D) 1 = f (n+2) 1 := by
    have equal : f (n+1) 0 = f (n+1) p := by
      rw [evo]
      simp [T]
    have hx := trans (constant_period hall) (f (n+1)) equal
    rw [it,← evo,show n+1+(D+1) = n+2+D by omega] at hx
    exact hx
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m=n+3 := ⟨m-3,by omega⟩
  have eq : ((q (n+2+D) 1 - q (n+2) 1 : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (fd n)
  obtain ⟨t,ht⟩ := (CharP.intCast_eq_zero_iff (ZMod p) p _).mp eq
  have hj : (A (n+3+D+D) 1 : ℤ) - A (n+3+D) 1 -
      (A (n+3+D) 1 - A (n+3) 1) = ((p^2:ℕ) : ℤ)*t := by
    have h := hq (n+2+D) 1
    rw [show n+2+D+1=n+3+D by omega] at h
    push_cast
    linear_combination h - hq (n+2) 1 + (p:ℤ)*ht
  have hh := (CharP.intCast_eq_zero_iff (ZMod (p^2)) (p^2) _).mpr (show (↑(p^2:ℕ) : ℤ) ∣ _ from ⟨t,hj⟩)
  push_cast at hh
  exact sub_eq_zero.mp hh

private theorem product_aux (p a b c d : ℕ)
    (hab : (a : ZMod p) = b) (hcd : (c : ZMod p) = d) :
    ((a : ZMod (p^2)) - b) * (c - (d : ZMod (p^2))) = 0 := by
  have ab : (p:ℤ) ∣ (a:ℤ) - b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hab,sub_self]
  have cd : (p:ℤ) ∣ (c:ℤ) - d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hcd,sub_self]
  have both : (↑(p^2 : ℕ) : ℤ) ∣ ((a:ℤ)-b)*((c:ℤ)-d) := by
    rw [Nat.cast_pow,pow_two]
    exact mul_dvd_mul ab cd
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr both
  push_cast at eq
  exact eq

private theorem unscale (p n D : ℕ) (E : ℕ → ℕ)
    (hp : p.Prime) (h2 : p ≠ 2) (ha : (2 : ZMod p)^D = 1)
    (he : (E (n+D+D) : ZMod p) = E (n+D))
    (h : ((2 : ZMod (p^2))^(n+D+D))*E (n+D+D) -
       2^(n+D)*(E (n+D) : ZMod (p^2)) =
       2^(n+D)*(E (n+D) : ZMod (p^2)) - 2^n*(E n : ZMod (p^2))) :
    (E (n+D+D) : ZMod (p^2)) - E (n+D) = E (n+D) - E n := by
  have h2p : Nat.Coprime 2 p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact h2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
  have hu : IsUnit ((2 : ZMod (p^2))^n) := by
    have hu := (ZMod.unitOfCoprime 2 (h2p.pow_right 2)).isUnit
    apply IsUnit.pow
    simpa using hu
  have a : ((2^D:ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using ha
  have haa := product_aux p _ _ _ _ a a
  have hae := product_aux p _ _ _ _ a he
  push_cast at haa hae
  apply hu.mul_right_cancel
  rw [pow_add,pow_add] at h
  linear_combination h - (2 : ZMod (p^2))^n * E (n+D+D) * haa -
    2 * (2 : ZMod (p^2))^n * hae

private theorem lift_walk {p D : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hd : p-1 ∣ D) (E : ℕ → ℕ) (ha : ∀ n : ℕ, A n 1 = 2^n * E n)
    (he : ∀ n : ℕ, 1 ≤ n → E (n+D) ≡ E n [MOD p])
    (trans : (∀ k : ℕ, (T p)^[D+1] (fun _ => 1) k = T p (fun _ => 1) k) →
      ∀ f : ℕ → ZMod p, f 0 = f p → (T p)^[D+1] f 1 = T p f 1)
    (n : ℕ) (hn : 3 ≤ n) :
    (E (n+D+D) : ZMod (p^2)) - E (n+D) = E (n+D) - E n := by
  have ep (i : ℕ) (hi : 1 ≤ i) : (E (i+D) : ZMod p) = E i :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (he i hi)
  have hu : (2 : ZMod p)^D=1 := by
    let : Fact p.Prime := ⟨hp⟩
    have ne : (2 : ZMod p) ≠ 0 := by
      have h : ¬ p ∣ 2 := fun hd => h2 (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one)
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
    obtain ⟨j,rfl⟩ := hd
    rw [pow_mul,ZMod.pow_card_sub_one_eq_one ne, one_pow]
  have per (i : ℕ) (hi : 1 ≤ i) : (A (i+D) 1 : ZMod p) = A i 1 := by
    rw [ha,ha]
    push_cast
    rw [pow_add, hu, mul_one,ep i hi]
  have h := lift hp per trans n hn
  rw [ha,ha,ha] at h
  push_cast at h
  exact unscale p n D E hp h2 hu (ep (n+D) (by omega)) h

private theorem affine {p D : ℕ} (E : ℕ → ℕ)
    (per : ∀ i : ℕ, 1 ≤ i → E (i+D) ≡ E i [MOD p])
    (diff : ∀ i : ℕ, 3 ≤ i →
      (E (i+D+D) : ZMod (p^2)) - E (i+D) = E (i+D) - E i)
    (n : ℕ) (hn : 3 ≤ n) (j : ℕ) :
    (E (n+j*D) : ZMod (p^2)) = E n +
      ((j%p : ℕ) : ZMod (p^2)) * ((E (n+D) : ZMod (p^2)) - E n) := by
  let d := (E (n+D) : ZMod (p^2)) - E n
  have H (i : ℕ) :
      (E (n+i*D+D) : ZMod (p^2)) - E (n+i*D) = d := by
    induction i with
    | zero => simp [d]
    | succ i ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,diff _ (by omega)]
      exact ih
  have K (i : ℕ) : (E (n+i*D) : ZMod (p^2)) = E n + i*d := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      push_cast
      linear_combination H i + ih
  have h := product_aux p p 0 (E (n+D)) (E n) (by simp)
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (per n (by omega)))
  have hz : (p : ZMod (p^2))*d = 0 := by simpa [d] using h
  have ht := congrArg (fun t : ℕ => (t : ZMod (p^2))) (Nat.mod_add_div j p)
  push_cast at ht
  change _ = _ + _ * d
  rw [K,← ht,add_mul,mul_right_comm (p : ZMod (p^2)),hz,zero_mul,add_zero]

end ZigLift

open OMA.S_arxiv_2608_27058

theorem OMA.solution : OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hp h2
  dsimp only
  intro n hn j
  have scale := ZigLift.bridge zigzag (by decide) (by decide)
    OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1.zigzag_recurrence
  have per := OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R1_H2_R1.zigzag_mod_prime_periodic hp h2
  have second := ZigLift.lift_walk hp h2 (Nat.dvd_lcm_left (p-1) 4)
    zigzag scale per (ZigLift.transfer hp h2)
  exact ZigLift.affine zigzag per second n hn j
