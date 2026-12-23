import OMAStatements.S_oeis_a107740
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
/-!
Unbounded decimal generator counts on primes, A107740.
@apocsupply with GPT-6. Earlier informal disproof by @jiyongparkphysics,
with related team work by @CBaquero and @vick33.
We prove the requisite cancellation directly by decimal blocks, Vaughan
convolution, Fourier concentration on divisors of powers of ten and
short shifts. No prime digit distribution theorem is assumed.
-/
namespace DecimalPrime
open Finset OMA.S_oeis_a107740

def s (n : ℕ) := (Nat.digits 10 n).sum

lemma digit (r y : ℕ) (hr : r < 10) : s (r + 10 * y) = r + s y := by
  by_cases h : r = 0 ∧ y = 0
  · simp [h.1,h.2]
  unfold s
  rw [Nat.digits_add 10 (by decide) r y hr (by omega), List.sum_cons]

lemma block (d r a : ℕ) (hr : r < 10^d) : s (10^d * a + r) = s a + s r := by
  induction d generalizing r with
  | zero =>
    simp only [pow_zero] at hr
    have : r = 0 := by omega
    simp [this,s]
  | succ d ih =>
    rw [pow_succ] at hr ⊢
    have ht : r % 10 < 10 := by omega
    have hv := Nat.mod_add_div r 10
    have e : 10^d * 10 * a + r = r % 10 + 10 * (10^d * a + r / 10) := by
      calc
        _ = 10^d * 10 * a + (r % 10 + 10 * (r / 10)) := congrArg _ hv.symm
        _ = _ := by ring
    have hh := digit (r%10) (r/10) ht
    rw [hv] at hh
    rw [e, digit _ _ ht, ih _ (by omega), hh]
    omega

lemma nines (d : ℕ) : s (10^d - 1) = 9*d := by
  induction d with
  | zero => simp [s]
  | succ d ih =>
    have h : 0 < 10^d := Nat.pow_pos (by decide)
    rw [pow_succ, show 10^d * 10 - 1 = 9 + 10*(10^d-1) by omega,
      digit _ _ (by decide), ih]
    omega

lemma pair (M : ℕ) : ∃ A B : ℕ, A < B ∧ M*A+s A = M*B+s B := by
  let A := 1 + 10*(10^M-1)
  let B := 10^(M+1)
  have h : 0 < 10^M := Nat.pow_pos (by decide)
  have hab : B = A + 9 := by unfold A B; rw [pow_succ]; omega
  have ha : s A = 1 + 9*M := by unfold A; rw [digit _ _ (by decide), nines]
  have hb : s B = 1 := by
    have e := block (M+1) 0 1 (Nat.pow_pos (by decide))
    simp only [mul_one,add_zero] at e
    unfold B
    rw [e]
    decide
  refine ⟨A,B,by omega,?_⟩
  rw [ha,hb,hab]
  ring

def gens (N : ℕ) := (range N).filter fun m => m + s m = N

lemma transfer (d N A : ℕ) (hn : N ≤ 10^d) :
    (gens N).image (fun m => 10^d*A+m) ⊆ gens (10^d*A+s A+N) := by
  intro x hx
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
  simp only [gens,mem_filter,mem_range] at hm ⊢
  rw [block d _ _ (by omega)]
  omega

lemma grow (N : ℕ) : ∃ K, (gens N).card + (gens N).card ≤ (gens K).card := by
  have hn : N ≤ 10^N := (Nat.lt_pow_self (by decide : 1 < 10)).le
  obtain ⟨A,B,hAB,he⟩ := pair (10^N)
  let f (a m : ℕ) := 10^N*a+m
  have hc (a : ℕ) : ((gens N).image (f a)).card = (gens N).card :=
    card_image_of_injective _ (by intro i j h; exact Nat.add_left_cancel h)
  have hd : Disjoint ((gens N).image (f A)) ((gens N).image (f B)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have ht := Nat.mul_le_mul_left (10^N) hAB
    rw [Nat.mul_succ] at ht
    unfold f at hj
    omega
  have ha := transfer N N A hn
  rw [he] at ha
  refine ⟨10^N*B+s B+N,?_⟩
  have hu := card_le_card (union_subset ha (transfer N N B hn))
  rw [card_union_of_disjoint hd, hc, hc] at hu
  exact hu

lemma seeds (k : ℕ) : ∃ N, k < (gens N).card := by
  induction k with
  | zero =>
    refine ⟨2,card_pos.mpr ⟨1,?_⟩⟩
    simp only [gens,mem_filter,mem_range]
    decide
  | succ k ih =>
    obtain ⟨N,h⟩ := ih
    obtain ⟨K,hk⟩ := grow N
    exact ⟨K,by omega⟩

lemma inc (n : ℕ) : s (n+1) ≤ s n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hd := Nat.mod_add_div n 10
    have he := digit (n%10) (n/10) (by omega)
    rw [hd] at he
    by_cases h : n%10 = 9
    · have hi := ih (n/10) (by omega)
      rw [show n+1 = 0+10*(n/10+1) by omega, digit _ _ (by decide)]
      omega
    · rw [show n+1 = n%10+1+10*(n/10) by omega, digit _ _ (by omega)]
      omega

lemma incMany (n k : ℕ) : s (n+k) ≤ s n + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    have := inc (n+k)
    omega

lemma align (d v : ℕ) (hv : 8*10^d+8 ≤ v) :
    ∃ z j : ℕ, j ≤ 10^d+1 ∧ 10^d*z+s z+9*j = v := by
  let M := 10^d
  let r := (5*v)%9
  have hr : r < 9 := by unfold r; omega
  have hp : 0 < M := Nat.pow_pos (by decide)
  let f (i : ℕ) := M*(r+9*i)+s (r+9*i)
  have h0 : f 0 ≤ v := by
    have h1 := incMany 0 r
    have h2 : s 0 = 0 := by decide
    have h3 := Nat.mul_le_mul_left M (show r ≤ 8 by omega)
    change 8*M+8 ≤ v at hv
    simp only [f, mul_zero, add_zero]
    rw [Nat.zero_add] at h1
    omega
  have hX : ∃ i, v < f i := by
    refine ⟨v+1,?_⟩
    have ht := Nat.mul_le_mul_right (r+9*(v+1)) hp
    unfold f
    omega
  have hx := Nat.find_spec hX
  cases he : Nat.find hX with
  | zero => rw [he] at hx; omega
  | succ i =>
    rw [he] at hx
    have hl := Nat.find_min hX (m:=i) (by omega)
    let z := r+9*i
    have hl' : M*z + s z ≤ v := Nat.le_of_not_lt hl
    have hu : v < M*(z+9)+s (z+9) := by
      rw [show z+9 = r+9*(i+1) by unfold z;omega]
      exact hx
    rw [Nat.mul_add] at hu
    have hi := incMany z 9
    have hs : z%9 = s z%9 := Nat.modEq_digits_sum 9 10 (by decide) z
    have hm : M%9 = 1 := by unfold M; rw [Nat.pow_mod]; simp
    have hz : z%9 = (5*v)%9 := by unfold z r; omega
    have hmz : (M*z)%9 = z%9 := by rw [Nat.mul_mod,hm,one_mul,Nat.mod_mod]
    refine ⟨z,(v-(M*z+s z))/9,?_⟩
    change _ ≤ M+1 ∧ M*z + s z + _ = v
    omega

def bucket (e u X t : ℕ) : Finset ℕ :=
  (range X).filter fun H => (10^e*H+u).Prime ∧ s H = t

lemma liftSeed (N d e z t H u : ℕ) (hn : N ≤ 10^d) (he : d ≤ e)
    (hu : u < 10^e) (hs : s H = t)
    (ha : 10^d*z + s z + N + t = u) :
    (gens N).card ≤ (gens (10^e*H+u)).card := by
  let A := 10^(e-d)*H+z
  have hz : z < 10^(e-d) := by
    have heq : 10^d * 10^(e-d) = 10^e := by rw [← pow_add, Nat.add_sub_of_le he]
    by_contra! h
    have hx := Nat.mul_le_mul_left (10^d) h
    omega
  have hA : 10^d*A + s A + N = 10^e*H+u := by
    unfold A
    rw [block _ _ _ hz, hs, Nat.mul_add, ← Nat.mul_assoc, ← pow_add,
      Nat.add_sub_of_le he]
    omega
  have le := transfer d N A hn
  rw [hA] at le
  have hh := card_le_card le
  rw [card_image_of_injective _ (by intro i j h; exact Nat.add_left_cancel h)] at hh
  exact hh

end DecimalPrime
namespace DecimalPrime
open Finset AddChar ZMod OMA.S_oeis_a107740

noncomputable def padded (R : ℕ) [NeZero R] (C : ℕ → ℕ) (a : ZMod R) : ℂ :=
  if a.val < 9 then 0 else (C (a.val-9) : ℂ)

lemma inversion {R : ℕ} [NeZero R] (g : ZMod R → ℂ) (a : ZMod R) :
    ∑ k : ZMod R, stdAddChar (a*k) * dft g k = (R : ℂ)*g a := by
  have h := congrFun (dft.symm_apply_apply g) a
  rw [invDFT_apply, smul_eq_mul] at h
  rw [← h, mul_inv_cancel_left₀ (by exact_mod_cast NeZero.ne R)]
  simp only [smul_eq_mul, mul_comm a]

end DecimalPrime
namespace DecimalPrime
open Finset Real

lemma pi_bound (y n : ℕ) (hy : 2 ≤ y) (hx : y ≤ 10^(2*n)) :
    y ≤ (y.primeCounting+2)*(8*n) := by
  have h2 : (1 : ℝ) < y := by exact_mod_cast hy
  have hl := (div_le_iff₀ (Real.log_pos h2)).mp (Chebyshev.pi_ge y)
  have hh : (y : ℝ)+1 ≤ (y : ℝ)^2 := by
    have h : (2 : ℝ) ≤ y := by exact_mod_cast hy
    nlinarith
  have ha := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at ha
  have hu : (y : ℝ) ≤ (2:ℝ)^(8*n) := by
    have h : y ≤ 2^(8*n) := by
      refine hx.trans ?_
      rw [show 8*n=4*(2*n) by omega,pow_mul 2 4]
      exact Nat.pow_le_pow_left (by decide : 10 ≤ (2:ℕ)^4) _
    exact_mod_cast h
  have hb := Real.log_le_log (by positivity) hu
  rw [Real.log_pow] at hb
  have hs : (y : ℝ)*Real.log 2 ≤ ((y.primeCounting:ℝ)+2)*(↑(8*n : ℕ) * Real.log 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
    norm_num at ha
    linarith
  rw [← mul_assoc] at hs
  have h := (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp hs
  exact_mod_cast h

def pref (Q X u : ℕ) : Finset ℕ :=
  (range X).filter fun H => (Q*H+u).Prime

lemma partition (Q X : ℕ) (hq : 1 < Q) (hx : 1 < X) :
    (Q*X).primeCounting ≤ ∑ u ∈ range Q, (pref Q X u).card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  let f (u : ℕ) := (pref Q X u).image fun H => Q*H+u
  have hsub : (Q*X).primesLE ⊆ (range Q).biUnion f := by
    intro p hp
    obtain ⟨hl,hm⟩ := Nat.mem_primesLE.mp hp
    have hlt : p < Q*X := by
      refine lt_of_le_of_ne hl ?_
      rintro rfl
      exact Nat.not_prime_mul hq.ne' hx.ne' hm
    refine mem_biUnion.mpr ⟨p%Q,mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
    have he : Q*(p/Q)+p%Q=p := Nat.div_add_mod p Q
    refine mem_image.mpr ⟨p/Q,mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩,he⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm]; exact hlt
    · rw [he]; exact hm
  exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

set_option maxHeartbeats 800000 in
lemma heavy (Q X n : ℕ) (hn : 100 ≤ n) (hq : Q = n^4) (hx : 1 < X)
    (hb : Q*X ≤ 10^(2*n)) :
    ∃ u, 10*n ≤ u ∧ u < Q ∧ X ≤ (pref Q X u).card * n^2 := by
  have h0 : 10*n ≤ Q := by
    rw [hq]
    have h1 : 10 ≤ n^3 := le_trans (by omega : 10 ≤ n) (Nat.le_self_pow (by decide) _)
    nlinarith
  have hh := pi_bound (Q*X) n (by nlinarith) hb
  have hh' := partition Q X (by omega) hx
  by_contra! h
  have hs : ∑ u ∈ range Q, (pref Q X u).card*n^2 ≤ Q*X + 10*n*(X*n^2) := by
    calc
      _ ≤ ∑ u ∈ range Q, (X + if u < 10*n then X*n^2 else 0) := by
        apply sum_le_sum
        intro u hu
        split
        · have hle : (pref Q X u).card ≤ X :=
            (card_filter_le _ _).trans (card_range _).le
          exact le_trans (Nat.mul_le_mul_right _ hle) (Nat.le_add_left _ _)
        · have ht := h u (by omega) (mem_range.mp hu)
          omega
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, show (range Q).filter (fun u => u < 10*n) =
          range (10*n) from by ext u; simp; omega]
        simp
  rw [← sum_mul] at hs
  have ht : (Q*X).primeCounting*n^2 ≤ 2*(Q*X) := by
    refine (Nat.mul_le_mul_right _ hh').trans (hs.trans ?_)
    rw [hq]
    nlinarith [show 0 ≤ (n-10)*n^3*X from Nat.zero_le _,
      Nat.mul_le_mul_right (n^3*X) (show 10 ≤ n by omega)]
  have ha : n^2 ≤ Q*X := by
    have hle : n^2 ≤ n^4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have hle : ((Q*X).primeCounting+2)*n^2 ≤ 4*(Q*X) := by nlinarith
  have hy := Nat.mul_le_mul_right (8*n) hle
  have hz := Nat.mul_le_mul_right (n^2) hh
  have hfin : Q*X*(32*n) < Q*X*n^2 := by
    exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (by nlinarith)
  nlinarith

lemma support (n H : ℕ) (h : H < 10^n) : s H ≤ 9*n := by
  induction n generalizing H with
  | zero =>
    rw [pow_zero] at h
    rw [show H=0 by omega]
    decide
  | succ n ih =>
    rw [pow_succ] at h
    have hd := digit (H%10) (H/10) (by omega)
    rw [Nat.mod_add_div] at hd
    have := ih (H/10) (by omega)
    omega

lemma total (n e u : ℕ) :
    ∑ t ∈ range (9*n+1), (bucket e u (10^n) t).card = (pref (10^e) (10^n) u).card := by
  have h (t : ℕ) : bucket e u (10^n) t = (pref (10^e) (10^n) u).filter (fun H => s H = t) := by
    simp [bucket,pref,Finset.filter_filter]
  simp_rw [h]
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
  intro H hh
  exact mem_range.mpr (Nat.lt_succ_of_le (support _ _ (mem_range.mp (mem_filter.mp hh).1)))

lemma tail_zero (n e u t : ℕ) (ht : 9*n < t) : (bucket e u (10^n) t).card = 0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro H hh
  obtain ⟨h,_,rfl⟩ := mem_filter.mp hh
  exact ht.not_ge (support n H (mem_range.mp h))

end DecimalPrime
namespace DecimalPrime
open Finset AddChar ZMod
variable {R : ℕ} [NeZero R]

noncomputable def phaseSum (e u X : ℕ) (k : ZMod R) : ℂ :=
  ∑ H ∈ pref (10^e) X u, stdAddChar (-((s H : ZMod R)*k))

lemma transform (e u n : ℕ) (hR : 9*n+18 < R) (k : ZMod R) :
    dft (padded R (fun v => (bucket e u (10^n) v).card)) k =
      stdAddChar (-(9*k)) * phaseSum e u (10^n) k := by
  let B := pref (10^e) (10^n) u
  have small (H : ℕ) (h : H ∈ B) : s H + 9 < R := by
    have := support n H (mem_range.mp (mem_filter.mp h).1)
    omega
  have eq (a : ZMod R) : padded R (fun v => (bucket e u (10^n) v).card) a =
      ∑ H ∈ B, if ((s H : ZMod R)+9) = a then (1:ℂ) else 0 := by
    rw [sum_boole]
    have iff' (H : ℕ) (h : H ∈ B) : ((s H : ZMod R)+9) = a ↔ s H + 9 = a.val := by
      rw [← (val_injective R).eq_iff]
      have hc : ((s H : ZMod R)+9) = ((s H+9:ℕ):ZMod R) := by push_cast; rfl
      rw [hc,val_natCast_of_lt (small H h)]
    unfold padded
    split
    next h =>
      have hz : (B.filter fun H => (s H : ZMod R)+9 = a) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro H hH
        obtain ⟨ha,hb⟩ := mem_filter.mp hH
        have := (iff' H ha).mp hb
        omega
      simp [hz]
    next h =>
      have hh : bucket e u (10^n) (a.val-9) = B.filter (fun H => s H = a.val-9) := by
        simp [B,pref,bucket,filter_filter]
      dsimp only
      rw [hh]
      have he : (B.filter fun H => s H = a.val - 9) = (B.filter fun H => (s H : ZMod R)+9 = a) := by
        ext H
        rw [mem_filter,mem_filter]
        exact and_congr_right (fun hH => by rw [iff' _ hH];omega)
      rw [he]
  rw [dft_apply]
  simp only [smul_eq_mul,eq,mul_sum, mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  unfold phaseSum
  rw [mul_sum]
  apply sum_congr rfl
  intro H _
  rw [sum_ite_eq,if_pos (mem_univ _),add_mul,neg_add,map_add_eq_mul,mul_comm]

lemma phase_le (e u X : ℕ) (k : ZMod R) :
    ‖phaseSum e u X k‖ ≤ ((pref (10^e) X u).card : ℝ) := by
  unfold phaseSum
  refine (norm_sum_le _ _).trans ?_
  simp
end DecimalPrime

namespace DecimalPrime
open ZMod Finset AddChar OMA.S_oeis_a107740

lemma scale (d : ℕ) (hd : 2 ≤ d) : 20*d < 10^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [pow_succ]; omega

end DecimalPrime
namespace DecimalPrime
open ZMod AddChar Finset OMA.S_oeis_a107740
variable {R Q : ℕ} [NeZero R] [NeZero Q]

noncomputable def digitPhase (k : ZMod R) (p : ℕ) : ℂ :=
  stdAddChar (-((s p : ZMod R)*k))

noncomputable def twist (Y : ℕ) (k : ZMod R) (b : ZMod Q) : ℂ :=
  ∑ p ∈ Y.primesBelow, digitPhase k p * stdAddChar ((p : ZMod Q)*b)

lemma isolate (Y u : ℕ) (k : ZMod R) :
    ∑ b : ZMod Q, twist Y k b * stdAddChar (-((u : ZMod Q)*b)) =
    (Q:ℂ)*∑ p ∈ Y.primesBelow with ((p : ℕ) : ZMod Q) = (u : ZMod Q), digitPhase k p := by
  simp only [twist, sum_mul,mul_assoc,←map_add_eq_mul,←sub_eq_add_neg,←sub_mul]
  rw [sum_comm, sum_filter,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [←mul_sum]
  by_cases h : (p : ZMod Q) = (u : ZMod Q)
  · simp [h,map_zero_eq_one,ZMod.card,mul_comm]
  · have hz : ∑ i : ZMod Q, stdAddChar (((p:ZMod Q)-(u:ZMod Q))*i) = 0 :=
      sum_eq_zero_of_ne_one (isPrimitive_stdAddChar Q (sub_ne_zero.mpr h))
    rw [hz,if_neg h]
    ring

lemma restrict_prime (e u X : ℕ) [NeZero (10^e : ℕ)] (hu : u < 10^e) (k : ZMod R) :
    (∑ p ∈ (10^e*X).primesBelow with ((p : ℕ) : ZMod (10^e)) = (u : ZMod (10^e)), digitPhase k p) =
    phaseSum e u X k * digitPhase k u := by
  unfold phaseSum
  rw [sum_mul]
  symm
  apply sum_bij' (fun H _ => 10^e*H+u) (fun p _ => p/10^e)
  · intro H hH
    obtain ⟨hh,hp⟩ := mem_filter.mp hH
    have hl := Nat.mul_le_mul_left (10^e) (Nat.succ_le_of_lt (mem_range.mp hh))
    rw [Nat.mul_succ] at hl
    refine mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega,hp⟩,?_⟩
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]
  · intro p hp
    obtain ⟨h,hc⟩ := mem_filter.mp hp
    obtain ⟨hlt,hp'⟩ := Nat.mem_primesBelow.mp h
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hu] at hc
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by rw [Nat.mul_comm];exact hlt)),?_⟩
    rw [←hc,Nat.div_add_mod]
    exact hp'
  · intro H _
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hu,zero_add]
  · intro p hp
    have hc := (mem_filter.mp hp).2
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hu] at hc
    rw [←hc,Nat.div_add_mod]
  · intro H _
    unfold digitPhase
    rw [block e u H hu,Nat.cast_add,add_mul,neg_add,map_add_eq_mul]

lemma slice_bound (e u X M : ℕ) [NeZero (10^e : ℕ)] (hu : u < 10^e) (k : ZMod R)
    (h : ∀ b : ZMod (10^e), 8*‖twist (10^e*X) k b‖*(M:ℝ) ≤ X) :
    8*‖phaseSum e u X k‖*(M:ℝ) ≤ X := by
  have hi := isolate (Q:=10^e) (10^e*X) u k
  rw [restrict_prime e u X hu k] at hi
  have ht := norm_sum_le univ (fun b : ZMod (10^e) =>
    twist (10^e*X) k b * stdAddChar (-((u : ZMod (10^e))*b)))
  rw [hi] at ht
  simp only [norm_mul,Complex.norm_natCast,digitPhase,AddChar.norm_apply,mul_one] at ht
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < ((10^e:ℕ):ℝ))).mp
  calc
    _ = 8*(((10^e:ℕ):ℝ)*‖phaseSum e u X k‖)*(M:ℝ) := by ring
    _ ≤ 8*(∑ b : ZMod (10^e), ‖twist (10^e*X) k b‖)*(M:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity)
    _ ≤ ∑ _b : ZMod (10^e), (X:ℝ) := by
      rw [mul_sum,sum_mul];exact sum_le_sum (fun i _ => h i)
    _ = _ := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]

end DecimalPrime
namespace DecimalPrime
open ZMod Real Filter OMA.S_oeis_a107740

noncomputable def dist9 {R : ℕ} [NeZero R] (k : ZMod R) : ℝ :=
  (min (9*k).val (-(9*k)).val : ℕ) / (R:ℝ)

end DecimalPrime
namespace DecimalPrime
open Finset Real Chebyshev ArithmeticFunction

lemma monotone_weights (f : ℕ → ℂ) (w : ℕ → ℝ) (hw : Antitone w)
    (hp : ∀ i, 0 ≤ w i) (B : ℝ) (N : ℕ)
    (h : ∀ n ≤ N, ‖∑ i ∈ range n, f i‖ ≤ B) :
    ‖∑ i ∈ range N, (w i:ℂ)*f i‖ ≤ w 0*B := by
  let S (n : ℕ) := ∑ i ∈ range n, f i
  let T (n : ℕ) := ∑ i ∈ range n, (w i:ℂ)*f i
  have aux (n : ℕ) (hn : n ≤ N) : ‖T n - (w n:ℂ)*S n‖ ≤ (w 0-w n)*B := by
    induction n with
    | zero => simp [T,S]
    | succ n ih =>
      have hle := Nat.le_of_succ_le hn
      have he : T (n+1) - (w (n+1):ℂ)*S (n+1) =
          T n - (w n:ℂ)*S n + ((w n - w (n+1):ℝ):ℂ)* S (n+1) := by
        unfold T S
        rw [sum_range_succ,sum_range_succ,Complex.ofReal_sub]
        ring
      have ho := sub_nonneg.mpr (hw (Nat.le_succ n))
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_of_nonneg ho]
      refine (add_le_add (ih hle) (mul_le_mul_of_nonneg_left (h _ hn) ho)).trans ?_
      apply le_of_eq;ring
  have h1 := aux N le_rfl
  change ‖T N‖ ≤ _
  calc
    _ = ‖T N - (w N:ℂ)*S N + (w N:ℂ)*S N‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ w 0 * B := by
      rw [norm_mul,Complex.norm_of_nonneg (hp _)]
      refine (add_le_add h1 (mul_le_mul_of_nonneg_left (h _ le_rfl) (hp _))).trans ?_
      apply le_of_eq;ring

noncomputable def vLog (i : ℕ) : ℝ := (Real.log (max (i:ℝ) 2))⁻¹

lemma log_remove (a : ℕ → ℂ) (B : ℝ) (N : ℕ)
    (h : ∀ n ≤ N, ‖∑ i ∈ range n, (if i.Prime then (Real.log (i:ℝ):ℂ)*a i else 0)‖ ≤ B) :
    ‖∑ i ∈ N.primesBelow, a i‖ ≤ vLog 0*B := by
  have hpos (i : ℕ) : 1 < max (i:ℝ) 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hw : Antitone vLog := by
    intro i j hij
    unfold vLog
    exact inv_anti₀ (Real.log_pos (hpos i)) (Real.log_le_log (by positivity) (max_le_max (by exact_mod_cast hij) le_rfl))
  have hp (i : ℕ) : 0 ≤ vLog i := inv_nonneg.mpr (Real.log_pos (hpos i)).le
  have hh := monotone_weights _ vLog hw hp B N h
  have he (i : ℕ) : (vLog i:ℂ)*(if i.Prime then (Real.log (i:ℝ):ℂ)*a i else 0) =
      if i.Prime then a i else 0 := by
    split
    next hprime =>
      have hi : (2:ℝ) ≤ i := by exact_mod_cast hprime.two_le
      have hn := (Real.log_pos (show (1:ℝ) < i by linarith)).ne'
      rw [vLog,max_eq_left hi,Complex.ofReal_inv,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hn),one_mul]
    next => simp
  simp_rw [he] at hh
  rw [Nat.primesBelow,sum_filter]
  exact hh

lemma power_mass (n : ℕ) :
    (∑ i ∈ range (n+1), (if i.Prime then 0 else Λ i)) =
      ψ (n:ℝ) - θ (n:ℝ) := by
  rw [psi_eq_sum_Icc,theta_eq_sum_Icc,Nat.floor_natCast,
    show Icc 0 n = range (n+1) from by ext i;simp,
    sum_filter,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split
  next hi => rw [vonMangoldt_apply_prime hi,sub_self]
  next => simp

lemma remove_powers (a : ℕ → ℂ) (ha : ∀ i, ‖a i‖ = 1) (n : ℕ) :
    ‖∑ i ∈ range (n+1), (if i.Prime then (Real.log (i:ℝ):ℂ)*a i else 0)‖ ≤
    ‖∑ i ∈ range (n+1), (Λ i:ℂ)*a i‖ + (ψ (n:ℝ) - θ (n:ℝ)) := by
  rw [←power_mass]
  refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl ?_)
  rw [←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  split
  next hi => simp [vonMangoldt_apply_prime hi]
  next => simp [ha,abs_of_nonneg vonMangoldt_nonneg]
end DecimalPrime
namespace DecimalPrime
open Finset Real Chebyshev ArithmeticFunction ZMod OMA.S_oeis_a107740

noncomputable def wave {R Q : ℕ} [NeZero R] [NeZero Q] (k : ZMod R) (b : ZMod Q)
    (i : ℕ) := digitPhase k i * stdAddChar ((i:ZMod Q)*b)

lemma d_bounds {R : ℕ} [NeZero R] (k : ZMod R) : 0 ≤ dist9 k ∧ dist9 k ≤ 1 := by
  unfold dist9
  have hp : 0 < (R:ℝ) := by exact_mod_cast NeZero.pos R
  refine ⟨by positivity,(div_le_one hp).mpr ?_⟩
  exact_mod_cast (min_le_left _ _).trans (val_lt (9*k)).le

end DecimalPrime
namespace DecimalPrime
open Finset ZMod AddChar
variable {R Q : ℕ} [NeZero R] [NeZero Q]

lemma wave_one (k : ZMod R) (b : ZMod Q) (i : ℕ) : ‖wave k b i‖ = 1 := by
  simp [wave,digitPhase]

lemma wave_zero (k : ZMod R) (b : ZMod Q) : wave k b 0 = 1 := by
  simp [wave,digitPhase,s]

lemma defect (k : ZMod R) (b : ZMod Q) (i : ℕ) (hi : i < 100) (hp : 0 < i) :
    ‖wave k b i-1‖^2 ≤ 4*(100-‖∑ t ∈ range 100, wave k b t‖) := by
  let S := (range 100).erase 0
  have him : i ∈ S := mem_erase.mpr ⟨hp.ne',mem_range.mpr hi⟩
  have hcard : (S.erase i).card = 98 := by
    rw [card_erase_of_mem him]
    unfold S
    rw [card_erase_of_mem (mem_range.mpr (by decide)),card_range]
  have hrem : ‖∑ t ∈ S.erase i, wave k b t‖ ≤ 98 := by
    refine (norm_sum_le _ _).trans ?_
    simp [wave_one,hcard]
  have hsum : (∑ t ∈ range 100, wave k b t) =
      (wave k b i + 1) + ∑ t ∈ S.erase i, wave k b t := by
    rw [←add_sum_erase (range 100) _ (mem_range.mpr (by decide : 0 < 100)),wave_zero]
    rw [show (range 100).erase 0 = S by rfl,←add_sum_erase S _ him]
    ring
  have h := parallelogram_law_with_norm ℂ (wave k b i) 1
  rw [wave_one,norm_one] at h
  rw [hsum]
  have ht := (norm_add_le (wave k b i + 1) (∑ t ∈ S.erase i, wave k b t)).trans
    (add_le_add le_rfl hrem)
  nlinarith [sq_nonneg (‖wave k b i+1‖-2)]

lemma carry_wave (k : ZMod R) (b : ZMod Q) :
    wave k b 1 * wave k b 9 = stdAddChar (-(9*k)) * wave k b 10 := by
  unfold wave digitPhase
  rw [show s 1 = 1 by decide,show s 9 = 9 by decide,show s 10 = 1 by decide]
  rw [mul_mul_mul_comm,←map_add_eq_mul,←map_add_eq_mul,←mul_assoc,←map_add_eq_mul]
  congr 2 <;> push_cast <;> ring

lemma small_pair (k : ZMod R) (b : ZMod Q) :
    ‖stdAddChar (-(9*k))-1‖^2 ≤ 36*(100-‖∑ t ∈ range 100, wave k b t‖) := by
  have h1 := defect k b 1 (by decide) (by decide)
  have h9 := defect k b 9 (by decide) (by decide)
  have h10 := defect k b 10 (by decide) (by decide)
  have h : ‖stdAddChar (-(9*k))-1‖ ≤
      ‖wave k b 1-1‖ + ‖wave k b 9-1‖ + ‖wave k b 10-1‖ := by
    calc
      _ = ‖(stdAddChar (-(9*k))-1)*wave k b 10‖ := by rw [norm_mul,wave_one,mul_one]
      _ = ‖(wave k b 1-1)*wave k b 9+(wave k b 9-1)-(wave k b 10-1)‖ := by
        rw [sub_mul,←carry_wave];congr 1;ring
      _ ≤ _ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,wave_one,mul_one]
  have hc (a b c : ℝ) : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ((hc _ _ _).trans ?_)
  linarith
end DecimalPrime
namespace DecimalPrime
open Finset ZMod AddChar
variable {R Q : ℕ} [NeZero R] [NeZero Q]

lemma chord (z : ZMod R) (hz : z.val ≤ (-z).val) :
    4*((z.val:ℝ)/R) ≤ ‖stdAddChar z-1‖ := by
  by_cases h : z = 0
  · simp [h]
  let _ : NeZero z := ⟨h⟩
  rw [val_neg_of_ne_zero] at hz
  have hr : (0:ℝ) < R := by exact_mod_cast NeZero.pos R
  have hu : 2*((z.val:ℝ)/R) ≤ 1 := by
    rw [←mul_div_assoc,div_le_one hr]
    exact_mod_cast (show 2*z.val ≤ R by omega)
  have ht := Real.le_sin_mul (by positivity) hu
  rw [stdAddChar_apply,toCircle_eq_circleExp,Circle.coe_exp,mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  rw [show 2*Real.pi*((z.val:ℝ)/R)/2 = Real.pi/2*(2*((z.val:ℝ)/R)) by ring]
  exact le_trans (by linarith only [ht]) (le_abs_self _)

lemma chord9 (k : ZMod R) : 4*dist9 k ≤ ‖stdAddChar (-(9*k))-1‖ := by
  unfold dist9
  rcases le_total (9*k).val (-(9*k)).val with h | h
  · rw [min_eq_left h,map_neg_eq_conj,←map_one (starRingEnd ℂ),←map_sub,
      Complex.norm_conj]
    exact chord _ h
  · rw [min_eq_right h]
    exact chord _ (by rw [neg_neg];exact h)

lemma pair_bound (k : ZMod R) (b : ZMod Q) :
    ‖∑ i ∈ range 100, wave k b i‖ ≤ 100 * Real.exp (-(dist9 k)^2/225) := by
  have h := pow_le_pow_left₀ (by have := (d_bounds k).1; positivity) (chord9 k) 2
  linarith only [h,small_pair k b,Real.add_one_le_exp (-(dist9 k)^2/225)]

lemma waveform (d r a : ℕ) (k : ZMod R) (b : ZMod Q) (hr : r < 10^d) :
    wave k b (10^d*a+r) = wave k ((10:ZMod Q)^d*b) a * wave k b r := by
  unfold wave digitPhase
  rw [block _ _ _ hr,mul_mul_mul_comm,←map_add_eq_mul,←map_add_eq_mul]
  push_cast
  rw [add_mul,neg_add,add_mul]
  congr 2
  ring

lemma split_sum (f : ℕ → ℂ) (D M : ℕ) :
    ∑ i ∈ range (D*M), f i = ∑ a ∈ range M, ∑ r ∈ range D, f (D*a+r) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

lemma complete_split (k : ZMod R) (b : ZMod Q) (d M : ℕ) :
    ∑ i ∈ range (10^d*M), wave k b i =
      (∑ a ∈ range M, wave k ((10:ZMod Q)^d*b) a)*(∑ i ∈ range (10^d), wave k b i) := by
  rw [split_sum,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  exact sum_congr rfl fun r hr => waveform d r a k b (mem_range.mp hr)

lemma all_pairs (k : ZMod R) (b : ZMod Q) (j : ℕ) :
    ‖∑ i ∈ range (10^(2*j)), wave k b i‖ ≤
      (10:ℝ)^(2*j) * Real.exp (-(dist9 k)^2/225 * j) := by
  induction j generalizing b with
  | zero => simp [wave_zero]
  | succ j ih =>
    rw [show 2*(j+1)=2+2*j by omega,pow_add,pow_add,complete_split,norm_mul]
    have hb := pair_bound k b
    have h := mul_le_mul (ih ((10:ZMod Q)^2*b)) hb (norm_nonneg _) (by positivity)
    refine h.trans ?_
    rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add]
    apply le_of_eq
    ring
end DecimalPrime
namespace DecimalPrime
open Finset ZMod AddChar
variable {R Q : ℕ} [NeZero R] [NeZero Q]

lemma wave_range (k : ZMod R) (b : ZMod Q) (j N : ℕ) :
    ‖∑ i ∈ range N, wave k b i‖ ≤
      (N:ℝ) * Real.exp (-(dist9 k)^2/225*j) + 10^(2*j) := by
  let D := 10^(2*j)
  let M := N / D
  let r := N % D
  have hp : 0 < D := by unfold D;positivity
  have hd : D*M+r = N := Nat.div_add_mod N D
  have hpart : ‖∑ i ∈ range (D*M), wave k b i‖ ≤
      (N:ℝ) * Real.exp (-(dist9 k)^2/225*j) := by
    unfold D
    rw [complete_split,norm_mul]
    have h1 : ‖∑ i ∈ range M, wave k ((10:ZMod Q)^(2*j)*b) i‖ ≤ (M:ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simp [wave_one]
    refine (mul_le_mul h1 (all_pairs k b j) (norm_nonneg _) (by positivity)).trans ?_
    rw [←mul_assoc,mul_comm (M:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show D*M ≤ N by omega)
  have htail : ‖∑ i ∈ range r, wave k b (D*M+i)‖ ≤ (10:ℝ)^(2*j) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [wave_one,sum_const,card_range,nsmul_eq_mul,mul_one]
    exact_mod_cast (Nat.mod_lt N hp).le
  conv_lhs => rw [←hd,sum_range_add]
  exact (norm_add_le _ _).trans (add_le_add hpart htail)

lemma wave_mul {P : ℕ} [NeZero P] (k : ZMod R) (b : ZMod Q) (a : ZMod P) (i : ℕ) :
    wave k b i * stdAddChar ((i:ZMod P)*a) =
    digitPhase k i * (stdAddChar b * stdAddChar a)^i := by
  unfold wave
  rw [mul_assoc,mul_pow,←nsmul_eq_mul,←nsmul_eq_mul,
    map_nsmul_eq_pow,map_nsmul_eq_pow]

lemma wave_join {P : ℕ} [NeZero P] (b : ZMod Q) (a : ZMod P) :
    ∃ c : ZMod (Q*P), stdAddChar c = stdAddChar b * stdAddChar a := by
  refine ⟨((b.val*P+a.val*Q:ℕ):ZMod (Q*P)),?_⟩
  have e {S : ℕ} [NeZero S] (i : ℕ) :
      stdAddChar (i:ZMod S) = Complex.exp (2*Real.pi*Complex.I*(i:ℂ)/S) := by
    simpa only [Int.cast_natCast] using stdAddChar_coe (N:=S) (i:ℤ)
  have eb := e (S:=Q) b.val
  have ea := e (S:=P) a.val
  rw [natCast_zmod_val] at eb ea
  rw [e,eb,ea,←Complex.exp_add]
  congr 1
  push_cast
  have hq : (Q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have hp : (P:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  field_simp

lemma residue_bound (k : ZMod R) (b : ZMod Q) (P : ℕ) [NeZero P] (u : ZMod P) (j N : ℕ) :
    ‖∑ i ∈ range N with ((i:ℕ):ZMod P) = u, wave k b i‖ ≤
      (N:ℝ) * Real.exp (-(dist9 k)^2/225*j) + 10^(2*j) := by
  let B := (N:ℝ) * Real.exp (-(dist9 k)^2/225*j) + 10^(2*j)
  let F := fun a : ZMod P => ∑ i ∈ range N, wave k b i * stdAddChar (((i:ZMod P)-u)*a)
  have hf (a : ZMod P) : ‖F a‖ ≤ B := by
    obtain ⟨c,hc⟩ := wave_join b a
    have hw : F a = (∑ i ∈ range N, wave k c i)*stdAddChar (-(u*a)) := by
      unfold F
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [sub_mul,sub_eq_add_neg,map_add_eq_mul,←mul_assoc,wave_mul,←hc]
      unfold wave
      rw [←nsmul_eq_mul,map_nsmul_eq_pow]
    rw [hw,norm_mul,AddChar.norm_apply,mul_one]
    exact wave_range k c j N
  have he : ∑ a, F a = (P:ℂ) * ∑ i ∈ range N with ((i:ℕ):ZMod P) = u, wave k b i := by
    unfold F
    rw [sum_comm,sum_filter,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [←mul_sum]
    by_cases h : (i:ZMod P) = u
    · simp [h,map_zero_eq_one,ZMod.card,mul_comm]
    · have hz : ∑ a : ZMod P, stdAddChar (((i:ZMod P)-u)*a) = 0 :=
        sum_eq_zero_of_ne_one (isPrimitive_stdAddChar P (sub_ne_zero.mpr h))
      rw [hz,if_neg h];ring
  have hh := (norm_sum_le univ F).trans (sum_le_sum (fun i _ => hf i))
  rw [he,norm_mul,Complex.norm_natCast,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hh
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast NeZero.pos P : (0:ℝ) < P)).mp hh

end DecimalPrime
namespace DecimalPrime
open Finset ArithmeticFunction
noncomputable section

def low (u : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun i => if i ≤ u then f i else 0, by simp⟩

lemma low_at (u i : ℕ) (f : ArithmeticFunction ℝ) :
    low u f i = if i ≤ u then f i else 0 := rfl

def muL (u : ℕ) := low u (moebius : ArithmeticFunction ℝ)
def lamL (u : ℕ) := low u vonMangoldt
def prodL (u : ℕ) := muL u * lamL u
def muH (u : ℕ) := (moebius : ArithmeticFunction ℝ) - muL u
def logH (u : ℕ) := (vonMangoldt - lamL u) * (zeta : ArithmeticFunction ℝ)

lemma vaughan (u : ℕ) : vonMangoldt =
    muL u * log + lamL u - prodL u * (zeta : ArithmeticFunction ℝ) + muH u * logH u := by
  unfold prodL muH logH
  rw [←vonMangoldt_mul_zeta]
  have hz : (moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  linear_combination (lamL u - vonMangoldt) * hz

lemma mu_modulus (i : ℕ) : |(moebius : ArithmeticFunction ℝ) i| ≤ 1 := by
  rw [intCoe_apply]
  exact_mod_cast (abs_moebius_le_one (n:=i))

lemma muLow (u i : ℕ) : |muL u i| ≤ 1 := by
  rw [muL,low_at]; split
  · exact mu_modulus i
  · simp

lemma muHigh (u i : ℕ) : |muH u i| ≤ 1 ∧ (i ≤ u → muH u i = 0) := by
  simp only [muH,sub_eq_add_neg,ArithmeticFunction.add_apply,ArithmeticFunction.neg_apply,muL,low_at]
  split
  · simp
  next h => simp [h]; exact_mod_cast (abs_moebius_le_one (n:=i))

lemma logHigh (u i : ℕ) :
    0 ≤ logH u i ∧ logH u i ≤ Real.log i ∧ (i ≤ u → logH u i = 0) := by
  simp only [logH,coe_mul_zeta_apply,sub_eq_add_neg,ArithmeticFunction.add_apply,ArithmeticFunction.neg_apply,lamL,low_at]
  refine ⟨sum_nonneg ?_,?_,?_⟩
  · intro a _
    split <;> simp
  · rw [←vonMangoldt_sum]
    apply sum_le_sum
    intro a _
    split <;> simp
  · intro hi
    apply sum_eq_zero
    intro a ha
    have he := Nat.mem_divisors.mp ha
    simp [(Nat.le_of_dvd (Nat.pos_of_ne_zero he.2) he.1).trans hi]

lemma small_support (u i : ℕ) (hi : u*u < i) : prodL u i = 0 := by
  rw [prodL,ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro p hp
  have h := (Nat.mem_divisorsAntidiagonal.mp hp).1
  simp only [muL,lamL,low_at]
  split_ifs with hl hr <;> try simp
  have := Nat.mul_le_mul hl hr
  omega

lemma small_bound (u i : ℕ) : |prodL u i| ≤ Real.log i := by
  rw [prodL,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal' (fun a b => muL u a*lamL u b),
    ←vonMangoldt_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro a _
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (muLow u _) (abs_nonneg _)).trans ?_
  rw [one_mul,lamL,low_at]
  split <;> simp [abs_of_nonneg vonMangoldt_nonneg]

def weighted (f : ArithmeticFunction ℝ) (w : ℕ → ℂ) (N : ℕ) :=
  ∑ i ∈ range N, (f i:ℂ)*w i

lemma convolution (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) (N : ℕ) :
    weighted (f*g) w N =
      ∑ d ∈ range N, (f d:ℂ)*∑ i ∈ range N with d ∣ i, (g (i/d):ℂ)*w i := by
  unfold weighted
  simp only [sum_filter,mul_sum]
  rw [sum_comm (s:=range N) (t:=range N)]
  apply sum_congr rfl
  intro i hi
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => f a*g b),
    Complex.ofReal_sum,sum_mul]
  by_cases h : i=0
  · subst i;simp
  have he : i.divisors = (range N).filter (fun d => d ∣ i) := by
    ext d
    simp only [Nat.mem_divisors,mem_filter,mem_range]
    exact ⟨fun h1 => ⟨lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero h) h1.1)
      (mem_range.mp hi),h1.1⟩,fun h1 => ⟨h1.2,h⟩⟩
  rw [he,sum_filter]
  apply sum_congr rfl
  intro d _
  split <;> simp [mul_assoc]
end
end DecimalPrime
namespace DecimalPrime
open Finset ZMod ArithmeticFunction
variable {R Q : ℕ} [NeZero R] [NeZero Q]
noncomputable section

def errTerm (k : ZMod R) (j N : ℕ) :=
  (N:ℝ) * Real.exp (-(dist9 k)^2/225*j) + 10^(2*j)

lemma errpos (k : ZMod R) (j N : ℕ) : 0 ≤ errTerm k j N := by
  unfold errTerm; positivity

lemma weights_inc (a : ℕ → ℂ) (w : ℕ → ℝ) (h : Monotone w) (hp : 0 ≤ w 0)
    (N : ℕ) (B : ℝ) (hb : 0 ≤ B) (ha : ∀ n ≤ N, ‖∑ i ∈ range n, a i‖ ≤ B) :
    ‖∑ i ∈ range N, (w i:ℂ)*a i‖ ≤ 2*w N*B := by
  let v := fun i => w N-w (min i N)
  have hv : Antitone v := fun i j hij => sub_le_sub_left (h (min_le_min hij le_rfl)) _
  have hpos (i : ℕ) : 0 ≤ v i := sub_nonneg.mpr (h (min_le_right _ _))
  have hh := monotone_weights a v hv hpos B N ha
  have he : ∑ i ∈ range N, (w i:ℂ)*a i =
      (w N:ℂ)*(∑ i ∈ range N, a i) - ∑ i ∈ range N, (v i:ℂ)*a i := by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    unfold v
    rw [min_eq_left (mem_range.mp hi).le,Complex.ofReal_sub]
    ring
  have hn := hp.trans (h (Nat.zero_le N))
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_of_nonneg hn]
  refine (add_le_add (mul_le_mul_of_nonneg_left (ha _ le_rfl) hn) hh).trans ?_
  have hv0 : v 0 ≤ w N := sub_le_self _ (hp.trans (h (Nat.zero_le _)))
  nlinarith

lemma typeI_inner (k : ZMod R) (b : ZMod Q) (j N d : ℕ) (hd : 0 < d)
    (g : ArithmeticFunction ℝ) (hg : Monotone g) :
    ‖∑ i ∈ range N with d ∣ i, (g (i/d):ℂ)*wave k b i‖ ≤ 2*g N*errTerm k j N := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let a := fun i : ℕ => if d ∣ i then wave k b i else 0
  have ha (n : ℕ) (hn : n ≤ N) : ‖∑ i ∈ range n, a i‖ ≤ errTerm k j N := by
    have hr := residue_bound k b d 0 j n
    simp only [ZMod.natCast_eq_zero_iff,sum_filter] at hr
    exact hr.trans (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
      (Real.exp_pos _).le) le_rfl)
  have hi := weights_inc a (fun i => g (i/d)) (fun _ _ hij => hg (Nat.div_le_div_right hij))
    (by simp) N _ (errpos k j N) ha
  rw [sum_filter]
  simp only [a,mul_ite,mul_zero] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hg (Nat.div_le_self N d)) (by norm_num)) (errpos k j N))

lemma typeI (k : ZMod R) (b : ZMod Q) (j N U : ℕ)
    (f g : ArithmeticFunction ℝ) (hg : Monotone g)
    (A : ℝ) (ha : 0 ≤ A) (hb : ∀ d < N, |f d| ≤ A) (hf : ∀ d, U < d → f d = 0) :
    ‖weighted (f*g) (wave k b) N‖ ≤ (U+1:ℕ)* (A*(2*g N*errTerm k j N)) := by
  let D := A*(2*g N*errTerm k j N)
  have hgn : 0 ≤ g N := by simpa using hg (Nat.zero_le N)
  have hp : 0 ≤ D := by unfold D; have := errpos k j N; positivity
  rw [convolution]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ range N, if d < U+1 then D else 0 := by
      apply sum_le_sum
      intro d hd
      split
      · by_cases hz : d=0
        · simpa [hz] using hp
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul (hb d (mem_range.mp hd)) (typeI_inner k b j N d (by omega) g hg)
          (norm_nonneg _) ha
      next h => simp [hf d (by omega)]
    _ ≤ _ := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      have hc : ((range N).filter fun i => i<U+1).card ≤ U+1 := by
        rw [←card_range (U+1)] 
        simp only [card_range]
        exact le_trans (card_le_card (show ((range N).filter fun i => i<U+1) ⊆ range (U+1)
          from fun i hi => mem_range.mpr (mem_filter.mp hi).2)) (card_range _).le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hp
end
end DecimalPrime
namespace DecimalPrime
open Finset ZMod ArithmeticFunction
variable {R Q : ℕ} [NeZero R] [NeZero Q]
noncomputable section

lemma log_mono : Monotone ArithmeticFunction.log := by
  intro x y h
  rcases Nat.eq_zero_or_pos x with hx|hx
  · subst x
    simpa using (vonMangoldt_nonneg (n:=y)).trans vonMangoldt_le_log
  · exact Real.log_le_log (by positivity) (by exact_mod_cast h : (x:ℝ) ≤ y)

lemma zeta_mono : Monotone (zeta : ArithmeticFunction ℝ) := by
  intro x y h
  rcases Nat.eq_zero_or_pos y with hy|hy
  · rw [show x=y by omega]
  rw [natCoe_apply,natCoe_apply,zeta_apply_ne hy.ne',Nat.cast_one]
  by_cases hx : x=0
  · simp [hx]
  rw [zeta_apply_ne hx,Nat.cast_one]

lemma first_bound (k : ZMod R) (b : ZMod Q) (j N U : ℕ) :
    ‖weighted (muL U * log) (wave k b) N‖ ≤
      ((U:ℝ)+1)*(2*Real.log N*errTerm k j N) := by
  simpa only [one_mul,Nat.cast_add,Nat.cast_one,log_apply] using typeI k b j N U (muL U)
    log log_mono 1 (by norm_num) (fun i _ => muLow U i) (fun i h => by simp [muL,low_at,h.not_ge])

lemma second_bound (k : ZMod R) (b : ZMod Q) (j N U : ℕ) (hN : 0 < N) :
    ‖weighted (prodL U * (zeta : ArithmeticFunction ℝ)) (wave k b) N‖ ≤
      ((U:ℝ)^2+1)*(2*Real.log N*errTerm k j N) := by
  have hp := (vonMangoldt_nonneg (n:=N)).trans vonMangoldt_le_log
  have h := typeI k b j N (U*U) (prodL U) _ zeta_mono _ hp
    (fun i hi => (small_bound U i).trans (log_mono hi.le)) (small_support U)
  rw [natCoe_apply,zeta_apply_ne hN.ne'] at h
  refine h.trans ?_
  push_cast
  apply le_of_eq;ring

lemma low_bound (k : ZMod R) (b : ZMod Q) (N U : ℕ) :
    ‖weighted (lamL U) (wave k b) N‖ ≤ ((U:ℝ)+1)*Real.log N := by
  have hp := (vonMangoldt_nonneg (n:=N)).trans vonMangoldt_le_log
  unfold weighted
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range N, if i < U+1 then Real.log N else 0 := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul,wave_one,mul_one,lamL,low_at]
      by_cases h : i ≤ U
      · rw [if_pos h,if_pos (by omega : i < U+1),Complex.norm_of_nonneg vonMangoldt_nonneg]
        exact vonMangoldt_le_log.trans (log_mono (mem_range.mp hi).le)
      · simp [h,show ¬i < U+1 by omega]
    _ ≤ _ := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      have ht : ((range N).filter fun i => i < U+1).card ≤ U+1 :=
        (card_le_card (show ((range N).filter fun i => i<U+1) ⊆ range (U+1)
          from fun i hi => mem_range.mpr (mem_filter.mp hi).2)).trans (card_range _).le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hp

def bilinear (a b : ArithmeticFunction ℝ) (w : ℕ → ℂ) (N : ℕ) :=
  ∑ d ∈ range N, (a d:ℂ)*∑ t ∈ range N with d*t<N, (b t:ℂ)*w (d*t)

lemma conv_bilinear (a b : ArithmeticFunction ℝ) (w : ℕ → ℂ) (N : ℕ) :
    weighted (a*b) w N = bilinear a b w N := by
  rw [convolution]
  unfold bilinear
  apply sum_congr rfl
  intro d _
  by_cases hd : d=0
  · simp [hd]
  have hp : 0 < d := Nat.pos_of_ne_zero hd
  congr 1
  symm
  apply sum_bij' (fun t _ => d*t) (fun i _ => i/d)
  · intro t ht
    exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp ht).2,dvd_mul_right _ _⟩
  · intro i hi
    obtain ⟨hl,hh⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.div_le_self i d).trans_lt (mem_range.mp hl)),
      by rw [Nat.mul_div_cancel' hh]; exact mem_range.mp hl⟩
  · intro t _;exact Nat.mul_div_cancel_left _ hp
  · intro i hi;exact Nat.mul_div_cancel' (mem_filter.mp hi).2
  · intro t _;rw [Nat.mul_div_cancel_left _ hp]

lemma vaughan_sum (U N : ℕ) (w : ℕ → ℂ) :
    weighted vonMangoldt w N = weighted (muL U * log) w N + weighted (lamL U) w N -
    weighted (prodL U * (zeta : ArithmeticFunction ℝ)) w N +
    bilinear (muH U) (logH U) w N := by
  rw [vaughan U,←conv_bilinear]
  simp only [weighted,sub_eq_add_neg,ArithmeticFunction.add_apply,ArithmeticFunction.neg_apply,
    Complex.ofReal_add,Complex.ofReal_neg,add_mul,neg_mul,sum_add_distrib,sum_neg_distrib]

theorem prime_remainder (k : ZMod R) (b : ZMod Q) (j N U : ℕ) (hN : 0 < N) :
    ‖weighted vonMangoldt (wave k b) N‖ ≤
      ((U:ℝ)+1)*(2*Real.log N*errTerm k j N) + ((U:ℝ)+1)*Real.log N +
      ((U:ℝ)^2+1)*(2*Real.log N*errTerm k j N) +
      ‖bilinear (muH U) (logH U) (wave k b) N‖ := by
  rw [vaughan_sum U]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_sub_le _ _).trans (add_le_add ?_ (second_bound k b j N U hN))
  exact (norm_add_le _ _).trans (add_le_add (first_bound k b j N U) (low_bound k b N U))
end
end DecimalPrime
namespace DecimalPrime
open Finset ZMod AddChar
variable {R : ℕ} [NeZero R]

lemma parsevalF (f : ZMod R → ℂ) :
    ∑ k, ‖dft f k‖^2 = (R:ℝ)*∑ a, ‖f a‖^2 := by
  have h (k : ZMod R) : (starRingEnd ℂ) (dft f k) =
      ∑ a : ZMod R, stdAddChar (a*k) * (starRingEnd ℂ) (f a) := by
    rw [dft_apply,map_sum]
    apply sum_congr rfl
    intro a _
    rw [smul_eq_mul,map_mul,←map_neg_eq_conj,neg_neg]
  have hs (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z*(starRingEnd ℂ) z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast]
  simp only [hs,h,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [←mul_assoc,←inversion,sum_mul]
  apply sum_congr rfl
  intro i _
  ring

lemma translate (f : ZMod R → ℂ) (v k : ZMod R) :
    dft (fun a => f (a+v)-f a) k = (stdAddChar (v*k)-1)*dft f k := by
  rw [dft_apply,dft_apply,sub_mul,one_mul,mul_sum]
  simp only [smul_eq_mul,mul_sub,sum_sub_distrib]
  congr 1
  apply Fintype.sum_equiv (Equiv.addRight v)
  intro a
  rw [show (Equiv.addRight v) a = a + v by rfl,←mul_assoc,←map_add_eq_mul]
  congr 2
  ring

lemma telescope (z : ZMod R) (j : ℕ) :
    ‖stdAddChar ((j:ZMod R)*z)-1‖ ≤ (j:ℝ)*‖stdAddChar z-1‖ := by
  induction j with
  | zero => simp [map_zero_eq_one]
  | succ j ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul,map_add_eq_mul]
    have he (u v : ℂ) : u*v-1 = (u-1)*v + (v-1) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,AddChar.norm_apply,mul_one,add_mul,one_mul]
    exact add_le_add ih le_rfl

lemma weak_shift (k : ZMod R) (j T : ℕ) (hj : j<T)
    (hk : 2*(T:ℝ)^2 * ‖stdAddChar (9*k)-1‖ ≤ 1) :
    2*(T:ℝ)*‖stdAddChar ((9*j:ZMod R)*k)-1‖^2 ≤ 1 := by
  rw [show (9*j:ZMod R)*k = j*(9*k) by ring]
  have ht : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have h := (telescope (9*k) j).trans (mul_le_mul_of_nonneg_right
    (show (j:ℝ) ≤ T by exact_mod_cast hj.le) (norm_nonneg _))
  let x := ‖stdAddChar ((j:ZMod R)*(9*k))-1‖
  have ha : 2*(T:ℝ)*x ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(T:ℝ))).trans
      (by linarith only [hk])
  have hx : 0 ≤ x := norm_nonneg _
  have hu : x ≤ 1 := by nlinarith
  calc
    _ = 2*(T:ℝ)*x*x := by unfold x;ring
    _ ≤ 1*1 := mul_le_mul ha hu hx (by norm_num)
    _ = _ := by norm_num

lemma strong_shift (z : ZMod R) : ‖stdAddChar z - 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  simp
  norm_num
end DecimalPrime
namespace DecimalPrime
open Finset AddChar ZMod
variable {R : ℕ} [NeZero R]

lemma band_bound (f : ZMod R → ℂ) (T : ℕ)
    (hf : ∀ k : ZMod R, 1 < 2*(T:ℝ)^2 * ‖stdAddChar (9*k)-1‖ →
      16*T*(R:ℝ)*‖dft f k‖^2 ≤ ‖dft f 0‖^2)
    (j : ℕ) (hj : j<T) :
    4*(T:ℝ)*(∑ a, ‖f (a+9*(j:ZMod R))-f a‖^2) ≤ 3*(∑ a, ‖f a‖^2) := by
  let A := ‖dft f 0‖^2
  have hR : (0:ℝ)<R := by exact_mod_cast NeZero.pos R
  have term (k : ZMod R) :
      4*(T:ℝ)*‖dft (fun a => f (a+9*(j:ZMod R))-f a) k‖^2 ≤ 2*‖dft f k‖^2 + A/R := by
    rw [translate,norm_mul,mul_pow]
    by_cases h : 2*(T:ℝ)^2 * ‖stdAddChar (9*k)-1‖ ≤ 1
    · have ht := mul_le_mul_of_nonneg_right (weak_shift k j T hj h) (sq_nonneg ‖dft f k‖)
      have ha : 0 ≤ A / R := by unfold A; positivity
      linarith only [ht,ha]
    · have ht := pow_le_pow_left₀ (norm_nonneg _) (strong_shift ((9*j:ZMod R)*k)) 2
      refine le_add_of_nonneg_of_le (by positivity) ?_
      apply (le_div_iff₀ hR).mpr
      have hq := mul_le_mul_of_nonneg_right ht
        (show 0 ≤ 4*(T:ℝ)*‖dft f k‖^2*R by positivity)
      unfold A
      linarith only [hq,hf k (lt_of_not_ge h)]
  have h := sum_le_sum (s:=univ) (fun i _ => term i)
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    mul_div_cancel₀ _ hR.ne'] at h
  have hA : A ≤ ∑ k, ‖dft f k‖^2 :=
    single_le_sum (f:=fun k => ‖dft f k‖^2) (fun _ _ => sq_nonneg _) (mem_univ 0)
  rw [parsevalF,parsevalF] at h
  rw [parsevalF] at hA
  apply (mul_le_mul_iff_right₀ hR).mp
  linarith only [h,hA]

theorem band_run (f : ZMod R → ℂ) (T : ℕ) (hp : 0 < T) (hn : dft f 0 ≠ 0)
    (hf : ∀ k : ZMod R, 1 < 2*(T:ℝ)^2 * ‖stdAddChar (9*k)-1‖ →
      16*T*(R:ℝ)*‖dft f k‖^2 ≤ ‖dft f 0‖^2) :
    ∃ a : ZMod R, ∀ j : ℕ, j<T → f (a+9*(j:ZMod R)) ≠ 0 := by
  by_contra! h
  let E := ∑ a, ‖f a‖^2
  have h0 : 0 < E := by
    have h1 := single_le_sum (f:=fun k => ‖dft f k‖^2) (fun _ _ => sq_nonneg _) (mem_univ 0)
    rw [parsevalF] at h1
    have he : 0 < (R:ℝ)*E := lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hn) _) h1
    exact pos_of_mul_pos_right he (by positivity)
  have hs : E ≤ ∑ j ∈ range T, ∑ a, ‖f (a+9*(j:ZMod R))-f a‖^2 := by
    rw [sum_comm]
    apply sum_le_sum
    intro a _
    obtain ⟨j,hj,hz⟩ := h a
    have ht := single_le_sum (f:=fun i : ℕ => ‖f (a+9*(i:ZMod R))-f a‖^2)
      (fun _ _ => sq_nonneg _) (mem_range.mpr hj)
    simpa only [hz,zero_sub,norm_neg] using ht
  have hh := sum_le_sum (s:=range T) (fun j hj => band_bound f T hf j (mem_range.mp hj))
  rw [←mul_sum,sum_const,card_range,nsmul_eq_mul] at hh
  have hfin : 4*(T:ℝ)*E ≤ T*(3*E) :=
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*(T:ℝ))).trans hh
  have hh' : 0 < (T:ℝ) := by exact_mod_cast hp
  nlinarith
end DecimalPrime
namespace DecimalPrime
open Finset ZMod AddChar OMA.S_oeis_a107740
variable {R : ℕ} [NeZero R]

lemma unpad (C : ℕ → ℕ) (L T : ℕ) (hR : L+9+9*T < R)
    (tail0 : ∀ t, L < t → C t = 0) (hT : 0 < T)
    (a : ZMod R) (ha : ∀ j : ℕ, j<T → padded R C (a+9*(j:ZMod R)) ≠ 0) :
    ∃ t ≤ L, ∀ j : ℕ, j<T → 0 < C (t+9*j) := by
  have h0 := ha 0 hT
  simp only [Nat.cast_zero,mul_zero,add_zero,padded] at h0
  have hlow : 9 ≤ a.val := by
    by_contra! h
    rw [if_pos h] at h0; contradiction
  rw [if_neg hlow.not_gt] at h0
  have hhi : a.val-9 ≤ L := by
    by_contra! h
    rw [tail0 _ h,Nat.cast_zero] at h0
    contradiction
  refine ⟨a.val-9,hhi,?_⟩
  intro j hj
  have he : (a+9*(j:ZMod R)).val = a.val+9*j := by
    have hh : a+9*(j:ZMod R) = ((a.val+9*j:ℕ):ZMod R) := by
      push_cast;rw [natCast_zmod_val]
    rw [hh,val_natCast_of_lt (by omega)]
  have hn := ha j hj
  rw [padded,he,if_neg (by omega),show a.val+9*j-9 = a.val-9+9*j by omega] at hn
  exact Nat.pos_of_ne_zero (fun h => hn (by rw [h,Nat.cast_zero]))

lemma coeff_small (n T W X R : ℕ) (hn : 160*T ≤ n) (hp : 0 < n)
    (hR : R=10*n) (hw : X ≤ W*n^2) (z : ℝ) (hz : 0 ≤ z)
    (hf : 8*z*((n^4:ℕ):ℝ) ≤ X) : 16*T*(R:ℝ)*z^2 ≤ (W:ℝ)^2 := by
  have hn' : 16*(T:ℝ)*R ≤ (n:ℝ)^2 := by
    exact_mod_cast (show 16*T*R ≤ n^2 by rw [hR];nlinarith)
  have hu : (0:ℝ) < n := by exact_mod_cast hp
  have hh : (n:ℝ)*z ≤ W := by
    have ht : (X:ℝ) ≤ (W:ℝ)*n^2 := by exact_mod_cast hw
    rw [Nat.cast_pow] at hf
    apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < (n:ℝ)^2)).mp
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp
    have h2 := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 8*n by linarith)
      (show 0 ≤ (n:ℝ)^3*z by positivity)
    linarith only [hf,ht,h2]
  exact (mul_le_mul_of_nonneg_right hn' (sq_nonneg z)).trans
    (by rw [←mul_pow];exact pow_le_pow_left₀ (by positivity) hh _)

def FixedSaving : Prop :=
  ∀ T D : ℕ, 0 < T → ∃ d ≥ D, ∀ n R : ℕ, ∀ [_i : NeZero R],
    n=10^d → R=10*n → ∀ k : ZMod R, 1 < 2*(T:ℝ)^2*‖stdAddChar (9*k)-1‖ →
    ∀ b : ZMod (10^(4*d)),
      8*‖twist (10^(4*d)*10^n) k b‖*((n^4:ℕ):ℝ) ≤ ((10^n:ℕ):ℝ)

set_option maxHeartbeats 800000 in
lemma rich (h : FixedSaving) (N T : ℕ) (hp : 0 < T) :
    ∃ e u t : ℕ, N ≤ e ∧ u < 10^e ∧ N + 8*10^N+8 + t ≤ u ∧
    ∀ j : ℕ, j<T → ∃ H, (10^e*H+u).Prime ∧ s H = t+9*j := by
  obtain ⟨d,hd,hb⟩ := h T (N+8*10^N+8+160*T+10) hp
  let n := 10^d
  let R := 10*n
  let X := 10^n
  let e := 4*d
  have hd' : 20*d < n := scale d (by omega)
  have hn : 100 ≤ n := by omega
  have hR : 9*n+18 < R := by unfold R;omega
  let _ : NeZero R := ⟨by omega⟩
  have hq : 10^e = n^4 := by unfold e n; rw [←pow_mul,mul_comm]
  have hx : 1 < X := one_lt_pow₀ (by decide) (by omega)
  have hu : 10^e * X ≤ 10^(2*n) := by
    unfold X e
    rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨u,hl,hu',hw⟩ := heavy _ _ n hn hq hx hu
  let W := (pref (10^e) X u).card
  let g := padded R (fun v => (bucket e u X v).card)
  have he (k : ZMod R) : ‖dft g k‖ = ‖phaseSum e u X k‖ := by
    unfold g X
    rw [transform e u n hR,norm_mul,AddChar.norm_apply,one_mul]
  have h0 : ‖dft g 0‖ = W := by
    rw [he]
    simp [phaseSum,W,map_zero_eq_one]
  have hz : dft g 0 ≠ 0 := by
    have hwp : 0 < W := by
      by_contra! h
      change X ≤ W*n^2 at hw
      rw [show W=0 by omega,zero_mul] at hw
      omega
    exact norm_pos_iff.mp (by rw [h0];exact_mod_cast hwp)
  have hspec (k : ZMod R) (hk : 1 < 2*(T:ℝ)^2*‖stdAddChar (9*k)-1‖) :
      16*T*(R:ℝ)*‖dft g k‖^2 ≤ ‖dft g 0‖^2 := by
    rw [h0,he]
    exact coeff_small n T W X R (by omega) (by omega) rfl hw _ (norm_nonneg _)
      (slice_bound e u X (n^4) hu' k (hb n R rfl rfl k hk))
  obtain ⟨a,ha⟩ := band_run g T hp hz hspec
  obtain ⟨t,ht,hh⟩ := unpad _ (9*n) T (by unfold R;omega) (tail_zero n e u) hp a ha
  refine ⟨e,u,t,by unfold e;omega,hu',by omega,?_⟩
  intro j hj
  obtain ⟨H,hH⟩ := card_pos.mp (hh j hj)
  exact ⟨H,(mem_filter.mp hH).2⟩

theorem from_fixed (h : FixedSaving) :
    ¬ (∃ B : ℕ, ∀ p : ℕ, p.Prime → generatorCount p ≤ B) := by
  rintro ⟨B,hB⟩
  obtain ⟨N,hn⟩ := seeds B
  have hn' : N ≤ 10^N := (Nat.lt_pow_self (by decide : 1 < 10)).le
  obtain ⟨e,u,t,he,hu,hbig,hh⟩ := rich h N (10^N+2) (by omega)
  obtain ⟨z,j,hj,hal⟩ := align N (u-N-t) (by omega)
  obtain ⟨H,hp,hs⟩ := hh j (by omega)
  have hle := liftSeed N N e z (t+9*j) H u hn' he hu hs (by omega)
  exact (Nat.not_le.mpr (Nat.lt_of_lt_of_le hn hle)) (hB _ hp)
end DecimalPrime
namespace DecimalPrime
open Finset Real ZMod AddChar Filter
variable {R Q : ℕ} [NeZero R] [NeZero Q]

lemma exponential (p : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ((10:ℝ)^d)^p ≤ Real.exp (c*(10:ℝ)^d) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<10)).const_mul_atTop hc
  have hl := (Real.tendsto_exp_div_pow_atTop p).comp ht
  obtain ⟨d₀,hh⟩ := eventually_atTop.mp (hl.eventually (eventually_ge_atTop (1/c^p)))
  refine ⟨d₀,fun d hd => ?_⟩
  have h : 1/c^p ≤ Real.exp (c*10^d)/(c*10^d)^p := hh d hd
  rw [le_div_iff₀ (by positivity),mul_pow,←mul_assoc,div_mul_cancel₀ _ (by positivity),
    one_mul] at h
  exact h

lemma log_ten : 1 ≤ Real.log 10 := by
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at ht
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (by norm_num : (2:ℝ)^2≤10)
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith

lemma quarter (n : ℕ) (h : 4 ∣ n) :
    (10:ℝ)^(2*(n/4)) = Real.sqrt (10^n) := by
  have he : (10:ℝ)^n = ((10:ℝ)^(2*(n/4)))^2 := by
    rw [←pow_mul,show 2*(n/4)*2=n by omega]
  rw [he,Real.sqrt_sq (by positivity)]

lemma raw_small (T : ℕ) (ht : 0 < T) (k : ZMod R)
    (hk : 1 < 2*(T:ℝ)^2*‖stdAddChar (9*k)-1‖) :
    1/(2*(T:ℝ)^2) ≤ ‖stdAddChar (-(9*k))-1‖ := by
  rw [map_neg_eq_conj,←map_one (starRingEnd ℂ),←map_sub,Complex.norm_conj]
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact hk.le

lemma upper_phase (z : ZMod R) :
    ‖stdAddChar z-1‖ ≤ 8*((z.val:ℝ)/R) := by
  rw [stdAddChar_apply,toCircle_eq_circleExp,Circle.coe_exp,mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (by positivity)

lemma phase_dist (k : ZMod R) : ‖stdAddChar (-(9*k))-1‖ ≤ 8*dist9 k := by
  unfold dist9
  rcases le_total (9*k).val (-(9*k)).val with h | h
  · rw [min_eq_left h,map_neg_eq_conj,←map_one (starRingEnd ℂ),←map_sub,
      Complex.norm_conj]
    exact upper_phase _
  · rw [min_eq_right h]
    exact upper_phase _

noncomputable def rate (T : ℕ) : ℝ := (1/(16*(T:ℝ)^2))^2/900

lemma exp_control (n T : ℕ) (ht : 0 < T) (h4 : 4 ∣ n) (k : ZMod R)
    (hk : 1 < 2*(T:ℝ)^2*‖stdAddChar (9*k)-1‖) :
    Real.exp (-(dist9 k)^2/225*((n/4:ℕ):ℝ)) ≤ (Real.exp (rate T * n))⁻¹ := by
  have hl : 1/(16*(T:ℝ)^2) ≤ dist9 k := by
    have h := (raw_small T ht k hk).trans (phase_dist k)
    rw [div_le_iff₀ (by positivity)] at h ⊢
    linarith
  rw [←Real.exp_neg,Real.exp_le_exp]
  unfold rate
  have he : (n:ℝ) = 4*((n/4:ℕ):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' h4).symm
  have hu := pow_le_pow_left₀ (by positivity) hl 2
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ ((n/4:ℕ):ℝ) by positivity)]

lemma sqrt_limit (n Y p : ℕ) (hy : 10^n ≤ Y)
    (hs : (n:ℝ)^p ≤ Real.exp ((1/2)*n)) :
    Real.sqrt Y*(n:ℝ)^p ≤ Y := by
  have hf : Real.exp ((1/2)*n) ≤ Real.sqrt Y := by
    rw [Real.le_sqrt (Real.exp_pos _).le (by positivity),sq,←Real.exp_add,
      show (1/2:ℝ)*n+1/2*n=n by ring]
    have hu := Real.exp_le_exp.mpr (le_mul_of_one_le_right (Nat.cast_nonneg n) log_ten)
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)] at hu
    exact hu.trans (by exact_mod_cast hy)
  exact (mul_le_mul_of_nonneg_left (hs.trans hf) (by positivity)).trans
    (Real.mul_self_sqrt (by positivity)).le

lemma err_limit (n Y T p : ℕ) (ht : 0 < T) (h4 : 4 ∣ n) (hy : 10^n ≤ Y)
    (hs : Real.sqrt Y*(n:ℝ)^p ≤ Y) (hx : (n:ℝ)^p ≤ Real.exp (rate T*n))
    (k : ZMod R) (hk : 1 < 2*(T:ℝ)^2*‖stdAddChar (9*k)-1‖) (y : ℕ) (hl : y ≤ Y) :
    errTerm k (n/4) y*(n:ℝ)^p ≤ 2*Y := by
  unfold errTerm
  rw [add_mul,quarter n h4,two_mul]
  apply add_le_add
  · rw [mul_assoc]
    refine (mul_le_of_le_one_right (by positivity) ?_).trans (by exact_mod_cast hl)
    have h := exp_control n T ht h4 k hk
    exact (mul_le_mul h hx (by positivity) (by positivity)).trans (inv_mul_cancel₀
      (Real.exp_pos _).ne').le
  · exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hy))
      (by positivity)).trans hs
end DecimalPrime
namespace DecimalPrime
open Finset ZMod ArithmeticFunction Chebyshev
variable {R Q : ℕ} [NeZero R] [NeZero Q]

lemma numeric (n U L E S B Y : ℝ) (hn : 1 ≤ n) (hu : 1 ≤ U)
    (hL : 0 ≤ L) (hl : L ≤ 20*n) (he : 0 ≤ E)
    (hs : S ≤ (U+1)*(2*L*E)+(U+1)*L+(U^2+1)*(2*L*E)+B)
    (h1 : E*U^2*n^11 ≤ 2*Y) (h2 : U^2*n^11 ≤ Y) (h3 : B*n^10 ≤ Y) :
    S*n^10 ≤ 400*Y := by
  have h0 : 0 ≤ U := by linarith
  have hn0 : 0 ≤ n := by linarith
  have h4 : U+1 ≤ 2*U^2 := by nlinarith
  have h5 : U^2+1 ≤ 2*U^2 := by nlinarith
  have hY : 0 ≤ Y := by exact le_trans (by positivity) h2
  calc
    _ ≤ (2*U^2*(2*(20*n)*E)+2*U^2*(20*n)+2*U^2*(2*(20*n)*E)+B)*n^10 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine hs.trans ?_
      gcongr
    _ ≤ _ := by linarith only [h1,h2,h3,hY]

lemma log_range (y Y n : ℕ) (hn : 0 < y) (hy : y ≤ Y) (hY : Y ≤ 10^(2*n)) :
    Real.log y ≤ 20*n := by
  have h := Real.log_le_log (by positivity : (0:ℝ) < y)
    (show (y:ℝ) ≤ 10^(2*n) by exact_mod_cast hy.trans hY)
  rw [Real.log_pow] at h
  push_cast at h
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)
  nlinarith [show 0 ≤ (n:ℝ) by positivity]

set_option maxHeartbeats 800000 in
lemma weighted_limit (n Y A T : ℕ) (ht : 0 < T) (hn : 1 ≤ n)
    (h4 : 4 ∣ n) (hy : 10^n ≤ Y) (hY : Y ≤ 10^(2*n))
    (hs : Real.sqrt Y*(n:ℝ)^(2*A+12) ≤ Y) (hx : (n:ℝ)^(2*A+12) ≤ Real.exp (rate T*n))
    (k : ZMod R) (b : ZMod Q) (hk : 1 < 2*(T:ℝ)^2*‖stdAddChar (9*k)-1‖)
    (y : ℕ) (hl : y ≤ Y) (hp : 0 < y)
    (hb : ‖bilinear (muH (n^A)) (logH (n^A)) (wave k b) y‖*(n:ℝ)^10 ≤ Y) :
    ‖weighted vonMangoldt (wave k b) y‖*(n:ℝ)^10 ≤ 400*Y := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1:ℝ) ≤ Real.sqrt Y := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ Y by exact_mod_cast (hp.trans_le hl))
  have h3 : (((n^A:ℕ):ℝ)^2)*(n:ℝ)^11 ≤ (n:ℝ)^(2*A+12) := by
    rw [Nat.cast_pow,←pow_mul,←pow_add]
    exact pow_le_pow_right₀ h1 (by omega)
  have h4' := err_limit n Y T (2*A+12) ht h4 hy hs hx k hk y hl
  have hu : (1:ℝ) ≤ ((n^A:ℕ):ℝ) := by rw [Nat.cast_pow]; exact one_le_pow₀ h1
  refine numeric _ _ _ _ _ _ _ h1 hu (Real.log_nonneg (by exact_mod_cast hp))
    (log_range _ _ _ hp hl hY) (errpos _ _ _) (prime_remainder k b (n/4) y (n^A) hp) ?_ ?_ hb
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h3 (errpos _ _ _)).trans h4'
  · exact h3.trans ((le_mul_of_one_le_left (by positivity) h2).trans hs)

lemma convert_weights (Y n : ℕ) (hn : 1 ≤ n) (D : ℝ)
    (hD : ∀ x, ψ x - θ x ≤ D*Real.sqrt x)
    (hs : Real.sqrt Y*(n:ℝ)^10 ≤ Y)
    (hv : 8*vLog 0*(400+|D|) ≤ (n:ℝ))
    (k : ZMod R) (b : ZMod Q)
    (h : ∀ y ≤ Y, 0 < y → ‖weighted vonMangoldt (wave k b) y‖*(n:ℝ)^10 ≤ 400*Y) :
    8*‖twist Y k b‖*(n:ℝ)^8 ≤ Y := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hB : 0 ≤ (400+|D|)*(Y:ℝ)/(n:ℝ)^10 := by positivity
  have hh : ∀ y ≤ Y, ‖∑ i ∈ range y, (if i.Prime then
      (Real.log (i:ℝ):ℂ)*wave k b i else 0)‖ ≤ (400+|D|)*Y/(n:ℝ)^10 := by
    intro y hy
    cases y with
    | zero => simpa using hB
    | succ l =>
      apply (le_div_iff₀ (by positivity)).mpr
      refine (mul_le_mul_of_nonneg_right (remove_powers _ (wave_one k b) l) (by positivity)).trans ?_
      rw [add_mul,add_mul]
      refine add_le_add (h (l+1) hy (by omega)) ?_
      have hl : (l:ℝ) ≤ Y := by exact_mod_cast (show l ≤ Y by omega)
      have hq := (hD l).trans (mul_le_mul (le_abs_self D)
        (Real.sqrt_le_sqrt hl) (by positivity) (abs_nonneg _))
      refine (mul_le_mul_of_nonneg_right hq (by positivity)).trans ?_
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  have ht : ‖twist Y k b‖ ≤ vLog 0*((400+|D|)*Y/(n:ℝ)^10) := log_remove _ _ _ hh
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)] at ht
  have hw : 8*vLog 0*(400+|D|) ≤ (n:ℝ)^2 := hv.trans (by nlinarith)
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (n:ℝ)^2)).mp
  linarith only [ht,mul_le_mul_of_nonneg_right hw (show 0 ≤ (Y:ℝ) by positivity)]
end DecimalPrime
namespace DecimalPrime
open Finset ZMod ArithmeticFunction Chebyshev OMA.S_oeis_a107740

def BilinearSaving : Prop :=
  ∀ T : ℕ, 0 < T → ∃ A D : ℕ, ∀ d ≥ D, ∀ n R : ℕ, ∀ [_i : NeZero R],
    n=10^d → R=10*n → ∀ k : ZMod R, 1 < 2*(T:ℝ)^2*‖stdAddChar (9*k)-1‖ →
    ∀ b : ZMod (10^(4*d)), ∀ y ≤ 10^(4*d)*10^n,
    ‖bilinear (muH (n^A)) (logH (n^A)) (wave k b) y‖*(n:ℝ)^10 ≤ ((10^(4*d)*10^n:ℕ):ℝ)

set_option maxHeartbeats 1200000 in
theorem from_bilinear (h : BilinearSaving) :
    ¬ (∃ B : ℕ, ∀ p : ℕ, p.Prime → generatorCount p ≤ B) := by
  apply from_fixed
  intro T D hT
  obtain ⟨A,d₀,hb⟩ := h T hT
  obtain ⟨V,hV⟩ := psi_sub_theta_le_mul_sqrt
  obtain ⟨d₁,h₁⟩ := exponential (2*A+12) (1/2) (by norm_num)
  obtain ⟨d₂,h₂⟩ := exponential (2*A+12) (rate T) (by unfold rate;positivity)
  obtain ⟨d₃,h₃⟩ := exists_nat_gt (8*vLog 0*(400+|V|))
  let d := D+d₀+d₁+d₂+d₃+2
  refine ⟨d,by unfold d;omega,?_⟩
  intro n R hr hn hR k hk b
  let Y := 10^(4*d)*10^n
  have hd : 20*d < n := by rw [hn];exact scale d (by unfold d;omega)
  have h4 : 4 ∣ n := by
    rw [hn]
    exact dvd_trans (by decide : 4 ∣ 10^2) (Nat.pow_dvd_pow 10 (by unfold d;omega))
  have hp : 1 ≤ n := by omega
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp
  have hv : 8*vLog 0*(400+|V|) ≤ (n:ℝ) := h₃.le.trans
    (by exact_mod_cast (show d₃ ≤ n by unfold d at hd;omega))
  have hy : 10^n ≤ Y := Nat.le_mul_of_pos_left _ (by positivity)
  have hY : Y ≤ 10^(2*n) := by
    unfold Y;rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs : Real.sqrt Y*(n:ℝ)^(2*A+12) ≤ Y := by
    apply sqrt_limit n Y _ hy
    rw [hn,Nat.cast_pow,Nat.cast_ofNat]
    exact h₁ d (by unfold d;omega)
  have he : (n:ℝ)^(2*A+12) ≤ Real.exp (rate T*n) := by
    rw [hn,Nat.cast_pow,Nat.cast_ofNat]
    exact h₂ d (by unfold d;omega)
  have hs' : Real.sqrt Y*(n:ℝ)^10 ≤ Y := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 (by omega : 10 ≤ 2*A+12)) (by positivity)).trans hs
  have ha := convert_weights Y n hp V hV hs' hv k b (fun y hl hpos =>
    weighted_limit n Y A T hT hp h4 hy hY hs he k b hk y hl hpos
      (hb d (by unfold d;omega) n R hn hR k hk b y hl))
  have eq : (Y:ℝ) = (n:ℝ)^4*((10^n:ℕ):ℝ) := by
    have hq : 10^(4*d) = n^4 := by rw [hn,←pow_mul,mul_comm]
    unfold Y; rw [Nat.cast_mul,hq,Nat.cast_pow n]
  change 8*‖twist Y k b‖*((n^4:ℕ):ℝ) ≤ _
  rw [Nat.cast_pow n]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ)^4)).mp
  rw [eq] at ha
  linarith only [ha]
end DecimalPrime
namespace DecimalPrime
open Finset ZMod AddChar
variable {R P D : ℕ} [NeZero R] [NeZero P] [NeZero D]
noncomputable section

lemma range_mod {A : Type} [AddCommMonoid A] (P : ℕ) [NeZero P] (f : ZMod P → A) :
    ∑ i ∈ range P, f (i:ZMod P) = ∑ a, f a := by
  apply sum_bij' (fun (i : ℕ) _ => (i:ZMod P)) (fun a _ => a.val)
  · exact fun _ _ => mem_univ _
  · exact fun a _ => mem_range.mpr a.val_lt
  · exact fun _ h => val_natCast_of_lt (mem_range.mp h)
  · exact fun a _ => natCast_zmod_val a
  · intros; rfl

lemma range_mod_val {A : Type} [AddCommMonoid A] (P : ℕ) [NeZero P] (f : ℕ → A) :
    ∑ a : ZMod P, f a.val = ∑ i ∈ range P, f i := by
  rw [← range_mod P (fun a => f a.val)]
  exact sum_congr rfl fun _ h => by rw [val_natCast_of_lt (mem_range.mp h)]

lemma char_ratio (g : ℕ) (h : g*D=P) (i : ℕ) :
    stdAddChar ((g:ZMod P)*(i:ZMod P)) = stdAddChar (i:ZMod D) := by
  have e {S : ℕ} [NeZero S] (n : ℕ) :
      stdAddChar (n:ZMod S) = Complex.exp (2*Real.pi*Complex.I*(n:ℂ)/S) := by
    simpa only [Int.cast_natCast] using stdAddChar_coe (N:=S) (n:ℤ)
  rw [←Nat.cast_mul,e,e,Nat.cast_mul]
  have hp : (P:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have he : (g:ℂ)*D = P := by exact_mod_cast h
  congr 1
  field_simp
  rw [←he]
  ring

lemma lattice_orthogonal (g : ℕ) (h : g*D=P) (B : ℕ) (hB : B ≤ D)
    (k : ZMod R) (a : ZMod P) :
    ∑ i ∈ range D, ‖∑ j ∈ range B, wave k (a+(g:ZMod P)*(i:ZMod P)) j‖^2 =
      (D:ℝ)*B := by
  let f := fun j : ZMod D => if j.val < B then wave k a j.val else 0
  have he (i : ℕ) : ∑ j ∈ range B, wave k (a+(g:ZMod P)*(i:ZMod P)) j = dft f (-(i:ZMod D)) := by
    rw [dft_apply,← range_mod D (fun j => stdAddChar (-(j * -(i:ZMod D))) • f j)]
    have hh : range B = (range D).filter (fun j => j<B) := by ext j;simp;omega
    rw [hh,sum_filter]
    apply sum_congr rfl
    intro j hj
    simp only [f,val_natCast_of_lt (mem_range.mp hj),smul_eq_mul,mul_neg,neg_neg]
    split
    · unfold wave
      rw [mul_add,map_add_eq_mul,mul_comm (j:ZMod D),←Nat.cast_mul (α:=ZMod D),
        ←char_ratio g h (i*j),Nat.cast_mul]
      ring_nf
    · simp
  simp_rw [he]
  rw [range_mod D (fun i => ‖dft f (-i)‖^2),
    show ∑ i, ‖dft f (-i)‖^2 = ∑ i, ‖dft f i‖^2 from
      Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl), parsevalF]
  congr 1
  rw [←range_mod D (fun a => ‖f a‖^2)]
  calc
    _ = ∑ i ∈ range D, if i<B then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro i hi
      simp only [f,val_natCast_of_lt (mem_range.mp hi)]
      split <;> simp [wave_one]
    _ = _ := by
      rw [←sum_filter,show (range D).filter (fun j => j<B) = range B from by ext j;simp;omega]
      simp
end
end DecimalPrime
namespace DecimalPrime
open Finset ZMod AddChar
variable {R P D : ℕ} [NeZero R] [NeZero P] [NeZero D]

lemma complete_multiple (k : ZMod R) (b : ZMod P) (j M : ℕ) (hm : 10^(2*j) ∣ M) :
    ‖∑ i ∈ range M, wave k b i‖ ≤ (M:ℝ) * Real.exp (-(dist9 k)^2/225 * j) := by
  obtain ⟨a,rfl⟩ := hm
  rw [complete_split,norm_mul]
  have hu : ‖∑ i ∈ range a, wave k ((10:ZMod P)^(2*j)*b) i‖ ≤ (a:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [wave_one]
  refine (mul_le_mul hu (all_pairs k b j) (norm_nonneg _) (by positivity)).trans ?_
  push_cast
  exact le_of_eq (by ring)

lemma sparse_bound (g : ℕ) (h : g*D=P) (l M j : ℕ) (hp : 10^l*M=P)
    (hl : 10^l ≤ D) (hu : D ≤ 10*10^l) (hm : 10^(2*j) ∣ M)
    (k : ZMod R) (a : ZMod P) :
    ∑ i ∈ range D, ‖∑ t ∈ range P, wave k (a+(g:ZMod P)*(i:ZMod P)) t‖^2 ≤
      10*(P:ℝ)^2 * Real.exp (-(dist9 k)^2/225 * j)^2 := by
  let C := (M:ℝ) * Real.exp (-(dist9 k)^2/225 * j)
  have e (b : ZMod P) : ‖∑ t ∈ range P, wave k b t‖^2 ≤
      C^2 * ‖∑ t ∈ range (10^l), wave k b t‖^2 := by
    conv_lhs => rw [←congrArg range hp,complete_split,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (complete_multiple k _ j M hm) 2) (sq_nonneg _)
  refine (sum_le_sum (s:=range D) (fun i _ => e (a+(g:ZMod P)*(i:ZMod P)))).trans ?_
  rw [←mul_sum,lattice_orthogonal g h _ hl,←hp]
  push_cast
  have hv : (D:ℝ) ≤ 10*10^l := by exact_mod_cast hu
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (10:ℝ)^l))
    (sq_nonneg C)).trans ?_
  unfold C
  exact le_of_eq (by ring)
end DecimalPrime
namespace DecimalPrime
open Finset ZMod AddChar
variable {R P : ℕ} [NeZero R] [NeZero P]

lemma short_geom (k : ZMod R) (b : ZMod P) (h : 1 ≤ ‖wave k b 1-1‖) :
    ‖∑ i ∈ range 10, wave k b i‖ ≤ 2 := by
  have e : ∑ i ∈ range 10, wave k b i = ∑ i ∈ range 10, (wave k b 1)^i := by
    apply sum_congr rfl
    intro i hi
    have hs : s i = i := by simpa [s] using digit i 0 (mem_range.mp hi)
    unfold wave digitPhase
    rw [hs,show s 1=1 by decide,Nat.cast_one,Nat.cast_one,one_mul,one_mul,
      mul_pow,←map_nsmul_eq_pow,←map_nsmul_eq_pow,nsmul_eq_mul,nsmul_eq_mul,mul_neg]
  rw [e]
  refine (le_mul_of_one_le_right (norm_nonneg _) h).trans ?_
  rw [←norm_mul,geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,wave_one,norm_one]
  norm_num

lemma opposite (g : ℕ) (h : g*10=P) (k : ZMod R) (a : ZMod P) :
    ∃ i ∈ range 10, ‖∑ t ∈ range 10, wave k (a+(g:ZMod P)*(i:ZMod P)) t‖ ≤ 2 := by
  have e : stdAddChar ((g:ZMod P)*(↑(5:ℕ):ZMod P)) = -1 := by
    rw [char_ratio g h]
    have he := stdAddChar_coe (N:=10) (5:ℤ)
    norm_num at he ⊢
    rw [he,←Complex.exp_pi_mul_I]
    congr 1
    ring
  have eq : wave k (a+(g:ZMod P)*(↑(5:ℕ):ZMod P)) 1 = -wave k a 1 := by
    simp only [wave,Nat.cast_one,one_mul,map_add_eq_mul,e]
    ring
  by_cases hh : 1 ≤ ‖wave k a 1-1‖
  · refine ⟨0,by decide,?_⟩
    simpa using short_geom k a hh
  refine ⟨5,by decide,short_geom _ _ ?_⟩
  rw [eq]
  have hu := norm_add_le (wave k a 1-1) (-wave k a 1-1)
  rw [show wave k a 1-1+(-wave k a 1-1) = -(2:ℂ) by ring,norm_neg] at hu
  norm_num at hu
  linarith

lemma ten_l1 (g : ℕ) (h : g*10=P) (k : ZMod R) (a : ZMod P) :
    ∑ i ∈ range 10, ‖∑ t ∈ range 10, wave k (a+(g:ZMod P)*(i:ZMod P)) t‖ ≤ 63/2 := by
  let u := fun i : ℕ => ‖∑ t ∈ range 10, wave k (a+(g:ZMod P)*(i:ZMod P)) t‖
  obtain ⟨i,hi,hu⟩ := opposite g h k a
  change u i ≤ 2 at hu
  have hs : ∑ j ∈ range 10, u j ^ 2 = 100 := by
    unfold u;rw [lattice_orthogonal g h 10 le_rfl];norm_num
  have hh := single_le_sum (f:=fun j => (u j-16/5)^2) (fun _ _ => sq_nonneg _) hi
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,hs,sum_const,card_range,nsmul_eq_mul,
    ←sum_mul,←mul_sum] at hh
  change ∑ j ∈ range 10, u j ≤ 63/2
  norm_num at hh
  nlinarith
end DecimalPrime
namespace DecimalPrime
open Finset ZMod AddChar
variable {R P G : ℕ} [NeZero R] [NeZero P] [NeZero G]
lemma split_real (f : ℕ → ℝ) (D M : ℕ) :
    ∑ i ∈ range (D*M), f i = ∑ a ∈ range M, ∑ r ∈ range D, f (D*a+r) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

lemma up_wave (h : G*10=P) (k : ZMod R) (i a j : ℕ) :
    wave k ((10:ZMod P)^1*((a:ZMod P)+(G:ZMod P)*(j:ZMod P))) i =
      wave k (a:ZMod G) i := by
  have e := char_ratio 10 (D:=G) (P:=P) (by rw [mul_comm];exact h) (i*a)
  have eg : (10:ZMod P)*(G:ZMod P) = 0 := by
    rw [mul_comm,←show (G:ZMod P)*(↑(10:ℕ):ZMod P) = (G:ZMod P)*10 by norm_num,
      ←Nat.cast_mul,h,natCast_self]
  unfold wave
  rw [pow_one,mul_add,←mul_assoc,eg,zero_mul,add_zero,mul_left_comm]
  push_cast at e
  rw [e]

noncomputable def mass (k : ZMod R) (P : ℕ) [NeZero P] :=
  ∑ i ∈ range P, ‖∑ j ∈ range P, wave k (i:ZMod P) j‖

lemma mass_step (h : G*10=P) (k : ZMod R) : mass k P ≤ 63/2 * mass k G := by
  unfold mass
  conv_lhs => arg 1; rw [←h]
  rw [split_real,sum_comm,mul_sum]
  apply sum_le_sum
  intro a _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ten_l1 G h k (a:ZMod P)) (norm_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [add_comm (G*j),Nat.cast_add,Nat.cast_mul]
  have he : 10^1*G=P := by rw [pow_one,mul_comm,h]
  conv_lhs => rw [←congrArg range he,complete_split,norm_mul]
  simp_rw [up_wave h]
  rw [pow_one,mul_comm]

lemma mass_bound (p : ℕ) (k : ZMod R) : mass k (10^p) ≤ (63/2)^p := by
  induction p with
  | zero => simp [mass,wave_zero]
  | succ p ih =>
    refine (mass_step (G:=10^p) (pow_succ 10 p).symm k).trans ?_
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left ih (by norm_num)
end DecimalPrime
namespace DecimalPrime
open Finset ZMod
variable {R P : ℕ} [NeZero R] [NeZero P]
lemma lattice_cover (g : ℕ) (hg : g ∣ P) (a x : ZMod P) (hx : g ∣ (x-a).val) :
    x ∈ (range (P/g)).image (fun i : ℕ => a+(g:ZMod P)*(i:ZMod P)) := by
  obtain ⟨i,hi⟩ := hx
  refine mem_image.mpr ⟨i,mem_range.mpr ?_,?_⟩
  · have h := (x-a).val_lt
    rw [hi] at h
    exact lt_of_mul_lt_mul_left (h.trans_eq (Nat.mul_div_cancel' hg).symm) (Nat.zero_le _)
  · rw [←Nat.cast_mul,←hi,natCast_zmod_val,add_sub_cancel]

lemma lattice_sum (g : ℕ) (hg : g ∣ P) (a : ZMod P) (S : Finset (ZMod P))
    (hs : ∀ x ∈ S, g ∣ (x-a).val) (f : ZMod P → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ S, f x ≤ ∑ i ∈ range (P/g), f (a+(g:ZMod P)*(i:ZMod P)) := by
  refine (sum_le_sum_of_subset_of_nonneg (fun x h => lattice_cover g hg a x (hs x h))
    (fun i _ _ => hf i)).trans ?_
  exact sum_image_le_of_nonneg (fun i _ => hf _)

lemma cancel_mod (g r x : ℕ) (hg : 0 < g) (h : g ∣ r*x) : g / g.gcd r ∣ x := by
  have he : r*x ≡ r*0 [MOD g] := by simp [Nat.ModEq,Nat.mod_eq_zero_of_dvd h]
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using he.cancel_left_div_gcd hg)

lemma fibre_card (d v : ZMod P) :
    #{t : ZMod P | d*t=v} ≤ P.gcd d.val := by
  let g := P.gcd d.val
  have hg := Nat.gcd_dvd_left P d.val
  by_cases h : ∃ t, d*t=v
  · obtain ⟨a,ha⟩ := h
    have hs : (univ.filter (fun t => d*t=v)) ⊆
        (range (P/(P/g))).image (fun i : ℕ => a+((P/g:ℕ):ZMod P)*(i:ZMod P)) := by
      intro x hx
      apply lattice_cover (P/g) (Nat.div_dvd_of_dvd hg)
      apply cancel_mod _ _ _ (NeZero.pos P)
      rw [←natCast_eq_zero_iff,Nat.cast_mul,natCast_zmod_val,natCast_zmod_val,
        mul_sub,(mem_filter.mp hx).2,ha,sub_self]
    refine (card_le_card hs).trans (card_image_le.trans ?_)
    rw [card_range,Nat.div_div_self hg (NeZero.ne P)]
  · simp [show ∀ t, d*t ≠ v from not_exists.mp h]
end DecimalPrime
namespace DecimalPrime
open Finset ZMod
variable {R P : ℕ} [NeZero R] [NeZero P]
noncomputable def mag (k : ZMod R) (x : ZMod P) := ‖∑ t ∈ range P, wave k x t‖
noncomputable def budget (k : ZMod R) (P j : ℕ) :=
  10*(P:ℝ)^2 * Real.exp (-(dist9 k)^2/225 * j)^2

lemma concentration (p : ℕ) (hp : P=10^p) (g j : ℕ) (hg : g ∣ P) (hj : 10^(2*j) ≤ g)
    (k : ZMod R) (S : Finset (ZMod P)) (a d : ZMod P) (hs : ∀ x ∈ S, g ∣ (x-a).val) :
    ∑ x ∈ S, mag k (x-d)^2 ≤ budget k P j := by
  let D := P/g
  have hd : g*D=P := Nat.mul_div_cancel' hg
  have hD : D ≠ 0 := by intro h;rw [h,mul_zero] at hd;exact NeZero.ne P hd.symm
  let _ : NeZero D := ⟨hD⟩
  let l := Nat.log 10 D
  have hl : 10^l ≤ D := Nat.pow_log_le_self 10 hD
  have hu : D ≤ 10*10^l := by rw [←pow_succ'];exact (Nat.lt_pow_succ_log_self (by decide) D).le
  have hh : 10^(2*j+l) ≤ 10^p := by
    rw [pow_add,←hp,←hd]
    exact Nat.mul_le_mul hj hl
  have he : 2*j+l ≤ p := (Nat.le_log_of_pow_le (by decide) hh).trans_eq (Nat.log_pow (by decide) p)
  have hm : 10^l*10^(p-l)=P := by rw [←pow_add,Nat.add_sub_of_le (by omega),hp]
  refine (lattice_sum g hg a S hs (fun x => mag k (x-d)^2) (fun _ => sq_nonneg _)).trans ?_
  simp_rw [add_sub_right_comm a _ d]
  exact sparse_bound g hd l _ j hm hl hu (Nat.pow_dvd_pow 10 (by omega)) k (a-d)

lemma fibre_congr (r g : ℕ) (hg : 0 < g) (hgP : g ∣ P) (d v x a : ZMod P)
    (hd : g ∣ d.val) (hx : ∃ t, d*t=v-(r:ZMod P)*x) (ha : ∃ t, d*t=v-(r:ZMod P)*a) :
    g/g.gcd r ∣ (x-a).val := by
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := ha
  apply cancel_mod _ _ _ hg
  have he : (r:ZMod P)*(x-a) = d*(t-s) := by rw [mul_sub d,ht,hs];ring
  have hm : r*(x-a).val ≡ d.val*(t-s).val [MOD P] := by
    rw [←natCast_eq_natCast_iff]
    simpa using he
  have h := hm.of_dvd hgP
  exact Nat.dvd_of_mod_eq_zero (Eq.trans h (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _)))

lemma large_fibre (p : ℕ) (hp : P=10^p) (r j : ℕ) (k : ZMod R) (d v : ZMod P)
    (hr : 0 < r) (hj : 10^(2*j)*r ≤ P.gcd d.val) :
    ∑ x : ZMod P, mag k x * mag k (x-d) * (#{t : ZMod P | d*t=v-(r:ZMod P)*x}:ℝ) ≤
      budget k P j * (P.gcd d.val:ℝ) := by
  classical
  let g := P.gcd d.val
  let S := univ.filter (fun x : ZMod P => ∃ t, d*t=v-(r:ZMod P)*x)
  have hg : g ∣ P := Nat.gcd_dvd_left _ _
  have hpos := Nat.pos_of_dvd_of_pos hg (NeZero.pos P)
  have hc : 10^(2*j) ≤ g/g.gcd r :=
    (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_right g hr)).mpr
      ((Nat.mul_le_mul_left _ (Nat.le_of_dvd hr (Nat.gcd_dvd_right g r))).trans hj)
  have h0 : 0 ≤ budget k P j := by unfold budget;positivity
  rw [←sum_subset (subset_univ S) (by
    intro x _ hx
    have he : ∀ t, d*t ≠ v-(r:ZMod P)*x := by simpa [S] using hx
    simp [he])]
  rcases S.eq_empty_or_nonempty with h|⟨a,ha⟩
  · rw [h,sum_empty];positivity
  have hs (x) (hx : x ∈ S) := fibre_congr r g hpos hg d v x a (Nat.gcd_dvd_right _ _)
    (mem_filter.mp hx).2 (mem_filter.mp ha).2
  have hb := concentration p hp _ j (dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left g r)) hg)
    hc k S a
  have h1 := hb 0 hs
  simp only [sub_zero] at h1
  refine le_trans (b:=∑ x ∈ S, (mag k x^2+mag k (x-d)^2)/2*(g:ℝ)) ?_ ?_
  · apply sum_le_sum
    intro x _
    exact mul_le_mul (by nlinarith [sq_nonneg (mag k x-mag k (x-d))])
      (by exact_mod_cast fibre_card d (v-(r:ZMod P)*x)) (by positivity) (by positivity)
  · rw [←sum_mul,←sum_div,sum_add_distrib]
    exact mul_le_mul_of_nonneg_right (by linarith [hb d hs]) (by positivity)
end DecimalPrime
namespace DecimalPrime
open Finset ZMod
variable {R P : ℕ} [NeZero R] [NeZero P]

lemma count_ten (p : ℕ) : (10^p:ℕ).divisors.card = (p+1)^2 := by
  by_cases h : p=0
  · simp [h]
  rw [Nat.card_divisors (by positivity),Nat.primeFactors_pow 10 h,
    show Nat.primeFactors 10 = {2,5} by rw [show 10=2*5 by decide,Nat.primeFactors_mul (by decide) (by decide),Nat.prime_two.primeFactors,(by decide : Nat.Prime 5).primeFactors];rfl,Nat.factorization_pow]
  rw [show Nat.factorization 10 = Finsupp.single 2 1 + Finsupp.single 5 1 by
    rw [←Nat.prime_two.factorization,←(by decide : Nat.Prime 5).factorization,
      ←Nat.factorization_mul (by decide) (by decide)]]
  norm_num [Finsupp.single_apply,sq]

lemma total_gcd (p : ℕ) (hp : P=10^p) :
    ∑ d : ZMod P, (P.gcd d.val:ℝ) ≤ ((p:ℝ)+1)^2*P := by
  have hmap (d : ZMod P) (_ : d ∈ univ) : P.gcd d.val ∈ P.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,NeZero.ne _⟩
  rw [←sum_fiberwise_of_maps_to hmap]
  refine le_trans (b:=∑ _ ∈ P.divisors, (P:ℝ)) ?_ ?_
  · apply sum_le_sum
    intro g hg
    have hd := (Nat.mem_divisors.mp hg).1
    let S := univ.filter (fun d : ZMod P => P.gcd d.val=g)
    have he (x) (hx : x ∈ S) : g ∣ (x-(0:ZMod P)).val := by
      rw [sub_zero,←(mem_filter.mp hx).2]
      exact Nat.gcd_dvd_right _ _
    refine le_trans (b:=∑ _ ∈ S, (g:ℝ)) ?_ ?_
    · exact le_of_eq (sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2])
    · refine (lattice_sum g hd 0 S he (fun _ => g) (by intros;positivity)).trans ?_
      rw [sum_const,card_range,nsmul_eq_mul]
      exact_mod_cast (Nat.div_mul_cancel hd).le
  · rw [sum_const,nsmul_eq_mul,hp,count_ten];push_cast;exact le_rfl

lemma mag_total (p : ℕ) (hp : P=10^p) (k : ZMod R) :
    ∑ x : ZMod P, mag k x ≤ (63/2)^p := by
  subst P
  rw [←range_mod]
  exact mass_bound p k

noncomputable def cost (p P r j : ℕ) (k : ZMod R) :=
  ((63:ℝ)/2)^(2*p)*(10^(2*j)*r) + budget k P j * (((p:ℝ)+1)^2*P)

lemma collide (p : ℕ) (hp : P=10^p) (r j : ℕ) (hr : 0 < r) (k : ZMod R) (v : ZMod P) :
    ∑ d : ZMod P, ∑ x : ZMod P, mag k x * mag k (x-d) *
      (#{t : ZMod P | d*t=v-(r:ZMod P)*x}:ℝ) ≤ cost p P r j k := by
  have hb : 0 ≤ budget k P j := by unfold budget;positivity
  have hn (x : ZMod P) : 0 ≤ mag k x := norm_nonneg _
  let C := 10^(2*j)*r
  refine le_trans (b:=∑ d : ZMod P, ((∑ x : ZMod P, mag k x * mag k (x-d)) * (C:ℝ) +
    budget k P j * (P.gcd d.val:ℝ))) ?_ ?_
  · apply sum_le_sum
    intro d _
    by_cases h : C ≤ P.gcd d.val
    · exact (large_fibre p hp r j k d v hr h).trans (le_add_of_nonneg_left
        (mul_nonneg (sum_nonneg fun x _ => mul_nonneg (hn _) (hn _)) (by positivity)))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [sum_mul]
    apply sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (fibre_card d _).trans (le_of_not_ge h))
      (mul_nonneg (hn _) (hn _))
  rw [sum_add_distrib,←sum_mul,←mul_sum,sum_comm]
  unfold cost
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (total_gcd p hp) hb)
  have e (x : ZMod P) : ∑ d : ZMod P, mag k (x-d) = ∑ d : ZMod P, mag k d :=
    Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)
  simp_rw [←mul_sum,e]
  rw [←sum_mul,←sq,mul_comm 2 p,pow_mul]
  unfold C
  push_cast
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg (fun x _ => hn x)) (mag_total p hp k) 2) (by positivity)
end DecimalPrime
namespace DecimalPrime
open Finset ZMod AddChar
variable {P : ℕ} [NeZero P]
noncomputable def kern (z : ZMod P) := (P:ℝ)*(1/(z.val+1:ℝ)+1/((-z).val+1:ℝ))

lemma harm (p : ℕ) : ∑ i ∈ range (10^p), 1/((i:ℝ)+1) ≤ 1+9*(p:ℝ) := by
  induction p with
  | zero => simp
  | succ p ih =>
    let M := 10^p
    rw [show 10^(p+1)=M+9*M by unfold M;rw [pow_succ];ring,sum_range_add]
    have hm : (0:ℝ) < M := by unfold M;positivity
    have hh : ∑ i ∈ range (9*M), 1/(((M+i:ℕ):ℝ)+1) ≤ 9 := by
      refine le_trans (b:=∑ _ ∈ range (9*M), 1/(M:ℝ)) ?_ ?_
      · apply sum_le_sum
        intro i _
        exact one_div_le_one_div_of_le hm (by push_cast;linarith [(Nat.cast_nonneg (α:=ℝ) i)])
      rw [sum_const,card_range,nsmul_eq_mul]
      push_cast
      field_simp
      exact le_rfl
    rw [Nat.cast_succ]
    unfold M at *
    linarith

lemma kern_total (p : ℕ) (hp : P=10^p) :
    ∑ z : ZMod P, kern z ≤ (P:ℝ)*(2*(1+9*(p:ℝ))) := by
  let f (z : ZMod P) := 1/((z.val:ℝ)+1)
  have he : ∑ z, f (-z) = ∑ z, f z := Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  have hs : ∑ z, f z ≤ 1+9*(p:ℝ) := by
    unfold f
    rw [range_mod_val P (fun i => 1/((i:ℝ)+1)),hp]
    exact harm p
  unfold kern
  rw [←mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∑ z, f z) + ∑ z, f (-z) ≤ _
  rw [he,two_mul]
  exact add_le_add hs hs

lemma sum_chord (z : ZMod P) (M N : ℕ) :
    ‖∑ m ∈ Ico M N, stdAddChar ((m:ZMod P)*z)‖*‖stdAddChar z-1‖ ≤ 2 := by
  rw [sum_Ico_eq_sum_range]
  simp_rw [Nat.cast_add,add_mul,map_add_eq_mul,←nsmul_eq_mul,map_nsmul_eq_pow]
  rw [←mul_sum,norm_mul,norm_pow,show ‖stdAddChar z‖ = 1 by simp,one_pow,one_mul,
    ←norm_mul,geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  simp;norm_num

lemma kern_bound (z : ZMod P) (M N : ℕ) (hn : N-M ≤ P) :
    ‖∑ m ∈ Ico M N, stdAddChar ((m:ZMod P)*z)‖ ≤ kern z := by
  let L := ‖∑ m ∈ Ico M N, stdAddChar ((m:ZMod P)*z)‖
  have hl : 0 ≤ L := norm_nonneg _
  have hP : (0:ℝ) < P := by exact_mod_cast NeZero.pos P
  have aux (y : ZMod P) (hy : y.val ≤ (-y).val) (he : ‖stdAddChar y-1‖ = ‖stdAddChar z-1‖) :
      L ≤ (P:ℝ)*(1/((y.val:ℝ)+1)) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    by_cases h : y.val = 0
    · rw [h,Nat.cast_zero,zero_add,mul_one]
      refine (norm_sum_le _ _).trans ?_
      simpa using (show ((N-M:ℕ):ℝ) ≤ P by exact_mod_cast hn)
    have hc := chord y hy
    rw [he,←mul_div_assoc,div_le_iff₀ hP] at hc
    have h1 : (1:ℝ) ≤ y.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have h2 : L*‖stdAddChar z-1‖ ≤ 2 := sum_chord z M N
    linarith only [mul_le_mul_of_nonneg_left hc hl,mul_le_mul_of_nonneg_right h2 hP.le,
      mul_le_mul_of_nonneg_left h1 hl]
  unfold kern
  rw [mul_add]
  rcases le_total z.val (-z).val with h|h
  · exact (aux z h rfl).trans (le_add_of_nonneg_right (by positivity))
  · refine (aux (-z) (by rwa [neg_neg]) ?_).trans (le_add_of_nonneg_left (by positivity))
    rw [map_neg_eq_conj,←map_one (starRingEnd ℂ),←map_sub,Complex.norm_conj,map_one]
end DecimalPrime
namespace DecimalPrime
open Finset ZMod AddChar
variable {R P : ℕ} [NeZero R] [NeZero P]
noncomputable section
def lowWave (k : ZMod R) (b : ZMod P) (i : ℕ) :=
  digitPhase k (i%P) * stdAddChar ((i:ZMod P)*b)
def spec (k : ZMod R) (x : ZMod P) :=
  dft (fun y : ZMod P => digitPhase k y.val) (-x)
lemma spec_norm (k : ZMod R) (x : ZMod P) : ‖spec k x‖ = mag k x := by
  unfold spec mag
  rw [dft_apply,←range_mod P (fun y => stdAddChar (-(y * -x)) • digitPhase k y.val)]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [val_natCast_of_lt (mem_range.mp hi),mul_neg,neg_neg,smul_eq_mul,wave,mul_comm]

lemma spec_inv (k : ZMod R) (b : ZMod P) (i : ℕ) :
    (P:ℂ)*lowWave k b i =
    ∑ x : ZMod P, spec k x * stdAddChar ((i:ZMod P)*(b-x)) := by
  unfold lowWave
  rw [←mul_assoc,←val_natCast P i,←inversion (fun y : ZMod P => digitPhase k y.val) (i:ZMod P),
    sum_mul]
  symm
  apply Fintype.sum_equiv (Equiv.neg _)
  intro x
  simp only [spec,Equiv.neg_apply,sub_eq_add_neg, mul_add,map_add_eq_mul,mul_neg]
  ring

def pairCorr (w : ℕ → ℂ) (r t m : ℕ) :=
  (starRingEnd ℂ) (w (m*(t+r))) * w (m*t)

lemma spec_corr (k : ZMod R) (b : ZMod P) (r t m : ℕ) :
    (P:ℂ)^2*pairCorr (lowWave k b) r t m =
      ∑ x : ZMod P, ∑ y : ZMod P, ((starRingEnd ℂ) (spec k x)*spec k y) *
        stdAddChar ((m:ZMod P)*((x-y)*(t:ZMod P)+(r:ZMod P)*x-(r:ZMod P)*b)) := by
  rw [pairCorr,sq,mul_mul_mul_comm,←map_natCast (starRingEnd ℂ) P,←map_mul,map_natCast]
  rw [spec_inv,spec_inv,map_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [map_mul,←map_neg_eq_conj,mul_mul_mul_comm,←map_add_eq_mul]
  push_cast
  congr 2
  ring

def envelope (k : ZMod R) (b : ZMod P) (r : ℕ) (t : ZMod P) :=
  ∑ d : ZMod P, ∑ x : ZMod P, mag k x * mag k (x-d) *
    kern (d*t+(r:ZMod P)*x-(r:ZMod P)*b)

lemma env_nonneg (k : ZMod R) (b : ZMod P) (r : ℕ) (t : ZMod P) :
    0 ≤ envelope k b r t := by
  unfold envelope mag kern
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

lemma spec_bound (k : ZMod R) (b : ZMod P) (r t M N : ℕ) (hn : N-M ≤ P) :
    (P:ℝ)^2 * ‖∑ m ∈ Ico M N, pairCorr (lowWave k b) r t m‖ ≤ envelope k b r t := by
  rw [←show ‖(P:ℂ)^2‖ = (P:ℝ)^2 by simp,←norm_mul,mul_sum]
  simp_rw [spec_corr]
  rw [sum_comm,envelope,sum_comm (s:=univ) (t:=univ)]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro x _
  rw [sum_comm,←Equiv.sum_comp (Equiv.subLeft x) (fun d : ZMod P =>
    mag k x*mag k (x-d)*kern (d*(t:ZMod P)+(r:ZMod P)*x-(r:ZMod P)*b))]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro y _
  rw [←mul_sum,norm_mul,norm_mul,Complex.norm_conj,spec_norm,spec_norm,Equiv.subLeft_apply,
    sub_sub_cancel]
  exact mul_le_mul_of_nonneg_left (kern_bound _ _ _ hn) (by unfold mag; positivity)
end
end DecimalPrime
namespace DecimalPrime
open Finset ZMod
variable {R P : ℕ} [NeZero R] [NeZero P]

lemma env_total (p : ℕ) (hp : P=10^p) (r j : ℕ) (hr : 0 < r) (k : ZMod R) (b : ZMod P) :
    ∑ t : ZMod P, envelope k b r t ≤ cost p P r j k * ((P:ℝ)*(2*(1+9*(p:ℝ)))) := by
  have he (d x : ZMod P) :
      ∑ t : ZMod P, kern (d*t+(r:ZMod P)*x-(r:ZMod P)*b) =
      ∑ v : ZMod P, (#{t : ZMod P | d*t=v-(r:ZMod P)*x}:ℝ)*kern (v-(r:ZMod P)*b) := by
    rw [←sum_fiberwise_of_maps_to (fun t _ => mem_univ (d*t+(r:ZMod P)*x))]
    apply sum_congr rfl
    intro v _
    simp_rw [←eq_sub_iff_add_eq]
    rw [←nsmul_eq_mul (α:=ℝ),←sum_const]
    apply sum_congr rfl
    intro t ht
    rw [(mem_filter.mp ht).2,sub_add_cancel]
  have h3 {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (f : I → J → K → ℝ) :
      ∑ i, ∑ j, ∑ l, f i j l = ∑ l, ∑ i, ∑ j, f i j l := by
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun l i => ∑ j, f i j l)]
    exact sum_congr rfl (fun _ _ => sum_comm)
  unfold envelope
  have h4 {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (f : I → J → K → ℝ) :
      ∑ i, ∑ j, ∑ l, f i j l = ∑ j, ∑ l, ∑ i, f i j l := (h3 (fun j l i => f i j l)).symm
  rw [h4]
  simp_rw [←mul_sum,he,mul_sum,←mul_assoc]
  rw [h3]
  have hc : 0 ≤ cost p P r j k := by unfold cost budget;positivity
  refine le_trans (b:=∑ v : ZMod P, cost p P r j k * kern (v-(r:ZMod P)*b)) ?_ ?_
  · apply sum_le_sum
    intro v _
    simp_rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (collide p hp r j hr k v) (by unfold kern;positivity)
  · rw [←mul_sum,show ∑ v, kern (v-(r:ZMod P)*b) = ∑ v : ZMod P, kern v from
      Fintype.sum_equiv (Equiv.subRight _) _ _ (fun _ => rfl)]
    exact (mul_le_mul_of_nonneg_left (kern_total p hp) hc).trans (le_of_eq (by ring))

lemma cover_period (f : ZMod P → ℝ) (hf : ∀ x, 0 ≤ f x) (N : ℕ) :
    ∑ i ∈ range N, f (i:ZMod P) ≤ ((N/P:ℕ)+1:ℝ) * ∑ t, f t := by
  have h : N ≤ P*(N/P+1) := by
    rw [Nat.mul_succ]
    have := Nat.div_add_mod N P
    have := Nat.mod_lt N (NeZero.pos P)
    omega
  refine (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => hf _)).trans ?_
  rw [split_real]
  simp only [Nat.cast_add,Nat.cast_mul,natCast_self,zero_mul,zero_add,range_mod,sum_const,
    card_range,nsmul_eq_mul,Nat.cast_one,le_refl]
end DecimalPrime
namespace DecimalPrime
open Finset ZMod AddChar
variable {R P Q : ℕ} [NeZero R] [NeZero P] [NeZero Q]
noncomputable section

lemma extend_wave (hd : Q ∣ P) (k : ZMod R) (b : ZMod Q) :
    ∃ c : ZMod P, wave k b = wave k c := by
  obtain ⟨g,hg⟩ := hd
  have he := char_ratio g (D:=Q) (P:=P) (by rw [mul_comm,hg]) b.val
  rw [natCast_zmod_val] at he
  refine ⟨(g:ZMod P)*(b.val:ZMod P),?_⟩
  funext t
  unfold wave
  rw [←nsmul_eq_mul,←nsmul_eq_mul,map_nsmul_eq_pow,map_nsmul_eq_pow,he]

lemma split_low (p : ℕ) (hp : P=10^p) (k : ZMod R) (b : ZMod P) (i : ℕ) :
    wave k b i = digitPhase k (i/P) * lowWave k b i := by
  have he : s i = s (i/P)+s (i%P) := by
    have h := block p (i%P) (i/P) (hp ▸ Nat.mod_lt i (NeZero.pos P))
    rwa [←hp,Nat.div_add_mod] at h
  unfold wave lowWave digitPhase
  rw [he,Nat.cast_add,add_mul,neg_add,map_add_eq_mul,mul_assoc]

def jump (P r t m : ℕ) : ℝ := ((m*(t+r)/P:ℕ):ℝ)-((m*t/P:ℕ):ℝ)
lemma jump_pos (P r t m : ℕ) : 0 ≤ jump P r t m := by
  apply sub_nonneg.mpr
  exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul_left m (Nat.le_add_right t r)) (c:=P)

lemma carry_err (p : ℕ) (hp : P=10^p) (k : ZMod R) (b : ZMod P) (r t m : ℕ) :
    ‖pairCorr (wave k b) r t m - pairCorr (lowWave k b) r t m‖ ≤ 2*jump P r t m := by
  by_cases he : m*(t+r)/P = m*t/P
  · have hu : (starRingEnd ℂ) (digitPhase k (m*t/P))*digitPhase k (m*t/P) = 1 := by
      unfold digitPhase
      rw [←map_neg_eq_conj,←map_add_eq_mul,neg_add_cancel,map_zero_eq_one]
    unfold pairCorr
    rw [split_low p hp,split_low p hp,he,map_mul,mul_mul_mul_comm,hu,one_mul,sub_self,norm_zero]
    exact mul_nonneg (by norm_num) (jump_pos _ _ _ _)
  have h : m*t/P+1 ≤ m*(t+r)/P := by
    have := Nat.div_le_div_right (Nat.mul_le_mul_left m (Nat.le_add_right t r)) (c:=P)
    omega
  have hh : 1 ≤ jump P r t m := by unfold jump;rw [le_sub_iff_add_le',←Nat.cast_add_one];exact_mod_cast h
  refine (norm_sub_le _ _).trans ?_
  simp only [pairCorr,norm_mul,Complex.norm_conj,wave_one,lowWave,digitPhase]
  simp
  linarith

lemma jump_sum (P M N r : ℕ) (_hr : r ≤ N) :
    ∑ t ∈ range N, ∑ m ∈ range M, jump P r t m ≤
    (M:ℝ)*(r*((M*(N+r)/P:ℕ):ℝ)) := by
  rw [sum_comm]
  have h1 (m : ℕ) (hm : m ∈ range M) :
      ∑ t ∈ range N, jump P r t m ≤ (r:ℝ)*((M*(N+r)/P:ℕ):ℝ) := by
    let f := fun t : ℕ => ((m*t/P:ℕ):ℝ)
    have he := sum_range_add f r N
    rw [add_comm r N,sum_range_add] at he
    unfold jump
    simp_rw [add_comm _ r]
    rw [sum_sub_distrib]
    have hb : ∑ i ∈ range r, f (N+i) ≤ (r:ℝ)*((M*(N+r)/P:ℕ):ℝ) := by
      refine le_trans (b:=∑ _ ∈ range r, ((M*(N+r)/P:ℕ):ℝ)) ?_ (by simp)
      apply sum_le_sum
      intro i hi
      unfold f
      exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul (mem_range.mp hm).le
        (Nat.add_le_add_left (mem_range.mp hi).le N)) (c:=P)
    have h0 : 0 ≤ ∑ i ∈ range r, f i := sum_nonneg fun _ _ => by unfold f;positivity
    change ∑ i ∈ range N, f (r+i) - ∑ i ∈ range N, f i ≤ _
    rw [add_comm r N]
    linarith
  simpa using sum_le_sum h1
end
end DecimalPrime
namespace DecimalPrime
open Finset ZMod
variable {R P Q : ℕ} [NeZero R] [NeZero P] [NeZero Q]
noncomputable section

def correlation (w : ℕ → ℂ) (L N r : ℕ) (J : ℕ → ℕ) :=
  ∑ t ∈ range N, ‖∑ m ∈ Ico L (J t), pairCorr w r t m‖

lemma compare_corr (p : ℕ) (hp : P=10^p) (k : ZMod R) (b : ZMod P) (L M N r : ℕ)
    (hr : r ≤ N) (J : ℕ → ℕ) (hj : ∀ t, J t ≤ M) :
    correlation (wave k b) L N r J ≤ correlation (lowWave k b) L N r J +
      2*((M:ℝ)*(r*((M*(N+r)/P:ℕ):ℝ))) := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (jump_sum P M N r hr)
    (by norm_num : (0:ℝ) ≤ 2)))
  unfold correlation
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro t _
  refine le_trans (norm_le_norm_sub_add _ (∑ m ∈ Ico L (J t), pairCorr (lowWave k b) r t m)) ?_
  rw [add_comm,←sum_sub_distrib,mul_sum]
  apply add_le_add le_rfl
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun m _ => carry_err p hp k b r t m)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg
    (fun m h => mem_range.mpr ((mem_Ico.mp h).2.trans_le (hj t)))
    (fun m _ _ => mul_nonneg (by norm_num) (jump_pos _ _ _ _))

lemma shift_bound (p : ℕ) (hp : P=10^p) (hd : Q ∣ P) (k : ZMod R) (b : ZMod Q)
    (L M N r j : ℕ) (hr : r ≤ N) (hr0 : 0 < r) (hm : M ≤ P) (J : ℕ → ℕ) (hj : ∀ t, J t ≤ M) :
    (P:ℝ)^2 * correlation (wave k b) L N r J ≤
     ((N/P:ℕ)+1:ℝ)*(cost p P r j k * ((P:ℝ)*(2*(1+9*(p:ℝ))))) +
      (P:ℝ)^2 * (2*((M:ℝ)*(r*((M*(N+r)/P:ℕ):ℝ)))) := by
  obtain ⟨c,he⟩ := extend_wave hd k b
  rw [he]
  refine (mul_le_mul_of_nonneg_left (compare_corr p hp k c L M N r hr J hj)
    (sq_nonneg (P:ℝ))).trans ?_
  rw [mul_add]
  apply add_le_add_left
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (env_total p hp r j hr0 k c) (by positivity))
  refine le_trans ?_ (cover_period _ (env_nonneg k c r) N)
  unfold correlation
  rw [mul_sum]
  exact sum_le_sum fun t _ => spec_bound k c r t L (J t) ((Nat.sub_le _ _).trans ((hj t).trans hm))
end
end DecimalPrime
namespace DecimalPrime
open ZMod
variable {R : ℕ} [NeZero R]
lemma attenuate (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (B : ℕ) :
    ∃ A : ℕ, ∀ d p : ℕ, d*A ≤ p → c^p * ((10:ℝ)^d)^B ≤ 1 := by
  obtain ⟨A,hA⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ((10:ℝ)^B)⁻¹) hc1
  refine ⟨A,fun d p hp => ?_⟩
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc.le hc1.le hp) (by positivity)).trans ?_
  rw [mul_comm d A,pow_mul,←pow_mul (10:ℝ) d B,mul_comm d B,pow_mul,←mul_pow]
  rw [←one_div,lt_div_iff₀ (by positivity)] at hA
  exact pow_le_one₀ (by positivity) hA.le

lemma choose_rates (T : ℕ) (ht : 0 < T) :
    ∃ A J : ℕ, 200 ≤ A ∧ ∀ d p : ℕ, d*A ≤ p → ∀ {R : ℕ} [NeZero R], ∀ k : ZMod R,
      1 < 2*(T:ℝ)^2*‖stdAddChar (9*k)-1‖ →
      ((63:ℝ)/2)^(2*p) * 10^(2*(d*J)) * (((10:ℝ)^d)^100)^8 ≤ ((10:ℝ)^p)^3 ∧
      Real.exp (-(dist9 k)^2/225*((d*J:ℕ):ℝ))*(((10:ℝ)^d)^100)^4 ≤ 1 := by
  obtain ⟨J,hJ⟩ := attenuate (Real.exp (-(1/(16*(T:ℝ)^2))^2/225))
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by apply div_neg_of_neg_of_pos <;> norm_num; positivity)) 400
  obtain ⟨A,hA⟩ := attenuate (((63:ℝ)/2)^2/10^3) (by norm_num) (by norm_num) (2*J+800)
  refine ⟨A+200,J,by omega,?_⟩
  intro d p hp R inst k hk
  constructor
  · have h := hA d p ((Nat.mul_le_mul_left d (by omega)).trans hp)
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,pow_add] at h
    rw [pow_mul _ 2 p,←pow_mul (10:ℝ) d 100,←pow_mul (10:ℝ) (d*100) 8,
      show 2*(d*J)=d*(2*J) by ring,show d*100*8=d*800 by ring,
      pow_mul (10:ℝ) d (2*J),pow_mul (10:ℝ) d 800,mul_assoc,←pow_mul (10:ℝ) p 3,
      mul_comm p 3,pow_mul (10:ℝ) 3 p]
    exact h
  have hl : 1/(16*(T:ℝ)^2) ≤ dist9 k := by
    have h := (raw_small T ht k hk).trans (phase_dist k)
    rw [div_le_iff₀ (by positivity)] at h ⊢
    linarith
  have hu := hJ d (d*J) le_rfl
  rw [←Real.exp_nat_mul,mul_comm ((d*J:ℕ):ℝ)] at hu
  rw [←pow_mul ((10:ℝ)^d) 100]
  refine le_trans ?_ hu
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [pow_le_pow_left₀ (by positivity) hl 2]
end DecimalPrime
namespace DecimalPrime
open ZMod
variable {R Q : ℕ} [NeZero R] [NeZero Q]

lemma cost_numeric (F E H P r p : ℝ) (hf : 0 ≤ F) (he : 0 ≤ E) (hh : 0 < H)
    (hp : 0 ≤ P) (hr : r ≤ H) (h1 : F*H^8 ≤ P^3) (h2 : E*H^4 ≤ 1)
    (h3 : 10*(p+1)^2 ≤ H) :
    (F*r + 10*P^2*E^2*((p+1)^2*P))*H^7 ≤ 2*P^3 := by
  have h4 := pow_le_pow_left₀ (by positivity) h2 2
  have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ P^3*E^2*H^7)
  linarith only [h5,h1,mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ P^3),
    mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ F*H^7)]

lemma shift_numeric (S C H P M N r p u v : ℝ) (hc : 0 ≤ C) (hh : 1 ≤ H)
    (hp : 0 < P) (hm : 0 < M) (hn : M ≤ N) (hr : r ≤ H) (hr' : r ≤ N)
    (hu : u*P ≤ N) (hv : v*P ≤ M*(N+r)) (hv0 : 0 ≤ v) (hu0 : 0 ≤ u)
    (he : P=M*H^2) (h1 : C*H^7 ≤ 2*P^3) (h2 : 1+9*p ≤ H)
    (hs : P^2*S ≤ (u+1)*(C*(P*(2*(1+9*p))))+P^2*(2*(M*(r*v)))) :
    S*H ≤ 12*M*N := by
  have hh0 : 0 < H := by linarith
  have hn0 := hm.trans_le hn
  have h3 : (u+1)*P ≤ 2*N*H^2 := by
    linarith only [hu,he,mul_le_mul_of_nonneg_right hn (sq_nonneg H),
      mul_le_mul_of_nonneg_left (one_le_pow₀ hh (n:=2)) hn0.le]
  have h4 : H^2*v ≤ 2*N := by
    apply le_of_mul_le_mul_left _ hm
    rw [←mul_assoc,←he,mul_comm P]
    exact hv.trans (mul_le_mul_of_nonneg_left (by linarith) hm.le)
  have h5 : (u+1)*(C*(P*(2*(1+9*p))))*H ≤ 8*M*N*P^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < H^3)
    have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (u+1)*C*P*2*H^4)
    have h7 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ C*2*H^5)
    have h8 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 4*N)
    linarith only [h6,h7,h8,mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ 8*N*P^3), congrArg (fun x => 8*N*P^2*H*x) he]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < P^2)
  have h9 := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ P^2*2*M*v*H)
  linarith only [mul_le_mul_of_nonneg_right hs hh0.le,h5,h9,
    mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ P^2*2*M)]

lemma scale_params (n p : ℕ) (hn : 10 ≤ n) (hp : p ≤ 4*n) :
    10*((p:ℝ)+1)^2 ≤ (n:ℝ)^100 ∧ 1+9*(p:ℝ) ≤ (n:ℝ)^100 := by
  have h : (10:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (p:ℝ) ≤ 4*n := by exact_mod_cast hp
  have hu : ((p:ℝ)+1)^2 ≤ (5*(n:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hh := pow_le_pow_right₀ (a:=(n:ℝ)) (by linarith) (by decide : 5 ≤ 100)
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h 3) (sq_nonneg (n:ℝ))
  constructor <;> nlinarith
end DecimalPrime
namespace DecimalPrime
open ZMod
variable {R : ℕ} [NeZero R]

def GoodShifts (w : ℕ → ℂ) (M N H : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ H → ∀ L : ℕ, ∀ J : ℕ → ℕ, (∀ t, J t ≤ M) →
    correlation w L N r J * (H:ℝ) ≤ 12*(M:ℝ)*N

set_option maxHeartbeats 1000000 in
lemma get_shifts (T : ℕ) (ht : 0 < T) :
    ∃ A : ℕ, 200 ≤ A ∧ ∀ d n m N : ℕ, 10 ≤ n → n=10^d → d*A ≤ m → m ≤ 2*n →
      10^m ≤ N → ∀ {R : ℕ} [NeZero R], ∀ k : ZMod R, 1 < 2*(T:ℝ)^2*‖stdAddChar (9*k)-1‖ →
      ∀ b : ZMod (10^(4*d)), GoodShifts (wave k b) (10^m) N (n^100) := by
  obtain ⟨A,J,hA,ha⟩ := choose_rates T ht
  refine ⟨A,hA,?_⟩
  intro d n m N hn he hm hm' hN R inst k hk b r hr0 hr L F hF
  let M := 10^m
  let H := n^100
  let p := m+d*200
  let P := 10^p
  have hM : 0 < M := by unfold M; positivity
  have hP : 0 < P := by unfold P; positivity
  have hH : 1 ≤ H := by unfold H;exact Nat.one_le_pow _ _ (by omega)
  have hh : d*200 ≤ m := (Nat.mul_le_mul_left _ hA).trans hm
  have hd : 4*d ≤ p := by unfold p;omega
  have hHM : H ≤ M := by
    unfold H M;rw [he,←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpe : P=M*H^2 := by
    unfold P M H p;rw [he,pow_add,←pow_mul,←pow_mul]
  have hmp : M ≤ P := Nat.le_mul_of_pos_right M (by positivity : 0 < H^2) |>.trans_eq hpe.symm
  have hrn := (hr.trans hHM).trans hN
  have hu : p ≤ 4*n := by
    unfold p
    omega
  have hp' := scale_params n p hn hu
  have hc := ha d p (by unfold p;omega) k hk
  have h1 : cost p P r (d*J) k * (H:ℝ)^7 ≤ 2*(P:ℝ)^3 := by
    have he' : (H:ℝ) = ((10:ℝ)^d)^100 := by unfold H;rw [he];push_cast;rfl
    have he'' : (P:ℝ) = (10:ℝ)^p := by unfold P;push_cast;rfl
    rw [←he',←he''] at hc
    unfold cost budget
    rw [←mul_assoc (((63:ℝ)/2)^(2*p))]
    exact cost_numeric _ _ _ _ _ _ (by positivity) (by positivity) (by positivity)
      (by positivity) (by exact_mod_cast hr) hc.1 hc.2 (by unfold H;push_cast;exact hp'.1)
  have hs := shift_bound p (P:=P) rfl (Nat.pow_dvd_pow 10 hd) k b L M N r (d*J) hrn hr0 hmp F hF
  have hcast (a : ℕ) : ((a/P:ℕ):ℝ)*P ≤ a :=
    (le_div_iff₀ (by positivity : (0:ℝ)<P)).mp Nat.cast_div_le
  exact shift_numeric _ _ _ _ _ _ _ _ _ _ (by unfold cost budget;positivity)
    (by exact_mod_cast hH) (by positivity) (by positivity) (by exact_mod_cast hN)
    (by exact_mod_cast hr) (by exact_mod_cast hrn) (hcast N)
    (by simpa only [Nat.cast_add,Nat.cast_mul] using hcast (M*(N+r))) (by positivity)
    (by positivity) (by exact_mod_cast hpe) h1 (by push_cast;exact hp'.2) hs
end DecimalPrime
namespace DecimalPrime
open Finset
noncomputable section
def cross (S : Finset ℕ) (f : ℕ → ℕ → ℂ) (u v : ℕ) :=
  ‖∑ m ∈ S, (starRingEnd ℂ) (f m u)*f m v‖

lemma cross_swap (S : Finset ℕ) (f : ℕ → ℕ → ℂ) (u v : ℕ) :
    cross S f u v = cross S f v u := by
  unfold cross
  rw [←Complex.norm_conj (∑ m ∈ S, (starRingEnd ℂ) (f m u)*f m v),map_sum]
  simp only [map_mul,starRingEnd_self_apply,mul_comm]

lemma square_cross (S : Finset ℕ) (f : ℕ → ℕ → ℂ) (H : ℕ) :
    ∑ m ∈ S, ‖∑ i ∈ range H, f m i‖^2 ≤ ∑ i ∈ range H, ∑ j ∈ range H, cross S f i j := by
  have he (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = (starRingEnd ℂ) z*z := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h0 : 0 ≤ ∑ m ∈ S, ‖∑ i ∈ range H, f m i‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [←Real.norm_of_nonneg h0,←Complex.norm_real,Complex.ofReal_sum]
  simp_rw [he,map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  exact norm_sum_le _ _

lemma triangle_cross (S : Finset ℕ) (f : ℕ → ℕ → ℂ) (H : ℕ) :
    ∑ m ∈ S, ‖∑ i ∈ range H, f m i‖^2 ≤
      2 * ∑ i ∈ range H, ∑ r ∈ range H, cross S f (i+r) i := by
  let g := fun i j => if i ≤ j then cross S f j i else 0
  have he (i : ℕ) : ∑ j ∈ range H, g i j ≤ ∑ r ∈ range H, cross S f (i+r) i := by
    unfold g
    rw [←sum_filter,show (range H).filter (fun j => i ≤ j) = Ico i H by ext;simp [and_comm],
      sum_Ico_eq_sum_range]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le H i)) (fun _ _ _ => norm_nonneg _)
  refine (square_cross S f H).trans ?_
  refine le_trans (b:=∑ i ∈ range H, ∑ j ∈ range H, (g i j+g j i)) ?_ ?_
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    unfold g
    rcases le_total i j with h|h
    · rw [if_pos h,cross_swap S f j i]
      exact le_add_of_nonneg_right (by split <;> simp [cross])
    · rw [if_pos h]
      exact le_add_of_nonneg_left (by split <;> simp [cross])
  simp_rw [sum_add_distrib]
  rw [sum_comm (f:=fun i j => g j i),two_mul]
  exact add_le_add (sum_le_sum fun i _ => he i) (sum_le_sum fun i _ => he i)

lemma block_square (S : Finset ℕ) (f : ℕ → ℕ → ℂ) (H B : ℕ) :
    ∑ a ∈ range B, ∑ m ∈ S, ‖∑ i ∈ range H, f m (H*a+i)‖^2 ≤
      2 * ∑ r ∈ range H, ∑ t ∈ range (H*B), cross S f (t+r) t := by
  conv_rhs => rw [sum_comm,split_real,mul_sum]
  apply sum_le_sum
  intro a _
  simpa only [cross,add_assoc] using triangle_cross S (fun m i => f m (H*a+i)) H
end
end DecimalPrime
namespace DecimalPrime
open Finset
lemma coarse_cs {ι : Type} (S : Finset ι) (a f : ι → ℂ) (C : ℝ) (ha : ∀ i ∈ S, ‖a i‖ ≤ C) :
    ‖∑ i ∈ S, a i*f i‖^2 ≤ (S.card:ℝ)*C^2 * ∑ i ∈ S, ‖f i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq S (fun i => ‖a i‖) (fun i => ‖f i‖)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa using sum_le_sum (s:=S) (fun i h => pow_le_pow_left₀ (norm_nonneg _) (ha i h) 2)

lemma block_cs (S : Finset ℕ) (a : ℕ → ℂ) (f : ℕ → ℕ → ℂ) (H B : ℕ) (C : ℝ)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ C) :
    ‖∑ m ∈ S, a m * ∑ t ∈ range (H*B), f m t‖^2 ≤
      ((B:ℝ)*S.card*C^2) * (2 * ∑ r ∈ range H, ∑ t ∈ range (H*B), cross S f (t+r) t) := by
  simp_rw [split_sum _ H B,mul_sum]
  rw [sum_comm]
  have h := coarse_cs (range B ×ˢ S) (fun i => a i.2)
    (fun i => ∑ j ∈ range H, f i.2 (H*i.1+j)) C (fun i hi => ha _ (mem_product.mp hi).2)
  rw [sum_product,sum_product,card_product,card_range,Nat.cast_mul] at h
  simp only [mul_sum] at h
  refine le_trans h ?_
  simp only [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [split_sum] using block_square S f H B

lemma summed_cs (L M N H : ℕ) (hH : 0 < H) (hd : H ∣ N) (a : ℕ → ℂ) (f : ℕ → ℕ → ℂ)
    (C : ℝ) (ha : ∀ i ∈ Ico L M, ‖a i‖ ≤ C)
    (h0 : ∑ t ∈ range N, cross (Ico L M) f t t ≤ C^2*M*N)
    (h1 : ∀ r : ℕ, 0 < r → r ≤ H →
      (∑ t ∈ range N, cross (Ico L M) f (t+r) t)*(H:ℝ) ≤ 12*C^2*M*N) :
    ‖∑ m ∈ Ico L M, a m * ∑ t ∈ range N, f m t‖^2 * (H:ℝ) ≤
      26*C^4*((M:ℝ)*N)^2 := by
  have h := block_cs (Ico L M) a f H (N/H) C ha
  rw [Nat.mul_div_cancel' hd,Nat.card_Ico] at h
  let g := fun r => ∑ t ∈ range N, cross (Ico L M) f (t+r) t
  have hs : ∑ r ∈ range H, g r ≤ 13*C^2*M*N := by
    have he : ∑ r ∈ range H, g (r+1)*(H:ℝ) ≤ ∑ _ ∈ range H, 12*C^2*M*N :=
      sum_le_sum (fun r hr => h1 _ (by omega) (mem_range.mp hr))
    rw [←sum_mul,sum_const,card_range,nsmul_eq_mul,mul_comm (H:ℝ)] at he
    have hu := le_of_mul_le_mul_right he (by positivity)
    have hz : g 0 ≤ C^2*M*N := by simpa [g] using h0
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ H))
      (fun i _ _ => show 0 ≤ g i from sum_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [sum_range_succ']
    linarith
  have hb : ((N/H:ℕ):ℝ)*((M-L:ℕ):ℝ)*H ≤ (N:ℝ)*M := by
    rw [mul_right_comm,←Nat.cast_mul,Nat.div_mul_cancel hd]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le M L) (by positivity)
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (H:ℝ))).trans ?_
  change _ * (2 * ∑ r ∈ range H, g r) * _ ≤ _
  have hq := mul_le_mul hb hs (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => norm_nonneg _)))
    (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg C)]
end DecimalPrime
namespace DecimalPrime
open Finset
noncomputable section
def box (a b w : ℕ → ℂ) (L M K N y : ℕ) :=
  ∑ m ∈ Ico L M, ∑ t ∈ Ico K N, if m*t<y then a m*b t*w (m*t) else 0

lemma box_swap (a b w : ℕ → ℂ) (L M K N y : ℕ) :
    box a b w L M K N y = box b a w K N L M y := by
  unfold box
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun m _ => by rw [mul_comm m,mul_comm (a m)]

def row (b w : ℕ → ℂ) (y m t : ℕ) := if m*t<y then b t*w (m*t) else 0
def stopAt (M y r t : ℕ) := min M ((y-1)/(t+r)+1)

lemma row_cross (b w : ℕ → ℂ) (L M y r t : ℕ) (hy : 0 < y) (hr : 0 < r) :
    cross (Ico L M) (row b w y) (t+r) t =
    ‖b (t+r)‖*‖b t‖*‖∑ m ∈ Ico L (stopAt M y r t), pairCorr w r t m‖ := by
  have he : Ico L (stopAt M y r t) = (Ico L M).filter (fun m => m*(t+r)<y) := by
    ext m
    simp only [mem_Ico,stopAt,lt_min_iff,mem_filter,Nat.lt_succ_iff,
      Nat.le_div_iff_mul_le (by omega : 0<t+r)]
    omega
  rw [he,sum_filter,←Complex.norm_conj (b (t+r)),←norm_mul,←norm_mul,mul_sum]
  unfold cross
  congr 1
  apply sum_congr rfl
  intro m _
  by_cases h : m*(t+r)<y
  · have ht := lt_of_le_of_lt (Nat.mul_le_mul_left m (Nat.le_add_right t r)) h
    simp only [row,if_pos h,if_pos ht,map_mul,pairCorr]
    ring
  · simp [row,h]

lemma row_zero (b w : ℕ → ℂ) (L M y N : ℕ) (C : ℝ)
    (hb : ∀ t, ‖b t‖ ≤ C) (hw : ∀ i, ‖w i‖ = 1) :
    ∑ t ∈ range N, cross (Ico L M) (row b w y) t t ≤ C^2*M*N := by
  refine le_trans (b:=∑ _ ∈ range N, ∑ _ ∈ Ico L M, C^2) ?_ ?_
  · apply sum_le_sum
    intro t _
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro m _
    rw [norm_mul,Complex.norm_conj,←sq]
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold row
    split
    · rw [norm_mul,hw,mul_one];exact hb t
    · rw [norm_zero];exact (norm_nonneg _).trans (hb t)
  rw [sum_const,sum_const,card_range,Nat.card_Ico,nsmul_eq_mul,nsmul_eq_mul,
    mul_comm ((M-L:ℕ):ℝ),mul_comm (N:ℝ)]
  gcongr
  exact Nat.sub_le _ _

lemma box_cs (a b w : ℕ → ℂ) (L M K N y H : ℕ) (C : ℝ) (hy : 0 < y)
    (hH : 0 < H) (hd : H ∣ N) (ha : ∀ i ∈ Ico L M, ‖a i‖ ≤ C)
    (hb : ∀ i ∈ Ico K N, ‖b i‖ ≤ C) (hc : 0 ≤ C) (hw : ∀ i, ‖w i‖ = 1)
    (hg : GoodShifts w M N H) :
    ‖box a b w L M K N y‖^2 * (H:ℝ) ≤ 26*C^4*((M:ℝ)*N)^2 := by
  let c := fun i => if i ∈ Ico K N then b i else 0
  have hu (t) : ‖c t‖ ≤ C := by unfold c;split;exact hb _ ‹_›;simpa
  have he : box a b w L M K N y = ∑ m ∈ Ico L M, a m * ∑ t ∈ range N, row c w y m t := by
    apply sum_congr rfl
    intro m _
    rw [mul_sum]
    refine Eq.trans ?_ (sum_subset (s₁:=Ico K N) (fun i h => mem_range.mpr (mem_Ico.mp h).2) ?_)
    · apply sum_congr rfl
      intro t ht
      simp only [row,c,if_pos ht]
      split <;> ring
    · intro i _ h
      simp only [row,c,if_neg h,zero_mul,ite_self,mul_zero]
  rw [he]
  refine summed_cs L M N H hH hd a (row c w y) C ha (row_zero c w L M y N C hu hw) ?_
  intro r hr hr'
  have hs := hg r hr hr' L (stopAt M y r) (fun _ => min_le_left _ _)
  refine le_trans (b:=C^2*correlation w L N r (stopAt M y r)*(H:ℝ)) ?_ ?_
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold correlation
    rw [mul_sum]
    apply sum_le_sum
    intro t _
    rw [row_cross c w L M y r t hy hr,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hu _) (hu _) (norm_nonneg _) hc) (norm_nonneg _)
  · linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg C)]
end
end DecimalPrime
namespace DecimalPrime
open Finset ArithmeticFunction
lemma partition_ten (f : ℕ → ℂ) (u v : ℕ) :
    ∑ t ∈ Ico (10^u) (10^v), f t =
      ∑ j ∈ Ico u v, ∑ t ∈ Ico (10^j) (10^(j+1)), f t := by
  by_cases h : u ≤ v
  · rw [sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by decide) h),
      ←sum_Ico_sub (fun i => ∑ t ∈ range (10^i), f t) h]
    exact sum_congr rfl fun j _ => (sum_Ico_eq_sub f
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ j))).symm
  · rw [Ico_eq_empty_of_le (le_of_not_ge h),Ico_eq_empty_of_le
      (Nat.pow_le_pow_right (by decide) (le_of_not_ge h)),sum_empty,sum_empty]

lemma box_partition (a b w : ℕ → ℂ) (u v y : ℕ) :
    box a b w (10^u) (10^v) (10^u) (10^v) y =
      ∑ i ∈ Ico u v, ∑ j ∈ Ico u v, box a b w (10^i) (10^(i+1)) (10^j) (10^(j+1)) y := by
  unfold box
  rw [partition_ten]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun m _ => partition_ten _ u v

lemma bilinear_box (a b : ArithmeticFunction ℝ) (w : ℕ → ℂ) (U Y y : ℕ)
    (hy : y ≤ Y) (ha : ∀ i ≤ U, a i=0) (hb : ∀ i ≤ U, b i=0) :
    bilinear a b w y = box (fun i => a i) (fun i => b i) w U Y U Y y := by
  let f := fun m t => if m*t<y then (a m:ℂ)*b t*w (m*t) else 0
  have h1 : bilinear a b w y = ∑ m ∈ range Y, ∑ t ∈ range Y, f m t := by
    unfold bilinear
    simp_rw [sum_filter,mul_sum]
    refine Eq.trans ?_ (sum_subset (s₁:=range y) (range_mono hy) ?_)
    · apply sum_congr rfl
      intro m _
      refine Eq.trans ?_ (sum_subset (s₁:=range y) (range_mono hy) ?_)
      · apply sum_congr rfl
        intro t _
        unfold f
        split <;> ring
      · intro t _ ht
        by_cases hm : m=0
        · simp [f,hm]
        have he := le_trans (not_lt.mp (mt (mem_range.mpr) ht)) (Nat.le_mul_of_pos_left t (Nat.pos_of_ne_zero hm))
        exact if_neg he.not_gt
    · intro m _ hm
      apply sum_eq_zero
      intro t _
      by_cases ht : t=0
      · simp [f,ht]
      have he := le_trans (not_lt.mp (mt (mem_range.mpr) hm)) (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero ht))
      exact if_neg he.not_gt
  rw [h1]
  symm
  have hsub : Ico U Y ⊆ range Y := fun i hi => mem_range.mpr (mem_Ico.mp hi).2
  have hs (i) (hi : i ∈ range Y) (h : i ∉ Ico U Y) : i ≤ U := by
    simp at hi h
    omega
  refine Eq.trans ?_ (sum_subset hsub ?_)
  · apply sum_congr rfl
    intro m _
    exact sum_subset hsub fun t ht h => by simp [hb t (hs t ht h)]
  · intro m hm h
    simp [f,ha m (hs m hm h)]
end DecimalPrime
namespace DecimalPrime
open Finset ZMod
lemma box_numeric (S n X Y : ℝ) (hs : 0 ≤ S) (hn : 10 ≤ n) (hx : 0 ≤ X)
    (hy : X ≤ 100*Y) (h : S^2*n^100 ≤ 26*(20*n)^4*X^2) :
    S*n^10*(2*n)^2 ≤ Y := by
  have hn' : 0 < n := by linarith
  have hy' : 0 ≤ Y := by linarith
  rw [←sq_le_sq₀ (by positivity) hy']
  apply le_of_mul_le_mul_right _ (by positivity : 0 < n^76)
  have h1 : (10:ℝ)^12 ≤ n^72 := (pow_le_pow_left₀ (by norm_num) hn 12).trans
    (pow_le_pow_right₀ (by linarith) (by decide))
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hy 2) (by positivity : 0 ≤ n^4)
  linarith only [h,h2,mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Y^2*n^4),
    show 0 ≤ Y^2*n^4 by positivity]

def shiftsFor (w : ℕ → ℂ) (n u : ℕ) : Prop :=
  ∀ m N : ℕ, u ≤ m → m ≤ 2*n → 10^m ≤ N → GoodShifts w (10^m) N (n^100)

lemma ordered_box (a b w : ℕ → ℂ) (u n i j y Y : ℕ)
    (hn : 10 ≤ n) (hu : n^100 ∣ 10^u) (hi : i ∈ Ico u (2*n))
    (hj : j ∈ Ico u (2*n)) (hij : i ≤ j) (hy : 0 < y) (hy' : y ≤ Y)
    (ha : ∀ t < 10^(2*n), ‖a t‖ ≤ 20*(n:ℝ)) (hb : ∀ t < 10^(2*n), ‖b t‖ ≤ 20*(n:ℝ))
    (hw : ∀ t, ‖w t‖ = 1) (hg : shiftsFor w n u) :
    ‖box a b w (10^i) (10^(i+1)) (10^j) (10^(j+1)) y‖*(n:ℝ)^10*(2*(n:ℝ))^2 ≤ Y := by
  by_cases h : 10^i*10^j < y
  · obtain ⟨hui,hin⟩ := mem_Ico.mp hi
    obtain ⟨huj,hjn⟩ := mem_Ico.mp hj
    have hd := dvd_trans hu (Nat.pow_dvd_pow 10 (by omega : u ≤ j+1))
    have hs := box_cs a b w (10^i) (10^(i+1)) (10^j) (10^(j+1)) y (n^100) (20*(n:ℝ))
      hy (by positivity) hd
      (fun t ht => ha _ ((mem_Ico.mp ht).2.trans_le (Nat.pow_le_pow_right (by decide) hin)))
      (fun t ht => hb _ ((mem_Ico.mp ht).2.trans_le (Nat.pow_le_pow_right (by decide) hjn)))
      (by positivity) hw (hg (i+1) _ (by omega) hin (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [Nat.cast_pow n] at hs
    refine box_numeric _ _ _ _ (norm_nonneg _) (by exact_mod_cast hn) (by positivity) ?_ hs
    have he : 10^(i+1)*10^(j+1) ≤ 100*Y := by
      rw [pow_succ,pow_succ,show 10^i*10*(10^j*10) = 100*(10^i*10^j) by ring]
      exact Nat.mul_le_mul_left _ (h.le.trans hy')
    exact_mod_cast he
  · have he : box a b w (10^i) (10^(i+1)) (10^j) (10^(j+1)) y = 0 := by
      apply sum_eq_zero
      intro m hm
      apply sum_eq_zero
      intro t ht
      exact if_neg (not_lt.mpr ((le_of_not_gt h).trans (Nat.mul_le_mul (mem_Ico.mp hm).1 (mem_Ico.mp ht).1)))
    simp [he]

lemma all_boxes (a b w : ℕ → ℂ) (u n y Y : ℕ) (hn : 10 ≤ n) (hu : n^100 ∣ 10^u)
    (hy : 0 < y) (hy' : y ≤ Y) (ha : ∀ t < 10^(2*n), ‖a t‖ ≤ 20*(n:ℝ))
    (hb : ∀ t < 10^(2*n), ‖b t‖ ≤ 20*(n:ℝ))
    (hw : ∀ t, ‖w t‖ = 1) (hg : shiftsFor w n u) :
    ‖box a b w (10^u) (10^(2*n)) (10^u) (10^(2*n)) y‖*(n:ℝ)^10 ≤ Y := by
  rw [box_partition]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2*(n:ℝ))^2)
  refine le_trans (b:=∑ _ ∈ Ico u (2*n), ∑ _ ∈ Ico u (2*n), (Y:ℝ)) ?_ ?_
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity))
      (by positivity)).trans ?_
    rw [sum_mul,sum_mul]
    apply sum_le_sum
    intro i hi
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity))
      (by positivity)).trans ?_
    rw [sum_mul,sum_mul]
    apply sum_le_sum
    intro j hj
    rcases le_total i j with h|h
    · exact ordered_box a b w u n i j y Y hn hu hi hj h hy hy' ha hb hw hg
    · rw [box_swap]
      exact ordered_box b a w u n j i y Y hn hu hj hi h hy hy' hb ha hw hg
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.card_Ico,←mul_assoc,←sq,mul_comm (Y:ℝ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast Nat.sub_le (2*n) u) 2) (by positivity)
end DecimalPrime
namespace DecimalPrime
open Finset ZMod ArithmeticFunction
lemma bilinear_saving : BilinearSaving := by
  intro T hT
  obtain ⟨A,hA,h⟩ := get_shifts T hT
  refine ⟨A,2,?_⟩
  intro d hd n R inst hn hR k hk b y hy
  by_cases hz : y=0
  · simp [hz,bilinear]
  have hn0 : 10 ≤ n := by rw [hn];exact le_trans (by decide : 10 ≤ 10^2) (Nat.pow_le_pow_right (by decide) hd)
  have hv : 10^(4*d)*10^n ≤ 10^(2*n) := by
    rw [←pow_add]
    have : 20*d < n := by rw [hn];exact scale d hd
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hu : n^A = 10^(d*A) := by rw [hn,pow_mul]
  have hh : n^100 ∣ 10^(d*A) := by rw [←hu];exact Nat.pow_dvd_pow n (by omega)
  rw [bilinear_box _ _ _ (n^A) _ _ (hy.trans hv) (fun i hi => (muHigh _ i).2 hi)
    (fun i hi => (logHigh _ i).2.2 hi)]
  conv_lhs => arg 1;arg 1;arg 4;rw [hu]
  conv_lhs => arg 1;arg 1;arg 6;rw [hu]
  refine all_boxes _ _ _ _ n y _ hn0 hh (Nat.pos_of_ne_zero hz) hy ?_ ?_ (wave_one k b) ?_
  · intro i _
    rw [Complex.norm_real,Real.norm_eq_abs]
    have hten : (10:ℝ) ≤ n := by exact_mod_cast hn0
    exact (muHigh _ i).1.trans (by linarith)
  · intro i hi
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (logHigh _ i).1]
    by_cases hi0 : i=0
    · simp [hi0]
    exact (logHigh _ i).2.1.trans (log_range i (10^(2*n)) n (Nat.pos_of_ne_zero hi0) hi.le le_rfl)
  · intro m N hm hm' hN
    exact h d n m N hn0 hn hm hm' hN k hk b
end DecimalPrime

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a107740.main) := by
  exact DecimalPrime.from_bilinear DecimalPrime.bilinear_saving
