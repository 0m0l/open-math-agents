import OMAReductions.R_oeis_a076614_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Bertrand

/-!
# Even-power collisions of prime-prefix sums
Credit: @ordinarybob. A concurrently merged sibling R2 also develops a prime-power sieve. The uniform offset-twelve exclusion and analytic bounds below are separate. The previous merged reductions supply monotonicity and
the modulus-eight calculation. Here a comparison using explicit Chebyshev
bounds and three short lists of certified primes rules out the entire
length-offset-twelve strip. The one-prime cases, arbitrary Euler congruences,
finite bound for each fixed offset and lower exponent, and modulus 65520 are
proved below. The reduction separates pure powers of two from longer prefixes.
Since no positive even-power prefix has value 160, these are precisely the
collision exclusions still required on the two domains.
-/
namespace OMA.PrimePrefixGap
open Nat Finset OMA.S_oeis_a076614 OMA.R_oeis_a076614_R1
/- Modulus-eight lemmas from the merged sibling reduction oeis-a076614.R1.H1.R1. -/
lemma mod_eight {k : ℕ} (he : Even k) (n : ℕ) :
    S k (n+1) ≡ 2^k + n [MOD 8] := by
  induction n with
  | zero => simp [S, Nat.nth_prime_zero_eq_two, Nat.ModEq]
  | succ n ih =>
    rw [S, Finset.sum_range_succ]
    obtain ⟨j,hj⟩ := he
    have ho := odd_nth_prime (i := n+1) (by omega)
    let p := Nat.nth Nat.Prime (n+1)
    change p % 2 = 1 at ho
    have hr : p%8 = 1 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%8 = 7 := by omega
    have hs : p^2 ≡ 1 [MOD 8] := by
      rcases hr with h | h | h | h <;> norm_num [Nat.ModEq, Nat.pow_mod, h]
    have hk : k = 2*j := by omega
    have ht : p^k ≡ 1 [MOD 8] := by
      rw [hk, pow_mul]
      simpa using hs.pow j
    exact ih.add ht

lemma zero_mod {k : ℕ} (hk : 3 ≤ k) : 2^k % 8 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hk : 2^3 ∣ 2^k)
end OMA.PrimePrefixGap

open Nat Finset OMA.S_oeis_a076614
namespace OMA.PrimePrefixGap

theorem succ_le_prime {i q : ℕ} (pq : q.Prime) (prev : (Nat.nth Nat.Prime) i < q) : (Nat.nth Nat.Prime) (i+1)≤q := by
  by_contra! small
  exact (not_le_of_gt prev) (Nat.le_nth_of_lt_nth_succ small pq)

theorem bertrand_steps (i d : ℕ) : (Nat.nth Nat.Prime) (i+d) ≤ 2^d*(Nat.nth Nat.Prime) i := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨q,hq,lo,up⟩ := Nat.exists_prime_lt_and_le_two_mul ((Nat.nth Nat.Prime) (i+d)) (Nat.prime_nth_prime _).ne_zero
    have h := (succ_le_prime hq lo).trans up
    calc (Nat.nth Nat.Prime) (i+(d+1)) ≤ 2 * (Nat.nth Nat.Prime) (i+d) := h
         _ ≤ 2 * (2^d*(Nat.nth Nat.Prime) i) := Nat.mul_le_mul_left _ ih
         _ = _ := by ring

theorem upper (k i : ℕ) : S k (i+1) ≤ (i+1)*((Nat.nth Nat.Prime) i)^k := by
  unfold S
  calc _ ≤ ∑ _j ∈ Finset.range (i+1), ((Nat.nth Nat.Prime) i)^k := by
         apply Finset.sum_le_sum
         intro j hj
         have le := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
         exact Nat.pow_le_pow_left le k
       _ = _ := by simp
theorem term_le (k i : ℕ) : ((Nat.nth Nat.Prime) i)^k ≤ S k (i+1) := by
  unfold S
  exact Finset.single_le_sum (f:=fun j => ((Nat.nth Nat.Prime) j)^k) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self i))

theorem effective_index_bound {k l i d : ℕ} (gap : k+2≤l)
    (eq : S k (i+d+1)=S l (i+1)) : (Nat.nth Nat.Prime) i ≤ (d+1)*(2^d)^k := by
  have xp := (Nat.prime_nth_prime i).pos
  change 0<(Nat.nth Nat.Prime) i at xp
  have index : i+1≤(Nat.nth Nat.Prime) i := by have h := Nat.add_two_le_nth_prime i; change i+2≤(Nat.nth Nat.Prime) i at h; omega
  have hlen : i+d+1≤(d+1)*(Nat.nth Nat.Prime) i := by
    have h := Nat.mul_le_mul_left d xp
    simp only [Nat.mul_one] at h
    rw [Nat.add_mul,Nat.one_mul]; omega
  have exp := Nat.pow_le_pow_right xp gap
  have h := calc
    ((Nat.nth Nat.Prime) i)^2*((Nat.nth Nat.Prime) i)^k = ((Nat.nth Nat.Prime) i)^(k+2) := by ring
    _ ≤ ((Nat.nth Nat.Prime) i)^l := exp
    _ ≤ S l (i+1) := term_le l i
    _ = S k (i+d+1) := eq.symm
    _ ≤ (i+d+1)*((Nat.nth Nat.Prime) (i+d))^k := upper k (i+d)
    _ ≤ ((d+1)*(Nat.nth Nat.Prime) i)*(2^d*(Nat.nth Nat.Prime) i)^k := Nat.mul_le_mul hlen (Nat.pow_le_pow_left (bertrand_steps i d) k)
    _ = ((d+1)*(2^d)^k*(Nat.nth Nat.Prime) i)*((Nat.nth Nat.Prime) i)^k := by ring
  have cancel := Nat.le_of_mul_le_mul_right h (Nat.pow_pos xp)
  rw [pow_two] at cancel
  exact Nat.le_of_mul_le_mul_right cancel xp

theorem list_window (i : ℕ) (L : List ℕ) (prime : ∀ q∈L, Nat.Prime q)
    (sorted : L.Pairwise (· < ·)) (past : ∀ q∈L, (Nat.nth Nat.Prime) i < q) (up : ℕ) (below : ∀ q∈L, q≤up)
    (initial : (Nat.nth Nat.Prime) i ≤ up) : (Nat.nth Nat.Prime) (i+L.length)≤up := by
  induction L generalizing i with
  | nil => simpa using initial
  | cons q qs ih =>
    have next := succ_le_prime (prime q (by simp)) (past q (by simp))
    have htail := List.pairwise_cons.mp sorted
    have more := ih (i+1) (fun x hx => prime x (by simp [hx])) htail.2
      (fun x hx => next.trans_lt (htail.1 x hx)) (fun x hx => below x (by simp [hx]))
      (next.trans (below q (by simp)))
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using more

end OMA.PrimePrefixGap

open Nat Finset OMA.S_oeis_a076614
namespace OMA.PrimePrefixGap
/-- Euler's theorem leaves only the summand whose prime divides the modulus.
The correction counts whether that prime has already entered the prefix. -/
theorem corrected_residue (u a k n : ℕ) (hk : a≤k)
    (per : Nat.totient (((Nat.nth Nat.Prime) u)^a) ∣ k) :
    S k n + (if u<n then 1 else 0) ≡ n [MOD ((Nat.nth Nat.Prime) u)^a] := by
  have other (j : ℕ) (ne : j≠u) : ((Nat.nth Nat.Prime) j)^k ≡ 1 [MOD ((Nat.nth Nat.Prime) u)^a] := by
    have neq : (Nat.nth Nat.Prime) j ≠ (Nat.nth Nat.Prime) u := fun eq => ne ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective eq)
    have cop := ((Nat.coprime_primes (Nat.prime_nth_prime j) (Nat.prime_nth_prime u)).mpr neq).pow_right a
    obtain ⟨b,eb⟩ := per
    rw [eb,pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient cop).pow b
  induction n with
  | zero => simp [S,Nat.ModEq]
  | succ n ih =>
    have expand : S k (n+1)=S k n+((Nat.nth Nat.Prime) n)^k := by simp [S,Finset.sum_range_succ]
    rw [expand]
    by_cases hit : n=u
    · subst n
      simp only [Nat.lt_succ_self,if_true] at ⊢
      simp only [lt_self_iff_false,if_false,Nat.add_zero] at ih
      have zero : ((Nat.nth Nat.Prime) u)^k ≡ 0 [MOD ((Nat.nth Nat.Prime) u)^a] := Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow _ hk)
      simpa using (ih.add zero).add_right 1
    · have ei : (if u<n+1 then 1 else 0)=(if u<n then 1 else 0) := by split_ifs <;> omega
      rw [ei,show S k n+((Nat.nth Nat.Prime) n)^k+(if u<n then 1 else 0)=S k n+(if u<n then 1 else 0)+((Nat.nth Nat.Prime) n)^k by omega]
      exact ih.add (other n hit)

theorem collision_residue {k l n m : ℕ} (eq : S k n=S l m) (u a : ℕ) (ak : a≤k) (al : a≤l)
    (hk : Nat.totient (((Nat.nth Nat.Prime) u)^a) ∣ k) (hl : Nat.totient (((Nat.nth Nat.Prime) u)^a) ∣ l) :
    n+(if u < m then 1 else 0) ≡ m+(if u<n then 1 else 0) [MOD ((Nat.nth Nat.Prime) u)^a] := by
  let A := if u<n then 1 else 0
  let B := if u < m then 1 else 0
  calc n+B ≡ (S k n+A)+B [MOD ((Nat.nth Nat.Prime) u)^a] := (corrected_residue u a k n ak hk).symm.add_right B
       _ = (S l m+B)+A := by rw [eq]; omega
       _ ≡ m+A [MOD ((Nat.nth Nat.Prime) u)^a] := (corrected_residue u a l m al hl).add_right A

theorem mod_three_collision {k l n m : ℕ} (eq : S k n=S l m) (hk : 1≤k) (hl : 1≤l)
    (ek : Even k) (el : Even l) :
    n+(if 1 < m then 1 else 0) ≡ m+(if 1<n then 1 else 0) [MOD 3] := by
  have P1 : (Nat.nth Nat.Prime) 1=3 := Nat.nth_prime_one_eq_three
  have phi : Nat.totient (((Nat.nth Nat.Prime) 1)^1)=2 := by rw [P1]; decide +kernel
  have h := collision_residue eq 1 1 hk hl (phi ▸ even_iff_two_dvd.mp ek) (phi ▸ even_iff_two_dvd.mp el)
  simpa [P1] using h
end OMA.PrimePrefixGap

open Nat Real Finset
namespace OMA.PrimePrefixGap
/-- The pinned explicit Chebyshev bounds supply twelve primes in this interval. -/
theorem dozen_in_large_interval (m : ℕ) (hm : 8192 ≤ m) :
    m.primeCounting+12 ≤ (64*m).primeCounting := by
  let X : ℝ := m
  let L := Real.log X
  let Y : ℕ := 64*m
  have hx : (8192:ℝ)≤X := by dsimp [X]; exact_mod_cast hm
  have xp : 0<X := by linarith
  have lp : 0<L := Real.log_pos (by linarith)
  have sp := Real.sqrt_pos.mpr xp
  have sq := Real.sq_sqrt xp.le
  have ls := Real.log_le_sub_one_of_pos sp
  rw [Real.log_sqrt xp.le] at ls
  change L/2 ≤ Real.sqrt X-1 at ls
  have la := Real.log_le_sub_one_of_pos xp
  change L ≤ X-1 at la
  have r48 : 48≤Real.sqrt X := by nlinarith [Real.sqrt_nonneg X]
  have l2 : Real.log 2 ≤ 1 := by have z := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num); linarith
  have l2lo : (1/2:ℝ)≤Real.log 2 := by
    have z := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num); norm_num at z ⊢; exact z
  have l4 : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have up := Chebyshev.pi_le_log4_mul_div (show 1<X by linarith)
  have fl : ⌊X⌋₊=m := Nat.floor_natCast (R:=ℝ) m
  rw [fl,Real.log_sqrt xp.le,l4] at up
  change (m.primeCounting:ℝ) ≤ 2*Real.log 2*X/(L/2)+Real.sqrt X at up
  have um := mul_le_mul_of_nonneg_right up lp.le
  have reduce : (2*Real.log 2*X/(L/2)+Real.sqrt X)*L=4*Real.log 2*X+Real.sqrt X*L := by field_simp <;> ring
  rw [reduce] at um
  have upper : (m.primeCounting:ℝ)*L ≤ 6*X := by
    nlinarith only [um,mul_le_mul_of_nonneg_right l2 xp.le,mul_le_mul_of_nonneg_right ls sp.le,sq,sp.le]
  have yy : (Y:ℝ)=64*X := by dsimp [Y,X]; norm_cast
  have ly : Real.log (Y:ℝ)=Real.log 64+L := by rw [yy,Real.log_mul (by norm_num) xp.ne']
  have ly2 : Real.log (Y:ℝ) ≤ 2*L := by
    have comp := Real.log_le_log (show (0:ℝ)<64 by norm_num) (show (64:ℝ)≤X by linarith)
    change Real.log 64≤L at comp; rw [ly]; linarith
  have ybig : (1:ℝ)<Y := by rw [yy]; linarith
  have low := (div_le_iff₀ (Real.log_pos ybig)).mp (Chebyshev.pi_ge Y)
  have err : Real.log ((Y:ℝ)+1) ≤ 1+2*L := by
    have z := Real.log_le_log (by positivity : 0<(Y:ℝ)+1) (show (Y:ℝ)+1 ≤ 2*(Y:ℝ) by linarith)
    rw [Real.log_mul (by norm_num) (by linarith : (Y:ℝ)≠0)] at z; linarith
  by_contra! no
  have no' : (Y.primeCounting:ℝ) ≤ (m.primeCounting:ℝ)+12 := by dsimp [Y]; exact_mod_cast no.le
  have lhs := mul_le_mul_of_nonneg_left ly2 (show 0≤(Y.primeCounting:ℝ) by positivity)
  have rhs := mul_le_mul_of_nonneg_right no' (show 0≤2*L by positivity)
  have scaled := mul_le_mul_of_nonneg_right l2lo (show 0≤64*X by positivity)
  have sr := mul_le_mul_of_nonneg_right r48 sp.le
  rw [yy] at low err lhs
  nlinarith only [upper,low,err,lhs,rhs,scaled,sr,sq,ls,la,xp,hx]

theorem upper_twelfth (i : ℕ) (hi : 8192 ≤ (Nat.nth Nat.Prime) i) : (Nat.nth Nat.Prime) (i+12) ≤ 64*(Nat.nth Nat.Prime) i := by
  have count : ((Nat.nth Nat.Prime) i).primeCounting = i+1 := by
    change Nat.count Nat.Prime ((Nat.nth Nat.Prime) i+1)=i+1
    rw [Nat.count_succ,if_pos (Nat.prime_nth_prime i)]
    exact congrArg (·+1) (Nat.primeCounting'_nth_eq i)
  have w := dozen_in_large_interval ((Nat.nth Nat.Prime) i) hi
  rw [count] at w
  have h : i+12 < Nat.count Nat.Prime (64*(Nat.nth Nat.Prime) i+1) := by
    change i+12 < (64*(Nat.nth Nat.Prime) i).primeCounting; omega
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count h)
end OMA.PrimePrefixGap

open Nat Finset OMA.S_oeis_a076614
namespace OMA.PrimePrefixGap
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
/-- Certificates containing twelve known primes in each of three ranges. -/
theorem range_certs (i : ℕ) (small : 64≤(Nat.nth Nat.Prime) i) (big : (Nat.nth Nat.Prime) i<8192) :
    2*((Nat.nth Nat.Prime) (i+12))^2 ≤ ((Nat.nth Nat.Prime) i)^3 := by
  have use (a b u : ℕ) (L : List ℕ) (lo : a≤(Nat.nth Nat.Prime) i) (hi : (Nat.nth Nat.Prime) i<b)
      (len : L.length=12) (ps : ∀ q∈L, q.Prime)
      (order : L.Pairwise (· < ·)) (range : ∀ q∈L, b≤q ∧ q≤u)
      (bu : b≤u) (numeric : 2*u^2≤a^3) : 2*((Nat.nth Nat.Prime) (i+12))^2≤((Nat.nth Nat.Prime) i)^3 := by
    have w := list_window i L ps order (fun q h => hi.trans_le (range q h).1) u (fun q h => (range q h).2) (hi.le.trans bu)
    rw [len] at w
    exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left w 2)).trans (numeric.trans (Nat.pow_le_pow_left lo 3))
  by_cases h0 : (Nat.nth Nat.Prime) i < 250
  · refine use 64 250 313 [251,257,263,269,271,277,281,283,293,307,311,313] (by omega) (by omega) (by decide) ?_ ?_ ?_ (by decide) (by decide)
    · intro q mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
    · decide +kernel
    · intro q mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  by_cases h1 : (Nat.nth Nat.Prime) i < 2000
  · refine use 250 2000 2087 [2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087] (by omega) (by omega) (by decide) ?_ ?_ ?_ (by decide) (by decide)
    · intro q mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
    · decide +kernel
    · intro q mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine use 2000 8192 8291 [8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291] (by omega) (by omega) (by decide) ?_ ?_ ?_ (by decide) (by decide)
  · intro q mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
  · decide +kernel
  · intro q mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
end OMA.PrimePrefixGap

open Nat Finset OMA.S_oeis_a076614
namespace OMA.PrimePrefixGap
set_option maxRecDepth 10000 in
theorem small_prefix :
    (Nat.nth Nat.Prime) 18=67 ∧ (∀ i < 18, 4 ≤ i → S 2 (i+13) <  S 4 (i+1)) ∧
    (∀ i < 4, ∀ l, 4 ≤ l → Even l → S 2 (i+13)≠S l (i+1)) ∧
    S 2 5=208 ∧ S 4 17%128=96 ∧
    (∀ t : Fin 8, Even (6+t.val) → S (6+t.val) 17%32=16) := by
  let table : Array ℕ := #[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]
  let Q (i : ℕ) : ℕ := (table[i]?).getD 0
  let E (k n : ℕ) := ∑ i ∈ Finset.range n, (Q i)^k
  have pp : ∀ i : Fin 32, Nat.Prime (Q i.val) := by decide +kernel
  have ix : ∀ i : Fin 32, Nat.count Nat.Prime (Q i.val)=i.val := by decide +kernel
  have lookup (i : ℕ) (hi : i < 32) : (Nat.nth Nat.Prime) i=Q i :=
    (congrArg (Nat.nth Nat.Prime) (ix ⟨i,hi⟩).symm).trans (Nat.nth_count (pp ⟨i,hi⟩))
  have evals (k n : ℕ) (hn : n ≤ 32) : S k n = E k n := by
    unfold S
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    change ((Nat.nth Nat.Prime) i)^k=(Q i)^k
    rw [lookup i (by omega)]
  refine ⟨(lookup 18 (by decide)).trans (by decide),?_,?_,?_,?_,?_⟩
  · have h : ∀ i : Fin 18, 4 ≤ i.val → E 2 (i.val+13) <  E 4 (i.val+1) := by decide +kernel
    intro i hi low; rw [evals _ _ (by omega),evals _ _ (by omega)]; exact h ⟨i,hi⟩ low
  · have v : ∀ i : Fin 4, E 2 (i.val+13) <  2^14 := by decide +kernel
    have b : ∀ i : Fin 4, ∀ l : Fin 14, 4 ≤ l.val → l.val%2=0 → E 2 (i.val+13)≠E l.val (i.val+1) := by decide +kernel
    intro i hi l hl even eq
    have lo : 2^l  ≤  S l (i+1) := by
      have z : ((Nat.nth Nat.Prime) 0)^l  ≤  S l (i+1) := Finset.single_le_sum (f:=fun j => ((Nat.nth Nat.Prime) j)^l) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show 0 < i+1 by omega))
      simpa [Nat.nth_prime_zero_eq_two] using z
    rw [←eq,evals _ _ (by omega)] at lo
    have lt : l < 14 := by
      by_contra! large
      have lb := Nat.pow_le_pow_right (by decide : 0 < 2) large
      exact (not_lt_of_ge (lb.trans lo)) (v ⟨i,hi⟩)
    rw [evals _ _ (by omega),evals _ _ (by omega)] at eq
    exact b ⟨i,hi⟩ ⟨l,lt⟩ hl (Nat.even_iff.mp even) eq
  · rw [evals _ _ (by decide)]; decide +kernel
  · rw [evals _ _ (by decide)]; decide +kernel
  · have h : ∀ t : Fin 8, (6+t.val)%2=0 → E (6+t.val) 17%32=16 := by decide +kernel
    intro t hEven; rw [evals _ _ (by decide)]; exact h t (Nat.even_iff.mp hEven)

end OMA.PrimePrefixGap

open Nat Finset OMA.S_oeis_a076614 OMA.R_oeis_a076614_R1
namespace OMA.PrimePrefixGap
theorem odd_eighth {r : ℕ} (odd : r%2=1) : r^8 ≡ 1 [MOD 32] := by
  have ht : ∀ v : Fin 32, v.val%2=1 → v.val^8 %32=1 := by decide +kernel
  have od := (Nat.mod_mod_of_dvd r (by decide : 2∣32)).trans odd
  have h : r%32  < 32 := Nat.mod_lt _ (by decide)
  have rr : r ≡ r%32 [MOD 32] := by simp [Nat.ModEq]
  exact (rr.pow 8).trans (show (r%32)^8≡1 [MOD 32] from ht ⟨r%32,h⟩ od)

theorem seventeen_residue {k : ℕ} (hk : 6 ≤ k) (ek : Even k) : S k 17%32=16 := by
  let t := (k-6)%8
  have bound : t < 8 := Nat.mod_lt _ (by decide)
  have ex : k=(6+t)+8*((k-6)/8) := by dsimp [t]; omega
  have ev : Even (6+t) := Nat.even_iff.mpr (by have := Nat.even_iff.mp ek; dsimp [t]; omega)
  have he := small_prefix.2.2.2.2.2 ⟨t,bound⟩ ev
  have eq : S k 17 ≡ S (6+t) 17 [MOD 32] := by
    unfold S
    apply Nat.ModEq.sum
    intro i _
    by_cases zero : i=0
    · subst i; rw [Nat.nth_prime_zero_eq_two]
      have a : 2^k ≡0 [MOD 32] := Nat.modEq_zero_iff_dvd.mpr (show 2^5∣2^k from Nat.pow_dvd_pow 2 (by omega))
      have b : 2^(6+t)≡0 [MOD 32] := Nat.modEq_zero_iff_dvd.mpr (show 2^5∣2^(6+t) from Nat.pow_dvd_pow 2 (by omega))
      exact a.trans b.symm
    · let p := (Nat.nth Nat.Prime) i
      have odd := odd_nth_prime (i:=i) (by omega)
      have a : p^(8*((k-6)/8))≡1 [MOD 32] := by
        rw [pow_mul]; simpa only [one_pow] using (odd_eighth odd).pow ((k-6)/8)
      change p^k ≡ p^(6+t) [MOD 32]
      calc p^k = p^(6+t)*p^(8*((k-6)/8)) := by rw [←pow_add]; exact congrArg (p^·) ex
           _ ≡ p^(6+t)*1 [MOD 32] := a.mul_left _
           _ = _ := Nat.mul_one _
  change S k 17%32=S (6+t) 17%32 at eq
  exact Eq.trans eq he

theorem no_single_17 {k l : ℕ} (hk : 4 ≤ k) (ek : Even k) (kl : k < l) (el : Even l) : S k 17≠S l 1 := by
  have one : S l 1=2^l := by simp [S,Nat.nth_prime_zero_eq_two]
  intro eq; rw [one] at eq
  by_cases four : k=4
  · subst k
    have val := small_prefix.2.2.2.2.1
    rw [eq] at val
    by_cases six : l=6
    · subst l; norm_num at val
    · have high : 7 ≤ l := by obtain ⟨d,hd⟩ := el; omega
      have z : 2^l%128=0 := Nat.mod_eq_zero_of_dvd (show 2^7∣2^l from Nat.pow_dvd_pow 2 high)
      omega
  · have h6 : 6 ≤ k := by obtain ⟨d,hd⟩ := ek; omega
    have v := seventeen_residue h6 ek
    rw [eq] at v
    have z : 2^l%32=0 := Nat.mod_eq_zero_of_dvd (show 2^5∣2^l from Nat.pow_dvd_pow 2 (by omega))
    omega
end OMA.PrimePrefixGap

open Nat Finset OMA.S_oeis_a076614 OMA.R_oeis_a076614_R1
namespace OMA.PrimePrefixGap
/-- With at least five terms at the fourth power, twelve additional prime squares
still do not exceed the sum of fourth powers. -/
theorem gap12_strict (i : ℕ) (hi : 4 ≤ i) : S 2 (i+13)  <  S 4 (i+1) := by
  by_cases small : (Nat.nth Nat.Prime) i  <  64
  · have ii : i < 18 := by
      by_contra! late
      have bound := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone late
      change (Nat.nth Nat.Prime) 18 ≤ (Nat.nth Nat.Prime) i at bound
      rw [small_prefix.1] at bound; omega
    exact small_prefix.2.1 i ii hi
  have index := Nat.add_two_le_nth_prime i
  change i+2 ≤ (Nat.nth Nat.Prime) i at index
  have top := upper 2 (i+12)
  have bot := term_le 4 i
  apply lt_of_le_of_lt top
  apply lt_of_lt_of_le _ bot
  by_cases large : 8192  ≤  (Nat.nth Nat.Prime) i
  · have b := upper_twelfth i large
    have pp := Nat.pow_le_pow_left b 2
    have len : i+12+1 < 2*(Nat.nth Nat.Prime) i := by omega
    have ppos := (Nat.prime_nth_prime (i+12)).pos
    change 0 < (Nat.nth Nat.Prime) (i+12) at ppos
    have lt := Nat.mul_lt_mul_of_pos_right len (Nat.pow_pos (n:=2) ppos)
    have le := Nat.mul_le_mul_left (2*(Nat.nth Nat.Prime) i) pp
    have up := Nat.mul_le_mul_right (((Nat.nth Nat.Prime) i)^3) large
    nlinarith only [lt,le,up]
  · have h := range_certs i (by omega) (by omega)
    have ppos := (Nat.prime_nth_prime (i+12)).pos
    change 0 < (Nat.nth Nat.Prime) (i+12) at ppos
    have le := Nat.mul_lt_mul_of_pos_right (show i+12+1 < 2*(Nat.nth Nat.Prime) i by omega) (Nat.pow_pos (n:=2) ppos)
    have hh := Nat.mul_le_mul_left ((Nat.nth Nat.Prime) i) h
    nlinarith only [le,hh]
theorem no_square_gap12 (i l : ℕ) (hl : 4 ≤ l) (ev : Even l) : S 2 (i+13)≠S l (i+1) := by
  by_cases small : i < 4
  · exact small_prefix.2.2.1 i small l hl ev
  have h := gap12_strict i (by omega)
  exact Nat.ne_of_lt (h.trans_le ((sum_strict_exponent (n:=i+1) (by omega)).monotone hl))
end OMA.PrimePrefixGap

open Nat Finset OMA.S_oeis_a076614 OMA.R_oeis_a076614_R1
namespace OMA.PrimePrefixGap
theorem mod16 (k b : ℕ) (hk : 4 ≤ k) (four : 4∣k) : S k (b+1) ≡ b [MOD 16] := by
  apply sum_mod_of_terms
  · rw [Nat.nth_prime_zero_eq_two]
    exact Nat.modEq_zero_iff_dvd.mpr (show 2^4∣2^k from Nat.pow_dvd_pow 2 hk)
  · intro i hi
    have oo := odd_nth_prime hi
    let p := (Nat.nth Nat.Prime) i
    have ht : ∀ v : Fin 16, v.val%2=1 → v.val^4%16=1 := by decide +kernel
    have od := (Nat.mod_mod_of_dvd p (by decide : 2∣16)).trans oo
    have h : p%16  < 16 := Nat.mod_lt _ (by decide)
    have rr : p ≡ p%16 [MOD 16] := by simp [Nat.ModEq]
    have fourpow := (rr.pow 4).trans (show (p%16)^4≡1 [MOD 16] from ht ⟨p%16,h⟩ od)
    obtain ⟨w,rfl⟩ := four
    rw [pow_mul]; simpa only [one_pow] using fourpow.pow w

theorem collision_65520 {k l n m : ℕ} (hm : 6 ≤ m) (mn : m < n) (hk : 12 ≤ k) (hl : 12 ≤ l)
    (dk : 12∣k) (dl : 12∣l) (eq : S k n=S l m) : 65520∣n-m := by
  have get (u a q : ℕ) (hu : u < m) (pa : ((Nat.nth Nat.Prime) u)^a=q) (ak : a ≤ k) (al : a ≤ l)
      (div : Nat.totient q∣12) : n ≡ m [MOD q] := by
    have perm : Nat.totient (((Nat.nth Nat.Prime) u)^a)∣12 := pa.symm ▸ div
    have h := collision_residue eq u a ak al (perm.trans dk) (perm.trans dl)
    rw [if_pos hu,if_pos (hu.trans mn),pa] at h
    exact Nat.ModEq.add_right_cancel' 1 h
  have p1 : (Nat.nth Nat.Prime) 1=3 := Nat.nth_prime_one_eq_three
  have p2 : (Nat.nth Nat.Prime) 2=5 := Nat.nth_prime_two_eq_five
  have p3 : (Nat.nth Nat.Prime) 3=7 := Nat.nth_prime_three_eq_seven
  have p5 : (Nat.nth Nat.Prime) 5=13 := by
    have y := Nat.nth_count (by decide : Nat.Prime 13)
    exact (congrArg (Nat.nth Nat.Prime) (show 5=Nat.count Nat.Prime 13 by decide)).trans y
  have nine := get 1 2 9 (by omega) (by rw [p1]; decide) (by omega) (by omega) (by decide)
  have five := get 2 1 5 (by omega) (by rw [p2]; decide) (by omega) (by omega) (by decide)
  have seven := get 3 1 7 (by omega) (by rw [p3]; decide) (by omega) (by omega) (by decide)
  have thirteen := get 5 1 13 (by omega) (by rw [p5]; decide) (by omega) (by omega) (by decide)
  have mod1 := mod16 k (n-1) (by omega) ((show 4∣12 by decide).trans dk)
  have mod2 := mod16 l (m-1) (by omega) ((show 4∣12 by decide).trans dl)
  rw [show n-1+1=n by omega,eq] at mod1
  rw [show m-1+1=m by omega] at mod2
  have sixteen : n ≡ m [MOD 16] := by
    have h := (mod1.symm.trans mod2).add_right 1
    rwa [show n-1+1=n by omega,show m-1+1=m by omega] at h
  have a := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16 9)).mp ⟨sixteen,nine⟩
  have b := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 144 5)).mp ⟨a,five⟩
  have c := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 720 7)).mp ⟨b,seven⟩
  have e := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 5040 13)).mp ⟨c,thirteen⟩
  exact (Nat.modEq_iff_dvd' mn.le).mp e.symm
end OMA.PrimePrefixGap

open Nat Finset OMA.S_oeis_a076614 OMA.R_oeis_a076614_R1
namespace OMA.PrimePrefixGap
theorem never_even_160 {k n : ℕ} (hk : 1 ≤ k) (ev : Even k) (hn : 1 ≤ n) : S k n≠160 := by
  have k2 : 2 ≤ k := by obtain ⟨j,eq⟩ := ev; omega
  intro hit
  by_cases big : 5 ≤ n
  · have a := (sum_strict_length 2).monotone big
    have b := (sum_strict_exponent (n:=n) hn).monotone k2
    have z := small_prefix.2.2.2.1; omega
  have p : 2^k ≤ S k n := by
    have a := (sum_strict_length k).monotone hn
    simpa [S,Nat.nth_prime_zero_eq_two] using a
  have k8 : k < 8 := by
    by_contra! hi
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    norm_num at b; omega
  have small : ∀ v : Fin 5, ∀ t : Fin 8, t.val%2=0 → S t.val v.val≠160 := by
    intro v t
    fin_cases v <;> fin_cases t <;> norm_num [S,Finset.sum_range_succ,Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three,Nat.nth_prime_two_eq_five,Nat.nth_prime_three_eq_seven]
  exact small ⟨n,by omega⟩ ⟨k,k8⟩ (Nat.even_iff.mp ev) hit
end OMA.PrimePrefixGap

open Nat Finset OMA.S_oeis_a076614 OMA.R_oeis_a076614_R1
namespace OMA.PrimePrefixGap
theorem never_208 (l : ℕ) : 2^l≠208 := by
  intro eq
  by_cases h : l ≤ 7
  · have b := Nat.pow_le_pow_right (by decide : 0 < 2) h; norm_num at b; omega
  · have b := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ l by omega); norm_num at b; omega

theorem length_floor {k l n m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (kl : k < l) (mn : m < n)
    (ek : Even k) (el : Even l) (eq : S k n=S l m) :
    m+(if m=1 then (if k=2 then 28 else 40) else (if k=2 then 36 else 24))  ≤  n := by
  obtain ⟨i,rfl⟩ : ∃ i, m=i+1 := ⟨m-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
  have z3 := mod_three_collision eq hk (by omega) ek el
  have nj : 1  <  j+1 := by omega
  simp only [if_pos nj] at z3
  have z8 := (OMA.PrimePrefixGap.mod_eight ek j).symm
  rw [eq] at z8
  have z := z8.trans (OMA.PrimePrefixGap.mod_eight el i)
  change (2^k+j)%8=(2^l+i)%8 at z
  have l4 : 4 ≤ l := by
    obtain ⟨u,hu⟩ := ek; obtain ⟨v,hv⟩ := el; omega
  rw [Nat.add_mod (2^l),OMA.PrimePrefixGap.zero_mod (by omega : 3 ≤ l)] at z
  by_cases two : k=2
  · subst k; norm_num at z
    by_cases zero : i=0
    · subst i; simp at ⊢
      change (j+1+0)%3=(1+1)%3 at z3
      by_contra! bad
      have jj : j=4 := by omega
      subst j
      rw [show S l (0+1)=2^l by simp [S,Nat.nth_prime_zero_eq_two]] at eq
      exact never_208 l (eq.symm.trans small_prefix.2.2.2.1)
    · have mi : 1 < i+1 := by omega
      simp only [if_pos mi] at z3
      change (j+1+1)%3=(i+1+1)%3 at z3
      simp only [show i+1≠1 by omega,if_false,if_true] at ⊢
      by_contra! bad
      have gap : j+1=i+13 := by omega
      exact no_square_gap12 i l l4 el (gap ▸ eq)
  · have k4 : 4 ≤ k := by obtain ⟨u,hu⟩ := ek; omega
    rw [Nat.add_mod (2^k),OMA.PrimePrefixGap.zero_mod (by omega : 3 ≤ k)] at z
    by_cases zero : i=0
    · subst i; simp [two] at ⊢
      change (j+1+0)%3=(1+1)%3 at z3
      by_contra! bad
      have jj : j=16 := by omega
      subst j
      exact no_single_17 k4 ek kl el eq
    · have mi : 1 < i+1 := by omega
      simp only [if_pos mi] at z3
      change (j+1+1)%3=(i+1+1)%3 at z3
      simp only [show i+1≠1 by omega,if_false,two]; omega
end OMA.PrimePrefixGap

namespace OMA.R_oeis_a076614_R1_H1_R3
open Nat Finset OMA.S_oeis_a076614 OMA.PrimePrefixGap
/-- Pure powers of two. Any remaining length exceeds the excluded short strips
and satisfies every admissible Euler congruence, including the entering prime. -/
def H1 : Prop := ∀ k l n : ℕ, 1 ≤ k → k < l → Even k → Even l →
    1+(if k=2 then 28 else 40) ≤ n →
    (∀ u a : ℕ, a ≤ k → a ≤ l → Nat.totient ((Nat.nth Nat.Prime u)^a) ∣ k →
      Nat.totient ((Nat.nth Nat.Prime u)^a) ∣ l →
      n+(if u < 1 then 1 else 0) ≡ 1+(if u < n then 1 else 0) [MOD (Nat.nth Nat.Prime u)^a]) →
    S k n ≠ 2^l

/-- Prefixes with at least two primes. For fixed k and offset the right-hand
prefix lies in an effective finite search range. Sparse exponents can impose
much stronger restrictions on the offset. -/
def H2 : Prop := ∀ k l n m : ℕ, 1 ≤ k → 2 ≤ m → k < l → Even k → Even l →
    m+(if k=2 then 36 else 24) ≤ n →
    Nat.nth Nat.Prime (m-1) ≤ (n-m+1)*(2^(n-m))^k →
    (∀ u a : ℕ, a ≤ k → a ≤ l → Nat.totient ((Nat.nth Nat.Prime u)^a) ∣ k →
      Nat.totient ((Nat.nth Nat.Prime u)^a) ∣ l →
      n+(if u < m then 1 else 0) ≡ m+(if u < n then 1 else 0) [MOD (Nat.nth Nat.Prime u)^a]) →
    (6 ≤ m → 12 ∣ k → 12 ∣ l → 65520 ∣ n-m) → S k n ≠ S l m

theorem main : H1 → H2 → OMA.R_oeis_a076614_R1.H1 := by
  intro single multi k n l m hk hm kl mn ek el _ eq
  have floor := length_floor hk hm kl mn ek el eq
  have mods := collision_residue eq
  by_cases one : m=1
  · subst m
    simp only [if_true] at floor
    have neq := single k l n hk kl ek el floor mods
    have final : S l 1=2^l := by simp [S,Nat.nth_prime_zero_eq_two]
    exact (neq (eq.trans final)).elim
  · have shift : k+2 ≤ l := by obtain ⟨a,ha⟩ := ek; obtain ⟨b,hb⟩ := el; omega
    have form : S k (m-1+(n-m)+1)=S l (m-1+1) := by
      rwa [show m-1+(n-m)+1=n by omega,show m-1+1=m by omega]
    have bound := effective_index_bound shift form
    simp only [one,if_false] at floor
    have div (six : 6 ≤ m) (dk : 12∣k) (dl : 12∣l) := collision_65520 six mn
      (Nat.le_of_dvd (by omega : 0<k) dk) (Nat.le_of_dvd (by omega : 0<l) dl) dk dl eq
    exact (multi k l n m hk (by omega) kl ek el floor bound mods div eq).elim
end OMA.R_oeis_a076614_R1_H1_R3
