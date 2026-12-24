import OMAReductions.R_oeis_a055078_R1_H2_R1
import Mathlib

-- Reduction oeis-a055078.R1.H2.R1.H2.R1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A055078
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ee18773896eff73310dbbe3b82e27db6cf4743f4/reductions/oeis-a055078.R1.H2.R1.lean

/-!
# A finite fourfold sumset and the remaining prime-square problems

The theorem interval verifies every n from 4 through 4043944. A bit in
layer k denotes a sum of k entries (p²−1)/24. The proof extracts a
list from the bit and verifies primality independently of the search.

For the tail, using 1 as a padding square accounts for shorter lists.
Residues modulo 24 rule out 2. If 3 occurs then it occurs three times,
and 3²+3²+3² can be replaced with 5²+1²+1².

The residue class n ≡ 3 modulo 5 has a further restriction. A 5 in the
list leaves n-1 as a sum of at most three terms. Otherwise each summand
is 0 or 2 modulo 5, so all four must be 2. The two tail hypotheses are
unbounded.
-/

namespace OMA.R_oeis_a055078_R1_H2_R1_H2_R1

/-- A four-square problem with 1 available as a pad. Small primes are allowed. -/
def H1 : Prop :=
  ∀ n : ℕ, 4043944 < n → n%5 ≠ 3 →
    ∃ a b c d : ℕ, (a=1 ∨ a.Prime) ∧ (b=1 ∨ b.Prime) ∧
      (c=1 ∨ c.Prime) ∧ (d=1 ∨ d.Prime) ∧ a^2+b^2+c^2+d^2=24*n+4

/-- Outside a three-term translate, all four primes in this class
must be 2 or 3 modulo 5. -/
def H2 : Prop :=
  ∀ n : ℕ, 4043944 < n → n%5=3 →
    (¬∃ l : List ℕ, l.length ≤ 3 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧
      (l.map (fun p => (p^2-1)/24)).sum = n-1) →
    ∃ a b c d : ℕ, (∀ p ∈ [a,b,c,d], p.Prime ∧ p^2%5=4) ∧
      a^2+b^2+c^2+d^2=24*n+4

theorem standard {p : ℕ} (pr : p.Prime) (hp : 5 ≤ p) : p^2%24=1 := by
  have two : ¬2 ∣ p := fun h => (Nat.dvd_prime pr |>.mp h).elim (by omega) (by omega)
  have three : ¬3 ∣ p := fun h => (Nat.dvd_prime pr |>.mp h).elim (by omega) (by omega)
  have eq : p^2%24=(p%24)^2%24 := Nat.pow_mod _ _ _
  have table : ∀ d : ℕ, d<24 → ¬2 ∣ d → ¬3 ∣ d → d^2%24=1 := by decide +kernel
  exact eq.trans (table _ (by omega) (by omega) (by omega))

private theorem item {p : ℕ} (gp : p=1 ∨ p.Prime) (sp : p^2%24=1) :
    ∃ l : List ℕ, l.length ≤ 1 ∧ (∀ x ∈ l, x.Prime ∧ 5 ≤ x) ∧
    24*(l.map (fun x => (x^2-1)/24)).sum+1=p^2 := by
  rcases gp with rfl|hp
  · exact ⟨[],by decide,by simp,by decide⟩
  have big : 5 ≤ p := by
    by_contra! sm
    interval_cases p <;> revert sp hp <;> decide
  refine ⟨[p],by simp,by simp [hp,big],?_⟩
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  omega

private theorem shape {p : ℕ} (h : p=1 ∨ p.Prime) :
    p^2=4 ∨ p^2=9 ∨ p^2%24=1 := by
  rcases h with h|h
  · rw [h];decide
  by_cases u : 5 ≤ p
  · exact .inr (.inr (standard h u))
  interval_cases p <;> revert h <;> decide

set_option maxHeartbeats 2200000 in
theorem convert_four {n a b c d : ℕ} (ha : a=1 ∨ a.Prime) (hb : b=1 ∨ b.Prime)
    (hc : c=1 ∨ c.Prime) (hd : d=1 ∨ d.Prime) (e : a^2+b^2+c^2+d^2=24*n+4) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧
      (l.map (fun p => (p^2-1)/24)).sum = n := by
  have normal : ∃ i j k t : ℕ, (i=1 ∨ i.Prime) ∧ (j=1 ∨ j.Prime) ∧
      (k=1 ∨ k.Prime) ∧ (t=1 ∨ t.Prime) ∧ i^2%24=1 ∧ j^2%24=1 ∧ k^2%24=1 ∧ t^2%24=1 ∧
      i^2+j^2+k^2+t^2=24*n+4 := by
    have classify : (a^2%24=1 ∧ b^2%24=1 ∧ c^2%24=1 ∧ d^2%24=1) ∨
        (a^2%24=1 ∧ a^2+27=24*n+4) ∨ (b^2%24=1 ∧ b^2+27=24*n+4) ∨
        (c^2%24=1 ∧ c^2+27=24*n+4) ∨ (d^2%24=1 ∧ d^2+27=24*n+4) := by
      rcases shape ha with u|u|u <;> rcases shape hb with v|v|v <;>
        rcases shape hc with w|w|w <;> rcases shape hd with z|z|z <;>
        first
        | exfalso; omega
        | exact Or.inl ⟨u,v,w,z⟩
        | exact Or.inr (Or.inl ⟨u,by omega⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨v,by omega⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w,by omega⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨z,by omega⟩)))
    rcases classify with ⟨u,v,w,z⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · exact ⟨a,b,c,d,ha,hb,hc,hd,u,v,w,z,e⟩
    · exact ⟨a,5,1,1,ha,by decide,by decide,by decide,u,by decide,by decide,by decide,by omega⟩
    · exact ⟨b,5,1,1,hb,by decide,by decide,by decide,u,by decide,by decide,by decide,by omega⟩
    · exact ⟨c,5,1,1,hc,by decide,by decide,by decide,u,by decide,by decide,by decide,by omega⟩
    · exact ⟨d,5,1,1,hd,by decide,by decide,by decide,u,by decide,by decide,by decide,by omega⟩
  obtain ⟨i,j,k,t,pi,pj,pk,pt,si,sj,sk,st,h⟩ := normal
  obtain ⟨I,li,ai,ei⟩ := item pi si
  obtain ⟨J,lj,aj,ej⟩ := item pj sj
  obtain ⟨K,lk,ak,ek⟩ := item pk sk
  obtain ⟨T,lt,at',et⟩ := item pt st
  refine ⟨I++J++K++T,?_,?_,?_⟩
  · simp only [List.length_append];omega
  · simp only [List.forall_mem_append];exact ⟨⟨⟨ai,aj⟩,ak⟩,at'⟩
  · simp only [List.map_append,List.sum_append];omega

/- A finite covering by four summands, with repetition allowed. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem interval {n : ℕ} (lo : 4 ≤ n) (hi : n ≤ 4043944) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧
      (l.map (fun p => (p^2-1)/24)).sum = n := by
  let pool : List ℕ :=
    [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,
     67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,
     149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,
     233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,
     331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,
     431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,
     523,541,547,557,563,587,607,631,653,677,709,739,761,797,823,853,
     877,907,937,967,991,1019,1039,1063,1093,1117,1153,1187,1217,1237,1279,1297,
     1319,1367,1409,1433,1453,1483,1499,1543,1567,1597,1613,1637,1669,1709,1741,1777,
     1801,1847,1873,1901,1933,1979,1999,2027,2063,2087,2113,2141,2179,2221,2251,2281,
     2309,2341,2371,2389,2417,2447,2477,2539,2557,2609,2647,2671,2689,2711,2731,2767,
     2797,2833,2857,2897,2927,2963,3001,3037,3067,3109,3163,3187,3217,3253,3299,3319,
     3343,3371,3407,3457,3469,3517,3539,3559,3593,3623,3659,3691,3719,3761,3793,3823,
     3853,3889,3919,3943,4001,4019,4051,4091,4127,4153,4201,4229,4253,4273,4327,4357,
     4397,4441,4463,4507,4523,4567,4603,4643,4663,4703,4733,4787,4801,4861,4903,4933,
     4957,4987,5009,5039,5081,5107,5153,5189,5231,5273,5303,5347,5393,5417,5441,5477,
     5503,5527,5569,5623,5651,5669,5701,5741,5783,5813,5843,5861,5881,5927,5987,6037,
     6067,6091,6131,6163,6203,6229,6269,6299,6323,6353,6373,6421,6469,6521,6553,6577,
     6619,6661,6691,6719,6763,6793,6829,6863,6899,6947,6967,6991,7019,7057,7109,7151,
     7193,7219,7247,7307,7333,7393,7451,7481,7507,7537,7559,7583,7607,7649,7687,7717]
  let valid := fun v : ℕ =>
    if v ≤ 90 then decide (v.Prime ∧ 5 ≤ v)
    else decide (v < 90^2 ∧ v.gcd (Nat.factorial 90) = 1)
  have checks : pool.all valid = true := by unfold pool valid;decide +kernel
  have sound (v : ℕ) (h : v ∈ pool) : v.Prime ∧ 5 ≤ v := by
    have htest := List.all_eq_true.mp checks v h
    unfold valid at htest
    split at htest
    · exact of_decide_eq_true htest
    obtain ⟨bound,one⟩ := of_decide_eq_true htest
    refine ⟨?_,by omega⟩
    by_contra np
    have e := Nat.minFac_sq_le_self (by omega : 0 < v) np
    have lt : v.minFac < 90 := by
      by_contra! ge
      exact bound.not_ge ((Nat.pow_le_pow_left ge 2).trans e)
    have hp := Nat.minFac_prime (show v≠1 by omega)
    have z := Nat.dvd_gcd (Nat.minFac_dvd v) (Nat.dvd_factorial hp.pos lt.le)
    rw [one] at z
    exact hp.ne_one (Nat.eq_one_of_dvd_one z)
  let cost := fun p : ℕ => (p^2-1)/24
  let add := fun (b : ℕ) (l : List ℕ) => l.foldr (fun p k => (b <<< cost p) ||| k) 0
  let masks : ℕ → ℕ := Nat.rec 1 (fun _ b => add b pool)
  have full : (masks 4 >>> 4) &&& ((1 <<< 4043941)-1) = (1 <<< 4043941)-1 := by
    unfold masks add pool cost
    decide +kernel
  have takeOne (l : List ℕ) (b v : ℕ) (h : (add b l).testBit v=true) :
      ∃ p ∈ l, cost p ≤ v ∧ b.testBit (v-cost p)=true := by
    induction l with
    | nil => simp [add] at h
    | cons p s ih =>
      change ((b <<< cost p) ||| add b s).testBit v=true at h
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        exact ⟨p,List.mem_cons_self,h⟩
      obtain ⟨q,m,h⟩ := ih h
      exact ⟨q,List.mem_cons_of_mem _ m,h⟩
  have extract (k v : ℕ) (h : (masks k).testBit v=true) :
      ∃ l : List ℕ, l.length=k ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map cost).sum=v := by
    induction k generalizing v with
    | zero =>
      change (1:ℕ).testBit v=true at h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨[],rfl,by simp,h.symm⟩
    | succ k ih =>
      obtain ⟨p,m,le,t⟩ := takeOne pool (masks k) v h
      obtain ⟨s,hs,sp,sv⟩ := ih _ t
      refine ⟨p::s,by simp [hs],?_,?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|w
        · exact sound _ m
        · exact sp _ w
      · rw [List.map_cons,List.sum_cons,sv,Nat.add_sub_of_le le]
  have bit (b i : ℕ) (h : i<b) : ((1 <<< b)-1 : ℕ).testBit i=true := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true h
  have f := congrArg (fun z : ℕ => z.testBit (n-4)) full
  rw [Nat.testBit_and,Nat.testBit_shiftRight,bit 4043941 (n-4) (by omega),Bool.and_true,
    show 4+(n-4)=n by omega] at f
  obtain ⟨s,h,p,t⟩ := extract 4 n f
  exact ⟨s,h.le,p,t⟩

theorem main : H1 → H2 → OMA.R_oeis_a055078_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases small : n ≤ 4043944
  · exact interval (by omega) small
  have hi : 4043944 < n := by omega
  by_cases h : n%5=3
  · by_cases sub : ∃ l : List ℕ, l.length ≤ 3 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧
        (l.map (fun p => (p^2-1)/24)).sum=n-1
    · obtain ⟨l,len,prs,t⟩ := sub
      refine ⟨5::l,by simp;omega,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|m
        · decide
        · exact prs _ m
      · rw [List.map_cons,List.sum_cons,t];omega
    obtain ⟨a,b,c,d,p,e⟩ := h2 n hi h sub
    exact convert_four (a:=a) (b:=b) (c:=c) (d:=d) (.inr (p a (by simp)).1) (.inr (p b (by simp)).1)
      (.inr (p c (by simp)).1) (.inr (p d (by simp)).1) e
  obtain ⟨a,b,c,d,pa,pb,pc,pd,e⟩ := h1 n hi h
  exact convert_four pa pb pc pd e

end OMA.R_oeis_a055078_R1_H2_R1_H2_R1
