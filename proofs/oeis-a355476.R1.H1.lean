import OMAReductions.R_oeis_a355476_R1
import Mathlib

-- Step oeis-a355476.R1.H1
-- Credit: @Valdemar1703
-- Source: https://github.com/sunidhiashtekar/open-math-agents/blob/07a650faea83bfa4c30371581e78e34dc059bae2/reductions/oeis-a355476.R1.H1.R1.lean (LeftToSolve #226453)
-- Source: https://github.com/sunidhiashtekar/open-math-agents/blob/07a650faea83bfa4c30371581e78e34dc059bae2/proofs/oeis-a355476.R1.H1.R1.H1.lean (LeftToSolve #226453)
-- Credit: @sunidhiashtekar for the descent plan recorded on the A355476 desk,
-- reduction and factorial seed, @jh005479-sudo for the propagation of recurrence.
-- This proof completes the transfer required by the reduction via two families
-- of prime multiples, with explicit dyadic bounds on the loss in each family.

/-!
# Recurrence via large visit counts at smaller bases

The first hypothesis isolates the exact factorial bound from multiplying the transition
ratios. The second asks for the quantitative transfer obtained by applying the divisor-count
rule to two families of prime multiples. The assembly uses the recurrence dichotomy of
@jh005479-sudo, adapted from their public proof at commit
1eb04f90bc656d2cf6d5167d058c406143988d52, with their local first-visit and padding lemmas.
-/

namespace Recurrence355476
open OMA.S_oeis_a355476 Nat Finset

private theorem propagate_recurrence :
    (∃ m : ℕ, ∀ B, ∃ i ≥ B, a (i+1) = m) → OMA.R_oeis_a355476_R1.H1 := by
  let past : ℕ → List ℕ := fun
    | 0 => []
    | n+1 => terms n

  let val (n:ℕ) : ℕ := a (n+1)
  let cnt (n x:ℕ) := (past n).count x

  have past_step (n:ℕ) : past (n+1)=val n::past n := by cases n <;> rfl

  have rule (n:ℕ) : val (n+1)=if cnt n (val n)=0 then (val n).divisors.card else (cnt n (val n)+1)*val n := by
    change OMA.S_oeis_a355476.next (past (n+1))=_
    rw [past_step]
    by_cases e:(past n).count (val n)=0 <;> simp [OMA.S_oeis_a355476.next,cnt,e]

  have positive (n:ℕ) : 0< val n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [rule];split_ifs
      · exact card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr ih.ne'⟩
      · positivity

  have count_step (n x:ℕ) : cnt (n+1) x=cnt n x+(if val n=x then 1 else 0) := by
    dsimp [cnt];rw [past_step];by_cases e:val n=x
    · simp [e]
    · simp [e]

  have mem_past (n x:ℕ) : x∈past n ↔ ∃i< n,val i=x := by
    induction n with
    | zero => simp [past]
    | succ n ih =>
      rw [past_step,List.mem_cons,ih]
      constructor
      · rintro (e|⟨i,hi,e⟩)
        · exact ⟨n,by omega,e.symm⟩
        · exact ⟨i,by omega,e⟩
      · rintro ⟨i,hi,e⟩
        by_cases eqn:i=n
        · subst i;exact Or.inl e.symm
        · exact Or.inr ⟨i,by omega,e⟩

  have count_pos (n x:ℕ) : 0< cnt n x ↔ ∃i< n,val i=x := List.count_pos_iff.trans (mem_past ..)

  have count_monotone (x:ℕ) : Monotone (fun n => cnt n x) := by
    apply monotone_nat_of_le_succ;intro n;rw [count_step];omega

  have first_div (x:ℕ) (seen:∃i,val i=x) : ∃n,val n=x ∧ val (n+1)=x.divisors.card := by
    classical
    let n := Nat.find seen
    have e : val n=x := Nat.find_spec seen
    have fresh : cnt n x=0 := by
      by_contra! h
      obtain ⟨i,ib,eqn⟩ := (count_pos n x).mp (by omega)
      exact Nat.find_min seen ib eqn
    exact ⟨n,e,by rw [rule,e,fresh,if_pos rfl]⟩

  have counts_grow {x:ℕ} (often:∀B,∃i≥ B,val i=x) (k:ℕ) : ∃n,k≤ cnt n x := by
    induction k with
    | zero => exact ⟨0,by omega⟩
    | succ k ih =>
      obtain ⟨n,b⟩ := ih
      obtain ⟨j,jn,e⟩ := often n
      have c : cnt n x≤ cnt j x := count_monotone x jn
      exact ⟨j+1,by rw [count_step,e,if_pos rfl];omega⟩

  have finite_multiple {x k:ℕ} (h:∃n,k≤ cnt n x) (kb:2≤ k) : ∃j,val j=k*x := by
    classical
    let i := Nat.find h
    have ip : 0< i := by
      by_contra! notpos
      have iz : i=0 := by omega
      have lo : k≤ cnt i x := Nat.find_spec h
      rw [iz] at lo
      change k≤0 at lo
      omega
    obtain ⟨t,et⟩ := Nat.exists_eq_succ_of_ne_zero ip.ne'
    have below : cnt t x< k := Nat.lt_of_not_ge (Nat.find_min h (show t< i by omega))
    have top : k≤ cnt (t+1) x := by have a : k≤ cnt i x := Nat.find_spec h;rw [et] at a;exact a
    rw [count_step] at top
    split_ifs at top with e
    · exact ⟨t+1,by rw [rule,e,if_neg (by omega : cnt t x≠0),show cnt t x+1=k by omega]⟩
    · omega

  have multiply_seen {x:ℕ} (often:∀B,∃i≥ B,val i=x) {k:ℕ} (kb:2≤ k) : ∃j,val j=k*x :=
    finite_multiple (counts_grow often k) kb

  have tau_power {p:ℕ} (pp:p.Prime) (k:ℕ) : (p^k).divisors.card=k+1 := by
    simp [Nat.divisors_prime_pow pp]

  have tau_prime {p:ℕ} (pp:p.Prime) : p.divisors.card=2 := by
    simpa using tau_power pp 1

  have padded (m:ℕ) (mp:0< m) : ∃u s:ℕ,0< u ∧ m∣u ∧ u.divisors.card=2^s := by
    let r := primorial m
    let E := 2^m-1
    have epos : 0< E := by have := m.lt_two_pow_self;dsimp [E];omega
    have zero : r≠0 := primorial_ne_zero _
    have md : m∣r^m := (Nat.dvd_pow_self_iff mp.ne' zero).mpr (by
      intro p hp
      obtain ⟨pp,div,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨pp,pp.dvd_primorial_iff.mpr (Nat.le_of_dvd mp div),zero⟩)
    have eplus : E+1=2^m := by dsimp [E];have := Nat.one_le_two_pow (n:=m);omega
    have cnt : (r^E).divisors.card=(2^m)^r.primeFactors.card := by
      rw [Nat.card_divisors (pow_ne_zero _ zero),Nat.primeFactors_pow r epos.ne']
      calc
        _ = ∏p∈r.primeFactors,2^m := by
          apply prod_congr rfl
          intro p hp
          obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
          have one := Nat.factorization_eq_one_of_squarefree (squarefree_primorial m) pp pd
          rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,one,mul_one,eplus]
        _ = _ := by simp
    exact ⟨r^E,m*r.primeFactors.card,Nat.pos_of_ne_zero (pow_ne_zero _ zero),
      md.trans (pow_dvd_pow _ (show m≤ E by dsimp [E];have := m.lt_two_pow_self;omega)),
      cnt.trans (pow_mul ..).symm⟩

  have seen_multiple {x v:ℕ} (_xp:0< x) (often:∀B,∃i≥ B,val i=x) (vp:0< v) (dv:x∣v) :
      ∃i,val i=v := by
    obtain ⟨k,e⟩ := dv
    by_cases k1:k=1
    · obtain ⟨i,_,eqn⟩ := often 0;exact ⟨i,by simpa only [e,k1,mul_one] using eqn⟩
    · have kn:k≠0 := by intro z;rw [e,z,mul_zero] at vp;omega
      simpa only [e,Nat.mul_comm x k] using multiply_seen often (show 2≤ k by omega)

  have image_often {m:ℕ} (inputs:∀B,∃x> B,(∃j,val j=x) ∧ x.divisors.card=m) :
      ∀B,∃j≥ B,val j=m := by
    intro B
    let bound := ∑i∈range B,val i
    obtain ⟨x,lb,seen,num⟩ := inputs bound
    obtain ⟨n,e,after⟩ := first_div _ seen
    have large : B≤ n := by
      by_contra! small
      have := Finset.single_le_sum (f:=val) (fun i _ => Nat.zero_le _) (mem_range.mpr small)
      change val n≤ bound at this
      omega
    exact ⟨n+1,by omega,after.trans num⟩

  have recover_two {m:ℕ} (mp:0< m) (often:∀B,∃i≥ B,val i=m) : ∀B,∃i≥ B,val i=2 := by
    obtain ⟨u,s,up,mu,du⟩ := padded m mp
    have twopow : ∀B,∃i≥ B,val i=2^(s+1) := by
      apply image_often
      intro B
      obtain ⟨q,lb,pq⟩ := Nat.exists_infinite_primes (B+u+1)
      have high : B< u*q := by have := Nat.le_mul_of_pos_left q up;omega
      have cop := pq.coprime_iff_not_dvd.mpr (fun h => (by have := Nat.le_of_dvd up h;omega : False))
      exact ⟨u*q,high,seen_multiple mp often (Nat.mul_pos up pq.pos) (mu.trans (dvd_mul_right ..)),by
        rw [cop.symm.card_divisors_mul,du,tau_prime pq,pow_succ]⟩
    apply image_often
    intro B
    obtain ⟨p,lb,pp⟩ := Nat.exists_infinite_primes (B+s+4)
    have ep : s+1≤ p-1 := by omega
    have power := seen_multiple (by positivity : 0<2^(s+1)) twopow (by positivity : 0<2^(p-1)) (pow_dvd_pow 2 ep)
    obtain ⟨n,_,later⟩ := first_div _ power
    refine ⟨p,by omega,⟨n+1,?_⟩,tau_prime pp⟩
    rw [later,tau_power Nat.prime_two];omega

  have propagate {m:ℕ} (mp:0< m) (often:∀B,∃i≥ B,val i=m) :
      ∀v:ℕ,2≤ v → ∀B,∃i≥ B,val i=v := by
    have twos := recover_two mp often
    have all (v:ℕ) (hv:2≤ v) : ∃i,val i=v := by
      have seen := seen_multiple (by decide : 0<2) twos (by positivity : 0<2^(v-1))
        (dvd_pow_self 2 (by omega : v-1≠0))
      obtain ⟨n,_,after⟩ := first_div _ seen
      exact ⟨n+1,by rw [after,tau_power Nat.prime_two];omega⟩
    intro v hv
    apply image_often
    intro B
    obtain ⟨p,lb,pp⟩ := Nat.exists_infinite_primes (B+2)
    have grow := Nat.le_self_pow (by omega : v-1≠0) p
    exact ⟨p^(v-1),by omega,all _ (by omega),by rw [tau_power pp];omega⟩

  have visits_iff (x:ℕ) :
      (∀B,∃i≥ B,val i=x) ↔ Set.Infinite {n:ℕ | 1≤ n ∧ a n=x} := by
    constructor
    · intro inf
      apply Set.infinite_of_forall_exists_gt
      intro b
      obtain ⟨i,ib,e⟩ := inf b
      exact ⟨i+1,⟨by omega,e⟩,by omega⟩
    · intro h b
      obtain ⟨i,⟨ip,e⟩,ib⟩ := h.exists_gt b
      exact ⟨i-1,by omega,by change a (i-1+1)=x;simpa only [Nat.sub_add_cancel ip] using e⟩

  rintro ⟨m,oft⟩ v hv
  obtain ⟨i,_,e⟩ := oft 0
  exact (visits_iff _).mp (propagate (e ▸ positive _) oft _ hv)

/-- At arbitrarily large bases, a realized visit count offsets the first-visit drop. -/
def H1 : Prop :=
  let pastTerms : ℕ → List ℕ := fun | 0 => [] | n+1 => terms n
  ∀ f : ℕ → ℕ, (∀ n x, (pastTerms n).count x ≤ f x) →
  ∀ B : ℕ, ∃ n x : ℕ, B < x ∧ x < x.divisors.card * ((pastTerms n).count x).factorial

/-- Transfer a realized factorial bound to a strictly smaller base with at least the same score. -/
def H2 : Prop :=
  let pastTerms : ℕ → List ℕ := fun | 0 => [] | n+1 => terms n
  let height (x : ℕ) := max 1 x.log2.log2
  let score (x k : ℕ) := max (height x / 4) (k.log2^2 / height x)
  ∃ B : ℕ, ∀ x k : ℕ, B < x → x < x.divisors.card * k.factorial →
  (∃ n, k ≤ (pastTerms n).count x) → ∃ y l : ℕ, y < x ∧ y < y.divisors.card * l.factorial ∧
    (∃ n, l ≤ (pastTerms n).count y) ∧ score x k ≤ score y l

theorem main : H1 → H2 → OMA.R_oeis_a355476_R1.H1 := by
  intro seed step
  let pastTerms : ℕ → List ℕ := fun | 0 => [] | n+1 => terms n
  let height (x : ℕ) := max 1 x.log2.log2
  let score (x k : ℕ) := max (height x / 4) (k.log2^2 / height x)
  apply propagate_recurrence
  by_contra! stop
  choose last ended using stop
  have count_le (n x : ℕ) : (pastTerms n).count x ≤ last x := by
    induction n with
    | zero => simp [pastTerms]
    | succ n ih =>
      have step' : pastTerms (n+1) = a (n+1) :: pastTerms n := by cases n <;> rfl
      by_cases h : n < last x
      · have len : ∀ t, (pastTerms t).length = t := by
          intro t
          induction t with
          | zero => rfl
          | succ t ih =>
            have e : pastTerms (t+1) = a (t+1) :: pastTerms t := by cases t <;> rfl
            simp [e, ih]
        calc
          (pastTerms (n+1)).count x ≤ (pastTerms (n+1)).length := List.count_le_length ..
          _ = n+1 := len (n+1)
          _ ≤ last x := h
      · simpa [step', ended x n (by omega)] using ih
  obtain ⟨B,down⟩ := step
  let cap := ∑ i ∈ range (B+1), (height i + (last i)^2)
  have bound (x : ℕ) : ∀ k, x < x.divisors.card * k.factorial →
      (∃ n, k ≤ (pastTerms n).count x) → score x k ≤ cap := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro k good seen
      by_cases small : x ≤ B
      · obtain ⟨n,hk⟩ := seen
        have kl : k ≤ last x := hk.trans (count_le n x)
        have sq : k.log2^2 ≤ (last x)^2 := Nat.pow_le_pow_left ((Nat.log2_le_self k).trans kl) 2
        apply le_trans _ (Finset.single_le_sum (f := fun i => height i + (last i)^2)
          (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le small)))
        unfold score
        exact max_le (by have := Nat.div_le_self (height x) 4; omega)
          (by have := Nat.div_le_self (k.log2^2) (height x); omega)
      · obtain ⟨y,l,hy,hg,hs,hscore⟩ := down x k (by omega) good seen
        exact hscore.trans (ih y hy l hg hs)
  obtain ⟨n,x,hx,good⟩ := seed last count_le (2^(2^(4*(cap+1))))
  have lg {u v : ℕ} (h : u ≤ v) : u.log2 ≤ v.log2 := by
    simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b:=2) h)
  have big := lg (lg hx.le)
  simp only [Nat.log2_two_pow] at big
  have hs := bound x ((pastTerms n).count x) good ⟨n,le_rfl⟩
  have hh := le_max_right 1 x.log2.log2
  have bottom := le_max_left (height x / 4) (((pastTerms n).count x).log2^2 / height x)
  change height x / 4 ≤ score x ((pastTerms n).count x) at bottom
  change x.log2.log2 ≤ height x at hh
  omega

end Recurrence355476
namespace DivisorMultiplicity
open OMA.S_oeis_a355476

private def past : ℕ → List ℕ
  | 0 => []
  | n+1 => terms n

private def value (n : ℕ) : ℕ := a (n+1)

theorem past_step (n : ℕ) : past (n+1) = value n :: past n := by
  cases n <;> rfl

theorem walk_rule (n : ℕ) : value (n+1) =
    if (past n).count (value n) = 0 then (value n).divisors.card
    else ((past n).count (value n) + 1) * value n := by
  change OMA.S_oeis_a355476.next (past (n+1)) = _
  rw [past_step]
  by_cases h : (past n).count (value n) = 0 <;> simp [OMA.S_oeis_a355476.next, h]

theorem value_pos (n : ℕ) : 0 < value n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [walk_rule]
    split_ifs
    · exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr ih.ne'⟩
    · positivity

private def weight (x c : ℕ) : ℚ :=
  if c = 0 then 1 else (x.divisors.card : ℚ) * c.factorial / x

/-- Multiplying the ratios contributed by each distinct visited value. -/
theorem visit_product (n : ℕ) (s : Finset ℕ) (cover : ∀ x ∈ past n, x ∈ s) :
    (value n : ℚ) = ∏ x ∈ s, weight x ((past n).count x) := by
  induction n with
  | zero => simp [value, a, terms, past, weight]
  | succ n ih =>
    classical
    have hx : value n ∈ s := cover _ (by rw [past_step]; exact List.mem_cons_self)
    have sub : ∀ x ∈ past n, x ∈ s := fun x h => cover x (by rw [past_step]; exact List.mem_cons_of_mem _ h)
    have prev := ih sub
    rw [← Finset.mul_prod_erase _ _ hx] at prev ⊢
    have rest : (∏ i ∈ s.erase (value n), weight i ((past (n+1)).count i)) =
        ∏ i ∈ s.erase (value n), weight i ((past n).count i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne := (Finset.mem_erase.mp hi).1
      simp [past_step, Ne.symm hne]
    rw [rest, past_step, List.count_cons_self]
    have xpos : (value n : ℚ) ≠ 0 := by exact_mod_cast (value_pos n).ne'
    by_cases hz : (past n).count (value n) = 0
    · rw [hz] at prev ⊢
      rw [show weight (value n) 0 = 1 by rfl, one_mul] at prev
      rw [walk_rule, if_pos hz, ← prev]
      simp [weight, xpos]
    · rw [walk_rule, if_neg hz, Nat.cast_mul, prev]
      simp only [weight, if_neg hz, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, Nat.add_one_ne_zero, if_false]
      ring

theorem unbounded_values_of_caps (f : ℕ → ℕ)
    (cap : ∀ n x, (past n).count x ≤ f x) : ∀ B, ∃ n, B < value n := by
  intro B
  by_contra! bounded
  let s := Finset.range (B+1)
  let N := (∑ i ∈ s, f i) + 1
  have cover : ∀ n x, x ∈ past n → x ∈ s := by
    intro n
    induction n with
    | zero => simp [past]
    | succ n ih =>
      intro x hx
      rw [past_step, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bounded _))
      · exact ih _ hx
  have len : ∀ n, (past n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [past_step, ih]
  have small : (past N).toFinset ⊆ s := fun x hx => cover N x (List.mem_toFinset.mp hx)
  have hsum := Finset.sum_le_sum (s := (past N).toFinset) (fun x _ => cap N x)
  have hsum' := Finset.sum_le_sum_of_subset_of_nonneg (f := f) small (fun _ _ _ => Nat.zero_le _)
  rw [List.sum_toFinset_count_eq_length, len] at hsum
  have := hsum.trans hsum'
  dsimp [N] at this
  omega

/-- Under finite visit caps there are arbitrarily large bases whose actual prefix counts
have factorial large enough to outweigh the divisor-count drop on their first visit. -/
theorem factorial_seed (f : ℕ → ℕ) (cap : ∀ n x, (past n).count x ≤ f x) :
    ∀ B : ℕ, ∃ n x : ℕ, B < x ∧ x < x.divisors.card * ((past n).count x).factorial := by
  classical
  intro B
  by_contra! small
  let low := Finset.range (B+1)
  let g (x : ℕ) := 1 + x.divisors.card * (f x).factorial
  let lim := ∏ x ∈ low, g x
  obtain ⟨n,hn⟩ := unbounded_values_of_caps f cap lim
  let s := low ∪ (past n).toFinset
  have hcover : ∀ x ∈ past n, x ∈ s := fun x hx =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
  have hprod := visit_product n s hcover
  have hlow : low ⊆ s := Finset.subset_union_left
  have hbnd : (value n : ℚ) ≤ lim := calc
    _ = _ := hprod
    _ ≤ ∏ x ∈ s, (if x ∈ low then (g x : ℚ) else 1) := by
      apply Finset.prod_le_prod
      · intro x _
        unfold weight
        split <;> positivity
      · intro x _
        by_cases hz : (past n).count x = 0
        · rw [hz, show weight x 0 = 1 by rfl]
          by_cases h : x ∈ low <;> simp [h,g]
          positivity
        · have xp : 0 < x := by
            by_contra! h
            have hx : x ∈ past n := List.count_pos_iff.mp (by omega)
            have nozero : ∀ t, 0 ∉ past t := by
              intro t
              induction t with
              | zero => simp [past]
              | succ t ih => simp [past_step, Ne.symm (value_pos t).ne', ih]
            exact nozero n (by simpa [Nat.eq_zero_of_le_zero h] using hx)
          have xpos : (0:ℚ) < x := by exact_mod_cast xp
          simp only [weight, if_neg hz]
          by_cases hx : x ∈ low
          · rw [if_pos hx, div_le_iff₀ xpos]
            exact_mod_cast (show x.divisors.card * ((past n).count x).factorial ≤ g x * x from
              calc
                _ ≤ x.divisors.card * (f x).factorial :=
                  Nat.mul_le_mul_left _ (Nat.factorial_le (cap n x))
                _ ≤ g x := by dsimp [g]; omega
                _ ≤ _ := Nat.le_mul_of_pos_right _ xp)
          · rw [if_neg hx, div_le_iff₀ xpos, one_mul]
            exact_mod_cast small n x (by simpa [low] using hx)
    _ = ∏ x ∈ low, (g x : ℚ) := by
      rw [← Finset.prod_filter]
      congr 1
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hx => ⟨hlow hx, hx⟩⟩
    _ = _ := by simp [lim]
  exact (not_lt_of_ge (by exact_mod_cast hbnd : value n ≤ lim)) hn


open Nat Finset
open scoped Classical

/-! The transfer. We first count visits through families of first appearances. -/

private def cnt (n x : ℕ) := (past n).count x
private def Hits (x k : ℕ) := ∃ n, k ≤ cnt n x

private theorem count_step (n x:ℕ) : cnt (n+1) x=cnt n x+(if value n=x then 1 else 0) := by
  dsimp [cnt];rw [past_step];by_cases e:value n=x
  · simp [e]
  · simp [e]
private theorem mem_past (n x:ℕ) : x∈past n ↔ ∃i< n,value i=x := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    rw [past_step,List.mem_cons,ih]
    constructor
    · rintro (e|⟨i,hi,e⟩)
      · exact ⟨n,by omega,e.symm⟩
      · exact ⟨i,by omega,e⟩
    · rintro ⟨i,hi,e⟩
      by_cases eqn:i=n
      · subst i;exact Or.inl e.symm
      · exact Or.inr ⟨i,by omega,e⟩
private theorem count_pos (n x:ℕ) : 0< cnt n x ↔ ∃i< n,value i=x := List.count_pos_iff.trans (mem_past ..)
private theorem first_div (x:ℕ) (seen:∃i,value i=x) : ∃n,value n=x ∧ value (n+1)=x.divisors.card := by
  classical
  let n := Nat.find seen
  have e : value n=x := Nat.find_spec seen
  have fresh : cnt n x=0 := by
    by_contra! h
    obtain ⟨i,ib,eqn⟩ := (count_pos n x).mp (by omega)
    exact Nat.find_min seen ib eqn
  exact ⟨n,e,by rw [walk_rule,e,← show cnt n x = (past n).count x from rfl, fresh,if_pos rfl]⟩
private theorem finite_multiple {x k:ℕ} (h:∃n,k≤ cnt n x) (kb:2≤ k) : ∃j,value j=k*x := by
  classical
  let i := Nat.find h
  have ip : 0< i := by
    by_contra! notpos
    have iz : i=0 := by omega
    have lo : k≤ cnt i x := Nat.find_spec h
    rw [iz] at lo
    change k≤0 at lo
    omega
  obtain ⟨t,et⟩ := Nat.exists_eq_succ_of_ne_zero ip.ne'
  have below : cnt t x< k := Nat.lt_of_not_ge (Nat.find_min h (show t< i by omega))
  have top : k≤ cnt (t+1) x := by have a : k≤ cnt i x := Nat.find_spec h;rw [et] at a;exact a
  rw [count_step] at top
  split_ifs at top with e
  · exact ⟨t+1,by rw [walk_rule,e,← show cnt t x = (past t).count x from rfl,if_neg (by omega : cnt t x≠0),show cnt t x+1=k by omega]⟩
  · omega

private theorem count_filter (n y : ℕ) :
    #{i ∈ range n | value i = y} = cnt n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_step,range_add_one,filter_insert,← ih]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · simp

/-- Each distinct e in S gives a different first visit to e*x and thus
a different transition to y, provided all these products have y divisors. -/
private theorem push {x k y : ℕ} (X : 0 < x) (seen : Hits x k)
    (S : Finset ℕ) (H : ∀ e ∈ S, (2 ≤ e ∧ e ≤ k) ∧ (e*x).divisors.card = y) :
    Hits y S.card := by
  have good : ∀ e ∈ S, ∃ i, value i = e*x ∧ value (i+1) = y := by
    intro e he
    obtain ⟨⟨lo,hi⟩,eq⟩ := H e he
    obtain ⟨n,hn⟩ := seen
    rw [← eq]
    exact first_div _ (finite_multiple ⟨n,hi.trans hn⟩ lo)
  choose! f hf hg using good
  refine ⟨S.sup f + 2,?_⟩
  rw [← count_filter]
  apply Finset.card_le_card_of_injOn (fun e => f e+1)
  · intro e he
    have le : f e ≤ S.sup f := Finset.le_sup (f:=f) he
    exact mem_filter.mpr ⟨mem_range.mpr (show f e + 1 < S.sup f + 2 by omega),hg e he⟩
  · intro u hu v hv eq
    have fd : f u = f v := Nat.succ.inj eq
    apply Nat.eq_of_mul_eq_mul_right X
    rw [← hf u hu, ← hf v hv, fd]


/-! Bounds at dyadic scales. All exponent estimates below are in natural numbers. -/

private theorem tau_pos {x : ℕ} (X : 0 < x) : 0 < x.divisors.card :=
  card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr X.ne'⟩

private theorem tau_sq {x : ℕ} (X : 0 < x) :
    x.divisors.card ^ 2 ≤ 4 * x := by
  let s := Icc 1 (Nat.sqrt x)
  have incl : x.divisors ⊆ s ∪ s.image (fun d => x/d) := by
    intro d hd
    have dv := (mem_divisors.mp hd).1
    have dp := Nat.pos_of_dvd_of_pos dv X
    rw [mem_union]
    by_cases small : d ≤ Nat.sqrt x
    · exact Or.inl (mem_Icc.mpr ⟨dp,small⟩)
    apply Or.inr
    have ep : 0 < x/d := Nat.div_pos (Nat.le_of_dvd X dv) dp
    refine mem_image.mpr ⟨x/d, mem_Icc.mpr ⟨ep,?_⟩, Nat.div_div_self dv X.ne'⟩
    by_contra! lg
    have := Nat.mul_le_mul (Nat.lt_of_not_ge small) lg
    rw [Nat.mul_div_cancel' dv] at this
    exact (Nat.not_le_of_lt (Nat.lt_succ_sqrt x)) this
  have b : x.divisors.card ≤ 2 * Nat.sqrt x := by
    have := (card_le_card incl).trans (card_union_le _ _)
    have h : #s = Nat.sqrt x := by simp [s]
    have hi := Finset.card_image_le (s:=s) (f:=fun d => x/d)
    omega
  calc
    _ ≤ (2 * Nat.sqrt x)^2 := Nat.pow_le_pow_left b 2
    _ = 4 * (Nat.sqrt x * Nat.sqrt x) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le x)

private theorem epow {m n : ℕ} (h : m ≤ n) : 2^m ≤ (2:ℕ)^n :=
  Nat.pow_le_pow_right (by decide) h

private theorem eless {m n : ℕ} (h : m < n) : 2^m < (2:ℕ)^n :=
  Nat.pow_lt_pow_right (by decide) h

private theorem emag {u : ℕ} (hu : 20 ≤ u) : 1024 * u < 2^u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih => rw [pow_succ]; omega

private theorem fact_lower (n : ℕ) : 2^n ≤ (n+1).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ (n+1), mul_comm _ 2]
    exact Nat.mul_le_mul (by omega) ih

private theorem mass {x : ℕ} (X : 0 < x) :
    (∑ p ∈ x.primeFactors, x.factorization p) ≤ x.log2 := by
  rw [Nat.le_log2 X.ne', ← Finset.prod_pow_eq_pow_sum]
  have F : (∏ p ∈ x.primeFactors, p ^ x.factorization p) = x :=
    Nat.prod_factorization_pow_eq_self X.ne'
  exact le_trans (Finset.prod_le_prod' fun p hp =>
    Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _) F.le

private theorem card_pf {x : ℕ} (X : 0 < x) : x.primeFactors.card ≤ x.log2 := by
  rw [Nat.le_log2 X.ne', ← prod_const]
  exact le_trans (Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    (Nat.le_of_dvd X (Nat.prod_primeFactors_dvd _))


private theorem cheb_power {n c : ℕ} (hn : 0 < n)
    (budget : c*n+(n+1) ≤ 2^n) :
    c ≤ (2^n:ℕ).primesLE.card := by
  rw [primesLE_card_eq_primeCounting]
  have z : ((2^n:ℕ):ℝ) = 2^n := by norm_cast
  have lg : Real.log ((2^n:ℕ):ℝ) = (n:ℝ) * Real.log 2 := by rw [z,Real.log_pow]
  have pos : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have bd : Real.log (((2^n:ℕ):ℝ)+1) ≤ ((n:ℝ)+1) * Real.log 2 := by
    have H : ((2^n:ℕ):ℝ)+1 ≤ 2^(n+1) := by
      exact_mod_cast (show 2^n+1 ≤ (2:ℕ)^(n+1) by rw [pow_succ];have := Nat.one_le_two_pow (n:=n);omega)
    simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one] using Real.log_le_log (by positivity) H
  have C : (c:ℝ) ≤ (((2^n:ℕ):ℝ)*Real.log 2 - Real.log (((2^n:ℕ):ℝ)+1)) /
      Real.log ((2^n:ℕ):ℝ) := by
    rw [lg]
    apply (le_div_iff₀ (by positivity)).mpr
    have B : (c:ℝ)*n+(n+1) ≤ ((2^n:ℕ):ℝ) := by exact_mod_cast budget
    linarith only [bd,mul_le_mul_of_nonneg_right B pos.le]
  exact_mod_cast C.trans (Chebyshev.pi_ge _)

/-- We need at least 2^m primes through 2^(m+v), used twice. -/
private theorem plentiful {v m : ℕ} (hv : 20 ≤ v) (hm : m ≤ 100*v) :
    2^m ≤ (2^(m+v):ℕ).primesLE.card := by
  apply cheb_power (by omega)
  rw [pow_add]
  have h : m+v+1 ≤ (2:ℕ)^m * (m+v+1) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have inc : (m+v)+(m+v+1) ≤ 2^v := by have := emag hv; omega
  calc
    _ ≤ 2^m * ((m+v)+(m+v+1)) := by rw [mul_add _ (m+v) (m+v+1)]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ inc


private theorem tick {p x : ℕ} (X : 0 < x) (pp : p.Prime) :
    (p*x).divisors.card * (x.factorization p + 1) =
    x.divisors.card * (x.factorization p + 2) := by
  let s := insert p x.primeFactors
  have pm : p ∈ s := mem_insert_self _ _
  have f : ∀ q, (p*x).factorization q = (if p=q then 1 else 0) + x.factorization q := by
    intro q
    rw [Nat.factorization_mul pp.ne_zero X.ne',pp.factorization,Finsupp.add_apply,Finsupp.single_apply]
  have dx : x.divisors.card = ∏ q ∈ s, (x.factorization q+1) := by
    rw [card_divisors X.ne']
    by_cases h : p ∈ x.primeFactors
    · simp [s,h]
    have z := factorization_eq_zero_of_not_dvd (n:=x) (p:=p)
      (fun d => h (pp.mem_primeFactors d X.ne'))
    simp [s,prod_insert h,z]
  have dp : (p*x).divisors.card = ∏ q ∈ s, ((p*x).factorization q+1) := by
    rw [card_divisors (Nat.mul_pos pp.pos X).ne', primeFactors_mul pp.ne_zero X.ne',pp.primeFactors]
    simp [s]
  have away : (∏ q ∈ s.erase p, ((p*x).factorization q+1)) =
      ∏ q ∈ s.erase p, (x.factorization q+1) := by
    apply prod_congr rfl
    intro q hq
    simp [f,Ne.symm (mem_erase.mp hq).1]
  rw [dp,dx,← prod_erase_mul s (fun q => (p*x).factorization q+1) pm,
      ← prod_erase_mul s (fun q => x.factorization q+1) pm,away,f p,if_pos rfl]
  ring

private def psum (x : ℕ) := ∑ q ∈ x.primeFactors, q

private theorem psum_le {x : ℕ} (X : 0 < x) : psum x ≤ x := by
  have key (s : Finset ℕ) (H : ∀ q ∈ s, 2 ≤ q) :
      ∑ q ∈ s, q ≤ ∏ q ∈ s, q := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      have ph := H p (mem_insert_self _ _)
      have rest : ∀ q ∈ s, 2 ≤ q := fun q h => H q (mem_insert_of_mem h)
      have le := ih rest
      rw [sum_insert hp,prod_insert hp]
      rcases s.eq_empty_or_nonempty with h|⟨q,hq⟩
      · simp [h]
      have hq' : 2 ≤ ∑ t ∈ s, t := (rest q hq).trans
        (single_le_sum (f:=fun t => t) (fun _ _ => Nat.zero_le _) hq)
      nlinarith only [ph,hq',le]
  exact (key _ (fun _ h => (prime_of_mem_primeFactors h).two_le)).trans
    (Nat.le_of_dvd X (prod_primeFactors_dvd x))

private theorem psum_mul {x y : ℕ} (X : 0 < x) (Y : 0 < y) :
    psum (x*y) ≤ psum x + psum y := by
  unfold psum
  rw [primeFactors_mul X.ne' Y.ne']
  have := sum_union_inter (f:=fun p => p) (s₁:=x.primeFactors) (s₂:=y.primeFactors)
  omega


private theorem psum_tau {x : ℕ} (X : 0 < x) :
    psum x.divisors.card ≤ 2*x.log2 := by
  have aux (s : Finset ℕ) :
      psum (∏ q ∈ s, (x.factorization q + 1)) ≤ ∑ q ∈ s, (x.factorization q + 1) := by
    induction s using Finset.induction_on with
    | empty => simp [psum]
    | @insert p s h ih =>
      rw [prod_insert h, sum_insert h]
      exact (psum_mul (by omega) (Finset.prod_pos (fun _ _ => by omega))).trans
        (Nat.add_le_add (psum_le (by omega)) ih)
  rw [card_divisors X.ne']
  apply (aux _).trans
  rw [sum_add_distrib, sum_const, smul_eq_mul,mul_one]
  have := mass X
  have := card_pf X
  omega

private theorem next_mass {p x : ℕ} (X : 0 < x) (pp : p.Prime) :
    (p*x).divisors.card ≤ 2*x ∧ psum (p*x).divisors.card ≤ 3*x.log2 + 2 := by
  have H := tick X pp
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < x.factorization p+1 by omega)
    rw [H]
    have := Nat.mul_le_mul_right (x.factorization p+2) (Nat.card_divisors_le_self x)
    nlinarith
  · have hb : x.factorization p ≤ x.log2 := by
      by_cases d : p ∣ x
      · exact le_trans (Finset.single_le_sum (f:=fun r => x.factorization r)
          (fun _ _ => Nat.zero_le _) (pp.mem_primeFactors d X.ne')) (mass X)
      · rw [factorization_eq_zero_of_not_dvd d]; exact Nat.zero_le _
    have dvd : (p*x).divisors.card ∣ x.divisors.card * (x.factorization p+2) := ⟨_,H.symm⟩
    have le : psum (p*x).divisors.card ≤ psum (x.divisors.card * (x.factorization p+2)) :=
      sum_le_sum_of_subset (primeFactors_mono dvd (Nat.mul_pos (tau_pos X) (by omega)).ne')
    have f := (psum_mul (tau_pos X) (by omega : 0 < x.factorization p+2))
    have c := psum_le (by omega : 0 < x.factorization p + 2)
    have := psum_tau X
    omega

private theorem card_of_psum {y R : ℕ} (Rpos : 0 < R)
    (bound : psum y ≤ R*R) : y.primeFactors.card ≤ 2*R := by
  let s := y.primeFactors.filter (fun q => q < R)
  let t := y.primeFactors \ s
  have small : #s ≤ R := by
    simpa using card_le_card (show s ⊆ range R from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)
  have big : #t ≤ R := by
    apply Nat.le_of_mul_le_mul_right _ Rpos
    calc
      _ = ∑ _ ∈ t, R := by simp
      _ ≤ ∑ q ∈ t, q := sum_le_sum (fun q hq => by
        have ⟨m,n⟩ := mem_sdiff.mp hq
        exact le_of_not_gt (fun lt => n (mem_filter.mpr ⟨m,lt⟩)))
      _ ≤ psum y := sum_le_sum_of_subset sdiff_subset
      _ ≤ R*R := bound
  have both : #t + #s = y.primeFactors.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega


/-- Even the crude bound k! ≤ k^k forces a large count to offset a first-visit drop. -/
private theorem seed_scale {x k u : ℕ} (X : 0 < x) (hu : 200 ≤ u)
    (lo : 100*u ≤ x.log2.log2) (good : x < x.divisors.card * k.factorial) :
    98*u ≤ k.log2 := by
  have lg : 0 < x.log2 := by
    by_contra! h
    rw [show x.log2 = 0 by omega] at lo
    simp at lo
    omega
  have ch : 2^(100*u) ≤ x.log2 := (Nat.le_log2 lg.ne').mp lo
  have bound : x < 4 * (k.factorial ^ 2) := by
    have big := Nat.pow_lt_pow_left good (show 2 ≠ 0 by decide)
    rw [mul_pow] at big
    have le := Nat.mul_le_mul_right (k.factorial ^ 2) (tau_sq X)
    apply Nat.lt_of_mul_lt_mul_left (a:=x)
    nlinarith only [big,le]
  by_contra! sm
  have ks : k < 2^(98*u) := lt_of_lt_of_le Nat.lt_log2_self (epow (by omega))
  have ee : 2 + 98*u*k*2 ≤ 2^(100*u) := by
    have a1 : 196*u + 2 ≤ 2^(2*u) := by
      have := emag (u:=2*u) (by omega)
      omega
    have := Nat.mul_le_mul_right (2:ℕ) (Nat.one_le_two_pow (n:=98*u))
    have a3 := Nat.mul_le_mul_left (2^(98*u)) a1
    rw [← pow_add,show 98*u+2*u=100*u by omega] at a3
    have a4 := Nat.mul_le_mul_left (196*u) ks.le
    nlinarith only [this,a3,a4]
  have hi : 4 * (k.factorial ^ 2) ≤ x := by
    calc
      _ ≤ 4 * (((2:ℕ)^(98*u))^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left ks.le k)) 2)
      _ = 2^(2+98*u*k*2) := by rw [← pow_mul,← pow_mul,pow_add, ← mul_assoc (98*u) k 2]; rfl
      _ ≤ 2^x.log2 := epow (ee.trans ch)
      _ ≤ x := Nat.log2_self_le X.ne'
  exact (not_le_of_gt bound) hi

private theorem large_exp_count {x D : ℕ} (X : 0 < x) (S : Finset ℕ)
    (ps : ∀ p ∈ S, p.Prime) (Dpos : 0 < D) :
    #{p ∈ S | D ≤ x.factorization p} * D ≤ x.log2 := by
  let T := S.filter (fun p => D ≤ x.factorization p)
  have incl : T ⊆ x.primeFactors := by
    intro p hp
    have ⟨m,l⟩ := mem_filter.mp hp
    refine (ps p m).mem_primeFactors ?_ X.ne'
    by_contra nd
    rw [factorization_eq_zero_of_not_dvd nd] at l
    omega
  calc
    _ = ∑ _ ∈ T, D := by simp [T]
    _ ≤ ∑ p ∈ T, x.factorization p := sum_le_sum (fun _ hp => (mem_filter.mp hp).2)
    _ ≤ ∑ p ∈ x.primeFactors, x.factorization p := sum_le_sum_of_subset incl
    _ ≤ x.log2 := mass X


private theorem hits_mono {x n m : ℕ} (h : Hits x n) (le : m ≤ n) : Hits x m := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,le.trans hi⟩

/-- Among prime multipliers through 2^(100v) there are more than 2^(90v)
with the same exponent in x. Consequently their first visits all give
the very same successor y. -/
private theorem first_push {x v k : ℕ} (X : 0 < x) (V : 100 ≤ v)
    (budget : x.log2 < 2^(105*v)) (enough : 2^(100*v) ≤ k) (seen : Hits x k) :
    ∃ y, 0 < y ∧ Hits y (2^(90*v)) ∧ y ≤ 2*x ∧ psum y ≤ 3*x.log2 + 2 := by
  let S := (2^(100*v):ℕ).primesLE
  let D := (2:ℕ)^(8*v)
  let R := S.filter fun p => D ≤ x.factorization p
  let T := S \ R
  have P : ∀ p ∈ S, p.Prime := fun _ h => (Nat.mem_primesLE.mp h).2
  have big : 2^(99*v) ≤ S.card := by
    simpa only [show 99*v+v = 100*v by omega] using
      plentiful (m:=99*v) (v:=v) (by omega) (by omega)
  have dp : 0 < D := by unfold D; positivity
  have small : R.card < 2^(97*v) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=D)
    have lim : R.card * D < 2^(105*v) := lt_of_le_of_lt (large_exp_count X S P dp) budget
    simpa only [D, ← pow_add,show 97*v+8*v=105*v by omega] using lim
  have size : (range D).card * 2^(90*v) < T.card := by
    have B : T.card + R.card = S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have e := epow (show 98*v+1 ≤ 99*v by omega)
    rw [pow_succ] at e
    have f := epow (show 97*v ≤ 98*v by omega)
    rw [card_range]
    unfold D
    rw [← pow_add,show 8*v+90*v=98*v by omega]
    omega
  have mapped : ∀ p ∈ T, x.factorization p ∈ range D := by
    intro p hp
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hp
    exact mem_range.mpr (lt_of_not_ge (fun d => hn (mem_filter.mpr ⟨hs,d⟩)))
  obtain ⟨e,_,he⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to mapped size
  let U := T.filter fun p => x.factorization p = e
  have Usp : ∀ p ∈ U, p ∈ S := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < U.card from lt_trans (by positivity) he)
  have hqp := P q (Usp q hq)
  refine ⟨(q*x).divisors.card, tau_pos (Nat.mul_pos hqp.pos X), ?_, next_mass X hqp⟩
  apply hits_mono (n:=U.card) _ he.le
  apply push X seen
  intro p hp
  have hp' := P p (Usp p hp)
  refine ⟨⟨hp'.two_le, (Nat.mem_primesLE.mp (Usp p hp)).1.trans enough⟩, ?_⟩
  have a1 := tick X hp'
  have a2 := tick X hqp
  rw [(mem_filter.mp hp).2] at a1
  rw [(mem_filter.mp hq).2] at a2
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos e) (a1.trans a2.symm)


private theorem support_limit {u y x : ℕ} (H : 200 ≤ u)
    (X : x.log2 < 2^(101*u)) (bound : psum y ≤ 3*x.log2+2) :
    y.primeFactors.card ≤ 2^(53*u) := by
  have B : psum y ≤ (2:ℕ)^(52*u)*2^(52*u) := by
    have le := epow (show 101*u + 2 ≤ 52*u+52*u by omega)
    rw [pow_add _ _ 2] at le
    rw [← pow_add]
    omega
  have c := card_of_psum (by positivity) B
  have e := epow (show 52*u + 1 ≤ 53*u by omega)
  rw [pow_succ] at e
  omega

private theorem second_push {y v : ℕ} (Y : 0 < y) (V : 100 ≤ v)
    (small : y.primeFactors.card ≤ 2^(88*v)) (seen : Hits y (2^(90*v))) :
    Hits (2*y.divisors.card) (2^(86*v)) := by
  let S := (2^(90*v):ℕ).primesLE
  let T := S \ y.primeFactors
  have big : 2^(89*v) ≤ S.card := by
    simpa only [show 89*v+v = 90*v by omega] using
      plentiful (m:=89*v) (v:=v) (by omega) (by omega)
  have size : 2^(86*v) ≤ T.card := by
    have ee : T.card + (S ∩ y.primeFactors).card = S.card := card_sdiff_add_card_inter _ _
    have c := card_le_card (inter_subset_right (s₁:=S) (s₂:=y.primeFactors))
    have L := epow (show 88*v+1 ≤ 89*v by omega)
    rw [pow_succ] at L
    have m := epow (show 86*v ≤ 88*v by omega)
    omega
  apply hits_mono _ size
  apply push Y seen
  intro p hp
  obtain ⟨m,nd⟩ := mem_sdiff.mp hp
  obtain ⟨le,pp⟩ := Nat.mem_primesLE.mp m
  have cp := pp.coprime_iff_not_dvd.mpr (fun d => nd (pp.mem_primeFactors d Y.ne'))
  have tp : p.divisors.card = 2 := by
    have all (i : ℕ) : (p^i).divisors.card = i+1 := by simp [Nat.divisors_prime_pow pp]
    simpa using all 1
  exact ⟨⟨pp.two_le, le⟩, by rw [cp.card_divisors_mul,tp]⟩

private theorem second_small {u x y : ℕ} (H : 200 ≤ u) (X : x.log2 < 2^(101*u))
    (Y : 0 < y) (le : y ≤ 2*x) (B : y.primeFactors.card ≤ 2^(53*u)) :
    2*y.divisors.card < 2^(2^(55*u)) := by
  have hy : y.log2 < 2^(102*u) := by
    apply (Nat.log2_lt Y.ne').mpr
    have L := epow (show 101*u+1 ≤ 102*u by omega)
    rw [pow_succ] at L
    calc
      _ ≤ 2 * x := le
      _ < 2 * 2^(x.log2+1) := Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide)
      _ = 2^(x.log2+1+1) := by rw [pow_succ _ (x.log2+1),mul_comm]
      _ ≤ _ := epow (by omega)
  have C : y.divisors.card ≤ 2^((102*u) * 2^(53*u)) := by
    rw [Nat.card_divisors Y.ne']
    calc
      _ ≤ ∏ _ ∈ y.primeFactors, (2:ℕ)^(102*u) := by
        apply prod_le_prod'
        intro q hq
        have h : y.factorization q ≤ y.log2 :=
          (Finset.single_le_sum (f:=fun r => y.factorization r) (fun _ _ => Nat.zero_le _) hq).trans (mass Y)
        omega
      _ ≤ _ := by
        rw [prod_const, ← pow_mul]
        exact epow (Nat.mul_le_mul_left _ B)
  have D : 102*u*2^(53*u) + 1 < 2^(55*u) := by
    have A := Nat.mul_le_mul_right (2^(53*u)) (show 102*u ≤ 2^u by have := emag (u:=u) (by omega); omega)
    rw [← pow_add] at A
    have e := epow (show u+53*u + 2 ≤ 55*u by omega)
    rw [pow_add _ _ 2] at e
    have := Nat.one_le_two_pow (n:=u+53*u)
    omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 C)
    (by simpa only [pow_succ,mul_comm _ (2:ℕ)] using eless D)


private theorem score_cmp {h g u v n : ℕ}
    (uv : 97*u ≤ 100*v)
    (lo : 100*u ≤ h) (hi : h ≤ 101*u) (gb : g ≤ 55*u) (gp : 0 < g)
    (nb : n ≤ 101*v) :
    max (h / 4) (n^2 / h) ≤ (86*v)^2 / g := by
  apply (Nat.le_div_iff_mul_le gp).mpr
  rw [← max_mul_mul_right]
  apply max_le
  · have b1 : h / 4 ≤ 30*v := by omega
    have b2 : g ≤ 60*v := by omega
    exact (Nat.mul_le_mul b1 b2).trans (by nlinarith)
  · have a2 : (n^2/h) * (100*u) ≤ (101*v)^2 :=
      (Nat.mul_le_mul_left _ lo).trans ((Nat.div_mul_le_self _ _).trans (Nat.pow_le_pow_left nb 2))
    have a3 := Nat.mul_le_mul_left (n^2/h) gb
    nlinarith only [a2,a3]

private theorem far_out (d : ℕ) :
    ∃ B, ∀ x : ℕ, B < x → d ≤ x.log2.log2 := by
  refine ⟨2^(2^d),fun x hx => ?_⟩
  have lg := (Nat.le_log2 (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hx))).mpr hx.le
  exact (Nat.le_log2 (by have := Nat.one_le_two_pow (n:=d); omega : x.log2 ≠ 0)).mpr lg

private theorem next_seed {z u v : ℕ} (H : 200 ≤ u) (UV : 97*u ≤ 100*v)
    (Z : 0 < z) (small : z < 2^(2^(55*u))) :
    z < z.divisors.card * (2^(86*v)).factorial := by
  have p := epow (show 55*u+1 ≤ 86*v by omega)
  rw [pow_succ] at p
  have e : 2^(55*u)+1 ≤ 2^(86*v) := by
    have := Nat.one_le_two_pow (n:=55*u)
    omega
  exact small.trans_le ((fact_lower _).trans
    ((Nat.factorial_le e).trans (Nat.le_mul_of_pos_left _ (tau_pos Z))))


/-- The height drops by a factor of at least 100/55, while the logarithm
of our count drops by a factor of at most 101/86. These margins make
the squared-logarithm score nondecreasing. -/
theorem descent : Recurrence355476.H2 := by
  obtain ⟨B,hB⟩ := far_out 20000
  refine ⟨B,?_⟩
  intro x k large good seen
  have X : 0 < x := by omega
  have h := hB x large
  let u := x.log2.log2 / 100
  let v := k.log2 / 100
  have hu : 200 ≤ u := by unfold u; omega
  have lo : 100*u ≤ x.log2.log2 := by unfold u; omega
  have hi : x.log2.log2 + 1 ≤ 101*u := by unfold u; omega
  have sz := seed_scale X hu lo good
  have hv : 100 ≤ v := by unfold v; omega
  have uv : 97*u ≤ 100*v := by unfold v; omega
  have nk : k.log2 ≤ 101*v := by unfold v; omega
  have xp : x.log2 < 2^(101*u) := Nat.lt_log2_self.trans_le (epow hi)
  have ex : x.log2 < 2^(105*v) := xp.trans_le (epow (by omega))
  have kn : k ≠ 0 := by
    intro e
    rw [e] at sz
    simp at sz
    omega
  have cap : 2^(100*v) ≤ k := (Nat.le_log2 kn).mp (by unfold v; omega)
  obtain ⟨y,Y,occ,ly,by'⟩ := first_push X hv ex cap seen
  have supp := support_limit hu xp by'
  let z := 2*y.divisors.card
  have Z : 0 < z := Nat.mul_pos (by decide) (tau_pos Y)
  have seenZ : Hits z (2^(86*v)) :=
    second_push Y hv (supp.trans (epow (by omega))) occ
  have small : z < 2^(2^(55*u)) := second_small hu xp Y ly supp
  have logpos : 0 < x.log2 := by
    by_contra! no
    rw [show x.log2 = 0 by omega] at h
    simp at h
  have lt : z < x := small.trans_le ((epow
    ((Nat.le_log2 logpos.ne').mp (show 55*u ≤ x.log2.log2 by omega))).trans (Nat.log2_self_le X.ne'))
  refine ⟨z,2^(86*v),lt,next_seed hu uv Z small,seenZ,?_⟩
  have zl : z.log2.log2 ≤ 55*u := by
    have le := (Nat.log2_lt Z.ne').mpr small
    rw [Nat.log2_eq_log_two]
    have cmp := Nat.log_mono_right (b:=2) le.le
    simpa only [← Nat.log2_eq_log_two, Nat.log2_two_pow] using cmp
  change max (max 1 x.log2.log2 / 4) (k.log2^2 / max 1 x.log2.log2) ≤
    max _ ((2^(86*v):ℕ).log2^2 / max 1 z.log2.log2)
  rw [Nat.log2_two_pow]
  exact (score_cmp uv (by omega) (by omega) (by omega) (by omega) nk).trans (le_max_right _ _)

end DivisorMultiplicity

theorem OMA.solution : OMA.R_oeis_a355476_R1.H1 :=
  Recurrence355476.main DivisorMultiplicity.factorial_seed DivisorMultiplicity.descent
