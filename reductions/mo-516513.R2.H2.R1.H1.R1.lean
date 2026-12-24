import OMAReductions.R_mo_516513_R2_H2_R1

/-!
# Odd primitive abundance: 5 present, 3 absent

Credit: @WahajAB, following @Draconna's interval approach in mo-516513.R2.
The bitset proof below is adapted from Hiphex's mo-516513.R2.H1.R1.
The perfect-number exclusion used here lies within Nielsen's stronger
theorem (arXiv:math/0602485). The almost-perfect obstruction was previously
claimed by Kishore (AMS Notices, April 1975, abstract 75T-A92).
Neither external result is imported: exact computations and all arithmetic
soundness arguments are given below.

For seven present, we discharge ranks eight and nine. Among the first six
primes there is one of 21 seeds, giving a whole interval for 6019-smooth
multiples. If two large primes remain, we use an exponent-box certificate
for the first seven factors. For the last prime, a deficiency of at least
two suffices. We also use the seeds without a rank bound.
For seven absent, Euler masks give coverage through rank eleven.
-/

namespace FiveSevenMath

namespace NineHalf
open Finset
/- Bitset test adapted from Hiphex, reductions/mo-516513.R2.H1.R1.lean
   (blob 291ec17cae4a609d974f33ecfd09fc766c533cf2). Here applied
   to repeated-prime p-free digit lists as well as full seeds. -/
theorem bit_rep {l : List ℕ} (hd : l.Nodup) {x : ℕ}
    (hx : (l.foldr (fun d z => z ||| (z <<< d)) 1 : ℕ).testBit x = true) :
    ∃ s ⊆ l.toFinset, ∑ d ∈ s,d = x := by
  induction l generalizing x with
  | nil =>
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ x => simp [Nat.testBit_succ] at hx
    subst x
    exact ⟨∅, empty_subset _, by simp⟩
  | cons a l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at hx
    have htail := (List.nodup_cons.mp hd).2
    rcases hx with hx | hx
    · obtain ⟨s,hs,hv⟩ := ih htail hx
      exact ⟨s,hs.trans (by simp),hv⟩
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at hx
      have hax : a ≤ x := of_decide_eq_true hx.1
      obtain ⟨s,hs,hv⟩ := ih htail hx.2
      have ha : a ∉ s := fun hm => (List.nodup_cons.mp hd).1 (List.mem_toFinset.mp (hs hm))
      refine ⟨insert a s, ?_, ?_⟩
      · simpa using (insert_subset_insert a hs)
      · rw [sum_insert ha,hv]
        omega

theorem band (m p L w : ℕ) (l : List ℕ) (hn : 0 < m)
    (hd : l.Nodup) (hm : ∀ x ∈ l, x ∣ m ∧ ¬p ∣ x)
    (test : (((l.foldr (fun d z => z ||| (z <<< d)) 1 : ℕ) >>> L) &&&
      ((1 <<< w) - 1)) = ((1 <<< w)-1)) :
    ∀ t, L ≤ t → t < L+w →
      ∃ s⊆m.divisors, (∀ i ∈ s, ¬p ∣ i) ∧ ∑ i ∈ s,i = t := by
  intro x hlo hhi
  have hbit := congrArg (fun s : ℕ => s.testBit (x-L)) test
  rw [Nat.testBit_and,Nat.testBit_shiftRight, Nat.add_sub_of_le hlo,
    Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one] at hbit
  simp [show x-L < w by omega] at hbit
  obtain ⟨s,hs,hv⟩ := bit_rep hd hbit
  exact ⟨s,fun d h => Nat.mem_divisors.mpr ⟨(hm d (List.mem_toFinset.mp (hs h))).1,hn.ne'⟩,
    fun d h => (hm d (List.mem_toFinset.mp (hs h))).2,hv⟩

theorem select {p : ℕ} (hp : p.Prime) (l : List (ℕ × ℕ × List ℕ))
    (h : p ∣ (l.map Prod.fst).prod) (hpr : ∀ r ∈ l, r.1.Prime) :
    ∃ r ∈ l, r.1 = p := by
  induction l with
  | nil => exact False.elim <| hp.not_dvd_one (by simpa using h)
  | cons r l ih =>
    rw [List.map_cons,List.prod_cons,hp.dvd_mul] at h
    rcases h with h | h
    · exact ⟨r,List.mem_cons_self,((hpr r List.mem_cons_self).dvd_iff_eq hp.ne_one).mp h⟩
    · obtain ⟨s,hs,he⟩ := ih h (fun a ha => hpr a (List.mem_cons_of_mem _ ha))
      exact ⟨s,List.mem_cons_of_mem _ hs, he⟩

private theorem paste {b m p t : ℕ} (hm : b ∣ m) (h₀ : 0 < m) (hp : 0 < p)
    (s : Finset ℕ) (hs : s ⊆ m.divisors)
    (digit : ∃ r ⊆ Nat.divisors b, (∀ i ∈ r, ¬p ∣ i) ∧ ∑ i ∈ r, i = t) :
    ∃ u⊆(m*p).divisors, ∑ i ∈ u,i = p*(∑ i ∈ s,i)+t := by
  obtain ⟨r,hr,hp',hr'⟩ := digit
  have hd : Disjoint (s.image (p*·)) r := by
    apply disjoint_left.mpr
    intro i hi hir
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact hp' _ hir (dvd_mul_right _ _)
  refine ⟨s.image (p*·) ∪ r,union_subset ?_ ?_,?_⟩
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    rw [mul_comm m]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp (hs hv)).1,
      (Nat.mul_pos hp h₀).ne'⟩
  · intro i hi
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hr hi)).1.trans
      (hm.trans (dvd_mul_right _ _)),(Nat.mul_pos h₀ hp).ne'⟩
  · rw [sum_union hd,hr',sum_image,← mul_sum]
    exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e

theorem extend {L m p b c : ℕ} (hm : b ∣ m) (h₀ : 0 < m) (hp : 0 < p)
    (old : ∀ t : ℕ, L ≤ t → t ≤ (m+1)/2 → ∃ s⊆m.divisors, ∑ i ∈ s,i = t)
    (digits : ∀ k : ℕ, c ≤ k → k < c+p →
      ∃ s⊆b.divisors, (∀ i ∈ s, ¬p ∣ i) ∧ ∑ i ∈ s,i = k)
    (overlap : L*p+c ≤ (m+1)/2+1) :
    ∀ t : ℕ, L ≤ t → t ≤ (m*p+1)/2 → ∃ s⊆(m*p).divisors, ∑ i ∈ s,i = t := by
  intro t ht ht'
  by_cases small : t ≤ (m+1)/2
  · obtain ⟨s,hs,he⟩ := old t ht small
    refine ⟨s,?_,he⟩
    intro i hi
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hs hi)).1.trans (dvd_mul_right _ _),
      (Nat.mul_pos h₀ hp).ne'⟩
  have hc : c ≤ t := by omega
  have hu : L ≤ (t-c)/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hv : (t-c)/p ≤ (m+1)/2 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have hk := Nat.mul_le_mul_right p (show m ≤ 2*((m+1)/2) by omega)
    linarith only [show 2*t ≤ m*p+1 by omega, hk, Nat.sub_le t c, hp]
  obtain ⟨s,hs,he⟩ := old _ hu hv
  have ha := digits (c+(t-c)%p) (Nat.le_add_right _ _)
    (Nat.add_lt_add_left (Nat.mod_lt _ hp) c)
  obtain ⟨r,hr,eh⟩ := paste hm h₀ hp s hs ha
  rw [he] at eh
  exact ⟨r,hr,by have hl := Nat.mod_add_div (t-c) p; omega⟩

theorem repeated {b L K : ℕ}
    (seed : ∀ t : ℕ, L ≤ t → t ≤ (b+1)/2 → ∃ s⊆b.divisors, ∑ i ∈ s,i = t)
    (digits : ∀ p : ℕ, p.Prime → p ∣ b → ∃ c : ℕ, L*p+c ≤ (b+1)/2+1 ∧
      ∀ k : ℕ, c ≤ k → k < c+p → ∃ s⊆b.divisors, (∀ i ∈ s, ¬p ∣ i) ∧ ∑ i ∈ s,i = k)
    (hl : 1 ≤ L) (overlap : L*K+L ≤ (b+1)/2+1)
    (n : ℕ) (hn : 0 < n) (hbn : b ∣ n) (hsm : ∀ p ∈ n.primeFactors, p ≤ K) :
    ∀ t : ℕ, L ≤ t → t ≤ (n+1)/2 → ∃ s⊆n.divisors, ∑ i ∈ s,i = t := by
  have dig (p : ℕ) (hp : p.Prime) (hpk : p ≤ K) :
      ∃ c : ℕ, L*p+c ≤ (b+1)/2+1 ∧
      ∀ k : ℕ, c ≤ k → k < c+p → ∃ s⊆b.divisors, (∀ i ∈ s, ¬p ∣ i) ∧ ∑ i ∈ s,i = k := by
    by_cases h : p ∣ b
    · exact digits p hp h
    have hv := Nat.mul_le_mul_left L hpk
    have hu := Nat.le_mul_of_pos_left p hl
    refine ⟨L,by omega,?_⟩
    intro k kl ku
    obtain ⟨s,hs,he⟩ := seed k kl (by omega)
    exact ⟨s,hs,fun i hi hd => h (hd.trans (Nat.mem_divisors.mp (hs hi)).1),he⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨r,rfl⟩ := hbn
    by_cases he : r = 1
    · rw [he,mul_one]
      exact seed
    have hp := Nat.minFac_prime he
    obtain ⟨u,hu⟩ := Nat.minFac_dvd r
    let m := b * u
    have heq : b*r = m*r.minFac := by
      calc b*r = b*(r.minFac*u) := congrArg (b*·) hu
           _ = m*r.minFac := by rw [mul_comm r.minFac,←mul_assoc]
    rw [heq] at hn hsm ⊢
    have hm : 0 < m := Nat.pos_of_mul_pos_right hn
    have hd : b ∣ m := dvd_mul_right _ _
    have ht : m < m*r.minFac := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hh := ih m (ht.trans_eq heq.symm) hm hd (by
      intro p h
      exact hsm p ((Nat.prime_of_mem_primeFactors h).mem_primeFactors
        ((Nat.dvd_of_mem_primeFactors h).trans (dvd_mul_right _ _)) hn.ne'))
    obtain ⟨c,hc,hdig⟩ := dig r.minFac hp
      (hsm _ (hp.mem_primeFactors (dvd_mul_left _ _) hn.ne'))
    have le := Nat.le_of_dvd hm hd
    exact extend hd hm hp.pos hh hdig (by omega)

theorem fill (L U : ℕ) (seed tail : List ℕ)
    (valid : ∀ t, L ≤ t → t ≤ U → ∃ s⊆seed.toFinset, ∑d ∈ s,d = t)
    (hd : (tail++seed).Nodup)
    (h : (tail.foldr (fun d z => (z.1+d,z.2 && decide (L+d ≤ z.1+1)))
      (U,true)).2 = true) :
    ∀ t, L ≤ t → t ≤ (tail.foldr
      (fun d z => (z.1+d,z.2 && decide (L+d ≤ z.1+1))) (U,true)).1 →
      ∃ s⊆(tail++seed).toFinset, ∑d ∈ s,d = t := by
  induction tail with
  | nil => simpa using valid
  | cons d xs ih =>
    rw [List.cons_append,List.nodup_cons] at hd
    rw [List.foldr_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    intro t hl hu
    rw [List.foldr_cons] at hu
    specialize ih hd.2 h.1
    let W := (xs.foldr (fun d z => (z.1+d,z.2 && decide (L+d ≤ z.1+1))) (U,true)).1
    have ho : L+d ≤ W+1 := h.2
    change t ≤ W+d at hu
    by_cases he : t ≤ W
    · obtain ⟨s,hs,hsum⟩ := ih t hl he
      exact ⟨s,hs.trans (by simp),hsum⟩
    · obtain ⟨s,hs,hsum⟩ := ih (t-d) (by omega) (show t-d ≤ W by omega)
      have hdn : d ∉ s := fun h' => hd.1 (List.mem_toFinset.mp (hs h'))
      refine ⟨insert d s,?_,?_⟩
      · simpa using insert_subset_insert d hs
      · rw [sum_insert hdn,hsum]
        omega

theorem fill_seed (b L U : ℕ) (seed tail : List ℕ) (hb : 0 < b)
    (test : (((seed.foldr (fun d z => z ||| (z <<< d)) 1 : ℕ) >>> L) &&&
      ((1 <<< (U-L+1)) - 1)) = ((1 <<< (U-L+1))-1))
    (hd : (tail++seed).Nodup) (hm : ∀ d ∈ tail++seed,d ∣ b)
    (ht : (tail.foldr (fun d z => (z.1+d,z.2 && decide (L+d ≤ z.1+1)))
      (U,true)).2 = true)
    (hu : (b+1)/2 ≤ (tail.foldr (fun d z => (z.1+d,z.2 && decide (L+d ≤ z.1+1)))
      (U,true)).1) :
    ∀ t, L ≤ t → t ≤ (b+1)/2 → ∃ s⊆b.divisors, ∑d ∈ s,d = t := by
  have valid : ∀ t, L ≤ t → t ≤ U → ∃ s⊆seed.toFinset, ∑d ∈ s,d = t := by
    intro x hlo hhi
    have hbit := congrArg (fun s : ℕ => s.testBit (x-L)) test
    rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_sub_of_le hlo,
      Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one] at hbit
    simp [show x-L < U-L+1 by omega] at hbit
    exact bit_rep (List.nodup_append.mp hd).2.1 hbit
  intro t hl h
  obtain ⟨s,hs,eh⟩ := fill L U seed tail valid hd ht t hl (h.trans hu)
  exact ⟨s,fun i hi => Nat.mem_divisors.mpr
    ⟨hm i (List.mem_toFinset.mp (hs hi)),hb.ne'⟩,eh⟩

theorem cert_suffix (b L K : ℕ) (ds : List (ℕ × ℕ × List ℕ))
    (hl : 1 ≤ L) (ho : L*K+L ≤ (b+1)/2+1)
    (hb : 0 < b)
    (hs : ∀ t, L ≤ t → t ≤ (b+1)/2 → ∃ s⊆b.divisors, ∑d ∈ s,d = t)
    (hp : (ds.map Prod.fst).prod = b)
    (hw : ∀ r ∈ ds, r.1.Prime ∧ L*r.1+r.2.1 ≤ (b+1)/2+1 ∧ r.2.2.Nodup ∧
      (∀ x ∈ r.2.2, x ∣ b ∧ ¬r.1 ∣ x) ∧
      (((r.2.2.foldr (fun d z => z ||| (z <<< d)) 1 : ℕ) >>> r.2.1) &&&
      ((1 <<< r.1) - 1)) = ((1 <<< r.1)-1)) :
    ∀ n : ℕ, 0 < n → b ∣ n → (∀ p ∈ n.primeFactors, p ≤ K) →
    ∀ t : ℕ, L ≤ t → t ≤ (n+1)/2 → ∃ s⊆n.divisors, ∑ i ∈ s,i = t := by
  refine repeated hs ?_ hl ho
  intro p hpd hd
  obtain ⟨r,hr,rfl⟩ := select hpd ds (by rw [hp]; exact hd) (fun r h => (hw r h).1)
  obtain ⟨-,h₁,h₂,h₃,h₄⟩ := hw r hr
  exact ⟨r.2.1,h₁,band b _ _ _ _ hb h₂ h₃ h₄⟩

theorem seed0 : ∀ n : ℕ, 0 < n → 1616615 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 1616615 70 6019
    [(5,17,[1,7,11,13,17]),(7,28,[1,5,11,13,17,19]),(11,17,[1,5,7,13,17,19]),(13,22,[1,5,7,11,17,19]),(17,35,[1,5,7,11,13,19,35]),(19,51,[1,5,7,11,13,17,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 1616615 16 57 [1,5,7,11,13,17,19] [230945,323323,146965,95095,46189,24871,13585,6545,3553,1729,935,455,247,143,77,35]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed1 : ∀ n : ℕ, 0 < n → 1956955 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 1956955 70 6019
    [(5,17,[1,7,11,13,17]),(7,51,[1,5,11,13,17,23,55]),(11,75,[1,5,7,13,17,23,35,65]),(13,51,[1,5,7,11,17,23,35,55]),(17,58,[1,5,7,11,13,23,35,55]),(23,51,[1,5,7,11,13,17,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 1956955 51 116 [1,5,7,11,13,17,23,35,55] [279565,391391,177905,115115,55913,35581,21505,10465,5083,2737,1547,805,455,221,119,65]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed2 : ∀ n : ℕ, 0 < n → 2467465 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 2467465 70 6019
    [(5,17,[1,7,11,13,17]),(7,51,[1,5,11,13,17,29,55]),(11,46,[1,5,7,13,17,29,35]),(13,51,[1,5,7,11,17,29,35,55]),(17,58,[1,5,7,11,13,29,35,55]),(29,51,[1,5,7,11,13,17,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 2467465 45 128 [1,5,7,11,13,17,29,35,55] [352495,493493,224315,145145,85085,44863,20735,13195,6545,3451,1885,1015,493,221,145,77]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed3 : ∀ n : ℕ, 0 < n → 2637635 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 2637635 70 6019
    [(5,17,[1,7,11,13,17]),(7,28,[1,5,11,13,17,31]),(11,35,[1,5,7,13,17,31,35]),(13,28,[1,5,7,11,17,31]),(17,35,[1,5,7,11,13,31,35]),(31,51,[1,5,7,11,13,17,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 2637635 28 92 [1,5,7,11,13,17,31,35] [239785,527527,376805,202895,85085,47957,34255,18445,7735,5797,2821,1547,715,455,221,119,65]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed4 : ∀ n : ℕ, 0 < n → 3148145 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 3148145 70 6019
    [(5,17,[1,7,11,13,17]),(7,65,[1,5,11,13,17,37,55]),(11,47,[1,5,7,13,17,35,37]),(13,40,[1,5,7,11,17,35,37]),(17,40,[1,5,7,11,13,35,37]),(37,51,[1,5,7,11,13,17,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 3148145 40 141 [1,5,7,11,13,17,35,37,55] [449735,629629,286195,185185,89947,57239,26455,16835,8177,4403,2035,1105,629,259,187,91]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed5 : ∀ n : ℕ, 0 < n → 3488485 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 3488485 70 6019
    [(5,17,[1,7,11,13,17]),(7,52,[1,5,11,13,17,41,55]),(11,52,[1,5,7,13,17,35,41]),(13,51,[1,5,7,11,17,35,41,55]),(17,51,[1,5,7,11,13,35,41,55]),(41,51,[1,5,7,11,13,17,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 3488485 51 134 [1,5,7,11,13,17,35,41,55] [697697,498355,268345,99671,85085,45305,24395,12155,6545,3731,1547,1105,533,287,143,77]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed6 : ∀ n : ℕ, 0 < n → 3658655 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 3658655 70 6019
    [(5,17,[1,7,11,13,17]),(7,65,[1,5,11,13,17,43,55,65]),(11,47,[1,5,7,13,17,35,43]),(13,46,[1,5,7,11,17,35,43]),(17,46,[1,5,7,11,13,35,43]),(43,51,[1,5,7,11,13,17,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 3658655 46 141 [1,5,7,11,13,17,35,43,55] [522665,731731,332605,215215,104533,56287,30745,16555,8041,3913,2365,1105,595,301,187,91]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed7 : ∀ n : ℕ, 0 < n → 2187185 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 2187185 70 6019
    [(5,23,[1,7,11,13,19,23]),(7,28,[1,5,11,13,19,23]),(11,23,[1,5,7,13,19,23]),(13,58,[1,5,7,11,19,23,35,55]),(19,58,[1,5,7,11,13,23,35,55]),(23,58,[1,5,7,11,13,19,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 2187185 58 176 [1,5,7,11,13,19,23,35,55,65] [312455,437437,198835,115115,62491,39767,19019,10465,5681,3059,1495,805,437,209,115]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed8 : ∀ n : ℕ, 0 < n → 2757755 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 2757755 70 6019
    [(5,29,[1,7,11,13,19,29]),(7,29,[1,5,11,13,19,29]),(11,29,[1,5,7,13,19,29]),(13,58,[1,5,7,11,19,29,35,55]),(19,58,[1,5,7,11,13,29,35,55]),(29,58,[1,5,7,11,13,19,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 2757755 58 182 [1,5,7,11,13,19,29,35,55,65] [250705,551551,393965,212135,95095,50141,35815,19285,8645,5005,2755,1463,715,385,209,95]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed9 : ∀ n : ℕ, 0 < n → 2947945 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 2947945 70 6019
    [(5,88,[1,7,11,13,19,31,77,91]),(7,60,[1,5,11,13,19,31,55,65]),(11,35,[1,5,7,13,19,31,35]),(13,46,[1,5,7,11,19,31,35]),(19,35,[1,5,7,11,13,31,35]),(31,58,[1,5,7,11,13,19,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 2947945 35 142 [1,5,7,11,13,19,31,35,55] [421135,589589,267995,155155,95095,53599,31031,14105,8645,4433,2387,1235,665,341,155,95]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed10 : ∀ n : ℕ, 0 < n → 3518515 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 3518515 70 6019
    [(5,74,[1,7,11,13,19,37,77]),(7,66,[1,5,11,13,19,37,55]),(11,35,[1,5,7,13,19,35]),(13,40,[1,5,7,11,19,35,37]),(19,40,[1,5,7,11,13,35,37]),(37,58,[1,5,7,11,13,19,35,55,65])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 3518515 35 93 [1,5,7,11,13,19,35,37] [502645,703703,319865,185185,100529,63973,38665,19019,9139,5291,2849,1463,715,407,209,95,55]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed11 : ∀ n : ℕ, 0 < n → 3898895 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 3898895 70 6019
    [(5,37,[1,7,11,13,19,41]),(7,52,[1,5,11,13,19,41,55]),(11,35,[1,5,7,13,19,35]),(13,51,[1,5,7,11,19,35,41,55]),(19,51,[1,5,7,11,13,35,41,55]),(41,58,[1,5,7,11,13,19,35,55,65])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 3898895 35 152 [1,5,7,11,13,19,35,41,55] [556985,779779,354445,205205,111397,59983,29315,19019,10127,5453,2717,1463,779,385,209,95]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed12 : ∀ n : ℕ, 0 < n → 3338335 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 3338335 70 6019
    [(5,40,[1,7,11,13,23,29]),(7,52,[1,5,11,13,23,29,55]),(11,82,[1,5,7,13,23,29,35,65]),(13,51,[1,5,7,11,23,29,35,55]),(23,58,[1,5,7,11,13,29,35,55]),(29,58,[1,5,7,11,13,23,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 3338335 39 140 [1,5,7,11,13,23,29,35,55] [476905,667667,303485,145145,115115,60697,29029,16445,8855,4669,2233,1265,667,319,161,91]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed13 : ∀ n : ℕ, 0 < n → 3568565 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 3568565 70 6019
    [(5,34,[1,7,11,13,23,31]),(7,39,[1,5,11,13,23,31]),(11,35,[1,5,7,13,23,31,35]),(13,58,[1,5,7,11,23,31,35,55]),(23,35,[1,5,7,11,13,31,35]),(31,58,[1,5,7,11,13,23,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 3568565 34 92 [1,5,7,11,13,23,31,35] [713713,509795,274505,155155,64883,46345,24955,14105,7843,3565,2093,1085,455,341,161,91,55]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed14 : ∀ n : ℕ, 0 < n → 4259255 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 4259255 70 6019
    [(5,34,[1,7,11,13,23,37]),(7,34,[1,5,11,13,23,37]),(11,53,[1,5,7,13,23,35,37]),(13,34,[1,5,7,11,23,35,37]),(23,40,[1,5,7,11,13,35,37]),(37,58,[1,5,7,11,13,23,35,55,65])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 4259255 34 98 [1,5,7,11,13,23,35,37] [851851,608465,387205,185185,121693,65527,37037,16835,11063,5957,2849,1495,805,407,185,115,65]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed15 : ∀ n : ℕ, 0 < n → 4499495 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 4499495 70 6019
    [(5,36,[1,7,11,13,29,31]),(7,40,[1,5,11,13,29,31]),(11,34,[1,5,7,13,29,31,35]),(13,34,[1,5,7,11,29,31]),(29,35,[1,5,7,11,13,31,35]),(31,58,[1,5,7,11,13,29,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 4499495 34 98 [1,5,7,11,13,29,31,35] [899899,642785,346115,155155,81809,58435,31465,14105,9889,5005,2639,1085,715,403,217,91,65]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed16 : ∀ n : ℕ, 0 < n → 2860165 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 2860165 70 6019
    [(5,24,[1,7,11,17,19]),(7,51,[1,5,11,17,19,23,55]),(11,22,[1,5,7,17,19,23]),(17,58,[1,5,7,11,19,23,35,55]),(19,51,[1,5,7,11,17,23,35,55]),(23,51,[1,5,7,11,17,19,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 2860165 22 61 [1,5,7,11,17,19,23] [260015,572033,408595,168245,124355,52003,37145,17765,8855,4807,3059,1615,805,437,209,119,55,35]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed17 : ∀ n : ℕ, 0 < n → 3606295 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 3606295 70 6019
    [(5,24,[1,7,11,17,19]),(7,51,[1,5,11,17,19,29,55]),(11,51,[1,5,7,17,19,29,35]),(17,58,[1,5,7,11,19,29,35,55]),(19,51,[1,5,7,11,17,29,35,55]),(29,51,[1,5,7,11,17,19,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 3606295 51 128 [1,5,7,11,17,19,29,35,55] [515185,721259,327845,212135,124355,65569,42427,19285,11305,6545,3451,1615,935,493,209,145,77]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed18 : ∀ n : ℕ, 0 < n → 3855005 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 3855005 70 6019
    [(5,24,[1,7,11,17,19]),(7,28,[1,5,11,17,19,31]),(11,47,[1,5,7,17,19,31,35]),(17,46,[1,5,7,11,19,31,35]),(19,46,[1,5,7,11,17,31,35,55]),(31,51,[1,5,7,11,17,19,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 3855005 46 135 [1,5,7,11,17,19,31,35,55] [550715,771001,350455,226765,124355,70091,50065,24871,11935,7315,4123,2261,1085,595,323,155,85]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed19 : ∀ n : ℕ, 0 < n → 4365515 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 4365515 70 6019
    [(5,123,[1,7,11,17,23,29,77,119]),(7,66,[1,5,11,17,23,29,55]),(11,85,[1,5,7,17,23,29,35,85]),(17,51,[1,5,7,11,23,29,35,55]),(23,51,[1,5,7,11,17,29,35,55]),(29,51,[1,5,7,11,17,23,35,55])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 4365515 51 132 [1,5,7,11,17,23,29,35,55] [623645,873103,396865,256795,150535,79373,51359,27115,13685,7337,3451,1955,1015,493,253,145,77]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem seed20 : ∀ n : ℕ, 0 < n → 3380195 ∣ n → (∀ p ∈ n.primeFactors,p ≤ 6019) →
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine cert_suffix 3380195 70 6019
    [(5,17,[1,7,13,17,19]),(7,82,[1,5,13,17,19,23,65,85]),(13,75,[1,5,7,17,19,23,35,85]),(17,88,[1,5,7,13,19,23,35,65,91]),(19,75,[1,5,7,13,17,23,35,65,85]),(23,82,[1,5,7,13,17,19,35,65,85])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact fill_seed 3380195 70 200 [1,5,7,13,17,19,23,35,65,85] [482885,676039,260015,198835,96577,52003,39767,20995,11305,5681,3059,1729,805,455,247,119]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)
theorem smooth {b n : ℕ} (hn : 0 < n) (hc : b ∣ n) (hb : b ∈ ([1616615,1956955,2467465,2637635,3148145,3488485,3658655,2187185,2757755,2947945,3518515,3898895,3338335,3568565,4259255,4499495,2860165,3606295,3855005,4365515,3380195] : List ℕ))
    (hp : ∀ p ∈ n.primeFactors,p ≤ 6019) :
    ∀ t : ℕ, 70 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed0 n hn hc hp
  · exact seed1 n hn hc hp
  · exact seed2 n hn hc hp
  · exact seed3 n hn hc hp
  · exact seed4 n hn hc hp
  · exact seed5 n hn hc hp
  · exact seed6 n hn hc hp
  · exact seed7 n hn hc hp
  · exact seed8 n hn hc hp
  · exact seed9 n hn hc hp
  · exact seed10 n hn hc hp
  · exact seed11 n hn hc hp
  · exact seed12 n hn hc hp
  · exact seed13 n hn hc hp
  · exact seed14 n hn hc hp
  · exact seed15 n hn hc hp
  · exact seed16 n hn hc hp
  · exact seed17 n hn hc hp
  · exact seed18 n hn hc hp
  · exact seed19 n hn hc hp
  · exact seed20 n hn hc hp
end NineHalf

namespace NineHalf
open Finset
private theorem euler {n : ℕ} (hn : n ≠ 0)
    (ha : n < ∑ d ∈ n.properDivisors,d) :
    2 * (∏ p ∈ n.primeFactors,(p-1)) < ∏ p ∈ n.primeFactors,p := by
  have hd : 0 < ∏ p ∈ n.primeFactors,(p-1) := prod_pos
    (fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  have he : 2*n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  suffices (2*(∏ p ∈ n.primeFactors,(p-1)))*n < (∏ p ∈ n.primeFactors,p)*n from
    Nat.lt_of_mul_lt_mul_right this
  calc
    _ = 2*n*(∏ p ∈ n.primeFactors,(p-1)) := by ring
    _ < (∑ d ∈ n.divisors,d)*(∏ p ∈ n.primeFactors,(p-1)) := Nat.mul_lt_mul_of_pos_right he hd
    _ ≤ _ := by
      rw [Nat.sum_divisors hn]
      have ht : ∀ p ∈ n.primeFactors,
          (∑ i ∈ range (n.factorization p+1),p^i)*(p-1) ≤ p*p^(n.factorization p) := by
        intro p hp
        have hl := (Nat.prime_of_mem_primeFactors hp).one_lt.le
        have hh := geom_sum_mul_add (p-1) (n.factorization p+1)
        rw [Nat.sub_add_cancel hl,pow_succ'] at hh
        omega
      have hz := prod_le_prod (f:=fun p => (∑ i ∈ range (n.factorization p+1), p^i)*(p-1))
        (fun _ _ => Nat.zero_le _) ht
      rw [prod_mul_distrib,prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn] at hz
      exact hz

private theorem compare_prod {ps qs : List ℕ}
    (h : List.Forall₂ (fun p q => 1 < p ∧ p ≤ q) ps qs) :
    qs.prod*(ps.map (·-1)).prod ≤ ps.prod*(qs.map (·-1)).prod := by
  induction h with
  | nil => simp
  | @cons p q ps qs hp _ ih =>
    simp only [List.prod_cons,List.map_cons]
    have hm : q*(p-1) ≤ p*(q-1) := by
      have hu := Nat.sub_add_cancel hp.1.le
      have hv := Nat.sub_add_cancel (hp.1.le.trans hp.2)
      linarith only [congrArg (q*·) hu,congrArg (p*·) hv,hp.2]
    calc
      _ = q*(p-1)*(qs.prod*(ps.map (·-1)).prod) := by ring
      _ ≤ p*(q-1)*(ps.prod*(qs.map (·-1)).prod) := Nat.mul_le_mul hm ih
      _ = _ := by ring

private theorem floor_bad {ps qs : List ℕ}
    (hf : List.Forall₂ (fun p q => 1 < p ∧ p ≤ q) ps qs)
    (ha : 2*(qs.map (·-1)).prod < qs.prod)
    (hl : ps.prod ≤ 2*(ps.map (·-1)).prod) : False := by
  have e := compare_prod hf
  have hp : 0 < (ps.map (·-1)).prod := by
    clear e ha hl
    induction hf with
    | nil => simp
    | cons a _ ih =>
      rw [List.map_cons,List.prod_cons]
      exact Nat.mul_pos (Nat.sub_pos_of_lt a.1) ih
  have ht := Nat.mul_lt_mul_of_pos_right ha hp
  have hk := Nat.mul_le_mul_right (qs.map (·-1)).prod hl
  linarith only [e,ht,hk]

private theorem support_data {n : ℕ} (ho : Odd n) (ha : n < ∑ d ∈ n.properDivisors,d)
    (h₃ : ¬ 3 ∣ n) :
    let ps := n.primeFactors.sort (· ≤ ·)
    List.Pairwise (· < ·) ps ∧ (∀ p ∈ ps, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3) ∧
    2*(ps.map (·-1)).prod < ps.prod ∧ ps.prod ∣ n := by
  intro ps
  have nd : ps.Nodup := Finset.sort_nodup _ _
  have h₁ : ps.toFinset = n.primeFactors := by simp [ps]
  have h₂ : (∏ p ∈ n.primeFactors,p) = ps.prod := by
    simpa only [h₁,List.map_id,id_eq] using List.prod_toFinset id nd
  have h₄ := List.prod_toFinset (fun p => p-1) nd
  rw [h₁] at h₄
  have hae := euler ho.pos.ne' ha
  rw [h₂,h₄] at hae
  refine ⟨List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _),?_,hae,
    h₂ ▸ Nat.prod_primeFactors_dvd n⟩
  intro p hp
  have hp' : p ∈ n.primeFactors := by simpa [ps] using hp
  have hd := Nat.dvd_of_mem_primeFactors hp'
  refine ⟨Nat.prime_of_mem_primeFactors hp',?_,fun e => h₃ (e ▸ hd)⟩
  rintro rfl
  have ht := Nat.mod_eq_zero_of_dvd hd
  have hl := Nat.odd_iff.mp ho
  omega

private theorem after_prime {p : ℕ} (hp : p.Prime) (u v : ℕ)
    (h : ∀ i : Fin v, u < i.val → ¬ i.val.Prime) (he : u < p) : v ≤ p := by
  by_contra! h'
  exact h ⟨p,h'⟩ he hp

private theorem bases : ∀ c ∈ ([11,13] : List ℕ),∀ d ∈ ([13,17] : List ℕ),
    ∀ e ∈ ([17,19,23,29] : List ℕ),∀ f ∈ ([19,23,29,31,37,41,43] : List ℕ),
    c < d → d < e → e < f →
    (e < 19 ∨ f < 43) → (e < 23 ∨ f < 41) → (e < 29 ∨ f < 37) →
    (d < 17 ∨ f < 37) → (d < 17 ∨ e < 23 ∨ f < 31) → (c < 13 ∨ f < 29) →
    5*7*c*d*e*f ∈ ([1616615,1956955,2467465,2637635,3148145,3488485,3658655,2187185,2757755,2947945,3518515,3898895,3338335,3568565,4259255,4499495,2860165,3606295,3855005,4365515,3380195] : List ℕ) := by
  intro c hc d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc hd
  rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> decide +kernel

theorem ranges {a b c d e f g h q : ℕ}
    (hs : List.Pairwise (· < ·) [a,b,c,d,e,f,g,h,q])
    (hp : ∀ p ∈ [a,b,c,d,e,f,g,h,q], Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3)
    (heul : 2*([a,b,c,d,e,f,g,h,q].map (·-1)).prod < [a,b,c,d,e,f,g,h,q].prod) :
    a*b*c*d*e*f ∈ ([1616615,1956955,2467465,2637635,3148145,3488485,3658655,2187185,2757755,2947945,3518515,3898895,3338335,3568565,4259255,4499495,2860165,3606295,3855005,4365515,3380195] : List ℕ) ∧
    (6020 ≤ h → a = 5 ∧ b = 7 ∧ c = 11 ∧ d = 13 ∧ e = 17 ∧ f = 19 ∧ (g = 23 ∨ g = 29 ∨ g = 31 ∨ g = 37)) := by
  simp only [List.pairwise_cons,List.forall_mem_cons] at hs
  have Hb : a < b := hs.1.1
  have Hc : b < c := hs.2.1.1
  have Hd : c < d := hs.2.2.1.1
  have He : d < e := hs.2.2.2.1.1
  have Hf : e < f := hs.2.2.2.2.1.1
  have Hg : f < g := hs.2.2.2.2.2.1.1
  have Hh : g < h := hs.2.2.2.2.2.2.1.1
  have Hq : h < q := hs.2.2.2.2.2.2.2.1.1
  clear hs
  have Pa := (hp a (by simp)).1
  have ha : 5 ≤ a := after_prime Pa 3 5 (by decide +kernel) (by have h := Pa.two_le; obtain ⟨-,h2,h3⟩ := hp a (by simp); omega)
  have Pb := (hp b (by simp)).1
  have hb : 7 ≤ b := after_prime Pb 5 7 (by decide +kernel) (lt_of_le_of_lt ha Hb)
  have Pc := (hp c (by simp)).1
  have hc : 11 ≤ c := after_prime Pc 7 11 (by decide +kernel) (lt_of_le_of_lt hb Hc)
  have Pd := (hp d (by simp)).1
  have hd : 13 ≤ d := after_prime Pd 11 13 (by decide +kernel) (lt_of_le_of_lt hc Hd)
  have Pe := (hp e (by simp)).1
  have he : 17 ≤ e := after_prime Pe 13 17 (by decide +kernel) (lt_of_le_of_lt hd He)
  have Pf := (hp f (by simp)).1
  have hf : 19 ≤ f := after_prime Pf 17 19 (by decide +kernel) (lt_of_le_of_lt he Hf)
  have Pg := (hp g (by simp)).1
  have hg : 23 ≤ g := after_prime Pg 19 23 (by decide +kernel) (lt_of_le_of_lt hf Hg)
  have Ph := (hp h (by simp)).1
  have hh : 29 ≤ h := after_prime Ph 23 29 (by decide +kernel) (lt_of_le_of_lt hg Hh)
  have Pq := (hp q (by simp)).1
  have hq : 31 ≤ q := after_prime Pq 29 31 (by decide +kernel) (lt_of_le_of_lt hh Hq)
  have m0  : f < 47 := by
    apply lt_of_not_ge
    intro bf
    have bg := after_prime Pg 47 53 (by decide +kernel) (lt_of_le_of_lt bf Hg)
    have bh := after_prime Ph 53 59 (by decide +kernel) (lt_of_le_of_lt bg Hh)
    have bq := after_prime Pq 59 61 (by decide +kernel) (lt_of_le_of_lt bh Hq)
    exact floor_bad (ps:=[5,7,11,13,17,47,53,59,61]) (qs:=[a,b,c,d,e,f,g,h,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,hb⟩ (.cons ⟨by decide,hc⟩ (.cons ⟨by decide,hd⟩ (.cons ⟨by decide,he⟩ (.cons ⟨by decide,bf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bh⟩ (.cons ⟨by decide,bq⟩ .nil))))))))) heul (by decide)
  have m1 (be : 19 ≤ e) : f < 43 := by
    apply lt_of_not_ge
    intro bf
    have bg := after_prime Pg 43 47 (by decide +kernel) (lt_of_le_of_lt bf Hg)
    have bh := after_prime Ph 47 53 (by decide +kernel) (lt_of_le_of_lt bg Hh)
    have bq := after_prime Pq 53 59 (by decide +kernel) (lt_of_le_of_lt bh Hq)
    exact floor_bad (ps:=[5,7,11,13,19,43,47,53,59]) (qs:=[a,b,c,d,e,f,g,h,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,hb⟩ (.cons ⟨by decide,hc⟩ (.cons ⟨by decide,hd⟩ (.cons ⟨by decide,be⟩ (.cons ⟨by decide,bf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bh⟩ (.cons ⟨by decide,bq⟩ .nil))))))))) heul (by decide)
  have m2 (be : 23 ≤ e) : f < 41 := by
    apply lt_of_not_ge
    intro bf
    have bg := after_prime Pg 41 43 (by decide +kernel) (lt_of_le_of_lt bf Hg)
    have bh := after_prime Ph 43 47 (by decide +kernel) (lt_of_le_of_lt bg Hh)
    have bq := after_prime Pq 47 53 (by decide +kernel) (lt_of_le_of_lt bh Hq)
    exact floor_bad (ps:=[5,7,11,13,23,41,43,47,53]) (qs:=[a,b,c,d,e,f,g,h,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,hb⟩ (.cons ⟨by decide,hc⟩ (.cons ⟨by decide,hd⟩ (.cons ⟨by decide,be⟩ (.cons ⟨by decide,bf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bh⟩ (.cons ⟨by decide,bq⟩ .nil))))))))) heul (by decide)
  have m3 (be : 29 ≤ e) : f < 37 := by
    apply lt_of_not_ge
    intro bf
    have bg := after_prime Pg 37 41 (by decide +kernel) (lt_of_le_of_lt bf Hg)
    have bh := after_prime Ph 41 43 (by decide +kernel) (lt_of_le_of_lt bg Hh)
    have bq := after_prime Pq 43 47 (by decide +kernel) (lt_of_le_of_lt bh Hq)
    exact floor_bad (ps:=[5,7,11,13,29,37,41,43,47]) (qs:=[a,b,c,d,e,f,g,h,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,hb⟩ (.cons ⟨by decide,hc⟩ (.cons ⟨by decide,hd⟩ (.cons ⟨by decide,be⟩ (.cons ⟨by decide,bf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bh⟩ (.cons ⟨by decide,bq⟩ .nil))))))))) heul (by decide)
  have m4 (bd : 17 ≤ d) : f < 37 := by
    apply lt_of_not_ge
    intro bf
    have be := after_prime Pe 17 19 (by decide +kernel) (lt_of_le_of_lt bd He)
    have bg := after_prime Pg 37 41 (by decide +kernel) (lt_of_le_of_lt bf Hg)
    have bh := after_prime Ph 41 43 (by decide +kernel) (lt_of_le_of_lt bg Hh)
    have bq := after_prime Pq 43 47 (by decide +kernel) (lt_of_le_of_lt bh Hq)
    exact floor_bad (ps:=[5,7,11,17,19,37,41,43,47]) (qs:=[a,b,c,d,e,f,g,h,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,hb⟩ (.cons ⟨by decide,hc⟩ (.cons ⟨by decide,bd⟩ (.cons ⟨by decide,be⟩ (.cons ⟨by decide,bf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bh⟩ (.cons ⟨by decide,bq⟩ .nil))))))))) heul (by decide)
  have m5 (bd : 17 ≤ d) (be : 23 ≤ e) : f < 31 := by
    apply lt_of_not_ge
    intro bf
    have bg := after_prime Pg 31 37 (by decide +kernel) (lt_of_le_of_lt bf Hg)
    have bh := after_prime Ph 37 41 (by decide +kernel) (lt_of_le_of_lt bg Hh)
    have bq := after_prime Pq 41 43 (by decide +kernel) (lt_of_le_of_lt bh Hq)
    exact floor_bad (ps:=[5,7,11,17,23,31,37,41,43]) (qs:=[a,b,c,d,e,f,g,h,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,hb⟩ (.cons ⟨by decide,hc⟩ (.cons ⟨by decide,bd⟩ (.cons ⟨by decide,be⟩ (.cons ⟨by decide,bf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bh⟩ (.cons ⟨by decide,bq⟩ .nil))))))))) heul (by decide)
  have m6  : d < 19 := by
    apply lt_of_not_ge
    intro bd
    have be := after_prime Pe 19 23 (by decide +kernel) (lt_of_le_of_lt bd He)
    have bf := after_prime Pf 23 29 (by decide +kernel) (lt_of_le_of_lt be Hf)
    have bg := after_prime Pg 29 31 (by decide +kernel) (lt_of_le_of_lt bf Hg)
    have bh := after_prime Ph 31 37 (by decide +kernel) (lt_of_le_of_lt bg Hh)
    have bq := after_prime Pq 37 41 (by decide +kernel) (lt_of_le_of_lt bh Hq)
    exact floor_bad (ps:=[5,7,11,19,23,29,31,37,41]) (qs:=[a,b,c,d,e,f,g,h,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,hb⟩ (.cons ⟨by decide,hc⟩ (.cons ⟨by decide,bd⟩ (.cons ⟨by decide,be⟩ (.cons ⟨by decide,bf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bh⟩ (.cons ⟨by decide,bq⟩ .nil))))))))) heul (by decide)
  have m7 (bc : 13 ≤ c) : f < 29 := by
    apply lt_of_not_ge
    intro bf
    have bd := after_prime Pd 13 17 (by decide +kernel) (lt_of_le_of_lt bc Hd)
    have be := after_prime Pe 17 19 (by decide +kernel) (lt_of_le_of_lt bd He)
    have bg := after_prime Pg 29 31 (by decide +kernel) (lt_of_le_of_lt bf Hg)
    have bh := after_prime Ph 31 37 (by decide +kernel) (lt_of_le_of_lt bg Hh)
    have bq := after_prime Pq 37 41 (by decide +kernel) (lt_of_le_of_lt bh Hq)
    exact floor_bad (ps:=[5,7,13,17,19,29,31,37,41]) (qs:=[a,b,c,d,e,f,g,h,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,hb⟩ (.cons ⟨by decide,bc⟩ (.cons ⟨by decide,bd⟩ (.cons ⟨by decide,be⟩ (.cons ⟨by decide,bf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bh⟩ (.cons ⟨by decide,bq⟩ .nil))))))))) heul (by decide)
  have m8  : b < 11 := by
    apply lt_of_not_ge
    intro bb
    have bc := after_prime Pc 11 13 (by decide +kernel) (lt_of_le_of_lt bb Hc)
    have bd := after_prime Pd 13 17 (by decide +kernel) (lt_of_le_of_lt bc Hd)
    have be := after_prime Pe 17 19 (by decide +kernel) (lt_of_le_of_lt bd He)
    have bf := after_prime Pf 19 23 (by decide +kernel) (lt_of_le_of_lt be Hf)
    have bg := after_prime Pg 23 29 (by decide +kernel) (lt_of_le_of_lt bf Hg)
    have bh := after_prime Ph 29 31 (by decide +kernel) (lt_of_le_of_lt bg Hh)
    have bq := after_prime Pq 31 37 (by decide +kernel) (lt_of_le_of_lt bh Hq)
    exact floor_bad (ps:=[5,11,13,17,19,23,29,31,37]) (qs:=[a,b,c,d,e,f,g,h,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,bb⟩ (.cons ⟨by decide,bc⟩ (.cons ⟨by decide,bd⟩ (.cons ⟨by decide,be⟩ (.cons ⟨by decide,bf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bh⟩ (.cons ⟨by decide,bq⟩ .nil))))))))) heul (by decide)
  have m9 (bh : 6020 ≤ h) : g < 41 := by
    apply lt_of_not_ge
    intro bg
    have bq : 6020 ≤ q := by omega
    exact floor_bad (ps:=[5,7,11,13,17,19,41,6020,6020]) (qs:=[a,b,c,d,e,f,g,h,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,hb⟩ (.cons ⟨by decide,hc⟩ (.cons ⟨by decide,hd⟩ (.cons ⟨by decide,he⟩ (.cons ⟨by decide,hf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bh⟩ (.cons ⟨by decide,bq⟩ .nil))))))))) heul (by decide)
  have m10 (bh : 6020 ≤ h) : f < 23 := by
    apply lt_of_not_ge
    intro bf
    have bg := after_prime Pg 23 29 (by decide +kernel) (lt_of_le_of_lt bf Hg)
    have bq : 6020 ≤ q := by omega
    exact floor_bad (ps:=[5,7,11,13,17,23,29,6020,6020]) (qs:=[a,b,c,d,e,f,g,h,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,hb⟩ (.cons ⟨by decide,hc⟩ (.cons ⟨by decide,hd⟩ (.cons ⟨by decide,he⟩ (.cons ⟨by decide,bf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bh⟩ (.cons ⟨by decide,bq⟩ .nil))))))))) heul (by decide)

  have a' : a < 7 := lt_of_not_ge fun k => m8.not_ge <| after_prime Pb 7 11 (by decide +kernel) (lt_of_le_of_lt k Hb)
  have c' : c < 17 := lt_of_not_ge fun k => m6.not_ge <| after_prime Pd 17 19 (by decide +kernel) (lt_of_le_of_lt k Hd)
  have e' : e < 31 := lt_of_not_ge fun k => (m3 (by omega)).not_ge <| after_prime Pf 31 37 (by decide +kernel) (lt_of_le_of_lt k Hf)
  have a₀ := (show ∀ i : Fin 7, i.val.Prime → 5 ≤ i.val → i.val = 5 by decide +kernel) ⟨a,a'⟩ Pa ha
  have b₀ := (show ∀ i : Fin 11, i.val.Prime → 7 ≤ i.val → i.val = 7 by decide +kernel) ⟨b,m8⟩ Pb hb
  have c₀ := (show ∀ i : Fin 17, i.val.Prime → 11 ≤ i.val → i.val ∈ ([11,13] : List ℕ) by decide +kernel) ⟨c,c'⟩ Pc hc
  have d₀ := (show ∀ i : Fin 19, i.val.Prime → 13 ≤ i.val → i.val ∈ ([13,17] : List ℕ) by decide +kernel) ⟨d,m6⟩ Pd hd
  have e₀ := (show ∀ i : Fin 31, i.val.Prime → 17 ≤ i.val → i.val ∈ ([17,19,23,29] : List ℕ) by decide +kernel) ⟨e,e'⟩ Pe he
  have f₀ := (show ∀ i : Fin 47, i.val.Prime → 19 ≤ i.val → i.val ∈ ([19,23,29,31,37,41,43] : List ℕ) by decide +kernel) ⟨f,m0⟩ Pf hf
  change a = 5 at a₀
  change b = 7 at b₀
  constructor
  · rw [a₀,b₀]
    apply bases c c₀ d d₀ e e₀ f f₀ Hd He Hf
    · exact or_iff_not_imp_left.mpr (fun h => m1 (by omega))
    · exact or_iff_not_imp_left.mpr (fun h => m2 (by omega))
    · exact or_iff_not_imp_left.mpr (fun h => m3 (by omega))
    · exact or_iff_not_imp_left.mpr (fun h => m4 (by omega))
    · exact or_iff_not_imp_left.mpr (fun h => or_iff_not_imp_left.mpr (fun i => m5 (by omega) (by omega)))
    · exact or_iff_not_imp_left.mpr (fun h => m7 (by omega))
  intro ht
  have hh := m10 ht
  replace hh : f = 19 := (show ∀ i : Fin 23, i.val.Prime → 19 ≤ i.val → i.val = 19 by decide +kernel) ⟨f,hh⟩ Pf hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at c₀ d₀ e₀
  exact ⟨a₀,b₀,by omega,by omega,by omega,hh,(show ∀ i : Fin 41, i.val.Prime → 23 ≤ i.val →
    i.val = 23 ∨ i.val = 29 ∨ i.val = 31 ∨ i.val = 37 by decide +kernel) ⟨g,m9 ht⟩ Pg hg⟩
theorem support {n : ℕ} (ho : Odd n) (ha : n < ∑ d ∈ n.properDivisors,d)
    (h₃ : ¬3 ∣ n) (hr : n.primeFactors.card = 9) :
    ∃ b ∈ ([1616615,1956955,2467465,2637635,3148145,3488485,3658655,2187185,2757755,2947945,3518515,3898895,3338335,3568565,4259255,4499495,2860165,3606295,3855005,4365515,3380195] : List ℕ), ∃ (ps : List ℕ) (h q : ℕ), ps.Nodup ∧ ps.length = 7 ∧
      (ps++[h,q]).toFinset = n.primeFactors ∧ b ∣ ps.prod ∧ (∀ p ∈ ps,p < h) ∧ h < q ∧
      (6020 ≤ h → ∃ g, (g = 23 ∨ g = 29 ∨ g = 31 ∨ g = 37) ∧ ps = [5,7,11,13,17,19,g]) := by
  obtain ⟨hs,hp,he,-⟩ := support_data ho ha h₃
  let ps := n.primeFactors.sort (· ≤ ·)
  have hl : ps.length = 9 := by simpa [ps] using hr
  have ht : ps.toFinset = n.primeFactors := by simp [ps]
  change ps.Pairwise (· < ·) at hs
  change ∀ p ∈ ps, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3 at hp
  change 2*(ps.map (·-1)).prod < ps.prod at he
  clear_value ps
  rcases ps with _|⟨a,ps⟩
  · simp at hl
  rcases ps with _|⟨b,ps⟩
  · simp at hl
  rcases ps with _|⟨c,ps⟩
  · simp at hl
  rcases ps with _|⟨d,ps⟩
  · simp at hl
  rcases ps with _|⟨e,ps⟩
  · simp at hl
  rcases ps with _|⟨f,ps⟩
  · simp at hl
  rcases ps with _|⟨g,ps⟩
  · simp at hl
  rcases ps with _|⟨h,ps⟩
  · simp at hl
  rcases ps with _|⟨q,ps⟩
  · simp at hl
  have endp : ps = [] := by simpa using hl
  subst ps
  obtain ⟨hb,hi⟩ := ranges hs hp he
  have nd := hs.nodup
  change ([a,b,c,d,e,f,g] ++ [h,q]).Nodup at nd
  simp only [List.pairwise_cons,List.forall_mem_cons] at hs
  refine ⟨_,hb,[a,b,c,d,e,f,g],h,q,(List.nodup_append.mp nd).1,rfl,ht,?_,?_,hs.2.2.2.2.2.2.2.1.1,?_⟩
  · exact ⟨g, by simp only [List.prod_cons,List.prod_nil];ring⟩
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  intro h₀
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,hg⟩ := hi h₀
  exact ⟨g,hg,rfl⟩
end NineHalf

namespace QuasiFlow
open Finset
private theorem geomEuler {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors,d)*(∏ p ∈ n.primeFactors,(p-1)) ≤ (∏ p ∈ n.primeFactors,p)*n := by
  rw [Nat.sum_divisors hn]
  have ht : ∀ p ∈ n.primeFactors,
      (∑ i ∈ range (n.factorization p+1),p^i)*(p-1) ≤ p*p^(n.factorization p) := by
    intro p hp
    have hl := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have hh := geom_sum_mul_add (p-1) (n.factorization p+1)
    rw [Nat.sub_add_cancel hl,pow_succ'] at hh
    omega
  have hz := prod_le_prod (f:=fun p => (∑ i ∈ range (n.factorization p+1), p^i)*(p-1))
    (fun _ _ => Nat.zero_le _) ht
  rw [prod_mul_distrib,prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn] at hz
  exact hz

private theorem budget (q : ℕ) (s : Finset ℕ) (h : ∀ p ∈ s, q ≤ p) :
    q * (∏ p ∈ s, p) ≤ q * (∏ p ∈ s, (p-1)) + s.card * (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have h₁ := h p (mem_insert_self _ _)
    have h₂ : ∀ i ∈ s, q ≤ i := fun i hi => h i (mem_insert_of_mem hi)
    rw [prod_insert hp, prod_insert hp,card_insert_of_notMem hp]
    have h₃ := Nat.mul_le_mul_left p (ih h₂)
    have h₄ := Nat.mul_le_mul_right (∏ k ∈ s,k) h₁
    have h₅ := Nat.mul_le_mul_left q <| Finset.prod_le_prod
      (s:=s) (f:=fun k : ℕ => k-1) (g:=fun k => k)
      (fun _ _ => Nat.zero_le _) (fun i _ => Nat.sub_le i 1)
    have h₆ := Nat.mul_le_mul_right (q * ∏ k ∈ s, (k-1))
      (show p ≤ (p-1)+1 by omega)
    linarith only [h₃,h₄,h₅,h₆]

theorem defect_bound {m t q d : ℕ} (ht : 0 < t) (hq : 0 < q)
    (hc : m.Coprime t) (hmin : ∀ p ∈ t.primeFactors, q ≤ p)
    (ha : m*t < ∑ i ∈ (m*t).properDivisors,i)
    (hd : d + (∑ i ∈ m.divisors,i) ≤ 2*m) :
    q*d < 2*m*t.primeFactors.card := by
  have he : 2*(m*t) < ∑ i ∈ (m*t).divisors, i := Nat.abundant_iff_sum_divisors.mp ha
  rw [hc.sum_divisors_mul] at he
  let A := ∏ p ∈ t.primeFactors,p
  let B := ∏ p ∈ t.primeFactors,(p-1)
  let C := ∑ i ∈ m.divisors,i
  have ha₀ : 0 < A := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hb₀ : 0 < B := Finset.prod_pos
    (fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  have hbd : q*A ≤ q*B + t.primeFactors.card*A := budget q _ hmin
  have he' : 2*m*B < C*A := by
    have h : 2*(m*t)*B < C*(∑ i ∈ t.divisors,i)*B := Nat.mul_lt_mul_of_pos_right he hb₀
    have e : C*((∑ i ∈ t.divisors,i)*B) ≤ C*(A*t) := Nat.mul_le_mul_left C (geomEuler ht.ne')
    refine Nat.lt_of_mul_lt_mul_right (show 2*m*B*t < C*A*t from ?_)
    linarith only [h,e]
  change d+C ≤ 2*m at hd
  have hu := Nat.mul_lt_mul_of_pos_left he' hq
  have hv := Nat.mul_le_mul_left (2*m) hbd
  have hw := Nat.mul_le_mul_right (q*A) hd
  refine Nat.lt_of_mul_lt_mul_right (show q*d*A < 2*m*t.primeFactors.card*A from ?_)
  linarith only [hu,hv,hw]

theorem extend_power {L m p c : ℕ} (h₀ : 0 < m) (hp : 0 < p)
    (old : ∀ t : ℕ, L ≤ t → t ≤ (m+1)/2 → ∃ s⊆m.divisors, ∑ i ∈ s,i = t)
    (digits : ∀ k : ℕ, c ≤ k → k < c+p →
      ∃ s⊆m.divisors, (∀ i ∈ s, ¬p ∣ i) ∧ ∑ i ∈ s,i = k)
    (overlap : L*p+c ≤ (m+1)/2+1) (a : ℕ) :
    ∀ t : ℕ, L ≤ t → t ≤ (m*p^a+1)/2 → ∃ s⊆(m*p^a).divisors, ∑ i ∈ s,i = t := by
  induction a with
  | zero => simpa using old
  | succ a ih =>
    rw [pow_succ,← mul_assoc]
    have hm : m ≤ m*p^a := Nat.le_mul_of_pos_right _ (pow_pos hp _)
    exact NineHalf.extend (dvd_mul_right _ _) (h₀.trans_le hm) hp ih digits (by omega)

theorem append_power {L m p : ℕ} (h₀ : 0 < m) (hp : 0 < p) (hf : ¬p ∣ m)
    (hl : 1 ≤ L)
    (old : ∀ t : ℕ, L ≤ t → t ≤ (m+1)/2 → ∃ s⊆m.divisors, ∑ i ∈ s,i = t)
    (overlap : L*p+L ≤ (m+1)/2+1) (a : ℕ) :
    ∀ t : ℕ, L ≤ t → t ≤ (m*p^a+1)/2 → ∃ s⊆(m*p^a).divisors, ∑ i ∈ s,i = t := by
  refine extend_power h₀ hp old ?_ overlap a
  intro k hk hk'
  have h := Nat.le_mul_of_pos_left p hl
  obtain ⟨s,hs,he⟩ := old k hk (by omega)
  exact ⟨s,hs,fun i hi hd => hf (hd.trans (Nat.mem_divisors.mp (hs hi)).1),he⟩

theorem terminal {L m p : ℕ} (hm : Odd m) (hp : p.Prime)
    (hf : ¬p ∣ m) (lp : 2*L+1 ≤ p) (pu : p ≤ m)
    (old : ∀ t : ℕ, L ≤ t → t ≤ (m+1)/2 → ∃ s⊆m.divisors, ∑ i ∈ s,i = t)
    (e : ℕ) (hₚ : Odd p) :
    ∃ s⊆(m*p^e).divisors, ∑ i ∈ s,i = (m*p^e+1)/2 := by
  have hmo := Nat.odd_iff.mp hm
  have hpo := Nat.odd_iff.mp hₚ
  have digits (t : ℕ) (hl : L ≤ t) (hu : t ≤ (m+1)/2) :
      ∃ s⊆m.divisors, (∀ i ∈ s, ¬p ∣ i) ∧ ∑ i ∈ s,i = t := by
    obtain ⟨s,hs,he⟩ := old t hl hu
    exact ⟨s,hs,fun i hi h => hf (h.trans (Nat.mem_divisors.mp (hs hi)).1),he⟩
  have dm := digits (p/2) (by omega) (by omega)
  have dp := digits ((p+1)/2) (by omega) (by omega)
  have aux : (∃ s⊆(m*p^e).divisors, 2*(∑ i ∈ s,i)+1 = m*p^e) ∧
      (∃ s⊆(m*p^e).divisors, 2*(∑ i ∈ s,i) = m*p^e+1) := by
    induction e with
    | zero =>
      rw [pow_zero,mul_one]
      obtain ⟨s,hs,es⟩ := old (m/2) (by omega) (by omega)
      obtain ⟨t,ht,et⟩ := old ((m+1)/2) (by omega) le_rfl
      exact ⟨⟨s,hs,by omega⟩,⟨t,ht,by omega⟩⟩
    | succ e ih =>
      obtain ⟨s,hs,es⟩ := ih.1
      have h₁ := Nat.mul_pos hm.pos (pow_pos hp.pos e)
      have h₂ := dvd_mul_right m (p^e)
      obtain ⟨u,hu,eu⟩ := NineHalf.paste h₂ h₁ hp.pos s hs dm
      obtain ⟨v,hv,ev⟩ := NineHalf.paste h₂ h₁ hp.pos s hs dp
      rw [pow_succ,←mul_assoc]
      exact ⟨⟨u,hu,by linarith only [eu,congrArg (·*p) es,show 2*(p/2)+1 = p by omega]⟩,
        ⟨v,hv,by linarith only [ev,congrArg (·*p) es,show 2*((p+1)/2) = p+1 by omega]⟩⟩
  obtain ⟨s,hs,he⟩ := aux.2
  exact ⟨s,hs,by rw [←he,Nat.mul_div_cancel_left _ (by decide)]⟩

end QuasiFlow

/- Freeze an exponent at the current lower bound or lift that bound by one.
   The positivity and two rational product bounds justify every prune. -/
namespace Box
open Finset
set_option maxHeartbeats 4000000 in
theorem defect {m g : ℕ} (hm : m ≠ 0)
    (hn : ¬m < ∑ d ∈ m.properDivisors, d)
    (ht : [5,7,11,13,17,19,g].toFinset = m.primeFactors)
    (hg : g = 23 ∨ g = 29 ∨ g = 31 ∨ g = 37) :
    564+(∑ i ∈ m.divisors,i) ≤ 2*m := by
  let geom (p e : ℕ) : ℕ := (p*p^e-1)/(p-1)
  let above (q : (ℕ × ℕ × Bool)) : ℕ := if q.2.2 then geom q.1 q.2.1 else q.1
  let below (q : (ℕ × ℕ × Bool)) : ℕ := if q.2.2 then q.1 ^ q.2.1 else q.1-1
  let base (q : (ℕ × ℕ × Bool)) : ℕ := q.1 ^ q.2.1
  let mass (q : (ℕ × ℕ × Bool)) : ℕ := geom q.1 q.2.1
  let prune (ps : List (ℕ × ℕ × Bool)) : Bool :=
    let a := (ps.map base).prod
    let b := (ps.map mass).prod
    let u := (ps.map above).prod
    let v := (ps.map below).prod
    2*a < b || (2*v-u)*a > 563*v

  let active (k : ℕ × ℕ) (q : (ℕ × ℕ × Bool)) : Bool := k.1==q.1 && k.2==q.2.1 && !q.2.2
  let lock (k : ℕ × ℕ) (q : (ℕ × ℕ × Bool)) : (ℕ × ℕ × Bool) := if active k q then (q.1,q.2.1,true) else q
  let lift (k : ℕ × ℕ) (q : (ℕ × ℕ × Bool)) : (ℕ × ℕ × Bool) := if active k q then (q.1,q.2.1+1,false) else q
  let step (k : ℕ × ℕ) (f : List (ℕ × ℕ × Bool) → Bool) (ps : List (ℕ × ℕ × Bool)) :=
    if ps.any (active k)
    then prune ps || (f (ps.map (lock k)) && f (ps.map (lift k)))
    else f ps
  let verify (l : List ℕ) (s : List (ℕ × ℕ)) := (s.foldr step prune) (l.map fun p => (p,1,false))
  have geom_rec {p : ℕ} (hp : 1 < p) (e : ℕ) :
      geom p e * (p-1) + 1 = p*p^e := by
    have h := geom_sum_mul_add (p-1) (e+1)
    rw [Nat.sub_add_cancel hp.le,pow_succ'] at h
    unfold geom
    rw [Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hp) (show p*p^e-1 = (∑ k ∈ range (e+1), p^k)*(p-1) by omega)]
    exact h

  have geom_eq {p : ℕ} (hp : 1 < p) (e : ℕ) :
      geom p e = ∑ k ∈ range (e+1), p^k := by
    have h := geom_sum_mul_add (p-1) (e+1)
    rw [Nat.sub_add_cancel hp.le,pow_succ'] at h
    exact Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hp) (by omega)

  have mono {p e k : ℕ} (hp : 1 < p) (he : k ≤ e) :
      geom p k * p^e ≤ geom p e * p^k := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.sub_pos_of_lt hp)
    linarith only [congrArg (·*p^e) (geom_rec hp k), congrArg (·*p^k) (geom_rec hp e),
      Nat.pow_le_pow_right (by omega : 0 < p) he]

  have smaller {f g : (ℕ × ℕ × Bool) → ℕ} {ps : List (ℕ × ℕ × Bool)} (h : ∀ q ∈ ps, f q ≤ g q) :
      (ps.map f).prod ≤ (ps.map g).prod := by
    induction ps with
    | nil => simp
    | cons q ps ih =>
      rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons]
      exact Nat.mul_le_mul (h q List.mem_cons_self) (ih (fun r hr => h r (List.mem_cons_of_mem _ hr)))

  let fits (E : ℕ → ℕ) (q : (ℕ × ℕ × Bool)) : Prop := 1 < q.1 ∧ q.2.1 ≤ E q.1 ∧ (q.2.2 = true → q.2.1 = E q.1)
  let val (E : ℕ → ℕ) (q : (ℕ × ℕ × Bool)) := q.1 ^ E q.1
  let sig (E : ℕ → ℕ) (q : (ℕ × ℕ × Bool)) := geom q.1 (E q.1)

  have end_bad {E : ℕ → ℕ} {ps : List (ℕ × ℕ × Bool)} {m s : ℕ} (ht : prune ps = true)
      (hfit : ∀ q ∈ ps, fits E q) (hm : (ps.map (val E)).prod = m) (hs : (ps.map (sig E)).prod = s)
      (hm₀ : 0 < m) (hl : s ≤ 2*m) (hu : 2*m ≤ s+563) : False := by
    let a := (ps.map base).prod
    let b := (ps.map mass).prod
    let u := (ps.map above).prod
    let v := (ps.map below).prod
    have ha : a ≤ m := by
      rw [←hm]
      exact smaller (f:=base) (fun q hq => Nat.pow_le_pow_right (Nat.zero_lt_of_lt (hfit q hq).1) (hfit q hq).2.1)
    have hb : b*m ≤ s*a := by
      have h : ∀ q ∈ ps, mass q * val E q ≤ sig E q * base q := fun q hq =>
        mono (hfit q hq).1 (hfit q hq).2.1
      have h' := smaller (f:=fun q => mass q * val E q) (g:=fun q => sig E q * base q) h
      rw [List.prod_map_mul,List.prod_map_mul,hm,hs] at h'
      exact h'
    have hv : s*v ≤ u*m := by
      have h : ∀ q ∈ ps, sig E q * below q ≤ above q * val E q := by
        intro q hq
        unfold sig below above val
        split
        next hh => rw [(hfit q hq).2.2 hh]
        have := geom_rec (hfit q hq).1 (E q.1)
        omega
      have h' := smaller (f:=fun q => sig E q * below q) (g:=fun q => above q * val E q) h
      rw [List.prod_map_mul,List.prod_map_mul,hm,hs] at h'
      exact h'
    unfold prune at ht
    simp only [Bool.or_eq_true,decide_eq_true_eq] at ht
    change 2*a < b ∨ (2*v-u)*a>563*v at ht
    rcases ht with ht|ht
    · linarith only [hb,Nat.mul_le_mul_right a hl,Nat.mul_lt_mul_of_pos_right ht hm₀]
    have hma := Nat.mul_le_mul_left (2*v-u) ha
    rw [Nat.sub_mul, Nat.sub_mul] at hma
    rw [Nat.sub_mul] at ht
    have h₂ : 2*v*m ≤ u*m+563*v := by linarith only [Nat.mul_le_mul_right v hu,hv]
    omega

  have lock_ok {E : ℕ → ℕ} {k : ℕ × ℕ} {q : (ℕ × ℕ × Bool)}
      (hf : fits E q) (he : k.2 = E k.1) : fits E (lock k q) := by
    unfold lock
    split
    next h =>
      simp only [active,Bool.and_eq_true,beq_iff_eq] at h
      exact ⟨hf.1,hf.2.1,fun _ => by change q.2.1 = E q.1;rw [←h.1.1,←h.1.2,he]⟩
    exact hf

  have lift_ok {E : ℕ → ℕ} {k : ℕ × ℕ} {q : (ℕ × ℕ × Bool)}
      (hf : fits E q) (he : k.2 ≠ E k.1) : fits E (lift k q) := by
    unfold lift
    split
    next h =>
      simp only [active,Bool.and_eq_true,beq_iff_eq] at h
      rewrite [h.1.1,h.1.2] at he
      exact ⟨hf.1,Nat.succ_le_of_lt (lt_of_le_of_ne hf.2.1 he),by simp⟩
    exact hf

  have walk {E : ℕ → ℕ} {ps : List (ℕ × ℕ × Bool)} {m s : ℕ}
      (sched : List (ℕ × ℕ))
      (hfit : ∀ q ∈ ps, fits E q) (hm : (ps.map (val E)).prod = m) (hs : (ps.map (sig E)).prod = s)
      (hm₀ : 0 < m) (hl : s ≤ 2*m) (hu : 2*m ≤ s+563)
      (ht : (sched.foldr step prune) ps = true) : False := by
    induction sched generalizing ps with
    | nil => exact end_bad ht hfit hm hs hm₀ hl hu
    | cons k sched ih =>
      rw [List.foldr_cons] at ht
      unfold step at ht
      split at ht
      · rw [Bool.or_eq_true,Bool.and_eq_true] at ht
        rcases ht with ht|⟨ht,ht'⟩
        · exact end_bad ht hfit hm hs hm₀ hl hu
        by_cases h : k.2 = E k.1
        · refine ih (ps:=ps.map (lock k)) ?_ ?_ ?_ ht
          · intro q hq; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
            exact lock_ok (hfit r hr) h
          · have h₀ : val E ∘ lock k = val E := by funext q; simp [val,lock];split <;> rfl
            rw [List.map_map,h₀,hm]
          · have h₀ : sig E ∘ lock k = sig E := by funext q; simp [sig,lock];split <;> rfl
            rw [List.map_map,h₀,hs]
        refine ih (ps:=ps.map (lift k)) ?_ ?_ ?_ ht'
        · intro q hq; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
          exact lift_ok (hfit r hr) h
        · have h₀ : val E ∘ lift k = val E := by funext q; simp [val,lift];split <;> rfl
          rw [List.map_map,h₀,hm]
        · have h₀ : sig E ∘ lift k = sig E := by funext q; simp [sig,lift];split <;> rfl
          rw [List.map_map,h₀,hs]
      exact ih hfit hm hs ht

  have lift_check {m : ℕ} (hm : m ≠ 0)
      (hn : ¬m < ∑ d ∈ m.properDivisors, d)
      (ps : List ℕ) (hd : ps.Nodup) (ht : ps.toFinset = m.primeFactors)
      (sched : List (ℕ × ℕ)) (check : verify ps sched = true) :
      564+(∑ i ∈ m.divisors,i) ≤ 2*m := by
    by_contra! bad
    let E : ℕ → ℕ := fun p => m.factorization p
    let ps' : List (ℕ × ℕ × Bool) := ps.map (fun p => (p,1,false))
    have hm' : (ps'.map (val E)).prod = m := by
      have h := List.prod_toFinset (fun p => p^m.factorization p) hd
      rw [ht,←Nat.prod_primeFactors_pow_factorization hm] at h
      dsimp only [ps']
      rw [List.map_map]
      exact h.symm
    have hs' : (ps'.map (sig E)).prod=∑ i ∈ m.divisors,i := by
      have h := List.prod_toFinset (fun p => geom p (E p)) hd
      rw [ht] at h
      dsimp only [ps']
      rw [List.map_map,Nat.sum_divisors hm]
      refine Eq.trans h.symm (Finset.prod_congr (s₂:=m.primeFactors) rfl ?_)
      intro p hp
      exact geom_eq (Nat.prime_of_mem_primeFactors hp).one_lt _
    refine walk sched ?_ hm' hs' (Nat.pos_of_ne_zero hm)
      (le_of_not_gt fun h => hn (Nat.abundant_iff_sum_divisors.mpr h)) (by omega) check
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    have hp' : p ∈ m.primeFactors := ht ▸ List.mem_toFinset.mpr hp
    refine ⟨(Nat.prime_of_mem_primeFactors hp').one_lt,?_,by simp⟩
    rw [← Nat.support_factorization] at hp'
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp')

  let schedule23 : List (ℕ × ℕ) := [(5,1),(7,1),(11,1),(5,2),(13,1),(17,1),(7,2),(19,1),(23,1),(5,3),(11,2),(13,2),(7,3),(5,4),(17,2),(19,2),(23,2),(11,3),(5,5),(7,4),(13,3),(5,6),(17,3),(7,5),(19,3),(11,4)]
  have q23 : verify [5,7,11,13,17,19,23] schedule23 = true := by decide +kernel

  let schedule29 : List (ℕ × ℕ) := [(5,1),(7,1),(11,1),(5,2),(13,1),(17,1),(7,2),(19,1),(5,3),(29,1),(11,2),(13,2),(7,3),(5,4),(17,2),(19,2),(11,3),(5,5),(7,4),(29,2),(13,3),(5,6),(17,3),(7,5),(19,3),(11,4),(13,4),(5,7),(29,3),(7,6),(17,4),(11,5),(5,8),(19,4)]
  have q29 : verify [5,7,11,13,17,19,29] schedule29 = true := by decide +kernel

  let schedule31 : List (ℕ × ℕ) := [(5,1),(7,1),(11,1),(5,2),(13,1),(17,1),(7,2),(19,1),(5,3),(31,1),(11,2),(13,2),(7,3),(5,4),(17,2),(19,2),(11,3),(5,5),(7,4),(13,3),(31,2),(5,6),(17,3),(7,5),(19,3),(11,4),(13,4),(5,7),(7,6),(31,3)]
  have q31 : verify [5,7,11,13,17,19,31] schedule31 = true := by decide +kernel

  let schedule37 : List (ℕ × ℕ) := [(5,1),(7,1),(11,1),(5,2),(13,1),(17,1),(7,2),(19,1),(5,3),(11,2),(37,1),(13,2),(7,3),(5,4),(17,2),(19,2),(11,3),(5,5),(7,4),(13,3),(37,2),(5,6),(17,3),(7,5),(19,3),(11,4),(13,4),(5,7),(7,6),(17,4),(11,5),(37,3),(5,8),(19,4)]
  have q37 : verify [5,7,11,13,17,19,37] schedule37 = true := by decide +kernel
  rcases hg with rfl|rfl|rfl|rfl
  · exact lift_check hm hn _ (by decide) ht _ q23
  · exact lift_check hm hn _ (by decide) ht _ q29
  · exact lift_check hm hn _ (by decide) ht _ q31
  · exact lift_check hm hn _ (by decide) ht _ q37
end Box

/- Seven-prime prefix classification common to the two eight-prime defect checks.
   In each table, width p encodes every exponent at least that large. -/
namespace D8Front
open Finset
private theorem compare_prod {ps qs : List ℕ}
    (h : List.Forall₂ (fun p q => 1 < p ∧ p ≤ q) ps qs) :
    qs.prod*(ps.map (·-1)).prod ≤ ps.prod*(qs.map (·-1)).prod := by
  induction h with
  | nil => simp
  | @cons p q ps qs hp _ ih =>
    simp only [List.prod_cons,List.map_cons]
    have hm : q*(p-1) ≤ p*(q-1) := by
      have hu := Nat.sub_add_cancel hp.1.le
      have hv := Nat.sub_add_cancel (hp.1.le.trans hp.2)
      linarith only [congrArg (q*·) hu,congrArg (p*·) hv,hp.2]
    calc
      _ = q*(p-1)*(qs.prod*(ps.map (·-1)).prod) := by ring
      _ ≤ p*(q-1)*(ps.prod*(qs.map (·-1)).prod) := Nat.mul_le_mul hm ih
      _ = _ := by ring

private theorem floor_bad {ps qs : List ℕ}
    (hf : List.Forall₂ (fun p q => 1 < p ∧ p ≤ q) ps qs)
    (ha : 2*(qs.map (·-1)).prod < qs.prod)
    (hl : ps.prod ≤ 2*(ps.map (·-1)).prod) : False := by
  have e := compare_prod hf
  have hp : 0 < (ps.map (·-1)).prod := by
    clear e ha hl
    induction hf with
    | nil => simp
    | cons a _ ih =>
      rw [List.map_cons,List.prod_cons]
      exact Nat.mul_pos (Nat.sub_pos_of_lt a.1) ih
  have ht := Nat.mul_lt_mul_of_pos_right ha hp
  have hk := Nat.mul_le_mul_right (qs.map (·-1)).prod hl
  linarith only [e,ht,hk]

private theorem after_prime {p : ℕ} (hp : p.Prime) (u v : ℕ)
    (h : ∀ i : Fin v, u < i.val → ¬ i.val.Prime) (he : u < p) : v ≤ p := by
  by_contra! h'
  exact h ⟨p,h'⟩ he hp

theorem ranges {a b c d e f g q : ℕ}
    (hs : List.Pairwise (· < ·) [a,b,c,d,e,f,g,q])
    (hp : ∀ p ∈ [a,b,c,d,e,f,g,q], Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3)
    (heul : 2*([a,b,c,d,e,f,g,q].map (·-1)).prod < [a,b,c,d,e,f,g,q].prod) :
    a = 5 ∧ b = 7 ∧ c = 11 ∧ (d = 13 ∨ d = 17) ∧ (e = 17 ∨ e = 19) ∧
    (f = 19 ∨ f = 23 ∨ f = 29 ∨ f = 31) ∧ g < 79 := by
  simp only [List.pairwise_cons,List.forall_mem_cons] at hs
  have Hb : a < b := hs.1.1
  have Hc : b < c := hs.2.1.1
  have Hd : c < d := hs.2.2.1.1
  have He : d < e := hs.2.2.2.1.1
  have Hf : e < f := hs.2.2.2.2.1.1
  have Hg : f < g := hs.2.2.2.2.2.1.1
  have Hq : g < q := hs.2.2.2.2.2.2.1.1
  clear hs
  have Pa := (hp a (by simp)).1
  have ha : 5 ≤ a := after_prime Pa 3 5 (by decide +kernel) (by have h := Pa.two_le; obtain ⟨-,h2,h3⟩ := hp a (by simp); omega)
  have Pb := (hp b (by simp)).1
  have hb : 7 ≤ b := after_prime Pb 5 7 (by decide +kernel) (lt_of_le_of_lt ha Hb)
  have Pc := (hp c (by simp)).1
  have hc : 11 ≤ c := after_prime Pc 7 11 (by decide +kernel) (lt_of_le_of_lt hb Hc)
  have Pd := (hp d (by simp)).1
  have hd : 13 ≤ d := after_prime Pd 11 13 (by decide +kernel) (lt_of_le_of_lt hc Hd)
  have Pe := (hp e (by simp)).1
  have he : 17 ≤ e := after_prime Pe 13 17 (by decide +kernel) (lt_of_le_of_lt hd He)
  have Pf := (hp f (by simp)).1
  have hf : 19 ≤ f := after_prime Pf 17 19 (by decide +kernel) (lt_of_le_of_lt he Hf)
  have Pg := (hp g (by simp)).1
  have hg : 23 ≤ g := after_prime Pg 19 23 (by decide +kernel) (lt_of_le_of_lt hf Hg)
  have Pq := (hp q (by simp)).1
  have hq : 29 ≤ q := after_prime Pq 23 29 (by decide +kernel) (lt_of_le_of_lt hg Hq)
  have m0 : b < 11 := by
    apply lt_of_not_ge
    intro bb
    have bc := after_prime Pc 11 13 (by decide +kernel) (lt_of_le_of_lt bb Hc)
    have bd := after_prime Pd 13 17 (by decide +kernel) (lt_of_le_of_lt bc Hd)
    have be := after_prime Pe 17 19 (by decide +kernel) (lt_of_le_of_lt bd He)
    have bf := after_prime Pf 19 23 (by decide +kernel) (lt_of_le_of_lt be Hf)
    have bg := after_prime Pg 23 29 (by decide +kernel) (lt_of_le_of_lt bf Hg)
    have bq := after_prime Pq 29 31 (by decide +kernel) (lt_of_le_of_lt bg Hq)
    exact floor_bad (ps:=[5,11,13,17,19,23,29,31]) (qs:=[a,b,c,d,e,f,g,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,bb⟩ (.cons ⟨by decide,bc⟩ (.cons ⟨by decide,bd⟩ (.cons ⟨by decide,be⟩ (.cons ⟨by decide,bf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bq⟩ .nil)))))))) heul (by decide)
  have m1 : c < 13 := by
    apply lt_of_not_ge
    intro bc
    have bd := after_prime Pd 13 17 (by decide +kernel) (lt_of_le_of_lt bc Hd)
    have be := after_prime Pe 17 19 (by decide +kernel) (lt_of_le_of_lt bd He)
    have bf := after_prime Pf 19 23 (by decide +kernel) (lt_of_le_of_lt be Hf)
    have bg := after_prime Pg 23 29 (by decide +kernel) (lt_of_le_of_lt bf Hg)
    have bq := after_prime Pq 29 31 (by decide +kernel) (lt_of_le_of_lt bg Hq)
    exact floor_bad (ps:=[5,7,13,17,19,23,29,31]) (qs:=[a,b,c,d,e,f,g,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,hb⟩ (.cons ⟨by decide,bc⟩ (.cons ⟨by decide,bd⟩ (.cons ⟨by decide,be⟩ (.cons ⟨by decide,bf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bq⟩ .nil)))))))) heul (by decide)
  have m2 : d < 19 := by
    apply lt_of_not_ge
    intro bd
    have be := after_prime Pe 19 23 (by decide +kernel) (lt_of_le_of_lt bd He)
    have bf := after_prime Pf 23 29 (by decide +kernel) (lt_of_le_of_lt be Hf)
    have bg := after_prime Pg 29 31 (by decide +kernel) (lt_of_le_of_lt bf Hg)
    have bq := after_prime Pq 31 37 (by decide +kernel) (lt_of_le_of_lt bg Hq)
    exact floor_bad (ps:=[5,7,11,19,23,29,31,37]) (qs:=[a,b,c,d,e,f,g,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,hb⟩ (.cons ⟨by decide,hc⟩ (.cons ⟨by decide,bd⟩ (.cons ⟨by decide,be⟩ (.cons ⟨by decide,bf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bq⟩ .nil)))))))) heul (by decide)
  have m3 : e < 23 := by
    apply lt_of_not_ge
    intro be
    have bf := after_prime Pf 23 29 (by decide +kernel) (lt_of_le_of_lt be Hf)
    have bg := after_prime Pg 29 31 (by decide +kernel) (lt_of_le_of_lt bf Hg)
    have bq := after_prime Pq 31 37 (by decide +kernel) (lt_of_le_of_lt bg Hq)
    exact floor_bad (ps:=[5,7,11,13,23,29,31,37]) (qs:=[a,b,c,d,e,f,g,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,hb⟩ (.cons ⟨by decide,hc⟩ (.cons ⟨by decide,hd⟩ (.cons ⟨by decide,be⟩ (.cons ⟨by decide,bf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bq⟩ .nil)))))))) heul (by decide)
  have m4 : f < 37 := by
    apply lt_of_not_ge
    intro bf
    have bg := after_prime Pg 37 41 (by decide +kernel) (lt_of_le_of_lt bf Hg)
    have bq := after_prime Pq 41 43 (by decide +kernel) (lt_of_le_of_lt bg Hq)
    exact floor_bad (ps:=[5,7,11,13,17,37,41,43]) (qs:=[a,b,c,d,e,f,g,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,hb⟩ (.cons ⟨by decide,hc⟩ (.cons ⟨by decide,hd⟩ (.cons ⟨by decide,he⟩ (.cons ⟨by decide,bf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bq⟩ .nil)))))))) heul (by decide)
  have bg : g < 79 := by
    apply lt_of_not_ge
    intro bg
    have bq : 80 ≤ q := by omega
    exact floor_bad (ps:=[5,7,11,13,17,19,79,80]) (qs:=[a,b,c,d,e,f,g,q])
      (.cons ⟨by decide,ha⟩ (.cons ⟨by decide,hb⟩ (.cons ⟨by decide,hc⟩ (.cons ⟨by decide,hd⟩ (.cons ⟨by decide,he⟩ (.cons ⟨by decide,hf⟩ (.cons ⟨by decide,bg⟩ (.cons ⟨by decide,bq⟩ .nil)))))))) heul (by decide)
  have a' : a < 7 := lt_of_not_ge fun k => m0.not_ge <| after_prime Pb 7 11 (by decide +kernel) (lt_of_le_of_lt k Hb)
  exact ⟨(show ∀ x : Fin 7, x.val.Prime → 5 ≤ x.val → x.val = 5 by decide +kernel) ⟨a,a'⟩ Pa ha,
    (show ∀ x : Fin 11, x.val.Prime → 7 ≤ x.val → x.val = 7 by decide +kernel) ⟨b,m0⟩ Pb hb,
    (show ∀ x : Fin 13, x.val.Prime → 11 ≤ x.val → x.val = 11 by decide +kernel) ⟨c,m1⟩ Pc hc,
    (show ∀ x : Fin 19, x.val.Prime → 13 ≤ x.val → x.val = 13 ∨ x.val = 17 by decide +kernel) ⟨d,m2⟩ Pd hd,
    (show ∀ x : Fin 23, x.val.Prime → 17 ≤ x.val → x.val = 17 ∨ x.val = 19 by decide +kernel) ⟨e,m3⟩ Pe he,
    (show ∀ x : Fin 37, x.val.Prime → 19 ≤ x.val → x.val = 19 ∨ x.val = 23 ∨ x.val = 29 ∨ x.val = 31 by decide +kernel) ⟨f,m4⟩ Pf hf ,bg⟩

set_option maxHeartbeats 1000000 in
theorem classify : ∀ d ∈ ([13,17] : List ℕ), ∀ e ∈ ([17,19] : List ℕ), ∀ f ∈ ([19,23,29,31] : List ℕ),
    ∀ g : Fin 79, d < e → e < f → f < g.val → g.val.Prime →
    2*([5,7,11,d,e,f,g.val].map (·-1)).prod*g.val < [5,7,11,d,e,f,g.val].prod*(g.val+1) →
    [5,7,11,d,e,f,g.val] ∈ ([[5,7,11,13,17,19,23],[5,7,11,13,17,19,29],[5,7,11,13,17,19,31],[5,7,11,13,17,19,37],[5,7,11,13,17,19,41],[5,7,11,13,17,19,43],[5,7,11,13,17,19,47],[5,7,11,13,17,19,53],[5,7,11,13,17,19,59],[5,7,11,13,17,19,61],[5,7,11,13,17,19,67],[5,7,11,13,17,19,71],[5,7,11,13,17,19,73],[5,7,11,13,17,23,29],[5,7,11,13,17,23,31],[5,7,11,13,17,23,37],[5,7,11,13,17,23,41],[5,7,11,13,17,23,43],[5,7,11,13,17,23,47],[5,7,11,13,17,23,53],[5,7,11,13,17,29,31],[5,7,11,13,17,29,37],[5,7,11,13,17,29,41],[5,7,11,13,17,29,43],[5,7,11,13,17,31,37],[5,7,11,13,17,31,41],[5,7,11,13,19,23,29],[5,7,11,13,19,23,31],[5,7,11,13,19,23,37],[5,7,11,13,19,23,41],[5,7,11,13,19,23,43],[5,7,11,13,19,23,47],[5,7,11,13,19,29,31],[5,7,11,13,19,29,37],[5,7,11,13,19,31,37],[5,7,11,17,19,23,29],[5,7,11,17,19,23,31]] : List (List ℕ)) := by
  decide +kernel

theorem filtered {a b c d e f g h : ℕ}
    (hs : List.Pairwise (· < ·) [a,b,c,d,e,f,g,h])
    (hp : ∀ p ∈ [a,b,c,d,e,f,g,h], Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3)
    (heul : 2*([a,b,c,d,e,f,g,h].map (·-1)).prod < [a,b,c,d,e,f,g,h].prod) :
    [a,b,c,d,e,f,g] ∈ ([[5,7,11,13,17,19,23],[5,7,11,13,17,19,29],[5,7,11,13,17,19,31],[5,7,11,13,17,19,37],[5,7,11,13,17,19,41],[5,7,11,13,17,19,43],[5,7,11,13,17,19,47],[5,7,11,13,17,19,53],[5,7,11,13,17,19,59],[5,7,11,13,17,19,61],[5,7,11,13,17,19,67],[5,7,11,13,17,19,71],[5,7,11,13,17,19,73],[5,7,11,13,17,23,29],[5,7,11,13,17,23,31],[5,7,11,13,17,23,37],[5,7,11,13,17,23,41],[5,7,11,13,17,23,43],[5,7,11,13,17,23,47],[5,7,11,13,17,23,53],[5,7,11,13,17,29,31],[5,7,11,13,17,29,37],[5,7,11,13,17,29,41],[5,7,11,13,17,29,43],[5,7,11,13,17,31,37],[5,7,11,13,17,31,41],[5,7,11,13,19,23,29],[5,7,11,13,19,23,31],[5,7,11,13,19,23,37],[5,7,11,13,19,23,41],[5,7,11,13,19,23,43],[5,7,11,13,19,23,47],[5,7,11,13,19,29,31],[5,7,11,13,19,29,37],[5,7,11,13,19,31,37],[5,7,11,17,19,23,29],[5,7,11,17,19,23,31]] : List (List ℕ)) := by
  obtain ⟨rfl,rfl,rfl,hd,he,hf,hg⟩ := ranges hs hp heul
  simp only [List.pairwise_cons,List.forall_mem_cons] at hs
  have hg' : g < h := hs.2.2.2.2.2.2.1.1
  have hgp := (hp g (by simp)).1
  have hh' : 2*([5,7,11,d,e,f,g].map (·-1)).prod*(h-1) < [5,7,11,d,e,f,g].prod*h := by
    change 2*(([5,7,11,d,e,f,g]++[h]).map (·-1)).prod < ([5,7,11,d,e,f,g]++[h]).prod at heul
    rw [List.map_append,List.prod_append,List.prod_append,List.map_singleton,List.prod_singleton,List.prod_singleton,←mul_assoc] at heul
    exact heul
  have hh₀ : h*g ≤ (h-1)*(g+1) := by
    have ht : h-1+1 = h := Nat.sub_add_cancel (by omega)
    linarith only [ht,congrArg (·*g) ht,hg']
  refine classify d (by simpa using hd) e (by simpa using he) f (by simpa using hf) ⟨g,hg⟩
    hs.2.2.2.1.1 hs.2.2.2.2.1.1 hs.2.2.2.2.2.1.1 hgp ?_
  dsimp only
  refine Nat.lt_of_mul_lt_mul_right ?_ (a:=h)
  linarith only [Nat.mul_lt_mul_of_pos_right hh' (Nat.succ_pos g),
    Nat.mul_le_mul_left (2*([5,7,11,d,e,f,g].map (·-1)).prod) hh₀]

end D8Front

namespace ZeroCheck
open Finset

set_option maxHeartbeats 5000000 in
theorem no_eight {m : ℕ} (ho : Odd m) (h₃ : ¬3 ∣ m) (hr : m.primeFactors.card = 8) :
    (∑ i ∈ m.divisors,i) ≠ 2*m := by
  let geom (p e : ℕ) : ℕ := (p*p^e-1)/(p-1)
  let width (p : ℕ) : ℕ := if p < 10 then 8 else if p < 13 then 7 else if p < 17 then 6 else
     if p < 19 then 5 else if p < 37 then 4 else if p < 53 then 3 else 2

  let rem (N s : ℕ) : ℕ :=
    let w := s / Nat.gcd s ((2*N)^24)
    if 1 < w && Nat.gcd w (2*N) == 1 then w else 0

  let rows (N g p : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    (List.range (width p+1)).filterMap fun e =>
      let s := geom p e
      let w := if e==width p then 0 else rem N s
      if e==0 || (e != width p && (s%3==0 || s%4==0)) || (w != 0 && w<=g)
      then none else some (p^e,s,(if e==width p then p else s),
        (if e==width p then p-1 else p^e),w)

  let next (N g p : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (a b u v x : ℕ) : Bool :=
    (rows N g p).all fun (c,d,r,s,w) =>
      let z := Nat.gcd x w
      (z != 0 && z<=g) || f (a*c) (b*d) (u*r) (v*s) z

  let reject (a b u v x h : ℕ) : Bool :=
    x%h  != 0 || h%2 ==0 || h%3 ==0 || h%5 ==0 || (h != 31 && h%31 ==0) ||
    (b*(h*h+h+1)>2*a*h*h && u*(h+1) < 2*v*h)

  let stop (g a b u v x : ℕ) : Bool :=
    let lo := max (g+1) ((2*a-1)/(2*a-b))
    let hi := if 2*v<=u then x else if x==0 then (2*v-1)/(2*v-u) else min x ((2*v-1)/(2*v-u))
    b>=2*a || (0 < hi && hi < lo+8 &&
      (List.range 8).all (fun i => hi < lo+i || reject a b u v x (lo+i)))

  let check (ps : List ℕ) :=
    let g := ps.getLastD 0
    (ps.foldr (next ps.prod g) (stop g)) 1 1 1 1 0

  have geom_rec {p : ℕ} (hp : 1 < p) (e : ℕ) :
      geom p e * (p-1) + 1 = p*p^e := by
    have h := geom_sum_mul_add (p-1) (e+1)
    rw [Nat.sub_add_cancel hp.le,pow_succ'] at h
    unfold geom
    rw [Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hp) (show p*p^e-1 = (∑ k ∈ range (e+1), p^k)*(p-1) by omega)]
    exact h

  have geom_eq {p : ℕ} (hp : 1 < p) (e : ℕ) :
      geom p e = ∑ k ∈ range (e+1), p^k := by
    have h := geom_sum_mul_add (p-1) (e+1)
    rw [Nat.sub_add_cancel hp.le,pow_succ'] at h
    exact Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hp) (by omega)

  have mono {p e k : ℕ} (hp : 1 < p) (he : k ≤ e) :
      geom p k * p^e ≤ geom p e * p^k := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.sub_pos_of_lt hp)
    linarith only [congrArg (·*p^e) (geom_rec hp k), congrArg (·*p^k) (geom_rec hp e),
      Nat.pow_le_pow_right (by omega : 0 < p) he]

  have reject_bad {a b u v x h e : ℕ} (hp : h.Prime) (hp₅ : 5 < h)
      (hx : h ∣ x) (he : 0 < e)
      (hb : b*geom h e ≤ 2*a*h^e) (hv : 2*v*h^e ≤ u*geom h e)
      (hr : reject a b u v x h = true) : False := by
    have primeTest (d : ℕ) (h₀ : 1 < d) (hd : h%d = 0) := (hp.dvd_iff_eq h₀.ne').mp (Nat.dvd_of_mod_eq_zero hd)
    unfold reject at hr
    simp only [Nat.mod_eq_zero_of_dvd hx,bne_self_eq_false,Bool.false_or,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at hr
    have h₂ : h%2 ≠ 0 := fun ht => (by omega : h ≠ 2) (primeTest 2 (by decide) ht)
    have h₃ : h%3 ≠ 0 := fun ht => (by omega : h ≠ 3) (primeTest 3 (by decide) ht)
    have hf : h%5 ≠ 0 := fun ht => hp₅.ne' (primeTest 5 (by decide) ht)
    have ht : h%31 = 0 → h = 31 := primeTest 31 (by decide)
    obtain ⟨hk,hl⟩ : 2*a*h*h < b*(h*h+h+1) ∧ u*(h+1) < 2*v*h := by omega
    by_cases ez : e = 1
    · subst e
      have hge : geom h 1 = h+1 := by rw [geom_eq hp.one_lt];simp [sum_range_succ,add_comm]
      rw [hge,pow_one] at hv
      omega
    have hm := mono hp.one_lt (show 2 ≤ e by omega)
    have hg₂ : geom h 2 = h*h+h+1 := by
      rw [geom_eq hp.one_lt]
      simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one]
      ring
    rw [hg₂,pow_two] at hm
    linarith only [Nat.mul_le_mul_left b hm,Nat.mul_le_mul_right (h*h) hb,
      Nat.mul_lt_mul_of_pos_right hk (pow_pos hp.pos e)]

  have finish {g a b u v x h e : ℕ} (ht : stop g a b u v x = true)
      (hp : h.Prime) (hp₅ : 5 < h) (hg : g < h) (hx : h ∣ x) (he : 0 < e) (ha : 0 < a) (hv : 0 < v)
      (hlo : b*geom h e ≤ 2*a*h^e) (hup : 2*v*h^e ≤ u*geom h e) : False := by
    have h₁ := mono hp.one_lt he
    have hge : geom h 1 = h+1 := by rw [geom_eq hp.one_lt];simp [sum_range_succ,add_comm]
    rw [hge,pow_one] at h₁
    have hb : b*(h+1) ≤ 2*a*h := by
      refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hp.pos e)
      linarith only [Nat.mul_le_mul_left b h₁,Nat.mul_le_mul_right h hlo]
    have hb' : b < 2*a := by
      by_contra! hk
      have := Nat.mul_le_mul_right (h+1) hk
      linarith only [hb,this,ha]
    have hu : 0 < u := Nat.pos_of_mul_pos_right
      ((Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hv) (pow_pos hp.pos e)).trans_le hup)
    have hs : 2*v*(h-1) < u*h := by
      refine Nat.lt_of_mul_lt_mul_right ?_ (a:=h^e)
      linarith only [Nat.mul_le_mul_right (h-1) hup,congrArg (u*·) (geom_rec hp.one_lt e),hu]
    let lo := max (g+1) ((2*a-1)/(2*a-b))
    let hi := if 2*v ≤ u then x else if x==0 then (2*v-1)/(2*v-u) else min x ((2*v-1)/(2*v-u))
    unfold stop at ht
    simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ht
    rcases ht with bad|⟨⟨hhi,hhi'⟩,hall⟩
    · omega
    have hlow : lo ≤ h := by
      apply max_le hg
      refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hb')).mpr ?_)
      rw [Nat.mul_sub,Nat.succ_mul h _,Nat.succ_mul h _,mul_comm h (2*a),mul_comm h b]
      rw [Nat.mul_succ] at hb
      omega
    have hhigh : h ≤ hi := by
      dsimp only [hi]
      by_cases huv : 2*v ≤ u
      · rw [if_pos huv]
        simp only [if_pos huv] at hhi
        exact Nat.le_of_dvd hhi hx
      rw [if_neg huv]
      have hr : h ≤ (2*v-1)/(2*v-u) := by
        apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*v-u)).mpr
        rw [Nat.mul_sub]
        have h₀ : 2*v*(h-1)+2*v = 2*v*h := by rw [←Nat.mul_succ,show (h-1).succ = h by omega]
        rw [mul_comm h (2*v),mul_comm h u]
        omega
      split
      · exact hr
      next hx' => exact le_min (Nat.le_of_dvd (by simp at hx';omega) hx) hr
    have hhi' : hi < lo+8 := by simpa [hi,lo] using hhi'
    have hm := List.all_eq_true.mp hall (h-lo) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le hlow] at hm
    apply reject_bad hp hp₅ hx he hlo hup
    rw [Bool.or_eq_true] at hm
    rcases hm with hz|hz
    · have : hi < h := by simpa [hi] using hz
      omega
    · exact hz
  have row {N p g h e : ℕ} (hp : 1 < p) (he : 0 < e) (hg : g < h)
      (h3 : ¬3 ∣ geom p e) (h4 : ¬4 ∣ geom p e) (hd : h ∣ rem N (geom p e)) :
      ∃ c d r s w, (c,d,r,s,w) ∈ rows N g p ∧ h ∣ w ∧
        0 < c ∧ 0 < s ∧ d*p^e ≤ geom p e*c ∧ geom p e*s ≤ r*p^e := by
    by_cases hl : width p ≤ e
    · refine ⟨p^width p,geom p (width p),p,p-1,0,?_,dvd_zero h,pow_pos (by omega) _,
        Nat.sub_pos_of_lt hp,mono hp hl,?_⟩
      · have hw : 0 < width p := by unfold width;split_ifs <;> decide
        unfold rows
        refine List.mem_filterMap.mpr ⟨width p,List.mem_range.mpr (by omega),?_⟩
        simp [hw.ne']
      · have := geom_rec hp e
        omega
    refine ⟨p^e,geom p e,geom p e,p^e,rem N (geom p e),?_,hd,pow_pos (by omega) _,
        pow_pos (by omega) _,le_rfl,le_rfl⟩
    unfold rows
    refine List.mem_filterMap.mpr ⟨e,List.mem_range.mpr (by omega),?_⟩
    have h₃ : geom p e%3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    have h₄ : geom p e%4 ≠ 0 := fun h => h4 (Nat.dvd_of_mod_eq_zero h)
    have hw : e ≠ width p := by omega
    by_cases hem : rem N (geom p e) = 0
    · simp [hw,hem,he.ne',h₃,h₄]
    have hw' : ¬ rem N (geom p e) ≤ g := not_le.mpr (hg.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hem) hd))
    simp [hw,hw',he.ne',h₃,h₄]

  have walk {g N h e : ℕ} (E : ℕ → ℕ) (ps : List ℕ)
      (hp : h.Prime) (hp₅ : 5 < h) (hg : g < h) (he : 0 < e)
      (hrows : ∀ p ∈ ps, 1 < p ∧ 0 < E p ∧ ¬3 ∣ geom p (E p) ∧ ¬4 ∣ geom p (E p) ∧ h ∣ rem N (geom p (E p)))
      {a b u v x : ℕ} (ha : 0 < a) (hv : 0 < v) (hx : h ∣ x)
      (hc : b * (ps.map (fun p => geom p (E p))).prod * geom h e ≤
        2*a * (ps.map (fun p => p^(E p))).prod * h^e)
      (hs : 2*v * (ps.map (fun p => p^(E p))).prod * h^e ≤
        u * (ps.map (fun p => geom p (E p))).prod * geom h e)
      (ht : (ps.foldr (next N g) (stop g)) a b u v x = true) : False := by
    induction ps generalizing a b u v x with
    | nil =>
      simp only [List.map_nil,List.prod_nil,mul_one] at hc hs
      exact finish ht hp hp₅ hg hx he ha hv hc hs
    | cons p ps ih =>
      obtain ⟨hp',he',h3,h4,hd⟩ := hrows p List.mem_cons_self
      obtain ⟨c,d,r,s,w,hr,hw,hc',hs',hl₀,hu₀⟩ := row hp' he' hg h3 h4 hd
      rw [List.foldr_cons] at ht
      unfold next at ht
      have hh := List.all_eq_true.mp ht _ hr
      have hgcd := Nat.dvd_gcd hx hw
      have hk : (ps.foldr (next N g) (stop g)) (a*c) (b*d) (u*r) (v*s) (x.gcd w) = true := by
        simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at hh
        rcases hh with ⟨h0,hg'⟩|hh
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hgcd
          omega
        exact hh
      refine ih (fun q hq => hrows q (List.mem_cons_of_mem _ hq))
        (Nat.mul_pos ha hc') (Nat.mul_pos hv hs') hgcd ?_ ?_ hk
      · simp only [List.map_cons,List.prod_cons] at hc
        refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (show 0 < p by omega) (E p))
        have hh₁ := Nat.mul_le_mul_left (b * (ps.map (fun q => geom q (E q))).prod * geom h e) hl₀
        linarith only [hh₁,Nat.mul_le_mul_right c hc]
      · simp only [List.map_cons,List.prod_cons] at hs
        refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (show 0 < p by omega) (E p))
        have hh₁ := Nat.mul_le_mul_left (u * (ps.map (fun q => geom q (E q))).prod * geom h e) hu₀
        linarith only [hh₁,Nat.mul_le_mul_right s hs]
  let l0 : List (List ℕ) := [[5,7,11,13,17,19,23],[5,7,11,13,17,19,29],[5,7,11,13,17,19,31],[5,7,11,13,17,19,37],[5,7,11,13,17,19,41],[5,7,11,13,17,19,43],[5,7,11,13,17,19,47],[5,7,11,13,17,19,53],[5,7,11,13,17,19,59],[5,7,11,13,17,19,61]]
  have checked0 : l0.all check = true := by decide +kernel

  let l1 : List (List ℕ) := [[5,7,11,13,17,19,67],[5,7,11,13,17,19,71],[5,7,11,13,17,19,73],[5,7,11,13,17,23,29],[5,7,11,13,17,23,31],[5,7,11,13,17,23,37],[5,7,11,13,17,23,41],[5,7,11,13,17,23,43],[5,7,11,13,17,23,47],[5,7,11,13,17,23,53]]
  have checked1 : l1.all check = true := by decide +kernel

  let l2 : List (List ℕ) := [[5,7,11,13,17,29,31],[5,7,11,13,17,29,37],[5,7,11,13,17,29,41],[5,7,11,13,17,29,43],[5,7,11,13,17,31,37],[5,7,11,13,17,31,41],[5,7,11,13,19,23,29],[5,7,11,13,19,23,31],[5,7,11,13,19,23,37],[5,7,11,13,19,23,41]]
  have checked2 : l2.all check = true := by decide +kernel

  let l3 : List (List ℕ) := [[5,7,11,13,19,23,43],[5,7,11,13,19,23,47],[5,7,11,13,19,29,31],[5,7,11,13,19,29,37],[5,7,11,13,19,31,37],[5,7,11,17,19,23,29],[5,7,11,17,19,23,31]]
  have checked3 : l3.all check = true := by decide +kernel
  let listed := l0 ++ l1 ++ l2 ++ l3
  have checked : listed.all check = true := by
    simp only [listed,List.all_append,checked0,checked1,checked2,checked3, Bool.and_true]
  have prefix_euler (ps : List ℕ) (E : ℕ → ℕ) (hp : ∀ p ∈ ps, 1 < p) :
      (ps.map (fun p => geom p (E p))).prod * (ps.map (·-1)).prod ≤
        (ps.map (fun p => p^E p)).prod * ps.prod := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have h := geom_rec (hp p List.mem_cons_self) (E p)
      simp only [List.map_cons,List.prod_cons]
      have h' := Nat.mul_le_mul (show geom p (E p) * (p-1) ≤ p * p^E p by omega)
        (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
      linarith only [h']

  have force_rem {m h s : ℕ} {ps : List ℕ} (hm : m ≠ 0)
      (ht : (ps++[h]).toFinset = m.primeFactors) (hd : s ∣ 2*m) :
      h ∣ rem ps.prod s := by
    unfold rem
    let w := s / Nat.gcd s ((2*ps.prod)^24)
    have hd' : w ∣ s := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    change h ∣ (if 1 < w && Nat.gcd w (2*ps.prod) == 1 then w else 0)
    split
    next hw =>
      change ((decide (1 < w)) && (Nat.gcd w (2*ps.prod)==1)) = true at hw
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hw
      let r := w.minFac
      have hr : r.Prime := Nat.minFac_prime hw.1.ne'
      have hrw : r ∣ w := Nat.minFac_dvd _
      have hout : ¬r ∣ 2*ps.prod := by
        intro hy
        have hh := Nat.dvd_gcd hrw hy
        rw [hw.2] at hh
        exact hr.not_dvd_one hh
      have he : r = h := by
        rcases hr.dvd_mul.mp (hrw.trans (hd'.trans hd)) with h₂|hₘ
        · exact False.elim (hout (dvd_mul_of_dvd_left h₂ _))
        have hmem := hr.mem_primeFactors hₘ hm
        rw [←ht,List.mem_toFinset,List.mem_append,List.mem_singleton] at hmem
        exact hmem.resolve_left (fun hq => hout (dvd_mul_of_dvd_right (List.dvd_prod hq) _))
      exact he ▸ hrw
    exact dvd_zero h

  have deny {m h : ℕ} {ps : List ℕ} (ho : Odd m) (h₃ : ¬3 ∣ m)
      (hM : (∑ i ∈ m.divisors,i) = 2*m) (h₅ : 5 < h)
      (hnd : (ps++[h]).Nodup)
      (ht : (ps++[h]).toFinset = m.primeFactors) (hl : ps.getLastD 0 < h)
      (hcert : 2*((ps++[h]).map (·-1)).prod < (ps++[h]).prod → ps ∈ listed) : False := by
    let E : ℕ → ℕ := fun p => m.factorization p
    let X := fun p => p^E p
    let Y := fun p => geom p (E p)
    let S := (ps.map Y).prod
    let P := (ps.map X).prod
    have hmem (p : ℕ) (hp : p ∈ ps++[h]) : p ∈ m.primeFactors :=
      ht ▸ List.mem_toFinset.mpr hp
    have hh := hmem h (by simp)
    have hhp := (Nat.prime_of_mem_primeFactors hh).one_lt
    have he : 0 < E h := by
      rw [← Nat.support_factorization] at hh
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hh)
    have hm : m = P*h^(E h) := by
      have ht' := List.prod_toFinset X hnd
      rw [ht,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton] at ht'
      exact (Nat.prod_primeFactors_pow_factorization ho.pos.ne').trans ht'
    have hP : 0 < P := Nat.pos_of_mul_pos_right (hm ▸ ho.pos : 0 < P*h^(E h))
    have hs : S*geom h (E h) = 2*(P*h^(E h)) := by
      have ht' := List.prod_toFinset Y hnd
      rw [ht,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton] at ht'
      have hg : ∑ i ∈ m.divisors,i = S*geom h (E h) := by
        rw [Nat.sum_divisors ho.pos.ne']
        refine Eq.trans (Finset.prod_congr (s₂:=m.primeFactors) rfl ?_) ht'
        intro p hp
        exact (geom_eq (Nat.prime_of_mem_primeFactors hp).one_lt (E p)).symm
      rw [←hg,←hm,hM]
    have hS : 0 < S := Nat.pos_of_mul_pos_right (hs.symm ▸ (Nat.mul_pos (by decide) (Nat.mul_pos hP (pow_pos (by omega) _))) : 0 < S*geom h (E h))
    have hup : 2*P*(h-1) < S*h := by
      refine Nat.lt_of_mul_lt_mul_right ?_ (a:=h^(E h))
      linarith only [congrArg (·*(h-1)) hs,congrArg (S*·) (geom_rec hhp (E h)),hS]
    have hp' : ∀ p ∈ ps, 1 < p := fun p hp =>
      (Nat.prime_of_mem_primeFactors (hmem p (List.mem_append.mpr (Or.inl hp)))).one_lt
    have hlst : ps ∈ listed := by
      apply hcert
      rw [List.map_append,List.prod_append,List.prod_append,List.map_singleton,List.prod_singleton,List.prod_singleton]
      refine Nat.lt_of_mul_lt_mul_right ?_ (a:=P)
      have hden : 0 < (ps.map (·-1)).prod := by
        apply List.prod_pos
        intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact Nat.sub_pos_of_lt (hp' q hq)
      have hu : S*(ps.map (·-1)).prod ≤ P*ps.prod := prefix_euler ps E hp'
      linarith only [Nat.mul_lt_mul_of_pos_right hup hden,Nat.mul_le_mul_right h hu]
    have rows' : ∀ p ∈ ps, 1 < p ∧ 0 < E p ∧ ¬3 ∣ geom p (E p) ∧ ¬4 ∣ geom p (E p) ∧ h ∣ rem ps.prod (geom p (E p)) := by
      intro p hp
      have hp₁ := hp' p hp
      have hp₀ := hmem p (List.mem_append.mpr (Or.inl hp))
      have he' : 0 < E p := by
        rw [← Nat.support_factorization] at hp₀
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp₀)
      have hd : geom p (E p) ∣ 2*m := by
        rw [←hM,geom_eq hp₁,Nat.sum_divisors ho.pos.ne']
        exact dvd_prod_of_mem _ hp₀
      refine ⟨hp₁,he',?_,?_,force_rem ho.pos.ne' ht hd⟩
      · intro ht'
        have := ht'.trans hd
        omega
      · intro ht'
        have := ht'.trans hd
        have := Nat.odd_iff.mp ho
        omega
    exact walk E ps (Nat.prime_of_mem_primeFactors hh) h₅ hl he rows'
      (by decide : 0 < 1) (by decide : 0 < 1) (dvd_zero h)
      (by simp only [one_mul,mul_one];exact hs.trans_le (by rw [mul_assoc]))
      (by simp only [one_mul,mul_one];exact le_trans (by rw [mul_assoc]) hs.symm.le)
      (List.all_eq_true.mp checked ps hlst)
  intro hm
  let ps := m.primeFactors.sort (· ≤ ·)
  have hs : ps.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  have hnd : ps.Nodup := Finset.sort_nodup _ _
  have ht : ps.toFinset = m.primeFactors := by simp [ps]
  have hp : ∀ p ∈ ps, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    have hp' : p ∈ m.primeFactors := ht ▸ List.mem_toFinset.mpr hp
    have hd := Nat.dvd_of_mem_primeFactors hp'
    refine ⟨Nat.prime_of_mem_primeFactors hp',?_,fun e => h₃ (e ▸ hd)⟩
    rintro rfl
    have := Nat.odd_iff.mp ho
    omega
  have hl : ps.length = 8 := by simpa [ps] using hr
  clear_value ps
  rcases ps with _|⟨a,ps⟩
  · simp at hl
  rcases ps with _|⟨b,ps⟩
  · simp at hl
  rcases ps with _|⟨c,ps⟩
  · simp at hl
  rcases ps with _|⟨d,ps⟩
  · simp at hl
  rcases ps with _|⟨e,ps⟩
  · simp at hl
  rcases ps with _|⟨f,ps⟩
  · simp at hl
  rcases ps with _|⟨g,ps⟩
  · simp at hl
  rcases ps with _|⟨h,ps⟩
  · simp at hl
  have endp : ps = [] := by simpa using hl
  subst ps
  refine deny (ps:=[a,b,c,d,e,f,g]) (h:=h) ho h₃ hm ?_ hnd ht ?_ (D8Front.filtered hs hp)
  all_goals simp only [List.pairwise_cons,List.forall_mem_cons] at hs
  · have ha := (hp a (by simp)).1.two_le
    omega
  exact hs.2.2.2.2.2.2.1.1
end ZeroCheck

/- Unit deficiency: descent gives the ±1 mod 8 restriction on each divisor of σ(m). -/
namespace OddNear
open Finset

theorem descent {d u : ℕ} (hd : 0 < d) (h : (2*u^2)%d = 1%d) :
    d%8 = 1 ∨ d%8 = 7 := by
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    by_cases e : d = 1
    · exact Or.inl (by rw [e])
    have he : 1 < d := by omega
    rw [Nat.mod_eq_of_lt he] at h
    let x := u%d
    have hx : (2*x^2)%d = 1 := by
      dsimp [x]; rw [← Nat.mul_mod_mod,← Nat.pow_mod,Nat.mul_mod_mod,h]
    have hxl : x < d := Nat.mod_lt _ hd
    have hx₀ : 0 < x := by
      by_contra! hx'
      rw [show x = 0 by omega] at hx
      simp at hx
    obtain ⟨v,hv,hv',hvmod⟩ : ∃ v:ℕ, 0 < v ∧ 2*v ≤ d ∧ (2*v^2)%d = 1 := by
      by_cases he' : 2*x ≤ d
      · exact ⟨x,hx₀,he',hx⟩
      let v := d-x
      have hv : v+x = d := Nat.sub_add_cancel hxl.le
      refine ⟨v,by omega,by omega,?_⟩
      have eq : 2*v^2+d*(4*x) = 2*x^2+d*(2*d) := by rw [←hv];ring
      calc
        _ = (2*v^2+d*(4*x))%d := (Nat.add_mul_mod_self_left _ _ _).symm
        _ = 1 := by rw [eq,Nat.add_mul_mod_self_left,hx]
    let k := 2*v^2/d
    have hkv : 1+d*k = 2*v^2 := by
      rw [←hvmod]; exact Nat.mod_add_div _ _
    have hk : 0 < k := by
      have := pow_pos hv 2
      by_contra! h₀
      rw [Nat.eq_zero_of_le_zero h₀,mul_zero] at hkv
      omega
    have hkl : k < d := by
      have hh : 2*v^2 ≤ d*d := by
        rw [pow_two,←mul_assoc]
        exact Nat.mul_le_mul hv' (by omega)
      have hu : d*k < d*d := by omega
      exact Nat.lt_of_mul_lt_mul_left hu
    have hrec := ih k hkl hk (u:=v) (by rw [←hkv,Nat.add_mul_mod_self_right])
    have hm := congrArg (·%8) hkv
    change (1+d*k)%8 = (2*v^2)%8 at hm
    rw [Nat.add_mod,Nat.mul_mod d k,Nat.mul_mod 2,Nat.pow_mod] at hm
    have hsmall : ∀ i j s: Fin 8, j.val = 1 ∨ j.val = 7 →
        (1%8 + (i.val*j.val)%8)%8 = (2%8*(s.val^2%8))%8 → i.val = 1 ∨ i.val = 7 := by
      decide +kernel
    exact hsmall ⟨_,Nat.mod_lt d (by decide)⟩ ⟨_,Nat.mod_lt k (by decide)⟩
      ⟨_,Nat.mod_lt v (by decide)⟩ hrec hm

private theorem parity {p : ℕ} (hp : Odd p) (e : ℕ) :
    (∑ j ∈ range e,p^j)%2 = e%2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ,Nat.add_mod,ih,Nat.pow_mod,Nat.odd_iff.mp hp,one_pow]
    omega

theorem square {n : ℕ} (ho : Odd n) (h : (∑ i ∈ n.divisors,i)+1 = 2*n) :
    ∃ u:ℕ, n = u^2 := by
  have hs : Odd (∑ i ∈ n.divisors,i) := Nat.odd_iff.mpr (by omega)
  refine ⟨∏ p ∈ n.primeFactors,p^(n.factorization p/2),?_⟩
  calc
    n = ∏ p ∈ n.primeFactors,p^n.factorization p :=
      Nat.prod_primeFactors_pow_factorization ho.pos.ne'
    _ = _ := by
      rw [←prod_pow]
      apply prod_congr rfl
      intro p hp
      have hdp := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hp)
      have hs' : (∑ i ∈ range (n.factorization p+1),p^i) ∣ (∑ i ∈ n.divisors,i) := by
        rw [Nat.sum_divisors ho.pos.ne']
        exact dvd_prod_of_mem _ hp
      have h₀ := Nat.odd_iff.mp (Odd.of_dvd_nat hs hs')
      rw [parity hdp] at h₀
      rw [←pow_mul,show n.factorization p/2*2 = n.factorization p by omega]

theorem filter {n d : ℕ} (ho : Odd n) (h₃ : ¬3 ∣ n)
    (h : (∑ i ∈ n.divisors,i)+1 = 2*n) (hd : d ∣ (∑ i ∈ n.divisors,i)) :
    (d%8 = 1 ∨ d%8 = 7) ∧ ¬3 ∣ d ∧ d.Coprime n := by
  obtain ⟨u,hu⟩ := square ho h
  constructor
  · have hd' : 0 < d := Nat.pos_of_dvd_of_pos hd (by have := ho.pos;omega)
    exact descent hd' (u:=u) (by
      rw [←hu,←h,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod])
  constructor
  · intro bad
    have hd' := bad.trans hd
    have hm3 : u%3 ≠ 0 := fun hh => h₃ (by rw [hu]; exact dvd_pow (Nat.dvd_of_mod_eq_zero hh) (by decide))
    have hu3 : n%3 = 1 := by
      rw [hu,Nat.pow_mod]
      rcases (show u%3 = 1 ∨ u%3 = 2 by omega) with e|e <;> rw [e]
    omega
  · rw [Nat.coprime_iff_gcd_eq_one]
    have ha := (Nat.gcd_dvd_left d n).trans hd
    have hb := (Nat.gcd_dvd_right d n).trans (dvd_mul_left n 2)
    rw [←h] at hb
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right ha).mpr hb)
end OddNear

namespace UnitCheck
open Finset

set_option maxHeartbeats 5000000 in
theorem no_eight {m : ℕ} (ho : Odd m) (h₃ : ¬3 ∣ m) (hr : m.primeFactors.card = 8) :
    (∑ i ∈ m.divisors,i)+1 ≠ 2*m := by
  let width (p : ℕ) : ℕ := if p < 10 then 10 else if p < 16 then 8 else if p < 30 then 6 else 4
  let geom (p e : ℕ) : ℕ := (p*p^e-1)/(p-1)

  let accepts (N p e : ℕ) : Bool :=
    let s := geom p e
    e != 0 && (e == width p || ((s%8 == 1 || s%8 == 7) && Nat.gcd (3*N) s == 1))

  let next (N p : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) (a b u v : ℕ) : Bool :=
    (List.range (width p+1)).all fun e =>
      !(accepts N p e) ||
      f (a*p^e) (b*geom p e)
        (u*(if e==width p then p else geom p e))
        (v*(if e==width p then p-1 else p^e))

  let stop (g a b u v : ℕ) : Bool :=
    b >= 2*a || (u < 2*v && (let r := (2*v-1)/(2*v-u)
      let t := (r-1)/2*2+1
      t <= g || b*(t*t+t+1) > 2*a*(t*t)))

  let check (ps : List ℕ) := (ps.foldr (next ps.prod) (stop (ps.getLastD 0))) 1 1 1 1

  let listed : List (List ℕ) := [[5,7,11,13,17,19,23],[5,7,11,13,17,19,29],[5,7,11,13,17,19,31],[5,7,11,13,17,19,37],[5,7,11,13,17,19,41],[5,7,11,13,17,19,43],[5,7,11,13,17,19,47],[5,7,11,13,17,19,53],[5,7,11,13,17,19,59],[5,7,11,13,17,19,61],[5,7,11,13,17,19,67],[5,7,11,13,17,19,71],[5,7,11,13,17,19,73],[5,7,11,13,17,23,29],[5,7,11,13,17,23,31],[5,7,11,13,17,23,37],[5,7,11,13,17,23,41],[5,7,11,13,17,23,43],[5,7,11,13,17,23,47],[5,7,11,13,17,23,53],[5,7,11,13,17,29,31],[5,7,11,13,17,29,37],[5,7,11,13,17,29,41],[5,7,11,13,17,29,43],[5,7,11,13,17,31,37],[5,7,11,13,17,31,41],[5,7,11,13,19,23,29],[5,7,11,13,19,23,31],[5,7,11,13,19,23,37],[5,7,11,13,19,23,41],[5,7,11,13,19,23,43],[5,7,11,13,19,23,47],[5,7,11,13,19,29,31],[5,7,11,13,19,29,37],[5,7,11,13,19,31,37],[5,7,11,17,19,23,29],[5,7,11,17,19,23,31]]

  have checked : listed.all check = true := by decide +kernel

  have geom_rec {p : ℕ} (hp : 1 < p) (e : ℕ) :
      geom p e * (p-1) + 1 = p*p^e := by
    have h := geom_sum_mul_add (p-1) (e+1)
    rw [Nat.sub_add_cancel hp.le,pow_succ'] at h
    unfold geom
    rw [Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hp) (show p*p^e-1 = (∑ k ∈ range (e+1), p^k)*(p-1) by omega)]
    exact h

  have geom_eq {p : ℕ} (hp : 1 < p) (e : ℕ) :
      geom p e = ∑ k ∈ range (e+1), p^k := by
    have h := geom_sum_mul_add (p-1) (e+1)
    rw [Nat.sub_add_cancel hp.le,pow_succ'] at h
    exact Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hp) (by omega)

  have mono {p e k : ℕ} (hp : 1 < p) (he : k ≤ e) :
      geom p k * p^e ≤ geom p e * p^k := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.sub_pos_of_lt hp)
    linarith only [congrArg (·*p^e) (geom_rec hp k), congrArg (·*p^k) (geom_rec hp e),
      Nat.pow_le_pow_right (by omega : 0 < p) he]

  have finish {g a b u v h : ℕ} (ht : stop g a b u v = true) (hg : g < h) (ho : Odd h)
      (ha : 0 < a) (hv : 0 < v)
      (hc : b*(h*h+h+1) ≤ 2*a*(h*h)) (hs : 2*v*(h-1) < u*h) : False := by
    have hpos := ho.pos
    unfold stop at ht
    simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ht
    rcases ht with hb|⟨hu,ht⟩
    · have hb' : 2*a*(h*h+h+1) ≤ 2*a*(h*h) := le_trans (Nat.mul_le_mul_right _ hb) hc
      exact absurd (Nat.le_of_mul_le_mul_left hb' (by omega : 0 < 2*a)) (by omega)
    let t := ((2*v-1)/(2*v-u)-1)/2*2+1
    have ht' : h ≤ (2*v-1)/(2*v-u) := by
      apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hu)).mpr
      rw [Nat.mul_sub]
      have h₀ : 2*v*(h-1)+2*v = 2*v*h := by rw [←Nat.mul_succ,show (h-1).succ = h by omega]
      rw [mul_comm h (2*v),mul_comm h u]
      omega
    have hi : h ≤ t := by dsimp [t];have := Nat.odd_iff.mp ho;omega
    change t ≤ g ∨ 2*a*(t*t) < b*(t*t+t+1) at ht
    rcases ht with ht|ht
    · omega
    have ht₂ : b*(t*t+t+1)*(h*h) ≤ b*(h*h+h+1)*(t*t) := by
      have ht₀ := Nat.mul_le_mul_left (b*t*h) hi
      have ht₁ := Nat.mul_le_mul_left b (Nat.mul_le_mul hi hi)
      linarith only [ht₀,ht₁]
    linarith only [Nat.mul_lt_mul_of_pos_right ht (Nat.mul_pos hpos hpos),
      ht₂,Nat.mul_le_mul_right (t*t) hc]

  have walk {g N h : ℕ} (E : ℕ → ℕ) (ps : List ℕ) (hg : g < h) (ho : Odd h)
      (hp : ∀ p ∈ ps, 1 < p ∧ accepts N p (min (E p) (width p)) = true)
      {a b u v : ℕ} (ha : 0 < a) (hv : 0 < v)
      (hc : b * (ps.map (fun p => geom p (E p))).prod * (h*h+h+1) ≤
        2*a * (ps.map (fun p => p^(E p))).prod * (h*h))
      (hs : 2*v * (ps.map (fun p => p^(E p))).prod * (h-1) <
        u * (ps.map (fun p => geom p (E p))).prod * h)
      (ht : (ps.foldr (next N) (stop g)) a b u v = true) : False := by
    induction ps generalizing a b u v with
    | nil =>
      simp only [List.map_nil,List.prod_nil,mul_one] at hc hs
      exact finish ht hg ho ha hv hc hs
    | cons p ps ih =>
      obtain ⟨hp',he⟩ := hp p List.mem_cons_self
      let k := min (E p) (width p)
      have hk : k < width p + 1 := Nat.lt_succ_of_le (min_le_right _ _)
      rw [List.foldr_cons] at ht
      unfold next at ht
      have hh := List.all_eq_true.mp ht k (List.mem_range.mpr hk)
      change accepts N p k = true at he
      rw [he,Bool.not_true,Bool.false_or] at hh
      let r := if k==width p then p else geom p k
      let s := if k==width p then p-1 else p^k
      have hs' : 0 < s ∧ geom p (E p)*s ≤ r*p^(E p) := by
        by_cases e : k = width p
        · simp only [r,s,e,beq_self_eq_true,if_true]
          have := geom_rec hp' (E p)
          omega
        have eq : k = E p := min_eq_left (le_of_not_ge fun h => e (min_eq_right h))
        simp only [r,s,beq_eq_false_iff_ne.mpr e,Bool.false_eq_true,if_false]
        rw [eq]
        refine ⟨?_,le_rfl⟩
        exact pow_pos (show 0 < p by omega) _
      refine ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        (Nat.mul_pos ha (pow_pos (by omega) _)) (Nat.mul_pos hv hs'.1) ?_ ?_ hh
      · simp only [List.map_cons,List.prod_cons] at hc
        refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (show 0 < p by omega) (E p))
        have hh₁ := Nat.mul_le_mul_left (b * (ps.map (fun q => geom q (E q))).prod * (h*h+h+1))
          (mono hp' (show k ≤ E p from min_le_left _ _))
        linarith only [hh₁,Nat.mul_le_mul_right (p^k) hc]
      · simp only [List.map_cons,List.prod_cons] at hs
        change 2*(v*s) * _ * _ < u*r * _ * _
        refine Nat.lt_of_mul_lt_mul_right ?_ (a:=p^(E p))
        have hh₁ := Nat.mul_le_mul_left (u * (ps.map (fun q => geom q (E q))).prod * h) hs'.2
        linarith only [hh₁,Nat.mul_lt_mul_of_pos_right hs hs'.1]

  have oddGeom {h e : ℕ} (hp : 1 < h) (ho : Odd h) (he : 0 < e)
      (hg : Odd (geom h e)) : 2 ≤ e := by
    by_contra! h'
    rw [show e = 1 by omega,geom_eq hp,show 1+1 = 2 by rfl] at hg
    simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one] at hg
    have := Nat.odd_iff.mp hg
    have := Nat.odd_iff.mp ho
    omega

  have final_ratio {P S h e : ℕ} (hp : 1 < h) (ho : Odd h) (he : 0 < e)
      (ht : S*geom h e+1 = 2*(P*h^e)) :
      S*(h*h+h+1) ≤ 2*P*(h*h) ∧ 2*P*(h-1) < S*h := by
    have hS : Odd (S*geom h e) := Nat.odd_iff.mpr (by omega)
    have hge := oddGeom hp ho he (Odd.of_dvd_nat hS (dvd_mul_left _ _))
    have hg₂ : geom h 2 = h*h+h+1 := by
      rw [geom_eq hp]
      simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one]
      ring
    have hle := mono hp hge
    rw [hg₂,pow_two] at hle
    constructor
    · refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by omega : 0 < h) e)
      linarith only [Nat.mul_le_mul_left S hle,congrArg (·*(h*h)) ht,Nat.zero_le (h*h)]
    have hrec : geom h e = h*geom h (e-1)+1 := by
      rw [geom_eq hp,geom_eq hp]
      rw [sum_range_succ',Nat.sub_add_cancel he,Finset.mul_sum]
      simp only [pow_zero,pow_succ']
    have hd : h ∣ S+1 := by
      have hh : h ∣ 2*(P*h^e) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ he.ne') _) _
      rw [←ht,hrec,mul_add,mul_one,add_assoc] at hh
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (dvd_mul_right h _) _)).mpr hh
    have h₀ := Nat.le_of_dvd (show 0 < S+1 by omega) hd
    have ho' := Nat.odd_iff.mp (Odd.of_dvd_nat hS (dvd_mul_right S _))
    have h₁ : h-1 < S := by have := Nat.odd_iff.mp ho; omega
    refine Nat.lt_of_mul_lt_mul_right ?_ (a:=h^e)
    linarith only [congrArg (·*(h-1)) ht,congrArg (S*·) (geom_rec hp e),h₁]

  have prefix_euler (ps : List ℕ) (E : ℕ → ℕ) (hp : ∀ p ∈ ps, 1 < p) :
      (ps.map (fun p => geom p (E p))).prod * (ps.map (·-1)).prod ≤
        (ps.map (fun p => p^E p)).prod * ps.prod := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have h := geom_rec (hp p List.mem_cons_self) (E p)
      simp only [List.map_cons,List.prod_cons]
      have h' := Nat.mul_le_mul (show geom p (E p) * (p-1) ≤ p * p^E p by omega)
        (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
      linarith only [h']

  have accepts_actual {m p N : ℕ} (ho : Odd m) (h₃ : ¬3 ∣ m) (hM : (∑ i ∈ m.divisors,i)+1 = 2*m)
      (hp : p ∈ m.primeFactors) (hN : N ∣ m) : accepts N p (min (m.factorization p) (width p)) = true := by
    have hpos : 0 < m.factorization p := by
      rw [← Nat.support_factorization] at hp
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hw : 0 < width p := by unfold width;split_ifs <;> decide
    have ht : 0 < min (m.factorization p) (width p) := lt_min hpos hw
    unfold accepts
    simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
    refine ⟨ht.ne',?_⟩
    rcases le_total (width p) (m.factorization p) with h|h
    · exact Or.inl (min_eq_right h)
    rw [min_eq_left h]
    have hd : geom p (m.factorization p) ∣ ∑ i ∈ m.divisors,i := by
      rw [geom_eq (Nat.prime_of_mem_primeFactors hp).one_lt,Nat.sum_divisors ho.pos.ne']
      exact dvd_prod_of_mem _ hp
    obtain ⟨hs,h3,hg⟩ := OddNear.filter ho h₃ hM hd
    have hd3 := (Nat.Prime.coprime_iff_not_dvd (show Nat.Prime 3 by decide)).mpr h3
    exact Or.inr ⟨hs,(hd3.mul_left (Nat.Coprime.of_dvd_left hN hg.symm)).gcd_eq_one⟩

  have deny {m h : ℕ} {ps : List ℕ} (ho : Odd m) (h₃ : ¬3 ∣ m)
      (hM : (∑ i ∈ m.divisors,i)+1 = 2*m)
      (hnd : (ps++[h]).Nodup)
      (ht : (ps++[h]).toFinset = m.primeFactors) (hl : ps.getLastD 0 < h)
      (hcert : 2*((ps++[h]).map (·-1)).prod < (ps++[h]).prod → ps ∈ listed) : False := by
    let E : ℕ → ℕ := fun p => m.factorization p
    let X := fun p => p^E p
    let Y := fun p => geom p (E p)
    let S := (ps.map Y).prod
    let P := (ps.map X).prod
    have hmem (p : ℕ) (hp : p ∈ ps++[h]) : p ∈ m.primeFactors :=
      ht ▸ List.mem_toFinset.mpr hp
    have hh := hmem h (by simp)
    have hhp := (Nat.prime_of_mem_primeFactors hh).one_lt
    have he : 0 < E h := by
      rw [← Nat.support_factorization] at hh
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hh)
    have hm : m = P*h^(E h) := by
      have ht' := List.prod_toFinset X hnd
      rw [ht,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton] at ht'
      exact (Nat.prod_primeFactors_pow_factorization ho.pos.ne').trans ht'
    have hP : 0 < P := Nat.pos_of_mul_pos_right (hm ▸ ho.pos : 0 < P*h^(E h))
    have hs : S*geom h (E h)+1 = 2*(P*h^(E h)) := by
      have ht' := List.prod_toFinset Y hnd
      rw [ht,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton] at ht'
      have hg : ∑ i ∈ m.divisors,i = S*geom h (E h) := by
        rw [Nat.sum_divisors ho.pos.ne']
        refine Eq.trans (Finset.prod_congr (s₂:=m.primeFactors) rfl ?_) ht'
        intro p hp
        exact (geom_eq (Nat.prime_of_mem_primeFactors hp).one_lt (E p)).symm
      rw [←hg,←hm,hM]
    have hodd := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hh)
    obtain ⟨hlo,hup⟩ := final_ratio hhp hodd he hs
    have hp' : ∀ p ∈ ps, 1 < p := fun p hp =>
      (Nat.prime_of_mem_primeFactors (hmem p (List.mem_append.mpr (Or.inl hp)))).one_lt
    have hlst : ps ∈ listed := by
      apply hcert
      rw [List.map_append,List.prod_append,List.prod_append,List.map_singleton,List.prod_singleton,List.prod_singleton]
      refine Nat.lt_of_mul_lt_mul_right ?_ (a:=P)
      have hden : 0 < (ps.map (·-1)).prod := by
        apply List.prod_pos
        intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact Nat.sub_pos_of_lt (hp' q hq)
      have hu : S*(ps.map (·-1)).prod ≤ P*ps.prod := prefix_euler ps E hp'
      linarith only [Nat.mul_lt_mul_of_pos_right hup hden,Nat.mul_le_mul_right h hu]
    have hN : ps.prod ∣ m := by
      have hd := Nat.prod_primeFactors_dvd m
      rw [←ht,List.prod_toFinset _ hnd,show (ps++[h]).map (fun p => p) = ps++[h] from List.map_id _,
        List.prod_append,List.prod_singleton] at hd
      exact dvd_trans (dvd_mul_right ps.prod h) hd
    exact walk E ps hl hodd
      (fun p hp => ⟨hp' p hp, accepts_actual ho h₃ hM (hmem p (List.mem_append.mpr (Or.inl hp))) hN⟩)
      (by decide : 0 < 1) (by decide : 0 < 1)
      (by simp only [one_mul,mul_one];exact hlo)
      (by simp only [one_mul,mul_one];exact hup)
      (List.all_eq_true.mp checked ps hlst)
  intro hm
  let ps := m.primeFactors.sort (· ≤ ·)
  have hs : ps.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  have hnd : ps.Nodup := Finset.sort_nodup _ _
  have ht : ps.toFinset = m.primeFactors := by simp [ps]
  have hp : ∀ p ∈ ps, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    have hp' : p ∈ m.primeFactors := ht ▸ List.mem_toFinset.mpr hp
    have hd := Nat.dvd_of_mem_primeFactors hp'
    refine ⟨Nat.prime_of_mem_primeFactors hp',?_,fun e => h₃ (e ▸ hd)⟩
    rintro rfl
    have := Nat.odd_iff.mp ho
    omega
  have hl : ps.length = 8 := by simpa [ps] using hr
  clear_value ps
  rcases ps with _|⟨a,ps⟩
  · simp at hl
  rcases ps with _|⟨b,ps⟩
  · simp at hl
  rcases ps with _|⟨c,ps⟩
  · simp at hl
  rcases ps with _|⟨d,ps⟩
  · simp at hl
  rcases ps with _|⟨e,ps⟩
  · simp at hl
  rcases ps with _|⟨f,ps⟩
  · simp at hl
  rcases ps with _|⟨g,ps⟩
  · simp at hl
  rcases ps with _|⟨h,ps⟩
  · simp at hl
  have endp : ps = [] := by simpa using hl
  subst ps
  refine deny (ps:=[a,b,c,d,e,f,g]) (h:=h) ho h₃ hm hnd ht ?_ (D8Front.filtered hs hp)
  simp only [List.pairwise_cons,List.forall_mem_cons] at hs
  exact hs.2.2.2.2.2.2.1.1
end UnitCheck

namespace NineHalf
open Finset

theorem peel {n h : ℕ} {ps : List ℕ} (ho : Odd n)
    (hp : (ps++[h]).toFinset = n.primeFactors) (hh : h ∉ ps) :
    ∃ m a, h.Prime ∧ 0 < a ∧ Odd m ∧ ¬h ∣ m ∧ n = m*h^a ∧
      ps.toFinset = m.primeFactors ∧ m ∣ n ∧ m < n := by
  have hf : h ∈ n.primeFactors := by rw [←hp];simp
  have hr := Nat.prime_of_mem_primeFactors hf
  obtain ⟨a,m,hf',eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd ho.pos.ne' h hr.ne_one
  rw [mul_comm] at eq
  have ha : 0 < a := by
    have hd := Nat.dvd_of_mem_primeFactors hf
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero,mul_one] at eq
    exact hf' (eq ▸ hd)
  have hd : m ∣ n := by rw [eq];exact dvd_mul_right _ _
  have hm := Odd.of_dvd_nat ho hd
  refine ⟨m,a,hr,ha,hm,hf',eq,?_,hd,?_⟩
  · rw [eq,Nat.primeFactors_mul hm.pos.ne' (pow_pos hr.pos a).ne',
      Nat.primeFactors_prime_pow ha.ne' hr] at hp
    ext r
    have he := Finset.ext_iff.mp hp r
    simp only [List.mem_toFinset,List.mem_append,List.mem_singleton,mem_union,mem_singleton] at he ⊢
    have hn : h ∉ m.primeFactors := fun h' => hf' (Nat.dvd_of_mem_primeFactors h')
    by_cases hh' : r = h
    · subst r
      simp [hh,hn]
    simpa only [hh',or_false] using he
  rw [eq]
  simpa using Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ hr.one_lt ha.ne') hm.pos

set_option maxHeartbeats 700000 in
theorem nine
    {n : ℕ} (ho : Odd n) (ha : n < ∑ d ∈ n.properDivisors,d)
    (hprim : ∀ d ∈ n.properDivisors, ¬ d < ∑ i ∈ d.properDivisors,i)
    (hr : n.primeFactors.card = 9) (h₃ : ¬3 ∣ n) :
    ∃ s⊆n.divisors, ∑ d ∈ s,d = (n+1)/2 := by
  obtain ⟨b,hb,ps,h,q,hnd,h7,hps,hb',hph,hq,hg⟩ := support ho ha h₃ hr
  have hnh : h ∉ ps := fun h' => lt_irrefl _ (hph h h')
  have hnq : q ∉ ps++[h] := by
    intro hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hq.not_ge (hph q hx).le
    exact hq.ne (List.mem_singleton.mp hx).symm
  have heps : ((ps++[h])++[q]).toFinset = n.primeFactors := by simpa using hps
  obtain ⟨M,k,hqp,hk,hMo,hqM,hn,hM,hdM,hlM⟩ := peel ho heps hnq
  obtain ⟨P,j,hhp,hj,hPo,hhP,he,hP,hdP,hlP⟩ := peel hMo hM hnh
  have hdPn := hdP.trans hdM
  have hBp : b ∣ P := by
    have hd := Nat.prod_primeFactors_dvd P
    rw [←hP,List.prod_toFinset _ hnd,show ps.map (fun p => p) = ps from List.map_id _] at hd
    exact hb'.trans hd
  have hlb : 140 ≤ b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    omega
  by_cases hsmall : q ≤ 6019
  · have hbn := hBp.trans hdPn
    refine smooth ho.pos hbn hb ?_ _ (by have := Nat.le_of_dvd ho.pos hbn;omega) le_rfl
    intro p hp
    rw [←hps,List.mem_toFinset,List.mem_append] at hp
    rcases hp with h|h
    · exact ((hph _ h).trans hq).le.trans hsmall
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  have hM₃ : ¬3 ∣ M := fun h => h₃ (h.trans hdM)
  have h8 : M.primeFactors.card = 8 := by
    have nd : (ps++[h]).Nodup := List.nodup_append.mpr ⟨hnd,by simp,by simp only [List.mem_singleton]; exact fun p hp x e => by subst x; exact (hph p hp).ne⟩
    rw [←hM,List.toFinset_card_of_nodup nd,List.length_append,h7]
    rfl
  have hdef : 2+(∑ i ∈ M.divisors,i) ≤ 2*M := by
    have hna := hprim M (Nat.mem_properDivisors.mpr ⟨hdM,hlM⟩)
    have hna' : ¬2*M < ∑ i ∈ M.divisors,i := fun h => hna (Nat.abundant_iff_sum_divisors.mpr h)
    have hz := ZeroCheck.no_eight hMo hM₃ h8
    have hu := UnitCheck.no_eight hMo hM₃ h8
    omega
  have hqk : (q^k).primeFactors={q} := Nat.primeFactors_prime_pow hk.ne' hqp
  have hcop : M.Coprime (q^k) := (hqp.coprime_iff_not_dvd.mpr hqM).symm.pow_right _
  have hqa : q ≤ M := by
    rw [hn] at ha
    have h := QuasiFlow.defect_bound (pow_pos hqp.pos k) hqp.pos hcop
      (by rw [hqk];exact fun p hp => le_of_eq (mem_singleton.mp hp).symm) ha hdef
    rw [hqk,card_singleton] at h
    omega
  have hoq : Odd q := Odd.of_dvd_nat ho
    (by rw [hn];exact dvd_mul_of_dvd_right (dvd_pow_self _ hk.ne') _)
  rw [hn]
  refine QuasiFlow.terminal hMo hqp hqM (by omega : 2*70+1 ≤ q) hqa ?_ k hoq
  by_cases h₀ : h ≤ 6019
  · refine smooth hMo.pos (hBp.trans hdP) hb ?_
    intro p hp
    rw [←hM,List.mem_toFinset,List.mem_append,List.mem_singleton] at hp
    rcases hp with h|rfl
    · exact (hph _ h).le.trans h₀
    exact h₀
  obtain ⟨g,hg',rfl⟩ := hg (by omega)
  have hna := hprim P (Nat.mem_properDivisors.mpr ⟨hdPn,hlP.trans hlM⟩)
  have hd₇ := Box.defect hPo.pos.ne' hna hP hg'
  have hmin : ∀ p ∈ (h^j*q^k).primeFactors, h ≤ p := by
    rw [Nat.primeFactors_mul (pow_pos hhp.pos j).ne' (pow_pos hqp.pos k).ne',
      Nat.primeFactors_prime_pow hj.ne' hhp,hqk]
    intro p hp
    simp only [mem_union,mem_singleton] at hp
    omega
  have hcop' : P.Coprime (h^j*q^k) := Nat.coprime_mul_iff_right.mpr
    ⟨(hhp.coprime_iff_not_dvd.mpr hhP).symm.pow_right j,Nat.Coprime.of_dvd_left hdP hcop⟩
  rw [hn,he,mul_assoc] at ha
  have hbud := QuasiFlow.defect_bound (Nat.mul_pos (pow_pos hhp.pos j) (pow_pos hqp.pos k))
    hhp.pos hcop' hmin ha hd₇
  rw [Nat.primeFactors_mul (pow_pos hhp.pos j).ne' (pow_pos hqp.pos k).ne',
    Nat.primeFactors_prime_pow hj.ne' hhp,hqk,singleton_union,card_pair hq.ne] at hbud
  rw [he]
  refine QuasiFlow.append_power hPo.pos hhp.pos hhP (by decide : 1 ≤ 70)
    (smooth hPo.pos hBp hb ?_) (by omega) j
  intro p hp
  rw [←hP,List.mem_toFinset] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  omega

private theorem support8 {n : ℕ} (ho : Odd n) (ha : n < ∑ d ∈ n.properDivisors,d)
    (h₃ : ¬3 ∣ n) (hr : n.primeFactors.card = 8) :
    ∃ b ∈ ([1616615,1956955,2467465,2637635,3148145,3488485,3658655,2187185,2757755,2947945,3518515,3898895,3338335,3568565,4259255,4499495,2860165,3606295,3855005,4365515,3380195] : List ℕ), ∃ (ps : List ℕ) (h : ℕ), ps.Nodup ∧ ps.length = 7 ∧
      (ps++[h]).toFinset = n.primeFactors ∧ b ∣ ps.prod ∧ (∀ p ∈ ps,p < h) ∧
      (6020 ≤ h → ∃ g, (g = 23 ∨ g = 29 ∨ g = 31 ∨ g = 37) ∧ ps = [5,7,11,13,17,19,g]) := by
  obtain ⟨hs,hp,he,-⟩ := support_data ho ha h₃
  let ps := n.primeFactors.sort (· ≤ ·)
  have hl : ps.length = 8 := by simpa [ps] using hr
  have ht : ps.toFinset = n.primeFactors := by simp [ps]
  change ps.Pairwise (· < ·) at hs
  change ∀ p ∈ ps, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3 at hp
  change 2*(ps.map (·-1)).prod < ps.prod at he
  clear_value ps
  rcases ps with _|⟨a,ps⟩
  · simp at hl
  rcases ps with _|⟨b,ps⟩
  · simp at hl
  rcases ps with _|⟨c,ps⟩
  · simp at hl
  rcases ps with _|⟨d,ps⟩
  · simp at hl
  rcases ps with _|⟨e,ps⟩
  · simp at hl
  rcases ps with _|⟨f,ps⟩
  · simp at hl
  rcases ps with _|⟨g,ps⟩
  · simp at hl
  rcases ps with _|⟨h,ps⟩
  · simp at hl
  have endp : ps = [] := by simpa using hl
  subst ps
  obtain ⟨q,hq,hqp⟩ := Nat.exists_infinite_primes (h+4)
  have hs' : List.Pairwise (· < ·) [a,b,c,d,e,f,g,h,q] := by
    change List.Pairwise (· < ·) ([a,b,c,d,e,f,g,h]++[q])
    refine List.pairwise_append.mpr ⟨hs,by simp,?_⟩
    intro x hx t ht'
    rw [List.mem_singleton.mp ht']
    simp only [List.pairwise_cons,List.forall_mem_cons] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  have hp' : ∀ p ∈ [a,b,c,d,e,f,g,h,q], Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hmem
    change p ∈ [a,b,c,d,e,f,g,h]++[q] at hmem
    rcases List.mem_append.mp hmem with h|h
    · exact hp p h
    rw [List.mem_singleton.mp h]
    exact ⟨hqp,by omega,by omega⟩
  have he' : 2*([a,b,c,d,e,f,g,h,q].map (·-1)).prod < [a,b,c,d,e,f,g,h,q].prod := by
    change 2*(([a,b,c,d,e,f,g,h]++[q]).map (·-1)).prod < ([a,b,c,d,e,f,g,h]++[q]).prod
    rw [List.map_append,List.prod_append,List.prod_append,List.map_singleton,List.prod_singleton,List.prod_singleton,←mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le q 1)) (Nat.mul_lt_mul_of_pos_right he hqp.pos)
  obtain ⟨hb,hi⟩ := ranges hs' hp' he'
  have nd := hs.nodup
  change ([a,b,c,d,e,f,g] ++ [h]).Nodup at nd
  simp only [List.pairwise_cons,List.forall_mem_cons] at hs
  refine ⟨_,hb,[a,b,c,d,e,f,g],h,(List.nodup_append.mp nd).1,rfl,ht,?_,?_,?_⟩
  · exact ⟨g, by simp only [List.prod_cons,List.prod_nil];ring⟩
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  intro h₀
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,hg⟩ := hi h₀
  exact ⟨g,hg,rfl⟩

set_option maxHeartbeats 700000 in
theorem eight
    {n : ℕ} (ho : Odd n) (ha : n < ∑ d ∈ n.properDivisors,d)
    (hprim : ∀ d ∈ n.properDivisors, ¬ d < ∑ i ∈ d.properDivisors,i)
    (hr : n.primeFactors.card = 8) (h₃ : ¬3 ∣ n) :
    ∃ s⊆n.divisors, ∑ d ∈ s,d = (n+1)/2 := by
  obtain ⟨b,hb,ps,h,hnd,-,hps,hb',hph,hg⟩ := support8 ho ha h₃ hr
  have hnh : h ∉ ps := fun h' => lt_irrefl _ (hph h h')
  obtain ⟨P,j,hhp,hj,hPo,hhP,he,hP,hdP,hlP⟩ := peel ho hps hnh
  have hBp : b ∣ P := by
    have hd := Nat.prod_primeFactors_dvd P
    rw [←hP,List.prod_toFinset _ hnd,show ps.map (fun p => p) = ps from List.map_id _] at hd
    exact hb'.trans hd
  have hlb : 140 ≤ b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    omega
  by_cases hsmall : h ≤ 6019
  · have hbn := hBp.trans hdP
    refine smooth ho.pos hbn hb ?_ _ (by have := Nat.le_of_dvd ho.pos hbn;omega) le_rfl
    intro p hp
    rw [←hps,List.mem_toFinset,List.mem_append,List.mem_singleton] at hp
    rcases hp with h|rfl
    · exact ((hph _ h).le.trans hsmall)
    exact hsmall
  obtain ⟨g,hg',rfl⟩ := hg (by omega)
  have hna := hprim P (Nat.mem_properDivisors.mpr ⟨hdP,hlP⟩)
  have hd₇ := Box.defect hPo.pos.ne' hna hP hg'
  have hqk : (h^j).primeFactors={h} := Nat.primeFactors_prime_pow hj.ne' hhp
  have hcop : P.Coprime (h^j) := (hhp.coprime_iff_not_dvd.mpr hhP).symm.pow_right _
  rw [he] at ha ⊢
  have ht := QuasiFlow.defect_bound (pow_pos hhp.pos j) hhp.pos hcop
    (by rw [hqk];exact fun p hp => le_of_eq (mem_singleton.mp hp).symm) ha hd₇
  rw [hqk,card_singleton] at ht
  have hoh : Odd h := Odd.of_dvd_nat ho
    (by rw [he];exact dvd_mul_of_dvd_right (dvd_pow_self _ hj.ne') _)
  refine QuasiFlow.terminal hPo hhp hhP (by omega : 2*70+1 ≤ h) (by omega) ?_ j hoh
  refine smooth hPo.pos hBp hb ?_
  intro p hp
  rw [←hP,List.mem_toFinset] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  omega
end NineHalf

namespace QuasiMask
open Finset

private theorem compare_short {r t lo : ℕ} {ps qs : List ℕ}
    (hc : List.IsChain (fun p q:ℕ => 1 < q ∧ ∀ j : Fin (q-p-1),
      let v := p+1+j.val; v ≠ r → v ≠ t → ¬Nat.Prime v)
      (lo::ps))
    (hs : List.Pairwise (· < ·) qs) (hp : ∀ q ∈ qs, lo < q ∧ q.Prime ∧ q ≠ r ∧ q ≠ t)
    (hl : qs.length ≤ ps.length) :
    qs.prod*(ps.map (·-1)).prod ≤ ps.prod*(qs.map (·-1)).prod := by
  induction ps generalizing lo qs with
  | nil =>
    have he : qs = [] := by simpa using hl
    simp [he]
  | cons p ps ih =>
    obtain ⟨⟨hp',hc'⟩,ht⟩ := List.isChain_cons_cons.mp hc
    cases qs with
    | nil =>
      have it := ih ht (qs:=[]) (by simp) (by simp) (by simp)
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,one_mul,mul_one] at it ⊢
      exact Nat.mul_le_mul (Nat.sub_le _ _) it
    | cons q qs =>
      obtain ⟨hq,hq'⟩ := hp q (by simp)
      have he : p ≤ q := by
        by_contra! h
        have hbad := hc' ⟨q-lo-1,by omega⟩
        change lo+1+(q-lo-1) ≠ r → lo+1+(q-lo-1) ≠ t → ¬Nat.Prime (lo+1+(q-lo-1)) at hbad
        rw [show lo+1+(q-lo-1) = q by omega] at hbad
        exact hbad hq'.2.1 hq'.2.2 hq'.1
      obtain ⟨hs',ht'⟩ := List.pairwise_cons.mp hs
      have it := ih ht ht' (fun b hb =>
        ⟨lt_of_le_of_lt he (hs' b hb),(hp b (List.mem_cons_of_mem q hb)).2⟩)
        (Nat.le_of_succ_le_succ hl)
      have hm : q*(p-1) ≤ p*(q-1) := by
        have hu := Nat.sub_add_cancel hp'.le
        have hv := Nat.sub_add_cancel (hp'.le.trans he)
        linarith only [congrArg (q*·) hu,congrArg (p*·) hv, he]
      simp only [List.prod_cons,List.map_cons]
      calc
        _ = q*(p-1)*(qs.prod*(ps.map (·-1)).prod) := by ring
        _ ≤ p*(q-1)*(ps.prod*(qs.map (·-1)).prod) := Nat.mul_le_mul hm it
        _ = _ := by ring

theorem comparison {lo r t : ℕ} (s : Finset ℕ) (q : List ℕ)
    (hc : List.IsChain (fun p q:ℕ => 1 < q ∧ ∀ j : Fin (q-p-1),
      let v := p+1+j.val; v ≠ r → v ≠ t → ¬Nat.Prime v) (lo::q))
    (hl : s.card ≤ q.length)
    (hv : ∀ p ∈ s, lo < p ∧ p.Prime ∧ p ≠ r ∧ p ≠ t) :
    (∏ p ∈ s,p)*(q.map (·-1)).prod ≤ q.prod*(∏ p ∈ s,(p-1)) := by
  let ps := s.sort (· ≤ ·)
  have nd : ps.Nodup := Finset.sort_nodup _ _
  have h₁ : ps.toFinset = s := by simp [ps]
  have h₂ : (∏ p ∈ s,p) = ps.prod := by
    simpa only [h₁,List.map_id,id_eq] using List.prod_toFinset id nd
  have h₃ := List.prod_toFinset (fun p => p-1) nd
  rw [h₁] at h₃
  rw [h₂,h₃]
  exact compare_short hc (List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _))
    (fun p h => hv p (by simpa [ps] using h)) (by simpa [ps] using hl)

theorem force {n lo r k : ℕ} (hn : 0 < n) (ha : n < ∑ i ∈ n.properDivisors,i)
    (hu : ∀ p ∈ n.primeFactors, lo < p ∧ p ≠ r)
    (hr : n.primeFactors.card ≤ k) (t : ℕ) (q : List ℕ)
    (hc : List.IsChain (fun p q:ℕ => 1 < q ∧ ∀ j : Fin (q-p-1),
      let v := p+1+j.val; v ≠ r → v ≠ t → ¬Nat.Prime v) (lo::q))
    (hl : k ≤ q.length) (ht : 0 < (q.map (·-1)).prod)
    (hf : q.prod ≤ 2*(q.map (·-1)).prod) : t ∣ n := by
  by_contra! h
  have hm := comparison n.primeFactors q hc (hr.trans hl) (by
    intro p hp
    exact ⟨(hu p hp).1,Nat.prime_of_mem_primeFactors hp,(hu p hp).2,
      fun e => h (e ▸ Nat.dvd_of_mem_primeFactors hp)⟩)
  have he := Nat.mul_lt_mul_of_pos_right (NineHalf.euler hn.ne' ha) ht
  have hh := Nat.mul_le_mul_right (∏ p ∈ n.primeFactors,(p-1)) hf
  linarith only [he,hm,hh]

theorem cap {n lo r k : ℕ} (hn : 0 < n) (ha : n < ∑ i ∈ n.properDivisors,i)
    (hu : ∀ p ∈ n.primeFactors, lo < p ∧ p ≠ r)
    (hr : n.primeFactors.card ≤ k) (q : List ℕ) (T : ℕ)
    (hc : List.IsChain (fun p q:ℕ => 1 < q ∧ ∀ j : Fin (q-p-1),
      let v := p+1+j.val; v ≠ r → v ≠ r → ¬Nat.Prime v) (lo::q))
    (hl : k-1 ≤ q.length) (ht : 0 < (q.map (·-1)).prod)
    (hf : q.prod*T ≤ 2*(q.map (·-1)).prod*(T-1)) (hT : 1 < T) :
    ∀p ∈ n.primeFactors,p < T := by
  intro p hp
  by_contra! h
  let s := n.primeFactors.erase p
  have hs : s.card ≤ q.length := by
    dsimp [s];rw [Finset.card_erase_of_mem hp];omega
  have hm := comparison s q hc hs (by
    intro x hx
    have h₀ := (Finset.mem_erase.mp hx).2
    exact ⟨(hu x h₀).1,Nat.prime_of_mem_primeFactors h₀,(hu x h₀).2,(hu x h₀).2⟩)
  have he := NineHalf.euler hn.ne' ha
  rw [← Finset.prod_erase_mul _ (fun i : ℕ => i-1) hp,
    ← Finset.prod_erase_mul _ (fun i : ℕ => i) hp] at he
  let U := ∏ x ∈ s,x
  let V := ∏ x ∈ s,(x-1)
  let W := (q.map (·-1)).prod
  change 2*(V*(p-1)) < U*p at he
  change U*W ≤ q.prod*V at hm
  have hq : q.prod*p ≤ 2*W*(p-1) := by
    have h₁ : p*(T-1) ≤ T*(p-1) := by
      linarith only [h,congrArg (p*·) (Nat.sub_add_cancel hT.le),
        congrArg (T*·) (Nat.sub_add_cancel (hT.le.trans h))]
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < T by omega)
    change q.prod*T ≤ 2*W*(T-1) at hf
    linarith only [Nat.mul_le_mul_right p hf,Nat.mul_le_mul_left (2*W) h₁]
  change 0 < W at ht
  linarith only [Nat.mul_lt_mul_of_pos_right he ht,Nat.mul_le_mul_right p hm,
    Nat.mul_le_mul_right V hq]

theorem avoid {n r : ℕ} (ho : Odd n) (h₃ : ¬3 ∣ n) (hh : ¬r ∣ n) :
    ∀ p ∈ n.primeFactors, 3 < p ∧ p ≠ r := by
  intro p hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hl := (Nat.prime_of_mem_primeFactors hp).two_le
  have h₂ : p ≠ 2 := by
    rintro rfl
    have h := Nat.mod_eq_zero_of_dvd hd
    have h' := Nat.odd_iff.mp ho
    omega
  have h₃' : p ≠ 3 := fun e => h₃ (e ▸ hd)
  exact ⟨by omega,fun e => hh (e ▸ hd)⟩

theorem forces {n lo r k : ℕ} (hn : 0 < n) (ha : n < ∑ i ∈ n.properDivisors,i)
    (hu : ∀ p ∈ n.primeFactors, lo < p ∧ p ≠ r)
    (hr : n.primeFactors.card ≤ k) (rows : List (ℕ × List ℕ)) (b : ℕ)
    (he : (rows.map Prod.fst).prod = b) (hd : (rows.map Prod.fst).Nodup)
    (ht : ∀ x ∈ rows, x.1.Prime ∧
      List.IsChain (fun p q:ℕ => 1 < q ∧ ∀ j : Fin (q-p-1),
        let v := p+1+j.val; v ≠ r → v ≠ x.1 → ¬Nat.Prime v) (lo::x.2) ∧
      k ≤ x.2.length ∧ 0 < (x.2.map (·-1)).prod ∧
      x.2.prod ≤ 2*(x.2.map (·-1)).prod) : b ∣ n := by
  have hs : (rows.map Prod.fst).toFinset ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨hp,hc,hk,hp',hf⟩ := ht x hx
    exact hp.mem_primeFactors (force hn ha hu hr _ _ hc hk hp' hf) hn.ne'
  rw [←he]
  have hmm := Finset.prod_dvd_prod_of_subset _ _ (fun i => i) hs
  rw [List.prod_toFinset _ hd, show (rows.map Prod.fst).map (fun i => i) = rows.map Prod.fst
    from List.map_id _] at hmm
  exact hmm.trans (Nat.prod_primeFactors_dvd _)

theorem bound11 {n : ℕ} (ho : Odd n) (ha : n < ∑ d ∈ n.properDivisors,d)
    (h₃ : ¬3 ∣ n) (hmiss : ¬ 7 ∣ n) (hr : n.primeFactors.card ≤ 11) :
    5311735 ∣ n ∧ (∀ p ∈ n.primeFactors,p < 67) := by
  have hu := avoid ho h₃ hmiss
  exact ⟨forces ho.pos ha hu hr [(5,[11,13,17,19,23,29,31,37,41,43,47]),(11,[5,13,17,19,23,29,31,37,41,43,47]),(13,[5,11,17,19,23,29,31,37,41,43,47]),(17,[5,11,13,19,23,29,31,37,41,43,47]),(19,[5,11,13,17,23,29,31,37,41,43,47]),(23,[5,11,13,17,19,29,31,37,41,43,47])] 5311735
    (by decide +kernel) (by decide +kernel) (by decide +kernel),
    cap ho.pos ha hu hr [5,11,13,17,19,23,29,31,37,41] 67
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem base11 : ∀ n : ℕ, 0 < n → 5311735 ∣ n → (∀ p ∈ n.primeFactors, p ≤ 3009) →
    ∀ t : ℕ, 64 ≤ t → t ≤ (n+1)/2 → ∃ s ⊆ n.divisors, ∑ i ∈ s,i = t := by
  refine NineHalf.cert_suffix 5311735 64 3009
    [(5,28,[1,11,13,17,19]),(11,93,[1,5,13,17,19,23,65,85]),(13,100,[1,5,11,17,19,23,55,85]),(17,28,[1,5,11,13,19,23]),(19,76,[1,5,11,13,17,23,55,65]),(23,65,[1,5,11,13,17,19,55,65])]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro n hn
  exact NineHalf.fill_seed 5311735 64 325 [1,5,11,13,17,19,23,55,65,85,95] [1062347,482885,408595,312455,230945,96577,81719,46189,24035,12155,5681,3289,1615,935,437,253]
    (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) n (by omega)

theorem low11 {n : ℕ} (ho : Odd n) (ha : n < ∑ d ∈ n.properDivisors,d)
    (h₃ : ¬3 ∣ n) (hmiss : ¬ 7 ∣ n) (hr : n.primeFactors.card ≤ 11) :
    ∃ s⊆n.divisors, ∑ d ∈ s,d = (n+1)/2 := by
  obtain ⟨hb,hk⟩ := bound11 ho ha h₃ hmiss hr
  have hl := Nat.le_of_dvd ho.pos hb
  exact base11 n ho.pos hb (fun x hx => le_trans (hk x hx).le (by decide)) _ (by omega) le_rfl

end QuasiMask

end FiveSevenMath

namespace OMA.R_mo_516513_R2_H2_R1_H1_R1
open OMA.S_mo_516513
open FiveSevenMath

/-- Seven present, outside the 21 certified six-prime smooth regions. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    10 ≤ n.primeFactors.card → ¬ 3 ∣ n → 5 ∣ n → 7 ∣ n →
    ¬ ((∃ b ∈ ([1616615,1956955,2467465,2637635,3148145,3488485,3658655,2187185,2757755,2947945,3518515,3898895,3338335,3568565,4259255,4499495,2860165,3606295,3855005,4365515,3380195] : List ℕ), b ∣ n) ∧
      ∀ p ∈ n.primeFactors, p ≤ 6019) →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

/-- Seven absent, outside the certified six-prime smooth region. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    12 ≤ n.primeFactors.card → ¬ 3 ∣ n → 5 ∣ n → ¬ 7 ∣ n →
    ¬ (5311735 ∣ n ∧ ∀ p ∈ n.primeFactors, p ≤ 3009) →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

theorem main : H1 → H2 → OMA.R_mo_516513_R2_H2_R1.H1 := by
  intro h₁ h₂ n ho ha hp hr h₃ h₅ _
  by_cases h₇ : 7 ∣ n
  · by_cases low : n.primeFactors.card ≤ 8
    · exact NineHalf.eight ho ha hp (le_antisymm low hr) h₃
    by_cases low₉ : n.primeFactors.card ≤ 9
    · exact NineHalf.nine ho ha hp (by omega) h₃
    by_cases hs : (∃ b ∈ ([1616615,1956955,2467465,2637635,3148145,3488485,3658655,2187185,2757755,2947945,3518515,3898895,3338335,3568565,4259255,4499495,2860165,3606295,3855005,4365515,3380195] : List ℕ), b ∣ n) ∧
        ∀ p ∈ n.primeFactors, p ≤ 6019
    · obtain ⟨⟨b,hb,hbn⟩,hs'⟩ := hs
      have hl := Nat.le_of_dvd ho.pos hbn
      refine NineHalf.smooth ho.pos hbn hb hs' _ ?_ le_rfl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      omega
    exact h₁ n ho ha hp (Nat.lt_of_not_ge low₉) h₃ h₅ h₇ hs
  · by_cases low : n.primeFactors.card ≤ 11
    · exact QuasiMask.low11 ho ha h₃ h₇ low
    by_cases hs : 5311735 ∣ n ∧ ∀ p ∈ n.primeFactors, p ≤ 3009
    · have hl := Nat.le_of_dvd ho.pos hs.1
      exact QuasiMask.base11 n ho.pos hs.1 hs.2 _ (by omega) le_rfl
    exact h₂ n ho ha hp (Nat.lt_of_not_ge low) h₃ h₅ h₇ hs

end OMA.R_mo_516513_R2_H2_R1_H1_R1
