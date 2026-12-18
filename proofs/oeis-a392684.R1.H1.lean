import OMAReductions.R_oeis_a392684_R1
import Mathlib

/-!
For Sun's lower endpoint, take the block of consecutive integers beginning at one.
Assign one summand to the full prime power for each prime in the factorial. This
anchor construction also appears in the related MathOverflow reduction, PR 130710.
Here the remaining sum is expanded in base four up to the two-adic valuation of
the factorial. Each nonzero digit gives one divisor, and the leading quotient
requires at most two divisors. Repeated halving of even summands gives the exact
number of parts while preserving the anchored least common multiple.

The earlier OEIS reduction, PR 129644, verifies the endpoints through sixty-four.
-/
namespace SunEndpoint

private theorem prime_fifth_bound (p : ℕ) (hp : 3 ≤ p) :
    p ^ 5 ≤ 2 ^ (4 * (p - 1)) := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    have ratio : (p + 1) ^ 5 ≤ 16 * p ^ 5 := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hp
      ring_nf
      omega
    calc
      (p+1)^5 ≤ 16 * p^5 := ratio
      _ ≤ 16 * 2^(4*(p-1)) := Nat.mul_le_mul_left 16 ih
      _ = 2 ^ (4 * (p+1-1)) := by
        rw [show 4*(p+1-1) = 4+4*(p-1) by omega, pow_add]
        rfl

private theorem odd_anchor_bound (k p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    p ^ (k.factorial.factorization p) ≤ 2 ^ (4 * ((k+4)/5)) := by
  let v := k.factorial.factorization p
  have hv : (p-1)*v ≤ k := (Nat.sub_one_mul_factorization_factorial (n:=k) hp).le.trans (Nat.sub_le _ _)
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  change (p^v)^5 ≤ _
  calc
    (p^v)^5 = (p^5)^v := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (2^(4*(p-1)))^v := Nat.pow_le_pow_left (prime_fifth_bound p h3) v
    _ ≤ (2^(4*((k+4)/5)))^5 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_assoc]
      apply Nat.pow_le_pow_right (by decide)
      omega

private theorem anchor_growth (k : ℕ) (hk : 65 ≤ k) :
    (k+1) * 2 ^ (4*((k+4)/5)) + 2 + k*k < 2 ^ (k-1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k < 70
    · interval_cases k <;> decide
    obtain ⟨n,rfl⟩ : ∃ n, k=n+5 := ⟨k-5, by omega⟩
    have hn : 65 ≤ n := by omega
    have h := ih n (by omega) hn
    have e1 : 4*((n+5+4)/5) = 4*((n+4)/5)+4 := by omega
    have e2 : n+5-1 = n-1+5 := by omega
    rw [e1,e2,pow_add,pow_add]
    norm_num only [Nat.reducePow]
    have hcoef : (n+5+1)*16 ≤ (n+1)*32 := by omega
    have hle := Nat.mul_le_mul_right (2^(4*((n+4)/5))) hcoef
    have hnn : n ≤ n*n := by nlinarith [Nat.mul_le_mul_left n (show 1 ≤ n by omega)]
    nlinarith

theorem anchor_bound (k : ℕ) (hk : 65 ≤ k) :
    (∑ p ∈ k.factorial.primeFactors, p ^ (k.factorial.factorization p)) + 2 + k * k < 2 ^ k := by
  let s := k.factorial.primeFactors
  have h2 : 2 ∈ s := Nat.prime_two.mem_primeFactors (Nat.prime_two.dvd_factorial.mpr (by omega)) k.factorial_ne_zero
  have hn : k ≠ 0 := by omega
  have hmem := @List.getLast_mem _ (Nat.digits 2 k) (Nat.digits_ne_nil_iff_ne_zero.mpr hn)
  have hd := List.single_le_sum (fun x _ => Nat.zero_le x) _ hmem
  have hlast := Nat.getLast_digit_ne_zero 2 hn
  have hval := Nat.sub_one_mul_factorization_factorial (n:=k) Nat.prime_two
  norm_num at hval
  have htwo : 2 ^ (k.factorial.factorization 2) ≤ 2 ^ (k-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hs : s.erase 2 ⊆ Finset.range (k+1) := by
    intro p hp
    have hm : p ∈ k.factorial.primeFactors := (Finset.mem_erase.mp hp).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.prime_of_mem_primeFactors hm).dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hm)))
  have hc : (s.erase 2).card ≤ k+1 := by simpa using Finset.card_le_card hs
  have hb := Finset.sum_le_card_nsmul (s.erase 2) (fun p => p ^ (k.factorial.factorization p)) (2 ^ (4*((k+4)/5))) (by
    intro p hp
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hm
    exact odd_anchor_bound k p hprime (by have := hprime.two_le; omega))
  simp only [nsmul_eq_mul] at hb
  have hb' := hb.trans (Nat.mul_le_mul_right _ hc)
  have hsum := Finset.sum_erase_add s (fun p => p ^ (k.factorial.factorization p)) h2
  have h := anchor_growth k hk
  have he : (2:ℕ)^k = 2^(k-1)*2 := calc
    (2:ℕ)^k = 2^((k-1)+1) := congrArg (fun i : ℕ => 2^i) (by omega)
    _ = 2^(k-1)*2 := pow_succ _ _
  rw [← hsum, he]
  omega

end SunEndpoint

namespace SunEndpoint

theorem anchor_card (k : ℕ) (hk : 65 ≤ k) :
    k.factorial.primeFactors.card + ((k+1)/2+2) ≤ k := by
  let P := k.factorial.primeFactors
  let f := fun p : ℕ => if p=2 then 0 else p/2
  let T := P.image f
  have hinj : Set.InjOn f P := by
    intro p hp q hq hval
    have pp := Nat.prime_of_mem_primeFactors hp
    have pq := Nat.prime_of_mem_primeFactors hq
    have vp := pp.two_le
    have vq := pq.two_le
    dsimp [f] at hval
    by_cases hp2 : p=2 <;> by_cases hq2 : q=2 <;> simp [hp2,hq2] at hval ⊢
    · omega
    · omega
    · have x := pp.odd_of_ne_two hp2
      have y := pq.odd_of_ne_two hq2
      rcases x with ⟨a,ha⟩
      rcases y with ⟨b,hb⟩
      omega
  have size : T.card=P.card := Finset.card_image_of_injOn hinj
  have block : ∀ a ∈ T, a ≠ 4 ∧ a ≠ 7 ∧ a ≠ 10 := by
    intro a h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    have hq := Nat.prime_of_mem_primeFactors hp
    by_cases htwo : p=2
    · simp [f,htwo]
    simp only [f,htwo,if_false]
    have hbad : p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 14 ∧ p ≠ 15 ∧ p ≠ 20 ∧ p ≠ 21 := by
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rintro rfl <;> norm_num at hq
    omega
  have sub : insert 4 (insert 7 (insert 10 T)) ⊆ Finset.range (k/2+1) := by
    intro a h
    simp only [Finset.mem_insert] at h
    rcases h with rfl|rfl|rfl|h
    all_goals apply Finset.mem_range.mpr
    any_goals omega
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    have hle := (Nat.prime_of_mem_primeFactors hp).dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)
    dsimp [f]
    split <;> omega
  have e4 : 4 ∉ T := fun h => (block 4 h).1 rfl
  have e7 : 7 ∉ T := fun h => (block 7 h).2.1 rfl
  have e10 : 10 ∉ T := fun h => (block 10 h).2.2 rfl
  have hh := Finset.card_le_card sub
  simp [e4,e7,e10,size] at hh
  dsimp [P] at hh
  omega

theorem anchor_lcm {F : ℕ} (hF : F≠0) {v : ℕ} (hv : v ∣ F)
    (h : ∀ p ∈ F.primeFactors, p ^ F.factorization p ∣ v) : v = F := by
  apply Nat.dvd_antisymm hv
  have hnv : v ≠ 0 := fun h => hF (by simpa [h] using hv)
  apply (Nat.factorization_le_iff_dvd hF hnv).mp
  intro p
  by_cases hp : p ∈ F.primeFactors
  · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hnv).mp (h p hp)
  · have hs : p ∉ F.factorization.support := by rwa [Nat.support_factorization]
    have hz : F.factorization p=0 := Finsupp.notMem_support_iff.mp hs
    simp [hz]

end SunEndpoint

namespace SunEndpoint

private def usable (k F x : ℕ) : Prop :=
  0 < x ∧ x ∣ F ∧ ∀ d : ℕ, Odd d → d ∣ x → d ≤ k

private theorem odd_times_pow {k t d i : ℕ} (hd : Odd d) (hpos : 0 < d)
    (hk : d ≤ k) (hi : i ≤ t) (ht : 2 ^ t ∣ k.factorial) :
    usable k k.factorial (d * 2 ^ i) := by
  have h2 : 2 ^ i ∣ k.factorial :=
    dvd_trans (pow_dvd_pow 2 hi) ht
  have hcop := hd.coprime_two_right.pow_right i
  refine ⟨by positivity, hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_factorial hpos hk) h2, ?_⟩
  intro z hz hzdiv
  have hz' : z ∣ d := (hz.coprime_two_right.pow_right i).dvd_of_dvd_mul_right hzdiv
  exact (Nat.le_of_dvd hpos hz').trans hk

private theorem binary_digit_bound (n : ℕ) : 2 ^ (Nat.digits 2 n).sum ≤ n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have h := ih (n/2) (Nat.div_lt_self (by omega) (by decide))
    rw [Nat.digits_def' (by decide) (by omega : 0 < n), List.sum_cons, pow_add]
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with e | e <;>
      simp only [e, pow_zero, one_mul, pow_one] <;> omega

private theorem high_limit (k : ℕ) :
    2 ^ (k - k.factorial.factorization 2) ≤ k + 1 := by
  have hv := Nat.sub_one_mul_factorization_factorial (n:=k) Nat.prime_two
  simp only [Nat.reduceSub, one_mul] at hv
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k - k.factorial.factorization 2 ≤ (Nat.digits 2 k).sum)).trans (binary_digit_bound k)

private theorem small_chunks (k t : ℕ) (hk : 3 ≤ k) (ht : 2 ^ t ∣ k.factorial) :
    ∀ e ≤ t, ∀ n < 2 ^ e, ∃ l : List ℕ,
      l.sum = n ∧ l.length ≤ (e+1)/2 ∧ ∀ x ∈ l, usable k k.factorial x := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro he n hn
    by_cases h0 : e = 0
    · subst e
      simp only [pow_zero] at hn
      exact ⟨[], by simp; omega, by simp, by simp⟩
    by_cases h1 : e = 1
    · subst e
      norm_num at hn
      by_cases hn0 : n = 0
      · exact ⟨[], by simp [hn0], by simp, by simp⟩
      have heq : n = 1 := by omega
      refine ⟨[1], by simp [heq], by decide, ?_⟩
      simpa [usable] using (show 0 < 1 ∧ 1 ∣ k.factorial ∧ ∀ d : ℕ, Odd d → d ∣ 1 → d ≤ k by
        refine ⟨by decide, one_dvd _, ?_⟩
        intro d _ h
        simpa [Nat.dvd_one.mp h] using (show 1 ≤ k by omega))
    obtain ⟨j, rfl⟩ : ∃ j, e = j+2 := ⟨e-2, by omega⟩
    let B := 2 ^ j
    have hB : 0 < B := pow_pos (by decide) _
    have hlim : n < 4 * B := by simpa [B, pow_add, Nat.mul_comm] using hn
    obtain ⟨l, hs, hl, hgood⟩ := ih j (by omega) (by omega) (n % B) (Nat.mod_lt _ hB)
    have hsplit := Nat.mod_add_div n B
    have hq : n / B < 4 := (Nat.div_lt_iff_lt_mul hB).mpr (by simpa [Nat.mul_comm] using hlim)
    by_cases hz : n / B = 0
    · exact ⟨l, by rw [hs]; simpa [hz] using hsplit, by omega, hgood⟩
    have hu : usable k k.factorial ((n/B)*B) := by
      interval_cases q : n/B
      · omega
      · simpa [B] using (odd_times_pow (d:=1) (i:=j) (t:=t) (by decide) (by decide) (by omega) (by omega) ht)
      · simpa [B, pow_succ, Nat.mul_comm] using (odd_times_pow (d:=1) (i:=j+1) (t:=t) (by decide) (by decide) (by omega) (by omega) ht)
      · simpa [B] using (odd_times_pow (d:=3) (i:=j) (t:=t) (by decide) (by decide) hk (by omega) ht)
    refine ⟨((n/B)*B)::l, ?_, ?_, ?_⟩
    · simp only [List.sum_cons, hs]
      simpa [Nat.mul_comm, Nat.add_comm] using hsplit
    · simp only [List.length_cons]
      omega
    · simpa only [List.mem_cons, forall_eq_or_imp] using And.intro hu hgood


private theorem top_chunks {k t q : ℕ} (hk : 3 ≤ k) (hq : q ≤ k) (ht : 2 ^ t ∣ k.factorial) :
    ∃ l : List ℕ, l.sum = q * 2 ^ t ∧ l.length ≤ 2 ∧ ∀ x ∈ l, usable k k.factorial x := by
  by_cases hz : q = 0
  · exact ⟨[], by simp [hz], by simp, by simp⟩
  rcases Nat.even_or_odd q with ev | od
  · have ho : Odd (q-1) := by rcases ev with ⟨a,ha⟩; exact ⟨a-1,by omega⟩
    have h2 : 2 ≤ q := by rcases ev with ⟨a,ha⟩; omega
    have hi := odd_times_pow (d:=q-1) (i:=t) (t:=t) ho (by omega) (by omega) (le_refl _) ht
    have one := odd_times_pow (d:=1) (i:=t) (t:=t) (by decide) (by decide) (by omega) (le_refl _) ht
    refine ⟨[(q-1)*2^t,2^t], ?_, by simp, ?_⟩
    · simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
      have hq' : q-1+1=q := by omega
      calc
        _ = (q-1+1) * 2^t := by ring
        _ = _ := by rw [hq']
    · simpa [forall_eq_or_imp] using And.intro hi (by simpa using one : usable k k.factorial (2^t))
  · refine ⟨[q*2^t], by simp, by simp, ?_⟩
    simpa using odd_times_pow (d:=q) (i:=t) (t:=t) od (by omega) hq (le_refl _) ht

private theorem extend_chunks {k F S j : ℕ} {l : List ℕ} (hs : l.sum = S)
    (hl : l.length = j) (hj : j ≤ k) (hlarge : k*k < S)
    (hg : ∀ x ∈ l, usable k F x) :
    ∃ m : List ℕ, m.sum = S ∧ m.length = j+1 ∧ ∀ x ∈ m, usable k F x := by
  have hx : ∃ x ∈ l, k < x := by
    by_contra! h
    have hu := List.sum_le_card_nsmul l k h
    rw [hs,hl, nsmul_eq_mul] at hu
    exact (not_lt_of_ge (hu.trans (Nat.mul_le_mul_right k hj))) hlarge
  obtain ⟨x,hx,hxk⟩ := hx
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hx
  obtain ⟨hp,hd,hodd⟩ := hg x hx
  have he : Even x := by
    rcases Nat.even_or_odd x with h | h
    · exact h
    · exact (not_lt_of_ge (hodd x h dvd_rfl) hxk).elim
  obtain ⟨b,hb⟩ := he
  have hdiv : b ∣ x := ⟨2,by omega⟩
  have hu : usable k F b := ⟨by omega, dvd_trans hdiv hd, fun d ho h => hodd d ho (dvd_trans h hdiv)⟩
  refine ⟨u ++ b :: b :: v, ?_, ?_, ?_⟩
  · simp only [List.sum_append, List.sum_cons] at hs ⊢
    omega
  · simp only [List.length_append, List.length_cons] at hl ⊢
    omega
  · intro y hy
    simp only [List.mem_append,List.mem_cons] at hy
    rcases hy with h | h | h | h
    · exact hg y (by simp [h])
    · simpa [h] using hu
    · simpa [h] using hu
    · exact hg y (by simp [h])

theorem fill (k R c : ℕ) (hk : 65 ≤ k) (hRlow : k*k < R) (hRhi : R < 2^k)
    (hclo : (k+1)/2 + 2 ≤ c) (hchi : c ≤ k) :
    ∃ l : List ℕ, l.sum=R ∧ l.length=c ∧ ∀ v ∈ l, 0<v ∧ v∣k.factorial := by
  let t := k.factorial.factorization 2
  let B := 2 ^ t
  have ht : 2 ^ t ∣ k.factorial := Nat.ordProj_dvd _ _
  have hpos : 0 < B := pow_pos (by decide) _
  have htk : t ≤ k := by
    have h := Nat.factorization_factorial_le_div_pred Nat.prime_two k
    simpa [t] using h
  have hq : R / B ≤ k := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    calc
      R < 2 ^ k := hRhi
      _ = 2 ^ (k-t) * B := by
        dsimp [B]
        rw [← pow_add, Nat.sub_add_cancel htk]
      _ ≤ (k+1) * B := Nat.mul_le_mul_right _ (high_limit k)
  obtain ⟨a,ha,la,ga⟩ := small_chunks k t (by omega) ht t (le_refl _) (R%B) (Nat.mod_lt _ hpos)
  obtain ⟨b,hb,lb,gb⟩ := top_chunks (k:=k) (t:=t) (q:=R/B) (by omega) hq ht
  have hs : (a++b).sum = R := by
    rw [List.sum_append, ha, hb]
    simpa [B,Nat.mul_comm] using Nat.mod_add_div R B
  have hl : (a++b).length ≤ c := by simp only [List.length_append]; omega
  have hg : ∀ v ∈ a++b, usable k k.factorial v := by
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact ga v h
    · exact gb v h
  have extended (j : ℕ) (hj : (a++b).length ≤ j) :
      j ≤ k → ∃ l : List ℕ, l.sum=R ∧ l.length=j ∧ ∀ v ∈ l, usable k k.factorial v := by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => ⟨a++b, hs, rfl, hg⟩
    | succ j _ ih =>
      intro h
      obtain ⟨l,h1,h2,h3⟩ := ih (by omega)
      exact extend_chunks h1 h2 (by omega) hRlow h3
  obtain ⟨l,h1,h2,h3⟩ := extended c hl hchi
  exact ⟨l,h1,h2,fun v hv => ⟨(h3 v hv).1,(h3 v hv).2.1⟩⟩

end SunEndpoint

namespace SunEndpoint

private theorem index_list (l : List ℕ) (k N D : ℕ) (hlen : l.length = k)
    (hsum : l.sum = N) (hmem : ∀ a ∈ l, 0 < a ∧ a ∣ D)
    (hcover : ∀ m : ℕ, m ∣ D → (∀ a ∈ l, a ∣ m) → m = D) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = N ∧ Finset.univ.lcm x = D := by
  subst k
  refine ⟨l.get, fun i => (hmem _ (l.get_mem i)).1, ?_, hcover _ ?_ ?_⟩
  · rw [← List.sum_ofFn, List.ofFn_get, hsum]
  · exact Finset.lcm_dvd fun i _ => (hmem _ (l.get_mem i)).2
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact Finset.dvd_lcm (Finset.mem_univ i)

theorem assemble (k : ℕ) (hk : 65 ≤ k) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = 2^k-2 ∧
      ∃ t : ℕ, 0 < t ∧ Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t+j) := by
  classical
  have hanchor := anchor_bound k hk
  have hcard := anchor_card k hk
  let P := k.factorial.primeFactors
  let w := fun p : ℕ => p ^ k.factorial.factorization p
  let A := P.toList.map w
  have hAsum : A.sum = ∑ p ∈ k.factorial.primeFactors, p ^ k.factorial.factorization p :=
    Finset.sum_map_toList P w
  have hAlen : A.length = k.factorial.primeFactors.card := by simp [A, P]
  let R := 2^k - 2 - A.sum
  let c := k - P.card
  have hRlow : k*k < R := by dsimp [R]; omega
  have hRhi : R < 2^k := by dsimp [R]; omega
  obtain ⟨l, hlsum, hllen, hlmem⟩ :=
    fill k R c hk hRlow hRhi (by dsimp [c, P]; omega) (Nat.sub_le ..)
  have hlen : (A ++ l).length = k := by
    rw [List.length_append, hllen, hAlen]
    dsimp [c, P]
    omega
  have hsum : (A ++ l).sum = 2^k-2 := by
    rw [List.sum_append, hlsum]
    dsimp [R]
    omega
  have hmem : ∀ a ∈ A ++ l, 0 < a ∧ a ∣ k.factorial := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      have hp' : p ∈ k.factorial.primeFactors := Finset.mem_toList.mp hp
      have hprime := Nat.prime_of_mem_primeFactors hp'
      exact ⟨pow_pos hprime.pos _, (hprime.pow_dvd_iff_le_factorization k.factorial_ne_zero).mpr le_rfl⟩
    · exact hlmem a ha
  have hcover : ∀ m : ℕ, m ∣ k.factorial → (∀ a ∈ A ++ l, a ∣ m) → m = k.factorial := by
    intro m hd hm
    apply anchor_lcm k.factorial_ne_zero hd
    intro p hp
    apply hm
    exact List.mem_append_left _ (List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp, rfl⟩)
  obtain ⟨x, hx, hxsum, hxL⟩ := index_list (A ++ l) k _ _ hlen hsum hmem hcover
  exact ⟨x, hx, hxsum, 1, by decide, hxL.trans (by
    simpa only [Nat.add_comm 1] using Nat.factorial_eq_prod_range_add_one k)⟩

end SunEndpoint

theorem OMA.solution : OMA.R_oeis_a392684_R1.H1 := SunEndpoint.assemble
