import OMAStatements.S_oeis_a258333

open OMA.S_oeis_a258333
open Finset

namespace OMA.P_oeis_a258333

lemma powSum (k : ℕ) : ∑ d ∈ (2^k).divisors, d = 2^(k+1)-1 := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  simpa using Nat.geomSum_eq (by decide : 2 ≤ (2:ℕ)) (k+1)

lemma sig1 (k p : ℕ) (hp : p.Prime) (h : 2 < p) :
    ∑ d ∈ (2^k*p).divisors, d = (2^(k+1)-1)*(p+1) := by
  rw [((Nat.coprime_primes Nat.prime_two hp).2 (by omega)).pow_left k |>.sum_divisors_mul, powSum, hp.divisors]
  rw [Finset.sum_insert (by simp [Ne.symm hp.ne_one]), Finset.sum_singleton, add_comm 1 p]

lemma sig2 (k p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : 2<p) (hpq : p<q) :
    ∑ d ∈ (2^k*p*q).divisors, d = (2^(k+1)-1)*(p+1)*(q+1) := by
  have hc : (2^k*p).Coprime q := ((Nat.coprime_primes Nat.prime_two hq).2 (by omega) |>.pow_left k).mul_left ((Nat.coprime_primes hp hq).2 (by omega))
  rw [hc.sum_divisors_mul, sig1 k p hp hp2, hq.divisors]
  rw [Finset.sum_insert (by simp [Ne.symm hq.ne_one]), Finset.sum_singleton, add_comm 1 q]

lemma shape {k p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : d ∣ 2^k*p*q) :
    ∃ i ≤ k, ∃ b ∈ ({1,p} : Finset ℕ), ∃ c ∈ ({1,q} : Finset ℕ), d = 2^i*b*c := by
  obtain ⟨a,c,ha,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨a1,b,ha1,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ha
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ha1
  exact ⟨i,hi,b,by simpa using (Nat.dvd_prime hp).1 hb,c,by simpa using (Nat.dvd_prime hq).1 hc,rfl⟩

lemma binary (k x : ℕ) (hx : x ≤ 2^(k+1)-1) :
    ∃ s : Finset ℕ, s ⊆ (2^k).divisors ∧ ∑ d ∈ s, d = x := by
  refine ⟨x.bitIndices.toFinset.map ⟨(2^·), Nat.pow_right_injective (by decide)⟩, ?_, by simp⟩
  intro d hd
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hd
  apply (Nat.mem_divisors_prime_pow Nat.prime_two k).2
  refine ⟨i, ?_, rfl⟩
  have hh := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hi)
  by_contra! hn
  have hki : k+1 ≤ i := by omega
  have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hki
  have hpos : 0 < (2:ℕ)^(k+1) := by positivity
  omega

lemma repr {k p q x y : ℕ} (hp : 2^k < p) (hq : p<q) (hqp : q.Prime) (hk : 0<k)
    (hx : x ≤ 2^(k+1)-1) (hy : y ≤ 2^(k+1)-1) :
    ∃ s : Finset ℕ, s ⊆ (2^k*p*q).properDivisors ∧ ∑ d ∈ s,d = x+p*y ∧ q ∉ s := by
  obtain ⟨s,hs,hsum⟩ := binary k x hx
  obtain ⟨t,ht,htsum⟩ := binary k y hy
  have hpos : 0 < 2^k := by positivity
  have hpp : 1 < p := by omega
  have hqq : 1 < q := by omega
  have h1 : 2^k < 2^k*p := lt_mul_of_one_lt_right (by positivity) hpp
  have h2 : 2^k*p < 2^k*p*q := lt_mul_of_one_lt_right (by positivity) hqq
  have hsl : ∀ d ∈ s, d ≤ 2^k := fun d hd => Nat.le_of_dvd hpos (Nat.mem_divisors.mp (hs hd)).1
  have htl : ∀ d ∈ t, d ≤ 2^k := fun d hd => Nat.le_of_dvd hpos (Nat.mem_divisors.mp (ht hd)).1
  let u := t.image (fun d => p*d)
  have hu : Disjoint s u := by
    refine Finset.disjoint_left.mpr fun d hd hdu => ?_
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hdu
    have := hsl _ hd
    have he0 : 0<e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (ht he)).1 hpos
    nlinarith
  refine ⟨s∪u, ?_, ?_, ?_⟩
  · intro d hd
    apply Nat.mem_properDivisors.mpr
    rcases Finset.mem_union.mp hd with hd|hd
    · exact ⟨(Nat.mem_divisors.mp (hs hd)).1.trans (by exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _), (hsl _ hd).trans_lt (h1.trans h2)⟩
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
      exact ⟨dvd_mul_of_dvd_left (by simpa [mul_comm] using mul_dvd_mul_left p (Nat.mem_divisors.mp (ht he)).1) q, by exact (Nat.mul_le_mul_left p (htl _ he)).trans_lt (by simpa [mul_comm p (2^k)] using h2)⟩
  · rw [Finset.sum_union hu, hsum, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (by omega) hab), ← Finset.mul_sum, htsum]
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · have := hsl _ h
      omega
    · obtain ⟨e,he,eq⟩ := Finset.mem_image.mp h
      have hdiv : p ∣ q := ⟨e, eq.symm⟩
      rcases (Nat.dvd_prime hqp).1 hdiv with h|h <;> omega

end OMA.P_oeis_a258333

namespace OMA.P_oeis_a258333

lemma noSum {n a : ℕ} (h : Weird n) (ha : (∑ d ∈ n.properDivisors,d) = n+a) :
    ∀ s : Finset ℕ, s ⊆ n.properDivisors → (∑ d ∈ s,d) ≠ a := by
  intro s hs he
  have hh := Finset.sum_sdiff (f := fun d : ℕ => d) hs
  exact h.2 (n.properDivisors \ s) Finset.sdiff_subset (by omega)

lemma noResid {k p q a : ℕ} (hp : 2^k<p) (hpq : p<q) (hq : q.Prime) (hk : 0<k)
    (h : Weird (2^k*p*q)) (ha : (∑ d ∈ (2^k*p*q).properDivisors,d) = 2^k*p*q+a)
    (hb : a/p ≤ 2^(k+1)-1) : 2^(k+1)-1 < a%p ∧ (q≤a → 2^(k+1)-1 < (a-q)%p) := by
  constructor
  · by_contra! hh
    obtain ⟨s,hs,he,_⟩ := repr hp hpq hq hk hh hb
    exact noSum h ha s hs (by rw [he, Nat.mod_add_div])
  · intro hqa
    by_contra! hh
    obtain ⟨s,hs,he,hn⟩ := repr hp hpq hq hk hh (le_trans (Nat.div_le_div_right (Nat.sub_le a q)) hb)
    have hqp : q ∈ (2^k*p*q).properDivisors := by
      have hpos : 0<2^k := by positivity
      have hp1 : 1<2^k*p := by nlinarith
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _, lt_mul_of_one_lt_left (by omega) hp1⟩
    apply noSum h ha (insert q s) (Finset.insert_subset hqp hs)
    rw [Finset.sum_insert hn, he, Nat.mod_add_div]
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma primitive11 {q : ℕ} (hq : q.Prime) (hql : 3360000<q)
    (a : ℕ) (ha : a+4*q=16789500) (ha0 : 0<a) (haq : a<q) (har : 4095<a%4099) :
    PrimitiveWeird (2^11*4099*q) := by
  have hp : Nat.Prime 4099 := by norm_num
  have hsig := sig2 11 4099 q hp hq (by decide) (by omega)
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsig
  norm_num at hsig ⊢
  have hs : ∑ d ∈ (2048*4099*q).properDivisors,d = 2048*4099*q+a := by nlinarith
  norm_num at hs
  constructor
  · constructor
    · omega
    · intro s hsub hsum
      let t := (2048*4099*q).properDivisors \ s
      have ht : t ⊆ (2048*4099*q).properDivisors := Finset.sdiff_subset
      have hts : ∑ d ∈ t,d = a := by
        have hh := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
        change (∑ d ∈ t,d) + ∑ d ∈ s,d = _ at hh
        omega
      have hb : ∀ d ∈ t.filter (fun d => ¬4099∣d), d ∈ (2^11).divisors := by
        intro d hd
        have hdmem := (Finset.mem_filter.mp hd)
        have hdlt : d < q := (Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hdmem.1).trans_lt (hts ▸ haq)
        obtain ⟨i,hi,b,hb,c,hc,he⟩ := shape (k:=11) hp hq (Nat.mem_properDivisors.mp (ht hdmem.1)).1
        simp only [Finset.mem_insert,Finset.mem_singleton] at hb hc
        rcases hb with hb|hb <;> rcases hc with hc|hc <;> subst b <;> subst c
        · apply (Nat.mem_divisors_prime_pow Nat.prime_two 11).2
          exact ⟨i,hi,by simpa using he⟩
        · have : 0<2^i := by positivity
          simp at he
          nlinarith
        · exact (hdmem.2 ⟨2^i,by simpa [mul_comm] using he⟩).elim
        · have : 0<2^i := by positivity
          nlinarith
      have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hb
      rw [powSum] at hle
      have hdvd : 4099 ∣ ∑ d ∈ t.filter (fun d => 4099∣d), d := Finset.dvd_sum (fun d hd => (Finset.mem_filter.mp hd).2)
      have hsplit := Finset.sum_filter_add_sum_filter_not t (fun d => 4099∣d) (fun d => d)
      norm_num at hle
      have hm := Nat.dvd_iff_mod_eq_zero.mp hdvd
      have hmod : a%4099 = ∑ d ∈ t.filter (fun d => ¬4099∣d), d := by
        rw [← hts, ← hsplit, Nat.add_mod, hm, zero_add, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (by omega)
      omega
  · intro d hd hw
    have hadd : Nat.Abundant d := hw.1
    obtain ⟨i,hi,b,hb,c,hc,he⟩ := shape (k:=11) hp hq (Nat.mem_properDivisors.mp hd).1
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb hc
    have hnot : ∀ n : ℕ, d ∣ n → n ≠ 0 → (∑ e ∈ n.divisors,e) ≤ 2*n → False := by
      intro n hdn hn hsum
      exact (Nat.not_lt.mpr hsum) (Nat.abundant_iff_sum_divisors.mp (hadd.of_dvd hdn hn))
    have hi11 : 2^i ∣ (2:ℕ)^11 := pow_dvd_pow _ hi
    rcases hb with hb|hb <;> rcases hc with hc|hc <;> subst b <;> subst c
    · apply hnot (2^11*q) (by simpa [he] using dvd_mul_of_dvd_left hi11 q) (by positivity)
      rw [sig1 11 q hq (by omega)]
      norm_num; omega
    · apply hnot (2^11*q) (by simpa [he] using mul_dvd_mul_right hi11 q) (by positivity)
      rw [sig1 11 q hq (by omega)]
      norm_num; omega
    · apply hnot (2^11*4099) (by simpa [he] using mul_dvd_mul_right hi11 4099) (by positivity)
      rw [sig1 11 4099 hp (by decide)]
      norm_num
    · have hi' : i≤10 := by
        by_contra! hh
        have : i=11 := by omega
        subst i
        have hlt := (Nat.mem_properDivisors.mp hd).2
        rw [he] at hlt
        exact (Nat.lt_irrefl _ hlt)
      apply hnot (2^10*4099*q) (by rw [he]; exact mul_dvd_mul_right (mul_dvd_mul_right (pow_dvd_pow _ hi') 4099) q) (by positivity)
      rw [sig2 10 4099 q hp hq (by decide) (by omega)]
      norm_num; omega

end OMA.P_oeis_a258333

namespace OMA.P_oeis_a258333

lemma bound {k p q : ℕ} (hp : p.Prime) (h2 : 2<p) (h : q ∈ slice k p) :
    2*(2^k*p*q) < (2^(k+1)-1)*(p+1)*(q+1) :=
  (sig2 k p q hp h.2.1 h2 h.1) ▸ Nat.abundant_iff_sum_divisors.mp h.2.2.1.1

def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]
def val (z : ℕ × ℕ) := 8209*(431+z.1)+456*(1+z.2)
def candidates : Finset (ℕ × ℕ) :=
  ((range 25).product (range 17)).filter (fun z => 3539375 ≤ val z ∧ val z ≤ 3736006 ∧ small.all (fun r => val z % r != 0))
def upper : Finset ℕ := candidates.image val

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma upperCard : upper.card ≤ 47 := by
  apply le_trans Finset.card_image_le
  decide

lemma upperSub : slice 12 8209 ⊆ (upper : Set ℕ) := by
  intro q h
  have hp : Nat.Prime 8209 := by norm_num
  have hq := h.2.1
  have hpq := h.1
  have hs := sig2 12 8209 q hp hq (by decide) hpq
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  norm_num at hs
  have hab := h.2.2.1.1
  norm_num at hab
  let a := 67248110-18*q
  have ha : a+18*q=67248110 := by dsimp [a]; omega
  have hsa : ∑ d ∈ (2^12*8209*q).properDivisors,d = 2^12*8209*q+a := by norm_num; omega
  have hres := noResid (k:=12) (p:=8209) (q:=q) (by decide) hpq hq (by decide) h.2.2.1 hsa (by norm_num; omega)
  norm_num at hres
  have hr : q%8209 = 456*(a%8209-8191) := by omega
  have hqa : a<q := by
    by_contra! hh
    have hx := hres.2 hh
    have hmod : q%8209 ≤ a%8209 := by omega
    have hma : a ≡ a%8209 [MOD 8209] := by simp [Nat.ModEq]
    have hmq : q ≡ q%8209 [MOD 8209] := by simp [Nat.ModEq]
    have hms := Nat.ModEq.sub hh hmod hma hmq
    change (a-q)%8209 = (a%8209-q%8209)%8209 at hms
    rw [Nat.mod_eq_of_lt (a:=a%8209-q%8209) (by omega)] at hms
    omega
  have hqlo : 3539375≤q := by omega
  have hqhi : q≤3736006 := by omega
  have ht : 431≤q/8209 ∧ q/8209≤455 := by omega
  have hj : 1≤a%8209-8191 ∧ a%8209-8191≤17 := by omega
  let z : ℕ × ℕ := (q/8209-431,a%8209-8192)
  have hv : val z = q := by dsimp [val,z]; omega
  change q ∈ upper
  apply Finset.mem_image.mpr
  refine ⟨z, ?_, hv⟩
  change z ∈ candidates
  rw [candidates,Finset.mem_filter,hv]
  refine ⟨?_,hqlo,hqhi,?_⟩
  · apply Finset.mem_product.mpr
    simp only [Finset.mem_range]
    dsimp [z]
    omega
  rw [List.all_eq_true]
  intro r hr
  have hprime : r.Prime := by
    simp only [small,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hrlt : r<q := by
    simp only [small,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hn : ¬r∣q := by
    intro hd
    rcases (Nat.dvd_prime hq).1 hd with hh|hh
    · exact hprime.ne_one hh
    · omega
  simpa [Nat.dvd_iff_mod_eq_zero] using hn

def lower : Finset ℕ := {3368353, 3387823, 3417541, 3448283, 3486199, 3497471, 3507719, 3515917, 3532313, 3589699, 3595847, 3650159, 3674753, 3677827, 3679877, 3712669, 3732139, 3751609, 3756733, 3773129, 3778253, 3792599, 3797723, 3817193, 3822317, 3827441, 3841787, 3874579, 3896099, 3899173, 3901223, 3945287, 3948361, 3989351, 3997549, 3999599, 4007797, 4019069, 4022143, 4024193, 4038539, 4046737, 4063133, 4068257, 4081579, 4101049, 4112321, 4147163}

lemma primCert {q : ℕ} (hq : q.Prime) (hql : 3360000<q)
    (ha : (16789500-4*q)+4*q=16789500) (ha0 : 0<16789500-4*q)
    (haq : 16789500-4*q<q) (har : 4095<(16789500-4*q)%4099) :
    PrimitiveWeird (2^11*4099*q) :=
  primitive11 hq hql _ ha ha0 haq har

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma lowerSub : (lower : Set ℕ) ⊆ slice 11 4099 := by
  intro q h
  change q ∈ lower at h
  unfold lower at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    refine ⟨by decide, by norm_num, primCert (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end OMA.P_oeis_a258333

open OMA.P_oeis_a258333

theorem OMA.solution : type_of% @OMA.S_oeis_a258333.main := by
  have h1 : NextPrimeAbove (2^(11+1)) 4099 := by
    refine ⟨by decide,by norm_num,?_⟩
    intro r hr hr'
    norm_num at hr
    interval_cases r <;> norm_num
  have h2 : NextPrimeAbove (2^(12+1)) 8209 := by
    refine ⟨by decide,by norm_num,?_⟩
    intro r hr hr'
    norm_num at hr
    interval_cases r <;> norm_num
  have hf1 : (slice 11 4099).Finite := by
    apply (Set.finite_le_nat 4197374).subset
    intro q h
    have hb := bound h1.2.1 (by decide) h
    norm_num at hb
    change q≤4197374
    omega
  have hf2 : (slice 12 8209).Finite := upper.finite_toSet.subset upperSub
  refine ⟨h1,h2,hf1,hf2,?_⟩
  have hu := Set.ncard_le_ncard upperSub upper.finite_toSet
  have hl := Set.ncard_le_ncard lowerSub hf1
  rw [Set.ncard_coe_finset] at hu hl
  have hc : lower.card = 48 := by decide
  have huc := upperCard
  omega
