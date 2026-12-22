import OMAReductions.R_oeis_a049096_R2
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
Credit: @wanghaozong88. Uses Robert Israel's characterization in
https://oeis.org/A049096/a049096.pdf and the ordinary-versus-Wieferich
distinction discussed on the LTS board. Each p^2 | 2^k+1 with p ordinary
forces p ord_p(2) | 2k. The product of primes of order j divides 2^j-1,
so at most j/16 primes above 2^16 can have that order. Summing separately
below and above order 8M on [M^2,4M^2), then over doubling M, gives the
uniform 4/M error for exponents in the sieve. No bound on the number of
Wieferich primes is used in the ordinary-prime estimate.
-/


namespace SquarefreePowers
def exceptional (p : ℕ) : Prop := (2 : ZMod (p^2))^(p-1)=1

noncomputable def period (p : ℕ) : ℕ := orderOf (2 : ZMod p)

lemma ordinary_period {p k : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hn : ¬exceptional p) (hit : p^2 ∣ 2^k+1) :
    p * period p ∣ 2*k := by
  letI : Fact p.Prime := ⟨hp⟩
  have h2 : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr
    (fun h => hodd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)
  have hphi := Nat.ModEq.pow_totient (h2.pow_right 2)
  rw [Nat.totient_prime_pow hp (by decide : 0 < 2)] at hphi
  simp only [Nat.reduceSubDiff, pow_one] at hphi
  have hz : (2 : ZMod (p^2))^(p*(p-1))=1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hphi
  have hporder : orderOf ((2 : ZMod (p^2))^(p-1))=p :=
    orderOf_eq_prime (by rw [← pow_mul,Nat.mul_comm]; exact hz) hn
  have reduce (m : ℕ) (hd : m ∣ 2^k+1) : (2 : ZMod m)^(2*k)=1 := by
    have he := (ZMod.natCast_eq_zero_iff (2^k+1) m).mpr hd
    push_cast at he
    have hh : (2 : ZMod m)^k = -1 := eq_neg_of_add_eq_zero_left he
    rw [Nat.mul_comm,pow_mul,hh]
    norm_num
  have hg := reduce (p^2) hit
  have hmul : p ∣ 2*k := by
    rw [← hporder]
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul,Nat.mul_comm,pow_mul,hg,one_pow]
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp h2
  have hfermat : (2 : ZMod p)^(p-1)=1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hf
  have hper : period p ∣ p-1 := orderOf_dvd_of_pow_eq_one hfermat
  have hcop : p.Coprime (period p) := hp.coprime_iff_not_dvd.mpr (fun h => by
    have hd := h.trans hper
    have hpos : 0 < p-1 := by have := hp.two_le; omega
    have := Nat.le_of_dvd hpos hd
    omega)
  exact hcop.mul_dvd_of_dvd_of_dvd hmul
    (orderOf_dvd_of_pow_eq_one (reduce p ((dvd_pow_self p (by decide : 2≠0)).trans hit)))

end SquarefreePowers

namespace SquarefreePowers
open Finset

lemma period_pos {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) : 0 < period p := by
  have hc : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => hodd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)
  have he : (2 : ZMod p)^(p-1)=1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_card_sub_one_eq_one hp hc)
  exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one he) (by have := hp.two_le; omega)

lemma fiber_card (s : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (hs : ∀ p ∈ s, p.Prime ∧ 2^16 ≤ p ∧ period p = d) : 16*s.card ≤ d := by
  have hpos : 0 < 2^d-1 := by have := Nat.one_lt_two_pow (by omega : d ≠ 0); omega
  have hsub : s ⊆ (2^d-1).primeFactors := by
    intro p hp
    obtain ⟨hprime,_,he⟩ := hs p hp
    have hpow : (2 : ZMod p)^d = 1 := he ▸ pow_orderOf_eq_one (2 : ZMod p)
    have hcong : 1 ≡ 2^d [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      exact hpow.symm
    exact Nat.mem_primeFactors.mpr ⟨hprime,(Nat.modEq_iff_dvd' (by omega)).mp hcong,hpos.ne'⟩
  have hprod := Finset.prod_dvd_prod_of_subset s (2^d-1).primeFactors id hsub
  have hle := (Finset.pow_card_le_prod s id (2^16) (fun p hp => (hs p hp).2.1)).trans
    (Nat.le_of_dvd hpos (hprod.trans (Nat.prod_primeFactors_dvd _)))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  exact hle.trans (Nat.sub_le _ _)

noncomputable def ordinaryWeight (p : ℕ) : ℝ := 1 / ((p : ℝ) * (period p : ℝ))

/-- Every finite collection of odd primes in [M²,4M²) has an explicit bound
on the sum of the reciprocal products p ord_p(2). -/
theorem order_block (s : Finset ℕ) (M : ℕ) (hM : 256 ≤ M)
    (hs : ∀ p ∈ s, p.Prime ∧ M^2 ≤ p ∧ p < 4*M^2) :
    ∑ p ∈ s, ordinaryWeight p ≤ 1/(M:ℝ) := by
  classical
  have hm : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hbase : 2^16 ≤ M^2 := by nlinarith
  let lo := s.filter fun p => period p ≤ 8*M
  let hi := s.filter fun p => ¬ period p ≤ 8*M
  have hlo : ∑ p ∈ lo, ordinaryWeight p ≤ 8*M/(16*(M:ℝ)^2) := by
    have hmap (p : ℕ) (hp : p ∈ lo) : period p ∈ Icc 1 (8*M) := by
      obtain ⟨hs',hd⟩ := mem_filter.mp hp
      obtain ⟨hpr,hpl,_⟩ := hs p hs'
      exact mem_Icc.mpr ⟨period_pos hpr (by omega), hd⟩
    rw [← sum_fiberwise_of_maps_to hmap ordinaryWeight]
    calc ∑ d ∈ Icc 1 (8*M), ∑ p ∈ lo with period p = d, ordinaryWeight p
        ≤ ∑ _d ∈ Icc 1 (8*M), 1/(16*(M:ℝ)^2) := by
          apply sum_le_sum
          intro d hd
          have hd' := (mem_Icc.mp hd).1
          let f := lo.filter fun p => period p = d
          have hf (p : ℕ) (hp : p ∈ f) : p.Prime ∧ 2^16 ≤ p ∧ period p = d := by
            obtain ⟨hl,he⟩ := mem_filter.mp hp
            obtain ⟨hprime,hge,_⟩ := hs p (mem_filter.mp hl).1
            exact ⟨hprime,hbase.trans hge,he⟩
          have card : 16 * (f.card:ℝ) ≤ d := by exact_mod_cast fiber_card f hd' hf
          have hdreal : 0 < (d:ℝ) := by exact_mod_cast hd'
          calc ∑ p ∈ f, ordinaryWeight p ≤ ∑ _p ∈ f, 1/((M:ℝ)^2*d) := by
                 apply sum_le_sum
                 intro p hp
                 obtain ⟨hl,he⟩ := mem_filter.mp hp
                 have hge := (hs p (mem_filter.mp hl).1).2.1
                 rw [ordinaryWeight,he]
                 exact one_div_le_one_div_of_le (by positivity)
                   (mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hdreal.le)
               _ ≤ _ := by
                 rw [sum_const,nsmul_eq_mul]
                 field_simp
                 linarith only [card]
        _ = _ := by simp [Nat.card_Icc]; ring
  have hhi : ∑ p ∈ hi, ordinaryWeight p ≤ 4*(M:ℝ)^2/((M:ℝ)^2*(8*M)) := by
    have hsub : hi ⊆ range (4*M^2) := by
      intro p hp
      exact mem_range.mpr (hs p (mem_filter.mp hp).1).2.2
    have hc : (hi.card:ℝ) ≤ 4*(M:ℝ)^2 := by
      exact_mod_cast (show hi.card ≤ 4*M^2 by simpa using card_le_card hsub)
    calc ∑ p ∈ hi, ordinaryWeight p ≤ ∑ _p ∈ hi, 1/((M:ℝ)^2*(8*M)) := by
           apply sum_le_sum
           intro p hp
           obtain ⟨hs',hd⟩ := mem_filter.mp hp
           have hge := (hs p hs').2.1
           have hper : 8*M ≤ period p := by omega
           exact one_div_le_one_div_of_le (by positivity)
             (mul_le_mul (by exact_mod_cast hge) (by exact_mod_cast hper) (by positivity) (by positivity))
         _ ≤ _ := by simpa [div_eq_mul_inv] using
           mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (by positivity : 0 ≤ (M:ℝ)^2*(8*M)))
  have hsplit := sum_filter_add_sum_filter_not s (fun p => period p ≤ 8*M) ordinaryWeight
  calc ∑ p ∈ s, ordinaryWeight p = (∑ p ∈ lo, ordinaryWeight p) + ∑ p ∈ hi, ordinaryWeight p := hsplit.symm
       _ ≤ _ := (add_le_add hlo hhi).trans_eq (by field_simp; ring)

end SquarefreePowers

namespace SquarefreePowers
open Finset

private theorem blocks (r : ℕ) (s : Finset ℕ) (M : ℕ) (hM : 256 ≤ M)
    (hs : ∀ p ∈ s, p.Prime ∧ M^2 ≤ p ∧ p < (2^r*M)^2) :
    ∑ p ∈ s, ordinaryWeight p ≤ 2/(M:ℝ) - 2/(2^r*M) := by
  classical
  induction r generalizing s M with
  | zero =>
    have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => by
      have := hs p hp
      simp only [pow_zero,one_mul] at this
      omega)
    simp [he]
  | succ r ih =>
    let a := s.filter fun p => p < 4*M^2
    let b := s.filter fun p => ¬ p < 4*M^2
    have ha := order_block a M hM (fun p hp => by
      obtain ⟨h,hp'⟩ := mem_filter.mp hp
      exact ⟨(hs p h).1,(hs p h).2.1,hp'⟩)
    have hb := ih b (2*M) (by omega) (fun p hp => by
      obtain ⟨h,hp'⟩ := mem_filter.mp hp
      obtain ⟨hpr,_,hup⟩ := hs p h
      refine ⟨hpr,by nlinarith,?_⟩
      simpa [pow_succ, Nat.mul_assoc] using hup)
    have hsplit := sum_filter_add_sum_filter_not s (fun p => p < 4*M^2) ordinaryWeight
    rw [← hsplit]
    have hr : (M:ℝ) ≠ 0 := by exact_mod_cast (by omega : M≠0)
    apply (add_le_add ha hb).trans_eq
    push_cast
    rw [pow_succ]
    field_simp
    ring

/-- An effective absolute tail bound, independent of the largest prime in
the finite sample. -/
theorem order_tail (s : Finset ℕ) (M : ℕ) (hM : 256 ≤ M)
    (hs : ∀ p ∈ s, p.Prime ∧ M^2 ≤ p) :
    ∑ p ∈ s, ordinaryWeight p ≤ 2/(M:ℝ) := by
  let r := s.sup id + 1
  apply (blocks r s M hM (fun p hp => ?_)).trans
    (sub_le_self _ (by positivity))
  obtain ⟨hpr,hlo⟩ := hs p hp
  have hp' : p ≤ s.sup id := le_sup (f := id) hp
  have hr : r < 2^r := Nat.lt_two_pow_self
  have hT : 2^r ≤ 2^r*M := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨hpr,hlo,by dsimp [r] at hr; nlinarith⟩

end SquarefreePowers

namespace SquarefreePowers
open Finset

private lemma hit_positive {p k : ℕ} (hp : 2 ≤ p) (h : p^2 ∣ 2^k+1) : 0 < k := by
  by_contra! hn
  have he : k=0 := by omega
  rw [he,pow_zero] at h
  have := Nat.le_of_dvd (by decide : 0 < 1+1) h
  nlinarith

/-- Injection into the positive multiples of D up to 2N, allowing for
the excluded zero exponent in the square divisor condition. -/
private lemma sample_bound (s : Finset ℕ) (D N : ℕ) (hD : 0 < D)
    (h : ∀ k ∈ s, 0 < k ∧ k < N ∧ D ∣ 2*k) :
    (s.card:ℝ) ≤ 2*(N:ℝ)/D := by
  let f := fun k : ℕ => 2*k/D
  have hcard : s.card ≤ 2*N/D := by
    calc s.card ≤ (Icc 1 (2*N/D)).card := by
           apply card_le_card_of_injOn f
           · intro k hk
             obtain ⟨hkpos,hlt,hd⟩ := h k hk
             refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hD,?_⟩
             exact Nat.div_le_div_right (by omega)
           · intro k hk l hl he
             have ha := Nat.div_mul_cancel (h k hk).2.2
             have hb := Nat.div_mul_cancel (h l hl).2.2
             change 2*k/D = 2*l/D at he
             rw [he,hb] at ha
             omega
         _ = _ := by simp [Nat.card_Icc]
  apply (le_div_iff₀ (by exact_mod_cast hD)).mpr
  exact_mod_cast ((Nat.mul_le_mul_right D hcard).trans (Nat.div_mul_le_self (2*N) D))

lemma square_hit_period {p k : ℕ} (h : p^2 ∣ 2^k+1) : period p ∣ 2*k := by
  have hd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans h
  have he := (ZMod.natCast_eq_zero_iff (2^k+1) p).mpr hd
  push_cast at he
  have hh : (2:ZMod p)^k = -1 := eq_neg_of_add_eq_zero_left he
  apply orderOf_dvd_of_pow_eq_one
  rw [Nat.mul_comm,pow_mul,hh]
  norm_num

noncomputable def hitSet (p N : ℕ) := (range N).filter fun k => p^2 ∣ 2^k+1

lemma count_ordinary (p N : ℕ) (hp : p.Prime) (hodd : p ≠ 2)
    (hn : ¬exceptional p) : ((hitSet p N).card : ℝ) ≤ 2*(N:ℝ)/(p*period p) := by
  push_cast
  have hper : 0 < period p := by
    have hcong := Nat.ModEq.pow_card_sub_one_eq_one hp
      (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => hodd
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm))
    have hp' : (2:ZMod p)^(p-1)=1 := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong
    exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hp') (by have := hp.two_le; omega)
  have h := sample_bound (hitSet p N) (p*period p) N (Nat.mul_pos hp.pos hper) (fun k hk => by
    obtain ⟨hN,hd⟩ := mem_filter.mp hk
    exact ⟨hit_positive hp.two_le hd,mem_range.mp hN,ordinary_period hp hodd hn hd⟩)
  simpa using h

lemma count_exceptional (p N : ℕ) (hp : p.Prime) (hper : 0 < period p) :
    ((hitSet p N).card : ℝ) ≤ 2*(N:ℝ)/(period p:ℝ) :=
  sample_bound _ _ _ hper (fun k hk => by
    obtain ⟨hN,hd⟩ := mem_filter.mp hk
    exact ⟨hit_positive hp.two_le hd,mem_range.mp hN,square_hit_period hd⟩)

end SquarefreePowers

namespace SquarefreePowers
open Filter Topology

noncomputable def ratio (P : ℕ → Prop) (n : ℕ) : ℝ := by
  classical
  exact (Nat.count P n : ℝ)/n

def capped (B k : ℕ) : Prop :=
  ∃ p, p.Prime ∧ p ≠ 2 ∧ p ≤ B ∧ p^2 ∣ 2^k+1

end SquarefreePowers

namespace SquarefreePowers
open Finset

abbrev bad (k : ℕ) := ¬Squarefree (2^k+1)

lemma bad_witness {k : ℕ} (h : bad k) : ∃ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ 2^k+1 := by
  by_contra! nh
  apply h
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  by_cases he : p=2
  · subst p
    cases k with
    | zero => norm_num at hd
    | succ k =>
      obtain ⟨a,ha⟩ := hd
      rw [pow_succ] at ha
      omega
  · exact nh p hp he (by simpa [pow_two] using hd)

lemma capped_sub (B k : ℕ) (h : capped B k) : bad k := by
  obtain ⟨p,hp,_,_,hd⟩ := h
  intro hs
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (by simpa [pow_two] using hd)

noncomputable def exceptionalWeight (p : ℕ) : ℝ := by
  classical
  exact if 2^20 < p ∧ p.Prime ∧ exceptional p ∧ (∃ k, p^2 ∣ 2^k+1)
    then 1/(period p:ℝ) else 0

/-- A uniform estimate for the contribution discarded by the finite sieve.
The hypothesis bounds the exceptional primes in any finite tail sample. -/
theorem sieve_error (M N : ℕ) (hM : 1024 ≤ M) (e : ℝ) (he : 0 ≤ e)
    (hE : ∀ t : Finset ℕ, (∀ p ∈ t, M^2 < p) → ∑ p ∈ t, exceptionalWeight p ≤ e) :
    ratio (capped (M^2)) N ≤ ratio bad N ∧
      ratio bad N ≤ ratio (capped (M^2)) N + 4/(M:ℝ)+2*e := by
  classical
  letI : DecidablePred bad := Classical.decPred _
  letI : DecidablePred (capped (M^2)) := Classical.decPred _
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.count_mono_left (n := N)
      (fun k _ hk => capped_sub (M^2) k hk))) (by positivity)
  by_cases hn : N=0
  · subst N
    simp [ratio]; positivity
  have hN : (0:ℝ)<N := by exact_mod_cast (by omega : 0 < N)
  let T := (range (2^N+2)).filter fun p => M^2 < p ∧ p.Prime ∧ (∃ k, p^2 ∣ 2^k+1)
  let ordinary := T.filter fun p => ¬exceptional p
  let exc := T.filter exceptional
  let A := (range N).filter bad
  let C := (range N).filter (capped (M^2))
  have hbase : 2^20 ≤ M^2 := by nlinarith
  have sub : A ⊆ C ∪ (ordinary.biUnion fun p => hitSet p N) ∪ (exc.biUnion fun p => hitSet p N) := by
    intro k hk
    obtain ⟨hkn,hbad⟩ := mem_filter.mp hk
    obtain ⟨p,hp,hodd,hit⟩ := bad_witness hbad
    by_cases hsmall : p ≤ M^2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hkn,p,hp,hodd,hsmall,hit⟩))
    have hpn : p < 2^N+2 := by
      have hpp := Nat.le_of_dvd (by positivity : 0 < 2^k+1) hit
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt (mem_range.mp hkn))
      nlinarith [hp.two_le]
    have ht : p ∈ T := mem_filter.mpr ⟨mem_range.mpr hpn,by omega,hp,k,hit⟩
    have hh : k ∈ hitSet p N := mem_filter.mpr ⟨hkn,hit⟩
    by_cases hex : exceptional p
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨ht,hex⟩,hh⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨ht,hex⟩,hh⟩))
  have estimate : A.card ≤ C.card + (∑ p ∈ ordinary, (hitSet p N).card) +
      ∑ p ∈ exc, (hitSet p N).card := by
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    exact add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)) card_biUnion_le
  have ord (p : ℕ) (hp : p ∈ ordinary) :
      ((hitSet p N).card:ℝ) ≤ (2*(N:ℝ))*ordinaryWeight p := by
    obtain ⟨ht,hno⟩ := mem_filter.mp hp
    obtain ⟨_,hgt,hpr,_⟩ := mem_filter.mp ht
    simpa [ordinaryWeight,div_eq_mul_inv] using count_ordinary p N hpr (by omega) hno
  have hex (p : ℕ) (hp : p ∈ exc) :
      ((hitSet p N).card:ℝ) ≤ (2*(N:ℝ))*exceptionalWeight p := by
    obtain ⟨ht,hyes⟩ := mem_filter.mp hp
    obtain ⟨_,hgt,hpr,hw⟩ := mem_filter.mp ht
    have heq : exceptionalWeight p = 1/(period p:ℝ) := if_pos ⟨by omega,hpr,hyes,hw⟩
    simpa [heq,div_eq_mul_inv] using count_exceptional p N hpr (period_pos hpr (by omega))
  have ob := order_tail ordinary M (by omega) (fun p hp => by
    obtain ⟨_,hgt,hpr,_⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact ⟨hpr,hgt.le⟩)
  have eb := hE exc (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2.1)
  have os : ∑ p ∈ ordinary, ((hitSet p N).card : ℝ) ≤ (2*(N:ℝ))*(2/(M:ℝ)) := (sum_le_sum ord).trans (by
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left ob (by positivity))
  have es : ∑ p ∈ exc, ((hitSet p N).card : ℝ) ≤ (2*(N:ℝ))*e := (sum_le_sum hex).trans (by
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left eb (by positivity))
  have est : (A.card:ℝ) ≤ C.card + (∑ p ∈ ordinary, ((hitSet p N).card:ℝ)) +
      ∑ p ∈ exc, ((hitSet p N).card:ℝ) := by exact_mod_cast estimate
  unfold ratio
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  change (A.card:ℝ)/N ≤ C.card/N + 4/(M:ℝ)+2*e
  apply (div_le_iff₀ hN).mpr
  apply (est.trans (add_le_add (add_le_add le_rfl os) es)).trans_eq
  field_simp
  ring

end SquarefreePowers

open Finset SquarefreePowers

theorem OMA.solution : OMA.R_oeis_a049096_R2.H1 := by
  classical
  intro M N hM e he hE
  let E := fun p : ℕ => p.Prime ∧ (2 : ZMod (p^2))^(p-1) = 1 ∧ ∃ k : ℕ, p^2 ∣ 2^k+1
  let v := fun p : ℕ => (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)
  change (∀ s : Finset ℕ, (∀ p ∈ s, M^2 < p ∧ E p) → ∑ p ∈ s, v p ≤ e) at hE
  change ratio bad N ≤ ratio (capped (M^2)) N + 4/(M:ℝ) + 2*e
  apply (sieve_error M N hM e he ?_).2
  intro s hs
  let t := s.filter E
  have hbound := hE t (fun p hp => ⟨hs p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  have hbase : 2^20 ≤ M^2 := by nlinarith
  have heq : ∑ p ∈ s, exceptionalWeight p = ∑ p ∈ t, v p := by
    rw [show (∑ p ∈ t, v p) = ∑ p ∈ s, if E p then v p else 0 by simp [t,sum_filter]]
    apply sum_congr rfl
    intro p hp
    have hgt : 2^20 < p := hbase.trans_lt (hs p hp)
    by_cases hex : E p
    · rw [if_pos hex]
      exact if_pos ⟨hgt,hex.1,hex.2.1,hex.2.2⟩
    · rw [if_neg hex]
      exact if_neg (fun h => hex ⟨h.2.1,h.2.2.1,h.2.2.2⟩)
  exact heq.trans_le hbound

