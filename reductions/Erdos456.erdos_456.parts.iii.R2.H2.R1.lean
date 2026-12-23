import OMAReductions.R_Erdos456_erdos_456_parts_iii_R2
import Mathlib

-- Reduction Erdos456.erdos_456.parts.iii.R2.H2.R1 of step Erdos456.erdos_456.parts.iii.R2.H2
-- Credit: @minimumnz

namespace OMA.R_Erdos456_erdos_456_parts_iii_R2_H2_R1

open Erdos456 Filter Finset

-- Each new Fermat prime doubles the range of attainable dyadic
-- totients while keeping the preimage strictly below twice the totient.
lemma extend {r : ℕ} (hp : (2^r+1 : ℕ).Prime)
    (h : ∀ d : ℕ, d < r → ∃ a : ℕ, 0 < a ∧ a < 2^(d+1) ∧ a.totient = 2^d) :
    ∀ d : ℕ, d < 2*r → ∃ a : ℕ, 0 < a ∧ a < 2^(d+1) ∧ a.totient = 2^d := by
  intro d hd
  by_cases small : d < r
  · exact h d small
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
  obtain ⟨a,ha,hi,tot⟩ := h u (by omega)
  have ua : a < 2^r := hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have co : (2^r+1).Coprime a :=
    hp.coprime_iff_not_dvd.mpr (fun dv => by have := Nat.le_of_dvd ha dv; omega)
  refine ⟨(2^r+1)*a,by positivity,?_,?_⟩
  · rw [Nat.add_assoc r u 1,pow_add,Nat.add_mul,Nat.one_mul]
    have := Nat.mul_le_mul_left (2^r) (show a.succ ≤ 2^(u+1) from hi)
    rw [Nat.mul_succ] at this
    omega
  · rw [Nat.totient_mul co,Nat.totient_prime hp,tot,Nat.add_sub_cancel,pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
lemma fermat (d : ℕ) (hd : d < 32) :
    ∃ a : ℕ, 0 < a ∧ a < 2^(d+1) ∧ a.totient = 2^d := by
  have base : ∀ i : ℕ, i < 1 → ∃ a : ℕ, 0 < a ∧ a < 2^(i+1) ∧ a.totient = 2^i := by
    intro i hi
    have : i = 0 := by omega
    exact ⟨1,by simp [this]⟩
  have a := extend (r:=1) (by decide) base
  have b := extend (r:=2) (by decide) a
  have c := extend (r:=4) (by decide) b
  have e := extend (r:=8) (by norm_num) c
  exact extend (r:=16) (by norm_num) e d hd

lemma double_hit {t i j : ℕ} (pt : t.Prime) (lt : 2 < t)
    (ij : i < j) (dist : j ≤ i+32) (size : 2^(j-i) ≤ 2^i*t)
    (p : (2^i*t+1).Prime) (q : (2^j*t+1).Prime) :
    ∀ n : ℕ, m n = 2^j*t+1 → n = 2^j*t+1-1 := by
  let Q := 2^j*t+1
  have hp := pt.pos
  have k : ∃ x : ℕ, 0 < x ∧ x < Q ∧ 2*x.totient = 2^j*t := by
    obtain ⟨d,hj⟩ : ∃ d, j = (d+1)+i := ⟨j-i-1, by omega⟩
    obtain ⟨a,ha,hb,hf⟩ := fermat d (by omega)
    rw [show j-i=d+1 by omega] at size
    have ac : (2^i*t+1).Coprime a :=
      p.coprime_iff_not_dvd.mpr (fun u => by have := Nat.le_of_dvd ha u; omega)
    refine ⟨(2^i*t+1)*a,by positivity,?_,?_⟩
    · unfold Q
      rw [hj, pow_add,Nat.add_mul,Nat.one_mul,Nat.mul_assoc (2^(d+1)) (2^i) t]
      have l := Nat.mul_le_mul_left (2^i*t) (show a+1 ≤ 2^(d+1) from hb)
      rw [Nat.mul_succ,Nat.mul_comm _ (2^(d+1))] at l
      omega
    · rw [Nat.totient_mul ac,Nat.totient_prime p,Nat.add_sub_cancel,hf,hj,
        pow_add,pow_succ]
      ring
  intro n mn
  have min (a : ℕ) (pos : 0 < a) (dv : n ∣ a.totient) : Q ≤ a := by
    change m n = Q at mn
    rw [←mn]
    exact Nat.sInf_le (s:={k : ℕ | 0 < k ∧ n ∣ k.totient}) ⟨pos,dv⟩
  have h : n ∣ 2^j*t := by
    let A := {k : ℕ | 0 < k ∧ n ∣ k.totient}
    have hA : A.Nonempty := by
      by_contra! nope
      change sInf A = _ at mn
      rw [nope, Nat.sInf_empty] at mn
      omega
    have val : n ∣ (m n).totient := (Nat.sInf_mem hA).2
    rwa [mn,Nat.totient_prime q,Nat.add_sub_cancel] at val
  rw [Nat.add_sub_cancel]
  by_contra ne
  obtain ⟨c,e⟩ := h
  obtain ⟨r,pr,rc⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 from fun h => ne (by simpa [h] using e.symm))
  have w : r*n ∣ 2^j*t := by rw [e,Nat.mul_comm r]; exact Nat.mul_dvd_mul_left n rc
  rcases pr.dvd_mul.mp (dvd_trans (dvd_mul_right r n) w) with a|a
  · have eq := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow a)
    obtain ⟨x,hx,xq,tx⟩ := k
    rw [eq,← tx] at w
    exact xq.not_ge (min x hx ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp w))
  · have eq := (Nat.prime_dvd_prime_iff_eq pr pt).mp a
    rw [eq,Nat.mul_comm (2^j)] at w
    have dv := (Nat.mul_dvd_mul_iff_left hp).mp w
    have u := min (2^(j+1)) (by positivity) (by
      simpa [Nat.totient_prime_pow_succ Nat.prime_two] using dv)
    unfold Q at u
    rw [pow_succ] at u
    have := Nat.mul_le_mul_left (2^j) lt.le
    omega

lemma rough_sign {n : ℕ} (hn : 1 < n) (h : n < n.minFac^3) :
    (-1 : ℤ) ^ n.primeFactorsList.length =
      if n.Prime then -1 else 1 := by
  have prod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  have small (a : ℕ) (ha : a ∈ n.primeFactorsList) :=
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList ha).two_le
      (Nat.dvd_of_mem_primeFactorsList ha)
  by_cases hp : n.Prime
  · have l : n.primeFactorsList.length = 1 := ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hp
    simp [l,hp]
  rw [if_neg hp]
  match eq : n.primeFactorsList with
  | [] => rw [eq,List.prod_nil] at prod; omega
  | [a] =>
    have : n.Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp
      (by simp [ArithmeticFunction.cardFactors_apply,eq])
    exact (hp this).elim
  | [a,b] => norm_num
  | a::b::c::l =>
    have ha := small a (by simp [eq])
    have hb := small b (by simp [eq])
    have hc := small c (by simp [eq])
    rw [eq,List.prod_cons,List.prod_cons,List.prod_cons] at prod
    have hl : 1 ≤ l.prod := Nat.pos_of_ne_zero (fun e => by simp [e] at prod; omega)
    have t := Nat.mul_le_mul ha (Nat.mul_le_mul hb (Nat.mul_le_mul hc hl))
    rw [prod,Nat.mul_one,←Nat.mul_assoc,←sq,←pow_succ] at t
    exact (h.not_ge t).elim

-- Two estimates on the same family of rough pairs. Each member of
-- a pair is either prime or a product of two primes with multiplicity.
-- The parameter t is prime, while the two forms need only pass a sieve.
def H1 : Prop :=
  let F (t i : ℕ) := 2^(2*i+1)*t+1
  let A (M : ℕ) := ((Ico M (2*M)) ×ˢ (range 17 ×ˢ range 17)).filter
    (fun z => z.1.Prime ∧ z.2.1 < z.2.2 ∧
      F z.1 z.2.1 < (F z.1 z.2.1).minFac^3 ∧ F z.1 z.2.2 < (F z.1 z.2.2).minFac^3)
  ∀ B : ℕ, ∃ M : ℕ, B < M ∧ M.sqrt < (A M).card

def H2 : Prop :=
  let F (t i : ℕ) := 2^(2*i+1)*t+1
  let A (M : ℕ) := ((Ico M (2*M)) ×ˢ (range 17 ×ˢ range 17)).filter
    (fun z => z.1.Prime ∧ z.2.1 < z.2.2 ∧
      F z.1 z.2.1 < (F z.1 z.2.1).minFac^3 ∧ F z.1 z.2.2 < (F z.1 z.2.2).minFac^3)
  let score (z : ℕ × ℕ × ℕ) := 1 + 16 *
    ((-1:ℤ)^(F z.1 z.2.1).primeFactorsList.length +
     (-1:ℤ)^(F z.1 z.2.2).primeFactorsList.length)
  ∀ᶠ M : ℕ in atTop, ∑ z ∈ A M, score z ≤ (M.sqrt : ℤ)

theorem main : H1 → H2 → OMA.R_Erdos456_erdos_456_parts_iii_R2.H2 := by
  intro many parity
  let F (t i : ℕ) := 2^(2*i+1)*t+1
  let A (M : ℕ) := ((Ico M (2*M)) ×ˢ (range 17 ×ˢ range 17)).filter
    (fun z => z.1.Prime ∧ z.2.1 < z.2.2 ∧
      F z.1 z.2.1 < (F z.1 z.2.1).minFac^3 ∧ F z.1 z.2.2 < (F z.1 z.2.2).minFac^3)
  let score (z : ℕ × ℕ × ℕ) := 1 + 16 *
    ((-1:ℤ)^(F z.1 z.2.1).primeFactorsList.length +
     (-1:ℤ)^(F z.1 z.2.2).primeFactorsList.length)
  change ∀ B : ℕ, ∃ M : ℕ, B < M ∧ M.sqrt < (A M).card at many
  change ∀ᶠ M : ℕ in atTop, ∑ z ∈ A M, score z ≤ (M.sqrt : ℤ) at parity
  obtain ⟨L,hl⟩ := eventually_atTop.1 parity
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨M,hm,cnt⟩ := many (max (max B L) (2^32))
  have pick : ∃ z ∈ A M, score z < 1 := by
    by_contra! h
    have he : ∑ _z ∈ A M, (1:ℤ) ≤ ∑ z ∈ A M, score z := Finset.sum_le_sum h
    have h' := he.trans (hl M (by omega))
    simp only [sum_const,nsmul_eq_mul,mul_one] at h'
    omega
  obtain ⟨⟨t,i,j⟩,hz,hit⟩ := pick
  obtain ⟨mem,pt,ij,a,b⟩ := mem_filter.mp hz
  simp only [mem_product,mem_Ico,mem_range] at mem
  change i < j at ij
  change F t i < (F t i).minFac^3 at a
  change F t j < (F t j).minFac^3 at b
  have big : 2^32 < t := by omega
  have lo (u : ℕ) : t ≤ F t u := by
    have := Nat.le_mul_of_pos_left t (show 0 < 2^(2*u+1) by positivity)
    unfold F
    omega
  have both : (F t i).Prime ∧ (F t j).Prime := by
    change 1+16*((-1:ℤ)^(F t i).primeFactorsList.length +
      (-1:ℤ)^(F t j).primeFactorsList.length) < 1 at hit
    rw [rough_sign (by have := lo i;omega) a,rough_sign (by have := lo j;omega) b] at hit
    split_ifs at hit <;> first | exact ⟨by assumption,by assumption⟩ | norm_num at hit
  have size : 2^(2*j+1-(2*i+1)) ≤ 2^(2*i+1)*t :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*j+1-(2*i+1) ≤ 32 by omega)).trans
      (big.le.trans (Nat.le_mul_of_pos_left t (by positivity)))
  exact ⟨F t j,⟨both.2,double_hit pt (by omega) (by omega) (by omega) size both.1 both.2⟩,
    lt_of_lt_of_le (by omega) (lo j)⟩

end OMA.R_Erdos456_erdos_456_parts_iii_R2_H2_R1
