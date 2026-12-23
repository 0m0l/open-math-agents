import OMAReductions.R_oeis_a072868_R1_H2_R1

/-!
Credit: @William7743 with Codex.
The reconstruction adapts Ibrahim Amin Nicola Shnoudi, On the Almost Perfect
Number Conjecture (2026), Section 4, Theorem 4.1.
Source: https://ai.vixra.org/pdf/2610.0070v1.pdf
Here we delete the smallest prime of the odd root and obtain two tests
with no unknown prime or exponent and with the prime predecessor condition.
-/

namespace OMA.R_oeis_a072868_R1_H2_R1_H1_R1
open Finset ArithmeticFunction

lemma geometric {p : ℕ} (hp : p.Prime) (k : ℕ) :
    let S := ∑ i ∈ range k, p^i
    sigma 1 (p^k) = S + p^k ∧ S*(p-1)+1 = p^k := by
  intro S
  constructor
  · rw [sigma_one_apply_prime_pow hp,sum_range_succ]
  · simpa only [Nat.sub_add_cancel hp.one_le] using geom_sum_mul_add (p-1) k

lemma balance {n p : ℕ} (hp : p.Prime) (cop : p.Coprime n)
    (k : ℕ) (small : sigma 1 n < 2*n) :
    let g := 2*n - sigma 1 n
    let S := ∑ i ∈ range k, p^i
    sigma 1 (n*p^k)+1 = 2*(n*p^k) ↔ 2*n*S + 1 = g*p*S + g := by
  intro g S
  have hg : g + sigma 1 n = 2*n := Nat.sub_add_cancel small.le
  obtain ⟨hS,hpow⟩ := geometric hp k
  change S*(p-1)+1 = p^k at hpow
  change sigma 1 (p^k) = S+p^k at hS
  have e : S*p+1 = p^k+S := by
    conv_lhs => rw [← Nat.sub_add_cancel hp.one_le, mul_add,mul_one]
    omega
  rw [isMultiplicative_sigma.map_mul_of_coprime (cop.symm.pow_right k),hS]
  constructor <;> intro h <;>
    nlinarith only [h,congrArg (fun t => t * S) hg,congrArg (fun t => t * p^k) hg,
      congrArg (fun t => g*t) e]

lemma component {n p k : ℕ} (hp : p.Prime) (odd : Odd p) (cop : p.Coprime n)
    (hk : 0 < k) (h : sigma 1 (n*p^k)+1 = 2*(n*p^k)) :
    let g := 2*n - sigma 1 n
    let r := 2*n % g
    let S := ∑ i ∈ range k, p^i
    0 < g ∧ 2*n/g = p ∧ 0 < r ∧ g = r*S+1 := by
  intro g r S
  have hs : 0 < S := by
    have z : p^0 ≤ S := single_le_sum (fun i _ => Nat.zero_le (p^i)) (mem_range.mpr hk)
    rw [pow_zero] at z
    exact z
  have small : sigma 1 n < 2*n := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (cop.symm.pow_right k),(geometric hp k).1] at h
    change sigma 1 n * (S+p^k)+1=2*(n*p^k) at h
    by_contra! he
    nlinarith [Nat.mul_le_mul_right (p^k) he]
  have pos : 0 < g := Nat.sub_pos_of_lt small
  have eq : 2*n*S + 1 = g*p*S + g := (balance hp cop k small).mp h
  have le : g*p ≤ 2*n := by
    by_contra! f
    have := Nat.mul_lt_mul_of_pos_right f hs
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le le
  have hu' : g = u*S+1 := by rw [hu,add_mul] at eq; omega
  have up : 0 < u := by
    by_contra! f
    rw [Nat.eq_zero_of_le_zero f,zero_mul,zero_add] at hu'
    rw [hu',one_mul,Nat.eq_zero_of_le_zero f,add_zero] at hu
    have := Nat.odd_iff.mp odd
    omega
  have lt : u < g := by nlinarith
  have quot : 2*n/g = p := Nat.div_eq_of_lt_le (by rw [mul_comm]; exact le)
    (by rw [Nat.add_mul,one_mul,mul_comm p]; omega)
  have rem : r = u := by unfold r; rw [Nat.mod_eq_sub_mul_div,quot]; omega
  exact ⟨pos,quot,rem.symm ▸ up,by rw [rem,hu']⟩

lemma split_root {b : ℕ} (odd : Odd b) (big : 1 < b)
    (np : ∀ p e : ℕ, p.Prime → b ≠ p^e) :
    ∃ p e a : ℕ, p.Prime ∧ p ∣ b ∧ 0 < e ∧ Odd a ∧ 1 < a ∧
      (∀ q : ℕ, q.Prime → q ∣ a → p < q) ∧ b = p^e*a := by
  let p := b.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ b := Nat.minFac_dvd b
  obtain ⟨e,a,na,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : b ≠ 0) p hp.ne_one
  have pos : 0 < e := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero,one_mul] at eq
    exact na (eq ▸ hd)
  have oa := (Nat.odd_mul.mp (eq ▸ odd : Odd (p^e*a))).2
  have large : 1 < a := by
    have ha : a ≠ 1 := by intro h; rw [h,mul_one] at eq; exact np p e hp eq
    have := Nat.odd_iff.mp oa
    omega
  refine ⟨p,e,a,hp,hd,pos,oa,large,?_,eq⟩
  intro q hq qa
  have qb : q ∣ b := eq.symm ▸ dvd_mul_of_dvd_right qa (p^e)
  exact lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le qb) (fun h => na (h.symm ▸ qa))

lemma prime_conditions {h a p : ℕ} (hp : p.Prime) (lb : 2^(2*h+2)-1 < p)
    (rest : ∀ q : ℕ, q.Prime → q ∣ a → p < q) :
    Odd p ∧ p.Coprime (2^(2*h+1)*a^2) := by
  have four : 4 ≤ 2^(2*h+2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2*h+2)
  have odd := hp.odd_of_ne_two (by omega)
  have cop : p.Coprime a := hp.coprime_iff_not_dvd.mpr (fun hd => lt_irrefl p (rest _ hp hd))
  exact ⟨odd,(odd.coprime_two_right.pow_right _).mul_right (cop.pow_right _)⟩

lemma composite {a p e : ℕ} (hp : p.Prime) (ha : 1 < a) (he : 0 < e)
    (rest : ∀ q : ℕ, q.Prime → q ∣ a → p < q) :
    ∀ q i : ℕ, q.Prime → p^e*a ≠ q^i := by
  intro q i hq eq
  have pd : p ∣ q^i := eq ▸ dvd_mul_of_dvd_left (dvd_pow_self p he.ne') a
  have rd : a.minFac ∣ q^i := eq ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd a) (p^e)
  have hr := Nat.minFac_prime (by omega : a ≠ 1)
  have pe := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow pd)
  have re := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow rd)
  have := rest _ hr (Nat.minFac_dvd a)
  omega

lemma recover {n p k : ℕ} (hp : p.Prime) (cop : p.Coprime n) :
    let g := 2*n - sigma 1 n
    let r := 2*n % g
    0 < g → 2*n/g = p → g = r*(∑ i ∈ range k, p^i)+1 →
    sigma 1 (n*p^k)+1 = 2*(n*p^k) := by
  intro g r hg q eq
  have e : g*p + r = 2*n := by rw [← q]; exact Nat.div_add_mod _ _
  apply (balance hp cop k (by change 0 < 2*n - sigma 1 n at hg; omega)).mpr
  change 2*n*(∑ i ∈ range k, p^i)+1 = g*p*(∑ i ∈ range k, p^i)+g
  rw [← e]
  nlinarith only [eq]

lemma power_test {p k g r : ℕ} (hp : p.Prime) (hr : 0 < r) (hg : 0 < g) :
    g = r*(∑ i ∈ range k, p^i)+1 ↔
    r ∣ g-1 ∧ ((g-1)/r)*(p-1)+1 = p^k := by
  have f := (geometric hp k).2
  constructor
  · intro h
    rw [h,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hr]
    exact ⟨Nat.dvd_mul_right _ _,f⟩
  · rintro ⟨dv,h⟩
    have e := Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt)
      (Nat.add_right_cancel (h.trans f.symm))
    rw [← e,Nat.mul_div_cancel' dv,Nat.sub_add_cancel hg]

lemma number_form (h a p e : ℕ) :
    2^(2*h+1)*(p^e*a)^2 = (2^(2*h+1)*a^2)*p^(2*e) := by
  rw [mul_pow,mul_comm 2 e,pow_mul]
  ring

lemma exclude_case {h a p e : ℕ} (target : OMA.R_oeis_a072868_R1_H2_R1.H1)
    (oa : Odd a) (ha : 1 < a) (hp : p.Prime) (he : 0 < e)
    (lb : 2^(2*h+2)-1 < p) (rest : ∀ q : ℕ, q.Prime → q ∣ a → p < q) :
    let n := 2^(2*h+1)*a^2
    let g := 2*n - sigma 1 n
    let r := 2*n % g
    0 < g → 2*n/g = p → g = r*(∑ i ∈ range (2*e), p^i)+1 →
    ¬ (n*p^(2*e)-1).Prime := by
  intro n g r hg div eq prime
  obtain ⟨op,cop⟩ := prime_conditions hp lb rest
  have big : 1 < p^e*a := lt_of_lt_of_le ha (Nat.le_mul_of_pos_left _ (pow_pos hp.pos e))
  have bounds (q : ℕ) (hq : q.Prime) (dv : q ∣ p^e*a) : 2^(2*h+2)-1 < q := by
    rcases hq.dvd_mul.mp dv with d|d
    · rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow d)]
    · exact lb.trans (rest q hq d)
  have bad := target h (p^e*a) ((op.pow : Odd (p^e)).mul oa) big (composite hp ha he rest) bounds
  dsimp only at bad
  rw [number_form] at bad
  have exactSum := recover (k:=2*e) hp cop hg div eq
  apply bad prime
  change sigma 1 (n*p^(2*e)) = 2*(n*p^(2*e))-1
  change sigma 1 (n*p^(2*e))+1 = 2*(n*p^(2*e)) at exactSum
  omega

/-- The least prime occurs once in the odd root. -/
def H1 : Prop := ∀ h a : ℕ, Odd a → 1 < a →
  let n := 2^(2*h+1)*a^2
  let g := 2*n - sigma 1 n
  let p := 2*n/g
  let r := 2*n%g
  0 < g → 0 < r → p.Prime → 2^(2*h+2)-1 < p →
  (∀ q : ℕ, q.Prime → q ∣ a → p < q) →
  g = r*(p+1)+1 → ¬ (n*p^2-1).Prime

/-- The least prime occurs at least twice. The candidate power W and
its possible half-exponent e are computed entirely from the cofactor. -/
def H2 : Prop := ∀ h a : ℕ, Odd a → 1 < a →
  let n := 2^(2*h+1)*a^2
  let g := 2*n - sigma 1 n
  let p := 2*n/g
  let r := 2*n%g
  0 < g → 0 < r → p.Prime → 2^(2*h+2)-1 < p →
  (∀ q : ℕ, q.Prime → q ∣ a → p < q) →
  r ∣ g-1 →
  let W := ((g-1)/r)*(p-1)+1
  let e := Nat.log p W / 2
  2 ≤ e → W = p^(2*e) → ¬ (n*W-1).Prime

lemma first_sum (p : ℕ) : (∑ i ∈ range (2*1), p^i) = p+1 := by
  simp [sum_range_succ,add_comm]

lemma necessary (t : OMA.R_oeis_a072868_R1_H2_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro h a oa ha n g p r hg _ hp lb rest eq
    have hs : g = r*(∑ i ∈ range (2*1), p^i)+1 := by rwa [first_sum]
    exact exclude_case t oa ha hp (by decide : 0 < 1) lb rest hg rfl hs
  · intro h a oa ha n g p r hg hr hp lb rest dv W e he ew prime
    have hs := (power_test (k:=2*e) hp hr hg).mpr ⟨dv,ew⟩
    apply exclude_case t oa ha hp (by omega : 0 < e) lb rest hg rfl hs
    change (n*p^(2*e)-1).Prime
    rwa [← ew]

theorem main : H1 → H2 → OMA.R_oeis_a072868_R1_H2_R1.H1 := by
  intro one many h b odd big np bounds number prime almost
  obtain ⟨p,e,a,hp,pb,he,oa,ha,rest,eq⟩ := split_root odd big np
  have lb := bounds p hp pb
  obtain ⟨op,cop⟩ := prime_conditions hp lb rest
  let n := 2^(2*h+1)*a^2
  have rep : number = n*p^(2*e) := by unfold number; rw [eq,number_form]
  rw [rep] at prime almost
  have pos := prime.two_le
  have ans : sigma 1 (n*p^(2*e))+1 = 2*(n*p^(2*e)) := by omega
  let g := 2*n - sigma 1 n
  let r := 2*n%g
  obtain ⟨hg,hq,hr,gs⟩ := component hp op cop (by omega : 0 < 2*e) ans
  change 2*n/g = p at hq
  change g = r*(∑ i ∈ range (2*e), p^i)+1 at gs
  by_cases m : e = 1
  · have test := one h a oa ha
    change 0 < g → 0 < r → (2*n/g).Prime → 2^(2*h+2)-1 < 2*n/g →
      (∀ q : ℕ, q.Prime → q ∣ a → 2*n/g < q) →
      g = r*(2*n/g+1)+1 → ¬ (n*(2*n/g)^2-1).Prime at test
    rw [hq] at test
    rw [m,first_sum] at gs
    rw [m] at prime
    exact test hg hr hp lb rest gs prime
  · have test := many h a oa ha
    have cases := (power_test hp (show 0 < r from hr) (show 0 < g from hg)).mp gs
    let W := ((g-1)/r)*(p-1)+1
    have hw : W = p^(2*e) := cases.2
    have el : Nat.log p W / 2 = e := by rw [hw,Nat.log_pow hp.one_lt,Nat.mul_div_cancel_left _ (by decide)]
    dsimp only at test
    change 2*(2^(2*h+1)*a^2)/(2*(2^(2*h+1)*a^2)-sigma 1 (2^(2*h+1)*a^2)) = p at hq
    rw [hq] at test
    have hit := test hg hr hp lb rest cases.1
    change 2 ≤ Nat.log p W / 2 → W = p^(2*(Nat.log p W / 2)) → ¬ (n*W-1).Prime at hit
    rw [el] at hit
    exact hit (by omega) hw (by rwa [hw])

end OMA.R_oeis_a072868_R1_H2_R1_H1_R1
