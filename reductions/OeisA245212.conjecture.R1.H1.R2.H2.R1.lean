import OMAReductions.R_OeisA245212_conjecture_R1_H1_R2

/-! Recover the least prime power in the odd bounded-rank test.
The remaining tests only range over deficient cofactors of one lower
rank. The short test uses prime divisors of a known sum, with a forced
length. In the long test even the prime is forced.
Credit: @WahajAB. The parent ceiling is due to @JaviSoto. -/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R2_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Short least block: only prime divisors of the cofactor sum. -/
def H1 : Prop :=
  let moment := fun h : ℕ => ∑ d ∈ h.divisors, d * d.divisors.card
  let budget := fun A : ℕ => Nat.rec (motive := fun _ => ℕ) 1
    (fun j b => max (2*b) ((2 + 2*A*2^j*b)^(j+1)))
  let ceiling := Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => h) (fun k next h =>
    let r := k+1
    let A := moment h
    let D := 2 * (h * σ 0 h)
    let E := budget A r * (2*A*r*2^r + 2*σ 1 h)
    let P := max (E+1) (r*D*(σ 1 h+1)/(D-A))
    ((range (P+1)).product (range (E+1))).sup (fun b => next (h*b.1^b.2)))
  ∀ r : ℕ, ∀ w ∈ Icc 2 (ceiling r 1 / 3), Odd w → w.primeFactors.card + 1 = r →
    let X := moment w
    let Y := σ 1 w
    let C := 2 * (w * σ 0 w)
    let G := X + Y
    let D := C - X
    G < C →
    ∀ p ∈ G.primeFactors, Odd p → p < w.minFac →
      p * D < C →
      let H := G - p * Y
      let K := C - p * D
      let c := p * H / ((p - 1) * K)
      let R := p * H % ((p - 1) * K)
      2 ≤ c → 2 * c ≤ p + 1 → p ^ (c - 1) ≤ H → w * p ^ (c - 1) ≤ ceiling r 1 →
      R * p ^ (c - 1) ≠ H

/-- Long least block: a single candidate per deficient cofactor. -/
def H2 : Prop :=
  let moment := fun h : ℕ => ∑ d ∈ h.divisors, d * d.divisors.card
  let budget := fun A : ℕ => Nat.rec (motive := fun _ => ℕ) 1
    (fun j b => max (2*b) ((2 + 2*A*2^j*b)^(j+1)))
  let ceiling := Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => h) (fun k next h =>
    let r := k+1
    let A := moment h
    let D := 2 * (h * σ 0 h)
    let E := budget A r * (2*A*r*2^r + 2*σ 1 h)
    let P := max (E+1) (r*D*(σ 1 h+1)/(D-A))
    ((range (P+1)).product (range (E+1))).sup (fun b => next (h*b.1^b.2)))
  ∀ r : ℕ, ∀ w ∈ Icc 2 (ceiling r 1 / 3), Odd w → w.primeFactors.card + 1 = r →
    let X := moment w
    let Y := σ 1 w
    let C := 2 * (w * σ 0 w)
    let G := X + Y
    let D := C - X
    G < C →
    let p := 2 * ((C - D - 1) / (2 * D)) + 1
    p.Prime → Odd p → p < w.minFac → p ∣ G →
      p * D < C →
      let H := G - p * Y
      let K := C - p * D
      let c := p * H / ((p - 1) * K)
      let R := p * H % ((p - 1) * K)
      2 ≤ c → p + 3 ≤ 2 * c → p ^ (c - 1) ≤ H → w * p ^ (c - 1) ≤ ceiling r 1 →
      R * p ^ (c - 1) ≠ H

lemma moment_mul {b n : ℕ} (hc : b.Coprime n) :
    (∑ d ∈ (b*n).divisors, d * d.divisors.card) =
      (∑ d ∈ b.divisors, d * d.divisors.card) * ∑ d ∈ n.divisors, d * d.divisors.card := by
  have hm := ((isMultiplicative_id.pmul (isMultiplicative_sigma (k := 0))).mul
    isMultiplicative_zeta).map_mul_of_coprime hc
  simpa only [mul_zeta_apply, pmul_apply, ArithmeticFunction.id_apply, sigma_zero_apply] using hm

lemma moment_eq {n : ℕ} (hn : n ≠ 0) (heq : OeisA245212.a n = (σ 1 n : ℤ)) :
    (∑ d ∈ n.divisors, d * d.divisors.card) + σ 1 n = 2 * (n * σ 0 n) := by
  have hm : (∑ d ∈ n.divisors, d * d.divisors.card) =
      n * n.divisors.card + ∑ d ∈ n.properDivisors, d * d.divisors.card := by
    simp only [← Nat.cons_self_properDivisors hn, sum_cons]
  rw [hm, sigma_zero_apply]
  unfold OeisA245212.a at heq
  zify
  linarith only [heq]

lemma peel {n : ℕ} (hn : 1 < n) :
    ∃ b a : ℕ, 0 < b ∧ b < n ∧ 0 < a ∧ n = b * n.minFac ^ a ∧ b.Coprime n.minFac := by
  have h0 : n ≠ 0 := by omega
  have ht := Nat.minFac_prime hn.ne'
  let t := n.minFac
  let a := n.factorization t
  let b := n / t ^ a
  have ha : 0 < a := ht.factorization_pos_of_dvd h0 (Nat.minFac_dvd n)
  have hb : 0 < b := Nat.ordCompl_pos t h0
  have h : n = b * t ^ a := by
    rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self n t).symm
  refine ⟨b, a, hb, ?_, ha, h, (Nat.coprime_ordCompl ht h0).symm⟩
  calc
    b = b * 1 := (mul_one _).symm
    _ < b * t ^ a := Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ ht.one_lt ha.ne') hb
    _ = n := h.symm

lemma block_sums {p : ℕ} (hp : 1 < p) (a : ℕ) :
    ∃ z : ℕ, (0 < a → 0 < z) ∧
      (∑ i ∈ range (a+1), p ^ i * (i+1)) = p ^ a * (a+1) + z ∧
      (∑ i ∈ range (a+1), p ^ i) + (p-1) * z = p ^ a * (a+1) ∧
      (p-1) * (∑ i ∈ range (a+1), p ^ i) + 1 = p * p ^ a := by
  have hd : p - 1 + 1 = p := by omega
  induction a with
  | zero => exact ⟨0, by simp, by simp, by simp, by simpa using hd⟩
  | succ a ih =>
    obtain ⟨z, _, hx, hy, hg⟩ := ih
    refine ⟨p ^ a * (a+1) + z, fun _ => by positivity, ?_, ?_, ?_⟩
    · rw [sum_range_succ, hx, add_comm]
    · rw [sum_range_succ, pow_succ]
      nlinarith only [hy, congrArg (fun t : ℕ => t * p ^ a * (a+1)) hd]
    · rw [sum_range_succ, pow_succ]
      nlinarith only [hg, congrArg (fun t : ℕ => t * p ^ a * p) hd]

lemma block {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    ∃ z : ℕ, 0 < z ∧
      (∑ d ∈ (p ^ a).divisors, d * d.divisors.card) = p ^ a * (a+1) + z ∧
      σ 1 (p ^ a) + (p-1) * z = p ^ a * (a+1) ∧
      (p-1) * σ 1 (p ^ a) + 1 = p * p ^ a := by
  obtain ⟨z, hz, hx, hy, hg⟩ := block_sums hp.one_lt a
  refine ⟨z, hz ha, ?_, ?_, ?_⟩
  · rw [Nat.divisors_prime_pow hp, sum_map]
    simpa only [Function.Embedding.coeFn_mk, ← sigma_zero_apply,
      sigma_zero_apply_prime_pow hp] using hx
  · rw [sigma_one_apply_prime_pow hp, hy]
  · rw [sigma_one_apply_prime_pow hp, hg]

/-- Appending a higher prime block decreases the normalized sum whenever
the weighted moment of its prefix is at most the smaller slope. -/
lemma prefix_gap {p n : ℕ} (hn : 1 < n) (hmin : p < n.minFac)
    (hx : (∑ d ∈ n.divisors, d * d.divisors.card) ≤ (p-1) * σ 1 n) :
    (∑ d ∈ n.divisors, d * d.divisors.card) + σ 1 n < 2 * (n * σ 0 n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨b, a, hb, hbn, ha, hfac, hc⟩ := peel hn
    let t := n.minFac
    have ht : t.Prime := Nat.minFac_prime hn.ne'
    have ht2 := ht.two_le
    have hp : p < t := hmin
    let X := ∑ d ∈ b.divisors, d * d.divisors.card
    let Y := σ 1 b
    let V := σ 1 (t ^ a)
    let L := t ^ a * (a+1)
    have hy : 0 < Y := sigma_pos 1 b hb.ne'
    have hv : 0 < V := sigma_pos 1 _ (pow_ne_zero _ ht.ne_zero)
    obtain ⟨z, hz, hu, hs, _⟩ := block ht ha
    have hs' : V + (t-1)*z = L := hs
    have hct : b.Coprime (t ^ a) := hc.pow_right a
    rw [hfac, moment_mul hct, isMultiplicative_sigma.map_mul_of_coprime hct, hu] at hx
    change X * (L + z) ≤ (p-1) * (Y * V) at hx
    have hxb : X ≤ (p-1)*Y := by
      apply Nat.le_of_mul_le_mul_right _ hv
      exact (Nat.mul_le_mul_left X (show V ≤ L + z by omega)).trans (by
        rw [mul_assoc]; exact hx)
    have hlt : X < (t-1)*Y :=
      hxb.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hy)
    have hprefix : X + Y ≤ 2 * (b * σ 0 b) := by
      by_cases hb1 : b = 1
      · simp [X, Y, hb1]
      have hbd : b ∣ n := ⟨_, hfac⟩
      have hm : n.minFac ≤ b.minFac :=
        Nat.minFac_le_of_dvd (Nat.minFac_prime hb1).two_le ((Nat.minFac_dvd b).trans hbd)
      exact (ih b hbn (by omega) (hmin.trans_le hm) hxb).le
    rw [hfac, moment_mul hct, isMultiplicative_sigma.map_mul_of_coprime hct,
      isMultiplicative_sigma.map_mul_of_coprime hct, hu, sigma_zero_apply_prime_pow ht]
    change X * (L + z) + Y * V < 2 * (b * t ^ a * (σ 0 b * (a+1)))
    calc
      _ < (X+Y)*L := by
        nlinarith only [congrArg (fun u => Y * u) hs', Nat.mul_lt_mul_of_pos_right hlt hz]
      _ ≤ 2 * (b * σ 0 b) * L := Nat.mul_le_mul_right L hprefix
      _ = _ := by dsimp [L]; ring

lemma top_odd {p C D : ℕ} (ho : Odd p) (hl : p*D < C) (hu : C < (p+2)*D) :
    p = 2 * ((C - D - 1) / (2 * D)) + 1 := by
  obtain ⟨a, ha⟩ := ho
  have hlo : a * (2*D) + D < C := by rw [ha] at hl; nlinarith only [hl]
  have hup : C < (a+1) * (2*D) + D := by rw [ha] at hu; nlinarith only [hu]
  have hf : (C - D - 1) / (2*D) = a := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hf, ha]

set_option maxHeartbeats 600000 in
/-- Exact quotient and remainder certificates. All subtractions in the
selected branch have been justified by strict inequalities. -/
lemma selector {p c X Y C P S z : ℕ} (hp : 3 ≤ p) (ho : Odd p)
    (hP : 0 < P) (hdvd : p ∣ P) (hc : 2 ≤ c) (hprice : c + 1 < p*P)
    (hz : 0 < z) (hs : 0 < S) (hu : S + (p-1)*z = P*c)
    (hg : (p-1)*S + 1 = p*P)
    (hcut : X ≤ (p-1)*Y → X + Y < C)
    (heq : X*(P*c+z) + Y*S = C*(P*c)) :
    let G := X + Y
    let D := C - X
    let H := G - p * Y
    let K := C - p * D
    G < C ∧ p * D < C ∧ p ∣ G ∧ P ≤ H ∧
    p*H / ((p-1)*K) = c ∧ p*H % ((p-1)*K) * P = H ∧
    (p + 3 ≤ 2*c → p = 2 * ((C - D - 1) / (2 * D)) + 1) := by
  let d := p - 1
  let L := P*c
  have hd : p = d+1 := by omega
  have hl : 0 < L := by dsimp [L]; positivity
  have hb : X*z + (X+Y)*L = C*L + d*Y*z := by
    dsimp [L, d]
    nlinarith only [heq, congrArg (fun t => Y*t) hu]
  have hx : d*Y < X := by
    by_contra! hn
    have hlt := Nat.mul_lt_mul_of_pos_right (hcut hn) hl
    nlinarith only [hb, hlt, Nat.mul_le_mul_right z hn]
  have hgc : X+Y < C := by
    apply Nat.lt_of_mul_lt_mul_right (a := L)
    nlinarith only [hb, Nat.mul_lt_mul_of_pos_right hx hz]
  let E := C - (X+Y)
  let H := X + Y - p*Y
  let D := C - X
  let K := C - p*D
  have hpY : p*Y = d*Y+Y := by rw [hd]; ring
  have hH : X = d*Y + H := by omega
  have hH0 : 0 < H := by omega
  have hE : C = X+Y+E := by omega
  have hD : D = Y+E := by omega
  have hdiff : E*L = H*z := by
    nlinarith only [hb, congrArg (fun t => t*L) hE, congrArg (fun t => t*z) hH]
  have hloc : S + d*z = L := hu
  have hgt : d*E < H := by
    apply Nat.lt_of_mul_lt_mul_right (a := L)
    nlinarith only [congrArg (fun t => d*t) hdiff, congrArg (fun t => H*t) hloc,
      Nat.mul_pos hH0 hs]
  have hpd : p*D = d*Y + Y + d*E + E := by rw [hD, hd]; ring
  have hpc : p*D < C := by omega
  have hK : H = K + d*E := by omega
  have hterm : S*H = P*c*K := by
    change S*H = L*K
    nlinarith only [congrArg (fun t => d*t) hdiff, congrArg (fun t => H*t) hloc,
      congrArg (fun t => L*t) hK]
  have hpow : p*P*H = P*(c*(d*K)) + H := by
    have hgeom : d*S+1 = p*P := hg
    nlinarith only [congrArg (fun t => t*H) hgeom, congrArg (fun t => d*t) hterm]
  have hstrict : c*(d*K) < p*H := by
    apply Nat.lt_of_mul_lt_mul_left (a := P)
    nlinarith only [hpow, hH0]
  let k := p*H - c*(d*K)
  have hk : 0 < k := Nat.sub_pos_of_lt hstrict
  have hdiv : p*H = c*(d*K) + k := by omega
  have hPk : P*k = H := by
    nlinarith only [hpow, congrArg (fun t => P*t) hdiv]
  have hsmall : k < d*K := by
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    nlinarith only [Nat.mul_lt_mul_of_pos_right hprice hk, hdiv,
      congrArg (fun t => p*t) hPk]
  have hquot : p*H / (d*K) = c :=
    Nat.div_eq_of_lt_le (by omega) (by nlinarith only [hdiv, hsmall])
  have hrem : p*H % (d*K) = k := by
    have hm := Nat.mod_add_div (p*H) (d*K)
    rw [hquot] at hm
    nlinarith only [hm, hdiv]
  have hpH : p ∣ H := by
    rw [← hPk]
    exact dvd_mul_of_dvd_left hdvd k
  have hpG : p ∣ X+Y := by
    have ht : X+Y = H+p*Y := by omega
    rw [ht]
    exact dvd_add hpH (dvd_mul_right p Y)
  refine ⟨hgc, hpc, hpG, ?_, hquot, ?_, ?_⟩
  · change P ≤ H
    nlinarith only [Nat.mul_le_mul_left P (show 1 ≤ k by omega), hPk]
  · change p*H % (d*K) * P = H
    rw [hrem, mul_comm, hPk]
  · intro hh
    apply top_odd ho hpc
    have hcoeff : p*d + 2*p ≤ 2*c*d := by
      nlinarith only [Nat.mul_le_mul_right d hh, hd, hp]
    have hbound : K < 2*D := by
      apply Nat.lt_of_mul_lt_mul_left (a := p*d)
      nlinarith only [Nat.mul_le_mul_right K hcoeff, hdiv, hk,
        congrArg (fun t => p*t) hK, Nat.mul_le_mul_left (p*d) (show E ≤ D by omega)]
    change C < (p+2)*D
    have htotal : C = p*D + K := by omega
    nlinarith only [hbound, htotal]

lemma price {p : ℕ} (hp : 3 ≤ p) (e : ℕ) : e + 1 + 1 < p * p ^ e := by
  induction e with
  | zero => rw [pow_zero, mul_one]; omega
  | succ e ih =>
    rw [pow_succ]
    nlinarith only [Nat.mul_le_mul_left (p*p^e) hp, ih, Nat.zero_le e]

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H1_R2.H2 := by
  intro short long
  unfold OMA.R_OeisA245212_conjecture_R1_H1_R2.H2
  dsimp only
  intro r n hn hr ho hpp hsol
  obtain ⟨hn2, hbound⟩ := mem_Icc.mp hn
  have hn1 : 1 < n := hn2
  obtain ⟨w, e, hw0, _, he, hfac, hcop⟩ := peel hn1
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1.ne'
  have hpo : Odd p := ho.of_dvd_nat (Nat.minFac_dvd n)
  have hp3 : 3 ≤ p := by
    obtain ⟨a, ha⟩ := hpo
    have := hp.two_le
    omega
  have hwd : w ∣ n := ⟨_, hfac⟩
  have hwo := ho.of_dvd_nat hwd
  have hw1 : 1 < w := by
    by_contra! hl
    have hweq : w = 1 := by omega
    exact hpp ⟨p, e, hp.prime, he, by simpa only [hweq, one_mul] using hfac.symm⟩
  have hnot : ¬p ∣ w := hp.coprime_iff_not_dvd.mp hcop.symm
  have hmin : p < w.minFac := by
    have hge : p ≤ w.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime hw1.ne').two_le ((Nat.minFac_dvd w).trans hwd)
    exact hge.lt_of_ne (fun h => hnot (h.symm ▸ Nat.minFac_dvd w))
  have hwr : w.primeFactors.card + 1 = r := by
    have hnm : p ∉ w.primeFactors := fun h => hnot (Nat.dvd_of_mem_primeFactors h)
    rw [hfac, Nat.primeFactors_mul hw0.ne' (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow he.ne' hp, union_singleton, card_insert_of_notMem hnm] at hr
    exact hr
  have hwp := (show w * p ^ e = n from hfac.symm).le.trans hbound
  have hP : 0 < p ^ e := pow_pos hp.pos _
  have hdvd : p ∣ p ^ e := dvd_pow_self _ he.ne'
  have h3 := hp3.trans (Nat.le_of_dvd hP hdvd)
  have hwB := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    ((Nat.mul_le_mul_left w h3).trans hwp)
  have hwi := mem_Icc.mpr (And.intro (show 2 ≤ w from hw1) hwB)
  let X := ∑ d ∈ w.divisors, d * d.divisors.card
  let Y := σ 1 w
  let C := 2 * (w * σ 0 w)
  have hc : w.Coprime (p ^ e) := hcop.pow_right e
  obtain ⟨z, hz, hu, hs, hg⟩ := block hp he
  have heq : X * (p^e * (e+1) + z) + Y * σ 1 (p^e) = C * (p^e * (e+1)) := by
    have h := moment_eq (show n ≠ 0 by omega) hsol
    rw [hfac, moment_mul hc, isMultiplicative_sigma.map_mul_of_coprime hc,
      isMultiplicative_sigma.map_mul_of_coprime hc, hu, sigma_zero_apply_prime_pow hp] at h
    exact h.trans (by dsimp [C, p]; ring)
  have ht := selector hp3 hpo hP hdvd (by omega : 2 ≤ e+1) (price hp3 e) hz
    (sigma_pos 1 _ hP.ne') hs hg (prefix_gap hw1 hmin) heq
  obtain ⟨hgc, hpc, hpg, hpow, hlen, hrem, hlong⟩ := ht
  by_cases sh : 2*(e+1) ≤ p+1
  · have hmem : p ∈ (X+Y).primeFactors :=
      hp.mem_primeFactors hpg (by have hy : 0 < Y := sigma_pos 1 _ hw0.ne'; omega)
    have test := short r w hwi hwo hwr hgc p hmem hpo hmin hpc
    dsimp only at test
    rw [hlen] at test
    exact test (by omega) sh hpow hwp hrem
  · have lg : p+3 ≤ 2*(e+1) := by obtain ⟨b, hb⟩ := hpo; omega
    have test := long r w hwi hwo hwr hgc
    dsimp only at test
    rw [← hlong lg] at test
    specialize test hp hpo hmin hpg hpc
    rw [hlen] at test
    exact test (by omega) lg hpow hwp hrem

end OMA.R_OeisA245212_conjecture_R1_H1_R2_H2_R1
