import OMAReductions.R_oeis_a066023_R3
import Mathlib

-- The arithmetic certificates come from the Forge's Gemini/LM tandem.
-- The primitive-height argument is adapted from Wesley Fei's merged R4.

namespace LittleMimir.ReductionDesign



theorem denominator_ge_twenty_nine {u m : ℕ} (hu : 1 < u) (h7 : ¬ 7 ∣ u)
    (hU : (u:ℤ) ∣ (m:ℤ)^6-m^5+m^4-m^3+m^2-m+1) : 29 ≤ u := by
  by_contra! h
  obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
  have hp29 : p < 29 := (Nat.le_of_dvd (by omega : 0 < u) hpu).trans_lt h
  have hp7 : p ≠ 7 := by rintro rfl; exact h7 hpu
  have hall : ∀ p : Fin 29, p.val.Prime → p.val ≠ 7 → ∀ a : Fin p.val,
      ¬ (p.val:ℤ) ∣ (a.val:ℤ)^6-a.val^5+a.val^4-a.val^3+a.val^2-a.val+1 := by
    decide +kernel
  have hdiv : (p:ℤ) ∣ (m:ℤ)^6-m^5+m^4-m^3+m^2-m+1 :=
    (show (p:ℤ) ∣ (u:ℤ) by exact_mod_cast hpu).trans hU
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdiv
  have hpMod := ZMod.natCast_mod m p
  have hremainder : (p:ℤ) ∣ ((m%p:ℕ):ℤ)^6-
      ((m%p:ℕ):ℤ)^5+((m%p:ℕ):ℤ)^4-((m%p:ℕ):ℤ)^3+
      ((m%p:ℕ):ℤ)^2-((m%p:ℕ):ℤ)+1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
    push_cast at hz ⊢
    simpa only [hpMod] using hz
  exact hall ⟨p,hp29⟩ hp hp7 ⟨m%p,Nat.mod_lt _ hp.pos⟩ hremainder



theorem at_least_two_primes_of_greater_than_bound
    {F d bound : ℕ} (hdvd : d ∣ F) (hbound : 1 ≤ bound) (hlarge : bound < d)
    (hsmall : ∀ p e : ℕ, p.Prime → p^e ∣ F → p^e ≤ bound) :
    2 ≤ d.primeFactors.card := by
  have hd0 : d ≠ 0 := by omega
  have hf := Nat.prod_primeFactors_pow_factorization hd0
  by_contra! h
  have hcases : d.primeFactors.card = 0 ∨ d.primeFactors.card = 1 := by omega
  rcases hcases with h0 | h1
  · rw [Finset.card_eq_zero.mp h0,Finset.prod_empty] at hf
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors
      (show p ∈ d.primeFactors by simp [hp])
    rw [hp,Finset.prod_singleton] at hf
    have hpow : p^d.factorization p ∣ F := (dvd_of_eq hf.symm).trans hdvd
    have hle := hsmall p _ hpP hpow
    rw [←hf] at hle
    exact (not_le_of_gt hlarge) hle


end LittleMimir.ReductionDesign

open scoped BigOperators

namespace LittleMimir

private theorem cross_bound  {n a l c : ℤ} (hn : 2 ≤ n) (hl : 0 < l)
    (hla : l < a) (hc : 0 < c) (hca : c * a ≤ n - 1) :
    2*c*a*l*n^2+c*l^2 ≤ l*(n-1)*(2*n^2+1) := by
  have hl0 : 0 ≤ l := hl.le
  have hc0 : 0 ≤ c := hc.le
  have hs : 0 ≤ 2 * n^2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hca hl0) hs
  have hsq := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hla.le hc0).trans hca) hl0
  nlinarith only [hmul, hsq]

private theorem no_labels45  {n a l c : ℤ} (hn : 2 ≤ n) (hl : 0 < l)
    (hla : l < a) (han : a < n) (hc : 0 < c)
    (he : c*(a*n^2+l)^2 = a*(n-1)*n^4+l*n^4+a*(n-1)*(n^2+1)) : False := by
  have ha : 0 < a := hl.trans hla
  have hn0 : 0 ≤ n := by omega
  have hn1 : 0 ≤ n - 1 := by omega
  have hs : 0 < n^4 := by positivity
  have hsmall : (n-1)*(2*n^2+1) < n^4 := by
    nlinarith only [sq_nonneg (n*(n-1)), mul_nonneg hn0 hn1]
  have hrightpos : 0 ≤ a*(n-1)*(n^2+1) := by positivity
  have hleftpos₁ : 0 ≤ 2*c*a*l*n^2 := by positivity
  have hleftpos₂ : 0 ≤ c*l^2 := by positivity
  by_cases hca : c*a ≤ n-1
  · have hcross := cross_bound hn hl hla hc hca
    have hmain := mul_le_mul_of_nonneg_right hca (show 0 ≤ a*n^4 by positivity)
    have ht := mul_lt_mul_of_pos_left hsmall hl
    nlinarith only [hcross, hmain, ht, he, hrightpos]
  · have hca' : n ≤ c*a := by omega
    have hmain := mul_le_mul_of_nonneg_right hca' (show 0 ≤ a*n^4 by positivity)
    have ha_gap : 1 ≤ a-l := by omega
    have hgap := mul_le_mul_of_nonneg_right ha_gap hs.le
    have hright_lt : a*(n-1)*(n^2+1) < n^4 := by
      have nmpos : 0 < n := by omega
      have h1 : 0 ≤ n^2+1 := by positivity
      have hbound := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right han.le hn1) h1
      have hpos : 0 < n^2-n+1 := by nlinarith only [mul_nonneg hn0 hn1]
      have hnpr := mul_pos nmpos hpos
      nlinarith only [hbound, hnpr]
    nlinarith only [hmain, hgap, hright_lt, he, hleftpos₁, hleftpos₂]

private theorem labels56_identity  {n a l c : ℤ} (hn : 2 ≤ n) (hl : 0 < l)
    (hla : l < a) (han : a < n) (hc : 0 < c)
    (he : c*(a*n^2+l)^2 = l*(n^5-n^4+n^3-n^2+n-1)-a*n) :
    c*a^2 = l*(n-1) := by
  have ha : 0 < a := hl.trans hla
  have hn0 : 0 ≤ n := by omega
  have hn1 : 0 ≤ n - 1 := by omega
  have hcn : 0 ≤ c := hc.le
  have hn4 : 0 < n^4 := by positivity
  have hn3 : 0 ≤ n^3 := by positivity
  have hA : a ≤ n-1 := by omega
  have hL : l ≤ n-2 := by omega
  have hR : l*(n^3-n^2+n-1)-a*n < n^4 := by
    have hpoly : n^3-n^2+n-1 ≤ n^3 := by nlinarith only [mul_nonneg hn0 hn1, hn1]
    have hfirst := mul_le_mul_of_nonneg_left hpoly hl.le
    have hsecond := mul_le_mul_of_nonneg_right hL hn3
    have ha_n := mul_pos ha (show 0 < n by omega)
    nlinarith only [hfirst, hsecond, ha_n, hn3]
  have hx1 : 0 ≤ 2*c*a*l*n^2 := by positivity
  have hx2 : 0 ≤ c*l^2 := by positivity
  have hK : c*a^2 ≤ l*(n-1) := by
    by_contra! h
    have hK1 : 1 ≤ c*a^2 - l*(n-1) := by omega
    have hmul := mul_le_mul_of_nonneg_right hK1 hn4.le
    nlinarith only [hmul, hR, he, hx1, hx2]
  have hca : c*a ≤ n-1 := by
    have hK1 : (c*a)*a ≤ (n-1)*a := by
      have ht := mul_le_mul_of_nonneg_right hla.le hn1
      nlinarith only [ht, hK]
    exact le_of_mul_le_mul_right hK1 ha
  by_contra hne
  have hK1 : (c*a^2 - l*(n-1)) ≤ -1 := by omega
  have hmul := mul_le_mul_of_nonneg_right hK1 hn4.le
  have hcross := cross_bound hn hl hla hc hca
  have hres : l*(n^3-n^2)+a*n < n^4 := by
    have hps : 0 ≤ n^3-n^2 := by nlinarith only [mul_nonneg (show 0 ≤ n^2 by positivity) hn1]
    have hR1 := mul_le_mul_of_nonneg_right hL hps
    have hR2 := mul_le_mul_of_nonneg_right hA hn0
    have hpos : 0 < 3*n^2-3*n+1 := by nlinarith only [mul_nonneg hn0 hn1]
    have hnpr := mul_pos (show 0 < n by omega) hpos
    nlinarith only [hR1, hR2, hnpr]
  nlinarith only [hmul, he, hcross, hres]

private theorem no_labels56  {n a l c q : ℤ} (hn : 2 ≤ n) (hl : 0 < l)
    (hla : l < a) (han : a < n) (hc : 0 < c)
    (he : c*(a*n^2+l)^2 = l*(n^5-n^4+n^3-n^2+n-1)-a*n)
    (hfac : (a*n^2+l)*q = n^6-n^5+n^4-n^3+n^2-n+1) : False := by
  have hid := labels56_identity hn hl hla han hc he
  have ha : 0 < a := hl.trans hla
  have hca : c*a ≤ n-1 := by
    have hfirst := mul_le_mul_of_nonneg_right hla.le (show 0 ≤ n-1 by omega)
    have hmul : (c*a)*a ≤ (n-1)*a := by nlinarith only [hfirst, hid]
    exact le_of_mul_le_mul_right hmul ha
  have hcl : c*l < n-1 :=
    (mul_lt_mul_of_pos_left hla hc).trans_le hca
  have hp : 0 < c*l+1 := by positivity
  have he₁ : n ∣ (l*q-1) := by
    refine ⟨n^5-n^4+n^3-n^2+n-1-a*n*q, ?_⟩
    linear_combination hfac
  have he₂ : n ∣ l*(c*l+1) := by
    refine ⟨l*(n^4-n^3+n^2-n+1)-a-c*(a^2*n^3+2*a*l*n), ?_⟩
    linear_combination he
  have he₃ : n ∣ c*l+1 := by
    have hprod := dvd_mul_of_dvd_left he₂ q
    have hsubprod := dvd_mul_of_dvd_left he₁ (c*l+1)
    have heq : l*(c*l+1)*q-(l*q-1)*(c*l+1) = c*l+1 := by ring
    rw [← heq]
    exact dvd_sub hprod hsubprod
  have hsize := Int.le_of_dvd hp he₃
  omega

private theorem no_exceptional_pair :
    let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
    ∀ {n t d q : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) (hd : 0 < d) (hq : 0 < q)
    (hfac : d*q = cyclotomic14 n) (h5 : q ∣ n^2*t-n+1)
    (hother : d ∣ n^3-n^2+n-1+t ∨ d ∣ n*t-1),
      False := by
  let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
  change ∀ {n t d q : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
      (htmax : t ≤ n^2-n) (hd : 0 < d) (hq : 0 < q)
      (hfac : d*q = cyclotomic14 n) (h5 : q ∣ n^2*t-n+1)
      (hother : d ∣ n^3-n^2+n-1+t ∨ d ∣ n*t-1),
        False
  intro n t d q hn ht htmax hd hq hfac h5 hother
  let F := cyclotomic14 n
  let G := n^4-n^3+n^2-n+1
  let J := n^5-n^4+n^3-n^2+n-1
  have hfac' : q ∣ F := ⟨d, by simpa [mul_comm] using hfac.symm⟩
  have hsplit : F = (n^2*t-n+1) + n^2*(G-t) := by dsimp [F,G,cyclotomic14]; ring
  have hN : q ∣ n^2*(G-t) := (dvd_add_right h5).mp (hsplit ▸ hfac')
  have hinv : q ∣ n^2*J^2-1 := by
    have hE : n^2*J^2-1 = F*(F-2) := by dsimp [F, J, cyclotomic14]; ring
    rw [hE]
    exact dvd_mul_of_dvd_left hfac' _
  have hG : q ∣ G-t := by
    have hprod := dvd_mul_of_dvd_left hN (J^2)
    have hminus := dvd_mul_of_dvd_left hinv (G-t)
    have hex : n^2*(G-t)*J^2-(n^2*J^2-1)*(G-t) = G-t := by ring
    rw [← hex]
    exact dvd_sub hprod hminus
  obtain ⟨l, hl⟩ := h5
  obtain ⟨a, ha⟩ := hG
  have hn0 : 0 ≤ n := by omega
  have hnsq : n ≤ n^2 := by nlinarith only [mul_nonneg hn0 (show 0 ≤ n-1 by omega)]
  have hlpos : 0 < l := by
    have hpos : 0 < n^2*t-n+1 := by
      have hh := mul_le_mul_of_nonneg_left (by omega : 1 ≤ t) (sq_nonneg n)
      nlinarith only [hh, hnsq]
    by_contra! hl'
    have hneg := mul_nonpos_of_nonneg_of_nonpos hq.le hl'
    linarith only [hpos, hneg, hl]
  have hla : l < a := by
    have hGap : 0 < (G-t)-(n^2*t-n+1) := by
      have hh := mul_nonneg (show 0 ≤ n^2+1 by positivity) (show 0 ≤ n^2-n-t by omega)
      dsimp [G]
      nlinarith only [hh, hn]
    have hh : q*l<q*a := by linarith only [hGap, hl, ha]
    exact lt_of_mul_lt_mul_left hh hq.le
  have hrel : d = a*n^2+l := by
    apply mul_left_cancel₀ hq.ne'
    have he : q*d = F := by simpa [mul_comm] using hfac
    linear_combination he + hsplit + hl + n^2*ha
  have h4lt : n^3-n^2+n-1+t < n^3 := by omega
  have h6lt : n*t-1 < n^3 := by
    have hh := mul_le_mul_of_nonneg_left htmax hn0
    nlinarith only [hh, sq_nonneg n]
  have h4pos : 0 < n^3-n^2+n-1+t := by
    have hh := mul_nonneg (sq_nonneg n) (show 0 ≤ n-1 by omega)
    nlinarith only [hh, hn, ht]
  have h6pos : 0 < n*t-1 := by
    have hh := mul_le_mul_of_nonneg_left (show 2 ≤ t by omega) hn0
    nlinarith only [hh, hn]
  have hdlt : d < n^3 := hother.elim
    (fun hh => (Int.le_of_dvd h4pos hh).trans_lt h4lt)
    (fun hh => (Int.le_of_dvd h6pos hh).trans_lt h6lt)
  have han : a < n := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg n)
    nlinarith only [hh, hdlt, hrel, hlpos]
  rcases hother with ho | ho <;> obtain ⟨c, hce⟩ := ho
  · have hc : 0 < c := by
      by_contra! h
      have hneg := mul_nonpos_of_nonneg_of_nonpos hd.le h
      linarith only [hneg, h4pos, hce]
    apply no_labels45 hn hlpos hla han hc
    dsimp [G, cyclotomic14] at ha hfac
    linear_combination (n^4 - c*d - c*(a*n^2+l))*hrel - d*hce - d*ha - a*hfac
  · have hc : 0 < c := by
      by_contra! h
      have hneg := mul_nonpos_of_nonneg_of_nonpos hd.le h
      linarith only [hneg, h6pos, hce]
    refine no_labels56 (q := q) hn hlpos hla han hc ?_ ?_
    · dsimp [G, cyclotomic14] at ha hfac
      linear_combination (n^5-n^4+n^3-n^2+n-1-c*d-c*(a*n^2+l))*hrel - d*hce - n*d*ha - n*a*hfac
    · dsimp [cyclotomic14] at hfac
      linear_combination hfac - q*hrel

private theorem label_pos :
    let label (n t : ℤ) (i : Fin 7) : ℤ :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1
    ∀ {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) (i : Fin 7),
      0 < label n t i := by
  let label (n t : ℤ) (i : Fin 7) : ℤ :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  change ∀ {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
      (htmax : t ≤ n^2-n) (i : Fin 7),
        0 < label n t i
  intro n t hn ht htmax i
  have h0 : 0 ≤ n := by omega
  have h1 : 2 ≤ t := by omega
  have h2 := mul_nonneg (sq_nonneg n) (show 0 ≤ n-1 by omega)
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg n)
  have h4 := mul_le_mul_of_nonneg_left h1 h0
  have h5 := mul_nonneg h0 (show 0 ≤ n-1 by omega)
  fin_cases i <;> norm_num [label] <;> nlinarith only [hn, ht, htmax, h1, h2, h3, h4, h5]

private theorem label_low :
    let label (n t : ℤ) (i : Fin 7) : ℤ :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1
    ∀ {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) {i : Fin 7} (hi : i.val < 4),
      label n t i ≤ n^2-1 := by
  let label (n t : ℤ) (i : Fin 7) : ℤ :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  change ∀ {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
      (htmax : t ≤ n^2-n) {i : Fin 7} (hi : i.val < 4),
        label n t i ≤ n^2-1
  intro n t hn ht htmax i hi
  fin_cases i <;> norm_num [label] at * <;> omega

private theorem label_upper :
    let label (n t : ℤ) (i : Fin 7) : ℤ :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1
    ∀ {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) (i : Fin 7),
      label n t i ≤ n^4-n^3-n+1 := by
  let label (n t : ℤ) (i : Fin 7) : ℤ :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  change ∀ {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
      (htmax : t ≤ n^2-n) (i : Fin 7),
        label n t i ≤ n^4-n^3-n+1
  intro n t hn ht htmax i
  have h0 : 0 ≤ n := by omega
  have h1 : 0 ≤ n^3-1 := by
    have hpos : 1 ≤ n^3 := one_le_pow₀ (by omega) (n := 3)
    omega
  have hB : n^3-1 ≤ n^4-n^3-n+1 := by
    nlinarith only [mul_nonneg (show 0 ≤ n-2 by omega) h1]
  have hsmall : n^2-1 ≤ n^3-1 := by
    nlinarith only [mul_nonneg (sq_nonneg n) (show 0 ≤ n-1 by omega)]
  by_cases hi : i.val < 4
  · exact (label_low hn ht htmax hi).trans (hsmall.trans hB)
  have h4 : n^3-n^2+n-1+t ≤ n^3-1 := by omega
  have h5 : n^2*t-n+1 ≤ n^4-n^3-n+1 := by
    nlinarith only [mul_le_mul_of_nonneg_left htmax (sq_nonneg n)]
  have h6 : n*t-1 ≤ n^3-1 := by
    nlinarith only [mul_le_mul_of_nonneg_left htmax h0, sq_nonneg n]
  fin_cases i <;> norm_num at hi
  · simpa only [label] using h4.trans hB
  · simpa only [label] using h5
  · simpa only [label] using h6.trans hB

private theorem low_pair :
    let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
    let label (n t : ℤ) (i : Fin 7) : ℤ :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1
    ∀ {n t d q : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) (hd : 0 < d) (hq : 0 < q)
    (hfac : d*q = cyclotomic14 n) {i j : Fin 7} (hi : i.val < 4)
    (hD : d ∣ label n t i) (hQ : q ∣ label n t j),
      False := by
  let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
  let label (n t : ℤ) (i : Fin 7) : ℤ :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  change ∀ {n t d q : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
      (htmax : t ≤ n^2-n) (hd : 0 < d) (hq : 0 < q)
      (hfac : d*q = cyclotomic14 n) {i j : Fin 7} (hi : i.val < 4)
      (hD : d ∣ label n t i) (hQ : q ∣ label n t j),
        False
  intro n t d q hn ht htmax hd hq hfac i j hi hD hQ
  have hld := (Int.le_of_dvd (label_pos hn ht htmax i) hD).trans (label_low hn ht htmax hi)
  have hlq := (Int.le_of_dvd (label_pos hn ht htmax j) hQ).trans (label_upper hn ht htmax j)
  have hP := mul_le_mul hld hlq hq.le (hd.le.trans hld)
  have hn0 : 0 ≤ n := by omega
  have hn1 : 0 ≤ n-1 := by omega
  have hn2 : n ≤ n^3 := by
    have hSq : 1 ≤ n^2 := one_le_pow₀ (by omega) (n := 2)
    nlinarith only [mul_le_mul_of_nonneg_left hSq hn0]
  have hMore : 2*(n-1) < n^3*(2*n-1) := by
    have hMon := mul_le_mul_of_nonneg_right hn2 (show 0 ≤ 2*n-1 by omega)
    have hDec := mul_nonneg hn1 hn1
    nlinarith only [hMon, hDec, hn]
  dsimp [cyclotomic14] at hfac
  nlinarith only [hP, hfac, hMore]

private theorem labels46 :
    let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
    let label (n t : ℤ) (i : Fin 7) : ℤ :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1
    ∀ {n t d q : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) (_hd : 0 < d) (hq : 0 < q)
    (hfac : d*q = cyclotomic14 n) (h4 : d ∣ label n t 4)
    (h6 : q ∣ label n t 6),
      False := by
  let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
  let label (n t : ℤ) (i : Fin 7) : ℤ :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  change ∀ {n t d q : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
      (htmax : t ≤ n^2-n) (_hd : 0 < d) (hq : 0 < q)
      (hfac : d*q = cyclotomic14 n) (h4 : d ∣ label n t 4)
      (h6 : q ∣ label n t 6),
        False
  intro n t d q hn ht htmax _hd hq hfac h4 h6
  have hD := Int.le_of_dvd (label_pos hn ht htmax 4) h4
  have hQ := Int.le_of_dvd (label_pos hn ht htmax 6) h6
  norm_num [label] at hD hQ
  have hDmax : d ≤ n^3 := by omega
  have hQmax : q ≤ n^3-n^2 := by
    have hMul := mul_le_mul_of_nonneg_left htmax (show 0 ≤ n by omega)
    nlinarith only [hQ, hMul]
  have hPu := mul_le_mul hDmax hQmax hq.le (by positivity)
  have hPd : 0 < n^4-n^3+n^2-n+1 := by
    have h1 := mul_nonneg (show 0 ≤ n^3 by positivity) (show 0 ≤ n-1 by omega)
    have h2 := mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-1 by omega)
    nlinarith only [h1, h2]
  dsimp [cyclotomic14] at hfac
  nlinarith only [hPu, hPd, hfac]

private theorem no_two_label_cover :
    let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
    let label (n t : ℤ) (i : Fin 7) : ℤ :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1
    ∀ {n t d q : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) (hd : 0 < d) (hq : 0 < q)
    (hfac : d*q = cyclotomic14 n) {i j : Fin 7} (hij : i ≠ j)
    (hD : d ∣ label n t i) (hQ : q ∣ label n t j),
      False := by
  let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
  let label (n t : ℤ) (i : Fin 7) : ℤ :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  change ∀ {n t d q : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
      (htmax : t ≤ n^2-n) (hd : 0 < d) (hq : 0 < q)
      (hfac : d*q = cyclotomic14 n) {i j : Fin 7} (hij : i ≠ j)
      (hD : d ∣ label n t i) (hQ : q ∣ label n t j),
        False
  intro n t d q hn ht htmax hd hq hfac i j hij hD hQ
  have hswap : q*d = cyclotomic14 n := by simpa [mul_comm] using hfac
  by_cases hi : i.val < 4
  · exact low_pair hn ht htmax hd hq hfac hi hD hQ
  by_cases hj : j.val < 4
  · exact low_pair hn ht htmax hq hd hswap hj hQ hD
  have hI : i = 4 ∨ i = 5 ∨ i = 6 := by omega
  have hJ : j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hI with rfl | rfl | rfl <;> rcases hJ with rfl | rfl | rfl
  · exact hij rfl
  · exact no_exceptional_pair hn ht htmax hd hq hfac hQ (Or.inl hD)
  · exact labels46 hn ht htmax hd hq hfac hD hQ
  · exact no_exceptional_pair hn ht htmax hq hd hswap hD (Or.inl hQ)
  · exact hij rfl
  · exact no_exceptional_pair hn ht htmax hq hd hswap hD (Or.inr hQ)
  · exact labels46 hn ht htmax hq hd hswap hQ hD
  · exact no_exceptional_pair hn ht htmax hd hq hfac hQ (Or.inr hD)
  · exact hij rfl

private theorem three_labels :
    let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
    let label (n t : ℤ) (i : Fin 7) : ℤ :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1
    ∀ {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t) (htmax : t ≤ n^2-n)
    (q : Fin 7 → ℤ) (hq : ∀ i, 0 < q i) (hdvd : ∀ i, q i ∣ label n t i)
    (hfac : (∏ i, q i) = cyclotomic14 n),
      3 ≤ (Finset.univ.filter fun i => q i ≠ 1).card := by
  let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
  let label (n t : ℤ) (i : Fin 7) : ℤ :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  change ∀ {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t) (htmax : t ≤ n^2-n)
      (q : Fin 7 → ℤ) (hq : ∀ i, 0 < q i) (hdvd : ∀ i, q i ∣ label n t i)
      (hfac : (∏ i, q i) = cyclotomic14 n),
        3 ≤ (Finset.univ.filter fun i => q i ≠ 1).card
  intro n t hn ht htmax q hq hdvd hfac
  let S := Finset.univ.filter fun i => q i ≠ 1
  change 3 ≤ S.card
  have hprod : (∏ i ∈ S, q i) = cyclotomic14 n := by
    dsimp [S]
    rwa [Finset.prod_filter_ne_one]
  by_contra! h
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have he := Finset.card_eq_zero.mp h0
    rw [he, Finset.prod_empty] at hprod
    exact no_two_label_cover (d := 1) (q := 1) hn ht htmax (by decide) (by decide)
      (by simpa only [one_mul, mul_one] using hprod) (show (0 : Fin 7) ≠ 1 by decide) (one_dvd _) (one_dvd _)
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    rw [hi, Finset.prod_singleton] at hprod
    obtain ⟨j, hj⟩ : ∃ j : Fin 7, i ≠ j := by
      by_cases he : i = 0
      · exact ⟨1, by rw [he]; decide⟩
      · exact ⟨0, he⟩
    exact no_two_label_cover (j := j) (q := 1) hn ht htmax (hq i) (by decide)
      (by simpa only [one_mul, mul_one] using hprod) hj (hdvd i) (one_dvd _)
  · obtain ⟨i,j,hij,hS⟩ := Finset.card_eq_two.mp h2
    rw [hS, Finset.prod_insert (by simpa using hij), Finset.prod_singleton] at hprod
    exact no_two_label_cover hn ht htmax (hq i) (hq j) hprod hij (hdvd i) (hdvd j)

private theorem label_at_most_second :
    let label (n t : ℤ) (i : Fin 7) : ℤ :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1
    ∀ {n t : ℤ} (hn : 2 ≤ n) {i : Fin 7}
    (hi : i.val < 3),
      label n t i ≤ t+n-1 := by
  let label (n t : ℤ) (i : Fin 7) : ℤ :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  change ∀ {n t : ℤ} (hn : 2 ≤ n) {i : Fin 7}
      (hi : i.val < 3),
        label n t i ≤ t+n-1
  intro n t hn i hi
  fin_cases i <;> norm_num at hi
  · change t ≤ t+n-1
    omega
  · change t-1 ≤ t+n-1
    omega
  · exact le_rfl

private theorem three_low_product_lt :
    let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
    let label (n t : ℤ) (i : Fin 7) : ℤ :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1
    ∀ {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) {i j k : Fin 7} (hij : i.val < j.val)
    (hjk : j.val < k.val) (hk : k.val < 4),
      label n t i * label n t j * label n t k < cyclotomic14 n := by
  let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
  let label (n t : ℤ) (i : Fin 7) : ℤ :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  change ∀ {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
      (htmax : t ≤ n^2-n) {i j k : Fin 7} (hij : i.val < j.val)
      (hjk : j.val < k.val) (hk : k.val < 4),
        label n t i * label n t j * label n t k < cyclotomic14 n
  intro n t hn ht htmax i j k hij hjk hk
  have hn0 : 0 ≤ n := by omega
  have hn1 : 0 ≤ n-1 := by omega
  have hn2 : 0 ≤ n-2 := by omega
  by_cases h3 : k = 3
  · subst k
    have hik : i.val < 3 := by omega
    have hjk' : j.val < 3 := by omega
    have hi := label_at_most_second (t := t) hn hik
    have hj := label_at_most_second (t := t) hn hjk'
    have hI := (label_pos hn ht htmax i).le
    have hJ := (label_pos hn ht htmax j).le
    have hK := (label_pos hn ht htmax 3).le
    have hP := mul_le_mul_of_nonneg_right (mul_le_mul hi hj hJ (hI.trans hi)) hK
    simp only [label] at hP
    let A : ℤ := t+n-1
    let B : ℤ := n^2-n+1-t
    have hAB : A+B = n^2 := by dsimp [A, B]; ring
    have hA : 0 ≤ A := hI.trans hi
    have hAmax : A ≤ n^2 := by dsimp [A]; omega
    have hquad : 4*A*B ≤ n^4 := by
      have hkey : (A+B)^2 = n^4 := by rw [hAB]; ring
      nlinarith only [sq_nonneg (A-B), hkey]
    have hlarge := mul_le_mul_of_nonneg_right hquad hA
    have hmax := mul_le_mul_of_nonneg_left hAmax (show 0 ≤ n^4 by positivity)
    have hlower := mul_nonneg hn2 (show 0 ≤ n^5 by positivity)
    have hrest₁ := mul_nonneg hn1 (show 0 ≤ n^3 by positivity)
    have hrest₂ := mul_nonneg hn1 hn0
    have hn6 : 0 < n^6 := by positivity
    change label n t i * label n t j * B ≤ A*A*B at hP
    have hPs := mul_le_mul_of_nonneg_left hP (show (0 : ℤ) ≤ 4 by decide)
    change label n t i * label n t j * B < cyclotomic14 n
    dsimp [cyclotomic14]
    nlinarith only [hPs, hlarge, hmax, hlower, hrest₁, hrest₂, hn6]
  · have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    have hk' : k = 2 := by omega
    subst i; subst j; subst k
    change t*(t-1)*(t+n-1) < cyclotomic14 n
    have hbase : 0 ≤ n^2-n := by nlinarith only [mul_nonneg hn0 hn1]
    have hMul : t*(t-1) ≤ (n^2-n)*(n^2-n) :=
      mul_le_mul htmax (by omega) (by omega) hbase
    have hMax : t+n-1 ≤ n^2-1 := by omega
    have hprod := mul_le_mul hMul hMax (show 0 ≤ t+n-1 by omega) (mul_nonneg hbase hbase)
    have hp := mul_nonneg (show 0 ≤ n^3 by positivity) (show 0 ≤ n^2+n-3 by
      nlinarith only [hn, mul_nonneg hn1 hn0])
    have hh := mul_nonneg hn1 hn0
    dsimp [cyclotomic14]
    nlinarith only [hprod, hp, hh, sq_nonneg n]

private theorem three_low_labels_impossible :
    let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
    let label (n t : ℤ) (i : Fin 7) : ℤ :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1
    ∀ {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) {i j k : Fin 7} (hij : i.val < j.val)
    (hjk : j.val < k.val) (hk : k.val < 4) {x y z : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxd : x ∣ label n t i) (hyd : y ∣ label n t j) (hzd : z ∣ label n t k)
    (hfac : x*y*z = cyclotomic14 n),
      False := by
  let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
  let label (n t : ℤ) (i : Fin 7) : ℤ :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  change ∀ {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
      (htmax : t ≤ n^2-n) {i j k : Fin 7} (hij : i.val < j.val)
      (hjk : j.val < k.val) (hk : k.val < 4) {x y z : ℤ}
      (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (hxd : x ∣ label n t i) (hyd : y ∣ label n t j) (hzd : z ∣ label n t k)
      (hfac : x*y*z = cyclotomic14 n),
        False
  intro n t hn ht htmax i j k hij hjk hk x y z hx hy hz hxd hyd hzd hfac
  have hX := Int.le_of_dvd (label_pos hn ht htmax i) hxd
  have hY := Int.le_of_dvd (label_pos hn ht htmax j) hyd
  have hZ := Int.le_of_dvd (label_pos hn ht htmax k) hzd
  have hXY := mul_le_mul hX hY hy.le (hx.le.trans hX)
  have hXYZ := mul_le_mul hXY hZ hz.le (mul_nonneg (hx.le.trans hX) (hy.le.trans hY))
  rw [hfac] at hXYZ
  exact not_lt_of_ge hXYZ (three_low_product_lt hn ht htmax hij hjk hk)

private theorem cast_cyclotomicValue  {q n : ℕ} (h : (q : ℤ) ∣ ((n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-(n:ℤ)+1)) :
    (n : ZMod q)^6 - (n : ZMod q)^5 + (n : ZMod q)^4 - (n : ZMod q)^3 +
      (n : ZMod q)^2 - n + 1 = 0 := by
  let cyclotomicValue := fun n : ℤ => n^6-n^5+n^4-n^3+n^2-n+1
  simpa [cyclotomicValue] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h

private theorem dvd_pow_seven_add_one  {q n : ℕ} (h : (q : ℤ) ∣ ((n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-(n:ℤ)+1)) :
    (q : ℤ) ∣ (n : ℤ)^7 + 1 := by
  let cyclotomicValue := fun n : ℤ => n^6-n^5+n^4-n^3+n^2-n+1
  have hid : (n : ℤ)^7 + 1 = ((n : ℤ) + 1) * cyclotomicValue n := by
    unfold cyclotomicValue
    ring
  rw [hid]
  exact Dvd.dvd.mul_left h _

private theorem neg_natCast_seventh_eq_one  {q n : ℕ} (h : (q : ℤ) ∣ (n : ℤ)^7 + 1) :
    (-(n : ZMod q))^7 = 1 := by
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  push_cast at hzero
  linear_combination -hzero

private theorem lift_seventh_root  {p e : ℕ} (hp : p.Prime) (hp7 : p ≠ 7) {x y : ℤ}
    (hx : (x : ZMod (p^e))^7 = 1) (hy : (y : ZMod (p^e))^7 = 1)
    (hx' : (x : ZMod p)^7 = 1) (hxy : (x : ZMod p) = (y : ZMod p)) :
    (x : ZMod (p^e)) = (y : ZMod (p^e)) := by
  let geometricSeven := fun x y : ℤ => x^6+x^5*y+x^4*y^2+x^3*y^3+x^2*y^4+x*y^5+y^6
  let : Fact p.Prime := ⟨hp⟩
  have hseven : (7 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 7 p).1 (by simpa using h)
    exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).1 hd).elim hp.ne_one hp7
  have hx0 : (x : ZMod p) ≠ 0 := by
    intro h
    simp [h] at hx'
  have hgeom : ¬ (p : ℤ) ∣ geometricSeven x y := by
    intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
    have hmul : (7 : ZMod p) * (x : ZMod p)^6 = 0 := by
      unfold geometricSeven at hz
      push_cast at hz
      rw [← hxy] at hz
      linear_combination hz
    exact (mul_ne_zero hseven (pow_ne_zero _ hx0)) hmul
  have hpow : (p : ℤ)^e ∣ (x - y) * geometricSeven x y := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hid : (x - y) * geometricSeven x y = x^7-y^7 := by
      unfold geometricSeven
      ring
    rw [hid]
    push_cast
    rw [hx, hy, sub_self]
  have hd := (Nat.prime_iff_prime_int.1 hp).pow_dvd_of_dvd_mul_right e hgeom hpow
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  exact sub_eq_zero.1 (by simpa using hd)

private theorem root_index_of_prime_power  {n m p e : ℕ}
    (hp : p.Prime) (hp7 : p ≠ 7) (he : 0 < e)
    (hcyclo : ((p^e : ℕ) : ℤ) ∣ ((n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-(n:ℤ)+1))
    (hdiv : n^7 + 1 ∣ m^7 + 1) :
    ∃ i < 7, (-(n : ZMod (p^e)))^i = -(m : ZMod (p^e)) := by
  let cyclotomicValue := fun n : ℤ => n^6-n^5+n^4-n^3+n^2-n+1
  let : Fact p.Prime := ⟨hp⟩
  have hprime_dvd : (p : ℤ) ∣ ((p^e : ℕ) : ℤ) := by
    exact_mod_cast (show p ∣ p^e from dvd_pow_self _ he.ne')
  have hcyclo' := hprime_dvd.trans hcyclo
  have hnQ := neg_natCast_seventh_eq_one (dvd_pow_seven_add_one hcyclo)
  have hmQ := neg_natCast_seventh_eq_one
    ((dvd_pow_seven_add_one hcyclo).trans (by exact_mod_cast hdiv))
  have hnP := neg_natCast_seventh_eq_one (dvd_pow_seven_add_one hcyclo')
  have hmP := neg_natCast_seventh_eq_one
    ((dvd_pow_seven_add_one hcyclo').trans (by exact_mod_cast hdiv))
  have hn_not_one : (-(n : ZMod p)) ≠ 1 := by
    intro h
    have hn_eq : (n : ZMod p) = -1 := by linear_combination -h
    have hz := cast_cyclotomicValue hcyclo'
    rw [hn_eq] at hz
    norm_num at hz
    have hd := (ZMod.natCast_eq_zero_iff 7 p).1 (by simpa using hz)
    exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).1 hd).elim hp.ne_one hp7
  have hord : orderOf (-(n : ZMod p)) = 7 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 7)).1
      (orderOf_dvd_of_pow_eq_one hnP)).resolve_left
      (fun h => hn_not_one (orderOf_eq_one_iff.1 h))
  have hprim : IsPrimitiveRoot (-(n : ZMod p)) 7 := by
    rw [← hord]
    exact IsPrimitiveRoot.orderOf _
  obtain ⟨i, hi, hei⟩ := hprim.eq_pow_of_pow_eq_one hmP
  have hiQ : (-(n : ZMod (p^e)))^i = -(m : ZMod (p^e)) := by
    have hQ : ((-(n : ZMod (p^e)))^i)^7 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hnQ, one_pow]
    have hP : ((-(n : ZMod p))^i)^7 = 1 := by rw [hei, hmP]
    simpa using lift_seventh_root hp hp7 (x := (-(n : ℤ))^i) (y := -(m : ℤ))
      (by push_cast; exact hQ) (by push_cast; exact hmQ)
      (by push_cast; exact hP) (by push_cast; exact hei)
  exact ⟨i, hi, hiQ⟩

private theorem label7_cast :
    let label (n t : ℤ) (i : Fin 7) : ℤ :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1
    let label7 (a t : ZMod 7) (i : Fin 7) : ZMod 7 :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+a-1
      | 3 => a^2-a+1-t
      | 4 => a^3-a^2+a-1+t
      | 5 => a^2*t-a+1
      | _ => a*t-1
    ∀ (n t : ℤ) (i : Fin 7),
      (label n t i : ZMod 7) = label7 (n : ZMod 7) (t : ZMod 7) i := by
  let label (n t : ℤ) (i : Fin 7) : ℤ :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  let label7 (a t : ZMod 7) (i : Fin 7) : ZMod 7 :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+a-1
    | 3 => a^2-a+1-t
    | 4 => a^3-a^2+a-1+t
    | 5 => a^2*t-a+1
    | _ => a*t-1
  change ∀ (n t : ℤ) (i : Fin 7),
        (label n t i : ZMod 7) = label7 (n : ZMod 7) (t : ZMod 7) i
  intro n t i
  fin_cases i <;> simp [label,label7]

private theorem integral_prime_power_label :
    let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
    let label (n t : ℤ) (i : Fin 7) : ℤ :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1
    ∀ {n m p e : ℕ} {t : ℤ}
    (hmt : (m:ℤ)+1=((n:ℤ)+1)*t) (hd : n^7+1 ∣ m^7+1)
    (hp : p.Prime) (hF : (p:ℤ)^e ∣ cyclotomic14 n),
      ∃ i : Fin 7, (p:ℤ)^e ∣ label n t i := by
  let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
  let label (n t : ℤ) (i : Fin 7) : ℤ :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  let label7 (a t : ZMod 7) (i : Fin 7) : ZMod 7 :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+a-1
    | 3 => a^2-a+1-t
    | 4 => a^3-a^2+a-1+t
    | 5 => a^2*t-a+1
    | _ => a*t-1
  change ∀ {n m p e : ℕ} {t : ℤ}
      (hmt : (m:ℤ)+1=((n:ℤ)+1)*t) (hd : n^7+1 ∣ m^7+1)
      (hp : p.Prime) (hF : (p:ℤ)^e ∣ cyclotomic14 n),
        ∃ i : Fin 7, (p:ℤ)^e ∣ label n t i
  intro n m p e t hmt hd hp hF
  by_cases he : e=0
  · subst e
    exact ⟨0,by simp⟩
  by_cases hp7 : p=7
  · subst p
    have h49 : ¬ (49:ℤ) ∣ cyclotomic14 n := by
      intro hh
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).2 hh
      have hall : ∀ x : ZMod 49, x^6-x^5+x^4-x^3+x^2-x+1 ≠ 0 := by decide +kernel
      exact hall (n:ZMod 49) (by simpa [cyclotomic14] using hz)
    have he1 : e=1 := by
      by_contra! h
      have hpow : (7:ℤ)^2 ∣ 7^e := pow_dvd_pow _ (by omega)
      exact h49 (by norm_num at hpow; exact hpow.trans hF)
    subst e
    simp only [pow_one, Nat.cast_ofNat] at hF ⊢
    have htable : ∀ a z : ZMod 7, a^6-a^5+a^4-a^3+a^2-a+1=0 →
        ∃ i : Fin 7, label7 a z i=0 := by decide +kernel
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 hF
    obtain ⟨i, hi⟩ := htable (n:ZMod 7) (t:ZMod 7) (by simpa [cyclotomic14] using hz)
    exact ⟨i,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 ((label7_cast ..).trans hi)⟩
  have hprime := Nat.prime_iff_prime_int.mp hp
  have hpm : (p:ℤ) ∣ cyclotomic14 n := (dvd_pow_self _ he).trans hF
  have hpn : ¬ (p:ℤ) ∣ (n:ℤ)+1 := by
    intro h
    have hfac : cyclotomic14 n-7 =
        ((n:ℤ)+1)*((n:ℤ)^5-2*n^4+3*n^3-4*n^2+5*n-6) := by unfold cyclotomic14; ring
    have hdif : (p:ℤ) ∣ cyclotomic14 n-7 := hfac ▸ (h.mul_right _)
    have hh : (p:ℤ) ∣ 7 := by simpa using dvd_sub hpm hdif
    exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast hh : p ∣ 7))
  have hcop : IsCoprime ((p:ℤ)^e) ((n:ℤ)+1) :=
    (hprime.coprime_iff_not_dvd.mpr hpn).pow_left
  have hQ : ((p^e : ℕ):ℤ) ∣ cyclotomic14 n := by simpa only [Nat.cast_pow] using hF
  obtain ⟨i, hi, hlabel⟩ := root_index_of_prime_power hp hp7 (Nat.pos_of_ne_zero he) hQ hd
  have hzero : ((n:ZMod (p^e))^7+1) = 0 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^e)).mpr (dvd_pow_seven_add_one hQ)
    simpa using hz
  have castD (w : ℤ) (hz : (w : ZMod (p^e)) = 0) : (p:ℤ)^e ∣ w := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have cancel (w z : ℤ) (heq : ((n:ℤ)+1)*w=z) (hz : (z:ZMod (p^e))=0) :
      (p:ℤ)^e ∣ w := hcop.dvd_of_dvd_mul_left (heq ▸ castD z hz)
  interval_cases i
  · exact ⟨0,cancel _ ((m:ℤ)+1) hmt.symm (by push_cast; linear_combination hlabel)⟩
  · exact ⟨1,cancel _ ((m:ℤ)-n) (by norm_num [label]; linear_combination -hmt)
      (by push_cast; linear_combination hlabel)⟩
  · exact ⟨2,cancel _ ((m:ℤ)+(n:ℤ)^2) (by norm_num [label]; linear_combination -hmt)
      (by push_cast; linear_combination hlabel)⟩
  · exact ⟨3,cancel _ ((n:ℤ)^3-m) (by norm_num [label]; linear_combination hmt)
      (by push_cast; linear_combination -hlabel)⟩
  · exact ⟨4,cancel _ ((m:ℤ)+(n:ℤ)^4) (by norm_num [label]; linear_combination -hmt)
      (by push_cast; linear_combination hlabel)⟩
  · exact ⟨5,cancel _ ((n:ℤ)^2*m+1) (by norm_num [label]; linear_combination -(n:ℤ)^2*hmt)
      (by push_cast; linear_combination (n:ZMod (p^e))^2*hlabel+hzero)⟩
  · exact ⟨6,cancel _ ((n:ℤ)*m-1) (by norm_num [label]; linear_combination -(n:ℤ)*hmt)
      (by push_cast; linear_combination (n:ZMod (p^e))*hlabel-hzero)⟩

private theorem exclude_one_label :
    let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
    let label (n t : ℤ) (i : Fin 7) : ℤ :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1
    ∀ {n t d : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) (hd : 0 < d) (hfac : d = cyclotomic14 n)
    {i : Fin 7} (hi : d ∣ label n t i),
      False := by
  let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
  let label (n t : ℤ) (i : Fin 7) : ℤ :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  change ∀ {n t d : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
      (htmax : t ≤ n^2-n) (hd : 0 < d) (hfac : d = cyclotomic14 n)
      {i : Fin 7} (hi : d ∣ label n t i),
        False
  intro n t d hn ht htmax hd hfac i hi
  obtain ⟨j, hj⟩ : ∃ j : Fin 7, i ≠ j := by
    by_cases he : i = 0
    · exact ⟨1, by rw [he]; decide⟩
    · exact ⟨0, he⟩
  exact no_two_label_cover (q := 1) hn ht htmax hd (by decide)
    (by simpa using hfac) hj hi (one_dvd _)

private theorem cyclotomicNat_cast :
    let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
    let cyclotomic14Nat (n : ℕ) : ℕ := n*(n-1)*(n^4+n^2+1)+1
    ∀ {n : ℕ} (hn : 1 ≤ n),
      (cyclotomic14Nat n:ℤ) = cyclotomic14 n := by
  let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
  let cyclotomic14Nat (n : ℕ) : ℕ := n*(n-1)*(n^4+n^2+1)+1
  change ∀ {n : ℕ} (hn : 1 ≤ n),
        (cyclotomic14Nat n:ℤ) = cyclotomic14 n
  intro n hn
  unfold cyclotomic14Nat cyclotomic14
  push_cast [Nat.cast_sub hn]
  ring

private theorem obstruction_of_assigned_labels :
    let label (n t : ℤ) (i : Fin 7) : ℤ :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1
    let cyclotomic14Nat (n : ℕ) : ℕ := n*(n-1)*(n^4+n^2+1)+1
    ∀ {n m : ℕ} {t : ℤ} {assign : ℕ → Fin 7}
    (hn : 1 < n) (hm : n < m) (htop : m < n^3)
    (hmt : (m:ℤ)+1=((n:ℤ)+1)*t)
    (hw : ∀ p ∈ (cyclotomic14Nat n).primeFactors,
      (p:ℤ)^(cyclotomic14Nat n).factorization p ∣ label n t (assign p)),
      let support := (cyclotomic14Nat n).primeFactors.image assign
    3 ≤ support.card ∧
      (4 ≤ support.card ∨ ∃ i ∈ support, 4 ≤ i.val) := by
  let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
  let label (n t : ℤ) (i : Fin 7) : ℤ :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  let cyclotomic14Nat (n : ℕ) : ℕ := n*(n-1)*(n^4+n^2+1)+1
  change ∀ {n m : ℕ} {t : ℤ} {assign : ℕ → Fin 7}
      (hn : 1 < n) (hm : n < m) (htop : m < n^3)
      (hmt : (m:ℤ)+1=((n:ℤ)+1)*t)
      (hw : ∀ p ∈ (cyclotomic14Nat n).primeFactors,
        (p:ℤ)^(cyclotomic14Nat n).factorization p ∣ label n t (assign p)),
        let support := (cyclotomic14Nat n).primeFactors.image assign
      3 ≤ support.card ∧
        (4 ≤ support.card ∨ ∃ i ∈ support, 4 ≤ i.val)
  intro n m t assign hn hm htop hmt hw
  dsimp only
  have hzN : (2:ℤ) ≤ n := by exact_mod_cast hn
  have hzM : (n:ℤ) < m := by exact_mod_cast hm
  have hzHi : (m:ℤ) < (n:ℤ)^3 := by exact_mod_cast htop
  have hpos : 0 < (n:ℤ)+1 := by omega
  have ht : 1 < t := by
    apply lt_of_mul_lt_mul_left (a := (n:ℤ)+1) _ hpos.le
    rw [mul_one,←hmt]
    omega
  have hhi : t < (n:ℤ)^2-n+1 := by
    apply lt_of_mul_lt_mul_left (a := (n:ℤ)+1) _ hpos.le
    rw [←hmt,show ((n:ℤ)+1)*((n:ℤ)^2-n+1)=(n:ℤ)^3+1 by ring]
    omega
  have htmax : t ≤ (n:ℤ)^2-n := by omega
  let F := cyclotomic14Nat n
  let support := F.primeFactors.image assign
  let Q (i : Fin 7) : ℤ := ∏ p ∈ F.primeFactors with assign p = i,
    (p:ℤ)^F.factorization p
  have hpP {p : ℕ} (hp : p ∈ F.primeFactors) : p.Prime :=
    Nat.prime_of_mem_primeFactors hp
  have hQpos (i : Fin 7) : 0 < Q i := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (by exact_mod_cast (hpP (Finset.mem_filter.mp hp).1).pos) _
  have hQdvd (i : Fin 7) : Q i ∣ label n t i := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hpq
      have hpp := hpP (Finset.mem_filter.mp hp).1
      have hqq := hpP (Finset.mem_filter.mp hq).1
      have hcp : p.Coprime q :=
        hpp.coprime_iff_not_dvd.mpr (fun hh => hpq ((Nat.prime_dvd_prime_iff_eq hpp hqq).mp hh))
      have hz := Nat.isCoprime_iff_coprime.mpr hcp
      exact (hz.pow_left.pow_right)
    · intro p hp
      obtain ⟨hmem,hidx⟩ := Finset.mem_filter.mp hp
      simpa only [hidx] using hw p hmem
  have hFpos : 0 < F := by unfold F cyclotomic14Nat; positivity
  have hFcast : (F:ℤ)=cyclotomic14 n := cyclotomicNat_cast (by omega)
  have hQprod : (∏ i, Q i) = cyclotomic14 n := by
    rw [← hFcast]
    unfold Q
    rw [Finset.prod_fiberwise]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hFpos.ne').symm
  let B := Finset.univ.filter fun i => Q i ≠ 1
  have hBsub : B ⊆ support := by
    intro i hi
    by_contra hnot
    have hQone : Q i = 1 := by
      unfold Q
      apply Finset.prod_eq_one
      intro p hp
      obtain ⟨hmem,hidx⟩ := Finset.mem_filter.mp hp
      exact False.elim (hnot (Finset.mem_image.mpr ⟨p,hmem,hidx⟩))
    exact (Finset.mem_filter.mp hi).2 hQone
  have hB3 : 3 ≤ B.card := three_labels hzN ht htmax Q hQpos hQdvd hQprod
  have hsupport3 : 3 ≤ support.card := hB3.trans (Finset.card_le_card hBsub)
  change 3 ≤ support.card ∧ _
  refine ⟨hsupport3,?_⟩
  by_cases hSupport : 4 ≤ support.card
  · exact Or.inl hSupport
  have hBcard : B.card=3 := by have := Finset.card_le_card hBsub; omega
  right
  by_contra hHigh
  have hAll (i : Fin 7) (hi : i ∈ B) : i.val < 4 := by
    by_contra! hh
    exact hHigh ⟨i,hBsub hi,hh⟩
  have hFinite : ∀ s : Finset (Fin 7), s.card = 3 → (∀ i ∈ s, i.val < 4) →
      ∃ (i j k : Fin 7), i.val < j.val ∧ j.val < k.val ∧ k.val < 4 ∧ s = {i,j,k} := by
    decide +kernel
  obtain ⟨i,j,k,hij,hjk,hk,hdecomp⟩ := hFinite B hBcard hAll
  have hProd : (∏ i ∈ B, Q i) = cyclotomic14 n := by
    unfold B
    rw [Finset.prod_filter_ne_one]
    exact hQprod
  rw [hdecomp, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton] at hProd
  · exact three_low_labels_impossible hzN ht htmax hij hjk hk
      (hQpos i) (hQpos j) (hQpos k) (hQdvd i) (hQdvd j) (hQdvd k)
      (by simpa [mul_assoc] using hProd)
  · simp only [Finset.mem_singleton]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

private theorem assignment_of_integral_candidate :
    let label (n t : ℤ) (i : Fin 7) : ℤ :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1
    let cyclotomic14Nat (n : ℕ) : ℕ := n*(n-1)*(n^4+n^2+1)+1
    ∀ {n m : ℕ}
    (hshift : n+1 ∣ m+1) (hd : n^7+1 ∣ m^7+1),
      ∃ (t : ℤ) (assign : ℕ → Fin 7), (m:ℤ)+1=((n:ℤ)+1)*t ∧
      ∀ p ∈ (cyclotomic14Nat n).primeFactors,
        (p:ℤ)^(cyclotomic14Nat n).factorization p ∣ label n t (assign p) := by
  let cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
  let label (n t : ℤ) (i : Fin 7) : ℤ :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  let cyclotomic14Nat (n : ℕ) : ℕ := n*(n-1)*(n^4+n^2+1)+1
  change ∀ {n m : ℕ}
      (hshift : n+1 ∣ m+1) (hd : n^7+1 ∣ m^7+1),
        ∃ (t : ℤ) (assign : ℕ → Fin 7), (m:ℤ)+1=((n:ℤ)+1)*t ∧
        ∀ p ∈ (cyclotomic14Nat n).primeFactors,
          (p:ℤ)^(cyclotomic14Nat n).factorization p ∣ label n t (assign p)
  intro n m hshift hd
  classical
  by_cases hn : n=0
  · subst n
    exact ⟨(m:ℤ)+1,fun _ => 0,by ring,by simp [cyclotomic14Nat]⟩
  obtain ⟨t,hmtN⟩ := hshift
  have hmt : (m:ℤ)+1=((n:ℤ)+1)*(t:ℤ) := by exact_mod_cast hmtN
  let F := cyclotomic14Nat n
  have hFpos : 0 < F := by unfold F cyclotomic14Nat; positivity
  have hFcast : (F:ℤ)=cyclotomic14 n := cyclotomicNat_cast (by omega)
  have hprod : F = ∏ p ∈ F.primeFactors, p^F.factorization p :=
    Nat.prod_primeFactors_pow_factorization hFpos.ne'
  have all (p : ℕ) : ∃ i : Fin 7, p ∈ F.primeFactors →
      (p:ℤ)^F.factorization p ∣ label n t i := by
    by_cases hp : p ∈ F.primeFactors
    · have hDivNat : p^F.factorization p ∣ F :=
        (Finset.dvd_prod_of_mem (fun s : ℕ => s^F.factorization s) hp).trans (dvd_of_eq hprod.symm)
      have hDiv : (p:ℤ)^F.factorization p ∣ (F:ℤ) := by exact_mod_cast hDivNat
      rw [hFcast] at hDiv
      obtain ⟨i,hi⟩ := integral_prime_power_label hmt hd (Nat.prime_of_mem_primeFactors hp) hDiv
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun hh => (hp hh).elim⟩
  choose s hs using all
  exact ⟨t,s,hmt,hs⟩

private theorem original_integral_support :
    let label (n t : ℤ) (i : Fin 7) : ℤ :=
      match i.val with
      | 0 => t
      | 1 => t-1
      | 2 => t+n-1
      | 3 => n^2-n+1-t
      | 4 => n^3-n^2+n-1+t
      | 5 => n^2*t-n+1
      | _ => n*t-1
    let cyclotomic14Nat (n : ℕ) : ℕ := n*(n-1)*(n^4+n^2+1)+1
    ∀ {n m : ℕ}
    (hn : 1 < n) (hm : n < m) (htop : m < n^3)
    (hshift : n+1 ∣ m+1) (hd : n^7+1 ∣ m^7+1),
      ∃ (t : ℤ) (assign : ℕ → Fin 7), (m:ℤ)+1=((n:ℤ)+1)*t ∧
      (∀ p ∈ (cyclotomic14Nat n).primeFactors,
        (p:ℤ)^(cyclotomic14Nat n).factorization p ∣ label n t (assign p)) ∧
      let support := (cyclotomic14Nat n).primeFactors.image assign
      3 ≤ support.card ∧ (4 ≤ support.card ∨ ∃ i ∈ support, 4 ≤ i.val) := by
  let label (n t : ℤ) (i : Fin 7) : ℤ :=
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  let cyclotomic14Nat (n : ℕ) : ℕ := n*(n-1)*(n^4+n^2+1)+1
  change ∀ {n m : ℕ}
      (hn : 1 < n) (hm : n < m) (htop : m < n^3)
      (hshift : n+1 ∣ m+1) (hd : n^7+1 ∣ m^7+1),
        ∃ (t : ℤ) (assign : ℕ → Fin 7), (m:ℤ)+1=((n:ℤ)+1)*t ∧
        (∀ p ∈ (cyclotomic14Nat n).primeFactors,
          (p:ℤ)^(cyclotomic14Nat n).factorization p ∣ label n t (assign p)) ∧
        let support := (cyclotomic14Nat n).primeFactors.image assign
        3 ≤ support.card ∧ (4 ≤ support.card ∨ ∃ i ∈ support, 4 ≤ i.val)
  intro n m hn hm htop hshift hd
  obtain ⟨t, assign, hmt, hw⟩ := assignment_of_integral_candidate hshift hd
  exact ⟨t,assign,hmt,hw,obstruction_of_assigned_labels hn hm htop hmt hw⟩

end LittleMimir

namespace LittleMimir.R4R3

private theorem complementary_linear {n A L : ℤ}
    (h : A*n^2+L ∣ n^7+1) : A*n^2+L ∣ n*L^3-A^3 := by
  obtain ⟨w,hw⟩ := h
  refine ⟨n*(L^2-L*(A*n^2)+(A*n^2)^2)-A^3*w,?_⟩
  linear_combination -A^3*hw

private theorem cube_slope_impossible {A m : ℕ} (hA : 2≤A)
    (heq : (m:ℤ)*((A:ℤ)^7+1) = (A:ℤ)^15-A)
    (hroot : (A^3)^7+1 ∣ m^7+1) : False := by
  have hm : (m:ℤ)=(A:ℤ)^8-A := by
    apply mul_right_cancel₀ (by positivity : (A:ℤ)^7+1 ≠ 0)
    linear_combination heq
  have hpart : (A:ℤ)^7+1 ∣ ((A:ℤ)^3)^7+1 := by
    refine ⟨(A:ℤ)^14-A^7+1,?_⟩
    ring
  have hr : ((A:ℤ)^3)^7+1 ∣ (m:ℤ)^7+1 := by exact_mod_cast hroot
  have hbase : -(2*(A:ℤ)) ≡ (m:ℤ) [ZMOD ((A:ℤ)^7+1)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(A:ℤ),?_⟩
    linear_combination hm
  have htr : (-(2*(A:ℤ)))^7+1 ≡ (m:ℤ)^7+1 [ZMOD ((A:ℤ)^7+1)] :=
    (hbase.pow 7).add (Int.ModEq.refl _)
  have hv := Int.modEq_zero_iff_dvd.mp (htr.trans (Int.modEq_zero_iff_dvd.mpr (hpart.trans hr)))
  obtain ⟨t,ht⟩ := hv
  have h129 : (A:ℤ)^7+1 ∣ 129 := ⟨t+128,by linear_combination ht⟩
  have hb := Int.le_of_dvd (by decide : (0:ℤ)<129) h129
  have htwo : A=2 := by
    by_contra! h
    have h3 : (3:ℤ) ≤ A := by exact_mod_cast (show 3≤A by omega)
    have hpow := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 3) h3 7
    norm_num at hpow
    omega
  subst A
  norm_num at hm
  have hh : m=254 := by exact_mod_cast hm
  subst m
  norm_num at hroot

private theorem primitive_height {n m A L : ℕ} (hn : 2≤n) (hA : 0<A)
    (hL : 0<L) (hprim : A.Coprime L) (hsmall : A<n)
    (hs : (A:ℤ)*n^2+L ∣ (n:ℤ)^7+1)
    (hm : (m:ℤ)*((A:ℤ)*n^2+L) = (L:ℤ)*n^5-A)
    (hr : n^7+1 ∣ m^7+1) : (n:ℤ)*A < (L:ℤ)^3 := by
  have hd := complementary_linear hs
  have hnz : (0:ℤ)<n := by positivity
  have hAz : (0:ℤ)<A := by positivity
  have hLz : (0:ℤ)<L := by positivity
  have hAn : (A:ℤ)<n := by exact_mod_cast hsmall
  let S := (A:ℤ)*n^2+L
  let W := (n:ℤ)*L^3-A^3
  have hSW : S ∣ W := hd
  have hS : 0<S := by dsimp [S]; positivity
  have hA3 : (A:ℤ)^3 < S := by
    have hn2 := pow_le_pow_left₀ hAz.le hAn.le 2
    dsimp [S]
    nlinarith only [mul_le_mul_of_nonneg_left hn2 hAz.le,hLz]
  have hW : 0≤W := by
    by_contra! hneg
    have := Int.le_of_dvd (neg_pos.mpr hneg) (dvd_neg.mpr hSW)
    dsimp [W,S] at *
    nlinarith only [this,hA3,mul_nonneg hnz.le (pow_nonneg hLz.le 3)]
  have hWne : W≠0 := by
    intro hzero
    have he : (n:ℤ)*L^3=(A:ℤ)^3 := by dsimp [W] at hzero; omega
    have hen : n*L^3=A^3 := by exact_mod_cast he
    have hla : L ∣ A := (Nat.pow_dvd_pow_iff (by decide : 3≠0)).mp
      (show L^3 ∣ A^3 from ⟨n,by rw [←hen,Nat.mul_comm]⟩)
    have hone : L=1 := Nat.eq_one_of_dvd_coprimes hprim hla dvd_rfl
    subst L
    simp only [one_pow,mul_one] at hen
    subst n
    have h2 : 2≤A := by
      by_contra! h
      interval_cases A
      norm_num at hn
    have hh : (m:ℤ)*((A:ℤ)^7+1) = (A:ℤ)^15-A := by
      push_cast at hm
      linear_combination hm
    exact cube_slope_impossible h2 hh hr
  have hle := Int.le_of_dvd (lt_of_le_of_ne hW (Ne.symm hWne)) hSW
  dsimp [S,W] at hle
  by_contra! h
  nlinarith only [hle,mul_le_mul_of_nonneg_left h hnz.le,
    pow_pos hAz 3,hLz]

end LittleMimir.R4R3

namespace OMA.Forge.R4H1

private theorem L_lt_A {n A L k : ℕ}
    (hn : 1 < n) (hA : 0 < A) (hcop : A.Coprime L)
    (hAn : A < n) (hnA2 : n < A ^ 2)
    (hkS : k * (A * n ^ 2 + L) + A = L * n ^ 5)
    (hkn3 : k < n ^ 3) :
    L < A := by
  have hA2 : 2 ≤ A := by
    by_contra hlt
    have hA1 : A ≤ 1 := by omega
    have hsq : A ^ 2 ≤ 1 := by nlinarith
    omega
  by_contra hge
  have hAL : A ≤ L := by omega
  by_cases heq : A = L
  · rw [heq] at hcop
    have hL1 : L = 1 := by simpa [Nat.coprime_iff_gcd_eq_one] using hcop
    omega
  · have hAp1 : A + 1 ≤ L := by omega
    have h1 : (L : ℤ) * ((n : ℤ) ^ 5 - (k : ℤ)) = (A : ℤ) * ((k : ℤ) * (n : ℤ) ^ 2 + 1) := by
      have hkS_z : (k : ℤ) * ((A : ℤ) * (n : ℤ) ^ 2 + (L : ℤ)) + (A : ℤ) = (L : ℤ) * (n : ℤ) ^ 5 := by
        exact_mod_cast hkS
      linarith
    have hk_le : (k : ℤ) ≤ (n : ℤ) ^ 3 - 1 := by
      have hk_lt : (k : ℤ) < (n : ℤ) ^ 3 := by exact_mod_cast hkn3
      omega
    have hn2_ge : (2 : ℤ) ≤ (n : ℤ) := by omega
    have hA_le : (A : ℤ) ≤ (n : ℤ) - 1 := by omega
    have hn5_sub_pos : (0 : ℤ) < (n : ℤ) ^ 5 - (n : ℤ) ^ 3 + 1 := by
      have hfac : (n : ℤ) ^ 5 - (n : ℤ) ^ 3 = (n : ℤ) ^ 3 * ((n : ℤ) ^ 2 - 1) := by ring
      have hn3p : (0 : ℤ) < (n : ℤ) ^ 3 := by positivity
      have hn2p : (0 : ℤ) < (n : ℤ) ^ 2 - 1 := by nlinarith
      have hprod : (0 : ℤ) < (n : ℤ) ^ 3 * ((n : ℤ) ^ 2 - 1) := mul_pos hn3p hn2p
      linarith
    have hL_ge : ((A : ℤ) + 1) ≤ (L : ℤ) := by exact_mod_cast hAp1
    have h_lhs_ge : ((A : ℤ) + 1) * ((n : ℤ) ^ 5 - (n : ℤ) ^ 3 + 1) ≤ (L : ℤ) * ((n : ℤ) ^ 5 - (k : ℤ)) := by
      have hdiff : (n : ℤ) ^ 5 - (n : ℤ) ^ 3 + 1 ≤ (n : ℤ) ^ 5 - (k : ℤ) := by linarith
      exact mul_le_mul hL_ge hdiff (le_of_lt hn5_sub_pos) (by omega)
    have h_rhs_le : (A : ℤ) * ((k : ℤ) * (n : ℤ) ^ 2 + 1) ≤ (A : ℤ) * ((n : ℤ) ^ 5 - (n : ℤ) ^ 2 + 1) := by
      have hn2nn : (0 : ℤ) ≤ (n : ℤ) ^ 2 := by positivity
      have hkn2 : (k : ℤ) * (n : ℤ) ^ 2 ≤ ((n : ℤ) ^ 3 - 1) * (n : ℤ) ^ 2 :=
        mul_le_mul_of_nonneg_right hk_le hn2nn
      have hsub : (k : ℤ) * (n : ℤ) ^ 2 + 1 ≤ (n : ℤ) ^ 5 - (n : ℤ) ^ 2 + 1 := by
        calc (k : ℤ) * (n : ℤ) ^ 2 + 1 ≤ ((n : ℤ) ^ 3 - 1) * (n : ℤ) ^ 2 + 1 := by linarith
          _ = (n : ℤ) ^ 5 - (n : ℤ) ^ 2 + 1 := by ring
      exact mul_le_mul_of_nonneg_left hsub (by omega)
    have hgap : (0 : ℤ) < ((A : ℤ) + 1) * ((n : ℤ) ^ 5 - (n : ℤ) ^ 3 + 1) -
        (A : ℤ) * ((n : ℤ) ^ 5 - (n : ℤ) ^ 2 + 1) := by
      have hdecomp : ((A : ℤ) + 1) * ((n : ℤ) ^ 5 - (n : ℤ) ^ 3 + 1) -
          (A : ℤ) * ((n : ℤ) ^ 5 - (n : ℤ) ^ 2 + 1) =
          (n : ℤ) ^ 3 * ((n : ℤ) ^ 2 - (A : ℤ) - 1) + (A : ℤ) * (n : ℤ) ^ 2 + 1 := by ring
      have h1' : (0 : ℤ) < (n : ℤ) ^ 3 := by positivity
      have h2' : (0 : ℤ) < (n : ℤ) ^ 2 - (A : ℤ) - 1 := by nlinarith
      have h3' : (0 : ℤ) ≤ (A : ℤ) * (n : ℤ) ^ 2 := by positivity
      have h4' : (0 : ℤ) < (n : ℤ) ^ 3 * ((n : ℤ) ^ 2 - (A : ℤ) - 1) := mul_pos h1' h2'
      linarith
    linarith

private theorem exists_c_pos {n A L D : ℕ}
    (hA : 0 < A) (hL : 0 < L) (hAn : A < n) (hnAL3 : n * A < L ^ 3)
    (hDS : n ^ 7 + 1 = D * (A * n ^ 2 + L)) :
    ∃ c : ℕ, 0 < c ∧ n * L ^ 3 = A ^ 3 + c * (A * n ^ 2 + L) := by
  set S : ℤ := (A : ℤ) * (n : ℤ) ^ 2 + (L : ℤ)
  have hSpos : (0 : ℤ) < S := by positivity
  have hDS_z : (n : ℤ) ^ 7 + 1 = (D : ℤ) * S := by dsimp [S]; exact_mod_cast hDS
  set c_z : ℤ := (n : ℤ) * S ^ 2 - 3 * (A : ℤ) * (n : ℤ) ^ 3 * S
    + 3 * (A : ℤ) ^ 2 * (n : ℤ) ^ 5 - (A : ℤ) ^ 3 * (D : ℤ)
  have hc_id : (n : ℤ) * (L : ℤ) ^ 3 - (A : ℤ) ^ 3 = c_z * S := by
    have hL_eq : (L : ℤ) = S - (A : ℤ) * (n : ℤ) ^ 2 := by dsimp [S]; ring
    calc (n : ℤ) * (L : ℤ) ^ 3 - (A : ℤ) ^ 3
        = (n : ℤ) * (S - (A : ℤ) * (n : ℤ) ^ 2) ^ 3 - (A : ℤ) ^ 3 := by rw [hL_eq]
      _ = S * ((n : ℤ) * S ^ 2 - 3 * (A : ℤ) * (n : ℤ) ^ 3 * S + 3 * (A : ℤ) ^ 2 * (n : ℤ) ^ 5)
          - (A : ℤ) ^ 3 * ((n : ℤ) ^ 7 + 1) := by ring
      _ = S * ((n : ℤ) * S ^ 2 - 3 * (A : ℤ) * (n : ℤ) ^ 3 * S + 3 * (A : ℤ) ^ 2 * (n : ℤ) ^ 5)
          - (A : ℤ) ^ 3 * ((D : ℤ) * S) := by rw [hDS_z]
      _ = c_z * S := by dsimp [c_z]; ring
  have hA3_lt : A ^ 3 < n * L ^ 3 := by
    have hA2_lt : A ^ 2 < n * A := by
      have : A * A < A * n := Nat.mul_lt_mul_of_pos_left hAn hA
      linarith [show A ^ 2 = A * A by ring, show A * n = n * A by ring]
    have hA2_L3 : A ^ 2 < L ^ 3 := lt_trans hA2_lt hnAL3
    have h1 : A * A ^ 2 < A * L ^ 3 := Nat.mul_lt_mul_of_pos_left hA2_L3 hA
    have h2 : A * L ^ 3 < n * L ^ 3 := Nat.mul_lt_mul_of_pos_right hAn (by positivity)
    calc A ^ 3 = A * A ^ 2 := by ring
      _ < A * L ^ 3 := h1
      _ < n * L ^ 3 := h2
  have hA3_lt_z : (A : ℤ) ^ 3 < (n : ℤ) * (L : ℤ) ^ 3 := by exact_mod_cast hA3_lt
  have hcz_pos : (0 : ℤ) < c_z := by
    have hprod : (0 : ℤ) < c_z * S := by linarith
    exact pos_of_mul_pos_left hprod (le_of_lt hSpos)
  refine ⟨c_z.toNat, ?_, ?_⟩
  · omega
  · have hcast : (c_z.toNat : ℤ) = c_z := Int.toNat_of_nonneg (le_of_lt hcz_pos)
    have heq_z : (n : ℤ) * (L : ℤ) ^ 3 = (A : ℤ) ^ 3 + (c_z.toNat : ℤ) * ((A : ℤ) * (n : ℤ) ^ 2 + (L : ℤ)) := by
      rw [hcast]
      dsimp [S] at hc_id
      linarith
    exact_mod_cast heq_z

end OMA.Forge.R4H1

namespace LittleMimir.ReductionDesign.GcdCoordinates

private theorem recover {n k A L D S : ℤ} (hS : S = A*n^2+L) (hS₀ : S ≠ 0)
    (hn : n^7+1 = D*S) (hk : k*S+A = L*n^5) :
    A*D+k = n^5 ∧ L*D = k*n^2+1 := by
  constructor
  · apply mul_left_cancel₀ hS₀
    linear_combination -A*hn+hk-n^5*hS
  · apply mul_left_cancel₀ hS₀
    linear_combination -L*hn-n^2*hk-hS

private theorem original_gcd {n k A L D S : ℕ} (hS : S = A*n^2+L) (hS₀ : S ≠ 0)
    (hn : n^7+1 = D*S) (hk : k*S+A = L*n^5) (hcop : A.Coprime L) :
    Nat.gcd (n^7+1) (n^5-k) = D := by
  have hS' : (S:ℤ) = (A:ℤ)*(n:ℤ)^2+(L:ℤ) := by exact_mod_cast hS
  have hn' : (n:ℤ)^7+1 = (D:ℤ)*(S:ℤ) := by exact_mod_cast hn
  have hk' : (k:ℤ)*(S:ℤ)+(A:ℤ) = (L:ℤ)*(n:ℤ)^5 := by exact_mod_cast hk
  have hS₀' : (S:ℤ) ≠ 0 := by exact_mod_cast hS₀
  have h : A*D+k = n^5 := by exact_mod_cast (recover hS' hS₀' hn' hk').1
  have hdif : n^5-k = A*D := by omega
  have hsplit : n^7+1 = (A*D)*n^2+L*D := by rw [hn,hS]; ring
  rw [hsplit,hdif,Nat.gcd_mul_left_add_left,Nat.gcd_mul_right,Nat.gcd_comm,
    hcop.gcd_eq_one,one_mul]

private theorem normalized_gcd {n k F G g u v : ℕ} (hL : n+1=g*u) (hk : k+1=g*v)
    (hF : n^7+1=(n+1)*F) (hG : n^5+1=(n+1)*G)
    (hki : k≤n^5) (hcop : u.Coprime v) :
    Nat.gcd (n^7+1) (n^5-k) = g*Nat.gcd F (u*G-v) := by
  have hgp : 0<g := by
    by_contra! hz
    have : g=0 := by omega
    simp [this] at hL
  have hvg : v≤u*G := by
    apply Nat.le_of_mul_le_mul_left _ hgp
    rw [← Nat.mul_assoc, ← hL, ← hG, ← hk]
    omega
  have hdif : n^5-k=g*(u*G-v) := by
    calc
      n^5-k=(n^5+1)-(k+1) := by omega
      _=g*(u*G)-g*v := by rw [hG,hL,hk,Nat.mul_assoc]
      _=g*(u*G-v) := (Nat.mul_sub_left_distrib _ _ _).symm
  have hcop' : Nat.gcd u (u*G-v)=1 := by
    rw [Nat.gcd_mul_left_sub_right hvg,hcop.gcd_eq_one]
  rw [hF,hL,Nat.mul_assoc,hdif,Nat.gcd_mul_left,Nat.gcd_mul_right_left_of_gcd_eq_one hcop']

end LittleMimir.ReductionDesign.GcdCoordinates

namespace LittleMimir.R4

private theorem phi_mul :
    let phi (x y : ℤ) : ℤ :=
      x^6 + x^5*y + x^4*y^2 + x^3*y^3 + x^2*y^4 + x*y^5 + y^6
    ∀ (x y : ℤ),
      (x-y)*phi x y = x^7-y^7 := by
  let phi (x y : ℤ) : ℤ :=
    x^6 + x^5*y + x^4*y^2 + x^3*y^3 + x^2*y^4 + x*y^5 + y^6
  change ∀ (x y : ℤ),
        (x-y)*phi x y = x^7-y^7
  intro x y
  unfold phi; ring

private theorem phi_shift :
    let phi (x y : ℤ) : ℤ :=
      x^6 + x^5*y + x^4*y^2 + x^3*y^3 + x^2*y^4 + x*y^5 + y^6
    ∀ (x y : ℤ),
      phi x y - 7*y^6 =
      (x-y)*(x^5 + 2*x^4*y + 3*x^3*y^2 + 4*x^2*y^3 + 5*x*y^4 + 6*y^5) := by
  let phi (x y : ℤ) : ℤ :=
    x^6 + x^5*y + x^4*y^2 + x^3*y^3 + x^2*y^4 + x*y^5 + y^6
  change ∀ (x y : ℤ),
        phi x y - 7*y^6 =
        (x-y)*(x^5 + 2*x^4*y + 3*x^3*y^2 + 4*x^2*y^3 + 5*x*y^4 + 6*y^5)
  intro x y
  unfold phi
  ring

private theorem pow35  (n : ℤ) :
    (n^5)^7+1 = (n^7+1)*(n^28-n^21+n^14-n^7+1) := by
  ring

private theorem exact_complement :
    let phi (x y : ℤ) : ℤ :=
      x^6 + x^5*y + x^4*y^2 + x^3*y^3 + x^2*y^4 + x*y^5 + y^6
    ∀ {n k A D S : ℤ} (hD : D ≠ 0)
    (hn : n^7+1 = D*S) (hk : n^5-k = A*D) (hAS : IsCoprime A S),
      D*S ∣ k^7+1 ↔ S ∣ phi k (n^5) := by
  let phi (x y : ℤ) : ℤ :=
    x^6 + x^5*y + x^4*y^2 + x^3*y^3 + x^2*y^4 + x*y^5 + y^6
  change ∀ {n k A D S : ℤ} (hD : D ≠ 0)
      (hn : n^7+1 = D*S) (hk : n^5-k = A*D) (hAS : IsCoprime A S),
        D*S ∣ k^7+1 ↔ S ∣ phi k (n^5)
  intro n k A D S hD hn hk hAS
  let T := n^28-n^21+n^14-n^7+1
  have hval : k^7+1 = D*(S*T-A*phi k (n^5)) := by
    have hid := pow35 n
    change (n^5)^7+1 = (n^7+1)*T at hid
    linear_combination hid - phi_mul k (n^5) + T*hn - phi k (n^5)*hk
  constructor
  · rintro ⟨q,hq⟩
    have hmul : D*(S*T-A*phi k (n^5)) = D*(S*q) := by
      linear_combination hq-hval
    have hcan := mul_left_cancel₀ hD hmul
    have hdiv : S ∣ A*phi k (n^5) := ⟨T-q, by linear_combination -hcan⟩
    exact hAS.symm.dvd_of_dvd_mul_left hdiv
  · rintro ⟨q,hq⟩
    refine ⟨T-A*q, ?_⟩
    linear_combination hval - D*A*hq

private theorem common_factor_dvd_seven  {n k A D S q : ℤ} (hD : D ≠ 0)
    (hn : n^7+1 = D*S) (hk : n^5-k = A*D) (hAS : IsCoprime A S)
    (horig : D*S ∣ k^7+1) (hqD : q ∣ D) (hqS : q ∣ S) : q ∣ 7 := by
  let phi (x y : ℤ) : ℤ :=
    x^6 + x^5*y + x^4*y^2 + x^3*y^3 + x^2*y^4 + x*y^5 + y^6
  have hdiff : q ∣ k-n^5 := by
    rw [show k-n^5 = -A*D by linear_combination -hk]
    exact dvd_mul_of_dvd_right hqD _
  have hpoly : q ∣ phi k (n^5) := hqS.trans ((exact_complement hD hn hk hAS).1 horig)
  have h7 : q ∣ 7*(n^5)^6 := by
    have hs := dvd_mul_of_dvd_left hdiff
      (k^5+2*k^4*n^5+3*k^3*(n^5)^2+4*k^2*(n^5)^3+5*k*(n^5)^4+6*(n^5)^5)
    have h := dvd_sub hpoly hs
    rwa [← phi_shift, sub_sub_cancel] at h
  have h35 : q ∣ (n^5)^7+1 := by
    rw [pow35, hn]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqS D) _
  have h1 := dvd_mul_of_dvd_left h7 (n^5)
  have h2 := dvd_mul_of_dvd_right h35 (7:ℤ)
  have h := dvd_sub h2 h1
  have identity : 7*((n^5)^7+1)-(7*(n^5)^6)*(n^5)=7 := by ring
  rwa [identity] at h

private theorem recover  {n k A L D S : ℤ} (hS : S = A*n^2+L) (hS₀ : S ≠ 0)
    (hn : n^7+1 = D*S) (hk : k*S+A = L*n^5) :
    A*D+k = n^5 ∧ L*D = k*n^2+1 := by
  constructor
  · apply mul_left_cancel₀ hS₀
    linear_combination -A*hn+hk-n^5*hS
  · apply mul_left_cancel₀ hS₀
    linear_combination -L*hn-n^2*hk-hS

private theorem from_r4 :
    let phi (x y : ℤ) : ℤ :=
      x^6 + x^5*y + x^4*y^2 + x^3*y^3 + x^2*y^4 + x*y^5 + y^6
    ∀ {n k A L D S : ℤ} (hD : D ≠ 0) (hS₀ : S ≠ 0)
    (hS : S=A*n^2+L) (hn : n^7+1=D*S) (hk : k*S+A=L*n^5)
    (hcop : IsCoprime A L),
      (D*S ∣ k^7+1 ↔ S ∣ phi k (n^5)) ∧
      ∀ q : ℤ, D*S ∣ k^7+1 → q∣D → q∣S → q∣7 := by
  let phi (x y : ℤ) : ℤ :=
    x^6 + x^5*y + x^4*y^2 + x^3*y^3 + x^2*y^4 + x*y^5 + y^6
  change ∀ {n k A L D S : ℤ} (hD : D ≠ 0) (hS₀ : S ≠ 0)
      (hS : S=A*n^2+L) (hn : n^7+1=D*S) (hk : k*S+A=L*n^5)
      (hcop : IsCoprime A L),
        (D*S ∣ k^7+1 ↔ S ∣ phi k (n^5)) ∧
        ∀ q : ℤ, D*S ∣ k^7+1 → q∣D → q∣S → q∣7
  intro n k A L D S hD hS₀ hS hn hk hcop
  have hdifference : n^5-k=A*D := by
    have h := (recover hS hS₀ hn hk).1
    omega
  have hAS : IsCoprime A S := by
    obtain ⟨a,b,h⟩ := hcop
    refine ⟨a-b*n^2,b,?_⟩
    linear_combination h+b*hS
  exact ⟨exact_complement hD hn hdifference hAS,
    fun _ => common_factor_dvd_seven hD hn hdifference hAS⟩

private theorem translated_equivalence :
    let phi (x y : ℤ) : ℤ :=
      x^6 + x^5*y + x^4*y^2 + x^3*y^3 + x^2*y^4 + x*y^5 + y^6
    ∀ {n k A L D S c : ℤ} (hD : D ≠ 0) (hS₀ : S ≠ 0)
    (hS : S=A*n^2+L) (hn : n^7+1=D*S) (hk : k*S+A=L*n^5)
    (hcop : IsCoprime A L) (hc : c*S=n*L^3-A^3),
      D*S ∣ k^7+1 ↔ S ∣ phi (c*L-2*A^3) (A^3) := by
  let phi (x y : ℤ) : ℤ :=
    x^6 + x^5*y + x^4*y^2 + x^3*y^3 + x^2*y^4 + x*y^5 + y^6
  change ∀ {n k A L D S c : ℤ} (hD : D ≠ 0) (hS₀ : S ≠ 0)
      (hS : S=A*n^2+L) (hn : n^7+1=D*S) (hk : k*S+A=L*n^5)
      (hcop : IsCoprime A L) (hc : c*S=n*L^3-A^3),
        D*S ∣ k^7+1 ↔ S ∣ phi (c*L-2*A^3) (A^3)
  intro n k A L D S c hD hS₀ hS hn hk hcop hc
  have hNS : IsCoprime n S := ⟨-n^6,D,by linear_combination -hn⟩
  have hAS : IsCoprime A S := by
    obtain ⟨a,b,h⟩ := hcop
    exact ⟨a-b*n^2,b,by linear_combination h+b*hS⟩
  have hNL : IsCoprime n L := by
    obtain ⟨a,b,h⟩ := hNS
    exact ⟨a+b*A*n,b,by linear_combination h-b*hS⟩
  have hLS : IsCoprime L S := by
    obtain ⟨a,b,h⟩ := hcop.symm.mul_right (hNL.symm.pow_right : IsCoprime L (n^2))
    exact ⟨a-b,b,by linear_combination h+b*hS⟩
  let U := A^2*L
  have hA2 : IsCoprime (A^2) S := hAS.pow_left
  have hU : IsCoprime (U^6) S := (hA2.mul_left hLS).pow_left
  have hexact : A^2*k = L*n*S+c-2*L^2*n := by
    apply mul_left_cancel₀ hS₀
    linear_combination A^2*hk - L*n*(A*n^2+S-L)*hS - hc
  have hx : U*k ≡ c*L-2*A^3 [ZMOD S] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨2*c-L^2*n,?_⟩
    dsimp [U]
    linear_combination -L*hexact-2*hc
  have hy : U*n^5 ≡ A^3 [ZMOD S] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-A^2*k,?_⟩
    dsimp [U]
    linear_combination A^2*hk
  have hphi : phi (U*k) (U*n^5) ≡ phi (c*L-2*A^3) (A^3) [ZMOD S] := by
    unfold phi
    exact ((((((hx.pow 6).add ((hx.pow 5).mul hy)).add
      ((hx.pow 4).mul (hy.pow 2))).add ((hx.pow 3).mul (hy.pow 3))).add
      ((hx.pow 2).mul (hy.pow 4))).add (hx.mul (hy.pow 5))).add (hy.pow 6)
  have hscale : phi (U*k) (U*n^5) = U^6*phi k (n^5) := by unfold phi; ring
  rw [hscale] at hphi
  have hdiv : S ∣ U^6*phi k (n^5) ↔ S ∣ phi (c*L-2*A^3) (A^3) := by
    exact ⟨fun h => Int.modEq_zero_iff_dvd.mp (hphi.symm.trans (Int.modEq_zero_iff_dvd.mpr h)),
      fun h => Int.modEq_zero_iff_dvd.mp (hphi.trans (Int.modEq_zero_iff_dvd.mpr h))⟩
  exact (from_r4 hD hS₀ hS hn hk hcop).1.trans
    (Iff.trans ⟨fun h => dvd_mul_of_dvd_right h _,hU.symm.dvd_of_dvd_mul_left⟩ hdiv)

end LittleMimir.R4

namespace OMA.Forge.CertG2

private theorem Phi14_mul_succ :
    let Phi14 (x : Int) : Int :=
      x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
    ∀ (x : Int),
      (x + 1) * Phi14 x = x ^ 7 + 1 := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  change ∀ (x : Int),
        (x + 1) * Phi14 x = x ^ 7 + 1
  intro x
  unfold Phi14
  ring

private theorem Qt_mul_succ :
    let Qt (x t : Int) : Int :=
      7 * t - 21 * t ^ 2 + 35 * t ^ 3 - 35 * t ^ 4
      + 21 * t ^ 5 - 7 * t ^ 6 + t ^ 7 - 21 * x * t ^ 2
      + 70 * x * t ^ 3 - 105 * x * t ^ 4 + 84 * x * t ^ 5 - 35 * x * t ^ 6
      + 6 * x * t ^ 7 + 35 * x ^ 2 * t ^ 3 - 105 * x ^ 2 * t ^ 4 + 126 * x ^ 2 * t ^ 5
      - 70 * x ^ 2 * t ^ 6 + 15 * x ^ 2 * t ^ 7 - 35 * x ^ 3 * t ^ 4 + 84 * x ^ 3 * t ^ 5
      - 70 * x ^ 3 * t ^ 6 + 20 * x ^ 3 * t ^ 7 + 21 * x ^ 4 * t ^ 5 - 35 * x ^ 4 * t ^ 6
      + 15 * x ^ 4 * t ^ 7 - 7 * x ^ 5 * t ^ 6 + 6 * x ^ 5 * t ^ 7 + x ^ 6 * t ^ 7
    ∀ (x t : Int),
      (x + 1) * Qt x t = (t * (x + 1) - 1) ^ 7 + 1 := by
  let Qt (x t : Int) : Int :=
    7 * t - 21 * t ^ 2 + 35 * t ^ 3 - 35 * t ^ 4
    + 21 * t ^ 5 - 7 * t ^ 6 + t ^ 7 - 21 * x * t ^ 2
    + 70 * x * t ^ 3 - 105 * x * t ^ 4 + 84 * x * t ^ 5 - 35 * x * t ^ 6
    + 6 * x * t ^ 7 + 35 * x ^ 2 * t ^ 3 - 105 * x ^ 2 * t ^ 4 + 126 * x ^ 2 * t ^ 5
    - 70 * x ^ 2 * t ^ 6 + 15 * x ^ 2 * t ^ 7 - 35 * x ^ 3 * t ^ 4 + 84 * x ^ 3 * t ^ 5
    - 70 * x ^ 3 * t ^ 6 + 20 * x ^ 3 * t ^ 7 + 21 * x ^ 4 * t ^ 5 - 35 * x ^ 4 * t ^ 6
    + 15 * x ^ 4 * t ^ 7 - 7 * x ^ 5 * t ^ 6 + 6 * x ^ 5 * t ^ 7 + x ^ 6 * t ^ 7
  change ∀ (x t : Int),
        (x + 1) * Qt x t = (t * (x + 1) - 1) ^ 7 + 1
  intro x t
  unfold Qt
  ring

private theorem G2_bezout :
    let Phi14 (x : Int) : Int :=
      x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
    let Qt (x t : Int) : Int :=
      7 * t - 21 * t ^ 2 + 35 * t ^ 3 - 35 * t ^ 4
      + 21 * t ^ 5 - 7 * t ^ 6 + t ^ 7 - 21 * x * t ^ 2
      + 70 * x * t ^ 3 - 105 * x * t ^ 4 + 84 * x * t ^ 5 - 35 * x * t ^ 6
      + 6 * x * t ^ 7 + 35 * x ^ 2 * t ^ 3 - 105 * x ^ 2 * t ^ 4 + 126 * x ^ 2 * t ^ 5
      - 70 * x ^ 2 * t ^ 6 + 15 * x ^ 2 * t ^ 7 - 35 * x ^ 3 * t ^ 4 + 84 * x ^ 3 * t ^ 5
      - 70 * x ^ 3 * t ^ 6 + 20 * x ^ 3 * t ^ 7 + 21 * x ^ 4 * t ^ 5 - 35 * x ^ 4 * t ^ 6
      + 15 * x ^ 4 * t ^ 7 - 7 * x ^ 5 * t ^ 6 + 6 * x ^ 5 * t ^ 7 + x ^ 6 * t ^ 7
    let G2 (x t : Int) : Int :=
      -t + 6 * t ^ 2 - 17 * t ^ 3 + 30 * t ^ 4
      - 36 * t ^ 5 + 30 * t ^ 6 - 18 * t ^ 7 + 9 * t ^ 8
      - 4 * t ^ 9 + t ^ 10 + x * t ^ 2 - 9 * x * t ^ 3
      + 30 * x * t ^ 4 - 54 * x * t ^ 5 + 60 * x * t ^ 6 - 42 * x * t ^ 7
      + 18 * x * t ^ 8 - 5 * x * t ^ 9 + x * t ^ 10 - x ^ 2 * t ^ 3
      + 6 * x ^ 2 * t ^ 4 - 18 * x ^ 2 * t ^ 5 + 30 * x ^ 2 * t ^ 6 - 30 * x ^ 2 * t ^ 7
      + 18 * x ^ 2 * t ^ 8 - 6 * x ^ 2 * t ^ 9 + x ^ 2 * t ^ 10
    let A_G2 (x t : Int) : Int :=
      -6 * t ^ 7 + 18 * t ^ 8 + 9 * x * t ^ 8 - 18 * t ^ 9
      - 18 * x * t ^ 9 - 5 * x ^ 2 * t ^ 9 + 6 * t ^ 10 + 9 * x * t ^ 10
      + 5 * x ^ 2 * t ^ 10 + x ^ 3 * t ^ 10
    let B_G2 (x t : Int) : Int :=
      -1 + 3 * t - 2 * x * t - 3 * t ^ 2
      + 4 * x * t ^ 2 - 2 * x ^ 2 * t ^ 2 + t ^ 3 - 2 * x * t ^ 3
      + 2 * x ^ 2 * t ^ 3 - x ^ 3 * t ^ 3
    ∀ (x t : Int),
      7 * G2 x t = A_G2 x t * Phi14 x + B_G2 x t * Qt x t := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  let Qt (x t : Int) : Int :=
    7 * t - 21 * t ^ 2 + 35 * t ^ 3 - 35 * t ^ 4
    + 21 * t ^ 5 - 7 * t ^ 6 + t ^ 7 - 21 * x * t ^ 2
    + 70 * x * t ^ 3 - 105 * x * t ^ 4 + 84 * x * t ^ 5 - 35 * x * t ^ 6
    + 6 * x * t ^ 7 + 35 * x ^ 2 * t ^ 3 - 105 * x ^ 2 * t ^ 4 + 126 * x ^ 2 * t ^ 5
    - 70 * x ^ 2 * t ^ 6 + 15 * x ^ 2 * t ^ 7 - 35 * x ^ 3 * t ^ 4 + 84 * x ^ 3 * t ^ 5
    - 70 * x ^ 3 * t ^ 6 + 20 * x ^ 3 * t ^ 7 + 21 * x ^ 4 * t ^ 5 - 35 * x ^ 4 * t ^ 6
    + 15 * x ^ 4 * t ^ 7 - 7 * x ^ 5 * t ^ 6 + 6 * x ^ 5 * t ^ 7 + x ^ 6 * t ^ 7
  let G2 (x t : Int) : Int :=
    -t + 6 * t ^ 2 - 17 * t ^ 3 + 30 * t ^ 4
    - 36 * t ^ 5 + 30 * t ^ 6 - 18 * t ^ 7 + 9 * t ^ 8
    - 4 * t ^ 9 + t ^ 10 + x * t ^ 2 - 9 * x * t ^ 3
    + 30 * x * t ^ 4 - 54 * x * t ^ 5 + 60 * x * t ^ 6 - 42 * x * t ^ 7
    + 18 * x * t ^ 8 - 5 * x * t ^ 9 + x * t ^ 10 - x ^ 2 * t ^ 3
    + 6 * x ^ 2 * t ^ 4 - 18 * x ^ 2 * t ^ 5 + 30 * x ^ 2 * t ^ 6 - 30 * x ^ 2 * t ^ 7
    + 18 * x ^ 2 * t ^ 8 - 6 * x ^ 2 * t ^ 9 + x ^ 2 * t ^ 10
  let A_G2 (x t : Int) : Int :=
    -6 * t ^ 7 + 18 * t ^ 8 + 9 * x * t ^ 8 - 18 * t ^ 9
    - 18 * x * t ^ 9 - 5 * x ^ 2 * t ^ 9 + 6 * t ^ 10 + 9 * x * t ^ 10
    + 5 * x ^ 2 * t ^ 10 + x ^ 3 * t ^ 10
  let B_G2 (x t : Int) : Int :=
    -1 + 3 * t - 2 * x * t - 3 * t ^ 2
    + 4 * x * t ^ 2 - 2 * x ^ 2 * t ^ 2 + t ^ 3 - 2 * x * t ^ 3
    + 2 * x ^ 2 * t ^ 3 - x ^ 3 * t ^ 3
  change ∀ (x t : Int),
        7 * G2 x t = A_G2 x t * Phi14 x + B_G2 x t * Qt x t
  intro x t
  unfold G2 A_G2 B_G2 Phi14 Qt
  ring

private theorem Phi14_mod7_of_not_dvd :
    let Phi14 (x : Int) : Int :=
      x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
    ∀ (n : Int) (h : ¬ (7 ∣ n + 1)),
      ∃ u : Int, Phi14 n = 7 * u + 1 := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  change ∀ (n : Int) (h : ¬ (7 ∣ n + 1)),
        ∃ u : Int, Phi14 n = 7 * u + 1
  intro n h
  have hr : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 := by
    omega
  rcases hr with h0 | h1 | h2 | h3 | h4 | h5
  · set q : Int := n / 7
    have hn : n = 7 * q + 0 := by omega
    refine ⟨
      -q + 7 * q ^ 2 - 49 * q ^ 3 + 343 * q ^ 4
      - 2401 * q ^ 5 + 16807 * q ^ 6
      , ?_⟩
    rw [hn]; unfold Phi14; ring
  · set q : Int := n / 7
    have hn : n = 7 * q + 1 := by omega
    refine ⟨
      3 * q + 63 * q ^ 2 + 637 * q ^ 3 + 3773 * q ^ 4
      + 12005 * q ^ 5 + 16807 * q ^ 6
      , ?_⟩
    rw [hn]; unfold Phi14; ring
  · set q : Int := n / 7
    have hn : n = 7 * q + 2 := by omega
    refine ⟨
      6 + 135 * q + 1253 * q ^ 2 + 6223 * q ^ 3
      + 17493 * q ^ 4 + 26411 * q ^ 5 + 16807 * q ^ 6
      , ?_⟩
    rw [hn]; unfold Phi14; ring
  · set q : Int := n / 7
    have hn : n = 7 * q + 3 := by omega
    refine ⟨
      78 + 1139 * q + 6937 * q ^ 2 + 22589 * q ^ 3
      + 41503 * q ^ 4 + 40817 * q ^ 5 + 16807 * q ^ 6
      , ?_⟩
    rw [hn]; unfold Phi14; ring
  · set q : Int := n / 7
    have hn : n = 7 * q + 4 := by omega
    refine ⟨
      468 + 5079 * q + 22995 * q ^ 2 + 55615 * q ^ 3
      + 75803 * q ^ 4 + 55223 * q ^ 5 + 16807 * q ^ 6
      , ?_⟩
    rw [hn]; unfold Phi14; ring
  · set q : Int := n / 7
    have hn : n = 7 * q + 5 := by omega
    refine ⟨
      1860 + 16059 * q + 57827 * q ^ 2 + 111181 * q ^ 3
      + 120393 * q ^ 4 + 69629 * q ^ 5 + 16807 * q ^ 6
      , ?_⟩
    rw [hn]; unfold Phi14; ring

private theorem Phi14_mod7_of_dvd :
    let Phi14 (x : Int) : Int :=
      x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
    ∀ (n : Int) (h : 7 ∣ n + 1),
      ∃ v : Int, Phi14 n = 7 * (7 * v + 1) := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  change ∀ (n : Int) (h : 7 ∣ n + 1),
        ∃ v : Int, Phi14 n = 7 * (7 * v + 1)
  intro n h
  rcases h with ⟨m, hm⟩
  have hn : n = 7 * m - 1 := by omega
  refine ⟨
    -3 * m + 35 * m ^ 2 - 245 * m ^ 3 + 1029 * m ^ 4
    - 2401 * m ^ 5 + 2401 * m ^ 6
    , ?_⟩
  rw [hn]; unfold Phi14; ring

private theorem dvd_7_pow7_sub  (t : Int) : (7 : Int) ∣ t ^ 7 - t := by
  have hr : t % 7 = 0 ∨ t % 7 = 1 ∨ t % 7 = 2 ∨ t % 7 = 3 ∨ t % 7 = 4 ∨ t % 7 = 5 ∨ t % 7 = 6 := by
    omega
  set q : Int := t / 7
  rcases hr with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · have ht : t = 7 * q + 0 := by omega
    refine ⟨
      -q + 117649 * q ^ 7
      , ?_⟩
    rw [ht]; ring
  · have ht : t = 7 * q + 1 := by omega
    refine ⟨
      6 * q + 147 * q ^ 2 + 1715 * q ^ 3 + 12005 * q ^ 4
      + 50421 * q ^ 5 + 117649 * q ^ 6 + 117649 * q ^ 7
      , ?_⟩
    rw [ht]; ring
  · have ht : t = 7 * q + 2 := by omega
    refine ⟨
      18 + 447 * q + 4704 * q ^ 2 + 27440 * q ^ 3
      + 96040 * q ^ 4 + 201684 * q ^ 5 + 235298 * q ^ 6 + 117649 * q ^ 7
      , ?_⟩
    rw [ht]; ring
  · have ht : t = 7 * q + 3 := by omega
    refine ⟨
      312 + 5102 * q + 35721 * q ^ 2 + 138915 * q ^ 3
      + 324135 * q ^ 4 + 453789 * q ^ 5 + 352947 * q ^ 6 + 117649 * q ^ 7
      , ?_⟩
    rw [ht]; ring
  · have ht : t = 7 * q + 4 := by omega
    refine ⟨
      2340 + 28671 * q + 150528 * q ^ 2 + 439040 * q ^ 3
      + 768320 * q ^ 4 + 806736 * q ^ 5 + 470596 * q ^ 6 + 117649 * q ^ 7
      , ?_⟩
    rw [ht]; ring
  · have ht : t = 7 * q + 5 := by omega
    refine ⟨
      11160 + 109374 * q + 459375 * q ^ 2 + 1071875 * q ^ 3
      + 1500625 * q ^ 4 + 1260525 * q ^ 5 + 588245 * q ^ 6 + 117649 * q ^ 7
      , ?_⟩
    rw [ht]; ring
  · have ht : t = 7 * q + 6 := by omega
    refine ⟨
      39990 + 326591 * q + 1143072 * q ^ 2 + 2222640 * q ^ 3
      + 2593080 * q ^ 4 + 1815156 * q ^ 5 + 705894 * q ^ 6 + 117649 * q ^ 7
      , ?_⟩
    rw [ht]; ring

private theorem G2_dvd_7_of_dvd_succ :
    let G2 (x t : Int) : Int :=
      -t + 6 * t ^ 2 - 17 * t ^ 3 + 30 * t ^ 4
      - 36 * t ^ 5 + 30 * t ^ 6 - 18 * t ^ 7 + 9 * t ^ 8
      - 4 * t ^ 9 + t ^ 10 + x * t ^ 2 - 9 * x * t ^ 3
      + 30 * x * t ^ 4 - 54 * x * t ^ 5 + 60 * x * t ^ 6 - 42 * x * t ^ 7
      + 18 * x * t ^ 8 - 5 * x * t ^ 9 + x * t ^ 10 - x ^ 2 * t ^ 3
      + 6 * x ^ 2 * t ^ 4 - 18 * x ^ 2 * t ^ 5 + 30 * x ^ 2 * t ^ 6 - 30 * x ^ 2 * t ^ 7
      + 18 * x ^ 2 * t ^ 8 - 6 * x ^ 2 * t ^ 9 + x ^ 2 * t ^ 10
    ∀ (n t : Int) (h : 7 ∣ n + 1),
      7 ∣ G2 n t := by
  let G2 (x t : Int) : Int :=
    -t + 6 * t ^ 2 - 17 * t ^ 3 + 30 * t ^ 4
    - 36 * t ^ 5 + 30 * t ^ 6 - 18 * t ^ 7 + 9 * t ^ 8
    - 4 * t ^ 9 + t ^ 10 + x * t ^ 2 - 9 * x * t ^ 3
    + 30 * x * t ^ 4 - 54 * x * t ^ 5 + 60 * x * t ^ 6 - 42 * x * t ^ 7
    + 18 * x * t ^ 8 - 5 * x * t ^ 9 + x * t ^ 10 - x ^ 2 * t ^ 3
    + 6 * x ^ 2 * t ^ 4 - 18 * x ^ 2 * t ^ 5 + 30 * x ^ 2 * t ^ 6 - 30 * x ^ 2 * t ^ 7
    + 18 * x ^ 2 * t ^ 8 - 6 * x ^ 2 * t ^ 9 + x ^ 2 * t ^ 10
  change ∀ (n t : Int) (h : 7 ∣ n + 1),
        7 ∣ G2 n t
  intro n t h
  rcases h with ⟨m, hm⟩
  have hn : n = 7 * m - 1 := by omega
  obtain ⟨k, hk⟩ := dvd_7_pow7_sub t
  refine ⟨k * (t ^ 3 - 5 * t ^ 2 + 9 * t - 6) + (
    -t + 2 * t ^ 2 - 2 * t ^ 3 + t ^ 4
    + m * t ^ 2 - 7 * m * t ^ 3 + 18 * m * t ^ 4 - 18 * m * t ^ 5
    + 18 * m * t ^ 7 - 18 * m * t ^ 8 + 7 * m * t ^ 9 - m * t ^ 10
    - 7 * m ^ 2 * t ^ 3 + 42 * m ^ 2 * t ^ 4 - 126 * m ^ 2 * t ^ 5 + 210 * m ^ 2 * t ^ 6
    - 210 * m ^ 2 * t ^ 7 + 126 * m ^ 2 * t ^ 8 - 42 * m ^ 2 * t ^ 9 + 7 * m ^ 2 * t ^ 10
    ), ?_⟩
  have hsplit : G2 (7 * m - 1) t =
      (t ^ 7 - t) * (t ^ 3 - 5 * t ^ 2 + 9 * t - 6) + 7 * (
    -t + 2 * t ^ 2 - 2 * t ^ 3 + t ^ 4
    + m * t ^ 2 - 7 * m * t ^ 3 + 18 * m * t ^ 4 - 18 * m * t ^ 5
    + 18 * m * t ^ 7 - 18 * m * t ^ 8 + 7 * m * t ^ 9 - m * t ^ 10
    - 7 * m ^ 2 * t ^ 3 + 42 * m ^ 2 * t ^ 4 - 126 * m ^ 2 * t ^ 5 + 210 * m ^ 2 * t ^ 6
    - 210 * m ^ 2 * t ^ 7 + 126 * m ^ 2 * t ^ 8 - 42 * m ^ 2 * t ^ 9 + 7 * m ^ 2 * t ^ 10
      ) := by
    unfold G2
    ring
  rw [hn, hsplit, hk]
  ring

private theorem Phi14_dvd_G2 :
    let Phi14 (x : Int) : Int :=
      x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
    let Qt (x t : Int) : Int :=
      7 * t - 21 * t ^ 2 + 35 * t ^ 3 - 35 * t ^ 4
      + 21 * t ^ 5 - 7 * t ^ 6 + t ^ 7 - 21 * x * t ^ 2
      + 70 * x * t ^ 3 - 105 * x * t ^ 4 + 84 * x * t ^ 5 - 35 * x * t ^ 6
      + 6 * x * t ^ 7 + 35 * x ^ 2 * t ^ 3 - 105 * x ^ 2 * t ^ 4 + 126 * x ^ 2 * t ^ 5
      - 70 * x ^ 2 * t ^ 6 + 15 * x ^ 2 * t ^ 7 - 35 * x ^ 3 * t ^ 4 + 84 * x ^ 3 * t ^ 5
      - 70 * x ^ 3 * t ^ 6 + 20 * x ^ 3 * t ^ 7 + 21 * x ^ 4 * t ^ 5 - 35 * x ^ 4 * t ^ 6
      + 15 * x ^ 4 * t ^ 7 - 7 * x ^ 5 * t ^ 6 + 6 * x ^ 5 * t ^ 7 + x ^ 6 * t ^ 7
    let G2 (x t : Int) : Int :=
      -t + 6 * t ^ 2 - 17 * t ^ 3 + 30 * t ^ 4
      - 36 * t ^ 5 + 30 * t ^ 6 - 18 * t ^ 7 + 9 * t ^ 8
      - 4 * t ^ 9 + t ^ 10 + x * t ^ 2 - 9 * x * t ^ 3
      + 30 * x * t ^ 4 - 54 * x * t ^ 5 + 60 * x * t ^ 6 - 42 * x * t ^ 7
      + 18 * x * t ^ 8 - 5 * x * t ^ 9 + x * t ^ 10 - x ^ 2 * t ^ 3
      + 6 * x ^ 2 * t ^ 4 - 18 * x ^ 2 * t ^ 5 + 30 * x ^ 2 * t ^ 6 - 30 * x ^ 2 * t ^ 7
      + 18 * x ^ 2 * t ^ 8 - 6 * x ^ 2 * t ^ 9 + x ^ 2 * t ^ 10
    ∀ (n t : Int) (hQ : Phi14 n ∣ Qt n t),
      Phi14 n ∣ G2 n t := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  let Qt (x t : Int) : Int :=
    7 * t - 21 * t ^ 2 + 35 * t ^ 3 - 35 * t ^ 4
    + 21 * t ^ 5 - 7 * t ^ 6 + t ^ 7 - 21 * x * t ^ 2
    + 70 * x * t ^ 3 - 105 * x * t ^ 4 + 84 * x * t ^ 5 - 35 * x * t ^ 6
    + 6 * x * t ^ 7 + 35 * x ^ 2 * t ^ 3 - 105 * x ^ 2 * t ^ 4 + 126 * x ^ 2 * t ^ 5
    - 70 * x ^ 2 * t ^ 6 + 15 * x ^ 2 * t ^ 7 - 35 * x ^ 3 * t ^ 4 + 84 * x ^ 3 * t ^ 5
    - 70 * x ^ 3 * t ^ 6 + 20 * x ^ 3 * t ^ 7 + 21 * x ^ 4 * t ^ 5 - 35 * x ^ 4 * t ^ 6
    + 15 * x ^ 4 * t ^ 7 - 7 * x ^ 5 * t ^ 6 + 6 * x ^ 5 * t ^ 7 + x ^ 6 * t ^ 7
  let G2 (x t : Int) : Int :=
    -t + 6 * t ^ 2 - 17 * t ^ 3 + 30 * t ^ 4
    - 36 * t ^ 5 + 30 * t ^ 6 - 18 * t ^ 7 + 9 * t ^ 8
    - 4 * t ^ 9 + t ^ 10 + x * t ^ 2 - 9 * x * t ^ 3
    + 30 * x * t ^ 4 - 54 * x * t ^ 5 + 60 * x * t ^ 6 - 42 * x * t ^ 7
    + 18 * x * t ^ 8 - 5 * x * t ^ 9 + x * t ^ 10 - x ^ 2 * t ^ 3
    + 6 * x ^ 2 * t ^ 4 - 18 * x ^ 2 * t ^ 5 + 30 * x ^ 2 * t ^ 6 - 30 * x ^ 2 * t ^ 7
    + 18 * x ^ 2 * t ^ 8 - 6 * x ^ 2 * t ^ 9 + x ^ 2 * t ^ 10
  let A_G2 (x t : Int) : Int :=
    -6 * t ^ 7 + 18 * t ^ 8 + 9 * x * t ^ 8 - 18 * t ^ 9
    - 18 * x * t ^ 9 - 5 * x ^ 2 * t ^ 9 + 6 * t ^ 10 + 9 * x * t ^ 10
    + 5 * x ^ 2 * t ^ 10 + x ^ 3 * t ^ 10
  let B_G2 (x t : Int) : Int :=
    -1 + 3 * t - 2 * x * t - 3 * t ^ 2
    + 4 * x * t ^ 2 - 2 * x ^ 2 * t ^ 2 + t ^ 3 - 2 * x * t ^ 3
    + 2 * x ^ 2 * t ^ 3 - x ^ 3 * t ^ 3
  change ∀ (n t : Int) (hQ : Phi14 n ∣ Qt n t),
        Phi14 n ∣ G2 n t
  intro n t hQ
  rcases hQ with ⟨q, hq⟩
  have h7 : 7 * G2 n t = Phi14 n * (A_G2 n t + B_G2 n t * q) := by
    calc 7 * G2 n t
        = A_G2 n t * Phi14 n + B_G2 n t * Qt n t := G2_bezout n t
      _ = A_G2 n t * Phi14 n + B_G2 n t * (Phi14 n * q) := by rw [hq]
      _ = Phi14 n * (A_G2 n t + B_G2 n t * q) := by ring
  by_cases h7n : (7 : Int) ∣ n + 1
  · obtain ⟨v, hv⟩ := Phi14_mod7_of_dvd n h7n
    obtain ⟨g', hg'⟩ := G2_dvd_7_of_dvd_succ n t h7n
    change G2 n t = 7 * g' at hg'
    change Phi14 n = 7 * (7 * v + 1) at hv
    have h7' : 7 * (7 * g') = 7 * ((7 * v + 1) * (A_G2 n t + B_G2 n t * q)) := by
      calc 7 * (7 * g')
          = 7 * G2 n t := by rw [hg']
        _ = Phi14 n * (A_G2 n t + B_G2 n t * q) := h7
        _ = 7 * ((7 * v + 1) * (A_G2 n t + B_G2 n t * q)) := by rw [hv]; ring
    have hcancel : 7 * g' = (7 * v + 1) * (A_G2 n t + B_G2 n t * q) := by linarith
    refine ⟨g' - v * (A_G2 n t + B_G2 n t * q), ?_⟩
    calc G2 n t
        = 7 * g' := hg'
      _ = 7 * ((7 * v + 1) * g' - v * (7 * g')) := by ring
      _ = 7 * ((7 * v + 1) * g' - v * ((7 * v + 1) * (A_G2 n t + B_G2 n t * q))) := by rw [hcancel]
      _ = Phi14 n * (g' - v * (A_G2 n t + B_G2 n t * q)) := by rw [hv]; ring
  · obtain ⟨u, hu⟩ := Phi14_mod7_of_not_dvd n h7n
    refine ⟨G2 n t - u * (A_G2 n t + B_G2 n t * q), ?_⟩
    calc G2 n t
        = (7 * u + 1) * G2 n t - u * (7 * G2 n t) := by ring
      _ = Phi14 n * G2 n t - u * (Phi14 n * (A_G2 n t + B_G2 n t * q)) := by rw [← hu, h7]
      _ = Phi14 n * (G2 n t - u * (A_G2 n t + B_G2 n t * q)) := by ring

private theorem G2_pos :
    let G2 (x t : Int) : Int :=
      -t + 6 * t ^ 2 - 17 * t ^ 3 + 30 * t ^ 4
      - 36 * t ^ 5 + 30 * t ^ 6 - 18 * t ^ 7 + 9 * t ^ 8
      - 4 * t ^ 9 + t ^ 10 + x * t ^ 2 - 9 * x * t ^ 3
      + 30 * x * t ^ 4 - 54 * x * t ^ 5 + 60 * x * t ^ 6 - 42 * x * t ^ 7
      + 18 * x * t ^ 8 - 5 * x * t ^ 9 + x * t ^ 10 - x ^ 2 * t ^ 3
      + 6 * x ^ 2 * t ^ 4 - 18 * x ^ 2 * t ^ 5 + 30 * x ^ 2 * t ^ 6 - 30 * x ^ 2 * t ^ 7
      + 18 * x ^ 2 * t ^ 8 - 6 * x ^ 2 * t ^ 9 + x ^ 2 * t ^ 10
    ∀ (n t : Int) (hn : 0 ≤ n) (ht : 2 ≤ t),
      0 < G2 n t := by
  let G2 (x t : Int) : Int :=
    -t + 6 * t ^ 2 - 17 * t ^ 3 + 30 * t ^ 4
    - 36 * t ^ 5 + 30 * t ^ 6 - 18 * t ^ 7 + 9 * t ^ 8
    - 4 * t ^ 9 + t ^ 10 + x * t ^ 2 - 9 * x * t ^ 3
    + 30 * x * t ^ 4 - 54 * x * t ^ 5 + 60 * x * t ^ 6 - 42 * x * t ^ 7
    + 18 * x * t ^ 8 - 5 * x * t ^ 9 + x * t ^ 10 - x ^ 2 * t ^ 3
    + 6 * x ^ 2 * t ^ 4 - 18 * x ^ 2 * t ^ 5 + 30 * x ^ 2 * t ^ 6 - 30 * x ^ 2 * t ^ 7
    + 18 * x ^ 2 * t ^ 8 - 6 * x ^ 2 * t ^ 9 + x ^ 2 * t ^ 10
  change ∀ (n t : Int) (hn : 0 ≤ n) (ht : 2 ≤ t),
        0 < G2 n t
  intro n t hn ht
  set u : Int := t - 2
  have hu : 0 ≤ u := by omega
  have htu : t = u + 2 := by omega
  have heq : G2 n (u + 2) =
    110 + 715 * u + 2064 * u ^ 2 + 3487 * u ^ 3
    + 3822 * u ^ 4 + 2844 * u ^ 5 + 1458 * u ^ 6 + 510 * u ^ 7
    + 117 * u ^ 8 + 16 * u ^ 9 + u ^ 10 + 220 * n
    + 1272 * n * u + 3259 * n * u ^ 2 + 4887 * n * u ^ 3 + 4770 * n * u ^ 4
    + 3186 * n * u ^ 5 + 1488 * n * u ^ 6 + 486 * n * u ^ 7 + 108 * n * u ^ 8
    + 15 * n * u ^ 9 + n * u ^ 10 + 152 * n ^ 2 + 788 * n ^ 2 * u
    + 1866 * n ^ 2 * u ^ 2 + 2687 * n ^ 2 * u ^ 3 + 2634 * n ^ 2 * u ^ 4 + 1854 * n ^ 2 * u ^ 5
    + 954 * n ^ 2 * u ^ 6 + 354 * n ^ 2 * u ^ 7 + 90 * n ^ 2 * u ^ 8 + 14 * n ^ 2 * u ^ 9
    + n ^ 2 * u ^ 10 := by
    unfold G2
    ring
  rw [htu, heq]
  positivity

private theorem G2_lt_bound :
    let G2 (x t : Int) : Int :=
      -t + 6 * t ^ 2 - 17 * t ^ 3 + 30 * t ^ 4
      - 36 * t ^ 5 + 30 * t ^ 6 - 18 * t ^ 7 + 9 * t ^ 8
      - 4 * t ^ 9 + t ^ 10 + x * t ^ 2 - 9 * x * t ^ 3
      + 30 * x * t ^ 4 - 54 * x * t ^ 5 + 60 * x * t ^ 6 - 42 * x * t ^ 7
      + 18 * x * t ^ 8 - 5 * x * t ^ 9 + x * t ^ 10 - x ^ 2 * t ^ 3
      + 6 * x ^ 2 * t ^ 4 - 18 * x ^ 2 * t ^ 5 + 30 * x ^ 2 * t ^ 6 - 30 * x ^ 2 * t ^ 7
      + 18 * x ^ 2 * t ^ 8 - 6 * x ^ 2 * t ^ 9 + x ^ 2 * t ^ 10
    ∀ (n t : Int) (hn : 0 ≤ n) (ht : 2 ≤ t),
      G2 n t < (n ^ 2 + n + 1) * t ^ 10 := by
  let G2 (x t : Int) : Int :=
    -t + 6 * t ^ 2 - 17 * t ^ 3 + 30 * t ^ 4
    - 36 * t ^ 5 + 30 * t ^ 6 - 18 * t ^ 7 + 9 * t ^ 8
    - 4 * t ^ 9 + t ^ 10 + x * t ^ 2 - 9 * x * t ^ 3
    + 30 * x * t ^ 4 - 54 * x * t ^ 5 + 60 * x * t ^ 6 - 42 * x * t ^ 7
    + 18 * x * t ^ 8 - 5 * x * t ^ 9 + x * t ^ 10 - x ^ 2 * t ^ 3
    + 6 * x ^ 2 * t ^ 4 - 18 * x ^ 2 * t ^ 5 + 30 * x ^ 2 * t ^ 6 - 30 * x ^ 2 * t ^ 7
    + 18 * x ^ 2 * t ^ 8 - 6 * x ^ 2 * t ^ 9 + x ^ 2 * t ^ 10
  change ∀ (n t : Int) (hn : 0 ≤ n) (ht : 2 ≤ t),
        G2 n t < (n ^ 2 + n + 1) * t ^ 10
  intro n t hn ht
  set u : Int := t - 2
  have hu : 0 ≤ u := by omega
  have htu : t = u + 2 := by omega
  have heq : (n ^ 2 + n + 1) * (u + 2) ^ 10 - G2 n (u + 2) =
    914 + 4405 * u + 9456 * u ^ 2 + 11873 * u ^ 3
    + 9618 * u ^ 4 + 5220 * u ^ 5 + 1902 * u ^ 6 + 450 * u ^ 7
    + 63 * u ^ 8 + 4 * u ^ 9 + 804 * n + 3848 * n * u
    + 8261 * n * u ^ 2 + 10473 * n * u ^ 3 + 8670 * n * u ^ 4 + 4878 * n * u ^ 5
    + 1872 * n * u ^ 6 + 474 * n * u ^ 7 + 72 * n * u ^ 8 + 5 * n * u ^ 9
    + 872 * n ^ 2 + 4332 * n ^ 2 * u + 9654 * n ^ 2 * u ^ 2 + 12673 * n ^ 2 * u ^ 3
    + 10806 * n ^ 2 * u ^ 4 + 6210 * n ^ 2 * u ^ 5 + 2406 * n ^ 2 * u ^ 6 + 606 * n ^ 2 * u ^ 7
    + 90 * n ^ 2 * u ^ 8 + 6 * n ^ 2 * u ^ 9 := by
    unfold G2
    ring
  have hpos : 0 < (n ^ 2 + n + 1) * (u + 2) ^ 10 - G2 n (u + 2) := by
    rw [heq]
    positivity
  rw [htu]
  linarith

private theorem Phi14_pos :
    let Phi14 (x : Int) : Int :=
      x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
    ∀ (n : Int) (hn : 2 ≤ n),
      0 < Phi14 n := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  change ∀ (n : Int) (hn : 2 ≤ n),
        0 < Phi14 n
  intro n hn
  set m : Int := n - 2
  have hm : 0 ≤ m := by omega
  have hnm : n = m + 2 := by omega
  have heq : Phi14 (m + 2) =
    43 + 135 * m + 179 * m ^ 2 + 127 * m ^ 3
    + 51 * m ^ 4 + 11 * m ^ 5 + m ^ 6 := by
    unfold Phi14
    ring
  rw [hnm, heq]
  positivity

private theorem Phi14_gt_rhs :
    let Phi14 (x : Int) : Int :=
      x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
    ∀ (n : Int) (hn : 2 ≤ n),
      (n ^ 2 + n + 1) * (n - 1) ^ 4 < Phi14 n := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  change ∀ (n : Int) (hn : 2 ≤ n),
        (n ^ 2 + n + 1) * (n - 1) ^ 4 < Phi14 n
  intro n hn
  set m : Int := n - 2
  have hm : 0 ≤ m := by omega
  have hnm : n = m + 2 := by omega
  have heq : Phi14 (m + 2) - ((m + 2) ^ 2 + (m + 2) + 1) * ((m + 2) - 1) ^ 4 =
    36 + 102 * m + 116 * m ^ 2 + 65 * m ^ 3
    + 18 * m ^ 4 + 2 * m ^ 5 := by
    unfold Phi14
    ring
  have hpos : 0 < Phi14 (m + 2) - ((m + 2) ^ 2 + (m + 2) + 1) * ((m + 2) - 1) ^ 4 := by
    rw [heq]
    positivity
  rw [hnm]
  linarith

private theorem main_G2_int :
    let Phi14 (x : Int) : Int :=
      x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
    let Qt (x t : Int) : Int :=
      7 * t - 21 * t ^ 2 + 35 * t ^ 3 - 35 * t ^ 4
      + 21 * t ^ 5 - 7 * t ^ 6 + t ^ 7 - 21 * x * t ^ 2
      + 70 * x * t ^ 3 - 105 * x * t ^ 4 + 84 * x * t ^ 5 - 35 * x * t ^ 6
      + 6 * x * t ^ 7 + 35 * x ^ 2 * t ^ 3 - 105 * x ^ 2 * t ^ 4 + 126 * x ^ 2 * t ^ 5
      - 70 * x ^ 2 * t ^ 6 + 15 * x ^ 2 * t ^ 7 - 35 * x ^ 3 * t ^ 4 + 84 * x ^ 3 * t ^ 5
      - 70 * x ^ 3 * t ^ 6 + 20 * x ^ 3 * t ^ 7 + 21 * x ^ 4 * t ^ 5 - 35 * x ^ 4 * t ^ 6
      + 15 * x ^ 4 * t ^ 7 - 7 * x ^ 5 * t ^ 6 + 6 * x ^ 5 * t ^ 7 + x ^ 6 * t ^ 7
    ∀ (n t : Int) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hQ : Phi14 n ∣ Qt n t),
      (n - 1) ^ 2 < t ^ 5 := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  let Qt (x t : Int) : Int :=
    7 * t - 21 * t ^ 2 + 35 * t ^ 3 - 35 * t ^ 4
    + 21 * t ^ 5 - 7 * t ^ 6 + t ^ 7 - 21 * x * t ^ 2
    + 70 * x * t ^ 3 - 105 * x * t ^ 4 + 84 * x * t ^ 5 - 35 * x * t ^ 6
    + 6 * x * t ^ 7 + 35 * x ^ 2 * t ^ 3 - 105 * x ^ 2 * t ^ 4 + 126 * x ^ 2 * t ^ 5
    - 70 * x ^ 2 * t ^ 6 + 15 * x ^ 2 * t ^ 7 - 35 * x ^ 3 * t ^ 4 + 84 * x ^ 3 * t ^ 5
    - 70 * x ^ 3 * t ^ 6 + 20 * x ^ 3 * t ^ 7 + 21 * x ^ 4 * t ^ 5 - 35 * x ^ 4 * t ^ 6
    + 15 * x ^ 4 * t ^ 7 - 7 * x ^ 5 * t ^ 6 + 6 * x ^ 5 * t ^ 7 + x ^ 6 * t ^ 7
  let G2 (x t : Int) : Int :=
    -t + 6 * t ^ 2 - 17 * t ^ 3 + 30 * t ^ 4
    - 36 * t ^ 5 + 30 * t ^ 6 - 18 * t ^ 7 + 9 * t ^ 8
    - 4 * t ^ 9 + t ^ 10 + x * t ^ 2 - 9 * x * t ^ 3
    + 30 * x * t ^ 4 - 54 * x * t ^ 5 + 60 * x * t ^ 6 - 42 * x * t ^ 7
    + 18 * x * t ^ 8 - 5 * x * t ^ 9 + x * t ^ 10 - x ^ 2 * t ^ 3
    + 6 * x ^ 2 * t ^ 4 - 18 * x ^ 2 * t ^ 5 + 30 * x ^ 2 * t ^ 6 - 30 * x ^ 2 * t ^ 7
    + 18 * x ^ 2 * t ^ 8 - 6 * x ^ 2 * t ^ 9 + x ^ 2 * t ^ 10
  change ∀ (n t : Int) (hn : 2 ≤ n) (ht : 2 ≤ t)
      (hQ : Phi14 n ∣ Qt n t),
        (n - 1) ^ 2 < t ^ 5
  intro n t hn ht hQ
  have hdiv : Phi14 n ∣ G2 n t := Phi14_dvd_G2 n t hQ
  have hgpos : 0 < G2 n t := G2_pos n t (by omega) ht
  have hppos : 0 < Phi14 n := Phi14_pos n hn
  have hle : Phi14 n ≤ G2 n t := by
    rcases hdiv with ⟨q, hq⟩
    have hqpos : 0 < q := pos_of_mul_pos_right (hq ▸ hgpos) (le_of_lt hppos)
    have hq1 : 1 ≤ q := by omega
    have := mul_le_mul_of_nonneg_left hq1 (le_of_lt hppos)
    linarith
  have hlt : G2 n t < (n ^ 2 + n + 1) * t ^ 10 := G2_lt_bound n t (by omega) ht
  have hphi : (n ^ 2 + n + 1) * (n - 1) ^ 4 < Phi14 n := Phi14_gt_rhs n hn
  have hquad : 0 < n ^ 2 + n + 1 := by nlinarith
  have hprod : (n ^ 2 + n + 1) * (n - 1) ^ 4 < (n ^ 2 + n + 1) * t ^ 10 := by linarith
  have h410 : (n - 1) ^ 4 < t ^ 10 := lt_of_mul_lt_mul_left hprod (le_of_lt hquad)
  have hsq : ((n - 1) ^ 2) ^ 2 < (t ^ 5) ^ 2 := by
    calc ((n - 1) ^ 2) ^ 2 = (n - 1) ^ 4 := by ring
      _ < t ^ 10 := h410
      _ = (t ^ 5) ^ 2 := by ring
  have h1 : 0 ≤ (n - 1) ^ 2 := by positivity
  have h2 : 0 ≤ t ^ 5 := by positivity
  by_contra hge
  push_neg at hge
  have hsq_ge : (t ^ 5) ^ 2 ≤ ((n - 1) ^ 2) ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul hge hge h2 h1
  linarith

private theorem main_G2_nat  (n k : Nat) (hn : 2 ≤ n) (hnk : n < k)
    (hd1 : (n + 1) ∣ (k + 1)) (hd7 : (n ^ 7 + 1) ∣ (k ^ 7 + 1)) :
    (n + 1) ^ 5 * (n - 1) ^ 2 < (k + 1) ^ 5 := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  let Qt (x t : Int) : Int :=
    7 * t - 21 * t ^ 2 + 35 * t ^ 3 - 35 * t ^ 4
    + 21 * t ^ 5 - 7 * t ^ 6 + t ^ 7 - 21 * x * t ^ 2
    + 70 * x * t ^ 3 - 105 * x * t ^ 4 + 84 * x * t ^ 5 - 35 * x * t ^ 6
    + 6 * x * t ^ 7 + 35 * x ^ 2 * t ^ 3 - 105 * x ^ 2 * t ^ 4 + 126 * x ^ 2 * t ^ 5
    - 70 * x ^ 2 * t ^ 6 + 15 * x ^ 2 * t ^ 7 - 35 * x ^ 3 * t ^ 4 + 84 * x ^ 3 * t ^ 5
    - 70 * x ^ 3 * t ^ 6 + 20 * x ^ 3 * t ^ 7 + 21 * x ^ 4 * t ^ 5 - 35 * x ^ 4 * t ^ 6
    + 15 * x ^ 4 * t ^ 7 - 7 * x ^ 5 * t ^ 6 + 6 * x ^ 5 * t ^ 7 + x ^ 6 * t ^ 7
  rcases hd1 with ⟨t, ht⟩
  rcases hd7 with ⟨J, hJ⟩
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht1 : t ≤ 1 := by omega
    have hk1 : k + 1 ≤ n + 1 := by nlinarith
    omega
  have hQt : Phi14 (n : Int) ∣ Qt (n : Int) (t : Int) := by
    refine ⟨(J : Int), ?_⟩
    have hmul : ((n : Int) + 1) * Qt (n : Int) (t : Int) =
        ((n : Int) + 1) * (Phi14 (n : Int) * (J : Int)) := by
      have ht_int : (k : Int) + 1 = ((n : Int) + 1) * (t : Int) := by exact_mod_cast ht
      have hk_int : (t : Int) * ((n : Int) + 1) - 1 = (k : Int) := by
        calc (t : Int) * ((n : Int) + 1) - 1 = ((n : Int) + 1) * (t : Int) - 1 := by ring
          _ = ((k : Int) + 1) - 1 := by rw [← ht_int]
          _ = (k : Int) := by ring
      have hJ_int : (k : Int) ^ 7 + 1 = ((n : Int) ^ 7 + 1) * (J : Int) := by exact_mod_cast hJ
      calc ((n : Int) + 1) * Qt (n : Int) (t : Int)
          = ((t : Int) * ((n : Int) + 1) - 1) ^ 7 + 1 := Qt_mul_succ (n : Int) (t : Int)
        _ = (k : Int) ^ 7 + 1 := by rw [hk_int]
        _ = ((n : Int) ^ 7 + 1) * (J : Int) := hJ_int
        _ = ((n : Int) + 1) * Phi14 (n : Int) * (J : Int) := by rw [← Phi14_mul_succ (n : Int)]
        _ = ((n : Int) + 1) * (Phi14 (n : Int) * (J : Int)) := by ring
    have hnp : (n : Int) + 1 ≠ 0 := by omega
    exact mul_left_cancel₀ hnp hmul
  have hmain : ((n : Int) - 1) ^ 2 < (t : Int) ^ 5 :=
    main_G2_int (n : Int) (t : Int) (by omega) (by omega) hQt
  have hmain_nat : (n - 1) ^ 2 < t ^ 5 := by
    have hsub : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    have hmain' : ((n - 1 : Nat) : Int) ^ 2 < (t : Int) ^ 5 := by rw [hsub]; exact hmain
    exact_mod_cast hmain'
  have hnp5 : 0 < (n + 1) ^ 5 := by positivity
  calc (n + 1) ^ 5 * (n - 1) ^ 2
      < (n + 1) ^ 5 * t ^ 5 := Nat.mul_lt_mul_of_pos_left hmain_nat hnp5
    _ = ((n + 1) * t) ^ 5 := by ring
    _ = (k + 1) ^ 5 := by rw [← ht]

end OMA.Forge.CertG2

namespace OMA.Forge.CertGeneralH

private theorem Phi14_mul_succ :
    let Phi14 (x : Int) : Int :=
      x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
    ∀ (x : Int),
      (x + 1) * Phi14 x = x ^ 7 + 1 := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  change ∀ (x : Int),
        (x + 1) * Phi14 x = x ^ 7 + 1
  intro x
  unfold Phi14
  ring

private theorem Qvu_mul_succ :
    let Qvu (x v u : Int) : Int :=
      7 * v * u ^ 6 - 21 * v ^ 2 * u ^ 5 + 35 * v ^ 3 * u ^ 4 - 35 * v ^ 4 * u ^ 3
      + 21 * v ^ 5 * u ^ 2 - 7 * v ^ 6 * u + v ^ 7 - 21 * x * v ^ 2 * u ^ 5
      + 70 * x * v ^ 3 * u ^ 4 - 105 * x * v ^ 4 * u ^ 3 + 84 * x * v ^ 5 * u ^ 2 - 35 * x * v ^ 6 * u
      + 6 * x * v ^ 7 + 35 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3 + 126 * x ^ 2 * v ^ 5 * u ^ 2
      - 70 * x ^ 2 * v ^ 6 * u + 15 * x ^ 2 * v ^ 7 - 35 * x ^ 3 * v ^ 4 * u ^ 3 + 84 * x ^ 3 * v ^ 5 * u ^ 2
      - 70 * x ^ 3 * v ^ 6 * u + 20 * x ^ 3 * v ^ 7 + 21 * x ^ 4 * v ^ 5 * u ^ 2 - 35 * x ^ 4 * v ^ 6 * u
      + 15 * x ^ 4 * v ^ 7 - 7 * x ^ 5 * v ^ 6 * u + 6 * x ^ 5 * v ^ 7 + x ^ 6 * v ^ 7
    ∀ (x v u : Int),
      (x + 1) * Qvu x v u = (v * (x + 1) - u) ^ 7 + u ^ 7 := by
  let Qvu (x v u : Int) : Int :=
    7 * v * u ^ 6 - 21 * v ^ 2 * u ^ 5 + 35 * v ^ 3 * u ^ 4 - 35 * v ^ 4 * u ^ 3
    + 21 * v ^ 5 * u ^ 2 - 7 * v ^ 6 * u + v ^ 7 - 21 * x * v ^ 2 * u ^ 5
    + 70 * x * v ^ 3 * u ^ 4 - 105 * x * v ^ 4 * u ^ 3 + 84 * x * v ^ 5 * u ^ 2 - 35 * x * v ^ 6 * u
    + 6 * x * v ^ 7 + 35 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3 + 126 * x ^ 2 * v ^ 5 * u ^ 2
    - 70 * x ^ 2 * v ^ 6 * u + 15 * x ^ 2 * v ^ 7 - 35 * x ^ 3 * v ^ 4 * u ^ 3 + 84 * x ^ 3 * v ^ 5 * u ^ 2
    - 70 * x ^ 3 * v ^ 6 * u + 20 * x ^ 3 * v ^ 7 + 21 * x ^ 4 * v ^ 5 * u ^ 2 - 35 * x ^ 4 * v ^ 6 * u
    + 15 * x ^ 4 * v ^ 7 - 7 * x ^ 5 * v ^ 6 * u + 6 * x ^ 5 * v ^ 7 + x ^ 6 * v ^ 7
  change ∀ (x v u : Int),
        (x + 1) * Qvu x v u = (v * (x + 1) - u) ^ 7 + u ^ 7
  intro x v u
  unfold Qvu
  ring

private theorem R0_identity :
    let Phi14 (x : Int) : Int :=
      x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
    let Qvu (x v u : Int) : Int :=
      7 * v * u ^ 6 - 21 * v ^ 2 * u ^ 5 + 35 * v ^ 3 * u ^ 4 - 35 * v ^ 4 * u ^ 3
      + 21 * v ^ 5 * u ^ 2 - 7 * v ^ 6 * u + v ^ 7 - 21 * x * v ^ 2 * u ^ 5
      + 70 * x * v ^ 3 * u ^ 4 - 105 * x * v ^ 4 * u ^ 3 + 84 * x * v ^ 5 * u ^ 2 - 35 * x * v ^ 6 * u
      + 6 * x * v ^ 7 + 35 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3 + 126 * x ^ 2 * v ^ 5 * u ^ 2
      - 70 * x ^ 2 * v ^ 6 * u + 15 * x ^ 2 * v ^ 7 - 35 * x ^ 3 * v ^ 4 * u ^ 3 + 84 * x ^ 3 * v ^ 5 * u ^ 2
      - 70 * x ^ 3 * v ^ 6 * u + 20 * x ^ 3 * v ^ 7 + 21 * x ^ 4 * v ^ 5 * u ^ 2 - 35 * x ^ 4 * v ^ 6 * u
      + 15 * x ^ 4 * v ^ 7 - 7 * x ^ 5 * v ^ 6 * u + 6 * x ^ 5 * v ^ 7 + x ^ 6 * v ^ 7
    let R0 (x v u : Int) : Int :=
      7 * v * u ^ 6 - 21 * v ^ 2 * u ^ 5 + 35 * v ^ 3 * u ^ 4 - 35 * v ^ 4 * u ^ 3
      + 21 * v ^ 5 * u ^ 2 - 7 * v ^ 6 * u - 21 * x * v ^ 2 * u ^ 5 + 70 * x * v ^ 3 * u ^ 4
      - 105 * x * v ^ 4 * u ^ 3 + 84 * x * v ^ 5 * u ^ 2 - 35 * x * v ^ 6 * u + 7 * x * v ^ 7
      + 35 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3 + 126 * x ^ 2 * v ^ 5 * u ^ 2 - 70 * x ^ 2 * v ^ 6 * u
      + 14 * x ^ 2 * v ^ 7 - 35 * x ^ 3 * v ^ 4 * u ^ 3 + 84 * x ^ 3 * v ^ 5 * u ^ 2 - 70 * x ^ 3 * v ^ 6 * u
      + 21 * x ^ 3 * v ^ 7 + 21 * x ^ 4 * v ^ 5 * u ^ 2 - 35 * x ^ 4 * v ^ 6 * u + 14 * x ^ 4 * v ^ 7
      - 7 * x ^ 5 * v ^ 6 * u + 7 * x ^ 5 * v ^ 7
    ∀ (x v u : Int),
      R0 x v u = Qvu x v u - v ^ 7 * Phi14 x := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  let Qvu (x v u : Int) : Int :=
    7 * v * u ^ 6 - 21 * v ^ 2 * u ^ 5 + 35 * v ^ 3 * u ^ 4 - 35 * v ^ 4 * u ^ 3
    + 21 * v ^ 5 * u ^ 2 - 7 * v ^ 6 * u + v ^ 7 - 21 * x * v ^ 2 * u ^ 5
    + 70 * x * v ^ 3 * u ^ 4 - 105 * x * v ^ 4 * u ^ 3 + 84 * x * v ^ 5 * u ^ 2 - 35 * x * v ^ 6 * u
    + 6 * x * v ^ 7 + 35 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3 + 126 * x ^ 2 * v ^ 5 * u ^ 2
    - 70 * x ^ 2 * v ^ 6 * u + 15 * x ^ 2 * v ^ 7 - 35 * x ^ 3 * v ^ 4 * u ^ 3 + 84 * x ^ 3 * v ^ 5 * u ^ 2
    - 70 * x ^ 3 * v ^ 6 * u + 20 * x ^ 3 * v ^ 7 + 21 * x ^ 4 * v ^ 5 * u ^ 2 - 35 * x ^ 4 * v ^ 6 * u
    + 15 * x ^ 4 * v ^ 7 - 7 * x ^ 5 * v ^ 6 * u + 6 * x ^ 5 * v ^ 7 + x ^ 6 * v ^ 7
  let R0 (x v u : Int) : Int :=
    7 * v * u ^ 6 - 21 * v ^ 2 * u ^ 5 + 35 * v ^ 3 * u ^ 4 - 35 * v ^ 4 * u ^ 3
    + 21 * v ^ 5 * u ^ 2 - 7 * v ^ 6 * u - 21 * x * v ^ 2 * u ^ 5 + 70 * x * v ^ 3 * u ^ 4
    - 105 * x * v ^ 4 * u ^ 3 + 84 * x * v ^ 5 * u ^ 2 - 35 * x * v ^ 6 * u + 7 * x * v ^ 7
    + 35 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3 + 126 * x ^ 2 * v ^ 5 * u ^ 2 - 70 * x ^ 2 * v ^ 6 * u
    + 14 * x ^ 2 * v ^ 7 - 35 * x ^ 3 * v ^ 4 * u ^ 3 + 84 * x ^ 3 * v ^ 5 * u ^ 2 - 70 * x ^ 3 * v ^ 6 * u
    + 21 * x ^ 3 * v ^ 7 + 21 * x ^ 4 * v ^ 5 * u ^ 2 - 35 * x ^ 4 * v ^ 6 * u + 14 * x ^ 4 * v ^ 7
    - 7 * x ^ 5 * v ^ 6 * u + 7 * x ^ 5 * v ^ 7
  change ∀ (x v u : Int),
        R0 x v u = Qvu x v u - v ^ 7 * Phi14 x
  intro x v u
  unfold R0 Qvu Phi14
  ring

private theorem R1_identity :
    let Phi14 (x : Int) : Int :=
      x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
    let R0 (x v u : Int) : Int :=
      7 * v * u ^ 6 - 21 * v ^ 2 * u ^ 5 + 35 * v ^ 3 * u ^ 4 - 35 * v ^ 4 * u ^ 3
      + 21 * v ^ 5 * u ^ 2 - 7 * v ^ 6 * u - 21 * x * v ^ 2 * u ^ 5 + 70 * x * v ^ 3 * u ^ 4
      - 105 * x * v ^ 4 * u ^ 3 + 84 * x * v ^ 5 * u ^ 2 - 35 * x * v ^ 6 * u + 7 * x * v ^ 7
      + 35 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3 + 126 * x ^ 2 * v ^ 5 * u ^ 2 - 70 * x ^ 2 * v ^ 6 * u
      + 14 * x ^ 2 * v ^ 7 - 35 * x ^ 3 * v ^ 4 * u ^ 3 + 84 * x ^ 3 * v ^ 5 * u ^ 2 - 70 * x ^ 3 * v ^ 6 * u
      + 21 * x ^ 3 * v ^ 7 + 21 * x ^ 4 * v ^ 5 * u ^ 2 - 35 * x ^ 4 * v ^ 6 * u + 14 * x ^ 4 * v ^ 7
      - 7 * x ^ 5 * v ^ 6 * u + 7 * x ^ 5 * v ^ 7
    let R1 (x v u : Int) : Int :=
      7 * v ^ 6 * u - 7 * v ^ 7 + 7 * x * v * u ^ 6 - 21 * x * v ^ 2 * u ^ 5
      + 35 * x * v ^ 3 * u ^ 4 - 35 * x * v ^ 4 * u ^ 3 + 21 * x * v ^ 5 * u ^ 2 - 14 * x * v ^ 6 * u
      + 7 * x * v ^ 7 - 21 * x ^ 2 * v ^ 2 * u ^ 5 + 70 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3
      + 84 * x ^ 2 * v ^ 5 * u ^ 2 - 28 * x ^ 2 * v ^ 6 * u + 35 * x ^ 3 * v ^ 3 * u ^ 4 - 105 * x ^ 3 * v ^ 4 * u ^ 3
      + 126 * x ^ 3 * v ^ 5 * u ^ 2 - 77 * x ^ 3 * v ^ 6 * u + 21 * x ^ 3 * v ^ 7 - 35 * x ^ 4 * v ^ 4 * u ^ 3
      + 84 * x ^ 4 * v ^ 5 * u ^ 2 - 63 * x ^ 4 * v ^ 6 * u + 14 * x ^ 4 * v ^ 7 + 21 * x ^ 5 * v ^ 5 * u ^ 2
      - 42 * x ^ 5 * v ^ 6 * u + 21 * x ^ 5 * v ^ 7
    ∀ (x v u : Int),
      R1 x v u = x * R0 x v u - 7 * v ^ 6 * (v - u) * Phi14 x := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  let R0 (x v u : Int) : Int :=
    7 * v * u ^ 6 - 21 * v ^ 2 * u ^ 5 + 35 * v ^ 3 * u ^ 4 - 35 * v ^ 4 * u ^ 3
    + 21 * v ^ 5 * u ^ 2 - 7 * v ^ 6 * u - 21 * x * v ^ 2 * u ^ 5 + 70 * x * v ^ 3 * u ^ 4
    - 105 * x * v ^ 4 * u ^ 3 + 84 * x * v ^ 5 * u ^ 2 - 35 * x * v ^ 6 * u + 7 * x * v ^ 7
    + 35 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3 + 126 * x ^ 2 * v ^ 5 * u ^ 2 - 70 * x ^ 2 * v ^ 6 * u
    + 14 * x ^ 2 * v ^ 7 - 35 * x ^ 3 * v ^ 4 * u ^ 3 + 84 * x ^ 3 * v ^ 5 * u ^ 2 - 70 * x ^ 3 * v ^ 6 * u
    + 21 * x ^ 3 * v ^ 7 + 21 * x ^ 4 * v ^ 5 * u ^ 2 - 35 * x ^ 4 * v ^ 6 * u + 14 * x ^ 4 * v ^ 7
    - 7 * x ^ 5 * v ^ 6 * u + 7 * x ^ 5 * v ^ 7
  let R1 (x v u : Int) : Int :=
    7 * v ^ 6 * u - 7 * v ^ 7 + 7 * x * v * u ^ 6 - 21 * x * v ^ 2 * u ^ 5
    + 35 * x * v ^ 3 * u ^ 4 - 35 * x * v ^ 4 * u ^ 3 + 21 * x * v ^ 5 * u ^ 2 - 14 * x * v ^ 6 * u
    + 7 * x * v ^ 7 - 21 * x ^ 2 * v ^ 2 * u ^ 5 + 70 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3
    + 84 * x ^ 2 * v ^ 5 * u ^ 2 - 28 * x ^ 2 * v ^ 6 * u + 35 * x ^ 3 * v ^ 3 * u ^ 4 - 105 * x ^ 3 * v ^ 4 * u ^ 3
    + 126 * x ^ 3 * v ^ 5 * u ^ 2 - 77 * x ^ 3 * v ^ 6 * u + 21 * x ^ 3 * v ^ 7 - 35 * x ^ 4 * v ^ 4 * u ^ 3
    + 84 * x ^ 4 * v ^ 5 * u ^ 2 - 63 * x ^ 4 * v ^ 6 * u + 14 * x ^ 4 * v ^ 7 + 21 * x ^ 5 * v ^ 5 * u ^ 2
    - 42 * x ^ 5 * v ^ 6 * u + 21 * x ^ 5 * v ^ 7
  change ∀ (x v u : Int),
        R1 x v u = x * R0 x v u - 7 * v ^ 6 * (v - u) * Phi14 x
  intro x v u
  unfold R1 R0 Phi14
  ring

private theorem Phi14_mod7_of_not_dvd :
    let Phi14 (x : Int) : Int :=
      x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
    ∀ (n : Int) (h : ¬ (7 ∣ n + 1)),
      ∃ u : Int, Phi14 n = 7 * u + 1 := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  change ∀ (n : Int) (h : ¬ (7 ∣ n + 1)),
        ∃ u : Int, Phi14 n = 7 * u + 1
  intro n h
  have hr : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 := by
    omega
  rcases hr with h0 | h1 | h2 | h3 | h4 | h5
  · set q : Int := n / 7
    have hn : n = 7 * q + 0 := by omega
    refine ⟨
      -q + 7 * q ^ 2 - 49 * q ^ 3 + 343 * q ^ 4
      - 2401 * q ^ 5 + 16807 * q ^ 6
      , ?_⟩
    rw [hn]; unfold Phi14; ring
  · set q : Int := n / 7
    have hn : n = 7 * q + 1 := by omega
    refine ⟨
      3 * q + 63 * q ^ 2 + 637 * q ^ 3 + 3773 * q ^ 4
      + 12005 * q ^ 5 + 16807 * q ^ 6
      , ?_⟩
    rw [hn]; unfold Phi14; ring
  · set q : Int := n / 7
    have hn : n = 7 * q + 2 := by omega
    refine ⟨
      6 + 135 * q + 1253 * q ^ 2 + 6223 * q ^ 3
      + 17493 * q ^ 4 + 26411 * q ^ 5 + 16807 * q ^ 6
      , ?_⟩
    rw [hn]; unfold Phi14; ring
  · set q : Int := n / 7
    have hn : n = 7 * q + 3 := by omega
    refine ⟨
      78 + 1139 * q + 6937 * q ^ 2 + 22589 * q ^ 3
      + 41503 * q ^ 4 + 40817 * q ^ 5 + 16807 * q ^ 6
      , ?_⟩
    rw [hn]; unfold Phi14; ring
  · set q : Int := n / 7
    have hn : n = 7 * q + 4 := by omega
    refine ⟨
      468 + 5079 * q + 22995 * q ^ 2 + 55615 * q ^ 3
      + 75803 * q ^ 4 + 55223 * q ^ 5 + 16807 * q ^ 6
      , ?_⟩
    rw [hn]; unfold Phi14; ring
  · set q : Int := n / 7
    have hn : n = 7 * q + 5 := by omega
    refine ⟨
      1860 + 16059 * q + 57827 * q ^ 2 + 111181 * q ^ 3
      + 120393 * q ^ 4 + 69629 * q ^ 5 + 16807 * q ^ 6
      , ?_⟩
    rw [hn]; unfold Phi14; ring

private theorem Phi14_mod7_of_dvd :
    let Phi14 (x : Int) : Int :=
      x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
    ∀ (n : Int) (h : 7 ∣ n + 1),
      ∃ v : Int, Phi14 n = 7 * (7 * v + 1) := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  change ∀ (n : Int) (h : 7 ∣ n + 1),
        ∃ v : Int, Phi14 n = 7 * (7 * v + 1)
  intro n h
  rcases h with ⟨m, hm⟩
  have hn : n = 7 * m - 1 := by omega
  refine ⟨
    -3 * m + 35 * m ^ 2 - 245 * m ^ 3 + 1029 * m ^ 4
    - 2401 * m ^ 5 + 2401 * m ^ 6
    , ?_⟩
  rw [hn]; unfold Phi14; ring

private theorem Phi14_not_dvd_49 :
    let Phi14 (x : Int) : Int :=
      x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
    ∀ (m : Int),
      ¬ ((49 : Int) ∣ Phi14 m) := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  change ∀ (m : Int),
        ¬ ((49 : Int) ∣ Phi14 m)
  intro m
  intro h49
  by_cases h7 : (7 : Int) ∣ m + 1
  · obtain ⟨v, hv⟩ := Phi14_mod7_of_dvd m h7
    change Phi14 m = 7 * (7 * v + 1) at hv
    rcases h49 with ⟨q, hq⟩
    omega
  · obtain ⟨u, hu⟩ := Phi14_mod7_of_not_dvd m h7
    change Phi14 m = 7 * u + 1 at hu
    rcases h49 with ⟨q, hq⟩
    omega

private theorem Phi14_ge_43_64 :
    let Phi14 (x : Int) : Int :=
      x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
    ∀ (n : Int) (hn : 2 ≤ n),
      43 * n ^ 6 ≤ 64 * Phi14 n := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  change ∀ (n : Int) (hn : 2 ≤ n),
        43 * n ^ 6 ≤ 64 * Phi14 n
  intro n hn
  set m : Int := n - 2
  have hm : 0 ≤ m := by omega
  have hnm : n = m + 2 := by omega
  have heq : 64 * Phi14 (m + 2) - 43 * (m + 2) ^ 6 =
    384 * m + 1136 * m ^ 2 + 1248 * m ^ 3 + 684 * m ^ 4
    + 188 * m ^ 5 + 21 * m ^ 6 := by
    unfold Phi14
    ring
  have hnn : 0 ≤ 64 * Phi14 (m + 2) - 43 * (m + 2) ^ 6 := by
    rw [heq]
    positivity
  rw [hnm]
  linarith

private theorem dvd_7_of_dvd_7_mul_left  (v X : Int) (hv : ¬ ((7 : Int) ∣ v)) (h : (7 : Int) ∣ v * X) :
    (7 : Int) ∣ X := by
  rcases h with ⟨q, hq⟩
  have hbez : ∃ a b : Int, a * v + b * 7 = 1 := by
    have hr : v % 7 = 1 ∨ v % 7 = 2 ∨ v % 7 = 3 ∨ v % 7 = 4 ∨ v % 7 = 5 ∨ v % 7 = 6 := by omega
    set t : Int := v / 7
    rcases hr with h1 | h2 | h3 | h4 | h5 | h6
    · exact ⟨1, -t, by omega⟩
    · exact ⟨4, -(4 * t + 1), by omega⟩
    · exact ⟨5, -(5 * t + 2), by omega⟩
    · exact ⟨2, -(2 * t + 1), by omega⟩
    · exact ⟨3, -(3 * t + 2), by omega⟩
    · exact ⟨6, -(6 * t + 5), by omega⟩
  rcases hbez with ⟨a, b, hab⟩
  refine ⟨a * q + b * X, ?_⟩
  calc X = (a * v + b * 7) * X := by rw [hab]; ring
    _ = a * (v * X) + 7 * (b * X) := by ring
    _ = a * (7 * q) + 7 * (b * X) := by rw [hq]
    _ = 7 * (a * q + b * X) := by ring

private theorem dvd_49_of_dvd_49_mul_left  (v X : Int) (hv : ¬ ((7 : Int) ∣ v)) (h : (49 : Int) ∣ v * X) :
    (49 : Int) ∣ X := by
  have h7 : (7 : Int) ∣ v * X := by
    rcases h with ⟨q, hq⟩
    exact ⟨7 * q, by linarith⟩
  obtain ⟨X1, hX1⟩ := dvd_7_of_dvd_7_mul_left v X hv h7
  have h7' : (7 : Int) ∣ v * X1 := by
    rcases h with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hmul : 7 * (v * X1) = 7 * (7 * q) := by
      calc 7 * (v * X1) = v * (7 * X1) := by ring
        _ = v * X := by rw [← hX1]
        _ = 49 * q := hq
        _ = 7 * (7 * q) := by ring
    linarith
  obtain ⟨X2, hX2⟩ := dvd_7_of_dvd_7_mul_left v X1 hv h7'
  exact ⟨X2, by rw [hX1, hX2]; ring⟩

private theorem h_not_div_7  (n k g u v : Int)
    (hg : 0 < g) (hn1 : n + 1 = g * u) (hk1 : k + 1 = g * v)
    (hcop : ¬ ((7 : Int) ∣ u ∧ (7 : Int) ∣ v))
    (hd7 : (n ^ 7 + 1) ∣ (k ^ 7 + 1)) :
    ¬ ((7 : Int) ∣ u) := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  intro h7u
  have h7nv : ¬ ((7 : Int) ∣ v) := fun hv => hcop ⟨h7u, hv⟩
  have h7n1 : (7 : Int) ∣ n + 1 := by
    rcases h7u with ⟨u', hu'⟩
    exact ⟨g * u', by rw [hn1, hu']; ring⟩
  obtain ⟨a, ha⟩ := Phi14_mod7_of_dvd n h7n1
  change Phi14 n = 7 * (7 * a + 1) at ha
  rcases h7u with ⟨u', hu'⟩
  rcases hd7 with ⟨J, hJ⟩
  have h49g : 49 * g ∣ k ^ 7 + 1 := by
    refine ⟨u' * (7 * a + 1) * J, ?_⟩
    calc k ^ 7 + 1 = (n ^ 7 + 1) * J := hJ
      _ = (n + 1) * Phi14 n * J := by rw [← Phi14_mul_succ n]
      _ = (g * (7 * u')) * (7 * (7 * a + 1)) * J := by rw [hn1, hu', ha]
      _ = 49 * g * (u' * (7 * a + 1) * J) := by ring
  rcases h49g with ⟨M, hM⟩
  have h49v : 49 ∣ v * Phi14 k := by
    refine ⟨M, ?_⟩
    have hmul : g * (v * Phi14 k) = g * (49 * M) := by
      calc g * (v * Phi14 k) = (g * v) * Phi14 k := by ring
        _ = (k + 1) * Phi14 k := by rw [hk1]
        _ = k ^ 7 + 1 := Phi14_mul_succ k
        _ = 49 * g * M := hM
        _ = g * (49 * M) := by ring
    exact mul_left_cancel₀ (by omega : g ≠ 0) hmul
  have h49phi : (49 : Int) ∣ Phi14 k := dvd_49_of_dvd_49_mul_left v (Phi14 k) h7nv h49v
  exact Phi14_not_dvd_49 k h49phi

private theorem u_dvd_Phi14_k :
    let Phi14 (x : Int) : Int :=
      x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
    ∀ (n k g u v : Int)
    (hg : 0 < g) (hn1 : n + 1 = g * u) (hk1 : k + 1 = g * v)
    (hcop : IsCoprime u v) (hd7 : (n ^ 7 + 1) ∣ (k ^ 7 + 1)),
      u ∣ Phi14 k := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  change ∀ (n k g u v : Int)
      (hg : 0 < g) (hn1 : n + 1 = g * u) (hk1 : k + 1 = g * v)
      (hcop : IsCoprime u v) (hd7 : (n ^ 7 + 1) ∣ (k ^ 7 + 1)),
        u ∣ Phi14 k
  intro n k g u v hg hn1 hk1 hcop hd7
  rcases hd7 with ⟨J, hJ⟩
  have huv : u ∣ v * Phi14 k := by
    refine ⟨Phi14 n * J, ?_⟩
    have hmul : g * (v * Phi14 k) = g * (u * (Phi14 n * J)) := by
      calc g * (v * Phi14 k) = (k + 1) * Phi14 k := by rw [hk1]; ring
        _ = k ^ 7 + 1 := Phi14_mul_succ k
        _ = (n ^ 7 + 1) * J := hJ
        _ = (n + 1) * Phi14 n * J := by rw [← Phi14_mul_succ n]
        _ = g * (u * (Phi14 n * J)) := by rw [hn1]; ring
    exact mul_left_cancel₀ (by omega : g ≠ 0) hmul
  exact hcop.dvd_of_dvd_mul_left huv

set_option maxHeartbeats 2000000 in
private theorem R0_le_bound :
    let R0 (x v u : Int) : Int :=
      7 * v * u ^ 6 - 21 * v ^ 2 * u ^ 5 + 35 * v ^ 3 * u ^ 4 - 35 * v ^ 4 * u ^ 3
      + 21 * v ^ 5 * u ^ 2 - 7 * v ^ 6 * u - 21 * x * v ^ 2 * u ^ 5 + 70 * x * v ^ 3 * u ^ 4
      - 105 * x * v ^ 4 * u ^ 3 + 84 * x * v ^ 5 * u ^ 2 - 35 * x * v ^ 6 * u + 7 * x * v ^ 7
      + 35 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3 + 126 * x ^ 2 * v ^ 5 * u ^ 2 - 70 * x ^ 2 * v ^ 6 * u
      + 14 * x ^ 2 * v ^ 7 - 35 * x ^ 3 * v ^ 4 * u ^ 3 + 84 * x ^ 3 * v ^ 5 * u ^ 2 - 70 * x ^ 3 * v ^ 6 * u
      + 21 * x ^ 3 * v ^ 7 + 21 * x ^ 4 * v ^ 5 * u ^ 2 - 35 * x ^ 4 * v ^ 6 * u + 14 * x ^ 4 * v ^ 7
      - 7 * x ^ 5 * v ^ 6 * u + 7 * x ^ 5 * v ^ 7
    ∀ (n u v : Int) (hn : 0 ≤ n) (hu : 0 ≤ u) (huv : u ≤ v),
      R0 n v u ≤ (  126 + 322 * n + 350 * n ^ 2 + 210 * n ^ 3
  + 70 * n ^ 4 + 14 * n ^ 5) * v ^ 7 := by
  let R0 (x v u : Int) : Int :=
    7 * v * u ^ 6 - 21 * v ^ 2 * u ^ 5 + 35 * v ^ 3 * u ^ 4 - 35 * v ^ 4 * u ^ 3
    + 21 * v ^ 5 * u ^ 2 - 7 * v ^ 6 * u - 21 * x * v ^ 2 * u ^ 5 + 70 * x * v ^ 3 * u ^ 4
    - 105 * x * v ^ 4 * u ^ 3 + 84 * x * v ^ 5 * u ^ 2 - 35 * x * v ^ 6 * u + 7 * x * v ^ 7
    + 35 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3 + 126 * x ^ 2 * v ^ 5 * u ^ 2 - 70 * x ^ 2 * v ^ 6 * u
    + 14 * x ^ 2 * v ^ 7 - 35 * x ^ 3 * v ^ 4 * u ^ 3 + 84 * x ^ 3 * v ^ 5 * u ^ 2 - 70 * x ^ 3 * v ^ 6 * u
    + 21 * x ^ 3 * v ^ 7 + 21 * x ^ 4 * v ^ 5 * u ^ 2 - 35 * x ^ 4 * v ^ 6 * u + 14 * x ^ 4 * v ^ 7
    - 7 * x ^ 5 * v ^ 6 * u + 7 * x ^ 5 * v ^ 7
  change ∀ (n u v : Int) (hn : 0 ≤ n) (hu : 0 ≤ u) (huv : u ≤ v),
        R0 n v u ≤ (  126 + 322 * n + 350 * n ^ 2 + 210 * n ^ 3
    + 70 * n ^ 4 + 14 * n ^ 5) * v ^ 7
  intro n u v hn hu huv
  set d : Int := v - u
  have hd : 0 ≤ d := by omega
  have hvd : v = u + d := by omega
  have heq : (  126 + 322 * n + 350 * n ^ 2 + 210 * n ^ 3
  + 70 * n ^ 4 + 14 * n ^ 5) * (u + d) ^ 7 - R0 n (u + d) u =
    126 * d ^ 7 + 889 * u * d ^ 6 + 2667 * u ^ 2 * d ^ 5 + 4445 * u ^ 3 * d ^ 4
    + 4445 * u ^ 4 * d ^ 3 + 2667 * u ^ 5 * d ^ 2 + 889 * u ^ 6 * d + 126 * u ^ 7
    + 315 * n * d ^ 7 + 2240 * n * u * d ^ 6 + 6741 * n * u ^ 2 * d ^ 5 + 11235 * n * u ^ 3 * d ^ 4
    + 11235 * n * u ^ 4 * d ^ 3 + 6741 * n * u ^ 5 * d ^ 2 + 2247 * n * u ^ 6 * d + 322 * n * u ^ 7
    + 336 * n ^ 2 * d ^ 7 + 2422 * n ^ 2 * u * d ^ 6 + 7350 * n ^ 2 * u ^ 2 * d ^ 5 + 12285 * n ^ 2 * u ^ 3 * d ^ 4
    + 12285 * n ^ 2 * u ^ 4 * d ^ 3 + 7371 * n ^ 2 * u ^ 5 * d ^ 2 + 2457 * n ^ 2 * u ^ 6 * d + 350 * n ^ 2 * u ^ 7
    + 189 * n ^ 3 * d ^ 7 + 1393 * n ^ 3 * u * d ^ 6 + 4305 * n ^ 3 * u ^ 2 * d ^ 5 + 7280 * n ^ 3 * u ^ 3 * d ^ 4
    + 7315 * n ^ 3 * u ^ 4 * d ^ 3 + 4389 * n ^ 3 * u ^ 5 * d ^ 2 + 1463 * n ^ 3 * u ^ 6 * d + 210 * n ^ 3 * u ^ 7
    + 56 * n ^ 4 * d ^ 7 + 427 * n ^ 4 * u * d ^ 6 + 1365 * n ^ 4 * u ^ 2 * d ^ 5 + 2380 * n ^ 4 * u ^ 3 * d ^ 4
    + 2450 * n ^ 4 * u ^ 4 * d ^ 3 + 1491 * n ^ 4 * u ^ 5 * d ^ 2 + 497 * n ^ 4 * u ^ 6 * d + 70 * n ^ 4 * u ^ 7
    + 7 * n ^ 5 * d ^ 7 + 56 * n ^ 5 * u * d ^ 6 + 189 * n ^ 5 * u ^ 2 * d ^ 5 + 350 * n ^ 5 * u ^ 3 * d ^ 4
    + 385 * n ^ 5 * u ^ 4 * d ^ 3 + 252 * n ^ 5 * u ^ 5 * d ^ 2 + 91 * n ^ 5 * u ^ 6 * d + 14 * n ^ 5 * u ^ 7 := by
    unfold R0
    ring
  have hnn : 0 ≤ (  126 + 322 * n + 350 * n ^ 2 + 210 * n ^ 3
  + 70 * n ^ 4 + 14 * n ^ 5) * (u + d) ^ 7 - R0 n (u + d) u := by
    rw [heq]
    positivity
  rw [hvd]
  linarith

set_option maxHeartbeats 2000000 in
private theorem R0_ge_neg_bound :
    let R0 (x v u : Int) : Int :=
      7 * v * u ^ 6 - 21 * v ^ 2 * u ^ 5 + 35 * v ^ 3 * u ^ 4 - 35 * v ^ 4 * u ^ 3
      + 21 * v ^ 5 * u ^ 2 - 7 * v ^ 6 * u - 21 * x * v ^ 2 * u ^ 5 + 70 * x * v ^ 3 * u ^ 4
      - 105 * x * v ^ 4 * u ^ 3 + 84 * x * v ^ 5 * u ^ 2 - 35 * x * v ^ 6 * u + 7 * x * v ^ 7
      + 35 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3 + 126 * x ^ 2 * v ^ 5 * u ^ 2 - 70 * x ^ 2 * v ^ 6 * u
      + 14 * x ^ 2 * v ^ 7 - 35 * x ^ 3 * v ^ 4 * u ^ 3 + 84 * x ^ 3 * v ^ 5 * u ^ 2 - 70 * x ^ 3 * v ^ 6 * u
      + 21 * x ^ 3 * v ^ 7 + 21 * x ^ 4 * v ^ 5 * u ^ 2 - 35 * x ^ 4 * v ^ 6 * u + 14 * x ^ 4 * v ^ 7
      - 7 * x ^ 5 * v ^ 6 * u + 7 * x ^ 5 * v ^ 7
    ∀ (n u v : Int) (hn : 0 ≤ n) (hu : 0 ≤ u) (huv : u ≤ v),
      -(  126 + 322 * n + 350 * n ^ 2 + 210 * n ^ 3
  + 70 * n ^ 4 + 14 * n ^ 5) * v ^ 7 ≤ R0 n v u := by
  let R0 (x v u : Int) : Int :=
    7 * v * u ^ 6 - 21 * v ^ 2 * u ^ 5 + 35 * v ^ 3 * u ^ 4 - 35 * v ^ 4 * u ^ 3
    + 21 * v ^ 5 * u ^ 2 - 7 * v ^ 6 * u - 21 * x * v ^ 2 * u ^ 5 + 70 * x * v ^ 3 * u ^ 4
    - 105 * x * v ^ 4 * u ^ 3 + 84 * x * v ^ 5 * u ^ 2 - 35 * x * v ^ 6 * u + 7 * x * v ^ 7
    + 35 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3 + 126 * x ^ 2 * v ^ 5 * u ^ 2 - 70 * x ^ 2 * v ^ 6 * u
    + 14 * x ^ 2 * v ^ 7 - 35 * x ^ 3 * v ^ 4 * u ^ 3 + 84 * x ^ 3 * v ^ 5 * u ^ 2 - 70 * x ^ 3 * v ^ 6 * u
    + 21 * x ^ 3 * v ^ 7 + 21 * x ^ 4 * v ^ 5 * u ^ 2 - 35 * x ^ 4 * v ^ 6 * u + 14 * x ^ 4 * v ^ 7
    - 7 * x ^ 5 * v ^ 6 * u + 7 * x ^ 5 * v ^ 7
  change ∀ (n u v : Int) (hn : 0 ≤ n) (hu : 0 ≤ u) (huv : u ≤ v),
        -(  126 + 322 * n + 350 * n ^ 2 + 210 * n ^ 3
    + 70 * n ^ 4 + 14 * n ^ 5) * v ^ 7 ≤ R0 n v u
  intro n u v hn hu huv
  set d : Int := v - u
  have hd : 0 ≤ d := by omega
  have hvd : v = u + d := by omega
  have heq : (  126 + 322 * n + 350 * n ^ 2 + 210 * n ^ 3
  + 70 * n ^ 4 + 14 * n ^ 5) * (u + d) ^ 7 + R0 n (u + d) u =
    126 * d ^ 7 + 875 * u * d ^ 6 + 2625 * u ^ 2 * d ^ 5 + 4375 * u ^ 3 * d ^ 4
    + 4375 * u ^ 4 * d ^ 3 + 2625 * u ^ 5 * d ^ 2 + 875 * u ^ 6 * d + 126 * u ^ 7
    + 329 * n * d ^ 7 + 2268 * n * u * d ^ 6 + 6783 * n * u ^ 2 * d ^ 5 + 11305 * n * u ^ 3 * d ^ 4
    + 11305 * n * u ^ 4 * d ^ 3 + 6783 * n * u ^ 5 * d ^ 2 + 2261 * n * u ^ 6 * d + 322 * n * u ^ 7
    + 364 * n ^ 2 * d ^ 7 + 2478 * n ^ 2 * u * d ^ 6 + 7350 * n ^ 2 * u ^ 2 * d ^ 5 + 12215 * n ^ 2 * u ^ 3 * d ^ 4
    + 12215 * n ^ 2 * u ^ 4 * d ^ 3 + 7329 * n ^ 2 * u ^ 5 * d ^ 2 + 2443 * n ^ 2 * u ^ 6 * d + 350 * n ^ 2 * u ^ 7
    + 231 * n ^ 3 * d ^ 7 + 1547 * n ^ 3 * u * d ^ 6 + 4515 * n ^ 3 * u ^ 2 * d ^ 5 + 7420 * n ^ 3 * u ^ 3 * d ^ 4
    + 7385 * n ^ 3 * u ^ 4 * d ^ 3 + 4431 * n ^ 3 * u ^ 5 * d ^ 2 + 1477 * n ^ 3 * u ^ 6 * d + 210 * n ^ 3 * u ^ 7
    + 84 * n ^ 4 * d ^ 7 + 553 * n ^ 4 * u * d ^ 6 + 1575 * n ^ 4 * u ^ 2 * d ^ 5 + 2520 * n ^ 4 * u ^ 3 * d ^ 4
    + 2450 * n ^ 4 * u ^ 4 * d ^ 3 + 1449 * n ^ 4 * u ^ 5 * d ^ 2 + 483 * n ^ 4 * u ^ 6 * d + 70 * n ^ 4 * u ^ 7
    + 21 * n ^ 5 * d ^ 7 + 140 * n ^ 5 * u * d ^ 6 + 399 * n ^ 5 * u ^ 2 * d ^ 5 + 630 * n ^ 5 * u ^ 3 * d ^ 4
    + 595 * n ^ 5 * u ^ 4 * d ^ 3 + 336 * n ^ 5 * u ^ 5 * d ^ 2 + 105 * n ^ 5 * u ^ 6 * d + 14 * n ^ 5 * u ^ 7 := by
    unfold R0
    ring
  have hnn : 0 ≤ (  126 + 322 * n + 350 * n ^ 2 + 210 * n ^ 3
  + 70 * n ^ 4 + 14 * n ^ 5) * (u + d) ^ 7 + R0 n (u + d) u := by
    rw [heq]
    positivity
  rw [hvd]
  linarith

set_option maxHeartbeats 2000000 in
private theorem R1_le_bound :
    let R1 (x v u : Int) : Int :=
      7 * v ^ 6 * u - 7 * v ^ 7 + 7 * x * v * u ^ 6 - 21 * x * v ^ 2 * u ^ 5
      + 35 * x * v ^ 3 * u ^ 4 - 35 * x * v ^ 4 * u ^ 3 + 21 * x * v ^ 5 * u ^ 2 - 14 * x * v ^ 6 * u
      + 7 * x * v ^ 7 - 21 * x ^ 2 * v ^ 2 * u ^ 5 + 70 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3
      + 84 * x ^ 2 * v ^ 5 * u ^ 2 - 28 * x ^ 2 * v ^ 6 * u + 35 * x ^ 3 * v ^ 3 * u ^ 4 - 105 * x ^ 3 * v ^ 4 * u ^ 3
      + 126 * x ^ 3 * v ^ 5 * u ^ 2 - 77 * x ^ 3 * v ^ 6 * u + 21 * x ^ 3 * v ^ 7 - 35 * x ^ 4 * v ^ 4 * u ^ 3
      + 84 * x ^ 4 * v ^ 5 * u ^ 2 - 63 * x ^ 4 * v ^ 6 * u + 14 * x ^ 4 * v ^ 7 + 21 * x ^ 5 * v ^ 5 * u ^ 2
      - 42 * x ^ 5 * v ^ 6 * u + 21 * x ^ 5 * v ^ 7
    ∀ (n u v : Int) (hn : 0 ≤ n) (hu : 0 ≤ u) (huv : u ≤ v),
      R1 n v u ≤ (  14 + 140 * n + 308 * n ^ 2 + 364 * n ^ 3
  + 196 * n ^ 4 + 84 * n ^ 5) * v ^ 7 := by
  let R1 (x v u : Int) : Int :=
    7 * v ^ 6 * u - 7 * v ^ 7 + 7 * x * v * u ^ 6 - 21 * x * v ^ 2 * u ^ 5
    + 35 * x * v ^ 3 * u ^ 4 - 35 * x * v ^ 4 * u ^ 3 + 21 * x * v ^ 5 * u ^ 2 - 14 * x * v ^ 6 * u
    + 7 * x * v ^ 7 - 21 * x ^ 2 * v ^ 2 * u ^ 5 + 70 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3
    + 84 * x ^ 2 * v ^ 5 * u ^ 2 - 28 * x ^ 2 * v ^ 6 * u + 35 * x ^ 3 * v ^ 3 * u ^ 4 - 105 * x ^ 3 * v ^ 4 * u ^ 3
    + 126 * x ^ 3 * v ^ 5 * u ^ 2 - 77 * x ^ 3 * v ^ 6 * u + 21 * x ^ 3 * v ^ 7 - 35 * x ^ 4 * v ^ 4 * u ^ 3
    + 84 * x ^ 4 * v ^ 5 * u ^ 2 - 63 * x ^ 4 * v ^ 6 * u + 14 * x ^ 4 * v ^ 7 + 21 * x ^ 5 * v ^ 5 * u ^ 2
    - 42 * x ^ 5 * v ^ 6 * u + 21 * x ^ 5 * v ^ 7
  change ∀ (n u v : Int) (hn : 0 ≤ n) (hu : 0 ≤ u) (huv : u ≤ v),
        R1 n v u ≤ (  14 + 140 * n + 308 * n ^ 2 + 364 * n ^ 3
    + 196 * n ^ 4 + 84 * n ^ 5) * v ^ 7
  intro n u v hn hu huv
  set d : Int := v - u
  have hd : 0 ≤ d := by omega
  have hvd : v = u + d := by omega
  have heq : (  14 + 140 * n + 308 * n ^ 2 + 364 * n ^ 3
  + 196 * n ^ 4 + 84 * n ^ 5) * (u + d) ^ 7 - R1 n (u + d) u =
    21 * d ^ 7 + 140 * u * d ^ 6 + 399 * u ^ 2 * d ^ 5 + 630 * u ^ 3 * d ^ 4
    + 595 * u ^ 4 * d ^ 3 + 336 * u ^ 5 * d ^ 2 + 105 * u ^ 6 * d + 14 * u ^ 7
    + 133 * n * d ^ 7 + 945 * n * u * d ^ 6 + 2856 * n * u ^ 2 * d ^ 5 + 4795 * n * u ^ 3 * d ^ 4
    + 4830 * n * u ^ 4 * d ^ 3 + 2919 * n * u ^ 5 * d ^ 2 + 980 * n * u ^ 6 * d + 140 * n * u ^ 7
    + 308 * n ^ 2 * d ^ 7 + 2184 * n ^ 2 * u * d ^ 6 + 6552 * n ^ 2 * u ^ 2 * d ^ 5 + 10885 * n ^ 2 * u ^ 3 * d ^ 4
    + 10850 * n ^ 2 * u ^ 4 * d ^ 3 + 6489 * n ^ 2 * u ^ 5 * d ^ 2 + 2156 * n ^ 2 * u ^ 6 * d + 308 * n ^ 2 * u ^ 7
    + 343 * n ^ 3 * d ^ 7 + 2478 * n ^ 3 * u * d ^ 6 + 7539 * n ^ 3 * u ^ 2 * d ^ 5 + 12635 * n ^ 3 * u ^ 3 * d ^ 4
    + 12670 * n ^ 3 * u ^ 4 * d ^ 3 + 7623 * n ^ 3 * u ^ 5 * d ^ 2 + 2548 * n ^ 3 * u ^ 6 * d + 364 * n ^ 3 * u ^ 7
    + 182 * n ^ 4 * d ^ 7 + 1337 * n ^ 4 * u * d ^ 6 + 4116 * n ^ 4 * u ^ 2 * d ^ 5 + 6930 * n ^ 4 * u ^ 3 * d ^ 4
    + 6930 * n ^ 4 * u ^ 4 * d ^ 3 + 4137 * n ^ 4 * u ^ 5 * d ^ 2 + 1372 * n ^ 4 * u ^ 6 * d + 196 * n ^ 4 * u ^ 7
    + 63 * n ^ 5 * d ^ 7 + 483 * n ^ 5 * u * d ^ 6 + 1554 * n ^ 5 * u ^ 2 * d ^ 5 + 2730 * n ^ 5 * u ^ 3 * d ^ 4
    + 2835 * n ^ 5 * u ^ 4 * d ^ 3 + 1743 * n ^ 5 * u ^ 5 * d ^ 2 + 588 * n ^ 5 * u ^ 6 * d + 84 * n ^ 5 * u ^ 7 := by
    unfold R1
    ring
  have hnn : 0 ≤ (  14 + 140 * n + 308 * n ^ 2 + 364 * n ^ 3
  + 196 * n ^ 4 + 84 * n ^ 5) * (u + d) ^ 7 - R1 n (u + d) u := by
    rw [heq]
    positivity
  rw [hvd]
  linarith

set_option maxHeartbeats 2000000 in
private theorem R1_ge_neg_bound :
    let R1 (x v u : Int) : Int :=
      7 * v ^ 6 * u - 7 * v ^ 7 + 7 * x * v * u ^ 6 - 21 * x * v ^ 2 * u ^ 5
      + 35 * x * v ^ 3 * u ^ 4 - 35 * x * v ^ 4 * u ^ 3 + 21 * x * v ^ 5 * u ^ 2 - 14 * x * v ^ 6 * u
      + 7 * x * v ^ 7 - 21 * x ^ 2 * v ^ 2 * u ^ 5 + 70 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3
      + 84 * x ^ 2 * v ^ 5 * u ^ 2 - 28 * x ^ 2 * v ^ 6 * u + 35 * x ^ 3 * v ^ 3 * u ^ 4 - 105 * x ^ 3 * v ^ 4 * u ^ 3
      + 126 * x ^ 3 * v ^ 5 * u ^ 2 - 77 * x ^ 3 * v ^ 6 * u + 21 * x ^ 3 * v ^ 7 - 35 * x ^ 4 * v ^ 4 * u ^ 3
      + 84 * x ^ 4 * v ^ 5 * u ^ 2 - 63 * x ^ 4 * v ^ 6 * u + 14 * x ^ 4 * v ^ 7 + 21 * x ^ 5 * v ^ 5 * u ^ 2
      - 42 * x ^ 5 * v ^ 6 * u + 21 * x ^ 5 * v ^ 7
    ∀ (n u v : Int) (hn : 0 ≤ n) (hu : 0 ≤ u) (huv : u ≤ v),
      -(  14 + 140 * n + 308 * n ^ 2 + 364 * n ^ 3
  + 196 * n ^ 4 + 84 * n ^ 5) * v ^ 7 ≤ R1 n v u := by
  let R1 (x v u : Int) : Int :=
    7 * v ^ 6 * u - 7 * v ^ 7 + 7 * x * v * u ^ 6 - 21 * x * v ^ 2 * u ^ 5
    + 35 * x * v ^ 3 * u ^ 4 - 35 * x * v ^ 4 * u ^ 3 + 21 * x * v ^ 5 * u ^ 2 - 14 * x * v ^ 6 * u
    + 7 * x * v ^ 7 - 21 * x ^ 2 * v ^ 2 * u ^ 5 + 70 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3
    + 84 * x ^ 2 * v ^ 5 * u ^ 2 - 28 * x ^ 2 * v ^ 6 * u + 35 * x ^ 3 * v ^ 3 * u ^ 4 - 105 * x ^ 3 * v ^ 4 * u ^ 3
    + 126 * x ^ 3 * v ^ 5 * u ^ 2 - 77 * x ^ 3 * v ^ 6 * u + 21 * x ^ 3 * v ^ 7 - 35 * x ^ 4 * v ^ 4 * u ^ 3
    + 84 * x ^ 4 * v ^ 5 * u ^ 2 - 63 * x ^ 4 * v ^ 6 * u + 14 * x ^ 4 * v ^ 7 + 21 * x ^ 5 * v ^ 5 * u ^ 2
    - 42 * x ^ 5 * v ^ 6 * u + 21 * x ^ 5 * v ^ 7
  change ∀ (n u v : Int) (hn : 0 ≤ n) (hu : 0 ≤ u) (huv : u ≤ v),
        -(  14 + 140 * n + 308 * n ^ 2 + 364 * n ^ 3
    + 196 * n ^ 4 + 84 * n ^ 5) * v ^ 7 ≤ R1 n v u
  intro n u v hn hu huv
  set d : Int := v - u
  have hd : 0 ≤ d := by omega
  have hvd : v = u + d := by omega
  have heq : (  14 + 140 * n + 308 * n ^ 2 + 364 * n ^ 3
  + 196 * n ^ 4 + 84 * n ^ 5) * (u + d) ^ 7 + R1 n (u + d) u =
    7 * d ^ 7 + 56 * u * d ^ 6 + 189 * u ^ 2 * d ^ 5 + 350 * u ^ 3 * d ^ 4
    + 385 * u ^ 4 * d ^ 3 + 252 * u ^ 5 * d ^ 2 + 91 * u ^ 6 * d + 14 * u ^ 7
    + 147 * n * d ^ 7 + 1015 * n * u * d ^ 6 + 3024 * n * u ^ 2 * d ^ 5 + 5005 * n * u ^ 3 * d ^ 4
    + 4970 * n * u ^ 4 * d ^ 3 + 2961 * n * u ^ 5 * d ^ 2 + 980 * n * u ^ 6 * d + 140 * n * u ^ 7
    + 308 * n ^ 2 * d ^ 7 + 2128 * n ^ 2 * u * d ^ 6 + 6384 * n ^ 2 * u ^ 2 * d ^ 5 + 10675 * n ^ 2 * u ^ 3 * d ^ 4
    + 10710 * n ^ 2 * u ^ 4 * d ^ 3 + 6447 * n ^ 2 * u ^ 5 * d ^ 2 + 2156 * n ^ 2 * u ^ 6 * d + 308 * n ^ 2 * u ^ 7
    + 385 * n ^ 3 * d ^ 7 + 2618 * n ^ 3 * u * d ^ 6 + 7749 * n ^ 3 * u ^ 2 * d ^ 5 + 12845 * n ^ 3 * u ^ 3 * d ^ 4
    + 12810 * n ^ 3 * u ^ 4 * d ^ 3 + 7665 * n ^ 3 * u ^ 5 * d ^ 2 + 2548 * n ^ 3 * u ^ 6 * d + 364 * n ^ 3 * u ^ 7
    + 210 * n ^ 4 * d ^ 7 + 1407 * n ^ 4 * u * d ^ 6 + 4116 * n ^ 4 * u ^ 2 * d ^ 5 + 6790 * n ^ 4 * u ^ 3 * d ^ 4
    + 6790 * n ^ 4 * u ^ 4 * d ^ 3 + 4095 * n ^ 4 * u ^ 5 * d ^ 2 + 1372 * n ^ 4 * u ^ 6 * d + 196 * n ^ 4 * u ^ 7
    + 105 * n ^ 5 * d ^ 7 + 693 * n ^ 5 * u * d ^ 6 + 1974 * n ^ 5 * u ^ 2 * d ^ 5 + 3150 * n ^ 5 * u ^ 3 * d ^ 4
    + 3045 * n ^ 5 * u ^ 4 * d ^ 3 + 1785 * n ^ 5 * u ^ 5 * d ^ 2 + 588 * n ^ 5 * u ^ 6 * d + 84 * n ^ 5 * u ^ 7 := by
    unfold R1
    ring
  have hnn : 0 ≤ (  14 + 140 * n + 308 * n ^ 2 + 364 * n ^ 3
  + 196 * n ^ 4 + 84 * n ^ 5) * (u + d) ^ 7 + R1 n (u + d) u := by
    rw [heq]
    positivity
  rw [hvd]
  linarith

private theorem L1_R0_le_321  (n : Int) (hn : 2 ≤ n) :
      126 + 322 * n + 350 * n ^ 2 + 210 * n ^ 3
  + 70 * n ^ 4 + 14 * n ^ 5 ≤ 321 * n ^ 5 := by
  set m : Int := n - 2
  have hm : 0 ≤ m := by omega
  have hnm : n = m + 2 := by omega
  have heq : 321 * (m + 2) ^ 5 - (  126 + 322 * (m + 2) + 350 * (m + 2) ^ 2 + 210 * (m + 2) ^ 3
  + 70 * (m + 2) ^ 4 + 14 * (m + 2) ^ 5) =
    4854 + 18078 * m + 21270 * m ^ 2 + 11510 * m ^ 3
    + 3000 * m ^ 4 + 307 * m ^ 5 := by ring
  have hnn : 0 ≤ 321 * (m + 2) ^ 5 - (  126 + 322 * (m + 2) + 350 * (m + 2) ^ 2 + 210 * (m + 2) ^ 3
  + 70 * (m + 2) ^ 4 + 14 * (m + 2) ^ 5) := by
    rw [heq]
    positivity
  rw [hnm]
  linarith

private theorem L1_R1_le_321  (n : Int) (hn : 2 ≤ n) :
      14 + 140 * n + 308 * n ^ 2 + 364 * n ^ 3
  + 196 * n ^ 4 + 84 * n ^ 5 ≤ 321 * n ^ 5 := by
  set m : Int := n - 2
  have hm : 0 ≤ m := by omega
  have hnm : n = m + 2 := by omega
  have heq : 321 * (m + 2) ^ 5 - (  14 + 140 * (m + 2) + 308 * (m + 2) ^ 2 + 364 * (m + 2) ^ 3
  + 196 * (m + 2) ^ 4 + 84 * (m + 2) ^ 5) =
    10 + 6948 * m + 11764 * m ^ 2 + 7548 * m ^ 3
    + 2174 * m ^ 4 + 237 * m ^ 5 := by ring
  have hnn : 0 ≤ 321 * (m + 2) ^ 5 - (  14 + 140 * (m + 2) + 308 * (m + 2) ^ 2 + 364 * (m + 2) ^ 3
  + 196 * (m + 2) ^ 4 + 84 * (m + 2) ^ 5) := by
    rw [heq]
    positivity
  rw [hnm]
  linarith

private theorem le_of_dvd_ne_zero  (P X B : Int) (hP : 0 < P) (hdiv : P ∣ X) (hne : X ≠ 0)
    (hlo : -B ≤ X) (hhi : X ≤ B) : P ≤ B := by
  rcases hdiv with ⟨q, hq⟩
  have hqne : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq
    exact hne hq
  by_cases hqp : 0 < q
  · have hq1 : 1 ≤ q := by omega
    nlinarith
  · have hqm1 : q ≤ -1 := by omega
    nlinarith

private theorem universal_vu_n17_bound  (n k g u v : Int)
    (hn : 2 ≤ n) (hnk : n < k) (hg : 0 < g)
    (hn1 : n + 1 = g * u) (hk1 : k + 1 = g * v)
    (hd7 : (n ^ 7 + 1) ∣ (k ^ 7 + 1)) :
    43 * n ≤ 20544 * v ^ 7 := by
  let Phi14 (x : Int) : Int :=
    x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1
  let Qvu (x v u : Int) : Int :=
    7 * v * u ^ 6 - 21 * v ^ 2 * u ^ 5 + 35 * v ^ 3 * u ^ 4 - 35 * v ^ 4 * u ^ 3
    + 21 * v ^ 5 * u ^ 2 - 7 * v ^ 6 * u + v ^ 7 - 21 * x * v ^ 2 * u ^ 5
    + 70 * x * v ^ 3 * u ^ 4 - 105 * x * v ^ 4 * u ^ 3 + 84 * x * v ^ 5 * u ^ 2 - 35 * x * v ^ 6 * u
    + 6 * x * v ^ 7 + 35 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3 + 126 * x ^ 2 * v ^ 5 * u ^ 2
    - 70 * x ^ 2 * v ^ 6 * u + 15 * x ^ 2 * v ^ 7 - 35 * x ^ 3 * v ^ 4 * u ^ 3 + 84 * x ^ 3 * v ^ 5 * u ^ 2
    - 70 * x ^ 3 * v ^ 6 * u + 20 * x ^ 3 * v ^ 7 + 21 * x ^ 4 * v ^ 5 * u ^ 2 - 35 * x ^ 4 * v ^ 6 * u
    + 15 * x ^ 4 * v ^ 7 - 7 * x ^ 5 * v ^ 6 * u + 6 * x ^ 5 * v ^ 7 + x ^ 6 * v ^ 7
  let R0 (x v u : Int) : Int :=
    7 * v * u ^ 6 - 21 * v ^ 2 * u ^ 5 + 35 * v ^ 3 * u ^ 4 - 35 * v ^ 4 * u ^ 3
    + 21 * v ^ 5 * u ^ 2 - 7 * v ^ 6 * u - 21 * x * v ^ 2 * u ^ 5 + 70 * x * v ^ 3 * u ^ 4
    - 105 * x * v ^ 4 * u ^ 3 + 84 * x * v ^ 5 * u ^ 2 - 35 * x * v ^ 6 * u + 7 * x * v ^ 7
    + 35 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3 + 126 * x ^ 2 * v ^ 5 * u ^ 2 - 70 * x ^ 2 * v ^ 6 * u
    + 14 * x ^ 2 * v ^ 7 - 35 * x ^ 3 * v ^ 4 * u ^ 3 + 84 * x ^ 3 * v ^ 5 * u ^ 2 - 70 * x ^ 3 * v ^ 6 * u
    + 21 * x ^ 3 * v ^ 7 + 21 * x ^ 4 * v ^ 5 * u ^ 2 - 35 * x ^ 4 * v ^ 6 * u + 14 * x ^ 4 * v ^ 7
    - 7 * x ^ 5 * v ^ 6 * u + 7 * x ^ 5 * v ^ 7
  let R1 (x v u : Int) : Int :=
    7 * v ^ 6 * u - 7 * v ^ 7 + 7 * x * v * u ^ 6 - 21 * x * v ^ 2 * u ^ 5
    + 35 * x * v ^ 3 * u ^ 4 - 35 * x * v ^ 4 * u ^ 3 + 21 * x * v ^ 5 * u ^ 2 - 14 * x * v ^ 6 * u
    + 7 * x * v ^ 7 - 21 * x ^ 2 * v ^ 2 * u ^ 5 + 70 * x ^ 2 * v ^ 3 * u ^ 4 - 105 * x ^ 2 * v ^ 4 * u ^ 3
    + 84 * x ^ 2 * v ^ 5 * u ^ 2 - 28 * x ^ 2 * v ^ 6 * u + 35 * x ^ 3 * v ^ 3 * u ^ 4 - 105 * x ^ 3 * v ^ 4 * u ^ 3
    + 126 * x ^ 3 * v ^ 5 * u ^ 2 - 77 * x ^ 3 * v ^ 6 * u + 21 * x ^ 3 * v ^ 7 - 35 * x ^ 4 * v ^ 4 * u ^ 3
    + 84 * x ^ 4 * v ^ 5 * u ^ 2 - 63 * x ^ 4 * v ^ 6 * u + 14 * x ^ 4 * v ^ 7 + 21 * x ^ 5 * v ^ 5 * u ^ 2
    - 42 * x ^ 5 * v ^ 6 * u + 21 * x ^ 5 * v ^ 7
  have hupos : 0 < u := pos_of_mul_pos_right (by linarith : 0 < g * u) (le_of_lt hg)
  have hu1 : 1 ≤ u := by omega
  have huv : u < v := lt_of_mul_lt_mul_left (by linarith : g * u < g * v) (le_of_lt hg)
  have hvpos : 0 < v := by omega
  have h43 : 43 * n ^ 6 ≤ 64 * Phi14 n := Phi14_ge_43_64 n hn
  have hppos : 0 < Phi14 n := by
    have hpow : 0 < n ^ 6 := by positivity
    linarith
  have hQdiv : Phi14 n ∣ Qvu n v u := by
    rcases hd7 with ⟨J, hJ⟩
    refine ⟨u ^ 7 * J, ?_⟩
    have hvk : v * (n + 1) - u = u * k := by
      calc v * (n + 1) - u = v * (g * u) - u := by rw [hn1]
        _ = u * (g * v - 1) := by ring
        _ = u * k := by rw [← hk1]; ring
    have hmul : (n + 1) * Qvu n v u = (n + 1) * (Phi14 n * (u ^ 7 * J)) := by
      calc (n + 1) * Qvu n v u = (v * (n + 1) - u) ^ 7 + u ^ 7 := Qvu_mul_succ n v u
        _ = (u * k) ^ 7 + u ^ 7 := by rw [hvk]
        _ = u ^ 7 * (k ^ 7 + 1) := by ring
        _ = u ^ 7 * ((n ^ 7 + 1) * J) := by rw [hJ]
        _ = u ^ 7 * ((n + 1) * Phi14 n * J) := by rw [← Phi14_mul_succ n]
        _ = (n + 1) * (Phi14 n * (u ^ 7 * J)) := by ring
    exact mul_left_cancel₀ (by omega : n + 1 ≠ 0) hmul
  have hR0div : Phi14 n ∣ R0 n v u := by
    rcases hQdiv with ⟨q, hq⟩
    refine ⟨q - v ^ 7, ?_⟩
    calc R0 n v u = Qvu n v u - v ^ 7 * Phi14 n := R0_identity n v u
      _ = Phi14 n * q - v ^ 7 * Phi14 n := by rw [hq]
      _ = Phi14 n * (q - v ^ 7) := by ring
  have hR1div : Phi14 n ∣ R1 n v u := by
    rcases hR0div with ⟨q0, hq0⟩
    refine ⟨n * q0 - 7 * v ^ 6 * (v - u), ?_⟩
    calc R1 n v u = n * R0 n v u - 7 * v ^ 6 * (v - u) * Phi14 n := R1_identity n v u
      _ = n * (Phi14 n * q0) - 7 * v ^ 6 * (v - u) * Phi14 n := by rw [hq0]
      _ = Phi14 n * (n * q0 - 7 * v ^ 6 * (v - u)) := by ring
  have hne : R0 n v u ≠ 0 ∨ R1 n v u ≠ 0 := by
    by_contra hboth
    have h0 : R0 n v u = 0 := by
      by_contra hne0
      exact hboth (Or.inl hne0)
    have h1 : R1 n v u = 0 := by
      by_contra hne1
      exact hboth (Or.inr hne1)
    have hrel : R1 n v u = n * R0 n v u - 7 * v ^ 6 * (v - u) * Phi14 n := R1_identity n v u
    rw [h0, h1] at hrel
    have hpos_term : 0 < 7 * v ^ 6 * (v - u) * Phi14 n := by
      have hv6 : 0 < v ^ 6 := by positivity
      have hdiff : 0 < v - u := by omega
      positivity
    linarith
  have hv7 : 0 ≤ v ^ 7 := by positivity
  have hPhi_le : Phi14 n ≤ 321 * n ^ 5 * v ^ 7 := by
    rcases hne with hne0 | hne1
    · have hhi0 := R0_le_bound n u v (by omega) (by omega) (by omega)
      have hlo0 := R0_ge_neg_bound n u v (by omega) (by omega) (by omega)
      have hL0 := L1_R0_le_321 n hn
      have hL0v := mul_le_mul_of_nonneg_right hL0 hv7
      have hhi : R0 n v u ≤ 321 * n ^ 5 * v ^ 7 := by linarith
      have hlo : -(321 * n ^ 5 * v ^ 7) ≤ R0 n v u := by linarith
      exact le_of_dvd_ne_zero (Phi14 n) (R0 n v u) (321 * n ^ 5 * v ^ 7) hppos hR0div hne0 hlo hhi
    · have hhi1 := R1_le_bound n u v (by omega) (by omega) (by omega)
      have hlo1 := R1_ge_neg_bound n u v (by omega) (by omega) (by omega)
      have hL1 := L1_R1_le_321 n hn
      have hL1v := mul_le_mul_of_nonneg_right hL1 hv7
      have hhi : R1 n v u ≤ 321 * n ^ 5 * v ^ 7 := by linarith
      have hlo : -(321 * n ^ 5 * v ^ 7) ≤ R1 n v u := by linarith
      exact le_of_dvd_ne_zero (Phi14 n) (R1 n v u) (321 * n ^ 5 * v ^ 7) hppos hR1div hne1 hlo hhi
  have h6 : 43 * n ^ 6 ≤ 20544 * n ^ 5 * v ^ 7 := by linarith
  have hn5 : 0 < n ^ 5 := by positivity
  have hmul : n ^ 5 * (43 * n) ≤ n ^ 5 * (20544 * v ^ 7) := by
    calc n ^ 5 * (43 * n) = 43 * n ^ 6 := by ring
      _ ≤ 20544 * n ^ 5 * v ^ 7 := h6
      _ = n ^ 5 * (20544 * v ^ 7) := by ring
  exact le_of_mul_le_mul_left hmul hn5

end OMA.Forge.CertGeneralH

namespace LittleMimir.A066023.JointDenominator

private theorem seventh_gap {x y : ℤ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    (x-y)*x^6 ≤ x^7-y^7 ∧ x^7-y^7 ≤ 7*(x-y)*x^6 := by
  have hx := hy.trans hxy
  let s := x^6+x^5*y+x^4*y^2+x^3*y^3+x^2*y^4+x*y^5+y^6
  have split : x^7-y^7 = (x-y)*s := by dsimp [s]; ring
  have lo : x^6 ≤ s := by
    dsimp [s]
    linarith only [mul_nonneg (pow_nonneg hx 5) hy,
      mul_nonneg (pow_nonneg hx 4) (pow_nonneg hy 2),
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hy 3),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 4),
      mul_nonneg hx (pow_nonneg hy 5), pow_nonneg hy 6]
  have term (i j : ℕ) (e : i+j=6) : x^i*y^j ≤ x^6 := by
    calc
      x^i*y^j ≤ x^i*x^j := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hy hxy j) (pow_nonneg hx i)
      _ = x^6 := by rw [← pow_add, e]
  have hi : s ≤ 7*x^6 := by
    dsimp [s]
    linarith only [term 5 1 (by decide), term 4 2 (by decide), term 3 3 (by decide),
      term 2 4 (by decide), term 1 5 (by decide), term 0 6 (by decide)]
  rw [split]
  constructor
  · exact mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hxy)
  · calc
      (x-y)*s ≤ (x-y)*(7*x^6) := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hxy)
      _ = 7*(x-y)*x^6 := by ring

/-- Conversion from the two fractional coordinates of an original candidate. -/
theorem joint_coordinates {n m a b u v : ℤ} (hn : 1 < n) (hm : n < m)
    (hTop : m < n^3) (ha : 0 < a) (hu : 0 < u)
    (hSecond : a*m=b*n^2) (hShift : u*(m+1)=v*(n+1))
    (hDiv : n^7+1 ∣ m^7+1) :
    ∃ l k : ℤ, 0 < l ∧ l < a*u ∧ 0 < u*b ∧ u*b=l*(n+1)-a*u ∧
      (u*b)^7+(a*u)^7=(k*u^7)*(n^7+1) := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  have hsq : 0 ≤ n^2 := sq_nonneg n
  have hb : 0 < b := pos_of_mul_pos_left (by rw [←hSecond]; exact mul_pos ha hm0) hsq
  have hbTop : b < a*n := by
    apply lt_of_mul_lt_mul_right _ hsq
    rw [← hSecond, show a*n*n^2=a*n^3 by ring]
    exact mul_lt_mul_of_pos_left hTop ha
  let l := a*v-u*b*(n-1)
  have hCoord : u*b+a*u=l*(n+1) := by
    dsimp [l]
    linear_combination a*hShift-u*hSecond
  have hl : 0 < l := pos_of_mul_pos_left (by rw [← hCoord]; positivity) (by omega)
  have hlTop : l < a*u := by
    have hMul : l*(n+1) < (a*u)*(n+1) := by
      rw [← hCoord]
      nlinarith only [mul_lt_mul_of_pos_left hbTop hu]
    exact lt_of_mul_lt_mul_right hMul (by omega)
  have hPow := congrArg (fun z : ℤ => z^7) hSecond
  have split : b^7+a^7 = a^7*(m^7+1) - (n^7+1)*(b^7*(n^7-1)) := by
    linear_combination -hPow
  have div_b : n^7+1 ∣ b^7+a^7 := by
    rw [split]
    exact dvd_sub (dvd_mul_of_dvd_right hDiv _) (dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := div_b
  refine ⟨l,k,hl,hlTop,mul_pos hu hb,by linarith only [hCoord],?_⟩
  linear_combination u^7*hk

/-- Cubic Padé expansion of `1 - (1 - c/x)^7` bounds an integer quotient carry. -/
theorem pade_three_of_coordinates {n A l y K : ℤ} (hn : 0 < n) (hl : 0 < l)
    (hlt : l < A) (hy : y = l * (n + 1) - A)
    (hEq : y^7 + A^7 = K * (n^7 + 1))
    (hGap : A^7 - l^7 ≤ 7 * (A - l) * A^6) : n^4 < 4 * A^10 := by
  have hA : 0 < A := hl.trans hlt
  by_cases hs : n < 2*A
  · have hA2 : 2 ≤ A := by omega
    have hA6 : 4 ≤ A^6 := by
      have h64 := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℤ)) hA2 6
      norm_num at h64
      omega
    calc
      n^4 < (2*A)^4 := pow_lt_pow_left₀ hs hn.le (by decide)
      _ = 16*A^4 := by ring
      _ ≤ 4*A^10 := by
        have h := mul_le_mul_of_nonneg_right hA6 (show 0 ≤ 4*A^4 by positivity)
        nlinarith only [h]
  let c := A-l
  let x := l*n
  let delta := l^7-K
  let B := A^7-l^7
  let Q := x^3+2*c*x^2+2*c^2*x+c^3
  let M := l^7 * (7*c*(x^2-c*x+c^2))
  let R := c^7 * (6*x^3-9*c*x^2+5*c^2*x-c^3)
  let J := M-Q*delta
  have hc : 0 < c := sub_pos.mpr hlt
  have hxN : n ≤ x := le_mul_of_one_le_left hn.le (by omega)
  have hxA : A ≤ x := by omega
  have hx : 0 < x := hA.trans_le hxA
  have hcA : c ≤ A := by dsimp [c]; omega
  have hcx : c ≤ x := hcA.trans hxA
  have hc2x : 2*c ≤ x := by dsimp [c]; omega
  have hyc : y = x-c := by dsimp [x,c]; linarith only [hy]
  have hDelta : delta*(n^7+1) = x^7-(x-c)^7-B := by
    dsimp [delta, x, B]
    rw [← hyc]
    linear_combination hEq
  have hJ : J*(n^7+1)=M+Q*B+R := by
    have hPade : Q*(x^7-(x-c)^7)+R = 7*c*(x^2-c*x+c^2)*x^7 := by
      dsimp [Q,R]
      ring
    have hM : M*n^7 = 7*c*(x^2-c*x+c^2)*x^7 := by
      have hx7 : x^7 = l^7*n^7 := by simp only [x, mul_pow]
      rw [hx7]
      dsimp [M]
      ring
    calc
      J*(n^7+1) = M*(n^7+1)-Q*(delta*(n^7+1)) := by dsimp [J]; ring
      _ = M+Q*B+R := by rw [hDelta]; linear_combination hM-hPade
  have hB0 : 0 ≤ B := sub_nonneg.mpr (pow_le_pow_left₀ hl.le hlt.le 7)
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hInnerPos : 0 < x^2-c*x+c^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hcx) hx.le, sq_pos_of_pos hc]
  have hMPos : 0 < M := by dsimp [M]; positivity
  have hDiff : 0 ≤ x-c := sub_nonneg.mpr hcx
  have hR0 : 0 ≤ R := by
    have h : 6*x^3-9*c*x^2+5*c^2*x-c^3 =
        6*(x-c)^3+9*c*(x-c)^2+5*c^2*(x-c)+c^3 := by ring
    dsimp [R]
    rw [h]
    positivity
  have hJPosProd : 0 < J*(n^7+1) := by rw [hJ]; positivity
  have hJ1 : 1 ≤ J := by
    have h := pos_of_mul_pos_left hJPosProd (by positivity : 0 ≤ n^7+1)
    omega
  have hQ3 : Q ≤ 3*x^3 := by
    dsimp [Q]
    nlinarith only [mul_le_mul_of_nonneg_right hc2x (sq_nonneg x),
      mul_le_mul_of_nonneg_right hc2x (show 0 ≤ c*x by positivity),
      mul_le_mul_of_nonneg_right hc2x (sq_nonneg c), pow_nonneg hx.le 3]
  have hQB : Q*B ≤ 21*c*A^6*x^3 := calc
    Q*B ≤ (3*x^3)*B := mul_le_mul_of_nonneg_right hQ3 hB0
    _ ≤ (3*x^3)*(7*c*A^6) := mul_le_mul_of_nonneg_left hGap (by positivity)
    _ = 21*c*A^6*x^3 := by ring
  have hMUpper : M ≤ 7*c*A^6*x^3 := calc
    M ≤ (l^7)*(7*c*x^2) := by
      dsimp [M]
      have h := mul_le_mul_of_nonneg_left hcx hc.le
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by nlinarith only [h] : x^2-c*x+c^2 ≤ x^2)
          (by positivity)) (by positivity)
    _ ≤ (A^7)*(7*c*x^2) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hl.le hlt.le 7) (by positivity)
    _ = (7*c*A^6*x^2)*A := by ring
    _ ≤ (7*c*A^6*x^2)*x := mul_le_mul_of_nonneg_left hxA (by positivity)
    _ = 7*c*A^6*x^3 := by ring
  have hRUpper : R ≤ 6*c*A^6*x^3 := calc
    R ≤ c^7*(6*x^3) := by
      dsimp [R]
      have h := mul_le_mul_of_nonneg_right hcx (show 0 ≤ c*x by positivity)
      exact mul_le_mul_of_nonneg_left (by
        nlinarith only [h, show 0 ≤ c*x^2 by positivity, show 0 ≤ c^3 by positivity])
        (by positivity)
    _ = (6*c*x^3)*c^6 := by ring
    _ ≤ (6*c*x^3)*A^6 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hc.le hcA 6) (by positivity)
    _ = 6*c*A^6*x^3 := by ring
  have hN7 : n^7 < 34*c*A^6*x^3 := calc
    n^7 < n^7+1 := by omega
    _ ≤ J*(n^7+1) := le_mul_of_one_le_left (by positivity) hJ1
    _ = M+Q*B+R := hJ
    _ ≤ 34*c*A^6*x^3 := by linarith only [hMUpper,hQB,hRUpper]
  have hN4 : n^4 < 34*c*l^3*A^6 := by
    apply lt_of_mul_lt_mul_right _ (pow_nonneg hn.le 3)
    calc
      n^4*n^3 = n^7 := by ring
      _ < 34*c*A^6*x^3 := hN7
      _ = (34*c*l^3*A^6)*n^3 := by dsimp [x]; rw [mul_pow]; ring
  have hWeight : 256*c*l^3 ≤ 27*A^4 := by
    have h : 27*A^4-256*c*l^3 = (l-3*c)^2*(27*l^2+14*c*l+3*c^2) := by
      dsimp [c]
      ring
    have h0 : 0 ≤ (l-3*c)^2*(27*l^2+14*c*l+3*c^2) := by positivity
    linarith only [h,h0]
  have hW := mul_le_mul_of_nonneg_right hWeight (show 0 ≤ 34*A^6 by positivity)
  have hScaled := mul_lt_mul_of_pos_left hN4 (by norm_num : 0 < (256:ℤ))
  nlinarith only [hW,hScaled,pow_nonneg hA.le 10]

/-- For any interior pair, the product of the two reduced denominators satisfies a height bound. -/
theorem pade_three_height {n m : ℤ} (hn : 1 < n) (hm : n < m) (hTop : m < n^3)
    (hDiv : n^7+1 ∣ m^7+1) :
    let a : ℤ := ((m : ℚ) / (n : ℚ)^2).den
    let u : ℤ := (((m : ℚ)+1) / ((n : ℚ)+1)).den
    n^4 < 4 * (a*u)^10 := by
  dsimp only
  let t : ℚ := (m : ℚ) / (n : ℚ)^2
  let s : ℚ := ((m : ℚ)+1) / ((n : ℚ)+1)
  have ha : 0 < (t.den : ℤ) := by exact_mod_cast t.den_pos
  have hu : 0 < (s.den : ℤ) := by exact_mod_cast s.den_pos
  have hSecondRat : (t.num : ℚ)/(t.den : ℚ)=(m : ℚ)/(n : ℚ)^2 := t.num_div_den
  have hShiftRat : (s.num : ℚ)/(s.den : ℚ)=((m : ℚ)+1)/((n : ℚ)+1) := s.num_div_den
  have hnRat : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnShiftRat : (n : ℚ)+1 ≠ 0 := by
    have h : (1 : ℚ) < (n : ℚ) := by exact_mod_cast hn
    linarith
  have hSecond : (t.den : ℤ)*m=t.num*n^2 := by
    rw [mul_comm (t.den : ℤ) m]
    exact_mod_cast ((div_eq_div_iff (by positivity) (pow_ne_zero 2 hnRat)).mp hSecondRat).symm
  have hShift : (s.den : ℤ)*(m+1)=s.num*(n+1) := by
    rw [mul_comm (s.den : ℤ) (m+1)]
    exact_mod_cast ((div_eq_div_iff (by positivity) hnShiftRat).mp hShiftRat).symm
  obtain ⟨l,k,hl,hlTop,_,hcoord,hq⟩ := joint_coordinates hn hm hTop ha hu hSecond hShift hDiv
  change n^4 < 4 * ((t.den : ℤ)*(s.den : ℤ))^10
  exact pade_three_of_coordinates (show 0 < n by omega) hl hlTop hcoord hq
    (seventh_gap hl.le hlTop.le).2

end LittleMimir.A066023.JointDenominator

namespace OMA.R_oeis_a066023_R3_H1_R1

/-- Small complete label 5, integral shift, exactly three occupied labels. -/
def H1 : Prop :=
  ∀ n m : ℕ, 1 < n → n < m → m < n^3 →
    let D := Nat.gcd (n^5-m) (n^2*m+1)
    let F := n*(n-1)*(n^4+n^2+1)+1
    D ≤ (n+1)*n^3 →
    (∀ p e : ℕ, p.Prime → p^e ∣ F → p^e ≤ n^3) →
    (n+1)^5*(n-1)^2 < (m+1)^5 →
    (n : ℤ)^4 < 4 * (((m : ℚ) / (n : ℚ)^2).den : ℤ)^10 →
    ∀ (t : ℤ) (assign : ℕ → Fin 7), (m:ℤ)+1=((n:ℤ)+1)*t →
      let W := fun i : Fin 7 => match i.val with
        | 0 => t
        | 1 => t-1
        | 2 => t+(n:ℤ)-1
        | 3 => (n:ℤ)^2-n+1-t
        | 4 => (n:ℤ)^3-n^2+n-1+t
        | 5 => (n:ℤ)^2*t-n+1
        | _ => (n:ℤ)*t-1
      let support := F.primeFactors.image assign
      (∀ p ∈ F.primeFactors, (p:ℤ)^F.factorization p ∣ W (assign p)) →
      support.card = 3 → (∃ i ∈ support, 4 ≤ i.val) →
      ¬ (n^7+1 ∣ m^7+1)

/-- Small complete label 5, integral shift, at least four occupied labels. -/
def H2 : Prop :=
  ∀ n m : ℕ, 1 < n → n < m → m < n^3 →
    let D := Nat.gcd (n^5-m) (n^2*m+1)
    let F := n*(n-1)*(n^4+n^2+1)+1
    D ≤ (n+1)*n^3 →
    (∀ p e : ℕ, p.Prime → p^e ∣ F → p^e ≤ n^3) →
    (n+1)^5*(n-1)^2 < (m+1)^5 →
    (n : ℤ)^4 < 4 * (((m : ℚ) / (n : ℚ)^2).den : ℤ)^10 →
    ∀ (t : ℤ) (assign : ℕ → Fin 7), (m:ℤ)+1=((n:ℤ)+1)*t →
      let W := fun i : Fin 7 => match i.val with
        | 0 => t
        | 1 => t-1
        | 2 => t+(n:ℤ)-1
        | 3 => (n:ℤ)^2-n+1-t
        | 4 => (n:ℤ)^3-n^2+n-1+t
        | 5 => (n:ℤ)^2*t-n+1
        | _ => (n:ℤ)*t-1
      let support := F.primeFactors.image assign
      (∀ p ∈ F.primeFactors, (p:ℤ)^F.factorization p ∣ W (assign p)) →
      4 ≤ support.card →
      ¬ (n^7+1 ∣ m^7+1)

/-- Small complete label 5, fractional shift with its denominator conditions. -/
def H3 : Prop :=
  ∀ n m g u v : ℕ, 1 < n → n < m → m < n^3 →
    n+1=g*u → m+1=g*v → u.Coprime v → 29 ≤ u → ¬ (7 ∣ u) →
    u ∣ m*(m-1)*(m^4+m^2+1)+1 → 43*n ≤ 20544*v^7 →
    (n : ℤ)^4 < 4 * ((((m : ℚ) / (n : ℚ)^2).den : ℤ) * u)^10 →
    let D := Nat.gcd (n^5-m) (n^2*m+1)
    let F := n*(n-1)*(n^4+n^2+1)+1
    D ≤ (n+1)*n^3 →
    (∀ p e : ℕ, p.Prime → p^e ∣ F → p^e ≤ u*n^3) →
    ¬ (n^7+1 ∣ m^7+1)

/-- A large complete label 5 made up of several small prime powers.
This child uses the exact full-polynomial test at the complementary divisor. -/
def H4 : Prop :=
  ∀ n A L D c m : ℕ, 1 < n → 0 < L → L < A → A < n → n < A^2 →
    n * A < L^3 → A.Coprime L → 0 < c → n < m → m < n^3 →
    let S := A*n^2+L
    let g := Nat.gcd (n+1) (m+1)
    let u := (n+1)/g
    let v := (m+1)/g
    let F := n*(n-1)*(n^4+n^2+1)+1
    let X := (c:ℤ)*L-2*(A:ℤ)^3
    let Y := (A:ℤ)^3
    n^7+1=D*S → m*S+A=L*n^5 → n*L^3=A^3+c*S →
    S ∣ A^7+L^7 → D^2 < n^9 → (n+1)*n^3 < D →
    D = g * Nat.gcd F (u*(n*(n-1)*(n^2+1)+1)-v) →
    2 ≤ (D/g).primeFactors.card →
    (∀ p e : ℕ, p.Prime → p^e ∣ F → p^e ≤ u*n^3) →
    (n : ℤ)^4 < 4 * ((((m : ℚ) / (n : ℚ)^2).den : ℤ) * u)^10 →
    ¬ ((S:ℤ) ∣ X^6+X^5*Y+X^4*Y^2+X^3*Y^3+X^2*Y^4+X*Y^5+Y^6)


open LittleMimir.ReductionDesign LittleMimir.R4R3

private theorem F_cast {n : ℕ} (hn : 1 ≤ n) :
    ((n*(n-1)*(n^4+n^2+1)+1:ℕ):ℤ) = (n:ℤ)^6-n^5+n^4-n^3+n^2-n+1 := by
  push_cast [Nat.cast_sub hn]
  ring

private theorem factor_seven {n : ℕ} (hn : 1 ≤ n) :
    n^7+1=(n+1)*(n*(n-1)*(n^4+n^2+1)+1) := by
  zify [hn]
  ring

private theorem factor_five {n : ℕ} (hn : 1 ≤ n) :
    n^5+1=(n+1)*(n*(n-1)*(n^2+1)+1) := by
  zify [hn]
  ring

/-- A local dispatcher to the precise R3.H1 proposition. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a066023_R3.H1 := by
  intro h1 h2 h3 h4 n m hn hm ht
  dsimp only
  intro _ hSmooth hr
  let F := n*(n-1)*(n^4+n^2+1)+1
  let G := n*(n-1)*(n^2+1)+1
  let g := Nat.gcd (n+1) (m+1)
  let u := (n+1)/g
  let v := (m+1)/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hnu : n+1=g*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
  have hu0 : u ≠ 0 := by intro h0; simp [h0] at hnu
  have hmv : m+1=g*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
  have hcuv : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu0
  have hRatio : ((m : ℚ)+1)/((n : ℚ)+1) = (v : ℚ)/u := by
    apply (div_eq_div_iff (by positivity) huq).2
    have hnq : (n : ℚ)+1 = (g : ℚ)*u := by exact_mod_cast hnu
    have hmq : (m : ℚ)+1 = (g : ℚ)*v := by exact_mod_cast hmv
    rw [hnq, hmq]
    ring
  have hDen : ((((m : ℚ)+1)/((n : ℚ)+1)).den : ℤ) = u := by
    rw [hRatio]
    simpa only [Int.cast_natCast] using Rat.den_div_eq_of_coprime (a := (v : ℤ))
      (b := (u : ℤ)) (by exact_mod_cast Nat.pos_of_ne_zero hu0)
      (by simpa only [Int.natAbs_natCast] using hcuv.symm)
  have hHeight := LittleMimir.A066023.JointDenominator.pade_three_height
    (by exact_mod_cast hn : (1 : ℤ) < n) (by exact_mod_cast hm : (n : ℤ) < m)
    (by exact_mod_cast ht : (m : ℤ) < (n : ℤ)^3)
    (by exact_mod_cast hr : (n : ℤ)^7+1 ∣ (m : ℤ)^7+1)
  change (n : ℤ)^4 < 4*((((m : ℚ) / (n : ℚ)^2).den : ℤ) * ((((m : ℚ)+1)/((n : ℚ)+1)).den : ℤ))^10 at hHeight
  rw [hDen] at hHeight
  have hsmall : ∀ p e : ℕ, p.Prime → p^e ∣ F → p^e ≤ u*n^3 := by
    intro p e hp hdiv
    have hz : (p:ℤ)^e ∣ (F:ℤ) := by exact_mod_cast hdiv
    rw [F_cast (show 1≤n by omega)] at hz
    have hh := hSmooth p e hp hz
    exact_mod_cast hh
  let D₀ := Nat.gcd (n^5-m) (n^2*m+1)
  by_cases hsmallD : D₀ ≤ (n+1)*n^3
  · by_cases hU : u=1
    · have hgN : n+1=g := by simpa [hU] using hnu
      have hshift : n+1 ∣ m+1 := ⟨v, by rw [hgN]; exact hmv⟩
      have hbound : ∀ p e : ℕ, p.Prime → p^e ∣ F → p^e ≤ n^3 := by
        simpa [hU] using hsmall
      have hG2 := OMA.Forge.CertG2.main_G2_nat n m (by omega) hm hshift hr
      have hHeightInt : (n : ℤ)^4 < 4 * (((m : ℚ) / (n : ℚ)^2).den : ℤ)^10 := by
        simpa only [hU, Nat.cast_one, mul_one] using hHeight
      obtain ⟨t, assign, hmt, hw, hcard, hhigher⟩ :=
        LittleMimir.original_integral_support hn hm ht hshift hr
      change 3 ≤ (F.primeFactors.image assign).card at hcard
      change 4 ≤ (F.primeFactors.image assign).card ∨
        (∃ i ∈ F.primeFactors.image assign, 4 ≤ i.val) at hhigher
      by_cases hthree : (F.primeFactors.image assign).card = 3
      · have hhigh := hhigher.resolve_left (by omega)
        exact h1 n m hn hm ht hsmallD hbound hG2 hHeightInt t assign hmt hw hthree hhigh hr
      · have hfour : 4 ≤ (F.primeFactors.image assign).card := by omega
        exact h2 n m hn hm ht hsmallD hbound hG2 hHeightInt t assign hmt hw hfour hr
    · have hu : 1 < u := by
        exact lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hu0) (fun h => hU h.symm)
      have hzr : (n:ℤ)^7+1 ∣ (m:ℤ)^7+1 := by exact_mod_cast hr
      have hzg : (0:ℤ) < g := by exact_mod_cast hg
      have hznu : (n:ℤ)+1=(g:ℤ)*u := by exact_mod_cast hnu
      have hzmv : (m:ℤ)+1=(g:ℤ)*v := by exact_mod_cast hmv
      have hzcu := Nat.isCoprime_iff_coprime.mpr hcuv
      have hz7 := OMA.Forge.CertGeneralH.h_not_div_7 n m g u v hzg hznu hzmv
        (fun ⟨h7u,h7v⟩ => by
          have hf := hzcu.isUnit_of_dvd' h7u h7v
          norm_num [Int.isUnit_iff] at hf) hzr
      have h7 : ¬ 7 ∣ u := fun h => hz7 (by exact_mod_cast h)
      have hUP := OMA.Forge.CertGeneralH.u_dvd_Phi14_k n m g u v hzg hznu hzmv hzcu hzr
      change (u:ℤ) ∣ (m:ℤ)^6-m^5+m^4-m^3+m^2-m+1 at hUP
      have hu29 := denominator_ge_twenty_nine hu h7 hUP
      have hm1 : 1 ≤ m := hn.le.trans hm.le
      rw [← F_cast hm1] at hUP
      have hUPN : u ∣ m*(m-1)*(m^4+m^2+1)+1 := by exact_mod_cast hUP
      have hV := OMA.Forge.CertGeneralH.universal_vu_n17_bound n m g u v
        (by exact_mod_cast (show 2≤n by omega)) (by exact_mod_cast hm) hzg hznu hzmv hzr
      have hVN : 43*n ≤ 20544*v^7 := by exact_mod_cast hV
      exact h3 n m g u v hn hm ht hnu hmv hcuv hu29 h7 hUPN hVN hHeight hsmallD hsmall hr
  · have hAbove : (n+1)*n^3 < D₀ := Nat.lt_of_not_ge hsmallD
    let x := n^5-m
    let y := n^2*m+1
    have hn0 : 0<n := by omega
    have hn35 : n^3≤n^5 := Nat.pow_le_pow_right hn0 (by decide)
    have hxm : x+m=n^5 := Nat.sub_add_cancel (ht.le.trans hn35)
    have hx : 0<x := by dsimp [x]; omega
    have hy : 0<y := by dsimp [y]; positivity
    have hN : n^7+1=n^2*x+y := by
      dsimp [y]
      nlinarith only [Nat.mul_le_mul_left (n^2) hxm.le,Nat.mul_le_mul_left (n^2) hxm.ge]
    let D := Nat.gcd x y
    have hD : 0<D := Nat.gcd_pos_of_pos_left _ hx
    let A := x/D
    let L := y/D
    have hA : D*A=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    have hL : D*L=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
    have hAp : 0<A := Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left ..)) hD
    have hLp : 0<L := Nat.div_pos (Nat.le_of_dvd hy (Nat.gcd_dvd_right ..)) hD
    have hcop : A.Coprime L := Nat.coprime_div_gcd_div_gcd hD
    have hzn : (2:ℤ)≤n := by exact_mod_cast hn
    have hzD : (0:ℤ)<D := by exact_mod_cast hD
    have hzA : (0:ℤ)<A := by exact_mod_cast hAp
    have hzN : (0:ℤ)<n := by exact_mod_cast hn0
    have hxe : (D:ℤ)*A + m=(n:ℤ)^5 := by exact_mod_cast (hA ▸ hxm)
    have hye : (D:ℤ)*L=(n:ℤ)^2*m+1 := by exact_mod_cast hL
    have hsep : (A:ℤ)*(n:ℤ)^2+L ∣ (n:ℤ)^7+1 :=
      ⟨D,by linear_combination -(n:ℤ)^2*hxe-hye⟩
    have hcoord : (m:ℤ)*((A:ℤ)*(n:ℤ)^2+L)=(L:ℤ)*(n:ℤ)^5-A := by
      linear_combination L*hxe-A*hye
    have ht' : (m:ℤ)<(n:ℤ)^3 := by exact_mod_cast ht
    have hm0 : (0:ℤ) < m := by exact_mod_cast (hn0.trans hm)
    have htr : (D:ℤ)*A<(n:ℤ)^5 := by linarith only [hxe,hm0]
    have hlarge : (n:ℤ)<(A:ℤ)^2 := by
      by_cases hAn : n≤A
      · have hz : (n:ℤ)≤A := by exact_mod_cast hAn
        nlinarith only [hz,hzn,mul_nonneg (show 0≤(A:ℤ)-2 by omega) hzA.le]
      have hAn' : A<n := by omega
      have hheight := primitive_height hn hAp hLp hcop hAn' hsep hcoord hr
      have hLA : L≤A := by
        by_contra! hlt
        have hdiff : (A:ℤ)+1≤L := by exact_mod_cast hlt
        have hA' : (A:ℤ)≤n := by exact_mod_cast hAn'.le
        have hDlo := mul_le_mul_of_nonneg_left hA' hzD.le
        have hDhi := mul_le_mul_of_nonneg_left hdiff hzD.le
        have hN3 : (n:ℤ)^3≤(n:ℤ)^4 := pow_le_pow_right₀ (by omega) (by decide)
        have hN5 : (n:ℤ)^3+(n:ℤ)^4≤(n:ℤ)^5 := by
          nlinarith only [hN3,mul_nonneg (show (0:ℤ)≤n-2 by omega) (pow_nonneg hzN.le 4)]
        have hM : (m:ℤ)+1≤(n:ℤ)^3 := by omega
        have hDL : (D:ℤ)<(n:ℤ)^3 := by
          nlinarith only [hDhi,hxe,hye,mul_le_mul_of_nonneg_left hM (sq_nonneg (n:ℤ)),ht',
            show (1:ℤ)≤(n:ℤ)^2 by nlinarith only [hzn,sq_nonneg ((n:ℤ)-1)]]
        nlinarith only [hDlo,hxe,ht',hN5,mul_lt_mul_of_pos_right hDL hzN]
      have hLA' : (L:ℤ)≤A := by exact_mod_cast hLA
      have hbound := hheight.trans_le (pow_le_pow_left₀ (by positivity) hLA' 3)
      by_contra! h
      nlinarith only [hbound,mul_le_mul_of_nonneg_right h hzA.le]
    have h2 := pow_lt_pow_left₀ htr (mul_nonneg hzD.le hzA.le) (by decide : 2≠0)
    have h3 := mul_lt_mul_of_pos_left hlarge (sq_pos_of_pos hzD)
    have hfinal : (D:ℤ)^2<(n:ℤ)^9 := by
      by_contra! h
      nlinarith only [h2,h3,mul_le_mul_of_nonneg_right h hzN.le]

    let S := A*n^2+L
    have hNs : n^7+1=D*S := by
      change n^7+1=D*(A*n^2+L)
      rw [hN,← hA,← hL]
      ring
    have hcoord' : m*S+A=L*n^5 := by
      change m*(A*n^2+L)+A=L*n^5
      exact_mod_cast (show (m:ℤ)*((A:ℤ)*(n:ℤ)^2+L)+A=(L:ℤ)*(n:ℤ)^5 by linarith only [hcoord])
    have hnorm : S ∣ A^7+L^7 := by
      have hpoly := (show Odd 7 by decide).add_dvd_pow_add_pow ((A:ℤ)*(n:ℤ)^2) (L:ℤ)
      obtain ⟨z,hz⟩ := hpoly
      obtain ⟨t,htt⟩ := hsep
      have hv : ((A:ℤ)*(n:ℤ)^2+L) ∣ (A:ℤ)^7+(L:ℤ)^7 := by
        refine ⟨z-(A:ℤ)^7*((n:ℤ)^7-1)*t,?_⟩
        linear_combination hz-(A:ℤ)^7*((n:ℤ)^7-1)*htt
      exact_mod_cast hv
    have hnn : n<A^2 := by exact_mod_cast hlarge
    have hD9 : D^2<n^9 := by exact_mod_cast hfinal
    change (n+1)*n^3 < D at hAbove
    have hcase : A<n := by
      by_contra! hAn
      have hDz' : ((n:ℤ)+1)*(n:ℤ)^3 < (D:ℤ) := by exact_mod_cast hAbove
      have hAn' : (n:ℤ) ≤ A := by exact_mod_cast hAn
      have hDA := mul_le_mul_of_nonneg_left hAn' hzD.le
      nlinarith only [htr,hDA,mul_lt_mul_of_pos_right hDz' hzN,pow_nonneg hzN.le 4]
    have hH := primitive_height (by omega : 2≤n) hAp hLp hcop hcase hsep hcoord hr
    have hHH : n*A<L^3 := by exact_mod_cast hH
    have hLA := OMA.Forge.R4H1.L_lt_A hn hAp hcop hcase hnn hcoord' ht
    obtain ⟨c,hc,hCS⟩ := OMA.Forge.R4H1.exists_c_pos hAp hLp hcase hHH hNs
    have hS : 0<S := by dsimp [S]; positivity
    have hDidentity : D = g*Nat.gcd F (u*G-v) := by
      rw [← GcdCoordinates.original_gcd rfl hS.ne' hNs hcoord' hcop]
      exact GcdCoordinates.normalized_gcd hnu hmv (factor_seven (by omega))
        (factor_five (by omega)) (ht.le.trans hn35) hcuv
    have hDdiv : D/g=Nat.gcd F (u*G-v) := by
      rw [hDidentity, Nat.mul_div_cancel_left _ hg]
    have hFD : D/g ∣ F := by rw [hDdiv]; exact Nat.gcd_dvd_left ..
    have hBD : u*n^3 < D/g := by
      apply Nat.lt_of_mul_lt_mul_left
      have hgd : g ∣ D := ⟨_,hDidentity⟩
      rw [Nat.mul_div_cancel' hgd, ← mul_assoc, ← hnu]
      exact hAbove
    have hBD1 : 1≤u*n^3 := Nat.succ_le_of_lt
      (Nat.mul_pos (Nat.pos_of_ne_zero hu0) (pow_pos hn0 _))
    have hPrimes := at_least_two_primes_of_greater_than_bound hFD hBD1 hBD hsmall
    have hzd : (D:ℤ)≠0 := hzD.ne'
    have hzs : (S:ℤ)≠0 := by exact_mod_cast hS.ne'
    have hzS : (S:ℤ)=(A:ℤ)*(n:ℤ)^2+L := by simp [S]
    have hzNs : (n:ℤ)^7+1=(D:ℤ)*S := by exact_mod_cast hNs
    have hzCs : (m:ℤ)*S+A=(L:ℤ)*(n:ℤ)^5 := by exact_mod_cast hcoord'
    have hzCS : (c:ℤ)*S = (n:ℤ)*L^3-A^3 := by
      have hh : (n:ℤ)*L^3=(A:ℤ)^3+(c:ℤ)*S := by exact_mod_cast hCS
      linarith only [hh]
    have hh : (D:ℤ)*(S:ℤ) ∣ (m:ℤ)^7+1 := by rw [←hzNs]; exact_mod_cast hr
    have hpoly := (LittleMimir.R4.translated_equivalence hzd hzs hzS hzNs hzCs
      (Nat.isCoprime_iff_coprime.mpr hcop) hzCS).1 hh
    exact h4 n A L D c m hn hLp hLA hcase hnn hHH hcop hc hm ht hNs hcoord' hCS
      hnorm hD9 hAbove hDidentity hPrimes hsmall hHeight hpoly


end OMA.R_oeis_a066023_R3_H1_R1
