import OMAReductions.R_oeis_a066023_R1
import Mathlib

-- The prime-power classification follows Wesley Fei's merged R3.
-- The support split builds on the Forge cover proof and Geespe's divided witnesses.

open scoped BigOperators

namespace LittleMimir

private theorem cross_bound {n a l c : ℤ} (hn : 2 ≤ n) (hl : 0 < l)
    (hla : l < a) (hc : 0 < c) (hca : c * a ≤ n - 1) :
    2*c*a*l*n^2+c*l^2 ≤ l*(n-1)*(2*n^2+1) := by
  have hl0 : 0 ≤ l := hl.le
  have hc0 : 0 ≤ c := hc.le
  have hs : 0 ≤ 2 * n^2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hca hl0) hs
  have hsq := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hla.le hc0).trans hca) hl0
  nlinarith only [hmul, hsq]

/-- The inequalities left by an integral cover supported on labels four and five. -/
theorem no_labels45 {n a l c : ℤ} (hn : 2 ≤ n) (hl : 0 < l)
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

/-- The inequalities left by labels five and six force an exact product identity. -/
theorem labels56_identity {n a l c : ℤ} (hn : 2 ≤ n) (hl : 0 < l)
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


/-- Excludes the last two-label possibility, using the unit relation from the factorization. -/
theorem no_labels56 {n a l c q : ℤ} (hn : 2 ≤ n) (hl : 0 < l)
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


private def cyclotomic14 (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

/-- In the integral branch, labels 5 and either of the labels 4 and 6 cannot cover the modulus. -/
theorem no_exceptional_pair {n t d q : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) (hd : 0 < d) (hq : 0 < q)
    (hfac : d*q = cyclotomic14 n) (h5 : q ∣ n^2*t-n+1)
    (hother : d ∣ n^3-n^2+n-1+t ∨ d ∣ n*t-1) : False := by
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


private def label (n t : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => t
  | 1 => t-1
  | 2 => t+n-1
  | 3 => n^2-n+1-t
  | 4 => n^3-n^2+n-1+t
  | 5 => n^2*t-n+1
  | _ => n*t-1

private theorem label_pos {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) (i : Fin 7) : 0 < label n t i := by
  have h0 : 0 ≤ n := by omega
  have h1 : 2 ≤ t := by omega
  have h2 := mul_nonneg (sq_nonneg n) (show 0 ≤ n-1 by omega)
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg n)
  have h4 := mul_le_mul_of_nonneg_left h1 h0
  have h5 := mul_nonneg h0 (show 0 ≤ n-1 by omega)
  fin_cases i <;> norm_num [label] <;> nlinarith only [hn, ht, htmax, h1, h2, h3, h4, h5]

private theorem label_low {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) {i : Fin 7} (hi : i.val < 4) : label n t i ≤ n^2-1 := by
  fin_cases i <;> norm_num [label] at * <;> omega

private theorem label_upper {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) (i : Fin 7) : label n t i ≤ n^4-n^3-n+1 := by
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

private theorem low_pair {n t d q : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) (hd : 0 < d) (hq : 0 < q)
    (hfac : d*q = cyclotomic14 n) {i j : Fin 7} (hi : i.val < 4)
    (hD : d ∣ label n t i) (hQ : q ∣ label n t j) : False := by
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

private theorem labels46 {n t d q : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) (_hd : 0 < d) (hq : 0 < q)
    (hfac : d*q = cyclotomic14 n) (h4 : d ∣ label n t 4)
    (h6 : q ∣ label n t 6) : False := by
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

/-- Two distinct cyclotomic labels in the integral branch cannot support a cover of Φ₁₄(n). -/
theorem no_two_label_cover {n t d q : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) (hd : 0 < d) (hq : 0 < q)
    (hfac : d*q = cyclotomic14 n) {i j : Fin 7} (hij : i ≠ j)
    (hD : d ∣ label n t i) (hQ : q ∣ label n t j) : False := by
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


/-- Any positive cyclotomic cover by the seven integral witnesses has at least three active labels. -/
theorem three_labels {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t) (htmax : t ≤ n^2-n)
    (q : Fin 7 → ℤ) (hq : ∀ i, 0 < q i) (hdvd : ∀ i, q i ∣ label n t i)
    (hfac : (∏ i, q i) = cyclotomic14 n) :
    3 ≤ (Finset.univ.filter fun i => q i ≠ 1).card := by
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
      (by simpa using hprod) (show (0 : Fin 7) ≠ 1 by decide) (one_dvd _) (one_dvd _)
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    rw [hi, Finset.prod_singleton] at hprod
    obtain ⟨j, hj⟩ : ∃ j : Fin 7, i ≠ j := by
      by_cases he : i = 0
      · exact ⟨1, by rw [he]; decide⟩
      · exact ⟨0, he⟩
    exact no_two_label_cover (j := j) (q := 1) hn ht htmax (hq i) (by decide)
      (by simpa using hprod) hj (hdvd i) (one_dvd _)
  · obtain ⟨i,j,hij,hS⟩ := Finset.card_eq_two.mp h2
    rw [hS, Finset.prod_insert (by simpa using hij), Finset.prod_singleton] at hprod
    exact no_two_label_cover hn ht htmax (hq i) (hq j) hprod hij (hdvd i) (hdvd j)


private theorem label_at_most_second {n t : ℤ} (hn : 2 ≤ n) {i : Fin 7}
    (hi : i.val < 3) : label n t i ≤ t+n-1 := by
  fin_cases i <;> norm_num at hi
  · change t ≤ t+n-1
    omega
  · change t-1 ≤ t+n-1
    omega
  · exact le_rfl

private theorem three_low_product_lt {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) {i j k : Fin 7} (hij : i.val < j.val)
    (hjk : j.val < k.val) (hk : k.val < 4) :
    label n t i * label n t j * label n t k < cyclotomic14 n := by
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

/-- Three distinct labels with indices below four cannot carry the cyclotomic modulus. -/
theorem three_low_labels_impossible {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) {i j k : Fin 7} (hij : i.val < j.val)
    (hjk : j.val < k.val) (hk : k.val < 4) {x y z : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxd : x ∣ label n t i) (hyd : y ∣ label n t j) (hzd : z ∣ label n t k)
    (hfac : x*y*z = cyclotomic14 n) : False := by
  have hX := Int.le_of_dvd (label_pos hn ht htmax i) hxd
  have hY := Int.le_of_dvd (label_pos hn ht htmax j) hyd
  have hZ := Int.le_of_dvd (label_pos hn ht htmax k) hzd
  have hXY := mul_le_mul hX hY hy.le (hx.le.trans hX)
  have hXYZ := mul_le_mul hXY hZ hz.le (mul_nonneg (hx.le.trans hX) (hy.le.trans hY))
  exact not_lt_of_ge (hfac ▸ hXYZ) (three_low_product_lt hn ht htmax hij hjk hk)

end LittleMimir


namespace LittleMimir

private theorem cast_cyclotomicValue {q n : ℕ} (h : (q : ℤ) ∣ ((n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-(n:ℤ)+1)) :
    (n : ZMod q)^6 - (n : ZMod q)^5 + (n : ZMod q)^4 - (n : ZMod q)^3 +
      (n : ZMod q)^2 - n + 1 = 0 := by
  let cyclotomicValue := fun n : ℤ => n^6-n^5+n^4-n^3+n^2-n+1
  simpa [cyclotomicValue] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h

private theorem dvd_pow_seven_add_one {q n : ℕ} (h : (q : ℤ) ∣ ((n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-(n:ℤ)+1)) :
    (q : ℤ) ∣ (n : ℤ)^7 + 1 := by
  let cyclotomicValue := fun n : ℤ => n^6-n^5+n^4-n^3+n^2-n+1
  have hid : (n : ℤ)^7 + 1 = ((n : ℤ) + 1) * cyclotomicValue n := by
    unfold cyclotomicValue
    ring
  rw [hid]
  exact Dvd.dvd.mul_left h _

private theorem neg_natCast_seventh_eq_one {q n : ℕ} (h : (q : ℤ) ∣ (n : ℤ)^7 + 1) :
    (-(n : ZMod q))^7 = 1 := by
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  push_cast at hzero
  linear_combination -hzero

private theorem lift_seventh_root {p e : ℕ} (hp : p.Prime) (hp7 : p ≠ 7) {x y : ℤ}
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

private theorem root_index_of_prime_power {n m p e : ℕ}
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

private def label7 (a t : ZMod 7) (i : Fin 7) : ZMod 7 :=
  match i.val with
  | 0 => t
  | 1 => t-1
  | 2 => t+a-1
  | 3 => a^2-a+1-t
  | 4 => a^3-a^2+a-1+t
  | 5 => a^2*t-a+1
  | _ => a*t-1

private theorem label7_cast (n t : ℤ) (i : Fin 7) :
    (label n t i : ZMod 7) = label7 (n : ZMod 7) (t : ZMod 7) i := by
  fin_cases i <;> simp [label,label7]

/-- Every prime power dividing the full cyclotomic modulus selects an integral
witness. This includes the possible ramified prime 7. -/
theorem integral_prime_power_label {n m p e : ℕ} {t : ℤ}
    (hmt : (m:ℤ)+1=((n:ℤ)+1)*t) (hd : n^7+1 ∣ m^7+1)
    (hp : p.Prime) (hF : (p:ℤ)^e ∣ cyclotomic14 n) :
    ∃ i : Fin 7, (p:ℤ)^e ∣ label n t i := by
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

/-- A subtraction-safe natural-number representation of Φ₁₄(n). -/
private def cyclotomic14Nat (n : ℕ) : ℕ := n*(n-1)*(n^4+n^2+1)+1

private theorem cyclotomicNat_cast {n : ℕ} (hn : 1 ≤ n) :
    (cyclotomic14Nat n:ℤ) = cyclotomic14 n := by
  unfold cyclotomic14Nat cyclotomic14
  push_cast [Nat.cast_sub hn]
  ring

/-- An original integral-shift candidate supplies an exact prime-power assignment. -/
theorem assignment_of_integral_candidate {n m : ℕ}
    (hshift : n+1 ∣ m+1) (hd : n^7+1 ∣ m^7+1) :
    ∃ (t : ℤ) (assign : ℕ → Fin 7), (m:ℤ)+1=((n:ℤ)+1)*t ∧
      ∀ p ∈ (cyclotomic14Nat n).primeFactors,
        (p:ℤ)^(cyclotomic14Nat n).factorization p ∣ label n t (assign p) := by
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

end LittleMimir

namespace LittleMimir.A066023.R1Ramified

private def F (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
private def G (n : ℤ) : ℤ := n^4-n^3+n^2-n+1
private def W4 (n t : ℤ) : ℤ := t+n^3-n^2+n-1
private def W6 (n t : ℤ) : ℤ := n*t-1

private def center (n k : ℤ) : ℤ :=
  49*n^4+(14*k-49)*n^3+(49-2*k^2)*n^2+(49-14*k)*n-49

private def radicand (n k : ℤ) : ℤ := 49^2*(G n)^2+1372*k*n*F n

private theorem square_gap {r z q : ℤ} (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hlo : r^2 < q) (hhi : q < (r+1)^2) (heq : z^2 = q) : False := by
  have hrz : r < z := by
    by_contra! h
    have hp := pow_le_pow_left₀ hz h 2
    omega
  have hp := pow_le_pow_left₀ (show 0 ≤ r+1 by omega) (show r+1 ≤ z by omega) 2
  omega

set_option maxHeartbeats 800000 in
private theorem large_certificates {n k : ℤ} (hn : 42 ≤ n) (hk : 1 ≤ k) (hk' : k ≤ 6) :
    0 < center n k - 2*n^2 ∧ (center n k - 2*n^2)^2 < radicand n k ∧
      radicand n k < (center n k + 2*n^2)^2 := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n = x + 42 := ⟨n-42, by omega, by ring⟩
  unfold center radicand G F
  interval_cases k
  · have hpos : 0 < 149960825 + 14339843 * x ^ 1 + 514251 * x ^ 2 + 8197 * x ^ 3 + 49 * x ^ 4 := by positivity
    have hlow : 0 < 11676466368 + 25881622032 * x ^ 1 + 3008020624 * x ^ 2 + 142922948 * x ^ 3 + 3414500 * x ^ 4 + 40880 * x ^ 5 + 196 * x ^ 6 := by positivity
    have hhigh : 0 < 2104620483168 + 277260658416 * x ^ 1 + 15085319928 * x ^ 2 + 433051220 * x ^ 3 + 6899396 * x ^ 4 + 57624 * x ^ 5 + 196 * x ^ 6 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (norm := ring_nf) hpos ; norm_num
    · linear_combination (norm := ring_nf) hlow ; norm_num
    · linear_combination (norm := ring_nf) hhigh ; norm_num
  · have hpos : 0 < 150986885 + 14413413 * x ^ 1 + 516009 * x ^ 2 + 8211 * x ^ 3 + 49 * x ^ 4 := by positivity
    have hlow : 0 < 165421216800 + 44350179888 * x ^ 1 + 3895537240 * x ^ 2 + 164250436 * x ^ 3 + 3670784 * x ^ 4 + 42112 * x ^ 5 + 196 * x ^ 6 := by positivity
    have hhigh : 0 < 1965355491456 + 260519832720 * x ^ 1 + 14280259728 * x ^ 2 + 413691236 * x ^ 3 + 6666584 * x ^ 4 + 56504 * x ^ 5 + 196 * x ^ 6 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (norm := ring_nf) hpos ; norm_num
    · linear_combination (norm := ring_nf) hlow ; norm_num
    · linear_combination (norm := ring_nf) hhigh ; norm_num
  · have hpos : 0 < 152005889 + 14486647 * x ^ 1 + 517763 * x ^ 2 + 8225 * x ^ 3 + 49 * x ^ 4 := by positivity
    have hlow : 0 < 358724612736 + 67458062448 * x ^ 1 + 5000624832 * x ^ 2 + 190678124 * x ^ 3 + 3986828 * x ^ 4 + 43624 * x ^ 5 + 196 * x ^ 6 := by positivity
    have hhigh : 0 < 1786432279968 + 239130199056 * x ^ 1 + 13257289864 * x ^ 2 + 389225676 * x ^ 3 + 6373980 * x ^ 4 + 55104 * x ^ 5 + 196 * x ^ 6 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (norm := ring_nf) hpos ; norm_num
    · linear_combination (norm := ring_nf) hlow ; norm_num
    · linear_combination (norm := ring_nf) hhigh ; norm_num
  · have hpos : 0 < 153017837 + 14559545 * x ^ 1 + 519513 * x ^ 2 + 8239 * x ^ 3 + 49 * x ^ 4 := by positivity
    have hlow : 0 < 634727207520 + 100360016400 * x ^ 1 + 6569636584 * x ^ 2 + 228092396 * x ^ 3 + 4432952 * x ^ 4 + 45752 * x ^ 5 + 196 * x ^ 6 := by positivity
    have hhigh : 0 < 1524710295360 + 207937010736 * x ^ 1 + 11770057152 * x ^ 2 + 353768156 * x ^ 3 + 5951264 * x ^ 4 + 53088 * x ^ 5 + 196 * x ^ 6 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (norm := ring_nf) hpos ; norm_num
    · linear_combination (norm := ring_nf) hlow ; norm_num
    · linear_combination (norm := ring_nf) hhigh ; norm_num
  · have hpos : 0 < 154022729 + 14632107 * x ^ 1 + 521259 * x ^ 2 + 8253 * x ^ 3 + 49 * x ^ 4 := by positivity
    have hlow : 0 < 1036270831680 + 148182338640 * x ^ 1 + 8847909616 * x ^ 2 + 282363508 * x ^ 3 + 5079380 * x ^ 4 + 48832 * x ^ 5 + 196 * x ^ 6 := by positivity
    have hhigh : 0 < 1137347707104 + 161813970864 * x ^ 1 + 9573224472 * x ^ 2 + 301448420 * x ^ 3 + 5328212 * x ^ 4 + 50120 * x ^ 5 + 196 * x ^ 6 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (norm := ring_nf) hpos ; norm_num
    · linear_combination (norm := ring_nf) hlow ; norm_num
    · linear_combination (norm := ring_nf) hhigh ; norm_num
  · have hpos : 0 < 155020565 + 14704333 * x ^ 1 + 523001 * x ^ 2 + 8267 * x ^ 3 + 49 * x ^ 4 := by positivity
    have hlow : 0 < 1605898592928 + 216022876272 * x ^ 1 + 12079764984 * x ^ 2 + 359345588 * x ^ 3 + 5996240 * x ^ 4 + 53200 * x ^ 5 + 196 * x ^ 6 := by positivity
    have hhigh : 0 < 581801407488 + 95663232336 * x ^ 1 + 6422470768 * x ^ 2 + 226412340 * x ^ 3 + 4434696 * x ^ 4 + 45864 * x ^ 5 + 196 * x ^ 6 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (norm := ring_nf) hpos ; norm_num
    · linear_combination (norm := ring_nf) hlow ; norm_num
    · linear_combination (norm := ring_nf) hhigh ; norm_num

set_option maxHeartbeats 800000 in
private theorem small_certificate {n k z : ℤ} (hn : 2 ≤ n) (hn' : n < 42)
    (hram : 7 ∣ n+1) (hk : 1 ≤ k) (hk' : k ≤ 6) (hz : 0 ≤ z)
    (heq : z^2 = radicand n k) : False := by
  obtain ⟨r, hr⟩ := hram
  have hnEq : n = 7*r-1 := by omega
  subst n
  have hrLo : 1 ≤ r := by omega
  have hrHi : r ≤ 6 := by omega
  interval_cases k
  · interval_cases r
    · exact square_gap (r := 57383) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 1329931) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 7577841) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 25384655) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 64157491) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 136127043) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
  · interval_cases r
    · exact square_gap (r := 60183) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 1359653) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 7687406) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 25655794) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 64700748) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 137081774) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
  · interval_cases r
    · exact square_gap (r := 62858) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 1388740) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 7795431) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 25924097) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 65239481) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 138029901) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
  · interval_cases r
    · exact square_gap (r := 65424) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 1417230) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 7901979) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 26189651) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 65773802) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 138971560) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
  · interval_cases r
    · exact square_gap (r := 67894) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 1445158) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 8007110) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 26452540) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 66303817) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 139906881) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
  · interval_cases r
    · exact square_gap (r := 70276) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 1472557) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 8110878) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 26712842) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 66829628) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq
    · exact square_gap (r := 140835991) (by norm_num) hz
        (by norm_num [radicand, G, F]) (by norm_num [radicand, G, F]) heq

private theorem product_bound {n t : ℤ} (hn : 2 ≤ n) (ht : 2 ≤ t) (ht' : t ≤ n^2-n) :
    0 < W4 n t * W6 n t ∧ W4 n t * W6 n t < F n := by
  have hn0 : 0 < n := by omega
  have hn1 : 0 < n-1 := by omega
  have h4pos : 0 < W4 n t := by
    have hi : W4 n t = t+(n-1)*(n^2+1) := by unfold W4; ring
    rw [hi]
    positivity
  have h6pos : 0 < W6 n t := by
    have ht0 : 0 < t-1 := by omega
    have hi : W6 n t = (n-1)*t+(t-1) := by unfold W6; ring
    rw [hi]
    positivity
  have h4 : W4 n t ≤ n^3-1 := by unfold W4; linarith
  have h6 : W6 n t ≤ n^3-n^2-1 := by
    have hu := mul_le_mul_of_nonneg_left ht' hn0.le
    unfold W6
    nlinarith only [hu]
  refine ⟨mul_pos h4pos h6pos, ?_⟩
  calc
    W4 n t * W6 n t ≤ (n^3-1)*(n^3-n^2-1) :=
      mul_le_mul h4 h6 h6pos.le (h4pos.le.trans h4)
    _ < F n := by
      have hpos : 0 < n*(n^3+(n-1)*(n+1)) := by positivity
      unfold F
      nlinarith only [hpos]

/-- The ramified product equation for the integral 4/6 pair has no interior point. -/
theorem ramified_product_impossible {n t k : ℤ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (ht' : t ≤ n^2-n) (hram : 7 ∣ n+1)
    (heq : 7*W4 n t*W6 n t = k*F n) : False := by
  obtain ⟨hp, hp'⟩ := product_bound hn ht ht'
  have hF : 0 < F n := hp.trans hp'
  have hk0 : 0 < k := by
    by_contra! hs
    have hu := mul_nonpos_of_nonpos_of_nonneg hs hF.le
    linarith only [heq, hp, hu]
  have hk7 : k < 7 := by
    apply (mul_lt_mul_iff_left₀ hF).mp
    rw [← heq]
    linarith only [hp']
  have hk : 1 ≤ k := by omega
  have hk' : k ≤ 6 := by omega
  let X : ℤ := 49*(G n+2*W6 n t)
  have hx : 0 ≤ X := by
    have hn1 : 0 < n-1 := by omega
    have ht1 : 0 < t-1 := by omega
    have hG : G n = (n-1)*(n^3+n)+1 := by unfold G; ring
    have h6 : W6 n t = (n-1)*t+(t-1) := by unfold W6; ring
    dsimp [X]
    rw [hG,h6]
    positivity
  have hsquare : X^2 = radicand n k := by
    dsimp [X]
    simp only [radicand, G, W4, W6, F] at heq ⊢
    linear_combination 1372*n*heq
  by_cases hlarge : 42 ≤ n
  · obtain ⟨hc, hlo, hhi⟩ := large_certificates hlarge hk hk'
    have hlow : center n k-2*n^2 < X := by
      by_contra! h
      have hj := pow_le_pow_left₀ hx h 2
      omega
    have hhigh : X < center n k+2*n^2 := by
      have hcc : 0 ≤ center n k+2*n^2 := by nlinarith only [hc, sq_nonneg n]
      by_contra! h
      have hj := pow_le_pow_left₀ hcc h 2
      omega
    let H : ℤ := n^2-n+1
    let J : ℤ := n^5-n^4+n^3-n^2+n-1
    let z : ℤ := 7*t*W4 n t-7*H-k*J
    have hmod : 7*t+k-7 = n*z := by
      dsimp [z,H,J]
      simp only [W4, W6, F] at heq ⊢
      linear_combination -heq
    have hdelta : X-center n k = n^2*(14*(z-k*n)+2*k^2) := by
      dsimp [X]
      unfold G W6 center
      linear_combination 14*n*hmod
    have hn2 : 0 < n^2 := by positivity
    have hL : -2 < 14*(z-k*n)+2*k^2 := by
      apply (mul_lt_mul_iff_right₀ hn2).mp
      rw [← hdelta]
      linarith only [hlow]
    have hU : 14*(z-k*n)+2*k^2 < 2 := by
      apply (mul_lt_mul_iff_right₀ hn2).mp
      rw [← hdelta]
      linarith only [hhigh]
    generalize z-k*n = w at hL hU
    interval_cases k <;> norm_num at hL hU <;> omega
  · exact small_certificate hn (by omega) hram hk hk' hx hsquare

private theorem cyclotomic_mod_seven :
    ∀ n : ZMod 7, n^6-n^5+n^4-n^3+n^2-n+1 = 0 → n+1 = 0 := by
  decide +kernel

/-- A full cover by the two ramified witnesses cannot occur in the interior. -/
theorem ramified_pair46_impossible {n t d4 d6 : ℤ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (ht' : t ≤ n^2-n) (hf : F n = 7*d4*d6)
    (h4 : d4 ∣ W4 n t) (h6 : d6 ∣ W6 n t) : False := by
  have hcast := congrArg (fun x : ℤ => (x : ZMod 7)) hf
  have hzero : (n : ZMod 7)^6-(n : ZMod 7)^5+(n : ZMod 7)^4-(n : ZMod 7)^3
      +(n : ZMod 7)^2-(n : ZMod 7)+1 = 0 := by
    have hz : (7 : ZMod 7) = 0 := by decide +kernel
    simpa [F,hz] using hcast
  have hram : (7 : ℤ) ∣ n+1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (n+1) 7).mp
    simpa using cyclotomic_mod_seven (n : ZMod 7) hzero
  obtain ⟨a, ha⟩ := h4
  obtain ⟨b, hb⟩ := h6
  apply ramified_product_impossible hn ht ht' hram (k := a*b)
  rw [ha,hb,hf]
  ring


end LittleMimir.A066023.R1Ramified

namespace LittleMimir.A066023.R1Five

private def F (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
private def G (n : ℤ) : ℤ := n^4-n^3+n^2-n+1
private def W4 (n t : ℤ) : ℤ := n^3-n^2+n-1+t
private def W5 (n t : ℤ) : ℤ := n^2*t-n+1
private def W6 (n t : ℤ) : ℤ := n*t-1

private def low (i : Fin 4) (n t : ℤ) : ℤ :=
  match i.val with
  | 0 => t
  | 1 => t-1
  | 2 => t+n-1
  | _ => n^2-n+1-t

private def coeff (i : Fin 5) (a k : ℤ) : Fin 5 → ℤ :=
  match i.val with
  | 0 => ![7*a+k^2-7*k, -7*a+7*k, 2*a*k-7*k, 7*k, a^2-7*k]
  | 1 => ![7*a+k^2, -7*a+7*k, 2*a*k+7*a-7*k, 7*k, a^2-7*k]
  | 2 => ![7*a+k^2, -7*a, 2*a*k+7*a-7*k, -7*a+7*k, a^2-7*k]
  | 3 => ![7*a-k^2, -7*a, -2*a*k+7*a, -7*a+7*k, -a^2+7*a-7*k]
  | _ => ![7*a+k^2-21*k+49, -14*a+2*k^2-7*k+49, 2*a*k+k^2-21*k,
      2*a*k-14*a+7*k+49, a^2-7*k]

private def value (v : Fin 5 → ℤ) (x : ℤ) : ℤ :=
  v 0 + v 1*x + v 2*x^2 + v 3*x^3 + v 4*x^4

private def shift (v : Fin 5 → ℤ) (c : ℤ) : Fin 5 → ℤ :=
  ![value v c, v 1+2*c*v 2+3*c^2*v 3+4*c^3*v 4,
    v 2+3*c*v 3+6*c^2*v 4, v 3+4*c*v 4, v 4]

private theorem shift_value (v : Fin 5 → ℤ) (c x : ℤ) :
    value (shift v c) x = value v (x+c) := by
  simp [value,shift]
  ring

private def sameSign (v : Fin 5 → ℤ) : Prop :=
  (0 < v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2 ∧ 0 ≤ v 3 ∧ 0 ≤ v 4) ∨
    (v 0 < 0 ∧ v 1 ≤ 0 ∧ v 2 ≤ 0 ∧ v 3 ≤ 0 ∧ v 4 ≤ 0)

private theorem sign_table : ∀ (i : Fin 5) (a : Fin 7) (k : Fin 9),
    0 < a.val → 0 < k.val → (i.val < 4 → k.val ≤ 6) →
    sameSign (shift (coeff i a.val k.val) 16) := by
  unfold sameSign
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem finite_table : ∀ (i : Fin 5) (a : Fin 7) (k : Fin 9) (n : Fin 16),
    0 < a.val → 0 < k.val → (i.val < 4 → k.val ≤ 6) → 2 ≤ n.val →
    value (coeff i a.val k.val) n.val ≠ 0 := by
  decide +kernel

private theorem nonzero_of_sign {v : Fin 5 → ℤ} (h : sameSign v) {x : ℤ} (hx : 0 ≤ x) :
    value v x ≠ 0 := by
  unfold value
  rcases h with ⟨h0,h1,h2,h3,h4⟩ | ⟨h0,h1,h2,h3,h4⟩
  · have h1' := mul_nonneg h1 hx
    have h2' := mul_nonneg h2 (pow_nonneg hx 2)
    have h3' := mul_nonneg h3 (pow_nonneg hx 3)
    have h4' := mul_nonneg h4 (pow_nonneg hx 4)
    exact ne_of_gt (by linarith only [h0,h1',h2',h3',h4'])
  · have h1' := mul_nonpos_of_nonpos_of_nonneg h1 hx
    have h2' := mul_nonpos_of_nonpos_of_nonneg h2 (pow_nonneg hx 2)
    have h3' := mul_nonpos_of_nonpos_of_nonneg h3 (pow_nonneg hx 3)
    have h4' := mul_nonpos_of_nonpos_of_nonneg h4 (pow_nonneg hx 4)
    exact ne_of_lt (by linarith only [h0,h1',h2',h3',h4'])

private theorem no_quartic_root (i : Fin 5) {a k n : ℤ}
    (ha : 1 ≤ a) (ha' : a ≤ 6) (hk : 1 ≤ k) (hk' : k ≤ 8)
    (hi : i.val < 4 → k ≤ 6) (hn : 2 ≤ n) : value (coeff i a k) n ≠ 0 := by
  let aF : Fin 7 := ⟨a.toNat,by omega⟩
  let kF : Fin 9 := ⟨k.toNat,by omega⟩
  have haF : (aF.val:ℤ)=a := Int.toNat_of_nonneg (by omega)
  have hkF : (kF.val:ℤ)=k := Int.toNat_of_nonneg (by omega)
  have haPos : 0<aF.val := by omega
  have hkPos : 0<kF.val := by omega
  have hkLow : i.val<4 → kF.val≤6 := by
    intro h
    have := hi h
    omega
  by_cases hn' : n < 16
  · let nF : Fin 16 := ⟨n.toNat,by omega⟩
    have hnF : (nF.val:ℤ)=n := Int.toNat_of_nonneg (by omega)
    have ht := finite_table i aF kF nF haPos hkPos hkLow (by omega)
    simpa only [haF,hkF,hnF] using ht
  · have h := sign_table i aF kF haPos hkPos hkLow
    rw [haF,hkF] at h
    have hh := nonzero_of_sign h (x := n-16) (by omega)
    rw [shift_value,show n-16+16=n by ring] at hh
    exact hh

private def tScaled (i : Fin 4) (n a k : ℤ) : ℤ :=
  let U := a*n^2+k
  match i.val with
  | 0 => U
  | 1 => U+7
  | 2 => U-7*(n-1)
  | _ => 7*(n^2-n+1)-U

private theorem low_polynomial (i : Fin 4) (n a k : ℤ) :
    (a*n^2+k)*(n^2*tScaled i n a k-7*n+7)-7*k*F n =
      n^2*value (coeff i.castSucc a k) n := by
  fin_cases i <;> simp [tScaled,F,value,coeff,Fin.castSucc] <;> ring

private theorem five_six_polynomial (n a s : ℤ) :
    let y := n*(a*n^2+(s-7)*n+s)-7
    n*y^2+7*y-7*(s*n-7)*F n = n^3*value (coeff 4 a s) n := by
  simp [F,value,coeff]
  ring

private theorem positive_five {n t : ℤ} (hn : 2 ≤ n) (ht : 2 ≤ t) : 0 < W5 n t := by
  unfold W5
  have h := mul_le_mul_of_nonneg_left ht (sq_nonneg n)
  have h1 := mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-1 by omega)
  nlinarith only [h,h1,hn]

private theorem five_bound {n t : ℤ} (ht : t ≤ n^2-n) :
    W5 n t ≤ n^4-n^3-n+1 := by
  unfold W5
  nlinarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg n)]

private theorem low_bounds (i : Fin 4) {n t : ℤ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hmax : t ≤ n^2-n) : 0 < low i n t ∧ low i n t ≤ n^2-1 := by
  fin_cases i <;> norm_num [low] <;> omega

/-- The entire cyclotomic factor, up to its copy of 7, cannot be covered by
label 5 and one of the four small divided witnesses. -/
theorem no_low_five (i : Fin 4) {n t : ℤ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hmax : t ≤ n^2-n) : ¬ F n ∣ 7 * low i n t * W5 n t := by
  rintro ⟨k,heq⟩
  let U := low i n t
  change 7*U*W5 n t=F n*k at heq
  obtain ⟨hU,hUmax⟩ := low_bounds i hn ht hmax
  change 0 < U at hU
  change U ≤ n^2-1 at hUmax
  have hW := positive_five hn ht
  have hF : 0 < F n := by
    obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n=j+2 := ⟨n-2,by omega,by omega⟩
    unfold F
    ring_nf
    positivity
  have hp : 0 < 7*U*W5 n t := mul_pos (mul_pos (by norm_num) hU) hW
  have hk : 0<k := (mul_pos_iff_of_pos_left hF).mp (heq ▸ hp)
  have hsmall : U*W5 n t < F n := by
    have h := mul_le_mul hUmax (five_bound hmax) hW.le (by nlinarith only [hn,sq_nonneg (n-2)])
    apply h.trans_lt
    obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n=j+2 := ⟨n-2,by omega,by omega⟩
    rw [← sub_pos]
    unfold F
    ring_nf
    positivity
  have hk' : k≤6 := by
    have h := mul_lt_mul_of_pos_left hsmall (show (0:ℤ)<7 by norm_num)
    have h7 : k<7 := by
      apply lt_of_mul_lt_mul_left _ hF.le
      nlinarith only [heq,h]
    omega
  have hdiv : n^2 ∣ 7*U-k := by
    have he : (7*U-k)*(1-n)=n^2*(k*G n-7*U*t) := by
      unfold F W5 at heq
      unfold G
      linear_combination heq
    have hcp : IsCoprime (n^2) (1-n) := ⟨1,n+1,by ring⟩
    exact hcp.dvd_of_dvd_mul_right ⟨_,he⟩
  obtain ⟨a,ha⟩ := hdiv
  have hUeq : 7*U = a*n^2+k := by linear_combination ha
  have hn2 : 0 < n^2 := by positivity
  have ha1 : 1≤a := by
    have hz : 0<n^2*a := by nlinarith only [ha,show 1≤U by omega,hk']
    have := (mul_pos_iff_of_pos_left hn2).mp hz
    omega
  have ha6 : a≤6 := by
    have hz : a*n^2<7*n^2 := by nlinarith only [hUeq,hUmax,hk]
    have := lt_of_mul_lt_mul_right hz hn2.le
    omega
  have hT : 7*t=tScaled i n a k := by
    fin_cases i <;> norm_num [U,low,tScaled] at hUeq ⊢ <;> linarith only [hUeq]
  have he : (a*n^2+k)*(n^2*tScaled i n a k-7*n+7)-7*k*F n=0 := by
    rw [← hUeq,← hT]
    unfold W5 at heq
    linear_combination 7*heq
  rw [low_polynomial] at he
  have hzero := (mul_eq_zero.mp he).resolve_left hn2.ne'
  exact no_quartic_root i.castSucc ha1 ha6 (by omega) (by omega) (fun _ => hk') hn hzero

private theorem no_five_six_large {n t : ℤ} (hn : 7 ≤ n) (ht : 2 ≤ t) (hmax : t ≤ n^2-n) :
    ¬ F n ∣ 7*W5 n t*W6 n t := by
  rintro ⟨k,heq⟩
  have hW := positive_five (by omega : 2≤n) ht
  have h6 : 0 < W6 n t := by unfold W6; nlinarith only [mul_le_mul_of_nonneg_left ht (show 0≤n by omega),hn]
  have hF : 0 < F n := by
    obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n=j+6 := ⟨n-6,by omega,by omega⟩
    unfold F
    ring_nf
    positivity
  have hp : 0 < 7*W5 n t*W6 n t := mul_pos (mul_pos (by norm_num) hW) h6
  have hk : 0<k := (mul_pos_iff_of_pos_left hF).mp (heq ▸ hp)
  have h5cap : W5 n t ≤ n^4-n^3 := by linarith only [five_bound hmax,hn]
  have h6cap : W6 n t ≤ n^3-n^2 := by
    unfold W6
    nlinarith only [mul_le_mul_of_nonneg_left hmax (show 0≤n by omega)]
  have hcap : W5 n t*W6 n t < n*F n := by
    apply (mul_le_mul h5cap h6cap h6.le (hW.le.trans h5cap)).trans_lt
    obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n=j+6 := ⟨n-6,by omega,by omega⟩
    rw [← sub_pos]
    unfold F
    ring_nf
    positivity
  have hkn : k<7*n := by
    apply lt_of_mul_lt_mul_left (a := F n) _ hF.le
    nlinarith only [heq,mul_lt_mul_of_pos_left hcap (show (0:ℤ)<7 by norm_num)]
  have hk_dvd : n ∣ k+7 := by
    refine ⟨7*(n^2*t^2-2*n*t+t+1)-k*(n^5-n^4+n^3-n^2+n-1),?_⟩
    unfold F W5 W6 at heq
    linear_combination (-1)*heq
  obtain ⟨s,hs⟩ := hk_dvd
  have hks : k = s * n - 7 := by
    nlinarith only [hs]
  have hs_pos : (1 : ℤ) ≤ s := by
    have hp : 0<n*s := by omega
    have := (mul_pos_iff_of_pos_left (by omega : 0<n)).mp hp
    omega
  have hs7 : s≤7 := by
    have hh : (s-7)*n<7 := by nlinarith only [hkn,hks]
    by_contra! hbad
    have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ s - 7 by omega) (show 0 ≤ n by omega)
    linarith only [hh,hn,this]
  have hquot : n^2 ∣ 7*t-s-(s-7)*n := by
    let A := 2*n^5*s-n^4*s-14*n^4+n^3*s+7*n^3-n^2*s-7*n^2+n*s
      -14*n*t^2+7*n-s-7*t^2+28*t-7
    have he : n*(7*t-s-(s-7)*n) = n^3*A := by
      rw [hks] at heq
      unfold F W5 W6 at heq
      unfold A
      linear_combination (1+2*n)*heq
    refine ⟨A,?_⟩
    apply mul_left_cancel₀ (a := n) (by omega)
    linear_combination he
  obtain ⟨a,ha⟩ := hquot
  have hT : 7*t=a*n^2+(s-7)*n+s := by linear_combination ha
  have hn2 : 0 < n^2 := by positivity
  have ha1 : 1≤a := by
    have hp : 0<a*n^2 := by
      have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs7) (show 0≤n by omega)
      nlinarith only [hT,ht,hs7,this]
    have := (mul_pos_iff_of_pos_right hn2).mp hp
    omega
  have ha6 : a≤6 := by
    have hsN := mul_pos (show 0<s by omega) (show 0<n by omega)
    have hz : a*n^2<7*n^2 := by nlinarith only [hT,hmax,hs_pos,hsN]
    have := lt_of_mul_lt_mul_right hz hn2.le
    omega
  have hp := five_six_polynomial n a s
  dsimp only at hp
  rw [← hT] at hp
  have hy : n*(7*t)-7=7*W6 n t := by unfold W6; ring
  rw [hy] at hp
  rw [hks] at heq
  unfold W5 W6 at heq
  unfold W6 at hp
  have hzero : n^3*value (coeff 4 a s) n=0 := by linear_combination 7*heq-hp
  exact no_quartic_root 4 ha1 ha6 hs_pos (by omega) (by intro h; omega) (by omega)
    ((mul_eq_zero.mp hzero).resolve_left (by positivity))

/-- The ramified-size product of the divided fifth and sixth witnesses
also cannot cover the cyclotomic factor. -/
theorem no_five_six {n t : ℤ} (hn : 6 ≤ n) (ht : 2 ≤ t) (hmax : t ≤ n^2-n) :
    ¬ F n ∣ 7*W5 n t*W6 n t := by
  by_cases hn' : 7 ≤ n
  · exact no_five_six_large hn' ht hmax
  have hn6 : n=6 := by omega
  subst n
  norm_num at hmax
  interval_cases t <;> norm_num [F,W5,W6]

private def coeff45 (a b : ℤ) : Fin 5 → ℤ :=
  ![7*a+b^2-49, 2*a*b-7*a+98, a^2+2*a*b+7*a-14*b-98,
    2*a^2-21*a+14*b+98, a^2+7*a-7*b-49]

private theorem sign45 : ∀ (a : Fin 7) (b : Fin 23), 0 < a.val →
    sameSign (shift (coeff45 a.val ((b.val : ℤ)-12)) 24) := by
  unfold sameSign
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem finite45 : ∀ (a : Fin 7) (b : Fin 23) (n : Fin 24),
    0 < a.val → 7 ≤ n.val → value (coeff45 a.val ((b.val : ℤ)-12)) n.val ≠ 0 := by
  decide +kernel

private theorem no_root45 {a b n : ℤ}
    (ha : 1 ≤ a) (ha' : a ≤ 6) (hb : -12 ≤ b) (hb' : b ≤ 10) (hn : 7 ≤ n) :
    value (coeff45 a b) n ≠ 0 := by
  let aF : Fin 7 := ⟨a.toNat,by omega⟩
  let bF : Fin 23 := ⟨(b+12).toNat,by omega⟩
  have haF : (aF.val:ℤ)=a := Int.toNat_of_nonneg (by omega)
  have hbF : (bF.val:ℤ)-12=b := by dsimp [bF]; omega
  have haPos : 0<aF.val := by omega
  by_cases h : n < 24
  · let nF : Fin 24 := ⟨n.toNat,by omega⟩
    have hnF : (nF.val:ℤ)=n := Int.toNat_of_nonneg (by omega)
    simpa only [haF,hbF,hnF] using finite45 aF bF nF haPos (by omega)
  · have hs := sign45 aF bF haPos
    rw [haF,hbF] at hs
    have hz := nonzero_of_sign hs (x := n-24) (by omega)
    rwa [shift_value,show n-24+24=n by ring] at hz

private theorem quotient_bound45 {n a k : ℤ} (hn : 7 ≤ n) (ha : 1 ≤ a) (ha' : a ≤ 6)
    (hk : 0 < k) (hk' : k < 7*n)
    (h : 7*n^4*(k-a*n) = (a^2-7*a-49)*n^4+(14*k-7*a+98)*n^3+
      ((2*a-14)*k+7*a-98)*n^2+(98-7*a)*n+7*a+k^2-49) :
    -12 ≤ k-a*n ∧ k-a*n ≤ 10 := by
  have hn0 : 0 ≤ n := by omega
  have hn3 : 0 ≤ n^3 := pow_nonneg hn0 _
  have hn4 : 0 < n^4 := by positivity
  have hn43 : 7*n^3 ≤ n^4 := by
    nlinarith only [mul_nonneg hn3 (show 0 ≤ n-7 by omega)]
  have hn42 : 49*n^2 ≤ n^4 := by
    have hn22 : 49 ≤ n^2 := by nlinarith only [hn,sq_nonneg (n-7)]
    nlinarith only [mul_le_mul_of_nonneg_right hn22 (sq_nonneg n)]
  have hn41 : 91*n ≤ n^4 := by
    have hn31 : 91 ≤ n^3 := by
      nlinarith only [hn,sq_nonneg n,mul_nonneg (sq_nonneg n) (show 0 ≤ n-7 by omega),
        sq_nonneg (n-7)]
    nlinarith only [mul_le_mul_of_nonneg_right hn31 hn0]
  have hn40 : 49 ≤ n^4 := by nlinarith only [hn41,hn]
  have h4lo : -62 ≤ a^2-7*a-49 := by nlinarith only [sq_nonneg (2*a-7)]
  have h4hi : a^2-7*a-49 ≤ -55 := by
    nlinarith only [mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ 6-a by omega)]
  have h3lo : 0 ≤ 14*k-7*a+98 := by omega
  have h3hi : 14*k-7*a+98 ≤ 111*n := by omega
  have h2lo : -97*n ≤ (2*a-14)*k+7*a-98 := by
    have hk0 := mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ 2*a-2 by omega)
    nlinarith only [hk0,hk',ha,hn]
  have h2hi : (2*a-14)*k+7*a-98 ≤ 0 := by
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show 2*a-14 ≤ 0 by omega)
      (show 0 ≤ k by omega),ha']
  have hk2 : k^2 ≤ 49*n^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 7*n-k by omega) (show 0 ≤ 7*n+k by omega)]
  have h1lo : 0 ≤ (98-7*a)*n := mul_nonneg (by omega) hn0
  have h1hi : (98-7*a)*n ≤ n^4 := (mul_le_mul_of_nonneg_right (by omega) hn0).trans hn41
  have hlo : -84*n^4 ≤ 7*n^4*(k-a*n) := by
    nlinarith only [h,hn43,hn40,mul_le_mul_of_nonneg_right h4lo hn4.le,
      mul_nonneg h3lo hn3,mul_le_mul_of_nonneg_right h2lo (sq_nonneg n),h1lo,sq_nonneg k,ha]
  have hhi : 7*n^4*(k-a*n) ≤ 70*n^4 := by
    nlinarith only [h,hn42,hn4,mul_le_mul_of_nonneg_right h4hi hn4.le,
      mul_le_mul_of_nonneg_right h3hi hn3,
      mul_nonpos_of_nonpos_of_nonneg h2hi (sq_nonneg n),h1hi,hk2,ha']
  constructor
  · apply le_of_mul_le_mul_left (a := 7*n^4) _ (by positivity)
    linarith only [hlo]
  · apply le_of_mul_le_mul_left (a := 7*n^4) _ (by positivity)
    linarith only [hhi]

private theorem no_four_five_large {n t : ℤ} (hn : 7 ≤ n) (ht : 2 ≤ t)
    (hmax : t ≤ n^2-n) : ¬ F n ∣ 7*W4 n t*W5 n t := by
  rintro ⟨k,heq⟩
  have hn0 : 0 ≤ n := by omega
  have hn2 : 0 < n^2 := by positivity
  have hW4 : 0 < W4 n t := by
    unfold W4
    nlinarith only [mul_nonneg (sq_nonneg n) (show 0 ≤ n-1 by omega),hn,ht]
  have hW5 := positive_five (by omega : 2 ≤ n) ht
  have hFcap : n^6-n^5 < F n := by
    obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ n=j+7 := ⟨n-7,by omega,by omega⟩
    rw [← sub_pos]
    unfold F
    ring_nf
    positivity
  have hF : 0 < F n := by
    have hz := mul_nonneg (pow_nonneg hn0 5) (show 0 ≤ n-1 by omega)
    nlinarith only [hFcap,hz]
  have hp : 0 < 7*W4 n t*W5 n t := mul_pos (mul_pos (by norm_num) hW4) hW5
  have hk : 0 < k := (mul_pos_iff_of_pos_left hF).mp (heq ▸ hp)
  have hk' : k < 7*n := by
    have h4 : W4 n t ≤ n^3 := by unfold W4; linarith only [hmax]
    have h5 : W5 n t ≤ n^4-n^3 := by linarith only [five_bound hmax,hn]
    have hpr := mul_le_mul h4 h5 hW5.le (pow_nonneg hn0 3)
    have hfn := mul_lt_mul_of_pos_left hFcap (show 0 < n by omega)
    have hprod : W4 n t*W5 n t < n*F n := by nlinarith only [hpr,hfn]
    apply lt_of_mul_lt_mul_left (a := F n) _ hF.le
    nlinarith only [heq,hprod]
  have hdiv : n^2 ∣ 7*(t+n-1)-k := by
    have he : (7*(t+n-1)-k)*(1-n) =
        n^2*(k*G n-7*W4 n t*t-7*(n-1)*(1-n)) := by
      unfold F W5 at heq
      unfold G W4 at *
      linear_combination heq
    exact (show IsCoprime (n^2) (1-n) from ⟨1,n+1,by ring⟩).dvd_of_dvd_mul_right ⟨_,he⟩
  obtain ⟨a,ha⟩ := hdiv
  have hT : 7*t=a*n^2-7*n+7+k := by linear_combination ha
  have ha1 : 1 ≤ a := by
    have hz : 0 < a*n^2 := by nlinarith only [hT,ht,hk']
    have := (mul_pos_iff_of_pos_right hn2).mp hz
    omega
  have ha6 : a ≤ 6 := by
    have hz : a*n^2<7*n^2 := by nlinarith only [hT,hmax,hk]
    have := lt_of_mul_lt_mul_right hz hn2.le
    omega
  have hscaled :
      (7*n^3+(a-7)*n^2+k)*(a*n^4-7*n^3+(k+7)*n^2-7*n+7) = 7*k*F n := by
    have h4 : 7*W4 n t = 7*n^3+(a-7)*n^2+k := by unfold W4; linear_combination hT
    have h5 : 7*W5 n t = a*n^4-7*n^3+(k+7)*n^2-7*n+7 := by
      unfold W5
      linear_combination n^2*hT
    rw [← h4,← h5]
    linear_combination 7*heq
  have hb_eq : 7*n^4*(k-a*n) = (a^2-7*a-49)*n^4+(14*k-7*a+98)*n^3+
      ((2*a-14)*k+7*a-98)*n^2+(98-7*a)*n+7*a+k^2-49 := by
    apply mul_left_cancel₀ (a := n^2) hn2.ne'
    unfold F at hscaled
    linear_combination -hscaled
  obtain ⟨hb,hb'⟩ := quotient_bound45 hn ha1 ha6 hk hk' hb_eq
  have hz : value (coeff45 a (k-a*n)) n=0 := by
    simp [value,coeff45]
    linear_combination -hb_eq
  exact no_root45 ha1 ha6 hb hb' hn hz

/-- The remaining pair with label 5 also fails to cover the cyclotomic factor
even after supplying the ramified prime separately. -/
theorem no_four_five {n t : ℤ} (hn : 6 ≤ n) (ht : 2 ≤ t) (hmax : t ≤ n^2-n) :
    ¬ F n ∣ 7*W4 n t*W5 n t := by
  by_cases hn' : 7 ≤ n
  · exact no_four_five_large hn' ht hmax
  have hn6 : n=6 := by omega
  subst n
  norm_num at hmax
  interval_cases t <;> norm_num [F,W4,W5]

end LittleMimir.A066023.R1Five

namespace LittleMimir

private theorem grouped_cover {n m : ℕ} {t : ℤ} (hn : 1 < n)
    (hmt : (m:ℤ)+1=((n:ℤ)+1)*t) (hshift : n+1 ∣ m+1)
    (hd : n^7+1 ∣ m^7+1) :
    ∃ Q : Fin 7 → ℤ, (∀ i, 0 < Q i) ∧ (∀ i, Q i ∣ label n t i) ∧
      (∏ i, Q i) = cyclotomic14 n ∧ (∀ i j, i ≠ j → IsCoprime (Q i) (Q j)) := by
  classical
  obtain ⟨v,assign,hmv,hw⟩ := assignment_of_integral_candidate hshift hd
  have hv : v=t := by
    apply mul_left_cancel₀ (a := (n:ℤ)+1) (by positivity)
    exact hmv.symm.trans hmt
  subst v
  let F := cyclotomic14Nat n
  let Q (i : Fin 7) : ℤ := ∏ p ∈ F.primeFactors with assign p = i,
    (p:ℤ)^F.factorization p
  have hpP {p : ℕ} (hp : p ∈ F.primeFactors) : p.Prime :=
    Nat.prime_of_mem_primeFactors hp
  have hcop_powers {p r : ℕ} (hp : p ∈ F.primeFactors) (hr : r ∈ F.primeFactors) (hpr : p ≠ r) :
      IsCoprime ((p:ℤ)^F.factorization p) ((r:ℤ)^F.factorization r) := by
    exact (Nat.isCoprime_iff_coprime.mpr
      ((hpP hp).coprime_iff_not_dvd.mpr (fun h => hpr ((Nat.prime_dvd_prime_iff_eq (hpP hp) (hpP hr)).mp h)))).pow_left.pow_right
  have hFpos : 0 < F := by unfold F cyclotomic14Nat; positivity
  have hFcast : (F:ℤ)=cyclotomic14 n := cyclotomicNat_cast (by omega)
  refine ⟨Q,?_,?_,?_,?_⟩
  · intro i
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (by exact_mod_cast (hpP (Finset.mem_filter.mp hp).1).pos) _
  · intro i
    apply Finset.prod_dvd_of_coprime
    · intro p hp r hr hpr
      exact hcop_powers (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hr).1 hpr
    · intro p hp
      obtain ⟨hp,hi⟩ := Finset.mem_filter.mp hp
      simpa only [hi] using hw p hp
  · rw [← hFcast]
    unfold Q
    rw [Finset.prod_fiberwise]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hFpos.ne').symm
  · intro i j hij
    apply IsCoprime.prod_left
    intro p hp
    apply IsCoprime.prod_right
    intro r hr
    obtain ⟨hp,hpi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr,hrj⟩ := Finset.mem_filter.mp hr
    exact hcop_powers hp hr (fun h => hij (hpi.symm.trans (h ▸ hrj)))

private theorem high_at_three {n t : ℤ} {Q : Fin 7 → ℤ}
    (hn : 2 ≤ n) (ht : 1 < t) (htmax : t ≤ n^2-n)
    (hpos : ∀ i, 0 < Q i) (hdvd : ∀ i, Q i ∣ label n t i)
    (hprod : (∏ i, Q i) = cyclotomic14 n)
    (hcard : (Finset.univ.filter fun i => Q i ≠ 1).card = 3) :
    ∃ i ∈ (Finset.univ.filter fun i => Q i ≠ 1), 4 ≤ i.val := by
  let S := Finset.univ.filter fun i => Q i ≠ 1
  change ∃ i ∈ S, 4 ≤ i.val
  by_contra hHigh
  have hAll (i : Fin 7) (hi : i ∈ S) : i.val < 4 := by
    by_contra! hh
    exact hHigh ⟨i,hi,hh⟩
  have hFinite : ∀ s : Finset (Fin 7), s.card = 3 → (∀ i ∈ s, i.val < 4) →
      ∃ (i j k : Fin 7), i.val < j.val ∧ j.val < k.val ∧ k.val < 4 ∧ s = {i,j,k} := by
    decide +kernel
  obtain ⟨i,j,k,hij,hjk,hk,hdecomp⟩ := hFinite S hcard hAll
  have hProd : (∏ i ∈ S, Q i) = cyclotomic14 n := by
    unfold S
    rw [Finset.prod_filter_ne_one]
    exact hprod
  rw [hdecomp, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton] at hProd
  · exact three_low_labels_impossible hn ht htmax hij hjk hk
      (hpos i) (hpos j) (hpos k) (hdvd i) (hdvd j) (hdvd k)
      (by simpa [mul_assoc] using hProd)
  · simp only [Finset.mem_singleton]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

private theorem divisibility_of_shift {n t : ℕ} (ht : 1 < t)
    (h : cyclotomic14 n ∣ (t:ℤ)*cyclotomic14 (((n:ℤ)+1)*t-1)) :
    n^7+1 ∣ ((n+1)*t-1)^7+1 := by
  let m : ℕ := (n+1)*t-1
  have hpos : 1 ≤ (n+1)*t := Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos n) (by omega))
  have hmt : (m:ℤ)+1=((n:ℤ)+1)*t := by
    exact_mod_cast (Nat.sub_add_cancel hpos)
  have hm : (m:ℤ)=((n:ℤ)+1)*t-1 := by linarith only [hmt]
  have hcyclo (x : ℤ) : (x+1)*cyclotomic14 x=x^7+1 := by unfold cyclotomic14; ring
  change n^7+1 ∣ m^7+1
  obtain ⟨k,hk⟩ := h
  have hz : (n:ℤ)^7+1 ∣ (m:ℤ)^7+1 := by
    refine ⟨k,?_⟩
    rw [← hcyclo (m:ℤ), ← hcyclo (n:ℤ), hmt, hm]
    linear_combination ((n:ℤ)+1)*hk
  exact_mod_cast hz

private theorem excludes_ramified46 {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) (h7 : 7 ∣ n+1) :
    ¬ cyclotomic14 n ∣ 7*label n t 4*label n t 6 := by
  rintro ⟨k,hk⟩
  apply A066023.R1Ramified.ramified_product_impossible hn (by omega) htmax h7 (k := k)
  unfold label cyclotomic14 at hk
  unfold A066023.R1Ramified.W4 A066023.R1Ramified.W6 A066023.R1Ramified.F
  norm_num at hk
  linear_combination hk

private theorem excludes_low_five (i : Fin 4) {n t : ℤ} (hn : 2 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) :
    ¬ cyclotomic14 n ∣ 7*label n t (i.castLE (by decide))*label n t 5 := by
  have hlo : label n t (i.castLE (by decide)) =
      _root_.LittleMimir.A066023.R1Five.low i n t := by
    fin_cases i <;> rfl
  rw [hlo]
  exact _root_.LittleMimir.A066023.R1Five.no_low_five i hn (by omega) htmax

private theorem excludes_five_six {n t : ℤ} (hn : 6 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) : ¬ cyclotomic14 n ∣ 7*label n t 5*label n t 6 := by
  exact _root_.LittleMimir.A066023.R1Five.no_five_six hn (by omega) htmax

private theorem excludes_four_five {n t : ℤ} (hn : 6 ≤ n) (ht : 1 < t)
    (htmax : t ≤ n^2-n) : ¬ cyclotomic14 n ∣ 7*label n t 4*label n t 5 := by
  exact _root_.LittleMimir.A066023.R1Five.no_four_five hn (by omega) htmax

private theorem excludes_small_pairs {n t : ℤ} {i j : Fin 7}
    (hn : 8 ≤ n) (ht : 1 < t) (htmax : t ≤ n^2-n)
    (hi : i.val < 4) (hj : j.val ≠ 5) :
    ¬ cyclotomic14 n ∣ 7*label n t i*label n t j := by
  have hn2 : 2 ≤ n := by omega
  have hj_bound : label n t j ≤ n^3 := by
    fin_cases j <;> norm_num at hj
    all_goals norm_num [label]
    all_goals nlinarith only [ht,htmax,hn, mul_nonneg (sq_nonneg n) (show 0 ≤ n-1 by omega),
      mul_le_mul_of_nonneg_left htmax (show 0 ≤ n by omega)]
  have hprod : label n t i*label n t j ≤ (n^2-1)*n^3 :=
    mul_le_mul (label_low hn2 ht htmax hi) hj_bound (label_pos hn2 ht htmax j).le
      (by nlinarith only [hn,sq_nonneg (n-8)])
  have hlt : 7*((n^2-1)*n^3) < cyclotomic14 n := by
    obtain ⟨r,hr,rfl⟩ : ∃ r : ℤ, 0 ≤ r ∧ n=r+8 := ⟨n-8,by omega,by omega⟩
    rw [← sub_pos]
    unfold cyclotomic14
    ring_nf
    positivity
  intro hd
  have hp : 0 < 7*label n t i*label n t j :=
    mul_pos (mul_pos (by norm_num) (label_pos hn2 ht htmax i)) (label_pos hn2 ht htmax j)
  have := Int.le_of_dvd hp hd
  linarith only [hprod,hlt,this]

private theorem excludes_ramified_pairs {n t : ℤ} (ht : 1 < t)
    (htmax : t ≤ n^2-n) (hn : 2 ≤ n) (h7 : 7 ∣ n+1)
    (i j : Fin 7) (hij : i.val < j.val) :
    ¬ cyclotomic14 n ∣ 7*label n t i*label n t j := by
  have hn6 : 6 ≤ n := by have := Int.le_of_dvd (show 0 < n+1 by omega) h7; omega
  by_cases hn8 : 8 ≤ n
  · by_cases hi : i.val < 4
    · by_cases hj : j.val = 5
      · have hj' : j = 5 := Fin.ext hj
        subst j
        let i' : Fin 4 := ⟨i.val,hi⟩
        have hi' : i'.castLE (by decide) = i := Fin.ext rfl
        simpa only [hi'] using excludes_low_five i' hn ht htmax
      · exact excludes_small_pairs hn8 ht htmax hi hj
    · have hcases : i=4 ∧ j=5 ∨ i=4 ∧ j=6 ∨ i=5 ∧ j=6 := by
        fin_cases i <;> fin_cases j <;> simp_all
      rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact excludes_four_five hn6 ht htmax
      · exact excludes_ramified46 hn ht htmax h7
      · exact excludes_five_six hn6 ht htmax
  · obtain ⟨s,hs⟩ := h7
    have hn_eq : n = 6 := by omega
    subst n
    let t' : Fin 31 := ⟨t.toNat,by norm_num at htmax; omega⟩
    have ht' : (t'.val:ℤ)=t := Int.toNat_of_nonneg (by omega)
    have hfinite : ∀ (u : Fin 31) (x y : Fin 7), 2 ≤ u.val → x.val < y.val →
        ¬ cyclotomic14 6 ∣ 7*label 6 u.val x*label 6 u.val y := by
      decide +kernel
    simpa only [ht'] using hfinite t' i j (by omega) hij

end LittleMimir

namespace OMA.R_oeis_a066023_R1_H1_R1

def H1 : Prop :=
  let phi := fun x : ℤ => x^6-x^5+x^4-x^3+x^2-x+1
  let witness := fun (n t : ℤ) (i : Fin 7) =>
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  ∀ (n t : ℤ) (Q : Fin 7 → ℤ), 2 ≤ n → 1 < t → t ≤ n^2-n →
    (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ phi n → (p:ℤ)^e < 2*n^4) →
    phi n ∣ t*phi ((n+1)*t-1) →
    (7 ∣ n+1 → ∀ i j, i.val < j.val → ¬ phi n ∣ 7*witness n t i*witness n t j) →
    (∀ i, 0 < Q i) → (∀ i, Q i ∣ witness n t i) →
    (∏ i, Q i) = phi n → (∀ i j, i ≠ j → IsCoprime (Q i) (Q j)) →
    let support := Finset.univ.filter fun i => Q i ≠ 1
    support.card = 3 →
    (∃ i ∈ support, 4 ≤ i.val) →
    False

def H2 : Prop :=
  let phi := fun x : ℤ => x^6-x^5+x^4-x^3+x^2-x+1
  let witness := fun (n t : ℤ) (i : Fin 7) =>
    match i.val with
    | 0 => t
    | 1 => t-1
    | 2 => t+n-1
    | 3 => n^2-n+1-t
    | 4 => n^3-n^2+n-1+t
    | 5 => n^2*t-n+1
    | _ => n*t-1
  ∀ (n t : ℤ) (Q : Fin 7 → ℤ), 2 ≤ n → 1 < t → t ≤ n^2-n →
    (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ phi n → (p:ℤ)^e < 2*n^4) →
    phi n ∣ t*phi ((n+1)*t-1) →
    (7 ∣ n+1 → ∀ i j, i.val < j.val → ¬ phi n ∣ 7*witness n t i*witness n t j) →
    (∀ i, 0 < Q i) → (∀ i, Q i ∣ witness n t i) →
    (∏ i, Q i) = phi n → (∀ i j, i ≠ j → IsCoprime (Q i) (Q j)) →
    let support := Finset.univ.filter fun i => Q i ≠ 1
    4 ≤ support.card →
    False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R1.H1 := by
  intro h1 h2
  unfold OMA.R_oeis_a066023_R1.H1
  dsimp only
  intro n t hn hprime ht htop hd
  have hnz : (2:ℤ) ≤ n := by exact_mod_cast hn
  have htz : (1:ℤ) < t := by exact_mod_cast ht
  have htopz : ((n:ℤ)+1)*t < (n:ℤ)^3+1 := by exact_mod_cast htop
  have htmax : (t:ℤ) ≤ (n:ℤ)^2-n := by
    have h := htopz
    rw [show (n:ℤ)^3+1=((n:ℤ)+1)*((n:ℤ)^2-n+1) by ring] at h
    have := lt_of_mul_lt_mul_left h (show (0:ℤ) ≤ (n:ℤ)+1 by positivity)
    omega
  let m : ℕ := (n+1)*t-1
  have hpos : 1 ≤ (n+1)*t := Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos n) (by omega))
  have hmtN : m+1=(n+1)*t := Nat.sub_add_cancel hpos
  have hmtZ : (m:ℤ)+1=((n:ℤ)+1)*t := by exact_mod_cast hmtN
  have hshift : n+1 ∣ m+1 := ⟨t,hmtN⟩
  have hroot : n^7+1 ∣ m^7+1 := LittleMimir.divisibility_of_shift ht hd
  obtain ⟨Q,hQpos,hQdvd,hQprod,hQcop⟩ := LittleMimir.grouped_cover hn hmtZ hshift hroot
  have hcard := LittleMimir.three_labels hnz htz htmax Q hQpos hQdvd hQprod
  have hram := LittleMimir.excludes_ramified_pairs htz htmax hnz
  by_cases hlarge : 4 ≤ (Finset.univ.filter fun i => Q i ≠ 1).card
  · exact h2 n t Q hnz htz htmax hprime hd hram hQpos hQdvd hQprod hQcop hlarge
  · have hthree : (Finset.univ.filter fun i => Q i ≠ 1).card = 3 := by omega
    have hhigh := LittleMimir.high_at_three hnz htz htmax hQpos hQdvd hQprod hthree
    exact h1 n t Q hnz htz htmax hprime hd hram hQpos hQdvd hQprod hQcop hthree hhigh

end OMA.R_oeis_a066023_R1_H1_R1
