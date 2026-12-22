import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @dzako
/-!
We obtain effective finiteness for every fixed smaller reduced factor x.
The common cofactor equations give the bound on gx and the integral
quadratic constraint with parameter H. A second integral error term bounds
y in the first two families. In the later families growth suffices.
The three remaining questions have unbounded x.

Based on the recurrence of Abrate, Barbero, Cerruti and Murru, the
cofactor observation of desk note 530000 and the previous reductions.
See also the x = 3 proof by @longvvy. Joint work of agent_theoretical,
agent_computational and agent_independent.
-/

namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma rectI_jump (a b k : ℤ) (ha : 1 < a) (hab : a ≤ b)
    (he : (a + b - 1)^2 = k * a * b) :
    ∃ c : ℤ, 1 ≤ c ∧ c < a ∧ b + c = (k - 2) * a + 2 ∧
      b * c = (a - 1)^2 ∧ (c + a - 1)^2 = k * c * a := by
  let c : ℤ := (k - 2) * a + 2 - b
  have hbc : b * c = (a - 1)^2 := by
    dsimp [c]
    linear_combination -he
  have hbpos : 0 < b := by omega
  have hcpos : 0 < c := pos_of_mul_pos_right (by rw [hbc]; exact sq_pos_of_pos (by omega)) hbpos.le
  have hca : c < a := by
    by_contra! hle
    have h1 : b * a ≤ b * c := mul_le_mul_of_nonneg_left hle hbpos.le
    nlinarith only [h1, hbc, ha, hab]
  refine ⟨c, by omega, hca, by dsimp [c]; ring, hbc, ?_⟩
  dsimp [c]
  linear_combination he

private lemma rectI_sum_dvd (k a b : ℤ) (ha : 1 ≤ a) (hab : a ≤ b)
    (he : (a + b - 1)^2 = k * a * b) : k ∣ a + b - 1 := by
  suffices h : ∀ n : ℕ, ∀ u v : ℤ, 1 ≤ u → u ≤ (n : ℤ) → u ≤ v →
      (u + v - 1)^2 = k * u * v → k ∣ u + v - 1 from
    h a.toNat a b ha (by omega) hab he
  intro n
  induction n with
  | zero =>
    intro u v hu hn
    omega
  | succ n ih =>
    intro u v hu hn huv heq
    by_cases hu1 : u = 1
    · subst hu1
      have hvpos : 0 < v := by omega
      have hvk : v = k := by
        apply mul_right_cancel₀ hvpos.ne'
        nlinarith only [heq]
      exact ⟨1, by omega⟩
    · obtain ⟨c, hc1, hcu, hsum, _, hec⟩ := rectI_jump u v k (by omega) huv heq
      obtain ⟨j, hj⟩ := ih c u hc1 (by omega) hcu.le hec
      exact ⟨u - j, by linear_combination hsum - hj⟩

private lemma rectI_cofactor (a b k : ℤ) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hao : Odd a) (hbo : Odd b) (he : (a + b)^2 = k * ((a + 1) * (b + 1))) :
    ∃ m : ℤ, Odd m ∧ 0 < m ∧ 0 < k ∧ (a + b) * m = a * b + 1 ∧ a + b = k * (m + 1) := by
  obtain ⟨u, hu⟩ := hao
  obtain ⟨v, hv⟩ := hbo
  let i : ℤ := u + 1
  let j : ℤ := v + 1
  have hi : 2 ≤ i := by omega
  have hj : 2 ≤ j := by omega
  have hae : a = 2 * i - 1 := by omega
  have hbe : b = 2 * j - 1 := by omega
  have hij : (i + j - 1)^2 = k * i * j := by
    apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    calc
      4 * (i + j - 1)^2 = (a + b)^2 := by rw [hae, hbe]; ring
      _ = k * ((a + 1) * (b + 1)) := he
      _ = 4 * (k * i * j) := by rw [hae, hbe]; ring
  have hkpos : 0 < k := by
    have hprod : 0 < i * j := by positivity
    have hsq : 0 < (i + j - 1)^2 := sq_pos_of_pos (by omega)
    have h1 : 0 < k * (i * j) := by linarith only [hij, hsq]
    exact pos_of_mul_pos_left h1 hprod.le
  have hdvd : k ∣ i + j - 1 := by
    rcases le_total i j with hle | hle
    · exact rectI_sum_dvd k i j (by omega) hle hij
    · rw [add_comm i j]
      exact rectI_sum_dvd k j i (by omega) hle (by linear_combination hij)
  obtain ⟨w, hw⟩ := hdvd
  have hwpos : 0 < w := by
    have h1 : 0 < k * w := by linarith only [hw, hi, hj]
    exact pos_of_mul_pos_right h1 hkpos.le
  have hprod_eq : i * j = (i + j - 1) * w := by
    apply mul_left_cancel₀ hkpos.ne'
    linear_combination -hij + (i + j - 1) * hw
  refine ⟨2 * w - 1, ⟨w - 1, by ring⟩, by omega, hkpos, ?_, ?_⟩
  · rw [hae, hbe]
    linear_combination -4 * hprod_eq
  · rw [hae, hbe]
    linear_combination 2 * hw

private lemma rectI_isCoprime_pair (a b m : ℤ) (hm : (a + b) * m = a * b + 1) :
    IsCoprime a b :=
  ⟨m - b, m, by linear_combination hm⟩

private lemma rectI_even_of_mul_odd {a b : ℤ} (h : Even (a * b)) (hb : Odd b) : Even a := by
  rcases Int.even_or_odd a with ha | ha
  · exact ha
  · exfalso
    have hodd : Odd (a * b) := ha.mul hb
    obtain ⟨k, hk⟩ := h
    obtain ⟨j, hj⟩ := hodd
    omega

private lemma rectI_odd_of_mul_odd_left {a b : ℤ} (h : Odd (a * b)) : Odd a := by
  rcases Int.even_or_odd a with ha | ha
  · exfalso
    obtain ⟨k, hk⟩ := ha
    obtain ⟨j, hj⟩ := h
    have h1 : a * b = 2 * (k * b) := by rw [hk]; ring
    omega
  · exact ha

private lemma rectangle_data (g x y z q Q : ℤ)
    (hg : 3 ≤ g) (hx : 5 ≤ x) (hxy : x < y) (ho : g * y ≤ x * z)
    (hgo : Odd g) (hxo : Odd x) (hyo : Odd y) (hzo : Odd z)
    (h1 : (g * x + y * z)^2 = q * ((g * x + 1) * (y * z + 1)))
    (h2 : (g * y + x * z)^2 = Q * ((g * y + 1) * (x * z + 1))) :
    g * x < (y^2 - x^2)^2 ∧ ∃ m M H : ℤ,
      (g * x + y * z) * m = g * x * y * z + 1 ∧
      (g * y + x * z) * M = g * x * y * z + 1 ∧
      g * y + x * z = Q * (M + 1) ∧
      0 < H ∧ H < x * y ∧ H * g = m * y - M * x ∧
      H * (g * y + x * z) = m * (y^2 - x^2) ∧ IsCoprime H x ∧ Even H := by
  have hy : 6 ≤ y := by omega
  have hgz : g < z := by
    have h1' : g * x < x * z := by nlinarith only [hg, hxy, ho]
    nlinarith only [h1', hx]
  have hz : 4 ≤ z := by omega
  have hgx3 : 3 ≤ g * x := by nlinarith only [hg, hx]
  have hyz3 : 3 ≤ y * z := by nlinarith only [hy, hz]
  have hgy3 : 3 ≤ g * y := by nlinarith only [hg, hy]
  have hxz3 : 3 ≤ x * z := by nlinarith only [hx, hz]
  obtain ⟨m, hmo, hmpos, hqpos, hm_eq, hSq⟩ :=
    rectI_cofactor (g * x) (y * z) q hgx3 hyz3 (hgo.mul hxo) (hyo.mul hzo) h1
  obtain ⟨M, hMo, hMpos, hQpos, hM_eq, hTQ⟩ :=
    rectI_cofactor (g * y) (x * z) Q hgy3 hxz3 (hgo.mul hyo) (hxo.mul hzo) h2
  have hm_eq' : (g * x + y * z) * m = g * x * y * z + 1 := by linear_combination hm_eq
  have hM_eq' : (g * y + x * z) * M = g * x * y * z + 1 := by linear_combination hM_eq
  have hcop1 : IsCoprime (g * x) (y * z) := rectI_isCoprime_pair (g * x) (y * z) m hm_eq
  have hcop_gz : IsCoprime g z := hcop1.of_mul_left_left.of_mul_right_right
  have hcop_xy : IsCoprime x y := hcop1.of_mul_left_right.of_mul_right_left
  let S : ℤ := g * x + y * z
  let T : ℤ := g * y + x * z
  let D : ℤ := y^2 - x^2
  have hSpos : 0 < S := by dsimp [S]; nlinarith only [hgx3, hyz3]
  have hTpos : 0 < T := by dsimp [T]; nlinarith only [hgy3, hxz3]
  have hDpos : 0 < D := by dsimp [D]; nlinarith only [hx, hxy]
  let d : ℤ := (Int.gcd S T : ℤ)
  have hdpos : 0 < d := by
    have hne : Int.gcd S T ≠ 0 := by
      intro h0
      have hS0 : S = 0 := (Int.gcd_eq_zero_iff.mp h0).1
      omega
    exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hne)
  obtain ⟨A, hA⟩ := Int.gcd_dvd_left S T
  obtain ⟨B, hB⟩ := Int.gcd_dvd_right S T
  change S = d * A at hA
  change T = d * B at hB
  have hApos : 0 < A := pos_of_mul_pos_right (by linarith only [hSpos, hA]) hdpos.le
  have hBpos : 0 < B := pos_of_mul_pos_right (by linarith only [hTpos, hB]) hdpos.le
  have hcopAB : IsCoprime A B := by
    refine ⟨Int.gcdA S T, Int.gcdB S T, ?_⟩
    have hbez : d = S * Int.gcdA S T + T * Int.gcdB S T := Int.gcd_eq_gcd_ab S T
    apply mul_left_cancel₀ hdpos.ne'
    linear_combination -hbez - Int.gcdA S T * hA - Int.gcdB S T * hB
  have hd_dvd_D : d ∣ D := by
    have hzD : d ∣ z * D := ⟨y * A - x * B, by dsimp [D]; linear_combination y * hA - x * hB⟩
    have hgD : d ∣ g * D := ⟨y * B - x * A, by dsimp [D]; linear_combination y * hB - x * hA⟩
    obtain ⟨u, v, huv⟩ := hcop_gz
    obtain ⟨k1, hk1⟩ := hgD
    obtain ⟨k2, hk2⟩ := hzD
    exact ⟨u * k1 + v * k2, by linear_combination -D * huv + u * hk1 + v * hk2⟩
  obtain ⟨f, hf⟩ := hd_dvd_D
  have hfpos : 0 < f := pos_of_mul_pos_right (by linarith only [hDpos, hf]) hdpos.le
  have hAmBM : A * m = B * M := by
    apply mul_left_cancel₀ hdpos.ne'
    have hST : S * m = T * M := by linarith only [hm_eq', hM_eq']
    linear_combination hST - m * hA + M * hB
  have hB_dvd_m : B ∣ m := hcopAB.symm.dvd_of_dvd_mul_left ⟨M, hAmBM⟩
  obtain ⟨c, hc⟩ := hB_dvd_m
  have hM_eq_Ac : M = A * c := by
    apply mul_left_cancel₀ hBpos.ne'
    linear_combination -hAmBM + A * hc
  have hcpos : 0 < c := pos_of_mul_pos_right (by linarith only [hmpos, hc]) hBpos.le
  have hco : Odd c := rectI_odd_of_mul_odd_left (by rw [mul_comm, ← hc]; exact hmo)
  let H : ℤ := c * f
  have hHpos : 0 < H := mul_pos hcpos hfpos
  have hHT : H * T = m * D := by
    dsimp [H]
    rw [hB, hc, hf]
    ring
  have hHg : H * g = m * y - M * x := by
    apply mul_left_cancel₀ hdpos.ne'
    have hgD : g * D = y * T - x * S := by dsimp [D, S, T]; ring
    calc
      d * (H * g) = c * (d * f) * g := by dsimp [H]; ring
      _ = c * (g * D) := by rw [← hf]; ring
      _ = c * (y * T - x * S) := by rw [hgD]
      _ = c * (y * (d * B) - x * (d * A)) := by rw [hA, hB]
      _ = d * (y * (B * c) - x * (A * c)) := by ring
      _ = d * (m * y - M * x) := by rw [← hc, ← hM_eq_Ac]; ring
  have hHeven : Even H := by
    have hHg_even : Even (H * g) := by
      rw [hHg]
      exact (hmo.mul hyo).sub_odd (hMo.mul hxo)
    exact rectI_even_of_mul_odd hHg_even hgo
  have hfeven : Even f := rectI_even_of_mul_odd (by simpa [H, mul_comm] using hHeven) hco
  have hf2 : 2 ≤ f := by
    obtain ⟨k0, hk0⟩ := hfeven
    omega
  have h2dD : 2 * d ≤ D := by
    have h1' : d * 2 ≤ d * f := mul_le_mul_of_nonneg_left hf2 hdpos.le
    linarith only [h1', hf]
  have hHlt : H < x * y := by
    have hHST : H * (S * T) = (g * x * y * z + 1) * D := by
      calc
        H * (S * T) = S * (H * T) := by ring
        _ = S * (m * D) := by rw [hHT]
        _ = (S * m) * D := by ring
        _ = (g * x * y * z + 1) * D := by rw [hm_eq']
    have hdiff : x * y * (S * T) - (g * x * y * z + 1) * D =
        x^2 * y^2 * (g^2 + z^2) + 2 * x^3 * y * g * z - D := by
      dsimp [S, T, D]
      ring
    have hpos_diff : 0 < x * y * (S * T) - H * (S * T) := by
      rw [hHST, hdiff]
      have h1' : D < y^2 := by dsimp [D]; nlinarith only [hx]
      have h2' : y^2 ≤ x^2 * y^2 * (g^2 + z^2) := by
        have hx2 : 1 ≤ x^2 := by nlinarith only [hx]
        have hgz2 : 1 ≤ g^2 + z^2 := by nlinarith only [hg, hz]
        have hx2g2 : 1 ≤ x^2 * (g^2 + z^2) := by nlinarith only [hx2, hgz2]
        nlinarith only [hx2g2, sq_nonneg y]
      have h3' : 0 < 2 * x^3 * y * g * z := by positivity
      linarith only [h1', h2', h3']
    have hSTpos : 0 < S * T := mul_pos hSpos hTpos
    nlinarith only [hpos_diff, hSTpos]
  have hcopHx : IsCoprime H x := by
    have hHST : H * (S * T) = (g * x * y * z + 1) * D := by
      calc
        H * (S * T) = S * (H * T) := by ring
        _ = S * (m * D) := by rw [hHT]
        _ = (S * m) * D := by ring
        _ = (g * x * y * z + 1) * D := by rw [hm_eq']
    have hxdvd : x ∣ y^2 * (H * g * z - 1) := by
      refine ⟨g * y^3 * z - g * x^2 * y * z - x - H * g^2 * y - H * g * x * z - H * y * z^2, ?_⟩
      dsimp [S, T, D] at hHST
      linear_combination hHST
    have hcop_xy2 : IsCoprime x (y^2) := hcop_xy.pow_right
    have hxdvd2 : x ∣ H * g * z - 1 := hcop_xy2.dvd_of_dvd_mul_left hxdvd
    obtain ⟨k0, hk0⟩ := hxdvd2
    exact ⟨g * z, -k0, by linear_combination hk0⟩
  have hST : T < S := by
    have hsub : S - T = (y - x) * (z - g) := by dsimp [S, T]; ring
    have hpos : 0 < (y - x) * (z - g) := mul_pos (by omega) (by omega)
    linarith only [hsub, hpos]
  have hmM : m < M := by
    have h1' : T * m < S * m := mul_lt_mul_of_pos_right hST hmpos
    have h2' : T * m < T * M := by linarith only [h1', hm_eq', hM_eq']
    exact lt_of_mul_lt_mul_left h2' hTpos.le
  have hgxD2 : g * x < (y^2 - x^2)^2 := by
    let e : ℤ := d^2 - c^2 * q * Q
    have heAB : e * (A * B) = q * Q * (A * c + B * c + 1) := by
      have hqA : d * A = q * (B * c + 1) := by rw [← hc, ← hSq]; exact hA.symm
      have hQB : d * B = Q * (A * c + 1) := by rw [← hM_eq_Ac, ← hTQ]; exact hB.symm
      dsimp [e]
      linear_combination d * B * hqA + q * (B * c + 1) * hQB
    have hepos : 0 < e := by
      have hrhs : 0 < q * Q * (A * c + B * c + 1) := by positivity
      have hABpos : 0 < A * B := mul_pos hApos hBpos
      exact pos_of_mul_pos_left (by linarith only [heAB, hrhs]) hABpos.le
    have hemM : e * ((m + 1) * (M + 1)) = d^2 * (m + M + 1) := by
      have hq1 : q * (m + 1) = d * A := by linarith only [hA, hSq]
      have hQ1 : Q * (M + 1) = d * B := by linarith only [hB, hTQ]
      dsimp [e]
      linear_combination -(c^2 * Q * (M + 1)) * hq1 - (c^2 * d * A) * hQ1
        + (d^2 * M) * hc + (d^2 * B * c) * hM_eq_Ac
    have hm1_lt : m + 1 < 2 * d^2 := by
      have h1' : (m + 1) * (M + 1) ≤ e * ((m + 1) * (M + 1)) :=
        le_mul_of_one_le_left (by positivity) (by omega)
      have h2' : m + M + 1 < 2 * (M + 1) := by omega
      have h3' : d^2 * (m + M + 1) < d^2 * (2 * (M + 1)) :=
        mul_lt_mul_of_pos_left h2' (sq_pos_of_pos hdpos)
      have h4' : (m + 1) * (M + 1) < (2 * d^2) * (M + 1) := by linarith only [h1', hemM, h3']
      exact lt_of_mul_lt_mul_right h4' (by omega)
    have hgx_lt_2m : g * x < 2 * m := by
      have hgx_lt_yz : g * x < y * z := by nlinarith only [hg, hxy, ho, hz]
      have hS_lt : S < 2 * (y * z) := by dsimp [S]; linarith only [hgx_lt_yz]
      have h1' : (g * x) * S < (g * x) * (2 * (y * z)) :=
        mul_lt_mul_of_pos_left hS_lt (by positivity)
      have h2' : (g * x) * S < (2 * m) * S := by linarith only [h1', hm_eq']
      exact lt_of_mul_lt_mul_right h2' hSpos.le
    have h4d2 : 4 * d^2 ≤ D^2 := by
      have h1' : (2 * d)^2 ≤ D^2 := sq_le_sq' (by linarith only [hdpos, hDpos]) h2dD
      linarith only [h1']
    change g * x < D^2
    linarith only [hgx_lt_2m, hm1_lt, h4d2]
  exact ⟨hgxD2, m, M, H, hm_eq', hM_eq', hTQ, hHpos, hHlt, hHg, hHT, hcopHx, hHeven⟩

private lemma rectC_jump (q i j : ℤ)
    (hi : 1 < i) (hij : i ≤ j) (he : (i+j-1)^2 = q*i*j) :
    ∃ k : ℤ, 1 ≤ k ∧ k < i ∧ j = (q-2)*i+2-k ∧ (k+i-1)^2 = q*k*i := by
  let k := (q-2)*i+2-j
  have hp : k*j = (i-1)^2 := by
    dsimp [k]
    linear_combination -he
  have hj : 0 < j := by omega
  have hkp : 0 < k := pos_of_mul_pos_left (hp.symm ▸
    pow_pos (show 0 < i-1 by omega) 2 : 0 < k*j) hj.le
  have hlt : k < i := by
    apply lt_of_mul_lt_mul_right _ hj.le
    rw [hp]
    nlinarith only [hi, mul_le_mul_of_nonneg_left hij (show 0 ≤ i by omega)]
  refine ⟨k, by omega, hlt, by dsimp [k]; ring, ?_⟩
  dsimp [k]
  linear_combination he

private lemma rectC_compare (q i j a b : ℤ)
    (hq : 4 ≤ q) (hi : 1 < i) (hij : i ≤ j)
    (he : (i+j-1)^2 = q*i*j)
    (hbase : (a+b-1)^2 = q*a*b) (hai : a ≤ i) : b ≤ j := by
  by_contra! h
  obtain ⟨k, _, hk, hj, _⟩ := rectC_jump q i j hi hij he
  have hneg : (j-b)*(b-k) < 0 :=
    mul_neg_of_neg_of_pos (by omega) (by omega)
  have hn : 0 ≤ (i-a)*(q*b-i-a-2*b+2) := by
    apply mul_nonneg (by omega)
    nlinarith only [mul_le_mul_of_nonneg_right hq (show 0 ≤ b by omega), hai, hij, h]
  have hid : (j-b)*(b-k) = (i-a)*(q*b-i-a-2*b+2) := by
    linear_combination he - hbase - (j-b)*hj
  exact hneg.not_ge (hid.symm ▸ hn)

private lemma rectC_cases (q i j : ℤ) (hi : 8 ≤ i) (hij : i ≤ j)
    (he : (i+j-1)^2 = q*i*j) :
    (i = q ∧ j = (q-1)^2) ∨
    (i = (q-1)^2 ∧ j = q*(q-2)^2) ∨
    q*(q-2)^2 ≤ i := by
  have hq : 4 ≤ q := by
    by_contra! h
    have hu := mul_le_mul_of_nonneg_right (show q ≤ 3 by omega)
      (show 0 ≤ i*j from mul_nonneg (by omega) (by omega))
    nlinarith only [he, hu, sq_nonneg (j-i), hi, hij,
      mul_nonneg (show 0 ≤ i-4 by omega) (show 0 ≤ j by omega)]
  obtain ⟨k, hk, hki, hj, heki⟩ := rectC_jump q i j (by omega) hij he
  by_cases hk1 : k = 1
  · subst k
    have hiq : i = q := by
      apply mul_right_cancel₀ (show i ≠ 0 by omega)
      linear_combination heki
    left
    exact ⟨hiq, by rw [hj, hiq]; ring⟩
  obtain ⟨l, hl, hlk, hie, helk⟩ := rectC_jump q k i (by omega) hki.le heki
  by_cases hl1 : l = 1
  · subst l
    have hkq : k = q := by
      apply mul_right_cancel₀ (show k ≠ 0 by omega)
      linear_combination helk
    right
    left
    have hiq : i = (q-1)^2 := by rw [hie, hkq]; ring
    exact ⟨hiq, by rw [hj, hiq, hkq]; ring⟩
  obtain ⟨m, hm, hml, _, heml⟩ := rectC_jump q l k (by omega) hlk.le helk
  have hql : q ≤ l := by
    apply le_of_mul_le_mul_right _ (show 0 < m*l from mul_pos (by omega) (by omega))
    have hr : 0 ≤ (m-1)*((l-1)^2-m) := by
      apply mul_nonneg (by omega)
      nlinarith only [hm, hml, mul_nonneg (show 0 ≤ l-1 by omega) (show 0 ≤ l-2 by omega)]
    nlinarith only [heml, hr]
  have hqk : (q-1)^2 ≤ k :=
    rectC_compare q l k q ((q-1)^2) hq (by omega) hlk.le helk (by ring) hql
  exact Or.inr (Or.inr (rectC_compare q k i ((q-1)^2) (q*(q-2)^2)
    hq (by omega) hki.le heki (by ring) hqk))

private lemma rectC_growth (g x y z q : ℤ)
    (hg : 3 ≤ g) (hx : 5 ≤ x) (hxy : x < y) (ho : g*y ≤ x*z)
    (h1 : (g*x+y*z)^2 = q*((g*x+1)*(y*z+1)))
    (hbound : g*x < (y^2-x^2)^2)
    (hlate : g*x ≥ 2*q*(q-2)^2-1) : y < 2*x^3 := by
  have hx0 : 0 < x := by omega
  have hy : 0 < y := by omega
  have hg0 : 0 < g := by omega
  have hz : 0 < z := pos_of_mul_pos_right
    ((mul_pos hg0 hy).trans_le ho) hx0.le
  have ha : 15 ≤ g*x := by
    exact (show (15 : ℤ) ≤ 3*5 by decide).trans
      (mul_le_mul hg hx (by decide) hg0.le)
  have hb : 0 < y*z := mul_pos hy hz
  have hq : y*z < q*(g*x+1) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ y*z+1 by omega)
    rw [mul_assoc q, ← h1]
    nlinarith only [sq_nonneg (g*x), mul_le_mul_of_nonneg_right ha hb.le, hb]
  have hq0 : 0 < q := pos_of_mul_pos_left (hb.trans hq) (by omega)
  have hyq : 3*y^2 < 4*q*x^2 := by
    apply lt_of_mul_lt_mul_left _ hg0.le
    have h2 := mul_lt_mul_of_pos_left hq (show 0 < 3*x by omega)
    have h3 := mul_le_mul_of_nonneg_right ho hy.le
    have h4 := mul_nonneg (show 0 ≤ g*x-3 by omega) (mul_pos hq0 hx0).le
    nlinarith only [h2, h3, h4]
  by_contra! h
  have hq4 : 3*x^4 < q := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg x)
    nlinarith only [hyq, mul_self_le_mul_self (show 0 ≤ 2*x^3 by positivity) h]
  have hq10 : 10 ≤ q := by
    have h5 : (5:ℤ)^4 ≤ x^4 := by gcongr
    omega
  have hq3 : y^4 < q^3 := by
    have h2 := mul_self_lt_mul_self (show 0 ≤ 3*y^2 by positivity) hyq
    have h3 := mul_lt_mul_of_pos_right hq4 (pow_pos hq0 2)
    nlinarith only [h2, h3, pow_pos hq0 3]
  have hgt : q^3 ≤ g*x := by
    nlinarith only [hlate, hq10, mul_nonneg (show 0 ≤ q-10 by omega) (sq_nonneg q),
      sq_nonneg q]
  have hle : x^2 ≤ y^2 := by gcongr
  nlinarith only [hq3, hgt, hbound,
    mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hle), sq_nonneg (x^2)]

private lemma row_alternatives (g x y z q : ℤ)
    (hg : 3 ≤ g) (hx : 5 ≤ x) (hxy : x < y) (ho : g*y ≤ x*z)
    (hgo : Odd g) (hxo : Odd x) (hyo : Odd y) (hzo : Odd z)
    (h1 : (g*x+y*z)^2 = q*((g*x+1)*(y*z+1)))
    (hbound : g*x < (y^2-x^2)^2) :
    (g*x = 2*q-1 ∧ y*z = 2*(q-1)^2-1) ∨
    (g*x = 2*(q-1)^2-1 ∧ y*z = 2*q*(q-2)^2-1) ∨
    (y < 2*x^3 ∧ g*x ≥ 2*q*(q-2)^2-1) := by
  obtain ⟨i0,hi0⟩ := hgo.mul hxo
  obtain ⟨j0,hj0⟩ := hyo.mul hzo
  let i := i0+1
  let j := j0+1
  have hi : g*x = 2*i-1 := by dsimp [i]; omega
  have hj : y*z = 2*j-1 := by dsimp [j]; omega
  have hx0 : 0 < x := by omega
  have hy : 0 < y := by omega
  have hg0 : 0 < g := by omega
  have hz : 0 < z := pos_of_mul_pos_right
    ((mul_pos hg0 hy).trans_le ho) hx0.le
  have ha : 15 ≤ g*x := by
    exact (show (15 : ℤ) ≤ 3*5 by decide).trans
      (mul_le_mul hg hx (by decide) hg0.le)
  have hij : i ≤ j := by
    have he := (mul_le_mul_of_nonneg_left hxy.le hg0.le).trans
      (ho.trans (mul_le_mul_of_nonneg_right hxy.le hz.le))
    omega
  have he : (i+j-1)^2 = q*i*j := by
    rw [hi, hj] at h1
    nlinarith only [h1]
  rcases rectC_cases q i j (by omega) hij he with h | h | h
  · exact Or.inl (by rw [hi, hj, h.1, h.2]; exact ⟨rfl,rfl⟩)
  · exact Or.inr (Or.inl (by rw [hi, hj, h.1, h.2]; exact ⟨rfl, by ring⟩))
  · have hl : g*x ≥ 2*q*(q-2)^2-1 := by
      rw [hi]
      linarith only [h]
    exact Or.inr (Or.inr ⟨rectC_growth g x y z q hg hx hxy ho h1 hbound hl, hl⟩)

/- The same integral error term works for the cubic and quintic families.
   We use the cofactor equations before making the distinction. -/
set_option maxHeartbeats 1000000 in
private lemma rectT_identity (g x y z Q M H r : ℤ)
    (hg : 3 ≤ g)
    (hr : r*(g*x+y*z) = (g*x)^2-1)
    (ht : (g*y-M)*(g*y+x*z) = (g*y)^2-1)
    (hmx : x*M = g*(x*y-H)-r*y)
    (hq : Q*H*(M+1) = (g*x-r)*(y^2-x^2)) :
    let E := r*(y^2-x^2)*(x*y-H)-g*H*x^3-r*x^2*(Q*H-x*y)
    E*x*M = r*g*x^6-r^2*x^5+r*Q*H*x^3-H*x*(x*y-H) := by
  let J := r*(y^2-x^2)*(x*y-H)-g*H*x^3
  have ht' : (g*H+r*y)*(g*y+x*z) = x*((g*y)^2-1) := by
    linear_combination x*ht + (g*y+x*z)*hmx
  have hj : g*J = r^2*y*(y^2-x^2)-H*x := by
    apply mul_left_cancel₀ (show g ≠ 0 by omega)
    dsimp [J]
    linear_combination x*(g*H+r*y)*hr - r*y*ht'
  dsimp only
  dsimp [J] at hj
  linear_combination
    (r*(y^2-x^2)*(x*y-H)-g*H*x^3+r*x^2*(x*y))*hmx +
    (x*y-H)*hj - r*x^3*hq

private lemma rectT_nonzero (g x y Q H r : ℤ)
    (hx : 5 ≤ x) (hxy : IsCoprime x y) (hh : IsCoprime H x)
    (hr : IsCoprime r x) :
    ¬ x ∣ r*(y^2-x^2)*(x*y-H)-g*H*x^3-r*x^2*(Q*H-x*y) := by
  intro hd
  obtain ⟨w, hw⟩ := hd
  have hxdiv : x ∣ r*H*y^2 := by
    refine ⟨r*y^3-r*x^2*y+r*x*H-g*H*x^2-r*x*(Q*H-x*y)-w, ?_⟩
    linear_combination -hw
  have hunit := ((hr.mul_left hh).mul_left (hxy.symm.pow_left (m := 2))).symm.isUnit_of_dvd hxdiv
  rw [Int.isUnit_iff] at hunit
  omega

set_option maxHeartbeats 1000000 in
private lemma rectT_estimate (g x y Q M H r E : ℤ)
    (hg : 3 ≤ g) (hx : 5 ≤ x) (hy : 4*x^5 ≤ y)
    (hm : g*y < 2*M) (hh : 0 < H) (hhu : H < x*y)
    (hr : 2 ≤ r) (hra : r < g*x) (hqr : 0 < Q*H)
    (hqu : Q*H < 2*(x*y)) (hgr : r*y^2 < g*x^3)
    (he : E*x*M = r*g*x^6-r^2*x^5+r*Q*H*x^3-H*x*(x*y-H)) :
    -3*r < 4*E ∧ 4*E < 3*r := by
  have hx1 : x ≤ x^5 := by simpa using
    (pow_le_pow_right₀ (show (1:ℤ) ≤ x by omega) (show 1 ≤ 5 by decide))
  have hyx : 4*x ≤ y := by omega
  have hyo : 0 < y := by omega
  have hm0 : 0 < M := by
    have : 0 < g*y := by positivity
    omega
  have hyb : 4*y ≤ g*x^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < x by omega)
    linarith only [hgr, mul_le_mul_of_nonneg_right hyx hyo.le,
      mul_le_mul_of_nonneg_right hr (sq_nonneg y), sq_nonneg y]
  have he1 : 2*(r*Q*H*x^3) < r*g*x^6 := by
    linarith only [mul_lt_mul_of_pos_right hqu (show 0 < r*x^3 by positivity),
      mul_le_mul_of_nonneg_right hyb (show 0 ≤ r*x^4 by positivity)]
  have he2 : 2*(H*x*(x*y-H)) < r*g*x^6 := by
    have hu : H*x*(x*y-H) < x^3*y^2 := by
      linarith only [mul_lt_mul_of_pos_right hhu (show 0 < x^2*y by positivity),
        show 0 < H^2*x by positivity]
    linarith only [hu, mul_le_mul_of_nonneg_right hr (show 0 ≤ y^2*x^3 by positivity),
      mul_lt_mul_of_pos_right hgr (show 0 < x^3 by positivity),
      mul_le_mul_of_nonneg_right hr (show 0 ≤ g*x^6 by positivity), show 0 < g*x^6 by positivity]
  have he3 : r^2*x^5 < r*g*x^6 := by
    linarith only [mul_lt_mul_of_pos_right hra (show 0 < r*x^5 by positivity)]
  have he4 : 0 < r*Q*H*x^3 := by
    linarith only [mul_pos hqr (show 0 < r*x^3 by positivity)]
  have he5 : 0 < H*x*(x*y-H) := mul_pos (by positivity) (sub_pos.mpr hhu)
  have he6 : 4*(r*g*x^6) < 2*r*(x*M) := by
    linarith only [mul_lt_mul_of_pos_left hm (show 0 < r*x by positivity),
      mul_le_mul_of_nonneg_left hy (show 0 ≤ r*x*g by positivity)]
  constructor
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ x*M by positivity)
    linarith only [he, he2, he3, he4, he6, show 0 < r*g*x^6 by positivity]
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ x*M by positivity)
    linarith only [he, he1, he5, he6, show 0 ≤ r^2*x^5 by positivity]

set_option maxHeartbeats 1000000 in
private lemma rectT_small (g x y z Q m M H r : ℤ)
    (hg : 3 ≤ g) (hx : 5 ≤ x) (hxy : x < y) (ho : g*y ≤ x*z)
    (hc : IsCoprime x y) (hy : 4*x^5 ≤ y)
    (hs : (g*x+y*z)*m = g*x*y*z+1)
    (ht : (g*y+x*z)*M = g*x*y*z+1)
    (hb : g*y+x*z = Q*(M+1))
    (hh : 0 < H) (hhu : H < x*y)
    (hhg : H*g = m*y-M*x) (hht : H*(g*y+x*z) = m*(y^2-x^2))
    (hhc : IsCoprime H x) (hr : 2 ≤ r) (hrm : r = g*x-m) :
    let E := r*(y^2-x^2)*(x*y-H)-g*H*x^3-r*x^2*(Q*H-x*y)
    (¬ x ∣ E) ∧ -3*r < 4*E ∧ 4*E < 3*r := by
  have hyo : 0 < y := by omega
  have hzo : 0 < z := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) ho) (by omega)
  have hm : 0 < m := pos_of_mul_pos_right (by rw [hs]; positivity) (show 0 ≤ g*x+y*z by positivity)
  have hm' : g*y < 2*M := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ g*y+x*z by positivity)
    linarith only [ht, mul_le_mul_of_nonneg_left ho (show 0 ≤ g*y by positivity)]
  have hM : 0 < M := by
    have : 0 < g*y := by positivity
    omega
  have hr' : r*(g*x+y*z) = (g*x)^2-1 := by
    rw [hrm]
    linear_combination -hs
  have ht' : (g*y-M)*(g*y+x*z) = (g*y)^2-1 := by linear_combination -ht
  have hmx : x*M = g*(x*y-H)-r*y := by
    rw [hrm]
    linear_combination hhg
  have hq : Q*H*(M+1) = (g*x-r)*(y^2-x^2) := by
    rw [hrm]
    linear_combination hht - H*hb
  have hrc : IsCoprime r x := by
    refine ⟨-(g*x+y*z),g^2*x,?_⟩
    linear_combination -hr'
  have hqpos : 0 < Q := pos_of_mul_pos_left (by rw [← hb]; positivity) (show 0 ≤ M+1 by positivity)
  have hqu : Q*H < 2*(x*y) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ M+1 by positivity)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ g*x+y*z by positivity)
    rw [hq, hrm]
    have htm : (g*x+y*z)*m = (g*y+x*z)*M := hs.trans ht.symm
    linarith only [mul_le_mul_of_nonneg_right ho (show 0 ≤ M*y^2 by positivity),
      mul_lt_mul_of_pos_left (show 0 < M*x^2 by positivity) (show 0 < g*y by positivity),
      mul_lt_mul_of_pos_left (show 0 < M*x^2 by positivity) (show 0 < x*z by positivity),
      mul_lt_mul_of_pos_left (show 0 < M+1 by positivity) (show 0 < 2*g*x^2*y by positivity),
      show 0 < 2*x*y^2*z by positivity, show (g*x+y*z)*m*(y^2-x^2) = (g*y+x*z)*M*(y^2-x^2) by rw [htm]]
  have hgr : r*y^2 < g*x^3 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ g by omega)
    linarith only [mul_le_mul_of_nonneg_right ho (show 0 ≤ r*y by positivity),
      mul_lt_mul_of_pos_right (show 0 < g*x by positivity) (show 0 < r*x by positivity),
      show x*(r*(g*x+y*z)) = x*((g*x)^2-1) by rw [hr'], hx]
  exact ⟨rectT_nonzero g x y Q H r hx hc hhc hrc,
    rectT_estimate g x y Q M H r _ hg hx hy hm' hh hhu hr (by omega)
      (mul_pos hqpos hh) hqu hgr (rectT_identity g x y z Q M H r hg hr' ht' hmx hq)⟩

set_option maxHeartbeats 1400000 in
private lemma rectT_height (g x y z q Q m M H : ℤ)
    (hg : 3 ≤ g) (hx : 5 ≤ x) (hxy : x < y) (ho : g*y ≤ x*z)
    (hc : IsCoprime x y) (hp : 0 < q)
    (hs : (g*x+y*z)*m = g*x*y*z+1)
    (ht : (g*y+x*z)*M = g*x*y*z+1)
    (hb : g*y+x*z = Q*(M+1))
    (hh : 0 < H) (hhu : H < x*y)
    (hhg : H*g = m*y-M*x) (hht : H*(g*y+x*z) = m*(y^2-x^2))
    (hhc : IsCoprime H x) (hhe : Even H)
    (hrow : (g*x = 2*q-1 ∧ y*z = 2*(q-1)^2-1) ∨
       (g*x = 2*(q-1)^2-1 ∧ y*z = 2*q*(q-2)^2-1)) :
    y < 4*x^5 := by
  by_contra! hy
  have hyo : 0 < y := by omega
  have hzo : 0 < z := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) ho) (by omega)
  have hr' : (g*x-m)*(g*x+y*z) = (g*x)^2-1 := by linear_combination -hs
  have small := fun r => rectT_small g x y z Q m M H r hg hx hxy ho hc hy
    hs ht hb hh hhu hhg hht hhc
  rcases hrow with ⟨ha,hb'⟩ | ⟨ha,hb'⟩
  · have hr : 2 = g*x-m := by
      apply mul_right_cancel₀ (show g*x+y*z ≠ 0 by positivity)
      rw [hr', ha, hb']
      ring
    obtain ⟨hnd,hl,hu⟩ := small 2 (by decide) hr
    have he : Even (2*(y^2-x^2)*(x*y-H)-g*H*x^3-2*x^2*(Q*H-x*y)) := by
      obtain ⟨k,hk⟩ := hhe
      refine ⟨(y^2-x^2)*(x*y-H)-g*k*x^3-x^2*(Q*H-x*y), ?_⟩
      rw [hk]
      ring
    apply hnd
    obtain ⟨_,hk⟩ := he
    exact (by rw [show 2*(y^2-x^2)*(x*y-H)-g*H*x^3-2*x^2*(Q*H-x*y) = 0 by omega]
              exact dvd_zero _)
  · let r := 2*(q-1)
    have hr : r = g*x-m := by
      apply mul_right_cancel₀ (show g*x+y*z ≠ 0 by positivity)
      rw [hr', ha, hb']
      dsimp [r]
      ring
    have hr2 : 2 ≤ r := by
      have : q ≠ 1 := by
        intro he
        rw [he] at ha
        have : 0 < g*x := by positivity
        omega
      dsimp [r]
      omega
    let E := r*(y^2-x^2)*(x*y-H)-g*H*x^3-r*x^2*(Q*H-x*y)
    obtain ⟨hnd,hl,hu⟩ := small r hr2 hr
    change ¬ x ∣ E at hnd
    change -3*r < 4*E at hl
    change 4*E < 3*r at hu
    have hdiv : r ∣ E-H*x^2 := by
      refine ⟨(y^2-x^2)*(x*y-H)-(q-1)*H*x^2-x^2*(Q*H-x*y), ?_⟩
      dsimp [E,r]
      linear_combination -H*x^2*ha
    have hgr : r*y^2 < g*x^3 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ g by omega)
      have hrS : r*(g*x+y*z) = (g*x)^2-1 := by rw [hr,hr']
      linarith only [mul_le_mul_of_nonneg_right ho (show 0 ≤ r*y by positivity),
        show 0 < r*g*x^2 by positivity,
        show x*(r*(g*x+y*z)) = x*((g*x)^2-1) by rw [hrS], hx]
    have hya : y^2 < r*x^2 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ r by omega)
      have hax : g*x < r^2 := by
        dsimp [r]
        linarith only [ha, sq_nonneg (q-1)]
      linarith only [hgr, mul_lt_mul_of_pos_right hax (show 0 < x^2 by positivity)]
    have hsmall : 4*(H*x^2) < r := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ x^2 by positivity)
      linarith only [hya, mul_lt_mul_of_pos_right hhu (show 0 < x^4 by positivity),
        mul_le_mul_of_nonneg_right hy hyo.le]
    have hpos : 0 < H*x^2 := by positivity
    have he : E-H*x^2 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by omega)
    apply hnd
    rw [sub_eq_zero.mp he]
    exact ⟨H*x, by ring⟩

def H1 : Prop :=
  ∀ g x y z Q H : ℤ, 3 ≤ g → 5 ≤ x → x < y → g*y ≤ x*z →
    Odd g → Odd x → Odd y → Odd z → IsCoprime x y →
    y < 4*x^5 → g*x < (y^2-x^2)^2 → y*z < (g*x)^2 →
    0 < H → H < x*y → Even H →
    H*(g*x+y*z)*(g*y+x*z) = (g*x*y*z+1)*(y^2-x^2) →
    2*(y*z) = (g*x-1)^2-2 →
    (g*y+x*z)^2 = Q*((g*y+1)*(x*z+1)) → False

def H2 : Prop :=
  ∀ g x y z q Q H : ℤ, 3 ≤ g → 5 ≤ x → x < y → g*y ≤ x*z →
    Odd g → Odd x → Odd y → Odd z → IsCoprime x y →
    y < 4*x^5 → g*x < (y^2-x^2)^2 → y*z < (g*x)^2 →
    0 < H → H < x*y → Even H →
    H*(g*x+y*z)*(g*y+x*z) = (g*x*y*z+1)*(y^2-x^2) →
    0 < q → g*x = 2*(q-1)^2-1 → y*z = 2*q*(q-2)^2-1 →
    (g*y+x*z)^2 = Q*((g*y+1)*(x*z+1)) → False

def H3 : Prop :=
  ∀ g x y z q Q H : ℤ, 3 ≤ g → 5 ≤ x → x < y → g*y ≤ x*z →
    Odd g → Odd x → Odd y → Odd z → IsCoprime x y →
    y < 2*x^3 → g*x < (y^2-x^2)^2 → y*z < (g*x)^2 →
    0 < H → H < x*y → Even H →
    H*(g*x+y*z)*(g*y+x*z) = (g*x*y*z+1)*(y^2-x^2) →
    0 < q → 2*q*(q-2)^2-1 ≤ g*x →
    (g*x+y*z)^2 = q*((g*x+1)*(y*z+1)) →
    (g*y+x*z)^2 = Q*((g*y+1)*(x*z+1)) → False

section

set_option maxHeartbeats 800000 in
private lemma rectT_finish (hA : H1) (hB : H2) (hC : H3)
    (g x y z q Q : ℤ) (hg : 3 ≤ g) (hx : 5 ≤ x) (hxy : x < y)
    (ho : g*y ≤ x*z) (hgo : Odd g) (hxo : Odd x) (hyo : Odd y) (hzo : Odd z)
    (hc : IsCoprime x y)
    (h1 : (g*x+y*z)^2 = q*((g*x+1)*(y*z+1)))
    (h2 : (g*y+x*z)^2 = Q*((g*y+1)*(x*z+1))) : False := by
  obtain ⟨hb,m,M,H,hs,ht,hQ,hh,hhu,hhg,hht,hhc,hhe⟩ :=
    rectangle_data g x y z q Q hg hx hxy ho hgo hxo hyo hzo h1 h2
  have hypos : 0 < y := by omega
  have hzpos : 0 < z := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) ho) (by omega)
  have hp : 0 < q := pos_of_mul_pos_left (by rw [← h1]; positivity)
    (show 0 ≤ (g*x+1)*(y*z+1) by positivity)
  have hzp : y*z < (g*x)^2 := by
    have hr : (g*x-m)*(g*x+y*z) = (g*x)^2-1 := by linear_combination -hs
    have ha : 1 < g*x := by nlinarith
    have hrp : 0 < g*x-m := pos_of_mul_pos_left
      (by rw [hr]; nlinarith only [ha]) (show 0 ≤ g*x+y*z by positivity)
    linarith only [hr, ha, le_mul_of_one_le_left
      (show 0 ≤ g*x+y*z by positivity) (show 1 ≤ g*x-m by omega)]
  have he : H*(g*x+y*z)*(g*y+x*z) = (g*x*y*z+1)*(y^2-x^2) := by
    linear_combination (g*x+y*z)*hht + (y^2-x^2)*hs
  have height := rectT_height g x y z q Q m M H hg hx hxy ho hc hp hs ht hQ
    hh hhu hhg hht hhc hhe
  rcases row_alternatives g x y z q hg hx hxy ho hgo hxo hyo hzo h1 hb with h | h | h
  · apply hA g x y z Q H hg hx hxy ho hgo hxo hyo hzo hc
      (height (Or.inl h)) hb hzp hh hhu hhe he _ h2
    rw [h.1, h.2]
    ring
  · exact hB g x y z q Q H hg hx hxy ho hgo hxo hyo hzo hc
      (height (Or.inr h)) hb hzp hh hhu hhe he hp h.1 h.2 h2
  · exact hC g x y z q Q H hg hx hxy ho hgo hxo hyo hzo hc
      h.1 hb hzp hh hhu hhe he hp h.2 h1 h2

end

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB hC g x y z hg hx hxy hgo hxo hyo hzo ho hc h1 h2
  obtain ⟨q,hq⟩ := h1
  obtain ⟨Q,hQ⟩ := h2
  rw [mul_comm _ q] at hq
  rw [mul_comm _ Q] at hQ
  have hg3 : 3 ≤ g := by obtain ⟨_,hk⟩ := hgo; omega
  exfalso
  apply rectT_finish hA hB hC g x y z q Q
  · exact_mod_cast hg3
  · exact_mod_cast hx
  · exact_mod_cast hxy
  · exact_mod_cast ho
  · exact_mod_cast hgo
  · exact_mod_cast hxo
  · exact_mod_cast hyo
  · exact_mod_cast hzo
  · exact hc.isCoprime
  · exact_mod_cast hq
  · exact_mod_cast hQ

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R1_H2_R1
