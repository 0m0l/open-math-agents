import OMAReductions.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1

-- Step Grimm.grimm_conjecture.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction Grimm.grimm_conjecture.R2.H2.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ n k m d e : ℕ, 8 ≤ n → 2*n ≤ k^2 → k^2 < 4*n →     (∀ i : Fin k, (n + i.val).Composite) →     n ≤ m → m < n+k → 0 < d → d < e → e < k →     (d*e = m ∨ d*e = 2*m ∨ d*e = 3*m) →     ∀ P : Finset ℕ, P.card = 2 → m.primeFactors ⊆ P →       ¬ ((m+e < n+k ∧ (m+d).primeFactors ⊆ P ∧ (m+e).primeFactors ⊆ P) ∨         (n+e ≤ m ∧ (m-d).primeFactors ⊆ P ∧ (m-e).primeFactors ⊆ P))

namespace OMAGrimmAux

lemma smooth_of_dvd {P : Finset ℕ} {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0)
    (sb : b.primeFactors ⊆ P) : a.primeFactors ⊆ P :=
  (Nat.primeFactors_mono hab hb).trans sb

lemma mem_of_prime_dvd {P : Finset ℕ} {p x : ℕ} (hp : p.Prime) (hpx : p ∣ x) (hx : x ≠ 0)
    (sx : x.primeFactors ⊆ P) : p ∈ P :=
  sx (Nat.mem_primeFactors.mpr ⟨hp, hpx, hx⟩)

lemma three_mem {P : Finset ℕ} (hP : P.card = 2) {p q r : ℕ} (hp : p ∈ P) (hq : q ∈ P)
    (hr : r ∈ P) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : False := by
  have hsub : ({p, q, r} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc : ({p, q, r} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.mpr ⟨p, q, r, hpq, hpr, hqr, rfl⟩
  have h3 := Finset.card_le_card hsub
  omega

lemma div_or_div {P : Finset ℕ} (hP : P.card = 2) {p x y : ℕ} (hp : p ∈ P)
    (hx : x ≠ 0) (hy : y ≠ 0) (hpx : ¬ p ∣ x) (hpy : ¬ p ∣ y)
    (sx : x.primeFactors ⊆ P) (sy : y.primeFactors ⊆ P) : x ∣ y ∨ y ∣ x := by
  obtain ⟨a, b, hab, hPab⟩ := Finset.card_eq_two.mp hP
  have mem_ab : ∀ q, q ∈ P → q = a ∨ q = b := by
    intro q hq
    rw [hPab] at hq
    simpa using hq
  have memP : ∀ q, q.Prime → q ∣ x ∨ q ∣ y → q ∈ P := by
    intro q hq h
    rcases h with h | h
    · exact mem_of_prime_dvd hq h hx sx
    · exact mem_of_prime_dvd hq h hy sy
  have notp : ∀ q, q ∣ x ∨ q ∣ y → q ≠ p := by
    intro q h hqp
    rw [hqp] at h
    rcases h with h | h
    · exact hpx h
    · exact hpy h
  have key : ∃ r, ∀ q, q.Prime → q ∣ x ∨ q ∣ y → q = r := by
    rcases mem_ab p hp with hpa | hpb
    · refine ⟨b, fun q hq h => ?_⟩
      rcases mem_ab q (memP q hq h) with hqa | hqb
      · exact absurd (hqa.trans hpa.symm) (notp q h)
      · exact hqb
    · refine ⟨a, fun q hq h => ?_⟩
      rcases mem_ab q (memP q hq h) with hqa | hqb
      · exact hqa
      · exact absurd (hqb.trans hpb.symm) (notp q h)
  obtain ⟨r, hr⟩ := key
  obtain ⟨i, hi⟩ : ∃ i, x = r ^ i :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hx (fun hq hd => hr _ hq (Or.inl hd))⟩
  obtain ⟨j, hj⟩ : ∃ j, y = r ^ j :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hy (fun hq hd => hr _ hq (Or.inr hd))⟩
  rcases le_total i j with h | h
  · left
    rw [hi, hj]
    exact pow_dvd_pow r h
  · right
    rw [hi, hj]
    exact pow_dvd_pow r h

lemma no_coprime_pair {P : Finset ℕ} (hP : P.card = 2) {p y z : ℕ} (hp : p ∈ P)
    (hy : 1 < y) (hz : 1 < z) (hpy : ¬ p ∣ y) (hpz : ¬ p ∣ z)
    (sy : y.primeFactors ⊆ P) (sz : z.primeFactors ⊆ P) (hc : Nat.Coprime y z) : False := by
  rcases div_or_div hP hp (by omega) (by omega) hpy hpz sy sz with h | h
  · have h1 := Nat.Coprime.eq_one_of_dvd hc h
    omega
  · have h1 := Nat.Coprime.eq_one_of_dvd hc.symm h
    omega

lemma prime_not_dvd_of_coprime {q u v : ℕ} (hq : q.Prime) (huv : Nat.Coprime u v)
    (hu : q ∣ u) : ¬ q ∣ v := by
  intro hv
  have h1 : q ∣ Nat.gcd u v := Nat.dvd_gcd hu hv
  rw [Nat.Coprime.gcd_eq_one huv] at h1
  exact hq.one_lt.ne' (Nat.dvd_one.mp h1)

lemma pairs {P : Finset ℕ} (hP : P.card = 2) {a a2 b b2 : ℕ}
    (ha : 1 < a) (ha2 : 1 < a2) (hb : 1 < b) (hb2 : 1 < b2)
    (ca : Nat.Coprime a a2) (cb : Nat.Coprime b b2)
    (sa : a.primeFactors ⊆ P) (sa2 : a2.primeFactors ⊆ P)
    (sb : b.primeFactors ⊆ P) (sb2 : b2.primeFactors ⊆ P) :
    ((a ∣ b ∨ b ∣ a) ∧ (a2 ∣ b2 ∨ b2 ∣ a2)) ∨ ((a ∣ b2 ∨ b2 ∣ a) ∧ (a2 ∣ b ∨ b ∣ a2)) := by
  have pa : a.minFac.Prime := Nat.minFac_prime (by omega)
  have pa2 : a2.minFac.Prime := Nat.minFac_prime (by omega)
  have pb : b.minFac.Prime := Nat.minFac_prime (by omega)
  have pb2 : b2.minFac.Prime := Nat.minFac_prime (by omega)
  have da : a.minFac ∣ a := Nat.minFac_dvd a
  have da2 : a2.minFac ∣ a2 := Nat.minFac_dvd a2
  have db : b.minFac ∣ b := Nat.minFac_dvd b
  have db2 : b2.minFac ∣ b2 := Nat.minFac_dvd b2
  have ma : a.minFac ∈ P := mem_of_prime_dvd pa da (by omega) sa
  have ma2 : a2.minFac ∈ P := mem_of_prime_dvd pa2 da2 (by omega) sa2
  have mb : b.minFac ∈ P := mem_of_prime_dvd pb db (by omega) sb
  have mb2 : b2.minFac ∈ P := mem_of_prime_dvd pb2 db2 (by omega) sb2
  have h_p_a2 : ¬ a.minFac ∣ a2 := prime_not_dvd_of_coprime pa ca da
  have h_q_a : ¬ a2.minFac ∣ a := prime_not_dvd_of_coprime pa2 ca.symm da2
  have hne : a.minFac ≠ a2.minFac := by
    intro h
    rw [h] at h_p_a2
    exact h_p_a2 da2
  have hneb : b.minFac ≠ b2.minFac := by
    intro h
    have h5 : ¬ b.minFac ∣ b2 := prime_not_dvd_of_coprime pb cb db
    rw [h] at h5
    exact h5 db2
  have hb_cases : b.minFac = a.minFac ∨ b.minFac = a2.minFac := by
    by_contra hcon
    rw [not_or] at hcon
    exact three_mem hP ma ma2 mb hne (Ne.symm hcon.1) (Ne.symm hcon.2)
  have hb2_cases : b2.minFac = a.minFac ∨ b2.minFac = a2.minFac := by
    by_contra hcon
    rw [not_or] at hcon
    exact three_mem hP ma ma2 mb2 hne (Ne.symm hcon.1) (Ne.symm hcon.2)
  rcases hb_cases with h1 | h1 <;> rcases hb2_cases with h2 | h2
  · exact absurd (h1.trans h2.symm) hneb
  · left
    have hpb : a.minFac ∣ b := by
      rw [← h1]
      exact db
    have hqb2 : a2.minFac ∣ b2 := by
      rw [← h2]
      exact db2
    exact ⟨div_or_div hP ma2 (by omega) (by omega) h_q_a
        (prime_not_dvd_of_coprime pa2 cb.symm hqb2) sa sb,
      div_or_div hP ma (by omega) (by omega) h_p_a2
        (prime_not_dvd_of_coprime pa cb hpb) sa2 sb2⟩
  · right
    have hqb : a2.minFac ∣ b := by
      rw [← h1]
      exact db
    have hpb2 : a.minFac ∣ b2 := by
      rw [← h2]
      exact db2
    exact ⟨div_or_div hP ma2 (by omega) (by omega) h_q_a
        (prime_not_dvd_of_coprime pa2 cb hqb) sa sb2,
      div_or_div hP ma (by omega) (by omega) h_p_a2
        (prime_not_dvd_of_coprime pa cb.symm hpb2) sa2 sb⟩
  · exact absurd (h1.trans h2.symm) hneb

lemma core {P : Finset ℕ} (hP : P.card = 2) {x y : ℕ} (hx : 2 ≤ x) (hxy : x < y)
    (hy : y < 4 * x + 3) (sx : x.primeFactors ⊆ P) (sx1 : (x + 1).primeFactors ⊆ P)
    (sy : y.primeFactors ⊆ P) (sy1 : (y + 1).primeFactors ⊆ P) :
    (x = 2 ∧ y = 3) ∨ (x = 2 ∧ y = 8) ∨ (x = 3 ∧ y = 8) := by
  have cx : Nat.Coprime x (x + 1) := by simp
  have cy : Nat.Coprime y (y + 1) := by simp
  rcases pairs hP (by omega) (by omega) (by omega) (by omega) cx cy sx sx1 sy sy1 with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hxy1 : x ∣ y := by
      rcases h1 with h | h
      · exact h
      · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    have hxy2 : x + 1 ∣ y + 1 := by
      rcases h2 with h | h
      · exact h
      · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    have d1 : x ∣ y - x := Nat.dvd_sub hxy1 (dvd_refl x)
    have d2 : x + 1 ∣ y - x := by
      have h5 : y - x = (y + 1) - (x + 1) := by omega
      rw [h5]
      exact Nat.dvd_sub hxy2 (dvd_refl _)
    have d3 : x * (x + 1) ∣ y - x := Nat.Coprime.mul_dvd_of_dvd_of_dvd cx d1 d2
    have h4 : x * (x + 1) ≤ y - x := Nat.le_of_dvd (by omega) d3
    have hx2 : x = 2 := by
      have h6 : x ≤ 2 := by
        by_contra hc
        rw [not_le] at hc
        have h7 : x * (x + 1) + x ≤ y := by omega
        nlinarith
      omega
    subst hx2
    norm_num at d3
    right
    left
    omega
  · have hxy1 : x ∣ y + 1 := by
      rcases h1 with h | h
      · exact h
      · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    have hxy2 : x + 1 ∣ y := by
      rcases h2 with h | h
      · exact h
      · have h5 := Nat.le_of_dvd (by omega) h
        have h6 : y = x + 1 := by omega
        rw [h6]
    have d1 : x ∣ y + 1 + x := Dvd.dvd.add hxy1 (dvd_refl x)
    have d2 : x + 1 ∣ y + 1 + x := by
      have h5 : y + 1 + x = y + (x + 1) := by omega
      rw [h5]
      exact Dvd.dvd.add hxy2 (dvd_refl _)
    have d3 : x * (x + 1) ∣ y + 1 + x := Nat.Coprime.mul_dvd_of_dvd_of_dvd cx d1 d2
    have h4 : x * (x + 1) ≤ y + 1 + x := Nat.le_of_dvd (by omega) d3
    have hx4 : x ≤ 4 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    interval_cases x
    · norm_num at d3
      have h8 : y = 3 ∨ y = 9 := by omega
      rcases h8 with rfl | rfl
      · left
        exact ⟨rfl, rfl⟩
      · exfalso
        have m2 : 2 ∈ P := mem_of_prime_dvd Nat.prime_two (by norm_num) (by norm_num) sx
        have m3 : 3 ∈ P := mem_of_prime_dvd Nat.prime_three (by norm_num) (by norm_num) sx1
        have m5 : 5 ∈ P := mem_of_prime_dvd Nat.prime_five (by norm_num) (by norm_num) sy1
        exact three_mem hP m2 m3 m5 (by norm_num) (by norm_num) (by norm_num)
    · norm_num at d3
      right
      right
      omega
    · norm_num at d3
      have h8 : y = 15 := by omega
      subst h8
      exfalso
      have m2 : 2 ∈ P := mem_of_prime_dvd Nat.prime_two (by norm_num) (by norm_num) sx
      have m5 : 5 ∈ P := mem_of_prime_dvd Nat.prime_five (by norm_num) (by norm_num) sx1
      have m3 : 3 ∈ P := mem_of_prime_dvd Nat.prime_three (by norm_num) (by norm_num) sy
      exact three_mem hP m2 m3 m5 (by norm_num) (by norm_num) (by norm_num)

lemma window_prime {n k : ℕ} (h : ∀ i : Fin k, (n + i.val).Composite) {p : ℕ}
    (hp : p.Prime) (h1 : n ≤ p) (h2 : p < n + k) : False := by
  have h3 : (n + (p - n)).Composite := h ⟨p - n, by omega⟩
  have h4 : n + (p - n) = p := by omega
  rw [h4] at h3
  exact h3.2 hp

lemma case1_up {P : Finset ℕ} (hP : P.card = 2) {m d e : ℕ} (hm : 8 ≤ m) (hd : 0 < d)
    (hde : d < e) (he : e < 4 * d) (hprod : d * e = m) (sm : m.primeFactors ⊆ P)
    (s1 : (m + d).primeFactors ⊆ P) (s2 : (m + e).primeFactors ⊆ P) : d = 3 ∧ e = 8 := by
  subst hprod
  have hd2 : 2 ≤ d := by
    by_contra hc
    rw [not_le] at hc
    have hd1 : d = 1 := by omega
    subst hd1
    omega
  have hm0 : d * e ≠ 0 := by omega
  have sd : d.primeFactors ⊆ P := smooth_of_dvd (dvd_mul_right d e) hm0 sm
  have se : e.primeFactors ⊆ P := smooth_of_dvd (dvd_mul_left e d) hm0 sm
  have sd1 : (d + 1).primeFactors ⊆ P :=
    smooth_of_dvd (⟨e, by ring⟩ : d + 1 ∣ d * e + e) (by omega) s2
  have se1 : (e + 1).primeFactors ⊆ P :=
    smooth_of_dvd (⟨d, by ring⟩ : e + 1 ∣ d * e + d) (by omega) s1
  rcases core hP hd2 hde (by omega) sd sd1 se se1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1
    subst h2
    omega
  · subst h1
    subst h2
    omega
  · exact ⟨h1, h2⟩

lemma case1_down {P : Finset ℕ} (hP : P.card = 2) {m d e : ℕ} (hm : 8 + e ≤ m) (hd : 0 < d)
    (hde : d < e) (he : e < 4 * d) (hprod : d * e = m) (sm : m.primeFactors ⊆ P)
    (s1 : (m - d).primeFactors ⊆ P) (s2 : (m - e).primeFactors ⊆ P) :
    (d = 3 ∧ e = 4) ∨ (d = 3 ∧ e = 9) ∨ (d = 4 ∧ e = 9) := by
  obtain ⟨x, rfl⟩ : ∃ x, d = x + 1 := ⟨d - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, e = y + 1 := ⟨e - 1, by omega⟩
  subst hprod
  have hx2 : 2 ≤ x := by
    by_contra hc
    have h01 : x = 0 ∨ x = 1 := by omega
    rcases h01 with rfl | rfl
    · omega
    · omega
  have hm0 : (x + 1) * (y + 1) ≠ 0 := by omega
  have hn1 : (x + 1) * (y + 1) - (x + 1) ≠ 0 := by omega
  have hn2 : (x + 1) * (y + 1) - (y + 1) ≠ 0 := by omega
  have e1 : (x + 1) * (y + 1) - (x + 1) = (x + 1) * y := by
    have h : (x + 1) * (y + 1) = (x + 1) * y + (x + 1) := by ring
    omega
  have e2 : (x + 1) * (y + 1) - (y + 1) = x * (y + 1) := by
    have h : (x + 1) * (y + 1) = x * (y + 1) + (y + 1) := by ring
    omega
  rw [e1] at s1 hn1
  rw [e2] at s2 hn2
  have sd : (x + 1).primeFactors ⊆ P :=
    smooth_of_dvd (dvd_mul_right (x + 1) (y + 1)) hm0 sm
  have se : (y + 1).primeFactors ⊆ P :=
    smooth_of_dvd (dvd_mul_left (y + 1) (x + 1)) hm0 sm
  have sy : y.primeFactors ⊆ P := smooth_of_dvd (dvd_mul_left y (x + 1)) hn1 s1
  have sx : x.primeFactors ⊆ P := smooth_of_dvd (dvd_mul_right x (y + 1)) hn2 s2
  rcases core hP hx2 (by omega) (by omega) sx sd sy se with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨by omega, by omega⟩
  · right
    left
    exact ⟨by omega, by omega⟩
  · right
    right
    exact ⟨by omega, by omega⟩

lemma case2_up_aux1 {d : ℕ} (hd : d % 2 = 1) : Nat.Coprime d (d + 2) := by
  have h1 : Nat.Coprime 2 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  exact Nat.coprime_self_add_right.mpr h1.symm

lemma case2_up_aux2 {P : Finset ℕ} {x : ℕ} (hx : 1 ≤ x) (sx : x.primeFactors ⊆ P)
    (sx1 : (x + 1).primeFactors ⊆ P) : 2 ∈ P := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · exact mem_of_prime_dvd Nat.prime_two (by omega) (by omega) sx
  · exact mem_of_prime_dvd Nat.prime_two (by omega) (by omega) sx1

lemma case2_up {P : Finset ℕ} (hP : P.card = 2) {m d e : ℕ} (hm : 8 ≤ m) (hd : 0 < d)
    (hde : d < e) (he : e < 2 * d) (hprod : d * e = 2 * m) (sm : m.primeFactors ⊆ P)
    (s1 : (m + d).primeFactors ⊆ P) (s2 : (m + e).primeFactors ⊆ P) : d = 4 ∧ e = 6 := by
  rcases Nat.mod_two_eq_zero_or_one d with hd2 | hd2
  · obtain ⟨a, rfl⟩ : ∃ a, d = 2 * a := ⟨d / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one e with he2 | he2
    · obtain ⟨b, rfl⟩ : ∃ b, e = 2 * b := ⟨e / 2, by omega⟩
      have h4 : 2 * a * (2 * b) = 2 * (2 * (a * b)) := by ring
      have hmab : m = 2 * (a * b) := by omega
      subst hmab
      have da : a ∣ 2 * (a * b) := ⟨2 * b, by ring⟩
      have db : b ∣ 2 * (a * b) := ⟨2 * a, by ring⟩
      have db1 : b + 1 ∣ 2 * (a * b) + 2 * a := ⟨2 * a, by ring⟩
      have da1 : a + 1 ∣ 2 * (a * b) + 2 * b := ⟨2 * b, by ring⟩
      have sa : a.primeFactors ⊆ P := smooth_of_dvd da (by omega) sm
      have sb : b.primeFactors ⊆ P := smooth_of_dvd db (by omega) sm
      have sb1 : (b + 1).primeFactors ⊆ P := smooth_of_dvd db1 (by omega) s1
      have sa1 : (a + 1).primeFactors ⊆ P := smooth_of_dvd da1 (by omega) s2
      rcases core hP (by omega) (by omega) (by omega) sa sa1 sb sb1 with
        ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩
      · omega
      · omega
      · omega
    · exfalso
      have h4 : 2 * a * e = 2 * (a * e) := by ring
      have hmae : m = a * e := by omega
      subst hmae
      have de2 : e + 2 ∣ a * e + 2 * a := ⟨a, by ring⟩
      have da1 : a + 1 ∣ a * e + e := ⟨e, by ring⟩
      have sa : a.primeFactors ⊆ P := smooth_of_dvd (dvd_mul_right a e) (by omega) sm
      have se : e.primeFactors ⊆ P := smooth_of_dvd (dvd_mul_left e a) (by omega) sm
      have se2 : (e + 2).primeFactors ⊆ P := smooth_of_dvd de2 (by omega) s1
      have sa1 : (a + 1).primeFactors ⊆ P := smooth_of_dvd da1 (by omega) s2
      have m2 : 2 ∈ P := case2_up_aux2 (by omega) sa sa1
      exact no_coprime_pair hP m2 (by omega) (by omega) (by omega) (by omega) se se2
        (case2_up_aux1 he2)
  · rcases Nat.mod_two_eq_zero_or_one e with he2 | he2
    · exfalso
      obtain ⟨b, rfl⟩ : ∃ b, e = 2 * b := ⟨e / 2, by omega⟩
      have h4 : d * (2 * b) = 2 * (d * b) := by ring
      have hmdb : m = d * b := by omega
      subst hmdb
      have db1 : b + 1 ∣ d * b + d := ⟨d, by ring⟩
      have dd2 : d + 2 ∣ d * b + 2 * b := ⟨b, by ring⟩
      have sd : d.primeFactors ⊆ P := smooth_of_dvd (dvd_mul_right d b) (by omega) sm
      have sb : b.primeFactors ⊆ P := smooth_of_dvd (dvd_mul_left b d) (by omega) sm
      have sb1 : (b + 1).primeFactors ⊆ P := smooth_of_dvd db1 (by omega) s1
      have sd2 : (d + 2).primeFactors ⊆ P := smooth_of_dvd dd2 (by omega) s2
      have m2 : 2 ∈ P := case2_up_aux2 (by omega) sb sb1
      exact no_coprime_pair hP m2 (by omega) (by omega) (by omega) (by omega) sd sd2
        (case2_up_aux1 hd2)
    · exfalso
      obtain ⟨a, rfl⟩ : ∃ a, d = 2 * a + 1 := ⟨d / 2, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, e = 2 * b + 1 := ⟨e / 2, by omega⟩
      have h4 : (2 * a + 1) * (2 * b + 1) = 2 * (2 * (a * b) + a + b) + 1 := by ring
      omega

lemma case2_down_aux1 {k : ℕ} (hk : ¬ 2 ∣ k) : Nat.Coprime (k + 2) k :=
  Nat.coprime_self_add_left.mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hk)

lemma case2_down_aux2 {P : Finset ℕ} (hP : P.card = 2) {k : ℕ} (m2 : 2 ∈ P) (hk : 1 < k)
    (hodd : ¬ 2 ∣ k) (s1 : (k + 2).primeFactors ⊆ P) (s2 : k.primeFactors ⊆ P) : False :=
  no_coprime_pair hP m2 (by omega) hk (by omega) hodd s1 s2 (case2_down_aux1 hodd)

lemma case2_down {P : Finset ℕ} (hP : P.card = 2) {m d e : ℕ} (hm : 8 + e ≤ m) (hd : 0 < d)
    (hde : d < e) (he : e < 2 * d) (hprod : d * e = 2 * m) (sm : m.primeFactors ⊆ P)
    (s1 : (m - d).primeFactors ⊆ P) (s2 : (m - e).primeFactors ⊆ P) : d = 6 ∧ e = 8 := by
  have hm0 : m ≠ 0 := by omega
  have hmd0 : m - d ≠ 0 := by omega
  have hme0 : m - e ≠ 0 := by omega
  rcases Nat.even_or_odd d with ⟨a, ha⟩ | ⟨a, ha⟩
  · rcases Nat.even_or_odd e with ⟨b, hb⟩ | ⟨b, hb⟩
    · subst ha
      subst hb
      have h4 : (a + a) * (b + b) = 2 * (2 * (a * b)) := by ring
      have hmab : m = 2 * (a * b) := by omega
      obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
      have hx2 : 2 ≤ x := by
        by_contra hc
        rcases Nat.eq_zero_or_pos x with hx0 | hxpos
        · subst hx0
          omega
        · have hx1 : x = 1 := by omega
          have hy2 : y = 2 := by omega
          subst hx1
          subst hy2
          omega
      have i1 : 2 * ((x + 1) * (y + 1)) = y * (2 * (x + 1)) + (x + 1 + (x + 1)) := by ring
      have i2 : 2 * ((x + 1) * (y + 1)) = x * (2 * (y + 1)) + (y + 1 + (y + 1)) := by ring
      have hmd : m - (x + 1 + (x + 1)) = y * (2 * (x + 1)) := by omega
      have hme : m - (y + 1 + (y + 1)) = x * (2 * (y + 1)) := by omega
      have d1 : x + 1 ∣ m := ⟨2 * (y + 1), hmab.trans (by ring)⟩
      have d2 : y + 1 ∣ m := ⟨2 * (x + 1), hmab.trans (by ring)⟩
      have d3 : x ∣ m - (y + 1 + (y + 1)) := ⟨2 * (y + 1), hme⟩
      have d4 : y ∣ m - (x + 1 + (x + 1)) := ⟨2 * (x + 1), hmd⟩
      have sx1 : (x + 1).primeFactors ⊆ P := smooth_of_dvd d1 hm0 sm
      have sy1 : (y + 1).primeFactors ⊆ P := smooth_of_dvd d2 hm0 sm
      have sx : x.primeFactors ⊆ P := smooth_of_dvd d3 hme0 s2
      have sy : y.primeFactors ⊆ P := smooth_of_dvd d4 hmd0 s1
      have hxy : x < y := by omega
      have hy4 : y < 4 * x + 3 := by omega
      rcases core hP hx2 hxy hy4 sx sx1 sy sy1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by omega, by omega⟩
      · exfalso
        omega
      · exfalso
        omega
    · subst ha
      have h4 : (a + a) * e = 2 * (a * e) := by ring
      have hmab : m = a * e := by omega
      have ha2 : 2 ≤ a := by
        by_contra hc
        have ha1 : a = 1 := by omega
        subst ha1
        omega
      obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
      obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
      have i1 : (x + 1) * (k + 2) = k * (x + 1) + (x + 1 + (x + 1)) := by ring
      have i2 : (x + 1) * (k + 2) = x * (k + 2) + (k + 2) := by ring
      have hmd : m - (x + 1 + (x + 1)) = k * (x + 1) := by omega
      have hme : m - (k + 2) = x * (k + 2) := by omega
      have d1 : x + 1 ∣ m := ⟨k + 2, hmab⟩
      have d2 : k + 2 ∣ m := ⟨x + 1, hmab.trans (by ring)⟩
      have d3 : x ∣ m - (k + 2) := ⟨k + 2, hme⟩
      have d4 : k ∣ m - (x + 1 + (x + 1)) := ⟨x + 1, hmd⟩
      have sx1 : (x + 1).primeFactors ⊆ P := smooth_of_dvd d1 hm0 sm
      have sk2 : (k + 2).primeFactors ⊆ P := smooth_of_dvd d2 hm0 sm
      have sx : x.primeFactors ⊆ P := smooth_of_dvd d3 hme0 s2
      have sk : k.primeFactors ⊆ P := smooth_of_dvd d4 hmd0 s1
      have m2 : 2 ∈ P := by
        rcases Nat.even_or_odd x with ⟨t, ht⟩ | ⟨t, ht⟩
        · have h2x : 2 ∣ x := by omega
          have hx0 : x ≠ 0 := by omega
          exact mem_of_prime_dvd Nat.prime_two h2x hx0 sx
        · have h2x : 2 ∣ x + 1 := by omega
          have hx0 : x + 1 ≠ 0 := by omega
          exact mem_of_prime_dvd Nat.prime_two h2x hx0 sx1
      have hk1 : 1 < k := by omega
      have hodd : ¬ 2 ∣ k := by omega
      exact (case2_down_aux2 hP m2 hk1 hodd sk2 sk).elim
  · rcases Nat.even_or_odd e with ⟨b, hb⟩ | ⟨b, hb⟩
    · subst hb
      have h4 : d * (b + b) = 2 * (d * b) := by ring
      have hmab : m = d * b := by omega
      have hd5 : 5 ≤ d := by
        by_contra hc
        have hd3 : d = 3 := by omega
        have hb2 : b = 2 := by omega
        subst hd3
        subst hb2
        omega
      obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
      have i1 : (k + 2) * (y + 1) = y * (k + 2) + (k + 2) := by ring
      have i2 : (k + 2) * (y + 1) = k * (y + 1) + (y + 1 + (y + 1)) := by ring
      have hmd : m - (k + 2) = y * (k + 2) := by omega
      have hme : m - (y + 1 + (y + 1)) = k * (y + 1) := by omega
      have d1 : k + 2 ∣ m := ⟨y + 1, hmab⟩
      have d2 : y + 1 ∣ m := ⟨k + 2, hmab.trans (by ring)⟩
      have d3 : k ∣ m - (y + 1 + (y + 1)) := ⟨y + 1, hme⟩
      have d4 : y ∣ m - (k + 2) := ⟨k + 2, hmd⟩
      have sk2 : (k + 2).primeFactors ⊆ P := smooth_of_dvd d1 hm0 sm
      have sy1 : (y + 1).primeFactors ⊆ P := smooth_of_dvd d2 hm0 sm
      have sk : k.primeFactors ⊆ P := smooth_of_dvd d3 hme0 s2
      have sy : y.primeFactors ⊆ P := smooth_of_dvd d4 hmd0 s1
      have m2 : 2 ∈ P := by
        rcases Nat.even_or_odd y with ⟨t, ht⟩ | ⟨t, ht⟩
        · have h2y : 2 ∣ y := by omega
          have hy0 : y ≠ 0 := by omega
          exact mem_of_prime_dvd Nat.prime_two h2y hy0 sy
        · have h2y : 2 ∣ y + 1 := by omega
          have hy0 : y + 1 ≠ 0 := by omega
          exact mem_of_prime_dvd Nat.prime_two h2y hy0 sy1
      have hk1 : 1 < k := by omega
      have hodd : ¬ 2 ∣ k := by omega
      exact (case2_down_aux2 hP m2 hk1 hodd sk2 sk).elim
    · exfalso
      subst ha
      subst hb
      have h4 : (2 * a + 1) * (2 * b + 1) = 2 * (2 * (a * b) + a + b) + 1 := by ring
      omega

lemma case3_up_aux1 {P : Finset ℕ} (hP : P.card = 2) {m a b : ℕ} (hm0 : m ≠ 0)
    (hde : 3 * a < 3 * b) (he : 3 * (3 * b) < 4 * (3 * a))
    (hprod : 3 * a * (3 * b) = 3 * m) (sm : m.primeFactors ⊆ P)
    (s1 : (m + 3 * a).primeFactors ⊆ P) (s2 : (m + 3 * b).primeFactors ⊆ P) : False := by
  have h9 : 3 * a * (3 * b) = 3 * (3 * (a * b)) := by ring
  have hm3 : m = 3 * (a * b) := by omega
  subst hm3
  have ha2 : 2 ≤ a := by omega
  have hab : a < b := by omega
  have hb4 : b < 4 * a + 3 := by omega
  have sa : a.primeFactors ⊆ P :=
    smooth_of_dvd (⟨3 * b, by ring⟩ : a ∣ 3 * (a * b)) hm0 sm
  have sb : b.primeFactors ⊆ P :=
    smooth_of_dvd (⟨3 * a, by ring⟩ : b ∣ 3 * (a * b)) hm0 sm
  have sb1 : (b + 1).primeFactors ⊆ P :=
    smooth_of_dvd (⟨3 * a, by ring⟩ : b + 1 ∣ 3 * (a * b) + 3 * a) (by omega) s1
  have sa1 : (a + 1).primeFactors ⊆ P :=
    smooth_of_dvd (⟨3 * b, by ring⟩ : a + 1 ∣ 3 * (a * b) + 3 * b) (by omega) s2
  have hc := core hP ha2 hab hb4 sa sa1 sb sb1
  omega

lemma case3_up_aux2 {P : Finset ℕ} (hP : P.card = 2) {m a e : ℕ} (hm0 : m ≠ 0)
    (hde : 3 * a < e) (he : 3 * e < 4 * (3 * a)) (hprod : 3 * a * e = 3 * m)
    (h3 : ¬ 3 ∣ e) (sm : m.primeFactors ⊆ P)
    (s1 : (m + 3 * a).primeFactors ⊆ P) (s2 : (m + e).primeFactors ⊆ P) : False := by
  have h9 : 3 * a * e = 3 * (a * e) := by ring
  have hm3 : m = a * e := by omega
  subst hm3
  have ha2 : 2 ≤ a := by omega
  have he4 : e < 4 * a := by omega
  have sa : a.primeFactors ⊆ P := smooth_of_dvd (dvd_mul_right a e) hm0 sm
  have se : e.primeFactors ⊆ P := smooth_of_dvd (dvd_mul_left e a) hm0 sm
  have se3 : (e + 3).primeFactors ⊆ P :=
    smooth_of_dvd (⟨a, by ring⟩ : e + 3 ∣ a * e + 3 * a) (by omega) s1
  have sa1 : (a + 1).primeFactors ⊆ P :=
    smooth_of_dvd (⟨e, by ring⟩ : a + 1 ∣ a * e + e) (by omega) s2
  have ca : Nat.Coprime a (a + 1) := by simp
  have ce : Nat.Coprime e (e + 3) := by
    rw [Nat.coprime_self_add_right]
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
  rcases pairs hP (by omega) (by omega) (by omega) (by omega) ca ce sa sa1 se se3 with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases h1 with h | h
    · obtain ⟨u, hu⟩ := h
      have hu1 : 3 < u := by
        by_contra hc
        rw [not_lt] at hc
        have h5 := Nat.mul_le_mul_left a hc
        omega
      have hu4 : 4 ≤ u := by omega
      have h6 := Nat.mul_le_mul_left a hu4
      omega
    · have h5 := Nat.le_of_dvd (by omega) h
      omega
  · rcases h2 with h | h
    · obtain ⟨u, hu⟩ := h
      have hu1 : 2 < u := by
        by_contra hc
        rw [not_lt] at hc
        have h5 := Nat.mul_le_mul_left (a + 1) hc
        omega
      have hu2 : u < 4 := by
        by_contra hc
        rw [not_lt] at hc
        have h5 := Nat.mul_le_mul_left (a + 1) hc
        omega
      have hu3 : u = 3 := by omega
      subst hu3
      omega
    · have h5 := Nat.le_of_dvd (by omega) h
      omega

lemma case3_up_aux3 {P : Finset ℕ} (hP : P.card = 2) {m d b : ℕ} (hm0 : m ≠ 0)
    (hde : d < 3 * b) (he : 3 * (3 * b) < 4 * d) (hprod : d * (3 * b) = 3 * m)
    (h3 : ¬ 3 ∣ d) (sm : m.primeFactors ⊆ P)
    (s1 : (m + d).primeFactors ⊆ P) (s2 : (m + 3 * b).primeFactors ⊆ P) : False := by
  have h9 : d * (3 * b) = 3 * (d * b) := by ring
  have hm3 : m = d * b := by omega
  subst hm3
  have hb2 : 2 ≤ b := by omega
  have hd2 : 2 * b < d := by omega
  have sd : d.primeFactors ⊆ P := smooth_of_dvd (dvd_mul_right d b) hm0 sm
  have sb : b.primeFactors ⊆ P := smooth_of_dvd (dvd_mul_left b d) hm0 sm
  have sb1 : (b + 1).primeFactors ⊆ P :=
    smooth_of_dvd (⟨d, by ring⟩ : b + 1 ∣ d * b + d) (by omega) s1
  have sd3 : (d + 3).primeFactors ⊆ P :=
    smooth_of_dvd (⟨b, by ring⟩ : d + 3 ∣ d * b + 3 * b) (by omega) s2
  have cb : Nat.Coprime b (b + 1) := by simp
  have cd : Nat.Coprime d (d + 3) := by
    rw [Nat.coprime_self_add_right]
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
  rcases pairs hP (by omega) (by omega) (by omega) (by omega) cb cd sb sb1 sd sd3 with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases h1 with h | h
    · obtain ⟨u, hu⟩ := h
      have hu1 : 3 ≤ u := by
        by_contra hc
        rw [not_le] at hc
        have hc2 : u ≤ 2 := by omega
        have h5 := Nat.mul_le_mul_left b hc2
        omega
      have h6 := Nat.mul_le_mul_left b hu1
      omega
    · have h5 := Nat.le_of_dvd (by omega) h
      omega
  · rcases h2 with h | h
    · obtain ⟨u, hu⟩ := h
      have hu1 : 1 < u := by
        by_contra hc
        rw [not_lt] at hc
        have h5 := Nat.mul_le_mul_left (b + 1) hc
        omega
      have hu2 : u < 3 := by
        by_contra hc
        rw [not_lt] at hc
        have h5 := Nat.mul_le_mul_left (b + 1) hc
        omega
      have hu3 : u = 2 := by omega
      subst hu3
      have hd4 : d = 2 * b + 2 := by omega
      have hb7 : b ≤ 7 := by omega
      rcases h1 with h | h
      · interval_cases b <;> omega
      · have h5 := Nat.le_of_dvd (by omega) h
        omega
    · have h5 := Nat.le_of_dvd (by omega) h
      omega

lemma case3_up {P : Finset ℕ} (hP : P.card = 2) {m d e : ℕ} (hm : 8 ≤ m) (hd : 0 < d)
    (hde : d < e) (he : 3 * e < 4 * d) (hprod : d * e = 3 * m) (sm : m.primeFactors ⊆ P)
    (s1 : (m + d).primeFactors ⊆ P) (s2 : (m + e).primeFactors ⊆ P) : False := by
  have hm0 : m ≠ 0 := by omega
  have h3 : 3 ∣ d * e := ⟨m, hprod⟩
  by_cases hd3 : 3 ∣ d
  · obtain ⟨a, rfl⟩ := hd3
    by_cases he3 : 3 ∣ e
    · obtain ⟨b, rfl⟩ := he3
      exact case3_up_aux1 hP hm0 hde he hprod sm s1 s2
    · exact case3_up_aux2 hP hm0 hde he hprod he3 sm s1 s2
  · have he3 : 3 ∣ e := by
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
      · exact absurd h hd3
      · exact h
    obtain ⟨b, rfl⟩ := he3
    exact case3_up_aux3 hP hm0 hde he hprod hd3 sm s1 s2

lemma case3_down_aux1 {P : Finset ℕ} (hP : P.card = 2) {m a b : ℕ} (hm : 8 + 3 * b ≤ m)
    (hab : a < b) (he : 3 * b < 4 * a) (hprod : m = 3 * (a * b)) (sm : m.primeFactors ⊆ P)
    (s1 : (m - 3 * a).primeFactors ⊆ P) (s2 : (m - 3 * b).primeFactors ⊆ P) : False := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
  have hm0 : m ≠ 0 := by omega
  have e1 : m - 3 * (x + 1) = y * (3 * (x + 1)) :=
    Nat.sub_eq_of_eq_add (by rw [hprod]; ring)
  have e2 : m - 3 * (y + 1) = x * (3 * (y + 1)) :=
    Nat.sub_eq_of_eq_add (by rw [hprod]; ring)
  have dx1 : x + 1 ∣ m := ⟨3 * (y + 1), by rw [hprod]; ring⟩
  have dy1 : y + 1 ∣ m := ⟨3 * (x + 1), by rw [hprod]; ring⟩
  have dy : y ∣ m - 3 * (x + 1) := ⟨3 * (x + 1), e1⟩
  have dx : x ∣ m - 3 * (y + 1) := ⟨3 * (y + 1), e2⟩
  have sx1 : (x + 1).primeFactors ⊆ P := smooth_of_dvd dx1 hm0 sm
  have sy1 : (y + 1).primeFactors ⊆ P := smooth_of_dvd dy1 hm0 sm
  have sy : y.primeFactors ⊆ P := smooth_of_dvd dy (by omega) s1
  have sx : x.primeFactors ⊆ P := smooth_of_dvd dx (by omega) s2
  rcases core hP (by omega) (by omega) (by omega) sx sx1 sy sy1 with
    ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega

lemma case3_down_aux2 {P : Finset ℕ} (hP : P.card = 2) {m a e : ℕ} (hm : 8 + e ≤ m)
    (hde : 3 * a < e) (he : e < 4 * a) (hprod : m = a * e) (h3 : ¬ 3 ∣ e)
    (sm : m.primeFactors ⊆ P)
    (s1 : (m - 3 * a).primeFactors ⊆ P) (s2 : (m - e).primeFactors ⊆ P) : False := by
  have ha3 : 3 ≤ a := by
    by_contra hc
    have ha2 : a = 2 := by omega
    subst ha2
    have he7 : e = 7 := by omega
    subst he7
    omega
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 3 := ⟨e - 3, by omega⟩
  have hm0 : m ≠ 0 := by omega
  have e1 : m - 3 * (x + 1) = f * (x + 1) :=
    Nat.sub_eq_of_eq_add (by rw [hprod]; ring)
  have e2 : m - (f + 3) = x * (f + 3) :=
    Nat.sub_eq_of_eq_add (by rw [hprod]; ring)
  have dx1 : x + 1 ∣ m := ⟨f + 3, hprod⟩
  have df3 : f + 3 ∣ m := ⟨x + 1, by rw [hprod]; ring⟩
  have dx : x ∣ m - (f + 3) := ⟨f + 3, e2⟩
  have df : f ∣ m - 3 * (x + 1) := ⟨x + 1, e1⟩
  have sx1 : (x + 1).primeFactors ⊆ P := smooth_of_dvd dx1 hm0 sm
  have sf3 : (f + 3).primeFactors ⊆ P := smooth_of_dvd df3 hm0 sm
  have sx : x.primeFactors ⊆ P := smooth_of_dvd dx (by omega) s2
  have sf : f.primeFactors ⊆ P := smooth_of_dvd df (by omega) s1
  have cx : Nat.Coprime x (x + 1) := by simp
  have hf3 : ¬ 3 ∣ f := by omega
  have cf0 : Nat.Coprime 3 f := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hf3
  have cf : Nat.Coprime f (f + 3) := Nat.coprime_self_add_right.mpr cf0.symm
  rcases pairs hP (by omega) (by omega) (by omega) (by omega) cx cf sx sx1 sf sf3 with
    ⟨_, h2⟩ | ⟨_, h2⟩
  · rcases h2 with h | h
    · obtain ⟨u, hu⟩ := h
      rcases Nat.lt_or_ge u 4 with h5 | h5
      · have h6 := Nat.mul_le_mul_left (x + 1) (show u ≤ 3 by omega)
        omega
      · have h6 := Nat.mul_le_mul_left (x + 1) h5
        omega
    · have h5 := Nat.le_of_dvd (by omega) h
      omega
  · rcases h2 with h | h
    · obtain ⟨u, hu⟩ := h
      rcases Nat.lt_or_ge u 3 with h5 | h5
      · have h6 := Nat.mul_le_mul_left (x + 1) (show u ≤ 2 by omega)
        omega
      · rcases Nat.lt_or_ge u 4 with h7 | h7
        · have hu3 : u = 3 := by omega
          subst hu3
          omega
        · have h6 := Nat.mul_le_mul_left (x + 1) h7
          omega
    · have h5 := Nat.le_of_dvd (by omega) h
      omega

lemma case3_down_aux3 {P : Finset ℕ} (hP : P.card = 2) {m d b : ℕ} (hm : 8 + 3 * b ≤ m)
    (hde : d < 3 * b) (he : 9 * b < 4 * d) (hprod : m = d * b) (h3 : ¬ 3 ∣ d)
    (sm : m.primeFactors ⊆ P)
    (s1 : (m - d).primeFactors ⊆ P) (s2 : (m - 3 * b).primeFactors ⊆ P) : False := by
  have hb3 : 3 ≤ b := by
    by_contra hc
    have hb2 : b = 2 := by omega
    subst hb2
    have hd5 : d = 5 := by omega
    subst hd5
    omega
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, d = g + 3 := ⟨d - 3, by omega⟩
  have hm0 : m ≠ 0 := by omega
  have e1 : m - (g + 3) = y * (g + 3) :=
    Nat.sub_eq_of_eq_add (by rw [hprod]; ring)
  have e2 : m - 3 * (y + 1) = g * (y + 1) :=
    Nat.sub_eq_of_eq_add (by rw [hprod]; ring)
  have dg3 : g + 3 ∣ m := ⟨y + 1, hprod⟩
  have dy1 : y + 1 ∣ m := ⟨g + 3, by rw [hprod]; ring⟩
  have dy : y ∣ m - (g + 3) := ⟨g + 3, e1⟩
  have dg : g ∣ m - 3 * (y + 1) := ⟨y + 1, e2⟩
  have sg3 : (g + 3).primeFactors ⊆ P := smooth_of_dvd dg3 hm0 sm
  have sy1 : (y + 1).primeFactors ⊆ P := smooth_of_dvd dy1 hm0 sm
  have sy : y.primeFactors ⊆ P := smooth_of_dvd dy (by omega) s1
  have sg : g.primeFactors ⊆ P := smooth_of_dvd dg (by omega) s2
  have cy : Nat.Coprime y (y + 1) := by simp
  have hg3 : ¬ 3 ∣ g := by omega
  have cg0 : Nat.Coprime 3 g := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hg3
  have cg : Nat.Coprime g (g + 3) := Nat.coprime_self_add_right.mpr cg0.symm
  rcases pairs hP (by omega) (by omega) (by omega) (by omega) cy cg sy sy1 sg sg3 with
    ⟨_, h2⟩ | ⟨h1, h2⟩
  · rcases h2 with h | h
    · obtain ⟨u, hu⟩ := h
      rcases Nat.lt_or_ge u 3 with h5 | h5
      · have h6 := Nat.mul_le_mul_left (y + 1) (show u ≤ 2 by omega)
        omega
      · have h6 := Nat.mul_le_mul_left (y + 1) h5
        omega
    · have h5 := Nat.le_of_dvd (by omega) h
      omega
  · have h8 : y ∣ g + 3 := by
      rcases h1 with h | h
      · exact h
      · exfalso
        have h5 := Nat.le_of_dvd (by omega) h
        omega
    rcases h2 with h | h
    · obtain ⟨u, hu⟩ := h
      rcases Nat.lt_or_ge u 2 with h5 | h5
      · have h6 := Nat.mul_le_mul_left (y + 1) (show u ≤ 1 by omega)
        omega
      · rcases Nat.lt_or_ge u 3 with h7 | h7
        · have hu2 : u = 2 := by omega
          subst hu2
          have hy2 : 2 ≤ y := by omega
          have hy10 : y ≤ 10 := by omega
          interval_cases y <;> omega
        · have h6 := Nat.mul_le_mul_left (y + 1) h7
          omega
    · have h5 := Nat.le_of_dvd (by omega) h
      omega

lemma case3_down {P : Finset ℕ} (hP : P.card = 2) {m d e : ℕ} (hm : 8 + e ≤ m) (hd : 0 < d)
    (hde : d < e) (he : 3 * e < 4 * d) (hprod : d * e = 3 * m) (sm : m.primeFactors ⊆ P)
    (s1 : (m - d).primeFactors ⊆ P) (s2 : (m - e).primeFactors ⊆ P) : False := by
  have h3 : 3 ∣ d * e := ⟨m, hprod⟩
  by_cases hd3 : 3 ∣ d
  · obtain ⟨a, rfl⟩ := hd3
    by_cases he3 : 3 ∣ e
    · obtain ⟨b, rfl⟩ := he3
      have h1 : 3 * a * (3 * b) = 9 * (a * b) := by ring
      exact case3_down_aux1 hP hm (by omega) (by omega) (by omega) sm s1 s2
    · have h1 : 3 * a * e = 3 * (a * e) := by ring
      exact case3_down_aux2 hP hm (by omega) (by omega) (by omega) he3 sm s1 s2
  · have he3 : 3 ∣ e := by
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
      · exact absurd h hd3
      · exact h
    obtain ⟨b, rfl⟩ := he3
    have h1 : d * (3 * b) = 3 * (d * b) := by ring
    exact case3_down_aux3 hP hm (by omega) (by omega) (by omega) hd3 sm s1 s2

end OMAGrimmAux

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1.H2 := by
  intro n k m d e hn hk1 hk2 hcomp hnm hmk hd hde hek hprod P hP sm hbad
  have hee : e * e < 4 * m := by
    have h1 : e * e < k * k := Nat.mul_self_lt_mul_self hek
    have h2 : k ^ 2 = k * k := sq k
    omega
  rcases hprod with h1 | h2 | h3
  · have he : e < 4 * d := by
      by_contra hc
      rw [not_lt] at hc
      have h5 : 4 * d * e ≤ e * e := Nat.mul_le_mul_right e hc
      nlinarith
    rcases hbad with ⟨hup, s1, s2⟩ | ⟨hdn, s1, s2⟩
    · obtain ⟨rfl, rfl⟩ := OMAGrimmAux.case1_up hP (by omega) hd hde he h1 sm s1 s2
      exact OMAGrimmAux.window_prime hcomp (p := 29) (by norm_num) (by omega) (by omega)
    · rcases OMAGrimmAux.case1_down hP (by omega) hd hde he h1 sm s1 s2 with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact OMAGrimmAux.window_prime hcomp (p := 11) (by norm_num) (by omega) (by omega)
      · have h9 : 10 ≤ k := by omega
        nlinarith
      · exact OMAGrimmAux.window_prime hcomp (p := 29) (by norm_num) (by omega) (by omega)
  · have he : e < 2 * d := by
      by_contra hc
      rw [not_lt] at hc
      have h5 : 2 * d * e ≤ e * e := Nat.mul_le_mul_right e hc
      nlinarith
    rcases hbad with ⟨hup, s1, s2⟩ | ⟨hdn, s1, s2⟩
    · obtain ⟨rfl, rfl⟩ := OMAGrimmAux.case2_up hP (by omega) hd hde he h2 sm s1 s2
      exact OMAGrimmAux.window_prime hcomp (p := 13) (by norm_num) (by omega) (by omega)
    · obtain ⟨rfl, rfl⟩ := OMAGrimmAux.case2_down hP (by omega) hd hde he h2 sm s1 s2
      exact OMAGrimmAux.window_prime hcomp (p := 17) (by norm_num) (by omega) (by omega)
  · have he : 3 * e < 4 * d := by
      by_contra hc
      rw [not_lt] at hc
      have h5 : 4 * d * e ≤ 3 * e * e := Nat.mul_le_mul_right e hc
      nlinarith
    rcases hbad with ⟨hup, s1, s2⟩ | ⟨hdn, s1, s2⟩
    · exact OMAGrimmAux.case3_up hP (by omega) hd hde he h3 sm s1 s2
    · exact OMAGrimmAux.case3_down hP (by omega) hd hde he h3 sm s1 s2
