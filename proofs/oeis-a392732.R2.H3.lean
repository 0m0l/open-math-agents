import OMAReductions.R_oeis_a392732_R2

/-!
# A base-independent collision on the full progression

For OEIS A392732, reduction R2 by @balacccpbule-ux. The related proof
in proofs/oeis-a392732.R1.H3.lean (SunDisc) already establishes part (iii)
using large scales. Here we prove the specified Carmichael divisibility
for every t ≥ 1, including N = 8192. The construction uses only three
choices for the sum or gap of the indices.
-/

namespace TriangularPeriod

open ArithmeticFunction

lemma phi_bound (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (p*n).totient + n ≤ p*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hd : p ∣ n
    · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
      obtain ⟨q,rfl⟩ := hd
      have ht : q < p*q := by
        exact lt_mul_of_one_lt_left (by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hn)
          hp.one_lt
      simpa only [Nat.mul_add] using Nat.mul_le_mul_left p (ih q ht)
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      have ha := Nat.mul_le_mul_left (p-1) (Nat.totient_le n)
      rw [Nat.sub_mul p 1 n, one_mul] at ha
      have h0 := Nat.mul_le_mul_right n hp.one_lt.le
      omega

lemma near_top (m : ℕ) (hm : 36 ≤ m) (h : m < m.totient + 6) : m.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < m) hn
  obtain ⟨q,hq⟩ := Nat.minFac_dvd m
  have hq' := phi_bound _ hp q
  rw [← hq] at hq'
  have h5 : q ≤ 5 := by omega
  have hp5 : m.minFac ≤ 5 := by
    have he := Nat.mul_le_mul_left m.minFac h5
    nlinarith
  have := Nat.mul_le_mul hp5 h5
  omega

/-- The last two possible large odd factors would force a prime at
one of the two excluded positions just below 4N. -/
lemma odd_bound (m N d : ℕ) (hn : 8192 ≤ N) (hm : 0 < m) (hl : m < 4*N)
    (h1 : ¬ (4*N-1).Prime) (h5 : ¬ (4*N-5).Prime)
    (hd : Odd d) (hdiv : d ∣ carmichael m) : d+5 ≤ 2*N := by
  have hh := hdiv.trans (carmichael_dvd_totient m)
  have hp := Nat.totient_pos.mpr hm
  have ht := Nat.totient_le m
  have hh' := Nat.le_of_dvd hp hh
  by_cases hm' : m ≤ 2
  · omega
  have hdv : 2*d ∣ m.totient :=
    (Nat.coprime_two_left.mpr hd).mul_dvd_of_dvd_of_dvd
      (Nat.totient_even (by omega : 2 < m)).two_dvd hh
  have hb := Nat.le_of_dvd hp hdv
  by_contra! hx
  obtain ⟨r,hr⟩ := hd
  have hmp := near_top m (by omega) (by omega)
  have eq := Nat.eq_of_dvd_of_lt_two_mul hp.ne' hdv (by omega)
  rw [Nat.totient_prime hmp] at eq
  have : m = 4*N-1 ∨ m = 4*N-5 := by omega
  rcases this with e | e <;> rw [e] at hmp <;> contradiction

lemma car_pos {m : ℕ} (hm : 0 < m) : 0 < carmichael m :=
  Nat.pos_of_dvd_of_pos (carmichael_dvd_totient m) (Nat.totient_pos.mpr hm)

lemma prime_obstruction (N : ℕ)
    (h1 : ¬ (N+1).Prime) (h2 : ¬ (2*N+1).Prime) (h3 : ¬ (3*N+1).Prime)
    (p : ℕ) (hp : p.Prime) (hlt : p < 4*N) : ¬ N ∣ p-1 := by
  intro h
  obtain ⟨a,ha⟩ := h
  have hu : a < 4 := by
    by_contra! ht
    have := Nat.mul_le_mul_left N ht
    omega
  have := hp.two_le
  interval_cases a
  · simp at ha; omega
  · exact h1 ((show p = N+1 by omega) ▸ hp)
  · exact h2 ((show p = 2*N+1 by omega) ▸ hp)
  · exact h3 ((show p = 3*N+1 by omega) ▸ hp)

/-- A full factor 2^k would have to occur at a single prime power. -/
lemma dyadic_bound (m k : ℕ) (hk : 13 ≤ k) (hm : 0 < m) (hl : m < 4*2^k)
    (hpr : ∀ p : ℕ, p.Prime → p < 4*2^k → ¬ 2^k ∣ p-1) :
    ¬ 2^k ∣ carmichael m := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (car_pos hm).ne', not_le,
    carmichael_factorization, Finset.factorization_lcm
      (fun p hp => (car_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)).ne')]
  apply (Finset.sup_lt_iff (show 0 < k by omega)).mpr
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  have hp0 := Nat.dvd_of_mem_primeFactors hp
  have he := h.factorization_pos_of_dvd hm.ne' hp0
  have hv : p ^ m.factorization p < 4 * 2^k :=
    (Nat.le_of_dvd hm (Nat.ordProj_dvd m p)).trans_lt hl
  rw [← not_le, ← Nat.prime_two.pow_dvd_iff_le_factorization
    (car_pos (pow_pos h.pos (m.factorization p))).ne']
  by_cases h2 : p = 2
  · subst p
    have hb : m.factorization 2 < k+2 := by
      by_contra! hh
      have ha := Nat.pow_le_pow_right (by decide : 0 < 2) hh
      rw [pow_add] at ha
      norm_num at ha
      omega
    by_cases e : m.factorization 2 = 2
    · rw [e, carmichael_two_pow_of_le_two (by decide : 2 ≤ 2),
        Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]
      omega
    · rw [carmichael_two_pow_of_ne_two e, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]
      omega
  · rw [carmichael_pow_of_prime_ne_two _ h h2, Nat.totient_prime_pow h he]
    intro hd
    have hc := (Nat.coprime_two_left.mpr (h.odd_of_ne_two h2)).pow k (m.factorization p-1)
    exact hpr p h ((Nat.le_of_dvd hm hp0).trans_lt hl) (hc.dvd_of_dvd_mul_left hd)

/-- Choose the gap x and shifted sum y so that twice the period divides xy.
The lower bound ensures even the smaller exponent is large enough. -/
lemma build_pair (m N x y : ℕ) (hn : 8192 ≤ N) (hm : m < 4*N)
    (hx : 0 < x) (hl : 4*x + N ≤ 4*y) (hu : x+y+1 ≤ 2*N)
    (ho : Odd (x+y)) (hd : 2 * carmichael m ∣ x*y) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ N ∧ m < 2^(i*(i-1)/2) ∧
      carmichael m ∣ j*(j-1)/2 - i*(i-1)/2 := by
  obtain ⟨r, hr⟩ := ho
  let i := (y+1-x)/2
  let j := i+x
  have hij : j+i-1 = y := by dsimp [j,i]; omega
  have hi : N ≤ 8*i := by dsimp [i]; omega
  have hle : j ≤ N := by dsimp [j,i]; omega
  have hij' : i < j := by dsimp [j]; omega
  refine ⟨i, j, by omega, hij', hle, ?_, ?_⟩
  · have hbig := Nat.mul_le_mul_left i (show 64 ≤ i-1 by omega)
    have hpow : i*(i-1)/2 < 2^(i*(i-1)/2) := Nat.lt_two_pow_self
    omega
  · have he : j*(j-1) = i*(i-1) + x*y := by
      rw [← hij]
      zify [show 1 ≤ i by omega, show 1 ≤ j by omega, show 1 ≤ j+i by omega]
      dsimp [j]
      ring
    have hi2 := Nat.div_mul_cancel (Nat.even_mul_pred_self i).two_dvd
    have hj2 := Nat.div_mul_cancel (Nat.even_mul_pred_self j).two_dvd
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
    rwa [show 2*(j*(j-1)/2 - i*(i-1)/2) = x*y by omega]

/-- A small odd part can be the gap. Otherwise it is the shifted sum,
and the size bound leaves only gaps 4 and 8 to consider. -/
lemma split_pair (m k d a : ℕ) (hk : 13 ≤ k) (hm : 0 < m) (hl : m < 4*2^k)
    (hd : Odd d) (he : carmichael m = 2^a * d)
    (ha : a < k) (hb : d+5 ≤ 2*2^k) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 2^k ∧ m < 2^(i*(i-1)/2) ∧
      carmichael m ∣ j*(j-1)/2 - i*(i-1)/2 := by
  have hn : 8192 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hev : 2 ∣ 2^k := dvd_pow_self _ (by omega)
  obtain ⟨r,hr⟩ := hd
  by_cases hs : 2*d ≤ 2^k
  · refine build_pair m (2^k) d (2^k) hn hl (by omega) (by omega) (by omega) ?_ ?_
    · rw [Nat.odd_iff]; omega
    · rw [he, ← mul_assoc, mul_comm d _, mul_comm 2 (2^a), ← pow_succ]
      exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 ha) d
  have ht := (Nat.le_of_dvd (Nat.totient_pos.mpr hm)
    (carmichael_dvd_totient m)).trans (Nat.totient_le m)
  rw [he] at ht
  by_cases h : a ≤ 1
  · refine build_pair m (2^k) 4 d hn hl (by decide) (by omega) (by omega) ?_ ?_
    · rw [Nat.odd_iff]; omega
    · rw [he, ← mul_assoc, mul_comm 2 (2^a), ← pow_succ]
      exact Nat.mul_dvd_mul_right (show 2^(a+1) ∣ 2^2 from pow_dvd_pow _ (by omega)) d
  · have ha2 : a = 2 := by
      by_contra! hne
      have hu := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 3 ≤ a by omega))
      norm_num at hu
      omega
    subst a
    norm_num at ht
    refine build_pair m (2^k) 8 d hn hl (by decide) (by omega) (by omega) ?_ ?_
    · rw [Nat.odd_iff]; omega
    · rw [he, ← mul_assoc]; exact dvd_refl _

lemma composite_of_factor (n q : ℕ) (hl : 1 < q) (hu : q < n) (h : q ∣ n) : ¬ n.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp h with eq | eq <;> omega

lemma collision (m k : ℕ) (hk : 13 ≤ k) (hm : 0 < m) (hl : m < 4*2^k)
    (hr : 2^k % 105 = 2) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 2^k ∧ m < 2^(i*(i-1)/2) ∧
      carmichael m ∣ j*(j-1)/2 - i*(i-1)/2 := by
  have hn : 8192 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  obtain ⟨a,d,hd,he⟩ := Nat.exists_eq_two_pow_mul_odd (car_pos hm).ne'
  refine split_pair m k d a hk hm hl hd he ?_ ?_
  · have hpr := prime_obstruction (2^k)
      (composite_of_factor _ 3 (by decide) (by omega) (by omega))
      (composite_of_factor _ 5 (by decide) (by omega) (by omega))
      (composite_of_factor _ 7 (by decide) (by omega) (by omega))
    by_contra! h
    apply dyadic_bound m k hk hm hl hpr
    rw [he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
  · apply odd_bound m (2^k) d hn hm hl _ _ hd
    · rw [he]; exact dvd_mul_left _ _
    · exact composite_of_factor _ 7 (by decide) (by omega) (by omega)
    · exact composite_of_factor _ 3 (by decide) (by omega) (by omega)

end TriangularPeriod

theorem OMA.solution : OMA.R_oeis_a392732_R2.H3 := by
  intro t m ht hm hl
  have h : 2^(12*t+1) % 105 = 2 := by
    rw [pow_succ, pow_mul]
    change (2^12)^t * 2 ≡ 2 [MOD 105]
    simpa only [one_pow, one_mul] using
      ((show (2:ℕ)^12 ≡ 1 [MOD 105] by decide).pow t).mul_right 2
  apply TriangularPeriod.collision m (12*t+1) (by omega) hm _ h
  rw [show 12*t+3 = (12*t+1)+2 by omega, pow_add] at hl
  exact (by simpa [mul_comm] using hl)

