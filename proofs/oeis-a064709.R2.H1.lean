import OMAReductions.R_oeis_a064709_R2

/-!
For the two orientations in Property 10 of Eggleton and MacDougall,
a square center forces one of its square-root neighbors to be a power
of seven. A cube center forces a power of five. Congruences for these
powers and for powers of thirteen leave just two classes.
-/
namespace TwoFactors

private theorem period {x m t : ℕ} (ht : x^t ≡ 1 [MOD m]) (k : ℕ) :
    x^k ≡ x^(k%t) [MOD m] := by
  calc
    x^k = (x^t)^(k/t) * x^(k%t) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≡ _ [MOD m] := by simpa using (ht.pow (k/t)).mul_right (x^(k%t))

private theorem smooth {x y : ℕ} (p : ℕ) (hp : p.Prime) (h : p ∣ 2^x * 3^y) :
    p = 2 ∨ p = 3 := by
  rcases hp.dvd_mul.mp h with u | u
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow u))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow u))

private theorem smooth_large {x y z : ℕ} (he : z = 2^x * 3^y)
    {t : ℕ} (hz : 2^t * 3 < z) : 2^(t+1) ∣ z ∨ 9 ∣ z := by
  subst z
  by_cases h : t < x
  · exact Or.inl (dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _)
  by_cases k : 2 ≤ y
  · exact Or.inr (dvd_mul_of_dvd_right (pow_dvd_pow 3 k) _)
  have he' : 2^x * 3^y ≤ 2^t * 3^1 := by gcongr <;> omega
  simp at he'
  omega

private theorem force_power {u v n p : ℕ} (hn : n = u*v) (hc : n.primeFactors.card = 2)
    (hu : 0 < u) (hv : 1 < v) (hp : p.Prime) (hd : p ∣ u)
    (cop : ∀ q : ℕ, q.Prime → q ∣ u → q ∣ v → False) : ∃ k : ℕ, u = p^k := by
  have hn0 : n ≠ 0 := by rw [hn]; positivity
  obtain ⟨r, hr, hrv⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
  have hpr : p ≠ r := fun e => cop r hr (e ▸ hd) hrv
  have hsub : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    rcases (show q = p ∨ q = r by simpa using hq) with rfl | rfl
    · exact hp.mem_primeFactors (hn ▸ dvd_mul_of_dvd_left hd v) hn0
    · exact hr.mem_primeFactors (hn ▸ dvd_mul_of_dvd_right hrv u) hn0
  have eq := Finset.eq_of_subset_of_card_le hsub (by simp [hc,hpr])
  refine ⟨u.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd hu.ne' ?_⟩
  intro q hq hdq
  have hmem := hq.mem_primeFactors (show q ∣ n by rw [hn]; exact dvd_mul_of_dvd_left hdq v) hn0
  rw [← eq] at hmem
  rcases (show q = p ∨ q = r by simpa using hmem) with h | rfl
  · exact h
  · exact (cop q hq hdq hrv).elim

private theorem excludeSeven {x y z : ℕ} (he : z = 2^x * 3^y)
    (h3 : 3 ∣ z) (hz : 48 < z) (k : ℕ) (h : z+1 = 7^k ∨ z = 7^k+1) : False := by
  have h5 : ¬5 ∣ z := by
    intro hh
    rw [he] at hh
    have := smooth 5 (by decide) hh
    omega
  have h19 : ¬19 ∣ z := by
    intro hh
    rw [he] at hh
    have := smooth 19 (by decide) hh
    omega
  have hl := smooth_large he (t:=4) hz
  have hr := period (show 7^12 ≡ 1 [MOD 27360] by decide) k
  have aux : ∀ i : Fin 12,
      7^i.val % 3 = 1 ∧ ((7^i.val % 32 = 1 ∨ 7^i.val % 9 = 1) →
        7^i.val % 5 = 1 ∨ 7^i.val % 19 = 1) := by decide +kernel
  have hi := aux ⟨k%12, by omega⟩
  dsimp only at hi
  unfold Nat.ModEq at hr
  norm_num at hl
  omega

private theorem excludeFive {x y z : ℕ} (he : z = 2^x * 3^y)
    (hz : 6 < z) (k : ℕ) (h : z = 5^k+1) : False := by
  have h7 : ¬7 ∣ z := by
    intro hh
    rw [he] at hh
    have := smooth 7 (by decide) hh
    omega
  have hl := smooth_large he (t:=1) hz
  have hr := period (show 5^6 ≡ 1 [MOD 252] by decide) k
  have aux : ∀ i : Fin 6, 5^i.val % 4 ≠ 3 ∧ (5^i.val % 9 = 8 → 5^i.val % 7 = 6) := by
    decide +kernel
  have hi := aux ⟨k%6, by omega⟩
  dsimp only at hi
  unfold Nat.ModEq at hr
  norm_num at hl
  omega

private theorem excludeThirteen {x y z : ℕ} (he : z = 2^x * 3^y)
    (h9 : 9 ∣ z) (k : ℕ) (h : z+1 = 13^k ∨ z = 13^k+1) : False := by
  have h61 : ¬61 ∣ z := by
    intro hh
    rw [he] at hh
    have := smooth 61 (by decide) hh
    omega
  have hr := period (show 13^3 ≡ 1 [MOD 549] by decide) k
  have aux : ∀ i : Fin 3, 13^i.val % 9 ≠ 8 ∧ (13^i.val % 9 = 1 → 13^i.val % 61 = 1) := by
    decide +kernel
  have hi := aux ⟨k%3, by omega⟩
  dsimp only at hi
  unfold Nat.ModEq at hr
  omega

private theorem noSquare {x y n : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hn : n = (2^x * 3^y)^2) (hl : 2304 < n)
    (hc : (n-1).primeFactors.card = 2) (h7 : n%7 = 1) : False := by
  let z := 2^x * 3^y
  change n = z^2 at hn
  have hz : 48 < z := by
    by_contra! h
    have e : z^2 ≤ 48^2 := by gcongr
    omega
  have h3 : 3 ∣ z := dvd_mul_of_dvd_right (dvd_pow_self _ hy.ne') _
  have h2 : 2 ∣ z := dvd_mul_of_dvd_left (dvd_pow_self _ hx.ne') _
  have he : n-1 = (z-1)*(z+1) := by
    rw [hn, Nat.sub_mul, one_mul]
    ring_nf
    omega
  have cop : ∀ q : ℕ, q.Prime → q ∣ z-1 → q ∣ z+1 → False := by
    intro q hq h1 h2'
    have h := Nat.dvd_sub h2' h1
    rw [show z+1-(z-1) = 2 by omega] at h
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
    subst q
    omega
  have hd : 7 ∣ (z-1)*(z+1) := by rw [← he]; omega
  have hp : Nat.Prime 7 := by decide
  rcases hp.dvd_mul.mp hd with d | d
  · obtain ⟨k,hk⟩ := force_power he hc (by omega) (by omega) hp d cop
    exact excludeSeven (x:=x) (y:=y) rfl h3 hz k (.inr (by omega))
  · rw [mul_comm] at he
    obtain ⟨k,hk⟩ := force_power he hc (by omega) (by omega) hp d
      (fun q hq h1 h2' => cop q hq h2' h1)
    exact excludeSeven (x:=x) (y:=y) rfl h3 hz k (.inl hk)

private theorem noCube {x y n : ℕ} (hy : 0 < y)
    (hn : n = (2^x * 3^y)^3) (hl : 2304 < n)
    (hc : (n-1).primeFactors.card = 2) (h5 : n%5 = 1) : False := by
  let z := 2^x * 3^y
  change n = z^3 at hn
  have hz : 6 < z := by
    by_contra! h
    have e : z^3 ≤ 6^3 := by gcongr
    omega
  have h3 : 3 ∣ z := dvd_mul_of_dvd_right (dvd_pow_self _ hy.ne') _
  have he : n-1 = (z-1)*(z^2+z+1) := by
    rw [hn, Nat.sub_mul, one_mul]
    ring_nf
    omega
  have cop : ∀ q : ℕ, q.Prime → q ∣ z-1 → q ∣ z^2+z+1 → False := by
    intro q hq h1 h2
    have h := (Nat.modEq_zero_iff_dvd.mpr h1).add_right 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ z), zero_add] at h
    have h' := ((h.pow 2).add h).add_right 1
    have hq3 : q ∣ 3 :=
      Nat.modEq_zero_iff_dvd.mp (h'.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2))
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
    subst q
    omega
  have hd : 5 ∣ z-1 := by
    have hz5 : z^3 % 5 = 1 := hn ▸ h5
    rw [Nat.pow_mod] at hz5
    have aux : ∀ i : Fin 5, i.val^3 % 5 = 1 → i.val = 1 := by decide
    have hz1 : z%5 = 1 := aux ⟨z%5,by omega⟩ hz5
    omega
  obtain ⟨k,hk⟩ := force_power he hc (by omega) (by omega) (by decide : Nat.Prime 5) hd cop
  exact excludeFive (x:=x) (y:=y) rfl hz k (by omega)

private theorem noThirteen {a b n : ℕ} (ha : 5 ≤ a) (hb : 5 ≤ b)
    (hn : n = 2^a * 3^b) (hl : 2304 < n)
    (hminus : (n-2).primeFactors.card = 2) (hplus : (n+2).primeFactors.card = 2)
    (h13 : n%13 = 2 ∨ n%13 = 11) : False := by
  let z := 2^(a-1)*3^b
  have he : n = z*2 := by
    unfold z
    rw [hn, mul_right_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have h2 : 2 ∣ z := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : a-1 ≠ 0)) _
  have h9 : 9 ∣ z := dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega : 2 ≤ b)) _
  have cop : ∀ u : ℕ, ¬ 2 ∣ u → ∀ q : ℕ, q.Prime → q ∣ u → q ∣ 2 → False := by
    intro u hu q hq h1 h2'
    exact hu (((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2') ▸ h1)
  have hp : Nat.Prime 13 := by decide
  rcases h13 with h | h
  · obtain ⟨k,hk⟩ := force_power (show n-2 = (z-1)*2 by omega) hminus (by omega)
      (by decide) hp (by omega) (cop _ (by omega))
    exact excludeThirteen (x:=a-1) (y:=b) rfl h9 k (.inr (by omega))
  · obtain ⟨k,hk⟩ := force_power (show n+2 = (z+1)*2 by omega) hplus (by omega)
      (by decide) hp (by omega) (cop _ (by omega))
    exact excludeThirteen (x:=a-1) (y:=b) rfl h9 k (.inl hk)

set_option maxHeartbeats 800000 in
private theorem table (i j : Fin 12) :
    let n := 2^i.val * 3^j.val
    ((n%5 = 1 ∧ n%7 = 6) ∨ (n%5 = 4 ∧ n%7 = 1)) →
    (i.val % 2 = 0 ∧ j.val % 2 = 0 ∧ n%7 = 1) ∨
    (i.val % 3 = 0 ∧ j.val % 3 = 0 ∧ n%5 = 1) ∨
    (5 ≤ i.val ∧ 5 ≤ j.val ∧ (n%13 = 2 ∨ n%13 = 11)) ∨
    (n%5 = 1 ∧ i.val = j.val ∧ (i.val = 1 ∨ i.val = 7)) := by
  revert i j
  decide +kernel

private theorem as_power {k a b : ℕ} (h : a%k = 0) (h' : b%k = 0) :
    2^a * 3^b = (2^(a/k) * 3^(b/k))^k := by
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h),
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h')]

end TwoFactors

open TwoFactors

theorem OMA.solution : OMA.R_oeis_a064709_R2.H1 := by
  intro a b ha hb n hn hl hc hm hp hor
  let i : Fin 12 := ⟨a%12,by omega⟩
  let j : Fin 12 := ⟨b%12,by omega⟩
  have he : n ≡ 2^i.val * 3^j.val [MOD 455] := by
    rw [hn]
    exact (period (show 2^12 ≡ 1 [MOD 455] by decide) a).mul
      (period (show 3^12 ≡ 1 [MOD 455] by decide) b)
  have ht := table i j
  dsimp only at ht
  change n%455 = _ at he
  rw [← show n%5 = (2^i.val * 3^j.val)%5 by omega,
      ← show n%7 = (2^i.val * 3^j.val)%7 by omega,
      ← show n%13 = (2^i.val * 3^j.val)%13 by omega] at ht
  have hi : i.val = a%12 := rfl
  have hj : j.val = b%12 := rfl
  rcases ht hor with h | h | h | h
  · have hs := as_power (a:=a) (b:=b) (k:=2) (by omega) (by omega)
    exact (noSquare (x:=a/2) (y:=b/2) (by omega) (by omega) (hn.trans hs) hl hc h.2.2).elim
  · have hs := as_power (a:=a) (b:=b) (k:=3) (by omega) (by omega)
    exact (noCube (x:=a/3) (y:=b/3) (by omega) (hn.trans hs) hl hc h.2.2).elim
  · exact (noThirteen (by omega) (by omega) hn hl hm hp h.2.2).elim
  · exact h
