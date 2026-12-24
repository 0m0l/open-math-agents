import OMAStatements.S_oeis_a181311

open OMA.S_oeis_a181311
open ArithmeticFunction Finset

private abbrev sig := ArithmeticFunction.sigma 1
private def rough (q n : ℕ) : Prop := ∀ p, Nat.Prime p → p ∣ n → q ≤ p
private def geom (p e : ℕ) := ∑ i ∈ Finset.range (e+1), p^i

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem sig_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : sig (p^e) = geom p e :=
  ArithmeticFunction.sigma_one_apply_prime_pow hp

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem geom_le_181311 (p e : ℕ) : geom p e ≤ (p+1)^e := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom, Finset.sum_range_succ]
    change geom p e + p^(e+1) ≤ (p+1)^e * (p+1)
    have h := Nat.pow_le_pow_left (show p ≤ p+1 by omega) e
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left p h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem rough_aux (q : ℕ) (hq : 2 ≤ q) (n : ℕ) (hn : 0 < n)
    (hr : rough q n) : ∃ k, q^k ≤ n ∧ sig n * q^k ≤ n*(q+1)^k := by
  induction n using Nat.recOnPrimePow with
  | zero => omega
  | one => exact ⟨0, by simp⟩
  | prime_pow_mul a p e hp hpa he ih =>
    have ha : 0 < a := by
      by_contra! h
      have : a = 0 := by omega
      simp [this] at hn
    have hqa := hr p hp (dvd_mul_of_dvd_left (dvd_pow_self p he.ne') a)
    have hra : rough q a := fun r hpr hd => hr r hpr (dvd_mul_of_dvd_right hd (p^e))
    obtain ⟨k, hk, hs⟩ := ih ha hra
    have hcop : Nat.Coprime (p^e) a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left _
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sig_pow hp]
    refine ⟨e+k, ?_, ?_⟩
    · rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hqa _) hk
    · have h1 : q*(p+1) ≤ p*(q+1) := by nlinarith
      have h2 := Nat.pow_le_pow_left h1 e
      simp only [mul_pow] at h2
      have h3 : geom p e * q^e ≤ p^e * (q+1)^e := by
        exact (Nat.mul_le_mul_right _ (geom_le_181311 p e)).trans (by simpa [mul_comm] using h2)
      rw [pow_add, pow_add]
      calc
        geom p e * sig a * (q^e * q^k) = (geom p e * q^e) * (sig a * q^k) := by ring
        _ ≤ (p^e * (q+1)^e) * (a*(q+1)^k) := Nat.mul_le_mul h3 hs
        _ = p^e * a * ((q+1)^e * (q+1)^k) := by ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem rough_bound (q B n : ℕ) (hq : 2 ≤ q) (hn : 0 < n)
    (hb : n ≤ B) (hr : rough q n) :
    sig n * q^(Nat.log q B) ≤ B*(q+1)^(Nat.log q B) := by
  obtain ⟨k, hk, hs⟩ := rough_aux q hq n hn hr
  have hkl := Nat.le_log_of_pow_le (by omega : 1 < q) (hk.trans hb)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkl
  rw [hd, pow_add, pow_add]
  calc
    sig n * (q^k * q^d) = (sig n * q^k) * q^d := by ring
    _ ≤ (n*(q+1)^k) * (q+1)^d :=
      Nat.mul_le_mul hs (Nat.pow_le_pow_left (by omega : q ≤ q+1) _)
    _ ≤ B*((q+1)^k * (q+1)^d) := by rw [← mul_assoc]; gcongr

private def cert : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f+1, q, B, S =>
    if S*B*(q+1)^(Nat.log q B) < 219477024*q^(Nat.log q B) then true
    else if B < q*q then
      decide (S < 219477024) &&
        (List.range (B+1)).all (fun p => decide (¬p.Prime ∨ p < q ∨ S*(p+1) < 219477024))
    else if q.Prime then
      (List.range (Nat.log q B+1)).all (fun e =>
        cert f (q+1) (B/q^e) (S*geom q e))
    else cert f (q+1) B S

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem sig_prime {p : ℕ} (hp : p.Prime) : sig p = p+1 := by
  rw [← pow_one p, sig_pow hp]
  simp [geom, Finset.sum_range_succ, add_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem cert_sound (f q B S n : ℕ) (hq : 2 ≤ q) (hn : 0 < n)
    (hb : n ≤ B) (hr : rough q n) (hc : cert f q B S = true) :
    S*sig n < 219477024 := by
  induction f generalizing q B S n with
  | zero => simp [cert] at hc
  | succ f ih =>
    rw [cert] at hc
    split at hc
    · rename_i h
      have H := rough_bound q B n hq hn hb hr
      have H' := Nat.mul_le_mul_left S H
      have hh : 0 < q^(Nat.log q B) := by positivity
      by_contra! hbad
      have H'' := Nat.mul_le_mul_right (q^(Nat.log q B)) hbad
      nlinarith
    · split at hc
      · rename_i hsmall
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
        by_cases he : n = 1
        · simpa [he] using hc.1
        have hp : n.Prime := by
          by_contra hp
          have hm := Nat.minFac_sq_le_self hn hp
          have hmin := hr n.minFac (Nat.minFac_prime he) (Nat.minFac_dvd n)
          nlinarith
        have hh := hc.2 n (List.mem_range.mpr (by omega))
        rw [sig_prime hp]
        exact hh.resolve_left (by simpa using hp) |>.resolve_left (by
          exact Nat.not_lt.mpr (hr n hp (dvd_refl n)))
      · split at hc
        · rename_i hp
          have hz : n ≠ 0 := by omega
          let e := n.factorization q
          let a := n / q^e
          have hfac : q^e * a = n := Nat.ordProj_mul_ordCompl_eq_self n q
          have ha : 0 < a := Nat.ordCompl_pos q hz
          have hpow : q^e ≤ n := Nat.ordProj_le q hz
          have he : e ≤ Nat.log q B := Nat.le_log_of_pow_le (by omega) (hpow.trans hb)
          have hnd : ¬q ∣ a := Nat.not_dvd_ordCompl hp hz
          have hra : rough (q+1) a := by
            intro r hpr hdr
            have h := hr r hpr (hfac ▸ dvd_mul_of_dvd_right hdr (q^e))
            by_contra! hlt
            have : r = q := by omega
            subst r
            exact hnd hdr
          have hc' : cert f (q+1) (B/q^e) (S*geom q e) = true :=
            (List.all_eq_true.mp hc) e (List.mem_range.mpr (by omega))
          have hh := ih (q+1) (B/q^e) (S*geom q e) a (by omega) ha
            (Nat.div_le_div_right hb) hra hc'
          rw [← hfac, isMultiplicative_sigma.map_mul_of_coprime ((hp.coprime_iff_not_dvd.mpr hnd).pow_left e), sig_pow hp]
          simpa [mul_assoc] using hh
        · rename_i hp
          apply ih (q+1) B S n (by omega) hn hb _ hc
          intro p hpp hd
          have h := hr p hpp hd
          by_contra! hlt
          have : p = q := by omega
          exact hp (this ▸ hpp)


private def facval (l : List (ℕ × ℕ)) : ℕ :=
  (l.map fun x => x.1^x.2).prod

private def facsig (l : List (ℕ × ℕ)) : ℕ :=
  (l.map fun x => geom x.1 x.2).prod

private def facgood : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,e)::l => decide (p.Prime ∧ Nat.Coprime (p^e) (facval l)) && facgood l

private theorem fac_eval (l : List (ℕ × ℕ)) (h : facgood l = true) :
    sig (facval l) = facsig l := by
  induction l with
  | nil => simp [facval, facsig]
  | cons a l ih =>
    obtain ⟨p,e⟩ := a
    simp only [facgood, Bool.and_eq_true, decide_eq_true_eq] at h
    change sig (p^e * facval l) = geom p e * facsig l
    rw [isMultiplicative_sigma.map_mul_of_coprime h.1.2, sig_pow h.1.1, ih h.2]

private theorem sig_mul_lower (a n : ℕ) (ha : 0 < a) (hn : 0 < n) :
    a * sig n ≤ sig (a*n) := by
  let emb : ℕ ↪ ℕ := ⟨fun d => a*d, fun x y h => Nat.eq_of_mul_eq_mul_left ha h⟩
  rw [sigma_one_apply, sigma_one_apply, Finset.mul_sum]
  have hs : n.divisors.map emb ⊆ (a*n).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hx
    have h := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left a h.1, by positivity⟩
  calc
    ∑ d ∈ n.divisors, a*d = ∑ d ∈ n.divisors.map emb, d := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ d ∈ (a*n).divisors, d := Finset.sum_le_sum_of_subset hs

private theorem prime_dvd_bound (p : ℕ) (hp : p.Prime) (hd : p ∣ 46846800) : p ≤ 13 := by
  rw [show 46846800 = 2^4*3^2*5^2*7*11*13^2 by decide] at hd
  simp only [Nat.Prime.dvd_mul hp] at hd
  rcases hd with (((((h|h)|h)|h)|h)|h) <;>
    first
    | exact (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h)).trans (by decide)
    | exact (Nat.le_of_dvd (by decide) h).trans (by decide)

private theorem sv21621600 : sig 21621600 = 104993280 := by
  have h := fac_eval [(2,5), (3,3), (5,2), (7,1), (11,1), (13,1)] (by decide)
  exact h

private theorem sv46846800 : sig 46846800 = 219477024 := by
  have h := fac_eval [(2,4), (3,2), (5,2), (7,1), (11,1), (13,2)] (by decide)
  exact h

private theorem sv91891800 : sig 91891800 = 449971200 := by
  have h := fac_eval [(2,3), (3,3), (5,2), (7,1), (11,1), (13,1), (17,1)] (by decide)
  exact h

private theorem sv93693600 : sig 93693600 = 446033952 := by
  have h := fac_eval [(2,5), (3,2), (5,2), (7,1), (11,1), (13,2)] (by decide)
  exact h

private theorem sv136936800 : sig 136936800 = 682456320 := by
  have h := fac_eval [(2,5), (3,2), (5,2), (7,1), (11,1), (13,1), (19,1)] (by decide)
  exact h

private theorem sv140540400 : sig 140540400 = 675313920 := by
  have h := fac_eval [(2,4), (3,3), (5,2), (7,1), (11,1), (13,2)] (by decide)
  exact h

private theorem sv220540320 : sig 220540320 = 1106493696 := by
  have h := fac_eval [(2,5), (3,4), (5,1), (7,1), (11,1), (13,1), (17,1)] (by decide)
  exact h

private theorem sv234234000 : sig 234234000 = 1104465024 := by
  have h := fac_eval [(2,4), (3,2), (5,3), (7,1), (11,1), (13,2)] (by decide)
  exact h

private theorem sv324324000 : sig 324324000 = 1598268672 := by
  have h := fac_eval [(2,5), (3,4), (5,3), (7,1), (11,1), (13,1)] (by decide)
  exact h

private theorem sv327927600 : sig 327927600 = 1563773796 := by
  have h := fac_eval [(2,4), (3,2), (5,2), (7,2), (11,1), (13,2)] (by decide)
  exact h

private theorem sv514594080 : sig 514594080 = 2606204160 := by
  have h := fac_eval [(2,5), (3,3), (5,1), (7,2), (11,1), (13,1), (17,1)] (by decide)
  exact h

private theorem sv515314800 : sig 515314800 = 2432537016 := by
  have h := fac_eval [(2,4), (3,2), (5,2), (7,1), (11,2), (13,2)] (by decide)
  exact h

private theorem sv588107520 : sig 588107520 = 2966906880 := by
  have h := fac_eval [(2,8), (3,3), (5,1), (7,1), (11,1), (13,1), (17,1)] (by decide)
  exact h

private theorem sv609008400 : sig 609008400 = 2854400640 := by
  have h := fac_eval [(2,4), (3,2), (5,2), (7,1), (11,1), (13,3)] (by decide)
  exact h

private theorem sv795674880 : sig 795674880 = 3955875840 := by
  have h := fac_eval [(2,8), (3,3), (5,1), (7,1), (11,1), (13,1), (23,1)] (by decide)
  exact h

private theorem sv796395600 : sig 796395600 = 3950586432 := by
  have h := fac_eval [(2,4), (3,2), (5,2), (7,1), (11,1), (13,2), (17,1)] (by decide)
  exact h

private theorem sv882161280 : sig 882161280 = 4478664960 := by
  have h := fac_eval [(2,7), (3,4), (5,1), (7,1), (11,1), (13,1), (17,1)] (by decide)
  exact h

private theorem sv890089200 : sig 890089200 = 4389540480 := by
  have h := fac_eval [(2,4), (3,2), (5,2), (7,1), (11,1), (13,2), (19,1)] (by decide)
  exact h

private theorem sv1065944880 : sig 1065944880 = 5399654400 := by
  have h := fac_eval [(2,4), (3,3), (5,1), (7,1), (11,1), (13,1), (17,1), (29,1)] (by decide)
  exact h

private theorem sv1077476400 : sig 1077476400 = 5267448576 := by
  have h := fac_eval [(2,4), (3,2), (5,2), (7,1), (11,1), (13,2), (23,1)] (by decide)
  exact h

private theorem sv1323241920 : sig 1323241920 = 6710086656 := by
  have h := fac_eval [(2,6), (3,5), (5,1), (7,1), (11,1), (13,1), (17,1)] (by decide)
  exact h

private theorem sv1358557200 : sig 1358557200 = 6584310720 := by
  have h := fac_eval [(2,4), (3,2), (5,2), (7,1), (11,1), (13,2), (29,1)] (by decide)
  exact h

private theorem sv1396755360 : sig 1396755360 = 7315660800 := by
  have h := fac_eval [(2,5), (3,3), (5,1), (7,1), (11,1), (13,1), (17,1), (19,1)] (by decide)
  exact h

private theorem sv1452250800 : sig 1452250800 = 7023264768 := by
  have h := fac_eval [(2,4), (3,2), (5,2), (7,1), (11,1), (13,2), (31,1)] (by decide)
  exact h

private theorem sv1690809120 : sig 1690809120 = 8778792960 := by
  have h := fac_eval [(2,5), (3,3), (5,1), (7,1), (11,1), (13,1), (17,1), (23,1)] (by decide)
  exact h

private theorem sv1733331600 : sig 1733331600 = 8340126912 := by
  have h := fac_eval [(2,4), (3,2), (5,2), (7,1), (11,1), (13,2), (37,1)] (by decide)
  exact h

private theorem sv1911349440 : sig 1911349440 = 9638507520 := by
  have h := fac_eval [(2,6), (3,3), (5,1), (7,1), (11,1), (13,2), (17,1)] (by decide)
  exact h

private theorem sv1920718800 : sig 1920718800 = 9218035008 := by
  have h := fac_eval [(2,4), (3,2), (5,2), (7,1), (11,1), (13,2), (41,1)] (by decide)
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a181311.main := by
  refine ⟨46846800, ?_, ?_⟩
  · refine ⟨⟨by decide, ?_⟩, by decide, ?_⟩
    · intro m hm hlt
      have hc : cert 24 2 46846799 1 = true := by decide
      have h := cert_sound 24 2 46846799 1 m (by decide) (by omega) (by omega)
        (fun p hp _ => hp.two_le) hc
      simpa [sv46846800] using h
    · intro p hp
      have hle : p ≤ 13 := prime_dvd_bound p (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)
      have hh : (13 : ℝ) < Real.log 46846800 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        rw [show (13 : ℝ) = (13 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        calc
          Real.exp 1 ^ 13 ≤ (3 : ℝ)^13 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
          _ < 46846800 := by norm_num
      exact (by exact_mod_cast hle : (p : ℝ) ≤ 13).trans_lt hh
  · intro p hp h
    by_cases hb : p < 42
    · have hp2 := hp.two_le
      have hc : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 := by
        interval_cases p <;> (norm_num at hp <;> norm_num)
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · have hh := h.2 91891800 (by decide) (by decide)
        change sig 91891800 < sig 93693600 at hh
        rw [sv91891800, sv93693600] at hh
        omega
      · have hh := h.2 136936800 (by decide) (by decide)
        change sig 136936800 < sig 140540400 at hh
        rw [sv136936800, sv140540400] at hh
        omega
      · have hh := h.2 220540320 (by decide) (by decide)
        change sig 220540320 < sig 234234000 at hh
        rw [sv220540320, sv234234000] at hh
        omega
      · have hh := h.2 324324000 (by decide) (by decide)
        change sig 324324000 < sig 327927600 at hh
        rw [sv324324000, sv327927600] at hh
        omega
      · have hh := h.2 514594080 (by decide) (by decide)
        change sig 514594080 < sig 515314800 at hh
        rw [sv514594080, sv515314800] at hh
        omega
      · have hh := h.2 588107520 (by decide) (by decide)
        change sig 588107520 < sig 609008400 at hh
        rw [sv588107520, sv609008400] at hh
        omega
      · have hh := h.2 795674880 (by decide) (by decide)
        change sig 795674880 < sig 796395600 at hh
        rw [sv795674880, sv796395600] at hh
        omega
      · have hh := h.2 882161280 (by decide) (by decide)
        change sig 882161280 < sig 890089200 at hh
        rw [sv882161280, sv890089200] at hh
        omega
      · have hh := h.2 1065944880 (by decide) (by decide)
        change sig 1065944880 < sig 1077476400 at hh
        rw [sv1065944880, sv1077476400] at hh
        omega
      · have hh := h.2 1323241920 (by decide) (by decide)
        change sig 1323241920 < sig 1358557200 at hh
        rw [sv1323241920, sv1358557200] at hh
        omega
      · have hh := h.2 1396755360 (by decide) (by decide)
        change sig 1396755360 < sig 1452250800 at hh
        rw [sv1396755360, sv1452250800] at hh
        omega
      · have hh := h.2 1690809120 (by decide) (by decide)
        change sig 1690809120 < sig 1733331600 at hh
        rw [sv1690809120, sv1733331600] at hh
        omega
      · have hh := h.2 1911349440 (by decide) (by decide)
        change sig 1911349440 < sig 1920718800 at hh
        rw [sv1911349440, sv1920718800] at hh
        omega
    · have hc : Nat.Coprime 46846800 p := by
        apply Nat.Coprime.symm
        apply hp.coprime_iff_not_dvd.mpr
        intro hd
        have := prime_dvd_bound p hp hd
        omega
      let a := (46846800*p-1)/21621600
      have ha : 0 < a := by dsimp [a]; omega
      have hm : a*21621600 < 46846800*p := by dsimp [a]; omega
      have hlow := sig_mul_lower a 21621600 ha (by decide)
      rw [sv21621600] at hlow
      have hhigh := h.2 (a*21621600) (by omega) hm
      rw [isMultiplicative_sigma.map_mul_of_coprime hc, sv46846800, sig_prime hp] at hhigh
      change sig (a*21621600) < 219477024 * (p+1) at hhigh
      dsimp [a] at hlow hhigh
      omega
