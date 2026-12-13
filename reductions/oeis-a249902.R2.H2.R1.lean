import OMAReductions.R_oeis_a249902_R2

-- Reduction oeis-a249902.R2.H2.R1 of step oeis-a249902.R2.H2
-- Credit: @mrcoven94

namespace OMA.R_oeis_a249902_R2_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/reductions/oeis-a249902.R2.H1.R1.lean#L57-L129 (via LTS Wiki)
theorem witness_of_composite_repunit {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hn : ¬ ((3^p-1)/2).Prime) :
    ∃ a : ℕ, 0 < a ∧ (2*p*a+1)^2 ≤ (3^p-1)/2 ∧
      3^p ≡ 1 [MOD 2*p*a+1] := by
  let n : ℕ := (3^p-1)/2
  have powbig : 9 ≤ (3:ℕ)^p := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (by omega : 2 ≤ p)
  have hn1 : 1 < n := by dsimp [n]; omega
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqv : q ∣ n := Nat.minFac_dvd _
  have hsq : q^2 ≤ n := Nat.minFac_sq_le_self (by omega) hn
  have h2 : 2 ∣ 3^p-1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow p 3 (by decide))).mp
      (show 3^p ≡ 1 [MOD 2] by simpa using (show 3 ≡ 1 [MOD 2] by decide).pow p).symm
  have h_eq : n*2 = 3^p-1 := Nat.div_mul_cancel h2
  have hqd : q ∣ 3^p-1 := h_eq ▸ dvd_mul_of_dvd_left hqv 2
  have hmod : 3^p ≡ 1 [MOD q] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow p 3 (by decide))).mpr hqd).symm
  have podd := hp.odd_of_ne_two (by omega)
  have hq2 : q ≠ 2 := by
    intro he
    have h4 : 4 ∣ 3^p-1 := by
      rw [he] at hqv
      obtain ⟨c,hc⟩ := hqv
      exact ⟨c,by omega⟩
    have hm : (3 : ZMod 4)^p = 1 := by
      have hh := (ZMod.natCast_eq_natCast_iff (3^p) 1 4).mpr
        ((Nat.modEq_iff_dvd' (Nat.one_le_pow p 3 (by decide))).mpr h4).symm
      push_cast at hh
      exact hh
    obtain ⟨t,ht⟩ := podd
    rw [ht, pow_add, pow_mul, show (3:ZMod 4)^2=1 by decide, one_pow, one_mul] at hm
    exact (by decide : (3:ZMod 4)^1 ≠ 1) hm
  have : Fact q.Prime := ⟨hq⟩
  have hz : (3 : ZMod q)^p = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff (3^p) 1 q).mpr hmod
    push_cast at h
    exact h
  have hz0 : (3 : ZMod q) ≠ 0 := by
    intro he
    rw [he, zero_pow (by omega : p ≠ 0)] at hz
    exact zero_ne_one hz
  have hz1 : (3 : ZMod q) ≠ 1 := by
    intro he
    have hi : (3:ℕ) ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff 3 1 q).mp (by simpa using he)
    have hd : q ∣ 2 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 3)).mp hi.symm
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hq.two_le
    omega
  have hor : orderOf (3 : ZMod q) = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hz) with h | h
    · exact (hz1 (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hpq : p ∣ q-1 := by
    rw [← hor]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz0)
  have htq : 2 ∣ q-1 := by
    obtain ⟨t,ht⟩ := hq.odd_of_ne_two hq2
    exact ⟨t,by omega⟩
  have hboth : 2*p ∣ q-1 :=
    (hp.coprime_iff_not_dvd.mpr (fun h => by
       have := Nat.le_of_dvd (by decide : 0 < 2) h
       omega)).symm.mul_dvd_of_dvd_of_dvd htq hpq
  obtain ⟨a,ha⟩ := hboth
  have hql : 1 < q := hq.one_lt
  have hform : q = 2*p*a+1 := by omega
  have hapos : 0 < a := by
    by_contra! h
    have : a = 0 := by omega
    simp [this] at hform
    omega
  rw [hform] at hsq hmod
  exact ⟨a,hapos,hsq,hmod⟩

private theorem composite {q n : ℕ}
    (cert : 2 ≤ q ∧ q < n ∧ n % q = 0) : ¬ n.Prime :=
  Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero cert.2.2) cert.1 cert.2.1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem block12 (small : ∀ k : ℕ, (k = 2112 ∨ k = 4812) →
    (2*3^k-1).Prime → (2*3^k+1).Prime → ¬ ((3^(k+1)-1)/2).Prime) (t : ℕ)
    (tlo : 8 ≤ t) (thi : t ≤ 23)
    (lo : 1752 ≤ (210*t+12)) (hi : (210*t+12) ≤ 5000)
    (pr : ((210*t+12)+1).Prime)
    (minus : (2*3^(210*t+12)-1).Prime) (plus : (2*3^(210*t+12)+1).Prime) :
    ¬ ((3^((210*t+12)+1)-1)/2).Prime := by
  interval_cases t
  · omega
  · exact (show ¬ Nat.Prime 1903 by decide +kernel) pr |>.elim
  · exact small 2112 (by decide) minus plus
  · exact (show ¬ Nat.Prime 2323 by decide +kernel) pr |>.elim
  · exact (show ¬ Nat.Prime 2533 by decide +kernel) pr |>.elim
  · exact (show ¬ Nat.Prime 2743 by decide +kernel) pr |>.elim
  · have h := composite (q := 23) (n := 2*3^2952-1) (by decide +kernel)
    exact (h minus).elim
  · have h := composite (q := 17) (n := 2*3^3162+1) (by decide +kernel)
    exact (h plus).elim
  · have h := composite (q := 89) (n := 2*3^3372+1) (by decide +kernel)
    exact (h plus).elim
  · have h := composite (q := 127) (n := 2*3^3582-1) (by decide +kernel)
    exact (h minus).elim
  · have h := composite (q := 257) (n := 2*3^3792-1) (by decide +kernel)
    exact (h minus).elim
  · have h := composite (q := 17) (n := 2*3^4002-1) (by decide +kernel)
    exact (h minus).elim
  · exact (show ¬ Nat.Prime 4213 by decide +kernel) pr |>.elim
  · have h := composite (q := 47) (n := 2*3^4422-1) (by decide +kernel)
    exact (h minus).elim
  · exact (show ¬ Nat.Prime 4633 by decide +kernel) pr |>.elim
  · exact (show ¬ Nat.Prime 4843 by decide +kernel) pr |>.elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem block42 (small : ∀ k : ℕ, (k = 2112 ∨ k = 4812) →
    (2*3^k-1).Prime → (2*3^k+1).Prime → ¬ ((3^(k+1)-1)/2).Prime) (t : ℕ)
    (tlo : 8 ≤ t) (thi : t ≤ 23)
    (lo : 1752 ≤ (210*t+42)) (hi : (210*t+42) ≤ 5000)
    (pr : ((210*t+42)+1).Prime)
    (minus : (2*3^(210*t+42)-1).Prime) (plus : (2*3^(210*t+42)+1).Prime) :
    ¬ ((3^((210*t+42)+1)-1)/2).Prime := by
  interval_cases t
  · omega
  · have h := composite (q := 147779) (n := 2*3^1932+1) (by decide +kernel)
    exact (h plus).elim
  · have h := composite (q := 601) (n := 2*3^2142-1) (by decide +kernel)
    exact (h minus).elim
  · exact (show ¬ Nat.Prime 2353 by decide +kernel) pr |>.elim
  · exact (show ¬ Nat.Prime 2563 by decide +kernel) pr |>.elim
  · exact (show ¬ Nat.Prime 2773 by decide +kernel) pr |>.elim
  · exact (show ¬ Nat.Prime 2983 by decide +kernel) pr |>.elim
  · exact (show ¬ Nat.Prime 3193 by decide +kernel) pr |>.elim
  · exact (show ¬ Nat.Prime 3403 by decide +kernel) pr |>.elim
  · have h := composite (q := 23) (n := 2*3^3612-1) (by decide +kernel)
    exact (h minus).elim
  · have h := composite (q := 28807) (n := 2*3^3822-1) (by decide +kernel)
    exact (h minus).elim
  · exact (show ¬ Nat.Prime 4033 by decide +kernel) pr |>.elim
  · have h := composite (q := 17) (n := 2*3^4242-1) (by decide +kernel)
    exact (h minus).elim
  · exact (show ¬ Nat.Prime 4453 by decide +kernel) pr |>.elim
  · have h := composite (q := 214499) (n := (3^(4662+1)-1)/2) (by decide +kernel)
    exact h
  · exact (show ¬ Nat.Prime 4873 by decide +kernel) pr |>.elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem block72 (small : ∀ k : ℕ, (k = 2112 ∨ k = 4812) →
    (2*3^k-1).Prime → (2*3^k+1).Prime → ¬ ((3^(k+1)-1)/2).Prime) (t : ℕ)
    (tlo : 8 ≤ t) (thi : t ≤ 23)
    (lo : 1752 ≤ (210*t+72)) (hi : (210*t+72) ≤ 5000)
    (pr : ((210*t+72)+1).Prime)
    (minus : (2*3^(210*t+72)-1).Prime) (plus : (2*3^(210*t+72)+1).Prime) :
    ¬ ((3^((210*t+72)+1)-1)/2).Prime := by
  interval_cases t
  · have h := composite (q := 78347) (n := 2*3^1752+1) (by decide +kernel)
    exact (h plus).elim
  · exact (show ¬ Nat.Prime 1963 by decide +kernel) pr |>.elim
  · exact (show ¬ Nat.Prime 2173 by decide +kernel) pr |>.elim
  · have h := composite (q := 2833) (n := 2*3^2382-1) (by decide +kernel)
    exact (h minus).elim
  · have h := composite (q := 59) (n := 2*3^2592+1) (by decide +kernel)
    exact (h plus).elim
  · have h := composite (q := 17) (n := 2*3^2802-1) (by decide +kernel)
    exact (h minus).elim
  · exact (show ¬ Nat.Prime 3013 by decide +kernel) pr |>.elim
  · exact (show ¬ Nat.Prime 3223 by decide +kernel) pr |>.elim
  · have h := composite (q := 479) (n := 2*3^3432-1) (by decide +kernel)
    exact (h minus).elim
  · have h := composite (q := 17) (n := 2*3^3642+1) (by decide +kernel)
    exact (h plus).elim
  · have h := composite (q := 113) (n := 2*3^3852+1) (by decide +kernel)
    exact (h plus).elim
  · exact (show ¬ Nat.Prime 4063 by decide +kernel) pr |>.elim
  · have h := composite (q := 23) (n := 2*3^4272-1) (by decide +kernel)
    exact (h minus).elim
  · have h := composite (q := 17) (n := 2*3^4482-1) (by decide +kernel)
    exact (h minus).elim
  · exact (show ¬ Nat.Prime 4693 by decide +kernel) pr |>.elim
  · have h := composite (q := 4241) (n := 2*3^4902+1) (by decide +kernel)
    exact (h plus).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem block102 (small : ∀ k : ℕ, (k = 2112 ∨ k = 4812) →
    (2*3^k-1).Prime → (2*3^k+1).Prime → ¬ ((3^(k+1)-1)/2).Prime) (t : ℕ)
    (tlo : 8 ≤ t) (thi : t ≤ 23)
    (lo : 1752 ≤ (210*t+102)) (hi : (210*t+102) ≤ 5000)
    (pr : ((210*t+102)+1).Prime)
    (minus : (2*3^(210*t+102)-1).Prime) (plus : (2*3^(210*t+102)+1).Prime) :
    ¬ ((3^((210*t+102)+1)-1)/2).Prime := by
  interval_cases t
  · have h := composite (q := 5569) (n := 2*3^1782-1) (by decide +kernel)
    exact (h minus).elim
  · have h := composite (q := 383) (n := 2*3^1992-1) (by decide +kernel)
    exact (h minus).elim
  · have h := composite (q := 17) (n := 2*3^2202+1) (by decide +kernel)
    exact (h plus).elim
  · exact (show ¬ Nat.Prime 2413 by decide +kernel) pr |>.elim
  · exact (show ¬ Nat.Prime 2623 by decide +kernel) pr |>.elim
  · have h := composite (q := 131) (n := 2*3^2832+1) (by decide +kernel)
    exact (h plus).elim
  · exact (show ¬ Nat.Prime 3043 by decide +kernel) pr |>.elim
  · have h := composite (q := 117109) (n := (3^(3252+1)-1)/2) (by decide +kernel)
    exact h
  · have h := composite (q := 59) (n := 2*3^3462+1) (by decide +kernel)
    exact (h plus).elim
  · have h := composite (q := 439) (n := 2*3^3672-1) (by decide +kernel)
    exact (h minus).elim
  · exact (show ¬ Nat.Prime 3883 by decide +kernel) pr |>.elim
  · have h := composite (q := 601) (n := 2*3^4092-1) (by decide +kernel)
    exact (h minus).elim
  · exact (show ¬ Nat.Prime 4303 by decide +kernel) pr |>.elim
  · have h := composite (q := 4567) (n := 2*3^4512-1) (by decide +kernel)
    exact (h minus).elim
  · have h := composite (q := 17) (n := 2*3^4722-1) (by decide +kernel)
    exact (h minus).elim
  · have h := composite (q := 23) (n := 2*3^4932-1) (by decide +kernel)
    exact (h minus).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem block192 (small : ∀ k : ℕ, (k = 2112 ∨ k = 4812) →
    (2*3^k-1).Prime → (2*3^k+1).Prime → ¬ ((3^(k+1)-1)/2).Prime) (t : ℕ)
    (tlo : 8 ≤ t) (thi : t ≤ 23)
    (lo : 1752 ≤ (210*t+192)) (hi : (210*t+192) ≤ 5000)
    (pr : ((210*t+192)+1).Prime)
    (minus : (2*3^(210*t+192)-1).Prime) (plus : (2*3^(210*t+192)+1).Prime) :
    ¬ ((3^((210*t+192)+1)-1)/2).Prime := by
  interval_cases t
  · have h := composite (q := 257) (n := 2*3^1872+1) (by decide +kernel)
    exact (h plus).elim
  · have h := composite (q := 17) (n := 2*3^2082-1) (by decide +kernel)
    exact (h minus).elim
  · have h := composite (q := 23) (n := 2*3^2292-1) (by decide +kernel)
    exact (h minus).elim
  · have h := composite (q := 2459003) (n := 2*3^2502+1) (by decide +kernel)
    exact (h plus).elim
  · have h := composite (q := 89) (n := 2*3^2712-1) (by decide +kernel)
    exact (h minus).elim
  · exact (show ¬ Nat.Prime 2923 by decide +kernel) pr |>.elim
  · exact (show ¬ Nat.Prime 3133 by decide +kernel) pr |>.elim
  · have h := composite (q := 601) (n := 2*3^3342-1) (by decide +kernel)
    exact (h minus).elim
  · exact (show ¬ Nat.Prime 3553 by decide +kernel) pr |>.elim
  · exact (show ¬ Nat.Prime 3763 by decide +kernel) pr |>.elim
  · exact (show ¬ Nat.Prime 3973 by decide +kernel) pr |>.elim
  · exact (show ¬ Nat.Prime 4183 by decide +kernel) pr |>.elim
  · exact (show ¬ Nat.Prime 4393 by decide +kernel) pr |>.elim
  · have h := composite (q := 17) (n := 2*3^4602+1) (by decide +kernel)
    exact (h plus).elim
  · exact small 4812 (by decide) minus plus
  · omega

/-- The only two finite-block exponents left by the explicit divisors below. -/
def H1 : Prop := ∀ k : ℕ, (k = 2112 ∨ k = 4812) →
    (2*3^k-1).Prime → (2*3^k+1).Prime → ¬ ((3^(k+1)-1)/2).Prime

/-- Above the finite block it suffices to establish compositeness of the repunit. -/
def H2 : Prop := ∀ k : ℕ, 5000 < k →
    k % 210 ∈ ([12, 42, 72, 102, 192] : List ℕ) →
    (k+1).Prime → (2*3^k-1).Prime → (2*3^k+1).Prime → ¬ ((3^(k+1)-1)/2).Prime

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_oeis_a249902_R2.H2 := by
  intro small large k lo res pr minus plus
  apply witness_of_composite_repunit pr (by omega)
  by_cases bound : k ≤ 5000
  · let t := k / 210
    have tlo : 8 ≤ t := by dsimp [t]; omega
    have thi : t ≤ 23 := by dsimp [t]; omega
    have e : 210*t + k%210 = k := Nat.div_add_mod _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at res
    rcases res with h|h|h|h|h
    · rw [h] at e
      have b := block12 small t tlo thi
      rw [e] at b
      exact b lo bound pr minus plus
    · rw [h] at e
      have b := block42 small t tlo thi
      rw [e] at b
      exact b lo bound pr minus plus
    · rw [h] at e
      have b := block72 small t tlo thi
      rw [e] at b
      exact b lo bound pr minus plus
    · rw [h] at e
      have b := block102 small t tlo thi
      rw [e] at b
      exact b lo bound pr minus plus
    · rw [h] at e
      have b := block192 small t tlo thi
      rw [e] at b
      exact b lo bound pr minus plus
  · exact large k (by omega) res pr minus plus

end OMA.R_oeis_a249902_R2_H2_R1
