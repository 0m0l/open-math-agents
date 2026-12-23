import OMAReductions.R_oeis_a066023_R3

/-!
# Two distinct primes in the large prime-power case of A066023

A counterexample on this chart must have m congruent to n^5 at a large prime
power. This congruence lifts to the whole p-primary divisor Q of n^7+1,
and then m is the single residue n^5 % Q. There must also be a different
prime r where m and n^5 differ: otherwise simple-root lifting away from 7,
and LTE at 7, give n^7+1 | 7*(n^5-m), which is too large a modulus.
At r their ratio has order 7. The two remaining candidate tests distinguish
whether r divides the shifted or cyclotomic factor and use only the
complementary modulus (n^7+1)/Q.
-/

namespace OMA.R_oeis_a066023_R3_H2_R2

/-- Cancellation of the simple common seventh root lifts to the full prime power. -/
theorem lift_seven {p k : ℕ} (hp : p.Prime) (h7 : p ≠ 7) {x y : ℤ}
    (hy : ¬ (p : ℤ) ∣ y) (hxy : (p : ℤ) ∣ x-y)
    (hd : (p : ℤ)^k ∣ x^7-y^7) : (p : ℤ)^k ∣ x-y := by
  let T := x^6+x^5*y+x^4*y^2+x^3*y^3+x^2*y^4+x*y^5+y^6
  have he : x^7-y^7 = (x-y)*T := by dsimp [T]; ring
  rw [he] at hd
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right _ ?_ hd
  intro h
  let : Fact p.Prime := ⟨hp⟩
  have hX : (x : ZMod p) = y := sub_eq_zero.mp (by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hxy)
  have hY : (y : ZMod p) ≠ 0 := fun h => hy ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hs : (7 : ZMod p) ≠ 0 := by
    intro hh
    have hnat : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp hh
    exact h7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hnat)
  have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  dsimp [T] at ht
  push_cast at ht
  rw [hX] at ht
  exact (mul_ne_zero hs (pow_ne_zero 6 hY)) (by linear_combination ht)

theorem seven_square_excluded (n : ℤ) :
    ¬ (49 : ℤ) ∣ n^6-n^5+n^4-n^3+n^2-n+1 := by
  intro h
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).mpr h
  push_cast at z
  exact (show ∀ x : ZMod 49, x^6-x^5+x^4-x^3+x^2-x+1 ≠ 0 from by decide) n z


theorem lift_ramified {k : ℕ} {x y : ℤ} (hy : ¬ (7 : ℤ) ∣ y)
    (h : (7 : ℤ)^k ∣ y^7-x^7) : (7 : ℤ)^k ∣ 7*(y-x) := by
  cases k with
  | zero => simp
  | succ k =>
    have hdiff : (7 : ℤ) ∣ y-x := by
      have hd := (dvd_pow_self (7 : ℤ) (Nat.succ_ne_zero k)).trans h
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
      push_cast at hz ⊢
      simpa only [show ∀ z : ZMod 7, z^7=z from by decide] using hz
    apply pow_dvd_of_le_emultiplicity
    have ht := le_emultiplicity_of_pow_dvd h
    have he := Int.emultiplicity_pow_sub_pow (p := 7) (by decide) (by decide) hdiff hy 7
    norm_num only [Nat.cast_ofNat] at he
    rw [he] at ht
    have hc : emultiplicity (7 : ℤ) 7 = emultiplicity (7 : ℕ) 7 := Int.natCast_emultiplicity 7 7
    rw [emultiplicity_mul (by norm_num : Prime (7 : ℤ)), hc, add_comm (emultiplicity (7 : ℕ) 7)]
    exact ht

/-- If two seventh roots coincide at every unramified prime, their difference
times seven vanishes modulo the whole modulus. -/
theorem witness {N x y : ℕ} (hxy : x ≤ y) (hy : N.Coprime y)
    (hroot : N ∣ y^7-x^7) (hsep : ¬ N ∣ 7*(y-x)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ N ∧ r ≠ 7 ∧ ¬ r ∣ y-x := by
  by_contra! bad
  apply hsep
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro r k hr hk
  rcases k with _ | k
  · simp
  have hrN : r ∣ N := (dvd_pow_self _ (Nat.succ_ne_zero k)).trans hk
  have hry : ¬ (r : ℤ) ∣ (y : ℤ) := by
    intro h
    exact hr.not_dvd_one (hy.gcd_eq_one ▸ Nat.dvd_gcd hrN (Int.natCast_dvd_natCast.mp h))
  have hrootZ : (r : ℤ)^(k+1) ∣ (y : ℤ)^7-(x : ℤ)^7 := by
    exact_mod_cast (Int.ofNat_sub (Nat.pow_le_pow_left hxy 7) ▸
      (Int.natCast_dvd_natCast.mpr (hk.trans hroot)) :
      ((r^(k+1) : ℕ) : ℤ) ∣ ((y^7 : ℕ) : ℤ)-((x^7 : ℕ) : ℤ))
  suffices hz : (r : ℤ)^(k+1) ∣ 7*((y : ℤ)-x) by
    exact_mod_cast (by simpa [Int.ofNat_sub hxy] using hz :
      ((r^(k+1) : ℕ) : ℤ) ∣ ((7*(y-x) : ℕ) : ℤ))
  by_cases h7 : r = 7
  · subst r; exact lift_ramified hry hrootZ
  · have hd := Int.natCast_dvd_natCast.mpr (bad r hr hrN h7)
    rw [Int.ofNat_sub hxy] at hd
    exact dvd_mul_of_dvd_right (lift_seven hr h7 (by
      intro h
      exact hry (by simpa using dvd_add hd h)) hd hrootZ) _


theorem seven_order {r x y : ℕ} (hr : r.Prime) (hy : ¬r ∣ y) (hle : x ≤ y)
    (hh : r ∣ y^7-x^7) (hne : ¬r ∣ y-x) : 7 ∣ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hy0 : (y : ZMod r) ≠ 0 := fun h => hy ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hpow := (ZMod.natCast_eq_zero_iff _ _).mpr hh
  rw [Nat.cast_sub (Nat.pow_le_pow_left hle 7)] at hpow
  push_cast at hpow
  have he := sub_eq_zero.mp hpow
  have hu : ((x : ZMod r)/y)^7 = 1 := by rw [div_pow, ← he, div_self (pow_ne_zero _ hy0)]
  have hne1 : (x : ZMod r)/y ≠ 1 := by
    intro h
    apply hne
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hle, (div_eq_one_iff_eq hy0).mp h, sub_self]
  have horder := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (orderOf_dvd_of_pow_eq_one hu)
  have h7 := horder.resolve_left (fun h => hne1 (orderOf_eq_one_iff.mp h))
  rw [← h7]
  apply ZMod.orderOf_dvd_card_sub_one
  intro h
  simp [h] at hu

theorem separated_root {n m : ℕ} (hn : 3 ≤ n) (hm : m < n^3) (hd : n^7+1 ∣ m^7+1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n^7+1 ∧ r ≠ 7 ∧ 7 ∣ r-1 ∧ ¬ r ∣ n^5-m := by
  let N := n^7+1
  have hn1 : 1 < n := by omega
  have hle : m < n^5 := hm.trans_le (Nat.pow_le_pow_right (by omega) (by decide))
  have hcy : N.Coprime (n^5) := by
    apply Nat.Coprime.pow_right
    change (n^7+1).Coprime n
    apply Nat.Coprime.of_dvd_right (dvd_pow_self n (by decide : 7 ≠ 0))
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hNy : N ∣ (n^5)^7+1 := by
    change n^7+1 ∣ (n^5)^7+1
    have h : n^7+1 ∣ (n^7)^5+1 := by
      have hh := (show Odd 5 by decide).add_dvd_pow_add_pow ((n:ℤ)^7) 1
      simp only [one_pow] at hh
      exact_mod_cast hh
    rwa [show (n^5)^7=(n^7)^5 by ring]
  have hdiff : N ∣ (n^5)^7-m^7 := by
    simpa using Nat.dvd_sub hNy hd
  have hsep : ¬ N ∣ 7*(n^5-m) := by
    intro h
    have hlo := Nat.le_of_dvd (show 0 < 7*(n^5-m) by omega) h
    have hn2 : 7 < n^2 := by nlinarith
    have hsmall := Nat.mul_lt_mul_of_pos_right hn2 (show 0 < n^5 by positivity)
    dsimp [N] at hlo
    nlinarith only [hlo,hsmall,Nat.mul_le_mul_left 7 (Nat.sub_le (n^5) m)]
  obtain ⟨r,hr,hrN,h7,hs⟩ := witness hle.le hcy hdiff hsep
  have hry : ¬r ∣ n^5 := fun h => hr.not_dvd_one (hcy.gcd_eq_one ▸ Nat.dvd_gcd hrN h)
  exact ⟨r,hr,hrN,h7,seven_order hr hry hle.le (hrN.trans hdiff) hs,hs⟩


/-- On the exceptional chart a single input and a prime determine the entire
candidate: even a relation given only at the first power lifts to the full
primary divisor of n^7+1. -/
theorem canonical {n m p : ℕ} (hp : p.Prime) (h7 : p ≠ 7) (hpN : p ∣ n^7+1) (hm : m ≤ n^5)
    (hd : n^7+1 ∣ m^7+1) (hbase : p ∣ n^5-m) (hlarge : m < p^((n^7+1).factorization p)) :
    m = n^5 % (p^((n^7+1).factorization p)) := by
  let N := n^7+1
  let Q := p^(N.factorization p)
  have hQN : Q ∣ N := Nat.ordProj_dvd _ _
  have hym : (n^5)^7+1 = (n^7)^5+1 := by ring
  have hNy : N ∣ (n^5)^7+1 := by
    rw [hym]
    have hh := (show Odd 5 by decide).add_dvd_pow_add_pow ((n:ℤ)^7) 1
    simp only [one_pow] at hh
    exact_mod_cast hh
  have hzy : ¬ (p : ℤ) ∣ (m : ℤ) := by
    intro h
    have hm' := Int.natCast_dvd_natCast.mp h
    have h1 := Nat.dvd_sub ((hpN.trans hd)) (hm'.trans (dvd_pow_self m (by decide : 7 ≠ 0)))
    exact hp.not_dvd_one (by simpa using h1)
  have hdiff := Int.natCast_dvd_natCast.mpr (hQN.trans (Nat.dvd_sub hNy hd))
  simp only [Nat.add_sub_add_right, Nat.cast_sub (Nat.pow_le_pow_left hm 7),
    Nat.cast_pow] at hdiff
  have hb := Int.natCast_dvd_natCast.mpr hbase
  rw [Nat.cast_sub hm,Nat.cast_pow] at hb
  have hl := lift_seven hp h7 hzy hb hdiff
  have hmZ : (Q : ℤ) ∣ ((n^5-m : ℕ) : ℤ) := by simpa [Q,Nat.cast_sub hm] using hl
  have he := (Nat.modEq_iff_dvd' hm).mpr (Int.natCast_dvd_natCast.mp hmZ)
  exact (Nat.mod_eq_of_lt hlarge).symm.trans he


/-- Two different primes cannot both supply candidates for the same input. -/
theorem unique_large_label {n p r i j : ℕ} (hn : 1 < n) (hp : p.Prime) (hr : r.Prime)
    (hi : p^i ∣ (n^7+1)/(n+1)) (hj : r^j ∣ (n^7+1)/(n+1))
    (hpi : n^3 < p^i) (hrj : n^3 < r^j) : p = r := by
  by_contra hne
  have hc := (((Nat.coprime_primes hp hr).mpr hne).pow_left i).pow_right j
  have hd := hc.mul_dvd_of_dvd_of_dvd hi hj
  have hpos : 0 < (n^7+1)/(n+1) := Nat.div_pos (by
    have := Nat.pow_le_pow_right (show 0<n by omega) (by decide : 1≤7)
    simpa using this) (by omega)
  have hlt : (n^7+1)/(n+1) < n^6 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    have hpow := one_lt_pow₀ hn (by decide : 6 ≠ 0)
    nlinarith only [hpow]
  have hlo := Nat.le_of_dvd hpos hd
  nlinarith only [hlo,hlt,Nat.mul_lt_mul_of_lt_of_le hpi hrj.le (pow_pos hr.pos _)]

/-- For the canonical candidate the complementary-modulus test is exact. -/
theorem complementary_test (n p : ℕ) (hp : p.Prime) :
    let N := n^7+1
    let Q := p^(N.factorization p)
    let M := n^5 % Q
    N ∣ M^7+1 ↔ N/Q ∣ M^7+1 := by
  intro N Q M
  have hd : Q ∣ N := Nat.ordProj_dvd _ _
  refine ⟨fun h => (Nat.div_dvd_of_dvd hd).trans h, fun h => ?_⟩
  have hc : Q.Coprime (N/Q) := (Nat.coprime_ordCompl hp (by dsimp [N]; omega)).pow_left _
  have hz : Q ∣ (n^5)^7+1 := by
    apply hd.trans
    have H := (show Odd 5 by decide).add_dvd_pow_add_pow ((n:ℤ)^7) 1
    simp only [one_pow] at H
    have hi : n^7+1 ∣ (n^7)^5+1 := by exact_mod_cast H
    change n^7+1 ∣ (n^5)^7+1
    rwa [show (n^5)^7=(n^7)^5 by ring]
  have hM : M ≡ n^5 [MOD Q] := Nat.mod_modEq _ _
  have hQ : Q ∣ M^7+1 := (Nat.modEq_zero_iff_dvd).mp
    (((hM.pow 7).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hz))
  simpa only [Nat.mul_div_cancel' hd] using hc.mul_dvd_of_dvd_of_dvd hQ h

/-- A witness prime in the shifted factor. Here n is -1 modulo r. -/
def H1 : Prop := ∀ n p r : ℕ, 3 ≤ n → p.Prime → r.Prime → r ≠ p →
    let N := n^7+1
    let Q := p^(N.factorization p)
    let M := n^5 % Q
    Q ∣ N/(n+1) → n^3 < Q → Q < 2*n^4 → n < M → M < n^3 →
    7 ∣ r-1 → r ∣ n+1 → r ∣ M^7+1 → ¬r ∣ n^5-M → ¬ N/Q ∣ M^7+1

/-- A witness prime in the cyclotomic factor, away from n+1. -/
def H2 : Prop := ∀ n p r : ℕ, 3 ≤ n → p.Prime → r.Prime → r ≠ p →
    let N := n^7+1
    let Q := p^(N.factorization p)
    let M := n^5 % Q
    Q ∣ N/(n+1) → n^3 < Q → Q < 2*n^4 → n < M → M < n^3 →
    7 ∣ r-1 → r ∣ N/(n+1) → ¬r ∣ n+1 → r ∣ M^7+1 → ¬r ∣ n^5-M →
    ¬ N/Q ∣ M^7+1

theorem main : H1 → H2 → OMA.R_oeis_a066023_R3.H2 := by
  intro linear cyclo
  unfold OMA.R_oeis_a066023_R3.H2
  intro F G n m p e hn hl ht hp u v q caps hF hlarge _ a ell _ _ hqa _ _ _ _ hd
  have hn3 : 3 ≤ n := by
    by_contra! hh
    obtain rfl : n = 2 := by omega
    exact (show ∀ m : Fin 8, 2 < m.val → ¬(2^7+1 ∣ m.val^7+1) from by decide) ⟨m,ht⟩ hl hd
  let g := Nat.gcd (n+1) (m+1)
  have hg := Nat.gcd_pos_of_pos_left (m+1) (Nat.succ_pos n)
  have hnu : (n:ℤ)+1 = (g:ℤ)*u := by
    dsimp [u,g]
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left (n+1) (m+1))).symm
  have hmv : (m:ℤ)+1 = (g:ℤ)*v := by
    dsimp [v,g]
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right (n+1) (m+1))).symm
  have hu : 1 ≤ u := by
    dsimp [u]
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) (Nat.gcd_dvd_left ..)) hg
  have hq : (n:ℤ)^3 < q := lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) hu) hlarge
  have he : e ≠ 0 := by
    rintro rfl
    dsimp [q] at hq
    have : (1:ℤ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [one_le_pow₀ this (n := 3)]
  have hpF : (p:ℤ) ∣ F n := (dvd_pow_self _ he).trans hF
  have h7 : p ≠ 7 := by
    rintro rfl
    have hlt : e < 2 := by
      by_contra! hge
      exact seven_square_excluded n ((pow_dvd_pow (7:ℤ) hge).trans hF)
    obtain rfl : e=1 := by omega
    dsimp [q] at hq
    have hh : (3:ℤ) ≤ n := by exact_mod_cast hn3
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 3) hh 3]
  let N := n^7+1
  let Q := p^(N.factorization p)
  have hfact : (N:ℤ) = ((n:ℤ)+1)*F n := by dsimp [N,F]; ring
  have hQN : Q ∣ N := Nat.ordProj_dvd _ _
  have hqN : p^e ∣ N := by
    have hz : (p:ℤ)^e ∣ (N:ℤ) := hfact ▸ dvd_mul_of_dvd_right hF _
    exact_mod_cast hz
  have hpN := (dvd_pow_self p he).trans hqN
  have heQ := (hp.pow_dvd_iff_le_factorization (by dsimp [N]; omega : N ≠ 0)).mp hqN
  have hnQ : n^3 < Q := by
    have hz : n^3 < p^e := by dsimp [q] at hq; exact_mod_cast hq
    exact hz.trans_le (Nat.pow_le_pow_right hp.pos heQ)
  have hpn : ¬(p:ℤ) ∣ ((n:ℤ)+1) := by
    intro h
    let : Fact p.Prime := ⟨hp⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at hz
    have hx : (n : ZMod p) = -1 := by linear_combination hz
    have hf := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpF
    dsimp [F] at hf
    push_cast at hf
    rw [hx] at hf
    have hh : (7 : ZMod p) = 0 := by linear_combination hf
    exact h7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp ((ZMod.natCast_eq_zero_iff _ _).mp hh))
  have hQF : (Q:ℤ) ∣ F n := by
    have hz := Int.natCast_dvd_natCast.mpr hQN
    rw [hfact] at hz
    exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _ hpn (by simpa [Q] using hz)
  have hQcap : Q < 2*n^4 := by exact_mod_cast caps p _ hp (by simpa [Q] using hQF)
  have hNshift : n+1 ∣ N := by
    have hz : ((n:ℤ)+1) ∣ (N:ℤ) := ⟨F n,hfact⟩
    exact_mod_cast hz
  have hFcast : ((N/(n+1) : ℕ) : ℤ) = F n := by
    apply mul_left_cancel₀ (by positivity : ((n:ℤ)+1) ≠ 0)
    calc
      _ = (N:ℤ) := by exact_mod_cast Nat.mul_div_cancel' hNshift
      _ = _ := hfact
  have hQdvd : Q ∣ N/(n+1) := Int.natCast_dvd_natCast.mp (hFcast.symm ▸ hQF)
  have hG : ((n:ℤ)+1)*G n = (n:ℤ)^5+1 := by dsimp [G]; ring
  have hrel : (n:ℤ)^5-m = q*((g:ℤ)*a) := by
    linear_combination -(g:ℤ)*hqa + (G n)*hnu - hmv - hG
  have hle : m ≤ n^5 := ht.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hpbase : p ∣ n^5-m := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_sub hle,Nat.cast_pow,hrel]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ he) _
  have hM := canonical hp h7 hpN hle hd hpbase (ht.trans hnQ)
  obtain ⟨r,hr,hrN,_,horder,hne⟩ := separated_root hn3 ht hd
  have hpr : r ≠ p := fun h => hne (h ▸ hpbase)
  have hrest := (Nat.div_dvd_of_dvd hQN).trans hd
  have hrm := hrN.trans hd
  by_cases hrS : r ∣ n+1
  · exact linear n p r hn3 hp hr hpr hQdvd hnQ hQcap (hM ▸ hl) (hM ▸ ht)
      horder hrS (hM ▸ hrm) (hM ▸ hne) (hM ▸ hrest)
  · have hrF := (hr.dvd_mul.mp (show r ∣ (n+1)*(N/(n+1)) by rwa [Nat.mul_div_cancel' hNshift])).resolve_left hrS
    exact cyclo n p r hn3 hp hr hpr hQdvd hnQ hQcap (hM ▸ hl) (hM ▸ ht)
      horder hrF hrS (hM ▸ hrm) (hM ▸ hne) (hM ▸ hrest)

end OMA.R_oeis_a066023_R3_H2_R2

