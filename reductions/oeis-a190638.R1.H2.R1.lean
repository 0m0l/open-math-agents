import OMAReductions.R_oeis_a190638_R1

-- Reduction oeis-a190638.R1.H2.R1 of step oeis-a190638.R1.H2
-- Credit: @connoranderson

/-!
For a hypothetical term n = 1 mod 3 write m = 2n-1. The order of -2 at the
least prime p of m divides n, as in the least-prime argument of @muhuuh
in R2. Choose a prime r of that order. Since m = -1 mod r, there is a
first prime q of m that is not 1 mod r, and q is strictly greater than p.

Write m = c q. The order d of -2 at q divides both q-1 and n m. Thus
d divides c(c+1) by reducing 2 n m = m(m+1) modulo d. For fixed c this
leaves a finite search over d and the prime factors q of 2^d+1.

If d is coprime to c, it divides c+1 and supplies a second prime of n.
Otherwise a prime s common to d and c is smaller than q, so by the choice
of q it is 1 mod r. These are the two remaining arithmetic problems.
The small cofactor argument eliminates all c < 43, including c = 11.
-/

namespace OMA.R_oeis_a190638_R1_H2_R1

open OMA.S_oeis_a190638
open OMA.R_oeis_a190638_R1 (cast_mod_dvd key)

/-- A second prime of n, distinct from r, supports the order at q. -/
def H1 : Prop :=
  ∀ n m p q c t r d s : ℕ,
    n % 12 = 1 → 2*n = m+1 → m = c*q → 43 ≤ c →
    p = m.minFac → p ∣ c → p < q → q.Prime →
    5 ≤ t → t ∣ p-1 → p ∣ 2^t+1 → t ∣ n →
    r.Prime → r ∣ t → ¬ q ≡ 1 [MOD r] →
    5 ≤ d → ¬ 2 ∣ d → ¬ 3 ∣ d → d ∣ q-1 → q ∣ 2^d+1 →
    s.Prime → s ∣ d → s ≠ r → s ∣ n → d ∣ c+1 →
    n ∣ 2^(n*m-1)-1 → m ∣ 2^(n*m)+1 → False

/-- A chain r | s-1, s | q-1 through another prime of m. -/
def H2 : Prop :=
  ∀ n m p q c t r d s : ℕ,
    n % 12 = 1 → 2*n = m+1 → m = c*q → 43 ≤ c →
    p = m.minFac → p ∣ c → p < q → q.Prime →
    5 ≤ t → t ∣ p-1 → p ∣ 2^t+1 → t ∣ n →
    r.Prime → r ∣ t → ¬ q ≡ 1 [MOD r] →
    5 ≤ d → ¬ 2 ∣ d → ¬ 3 ∣ d → d ∣ q-1 → q ∣ 2^d+1 →
    s.Prime → s ∣ d → s ∣ c → s ≡ 1 [MOD r] → d ∣ c*(c+1) →
    n ∣ 2^(n*m-1)-1 → m ∣ 2^(n*m)+1 → False

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07ea3eb89a1efbe5649b5bf114ac28af940f9589/reductions/oeis-a190638.R1.lean#L32-L59 (via LTS Wiki)
-- The first part of @ellisjr's key, exposing its intermediate congruence.
lemma extract (n : ℕ) (h : isTerm n) :
    2 ≤ n ∧ (2 : ZMod (2*n-1)) ^ (n*(2*n-1)) = -1 := by
  obtain ⟨hn1, h2⟩ := h
  simp only at h2
  obtain ⟨_, _, hyx⟩ := h2
  rcases Nat.eq_or_lt_of_le hn1 with h1 | hn2
  · subst h1; norm_num at hyx
  set m := 2 * n - 1 with hm
  set b := n * m with hb
  have hm3 : 3 ≤ m := by omega
  have hb2 : 2 ≤ b := by rw [hb]; nlinarith
  have hyx' : ((m) ^ (b - 1) - 1) % b = (2 ^ (b - 1) - 1) % b + n := by omega
  have hc := congrArg (Nat.cast : ℕ → ZMod m) hyx'
  have hmb : m ∣ b := Dvd.intro_left n rfl
  push_cast [cast_mod_dvd hmb] at hc
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_sub Nat.one_le_two_pow] at hc
  push_cast at hc
  rw [ZMod.natCast_self, zero_pow (by omega)] at hc
  have hn2' : (2 * n : ZMod m) = 1 := by
    have : 2 * n = m + 1 := by omega
    have h' := congrArg (Nat.cast : ℕ → ZMod m) this
    push_cast at h'
    rw [h', ZMod.natCast_self, zero_add]
  have hpow : (2 : ZMod m) ^ b = -1 := by
    have : b = (b - 1) + 1 := by omega
    rw [this, pow_succ]
    linear_combination (-2) * hc - hn2'
  exact ⟨hn2, hpow⟩

lemma neg_order {n m q : ℕ} (hb2 : ¬ 2 ∣ n*m) (hb3 : ¬ 3 ∣ n*m)
    (h : (2 : ZMod m) ^ (n*m) = -1) (hq : q.Prime) (hq' : q ∣ m) :
    ∃ d : ℕ, 5 ≤ d ∧ ¬ 2 ∣ d ∧ ¬ 3 ∣ d ∧ d ∣ q-1 ∧ d ∣ n*m ∧ q ∣ 2^d+1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hqm := hq'.trans (Nat.dvd_mul_left m n)
  have hn2 : q ≠ 2 := fun e => hb2 (e ▸ hqm)
  have hodd : Odd (n*m) := Nat.odd_iff.mpr (by omega)
  have hpow : (-2 : ZMod q) ^ (n*m) = 1 := by
    have ht := congrArg (ZMod.castHom hq' (ZMod q)) h
    rw [map_pow, map_neg, map_one, map_ofNat] at ht
    rw [hodd.neg_pow, ht, neg_neg]
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hz' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast hz
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz'
    exact hn2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  let d := orderOf (-2 : ZMod q)
  have hd : d ∣ n*m := orderOf_dvd_of_pow_eq_one hpow
  have hdq : d ∣ q-1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr hne))
  have hd2 : ¬ 2 ∣ d := fun h => hb2 (h.trans hd)
  have hd3 : ¬ 3 ∣ d := fun h => hb3 (h.trans hd)
  have hdo : Odd d := Nat.odd_iff.mpr (by omega)
  have hplus : q ∣ 2^d+1 := by
    have ht : (-2 : ZMod q) ^ d = 1 := pow_orderOf_eq_one _
    rw [hdo.neg_pow] at ht
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -ht
  refine ⟨d, ?_, hd2, hd3, hdq, hd, hplus⟩
  by_contra! hl
  have he : d = 1 := by omega
  rw [he] at hplus
  have heq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (show q ∣ 3 from hplus)
  exact hb3 (heq ▸ hqm)

lemma cofactor {m n q c d : ℕ} (hm : 2*n = m+1) (hc : m = c*q)
    (hd : d ∣ n*m) (hdq : d ∣ q-1) (hq : 1 ≤ q) :
    d ∣ c*(c+1) := by
  have hq1 : q ≡ 1 [MOD d] := (Nat.modEq_sub hq).of_dvd hdq
  have hmc : m ≡ c [MOD d] := by
    simpa only [← hc, mul_one] using hq1.mul_left c
  apply ((hmc.mul (hmc.add_right 1)).dvd_iff (dvd_refl d)).mp
  rw [← hm, mul_comm m, mul_assoc]
  exact hd.trans (Nat.dvd_mul_left _ _)

lemma departing {m r : ℕ} (hm : 0 < m) (h : ¬ m ≡ 1 [MOD r]) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ ¬ q ≡ 1 [MOD r] := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by
      intro e
      apply h
      rw [e])
    by_cases hqr : q ≡ 1 [MOD r]
    · obtain ⟨k,rfl⟩ := hqm
      have hk : 0 < k := Nat.pos_of_mul_pos_left hm
      have hlt : k < q*k := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hk
      have hkr : ¬ k ≡ 1 [MOD r] := by
        intro he
        exact h (by simpa using hqr.mul he)
      obtain ⟨p,hp,hpk,hpr⟩ := ih k hlt hk hkr
      exact ⟨p,hp,hpk.trans (Nat.dvd_mul_left k q),hpr⟩
    · exact ⟨q,hq,hqm,hqr⟩

lemma least_support {m n t : ℕ} (hm : 1 < m) (ht : 5 ≤ t) (htp : t ∣ m.minFac-1)
    (htb : t ∣ n*m) : t ∣ n := by
  have hp := Nat.minFac_prime hm.ne'
  have hlt : t < m.minFac := by
    have := hp.two_le
    have := Nat.le_of_dvd (by omega : 0 < m.minFac-1) htp
    omega
  have hc : t.Coprime m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hn
    obtain ⟨u,hu,hug⟩ := Nat.exists_prime_and_dvd hn
    have hu1 := Nat.minFac_le_of_dvd hu.two_le (hug.trans (Nat.gcd_dvd_right t m))
    have hu2 := Nat.le_of_dvd (by omega : 0 < t) (hug.trans (Nat.gcd_dvd_left t m))
    omega
  exact hc.dvd_of_dvd_mul_right htb

lemma floor_prime {p t : ℕ} (hp : p.Prime) (hp2 : ¬ 2 ∣ p)
    (ht : 5 ≤ t) (ht2 : ¬ 2 ∣ t) (ht3 : ¬ 3 ∣ t)
    (htp : t ∣ p-1) (hpw : p ∣ 2^t+1) : p = 11 ∨ 43 ≤ p := by
  by_cases large : 43 ≤ p
  · exact Or.inr large
  left
  have hp1 := hp.two_le
  have hbound : t ≤ 20 := by
    obtain ⟨k,hk⟩ := htp
    have hk2 : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp at hk <;> omega
    have := Nat.mul_le_mul_left t hk2
    omega
  interval_cases t <;> first | omega | (interval_cases p <;>
    (first | rfl | exact absurd htp (by decide) | exact absurd hpw (by decide)))
  
lemma no_eleven {n q t d : ℕ} (h : 2*n = 11*q+1)
    (hq : q.Prime) (hq3 : 3 < q) (ht : 5 ≤ t) (ht2 : ¬ 2 ∣ t)
    (htp : t ∣ 11-1) (htn : t ∣ n)
    (hd : 5 ≤ d) (hd2 : ¬ 2 ∣ d) (hd3 : ¬ 3 ∣ d) (hdc : d ∣ 11*(11+1))
    (hqd : q ∣ 2^d+1) : False := by
  have ht5 : t = 5 := by
    have := Nat.le_of_dvd (by decide : 0 < 11-1) htp
    interval_cases t <;> omega
  have hd11 : d = 11 := by
    have hc2 : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hd2).symm
    have hc3 : d.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hd3).symm
    have hc12 : d.Coprime (11+1) := (hc2.mul_right hc2).mul_right hc3
    exact ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp
      (hc12.dvd_of_dvd_mul_right hdc)).resolve_left (by omega)
  rw [hd11] at hqd
  have hf : q ∣ 3*683 := hqd
  rcases hq.dvd_mul.mp hf with h3 | h683
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 683)).mp h683
    rw [ht5] at htn
    omega

theorem main : H1 → H2 → OMA.R_oeis_a190638_R1.H2 := by
  intro h1 h2 n hn hn3
  obtain ⟨hn2,hpow⟩ := extract n hn
  have hn4 := key n hn
  let m := 2*n-1
  have hm : 2*n = m+1 := by unfold m; omega
  have hm1 : 1 < m := by omega
  have hb2 : ¬ 2 ∣ n*m := fun h => by
    rcases Nat.prime_two.dvd_mul.mp h with h|h <;> omega
  have hb3 : ¬ 3 ∣ n*m := fun h => by
    rcases Nat.prime_three.dvd_mul.mp h with h|h <;> omega
  have hn12 : n % 12 = 1 := by omega
  have hx : n ∣ 2^(n*m-1)-1 := by
    obtain ⟨_,hx,_,_⟩ := hn
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right n (2*n-1))] at hx
    exact Nat.dvd_of_mod_eq_zero hx
  have hy : m ∣ 2^(n*m)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [show (2 : ZMod m) ^ (n*m) = -1 from hpow, neg_add_cancel]
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm1.ne'
  have hpm : p ∣ m := Nat.minFac_dvd m
  obtain ⟨t,ht,ht2,ht3,htp,htb,hpt⟩ := neg_order hb2 hb3 hpow hp hpm
  have htn := least_support hm1 ht htp htb
  have hfloor := floor_prime hp (fun h => hb2 ((h.trans hpm).trans
    (Nat.dvd_mul_left m n))) ht ht2 ht3 htp hpt
  obtain ⟨r,hr,hrt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
  have hr2 : 2 < r := by
    have := hr.two_le
    by_contra! h
    exact ht2 ((show r = 2 by omega) ▸ hrt)
  have hrn := hrt.trans htn
  have hmr : ¬ m ≡ 1 [MOD r] := by
    intro he
    have hdiv : r ∣ m+1 := hm ▸ hrn.trans (Nat.dvd_mul_left _ 2)
    have hle := Nat.le_of_dvd (by decide : 0 < 1+1)
      (((he.add_right 1).dvd_iff (dvd_refl r)).mp hdiv)
    omega
  have hex := departing (by omega : 0 < m) hmr
  let q := Nat.find hex
  obtain ⟨hq,hqm,hqr⟩ := Nat.find_spec hex
  have hpq : p < q := by
    have hle : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqm
    refine lt_of_le_of_ne hle ?_
    intro he
    apply hqr
    change q ≡ 1 [MOD r]
    rw [← he]
    exact (Nat.modEq_sub hp.one_lt.le).of_dvd (hrt.trans htp)
  obtain ⟨c,hc0⟩ := hqm
  have hc : m = c*q := hc0.trans (mul_comm _ _)
  have hpc : p ∣ c := (hp.dvd_mul.mp (hc ▸ hpm : p ∣ c*q)).resolve_right
    (fun h => hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  obtain ⟨d,hd,hd2,hd3,hdq,hdb,hqd⟩ := neg_order hb2 hb3 hpow hq (show q ∣ m from ⟨c,hc0⟩)
  have hdc := cofactor hm hc hdb hdq hq.one_lt.le
  have hc43 : 43 ≤ c := by
    have hcpos : 0 < c := Nat.pos_of_mul_pos_right (by omega : 0 < c*q)
    have hle := Nat.le_of_dvd hcpos hpc
    have hp11 : 11 ≤ p := by omega
    by_contra! hlow
    have he : p = 11 := by omega
    have hc11 : c = 11 := by
      obtain ⟨k,hk⟩ := hpc
      by_cases h1 : k = 1
      · rw [hk, h1, mul_one, he]
      have hkp : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < p*k)
      have hkm : k ∣ m := by
        rw [hc,hk]
        exact (Nat.dvd_mul_left k p).trans (Nat.dvd_mul_right _ _)
      have hpk : p ≤ k := Nat.minFac_le_of_dvd (by omega) hkm
      rw [he] at hk
      omega
    rw [hc11] at hc hdc
    rw [he] at htp
    exact no_eleven (hm.trans (congrArg (·+1) hc)) hq (by omega) ht ht2 htp htn hd hd2 hd3 hdc hqd
  by_cases hcop : d.Coprime c
  · have hd1 := hcop.dvd_of_dvd_mul_left hdc
    have hdn : d ∣ n := by
      have hdq1 : q ≡ 1 [MOD d] := (Nat.modEq_sub hq.one_lt.le).of_dvd hdq
      have hcm : c*q ≡ c [MOD d] := by simpa using hdq1.mul_left c
      have hd2n : d ∣ 2*n := by
        rw [hm,hc]
        exact ((hcm.add_right 1).dvd_iff (dvd_refl d)).mpr hd1
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hd2).symm.dvd_of_dvd_mul_left hd2n
    obtain ⟨s,hs,hsd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have hsr : s ≠ r := by
      intro e
      apply hqr
      rw [e] at hsd
      exact (Nat.modEq_sub hq.one_lt.le).of_dvd (hsd.trans hdq)
    exact h1 n m p q c t r d s hn12 hm hc hc43 rfl hpc hpq hq ht htp hpt htn
      hr hrt hqr hd hd2 hd3 hdq hqd hs hsd hsr (hsd.trans hdn) hd1 hx hy
  · rw [Nat.coprime_iff_gcd_eq_one] at hcop
    obtain ⟨s,hs,hsg⟩ := Nat.exists_prime_and_dvd hcop
    have hsd := hsg.trans (Nat.gcd_dvd_left d c)
    have hsc := hsg.trans (Nat.gcd_dvd_right d c)
    have hsm : s ∣ m := by rw [hc]; exact hsc.trans (Nat.dvd_mul_right _ _)
    have hsq : s < q := by
      have := hq.two_le
      have := Nat.le_of_dvd (by omega : 0 < q-1) (hsd.trans hdq)
      omega
    have hsr : s ≡ 1 [MOD r] := by
      by_contra hn
      exact Nat.find_min hex hsq ⟨hs,hsm,hn⟩
    exact h2 n m p q c t r d s hn12 hm hc hc43 rfl hpc hpq hq ht htp hpt htn
      hr hrt hqr hd hd2 hd3 hdq hqd hs hsd hsc hsr hdc hx hy

end OMA.R_oeis_a190638_R1_H2_R1
