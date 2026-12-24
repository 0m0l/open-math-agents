import OMAReductions.R_oeis_a228947_R1_H3_R1

-- Reduction oeis-a228947.R1.H3.R1.H2.R3 of step oeis-a228947.R1.H3.R1.H2
-- Credit: @TexanJimBo

/-!
# A228947. Recovering exponents from the other prime powers

For every p dividing m, test the orders of q modulo p for q in the support.
The order test in @joce's note 1044516 for four primes motivates this argument.
If none of the nontrivial orders divides its corresponding divisor count, the
only contributions to the p-adic valuation of σ(m²) are from q ≡ 1 mod p.
Lifting the exponent gives a sum w involving only the other exponents.
Writing P = rad(m) and F = φ(P), we prove

    2 v_p(m) ≤ w,      1 + w = 2 v_p(m) + v_p(P + F).

H1 retains this restriction for every prime when 5 does not divide m.

At 5 all nontrivial orders are even. Write m = 5^a u. Both remaining tests
use u alone, eliminating the unbounded exponent a from the search.
In H2 a single length is divisible by 5^w, so it is at least 25.
In H3 at least two lengths contribute. Then 25 divides F, so w = 2a.
In either case the last equation to exclude has the form

    5^(2a-1) (25 σ(u²) - 20 u² - 16 φ(u²)) = σ(u²).

The use of a scalar equation after removing a prime was developed in parallel
with the work on the sibling step for 3 dividing m.
-/

namespace OMA.R_oeis_a228947_R1_H3_R1_H2_R3

open ArithmeticFunction

def H1 : Prop := ∀ m : ℕ, Odd m → 4 ≤ m.primeFactors.card → ¬ 3 ∣ m → ¬ 5 ∣ m →
    (∃ p ∈ m.primeFactors, p % 3 = 1) →
    (∀ p ∈ m.primeFactors,
      (∃ q ∈ m.primeFactors, 1 < orderOf (q : ZMod p) ∧
        orderOf (q : ZMod p) ∣ 2 * m.factorization q + 1 ∧ orderOf (q : ZMod p) ∣ p - 1) ∨
      (let w := ∑ q ∈ m.primeFactors,
         if p ∣ q - 1 then padicValNat p (2 * m.factorization q + 1) else 0
       2 * m.factorization p ≤ w ∧
       1 + w = 2 * m.factorization p +
         ((∏ q ∈ m.primeFactors, q) + ∏ q ∈ m.primeFactors, (q - 1)).factorization p)) →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H2 : Prop := ∀ u : ℕ, Odd u → 3 ≤ u.primeFactors.card → ¬ 3 ∣ u → ¬ 5 ∣ u →
    (∃ p ∈ u.primeFactors, p % 3 = 1) →
    let w := ∑ q ∈ u.primeFactors, if 5 ∣ q - 1 then padicValNat 5 (2 * u.factorization q + 1) else 0
    let c := (5 * (∏ q ∈ u.primeFactors, q) + 4 * ∏ q ∈ u.primeFactors, (q - 1)).factorization 5
    let S := ArithmeticFunction.sigma 1 (u ^ 2)
    1 ≤ c → c < w → Odd (w - c) →
    (∃ q ∈ u.primeFactors, 5 ∣ q - 1 ∧ 5 ^ w ∣ 2 * u.factorization q + 1) →
    5 ^ (w - c) * (25 * S - (20 * u ^ 2 + 16 * Nat.totient (u ^ 2))) ≠ S

def H3 : Prop := ∀ u : ℕ, Odd u → 3 ≤ u.primeFactors.card → ¬ 3 ∣ u → ¬ 5 ∣ u →
    (∃ p ∈ u.primeFactors, p % 3 = 1) →
    let w := ∑ q ∈ u.primeFactors, if 5 ∣ q - 1 then padicValNat 5 (2 * u.factorization q + 1) else 0
    let S := ArithmeticFunction.sigma 1 (u ^ 2)
    2 ≤ w → Even w →
    (∃ q ∈ u.primeFactors, ∃ r ∈ u.primeFactors, q ≠ r ∧
      5 ∣ q - 1 ∧ 5 ∣ 2 * u.factorization q + 1 ∧
      5 ∣ r - 1 ∧ 5 ∣ 2 * u.factorization r + 1) →
    5 ^ (w - 1) * (25 * S - (20 * u ^ 2 + 16 * Nat.totient (u ^ 2))) ≠ S

lemma geom_pos (q : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < ∑ i ∈ Finset.range n, q ^ i :=
  Finset.sum_pos' (fun _ _ => by omega) ⟨0, Finset.mem_range.mpr hn, by simp⟩

lemma order_one_of_geom {p q n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p ∣ ∑ i ∈ Finset.range n, q ^ i)
    (hu : ¬ (1 < orderOf (q : ZMod p) ∧ orderOf (q : ZMod p) ∣ n ∧
      orderOf (q : ZMod p) ∣ p - 1)) : p ∣ q - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hc := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hc
  have hpow : (q : ZMod p) ^ n = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hc, zero_mul]
  have h0 : (q : ZMod p) ≠ 0 := by
    intro he
    rw [he, zero_pow hn.ne'] at hpow
    exact zero_ne_one hpow
  have hd' := orderOf_dvd_of_pow_eq_one hpow
  have hpos := Nat.pos_of_dvd_of_pos hd' hn
  have hle : ¬ 1 < orderOf (q : ZMod p) :=
    fun h => hu ⟨h, hd', ZMod.orderOf_dvd_card_sub_one h0⟩
  have he : (q : ZMod p) = 1 := orderOf_eq_one_iff.mp (by omega)
  exact ((ZMod.natCast_eq_natCast_iff 1 q p).mp (by rw [Nat.cast_one, he])).dvd'

lemma geom_lte {p q n : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q.Prime)
    (hn : 0 < n) (h : p ∣ q - 1) :
    padicValNat p (∑ i ∈ Finset.range n, q ^ i) = padicValNat p n := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hq1 := hq.one_lt
  have hx : ¬ p ∣ q := by
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
    have hl := Nat.le_of_dvd (by omega : 0 < q - 1) h
    omega
  have hlt := padicValNat.pow_sub_pow (p := p) ho hq1 h hx (n := n) hn.ne'
  rw [one_pow, ← geom_sum_mul_of_one_le hq1.le,
    padicValNat.mul (geom_pos q hn).ne' (by omega)] at hlt
  omega

lemma rad_order {m p : ℕ} (hp : p ∈ m.primeFactors) :
    (∏ q ∈ m.primeFactors, q).factorization p = 1 := by
  rw [Nat.factorization_prod (fun _ hq => (Nat.prime_of_mem_primeFactors hq).ne_zero),
    Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem p hp]
  · exact (Nat.prime_of_mem_primeFactors hp).factorization_self
  · intro q hq hne
    exact Nat.factorization_eq_zero_of_not_dvd <| fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mp h).symm

lemma local_balance {m : ℕ} (ho : Odd m)
    (h : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) (p : ℕ) (hp : p ∈ m.primeFactors) :
    (∃ q ∈ m.primeFactors, 1 < orderOf (q : ZMod p) ∧
      orderOf (q : ZMod p) ∣ 2 * m.factorization q + 1 ∧ orderOf (q : ZMod p) ∣ p - 1) ∨
    (let w := ∑ q ∈ m.primeFactors, if p ∣ q - 1 then padicValNat p (2 * m.factorization q + 1) else 0
     2 * m.factorization p ≤ w ∧
     1 + w = 2 * m.factorization p +
       ((∏ q ∈ m.primeFactors, q) + ∏ q ∈ m.primeFactors, (q - 1)).factorization p) := by
  refine or_iff_not_imp_left.mpr fun hno => ?_
  have hm := ho.pos.ne'
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hop := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hp)
  let P := ∏ q ∈ m.primeFactors, q
  let F := ∏ q ∈ m.primeFactors, (q - 1)
  let w := ∑ q ∈ m.primeFactors, if p ∣ q - 1 then padicValNat p (2 * m.factorization q + 1) else 0
  have hw : (sigma 1 (m ^ 2)).factorization p = w := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hm),
      Nat.primeFactors_pow m (by decide : 2 ≠ 0)]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
    rw [Nat.factorization_prod (fun q _ => (geom_pos q (Nat.succ_pos _)).ne'),
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Nat.factorization_def _ hpp]
    split
    next hd => exact geom_lte hpp hop (Nat.prime_of_mem_primeFactors hq) (Nat.succ_pos _) hd
    next hd =>
      exact padicValNat.eq_zero_of_not_dvd fun hd' =>
        hd (order_one_of_geom hpp (Nat.succ_pos _) hd' fun hx => hno ⟨q,hq,hx⟩)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ hq =>
    (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hPF : P + F ≠ 0 := by omega
  have he : sigma 1 (m ^ 2) * P = m ^ 2 * (P + F) := by
    have ht := Nat.totient_mul_prod_primeFactors (m ^ 2)
    rw [Nat.primeFactors_pow m (by decide : 2 ≠ 0)] at ht
    rw [h, add_mul, mul_add, show Nat.totient (m ^ 2) * P = m ^ 2 * F from ht]
  have hb := congrArg (fun x : ℕ => x.factorization p) he
  rw [Nat.factorization_mul (sigma_pos 1 _ (pow_ne_zero 2 hm)).ne' hP,
    Nat.factorization_mul (pow_ne_zero 2 hm) hPF, Finsupp.add_apply, Finsupp.add_apply,
    hw, show P.factorization p = 1 from rad_order hp, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul] at hb
  have ha := hpp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)
  have hF : p ∣ F := by
    by_contra hnd
    have hz : w = 0 := Finset.sum_eq_zero fun q hq => if_neg fun hd =>
      hnd (dvd_trans hd (Finset.dvd_prod_of_mem (fun r => r - 1) hq))
    omega
  have hP' : p ∣ P := Finset.dvd_prod_of_mem (fun r => r) hp
  have hk := hpp.factorization_pos_of_dvd hPF (dvd_add hP' hF)
  change 2 * m.factorization p ≤ w ∧ 1 + w = 2 * m.factorization p + (P + F).factorization p
  omega

lemma five_balance {m : ℕ} (ho : Odd m) (hd : 5 ∣ m)
    (h : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    let a := m.factorization 5
    let u := m / 5 ^ a
    let w := ∑ q ∈ u.primeFactors, if 5 ∣ q - 1 then padicValNat 5 (2 * u.factorization q + 1) else 0
    let c := (5 * (∏ q ∈ u.primeFactors, q) + 4 * ∏ q ∈ u.primeFactors, (q - 1)).factorization 5
    2 * a ≤ w ∧ 1 + w = 2 * a + c := by
  have h5 : Nat.Prime 5 := by decide
  have hm := ho.pos.ne'
  let a := m.factorization 5
  let u := m / 5 ^ a
  have ha : 0 < a := h5.factorization_pos_of_dvd hm hd
  have hu : ¬ 5 ∣ u := Nat.not_dvd_ordCompl h5 hm
  have hu0 : 0 < u := Nat.ordCompl_pos 5 hm
  have hn : 5 ∉ u.primeFactors := fun hq => hu (Nat.dvd_of_mem_primeFactors hq)
  have hf : m.primeFactors = insert 5 u.primeFactors := by
    have hmu : 5 ^ a * u = m := Nat.ordProj_mul_ordCompl_eq_self _ _
    calc
      _ = (5 ^ a * u).primeFactors := congrArg Nat.primeFactors hmu.symm
      _ = _ := by
        rw [Nat.primeFactors_mul (by positivity) hu0.ne',
          Nat.primeFactors_prime_pow ha.ne' h5, Finset.singleton_union]
  have hb := local_balance ho h 5 (Nat.mem_primeFactors.mpr ⟨h5,hd,hm⟩)
  rcases hb with ⟨q,_,hlt,h₁,h₂⟩ | hb
  · have hcop : Nat.Coprime (2 * m.factorization q + 1) (5 - 1) :=
      (Nat.coprime_two_right.mpr (show Odd (2 * m.factorization q + 1) from
        ⟨_,rfl⟩)).pow_right 2
    have he := Nat.dvd_gcd h₁ h₂
    rw [hcop.gcd_eq_one, Nat.dvd_one] at he
    omega
  · have hs : (∑ q ∈ u.primeFactors, if 5 ∣ q - 1 then padicValNat 5 (2 * m.factorization q + 1) else 0) =
        ∑ q ∈ u.primeFactors, if 5 ∣ q - 1 then padicValNat 5 (2 * u.factorization q + 1) else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hne : q ≠ 5 := by rintro rfl; contradiction
      have hu' : u.factorization = m.factorization.erase 5 := Nat.factorization_ordCompl m 5
      rw [hu', Finsupp.erase_ne hne]
    dsimp only at hb
    rw [hf, Finset.sum_insert hn, if_neg (by decide : ¬ 5 ∣ 5 - 1), zero_add, hs,
      Finset.prod_insert hn, Finset.prod_insert hn] at hb
    exact hb

lemma one_or_two {s : Finset ℕ} {f : ℕ → ℕ} (h : 0 < ∑ q ∈ s, f q) :
    (∃ q ∈ s, f q = ∑ r ∈ s, f r) ∨
    (∃ q ∈ s, ∃ r ∈ s, q ≠ r ∧ 0 < f q ∧ 0 < f r) := by
  obtain ⟨q,hq,hval⟩ : ∃ q ∈ s, 0 < f q := by
    by_contra! hh
    have hz : ∑ q ∈ s, f q = 0 := Finset.sum_eq_zero fun i hi => by have := hh i hi; omega
    omega
  by_cases ht : ∃ r ∈ s, q ≠ r ∧ 0 < f r
  · obtain ⟨r,hr,hne,hval'⟩ := ht
    exact Or.inr ⟨q,hq,r,hr,hne,hval,hval'⟩
  · refine Or.inl ⟨q,hq, (Finset.sum_eq_single_of_mem q hq ?_).symm⟩
    exact fun r hr hne => Nat.eq_zero_of_not_pos fun hpos => ht ⟨r,hr,hne.symm,hpos⟩

lemma two_force_one {u q r : ℕ} (hu : ¬ 5 ∣ u) (hq : q ∈ u.primeFactors)
    (hr : r ∈ u.primeFactors) (hne : q ≠ r) (hd : 5 ∣ q - 1) (he : 5 ∣ r - 1) :
    (5 * (∏ i ∈ u.primeFactors, i) + 4 * ∏ i ∈ u.primeFactors, (i - 1)).factorization 5 = 1 := by
  let P := ∏ i ∈ u.primeFactors, i
  let F := ∏ i ∈ u.primeFactors, (i - 1)
  have hP : ¬ 5 ∣ P := fun h => hu (h.trans (Nat.prod_primeFactors_dvd u))
  have hF : 5 * 5 ∣ F := by
    have hs : ({q,r} : Finset ℕ) ⊆ u.primeFactors := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hq
      · exact hr
    refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ (fun i => i - 1) hs)
    rw [Finset.prod_pair hne]
    exact mul_dvd_mul hd he
  have h5 : Nat.Prime 5 := by decide
  obtain ⟨b,hb⟩ := hF
  have hfact : 5 * P + 4 * F = 5 * (P + 5 * (4 * b)) := by rw [hb]; ring
  have hnd : ¬ 5 ∣ P + 5 * (4 * b) := by omega
  have hpos : P + 5 * (4 * b) ≠ 0 := by omega
  change (5 * P + 4 * F).factorization 5 = 1
  rw [hfact, Nat.factorization_mul (by decide) hpos, Finsupp.add_apply,
    h5.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnd]

lemma strip_five {a u : ℕ} (ha : 0 < a) (hu : ¬ 5 ∣ u)
    (h : sigma 1 ((5 ^ a * u) ^ 2) = (5 ^ a * u) ^ 2 + Nat.totient ((5 ^ a * u) ^ 2)) :
    let S := sigma 1 (u ^ 2)
    5 ^ (2 * a - 1) * (25 * S - (20 * u ^ 2 + 16 * Nat.totient (u ^ 2))) = S := by
  have h5 : Nat.Prime 5 := by decide
  have hc := ((h5.coprime_iff_not_dvd.mpr hu).pow_left a).pow 2 2
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime hc, Nat.totient_mul hc,
    ← pow_mul, mul_comm a 2, sigma_one_apply_prime_pow h5,
    Nat.totient_prime_pow h5 (by omega)] at h
  have hg := geom_sum_mul_add (4 : ℕ) (2 * a + 1)
  have hp : (5 : ℕ) ^ (2 * a) = 5 ^ (2 * a - 1) * 5 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  change (∑ i ∈ Finset.range (2 * a + 1), 5 ^ i) * 4 + 1 = 5 ^ (2 * a + 1) at hg
  rw [pow_succ, hp] at hg
  rw [hp] at h
  dsimp only
  rw [Nat.mul_sub]
  apply Nat.sub_eq_of_eq_add
  norm_num at h
  linarith only [h, congrArg (fun z : ℕ => z * sigma 1 (u ^ 2)) hg]

lemma contribution {u q : ℕ}
    (h : 0 < if 5 ∣ q - 1 then padicValNat 5 (2 * u.factorization q + 1) else 0) :
    5 ∣ q - 1 ∧ 5 ∣ 2 * u.factorization q + 1 := by
  split at h
  next hd =>
    refine ⟨hd, ?_⟩
    by_contra he
    rw [padicValNat.eq_zero_of_not_dvd he] at h
    omega
  next => omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a228947_R1_H3_R1.H2 := by
  intro h₁ h₂ h₃ m ho hc h3 hex he
  by_cases hd : 5 ∣ m
  swap
  · exact h₁ m ho hc h3 hd hex (local_balance ho he) he
  have h5 : Nat.Prime 5 := by decide
  have hm := ho.pos.ne'
  let a := m.factorization 5
  let u := m / 5 ^ a
  have ha : 0 < a := h5.factorization_pos_of_dvd hm hd
  have hu : ¬ 5 ∣ u := Nat.not_dvd_ordCompl h5 hm
  have hu0 : 0 < u := Nat.ordCompl_pos 5 hm
  have hud : u ∣ m := Nat.ordCompl_dvd m 5
  have hu3 : ¬ 3 ∣ u := fun h => h3 (h.trans hud)
  have huo := Odd.of_dvd_nat ho hud
  have hn : 5 ∉ u.primeFactors := fun hq => hu (Nat.dvd_of_mem_primeFactors hq)
  have hmu : 5 ^ a * u = m := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hf : m.primeFactors = insert 5 u.primeFactors := by
    calc
      _ = (5 ^ a * u).primeFactors := congrArg Nat.primeFactors hmu.symm
      _ = _ := by
        rw [Nat.primeFactors_mul (by positivity) hu0.ne',
          Nat.primeFactors_prime_pow ha.ne' h5, Finset.singleton_union]
  have huc : 3 ≤ u.primeFactors.card := by
    rw [hf, Finset.card_insert_of_notMem hn] at hc
    omega
  have hue : ∃ p ∈ u.primeFactors, p % 3 = 1 := by
    obtain ⟨p,hp,hr⟩ := hex
    rw [hf, Finset.mem_insert] at hp
    exact ⟨p,hp.resolve_left (by omega),hr⟩
  let f := fun q : ℕ => if 5 ∣ q - 1 then padicValNat 5 (2 * u.factorization q + 1) else 0
  let w := ∑ q ∈ u.primeFactors, f q
  let c := (5 * (∏ q ∈ u.primeFactors, q) + 4 * ∏ q ∈ u.primeFactors, (q - 1)).factorization 5
  have hb : 2 * a ≤ w ∧ 1 + w = 2 * a + c := five_balance ho hd he
  have hs := strip_five ha hu (by rw [hmu]; exact he)
  have hw : 0 < w := by omega
  rcases one_or_two (s := u.primeFactors) (f := f) hw with ⟨q,hq,hval⟩ | ⟨q,hq,r,hr,hne,hq',hr'⟩
  · change f q = w at hval
    have hq' := (contribution (u := u) (q := q) (show 0 < f q by omega)).1
    have hpow : 5 ^ w ∣ 2 * u.factorization q + 1 := by
      unfold f at hval
      rw [if_pos hq'] at hval
      apply (h5.pow_dvd_iff_le_factorization (by omega)).mpr
      rw [Nat.factorization_def _ h5, hval]
    have hh := h₂ u huo huc hu3 hu hue
    change 1 ≤ c → c < w → Odd (w - c) → _ at hh
    specialize hh (by omega) (by omega) ⟨a-1, by omega⟩ ⟨q,hq,hq',hpow⟩
    rw [show 2 * a - 1 = w - c by omega] at hs
    exact hh hs
  · obtain ⟨hdq,heq⟩ := contribution (u := u) (q := q) hq'
    obtain ⟨hdr,her⟩ := contribution (u := u) (q := r) hr'
    have hc1 : c = 1 := two_force_one hu hq hr hne hdq hdr
    have hh := h₃ u huo huc hu3 hu hue
    change 2 ≤ w → Even w → _ at hh
    specialize hh (by omega) ⟨a, by omega⟩ ⟨q,hq,r,hr,hne,hdq,heq,hdr,her⟩
    rw [show 2 * a - 1 = w - 1 by omega] at hs
    exact hh hs

end OMA.R_oeis_a228947_R1_H3_R1_H2_R3
