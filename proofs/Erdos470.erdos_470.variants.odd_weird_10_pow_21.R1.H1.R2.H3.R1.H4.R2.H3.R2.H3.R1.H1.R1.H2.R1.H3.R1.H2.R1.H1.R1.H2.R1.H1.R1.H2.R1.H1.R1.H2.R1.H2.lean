import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @kimihiro64
-- Extended from my PR 266715 using a third block of divisors.
-- The fixed prefix B is 49766871. Write the excess as a sum of
-- divisors, then remove them from the proper divisors.
-- The slot unpacking follows @bdolan02's approach in PR 231544.
-- The interval certificate, excess estimate and factor test are for this branch.

namespace OddWeird141067

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 17 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 49766871 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 19 41 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{17}, by decide, by decide⟩
  · exact ⟨{7, 11}, by decide, by decide⟩
  · exact ⟨{1, 7, 11}, by decide, by decide⟩
  · exact ⟨{3, 17}, by decide, by decide⟩
  · exact ⟨{3, 7, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 19}, by decide, by decide⟩
  · exact ⟨{7, 17}, by decide, by decide⟩
  · exact ⟨{1, 7, 17}, by decide, by decide⟩
  · exact ⟨{7, 19}, by decide, by decide⟩
  · exact ⟨{3, 7, 17}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 17}, by decide, by decide⟩
  · exact ⟨{1, 11, 17}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 19}, by decide, by decide⟩
  · exact ⟨{3, 11, 17}, by decide, by decide⟩
  · exact ⟨{1, 3, 11, 17}, by decide, by decide⟩
  · exact ⟨{3, 11, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 11, 19}, by decide, by decide⟩
  · exact ⟨{7, 11, 17}, by decide, by decide⟩
  · exact ⟨{1, 7, 11, 17}, by decide, by decide⟩
  · exact ⟨{7, 11, 19}, by decide, by decide⟩
  · exact ⟨{3, 7, 11, 17}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 11, 17}, by decide, by decide⟩
  · exact ⟨{3, 7, 11, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 11, 19}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 49766871) (gap : d + 16 ≤ k) : covers d (k + d) := by
  intro r lo hi
  by_cases h : r ≤ k
  · obtain ⟨s, total, ok⟩ := prev r lo h
    exact ⟨s, total, fun x hx => ⟨(ok x hx).1, (ok x hx).2.trans large.le⟩⟩
  obtain ⟨s, total, ok⟩ := prev (r - d) (by omega) (by omega)
  have fresh : d ∉ s := fun hd => (not_le_of_gt large) (ok d hd).2
  refine ⟨insert d s, ?_, ?_⟩
  · rw [Finset.sum_insert fresh, total]
    omega
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxs
  · exact ⟨div, le_rfl⟩
  exact ⟨(ok x hxs).1, (ok x hxs).2.trans large.le⟩

lemma block : covers 16588957 40784086 := by
  have c0 := seed
  have c1 := grow c0 (d := 23) (by decide) (by decide) (by decide)
  have c2 := grow c1 (d := 33) (by decide) (by decide) (by decide)
  have c3 := grow c2 (d := 77) (by decide) (by decide) (by decide)
  have c4 := grow c3 (d := 133) (by decide) (by decide) (by decide)
  have c5 := grow c4 (d := 253) (by decide) (by decide) (by decide)
  have c6 := grow c5 (d := 493) (by decide) (by decide) (by decide)
  have c7 := grow c6 (d := 969) (by decide) (by decide) (by decide)
  have c8 := grow c7 (d := 2001) (by decide) (by decide) (by decide)
  have c9 := grow c8 (d := 3927) (by decide) (by decide) (by decide)
  have c10 := grow c9 (d := 7429) (by decide) (by decide) (by decide)
  have c11 := grow c10 (d := 14421) (by decide) (by decide) (by decide)
  have c12 := grow c11 (d := 28101) (by decide) (by decide) (by decide)
  have c13 := grow c12 (d := 52003) (by decide) (by decide) (by decide)
  have c14 := grow c13 (d := 103037) (by decide) (by decide) (by decide)
  have c15 := grow c14 (d := 196707) (by decide) (by decide) (by decide)
  have c16 := grow c15 (d := 374187) (by decide) (by decide) (by decide)
  have c17 := grow c16 (d := 721259) (by decide) (by decide) (by decide)
  have c18 := grow c17 (d := 975821) (by decide) (by decide) (by decide)
  have c19 := grow c18 (d := 2163777) (by decide) (by decide) (by decide)
  have c20 := grow c19 (d := 2369851) (by decide) (by decide) (by decide)
  have c21 := grow c20 (d := 2619309) (by decide) (by decide) (by decide)
  have c22 := grow c21 (d := 2927463) (by decide) (by decide) (by decide)
  have c23 := grow c22 (d := 4524261) (by decide) (by decide) (by decide)
  have c24 := grow c23 (d := 7109553) (by decide) (by decide) (by decide)
  have c25 := grow c24 (d := 16588957) (by decide) (by decide) (by decide)
  exact c25

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 141067 ≤ p) :
    p.Coprime 49766871 := by
  rw [show 49766871 = 3 * 7 * 11 * 17 * 19 * 23 * 29 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 29 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  exact (((((((h 3 (by decide) (by decide)).mul_right (h 7 (by decide) (by decide))).mul_right (h 11 (by decide) (by decide))).mul_right (h 17 (by decide) (by decide))).mul_right (h 19 (by decide) (by decide))).mul_right (h 23 (by decide) (by decide))).mul_right (h 29 (by decide) (by decide)))

lemma sigma_prime {p : ℕ} (hp : p.Prime) : (∑ d ∈ p.divisors, d) = p + 1 := by
  have h : (∑ d ∈ (p ^ 1).divisors, d) = ∑ i ∈ Finset.range (1 + 1), p ^ i :=
    Nat.sum_divisors_prime_pow hp
  simpa [Finset.sum_range_succ, Nat.add_comm] using h

set_option maxHeartbeats 1000000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 49766871, d) = 99532800 := by
  rw [show 49766871 = 3 * 7 * 11 * 17 * 19 * 23 * 29 by decide,
    (show Nat.Coprime (3 * 7 * 11 * 17 * 19 * 23) 29 by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 7 * 11 * 17 * 19) 23 by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 7 * 11 * 17) 19 by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 7 * 11) 17 by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 7) 11 by decide).sum_divisors_mul,
    (show Nat.Coprime (3) 7 by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 11 by norm_num),
    sigma_prime (show Nat.Prime 17 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    sigma_prime (show Nat.Prime 29 by norm_num)]
  <;> norm_num

-- If the excess is six, one factor has a prescribed residue modulo 9923.
set_option maxHeartbeats 2000000 in
lemma residue {x y : ℕ} (hl : 141067 ≤ x) (hu : x ≤ 420987)
    (he : 6 + 942 * (x * y) = 99532800 * (x + y + 1))
    (dv : 9923 ∣ 157 * x - 16588800) : False := by
  obtain ⟨k, hk⟩ := dv
  have ht : ∃ t : ℕ, x = 9923 * t + 7316 := by
    refine ⟨6510 * k + 10883108 - 103 * x, ?_⟩
    omega
  obtain ⟨t, ht⟩ := ht
  have lo : 14 ≤ t := by omega
  have hi : t ≤ 41 := by omega
  rw [ht] at he
  clear hk hl hu ht
  interval_cases t <;> norm_num at he <;> omega

set_option maxHeartbeats 2000000 in
lemma not_six {p q : ℕ} (lo : 141067 ≤ p) (ord : p ≤ q) (hi : q ≤ 420987)
    (he : 6 + 942 * (p * q) = 99532800 * (p + q + 1)) : False := by
  have h1 : 16588800 ≤ 157 * p := by omega
  have h2 : 16588800 ≤ 157 * q := by omega
  have eqn : (157 * p - 16588800) * (157 * q - 16588800) =
      9923 * 27732630241 := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_sub]
    ring_nf
    omega
  have hd : 9923 ∣ (157 * p - 16588800) * (157 * q - 16588800) :=
    ⟨27732630241, eqn⟩
  rcases (show Nat.Prime 9923 by norm_num).dvd_mul.mp hd with h | h
  · exact residue lo (ord.trans hi) he h
  · exact residue (x := q) (y := p) (lo.trans ord) hi (by rw [mul_comm q p, add_comm q p]; exact he) h

set_option maxHeartbeats 1000000 in
lemma pieces {p E : ℕ} (lo : 141067 ≤ p) (hi : p ≤ 420987)
    (small : 17 ≤ E) (big : E ≤ 40784086 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 49766871) ∧ (∀ i ∈ b, i ∣ 49766871) := by
  by_cases h : E ≤ 40784086
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 17) / p
  let r := (E - 17) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 17 := Nat.mod_add_div _ _
  have lk : 17 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 16 by omega)
    omega
  have uk : k ≤ 40784086 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 40784087 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 17) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 141067 ≤ p) (lt : p < q) (hi : q ≤ 420987)
    (small : 17 ≤ E) (big : E ≤ 67000000 * p) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 49766871) ∧ (∀ i ∈ b, i ∣ 49766871) ∧ (∀ i ∈ c, i ∣ 49766871) := by
  by_cases low : E ≤ 40784086 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  obtain ⟨b, hb, db⟩ := block 30000000 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 17 ≤ E - 30000000 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 49766871) : p * i ∈ (49766871 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 49766871 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 141067 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (49766871 * p * q).properDivisors, d) = 49766871 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 49766871) ∧ (∀ i ∈ b, i ∣ 49766871) ∧ (∀ i ∈ c, i ∣ 49766871)) :
    Nat.Pseudoperfect (49766871 * p * q) := by
  have pp := hp.pos
  have pq := hq.pos
  obtain ⟨a, b, c, hsum, da, db, dc⟩ := ha
  let u := b.image (fun i => p * i)
  let v := c.image (fun i => q * i)
  have np := hp.coprime_iff_not_dvd.mp (base_coprime hp lo)
  have nq := hq.coprime_iff_not_dvd.mp (base_coprime hq (lo.trans lt.le))
  have du : Disjoint a u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact np (dvd_trans (dvd_mul_right p j) (da _ hi))
  have dv : Disjoint (a ∪ u) v := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    have hqi : q ∣ i := ⟨j, hj.symm⟩
    rcases Finset.mem_union.mp hi with ha | hu
    · exact nq (dvd_trans hqi (da i ha))
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    rcases hq.dvd_mul.mp hqi with bad | good
    · exact (Nat.not_dvd_of_pos_of_lt pp lt) bad
    exact nq (dvd_trans good (db k hk))
  have sub : (a ∪ u) ∪ v ⊆ (49766871 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 49766871 < 49766871 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 49766871 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (49766871 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 141067 ≤ p) (lt : p < q) : ¬ Nat.Weird (49766871 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp lo).symm
  have hq' : (49766871 * p).Coprime q :=
    ((base_coprime hq (lo.trans lt.le)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (49766871 * p * q).divisors, d) = 99532800 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 49766871 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 49766871 * p * q < ∑ d ∈ (49766871 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 942 * (p * q) = 99532800 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 141067 * p + 141067 * q ≤ p * q + 141067 * 141067 := by
    nlinarith [show 141067 ≤ q from lo.trans lt.le]
  have hi : q ≤ 420987 := by omega
  have big : E ≤ 67000000 * p := by omega
  have ne : E ≠ 6 := by
    intro eq
    apply not_six lo lt.le hi
    rw [eq] at he
    exact he
  apply hw.2
  apply remove_pieces hp hq lo lt hE
  by_cases tiny : E = 12
  · subst E
    exact ⟨{1, 11}, ∅, ∅, by simp, by decide, by simp, by simp⟩
  have six : 6 ∣ E := by
    have hsub : E = 99532800 * (p + q + 1) - 942 * (p * q) := by omega
    rw [hsub]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)
  obtain ⟨k, hk⟩ := six
  exact three_blocks lo lt hi (by omega) big

lemma tail {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 141067 ≤ p) (lt : p < q) (ha : 0 < a) (hb : 0 < b)
    (bound : 49766871 * p ^ a * q ^ b < 10 ^ 21) :
    ¬ Nat.Weird (49766871 * p ^ a * q ^ b) := by
  have high : 141067 ≤ q := lo.trans lt.le
  have mono : ∀ (x k i : ℕ), 141067 ≤ x → i ≤ k → 141067 ^ i ≤ x ^ k := by
    intro x k i hx hi
    exact (Nat.pow_le_pow_left hx i).trans (Nat.pow_le_pow_right (by omega) hi)
  have e1 : a = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 49766871 (mono p a 2 lo (by omega)))
      (mono q b 1 high hb)
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 49766871 * 141067 ^ 2 * 141067 ^ 1 by decide))
      (hv.trans_lt bound)
  have e2 : b = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 49766871 (mono p a 1 lo ha))
      (mono q b 2 high (by omega))
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 49766871 * 141067 ^ 1 * 141067 ^ 2 by decide))
      (hv.trans_lt bound)
  rw [e1, e2, pow_one, pow_one]
  exact two_primes hp hq lo lt

end OddWeird141067

set_option maxHeartbeats 2000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (7, 1, true), (11, 1, true), (17, 1, true), (19, 1, true), (23, 1, true), (29, 1, true)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 141067) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨s0, htail, hlen⟩ _ n hlt hw _
  rcases List.forall₂_cons_left_iff.mp s0 with ⟨⟨x0, e0⟩, xs0, h0, s1, rfl⟩
  have hx0 : x0 = 3 := h0.2.1.symm
  have he0 : e0 = 1 := (h0.2.2.2 rfl).symm
  subst x0
  subst e0
  rcases List.forall₂_cons_left_iff.mp s1 with ⟨⟨x1, e1⟩, xs1, h1, s2, rfl⟩
  have hx1 : x1 = 7 := h1.2.1.symm
  have he1 : e1 = 1 := (h1.2.2.2 rfl).symm
  subst x1
  subst e1
  rcases List.forall₂_cons_left_iff.mp s2 with ⟨⟨x2, e2⟩, xs2, h2, s3, rfl⟩
  have hx2 : x2 = 11 := h2.2.1.symm
  have he2 : e2 = 1 := (h2.2.2.2 rfl).symm
  subst x2
  subst e2
  rcases List.forall₂_cons_left_iff.mp s3 with ⟨⟨x3, e3⟩, xs3, h3, s4, rfl⟩
  have hx3 : x3 = 17 := h3.2.1.symm
  have he3 : e3 = 1 := (h3.2.2.2 rfl).symm
  subst x3
  subst e3
  rcases List.forall₂_cons_left_iff.mp s4 with ⟨⟨x4, e4⟩, xs4, h4, s5, rfl⟩
  have hx4 : x4 = 19 := h4.2.1.symm
  have he4 : e4 = 1 := (h4.2.2.2 rfl).symm
  subst x4
  subst e4
  rcases List.forall₂_cons_left_iff.mp s5 with ⟨⟨x5, e5⟩, xs5, h5, s6, rfl⟩
  have hx5 : x5 = 23 := h5.2.1.symm
  have he5 : e5 = 1 := (h5.2.2.2 rfl).symm
  subst x5
  subst e5
  rcases List.forall₂_cons_left_iff.mp s6 with ⟨⟨x6, e6⟩, xs6, h6, s7, rfl⟩
  have hx6 : x6 = 29 := h6.2.1.symm
  have he6 : e6 = 1 := (h6.2.2.2 rfl).symm
  subst x6
  subst e6
  rcases List.forall₂_nil_left_iff.mp s7 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gap, _, hq, _, hb, _⟩ := htail
  have hn : n = 49766871 * p ^ a * q ^ b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw
  exact OddWeird141067.tail hp hq lo (by omega) ha hb hlt hw

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  exact fun _ => close_case
