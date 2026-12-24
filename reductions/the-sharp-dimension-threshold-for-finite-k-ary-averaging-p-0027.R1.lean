import OMAStatements.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027

-- Reduction the-sharp-dimension-threshold-for-finite-k-ary-averaging-p-0027.R1
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write m(k) = k + S(k) + 1 - delta(k). Proved here, with no gaps:
-- * (necessity, every k and n) if x is mixable then rad(G(v)) divides k. If a prime p divides G(v)
--   but not k, every entry of x lies in b + c*p*Z_(p) with b = mean + c * v_0, the moves keep this
--   (division by k is allowed in Z_(p)) and keep the sum, so a constant end state would be the
--   mean, which is not of that form since p does not divide v_0 (v is primitive).
-- * (n = k + 1 is never good, every k >= 2) with k + 1 entries a move leaves one entry e out, and the
--   new common value equals the mean exactly when e does; so "no entry equals the mean" is kept by
--   every move and such an x is never mixable. x = (2, -(k+1), 1, ..., 1) has mean 0, G(v) = 1.
-- * k + 2 <= m(k), since S(k) >= 2 and delta(k) <= 1.
-- Hence the target follows from sufficiency at and above m(k) (H1) and failure strictly between
-- k + 1 and m(k) (H2). For k = 2, m(2) = 4 and H2 is empty there.

namespace OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1

open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027

/-- Sufficiency at and above the threshold `m(k) = k + S(k) + 1 - δ(k)`: if `rad (G v)` divides `k`,
then `x` is mixable. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, k + Sk k + 1 - delta k ≤ n →
    ∀ x : Fin n → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin n → ℤ, IsPrimitiveVector x v →
      rad (G v) ∣ k → Mixable k x

/-- Failure strictly between `k + 1` and the threshold: no `n` with `k + 2 ≤ n < m(k)` is good.
(The case `n = k + 1` is proved below.) -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, k + 2 ≤ n → n < k + Sk k + 1 - delta k → ¬ Good k n

/-- Moves keep the sum. -/
theorem sum_move {n k : ℕ} (hk : k ≠ 0) {x y : Fin n → ℚ} (h : Move k x y) :
    ∑ i, y i = ∑ i, x i := by
  obtain ⟨S, hS, rfl⟩ := h
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S (f := x)]
  have h1 : ∑ i ∈ S, (if i ∈ S then (∑ j ∈ S, x j) / k else x i) = ∑ j ∈ S, x j := by
    rw [Finset.sum_congr rfl (g := fun _ => (∑ j ∈ S, x j) / (k : ℚ))
      (fun i hi => by simp only [hi, ↓reduceIte]), Finset.sum_const, hS,
      nsmul_eq_mul]
    field_simp
  have h2 : ∑ i ∈ Sᶜ, (if i ∈ S then (∑ j ∈ S, x j) / k else x i) = ∑ i ∈ Sᶜ, x i :=
    Finset.sum_congr rfl (fun i hi => by simp only [Finset.mem_compl.mp hi, ↓reduceIte])
  rw [h1, h2]

/-- Reachable vectors keep the sum. -/
theorem sum_reach {n k : ℕ} (hk : k ≠ 0) {x y : Fin n → ℚ}
    (h : Relation.ReflTransGen (Move k) x y) : ∑ i, y i = ∑ i, x i := by
  induction h with
  | refl => rfl
  | tail _ hm ih => rw [sum_move hk hm, ih]

/-- A constant end state reachable from `x` equals the mean of `x`. -/
theorem end_eq_mean {n k : ℕ} (hk : k ≠ 0) (hn : 0 < n) {x y : Fin n → ℚ}
    (h : Relation.ReflTransGen (Move k) x y) (hy : ∀ i j, y i = y j) (i : Fin n) :
    y i = mean x := by
  have hs := sum_reach hk h
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have : ∑ j, y j = n * y i := by
    rw [Finset.sum_congr rfl (fun j _ => hy j i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  unfold mean
  rw [← hs, this]
  field_simp

theorem not_dvd_den_add {p : ℕ} (hp : p.Prime) {a b : ℚ} (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) :
    ¬ p ∣ (a + b).den := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp (h.trans (Rat.add_den_dvd a b)) with h' | h'
  · exact ha h'
  · exact hb h'

theorem not_dvd_den_sum {p : ℕ} (hp : p.Prime) {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ¬ p ∣ (f i).den) : ¬ p ∣ (∑ i ∈ s, f i).den :=
  Finset.sum_induction f (fun q : ℚ => ¬ p ∣ q.den) (fun _ _ ha hb => not_dvd_den_add hp ha hb)
    (by simpa using hp.ne_one) hf

theorem not_dvd_den_div {p k : ℕ} (hp : p.Prime) (hpk : ¬ p ∣ k) {a : ℚ} (ha : ¬ p ∣ a.den) :
    ¬ p ∣ (a / k).den := by
  intro h
  have hk : k ≠ 0 := by rintro rfl; exact hpk (dvd_zero p)
  have h2 : (a / k).den ∣ a.den * k := by
    have := Rat.mul_den_dvd a ((k : ℚ)⁻¹)
    rw [Rat.inv_natCast_den] at this
    simp only [hk, ↓reduceIte] at this
    rwa [← div_eq_mul_inv] at this
  rcases (Nat.Prime.dvd_mul hp).mp (h.trans h2) with h' | h'
  · exact ha h'
  · exact hpk h'

/-- The key step of necessity: a prime dividing `G v` but not `k` makes `x` non-mixable. -/
theorem not_mixable_of_prime {n k p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpk : ¬ p ∣ k)
    (x : Fin n → ℚ) (v : Fin n → ℤ) (hv : IsPrimitiveVector x v) (hpG : p ∣ G v) :
    ¬ Mixable k x := by
  rintro ⟨y, hxy, hy⟩
  obtain ⟨⟨c, hc0, hc⟩, hg⟩ := hv
  have hk : k ≠ 0 := by rintro rfl; exact hpk (dvd_zero p)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let i0 : Fin n := ⟨0, hn⟩
  -- every entry of `v` is congruent to `v i0` modulo `p`
  have hcong : ∀ i, (p : ℤ) ∣ v i - v i0 := by
    intro i
    rw [Int.natCast_dvd]
    exact hpG.trans (Finset.gcd_dvd (f := fun q : Fin n × Fin n => (v q.1 - v q.2).natAbs)
      (Finset.mem_univ (i, i0)))
  have ha : ¬ (p : ℤ) ∣ v i0 := by
    intro h
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), (p : ℤ) ∣ v i := fun i _ => by
      have := dvd_add (hcong i) h
      rwa [sub_add_cancel] at this
    have h1 : (p : ℤ) ∣ 1 := hg ▸ Finset.dvd_gcd hall
    have : p ∣ 1 := by exact_mod_cast h1
    exact hp.ne_one (Nat.dvd_one.mp this)
  set b : ℚ := mean x + c * v i0 with hb
  -- invariant: every entry lies in `b + c * p * Z_(p)`
  have inv : ∀ z, Relation.ReflTransGen (Move k) x z →
      ∀ i, ¬ p ∣ ((z i - b) / (c * p)).den := by
    intro z hz
    induction hz with
    | refl =>
      intro i
      obtain ⟨t, ht⟩ := hcong i
      have : (x i - b) / (c * p) = (t : ℚ) := by
        rw [hb, show x i - (mean x + c * v i0) = c * ((v i : ℚ) - v i0) by rw [mul_sub, ← hc i]; ring]
        have : ((v i : ℚ) - v i0) = p * t := by exact_mod_cast ht
        rw [this]
        field_simp
      rw [this]
      simpa using hp.ne_one
    | tail _ hm ih =>
      rename_i z1 z2 _
      obtain ⟨S, hS, rfl⟩ := hm
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
        have : ((∑ j ∈ S, z1 j) / k - b) / (c * p) = (∑ j ∈ S, (z1 j - b) / (c * p)) / k := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, hS, nsmul_eq_mul]
          field_simp
        rw [this]
        exact not_dvd_den_div hp hpk (not_dvd_den_sum hp S _ (fun j _ => ih j))
      · simp only [hi, ↓reduceIte]
        exact ih i
  have hend := inv y hxy i0
  rw [end_eq_mean hk hn hxy hy i0, hb,
    show mean x - (mean x + c * v i0) = -(c * v i0) by ring] at hend
  -- `-(c * v i0) / (c * p) = q` would give `p * q.num = -(v i0) * q.den`
  set q : ℚ := -(c * v i0) / (c * p) with hq
  have hqp : (p : ℚ) * q = -(v i0) := by
    rw [hq]; field_simp
  have hnum : (p : ℤ) * q.num = -(v i0) * q.den := by
    have h1 : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
    have : ((p : ℤ) * q.num : ℚ) = (-(v i0) * q.den : ℚ) := by
      push_cast
      rw [h1, ← mul_assoc, hqp]
    exact_mod_cast this
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (p : ℤ) ∣ v i0 * q.den := by
    have : (p : ℤ) ∣ -(v i0 * q.den) := ⟨q.num, by rw [hnum]; ring⟩
    exact (dvd_neg).mp this
  rcases hpz.dvd_or_dvd this with h' | h'
  · exact ha h'
  · exact hend (Int.natCast_dvd_natCast.mp h')

/-- Necessity, for every `k` and `n ≥ 1`: a mixable vector has `rad (G v) ∣ k`. -/
theorem rad_dvd_of_mixable {n k : ℕ} (hn : 0 < n) (x : Fin n → ℚ) (v : Fin n → ℤ)
    (hv : IsPrimitiveVector x v) (hmix : Mixable k x) : rad (G v) ∣ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact dvd_zero _
  have hsub : (G v).primeFactors ⊆ k.primeFactors := by
    intro p hpf
    rw [Nat.mem_primeFactors] at hpf ⊢
    refine ⟨hpf.1, ?_, hk.ne'⟩
    by_contra hpk
    exact not_mixable_of_prime hn hpf.1 hpk x v hv hpf.2.1 hmix
  exact (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd k)

/-- With `k + 1` entries, a vector none of whose entries equals the mean is not mixable. -/
theorem not_mixable_of_ne_mean {k : ℕ} (hk : k ≠ 0) (x : Fin (k + 1) → ℚ)
    (hx : ∀ i, x i ≠ mean x) : ¬ Mixable k x := by
  rintro ⟨y, hxy, hy⟩
  have inv : ∀ z, Relation.ReflTransGen (Move k) x z → ∀ i, z i ≠ mean x := by
    intro z hz
    induction hz with
    | refl => exact hx
    | tail h0 hm ih =>
      rename_i z1 z2
      have hsum1 := sum_reach hk h0
      obtain ⟨S, hS, rfl⟩ := hm
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        intro heq
        have hc : Sᶜ.card = 1 := by
          rw [Finset.card_compl, Fintype.card_fin, hS]; omega
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc
        have hsplit := Finset.sum_add_sum_compl S z1
        rw [he, Finset.sum_singleton, hsum1] at hsplit
        have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
        have hmean : ∑ j, x j = ((k : ℚ) + 1) * mean x := by
          unfold mean
          push_cast
          field_simp
        have hSsum : ∑ j ∈ S, z1 j = k * mean x := by
          rw [← heq]; field_simp
        apply ih e
        linarith
      · simp only [hi, ↓reduceIte]
        exact ih i
  exact inv y hxy 0 (end_eq_mean hk (Nat.succ_pos k) hxy hy 0)

/-- `n = k + 1` is never good, for every `k ≥ 2`. -/
theorem not_good_succ {k : ℕ} (hk : 2 ≤ k) : ¬ Good k (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  intro hgood
  let x : Fin (m + 3) → ℚ := fun i => if i.val = 0 then 2 else if i.val = 1 then -((m : ℚ) + 3) else 1
  let v : Fin (m + 3) → ℤ := fun i => if i.val = 0 then 2 else if i.val = 1 then -((m : ℤ) + 3) else 1
  have hsum : ∑ i, x i = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [x, Fin.val_zero, Fin.val_succ, Fin.succ_zero_eq_one, Fin.val_one]
    simp
    ring
  have hmean : mean x = 0 := by unfold mean; rw [hsum]; simp
  have hxv : ∀ i, x i = (v i : ℚ) := by
    intro i
    simp only [x, v]
    split_ifs <;> push_cast <;> ring
  have h2 : (2 : ℕ) < m + 3 := by omega
  let i2 : Fin (m + 3) := ⟨2, h2⟩
  have hv2 : v i2 = 1 := by simp [v, i2]
  have hv0 : v 0 = 2 := by simp [v]
  have hprim : IsPrimitiveVector x v := by
    refine ⟨⟨1, one_ne_zero, fun i => by rw [hmean, hxv i]; ring⟩, ?_⟩
    have hd : Finset.univ.gcd v ∣ 1 := hv2 ▸ Finset.gcd_dvd (Finset.mem_univ i2)
    have hnn : 0 ≤ Finset.univ.gcd v := by
      have := Finset.normalize_gcd (s := (Finset.univ : Finset (Fin (m + 3)))) (f := v)
      exact Int.nonneg_of_normalize_eq_self this
    exact Int.eq_one_of_dvd_one hnn hd
  have hG : G v = 1 := by
    have : G v ∣ (v 0 - v i2).natAbs :=
      Finset.gcd_dvd (f := fun q : Fin (m + 3) × Fin (m + 3) => (v q.1 - v q.2).natAbs)
        (Finset.mem_univ (0, i2))
    rw [hv0, hv2] at this
    exact Nat.dvd_one.mp (by simpa using this)
  have hnc : ∃ i j, x i ≠ x j := ⟨0, i2, by rw [hxv, hxv, hv0, hv2]; norm_num⟩
  have hmix : Mixable (m + 2) x := by
    refine (hgood x hnc v hprim).2 ?_
    rw [hG]
    simp [rad]
  refine not_mixable_of_ne_mean (by omega) x (fun i => ?_) hmix
  rw [hmean]
  simp only [x]
  split_ifs
  · norm_num
  · have : (0 : ℚ) < (m : ℚ) + 3 := by positivity
    linarith
  · norm_num

/-- `k + 2 ≤ m(k)` for `k ≥ 2`. -/
theorem threshold_ge {k : ℕ} (hk : 2 ≤ k) : k + 2 ≤ k + Sk k + 1 - delta k := by
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have hmem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpk, by omega⟩
  have hle : p ^ ((k.factorization p + 1) / 2) ≤ Sk k :=
    Finset.le_sup (f := fun q => q ^ ((k.factorization q + 1) / 2)) hmem
  have hfac : 1 ≤ k.factorization p := hp.factorization_pos_of_dvd (by omega) hpk
  have hpow : p ≤ p ^ ((k.factorization p + 1) / 2) :=
    Nat.le_self_pow (by omega) p
  have hS : 2 ≤ Sk k := le_trans hp.two_le (hpow.trans hle)
  have hd : delta k ≤ 1 := by
    unfold delta
    split_ifs <;> simp
  omega

theorem main : H1 → H2 →
    type_of% @OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027.main := by
  intro h1 h2 k hk
  have hm := threshold_ge hk
  have good_of_ge : ∀ n, k + Sk k + 1 - delta k ≤ n → Good k n := by
    intro n hn x hx v hv
    exact ⟨fun hmix => rad_dvd_of_mixable (by omega) x v hv hmix, h1 k hk n hn x hx v hv⟩
  refine ⟨by omega, good_of_ge _ le_rfl, ?_, good_of_ge⟩
  intro n hkn hnm
  rcases Nat.lt_or_ge n (k + 2) with h | h
  · obtain rfl : n = k + 1 := by omega
    exact not_good_succ hk
  · exact h2 k hk n h hnm

end OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1
